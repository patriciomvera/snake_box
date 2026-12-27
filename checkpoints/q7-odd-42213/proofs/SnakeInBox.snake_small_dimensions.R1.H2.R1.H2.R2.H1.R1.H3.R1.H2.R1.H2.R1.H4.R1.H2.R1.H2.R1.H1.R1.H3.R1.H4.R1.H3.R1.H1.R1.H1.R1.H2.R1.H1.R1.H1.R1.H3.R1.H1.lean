import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2752700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 136354877866086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56629748359175) (lf 132506789404841)) (node (node (lf 9887797121270329483268) (lf 3539325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 8781650092566125265038) (lf 8855513644349823500462)) (node (node (lf 5838725143) (lf 11274616867) (lf 5838725143) (lf 5838725143)) (lf 846776247694688404) (lf 16846151899) (lf 8389615675)) (node (node (lf 105014166282391) (lf 126456051843126) (lf 105014166282391) (lf 105014166282391)) (lf 139100905971869) (lf 14899970208) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3293533) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 139654889193596) (lf 57727112224777) (lf 57727112224777)) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 113811198828687) (lf 9664266256) (lf 113811198828687) (lf 113811198828687)) (lf 3288719377) (lf 6107619411) (lf 1085498367919587504)) (node (node (lf 2214780949) (lf 15435874339) (lf 2214780949) (lf 2214780949)) (lf 855785096552530070) (lf 12839492372788570325020) (lf 14020088509751603462204)) (node (node (lf 270365) (lf 15436636262) (lf 270365) (lf 270365)) (lf 69823216705591) (lf 130307766132901) (lf 3375401))) (node (node (node (lf 13221666949) (lf 3539303) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 5167947789) (lf 132507057823917)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 117112082825364) (lf 1859795)) (node (node (lf 981871590655615122) (lf 13087604776) (lf 981871590655615122) (lf 981871590655615122)) (lf 8254873627) (lf 139103053652125) (lf 140204578824383)) (node (node (lf 1859747) (lf 1925192) (lf 1859747) (lf 1859747)) (lf 1441185969645944864) (lf 131407277777095) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 6376005711) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 92369580261406) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 712777) (lf 8523800679)) (node (node (lf 103914654638221) (lf 116560312827956) (lf 103914654638221) (lf 103914654638221)) (lf 68723570860085) (lf 17114587343) (lf 3350935)) (node (node (lf 99517413499013) (lf 14362173526) (lf 99517413499013) (lf 99517413499013)) (lf 55530505183301) (lf 66527500754985) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 16108052592) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 136904835899561)) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 12396576851988690042896) (lf 62129856946281)) (node (node (lf 47832447049751) (lf 12214255651) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 105014031999119) (lf 136351656640566) (lf 105014031999119) (lf 105014031999119)) (lf 1135011022429847708) (lf 1859683) (lf 3293467))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331913224) (lf 1695939) (lf 68727060930661)) (node (node (lf 82209907429036952849055752) (lf 126453501706256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 14295916691) (lf 974965)) (node (node (lf 270345) (lf 1925283) (lf 270345) (lf 270345)) (lf 101717107974313) (lf 139103053766869) (lf 139105000063164)) (node (node (lf 10805829789) (lf 16107724912) (lf 10805829789) (lf 10805829789)) (lf 140200551866551) (lf 1044961022799544484) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (lf 1433763) (lf 14832771277) (lf 139104127590605)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (lf 1080961228892078224) (lf 5839151175) (lf 8121131109)) (node (node (lf 1286173) (lf 125355600674856) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 52232909938719) (lf 140204511707326)) (node (node (lf 29139809902597) (lf 17046683720) (lf 29139809902597) (lf 29139809902597)) (lf 175926021586976) (lf 1071984270166999206) (lf 3522869))) (node (node (node (lf 4899020807) (lf 3424633) (lf 4899020807) (lf 4899020807)) (lf 15906250925) (lf 7449862223) (lf 110621361578709332567638062)) (node (node (lf 117110136283283) (lf 13087522846) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 991317) (lf 7986798647)) (node (node (lf 8117414157133615939732) (lf 12080472116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107765) (lf 122610245099679) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042021381) (lf 62129454227497) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 16913358972) (lf 127005875364007) (lf 127005875364007)) (lf 963883583311200390) (lf 1117024664621465768)) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 16174948557) (lf 13577312605488242360368)) (node (node (lf 118209782145171) (lf 589859) (lf 118209782145171) (lf 118209782145171)) (lf 11437512780695877238806) (lf 68725718605853) (lf 17114816699)) (node (node (lf 8191210140627843104910) (lf 1597512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341791) (lf 1876069) (lf 3490077))) (node (node (node (lf 78582687194285503361908741) (lf 3424613) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128105521225897) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 136349106503696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 1744981) (lf 974899)) (node (node (lf 32437673631771) (lf 16644333688) (lf 32437673631771) (lf 32437673631771)) (lf 101717040857256) (lf 16980353237) (lf 2089087)) (node (node (lf 1335331) (lf 16913031292) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 61029942616103) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 10469859356) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 122060220809366) (lf 8389566517)) (node (node (lf 85837127663781805736230924) (lf 131952670539816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12550824091) (lf 69825364353055) (lf 3162371)) (node (node (lf 55528894275589) (lf 14227955796) (lf 55528894275589) (lf 55528894275589)) (lf 581699) (lf 62129454243941) (lf 3473719))) (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (lf 12684992653) (lf 14966989007) (lf 132507192058031)) (node (node (lf 117110136283269) (lf 125354929586206) (lf 117110136283269) (lf 117110136283269)) (lf 11363716799950764670996) (lf 6376087579) (lf 2040040)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 140202699579551) (lf 3211535)) (node (node (lf 1368103) (lf 15772450916) (lf 1368103) (lf 1368103)) (lf 125907840311429) (lf 66528037642313) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 40136939708425) (lf 909419)) (node (node (lf 113809185431687) (lf 98965710602256) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 1080978823360118928) (lf 132507192074417)) (node (node (lf 118209782145159) (lf 14362001443) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091735) (lf 68725718491165) (lf 14020088513050675347548)) (node (node (lf 2214846493) (lf 14362894422) (lf 2214846493) (lf 2214846493)) (lf 8523341879) (lf 107598678076773038304280612) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 117112149942421) (lf 111830139851395718072385586)) (node (node (lf 102815008792731) (lf 17046986878) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 16980353181) (lf 14093884496544902398014)) (node (node (lf 811043) (lf 14362001480) (lf 811043) (lf 811043)) (lf 1144019321196232862) (lf 108203214755541699262988326) (lf 3457327))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 15906480269) (lf 69826572574823)) (node (node (lf 3557007381) (lf 138548935098396) (lf 3557007381) (lf 3557007381)) (lf 12282405043) (lf 5839167561) (lf 8523817079)) (node (node (lf 86322065875085) (lf 100067638165556) (lf 86322065875085) (lf 86322065875085)) (lf 4094124085) (lf 14967070879) (lf 3252619)) (node (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 66528037642343) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 16040714439) (lf 140203773452495)) (node (node (lf 2080563219) (lf 131951999451166) (lf 2080563219) (lf 2080563219)) (lf 101716973625493) (lf 14832853203) (lf 16712007864)) (node (node (lf 86441664369572614550765582) (lf 12214403126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021045) (lf 14966988961) (lf 3490067)) (node (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 1026937276495052932) (lf 132506789404901) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 138553901154406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 9887797121271134789636) (lf 3359103) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154436111) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 3691175943) (lf 11275624488) (lf 3691175943) (lf 3691175943)) (lf 846777897163456660) (lf 14967070875) (lf 8523833435)) (node (node (lf 87421577519247) (lf 12214689846) (lf 87421577519247) (lf 87421577519247)) (lf 139100905906333) (lf 122060556337312) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 1695949) (lf 1925347)) (node (node (lf 927837190414786694) (lf 116557896908816) (lf 927837190414786694) (lf 927837190414786694)) (lf 7583703087) (lf 6107586579) (lf 1085498367919390896)) (node (node (lf 2214780937) (lf 15436374118) (lf 2214780937) (lf 2214780937)) (lf 828762948696850582) (lf 14832853205) (lf 139105067180253)) (node (node (lf 2214830097) (lf 1925187) (lf 2214830097) (lf 2214830097)) (lf 69823216672815) (lf 128108474179749) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 7315628109) (lf 139104396091597)) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 990909030104334484) (lf 1728691)) (node (node (lf 981886983952629915) (lf 11274879016) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 140204578693311)) (node (node (lf 1351717) (lf 16107044936) (lf 1351717) (lf 1351717)) (lf 175926021685296) (lf 128108608413863) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307602444) (lf 7449747535) (lf 69826438291535)) (node (node (lf 46732801122309) (lf 98966650126366) (lf 46732801122309) (lf 46732801122309)) (lf 6863008549520194945170) (lf 991319) (lf 8523800663)) (node (node (lf 103914386137229) (lf 117659824472116) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860061) (lf 14966972575) (lf 3416479)) (node (node (lf 125906229502117) (lf 15772336214) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 57731273269289) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 16643981419) (lf 100616656707719) (lf 100616656707719)) (lf 118211393151111) (lf 136905372803241)) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122137102) (lf 16174948559) (lf 62129856946225)) (node (node (lf 84023517546408279781031942) (lf 12215148598) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579116744491030) (lf 1810525) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 138550679928886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1135011022027194524) (lf 6913040483) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 1794255) (lf 62129722662989)) (node (node (lf 114910844559501) (lf 9664552976) (lf 114910844559501) (lf 114910844559501)) (lf 7583703085) (lf 14698602707) (lf 1007733)) (node (node (lf 1261025489326342152) (lf 16107044899) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614297269) (lf 121510733455517) (lf 139104999932092)) (node (node (lf 10805829777) (lf 16643981379) (lf 10805829777) (lf 10805829777)) (lf 140200551866527) (lf 1062975421309026468) (lf 3522857))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 15906513101) (lf 139104127590573)) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 6376054855) (lf 8121131061)) (node (node (lf 33537050976269) (lf 126455112319016) (lf 33537050976269) (lf 33537050976269)) (lf 12819325107) (lf 69825364451359) (lf 140204511576254)) (node (node (lf 55528894308389) (lf 117661971955796) (lf 55528894308389) (lf 55528894308389)) (lf 175925887369248) (lf 1044962122311188646) (lf 3359031))) (node (node (node (lf 1140924421) (lf 3449251) (lf 1140924421) (lf 1140924421)) (lf 12684992677) (lf 6375989263) (lf 110621361574202983892762670)) (node (node (lf 99516339626117) (lf 10603790366) (lf 99516339626117) (lf 99516339626117)) (lf 11363716799950764785700) (lf 991305) (lf 7986667575)) (node (node (lf 8117414157133615939724) (lf 15772057652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094009373) (lf 140202699612319) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 139652339056726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 17046683755) (lf 127005338427527) (lf 127005338427527)) (lf 1035941177349128326) (lf 1117024664621449384)) (node (node (lf 9961593105864873598982) (lf 86871082516496) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226791) (lf 14027432081) (lf 13577312604388730732592)) (node (node (lf 100615985488007) (lf 1335368) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503480342) (lf 68725718556749) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 14227767363) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8523341883) (lf 59930430971941) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (lf 128105521160329) (lf 1679437) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 138548129792016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703057) (lf 6241820741) (lf 1007715)) (node (node (lf 50029859676187) (lf 16912449571) (lf 50029859676187) (lf 50029859676187)) (lf 136351858475188) (lf 14832803997) (lf 69826438225983)) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (lf 140200551768223) (lf 61029808136231) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 13758931085) (lf 9298240007368015970476)) (node (node (lf 1946329107) (lf 15771861020) (lf 1946329107) (lf 1946329107)) (lf 3959873587) (lf 118211594469526) (lf 7852564565)) (node (node (lf 88521223397525) (lf 136350717116456) (lf 88521223397525) (lf 88521223397525)) (lf 16845856923) (lf 12913148743045081579550) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 15772319828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 680003) (lf 66527500755045) (lf 3506487))) (node (node (node (lf 4899086345) (lf 3219847) (lf 4899086345) (lf 4899086345)) (lf 15906349229) (lf 16040730831) (lf 140203907735759)) (node (node (lf 810733704834072708) (lf 126454441230366) (lf 810733704834072708) (lf 810733704834072708)) (lf 101716973740181) (lf 8255135771) (lf 16712007864)) (node (node (lf 52229017165847) (lf 139650057355316) (lf 52229017165847) (lf 52229017165847)) (lf 68723570810925) (lf 140202699514015) (lf 3457297)) (node (node (lf 30239724216359) (lf 131956697071716) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182341) (lf 66528037642281) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (lf 5436416071) (lf 876643)) (node (node (lf 96217938927759) (lf 100065222246416) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 1728595) (lf 132507057856721)) (node (node (lf 819742003734659206) (lf 14362632278) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107859607) (lf 12839352759550854397980) (lf 14020088513050675347516)) (node (node (lf 2214846481) (lf 15301640259) (lf 2214846481) (lf 2214846481)) (lf 4228243487) (lf 107598678058756990325784612) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 5436448781) (lf 110016824868412175078228012)) (node (node (lf 82814444134824463330082835) (lf 10940022812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 121510330671253) (lf 2056419)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 4094124083) (lf 139103053717709) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 15301640264) (lf 1351843) (lf 1351843)) (lf 4228358193) (lf 108203214782563847118569510) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 8707854109071898083468) (lf 62129856897103)) (node (node (lf 5704491029) (lf 139648446742556) (lf 5704491029) (lf 5704491029)) (lf 12550840499) (lf 8120885333) (lf 8121147495)) (node (node (lf 103914386186381) (lf 12080144436) (lf 103914386186381) (lf 103914386186381)) (lf 4094124061) (lf 14967038159) (lf 3293443)) (node (node (lf 99517145063557) (lf 139652204838996) (lf 99517145063557) (lf 99517145063557)) (lf 1728707) (lf 62129454243913) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 13893165199) (lf 140203773452463)) (node (node (lf 3691175955) (lf 136350046027806) (lf 3691175955) (lf 3691175955)) (lf 846777897163571364) (lf 16846135515) (lf 2056315)) (node (node (lf 88521357615255) (lf 116560447045686) (lf 88521357615255) (lf 88521357615255)) (lf 139100906021021) (lf 14832771233) (lf 3293463)) (node (node (lf 56627600613383) (lf 15435915366) (lf 56627600613383) (lf 56627600613383)) (lf 1630279) (lf 136904835916005) (lf 3424585))))) (node (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 139653412798566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687883271) (lf 136905372803301)) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 62127843434569) (lf 9372022478413690945710)) (node (node (lf 5838921751) (lf 12080021539) (lf 5838921751) (lf 5838921751)) (lf 1499191) (lf 14698569883) (lf 8523833403)) (node (node (lf 122606218076311) (lf 15772074038) (lf 122606218076311) (lf 122606218076311)) (lf 851282596235411612) (lf 14899871904) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (lf 10920940888539839889416) (lf 1679555) (lf 2056427)) (node (node (lf 927837191354310790) (lf 117657408552976) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288703017) (lf 14430150867) (lf 1085498367650955440)) (node (node (lf 270357) (lf 1925155) (lf 270357) (lf 270357)) (lf 855785096552431766) (lf 16980353243) (lf 139105067180221)) (node (node (lf 270353) (lf 1597547) (lf 270353) (lf 270353)) (lf 69823216672799) (lf 1062977070778040516) (lf 3424553))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 7315496973) (lf 139104396091565)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328744) (lf 120960574849172) (lf 137454121795762)) (node (node (lf 981886983818403986) (lf 116559507521576) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 1826911) (lf 140203773386943)) (node (node (lf 29140078370853) (lf 16643981384) (lf 29140078370853) (lf 29140078370853)) (lf 175926021685280) (lf 131407143297191) (lf 3473717))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 6375989319) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 100066161770526) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 8120868937) (lf 8523800631)) (node (node (lf 6936696433977169445004) (lf 125356405981236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094074925) (lf 17114587295) (lf 3449251)) (node (node (lf 125905692565637) (lf 131955757547606) (lf 125905692565637) (lf 125905692565637)) (lf 55530236715013) (lf 66528037642341) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 16644923512) (lf 127005875314855) (lf 127005875314855)) (lf 127007486173319) (lf 1080992019110461608)) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 14027448465) (lf 13577312605488510992464)) (node (node (lf 100615985488019) (lf 1335363) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503578662) (lf 68725718605909) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 139650191573046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1564735) (lf 15504023779) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 1925327) (lf 62129722662957)) (node (node (lf 6493974569610265067656) (lf 15771762704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 14430134419) (lf 958515)) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 139103053766813) (lf 1139548160517701820)) (node (node (lf 10805813393) (lf 16644595832) (lf 10805813393) (lf 10805813393)) (lf 105015642808479) (lf 1062977070777794724) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 14027432077) (lf 130307497500845)) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 103367511432038389123694614) (lf 8389566565)) (node (node (lf 85835946946058649289785356) (lf 11275165736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819325083) (lf 69825364418639) (lf 140203706269886)) (node (node (lf 55528088969221) (lf 125358553464916) (lf 55528088969221) (lf 55528088969221)) (lf 1597507) (lf 1071983720075411622) (lf 3408183))) (node (node (node (lf 2751537157) (lf 3473785) (lf 2751537157) (lf 2751537157)) (lf 11611185293) (lf 7449731087) (lf 140203907735783)) (node (node (lf 117108525670533) (lf 116558836432926) (lf 117108525670533) (lf 117108525670533)) (lf 11363716799950764785684) (lf 6376104027) (lf 2039929)) (node (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389107757) (lf 140202699579599) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377247941) (lf 66527500738601) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 17047576702) (lf 127005875298439) (lf 127005875298439)) (lf 44535120453701) (lf 1925227)) (node (node (lf 87420906365063) (lf 10939924496) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 132505178579089) (lf 132507192107241)) (node (node (lf 118208171532423) (lf 14227767331) (lf 118208171532423) (lf 118208171532423)) (lf 105015777091763) (lf 51132995575837) (lf 9372081034554964132026)) (node (node (lf 1318945) (lf 14228676692) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 59930162274341) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 5436448837) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 139647641436176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 51132995510293) (lf 1007667)) (node (node (lf 10404369013426501148690) (lf 16912769148) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136351858475176) (lf 16980353229) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (lf 860289795624386718) (lf 108203214782563847118798918) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 3556941843) (lf 131951865233436) (lf 3556941843) (lf 3556941843)) (lf 3691405331) (lf 122060220711062) (lf 7852564533)) (node (node (lf 103914654638235) (lf 138549740404776) (lf 103914654638235) (lf 103914654638235)) (lf 9224227824150620029082) (lf 14967070935) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 131955623329876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 811075) (lf 57731273498697) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 14027448463) (lf 140203907735727)) (node (node (lf 954848892909928580) (lf 10604077086) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916265447589) (lf 104576584825608357357961242) (lf 2039992)) (node (node (lf 34636696870935) (lf 12214362166) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 9371950412022486253726) (lf 3490065)) (node (node (lf 56628003282983) (lf 136354743648356) (lf 56628003282983) (lf 56628003282983)) (lf 954875284410613892) (lf 62129453998121) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 99135754491495030974873608) (lf 1007723)) (node (node (lf 113810124972175) (lf 9664225296) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 6107603027) (lf 132507057856689)) (node (node (lf 963857191810515078) (lf 15301640227) (lf 963857191810515078) (lf 963857191810515078)) (lf 105015642742935) (lf 12839492372788973043740) (lf 14020088513050675216444)) (node (node (lf 270367) (lf 15302418532) (lf 270367) (lf 270367)) (lf 8523341871) (lf 107598678076773038304034852) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 6241755205) (lf 139104396091621)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 120960574963908) (lf 2056403)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 4228341787) (lf 121510330736797) (lf 14093884494345342271550)) (node (node (lf 1368227) (lf 15435874376) (lf 1368227) (lf 1368227)) (lf 4228358177) (lf 108203214782563297027211302) (lf 3227955))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 1695823) (lf 62129856897071)) (node (node (lf 3556941829) (lf 10603487262) (lf 3556941829) (lf 3556941829)) (lf 12148170899) (lf 712789) (lf 8121147479)) (node (node (lf 103914654638229) (lf 13087703092) (lf 103914654638229) (lf 103914654638229)) (lf 8389107771) (lf 17114587351) (lf 3318163)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 1859779) (lf 62129454243881) (lf 3375425))) (node (node (node (lf 92368171745412) (lf 3473789) (lf 92368171745412) (lf 92368171745412)) (lf 4228259887) (lf 16040845519) (lf 131407143362735)) (node (node (lf 2080563207) (lf 138549069316126) (lf 2080563207) (lf 2080563207)) (lf 846777897163571348) (lf 14832853147) (lf 8523849851)) (node (node (lf 105014166282395) (lf 117659958689846) (lf 105014166282395) (lf 105014166282395)) (lf 103915996946589) (lf 14899970256) (lf 3375385)) (node (node (lf 56628540203047) (lf 15772467302) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 128108608659625) (lf 3490121))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 16107044971) (lf 100617059377319) (lf 100617059377319)) (lf 98530627489893313900199942) (lf 132506789388457)) (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (lf 4228243471) (lf 62127843385361) (lf 1974385)) (node (node (lf 47832446984211) (lf 12080930868) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 16846119067) (lf 8255135803)) (node (node (lf 105014032031887) (lf 131953610063926) (lf 105014032031887) (lf 105014032031887)) (lf 1135011022429913244) (lf 14765654176) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3244383) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331929608) (lf 1794253) (lf 1941613)) (node (node (lf 82209907429036952849072136) (lf 125353990062096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941055115281) (lf 14698586323) (lf 1085497268139327664)) (node (node (lf 172041) (lf 1335403) (lf 172041) (lf 172041)) (lf 855784546461073558) (lf 14832853149) (lf 139105000063196)) (node (node (lf 88521357631633) (lf 16107044931) (lf 88521357631633) (lf 88521357631633)) (lf 105015911309471) (lf 1062977070778040484) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 14027432133) (lf 132507057627309)) (node (node (lf 12013723795) (lf 10469572636) (lf 12013723795) (lf 12013723795)) (lf 1080961229026295952) (lf 1761367) (lf 8389599349)) (node (node (lf 981886983952621714) (lf 117659019165736) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 69825364451415) (lf 140204511707358)) (node (node (lf 55528357437477) (lf 16912449608) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 1071984270166999238) (lf 3506485))) (node (node (node (lf 1140924423) (lf 3408249) (lf 1140924423) (lf 1140924423)) (lf 12685025453) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 696393) (lf 7986798679)) (node (node (lf 8117288054694580748428) (lf 126455917625396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094074909) (lf 140202699612375) (lf 3457285)) (node (node (lf 125906229436549) (lf 136353804124246) (lf 125906229436549) (lf 125906229436549)) (lf 55531042086981) (lf 62129454227529) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 16912449643) (lf 100617059360903) (lf 100617059360903)) (lf 127008023044231) (lf 1117020816129425576)) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 132505178595473) (lf 13577312605488510992432)) (node (node (lf 118208171532435) (lf 1597603) (lf 118208171532435) (lf 118208171532435)) (lf 11437512784544503578646) (lf 51133398294557) (lf 17114816731)) (node (node (lf 8191210140627843104918) (lf 589891) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341815) (lf 8634112179769926238370) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 1794243) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 131951059927056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703081) (lf 8043744303020015894674) (lf 1007735)) (node (node (lf 17044376608787) (lf 16643981347) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280873) (lf 14832804045) (lf 139104060407996)) (node (node (lf 88521290514576) (lf 16912449603) (lf 88521290514576) (lf 88521290514576)) (lf 140200551833775) (lf 1892455) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (lf 1532067) (lf 14832738501) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 122060220809414) (lf 8389566549)) (node (node (lf 85837127663781805736280084) (lf 15771959336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845889723) (lf 69825364418591) (lf 1148555359906676926)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 565315) (lf 1908841) (lf 3424567))) (node (node (node (lf 4899020805) (lf 3539321) (lf 4899020805) (lf 4899020805)) (lf 15906218149) (lf 14027448519) (lf 132507192058063)) (node (node (lf 117110136348821) (lf 117658348077086) (lf 117110136348821) (lf 117110136348821)) (lf 11363716796102272647188) (lf 6241869851) (lf 1693419988264583272)) (node (node (lf 8117414157133615890572) (lf 136351522422836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8389107741) (lf 122609976598687) (lf 3293453)) (node (node (lf 8412526040113556504708) (lf 15301697636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747289221) (lf 57731139051561) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 136355548954736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4899528773) (lf 893035)) (node (node (lf 96216999387271) (lf 92368640737296) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 16174948497) (lf 132507192107217)) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 68725718556701) (lf 2072701)) (node (node (lf 2214846493) (lf 14362001475) (lf 2214846493) (lf 2214846493)) (lf 4228309023) (lf 107598678076773038304280644) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 102762974726246480931749908) (lf 811059)) (node (node (lf 87421711769747) (lf 17046683683) (lf 87421711769747) (lf 87421711769747)) (lf 136351858458792) (lf 14832738461) (lf 14093884496544902529086)) (node (node (lf 417827) (lf 14227767368) (lf 417827) (lf 417827)) (lf 1144019321196298414) (lf 108203214782563847118798886) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 14832738445) (lf 1957999)) (node (node (lf 1946329093) (lf 136349911810076) (lf 1946329093) (lf 1946329093)) (lf 92484965266054652776169490) (lf 999917328870719638) (lf 7852433461)) (node (node (lf 121506840682651) (lf 139649252048936) (lf 121506840682651) (lf 121506840682651)) (lf 1548349) (lf 17114587355) (lf 3227907)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 57731273498665) (lf 3359035))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (lf 8707709976289488437388) (lf 14966972615) (lf 132507191861423)) (node (node (lf 1237015) (lf 15771877406) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 14967087323) (lf 16712007864)) (node (node (lf 86441664369572614550798358) (lf 13087719478) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 14967087265) (lf 3522833)) (node (node (lf 30239321546759) (lf 138553766936676) (lf 30239321546759) (lf 30239321546759)) (lf 1026932878448541828) (lf 66527500509225) (lf 3375433)))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 139654620758136) (lf 22542605918217) (lf 22542605918217)) (lf 745549) (lf 1941739)) (node (node (lf 113810124955783) (lf 13087408144) (lf 113810124955783) (lf 113810124955783)) (lf 3288719401) (lf 5704933395) (lf 1085498367919587536)) (node (node (lf 963870385950048390) (lf 15302156388) (lf 963870385950048390) (lf 963870385950048390)) (lf 855785096552530086) (lf 12839492372788972978204) (lf 14020088513050138345532)) (node (node (lf 2214846481) (lf 15435874371) (lf 2214846481) (lf 2214846481)) (lf 8523341855) (lf 130307766132933) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 7315497029) (lf 132507057823949)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 120960574963860) (lf 2056371)) (node (node (lf 837756402579759250) (lf 11274838056) (lf 837756402579759250) (lf 837756402579759250)) (lf 8254906427) (lf 139103053717661) (lf 140204578824415)) (node (node (lf 1466531) (lf 876616) (lf 1466531) (lf 1466531)) (lf 4228259873) (lf 128108608643271) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3473779) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 5436465223) (lf 69826572574799)) (node (node (lf 5704687637) (lf 10940039198) (lf 5704687637) (lf 5704687637)) (lf 12550856883) (lf 8120885321) (lf 8121147447)) (node (node (lf 121506840682645) (lf 12080185396) (lf 121506840682645) (lf 121506840682645)) (lf 33539064504349) (lf 14967038111) (lf 3326211)) (node (node (lf 125905424130181) (lf 126458199326806) (lf 125905424130181) (lf 125905424130181)) (lf 1613893) (lf 66527500755017) (lf 3408193))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 14966972559) (lf 140203773255855)) (node (node (lf 3691241495) (lf 139648580960286) (lf 3691241495) (lf 3691241495)) (lf 828761849185206420) (lf 14967070931) (lf 8389615707)) (node (node (lf 122606352326811) (lf 125356540198966) (lf 122606352326811) (lf 122606352326811)) (lf 139100905971885) (lf 122060556337312) (lf 3408153)) (node (node (lf 56628540137479) (lf 131956831289446) (lf 56628540137479) (lf 56628540137479)) (lf 56630687899719) (lf 136905372803303) (lf 3539273))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x288e0cc83970789 0xd9c396853f11ad 0xdf41814a2586ae 0xc82513c0eb03c2) (w 0x1bf439c4a2985b2 0x28b637283a51457 0xbb2417c879105d 0xb3436b8a2f81be)) (q (w 0x28ce2b684ce9463 0xc4251ac8851025 0x1f2a51bc5b90d6e 0x21e443b4a39910a) (w 0x28f632c87369477 0xfda51fc6bd0e8d 0x12f425f863d0082 0x2906253870b0e4e))) (q (q (w 0x54e0a980bf027d 0x59c0b78347028d 0x1ce435a830e9487 0x1da444487d3148b) (w 0x1d9640a88190eca 0x1c9c40cc6bd097d 0x2926166830e948f 0x1c243934a4b8212)) (q (w 0x293e4428882949b 0x36c0954a5190ea 0x28ec4284a538342 0x295e346871914ab) (w 0x273252cc0d905d9 0x296e4ea89d90c7a 0x1e3252ec58b0b69 0x2214432478d90f2)))) (q (q (q (w 0x21ac3c74a5f9106 0x21e43ef478f8f86 0x298e439880294c3 0x1ae2532c7090e55) (w 0x1f0a42dc76d10b6 0x15c426847c390d6 0x238c4b08973094a 0x28e43df4a6792c6)) (q (w 0x29ae1d8832094d3 0xf04536ca610f81 0xd0409a4a6f85d2 0x157c268434189e6) (w 0x29c6384872889e7 0x1f72539c3990e71 0x221443a4a75910a 0x29e651c87dc94ef))) (q (q (w 0xbc253dc3c9061a 0xf0435687e10f86 0xa0c1864a6f94de 0x1f2c1864283850e) (w 0x29f616682ee850f 0xba617886ad05d1 0x1cba178c885109d 0x1d743bd4a7f8c7a)) (q (w 0x1da63b487908ebb 0x10843d98829100d 0x1bd44e2477b847e 0x2a0610583228f23) (w 0x3a4541c2dd05f9 0x2a1e0eb8302950b 0x1ed611f87610f69 0x2a263e0887910cd))))) (q (q (q (q (w 0x166a545c4a5097d 0xe043954a8d8d6e 0x2a4629f84be951f 0x1f02549c26504a1) (w 0x26b400d4a9590f2 0x190c39749ad9262 0x1f1a54cc541152f 0xbf2407c80f1056)) (q (w 0xea41284a9b8702 0x2a7e53a8882953b 0x29b41e54aa18792 0x2a96313872e9547) (w 0x1f84553c86b10d1 0xf24555c6ef1553 0x2abe2af84d4955b 0x20b4558c8851071))) (q (q (w 0x2ad631e869e9567 0x142255bc6c30645 0x14d42be4ab98e16 0x1ece3d9823e9577) (w 0x220a55ec53114c9 0x13f42c042f185e2 0x2b061788736957f 0x10c2561c539151d)) (q (w 0x161c23b84f7089e 0x2a7c51e4ac58b0a 0x23a400d4ac78dc2 0xb6454d48e991be) (w 0x2b2653c83c49537 0xc323e1c7c310f5 0x21ac43d4acb872e 0x2b3e3e1871c959b)))) (q (q (q (w 0x2a8c1744ad185d2 0xc32551c1cb055e 0x2b241864ad38732 0x21da56ac6e50732) (w 0x2b5e1e28a6194c2 0x2b663e088790f45 0x2b6e3d2886b0fc1 0x1f54266876b1035)) (q (w 0x1c4e38986c495bb 0x2b7e38e876b1101 0x134402080bd0035 0x13ec28084bd097e) (w 0x298c4244ae1894a 0x2b963338ae38842 0x1fea40ac86b1029 0x1c243a347fb90d6))) (q (q (w 0x222443587ce95cf 0x2ba639c830d0f9f 0x1ec4575c8630ead 0x9bc3294aed800e) (w 0x942577c5a50b52 0x21ac3d24af186fe 0x130a579c8530f4b 0xde45784af58a16)) (q (w 0x1c575880495e3 0xb341754aeb8842 0x2be643b871a95ef 0xbfa57dc6b30b31) (w 0x1db41434afd85b2 0x1b941cc8a7a850f 0x4ec29685088edb 0x2b4e3728ad294f7)))))) (q (q (q (q (q (w 0xc3257fc3990791 0xb341864b018d6e 0x2c1604580ae9607 0x942583c6e51605) (w 0x166a1bdc37b0706 0xd341db4b098396 0x1d7a1dbc193031a 0xb74067475f8ec2)) (q (w 0xe9c13582508ec3 0xb6451482ff05fa 0x2c3616f86c49617 0x88a541c0e51505) (w 0x942587c5e90396 0x3ac54d4b1185be 0x2c4e37e87189537 0x1b12583c399160d))) (q (q (w 0x17bc2cd4b158e16 0x21d438e4b178396 0x25fc31489869633 0x2c7656b871c9637) (w 0xbb458fca6d0789 0x11bc32384309643 0x2c8e1ec86a50d42 0x9a635282690d3d)) (q (w 0x1952525c6eb1495 0x942592c69f04d2 0x298438d4b278e22 0xda436883cb1653) (w 0x2cb615782269657 0x2be2597c6310e35 0x20ac3fe4af98ec6 0x2cc6345871a8ffb)))) (q (q (q (w 0x22fa3c3c76b0f0d 0x1d5c0034b3381b6 0x18a44ee47578eb2 0x2cd609c818e8eb3) (w 0x2cde4dd86291385 0x1c62389c4ab0e25 0xb6417d4b39887e 0x1eae3b587aa9677)) (q (w 0x1f223eac76b0fa9 0x2bb411f476b8ed6 0x2bb60f18b3a8f93 0x8fa59ec32b15f9) (w 0x1acc2cb47b18f62 0x2d062f789f2967f 0x942402c8050841 0x1c825a1c37d06ee))) (q (q (w 0x215c42a4b4594c2 0x15ac09d850890ab 0xabc5874b478e1e 0x2d2606d88c6961f) (w 0xbf25a5c82f0f45 0x9ac17e4b4d807e 0x1b5c06f82ee969f 0x2cce06f8b3296a3)) (q (w 0x2cea065c0cb05c5 0xcac5144b538656 0x2d5e32585a696ab 0x2d6637280ff0625) (w 0x1a5adc6b50e71 0x2d623a8c7530ea2 0x215c3d34753874a 0x2c9e3128b268f4f))))) (q (q (q (q (w 0x2d460d981b716a1 0xc4a3c0c86b0f01 0x1d225acc6eb072e 0x1ac41854b5d8e12) (w 0x404472430b8626 0x2d7e13983848627 0xc42409ca751025 0x142c25f4a75859a)) (q (w 0xfcc2d44b6181a2 0x2b7e56f87e696c7 0x2b541cc86ad1639 0xda438d4b1d8dfa) (w 0x17bc1124b658da2 0xf642084b678396 0x2da604480b28823 0xbb45b5c6b50e39))) (q (q (w 0x1d8c3e0887716db 0x1f0608088ea8ec7 0x131243bc2bf0165 0x3442614b6f87e6) (w 0x1dc5b34b7185da 0x12a417086c496e7 0x2dde1d5874e96eb 0x1b4443f87c716d9)) (q (w 0x2de644287a090ff 0x4ec0b447cb8f96 0x2df61cb8b0296f7 0x1ce258fcb1f05d5) (w 0x18a438c4b7f873e 0x2e0e25284d09703 0x2e161a983510d89 0x20925c3c39f1455)))) (q (q (q (w 0x2dda412c42114c6 0xa540514a638e22 0x2dde15683ca8147 0xe1e1c382450715) (w 0xe2e39a82f10d1d 0x2e264b084dd12c5 0xc2a5c5ca6905d9 0x276a5c6c3c914f2)) (q (w 0xcac3794b8f89ce 0x2e4e2af857e9723 0x169a5cac4e113d5 0x27225cbc5a908a2) (w 0xf7c2624b9989ce 0x2e765cc89da9737 0x15fa5cfc53311b5 0x12942604ba188de))) (q (q (w 0xdbc0d083ca9747 0x2e9e442882c974b 0x2dfa5d4c1950789 0x1adc2cc4b7f8a9e) (w 0x89a5d6c2ef1757 0x2ec62fa8baf80ee 0x1cd2560cac10d1d 0x4cc3bd4bb38cb2)) (q (w 0x2e9c4414bb58262 0x2e9e17886909107 0x21ac4444bb78e6a 0x90412283b89773) (w 0x17ec2c685ca9777 0x2c004811c977b 0x2f06044816e977f 0x20c25e1c67b04a1))))))) (q (q (q (q (q (q (w 0x156c2674bc5959a 0xb645a68b52978f 0x12ac2aa84ce969b 0x44425684d29793) (w 0x2f3608889ac9797 0x22825e7c6fd143d 0x1d2a5e8c07700e2 0x29dc41c4bd38aca)) (q (w 0x162c31485b70e36 0x18c1914a778d9a 0x150c2be4bd580c2 0x2f6623c868297af) (w 0x2f6e33186650ef5 0x214a5eec58d0b91 0x16dc41e868f10d6 0x1bf432c8a7690a7))) (q (q (w 0x2f7e2a78a2c94ef 0x20c25f0c6b30b69 0x2ee441e483190d6 0x2ede37e8bb69773) (w 0x161241fc857107d 0x157c2c24be38916 0x122c2ad858497cb 0x2fa629b858697cf)) (q (w 0x2fae2aa85270b01 0x1c6a41ccb791071 0x195c3a34b798c52 0x203e40784b697db) (w 0x1bda419c8571065 0x2b344344bef8bf6 0x2b3609c835490d3 0xd601a80370605)))) (q (q (q (w 0x26f201bc13902d1 0x1ca25f8c5f70bc2 0x19644e74bf38c7a 0xa3c5494bf593aa) (w 0x1c6452a86929527 0x2fe601c85a897ef 0x1a5fdc44b0b0d 0x1bf45fb475f8ebe)) (q (w 0x2ff62ae84d497ef 0x2dfa5ffc09b0325 0xd141dc4c018dc6 0x2a761d78a9c9807) (w 0xbfa602c24b0711 0x120c2c24c0783ce 0x302e14b831e9813 0xb6451482930645))) (q (q (w 0xf1c54f873c981b 0x30341284c0f8cb2 0x189c3514c118e1a 0x30562c585b69827) (w 0x305e5148c0d1805 0x13425a7cb4f05fd 0xe7c6074c198aba 0xe341924c0f8a9e)) (q (w 0x19643474c1b83e2 0x307e32b874e983b 0x308615782ad115d 0x1f9a611c3490d89) (w 0x223c1e387e78fd2 0x30962438692878f 0x5ba613ca9d1451 0x2c2c60b4c298076))))) (q (q (q (q (w 0x30ae16c82fd181a 0x2712616c6fd0e39 0x17c18f4c2f89c2 0x20f6435883c9863) (w 0x171a435c531097d 0x167c3934c338b1a 0x2dfe37e8b7e986b 0x30de4c5836f1181)) (q (w 0x1d343a58675164d 0x280c1b788ce9873 0x271c1b788c69877 0xc3c1c6874a987b) (w 0x2a8261fc6b50df6 0x270a620cb7f073e 0x16aa621c5f70be6 0x311e3938c458d76))) (q (q (w 0x2c9c12883ab0e95 0x312e2a78a2a9893 0x313601d826d03d5 0x3132051c05b0145) (w 0x6fc1714c4d8376 0x1c56312871485c7 0x1a02342c6210d09 0xf6420946818c42)) (q (w 0x163e1ee858e8827 0xfd2257c3db095d 0xf5c1fb43f587ae 0xfe61eb83f887ef) (w 0x86210bc1bd042d 0x18843414219837a 0x194630f86508d07 0x1952329c61f0ca5)))) (q (q (q (w 0x6ec0f546558c3e 0x7a60dd81e883d7 0x7ba0f6c1bb03d9 0xd4406541ef8376) (w 0xd460dd8a928197 0x18ea549c62117b1 0x185c31c463b8c2e 0x18de30b86368c73)) (q (w 0x812100c1b50401 0x6d41014205836a 0xb5e0db82d68407 0x74a203c3d1080d) (w 0x186433441d38366 0xfae1e783ea8cd3 0x199a335c6190cd5 0x6cc0ea46678c32))) (q (q (w 0x29f63658a7c83ab 0x28f25a6c32b1699 0x1b6439c4bd98dc2 0x29ce3728a72989f) (w 0x2d6258bc6d5162d 0x1b8c5bf4b598212 0x312e3718c4a96ff 0x2b123b2c6e50ec9)) (q (w 0x91c5914ac587ae 0x29de2e88a769647 0x2ba2520c42f1481 0x10bc5704ae98dca) (w 0x303e3738c0e95c3 0x2f6a620c6e31881 0x1abc61f4bdb8c32 0x2c2e6068b0a987f)))))) (q (q (q (q (q (w 0x1a3adc75b000d 0x1d9c01840078eaa 0x2ee3bc80ba8063 0x8fa3aac7ad047d) (w 0x1edc131423f8f5e 0xa2e3dc828a84c7 0xd0a16bc7bd05ad 0x1f641a147678fae)) (q (w 0x1de640084208687 0x10823d6c8030841 0x202421047af900e 0x13d640e84f48843) (w 0x1ae23dbc85d0d71 0x217c35c47b990c2 0x1e4e44287928d73 0x98a3b3c8850ecd))) (q (q (w 0x21e41a1426390f2 0x13d643c84f48687 0x1dca3dbc8790f6d 0x215c018477390ae) (w 0xa2e42b828a8063 0x1e123bac82b0ee9 0x20ac3ca47859056 0x2ee41580ba8f2b)) (q (w 0x1d523bbc7e90eed 0x21c43bc475590e2 0x1e43980068ef3 0x1eb211fc873047d) (w 0x218c3cc47ad90e6 0x1e7e431879e8f33 0x1fca3dec8630fd9 0x218c16b47d790c6)))) (q (q (q (w 0x1dbe414876e85af 0x1fba3c4c8290f11 0x20a43fa47d99052 0x1fb641488208fd3) (w 0x1eba3adc8290eb5 0x1f6c3c547af9052 0x10a6214801a8f17 0x6a1edc3db0035)) (q (w 0x269400d43d787ae 0xf361e6801a8fb7 0x6a1ecc3d90035 0x109400d43dd87ba) (w 0x10be217801a884b 0x6a3f7c9410035 0x264400d47f3933a 0x20064ca801a8feb))) (q (q (w 0x6a401c9b10035 0x26a400d4807936a 0x20764cc801a9013 0x6a410c9770035) (w 0x257400d48299342 0x215e44f801a9057 0x10c200dc8c50035 0x243c21840198032)) (q (w 0x3e007843090bb 0x217200ac0150861 0x7042c744319252 0x32e0df80ca8b1f) (w 0xf323edc9270fb5 0x7041ee43cd921a 0x1fbe48187ee87bb 0x1fd23f9c91f0fe5))))) (q (q (q (q (w 0x245c400485d9226 0x200e49a88029003 0x2022403c939100d 0x246c40e4809925a) (w 0x20864858820903b 0x20aa414c9231051 0x225442b482b920e 0x6e45d801a90af)) (q (w 0x290242fc6e114ed 0x72c5d64861884e 0x1c8431385aa90c7 0x1314260850b0d82) (w 0x21ce55583ca90e3 0xbaa43cc1cb0b39 0x2ab2442c1cb151a 0xda446c4895873e))) (q (q (w 0x17b44dd489f86ce 0xb3c3e448c58bee 0xbb40e4890b85a2 0x20bc442490f85d2) (w 0x26b2442c6d5152a 0x283400780150032 0xf2c3b187de9253 0x38436b83670a2e)) (q (w 0x20c45d582ea9283 0x1c6c440887b0ed6 0x1b440e585e90c52 0x25de3668b7892bb) (w 0x524c8c7d5061d 0x1caa4cac5570ac2 0x2676328899984e6 0x12fc26284510d7a)))) (q (q (q (w 0x292a4d0c531148e 0xe2417e49a5874a 0x26a635f8711169e 0xb343778a8905d9) (w 0x26d654e83209363 0x21ca520caa90789 0x29043774a7786ce 0x3092544c39f1483)) (q (w 0x26da546c2b30c52 0x1dea554c4db09be 0x166c30b8259087e 0xa6c1da4aab8b32) (w 0x2de63848ae70e96 0x2eb64b6865912cd 0x30961cf83971319 0xbfa556c2b31559))) (q (q (w 0x17c44dd4c5183b6 0x17ac4bc4c538bca 0x17ac4db4c5592fe 0xdbc45f4c57939a) (w 0x26743934c5986d2 0x1b1c36489f6933b 0x3176245857c98b7 0xe5c4bc4c5f8ac2)) (q (w 0x11444ce4c6191d6 0x2bcc3494c63897a 0x1f14419859895e7 0x17a44ae82eb0d66) (w 0x319631481cb0daa 0x3192633c3df0985 0x29ca4aec95d0d6a 0xfc17d4c658e0a)))))))) (q (q (q (q (q (q (q (w 0x31ae3f583ea98d3 0x28ec2cc86b30e31 0x2baa636c6cd105e 0x1f22575c49f093a) (w 0x1d2a637c1f503f6 0x3ec3ab4c718e12 0x31d6072880098e7 0x2b3263bc1f91829)) (q (w 0x3fc5224acd85b6 0xabc1e54c79874a 0x185c30c868e98f7 0x6d40d9822298fb) (w 0x15a42558a7a98ff 0x43c0674a7b8e16 0x39409b82dd095a 0x1ebc422863a819f))) (q (q (w 0x320e16a830e9903 0x17a44fa4c8581f6 0x15c46384c878be6 0x165c3138a709913) (w 0xf3c1ea899b1366 0x323622a86509917 0x7aa647c14702c9 0x114c0474c9184ca)) (q (w 0x324e0fc85b8811f 0x3bc25f4c958b16 0x326622a872a992f 0x1d6a64dc0f1097d) (w 0x1ad41864c9d81a6 0x3c00a8806993f 0x19642da4ca1942a 0x2b2652c58b1947)))) (q (q (q (w 0x2472653c0950112 0x6cc0dc8ca98b32 0x31ce0818c729957 0xc3a57ac0d115e9) (w 0x293c3be4cad81fe 0x29165278a44995f 0x26bc658c6290b2d 0x32ce1e783d51336)) (q (w 0x185c30e871b141d 0x32de37e8976996b 0xfda65cc0d1097d 0x5bc2618453007a) (w 0x187438c4cbb81de 0x32fe380871c997b 0x4544d6436386c6 0x4645e64cc1821e))) (q (q (w 0x330e2528c96979b 0x331613e827f0e6d 0xc0c18082d90669 0x332608b84d2998f) (w 0x185c3bc88430c71 0x333612c86389997 0x1662667c3b118e1 0x185c65e4cd18c36)) (q (w 0x334e12b8720997b 0x1c6266ac35d197d 0x335e3198435167e 0x3052026c04d0b71) (w 0x21b266cc27f04f6 0x12c0264cdb9066 0x33761c6830c809b 0x165a66fc66d0d49))))) (q (q (q (q (w 0x1dc1124ce18b16 0x339625284c299c7 0xf12668c61719a1 0x2cfc38d4ce78726) (w 0x33ae02183d699d3 0x33b61ae83910789 0x334a677c211064d 0x1b41144cd384b2)) (q (w 0x3c44014cf1839a 0x1e0c3d3822699e7 0x33ae0dd8cea99eb 0x135267bc117064d) (w 0x165a67cc3fb0a8a 0x1cda67dc6170c36 0x19cc5734cfd8e0a 0xdfc3228a7099ff))) (q (q (w 0x27424780b29a03 0x1ebc42286369a07 0x341e42686669a0b 0x1eca673c35d19cd) (w 0x1722684c29f054a 0x2072685c6710422 0x278c00c800f002a 0xf2456d82269a1b)) (q (w 0x344635d874e9a1f 0xf12689cbcd09a1 0x1abc39d4d158fce 0xf2454f873b8e7a) (w 0x291651c8a448e7b 0x89a68bc6e918ed 0x293c39c48399072 0x346e0fc82249a33)))) (q (q (q (w 0x1c6468ecbc50b2d 0x10d63668633086a 0x175c63b84670b71 0x31de0fc86e90b16) (w 0x3dc68fc3fb09a9 0x130422783f69a43 0x2c0748d23897e 0x2b5e56b8c2c9a4b)) (q (w 0x1c343944d278732 0x2b9c14d8c489a53 0x7aa680cd0118e2 0x34ae1958b3b169a) (w 0x134426780610235 0x305c5dd8d2a9a5b 0x3c1fb4c1796aa 0x12fc260844f1a57))) (q (q (w 0x34c63ea88409a5f 0x1e82699cb290789 0x2b6c1e04287850e 0x285400c8ca09a6b) (w 0x34de37287369943 0x1cea69cc5ff0de1 0xe0454c4d3b911e 0x7e441c85b89a7b)) (q (w 0x34fe2eb858b0dd2 0x2d026a0c7850255 0x6040574b418bea 0x1e0409541898312) (w 0x3d60af80f49a87 0x6a0afc40f09a5 0x324a6a2c0ef01e2 0xae40594d478dd2)))))) (q (q (q (q (q (w 0x1f7451c830e9a93 0x29163728a449a97 0xf2a6a6c0e907b1 0x2d161b68631168a) (w 0x35126a7ca610795 0x2c542184d4581d2 0x35461ee83d9037e 0x163a6a9c3991489)) (q (w 0x7e45c64d558c46 0x35660fc8d0e9aaf 0x1a02634cc6905f9 0x31c45738d5b8536) (w 0x326664c8a709abb 0xf226afc0f70615 0x1a3a563c6fd158e 0x21542cc8c15043a))) (q (q (w 0x358e25683da9ac3 0x2c926b2c6fd0e69 0x14ec5264b258ce6 0x26c0594d678c86) (w 0x2d0c17e4d698572 0xe7c39e4d6b81de 0x313436183009adb 0x35c607f88ee9adf)) (q (w 0x165a6b9c4730d05 0x35d636683e10c66 0x35de07f8397061d 0x101a6bcc45107ed) (w 0xe5c0bc4d7b809e 0x7f4186417981fe 0xc426bec6e9072a 0x1ec43ad8c7303fe)))) (q (q (q (w 0x117c2da4d7f8f66 0xcc0594d8188c6 0x159c2674033816a 0x3fc1cb830a9b07) (w 0x35fe3748d7e9b0b 0x17046c3c4790825 0x2f400783d89b13 0x12f4260852f0a46)) (q (w 0x1edc4434d8b80c2 0x196437e838a9b1b 0x1bf4560438b8dc2 0x15146274ac18c52) (w 0x363e2bb872a989f 0x1c9a6c8c5310989 0x167c4ce4d938c7a 0x365e3148ce89b2b))) (q (q (w 0x365a6cccd890e8d 0x1c826cbc6d506d2 0x1b541b486291a3a 0x110622081509a3b) (w 0x366e23c85c10d01 0x367626884770825 0x16d26cfc4ad09a6 0x1cea1fec65b07fa)) (q (w 0x168c0f54da18cb2 0x2f143904da38086 0x19040f185a69b4b 0x36a63148bf69b4f) (w 0x1bca6d5c58d0b4d 0x16342d246f38c0a 0xa6c6054dad8bf6 0x36be25284d29817))))) (q (q (q (q (w 0x36c607880e90fdd 0x30c616c8c3116a9 0x2eca6d9c05f0431 0x1b346584bb38dc2) (w 0xbc43464cb18b16 0x36d625284bc85e3 0x8626dbc4830d21 0x14c43974db9851a)) (q (w 0x36f65dc87369b77 0x36ba576c37d15d9 0x157c60b4dbf8232 0xb645ea811909aa) (w 0x162c2e88598982f 0xdb466983ca9b83 0x6d40db830c99a7 0x37162c686c49b87))) (q (q (w 0x264c54580411b15 0x268c486898f09ce 0x133c1e684fd0856 0x371e282850309a2) (w 0x371a4aec36912b9 0x140c28284d1018a 0x12f402084be9b8f 0x372e273898e9b93)) (q (w 0x180c2094dcd9326 0x3746270898e9b9f 0xe5c1e44dd3932e 0x153c3b284cc9bab) (w 0x1d966e38dd28a9f 0x21d41e18b310e6d 0x1edc42d87df110e 0xf541e982cd06d2)))) (q (q (q (w 0x230a598c3990dfa 0x336c2cb4dc786ce 0x125c2c14cdb8dde 0x3766275898e9baf) (w 0x1d1a050c0a10325 0xfcc6954ddb8cda 0xda442d8b189bbb 0x2c661ea83d3059a)) (q (w 0x153a5d0c55b1741 0x153e08483d307a2 0x1d326efc4df131d 0x378e3398de18ac2) (w 0x379600c800f0799 0x11d40c94de78916 0x37ae07082ec9bd3 0x1bf43db88670ddd))) (q (q (w 0xf541e88c928f6f 0x379e2488de69927 0x1d32050c5630141 0x15cc3a64ded8aca) (w 0x14fc39645738ce6 0x2fc07683cc9bdf 0x206e4c8881a9be3 0x36442b1844b1bb9)) (q (w 0x6a46f885810b0e 0x1c9c1a38147028a 0x14c46e486bd0e56 0x2c224c8c3cd1346) (w 0x26ca584c3d5079e 0x1bec384885b0dca 0x2f4a6eec3d507a6 0x37326f9c7090766))))))) (q (q (q (q (q (q (w 0x16124c8c7651322 0x1dac41b4df5891a 0x134423b84d29bef 0x3344d180191bf3) (w 0x14d43954dfb818a 0x158c6fa4dfb9bf6 0xbb43c7814e9bfb 0x14c426e89928f1f)) (q (w 0x37ee6fd89970e56 0x37fe26e886b1325 0x165a700c0bf019a 0x266c39c86d31106) (w 0x1cbc4c986270c92 0x173c00c85351516 0x134437885450ab6 0xf3c4d18e01132e))) (q (q (w 0x31406680bf07aa 0x220e4d983990dca 0x32b2700c53b1515 0x1c244414e03859a) (w 0xbb2441cdfb0df6 0xf4c36b80e1101e 0x13cc0a1480f879e 0x5dc3ca87c69bf7)) (q (w 0xe5c07f819d1462 0x4dc1c088e712b6 0x6470089931bf6 0x1344269854508ee) (w 0x33405f812d1346 0x37ee1a38357018a 0x2fc6fd8dff132d 0x25d44c88883019a)))) (q (q (q (w 0x220e6ec89ab0eca 0x1b441ba80d90f1d 0x113c260478f859a 0x178c6494991897e) (w 0x352c1e24dfb8dd2 0x37fe15683c89a97 0x379a702c6570b69 0xd343a54de79346)) (q (w 0x1bf45394e0786a6 0x142c6f3857c9c13 0x1b445988b19134e 0x2b7258cc6fd0dca) (w 0xe5c0848a4b0dd6 0x15942ae88e7132e 0x292e2a283d307a2 0x1b9437e8d8d1c11))) (q (q (w 0xf4c2a28a4b1366 0x363636882cd07aa 0x19645ec8bb90b69 0x32ca705c3d507a2) (w 0x2fbc706c99b0d9a 0x26bc37e8e0b133e 0x38466c6895a9c1f 0x239c270855f132d)) (q (w 0x7e442087d50ea6 0x182c4c7893f1926 0x222c7044e138dca 0xcbc7084e15907e) (w 0x1b9470a8c93127e 0x384670986f90a8a 0x3844709cd39133d 0x385627089969c23))))) (q (q (q (q (w 0xdbc58e81f91c25 0x1e3c4ad832f127e 0x6540ab850b1186 0x55e09685850afa) (w 0x1e3e6f38e110dea 0x264c4cb8df11515 0x20da6f8c4e709c2 0xdbc70783c50fce)) (q (w 0x26bc37281a10732 0x37c66f888c31c27 0x14cc70bc4e71325 0x263c6f88e131186) (w 0x384e2fd86f09be3 0xf2420e81951811 0x20dc41a87e70ffa 0x263c36680771966))) (q (q (w 0xf4437885fb1336 0x1ff615789af079e 0x256c4cf832f127e 0x37c41cc8b191c16) (w 0x1bf43b2878f134e 0x26ac44186e5135e 0x133241ac9751bb2 0x157c4cb8b19820a)) (q (w 0xabc1e4819d11ce 0xcbc3f38815127e 0x38244ad888f1112 0xf4c1e883991b1a) (w 0x20562a289af0dca 0x3824443882f1c1d 0x205437289af0732 0x1e3c4d388350a8a)))) (q (q (q (w 0x25d46ec89ab0eca 0x2c623c7c883135e 0x380a41ac3d307a2 0x173c3784883874a) (w 0x37644d5878f1633 0x16d437d8bec8f1f 0xf4c1e88ab110b6 0xcc437a4bed87aa)) (q (w 0x2fb44168cb30c12 0x265c2ae85cf0dd2 0xb344d786d11ba2 0x2a2a604c97512b6) (w 0x264c4618df18a66 0x383e06880df01b2 0xf340a285331b91 0x37342528c19018a))) (q (q (w 0x26cc6e9855d1c0e 0x20e21e6c7650f1e 0x267c1578c9303f2 0x173c30285fb134e) (w 0x1e3e0d585848ecb 0x22746c2849711ce 0x183442082ad0faa 0x16bc64981f91a7e)) (q (w 0x266c10d85cf07a2 0x133c25289929073 0x20e44cf840f1b96 0x372e2ae80770eca) (w 0x263a70cc4ab028d 0x372e1e689751b96 0x386e267806109a1 0x55c248848b0029)))))) (q (q (q (q (q (w 0x1ff44cf41579346 0x173c47383a51c16 0x267a3fec9af0dfa 0x13541cc8e0b081e) (w 0x55c4d387fd022a 0x173c70d84ab0dea 0x1bd20abc9af0dfa 0x55c70889a7102a)) (q (w 0x267a0abc9af0b9e 0x55c4d947fd8bf6 0x55e4ba83cd1b96 0x2e142818571028d) (w 0x385c00884a51c36 0x20b45588ca51366 0x163c4d386cd1966 0x182c4cd898f133e))) (q (q (w 0x55c49f86090c06 0x173c1e689a307a2 0x157c0a34157935e 0x140c008858f170a) (w 0x268c1e684a51c36 0x24fc03b87648b1f 0x263c4ba858f0c12 0x12f422886508b1f)) (q (w 0xd1c1a9853f1bde 0x6140a38141048a 0x103c2ff85fb09a6 0x129470d85030b1e) (w 0x37340ab83cd0022 0x45420584d48283 0x6162528e1a82af 0x382a1a9cbed1365)))) (q (q (q (w 0x1e543e9440b8bba 0x3fc6bb839702ee 0x5060a086f08b1f 0x169a3b2c11509ad) (w 0xfd42d448158c7a 0x382e02f84d29b97 0x45470d8e071c31 0x26cc2078bfd0aba)) (q (w 0x50437486e5133e 0x5061e6801112ea 0x1602708c6d11661 0x5046e94e198352) (w 0x374e1cc830e8283 0x20cc6594e1d859a 0x388617a85a69c3f 0x1bc2711c6050de1))) (q (q (w 0x38965238d910b3e 0x389e31e864307ed 0x1d2a714c60b0de1 0x2b4a715c7471ab6) (w 0x1ad4716c8410faa 0xf4432c840b0b7a 0x24fc1cc81f907aa 0xb3436882ec8817)) (q (w 0x38be1b382ec8b7b 0x26aa718c0910325 0x264a6efc1411bbe 0x38ce4cb84e9030a) (w 0x38ca71ac6bd1c35 0xf340a089ab1bbe 0x1ad44468a72879b 0xe5c0bb858f0f2a))))) (q (q (q (q (w 0x239c4d980ff033a 0xf342a2855f0aba 0x5044d586df025a 0x4b66ef899712ea) (w 0xf120a0cbfb0e5d 0x163e1b783cd8342 0x2afa446c2cd05d9 0x6741e24a738a06)) (q (w 0x2fee00a8de6957f 0x12fa6efc55d0af9 0x546f24de78952 0x34a631e8d289bcb) (w 0x2fee24589a317f5 0x1a8a6f2c9a31bc9 0x155455c4e33851e 0x15542ad8de49c6f))) (q (q (w 0x38ee1cc83c29c73 0x38f62ab870f0a11 0x2f1a71fce1b07b1 0x1eda720c409094a) (w 0x203a3dbc3d507a6 0x14dc4d788c306ea 0x2692407c50b0a6a 0x1c9a4d2c10915ba)) (q (w 0x112c56ec4bd0d7a 0x129c55c4e43888e 0x265a55cce431bca 0x1b947084e4589b2) (w 0x1f4441f8ca49c23 0x380c4cf899b134e 0x173c30186090c16 0xf442af86f111ce)))) (q (q (q (w 0x292c4d983990dca 0x20d4082881a9c07 0x380c198481b859a 0xe6440d89970dea) (w 0xb9452589b30dca 0x15144ba8dd91356 0x292e29a857d1037 0x203e297880f1325)) (q (w 0x26bc4078d8d0af9 0x203e4ba82cd1496 0x26bc0958caf1c11 0x11444c7872f00ee) (w 0x129406882f7097a 0x14bc197893f1516 0x6744c784e71326 0x1bd447389b301fe))) (q (q (w 0x37444cb855f0aba 0xdb45974a4b8a8a 0x14dc0d4857e965f 0x263c6fd899e995f) (w 0x31ec4d34d8d8bfe 0xcbc49f836f1b1a 0x1f9c55886f50de2 0x36c25b8811101a)) (q (w 0x264c4d788c30d9e 0x14bc29a8537032a 0x292c2be85850a16 0xf3c1e9880f12b6) (w 0x36e6ec89ab12ea 0x1ad43578bed133d 0x30b438e85fb1366 0x12de38b85cf1966))))))))) (q (q (q (q (q (q (q (q (w 0x1b3464987fd1335 0x20bc51d84b70d52 0x2ac41b783cb0fbe 0x385a25bc2af0b9e) (w 0x142c25b89af0a62 0x12de0d0898f0afa 0x12dc46185331b99 0x13844cb8e390afa)) (q (w 0x37644d58975131e 0x32941a944b781b6 0x1b5440d86e906a7 0x256c4cf899b059a) (w 0x24fc19786030c12 0x25d41e886f5096e 0x173c5588dd91356 0x12de6ec89ab0de2))) (q (q (w 0x102a3fec1051ba5 0x26aa406c95b065e 0x1e3a407cdd90de2 0x227447388118aca) (w 0x89c3ea80711b0a 0x7e464982af1082 0x230e374832f127e 0x1bd4461821b0661)) (q (w 0x12dc3d0880f0b9e 0x292e4ba8dd91356 0x14c41ab8a311325 0x1c2436a899d1916) (w 0x24fc3048c091336 0x1bd4461895b1496 0x1a1c06d89751366 0x203c2e787bf0f42)))) (q (q (q (w 0x37644d584b7105a 0xbb429c8dc69187 0x1b54707857d1966 0x1ff44cd89971036) (w 0x12dc41687bf0c12 0x21043ea8dd91356 0x173c46186590b6a 0xf5437483d1101e)) (q (w 0x230c2058975059a 0x26ac40689750dd2 0x230c4ba86e91bb2 0xacc24386908817) (w 0x26ac20586f48ffb 0x46c268440b9bb2 0x6142528d250356 0x139c2438993113a))) (q (q (w 0x38e403b8585083a 0x2c5c4ad84e1132e 0x180c4c7899b127e 0x173c205899f0bf6) (w 0x12dc3fb882d101e 0x26ac1ea83cf07a2 0x239a205c0db1bb2 0x156425bc9b3134a)) (q (w 0x15141e983d10aae 0x158c2b084b6901b 0xf4c1e8880d1bca 0x12de71c89970a8a) (w 0x205c41f8d8d0de1 0x256c197893f106a 0x151471c8997096e 0x1dc4c744b78dd2))))) (q (q (q (q (w 0x1bc437486051072 0x2c5a40bc32f127e 0x266c49f8dfb1566 0x203c302860b131e) (w 0xf3c25b881712b6 0x269c69c899f07aa 0x37644d580db0816 0x37644d586f512ea)) (q (w 0x102e139865281b7 0x142225bc5231c2d 0x265c4c984ab15c2 0x4b448684e109ce) (w 0x12ac70d44b7896e 0x263c25b8e15101f 0x267c5de8e0c896f 0x2ac41138dfb03e2))) (q (q (w 0x1fe43fb87ab105e 0xac403a841d0ffe 0x269c4c7889d0bea 0x37945fd848d08de) (w 0x1c5c24183cf07a2 0x37644d580db096e 0x133c72244b792ea 0x7c44cf85cd0d82)) (q (w 0x1eac55882271bf6 0x1d420e87ff0fee 0x269c4c7889d0562 0x2fec246847308de) (w 0x14c429289931bca 0x173c24183cf07a2 0x1aec4ce48178de2 0x7c44cf8bbd0b9a)))) (q (q (q (w 0x1eac55882271bf6 0x1d420e87ff0fee 0x269c4c7889d0562 0x2fec246847308de) (w 0x120c1e783d11bca 0x264c26e8996906b 0x1c2c2848ab90956 0x173c40b88350856)) (q (w 0x36c09689750de2 0x37644d584b7135e 0x239c1d2854e825b 0x1bac2ab85591366) (w 0x38e423889971bca 0x4b606d8975025a 0x1bac197880d12b5 0x12de71c89970dea))) (q (q (w 0x153e6ec8e291355 0x2cc44d785251339 0x269c2158e2b1366 0x266c36a899f0dd2) (w 0x1c2c70f86b8901b 0x1ba436a880d0df6 0x180c304899f1336 0x256c16686f10b9e)) (q (w 0x269c1ea83d3065e 0x37644d584b70a9e 0x1bd4096893f12ea 0x1bda1e9cdd91356) (w 0x2ac41a944b78c06 0x1b54039841d0fee 0xf44197895b059a 0x18244cd85cf079e)))))) (q (q (q (q (q (w 0xd4e301899f0dd2 0x22742a7c6f10dea 0x11c424689a7131e 0x25d41e98de517f6) (w 0x36c2418dd91356 0x256a096c12d127e 0x26ac37a832f1036 0xc2452243d39bb2)) (q (w 0x26cc3698ddd060e 0x390c4cd87091326 0x111c2248c470e4e 0x38344d743078896) (w 0x267c6d683070613 0x8a41138dfb0386 0x1fdc3d5882f1562 0xac420e87ff0ff2))) (q (q (w 0xf4c49f85f500ea 0x25d41e783d10a8a 0x111c2418dd91356 0x12444d3898f0896) (w 0x36c0968493113a 0x10743fd87e0860f 0x24fc15780750796 0x1bd437885cf06a6)) (q (w 0xf3c1e8872f06ae 0x267a1a9c581032a 0x2ac41848dfb1b5a 0x10743fc87f7105e) (w 0xc261e783d100ea 0xc221e7c54f134d 0xd4c1e7893f0bea 0x37644d58975060e)))) (q (q (q (w 0x112c22384490906 0x227424889a7131e 0x36e06d812d0926 0x1a42096c6d51611) (w 0xda43904307855e 0xd4e1b482ea8613 0x34ea1e7ca9505d5 0x1b346d243d38faa)) (q (w 0x19dc350454f8c52 0x1fde10d860e8d73 0x133a3fcc6730d49 0x12ac26847ff8826) (w 0x205e1568228901b 0x12f240dc52f0979 0x14c452648358a62 0x230e10683229073))) (q (q (w 0x33fa49fc55d0e8d 0xf4465149758ac2 0x1e7c10243d187aa 0x26961d8832687ab) (w 0x271c4f484d913b1 0x108c2458b24935f 0x3c00c8800948b 0x2b32525c9d3002a)) (q (w 0x103c6b14ab38756 0x59a55cc4d509a2 0x1082566c5370116 0x7a2570c44309da) (w 0x169c2d2826b0086 0x18f453f87270d76 0x16e414282009613 0x176c1fe4b258b6a))))) (q (q (q (q (w 0x1ab4354830e87fb 0x12a407487609663 0x14942558e36977b 0x5161a6814497db) (w 0xd362ef85f113fd 0x9425fdca9d16b9 0x1cac3938273068a 0x242e48582ec9813)) (q (w 0xd4a623c4ab1b05 0x20a1a9c1b3036e 0x1b441a94083888a 0x1f745278c0086a7) (w 0x13844884c018d56 0x324e19586f49917 0x18a463f8b4b1955 0x240448e82af0d9a))) (q (q (w 0x2d2e2e786030bf6 0x338a651c6590b6d 0x3142659c1b3036a 0x4645404c5181e2) (w 0x338e27589109503 0x33fe1b781991481 0x166a69dccb31221 0x358e0dc81b307c6)) (q (w 0x24ba69dc5cf1a75 0x8445ee4d8399c6 0x3636157892a97bb 0xbfa6d2cc931b05) (w 0x79c1fa4dad8d86 0x338c58c892e9b8f 0x192c3548ca89b9b 0xe345388dc30c4e)))) (q (q (q (w 0x37cc6388af11892 0x2b4c46e89370aca 0x24940d881b71b0a 0x28e43d1882f0372) (w 0x244403b82250f42 0x24240d981b51b9a 0xcbc37a41b19b4a 0x338c49781b11202)) (q (w 0x24960f18b568363 0x24be11280771221 0x322219ac21b0669 0x2b2c6e188dd071a) (w 0x41448c81b7036a 0x6d45698311126e 0xcbc25b48dd836e 0x17fc5a5892a896f))) (q (q (w 0x1ba44908acb8de2 0x6c44998da51212 0x6c456589329697 0x24dc1fd8bfc8363) (w 0xc4456985b901ee 0x6dc0da8a391562 0x1e844974acb8372 0x248437885cf1596)) (q (w 0x24240d981b50362 0xcbc4808b4b1b4a 0x24be3e787368363 0xfd2565c6090ded) (w 0x6c437a4c8988a2 0x1e9c69d86f08363 0x41418887d11953 0x6d437a832f1202))))))) (q (q (q (q (q (q (w 0x2d2c6d28909036e 0x328a0d8c1b11232 0x360a5a5c1b9036a 0x11e420841b18362) (w 0x24aa671c5c91947 0x182c48e8cab0c52 0x241436885cf0c12 0xd4c4824cab8362)) (q (w 0x17cc3774d3b8362 0x24dc5a589209b4b 0x370e19686f69697 0x1942552c3571549) (w 0x247213ac45904ea 0x241222cc9111ac6 0x31fa6b1c1b116a2 0x14fc45c4d8d9b1a))) (q (q (w 0x37361ab83670e56 0x2e6a6e8c6bd0985 0x37344824b9b81a2 0x11c42c34dcd8362) (w 0x173c30284589ba7 0x1b5c3e288330de2 0x24145a881b1120a 0x220438e4b518362)) (q (w 0x1e9c6594dd98dfa 0x2a4445c4cb38f8a 0xbbc499836701a2 0x1b54659835305d6) (w 0x173c302891d1222 0x24140d981b70de2 0x2d4448a84a50362 0x24021a9cc8b1232)))) (q (q (q (w 0x13021a9c3531c52 0x22e25a8c3df01a2 0x34406c84bf0a66 0x246425281b1120a) (w 0x17ec5a548b99916 0x1b546e6891d0e12 0x22e417782e90d52 0x24cc0d981b70de2)) (q (w 0x31fc3d08ab11a76 0x24ac15781b1120a 0x17d448848b986a6 0xd4c49588b91223) (w 0x1e9c1a98d8c9173 0x24ac48888b90f8a 0x15140c248b986a6 0x34ec6fb8caa9223))) (q (q (w 0x1f346e683ce9697 0x2d2c49988dd0e12 0x1bd419689090dd2 0x180c49081b3036e) (w 0x1bc4304891d0daa 0x6c448288b91202 0x24cc1ef8834836f 0x20ec4178cab0b36)) (q (w 0x24dc32c86e10b6e 0x247449086d5036e 0x2c6437886090c06 0x6cc0da88b91202) (w 0x24ac0d889050372 0x322c48c84a506a6 0x6d665487c48367 0x1b5c2e7860908b1))))) (q (q (q (q (w 0x6c448281b3122a 0x20cc0da89010de2 0x358c48a41b18f8a 0x1a120d8c1b10366) (w 0x6ce35086a708e6 0xfd20dac49717c9 0x191439741b78086 0x190c24886a68373)) (q (w 0xf3e29f8a8a86a7 0x21aa0a0c5350281 0x6c46c14459894a 0x1a865dc8bb28363) (w 0x390a45cc32b1861 0x6b456648dd8892 0xf4637083d09203 0x2182482c61715c1))) (q (q (w 0x174465248618a52 0x21e636a88789213 0x26a248ac5e71519 0x6740bc49198e12) (w 0x24760088d9e82f3 0x2912490c7091931 0x1b7c4d8492b885a 0x24de30b8c809267)) (q (w 0x1eda21ac4370869 0x1b2c53b47b78db2 0x26c636c8a889353 0x2252431c6d510c5) (w 0x1b3467448958db2 0x29de3668cd6948b 0xb22544c2ab1689 0x345a163c2c70482)))) (q (q (q (w 0x1b8448442c98bae 0x2a362548d249213 0x1eda499c6cb1265 0x181458447b78d8e) (w 0x29de21b8a76959b 0x3d2570c32b182d 0x166a07ac0090022 0x2c262c581cb0daa)) (q (w 0x2c660d880d71939 0x14fc0778819151d 0x9d613a816e9033 0xce405c804d0f91) (w 0x88c17782eb04fa 0x1eac3b58b030622 0x7e437482cd0faa 0x95c17547c98362))) (q (q (w 0x1eac3b587c90446 0x88a3e4c1f9059a 0x175c66c8289050e 0xa1e16481f90dd2) (w 0xb402680b90eb5 0x28e4177859b0622 0x1e8c3d08a95105e 0xc1406d82cd0daa)) (q (w 0x175c0e586e90b16 0xbba016c1b103f2 0xb343b587c9003e 0x1ee200fc30501b6) (w 0x1d6c1f586ff093e 0x106421f868b199a 0x166c2cc8aab0046 0x88c024801f106e)))))) (q (q (q (q (q (w 0x1f64421802d044a 0x36c36a87b30eaa 0x175c2dc8c77060a 0xa1c2c586e903f2) (w 0xb2430c81cb059a 0x128c3dc402d8362 0x2bac3dc42878e0e 0x332c3de870107d6)) (q (w 0x128e0d8843f100a 0x1ee43a8849d18d5 0xb42518707050e 0x106421f868b04b2) (w 0x7c41b859b0b32 0x31dc18280db0daa 0x12411182c90c32 0x7e42eb85b9044a))) (q (q (w 0x7e0d8858b0dd2 0x1cba016cd550d89 0x182c6e1428788a2 0xbbc6fb859a8833) (w 0x182411b449d8daa 0x128e58085b6846f 0xfda383c27f04fa 0x1b122d1c0430b46)) (q (w 0xdfc39747518e12 0x11c10047b98c8a 0x1f2631585968f7b 0x12fc547c0f11a99) (w 0x1b6436f898c9557 0x27cc2f589c295d7 0x1b7c4be4b0198a6 0x19ec3a74b458dba)))) (q (q (q (w 0x262437589e69697 0x2bec4bb4b45968a 0x17343108bc295f7 0x305e6e985809787) (w 0x135a618c5390e59 0x14dc2c14c7f8aba 0x18c26a4c818922 0x297c3774c8b80be)) (q (w 0x157c0878ab894bf 0x1cea64cc0170016 0x18b43bd4ba7974e 0x6c42cd8599087e) (w 0xe94084830a887f 0x1c0c2a38734993b 0x32a60d5818c994b 0x6c42a3854d0ef5))) (q (q (w 0x22043f383c29957 0x28be1678a2e9967 0x332e249848d001d 0x2ed2666c6c10985) (w 0x6c45ed4bb58362 0x243e0d8890e97b7 0x1a637c1b118dd 0x6c43af40078362)) (q (w 0x1d5e0d887568ebf 0x1eca3adc1b10eb5 0x6c43da47b38362 0x1ec60d887b08f6b) (w 0x8fa3aac1b10ea9 0x6c43bd423f8362 0x335e0d88d088ef7 0x35fa639c1b118e5))))) (q (q (q (q (w 0x6c44854cd98362 0x242e1cf8abe8363 0x2d6a55fc0e70fdd 0x1d6c3d94b5b8d62) (w 0x342620085b899d3 0x2c8268bc6031b85 0x72c4a34d2581be 0x34544474d3b93ba)) (q (w 0x7543ad879a9a2b 0x1ec43cf82008f37 0x35362a6873a8403 0x16da6b1c75f0841) (w 0x2ac41888d7f8d6e 0x12b408884d09b07 0x5b40bf816e9b1b 0xa1e227828682ff))) (q (q (w 0x1c9a6cfc1cb05dd 0x139c4a14dcd8d7e 0x275a6eec9451ba7 0x37ce2758de589ce) (w 0x37c6fdc0d91191 0x1de440f851a9c07 0x1e6a277c4ef0a37 0xae17582ed0056)) (q (w 0x11bc209866d0931 0x1cd4230868c8f37 0x21544328a4f0cbe 0x92c1c2481f90da) (w 0xca459d4e0d8482 0x199e13f86669c1f 0xc9419082071621 0x3845b64b11865a)))) (q (q (q (w 0x2db651d8a950a2e 0x1d3a70ac6b105d9 0x29e45114e17953a 0x38de1cb830f1c3f) (w 0x37ae36b83671bd5 0x2aa44dc84e51395 0x31461948c509553 0xc3a71cc7a51111)) (q (w 0x390e16686eb020a 0x8a2722c0d114f9 0x18c2e34e478396 0x103c3b24e498b92) (w 0x392e0fc8b028ecb 0x39360fc80ff0615 0x2b0251ec6fd1479 0x152c5ed4e4f8cb2))) (q (q (w 0x1ffa728c7371456 0x39560c28e53894a 0x1dea68fcd1f0b75 0x7e41134e578c62) (w 0xc7c6d983209cb3 0x189425286c48643 0x13ac4e04db38c46 0x28446f788d29cb7)) (q (w 0x397e72d8a0c9cbb 0x180c2e4822b0ded 0x8ae72f86230c42 0xb142ff84970d3d) (w 0x91c72f822b0586 0x8ae30f824d0c42 0x160a311c19d1129 0x30c44694e5f8a66)))))))) (q (q (q (q (q (q (q (w 0x234e1b483671422 0x3722618c4a51069 0xf22730c531094a 0x1342731c39f033a) (w 0xda472e4e65956e 0x187c312835706ce 0x399e16c831e9cbb 0x39a612d825f0b31)) (q (w 0x24fa661c5331985 0x1ed249fc6210c4a 0xf0a735c35906ca 0x17447274e6d94da) (w 0x396c3788a0c9c9f 0xb3c1688c6e9cdf 0x39ce1f18b089ce3 0x1ec273ac6c90ddd))) (q (q (w 0x1c620e9c1d30f32 0x2f4a73bc6ff0a1a 0x13844e04e798762 0x24fe49f89e31cf7) (w 0x39746d982cb05d5 0x2a544178e7313a6 0x1b540e582290f46 0x173c11589fd053a)) (q (w 0x39ec4f1860513e2 0xb144e0894f00ee 0x36ce737824d048e 0xc2c47b80f7155d) (w 0xfec3d08a391c9a 0x7e41cc8d3f044e 0x25ac37a832b130a 0x39ec4f180771b66)))) (q (q (q (w 0xb1430289c113e2 0xa741268247129e 0x39bc2e7822b13fa 0x1bd2115c93f142a) (w 0x8ae737822b0462 0x8c608b8ab709ad 0x234a123c0770451 0x93630f862506ae)) (q (w 0x8b602a822d0431 0x2132469c0631c15 0x18c209484d8f6a 0x2ade32e877a955f) (w 0x8ae72d822b1419 0x1c6a564cac91c85 0x2e40154db38dfa 0xb3472582ed061e))) (q (q (w 0x2c1c597897703fe 0x1f5437e86d106d2 0x221c51d888f0ed6 0x12f2015c399147a) (w 0x20c46b040b987ee 0x21d443d887d1562 0xeec5ec4d618b16 0x213c44589770d1e)) (q (w 0x20ec558883f1476 0xeee37e86590c52 0x1dea705c6ff0ef5 0x2852315c62d0c56) (w 0x1b54175493f927e 0x139c4e94a158396 0x187c31287270a62 0x274e1cc8d588c4b))))) (q (q (q (q (w 0x72c1e58adb0451 0x2614195896b049a 0x22b415681a513a6 0x27f44f88077092e) (w 0x17fc30286a3129e 0x188450489c10c16 0x1bd42e7822b0c3e 0x2702115c93f0de2)) (q (w 0x1b8401545ff8c4a 0x27f44c2896b0057 0x268c301832d065e 0x8ac49f86f50de2) (w 0x25da30fc5ff1422 0x33c43ab46219966 0x7dc51c87a5190a 0xf2468787dd0fc2))) (q (q (w 0x16042858bf68c4b 0x23dc5f2855f0906 0x1ec43128195033a 0x278c310835d06da) (w 0xe6456086611cf6 0x25ac19589850dca 0x2574366862900ee 0x18542fd89f11382)) (q (w 0x1bc437a85cf1346 0x24fc2ff8a110dfa 0x8ac30f894f055e 0x28f471c8bb08c4b) (w 0x1b84157839903f2 0x28f454f83c2915b 0x121448249f18dc2 0x21545d98c2d0d22)))) (q (q (q (w 0x1f8c3da8a4f1476 0xf2c31887dd0fbe 0x173c4d186151656 0xe4c36886590dfa) (w 0x25ac12689f1073a 0x270445689850656 0xabc31289fd0de2 0x17fc508861f129e)) (q (w 0x121649f86f50456 0x64c02ec05d0825 0x157c08b861589aa 0x12140ca8e7b13c6) (w 0x27c41c6839f11ee 0x2614195896b049a 0x18944fe89c1115a 0x284430f894f055e))) (q (q (w 0x1bd4216822b0bfe 0xb3c175422b927e 0x10b6169830c849b 0x210a242c5331725) (w 0xa9411445ff8eaa 0x13ac506461f838e 0xfa42cd422b8456 0x8ac4e04625839a)) (q (w 0x210e1c98cfc8457 0x22b63d881f70ead 0xf0a47bc2af0d25 0x13b438c493f855e) (w 0xd8438d494f8dfe 0x19843d8496b8e02 0xca4514498598e6 0x270612b877a9347)))))) (q (q (q (q (q (w 0x2eca4f1c0610821 0x297c51549fd8dfa 0xf0a504c6c70db2 0x1e72506c36d0556) (w 0x10dc3464a11847e 0x219c51d862f0e32 0x80a56dc86d10aa 0xe4c3d942039422)) (q (w 0x2f845ec4a11873a 0x2dbe0768b6e97ef 0xc9467ec1f10b75 0x396e35985b69c73) (w 0x2c0a72ec6591766 0x1a42737c3c3043a 0x2ab2230c46908c2 0x15946674aad834a))) (q (q (w 0x16c14a8218999f 0x6a44d283b10326 0x236c4d288b69cf7 0x159473d4e7d9182) (w 0x39fe1d8874c9cf7 0x8a2740c6350e35 0x1c0438d4e8380e2 0x72c1b382e89d0b)) (q (w 0xd940e782e89d0f 0x3a061b68e809d13 0x3a1210ec21d1829 0xabc63e4e8b86ba) (w 0x30461158c109d1b 0x1a32747c2150b95 0xba2233c45f08ce 0x1cea748c1c506ca)))) (q (q (q (w 0x14e44634e938cc2 0x9361b0824c9d2b 0x3a5e1c8839b0f61 0xc36186833f10b5) (w 0x16da19fc05b0431 0xb44167885b98de 0x6f418f4e998d6e 0xdc41744e9b837e)) (q (w 0xb443af4371838a 0x3a7e0fc85ba9d3b 0x1692750c6bb0b49 0x41c6414ea38bf2) (w 0x320e2c68ea2820f 0x2b12128c22b04a1 0x8ac5854ac58456 0xdee115837a9617))) (q (q (w 0x2bba5a1c22b1685 0x8ac1a84aef8456 0x2a761158a9c86a3 0x3122578c22b15e1) (w 0x8ac6154c498456 0x309e1158c269857 0x3a4dac22b1369 0x8ac00a400f8456)) (q (w 0x661158018802b 0x34024cac22b1329 0x8ac6974d018456 0x34ae1158d2a9a5f) (w 0x362a6b5c22b1ad5 0x8ac6044d8b8456 0x2fee1158bfa9813 0x2c42665c22b1995))))) (q (q (q (q (w 0x8ac70b4b118456 0xc36169830c8457 0x1eca70bc00f1055 0x644014ea3872a) (w 0x6400a88289d4b 0x1aec3a34ea7801e 0x385e00a8e169d53 0x643f74eab8032)) (q (w 0x162c2cc4ead801e 0x3ac61d982509d5f 0xbaa759c2db16f1 0x547524eb58d6a) (w 0xd943d94ea5801e 0xdbc45e4eb786b2 0x3ad675a871c9d73 0xbfa448c1a51121))) (q (q (w 0x25b275dc1bf0376 0xecc5a54ebd81be 0x1676314859c9697 0xebc54e8b43150d) (w 0x3afe1bd8a64950f 0x3b0615b82bd04a1 0x5a4044813904a1 0x942761c37b02de)) (q (w 0x1d1a1d3c3ad074e 0x9ac3974ec588f2 0x13d637f84f484d7 0x230a756c0151d59) (w 0xdc12848c385b2 0x189c2cc403786f6 0x3b261aa82509d8f 0xf0a765c6610e6d)))) (q (q (q (w 0x160a333c7370cce 0x2cd41284ecd8916 0xe3471c4b35874e 0x3b3e330868e9c73) (w 0x364c303863d1d41 0xbb412d81d49d43 0x16dc4fd4ed185de 0x186c30c81f1041a)) (q (w 0x241c59e89309da7 0x4344d64ed58376 0x338c2e54ed78226 0x3b6654985c899c7) (w 0x2d5a76dc4db1389 0x29544bb41d983b2 0x19c633885c894ab 0x24a276ec5271251))) (q (q (w 0x2aca76fc48d0926 0x161a559c251164e 0x158c4944ee1892e 0x3b362b18ecc9dc7) (w 0x2674393844b0b05 0x2ed2772c7090aca 0x1e4653446d88da 0x2f8632c8be0994f)) (q (w 0x3b9e31e86070b4d 0x64a774c64b04a1 0x113c1fa4eeb851e 0x3bb61fd84cc889f) (w 0x136626d84d91389 0x216259fcb3f1701 0x19445384eef8fce 0x195c2e44ef19242))))))) (q (q (q (q (q (q (w 0x3bd63e6830e9de7 0x322277bc2550d1d 0x3be62d485a70082 0xc3c77dc6b50e6d) (w 0x3bfe3ea8a4f1dfb 0x16da15dc2bb194d 0x395a653c65d03fa 0x14dc00c4e578c5e)) (q (w 0x118c3474f018a4e 0x1c245e94f038d26 0x3c1e29c8e189e0b 0x3b72784c67915cd) (w 0x3c0470b4edd8a6e 0xa8c7674e178a4e 0xffe1ff89089d9f 0x26b2785c6790821))) (q (q (w 0x180c4de4f0d826e 0x2f565ea83d89e1f 0x3c46289850d0ef5 0x3a5a2ffc5ff0c6d) (w 0xeb41934f138eae 0x3c5e24885869e2b 0x3c6637386eb1301 0x27fa70cc5651c31)) (q (w 0x1cf278dc60b0c06 0xe3c75142a18542 0x3afe29c8ebe9d47 0x29c278ec39f1b41) (w 0xcb437a4a718c96 0xe7415582009e3f 0x3b9c4964f218726 0x28e41864ee78376)))) (q (q (q (w 0x1d2423e8c70861b 0xdc44874f238e12 0x3c9e3b582e89e4b 0x218e1748aa510c5) (w 0xecc5788a711891 0x17cc46a4a7198e2 0x293c72e4aa5917a 0xa445ee4f299562)) (q (w 0x3b6676c85ca9e57 0x64007801510b9 0x3cbe32282509e5b 0xdec1c1867517f5) (w 0x3abe2eb8eae8707 0x2d6a34fc6770d3d 0x2b541e28f31953e 0x1a545fd4f338732))) (q (q (w 0xe4c5ed4f358c8a 0x3ac239ac7390e6a 0x342c12843ab8756 0x6da758c6bb0e1a) (w 0x1aec2d285a7050e 0x3cde302863d17e6 0x3c9a6d5c5f91b55 0x1a045ae4f2786ae)) (q (w 0x2d762b1857c8d03 0x3ba279cc75b1d6d 0x15043934ee98e1a 0x10e449b4f3b8c92) (w 0xe5c5e988e2926f 0x112c4ce4f3d871a 0x3d060d680b49e7f 0xdec3958ee90e5d))))) (q (q (q (q (w 0x1a0679186809dd3 0x1c9a7a1c3450709 0x24dc1834f3f9e7e 0x3d161088f14926f) (w 0x9ae325826b16ad 0x3ada325c2cd1bd5 0x14e47744b578546 0xe6c1ea8e969dd3)) (q (w 0x196c55b43d5872e 0x16ce2d983068cb7 0x2a8a55bc1c505d5 0x3cc45904f478342) (w 0x3d2633c8a3e9e63 0x12ba281c503028d 0xbb2066c0cd0a0a 0x1f7c5278a9516b6))) (q (q (w 0xd52282c3c30fba 0xd5616f8b0d019a 0xb341cc8e6d05d9 0x23e01e808e961b) (w 0x3142116c28d0459 0xca44614c5185b2 0x2c262eb8b089187 0x2c4a652c6e31949)) (q (w 0x1bac0834b138d8e 0x3a362f98e8c820f 0x3872242c1a90909 0x7047734e1d8dca) (w 0x2236365888c9dcf 0x3692680c5711a01 0x176460e4da58d8e 0x28be36b8a2e9e97)))) (q (q (q (w 0x393a72cc5e11cb1 0x17441dd4e4f8dc2 0x28f63708a3c8777 0x392a739c5ef1ce5) (w 0x1ba474f4e4b8dd2 0x189636986249d3f 0x2aca2cec6cd0b39 0x1b441844ab39686)) (q (w 0x2e063668b808613 0x2c2a653c6e9194d 0x1b445b64b0b9d76 0x3ace16c8eb296db) (w 0x395a543c329150d 0x185c3154e578c2e 0x3ca63708f288c57 0x30aa32dc6190cb5))) (q (q (w 0x7f43834c2b9d76 0x349636b8d248e0f 0x7a72ec6e11cb9 0x17746b0401f8396) (w 0x1cd637087349ac3 0x2a0a21fccd1087d 0x1b0c25f4f4d8702 0xe04077853f05fa)) (q (w 0xaee0d382ba9e9f 0x1c1a5b6c37516d9 0x159453847078dd2 0x17d42f189fe94e3) (w 0x1cbc3868f2e9ea3 0x7a1bdc37b0e56 0xf02797cab10f4e 0x1afc1934f538fba)))))) (q (q (q (q (q (w 0x3b8e2ac8ee29eab 0x2cd27abc25f0d1d 0x19aa5ffc3a717fe 0x724177466b909a) (w 0x3cc679883c4909b 0xf2233bc67704a1 0x12342c148139026 0x1a041a283b49eb3)) (q (w 0x198439e4f5b9c1a 0xede77583b69ebb 0xe6433283d31af9 0x3bae2ac858087a7) (w 0x3d7e2f585d31379 0x3d7c4dd85df13d9 0x3d7e00c88e88bbf 0x5400c800f07b9))) (q (q (w 0x3d8e07b8e1c9ec3 0x3d964e185d91379 0x218a7b3c6f11389 0x218e0e58a95105e) (w 0xd945088f5d0f65 0x7440d84f5d86b2 0x3da636a8e8905d2 0x3b2a7aecb571eb9)) (q (w 0x11c1024f6b8d6a 0xd94140823f0f3a 0xabc55183c906b2 0x816385899c808f) (w 0x3d9a140cd391389 0x4a4023499d89c2 0x1f7c3d18b0f0452 0x14c415781cb10c6)))) (q (q (q (w 0x270c4db89bb137e 0xa042d7899d0b9e 0x250c4af84dd09c2 0x17ec4ce404789c2) (w 0x2a42023cc2f008e 0x1312094c0e70952 0x2664526403f807e 0x6f419142818e12)) (q (w 0x2d5c1e44999837e 0xe74765499d878a 0x60c66580ae9523 0x138c02341838276) (w 0x158c04e8192808f 0x149429a8a4a961f 0x3db6147825096af 0x3dbe6b9846f0b99))) (q (q (w 0xe7c4858c011e61 0x345e68b8c2e9803 0x26247b8c6030de1 0x2322023c0471a2e) (w 0x11a68bc5310a72 0x6a40c1404789c6 0x3adc7b44183810a 0xd6c1b587b29ee7)) (q (w 0xdae22383f686b7 0xbb2798c39f1e61 0x12345254f75859e 0xba412a83ca9eef) (w 0x223c39c436586ca 0x138c61747398faa 0xe5c0ce8ac89ef3 0x3de43018f669593))))) (q (q (q (q (w 0x367a7bdc4e109c6 0x1bd46174d9f8daa 0x138c02383050662 0x180c19840479ef6) (w 0x3df627188d69ef7 0xf5a6ebc1ad1bad 0xfb421880150032 0xf6c2614f7f87e6)) (q (w 0x540078d2b0032 0x384c4d04f818862 0x270c2f489ba9f07 0x34e47c14f859682) (w 0x137427089b71f07 0x11e0238f7901a2 0xf2c1e2839319ad 0x3e261668d769f0f))) (q (q (w 0xc4a7c5c3831531 0xe40574313820a 0x3e3e1fb8f8d807a 0x2c0a761c1a71d85) (w 0x225a7c8c3a303e6 0x254244bc2af0566 0x2d7a44bc8971842 0xc9c395872705be)) (q (w 0x25405742df9eaa 0x22140688c6696bf 0x2e6c1744c6790c6 0x1ed46834885910a) (w 0x341e1fb88349737 0x8a456ccad905d1 0x345c60b8a4a9f27 0x3e561ab83670282)))) (q (q (q (w 0x12f2736ce6d1429 0x3e662948f97894e 0x2712013c02703a9 0x1a8a7cdc8b100e6) (w 0xed27cec64504ce 0x3bc27cfc241048a 0x3cc2614fa19e86 0x64007801507b6)) (q (w 0x3e8e3248f7f0862 0x1c9c6e48d790979 0x3a843858f7e9f4b 0x34c41644ea19b26) (w 0xe3432b830b1f4f 0x3ea60fc8c7115ce 0x189c26183df10f1 0x3b1c39348798d7a))) (q (q (w 0x319c50a86bd0d6e 0x319e0e5882f0a62 0xd5c6dd88790e55 0x14c443180d118ce) (w 0x1af425e4879905e 0x37de6fb82e898cf 0x21e2763c5571bb5 0x166a43cc6d5152a)) (q (w 0x166e2f781cd07ca 0x76476086b904a1 0x181c31e86bb0e1a 0x291c3218f8083b3) (w 0x372468346b990c2 0x7647504d078a62 0x84c20685cc83b3 0xd347b24ea18cfa)))))))))) (q (q (q (q (q (q (w 0x3b0605e80f2869b 0x38825c5cb8b1c85 0x1bcc53f8acd0d76 0x3886302863d1b26) (w 0x390e51c83571ea5 0x20d27a9c6bd1a0d 0x1cac6bc8f658d7a 0xbdc0788f819b76)) (q (w 0x20e679a88389f57 0x1f141ef88331611 0x13844a14f35897a 0x22744558c6e9f5b) (w 0x89416782d1055a 0x2f44175861f0452 0x11fc41b80b10ed6 0x7401c803d06ae))) (q (q (w 0x35e4395857d1d5e 0x1af424586270d3a 0x21ac35c8a471b22 0x72c36a85310de2) (w 0x363a112c8790f46 0x161c41b86bd1e4e 0x1a6c7578d070afa 0x1b5429886270c86)) (q (w 0x3cd417448798396 0x36ec39383570d7a 0x72c11280d110f2 0x89629886f11f5a) (w 0x89443cc4e11379 0x2f4411442259a72 0x122c5ae489d9842 0xe423f80b09157)))) (q (q (q (w 0x35e4047857d035e 0x122c60b88ab0d3a 0x14c435c8a471b22 0x2d762988faa8d73) (w 0x3d4a35cc7b90d71 0x363e2988f3f11ba 0x3e62712c5311c49 0x3d9261ac70b186a)) (q (w 0x14c46dd872b0b3e 0x3dfc7d18adc8b3f 0x10c41ed4add8a62 0x1af479d80151e4f) (w 0x2b7441a812916de 0x1bc256ec5311efe 0x17744de4f358b3e 0x6ba7a8cf511386))) (q (q (w 0x3c227b2c47f0162 0x15842c24f098ac2 0x3e8e14f83c89f33 0x1d440b4faf872a) (w 0x3e8e1ce8fa2902f 0xb127d8c2b904a1 0x319c3954fb384ce 0xf141558ea298cf)) (q (w 0x35bc0b74fb58796 0x9d46f74d6f9976 0x3a3450342758a7e 0x307e60f868e9bdf) (w 0x3292138c27104a1 0xbc2cb4ca58cb2 0x2fe05f80f28b2f 0x2282746c75b06b5))))) (q (q (q (q (w 0x41470e4fb7855a 0xd6e58c835a9f73 0xc9a5a3c4a7168d 0x7646c94fbb8226) (w 0x7663438ee70a62 0x3eea741c2b11d05 0xca47334ee7842a 0xfcc2d54e67841a)) (q (w 0x13844af4fbb83ce 0xad43aa87ba9f7b 0x1bc4112860c856b 0x26f44dd89430bae) (w 0x3ef427184e1138a 0x268435c86f0844b 0x20647bc86f516ba 0x24f2112c531044a))) (q (q (w 0x11a35cc9570732 0x89437a8f8316ba 0x1eee5ae89a0844b 0x34ca112c2251ef1) (w 0x13ac4df4b5d86d2 0x3efe2528c189f07 0x3f064df84e713a2 0x1af43a583190de9)) (q (w 0x281c1ef8d1c9f87 0x142c50785cf12d2 0x1bc46498d391b16 0x139c4e88dc91cc2) (w 0x3f0c2678409137e 0x249c2ae8e1313de 0x1f6c7c18a0b0c36 0x27ec7e081190222)))) (q (q (q (w 0x3f0650989e11306 0x3344419887d16c9 0x1b3430e86170396 0x21a643486ee99a3) (w 0x386c18c8d870e99 0x3f0e2ae8c19099e 0x3f164e884e7137d 0x3f0e2d78fc3094a)) (q (w 0x1bd47e3cf831415 0x284c4c189e11f86 0x3c46034fc19f82 0x3c00c87da9f87) (w 0x12942674fc9802a 0xe342a2873a9f97 0x23427e6c3251cca 0x37c06c89d1079e))) (q (q (w 0x139c4e843cf81a2 0x3f3a7e8c5311f9f 0x15f42378fcf9f96 0x3f464f089bf1fa2) (w 0x30ca67dc3e319f5 0x2d4c4b44c338cde 0x1c6c5b281c306ae 0x21443d58a3b0452)) (q (w 0x1dc157868f10b2 0x186430e8617129a 0x33ec5e28cb49fa7 0x31a44f789d106ae) (w 0x370c3ed860918a2 0x2a0619682d91502 0x3b4c47a83fb0461 0x1f9c558890b0b6a)))))) (q (q (q (q (q (w 0x2d941b4888110ea 0x3f4c1968a8112d2 0x186c30c861d0c2e 0x8c62ed8d8d141e) (w 0x2d941ab8b4d12d1 0x1cdc4438a3b0e36 0x46447a87db073e 0x27ec20484d5022e)) (q (w 0x186430e86170462 0x3e0c50589bf1b1a 0x2e0c2a14231941e 0xe7c47a81170352) (w 0x1c6443a8a4f0e6e 0x122c2c2857d0a16 0x187430b8231140e 0x283c21584230c32))) (q (q (w 0x27ec2048fce8463 0x8c64df82310dc2 0xcac5478c070fb5 0x27bc7e5818505b2) (w 0x1b4436689d112d2 0x282c6c682310d9e 0x249c7e88a0f1f06 0x8c64c189e11f82)) (q (w 0xfbc1f985231a55 0x6146c587db1b92 0x249c2528b831f96 0x260c4f08d8d1f8a) (w 0x14d47e442318462 0x2b344f7461b8a4a 0xabc4438a0710c6 0xe7c39e83cf0e76)))) (q (q (q (w 0x173c4a68969033a 0x1bd4378832d0656 0x186c7c18a0b0c32 0x253466889ee879f) (w 0x3c7c7bf85cf12d2 0x129425e86f11926 0x6741cf8b5c8c37 0x1b3c64989690fb7)) (q (w 0x187430b861b13a2 0x359230dc3cf141e 0x2204443876b1c2a 0x2ccc38c8b6d06ea) (w 0x14dc36889d111a2 0x186c4b4850b0a5e 0x186430e86171926 0x3f1c1e78a0f1f92))) (q (q (w 0x157c2ad855511ea 0x27847e082310a8a 0x7cc45642319306 0x1cdc3458b64879f) (w 0x1efc3b58a4f1102 0x1b4416682ed161a 0x15fa30dc6e50dfa 0x169a345c5631bd2)) (q (w 0x88c2db81c30b12 0x202111c7a7107e 0xb641914081888a 0x18a42f4868e8b13) (w 0xf3c6398310915b 0xc4616680d501ba 0x4fa441c6e51105 0x5ec062834702aa))))) (q (q (w 0x10ac430849882ab 0x25364eb88f5884e 0x12c44fdcdf31389 0x16040d5857d129a) (w 0x139c4dc494d8a4a 0x126434d86f0941f 0x149439384270856 0x15f44a68a818e16)) (w 0x253629285810356 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,7261835529744121302002566739337220),(19,10773348923201055662093),(21,38388006967746290856157237),(22,1126026365982359730),(24,128450877253388956818538501),(25,7674638256168252850309),(26,846777897163235461),(27,5131994375935777747448446611333268),(31,990909029164556421),(35,139103724535895),(38,108203214755541699262603271),(46,126457663250575),(64,9887945740058032709636),(65,9887945740058838016004),(71,108313439338637),(80,7637807826662960914582),(81,113260906021007),(92,8412706206641659936900),(93,129660319644891343849947155),(95,810733705236750468),(101,100067639189659),(102,117661972979867),(103,968373436358566035),(109,1491011),(122,995412076687171719),(131,1396163717401862163),(148,139102516387987),(150,13134550210372281212969),(160,139101979771040),(162,981889732597473426),(169,837758051981418645),(170,103914654621847),(171,999917328669073543),(175,1040449725516660871),(188,1288081174165708814),(191,67405731857672160349945996),(193,48060594305461619596001413),(194,122060220833927),(196,62871189992352237745176712),(216,419247152002633912475140212974032112369668),(217,76775681939149551442460846),(218,1085485718434996369),(219,116561924366501),(220,1139543211641372845),(233,262460819671553603842240454660),(234,10773348923201055662084),(236,1139543212245557417),(244,810742502202318980),(245,1026915284316102788),(246,1026919682362613892),(247,1026919682631049348),(256,262460819745340580137078677510),(257,262474118076930293647676858374),(258,9335133490566693347532),(267,819750800968704134),(268,1035923583082487942),(270,7261394825205866787613916289900581),(273,578519240697557083158538168222716399001638),(274,1139536064345866327),(277,77078245444448234050519202),(278,126455716831369),(280,7181353014),(283,75264081708555524902273188),(287,1769972931565568044),(291,10920940906132697063460),(294,11363757363134139375652),(296,102266259734690),(305,126034501461787381667758092),(308,1085498367650955437),(309,9335097462319832858797),(312,851282595832676493),(314,5132068672287477158941551637012628),(320,140204712886445),(321,11437512780695877312527),(323,139101979844796),(325,128452426897000134244352014),(336,38387453479833145385943057),(346,277330607474187983474303238160),(349,6383334645262242160775),(355,131953274978448),(356,13208364209366676987945),(363,14646976032994075500562),(367,626464157809068229412191961238),(369,837769598330101906),(372,1387141674136010772),(376,14130714927699797540944),(387,13577312605488242360361),(388,1711436585126035509),(389,1396149973036613654),(390,1022574140041488761575365337126),(392,540419908648873741938555603450339256508437),(393,100066162040855),(400,69520245219352135872135336),(410,136351858475049),(415,1035923583082487951),(416,1270082716897075218),(417,126035017979635242799349786),(422,131956831363177),(424,105015844151461),(425,1139543212446818480),(426,619038331847659695132846284983),(429,32038969464750270773895174),(433,14020088509750529450013),(434,11807303344999421444116),(437,125358352932996),(440,11363433064927097757716),(445,9335137989765186732189),(449,77078356138405333248000157),(451,138551150149788),(453,314474553079800153585719427120),(467,860288145685758111),(469,1148522919883980959),(475,628940642055373859503874424974),(477,13245334270803194994789),(483,1724912746170286112),(486,175926021685277),(487,2150098843603716459575852614696964),(488,13208440776058102145091),(489,4685936917164583174191),(490,32040297639329678275895302),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(501,11953868503918762827780),(506,116561924366468),(507,125358017388676),(508,125358554259588),(510,108203214796074095909396553),(511,108203546837467422882717769),(515,12027664488512367419398),(517,1135039063399170237),(520,117661570228358),(521,126457663250566),(524,136905372393641),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,11437512784544772055078),(535,986377388634980484),(536,119860593524899),(538,37783433336941040001228877),(543,3969690555134157295794631275832246199942234148),(544,703177750449056501326776868884),(551,121510263562372),(556,139102651064468),(560,13577312602189103489072),(563,13577312604388730724423),(566,18445188565120529758305334745335291919),(578,968391031832961181),(590,257522057164172478927826354196),(593,7261870196599025378302320429162534),(599,981902380739747986),(603,136904701288617),(620,16643711061),(631,262471398953210985346937094171),(633,118211594150038),(634,126035128804232467466305562),(641,1004404982089474194),(642,314471832295522556093642702868),(653,262471399174598936929398964252),(679,13171538280711226884156),(697,1148550410023714975),(708,828762948898177174),(711,175930249560093),(715,881448370804924729788666781701),(717,107598678045244540498288645),(718,107599010140684363212816420),(719,1139538814199046332),(721,128106796458149),(729,911158024905830677678376951847),(734,11363757332347545362452),(751,126459139006569),(767,277331515939669825596911108140),(778,569519521387291336055482212502),(781,314474553079592963810383011860),(783,10920940921525658525704),(784,37783433377473434231472176),(785,4686017994055792066591),(786,107598235323386772274356229),(789,279807395833728110513388732462),(795,13429734148748914294828),(796,13429788193594314162220),(797,13429788191944442740780),(805,1387155418165714973),(808,1080994217999302828),(809,1135039063399170220),(810,1135037413527748780),(813,279808000370424893023302664236),(819,520012275326686678888326205888518318178364),(820,13503584177088541343790),(821,311994441502579288907440308268),(824,8892375605650314879142),(827,8892407117650882560162),(832,9408979020254427988142),(833,1144046262788145326),(834,1144045712428351662),(837,8117499742019411763350),(847,8892393620597372477615),(848,13245334269153927553118),(860,1144014372185038888),(889,136905372770488),(899,108210298305266000844955695),(905,1017933926738911410),(906,1144052860663316666),(922,7748194942240954539450896461873196),(924,11474446838078146068542),(925,1720444884026638398),(926,4685968442362444513312),(936,1148557008368713906),(937,1396185707164516383),(938,1751958533056086060),(939,1787965337157812228),(940,8412679136658873753686),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,7748447747163028619411),(945,126035128903311657187844116),(946,8523395679382683246727),(947,124826092160020613624643610),(948,3514653),(949,3547445),(950,4685720720192743718944),(951,3318029),(953,3481873),(954,3514641),(955,3547409),(956,14352044320389790793794),(957,262470492037476332793191841836),(960,3449113),(962,3514649),(963,3547417),(964,3318043),(965,3350811),(966,3416349),(967,122059750629521),(968,12349014088),(969,3383583),(970,3514655),(972,3252517),(973,77077839485464328715501702),(975,3252519),(978,3449129),(979,3481897),(981,3547433),(982,14499618272979467206722),(983,14942340130748496445506),(984,1783483730447679532),(985,1819512527466643500),(986,1842030525603495980),(987,4686036011203080773682),(988,1139543211641315501),(989,9335133490566223306933),(990,10846928735012546469897),(992,86867257655319),(993,3121461),(996,881448370989392170525762625604),(997,2548009),(999,3137847),(1002,3547447),(1003,3252551),(1004,3318085),(1005,38388007008285837146628127),(1011,3547457),(1012,3318087),(1014,3318109),(1015,756685010740740136),(1017,1026900988382969956),(1018,729663412976517192),(1019,1117020816129425449),(1020,9408924972659376775344),(1021,3449161),(1022,13577312605488242302993),(1023,8486502191235264528518),(1024,954843394345042004),(1025,1134987379439861884),(1026,14610298737421724516418),(1027,1143994578694602878),(1028,1080944183911415920),(1030,122060489285782),(1031,122060489285767),(1032,140201692487825),(1033,188570405306400),(1034,9335137996365948010660),(1035,10920940906132227260433),(1036,139102516584605),(1037,117112082899140),(1038,963850593599782998),(1039,933445177517486532621052477519),(1040,819735405523927094),(1042,12950091770787864870978),(1044,1035908187637710950),(1045,810728206269186100),(1047,3416421),(1048,3449189),(1049,3481957),(1050,139102516822212),(1052,77078356138429524517249186),(1054,3449191),(1055,3481959),(1057,1720444884563640379),(1062,93091567993669817861308421),(1065,2393604140929220610521119093817382),(1066,3481969),(1067,657604719426961424),(1069,32702415028987521927355516847590045967915260461060),(1070,80273342496840),(1071,38388006967746293205008422),(1072,139104395944149),(1073,1032518465439133596883513319444),(1076,1715937986401435752),(1077,139102516822164),(1080,7707882690308159222093468123693116),(1081,36574359997418663395590176),(1083,72845455256526777146785932),(1084,15435874391),(1087,15790975927630359339028),(1089,1396185707164639263),(1090,69292256807204661012440982612533911588),(1094,11363739317949035880468),(1096,85771570913308),(1098,38387859407305048609521695),(1099,131952670801969),(1102,10921553434718440333348),(1103,138548934582325),(1109,132505916792991),(1110,111225787599531549271654441),(1116,1121500773102297223),(1121,1040432131384615062),(1122,125352446599209),(1129,118211594215559),(1134,139102516814029),(1140,711649014467035166),(1146,1139531116543877264),(1147,13577312604388730732585),(1152,923324245609709713),(1154,15053034108739421585474),(1156,13208440776058035019846),(1157,175930383761439),(1159,419247152002633912475140212974033521770502),(1160,118211795279967),(1162,13577366650332836864017),(1164,9408969982265559056532),(1166,126458266828947),(1168,140204712763580),(1170,9335097462319832539309),(1172,1117012568181407864),(1173,9408974517204690960591),(1175,11474446838078146199614),(1177,4464580473187998277652),(1179,4103505915361204218941152709762555478542745641),(1183,1441214007326769193),(1184,4612068853535994019869),(1190,1139532766213562488),(1191,14020088509751603486811),(1198,563012082606710825),(1205,14020088509751603191861),(1210,140204713058511),(1211,14020088513050473963580),(1218,21103786620225479811911508569652125700),(1224,117112082899092),(1226,140202699489415),(1228,101167352012950),(1230,122113314206249756928679968),(1232,1139542662422634644),(1233,855784546662424726),(1234,9408663734191356371094),(1236,36574359943347429515198493),(1238,1116972980930379896),(1239,138552828133500),(1240,38387859407305049414828063),(1242,77075810226508334890238102),(1248,2150158270771006118243477641109550),(1257,314468205850073573737623715848),(1265,117661570228375),(1272,38388006967746290587762736),(1277,16644735096),(1278,14093884498193834369118),(1284,4686036011203080994878),(1286,1441220607819104301),(1287,14362001493),(1288,1819524075560099884),(1290,11363649245956354228265),(1297,1441184869798633501),(1298,626473226892776360600414953525),(1299,828761848849604741),(1300,855785096552554646),(1301,14093884498194169839678),(1302,14093884498192558907423),(1303,1387155418501308469),(1304,1387155418501275701),(1305,1148536116574019782),(1306,3383639),(1307,7261870196598804012851693875413014),(1308,3383607),(1309,3416445),(1310,14093884498193834369086),(1311,140203706269907),(1312,36574359997418663529906208),(1313,544759509646406076895413289100),(1314,940942028867007175288410374204),(1315,1139540462862508180),(1316,11437512784544503603222),(1317,981901280825409620),(1318,140204713017564),(1319,3383679),(1320,3137917),(1321,1261054626854256648),(1322,13614260143428863828028),(1323,2535603292889062664220725840937040),(1324,11363716799950764785693),(1325,8744711522236567945300),(1326,108203214782563847118823494),(1327,1724945185656176744),(1328,3121473),(1329,1148548761762881695),(1330,140204712886460),(1331,54407196473381263413510174),(1332,2548021),(1333,9408668240540568117398),(1334,2629941),(1335,18740564052032768300023828),(1336,9408979014203825471647),(1337,14698152091),(1338,11437512780696078565398),(1339,114861087508177387602452557),(1340,2629943),(1341,1139531116677685405),(1342,11363739315200122454036),(1343,1139543212245614780),(1344,1139547609620947088),(1345,846777897163399315),(1346,959370087072440467),(1347,631407152995754114171500994708),(1348,4612208498112744235040),(1349,120960709206164),(1350,125358621237395),(1351,7859209291242790887558),(1352,14093884496544902553647),(1353,1144046262788087982),(1354,3416373),(1355,1139543211641512124),(1356,1139543210634739869),(1357,9334881264245931221125),(1358,1148522920622260386),(1359,3137857),(1360,210560637861920),(1361,34155880916661280966967316),(1362,8855193845888011018268),(1363,3449209),(1364,14363033721),(1365,66498779337645340180627590),(1366,36574359997423614150819857),(1367,126457663250599),(1368,3383655),(1369,77075699505508196780597405),(1370,9335137999664684245200),(1371,93091568025196665124528169),(1372,8523395679379461947524),(1373,139103120785613),(1374,140204712829116),(1375,64381498707634834069553192),(1376,2576175540341064627155385100779568),(1377,139104999612573),(1378,114362565566624),(1379,38388006967746290587664416),(1380,391846156621488159),(1381,136904567095465),(1383,11400650854583918886972),(1384,309521886338902304169849552916),(1385,1396185707164614694),(1386,4685743240939793858592),(1387,38388006981251042155921440),(1388,1337602078234935316),(1389,933444573054567718107344601165),(1390,9335083945472764264628),(1391,11843372712352948125756),(1392,628948804001927862463782781063),(1393,13540387581146570522690),(1394,2271904730338006202848682145497134),(1395,140204713033950),(1396,38387896201690914952200230),(1397,139650191532151),(1398,8449437548707872874653),(1399,76171182117838041390874820),(1400,1139514621721690274),(1401,10957874945921974403120),(1402,959382182504931349),(1403,11363716799950899028004),(1404,15385147574505182167100),(1405,63145550647122476797166260155119534116),(1406,828762948898160788),(1407,1441221703438303264),(1408,131956697145449),(1409,11437512784544503603238),(1410,62871706505693199774892168),(1411,1396185707164639270),(1412,13134545706772720951337),(1413,6789226077373397647508),(1415,7637807818416556523665),(1416,75262642858011976906588310),(1417,14020097521899533074524),(1418,1139534965237235890),(1419,107598124629397786098835497),(1420,1823994134915096582),(1421,8855464076159572877366),(1422,38388006873147058443042848),(1423,35061136435334504106983456),(1424,35061136435334504106950676),(1425,72846562326915467196104877),(1426,59488916131983744046680402108340305926),(1427,1148555905367113890),(1428,11843372712352948256828),(1429,4612235516959112167456),(1430,10920981455571303841800),(1431,14020088513050675388461),(1432,1396180210076278806),(1433,98966516178965),(1434,4503148070659668846165739286274198),(1435,1080989263283986504),(1436,114852565098911131373248581),(1437,846777897297813668),(1438,1121496924677243028),(1439,63145550647122476797166260155119796292),(1440,1080989261941514281),(1441,851279847053607069),(1442,136353804632183),(1443,9408830389920711565469),(1444,85767611809813),(1445,9408965504507206557855),(1446,1121499673590669445),(1447,828761849185280148),(1448,117112081784853),(1449,1121499673590669476),(1450,1121500773102297238),(1451,1139532215988371540),(1452,1396163716931960863),(1453,1720444882952634419),(1455,62870046294216368882516103),(1456,117112081981461),(1457,8560320698775009263749),(1458,1711436586065690677),(1459,89464237222577360865640456),(1460,62870636653085369849487502),(1461,14020088509750529458227),(1463,1031445275242373253),(1464,6247526915925048467655973241528370),(1465,10920927395334150496294),(1466,1126024165952250003),(1467,1441184868859117585),(1468,9408979010355870482590),(1469,66499000599473590939918484),(1470,11437512780696078565407),(1471,1720444885033213983),(1472,14020088513050473963612),(1473,122060220833942),(1474,124258908332187),(1475,14093884498194169839647),(1476,117661972725812),(1477,287228385538451353318900252692),(1478,2287643989510319243286),(1479,139652204838985),(1480,136904768413877),(1481,990910129481449631),(1482,139652339056713),(1483,1044961022799618212),(1484,17046683733),(1485,277332120402588641210264829996),(1486,17047388286),(1487,1144035815682195484),(1488,990910129414660256),(1489,118211795779732),(1490,175930249445405),(1491,314470926191642825358326612016),(1492,175932665479228),(1493,107598678076773038303895588),(1494,8855473082259450224692),(1495,10920940906132697063462),(1496,10920981438529343397926),(1497,14093884496544566927454),(1498,2150128559605231334346751075393563),(1499,2576175540341064627155384631164976),(1500,3137895),(1501,139650795937950),(1502,959366236768223379),(1503,117658348609669),(1504,66497856833787026402869393),(1505,631419243840446821342454792354),(1506,3121509),(1507,118211594543302),(1508,14698602694),(1509,118210789040275),(1510,9150553435095270719608),(1511,1144050653183565944),(1512,9664012297),(1513,140204511314079),(1514,60150848751903525773131908),(1515,76170517971991646007034012),(1516,14093884496544566927422),(1517,314470321470415540720478142508),(1518,8781695141208258961583),(1519,14093884498192089145375),(1520,886403456061535570322036416582),(1521,132506051010720),(1522,118211459940511),(1523,132505581248672),(1524,114362967916701),(1525,120410952958109),(1526,139102919516314),(1527,136904701681848),(1528,126451958226985),(1529,1139548160853319868),(1530,8855473099851636269140),(1531,63477898215840277688793395428265082942),(1532,8560320698771720708229),(1533,9408979019151762096290),(1534,140202162569366),(1535,4503148070054836992469201363058833),(1536,314465182945251247552293232660),(1537,1144019321397559454),(1538,1135011021691650204),(1540,9335178522162974015650),(1541,1076461478293684399),(1542,828762948898250902),(1543,314470925933311828438882189343),(1544,626473526762809314453939830934),(1545,1085498366040080493),(1546,108203214782563847118823462),(1547,14765645984),(1548,140202162667670),(1549,828762946816958503),(1550,111225861386506744800010288),(1551,7464558159129905195981896342634544),(1552,131951059410985),(1553,1017928977191755954),(1554,139650191056927),(1555,77075810226509984157679766),(1556,66497856797758229383905413),(1557,9371774752393350267028),(1558,14020097521899197399100),(1559,16643981399),(1560,139102651064516),(1561,8892375605650516467910),(1562,9335101965919057567957),(1563,1135007172124975158),(1564,9408924967160610390178),(1565,1135033560404377661),(1566,138548934672445),(1567,11438129865658947002390),(1568,4686035992507624718367),(1569,131949516365865),(1570,1130533264211607716),(1571,140202431144134),(1572,9408839372378203242655),(1573,14093884498192089202719),(1574,125355601207437),(1575,14094316844858177691710),(1577,125352446664809),(1578,1026920778719633462),(1579,1026937271394050132),(1580,98966516506685),(1581,138553766912117),(1582,132506051117263),(1583,140203907580111),(1584,100066161918015),(1585,626473226597632967273738838226),(1586,1720444882952609847),(1587,1139531666299584700),(1588,846777897163571333),(1589,14315051745353585434628),(1590,126035128867289459990429732),(1591,2150190453584585897409895756611588),(1592,140204712902846),(1593,1787965339640979460),(1594,64079746868077093224218708),(1595,13208332683068297371689),(1596,115463853326544816277217311),(1597,1441214007192395808),(1598,1657386792460812336),(1599,1148536116573946006),(1600,1085489569745600669),(1601,1085497268072390852),(1602,1396180759832092691),(1603,1117018059497611305),(1604,130306356584580),(1605,122060220457095),(1606,1080994217999442092),(1607,4422030815271789737242769252040844),(1608,1026918033095172228),(1609,16711606453),(1610,886400735277397602011667947561),(1611,990909030104211613),(1612,127008022716563),(1613,990909030104211589),(1614,11437553330685045162015),(1615,11437535333329435811878),(1616,1144034165945630846),(1617,131406002446470),(1618,14093884491596093415511),(1619,108203030288100962167349295),(1620,8191070525740255682702),(1621,2576128491667288936085707345477676),(1622,11437512784544503578655),(1623,999913480244158621),(1624,107599010140684363347304516),(1625,209461126332464),(1626,1711506404651393084),(1627,14020097521898996146236),(1628,120960574963733),(1629,564567156693471044646867304605),(1630,1711436585663029340),(1631,14020088509750529458235),(1632,9150553421901131186296),(1633,118211795656861),(1634,14093884496544902029359),(1635,9150431836806961201300),(1636,968389381894627487),(1637,119860794368133),(1638,1022438075987951764),(1639,140204712583327),(1641,114859759342610676980228128),(1642,1711436585662906427),(1643,1819512527466668073),(1644,421967749342159459622661963987299036446724),(1645,299617157098871729127997325380),(1646,11437841578103627202598),(1647,9408924972660920287408),(1648,107598678076773038438522948),(1649,8560329705974331129990),(1650,990910129817288852),(1651,1441221708136013856),(1652,262463237744553761983627837444),(1653,108312969494662),(1654,1441220604194979871),(1655,8523251546600273993878),(1656,10920940921525859852293),(1657,76170185763930494244798588),(1658,10367538570177045381128),(1659,7932955736241568268447),(1660,118207567093831),(1662,108205022599515166275854406),(1663,309521584181342487388310724637),(1664,77078356138419626764943519),(1665,72845418376549429549342860),(1666,2271899778577775274351287710793772),(1667,1139536064346210508),(1668,886400735277397600362601693191),(1669,8892375605650314944687),(1670,981902380337037398),(1671,31434358922440823179313160),(1672,1148548762098712766),(1673,74961592138865116760277112),(1674,210560637960224),(1675,139103052660764),(1676,15237582629114894598206),(1677,89464348038150891455676424),(1678,309519165813126866775161995317),(1679,7261652348470038079608838326902822),(1680,122060219670551),(1681,1026937827122905220),(1682,3136225748696426758176),(1683,38388006981251042021662752),(1684,1139543212245352635),(1685,1026940575633998021),(1686,8191322758107861598354),(1687,8412697199442405212308),(1688,2941239),(1689,37783433390988081404280864),(1690,1337603178216423456),(1691,14093884496544365264951),(1692,16712081639),(1693,8412679160296561352741),(1694,1139543210634682525),(1695,31133566412661804285370376),(1696,1932061833804546056),(1697,1896033036785582088),(1698,959366236432547868),(1699,108202698242201285109932073),(1700,72845455265533976401526924),(1701,35665599345142918205931542),(1702,14093884489945752133694),(1703,209460992016416),(1704,626461136084909589234153734276),(1705,1860056471401062422),(1706,15436906723),(1707,31132127499066211769253910),(1708,257522660298858163390787092488),(1709,1080995317645164735),(1710,9408979020254428250318),(1711,1396198901773951014),(1712,7727890247903576009709022910128169),(1713,262470492037476332790507159556),(1714,14093884498194169970782),(1715,1148557009375371469),(1716,72845455265533977341075596),(1717,64382089111547529435299997),(1718,4685968442361504858143),(1719,4624934147632103109475549521879188),(1720,963857187447693335),(1721,1144046262788169902),(1722,107599010100150317097787465),(1723,1396180759362289695),(1724,130307430326404),(1725,12027664488512367419431),(1726,1396172513025081391),(1727,108203214782563847118413862),(1728,108203214755541699263078479),(1729,8377402724799867251619418779992086),(1730,170427993604127),(1731,131407076188294),(1732,131407277514886),(1734,122060220588179),(1735,1139542662422634705),(1736,139102516707476),(1737,1139548160853319900),(1738,626473226597632970022517833925),(1739,940942028867029693286547226677),(1740,9408965505606718382214),(1741,1080995317846433966),(1742,8486470663288355209350),(1743,11363649242107862130708),(1744,14093884491596093440062),(1745,1049447026616762533),(1746,13872514559911377379369),(1747,8892375604550803300525),(1748,2576175539736601690324822877929520),(1749,1085497268072390820),(1750,950360688592978068),(1751,118211795796118),(1752,7859128219301800099880),(1753,14020097521899197530172),(1754,120960709206212),(1755,13577744952702140219440),(1756,1035925232349929606),(1757,139104060350652),(1758,13245334269154263154750),(1759,968391031162069127),(1760,107598678099293235598630948),(1762,1126026915805282482),(1763,8449563661043385147557),(1764,120960574963845),(1765,70126147164364328817426564),(1766,139104060407987),(1767,9187528000683587739782),(1768,1130524467044843668),(1769,11274985512),(1770,1441182120549810207),(1771,1085489570752209041),(1772,15938558905564990767164),(1773,1148555360108077278),(1774,14228455464),(1775,140202498253008),(1776,140203706147006),(1777,140203907473598),(1778,136353669906505),(1779,120960574455955),(1781,1387155418031472669),(1782,140203706007711),(1783,1657456612388724777),(1784,118211795460244),(1785,16644735049),(1786,122059683528849),(1787,1607818055877165076),(1788,118211594543254),(1789,954848888547090453),(1790,113810192195729),(1791,1441185968370745361),(1792,1139528917520588948),(1793,116558701961237),(1794,108207678930658481849253958),(1795,140202632241307),(1796,1720444885033271351),(1797,2535605765745535260714062871642156),(1798,103915929854108),(1799,846777347407683748),(1800,4686036006802551136309),(1801,16711999717),(1803,8154388734265127051316),(1804,140202497794205),(1805,122060220809351),(1806,1396185707164639254),(1807,1400652473152299037),(1808,9335174030110769250472),(1809,16712081637),(1810,1139547610292068500),(1811,1139543212782297220),(1812,16712081577),(1813,9408965509455546138830),(1814,1616862088905768998),(1815,11363716796102272589844),(1816,8191210140627843072015),(1817,8892402629995650343087),(1818,138003609215111),(1819,35665525535645875176710166),(1820,59486685227873450670415155984895361087),(1821,1441221703773904944),(1822,1148538865957093530),(1823,67103316034428948330987652),(1824,127008023158991),(1825,1400723392122191904),(1826,11363865452273706901540),(1827,89464348029142593159110664),(1828,1071984270166999175),(1829,11437445230550093045801),(1830,11437445230550092947487),(1831,38388006967746293205024816),(1832,4259615217133407037068699517697311712884391967),(1833,8486502191235465855110),(1834,1035949974516048078),(1835,309519165997544756919495245870),(1836,89464975227449398050234376),(1837,108203399286036679835312166),(1838,945894393560867997995703713830),(1839,999916229224562845),(1840,139102651064453),(1841,175930383663135),(1842,8191322743814277611670),(1843,1040435979809628329),(1844,107598678058756990325727277),(1845,1842030525804879918),(1846,30527664611779644701933609),(1847,6491138631658490816576476275875877),(1848,2150190453584401461496005454520324),(1849,107598198429891477224464425),(1850,1693419988264484965),(1851,14020088509751603454037),(1852,140204511256735),(1853,631418940022481845457115127958),(1854,440756830163169145189180882972),(1855,1148548761762848927),(1856,14020088513050675290157),(1857,10920981455571303825425),(1858,14020088509751603200059),(1859,11363649242107258052628),(1860,1387164214124453908),(1861,1711436585663037499),(1862,262463237855234218179547938820),(1863,8560329705973257527431),(1864,1387137825308483604),(1865,14093884491595489198127),(1866,139103052562460),(1867,1783483730783207455),(1868,3991994022093203360272889059534160422334963716),(1869,104465954168995),(1870,15089733919010300411908),(1871,108202919607636518030991401),(1872,1040455772629491847),(1873,1819512527802261548),(1874,1135026966690889852),(1875,1035947774888738918),(1876,140203706310878),(1877,981897982156111924),(1878,981897982156013608),(1879,107598678076772488547999780),(1880,626473528865958842727098843298),(1881,9408979010355534913694),(1882,940927521757207821935511511076),(1883,1819512527668027438),(1884,756690507694317608),(1885,101167217795220),(1886,1080962874132307989),(1887,1148557004878659741),(1888,810733704968315012),(1889,626464157218677831915835392145),(1890,1148555358832812231),(1891,1148555360108077275),(1892,619027450555899340452879679642),(1893,115457101795695841719599151),(1894,1085488470368190623),(1895,13577375657532561621039),(1896,6247705149970195509013553187291140),(1898,824248351939559476),(1899,9150409306713055330424),(1900,76775645027646455489609894),(1901,136345281011784),(1902,1117014217448464504),(1903,1117012568382251128),(1904,132505916407953),(1905,1117015316825890936),(1906,77078356133923176580382879),(1907,8523251546600273862791),(1908,1139536611484385437),(1909,120960977207455),(1910,103370499912668569754288150),(1911,3023169),(1912,9408979020254293754028),(1913,1044962122310926447),(1914,15348222528170928521238),(1915,111225344864161882049978405),(1916,8560320698774942154901),(1917,14093884494345342009395),(1918,945879886451055143739527192598),(1919,1072180900298019008480486547478),(1920,121509860581523),(1921,13577312604388730724400),(1922,140204712640671),(1923,139103120384157),(1924,140204712976591),(1925,9408915964910768808070),(1926,74959267587872811111186552),(1927,1121524411662123080),(1928,2535563671855448907461402672087084),(1929,262463237929012188374643032068),(1930,6752310067929776644246),(1931,132505916776608),(1932,126456051982423),(1933,1121524411662205030),(1934,14093884491596093440031),(1935,16711606441),(1936,2576145826151499392545709246177286),(1937,140204712779966),(1938,419247152002633912475140212972383449022470),(1939,65894242622850078675615876),(1940,124826276857169123925016614),(1941,8560329707621518287023),(1942,119860593524808),(1943,8621046651157975999391358970568708),(1944,314471832295513545044687839252),(1945,4685896366076239069216),(1946,1139547610292068540),(1947,9335174030110769184956),(1948,262463237855265752722788368388),(1949,1139548160047816861),(1950,9408965476458988757044),(1951,9335178533160573698257),(1952,7674638254518985408648),(1953,860291444757594268),(1954,8523220018653901873302),(1955,34155880916661280966942740),(1956,1148544913472381135),(1957,111225861422538290866479152),(1958,1139511872942481555),(1959,1139527816062607517),(1960,131956831232041),(1961,1139548709736587468),(1962,1130507972356915350),(1963,111225344864159680141066285),(1964,999920077448151185),(1965,5172640919135089890957702122946716),(1966,1000293939306801620494789812256),(1967,65894058146376852752597022),(1968,124809201172684),(1969,1396198906136027189),(1970,4523492387239070366872012521046152),(1971,15570239560),(1972,6247244631740855176926266120110086),(1973,115457101777678691008405551),(1974,860289795288826018),(1975,628946084029563747881694118054),(1976,16711999657),(1977,8194856082979735404881305390972934),(1978,11363716799951167463444),(1979,8043735294171023548500),(1980,2031703),(1981,9187528014426543669428),(1982,136349911539740),(1983,1031444175731146949),(1984,9335079442972648374404),(1986,131956697014313),(1987,122113314269300151577550880),(1988,1396180759362314271),(1989,77078356138414129341022365),(1990,7674732831760427630725),(1991,68916446482411162749247630),(1992,93696437024583479422476329),(1993,257509664014224383754369138696),(1994,76472601825892520235081781),(1995,120960977641668),(1996,140201692881056),(1997,136349106503689),(1998,9335137999663073304749),(1999,105015575683230),(2000,631425893449098646604920225948),(2001,1441221702901375008),(2002,9335178526562967003346),(2003,11474370266437979136041),(2004,631425892784452860511542124566),(2005,76472970796831935282192533),(2006,11275001896),(2007,1441182120482775072),(2008,8892168410377017901201),(2009,1080967826297438376),(2010,122113314206249756794478624),(2011,79169669439529),(2012,1396185709312139317),(2013,8707894651364685815941),(2014,12080308276),(2015,140202162692246),(2017,8449568153646822473861),(2021,122060220833990),(2022,945851176566060885467527635054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752700,get4 s2752700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d4566cdf3136d 0x16040d5894d0dda 0x2532586c5250afa 0x1caa4a6cb0d09d2) (w 0x1604385880d02aa 0x2a020aacbed0a4a 0x1f9c4854a81892e 0x176c32c868d10b2)) (q (w 0x384c71589df13d6 0x9cc540865113ca 0x1cac39383570c4e 0x5544f388ef1372) (w 0x120c38584270856 0x13744a685250afa 0x29a4518465189d2 0x29a61b389b08d1b))) (q (q (w 0x54a47ac8f51551 0x21ac4b1850906f2 0x149438584e3094e 0x2534385872b1552) (w 0x2a060aa85250b02 0x21ac6e480bf0a11 0x2a041728aa9094e 0x15f438588f5035a)) (q (w 0x2fe0aa85250b02 0x21ac284834702a5 0x54e292870b094e 0x25144ed82af181d) (w 0x384c3048e2b139e 0x1bc434d8f3f13aa 0x1c9c2c081950afa 0x272c4eb872b06ae)))) (q (q (q (w 0x2fc395815311da 0x1604385842b02aa 0x2fe328894d0a4a 0x54e0df81c10d89) (w 0x5560d2819d1125 0x7ba031c063064d 0x7be11d82350b42 0x129473080f310d5)) (q (w 0x3f2c6c68e3e8477 0x12947308add0ab6 0x16864178ce0868f 0x3552328c4e913f5) (w 0x12c432845bf8b7e 0xf8e1f18ce08ca3 0x292a47ac4790d45 0x17324a6cd0d09ba))) (q (q (w 0x104a540c4cf0d82 0x30c2586c46f002a 0x5400c843107ae 0x2d762498ccb1496) (w 0x2fa5b6c55b1be9 0x2408d4c078aaa 0x1c7c3558720981f 0x2d1e2958b468e3f)) (q (w 0x314633c84090b8d 0x334608c811107ad 0x2b5c1e28a791661 0xd746554cfb8732) (w 0x33543d84d8b86da 0x15746384cd399a6 0x20f410e859899ab 0xe2c4438889105e))))) (q (q (q (q (w 0x1b342c589fd0cb2 0x3dfc40d421d8c52 0x2ada6e1cf2d0717 0x313c2684ab786e6) (w 0x2642627c6bd0df6 0x1242dc4de98d86 0x385636184ce9beb 0x38fe1ec83db099d)) (q (w 0x18820dac1ab0369 0x2172769c3990dfa 0x13744bd4f838bee 0x18ea7e2c97d1f83) (w 0x1f7231dc7b5108e 0xf143558d199a32 0x1d469a82289f8f 0x1bfc72b4d35855a))) (q (q (w 0xda41e14fc98e02 0x3f4615789f09f9f 0x2dda08ec0bd0239 0xb345c54b77834a) (w 0x6f40e085ca9717 0x382e7428e0a9fa7 0x32ba7eac63d1b55 0x297c39b4caf8926)) (q (w 0x297e36386fd0db2 0x7040de801319c5 0x3f5e221851a99c7 0x2b9a412c8250aa5) (w 0x124c2bf4fd98aba 0x160422484309fb7 0x3f7e1578ed29fbb 0x1654262850b0e3d)))) (q (q (q (w 0x139442e459587be 0x3f8e25584309fc3 0x7040dd863d0b55 0x3f9e33188249fcb) (w 0x8727f4c46f0825 0x6ec5cb421d8bae 0x169c3298b978382 0x10247f18d509fd7)) (q (w 0x4c00680170b9a 0xbfa6a8c1c1037a 0x6ec00981bf1a8a 0x208467b88de9fc7) (w 0x6fc00b8399073e 0xe340de8013001a 0x6ec1218fea9fdb 0x35141804feb8382))) (q (q (w 0x10ac38a4fef920e 0x12941278e5502a6 0x16dc6bd85b49fe3 0x1efc79787c49af7) (w 0x14cc2624f2f859a 0x3fce06880d91176 0x93c7f885550e29 0x245a7f8c4a502a6)) (q (w 0x3f745f24ff589ce 0x13441da870f0302 0x1d346498a3f0e8e 0x3f7612782490aba) (w 0xdbc1808d451fe9 0x4c0dd81bf06ae 0x3fb437e86211fef 0x25744838fdd1272)))))) (q (q (q (q (q (w 0x5742c34621855e 0x363c0798fdd850e 0x20047008c310f76 0x1bd46a8853509ce) (w 0x36242048621126a 0x1bc430187ef10ba 0x5c3438e130fe6 0x3fd2310c013001a)) (q (w 0x924341855b1f96 0x60429a8ee49aa3 0x2ff418c8b790862 0x354466a855d0cf2) (w 0x384c12786f5180e 0x10c60de81c10b9a 0x16042c3855d1ae5 0x237c0d488ba9aa3))) (q (q (w 0xf241e5839706de 0x3fdc39048bb832a 0x208445d8d510a16 0x18a412486871926) (w 0x1f9c4ae89070d9a 0x22b442c88511476 0x3400b82af0cae 0x173421889350026)) (q (w 0x180c42e87ef0c42 0x1a1c70987f30de2 0x3400b81c1037a 0x138442e41c18026) (w 0x704310c91b0863 0x706009800d002e 0x1bc2390c4e11235 0x354619788bb8c1a)))) (q (q (q (w 0x35426b9c70f1c55 0x35460e085910d0e 0x196437e8a550d1d 0x244a52ac6290ba2) (w 0x354437a4e0187c6 0x1f144198e009aa3 0x20a41b486cd1462 0x3806009800d002e)) (q (w 0x21740a984a50e41 0xcb44108e011002 0x20a42e886290dea 0x344ae89030382) (w 0x3fca0a9c0170026 0x20c41768ce107be 0x25dc440887b0ed6 0x380440081530df6))) (q (q (w 0x1bd41968821059a 0x18a40e088290ba2 0x257448183690d9a 0x20ac009800d002e) (w 0x3400b89351aa2 0x3fd442e41538026 0x4c00680171aa3 0xda41b78fee9c03)) (q (w 0x6ec00981bf06ae 0x20746f883889dcb 0x5c12184e10602 0x6ec009800d037e) (w 0x2a2c3904fef849e 0x3400b885d0a66 0x4aa7f9ce010026 0x129460c8ff581ee))))) (q (q (q (q (w 0x13843f0881d0f02 0x6c06c81a10796 0xabc7f7882b1fe6 0x3fac30487ef00ee) (w 0x247c772868710ba 0x3400b893502a6 0x2eba7f7ce010026 0x20843f081f90f4a)) (q (w 0x3cc0d08c930796 0x4c00680170036 0x2ebc0e48e708037 0x1e9474882ed05d2) (w 0xf2c3ef87e1152a 0x386436888e9033a 0x6c07785331056 0x249c4868fef01a2))) (q (q (w 0x173c42e81c11052 0x3fac30487ef055e 0x247c7008ee50d0e 0x3400b893502a6) (w 0x3fc4390401b8026 0x70442e8e010036 0x6e009800d002e 0x2b741c2815d182d)) (q (w 0x18342cf8c351c4a 0x54e298832b0de2 0x1eec71282f71e69 0x1c8630486f08b3f) (w 0x3cc2c3815d1f01 0x1eee29889a11b1e 0x1eec39081530661 0x5c12186870b3e)))) (q (q (q (w 0x1bd40e0824f001a 0x139c42e401b8036 0x4c00d8d5082a7 0x217200dc017001a) (w 0x5c00681c189d6 0x3400d89ad0026 0x245a00dc013002e 0x7044d6424389d2)) (q (w 0x243629185808b3f 0x1554729491f8aaa 0x6941e549278856 0x138c48d4e018566) (w 0x3b9608b8bfe9ca7 0x26b27c0c5cd1051 0x6c71f4fe19fc2 0x3fbe2ae8e3e9fd7))) (q (q (w 0x3fac2af819d11d1 0x3fbe00d8fee9fd7 0x3fce2698f1f0235 0x3fde16683691a95) (w 0x1cf432b86591f01 0x3fcc18d87ef055e 0xe7c7f583dd0dea 0x134c7f7880711d2)) (q (w 0xf641ed84cf0a8a 0xf6c1ec8cc90036 0x157c26743dd8036 0xf641ee84d30236) (w 0xf762cf801b07b6 0x133a7c0c7d71af5 0x2240b24feb8aba 0x3fce29984bc9fdf))))))) (q (q (q (q (q (q (w 0x34327fcc01b0fe9 0x109421483dd09c2 0x3fe67fc801b085e 0x386a7fdc4df1359) (w 0x155470d4ffd8ab6 0x31060ce8c409fff 0x102436285070031 0x12a45c250018b1a)) (q (w 0x298463d5003977a 0x40161b781a10e3e 0x168e4c885a30981 0x285275aca3b1d69) (w 0x285654a8a3b16d6 0x32825b5ca951d69 0x268275ac48d0926 0x365437850079c4a))) (q (q (w 0x131452386bd08a2 0x10246194d95897e 0x402627089c89867 0x904132826f0365) (w 0x9be0fc8a748367 0x169201fc043007d 0x402e3028a758c7e 0x40363688369163d)) (q (w 0x3f3a807c95d1441 0x1ad44bb4fcf855e 0x1dac43e82eb2023 0x18a46e088371066) (w 0x14bc58642eb8da2 0x404e2c085850a46 0x134c27b84771efd 0x135280ac4a51572)))) (q (q (q (w 0x346a80bc47908fa 0x13ac4e44d1b80ee 0x14f4295800ea033 0x2f1e2048bc6a037) (w 0x3c5a80ec58b0939 0x3140b2501f8a5e 0xdd41745021817a 0x13f40a3502381b2)) (q (w 0x17de2fb824689fb 0xf2a56fc6b515bd 0x40720d1c36f0346 0x24743dd501d8396) (w 0xcc4378860b0c06 0x1f2199ce610666 0x2940588327045e 0x6bc1338bbb0022))) (q (q (w 0x5741c2823b1c1a 0x1cbc6e68ac50e1a 0x35e443585310e4e 0x114c22384231cc2) (w 0x157c2698c311a0e 0x296252833309a2 0x3dfa117c5551019 0x14ac25f43338ad2)) (q (w 0x12a407484be8ad3 0x95c12a82e89777 0x68406c8b20a04b 0x1b441cc9027859a) (w 0x67c6ff502986de 0x3724760822e9bff 0x40ae2558523097e 0x1d1c18c85c117f9))))) (q (q (q (q (w 0x1d322e0c55d0e96 0x30647f58d890632 0x1704816c6bd1c6a 0x40b22e0c6f50aba) (w 0x257a816c6f50aba 0x2e0c4b0902f89ce 0x1bd4816874b0632 0x258a816c6f10aba)) (q (w 0xe644f8503189c2 0x40d65288a3ca067 0x40de249848d1d55 0x35ca3e7c7cf1939) (w 0x35fc5694c9d8856 0x196437081f90bba 0x35ce2098fea95a7 0x36f63708dbd0591))) (q (q (w 0x37fe48a8eef1bfd 0xdbc81cc39f15ad 0xd741b68f10a077 0xabc5608ed30cbe) (w 0x40f62f486e50732 0x357a81fc65f1e21 0xfec3d084d51472 0x410669f82271abf)) (q (w 0x1732821c3bb1211 0x40b41984ea99d52 0x411637a86f10c12 0x3e7c6fc810f05c5) (w 0x1b147d08eab0696 0x355429f853b0a52 0xcc430586031f4a 0x25c437a86f10e12)))) (q (q (q (w 0x134a171d045094a 0xc5418c86c50b7e 0x1bd4378870905c6 0xb8e82284a512e2) (w 0x159c755853b1f49 0x41141718c711e46 0xb8e4b88709094a 0xb8c18acfbd12c5)) (q (w 0xd2e14d825085c7 0x16fe17190451711 0x3e7c7d2c1810b09 0x35747d08473202e) (w 0xa6c301860b1d7e 0x3f64378902d0662 0x2e24483855d0dea 0x33542df897105c6))) (q (q (w 0xb8e4b882e31712 0x1ec22dfceef0d1d 0x327c6de4b899f02 0x21043ea81f90dca) (w 0x43c71f4c9f8592 0x3ca6decab9022a 0x104c6978ebf8012 0x12942698df9123a)) (q (w 0x3e867608d229f03 0x128e3ea883d0945 0x3aaa41ec1170661 0x89a7dec48b0922) (w 0x4444155045855a 0x29473083310232 0x258411286f512c6 0x25c4171821b205e)))))) (q (q (q (q (q (w 0x39c760482b8b22 0x398405290070f76 0x6ac5f240a58dea 0x2f96273896092c7) (w 0xb8c4b88e29014a 0x20ac49d895f0b22 0xcc2171c95f2062 0x16121a3cc07068e)) (q (w 0x156c7fe84cf1fd2 0x18241a38be49057 0x259418a86f50de2 0x25c44af890705c6) (w 0xd1e0d6858685c7 0x16042c38555206d 0x2db429b8eaaa05f 0x3aae0d6902f0a4e))) (q (q (w 0x2e92817c5172009 0x2ca645f8c591652 0x39c269840f1ff1 0x3fcc5458dc919a2) (w 0x25842528b290a66 0x17044b986fd09ce 0x86c157860d0662 0x18a43668687120e)) (q (w 0x3fca269c2e312ca 0x2e9467088bf07be 0x214425287e7105e 0x2454159896110b2) (w 0xb8c31486cd09ce 0xf8c07b8a66920f 0x157479e8c3f195a 0x1f7c4b98a39105e)))) (q (q (q (w 0x295435a86fb0fba 0x1b342638b29174a 0x316445f86e90c52 0x35d4705897687c7) (w 0x2ac44178a3b07fa 0x18a436687dd0fbe 0x1c3c81b4a678b16 0x238c4b9881117a6)) (q (w 0xf14511838d0732 0xf8c15582a314ce 0x3aac45f8c590342 0x259c37489071132) (w 0x24ec78f860312b2 0xb8c4b4895b09a6 0x22621f1c6f112ca 0x1ff42af84830f1e))) (q (q (w 0xe7c42a88e3060e 0x31645d289f10fc6 0x38c2269c2af117e 0x238c053883d0352) (w 0xe341cf85450eee 0x1ff45638bb710b2 0x3aac44c81a5090e 0x25cc5d686e109a6)) (q (w 0xcc403b82af205a 0x1bc44b386091276 0xb8c34383e31c26 0x320470b858087c7) (w 0x134e2af81a917ce 0x3ffc2be8fe9099d 0x2f923bbc5270956 0x1ddc7de857d0a66))))) (q (q (q (q (w 0x1f745278a2b0a8a 0xb8c370839f0792 0x238c7558899034a 0xcc2269c96709a6) (w 0x134a3bbd02d1c52 0x38a449d44d39a72 0x3aac44c84d3055a 0xf8c4b6877712e6)) (q (w 0x1bc4302896489a7 0x24723c7c2e30d9a 0x372469c80f31d82 0x145c4b084a51516) (w 0x20f645f82e30a16 0xab47de89631131 0x45c5d2893b045e 0x25643f388e3065a))) (q (q (w 0x2b5c6938881073e 0x6843c7883d185a 0x25cc26988bf18b2 0xb8c1f1896d0eee) (w 0x38d46c48fea87c7 0xd2a269c55d0d7a 0xd1435386a504e6 0x1dde08b8b828697)) (q (w 0x36fa3c7ca4f1765 0xb4c1e7483d881e 0x1bc46cd84ce9133 0x4aa45fc74b0d7a) (w 0x128c44448e381a2 0x128e3728737111e 0x1a4a444c13b0321 0x257a154c5f50552)))) (q (q (q (w 0xf1c515490789d6 0x134428086c4878f 0x1b12060c0bd0182 0x130427d9015018e) (w 0x163425280c1097e 0x203c20940c18016 0x21a45894501988e 0x256608b84d69277)) (q (w 0x256e03780690ead 0x11bc4b0ca3f1465 0x1814715496388e6 0x34da4b2ce130de2) (w 0x18a447b49698732 0x10ac2aa8e5492db 0x2ac45278bf692e7 0x21a46164a678cb2))) (q (q (w 0x3572589c6c70db2 0x15b45734b298aba 0x17e46194bad8ce6 0x2f4e0d38ee4976f) (w 0xb8617081110645 0x34fa2d0c5a110a1 0xf8c4af4be5855a 0xf8e37a86f10b9e)) (q (w 0x6145c180bd07b1 0x241c4b7495f9f96 0x4475f43e387c6 0x368460d8e5c920f) (w 0x2fde04a80b292df 0x339260dc6c71b65 0xa6c5734c3387e6 0x3166384874b1812)))))))) (q (q (q (q (q (q (q (w 0x12946e4895f1515 0x35760d6857e9a6f 0x196425186b310a5 0x1e6a429c6e90732) (w 0x1d142be8581035a 0x20bc51d8a448f37 0x366e14d8682948b 0x19642e885a10d1d)) (q (w 0x1ff62f387fc8b43 0x2ee678e8bb91211 0x99e1a282671ed9 0x89c34781f11de5) (w 0x382e06c88ca9b67 0x1b0c1fd8cfd19ed 0x33f608b84d109aa 0x3c4a011c02307d5))) (q (q (w 0x1d5207ec0f901fa 0x14721c8c39b0722 0x1d821cdc521083e 0xc6e16c82fd0636) (w 0x8445ee829b064d 0x163465185ca883f 0xbf228ec4ad0022 0xc5e16c8345062e)) (q (w 0xbd42d48c890b4d 0x2c2c683551452 0x32425684a90d7a 0xc5c28e85c885eb) (w 0xbd62c680c305ea 0x11e418bc1110821 0x442e585c9064e 0xb6417a86c5069e)))) (q (q (q (w 0xbe477c43558b1a 0xc6c07480bd1452 0x2e141a4834f06aa 0xb642c682f50d8a) (w 0xc040748ef885eb 0x9440f185a704e6 0x5c16c858d0422 0x19046cd431b85ea)) (q (w 0x94417c87410b4e 0x107c19383230d8a 0x5c16c80bd0186 0x17242e5847905ea) (w 0xc02061c58d0636 0xd560f185a704e6 0xd541288317083d 0x172c2e484790186))) (q (q (w 0x4400b82f50636 0x308a061c2d90b1a 0x10ac1808251095e 0x169c2088ef90c82) (w 0x169217ac00903ce 0x18f4758872b089e 0x103420f868315e2 0x8542e585c900c2)) (q (w 0xc5e2c6892505b2 0xc5c40084dd1039 0x10442e543178186 0x2bc41088bdd0cfa) (w 0x240f38ef90602 0xc5e16c858d062e 0xc04329837904a1 0x169c77c83f106aa))))) (q (q (q (q (w 0xf640f382f50b52 0x171c5ee81bd042a 0x30c16c858d0b92 0x3345788ec885eb) (w 0x1d44384867b153a 0xb642c68925062e 0x371c2d340cd85ea 0x12bc213865315de)) (q (w 0xb642c68b270d8a 0xbd433680cd0186 0x78c77c8354862f 0x15f218dc2d90b1a) (w 0x109c1fa85a50d2e 0x1b1425784ff09f2 0x1845498327069e 0xb642c682150b96))) (q (q (w 0x26b21fac2f50186 0x200440e8b9109b6 0xc5c12880c307ea 0x13e42be43178636) (w 0x1a5c362800f09fe 0xc0432983490cde 0x16a42d38ef907e2 0x1634128831703ce)) (q (w 0xc6c06682f505b2 0x107c4f185ca819b 0x163406682110cfa 0x24c2066c2f505b2) (w 0x246c48b8b9109b6 0x29d400a40cd819a 0xd3c36284a71efe 0x17142088061064e)))) (q (q (q (w 0x342c6d3825105b2 0x19bc0668ce30b1a 0x16a45b183d685eb 0x21745c88ffa862f) (w 0x85418b81e7103a 0x163406182f50b96 0xc5a17ac0cd19c6 0x171c10a83d903ce)) (q (w 0x338c061858d0b92 0x3fe440443f5819a 0x113e18b81e70823 0x78c1aa84b90b51) (w 0x2a4c3a08a9d0d8a 0x172c030841f064e 0xb642c6844f042a 0xfd40668ce30186))) (q (q (w 0x26b2066c3f505ea 0x21745c882f589d6 0x1634061831703ce 0x2e442758930862f) (w 0x3a3a18bc3171226 0x19bc3294355881e 0xc042d3800f06f2 0xf5c0208ceb07e2)) (q (w 0x2e447f043798b1a 0xde42d481e71002 0x84418d82510e26 0xb642e585c71fa6) (w 0x3341aa83170186 0x1c9432943798b1a 0x94436282110ce2 0xc0400787130956)))))) (q (q (q (q (q (w 0x16a42d38ef907e2 0xb6418d83d903ce 0x16341aa83170186 0x30e06683790812) (w 0x340dd8b971b95 0x3341aa83170186 0x6c49640c38b1a 0x192454e87148037)) (q (w 0x336213834f0c9a 0x3d0218bc4ab1629 0x17ec328431b8926 0x30c2fd8acd0186) (w 0xfd661789e686f3 0x107e09d85591951 0x279c227c4eb1371 0x18408683d8895f))) (q (q (w 0x79c0f183a7064e 0x17ec7bc44f985b2 0x30c2fd84af0186 0x13ec22a800e8a3b) (w 0x50a290cc331f76 0x130c2d5853d09f2 0x400428383ed019a 0x4445de9003064e)) (q (w 0x2a3c362852107b2 0x14742078409094a 0xb642c685c306f2 0x33606185f90036) (w 0xf7440441439796 0x1c8c22a840a881f 0x30cc0f38fbb0602 0x11f439f8d9a8817)))) (q (q (q (w 0x85426b85cd064e 0x3c4205447d8232 0x102c0a1840e8817 0x163425286c508fa) (w 0x33406185f905b2 0x78c1bf8300819b 0x78e271844e8287 0x334205cf79095d)) (q (w 0xc02061c0c30bf6 0x14ec39640cd8b46 0x251c59689e4881f 0x135e0ce88b688fb) (w 0x30aa27cc35718f5 0x147616c8b4f136a 0x13a4290c4eb136d 0x39407584108b87))) (q (q (w 0x30e06183788b8b 0xde65e88c21044d 0x194e4eb84dd13cd 0x37a425e853d120d) (w 0x14bc756466f8d86 0x29dc6c546838a46 0x1bf44b689770cc2 0x1c8e15681a28d2f)) (q (w 0x1c6c333844315c5 0x1bf436c86c71626 0x1f9c37e871d09da 0x293c4338a3b10de) (w 0x1b1c36c86ef10ca 0x199e52f8a0908d2 0x13844e585c10de1 0x1cb609083c48e4b))))) (q (q (q (q (w 0x1d3a39fc53918b1 0x1d0637d86b31c0a 0x1d46291852f1251 0xdbc1e18a611859) (w 0x4e40c847618732 0x245e7f2801a9013 0x202492c53116ad 0x157c3bb408184c2)) (q (w 0x24b62ab80be8eef 0x375a4dac1ab161d 0x1b444b549e38a72 0x29d62558ffe92d7) (w 0x258a53bc5611e91 0x1b3c73b49638ada 0xae708802a9527 0x2d72571c5291869))) (q (q (w 0x185c31d4aef891a 0x2ade3688ab68c77 0x25821a5c2670695 0x18645cd49618ada) (w 0x7e166801e961f 0x3d9a58ac1a717fd 0x1b445b54b2d8dda 0x2d5e2f18d1a969f)) (q (w 0x299a5aec5d72039 0x3aec28e4a678dc2 0x28563668a148a3b 0x1f6a5b5c0ef1add) (w 0x3d6c1c347db8da2 0x2e4665e8cd2970b 0x2e5e4f58e3b12f9 0x2e6e3d78ecb0f65)))) (q (q (q (w 0x30e25dec70f1d8d 0xa342e44bcb953a 0x10425eec6bb164e 0x4ec09b8bff801e) (w 0x30161208c049847 0x30be37f84ed0e39 0x277461ac4dd1399 0x2dfc54f890a9873)) (q (w 0x14e41c0816e96ff 0x2c008807c9913 0x2e0637e8b809947 0x2966368837514b1) (w 0xcee19d8339061d 0x3cb2654c5331c31 0x128a65ec48d0926 0x157470d4cd38732))) (q (q (w 0x148c2978f2c99c7 0xe6468a896899d7 0x39c6f34d0b8342 0x2634821897e9a2b) (w 0x40f45c04d1b9316 0x352624b8d489adf 0x161c6cdc4931d4d 0x371e0d68beb16da)) (q (w 0x1eea6e5cae315b9 0x305c3788dcb1dc2 0x13744e78d1501da 0x6b429c8dc713be) (w 0x161c5f58aee8f77 0x277a6e3c1ad0a72 0x372e0d684dd17d6 0x372c2c3848d1b35))))))) (q (q (q (q (q (q (w 0x371c6cdc1ad0a72 0x3b843dd8d949b97 0x277c2718a011032 0x6b46cd89cf1b96) (w 0x34460047bb8a72 0x23cc4358357033e 0x156427f872b140a 0x3a9c2a2870b125a)) (q (w 0x22a429c8c170b02 0x273c40c89670f76 0x3cd20cfc9df09ba 0x122c6c7900702ba) (w 0x67c2bc80bf1d4e 0x273c2718a0111ba 0xfda0cfc9df09ba 0x5746338f35050e))) (q (q (w 0x14e40cf858701da 0x13744e784e31402 0x3c6c378419f93be 0x401c7128687044a) (w 0x138c4e78a01033e 0x3f720cfc9df09ba 0x2a2c2ad8ea711ba 0x14e44918c311a6e)) (q (w 0x1ffa0cfc19f180e 0x139c4de44ff9c6a 0x67c491c9cf0f77 0x1af421184fe833f) (w 0x24b61ab8a9889ff 0x34da486c5591219 0x157c47e49678abe 0x30067dc888313d2)))) (q (q (q (w 0x22cc44f81ad015d 0x1b54032807305da 0x3444e389f70256 0x12fc1f68453088e) (w 0x1ce252852f097a 0x27646cac4e7138d 0x5e404880731b37 0x3fc54a87850f2a)) (q (w 0x3a943e687d3033a 0x15542ad8c0111fa 0x1ce16685450abe 0x2762048c4e713b1) (w 0x2f427383f71746 0x20ac0c0811b0016 0x36246e7874d0846 0xc1460c84cf1c36))) (q (q (w 0x1bc430186090aba 0x12940484795938e 0xc1437a83310f2a 0x1f1a3cac2e5138e) (w 0x258c2c2482b9a82 0x6047cf83889803 0x1afc38885850602 0x1d1c3a685a312c6)) (q (w 0x148c6c48a8f1d4a 0x2e0c0c28cc30a5e 0x24d42528d371f96 0x366c37882e30aba) (w 0x1e6c09f4d41860a 0x1d2c0bd8e07018a 0x203c3878e3d0e8e 0x3a944068bc90956))))) (q (q (q (q (w 0x4fe2ae857d12c6 0x271c49a8d370121 0x7ac18080f50aba 0x241a282e3065e) (w 0x46c7cf83b50f2a 0xa6c0c083191316 0x12b451f874b12ca 0x3fac70a86f50d7a)) (q (w 0x3d62ae8fcb09aa 0x1bc46c481851b35 0x108c07a855d0e8e 0x262c3ca8d4082f7) (w 0x1bc420985c10957 0x108c07a817b1c6a 0x14cc6cd40f58aba 0x2e0c117854282f7))) (q (q (w 0x1d2c269874c8f2b 0x1bc437a831909a7 0x5ec3ca84ab0aba 0x4fc2c0417b8aba) (w 0x161209fc55d02f6 0x3d40bdc5810892 0x398a07ac55d027e 0x13cc47e413f8fba)) (q (w 0x13ce27089c68957 0x222c77e479593d2 0xe64420883f0faa 0x203627089e88f37) (w 0x352a445c2cd1641 0x14cc46c889f0342 0x24d45c18d3701ee 0xcbc4b88073059a)))) (q (q (q (w 0x3d451083990dca 0x255437a832d1316 0x2bfa039c9c70122 0x1e5244fc1a50566) (w 0x17bc723407380e6 0x35062978ea492cb 0x88a6e5c3571a95 0x1b9415788530c4e)) (q (w 0x88e2ee865903f2 0x17a4678861f079d 0x3dc5c14853855e 0x3dc07f84aa9b9f) (w 0x34dc2918d408957 0x2f1c2558d530a8a 0x28e45588ad31406 0x23640d083c90fba))) (q (q (w 0x13cc4f484a51986 0xc141988935055e 0x2b4e1cc80730436 0x407c5f389731d49) (w 0x1e546a0ca191a72 0x3d4406479595a6 0x271c3ca8de79442 0x15dc25f47958dea)) (q (w 0x4ac1fd80d11f96 0x1f4c41f87850b72 0x7e42c5830b0fa2 0x34e43028a0313ee) (w 0x1bc456985cf1432 0x27a425284ab0dea 0x654372839909c2 0x12ae03980770f2a)))))) (q (q (q (q (q (w 0x321418782d310a5 0x271c2558de68b73 0x1e5632c8c9e8957 0x1f2e5d887cb0615) (w 0x3a92255c4ab1b35 0x7a40dcf7f1036 0x1f3454a8d9f01ba 0x7e3e8883f0f4e)) (q (w 0x23642998a8b1019 0x262c649897101b2 0x36544ec89c70956 0x3dc415480d81a2) (w 0x1dc46c8f811d0e 0x2b4e4b889f7138e 0xab441b87ab12c9 0x6b41ef88b3162e))) (q (q (w 0x25c42c58ad31fe6 0x34e46498a0312e6 0x1dc50c880d1a82 0x67425289f700e6) (w 0x13844f4877711fa 0x262c6ca89d9138e 0x33cc59e480d8956 0xb8c0e18a8d15c2)) (q (w 0x1f843d289650452 0x23f440682af1cc6 0x27a407a87771442 0x17bc6ca89d909c2) (w 0x12ac4c5821b13ee 0xb8e03989c700ee 0x20362558c931315 0xfb42ad85551d49)))) (q (q (q (w 0x24d42998ff31a6e 0x37e440d4973894a 0x40ac06c812b01ee 0x1f843c0897311b2) (w 0x288447e819d1cc6 0x27a407a84a50eee 0x1dc406897109e6 0x262c17182af138e)) (q (w 0x271c04880730956 0x1cc7118a1880e7 0x177460e407385c6 0x3d61f98ba28123) (w 0x21943ea8ab1146d 0x13944e342e390de 0x1f9c73744ab93b2 0xfa479744f38faa))) (q (q (w 0x1c3c2b5874a901b 0x206e1ab8a408ad7 0x1b242e9858b19b5 0x68e15981a292e3) (w 0xd741c98cb31d09 0x1de63bc8c6a92e7 0x16da18ac3e30629 0x352a1f1c65d03ea)) (q (w 0x131232ec35d05a6 0x124c2c343ef87de 0x286660583209407 0x2fa251bc2bf1f61) (w 0x145c6934ad38352 0x12944af8d22962f 0xa946a78e80967b 0x21da5f4c6cd06da))))) (q (q (q (q (w 0x22c05948778112 0xaa631882a8983b 0x172635c5331ab9 0x15845f1405d88f6) (w 0x1d3413386a2993f 0x34342b086730916 0x18f45f985250a6a 0x2fce384891b1b26)) (q (w 0x71c153807f04c5 0x1fe41786351cd2 0x98e29285351a19 0x3432153c43d1671) (w 0x272a21ec5570ac2 0x32ce4dc8b3989ce 0x336e53a8ffd0029 0x33ce2c685f91b4d))) (q (q (w 0x1c1416983a10685 0x6440ad8d688743 0x39fa0adc09b034e 0x2d1c66547058cda) (w 0x13844dd4d41890a 0x14ae2958b7a9a9f 0x34125bdcd4f13b9 0x1cdc234877b1d96)) (q (w 0xa8c6824d959456 0x13cc57b4d9b8ef6 0x139c4dd44f38ed6 0x414222882495ef) (w 0x1e3467d81510e3e 0x293c70487df1476 0xe641b783c50fba 0x41432e8134888b)))) (q (q (q (w 0x146421088250f16 0x321470484f1088a 0xf143ee8a39149e 0x4d6372839906de) (w 0x20a222c4a51a0d 0x9612f814b004a 0x2eca041c15f0821 0x14bc1f7414b97c2)) (q (w 0x13c648c831484bf 0x2d723c5c2d51131 0x20361668d9f101a 0x39e07680e70821) (w 0x203244cc3df1611 0x7c725480d81be 0x66c095401f859a 0x24660e18e448337))) (q (q (w 0x19940fe87070515 0x1042141c3a30506 0x2352145c1190222 0x15745e543a38a66) (w 0x21a64348c1a8e0f 0x232222ac4550ca9 0x2ccc6fd4bb389d2 0x14c1924be1862a)) (q (w 0x9741744d9f80aa 0xdce1b98c1b1b4f 0x12fc5dd803f07b5 0x379e27189de9837) (w 0x25ea6fdc4e313b9 0x381e4bc8e0589ce 0x25e25f7c33117dd 0xd645174e1189c2))))))))) (q (q (q (q (q (q (q (q (w 0x3e8c75b8f869c2b 0x38c635a8b649c2f 0x26da71dc6fd0fb5 0x139c4bc4e4589c2) (w 0x263437e8d329c8f 0x30dc2ae8c25033a 0x259c6618d3711ca 0x18a438b84e112fa)) (q (w 0x2302612c97f0d9a 0x30942858533200a 0xcc44bf8629127a 0xac45798e82984b) (w 0x3dc400d8c248563 0x2bce4bc8e13130e 0x111461882f7050d 0x894198897d200e))) (q (q (w 0x2bcc4c58e131ee2 0x19e42048960888b 0x2bce29c872e92c3 0xcc2222c4451c0d) (w 0x4540af4c2585ca 0x111622286f49cbb 0xbb2734c36d0f69 0x25746e94e319c62)) (q (w 0x157448589569cdf 0x39de3bb8d3711c2 0x39dc73fcfad128d 0xda400d88810fce) (w 0x251a741c53312ba 0x170473f4e8f89c2 0x3a0c65b89570de2 0x39bc4a2895d06d2)))) (q (q (q (w 0x13844ee4e6f92ba 0x2772752c7771d07 0x4ac07b810102be 0x67463d87e10f02) (w 0x3fe40688ea511e2 0x14cc68a8dc9097e 0x4061b489bb00ee 0x26ec08084a51d05)) (q (w 0x3a0e57b89cc8203 0x384c73789490202 0xc52080c4451ee2 0x11140808e6f9926) (w 0x3a9626e89b68203 0x40bc4634eab89c2 0x3aee27388c69d63 0x26da75fcc930889))) (q (q (w 0x1a0a758cb371d62 0x251c2528e77178e 0x39de1ba87e709c2 0x142c25e84a51d1d) (w 0x22046cb830907be 0x18a42f38e77106e 0x365e4a488bd1286 0x39de18a895d1375)) (q (w 0x27e2747c95d1199 0x3efc48783d51d96 0x1ad407b804b11e2 0x2ec409587770d62) (w 0x1e044ee8e9105da 0x13845278a950f4a 0x2e943ee87df0fc2 0xabc0d0899b13de))))) (q (q (q (q (w 0x36403b86d112ba 0x365c73b8e8f06ea 0x111400d8e130b5e 0x3afc18a81011ee2) (w 0xabc4a089cc87ab 0x243e0d08ddd12ba 0xf544878e8f1179 0x384c0808ebf062a)) (q (w 0x32f42c341019ee2 0x301c3d1889d035a 0x3a5446389b910c6 0x1e8c4b243d58396) (w 0x139c68b82af10c6 0x921eac3d500ee 0x2a470b82b10ede 0x1f8c0d284871c02))) (q (q (w 0x1ea43d388a30eea 0x1dc4ed89651b8e 0x26dc39289cb055e 0x72c1ea80df17c2) (w 0x967c28047062a 0x3a0a054c55f1e0d 0x11c1188ddd004a 0x1cc2228f711c26)) (q (w 0x962228c930202 0x2732158cf4715ed 0x2f846ee82b11e8e 0xc541b383150292) (w 0x3dc470980251926 0x17040524025888a 0x91a158cc930de2 0x26e443182af0f46)))) (q (q (q (w 0xac44a389dd1a76 0x324c2e780d1062a 0x1bc48038531044a 0x384c0808073004a) (w 0x2752012cf71088a 0x270c4f284e70562 0x139c4e14101808e 0x408a1eac9d50563)) (q (w 0x30b446a88810ed6 0x1c961b4850b0a66 0x1dd60e58a951109 0x12943d4c4e113c9) (w 0x1dd42858a14910b 0x2dc04a807c921f 0x6ac22384530166 0x12f46e488f907ee))) (q (q (w 0xda436a87251216 0x91c14e889d0fbe 0x270c4f981cb0f46 0x1ea2392c9511f0a) (w 0x17064e186f10b82 0x22142e087251435 0x40403983d51386 0x408c1d145c1862a)) (q (w 0x3e142e08a950eea 0x40403983d506d2 0x25444f983150396 0x3dc470980251926) (w 0xa2c0414025888a 0x20bc51d8afa8107 0x592080c6290d9a 0x3647a343a389fa)))))) (q (q (q (q (q (w 0x29b4174444586ce 0x272a2e0c0df16ee 0x149c00747259c8a 0xe7c69a48858a6e) (w 0x250627388ea913b 0x266e36786cd1399 0x3cc2012cd390049 0x2d0c0b74a15833a)) (q (w 0x271c02389b894db 0x23240758c74808f 0x22b615788ac95f7 0x19521a3c539068d) (w 0x3a4180427384e6 0x2a2c5ca465585ba 0x2e644ed8b959392 0xf040978e8c97c3))) (q (q (w 0x1e9c3f2817719e2 0x1e0c3c281f30f26 0x27e409587cb0efa 0x23fc7bf80f7072e) (w 0x2f1c53a815f0a8a 0x40244f58d3712ce 0x236c03b80450342 0x12e402080ef100e)) (q (w 0x17d41578be101a2 0x36c25b8bbb12ae 0x284c49c8025060a 0x276c69c8a1b1392) (w 0x29451047839732 0x15547bf89f912ba 0x286c49c8d37178e 0x12e43c183151a72)))) (q (q (q (w 0x403a25ccb9913b6 0x2fbc10d89f9044a 0xc1410d84b913d6 0x276c69c8a1b004a) (w 0x12e63c183151732 0x12e625c8f7112ad 0x2e523c1d00913d5 0x12e65cc89db0972)) (q (w 0x1f962918bc71a5d 0x1b344178a3b167d 0x2e945cf49398c52 0x276c15789390fbe) (w 0x12e428583df1732 0x401c51049679436 0x180c4fc895712ce 0x12ec3788e130b9e))) (q (q (w 0x34e45cc89db0972 0x148c2978ca08973 0x276c2528db5178e 0x12e63c184b91732) (w 0xfbe007901b07dd 0x2340b7817d02d9 0xda42de408d8a7a 0x12ee1c7865c82fb)) (q (w 0x352a29ec5711b79 0xe6430d4603872e 0x197652789688c37 0xcc23c1ca4f1459) (w 0x401c37a8e131f56 0x34e401283050a62 0x2b043308d6e92cf 0xc1406d86e50732))))) (q (q (q (q (w 0xc2a516c5e9055e 0xc1406d830f0f16 0x2cfe33c8de08f17 0x2e560d18eef1229) (w 0x8f414f8e6d0c6d 0x11a43d78ae5108a 0x382439b84ed0886 0x14d479f857c847b)) (q (w 0x134420486bd001e 0x233231bcab909aa 0x161a422c9cd1bd6 0x25325f0c5311b1e) (w 0x3c00a801907ba 0x2d921eec5350a62 0x223c6168cb5047a 0x1b9437e84f31102))) (q (q (w 0xda4166830501b6 0x11bc754423d8da2 0x129c2b44bef8cf2 0x29142ca81008ad3) (w 0x8f22caca3b0c52 0x366211ec7170732 0x311e6238567101e 0x642109c2131785)) (q (w 0x3fba0c8c09b0766 0x6445e1cab31686 0x2f0a0c8c0e5026e 0x2f0e387813b1696) (w 0x26163ea89850f15 0x35c21e7ccf1079d 0x225c5c64c75820a 0x324e63a88978732)))) (q (q (q (w 0x2524466836f127d 0x221c3f38a3b1702 0xdbc6854ca1911e 0xe644b48ca111aa) (w 0x3c7934ca18dfa 0x35be75c89549a77 0x84a6b8c5690029 0x4c5a1837d06ee)) (q (w 0x2340bf874a8427 0xc046d18245028e 0xfdc229821302da 0x245dd80ef098a) (w 0x15f45698574811b 0x15a41fb8423088e 0x384c0778cc3098a 0x2e54452416d8012))) (q (q (w 0x26e44ee89e51196 0x2ebc1ae83ce82ff 0x2d045068cb7055e 0x234446a88bd119a) (w 0xe6418280db118e 0x1eac51d8c850b1e 0x223c44387e70faa 0x25dc3d48b3686ef)) (q (w 0x25421e7ca3b148a 0x2dec4bb83cf1f0a 0xdbc1e287df1476 0x232a1e7c3990dfa) (w 0xf3c2bac8c709c2 0x24fa2c7c57f032a 0x1f744a189c3187a 0x4141cc8d5309c2))))))) (q (q (q (q (q (q (w 0x163e2c780248f53 0xdda506c2af1749 0x15f21bbc3990dca 0x941bb8e090a8a) (w 0x1cc25c8e131a72 0xc540b684b712ce 0x14440148d629683 0x1e34642814f029a)) (q (w 0xf143ee87df1472 0xc1406d836f026a 0x5c42ba83990dca 0x6542198493035e) (w 0x225c082817e826b 0x3a847b7848d03e2 0x16040ca8135002a 0x3e5c26286c101a2))) (q (q (w 0x186402283df097a 0x2cf437e896908d2 0x12e41bb8e090a8a 0x24012896700e6) (w 0xf3a09acd390036 0x38242a28b3d0342 0x259c03984b906ee 0x34e400d8009004a)) (q (w 0x151459e8575026a 0x1cc25c83771c12 0x6c004802512ce 0x384c0b68b411a72) (w 0x324a09ac315096e 0x160460281950352 0x11cc2e681f1042e 0xc14665846f08e2)))) (q (q (q (w 0x12e418a8d39096e 0x395c572414d804a 0x34cc61789690886 0x293c6a98a3b196a) (w 0x352c3ee87df0d5a 0x36c1e28cfb0976 0xe6437e86e5060a 0x15fc2b18a4282db)) (q (w 0x2d0c13c816d032a 0x1ea20b6c45d06ae 0x4140b6858f0a8a 0x6c25b80250b5e) (w 0x27920b6c0731a72 0x5b44a389dd1fbe 0x1cc69c84b7004a 0x34ec0a683570972))) (q (q (w 0x97c18083df007a 0x1b0425384a5098a 0x326c078803f0d86 0x34e45dd81350822) (w 0xc5425b89671c26 0x29dc6e480b8807f 0x2cf205cce130846 0x11b446541358aba)) (q (w 0x5e40bb861f115a 0x1e4c3d28855035a 0x1f743f087e31406 0x343c1e488a503e6) (w 0x1dc1cb819d1bfe 0x26e44f08c7511de 0x26542ae85650866 0x9418280db0a8a))))) (q (q (q (q (w 0x2e94465414d855e 0x131442c80ef0fce 0x15f4241836b0d26 0x5344ee416d967a) (w 0x1d640b6414d8aba 0x6c157814d167a 0x104437885cf1c26 0x251c4f28d391776)) (q (w 0x6c7098135096e 0x1384463414d9a72 0x1b04776808c82db 0x348c6f486bd0936) (w 0x28d45d2816d01de 0x1bac42c884f0fce 0x204c2664177820a 0x2343a483fb071a))) (q (q (w 0x37a435e849b0d82 0x1de2046c0ef1a46 0x291408081cd09c2 0x2e9480287df0a22) (w 0x654046816d06de 0x195c24184630b0e 0x36c31488ad11ee 0x41437584b1060a)) (q (w 0x26540bb8c7d0866 0x173c15785450aae 0x9dc624408d9a9e 0x113422582c7035e) (w 0xbe417b867b0926 0x131451f801501de 0x16041b584bd1f2e 0x384c00d84b70afa)))) (q (q (q (w 0x34e45dd84110172 0x12dc0468fac82db 0x1cc0a68e130de2 0x34e45dd8411004a) (w 0x5de27089c2811b 0x34e40a6816d011a 0x23625b896700e6 0x129c262825f1a55)) (q (w 0x2e40468c9b01e2 0xfe18a8e13007e 0x1b3431481a11a65 0x252435c8951117a) (w 0x2e61b788ca811b 0x1bd2046cd6f0119 0x328425c403f807e 0x1cc01286570cf2))) (q (q (w 0x27c0d7414d9c26 0x27e2c284810132 0x1b343b08da911a9 0x120c2468c2116f6) (w 0x5e61bb8e0882db 0x2340b6809f0a8a 0x9418284b90dfa 0x10340a68e1300e6)) (q (w 0x17c0c683b482ff 0x15ec5f784751d42 0x27c1a781450d76 0x5fc4ca8b3f0e8e) (w 0x5340128305081a 0x1b345bd405f8a16 0xf143ef8a3b0e3a 0x2fbc2e68ac5032a)))))) (q (q (q (q (q (w 0xc041ab8c05042e 0xe3435d86bf0df6 0x2cfc3a384c10b46 0x1cc012830514ee) (w 0x3c425b814d0de2 0x34e47098a8d0822 0x235434b88ca813f 0x1d844178a3b10aa)) (q (w 0x2bfc36687df0fc6 0x5e46108b7b0c32 0x51618280db1942 0x2e41b78bdf116d) (w 0x6ac63a837719f6 0x5b42c28195028a 0x27c25c86fd011a 0x34e425b8025060a))) (q (q (w 0x1bc42e78e1300e6 0x15840bc84b8811b 0x9402f808d0a8a 0x148c69c84b70a16) (w 0x14c403985330a5e 0x1bc42e78e13151a 0x23600a8bfe80bf 0x2a340468e4100bd)) (q (w 0x14bc2918d391c26 0x28fc35f80cc80bf 0x17c01f409f8e8e 0x17e755803f862a) (w 0x2b041b689851101 0xe647698a2d12e6 0x1b4c18280db0dca 0x32f42c240cd855e)))) (q (q (q (w 0xf220a2c1ad17d6 0x216470c87e718c2 0x120c24c88f70a6e 0x3cb20a6c9c3055e) (w 0x5342be85370a4e 0x15740a288a1034a 0x536012830512c2 0x33444087ab19e1)) (q (w 0x2cdc0a684b9145a 0x26fc4dd80251d62 0x3364e182af136e 0x15143ee80ff1aa5) (w 0x6a42be8aff11d6 0x3cb40a0844b032a 0x2b0c39786bd178e 0x301c01285390702))) (q (q (w 0x2d6c6bb88ea8283 0xe6437285450abe 0x87c3168baa829b 0x2e343c58a53061e) (w 0x33c40a6863701ee 0x293c41787a50f02 0x1f743ef87e11472 0x50446381a115fe)) (q (w 0x9425c86e50732 0x26ec36989bf0036 0x50660389c3055e 0x15740a6c3dd18b1) (w 0x1cc60381411e12 0x270c4dc89b7019a 0x301c0a640cd8036 0x19ec45f41418aba))))) (q (q (q (q (w 0x21544b6414d8e9a 0xf2427387e3139a 0x15f42c08483032a 0x4014464416d855e) (w 0x273452586290a6e 0x311a0bcc4e70a16 0x1cc0b6817909f6 0x25842fd85cf0282)) (q (w 0x149c04641418aba 0x27520b6c5371e02 0xe340a0817f89ce 0x50600d855d029a) (w 0x280a046c0190119 0x2db4046414d835a 0x6360d6814d17d6 0x5e629a817900e5))) (q (q (w 0x59a10bc4931ab9 0x139c066421f9846 0x6ac0bc8fda84bf 0x8bc47685451496) (w 0x214c07b80ff18ca 0x293c3d28c850b72 0x343c3ee87e11472 0x1dc18280db15fe)) (q (w 0x274401283990dca 0x87a0bcc2af139a 0x85c00480eb010a 0x23b40b6855f1b7a) (w 0x6540d0819d1192 0x5e64ea801b02f2 0x65431385bf15fd 0x1cc5788b6d0e52)))) (q (q (q (w 0x2a0432b867d1582 0x135407b87cb03e2 0x2f1c204855b0d7a 0xe64372801b02f2) (w 0x275415789cd004a 0x11ac3b8809282f3 0x29c0038c6501fe 0x321467888530b72)) (q (w 0x28e452787a50ee6 0x1f843f181f703e6 0x121c44f8d0f0fba 0xabc0bc88a3034a) (w 0x97c4e889d5139a 0x50425c86e50732 0x36c06680771672 0x17ec2e78025060a))) (q (q (w 0x17e18a803f00be 0x3772049c5390319 0xc5425b803f00be 0x17e75289b8807f) (w 0x308c0b380850931 0xfc37840a78012 0x3363818824807f 0x34ea01fcd39007d)) (q (w 0x197c72b4141802a 0x1cac27b808c82f3 0x409a0fbc7091242 0x192421e421786ce) (w 0x87e48d8a4d18b2 0x97e29685410119 0xc143788f7b0de9 0x9601f82e5004a)))))))) (q (q (q (q (q (q (q (w 0x23201fc3591641 0x23b2163c5290a76 0x215448a42f99282 0x26dc4e689d51146) (w 0xda41e28d250fc6 0xf3e1b4861a86ef 0x1b4438d87c30b79 0x305c2ab808c881b)) (q (w 0x1ec2225c14d0b02 0x36c55b85bd0622 0x38aa188c2cd060a 0x57455e444d9d8a) (w 0x3fdc03989a117c2 0x32a463088eb033a 0x25dc039446392f2 0x28e44408c71187e))) (q (q (w 0x31843df876b0aca 0xd9c5c582ed071a 0xb3423188c701b2 0xcbc08283150daa) (w 0x270c26e89b70dea 0x1ba430489bb0c16 0x1bc47878f1f12f2 0x11ae2ae84d288c7)) (q (w 0x51445081a506ed 0x157410b88c71952 0xdde16689bb0daa 0x3f644b18fa5202d) (w 0x1e42236c55d1652 0x11c63768315065e 0x94236837700e5 0x3c7c4bc86090c16)))) (q (q (q (w 0x26e4238846b071a 0x3bc21bbc6f108c6 0x3fdc0398b79068a 0x3e7c47580ff033a) (w 0x11ac1c6847106ee 0x1ba423189b90aba 0x18247878f1f12f2 0x2f5a1bbc6f10c16)) (q (w 0x38ac3a3842308e6 0xcbc18a4463993a 0x11ce5288cb688db 0x157c4ee447593fa) (w 0x12d438f449b91e2 0x2a5451d8a4505da 0x119c52e44b58da2 0x2a4c2898f110cb6))) (q (q (w 0x1744314871f1d16 0x1a4c21b865a88cf 0x157c4dc44378d1e 0x1f544418fb911d6) (w 0xc541cc873b111e 0x1bd4196832f12f2 0x26f44e189c90cb2 0x12de2a28377004a)) (q (w 0x12da25cc6fd1655 0x95450844b79c52 0x28f46e0868f0fd2 0x293c41888551af6) (w 0x21d443d887d1b02 0x162c3708b8114ae 0x174431486590776 0x119441242558dfa))))) (q (q (q (q (w 0x1f6c286851308ea 0x2cdc12a904306d2 0x16444df898f0dfa 0x227a266c9c30da6) (w 0x23ac4508d7714f2 0x85c4638f07028a 0x3c7c4bc8399059a 0x1b8425b84cd00e6)) (q (w 0x26e43698025137a 0x270c1bb89c908e2 0x51671489b71d4a 0x26ea238c4dd1371) (w 0x270a0a2c1450e42 0x944de802b1c52 0xcb44bc832f062a 0x227a266c3771392))) (q (q (w 0x122c51c89c30fba 0x26e479688a11f72 0x15f469b88dd197a 0x13340398531017e) (w 0xcb41978979062a 0xddc4e48913096e 0x34720a2c6f5028a 0x3452197c58b0ba2)) (q (w 0x404425a43778a66 0x28f225ac6291476 0x12de1cf890b153e 0x1336256810f09a1) (w 0x2242269c3991fed 0xe6459044f78342 0x101479044fb859a 0x15060d68ee08a77)))) (q (q (q (w 0x5ba2bdc5370299 0x26c04e8fb302da 0x10401c8f8d016e 0xca020c085034e) (w 0xd2438a458f946e 0x1a0c7bf84bc8b47 0x948098fca8b73 0x81621382048b7f)) (q (w 0x109e01285571939 0x12722e6c5d11961 0x36d20e8c3e903a2 0x127616383e99efe) (w 0x15b4519847915cd 0x1a8c320860e8bf7 0x102623784091646 0x1662307cc690629))) (q (q (w 0x1f230dc62d1dee 0x2afa316c0b50066 0x3bfc432463781da 0x19f6372839910de) (w 0x1f744a389111aa5 0x22f46b783cd16fe 0x134c18a8db101de 0xe94372871701fe)) (q (w 0xc52269c19d128a 0x374c26946839986 0x251c2ae895e89a7 0xcc4078894309c2) (w 0x255c18289030dea 0xcc66e9894509a6 0x12942ae8e1b1b61 0x138c7fb8947062a)))))) (q (q (q (q (q (w 0x67419889530dbe 0x134c1cb895701fe 0xc52198cdd3128a 0x35bc1b484d381de) (w 0x14d478b46938e2e 0x317234bcbe71d5a 0x124455d46b98ab6 0x19d471987488da7)) (q (w 0x1d6636887628ceb 0x14023b0cb550629 0xc52280c42b0ace 0x18144a442dd85ba) (w 0x1dc65a683148ec7 0x64c65780951845 0x29b23b9c9b5031e 0x9747a540ef81de))) (q (q (w 0x68406c83648ef3 0xd1c2498f768f23 0x6ac68b85810ab2 0xdf418a47938292) (w 0x7860f0831486fb 0xc520ebc1d70629 0xbfc18a42fb85f6 0x1ea6513831485ff)) (q (w 0xc523edca290629 0xcac18a42fd85fa 0xc0618083148657 0x3ca181c3030629) (w 0x3ac18a40f385ca 0x396072831481d7 0xc52074c0e90629 0x3c418a42f785ee)))) (q (q (q (w 0x76e0ed831481e3 0xc52194c3290629 0xb941c242d985b2 0xbce1798314870b) (w 0xc5216dc2db0629 0x79c18a41dd83ba 0xcde172833683cf 0x7b20f4c2e503d1)) (q (w 0xb941c341ed85ca 0xe061c08314870f 0xc521bfc37f0629 0x2d4c18a48139676) (w 0x214e5858314909f 0xc52441ca9b0629 0xb9406548919686 0xd601a83148197))) (q (q (w 0xc5244bcaf10629 0x309c18a48bf9856 0x23de606831491bb 0xc52067c0cf0629) (w 0x331c18a49119a02 0x245665d83149227 0xc524a3cd3d0629 0x36c418a4949951a)) (q (w 0x25b66b5831492cf 0xc524c2cd450629 0x2b8418a48b99172 0x280e57683149343) (w 0xc52513cc9b0629 0x1ee418a4a2995fa 0x206640c83148f73 0xc52516ca8f0629))))) (q (q (q (q (w 0xb947064a339c1e 0x268e4d18314946b 0xc52522cc110629 0x3acc18a4a4b9586) (w 0x295e1728b3294a3 0xc52461c8c30629 0xb9475e4a6d9566 0x2a06541831494ef)) (q (w 0xc52541ca870629 0x29c418a4a879e9e 0x2a367a6831494e3 0xb7a547c2e51709) (w 0xb947a142df85ca 0x2a7e73383149537 0xc52559c2e515b9 0x2aac18a4ab796d6))) (q (q (w 0x7be17281ee9557 0x3b0255ecfe30629 0xb9411d4abf85ca 0x2b065dd83148477) (w 0x3e82542ca850629 0xb940524ac385ca 0x19be172866e814b 0xc5228ec51d0629)) (q (w 0x171418a41438286 0x241e17289068b8b 0xc52562cfc30629 0x322418a40c38186) (w 0x16262c4831495bb 0xc52570cdad0629 0x2bec18a46558caa 0x2bb660d831495cb)))) (q (q (q (w 0xc52023c2e5008d 0x64418a42e599e6 0x2bc65e183148323 0xc52109c2130629) (w 0x325c18a409f813e 0x3be077831495f7 0xc564eb8025139d 0x28ac57ec4691049)) (q (w 0x2072585c6fd0e6e 0x16b2591c113021a 0x2cce31f86a7088e 0x2e9a426c0dd1099) (w 0x22942a282b3090e 0x14fc6c783470afa 0x85c46584e71396 0x176c34385910daa))) (q (q (w 0xac4f483990cb2 0x1bd43908c24842f 0x85c4ee840b060a 0xce466289c08e43) (w 0x21a440f868f129e 0x21b442a88671476 0x21945278d6514be 0x1b1c36c86ef15b6)) (q (w 0x1b2c53443398dfa 0x540078f5e929f 0x158472181f69383 0x277c1578fa91c9a) (w 0x29a61cb802513ca 0x1b1256dc2af1aad 0x1f7a59dc71105b6 0x24e259ecc7b0eb2))))))) (q (q (q (w 0x2a4c788877b07ce 0x29b2549c6291476 0x119a59fc8911782 0x1ad435782ed0f86) (w 0x214441d82eb039e 0x119e1b485d1096a 0x1e7c09587bd1be9 0x3da435887b1009a)) (q (w 0x22043b582ed145e 0xa8c233840d16ca 0x162c06f86290796 0x1dfc3ef82eb039e) (w 0xda42e884b51076 0x10363578e5a85d7 0x21ac05e8e1b1c7d 0x3efc2ae84a51cc2))) (q (q (w 0x142c63687a2817b 0x6a44e2816f048e 0xabc48981c3189a 0xdbc46b836906ae) (w 0x27d43148953190e 0xd747344467942e 0x1e7e0fc8b1c896b 0x1b4454a8a3b1c61)) (w 0x1d2c2ae840a8f7b 0x1f7c1e2838d0df6 0x287c0d080d90f7a 0x3e1c3670dfa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,3800484176835083935785),(17,11953868503918762827785),(18,2040039),(19,10773348923201055662093),(21,4686036006804967055413),(22,1126026365982359730),(24,128450877253388956818538501),(25,7674638256168252850309),(26,846777894210412596),(27,5131994375935777747448446611333268),(31,35061136430830904479580180),(32,594274090268376349869337616517),(35,1040449169988845621),(38,108203214755541699262603271),(46,15436669071),(47,14363033672),(49,7342659925882862485639),(57,16913473660),(63,69288544868722721246115820953237954577),(64,1207024624592855044),(65,72544072541029185182908548),(70,131956026753228),(71,108313439338637),(72,111225861386506744732450857),(73,1139542661549760657),(79,631421359718993665210981711924),(80,7637807826662960914582),(81,113260906021007),(82,628950013702623342920736612405),(83,39881302521181483182598833949612605573),(84,139102650622109),(92,963856090553565245),(93,129660319644891343849947155),(94,1148557007630540962),(95,16980361435),(96,69823915677937124003561619),(97,127008962437172),(101,100067571884085),(102,2576170584953465835903058050564126),(103,968361341596360756),(109,1491011),(114,86321663205428),(115,1080981019094589574),(116,117107988783156),(117,86321663090740),(119,544757999005658408721193205812),(120,117107988668468),(121,702643465285042229),(122,1031442526463230085),(126,32038969473756370651242500),(128,126035128889807458127020068),(131,1396163717401862163),(142,963857191810539654),(148,139102516387987),(150,13134550210372281212969),(154,9408866416518707298436),(159,226507918540831),(160,981900731069595794),(161,9335083923479846879284),(162,16711491656),(165,7748766872050815147554488925798470),(166,120960037658769),(169,80273342496853),(170,10604380193),(171,999917328669073543),(173,4888610422728648514998616997470353),(175,1040449725516660871),(182,131956228079773),(187,16107044951),(188,2576175538829833561149505236582446),(189,14899847328),(190,1387177408398270484),(191,131955623329865),(193,48060594305461619596001413),(194,122060220833927),(196,62871189992352237745176712),(198,1080984871277666449),(200,5172564143276018035603335202086964),(205,10330316304961767612424),(207,139103657238630),(209,1441220607818833937),(216,419247152002633912475140212974032112369668),(217,9372031484513433788581),(218,132505580855441),(219,116561924366501),(220,1139543211641372845),(224,80273342496889),(232,257522057164249040121491521541),(233,262460819671553603842240454660),(234,10773348923201055662084),(235,95119098552372),(236,1139543212245557417),(237,92919806599220),(238,125905424130100),(240,95118829854772),(241,1753209),(243,125905155432500),(244,774711505958502453),(245,1026915284316102788),(246,1026913085091250229),(247,4807386691198985414621306823934005),(251,9408979020253958357180),(256,262460819745340580137078677510),(257,262474118076930293647676858374),(258,1139542662422692059),(265,631419243840446822990715346996),(267,4340750126107390845617840769654837),(268,1035923583082487942),(270,314474553264290111771061764137),(271,9408979014206443143254),(273,1052319159539291687197358874665),(274,1139536064345866327),(277,77078245444448234050519202),(278,126455716831369),(279,14698602646),(280,7181353014),(283,75264081708555524902273188),(285,9335020892325376311349),(286,38388006963242140734758953),(287,1769972931565568044),(289,14228414585),(291,10920940906132697063460),(294,11363757363134139375652),(296,102266259734690),(298,21104030021522241120936937458699518024),(303,1139542661952815261),(305,1139532216122589270),(307,105016045478050),(308,1085498367650955437),(309,9335097462319832858797),(311,93696104915636158239940630),(312,851282595832676493),(313,1135037413527748797),(314,5132068672287477158941551637012628),(320,140204712886445),(321,70622499146272975151635090492348579887),(323,139101979844796),(325,1080982120351064196),(336,38387453479833145385943057),(339,14020088513050675093573),(340,111225787599515054718165033),(344,16107044949),(346,277330607474187983474303238160),(349,6383334645262242160775),(355,1139542661952872654),(356,13208364209366676987945),(363,14646976032994075500562),(364,12282388532),(365,12550823988),(366,12013690932),(367,626464157809068221714939428917),(368,968375087236694163),(369,933442456770242035414397665302),(370,1085494519158644788),(372,1387141674136010772),(373,170160459558582872646378147664422525796384),(376,14130714927699797540944),(377,101716839276596),(378,1116972980930379849),(379,103916265185332),(380,14228373534),(381,846777896962129972),(382,846777896961998900),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(387,13577312605488242360361),(388,1711436585126035509),(389,1396149973036613654),(390,1022574140041488761575365337126),(392,422001312795394800300169552841032769847337),(393,100066162040855),(394,116556286443604),(395,1139534965237276850),(397,7563957790076728098952),(400,69520245219352135872135336),(404,101717107875892),(405,136901614297140),(407,37783101291044113199169589),(408,6198777113834055598111),(409,69219231389185426411004063),(410,136351858475049),(411,136351858360373),(412,2576175541247758991868556340953154),(413,11437512783995016241174),(415,1035923583082487951),(416,1270082716897075218),(417,126035017979635242799349786),(419,139102180843665),(421,8892375593003582464162),(422,131956831363177),(424,105015844151461),(425,1139543212446818480),(426,8560329705974398378119),(429,32038969464750270773895174),(433,14020088509750529450013),(434,11807303344999421444116),(437,125358352932996),(440,11363433064927097757716),(441,940927521831035346569444827156),(443,14295474323),(444,10921553434718440333350),(445,9335137989765186732189),(446,103915459944500),(447,139100905906228),(448,139100905775156),(449,77078356138405333248000157),(450,851282595698409525),(451,138551149953077),(453,8449590687589824315597),(456,1751958533391613983),(461,1567320846287667228),(464,15385156547615750807578),(465,4482878044082744748514611005898892),(467,860288145685758111),(469,1148522919883980959),(475,628940642055373859503874424974),(477,13245334270803194994789),(483,314474553264204520835401515040),(486,175926021685277),(487,4686036006801745813524),(488,13208440776058102145091),(489,4685936917164583174191),(490,16107864176),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,1139532216391024753),(497,886400735609443500039457857577),(500,8449599697538193727694),(501,11953868503918762827780),(503,8043739796118229385349),(506,16644751480),(507,125358017388676),(508,125358554259588),(510,108203214796074095909396553),(511,108203546837467422882717769),(515,12027664488512367419398),(516,41210956519372225202632504529447657640),(517,2031830),(518,13208422760010325221414),(519,9335178530960543686844),(520,131951194325124),(521,126457663250566),(524,136905372393641),(527,8080390062947265814670),(528,15053020595190753755202),(530,923326993851793540),(531,140204444614875),(532,932334193106534532),(534,11437512784544772055078),(535,986377388634980484),(536,80273342496855),(538,37783433336941040001228877),(539,500914421643819640010615308132436888911916),(542,1148540514888941654),(543,3969690555134157295794631275832246199942234148),(544,703177750449056501326776868884),(546,508962286787174429),(549,9408920462459458003089),(550,9408965509455546138823),(551,14362288214),(554,1135037413527888044),(556,139102651064468),(560,13577312602189103489072),(561,631425591586632689060641669276),(563,5030631861839441787867212268109885),(565,140203370668222),(566,136901614182452),(568,14361993288),(569,14130777986341253455932),(570,38388006967746293205286972),(574,732933046702085125956226564104),(578,968391031832961181),(589,1026943317298561054),(590,76473413559224851750363342),(593,314473646274736963220564008998),(597,138552693194873),(599,16644751446),(602,1842040974185308206),(603,4686036006804967096351),(604,4686036004052832485408),(605,4612217475622701891606),(614,122060220391571),(617,117108525670452),(619,86871887847452),(620,16643711061),(631,262471398953210985346937094171),(632,9408969982263881269300),(633,1072091741612741830889848610857),(634,126035128804232467466305562),(635,10470162465),(636,1441255792191021088),(637,38387674687635794681921556),(638,995397782834733202),(639,1130529965207118029),(640,140203169374423),(641,1004404982089474194),(642,314471832295522556093642702868),(653,262471399174598936929398964252),(654,828762946817654836),(656,14228070484),(661,66196547783641049131622548),(669,172882219891467661308025218158220500336679),(670,9408879927314166833284),(672,132505916383377),(679,13171538280711226884156),(692,120410818715796),(693,140202430939295),(697,1148550410023714975),(698,14362574876),(701,13758603409),(708,828762947891413044),(711,596749969941091719748711989381),(714,1032506373524700886170258415676),(715,881448370804924729788666781701),(717,107598678045244540498288645),(718,107599010140684363212816420),(719,136349240836228),(720,314471832996706020120186093616),(721,1144052860663316669),(729,911158024905830677678376951847),(732,69219046912735840793067560),(734,11363757332347545362452),(735,1121518367436087456),(736,3136216737648075898897),(737,1736825),(738,1080950232232017972),(742,13134644792563942072388),(751,126459139006569),(763,10921017467326362361892),(765,1148557007630516431),(767,277331515939669825596911108140),(769,35665525535645875243835414),(775,846777896961876020),(778,569519521387291336055482212502),(781,7464808182514804135206361469042733),(783,10920940921525658525704),(784,963859940253941892),(785,4686017994055792066591),(786,107598235323386772274356229),(789,279807395833728110513388732462),(790,62870636630567370907304070),(795,7859069666459330330664),(796,13429788193594314162220),(797,37480722248663321169739820),(805,1387155418165714973),(808,2031701),(809,136353804877944),(810,959370085729984564),(813,279808000370424893023302664236),(814,1860056473280561207),(819,21104030033901339282340340698035241020),(820,13503584177088541343790),(821,311994441502579288907440308268),(823,7859236321088033054773),(824,8892375605650314879142),(826,9408965510005704491183),(827,8892407117650882560162),(830,1697926885889466390),(832,9408979020254427988142),(833,118211795460148),(834,1144045712428351662),(837,8117499742019411763350),(838,1400666217383387189),(841,7859069662059672608808),(843,76473450403171750846398504),(847,8892393620597372477615),(848,13245334269153927553118),(860,132505916858575),(873,139104395968717),(889,136905372770488),(898,9408924972110560288927),(899,9408924963311849930914),(905,1017933926738911410),(906,1144052860663316666),(911,1711436585126035516),(912,529876724378343600836999307317),(913,1441220602986995729),(914,14363033684),(918,1441185969645740053),(922,7748194942240954539450896461873196),(924,11474446838078146068542),(925,1720444884026638398),(926,4685968442362444513312),(927,1148557008099885213),(928,7261734054629726861080875672330310),(936,1117014217918627960),(937,1396185707164516383),(938,1751958533056086060),(939,1787965337157812228),(940,15385147558008749203476),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,1121500773102043188),(945,9187564044321932738600),(946,8523395679382683246727),(947,124826092160020613624643610),(948,3514653),(949,3547445),(950,4685720720192743718944),(951,3318029),(952,1121499673590276148),(953,594278321250454555242496442513),(954,1032508491542867359161358131241),(955,118211795673247),(956,911162256773433676025727131685),(957,262470492037476332793191841836),(960,3449113),(961,15237582630762551107615),(962,3514649),(963,3547417),(964,3318043),(965,6287839163020111044943508718927876),(966,3416349),(967,15237582629114559127646),(968,1441321209106374685),(969,9335007351839747350612),(970,38387564200851425773150249),(972,3252517),(973,13245334266954702577686),(975,314474552710793190325012996128),(978,3449129),(979,3481897),(980,828757449729155124),(981,3547433),(982,14499618272979467206722),(983,14942340130748496445506),(984,1783483730447679532),(985,1819512527466643500),(986,1842030525603495980),(987,4686036011203080773682),(988,1139543211641249844),(989,15435874389),(990,15385147566804842225684),(992,86867257655319),(993,74958013056134168332115997),(996,881448370989392170525762625604),(997,279796514062347898620161081366),(999,14130777965446639697951),(1002,3547447),(1003,3252551),(1004,3318085),(1005,855785096552300596),(1010,69823878793456175839592596),(1011,3547457),(1012,3318087),(1014,3318109),(1015,756685010740740136),(1017,1026900988382969956),(1018,729663412976517192),(1019,1117020816129425449),(1020,9408924972659376775344),(1021,3449161),(1022,13577312605488040976401),(1023,8486502191235264528518),(1024,954843394345042004),(1025,1134987379439861884),(1026,14610298737421724516418),(1027,1143994578694602878),(1028,67102393593621030745907342),(1030,3800484189479467655209),(1031,122060489285767),(1032,140201692487825),(1033,846777897297674292),(1034,9335137996365948010660),(1035,10920940906132227260433),(1036,139102516387892),(1037,57126209620345600900317216),(1038,963850593599782998),(1039,933445177517486532621052477519),(1040,819735405523927094),(1042,262472003637517751443241058334),(1044,1035908187637710950),(1045,1391629878520086536),(1047,3416421),(1048,3449189),(1049,3481957),(1050,139102516822212),(1052,77078356138429524517249186),(1054,1040449725718257799),(1055,3481959),(1057,1720444884563640379),(1058,93095700780472947628744754),(1062,11363716796102272688133),(1063,1121499673590530100),(1065,6789226065278165745716),(1066,3481969),(1067,657604719426961424),(1069,32702415028987521927355516847590045967915260461060),(1070,80273342496840),(1071,38388006967746293205008422),(1072,139104395944149),(1073,1032518465439133596883513319444),(1076,314474553374993101358751350844),(1077,139102516822164),(1080,7707882690308159222093468123693116),(1081,36574359997418663395590176),(1083,72845455256526777952116878),(1084,15435874391),(1087,15790975927630359339028),(1089,9334881264244320411700),(1090,121509860581509),(1092,67103463518288104782012558),(1093,35061136435335603819905044),(1094,11363739317949035880468),(1096,851275997957562420),(1098,38387859407305048609521695),(1099,1139514621251829812),(1100,13134969046239419998249),(1102,2576123533257043504861685594972177),(1103,1441221707330674705),(1109,132505916792991),(1110,13577366650333441073193),(1116,1121500773101920308),(1117,1121528264047493288),(1119,9371774752391269875764),(1121,1040432130579152948),(1122,125352446599209),(1129,118211594215559),(1134,77075810226505035684167732),(1137,1261089811427672072),(1140,711649014467035166),(1146,8892393607403165769904),(1147,828762948495392820),(1152,923324245609709713),(1154,15053034108739421585474),(1155,85771907293237),(1156,13208440776058035019846),(1157,175930383761439),(1158,120410818740383),(1159,1032506372676056076587421311017),(1160,77078356138419625489850420),(1161,9150431829659867054132),(1162,564567156693471044645457993780),(1163,139103590449315),(1164,11363937525265336819765),(1166,126458266828947),(1167,120410953392288),(1168,140204712763580),(1169,15436775526),(1170,139103053660244),(1171,1035948325248606342),(1172,1117012568181407864),(1173,9408974517204690960591),(1174,1139543210634485821),(1175,11474446838078146199614),(1177,4464580473187998277652),(1179,4103505915361204218941152709762555478542745641),(1180,126035128889807458127282244),(1181,314474553374993101358751350876),(1183,1441214007326769193),(1184,10603896862),(1187,1139543210634485812),(1188,125358620958772),(1190,981902380739707084),(1191,38387859353233814460817437),(1196,8191322758108935544991),(1197,1787969188669833225),(1198,563012082606710825),(1199,8191322759755786788996),(1200,140203236450511),(1201,140202162659535),(1202,89464237222577361335427080),(1203,7859069662060276514856),(1204,1720444884832075831),(1205,1711436585125765173),(1206,64382089098034530724585524),(1207,63477898356985088577031112086896042078),(1208,4464643549974282149956),(1209,4686036008454570074160),(1210,140204713058511),(1211,14020088513050473963580),(1218,959348643239198748),(1224,117112082899092),(1226,140202699489415),(1228,101167352012950),(1229,125358553669749),(1230,122113314206249756928679968),(1232,628948804001927862462910095412),(1233,855784545856962612),(1234,9408663734191356371094),(1236,36574359943347429515198493),(1238,1116972980930379896),(1239,138552828133500),(1240,38387859407305049414828063),(1242,932349587141869713),(1248,981897982155931678),(1257,314468205850073573737623715848),(1265,1139543211775336593),(1272,38388006967746290587762736),(1277,16644735096),(1278,14093884498193834369118),(1281,8449437548707335872564),(1284,4686036011203080994878),(1286,1441220607818932253),(1287,14362001493),(1288,1819524075560099884),(1290,38387674840760930791579668),(1292,72241804080033096134967464),(1297,1441184869798633501),(1298,626473226892776360600414953525),(1299,990909030103818292),(1300,828762947757178932),(1301,14093884498194169839678),(1302,7859209280796557885492),(1304,1387155418501275701),(1305,846777346602336308),(1306,103915594154037),(1307,1085469776657268881),(1308,3383607),(1309,3416445),(1310,14093884498193834369086),(1311,140203706269907),(1312,36574359997418663529906208),(1313,544759509646406076895413289100),(1314,626473526762809309505466318900),(1315,1139540462862508180),(1316,11437512784544503603222),(1317,139104999415860),(1318,140204713017564),(1319,3383679),(1320,9408979010355400523828),(1321,1261054626854256648),(1322,38388006967746293205008432),(1323,85767611654165),(1324,1387177408264028189),(1325,8744711522236567945300),(1326,108203214782563847118823494),(1327,4686036011203483729982),(1328,3121473),(1329,1148548761762881695),(1330,140204712886460),(1331,124826276857169123924820030),(1332,2843689419945068117250077324073857376147726358),(1333,9408668240540568117398),(1334,77075441242078467832651828),(1335,18740564052032768300023828),(1336,9408979014202550378548),(1337,14698152091),(1338,14698602631),(1339,1080925488924762133),(1340,2629943),(1341,1139531116677685405),(1342,11363739315200122454036),(1343,1139543212245614780),(1344,846777895552704564),(1345,631407152995700067127346233396),(1346,959370087072161844),(1347,1139527816062410804),(1348,4612208498112744235040),(1349,120960709206164),(1350,1139511871331786804),(1351,631421964071074372251165098037),(1352,14093884496544902553647),(1353,4649875533854591027643909413584288548213080108),(1354,3416373),(1355,1139543211641512124),(1356,1139543210634739869),(1357,860291444220592181),(1358,1148522920622260386),(1359,1040435979809529908),(1360,210560637861920),(1361,34155880916661280966967316),(1362,8855193845888011018268),(1363,3449209),(1364,14363033721),(1365,66498779337645338905329716),(1366,36574359997423614150819857),(1367,126457663250599),(1368,3383655),(1369,9335083945472764264501),(1370,9335137999664684245200),(1371,564567156693371954458539565108),(1372,8523395679379461947524),(1373,139103120785613),(1374,959367886638841884),(1375,702644564997996597),(1376,120960574447668),(1377,68916630976850957016530997),(1378,8449568153646620778548),(1379,38388006967746290587664416),(1380,391846156621488159),(1381,136904567095465),(1382,16644735060),(1383,11400650854583918886972),(1384,309521886338902304169849552916),(1385,114362967908509),(1386,4685743240939793858592),(1387,38388006981251042155921440),(1388,1337602078234935316),(1389,34155954712645874571542550),(1390,9334773163559008436276),(1391,11843372709052802367539),(1392,950360687451996212),(1393,1139538814199095509),(1394,7822090597270244720668),(1395,140204713033950),(1396,38387896201690914952200230),(1397,139650191532151),(1398,66498779134963013769019444),(1399,9335034404227326812244),(1400,347126400220972720893749396340695752646708),(1401,139104060145821),(1402,959382182504931349),(1403,15301640277),(1404,15385147574505182167100),(1405,990909030104014900),(1406,274854728760860953956114251806),(1407,1441221703438303264),(1408,131956697145449),(1409,11437512784544503603238),(1410,62871706505693199774892168),(1411,1396185707164639270),(1412,13134545706772720951337),(1413,519972560685220444057103921903401056059422),(1414,1035947775090065607),(1415,33854018585804027250196524),(1416,75262642858011976906588310),(1417,4686036011203080978492),(1418,549700692145365843257385468049),(1419,314474553190377011044069670941),(1420,1823994134915096582),(1421,8855464076159572877366),(1422,38388006873147058443042848),(1423,35061136435334504106983456),(1424,35061136435334504106950676),(1425,7896030709700805820502),(1426,59488916131983744046680402108340305926),(1427,1148555905367113890),(1428,9408979020254428192974),(1429,4612235516959112167456),(1430,16712007752),(1431,14020088513050675388461),(1432,1396180210076278806),(1433,8892375604549393973412),(1434,4503148070659668846165739286274198),(1435,1080989263283986504),(1436,117661971955785),(1437,1148542163887808564),(1438,309519165370220336678976094228),(1439,42373604926609097886983108837594243124),(1442,136353804632183),(1443,1148538315798208669),(1444,85767611809813),(1445,9408965504507206557855),(1447,15385147558008749203492),(1448,117112081784853),(1451,10920936402533539455012),(1452,1396163716931960863),(1453,1720444882952634419),(1454,31133566403653505653219348),(1455,62870046294216368882516103),(1456,117112081981461),(1457,8560320698775009263749),(1458,1711436586065690677),(1459,89464237222577360865640456),(1460,62870636653085369849487502),(1463,1031445275242373253),(1464,6247526915925048467655973241528370),(1465,10920927395334150496294),(1466,1126024165952250003),(1467,175925887311889),(1470,11437512780696078565407),(1471,572025877991751711),(1473,122060220833942),(1475,14093884498194169839647),(1476,32702415028987521927355516848328005818250493804588),(1478,2287643989510319243286),(1479,139652204838985),(1480,980563370873363788397086621728),(1481,990910129481449631),(1483,96723437479030160015982640),(1484,17046683733),(1485,34894767854672817329213016283139944084915897188396),(1486,17047388286),(1487,1144035815682195484),(1488,990910129414660256),(1489,118211795779732),(1490,175930249445405),(1492,175932665479228),(1494,1148557009375387855),(1495,10920940906132697063462),(1496,10920981438529343397926),(1497,116558702518300),(1498,2150128559605231334346751075393563),(1499,1085494519158989007),(1500,38387564200851427920756767),(1502,140203907670235),(1503,117658348609669),(1506,3121509),(1507,127008023134415),(1508,14698602694),(1509,9408924967160140628130),(1510,9150553435095270719608),(1511,1144050653183565944),(1512,9664012297),(1513,549710363957796167558068674705),(1514,60150848751903525773131908),(1516,14093884496544566927422),(1517,314470321470415540720478142508),(1518,631425288912419899384035377314),(1520,1139542662422634656),(1521,132506051010720),(1522,31133566412661803815411720),(1523,132505581248672),(1524,4612235513110284541984),(1526,139102919516314),(1528,126451958226985),(1529,9408979020804116889686),(1530,8855473099851636269140),(1531,62870636594538024132509831),(1532,8560320698771720708229),(1533,9408979019151762096290),(1534,140202162569366),(1536,1148539965200261280),(1537,1144019321397559454),(1538,138551150108828),(1539,16980336855),(1540,9335178522162974015650),(1541,1076461478293684399),(1543,819742003734659205),(1545,1085498366040080493),(1546,108203214782563847118823462),(1547,14765645984),(1548,140202162667670),(1550,62871706577752443885592718),(1551,7464558159129905195981896342634544),(1552,131951059410985),(1554,101717040758837),(1556,66497856797758229383905413),(1558,14020097521899197399100),(1560,139102651064516),(1561,8449599695888791535749),(1562,125358553464919),(1563,1135007172124975158),(1564,125358688600164),(1565,1135033560404377661),(1566,138548934672445),(1567,11438129865658947002390),(1568,572025877991653407),(1569,131949516365865),(1570,1130533264211607716),(1573,14093884498192089202719),(1575,115461677007078480159907902),(1576,9408884439714182652111),(1577,125352446664809),(1578,1026920778719633462),(1579,1026937271394050132),(1580,1148557008100360354),(1581,138553766912117),(1582,132506051117263),(1583,140203907580111),(1584,100066161918015),(1585,626473226597632967273738838226),(1587,1139531666299584700),(1589,999916229224538257),(1590,126035128867289459990429732),(1591,2150190453584585897409895756611588),(1592,140204712902846),(1593,1787965339640979460),(1594,117658347823127),(1595,13208332683068297371689),(1596,115463853326544816277217311),(1597,1441214007192395808),(1599,1148536116573946006),(1600,1085489569745600669),(1601,1085497268072390852),(1602,1396180759832092691),(1603,1117018059497611305),(1605,122060220457095),(1606,1080994217999442092),(1607,4422030815271789737242769252040844),(1608,1026918033095172228),(1610,886400735277397602011667947561),(1612,127008022716563),(1614,1148549861811667163),(1615,140203907473568),(1617,11275493513),(1618,14093884491596093415511),(1619,108203030288100962167349295),(1620,140202028032157),(1621,2576128491667288936085707345477676),(1622,11437512784544503578655),(1625,14363033686),(1627,14020097521898996146236),(1628,120960574963733),(1631,14020088509750529458235),(1632,9150553421901131186296),(1634,14093884496544902029359),(1636,968389381894627487),(1637,119860794368133),(1638,1022438075987951764),(1639,140204712583327),(1640,7932987261437885997188),(1641,38387896273771601955577894),(1642,140204712845502),(1643,1819512527466668073),(1644,421967749342159459622661963987299036446724),(1645,118211594518663),(1646,11437841578103627202598),(1647,9408924972660920287408),(1648,107598678076773038438522948),(1649,140202162667655),(1650,990910129817288852),(1651,1441221708136013856),(1652,262463237744553761983627837444),(1653,121510330744904),(1654,1441220604194979871),(1655,8523251546600273993878),(1656,10920940921525859852293),(1658,10367538570177045381128),(1659,7932955736241568268447),(1660,118207567093831),(1661,38388006873147058442993686),(1662,59487456038678643604649163526769541223),(1663,309521584181342487388310724637),(1665,72845418376549429549342860),(1666,2271899778577775274351287710793772),(1667,1139536064346210508),(1668,886400735277397600362601693191),(1669,4686022494353931821085),(1670,981902380337037398),(1671,31434358922440823179313160),(1672,1148548762098712766),(1673,74961592138865116760277112),(1674,120960574529683),(1675,139103052660764),(1676,11843381719552337100862),(1677,628949710696143916159818317878),(1679,7261652348470038079608838326902822),(1680,122060219670551),(1681,1026937827122905220),(1682,3136225748696426758176),(1683,38388006981251042021662752),(1684,1139543212245352635),(1686,8191322758107861598354),(1687,8412697199442405212308),(1688,2941239),(1689,37783433390988081404280864),(1690,257513593355233567821487407121),(1691,999920077985456290),(1695,31133566412661804285370376),(1696,77076954059738447336317061),(1697,1896033036785582088),(1699,108202698242201285109932073),(1700,8892118861433455886476),(1701,35665599345142918205931542),(1702,14093884489945752133694),(1704,954852740999200900),(1705,1860056471401062422),(1706,15436906723),(1707,31132127499066211769253910),(1708,257522660298858163390787092488),(1709,1080995317645164735),(1711,89770933429067899971493926),(1712,7727890247903576009709022910128169),(1715,1148557009375371469),(1716,72845455265533977341075596),(1718,4685968442361504858143),(1719,1134999475543580712),(1720,7859240829084230647943),(1721,9408875423717761073286),(1722,107599010100150317097787465),(1724,130307430326404),(1725,59489565169092874325779411905010057288),(1726,1396172513025081391),(1727,108203214782563847118413862),(1729,8377402724799867251619418779992086),(1730,170427993604127),(1731,131407076188294),(1732,131407277514886),(1733,2576175536713622981926657091674158),(1734,122060220588179),(1735,1139542662422634705),(1736,139102516707476),(1737,1139548160853319900),(1738,285857938298936282707408083334315654616395251412582444),(1740,9408965505606718382214),(1741,18112881625602677411431079099358388268),(1742,8486470663288355209350),(1743,855785096552194183),(1744,14093884491596093440062),(1746,13872514559911377379369),(1747,11363685274753373151252),(1749,1085497268072390820),(1751,118211795796118),(1753,500944830249556484759200505876703185543176),(1754,120960709206212),(1755,13577744952702140219440),(1756,1035925232349929606),(1757,139104060350652),(1758,8523395679379462021252),(1759,968391031162069127),(1761,8449590687589824315464),(1762,1126026915805282482),(1763,1139528913762000980),(1764,120960574963845),(1765,57126098687646040781488150),(1766,139104060407987),(1767,122060220833815),(1768,1130524467044843668),(1770,1441182120549810207),(1771,1085489570752209041),(1772,15938558905564990767164),(1773,1148555360108077278),(1775,140202498253008),(1777,140203907473598),(1778,136353669906505),(1779,126458199482470),(1781,1387155418031472669),(1782,140203706007711),(1783,1657456612388724777),(1784,118211795460244),(1785,16644735049),(1787,1607818055877165076),(1788,118211594543254),(1789,125358687854692),(1790,113810192195729),(1792,175929444237329),(1793,116558701961237),(1794,116560446955574),(1795,14228570166),(1796,1720444885033271351),(1797,963856087936049173),(1800,12214526006),(1802,169330495414325),(1804,140202497794205),(1805,122060220809351),(1806,1396185707164639254),(1807,1400652473152299037),(1808,9335174030110769250472),(1809,16712081637),(1810,1139547610292068500),(1811,1139543212782297220),(1812,16712081577),(1813,9408965509455546138830),(1814,1616862088905768998),(1815,11363716796102272589844),(1818,138003609215111),(1819,35665525535645875176710166),(1820,59486685227873450670415155984895361087),(1821,572025879400980511),(1822,1148538865957093530),(1823,8191322731717166416004),(1826,14227791956),(1827,12214509622),(1828,1071984270166999175),(1829,11437445230550093045801),(1830,11437445230550092947487),(1831,38388006967746293205024816),(1832,4259615217133407037068699517697311712884391967),(1833,14362632313),(1834,1035949974516048078),(1836,89464975227449398050234376),(1838,1040449725516734599),(1839,999916229224562845),(1840,139102651064453),(1841,175930383663135),(1842,8191322743814277611670),(1845,1842030525804879918),(1847,16711606324),(1848,2150190453584401461496005454520324),(1849,107598198429891477224464425),(1850,1693419988264484965),(1852,140204511256735),(1853,631418940022481845457115127958),(1854,440756830163169145189180882972),(1855,14362673192),(1856,14020088513050675290157),(1858,14020088509751603200059),(1859,11363649242107258052628),(1860,1387164214124453908),(1861,1711436585663037499),(1864,1387137825308483604),(1865,14093884491595489198127),(1866,139103052562460),(1867,1783483730783207455),(1868,3991994022093203360272889059534160422334963716),(1869,104465954168995),(1870,15089733919010300411908),(1871,108202919607636518030991401),(1873,1819512527802261548),(1874,14227791944),(1875,1035947774888738918),(1878,981897982156013608),(1879,107598678076772488547999780),(1882,1144034166146474110),(1883,1819512527668027438),(1885,10469679132),(1889,626464157218677831915835392145),(1893,115457101795695841719599151),(1894,1085488470368190623),(1895,13577375657532561621039),(1896,6247705149970195509013553187291140),(1897,38388006967745190941876272),(1898,824248351939559476),(1899,9150409306713055330424),(1900,76775645027646455489609894),(1901,136345281011784),(1902,1117014217448464504),(1903,1117012568382251128),(1904,132505916407953),(1905,1117015316825890936),(1907,8523251546600273862791),(1908,1139536611484385437),(1909,120960977207455),(1911,3023169),(1914,15348222528170928521238),(1917,14093884494345342009395),(1921,13577312604388730724400),(1922,140204712640671),(1925,9408915964910768808070),(1926,74959267587872811111186552),(1930,6752310067929776644246),(1932,126456051982423),(1934,14093884491596093440031),(1935,16711606441),(1937,140204712779966),(1938,419247152002633912475140212972383449022470),(1940,124826276857169123925016614),(1941,8560329707621518287023),(1945,4685896366076239069216),(1946,1139547610292068540),(1947,9335174030110769184956),(1948,262463237855265752722788368388),(1949,1139548160047816861),(1954,8523220018653901873302),(1960,131956831232041),(1961,1139548709736587468),(1962,1130507972356915350),(1963,111225344864159680141066285),(1964,999920077448151185),(1966,1000293939306801620494789812256),(1968,124809201172684),(1969,1396198906136027189),(1970,4523492387239070366872012521046152),(1972,6247244631740855176926266120110086),(1973,115457101777678691008405551),(1977,8194856082979735404881305390972934),(1978,11363716799951167463444),(1980,2031703),(1982,136349911539740),(1983,1031444175731146949),(1985,5387052824449145184297),(1988,1396180759362314271),(1989,77078356138414129341022365),(1991,68916446482411162749247630),(1992,93696437024583479422476329),(1993,257509664014224383754369138696),(1994,76472601825892520235081781),(1996,140201692881056),(1997,136349106503689),(1998,9335137999663073304749),(1999,105015575683230),(2001,1441221702901375008),(2003,11474370266437979136041),(2007,1441182120482775072),(2010,122113314206249756794478624),(2011,79169669439529),(2015,140202162692246),(2016,116560447070262),(2018,117661972742198),(2019,38387748731338709361197088),(2020,37783470270965980770877486),(2021,122060220833990),(2022,945851176566060885467527635054),(2023,11806479219254102499369),(2024,38388006967746290587762729),(2026,1139543212379906212),(2027,269902968529932455462302138396),(2028,140204713033943),(2035,21103746043025966491407435462085197854),(2036,126457864577158),(2037,140202162667718),(2038,118208439771199),(2040,9372081023008816930979),(2041,117112082825373),(2042,1261090910939283464),(2046,118211594543239),(2050,4612194984565083021341),(2051,1139547611030266004),(2052,17046683735),(2053,9187564042126802657476),(2054,4611965270744698748960),(2059,131406069620886),(2060,17046683769),(2063,132505447014560),(2064,6936696433976968110220),(2065,1387177408263913501),(2066,1387137825576951828),(2068,572025875844210717),(2073,38388006967746290453504048),(2074,14056991010046415265854),(2076,38388006981251042021474335),(2077,38388006981251040142417949),(2079,172884213875458018691234231915361341915180),(2080,302206466937805720125092042900195741319176),(2081,4686036006804967432262),(2082,10920940888539839733768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752700 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27240f1855d0e95 0xf141c687c309d6 0x3643de87df0342 0x1f0e1b386fd0df6) (w 0x214650f8a1511f5 0x3f9a517c6fd1ca1 0x297c5048b418a22 0x14645894b439626)) (q (w 0x1042589c36f1686 0xbc0e94b43826e 0x28ec636893906c6 0x159c3a341d38c52) (w 0x389c61843638e1e 0x262a49ccdbb1cc2 0x276447e89e90eee 0x37e41178f7e969b))) (q (q (w 0x30025a9c4a51862 0x1b647654b558aba 0xe8e1d1816e96d7 0x2ea5b6c4970c59) (w 0x154458740bb825e 0x9d435e891496f3 0x9d61c084d30a7e 0x14fe16683671a95)) (q (w 0x27a23cac3990f29 0xd9c1b488cb15e6 0x3c144774af386ae 0x2c1c5be838d13d6) (w 0x37ac3df8a391c96 0x277c0fc86e9059a 0x70c4384b7b804a 0xe3481a8b6490e3)))) (q (q (q (w 0x7c4191832505b2 0x196437e83bb182a 0x28f2192c6290dc2 0x38b4206447388e6) (w 0xe645bec4a30d6a 0x128c41f840c9703 0xe6458386590fa2 0x2e160fc8cd28947)) (q (w 0x6c2325c64b1395 0x7140e486b707c6 0x4aa0d8c2e905da 0x31d44be417582ea) (w 0x129c0a043138626 0x14c19341418952 0x18e0308062894f 0x2cf2254c69f112d))) (q (q (w 0x33d4095469f86d2 0x3c925c5c10503f2 0x16ec3b581fb03ea 0x1d6438e883b1102) (w 0xdd436886590dfa 0x22440f0891283eb 0x2f9c80f8eac83f7 0x152c2a8851a972b)) (q (w 0x2e9e27589428a37 0x38ba0f0c1e10601 0x2afc48e4bab8d96 0x398431b89670fde) (w 0x254c252802510d6 0x17ec24e4637974e 0x301c7fe85b88fdf 0x9445d8637094a))))) (q (q (q (q (w 0x8ea45dcba712a6 0x24e434b82f702ba 0x1bd430288611a46 0x254c25288bb0de2) (w 0x18dc0048011174e 0xe24198809e8c6f 0x24f44708f9f184a 0xc642998181069e)) (q (w 0x34dc2df8d891b32 0x3fac37a8fbf08d6 0x255c3788ce30aba 0x18dc4aa84a51206) (w 0x1d8a198cba712a6 0x12dc56b89510d9a 0x24f43bb88e1073e 0x944a581a119f6))) (q (q (w 0x134407b833112aa 0x35bc45e850b094a 0x254c4818d370a66 0x2e521a7c637174e) (w 0x1a4c44787e71752 0x16e46978a2b0c1a 0x156c470839f0aaa 0x12941a785450abe)) (q (w 0xcc4370863712aa 0x2e9c4a980251296 0xcc65d389530de2 0x39fa1a7c53315f5) (w 0x42429f43318662 0x13c1004109872e 0xd661ac8f74809f 0xaac1d586fb183d)))) (q (q (q (w 0x94e1298b2f0c62 0x5ba1c4c39d1d25 0x104a2dcc08501d6 0x2c3231bcbc914ea) (w 0x1af4267857d09fe 0x17fc234884289ff 0x9ec20645ff9a0a 0x18da13dc6e1198a)) (q (w 0x2512215c0250856 0xcc64a1833109ce 0x12e581804b1491 0xf72349c3810e5d) (w 0x14d454b43dd8a4a 0x2e0058c0e8d2f 0x16ea3b1c5631eb1 0x20344de45bb9a42))) (q (q (w 0x944db81451286 0x2fb40658316901b 0x24a40128ea69177 0x23862aa8928917b) (w 0x3d4a481c46d0de9 0x14c4633872b050e 0x27ac2b28a8e850f 0x27940ae857d042e)) (q (w 0x182c8038be11b1e 0x240c37889df050e 0x277418289e7004a 0x13ac27389cb0a62) (w 0x22ac7b2421789c2 0x343401c85870afa 0x11446bc869d0d36 0x21846c88a47011e)))))) (q (q (q (q (q (w 0x183440c837f05ee 0x1bd43788287184a 0x14c411289e7004a 0x1a6c2708b388d37) (w 0x113c34dc217060a 0x422455c69b09be 0x1caa084c6eb0332 0x24763848681146a)) (q (w 0x1a02350c6a11211 0x2fec54e867f0cf2 0x1ca4646872a8cff 0xb64541831e927b) (w 0x4641078f149287 0x293c2068bd8928b 0xcc24a5c6591562 0x2d8438e49519b4a))) (q (q (w 0x16d4151804e92a7 0x1b1c67f49558b6e 0x6c46378d0892af 0x1adc16782d10392) (w 0x178c17682e90d62 0xc6451f84d08363 0x356a4b3c6f50aba 0x1bd44b38319202e)) (q (w 0x3645d54967804a 0x3c2c2e54a2b859a 0x17bc48745c98b92 0x2a3e4a587a08b97) (w 0x18142d386bb0e51 0x1bcc61c45a78c7a 0x86c182801f184a 0x98c24584a8803f)))) (q (q (q (w 0x18f42d386051c42 0x1a6c4dc45a79236 0x277c00f85a70d37 0x169e10d86ed004a) (w 0x2bfc23e81230f35 0x2e143ee87a1081a 0x177415786591296 0x944ef86e913ca)) (q (w 0x1a6a23ec21b0732 0x1a6a379c6ed0c0a 0x34a433b47298dda 0x122c25481b3156a) (w 0x14c4131801f0b4e 0xe64394863d1c42 0x86c379891b0e62 0x1ca200fc02513be))) (q (q (w 0x7e00f89eb17e6 0x51410b81d91671 0xb7a00fc01f0662 0x6ac09580f71806) (w 0x3b8451a8e0b032a 0xab44528497068e 0x1e8c5b3896503e2 0xa1c1ab87750efe)) (q (w 0x1bd429888390656 0x27744dc8b3900ee 0xcc437885cf0c0a 0x246c00f897d0832) (w 0x2447778c7a803f 0x87c79a89eb06ae 0x2794157802513be 0x18342988331003e))))) (q (q (q (q (w 0x283c4e586f1004a 0x2afc1934145803e 0x2ebc0ae838d03e2 0x1e944dc8c170e6e) (w 0x19646e48ab3149e 0x1f743f089dd0dc2 0x27ac35e86fb0e16 0x1c9c6e68c7b1546)) (q (w 0x189c5798dbb149a 0x401c29880d1028a 0x277c2ee8a0f1396 0x7c4f282af004a) (w 0x2c8a0a2ce6f0662 0x160c58a88891996 0xeb404d82411236 0x8b4253807c8367))) (q (q (w 0x116c05780b30082 0x192404584931b9a 0xeb40d98559011a 0x9448d8ee90136) (w 0x232c29c8763003e 0x22940ce88ef0342 0x6ce0a28195034a 0x8140a6c14d0119)) (q (w 0x23bc29c87630366 0x6840ce88a51196 0x7c0a28195034a 0xc4c0ce8a68828b) (w 0x87c2b289dd11de 0x11f44f5891b18b2 0x7c01289df03f2 0x6ce0a2897d0662)))) (q (q (q (w 0xabc18987cb1371 0x27ac791838d13ca 0x944ef81f908fa 0x25f40d98263003e) (w 0x1a6a0ecc331028a 0x232c5bd81d914e2 0x6cc29885391396 0x11f44f586ed1236)) (q (w 0x7c01289df03f2 0x5160a2897d0662 0x31c2088d9f03dd 0x2c441968c0b177e) (w 0xe5c12f897d149a 0x7dc78288ef070a 0x9041258291052e 0x1a04791874918e2))) (q (q (w 0x7c012891b071a 0x7da063c709028a 0x674063801f1b96 0x277c374831311de) (w 0x15844be82cd004a 0x14c432588ca8367 0x2a540d98c590a72 0xc4c3748a490f9a)) (q (w 0x944ef891b12fa 0x31e0a28f1f018e 0x30244dc85311671 0x31c782891b0766) (w 0x31e0a289030e12 0x5120d9c1dd046d 0xbc439b41d99206 0x1c8478f897c83df))))))) (q (q (q (q (q (q (w 0x31c4f581d91372 0x277c00f89e5028a 0x22ac4dc401f804a 0x51600f84ae818f) (w 0x351a0ecc1dd0661 0x1ad457c41dd9a62 0xf146a587df0d5a 0x81635f82fc83ef)) (q (w 0x27d210bcacb0661 0x318c393421f8d9a 0x8de06881b0845b 0x2a5451d89530b79) (w 0xe2c45e425f8da2 0x72c56c896484c7 0xbc632086a285bf 0x28ca1c2c76b14f9))) (q (q (w 0xa943da438b83ae 0x39ac1e283cb0726 0x25478644a79f46 0x2c3a254c193031e) (w 0x169e4b484af88d2 0x332325c6b516b6 0x39e447740cd8872 0x1ce45244439833a)) (q (w 0x944ef46778dca 0xc143748b450d03 0x176c2f88a008d37 0xc7c10388908de7) (w 0x1c8619482d91d36 0x3072394ca4f1615 0x12346b847398926 0x8aa18dc31b016a)))) (q (q (q (w 0x265412082910a0e 0x124c07781671486 0x134c29980110156 0x8ac38780148157) (w 0x375c16282910902 0x2bc044808b132a 0x14cc269831b0156 0x22481083a28157)) (q (w 0x23ea0b3c24506fa 0xcfa115c8ed09b6 0xec40c989a30136 0x13dc45b8e7d0aca) (w 0x1cc40ca82d9060a 0x2702122c1a1033a 0x1d342ab85610e72 0x36e41d78295052e))) (q (q (w 0xa4616c8e7b0432 0x136c29b80ef11d9 0x1d0c2b084391382 0xebc0ca855d0aae) (w 0x67446f8a9d0112 0x375c2e2429782aa 0x328c64742c582de 0x2bc05982bf0b8a)) (q (w 0x1352057c08906fa 0x136c47780af08f6 0x14cc4e088ed091a 0xa5c16285270a6e) (w 0xea447d837d0112 0xc8c193832b153a 0x237c0aa81950522 0x67416c82451cf6))))) (q (q (q (q (w 0xa4629982f8815f 0x140c0a38dd71939 0xdf4044829102d6 0x39ec46f8a9d0752) (w 0x322a008c01105b2 0x23b426d88ef0aba 0x15402d88fb0156 0x44193876100c6)) (q (w 0x39ec0aa88df015e 0x9140ce819505b2 0x1ea407288e88023 0xc8c46e8a830416) (w 0xca44d18a6b1332 0x67416c82450022 0x81c1c58a6c8023 0xca43908e9b063e))) (q (q (w 0x228a057c3b105b2 0x51e45288b109b6 0x4408b832b0815 0x91450c8dec848b) (w 0x2be16c83b1015e 0x38f44e085611eb1 0x47406280c91202 0x8aa062cbbf11d2)) (q (w 0x16402988b90156 0x237c16c80c500c6 0x213c47d40c991de 0x23b405684db06a2) (w 0xea4055837d0112 0x1640308053153a 0x23bc46f80c50192 0x136c73788fa80b3)))) (q (q (q (w 0x250a055c53311da 0x23b4269896d040e 0xca473788fb09b6 0xb6447780ab00b2) (w 0x1a0c17c405991be 0x44057815500b2 0x3df202cc195033a 0x22dc08b88cb1cde)) (q (w 0x6740d0801100b2 0xa145d788c68023 0x3a2c4568f030cd6 0x1eac51d885504a6) (w 0xabc437886710da 0x1b7455289510c52 0x236446588d50d8e 0x68446888d7119a))) (q (q (w 0x6c06185af0e62 0x9466785650e0a 0x441d88a9f0662 0x9e40fd825080b3) (w 0x3c0c32b866b14c6 0x1cc431488ad1d16 0x2ae1298331055e 0x333430982110b91)) (q (w 0x332c020853301de 0x229c4e68af1010a 0x28ec42a8def0156 0x1b744a8886710da) (w 0x6c06185af09b6 0x171454f8331004a 0xec477385650e0a 0x2d2c59f40ab85b2)))))) (q (q (q (q (q (w 0x1c7c37d850b015b 0x3442057c62912ee 0x21544568db30cae 0x2bc440887d0f56) (w 0x18a44e2861300ee 0x2ac458846713ea 0x9400d80c3055e 0x1c142e28a9f0662)) (q (w 0xb641d88ee70aca 0x3bc6e88b4a8157 0x1044ea80af8a66 0x136c57880851996) (w 0x15940128a17115e 0x316c10f40c58036 0x333c06180250156 0xb6477385c5018a))) (q (q (w 0x159438283b1153e 0x1046e880ac8157 0x22cc2998b471996 0x2b600d8565135e) (w 0x940628c870155 0x171405683310186 0xec454f82d91dce 0x2ae66785650e0a)) (q (w 0x1044dc80af1671 0x229457880851996 0x1642e281a50156 0x1c1454f801b0822) (w 0xec47738117021a 0x440ca82d90aca 0x16627188ee8083 0x44012819d11f6)))) (q (q (q (w 0x68426b40ab8082 0x19e4388874e815b 0x16e40b2888509fa 0x19ec3a640af810a) (w 0x59c54e80af1122 0x237c474815501d6 0x44408c80ad033a 0x65402080ab0aba)) (q (w 0x138c46540418022 0x4401288d70157 0x3efc5d940af8342 0x940d088d7015e) (w 0x1042057c0110082 0x22442e2813703c2 0x6f4382818f166a 0x3b9c7a289a50aca))) (q (q (w 0x23aa062c2d90762 0x14cc47680c989ca 0x47601288fb01df 0x9442dc813d11d1) (w 0x4740b4816f0112 0x85410885c51122 0x3bc0b7411d91be 0xbe2077c02511f6)) (q (w 0x224404480ef09a6 0x47419383af153a 0x31446f815505b2 0x440ce81950082) (w 0x31fc20489c081df 0x1c1c51f8c81057e 0x19b446f80250aba 0x33bc448411d977a))))) (q (q (q (q (w 0x14cc72f8ab7052e 0x47447784db11da 0x237c47d80ef092e 0x9416c819d02aa) (w 0x10406288c30186 0x4605781950022 0x322020c6830b85 0x1a0c02c40af833a)) (q (w 0x67402cc0af11da 0x2c8c26d8ae4815f 0x136c40e40c58226 0x60c0b240c995ca) (w 0x2d7a01ac085006a 0x44c576405580aa 0x134c55e82ff10a6 0x52416c8aa90a66))) (q (q (w 0x2f5426a40ef815e 0x26643ed83a70f52 0x3bc08b855f019e 0x29a057c2d9015e) (w 0x3524246849302da 0x26c07580850066 0x2145b68410810b 0x4340898207051a)) (q (w 0xb641d6831f0136 0xd60758034814f 0x10bc21284291299 0xb644b68891006a) (w 0xd60868113022e 0x1064190807d0311 0x125c012884f02c6 0x6ec00d89311daa)))) (q (q (q (w 0x44c0538035001a 0x67446f403585b2 0x3be26e88ee814f 0x23b2086c19d11f5) (w 0x23a4269811901de 0xb643b882fd1502 0x65401a810d033a 0x6cc47840ef815e)) (q (w 0x23cc20c88f908e6 0x14c316411d804a 0x3f4447c8497016a 0xa64147811d0662) (w 0x23fc0ca838d0526 0x47601288f30022 0x44447784e111d5 0x10ac665413d91d2))) (q (q (w 0xa5409e8033177e 0x47445c831f051a 0xd5c448838100e6 0x29c16c819d01de) (w 0x2bc0ca8035021a 0x69437a88b08067 0x2292019c0af0066 0x215c10589a109ba)) (q (w 0x134c0728a031146 0x266419183a701d6 0x5544588761117e 0x2bc00882d9034a) (w 0x2a044d640358066 0xeb41d388910f52 0xbea053c7db1262 0x280c15d8b691922)))))))) (q (q (q (q (q (q (q (w 0x1f6c1d683a71122 0x2404a841f1dbe 0x39bc47d8931014e 0x2bc0198035033a) (w 0x235a019c19505b2 0x13ac46340358342 0xd2053c0330342 0xce01980a70dea)) (q (w 0xd40d087771765 0x68405580330656 0x29e019832b006a 0x1a4a055c7770b85) (w 0x29a057c5390c8a 0x3b7c2bf40418082 0x157c53d80411162 0x14e40d2832b032a))) (q (q (w 0x3b0a020c033014e 0x3be458865309a6 0x476269814304e9 0xcac0208aa901dd) (w 0x90429c81a50066 0x65405380af023a 0x13a43c9404185b2 0x103a077c1470ca6)) (q (w 0x83c0468f550c92 0x134c29580370142 0x44c29c838101de 0x9d40774037874e) (w 0xec5a14037806e 0x171456e891302d2 0x2cd201dc5390702 0x44c01b855f128a)))) (q (q (q (w 0x332201bc2d90076 0x253400c801507b2 0x1c2c3218819001e 0x292c3498ecd0d7a) (w 0xca40ca8041006e 0x14e40d280330656 0x157c4f14037814e 0x24c427188571236)) (q (w 0x5c00680130036 0x29c019832b006e 0x90c498401b834a 0x1f444285b8806f) (w 0x21dc05b8d03012a 0x22424b82bf06fa 0x22c201dc55f17a6 0xdc01d88a309d2))) (q (q (w 0xca419581950d06 0xde0d280a70066 0x12a458a837d0b71 0x16e402a89ac8077) (w 0x3b8c0458d691122 0xc9c4da8edd0076 0x5aa01dc49705b2 0x21dc68181871dba)) (q (w 0xe9c4488089057e 0xea020c497075a 0xee02085b91dae 0x26c6a4808b1dc5) (w 0x15624b889102b6 0x27476b88090b1d 0x14dc76e8ee3136a 0x3940b4407d892e))))) (q (q (q (q (w 0x1f401d809d826e 0xee458804100aa 0x32406280950315 0x16e40a4816909a6) (w 0x5645fb4041813a 0x1560a484d30192 0x1f608989b50029 0xf6c26d84c31001)) (q (w 0x22c03e881d07ae 0x4e451b805502de 0x16e424b80410276 0x1540b54041813a) (w 0xe9c04482bf02de 0x125c2dc809d0082 0x641ed86c48083 0x22c00a8f610b46))) (q (q (w 0x352404285630ab2 0xe9c15c815b0136 0x125c16c837d1122 0x1042998aa880ab) (w 0x69401d801b00aa 0x654019832b014e 0x2292008c011006e 0x65401d801109c6)) (q (w 0x69405380330656 0x394c4984011806e 0xcc19580370022 0x27e42e68a048023) (w 0x53200dca211436 0x6546fe816d1dd6 0x2282008c011014e 0x69400888b109d6)))) (q (q (q (w 0x2b2008c0330656 0x44086819d00b2 0x23aa008c0330656 0xcac019c8fb09d6) (w 0xdc37a8032806f 0x386c7308e3e8067 0x15b40464037894a 0x108c6b9403b8ace)) (q (w 0xfe41fb8ff1094a 0x167a020c0251c46 0xbd202ac4111c46 0x21741eb87170082) (w 0x17ac52040418822 0xc7c4d68aeb0d92 0x3fb41dc82f70dea 0x5742af81950476))) (q (q (w 0x116455d901f06ae 0x201c0208935050e 0xfdc1b5852f1bbe 0x217402a87f307f2) (w 0x9240de81bf0822 0x1884020c3d7049e 0x166618805587ae 0x15448b82251039)) (q (w 0x1664018d5100b2 0x10440e08e291261 0x15441a405980b2 0x1f602c880307b6) (w 0x200427380590fe9 0x1bac34d407d80fa 0x16600b8058810b 0x10f2044c98515c9)))))) (q (q (q (q (q (w 0x15bc0ab40a18aba 0x31608b8b22814f 0x3e42064c0251ca9 0x1b7c52440e58dca) (w 0x47607683ee81df 0x38aa09bc6d10499 0x1b8410e4139804a 0x50e3668e80827b)) (q (w 0xf8a0a3c6db12e1 0x1b7c025414d8bba 0x55e0ce8dd48097 0xb8a0acc6e50f35) (w 0x1b6449d415b8dd2 0x59636c886882c7 0x6420b3c1ad0895 0x38c0e84169802e))) (q (q (w 0x5ae0cc894e81c7 0x5e20c1c27f04f5 0xda43de41798cc2 0x6263578740830f) (w 0x1fa0a5c6e10295 0x1b9463c407f8d9a 0x6460d38b3e8317 0xa0a0d3c2591b35)) (q (w 0x174419241b38dc2 0x6f630583308377 0xcc20dfc2bd0661 0x182419841d183ae) (w 0x786303833083af 0xcc20fdc5fd0661 0xcb4198420f8c02 0x85616083308423)))) (q (q (q (w 0xcc210ec2b70661 0x1e4198407b80f6 0x76e0ed833080f3 0xcc210fc3290661) (w 0x81c19842258466 0x8261048330840f 0xcc2106c20d0661 0x82c19841df83be)) (q (w 0x8ae23683308417 0xcc2119c2350661 0x86c10c42358472 0x7ae10d81ea8433) (w 0x7b20f4c21b03d1 0x86c16141ed8436 0x90e10d86108473 0xcda122c21b0c19))) (q (q (w 0x86c61242498436 0x9363708a2e8437 0x36520e9c6cd03a5 0x17740fa424f8c2e) (w 0x94e0ec85a883eb 0x3ba12cc4e71001 0xda448740ef872e 0xba213ace7510ce)) (q (w 0x2dc213dcb4f15ea 0x1c7c38d850b0d6a 0x9ec0e185ab0c4e 0x784129427b9476) (w 0x2e8c7f980f284a7 0x54c40084a500aa 0x3cc218881c81e7 0x6f411586f682a7))))) (q (q (q (q (w 0x9fe4d681530822 0xa0e0a98e6f1359 0x16fc146c1810235 0x201c2ae8c1908d6) (w 0x142c1b781a1163a 0x12945d18db5130a 0x20a40fc805500fa 0xa0c41086f1004a)) (q (w 0x26b4218881d04fe 0x15642e825902a6 0x15203eccc50569 0xa1432541c18382) (w 0x50c187830b05a6 0x96637e839912d2 0x27ea13fc4eb138d 0xa0e01284d1094a))) (q (q (w 0xa3e0df821d04a1 0x3da4034804d0255 0x2cac3bf883b04fa 0x1ac42c581871a66) (w 0x1b541b482ed0d6a 0x28741b48850830f 0xa462ad88e084fb 0xa4e1cc86e5061d)) (q (w 0x15214bc1bd0de1 0x10ac00c8015001e 0x5ee376817b17ce 0xa664e5855f11d9) (w 0xad631f83ed0b59 0x402c4dc85db13c9 0x944ef84bd0d82 0xade1f6852f13ce)))) (q (q (q (w 0x18fc4f285f11371 0xfb425e86c10b4a 0xfb46da82b70b9e 0x14405942b78a5e) (w 0x148c0464051816e 0x35416882ee8167 0x9d62f68274816f 0x222a15dc1f902b5)) (q (w 0xabc6ac42bd872e 0x21c2160c5db00ee 0x1e9420e881707be 0x1fba03ac0750ff6) (w 0x33743a742c3894a 0x3a7c6a386570d6e 0x7e43748a391562 0x6645da814e858b))) (q (q (w 0xb8e2a785cc8333 0x39d4068859510cd 0x36746d742f59266 0x16340ef8b628637) (w 0x372455f432183f6 0x1bfc0e38436864b 0x25dc08090051d0a 0xabc2ee86cd0c52)) (q (w 0x1f8c42a87df1476 0x4061b781a118f6 0x32b2175c95d05d5 0x21943ea8a4f1df6) (w 0x2cc2194c3a510de 0xca437786ab125e 0x347a194c3a501fe 0x25bc7e6854503e2))))))) (q (q (q (q (q (q (w 0xcb632c8ab1149e 0x293c6d08cf914cd 0xcde0ca881a8663 0x1f5451d8a4f04b1) (w 0x966437886710ca 0x89a19fc36f162d 0x37dc73943518f42 0x3bbc3fe437d8396)) (q (w 0xe8e55087368717 0x36ba18dc4a50635 0xd4202bc05300ae 0x89a1a8c5dd1e52) (w 0xeb615785dd151e 0x19645588e3914cd 0xf5e0ec8a288773 0x10b21ecc3611ee9))) (q (q (w 0xf6e1528cd71d46 0x1b603681c91f25 0xf8e2ee81f90945 0x1b4431a81cf0b31) (w 0xfbe23788f4839f 0x1c9c44b84490ce9 0xfe638486431242 0x166006801300b1)) (q (w 0x102633989630d49 0x82610782090ce1 0xed47cf83451279 0x5400c81c0868b) (w 0x14d4292800f801e 0x20541a981b68033 0xd2435d828f0b4a 0x1c5c02c8a7f1b26)))) (q (q (q (w 0x1a8a02cc1e10c7a 0x6de3428f9d0472 0x2f2a11cc01918b1 0xfbc26741b98372) (w 0x10e02181e88693 0x6fc35341e984d6 0x1ffa0dfc1e10c82 0x1efa1dac55d19c6)) (q (w 0xb3c09b81310ece 0x9a45ee440f86ea 0x3112134c66d19be 0x79632681e507e2) (w 0x3f2c3a684790769 0x2ca1f8c55d094a 0x2ce51684bf1322 0x19cc35282f10fed))) (q (q (w 0x155c2c142f18916 0x122c00744198a46 0x124432386a2883b 0x247c80f800e884b) (w 0x158c007442997ce 0x71c3c5442d921a 0x10be0e88812838f 0x2672218c1db05fd)) (q (w 0x4642c444378eb6 0x10ba21cc21f0416 0x10da1bfc21f06fe 0x10be18280db190a) (w 0x1af471a8d87099d 0x9da21bc74b0e9a 0x3cec0504277870e 0x2321c3c7090e7e))))) (q (q (q (q (w 0x14405a808b0132 0x6b40d4889280a3 0x266369800e8117 0x3a05ac643001d) (w 0x1fe221ecde30ad6 0x764599800f0916 0x4c0e0444983c2 0x6e2006c017001a)) (q (w 0xe0c00785670a5a 0x1f22009cbad1f16 0x99c119401787ce 0x159c00741b9863a) (w 0x1b6c36f89808467 0xc76248800e84cf 0x376c35d826918a2 0x3a134cbbd0aba))) (q (q (w 0xd8e5d683f906c6 0x3ed211cc55d0471 0xfec16243838eb6 0x3dc26884d50d7a) (w 0x86614a8218858b 0xc0214acb551651 0x3a075c0eb1852 0x112e35e870f178e)) (q (w 0x1c4a132c26516d1 0x405c11c42db85b6 0xabc0ab44679fb2 0x16e02d821882af) (w 0x31c45d683f90465 0x8ce1348bf08433 0x15744ba80bf0131 0x1d2c387800e8133)))) (q (q (q (w 0x32fa05fc55d1bc6 0x4c466436186c2 0x15ec050401393ee 0xc42050c1ad0b0a) (w 0xe3c3b587d506d2 0xe346f64311872a 0xda4279438f8cae 0x1e403d8410872b)) (q (w 0x3164294800e80f3 0x23f2236cd67175a 0x8d2077c98b01de 0x10c2237c1d903c2) (w 0x10c614582d9043e 0x3b45b78595114d 0x3e3a23dc53318d6 0x10441f988a70356))) (q (q (w 0x7fc1c1410f821e 0x56c06e80d5024a 0x1f9c3b5836902fa 0x26f44df89c712f2) (w 0x1bbc275886f1386 0xd341fd84d101ee 0x104c23c8ae70d96 0x170c25284cf1c36)) (q (w 0x408a0adc26701b6 0x1e5c463897703aa 0x2ac41c8847b0312 0xacc1c6876b1476) (w 0x21bc43388650556 0x67437788731482 0x271c47586db06d2 0x7427589c3137a)))))) (q (q (q (q (q (w 0xc1414581170462 0x131c3658ae702b6 0x3fa41a683fb09a2 0x133c70d841308f2) (w 0x43a00ec5c3094a 0xa8c630886703a6 0x290454486ef0566 0x271c0d086c710e6)) (q (w 0x270c4df8c3d118e 0x142c573868309d6 0x10c425f84c104ce 0x108c23c801d145a) (w 0xd34209805d1fd2 0x12942678e1b09a2 0x16a200ec00d0b86 0x7ec7bf8ce51232))) (q (q (w 0x14240658dc4821f 0x170c252810f0e1e 0x3411c40cb8b1a 0x56e2758978821f) (w 0x236429e8b470239 0x3be00685c301de 0xdac24c8d410015 0x32c262857f088e)) (q (w 0x12945e38fbf0a66 0x21bc3b5801d0b86 0x1b2c0ad86df0dde 0xbd419088cc8197) (w 0x170c45b88d50a7a 0x23e208ec00d0dbe 0x32c04581a91c02 0x5f41b480d1023a)))) (q (q (q (w 0x3dc5158f8901de 0x12945e3810f1f7e 0x1f543f385c3003a 0x1b7c377886f0ed6) (w 0x54a045c6cb02b6 0xadc190808d0182 0x338c5e3808b1602 0x170c00e84a5098e)) (q (w 0x33ac6e4408b801a 0x2f1c14584eb011b 0x22c00e84a51f7e 0x2f1c059408b8b86) (w 0x342528ce31f96 0x170c00e808b0167 0x22e0768c32803b 0xfbc0f08f9f08a9))) (q (q (w 0x1d1c388828f0812 0xfc43398c5f0302 0x3efc23684a5076a 0x30600684291f96) (w 0x32e006820f04d1 0x2b0c043807b0161 0xec414781bf035e 0x3efc06083a9153a)) (q (w 0x3fa402e83f10852 0x317c2998fcb19c6 0x3425280cb076a 0xfdc01e80b080f7) (w 0x6bc2248409044a 0x28b414784f11746 0x14cc03d81810e22 0x108c3398c5f0e8e))))) (q (q (q (q (w 0x249c1f8805d1fd2 0x3f2c21480cb076a 0x129400e8fbf19c6 0xe5200ec00d0b86) (w 0x4114450403d8622 0x2f600680bc810f 0x310a01ec9bf0079 0x3400e85cf0466)) (q (w 0x2f1c15d89bc8183 0xf451684bf19d6 0x271c36386ef10de 0x7427589790dbe) (w 0x3efc07b84a519c6 0x170c05e8fcb07f6 0x23201ec00d0182 0x9ea046c4a5178e))) (q (q (w 0xe343b583f31a22 0x290443788671376 0x11e436d86ef04ea 0x67404683b5137a) (w 0x3047e5801d06d2 0x338c7df81110382 0xf43bb88eb094a 0x2f427589c70d8e)) (q (w 0x4044e1408d8b86 0x1f943fb89bd1256 0x231c07a8ceb1376 0x2343418a2d144e) (w 0x704275898f138e 0x3f2c05e803d0222 0x1bb400e8fbf19c6 0x157400685c3094a)))) (q (q (q (w 0x18644b48230803b 0x12c79c403d8c3a 0x1b7c365839909e6 0xfa046c7d501ca) (w 0x134085403f859e 0x1f9c3b58364809b 0x3962a286768183 0x3b650285db1391)) (q (w 0xaf407f86a91c6d 0x3be06c8367059a 0x293462c85670169 0x2a6a05ac00d175a) (w 0x299401d891d0c9e 0x340128a4d18b2 0x342c35584fa821f 0x2d4087411d86ce))) (q (q (w 0x2afc483831a821f 0x54e2528a8b1b92 0xb3437480ff0c05 0x72c6fb8b088313) (w 0x74e2b78332837f 0x1c2462c8f3b0075 0x1294384822d001a 0x83e01281528077)) (q (w 0x2d64ec80b513b5 0x1b1419387431441 0x2d741ab82cb1532 0x4c4fc4225837e) (w 0x234c6aa83f7044a 0x3cc302821b0232 0x1bc437a83df01a2 0x36d45458dc91a2a))))))))) (q (q (q (q (q (q (q (q (w 0x9405a84a51a6e 0x1692009c00d0292 0x364c35d88150086 0x2d60fc8b068087) (w 0x1aec386826b04a1 0x3cdc3028d93146a 0x3ce006820f139a 0x94079815313b1)) (q (w 0x181431e804281e7 0x10a40ae89388087 0x8964e6815388b2 0xfdc068892d037d) (w 0x36d45458dc907be 0xdec1208043094a 0x227414c4233801a 0x3c45186d3034a))) (q (q (w 0x3adc21586b91b8e 0x175c11989d1136e 0x9e438b84c70026 0x90402182250396) (w 0x67c14b800d06f6 0x11dc6df4013804a 0x914571821b093a 0x39c01286f10dea)) (q (w 0x10e0068d371516 0x2fd41838eef094d 0x26dc4ed8487034a 0x17746e383871146) (w 0x10c4e889d5139a 0x34012819f098e 0x89612286f08087 0x10e01280430b22)))) (q (q (q (w 0x294119c1d70de1 0x227a01dc03b014b 0x8e64ea8bf50716 0x8e44ed855d18b1) (w 0x75c4bd89cd136e 0x371c37882111146 0x34012803b0dea 0x208c3f680130086)) (q (w 0x52428587170736 0xee50a849a8027 0x1b441b484c71c46 0x15744fc40438a8a) (w 0x22a2021c0431c46 0x26f42e781ad102e 0x1f1437884290f4e 0x10c0e581bf05d2))) (q (q (w 0x36d454583df01a2 0x341b480251a6e 0x1e9c3f18e628087 0x377c038822913b6) (w 0x15ec47688a3055a 0x10ac007849115a6 0x1ae44e681cb0bae 0x10e02183151c46)) (q (w 0xa5a11cc42b0639 0xda401d40438086 0x23e201dc5450da2 0x28544794241942a) (w 0xda401d824108ea 0x61a120c5450da2 0x18a40ce88370ed6 0x26cc4e488ff0036))))) (q (q (q (q (w 0x286c07689f91426 0x157c7bf8241140a 0x3442ad85550aba 0x34dc6da8a8b07be) (w 0x340398025098e 0x45c34586148037 0xa64476838d0352 0xac25b8fd112f6)) (q (w 0x3b61b48025098e 0x86c27f89670e95 0x276c37a84270aba 0x3b64ea802501da) (w 0x15fc26a820b1fd1 0x8440d481171cca 0x12dc4bd829911da 0xda401284c70056))) (q (q (w 0x258c27f81388483 0x99e213855d0afa 0x2754076824113b6 0x10c012801b062a) (w 0x142c009801b80e6 0x37c0df8af68027 0x161c0b0845b07be 0x190c54c849106ae)) (q (w 0x1ae46038297001e 0x10e012819f1c46 0xe6451c8f630661 0x1f54642875a81db) (w 0x7fc3df888f1ee6 0x3b407183d31b42 0x1b8416683990946 0x147a071c5d10b16)))) (q (q (q (w 0x20b47b980170fda 0x3b40ff81fd0f7e 0x17442c586d70946 0x1cf41cf8940802f) (w 0x90632c815502c3 0x216439587e709f1 0x654241830709fe 0x902134c5810afa)) (q (w 0x9432c82690a8a 0x2a437885cf180e 0x906158818d1842 0x2e62135c55d1731) (w 0x904006826b18b2 0x9ae40689788483 0x75c57b84b109ce 0x1bd437882410422))) (q (q (w 0x94285819f0086 0x1ca43df40438026 0x9e674881b084eb 0xf1201dc0df0075) (w 0x1704449427b9a32 0x2c7c358827a856f 0xec0e582b7073e 0x15141b486d70dfa)) (q (w 0x37c25981be8077 0x65401d8a0513f2 0x377c2be8ad30b0e 0x10ac00784910af6) (w 0x142c2638e230d72 0x160201dc369004a 0x124c00742b78abe 0xdf44e142bb891a)))))) (q (q (q (q (q (w 0xda44ae89ff14ee 0xade0d482b685eb 0x1b5c47980df1429 0xac425b89408623) (w 0x93a18dc2b706d2 0x1f7431886b1149e 0x38ec590803f063b 0xabc0ce839f1cc6)) (q (w 0x267c4ff88f301be 0x1b5c01285910636 0xc6e37e82b706d2 0xbd447884b713e5) (w 0x25744ff42f586d2 0x9418d82f513da 0x1ac474c42f5856e 0x385474882ed0cb6))) (q (q (w 0x1f743ef8ab1152a 0x177415783cb00da 0x286c4d98a13033a 0xc6e06f86d711fe) (w 0xc6c133c02504cd 0x281215bc2b706d2 0xec17a82b704ce 0x144c28680250a16)) (q (w 0xee009804300e6 0x40cc15bc39f11c9 0xada17ac2af1fa2 0xc44370827b0732) (w 0x3e2215bc3690dfa 0x23fc4c686e90d1a 0x15140ca82b7140a 0x377c2be8ad30b0e)))) (q (q (q (w 0x1be400782110922 0x940de86b90856 0x2e8455742b786d2 0x84408b8e6509aa) (w 0x28c2188c55f004a 0x281c4c3839904ea 0x391a13ac0db06d2 0x131c37082750056)) (q (w 0x6a41888171056e 0x260406f83ce84eb 0x6a4188827513fe 0x93213ac2b7004a) (w 0x1f7c5278a951b4e 0x38ec485803f0fba 0x29dc47c819d073e 0xc6e1b486d7134e))) (q (q (w 0xc8610884b711c9 0x11cc52a83bf05d5 0x1b5c25b88e711e2 0xc8410b833386d2) (w 0xda418d802b0462 0xfc314831c8637 0xe7c71d890b1a4a 0x27fc47980df033a)) (q (w 0x1bf413a831b133e 0xda436b8025098e 0x10ac75a4275856e 0x2a543ef8e01116a) (w 0xc442bf898d1462 0x38642af81a91436 0x27e2188c2b706d2 0x84410b8a0505d6))))) (q (q (q (q (w 0x37c0ce82bd131a 0x286c4d988ff1426 0xadc13a831104ce 0xec1b486d7004a) (w 0x10c039850d0a26 0x9c2009c50b0026 0x1c9c51a845b0e1a 0x190c248869707be)) (q (w 0x1ae4079800f037e 0x341078e03180e 0xa645278f1c8077 0x31ec13487dd0a8a) (w 0x131c01d89d517ea 0x301c08789db004a 0x83c46481a106ce 0x25ea01dc6f10b9e))) (q (q (w 0xa5c1088bf5023a 0x1bd40d08e030076 0x83c4ed83151192 0x10e0128073021e) (w 0x151414c86e1170d 0x377c2be8a4f13b6 0x3c74384910f7e 0x388c35c842b139a)) (q (w 0x33f447640f3898e 0xe34558829904e3 0x1b845fa84b712f6 0x276c27d8ac70fba) (w 0x99c2ee82af18f6 0x9426380f313aa 0x3ce0d086d106d2 0x25ec6ef902913b5)))) (q (q (q (w 0x1be400782110922 0x6f60de86b90856 0x45c10b81bb1399 0x12dc4bd88ed0422) (w 0x275413389db2052 0x232470180f3037a 0x83c0218369062a 0x1a1451b84248087)) (q (w 0x28d40db870d04a2 0x190c24886970e4e 0x43c01286b9001e 0x3022079c00d180e) (w 0x1b0c7f48063128a 0x15f426884d50d7a 0x34012855f022e 0x142c07982b080c7))) (q (q (w 0x9a42a28160836f 0x301c012850b0cb2 0x58615786f10b9e 0x1ac435a8a4f1735) (w 0x2c843ee8551038a 0xd9c2828a6f007e 0xe7c731850f0a2a 0x5844cf88f3119e)) (q (w 0x6dc15786d7004a 0x131c182823114ae 0x1bd410d8063015a 0x1cc0878b990a16) (w 0x145c75d410f8a16 0x15f462e823882c3 0x43a0dbc55d04ce 0x13b400b410f82c2))))))) (q (q (q (q (q (q (w 0x234446088cd01c6 0x391a00bc0db119e 0x5c1b381a109f6 0x2e6452b86d70562) (w 0x1bc414b821103ae 0x142c0db80250dea 0x6ec4664017821e 0x23041088117042e)) (q (w 0xa5c46a831b0056 0x145c28988cf11b6 0x10c0db810f002e 0x4c012850b098e) (w 0xcb409f88fa8027 0xf8c4c487770516 0x39840a98a17055e 0x5e4e285e30dc2))) (q (q (w 0x38ec13d84430a35 0x282c47d810d073e 0x38e37e83691356 0x13b438d84431049) (w 0x2e1457488810cc6 0xb340fc8399072a 0x38c0b887771312 0x28741b486d10dfa)) (q (w 0x131c37085e3002e 0x27140a489ab1416 0x5e009824913ae 0xe643728f5d1a95) (w 0x43407b8545059a 0x39740af8e1b1312 0x70450b80830fda 0x398409481530736)))) (q (q (q (w 0x12940a48a0b0e2e 0x27d2087c01313ae 0x40342e581c31b56 0x242c35886270fbe) (w 0x434071839f1c76 0x8f44c4877711f6 0x28044eb89c50d0e 0x15209fc3690026)) (q (w 0x2dbc1318d1514ea 0x4fc50b895d13ea 0x28045e3810f143a 0x12940a4850b002e) (w 0x12fa00bc01313ae 0x112c6ed413f81ce 0x317c6ef83b50922 0x1574671813f02bf))) (q (q (w 0x12942858017143e 0x27d200bc01313ae 0x2d4c2a283fb1772 0xa2c6898dbf11f6) (w 0x287c73084a50eee 0x2bba0b0ca17017a 0x6540868b9314f6 0x1f7444f88b1133a)) (q (w 0x5844c480ed0732 0x1fb408786f31402 0xe6c50f8041142e 0x3984618812902a6) (w 0x282c2858717017a 0x4c4eb89c50292 0x122c31b89288083 0x1b8407184850922))))) (q (q (q (q (w 0x28744eb81490b5e 0x2c82087c0130082 0x38c1cf86b11972 0x142c3bb88fb021a) (w 0x275c25286d106d2 0x37246de41bb8026 0x262437280e30abe 0x142c0878a010376)) (q (w 0x28744eb84a50292 0x38e00680130082 0x36d402a83ed19b5 0x18a44fa8b6f1a2a) (w 0x22c40d282b30972 0x142c0718a17031a 0x10450e89d7094a 0x1ec09f40418026))) (q (q (w 0x10450f855d19c6 0x142c4eb84a5002e 0x5e00986510026 0x3cac0ef8bf90469) (w 0x16341aa8ed900aa 0x9f2020c20d03f6 0x3f1a02aca1d0da2 0x38e1cf8a150d52)) (q (w 0x15742af8a1f11f6 0x36401a83670a8a 0x1ddc4c4410f91ae 0x235c28b902913ae) (w 0x3a09fc013002e 0x1b4c60381bb8d72 0x1f8407b8d42837b 0x4fc47d890b09a2)))) (q (q (q (w 0x43c06c803506ce 0x235c28b89d7094a 0x287a0efc013002e 0x271403b81df02be) (w 0x287428b89d7094a 0x5c08788d7037a 0x10820afc50b0026 0xe7c2a88b211d3a)) (q (w 0x1bc03488fb00aa 0x271450f81df027e 0x144428c89d700f6 0x6f450e85170da2) (w 0xd41b389ab1416 0x5c08788d701b2 0x1560af850b0026 0x8ec32c8c991401))) (q (q (w 0x19442fa89d70d22 0x43c2bf8483138a 0x1f8c42a82af0a16 0x15450b803518f6) (w 0x4c00b88d706ce 0xf8c1dc898882bf 0xfec50086e10bba 0x4ac07b84d50506)) (q (w 0x1f843c087dd00e2 0x6ac0af423598f6 0x285c12482351162 0xd406c810f00aa) (w 0x4c00b88d706ce 0x1dec3588f6a82bf 0x275c28a8deb1c2a 0x13b42a88d8d0476)))))) (q (q (q (q (q (w 0xe7c07780e31312 0x26ac505815f11f6 0xdc43ee8a4f021e 0xd463d87df152a) (w 0x3641b38055142e 0x57e009801711ae 0x15f40bc82211b6d 0x144425c81df07b2)) (q (w 0xba40af8a1d0da2 0x1f7c3f18a9510aa 0xd41b389ab18f6 0x5c08788d701b2) (w 0x15450b82af0a16 0x2f44fd415f8026 0x3efc19284be82f3 0x287428b89d7094a))) (q (q (w 0x57c0bcca1f02f2 0x4c285801711ae 0x280432c811c82bf 0x8ec3bb8c991312) (w 0x27ec46b80d9006a 0x3a2402089f4823b 0x3b2c5ec877b1402 0x349470a86b10d6a)) (q (w 0x363411d89d70a2a 0x13b42a88a4f152a 0x38c3ee87df1312 0x23ec1cf890b01de) (w 0xd9c4d58a0b023a 0x43c46b80d9006a 0x285c398815f002e 0x256a020c01300aa)))) (q (q (q (w 0x27144028b2105a2 0x9f447d8551073e 0x144428c81df027e 0x282c0208a1d0da2) (w 0x36401a83671356 0x4c398801711ae 0x5c46b850b02f2 0x2ef428040138026)) (q (w 0x377c62f8491001e 0x1b8432c81ee802f 0x15542ad83e88083 0x12940458d1280ab) (w 0x3be2a8877a81c7 0x2e2208ec661207d 0x16f209fc6e9194e 0x10ba0afc6d1159e))) (q (q (w 0x1b941cc8e1d0206 0xda43688d268207 0x36441585bc82f3 0x16c19341df86ea) (w 0x16e02e89590d86 0x2c9a02ec00d04a1 0x3454e41ef801a 0x8d600688968443)) (q (w 0x25b211cc00d1221 0x3455c423d801a 0x9460068a2c8493 0xe9a133c00d1489) (w 0x345384275801a 0xa0e006883884fb 0x3342158c00d1555 0x346de42b7801a))))) (q (q (q (q (w 0xc46006834a85d7 0xeaa18dc00d12bd 0x3469b431d801a 0xc9600687068643) (w 0x64209ac00d0269 0x3433f4191801a 0xde0068036865b 0x6e21a5c00d07f1)) (q (w 0x3414741b9801a 0xd360068362851f 0x8621aac00d08cd 0x1c40cd400d801a) (w 0x2f6c014885a80e3 0x2c242eb858b0dc2 0x287c05e8df28053 0x398455f8b528337))) (q (q (w 0x8664e28df308b2 0xc03781750681 0x9c56887c30102 0x1ec43b787890f32) (w 0xf14151833d0f66 0x53c0a881a3174a 0x2a243c287690fbe 0x2874368887f0eb2)) (q (w 0x282c00985910432 0x36401a8a17138a 0x1342013c8d706ce 0x12947308ac3021e) (w 0x206328806f93ae 0x3da447d806902e9 0x53c4c4876b0eee 0x57c69988810546)))) (q (q (q (w 0xc2459587850ed2 0x18a443f89d70f86 0x1b540408a1d09ce 0x3641b3802713ea) (w 0x282c00988d7006a 0x9e50b89c51356 0x116402a8e1b01cd 0x194429c89d7094a)) (q (w 0x38d2040c02700d3 0x3fc51286fb01ca 0xe7c22c80d109f6 0x20c0b08a0081cb) (w 0x23ec08680e51312 0x39c6bc836b090a 0x11647308c310252 0x3964fa86d5094a))) (q (q (w 0x20401389c51be6 0x57a040c9c50336 0x39c4c48ce3179e 0x15425f80e301a2) (w 0x14cc25283690026 0x38040c688b081c7 0x18a418488810fce 0x37cc29980e313ea)) (q (w 0x9c0408a1d06d2 0x9e4e28013142e 0x20629880550379 0x39e01389c51be6) (w 0x40e44c4877711f5 0xd9c01a80132052 0x1ea0b0c6d111ae 0x1ee0b08a1f0aba)))))))) (q (q (q (q (q (q (w 0x27140738a1d1be6 0x1ec50e40e7804e 0x39c32889d700de 0x54c02c406f804e) (w 0x1bf40af40598a72 0x344c0688a1f1312 0x22c02a84bf002e 0xda400984a50a66)) (q (w 0x271402c8a1d1be6 0x37ca02cc06f004e 0x4840bc407b82a6 0x1ddc4c4817d1c3a) (w 0x1f543b5890b11f6 0x287c61688810fce 0xda40098533002e 0x1ec50e808b9be6))) (q (q (w 0x1bc02c89f50daa 0x2622013c9c5004e 0x344c5008a1707c6 0x2afc0878249037a) (w 0x11647308531143e 0xbc202cc4a5017a 0xec411081af057e 0x77c05f89611312)) (q (w 0x10a407b852f0ea2 0x285c50f8fbf002e 0x16450e8b3d02c2 0xd406c836713f6) (w 0x9c03b801311ae 0x1a60348059938a 0x275c05e80e5143d 0x1644e2806909ce)))) (q (q (q (w 0x1a40a98de480d3 0x27d2034c059138a 0x285c4ae8df301c6 0x287402c8027138a) (w 0x2874368808b00d2 0x9e4e2805900d2 0xb1a02cc05b0325 0xa202dc22d0bf6)) (q (w 0x9840998131025e 0x1da4757814f02a2 0x1f1c1f38ab11066 0xba40df87bf0f8a) (w 0xa60e586d701c2 0xe7c6168a611f9d 0x129402d406986d2 0x179c4f6405b8e12))) (q (q (w 0xb0c02d406f8bb6 0x16e01280a50a02 0xd9c0d084fb1301 0x380c46786d50422) (w 0x67c50289ed0dea 0x24c453407b804a 0x6b47ca408b908a 0x24e1b388a31192)) (q (w 0x37c7018dc71145 0xbb4273809281c3 0x22c36a842b01c2 0x3b43ee87bf113e) (w 0x2e3c166802500de 0x16c119807b1c0a 0x22e10886f480f7 0x5fa03dc02700f6))))) (q (q (q (q (w 0x6041a2405b80b6 0x33547ec83550536 0x8cc1088709052a 0x9402d807b0dea) (w 0x48477a405b804e 0x5e41cc815f04be 0xda416686fd0dca 0xff47e4830880f7)) (q (w 0x1f3441d88811afa 0x57c3ac876b0d66 0x1ba41b482cd02fa 0x3645cf8a8a8127) (w 0x1ec502809301a2 0xcba070c4a5004a 0x28144fc809316a2 0x9418280db00f6))) (q (q (w 0x38ec47940e3894a 0x27b44c086290eee 0x1ddc47840e5940a 0xfec68d904301cf) (w 0x293c4fe85451f96 0x3b661684b710ea 0x6743b580d1030d 0xf7c47f88810982)) (q (w 0x18a419787770612 0x3b44d989f9131a 0x38c118836901ca 0x94263823300de) (w 0x38e25280730da2 0x1ddc3f3890b11f1 0x1ec61689871102 0x1b440718a1b06d2)))) (q (q (q (w 0x4d2071c4a500e6 0x75c005c1810016 0x15743788b55086e 0x941828fbf076a) (w 0x34ca072c027094a 0x2c6c0ca838d0df6 0x10dc0eb8d9906d2 0x338c7f5821116aa)) (q (w 0x1bd41da855d0de2 0x1cc368802501ca 0x4c02d80e3094a 0x139c4e740e3804e) (w 0x3b60158e0481cb 0x85c10880e5171e 0xccc476410f804a 0x15141c68e0719fa))) (q (q (w 0x2ac452789fd147a 0x1b8401588750462 0x2e3c61684b70cb2 0x43c03780e506d2) (w 0x1cc3688025098e 0x38c013805b0026 0x23b2037c0e302fe 0x2d540ca81a90312)) (q (w 0x24c06f8e0302da 0x36c0728e0506d2 0x6dc2ae843712ce 0x38c037817f004a) (w 0x9c009805b00e6 0x25e4108821680b7 0x1b4412a802b1376 0x26fc26380a5138e)))))) (q (q (w 0x27244e18025137a 0x84413589ba80df 0x1bc37886f503ae 0x3efc00585be80df) (w 0x259c4dd8979101a 0x1bc2ae84370466 0x9c012801300b6 0x14c402a831a8017)) (q (w 0x16e252886b1cc2 0x156c02a852f001d 0x38403d8a1a80df 0x1294009830501b6) (w 0x7b804e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1769950938648330244),(5,1080982116122402856),(6,9408979020803177168948),(7,14631420108),(8,12281348129),(9,118205553811509),(10,119860593524871),(11,140203907580119),(12,16980353230),(13,623997043549638421887087968309),(14,17114521721),(15,139104932773974),(17,11953868503918762827785),(18,2040039),(19,136353871233077),(20,11601851326022682577333834554681760951132209012765),(21,4686036006804967055413),(22,1126026365982359730),(24,128450877253388956818538501),(25,100615917568030),(26,136349911810081),(27,1139532765945569426),(29,42041886231447876550832722402351685673),(30,210015244607574),(31,4279923880716662997012),(32,314473646385435442613838282814),(33,75263749806762788173545525),(35,1040449169988845621),(37,11437526295343385714695),(38,487330542497219261398660118514996592435218),(39,262464748901864310168371920935),(40,4868318109604165922084120947654791),(42,1031446924980052181),(43,118211795296391),(44,4665503919204100297630954187571241),(45,139103590605013),(46,12483674284),(47,14363033672),(49,9335174018564957331615),(52,314474553190503129425687945247),(54,31434285157986374969884677),(55,1031446924845834453),(56,10330361345905977884689),(57,16913473660),(58,315064314147562665170574510308072031407842868848828433),(60,1080944184649654312),(61,5152326315534002950492200834097205),(62,519972560624373217060127809748227319988240),(63,8458074321168365905515481684746257),(64,1139543212245573845),(65,72544072541029185182908548),(66,14362271799),(67,89465823782189733696028680),(68,671110017394835484),(69,16711606312),(70,71947041437491763859562157486280687620),(71,108313439338637),(72,111225861386506744732450857),(76,140204713058519),(78,66497856775239681491230772),(79,631421359718993665210981711924),(80,1148532264726044758),(81,113260906021007),(83,118211392823431),(84,139102650622109),(85,118209782210681),(86,10604478497),(87,1139543208487002164),(89,77077876478041564615712820),(90,11437553339481138307113),(91,1387172460461588499),(92,963856090553565245),(93,1062177338530972410665328869395),(94,140204712845525),(95,1148550410560700606),(96,1950087778729721876),(97,127008962437172),(98,824246153117728854),(99,1139536064412303415),(100,1121518367436087502),(101,1148550411634532392),(102,21103989439369757241511498303222071326),(103,968361341596360756),(109,1491011),(114,126458065109065),(115,8412683688641710293022),(116,117107988783156),(117,66497856856305024539598900),(118,524941587467829708989645004853),(119,21103644603739337658778825546034151455),(120,117107988668468),(121,626472924402994983419077107753),(122,1031442526463230085),(126,32038969473756370651242500),(128,37783101291044111454117917),(129,6491138634380455685770493152198660),(131,1396163717401862163),(132,391843407708020765),(134,136350046027809),(142,21104030014093996422269803700605632556),(148,139102516387987),(150,13134550210372281212969),(155,1387177408666705956),(156,9408965514404019552462),(158,38388006967746293205286953),(159,32702359277124525600797663009032324197346728927276),(160,117112150016204),(161,1711436586065633325),(162,16980295766),(163,544994935452770372),(165,945894393560867997995703713862),(166,108203214796074095909134377),(169,1139543211306033309),(170,10604380193),(171,1441214006856851487),(172,1616862092596797462),(173,12214804534),(177,38388007003782237519675484),(178,38388007003782237519675452),(179,1148549861140045969),(180,631416521322206814367086944308),(181,4686017987455299608605),(182,131956228079773),(187,16107044951),(189,1121528813266329760),(191,131955623329865),(193,115465624213968196416708655),(194,122060220833927),(196,3800299525401936658463),(197,14094708658023879335967),(198,1080984871277666449),(200,631415917375805841116434145332),(204,3166850113202627131669033295454389267786342420),(211,2211045120312826832450082897870897),(216,32704533607949322257717609316852706240407930216468),(217,8620910540316525224013882622099503),(218,132505580855441),(219,140204444451031),(220,472950223541218124266982146088),(221,1085488471106838732),(222,1139543211775852759),(223,31133566403657354145243156),(224,9798992004),(227,51509978423472536965222422688752123908),(231,107599010100150317097590829),(232,95118829191208),(233,8449613206687674048671),(234,10773348923201055662084),(236,125905154768936),(237,90718635196456),(238,93997819861729392307134505),(240,132506789388328),(241,1753209),(242,1130529414310109317),(243,125905155432500),(244,5132024103121443125865275728502825),(245,1026915284114505769),(246,1026911433608568873),(247,140204578291884),(250,11602063203521004759501972476541663822177571676180),(251,309520677117799676372635090966),(253,128108608659496),(256,262460819745340580137078677510),(257,262474118076930293647676858374),(258,1130506872912248884),(259,100617059360808),(260,1085494518957334568),(261,100616522227752),(262,127005875298344),(263,9187469458837173665845),(265,631419243840446822990715346996),(266,132503030603816),(269,101717039816745),(270,132503030849576),(271,101717106917416),(272,140200551833772),(273,1052319159539291687197358874665),(274,1121528264047493161),(277,136901613223976),(279,14698602646),(280,7181353014),(281,16711983144),(282,139100905914420),(283,32704533652867093293764209770469827150526495948841),(284,9408979020803176914996),(285,9335020892325376311349),(286,7859141735599918260276),(287,1769972931565568044),(288,5132066196407103449265975484653609),(289,1117024664621465641),(290,1080992019110461481),(291,10920940906132697063460),(294,63473212974265539158703144723340951583),(295,34894767858756870447681648983888226573354873077804),(296,959376132037197876),(297,8892362092100639424552),(300,7646782895129944035435735413088278),(305,69219046912735840792674406),(306,62870525936592130573213838),(307,76473819184913245789143092),(308,42041500870618680771316804996020633641),(311,93696104915636158239940630),(312,3992135597006110063718564924494075964441657374),(313,1135037413527748797),(314,105015642783903),(315,623993112917222048522187145269),(316,3992252637689126252162794106061121367237271572),(317,38387896309794898664980512),(318,1148557008569622580),(319,16912449657),(320,140204712886445),(321,9408979020804385317047),(323,139103523479740),(325,1080982120351064196),(326,7047475979810050818182),(327,132503634845736),(328,1117015317564457080),(329,1396185707164614678),(331,16712081448),(332,1004419270908215326),(336,38387453479833145385943057),(339,14020088513050675093573),(340,111225787599515054718165033),(344,8117526774614909304884),(346,8892375604549931081892),(347,968382234062151812),(349,14631444625),(350,35061062625840209923923988),(352,34155954762189319702913056),(354,8377266582831490986025017424551959),(356,13208364209366676987945),(363,14646976032994075500562),(364,12282388532),(365,1017933926738911284),(366,12013690932),(367,250085953045702788528489005064),(368,968375087236694163),(369,37783101291044113199169596),(370,1085494519158644788),(372,1387141674136010772),(373,1040453574142976132),(376,631424382328726632460950282281),(377,101716839276596),(378,450657931555789204720649207849),(379,103916265185332),(380,14228373534),(381,846777896962129972),(382,846777896961998900),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(387,13577312605488242360361),(389,1396149973036613654),(390,1022574140041488761575365337126),(392,1085495067505320125),(393,117659959279639),(394,116556286443604),(395,1139534965237276850),(397,999917329071644804),(398,140200551743647),(400,122060556394709),(402,1148550410560528556),(404,38387859416315550157430815),(405,136901614297140),(406,9408979020252884426924),(408,1022603457747123634779745738814),(410,136351858475049),(411,57127685373383396863836222),(412,2576175541247758991868556340953154),(413,11437512783995016241174),(415,38388006981247193395232797),(417,126035017979635242799349786),(419,139102180843665),(420,72846488494901527555203248),(421,1148557009375305780),(422,9408979020804720877620),(423,117112082505780),(424,314470925933343347038734303240),(425,1139543212446818480),(428,1387172460864380948),(429,32038969464750270773895174),(432,14020088509750529450037),(437,125358352932996),(441,940927521831035346569444827156),(443,14295474323),(444,10921553434718440333350),(447,1139511322648936488),(448,139100905775156),(450,15975425333627510358036),(452,1720444884227964975),(455,140198403760191),(456,1751958533391613983),(458,1072093857306956328265132187689),(464,15385156547615750807578),(465,38387896309803694757904416),(470,38387564200829983886983176),(474,1148544363246797006),(475,628940642055373859503874424974),(477,13245334270803194994789),(483,314474553264204520835401515040),(486,175926021685277),(488,13208440776058102145091),(490,16107864176),(491,8449437548705657290792),(492,11363757363134139375636),(493,1000349247847516409075345989670),(494,139103053660273),(497,4685981958108659228713),(501,11953868503918762827780),(504,1148544363246821566),(506,16644751480),(507,125358017388676),(510,108203214796074095909396553),(511,108203546837467422882717769),(515,12027664488512367419398),(517,2031830),(518,13208422760010325221414),(519,309521884346505321572083163165),(524,1148538315798610080),(526,132505782591692),(527,8080390062947265814670),(528,15053020595190753755202),(531,140204444614875),(532,132505581297824),(533,16711901399),(534,1004419828583497887),(538,37783433336941040001228877),(539,1148544363716599998),(540,968374534258720808),(542,1148550409822388383),(543,3969690555134157295794631275832246199942234148),(544,703177750449056501326776868884),(546,508962286787174429),(550,9408965509455546138823),(551,14362288214),(556,139102651064468),(560,13577312602189103489072),(561,631425591586632689060641669276),(565,140203370668222),(567,72846230033291969760231464),(568,14361993288),(569,38388006967746293205024828),(574,616566683009074722633301696550),(597,138552693194873),(599,33854018585813373099032620),(602,1842040974185308206),(603,4686036006804967096351),(605,4612217475622701891606),(614,122060220391571),(617,117108525670452),(620,16643711061),(631,262471398953210985346937094171),(632,9408969982263881269300),(634,126035128804232467466305562),(637,38387674687635794681921556),(640,140203169374423),(654,828762946817654836),(656,14228070484),(669,172882219891467661308025218158220500336679),(671,35665599322623819349467158),(672,132505916383377),(692,120410818715796),(697,1148550410023714975),(698,14362574876),(701,13758603409),(715,881448370804924729788666781701),(717,107598678045244540498288645),(718,107599010140684363212816420),(720,314471832996706020120186093616),(723,63473212966840619965446290012455157804),(729,911158024905830677678376951847),(732,66497856775238581174181940),(733,7261652348468857451956025294110743),(734,11363757332347545362452),(737,1736825),(738,1080950232232017972),(741,1032506372676042550395376410665),(742,13134644792563942072388),(751,126459139006569),(763,10921017467326362361892),(767,34894767849227302456351526789156392205895061585964),(775,846777896961876020),(781,7464808182514804135206361469042733),(783,10920940921525658525704),(785,4686017994055792066591),(786,107598235323386772274356229),(789,279807395833728110513388732462),(796,13429788193594314162220),(797,37480722248663321169739820),(808,2031701),(810,959370085729984564),(813,279808000370424893023302664236),(814,1860056473280561207),(819,21104030033901339282340340698035241020),(820,13503584177088541343790),(823,7859236321088033054773),(830,1697926885889466390),(832,136903559790678),(833,118211795460148),(834,1144045712428351662),(837,8117499742019411763350),(843,139104395829436),(847,37783101241478125596180500),(848,38387896287281850947977286),(860,132505916858575),(906,1144052860663316666),(913,1441220602986995729),(914,14363033684),(918,1441185969645740053),(922,7748194942240954539450896461873196),(925,1720444884026638398),(926,4685968442362444513312),(936,1117014217918627960),(937,1396185707164516383),(938,1751958533056086060),(939,1787965337157812228),(940,15385147558008749203476),(941,1823994134176776196),(942,3318039),(943,1842008532686258180),(944,1121500773102043188),(946,8523395679382683246727),(948,3514653),(949,3547445),(950,4685720720192743718944),(952,1121499673590276148),(953,594278321250454555242496442513),(954,1032508491542867359161358131241),(955,118211795673247),(956,911162256773433676025727131685),(957,262470492037476332793191841836),(960,3449113),(961,15237582630762551107615),(962,3514649),(963,3547417),(966,3416349),(967,15237582629114559127646),(968,1441321209106374685),(969,9335007351839747350612),(970,4685981958111746252841),(975,314474552710793190325012996128),(978,3449129),(979,3481897),(981,3547433),(982,14499618272979467206722),(983,14942340130748496445506),(984,1783483730447679532),(985,1819512527466643500),(986,1842030525603495980),(987,4686036011203080773682),(988,1139543211641249844),(989,15435874389),(992,86867257655319),(997,279796514062347898620161081366),(999,14130777965446639697951),(1002,3547447),(1003,3252551),(1004,3318085),(1011,3547457),(1012,3318087),(1031,122060489285767),(1032,140201692487825),(1033,846777897297674292),(1036,139102516387892),(1039,933445177517486532621052477519),(1042,262472003637517751443241058334),(1047,3416421),(1048,3449189),(1049,3481957),(1050,139102516822212),(1054,1040449725718257799),(1055,3481959),(1057,1720444884563640379),(1062,11363716796102272688133),(1065,6789226065278165745716),(1066,3481969),(1071,38388006967746293205008422),(1072,139104395944149),(1073,1032518465439133596883513319444),(1077,139102516822164),(1081,36574359997418663395590176),(1084,15435874391),(1089,9334881264244320411700),(1094,11363739317949035880468),(1098,38387859407305048609521695),(1100,13134969046239419998249),(1103,1441221707330674705),(1109,1139536064412196919),(1117,9335070435223771988021),(1122,125352446599209),(1137,1261089811427672072),(1147,828762948495392820),(1154,15053034108739421585474),(1156,13208440776058035019846),(1157,175930383761439),(1158,120410818740383),(1159,1032506372676056076587421311017),(1162,564567156693471044645457993780),(1166,631425893449107669747764527157),(1169,15436775526),(1170,139103053660244),(1173,9408974517204690960591),(1177,4464580473187998277652),(1179,4103505915361204218941152709762555478542745641),(1180,1139543211306033340),(1183,1441214007326769193),(1187,1139543210634485812),(1188,125358620958772),(1189,124826276857169123924754470),(1194,32702415033071574984971967466806770913572894900264),(1195,37783396506504934216425501),(1198,563012082606710825),(1200,140203236450511),(1202,89464237222577361335427080),(1203,9408961005854911881399),(1204,1720444884832075831),(1205,1711436585125765173),(1209,4686036008454570074160),(1229,125358553669749),(1236,36574359943347429515198493),(1238,1116972980930379896),(1240,38387859407305049414828063),(1257,314468205850073573737623715848),(1272,38388006967746290587762736),(1277,16644735096),(1284,4686036011203080994878),(1286,1441220607818932253),(1287,14362001493),(1288,1819524075560099884),(1290,38387674840760930791579668),(1297,1441184869798633501),(1301,1387175209375014941),(1308,3383607),(1309,3416445),(1310,14093884498193834369086),(1311,140203706269907),(1312,36574359997418663529906208),(1315,1139540462862508180),(1317,139104999415860),(1319,3383679),(1320,9408979010355400523828),(1321,1261054626854256648),(1322,38388006967746293205008432),(1324,1387177408264028189),(1325,8744711522236567945300),(1326,108203214782563847118823494),(1327,4686036011203483729982),(1337,14698152091),(1338,14698602631),(1340,2629943),(1341,1139531116677685405),(1346,959370087072161844),(1347,1139527816062410804),(1349,120960709206164),(1350,1139511871331786804),(1352,14093884496544902553647),(1353,4649875533854591027643909413584288548213080108),(1354,3416373),(1363,3449209),(1366,36574359997423614150819857),(1368,3383655),(1369,9335083945472764264501),(1376,120960574447668),(1378,8449568153646620778548),(1379,38388006967746290587664416),(1380,391846156621488159),(1382,16644735060),(1384,309521886338902304169849552916),(1386,4685743240939793858592),(1389,34155954712645874571542550),(1391,11843372709052802367539),(1392,950360687451996212),(1393,1139538814199095509),(1403,15301640277),(1406,274854728760860953956114251806),(1407,1441221703438303264),(1408,131956697145449),(1410,62871706505693199774892168),(1411,1396185707164639270),(1413,519972560685220444057103921903401056059422),(1417,172884214037704915515960771081949860315165),(1420,1823994134915096582),(1426,59488916131983744046680402108340305926),(1429,4612235516959112167456),(1430,16712007752),(1432,1396180210076278806),(1435,1080989263283986504),(1437,1148542163887808564),(1438,309519165370220336678976094228),(1440,1416267479735343670697308123708081345682194461),(1444,85767611809813),(1445,9408965504507206557855),(1446,9297717506788045537310),(1449,1139536614236266646),(1450,140202162643104),(1451,10920936402533539455012),(1452,1396163716931960863),(1457,8560320698775009263749),(1458,1711436586065690677),(1461,115457101795697490987040815),(1463,1031445275242373253),(1465,10920927395334150496294),(1466,1126024165952250003),(1467,175925887311889),(1468,2576143351784017126993728188547103),(1470,38387453524891682654838822),(1471,572025877991751711),(1472,4685968447862754172966),(1473,122060220833942),(1474,38387896273771601955577897),(1477,2109625640724032447088760203673608),(1478,2287643989510319243286),(1479,139652204838985),(1480,980563370873363788397086621728),(1483,96723437479030160015982640),(1484,17046683733),(1486,17047388286),(1489,118211795779732),(1490,175930249445405),(1493,11363739314100409442324),(1494,1148557009375387855),(1495,10920940906132697063462),(1496,10920981438529343397926),(1499,1085494519158989007),(1506,3121509),(1507,127008023134415),(1508,14698602694),(1510,9150553435095270719608),(1512,9664012297),(1516,14093884496544566927422),(1520,1139542662422634656),(1521,132506051010720),(1522,31133566412661803815411720),(1523,132505581248672),(1524,4612235513110284541984),(1528,126451958226985),(1534,140202162569366),(1538,138551150108828),(1539,16980336855),(1545,1085498366040080493),(1546,108203214782563847118823462),(1547,14765645984),(1548,140202162667670),(1558,14020097521899197399100),(1560,139102651064516),(1562,125358553464919),(1563,1135007172124975158),(1565,1135033560404377661),(1566,138548934672445),(1567,11438129865658947002390),(1568,572025877991653407),(1569,131949516365865),(1573,14093884498192089202719),(1575,115461677007078480159907902),(1577,125352446664809),(1578,1026920778719633462),(1579,1026937271394050132),(1583,140203907580111),(1584,100066161918015),(1591,2150190453584585897409895756611588),(1593,1787965339640979460),(1595,13208332683068297371689),(1597,1441214007192395808),(1601,1085497268072390852),(1602,1396180759832092691),(1603,1117018059497611305),(1610,886400735277397602011667947561),(1612,127008022716563),(1615,140203907473568),(1618,14093884491596093415511),(1620,140202028032157),(1621,2576128491667288936085707345477676),(1625,14363033686),(1627,14020097521898996146236),(1632,9150553421901131186296),(1634,14093884496544902029359),(1643,1819512527466668073),(1644,421967749342159459622661963987299036446724),(1645,118211594518663),(1648,107598678076773038438522948),(1649,140202162667655),(1651,1441221708136013856),(1652,262463237744553761983627837444),(1653,121510330744904),(1654,1441220604194979871),(1656,10920940921525859852293),(1659,7932955736241568268447),(1661,38388006873147058442993686),(1662,59487456038678643604649163526769541223),(1667,1139536064346210508),(1669,4686022494353931821085),(1671,31434358922440823179313160),(1673,74961592138865116760277112),(1675,139103052660764),(1683,38388006981251042021662752),(1686,8191322758107861598354),(1687,8412697199442405212308),(1689,37783433390988081404280864),(1690,257513593355233567821487407121),(1695,31133566412661804285370376),(1702,14093884489945752133694),(1705,1860056471401062422),(1706,15436906723),(1707,31132127499066211769253910),(1711,89770933429067899971493926),(1712,7727890247903576009709022910128169),(1718,4685968442361504858143),(1722,107599010100150317097787465),(1725,59489565169092874325779411905010057288),(1727,108203214782563847118413862),(1729,8377402724799867251619418779992086),(1730,170427993604127),(1733,2576175536713622981926657091674158),(1734,122060220588179),(1740,9408965505606718382214),(1746,13872514559911377379369),(1754,120960709206212),(1761,8449590687589824315464),(1763,1139528913762000980),(1764,120960574963845),(1767,122060220833815),(1772,15938558905564990767164),(1777,140203907473598),(1779,126458199482470),(1781,1387155418031472669),(1782,140203706007711),(1784,118211795460244),(1785,16644735049),(1789,125358687854692),(1792,175929444237329),(1793,116558701961237),(1794,116560446955574),(1795,14228570166),(1796,1720444885033271351),(1797,963856087936049173),(1800,12214526006),(1804,140202497794205),(1805,122060220809351),(1806,1396185707164639254),(1807,1400652473152299037),(1809,16712081637),(1810,1139547610292068500),(1818,138003609215111),(1819,35665525535645875176710166),(1821,572025879400980511),(1822,1148538865957093530),(1826,14227791956),(1827,12214509622),(1828,1071984270166999175),(1830,11437445230550092947487),(1831,38388006967746293205024816),(1836,89464975227449398050234376),(1838,1040449725516734599),(1840,139102651064453),(1841,175930383663135),(1847,16711606324),(1848,2150190453584401461496005454520324),(1850,1693419988264484965),(1859,11363649242107258052628),(1860,1387164214124453908),(1864,1387137825308483604),(1866,139103052562460),(1867,1783483730783207455),(1874,14227791944),(1879,107598678076772488547999780),(1885,10469679132),(1895,13577375657532561621039),(1896,6247705149970195509013553187291140),(1897,38388006967745190941876272),(1901,136345281011784),(1932,126456051982423),(1945,4685896366076239069216),(1946,1139547610292068540),(1948,262463237855265752722788368388),(1960,131956831232041),(1963,111225344864159680141066285),(1980,2031703),(1983,1031444175731146949),(1985,5387052824449145184297),(1996,140201692881056),(1997,136349106503689),(1999,105015575683230),(2001,1441221702901375008),(2003,11474370266437979136041),(2007,1441182120482775072),(2011,79169669439529),(2015,140202162692246),(2016,116560447070262),(2018,117661972742198),(2021,122060220833990),(2024,38388006967746290587762729),(2026,1139543212379906212),(2027,269902968529932455462302138396),(2036,126457864577158),(2042,1261090910939283464),(2051,1139547611030266004),(2052,17046683735),(2060,17046683769),(2063,132505447014560),(2065,1387177408263913501),(2066,1387137825576951828),(2076,38388006981251042021474335),(2077,38388006981251040142417949),(2080,302206466937805720125092042900195741319176),(2081,4686036006804967432262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752700 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260437080d903e9 0x36c4c3898d1182 0x281403488f28127 0x1dac0d840a58da2) (w 0x20ec44081c507a2 0x1bf43ac871d15a2 0x68459e40e18da2 0xda405280e111b6)) (q (w 0x23e40d09038814b 0x3440528a1b11aa 0x1ddc145836901ea 0xfec03d82310126) (w 0xc845c18fcb0a66 0x1cc368842b00de 0x3d4400984c700b6 0x8940058027004a))) (q (q (w 0x1ee01380250016 0x392049c3050435 0x5546b640a5804a 0x63403185450532) (w 0x131c68b88c904d2 0x9c2031c2af004a 0xe341cf855b1562 0xf2c1d183dd0fba)) (q (w 0x5241b381a10086 0x9c35586d700c6 0x10e15786e10cb2 0x38e06f80d900c5) (w 0x1f7c5588a9504f1 0x6841e5810f8fba 0x139c4c9806306ce 0x86c157804301c6)))) (q (q (q (w 0x24c11880a50cb2 0x2e3c26380270dea 0x10ac0128f5102fe 0x10e013800b00f6) (w 0x380c08b81a900b1 0x3841c688ed0532 0x1b441b48fd100d2 0x39407683050462)) (q (w 0x2e3c01284e7098e 0x1cc0bf80251ea2 0x9c00580130086 0x363401b404380f6) (w 0x1cf4563854500e6 0x1ddc475839f033a 0x19641f182af12f2 0x944de89c31392))) (q (q (w 0x1adc0a6863a806f 0x3a44183868f0876 0x215442181511bd6 0x2ac4527878d152a) (w 0x31ec3ee87df0fc6 0x1b8432c83670342 0x90202cc2af01be 0x164402c88c71d2a)) (q (w 0x3d4438b86f1048a 0x26dc4e18025137a 0x9c00589c9006e 0x33f202cc0430026) (w 0x23ac41d838d0abe 0xda4034875913e2 0xabc4bc8059138e 0x26dc36b80df07c6))))) (q (q (q (q (w 0x272432c86e1006e 0x4c02189bd1386 0x9c012800b1ea2 0x1bd44b3821a806f) (w 0xdc012855d086e 0x3762005c0270016 0xe643728369072a 0xa61b38028806f)) (q (w 0x1f1c5c187851fe9 0x54c298803a8087 0x54c29880f28077 0x23ca02cc00b004e) (w 0x1bd2031c9810eee 0x4b463740698436 0x187c09b80b70b36 0x39c0e5858b16e6))) (q (q (w 0x242c03185e300d2 0x1f9c3d5876b1062 0xdc440887b0462 0x1cc3688369185a) (w 0x4c263807700b2 0xea01bc027004a 0x40e201dc4b10e2e 0x23ac01d807306d2)) (q (w 0x1b540ca821b0eee 0x26f44dd84290dea 0xa5c7118025006e 0xde00980270016) (w 0x12c401385330035 0x36402190228037 0x6c10788db0aee 0xec0e5819500e6)))) (q (q (q (w 0x27244fc80770852 0x388c0128037140a 0x6e013800b052e 0x34d201bc4e71399) (w 0x3c1cf869706ae 0x1ae445188ed02aa 0x232468b8dc70152 0x6ac0cc88ec8077)) (q (w 0x11745f388a30ed2 0xa7c15282ad0f8e 0xb7c743892507c2 0xd9c06c80f3037e) (w 0x139c4c9803b0292 0x8c407280370396 0x1bc437a80930b9e 0x9426380770856))) (q (q (w 0x23aa01dc2971c46 0x6840148be70356 0xd1c0798ebb0032 0x26f44df898f092e) (w 0x3a52014c9bb004a 0x1e8c54a88631d0e 0x2f4445082ad0452 0x72c2eb80df0052)) (q (w 0xec4de89bb136e 0xa614b8e23004a 0x139c45181b511d9 0x22840da88ea8077) (w 0x1f9c5bb890b0076 0x1b441b48c2d1102 0x6c5ce802900e6 0x4c013800b052e)))))) (q (q (q (q (q (w 0x14dc22b82768027 0x1a64004801503da 0x28fc6cc86950ce6 0xc6460c8bfd0d7a) (w 0x1bd404c821b064a 0x6dc2ae86f1086e 0x9471182970856 0x26013800b0026)) (q (w 0x1bf4201854d0d41 0x4e004840a8017 0x1bf46168fd70e35 0x284433282a0802b) (w 0x1ac3ab875b0f62 0x4cc27a401b80ce 0x1dd43d140278a92 0x9bc43c402992ca))) (q (q (w 0x4142de87bf1472 0x229415d88108077 0x1f7c21388ef1c02 0x1b4454a89eb057a) (w 0x25f403985bd0056 0x94004801f13be 0x68406c83670026 0xe6448e89c88087)) (q (w 0x41429f8531071a 0x13742708979136e 0x10c78c81a100e6 0x2cda02cc013004a) (w 0x159461f8b650466 0x27244758a391102 0x42401d87bf0ed6 0x25e408285bd0056)))) (q (q (q (w 0x3c6402c887909c2 0xd9c00980250086 0x5dc4f2403b81b2 0xee004803b0087) (w 0x31ea02cc08b0025 0x1cc3688059021e 0x278400f89df1372 0x4c0128009132e)) (q (w 0x18e0d080d906ce 0x196465289370121 0xa041964067855e 0x2acc22e80671392) (w 0x26dc4dd853115c6 0x13844c789bd165a 0x293c54a88551d22 0x31ec3ee87df0fc6))) (q (q (w 0x13740458f51088a 0x3641b3802500e6 0x19e03180130342 0x35fa035c4e100c5) (w 0x29641ec8e710cb6 0x1f7c5588a951d22 0x1b428885190fba 0x3d44157869f18f6)) (q (w 0x26fc4de86e700b2 0x19c368806b131e 0xd9c009802500c6 0xec02181a101b2) (w 0x32ac0a5403b8012 0x18c43178ab1149e 0xabc63d8b2b0fba 0x3f441ce83930dfa))))) (q (q (q (q (w 0x1d4154823680b3 0x2ac43f086d1090e 0x1f7c51d8a950fba 0x273a031c7e310aa) (w 0x242ba406789ba 0x7c4f4403b8076 0xa1c0ae8be080d7 0x2aca036d0070466)) (q (w 0x3cd4571815d182e 0x9437882450a72 0xec039806d200e 0x1ac26e8e450026) (w 0x622036c0090026 0x32a40b388ef02aa 0x244ef802b13d6 0xec2998013004a))) (q (q (w 0x272203ac06d06d2 0x26f4475802b1c32 0x9403a8ac909c2 0xda4009803b0a66) (w 0x22c4be402b80da 0x21e203ac0130012 0x22c4bc407b804a 0x4c015807509c2)) (q (w 0x22e337832680eb 0xd440078f7f03e2 0x22a048c5450ab2 0x4ec05184991efe) (w 0x63c0c987730afe 0x6a4062868b0122 0x12dc7e888ef071a 0x26e403b82af06d2)))) (q (q (q (w 0x14cc4ae89dd16de 0x21542d98bb08117 0x1f843f180630f4a 0x59c45284871c02) (w 0x2dbc0e0808b13d6 0x277c4dc897d13ba 0x14cc004899713c2 0x947a8803b06ee)) (q (w 0xabc1b4802b0026 0x18e03a806d12ba 0x1ee031807b0025 0xaec00780651609) (w 0x2543b9841f0122 0x6a429981130d16 0x1f74265878e8117 0x22840d28e0100b2))) (q (q (w 0x3f44475838d0116 0xabc1b486fd096e 0x25744dd898f137e 0x117431784ee80b3) (w 0x1c041b0896b0686 0x1d5c6378f7f1d2e 0xb9c06880d5098a 0x8a403881c50392)) (q (w 0x28ec3d2878106f2 0x2f4470087df0fc2 0x59c3e088eb1142 0x1644e484271952) (w 0x26ec5b781c1008a 0x13844df898f12f2 0xabc4ae806300f6 0x1b440a4802b06d2))))))) (q (q (q (q (q (q (w 0xddc29984b100da 0x9403a8f510076 0x24021402b8026 0x24659802b8056) (w 0xec0158e448077 0x5b2015c03b09ba 0x6b40b382bb1f32 0x4c14b802a8077)) (q (w 0x161480f842c8087 0x23bc022c4970356 0x1f7c5bb890b114a 0x1bc430289dd0b96) (w 0x272c021806b06d2 0x166004802b0026 0xab445284970141 0x1ac1b485330052))) (q (q (w 0x944ef85e30056 0x103a014c0090026 0x3f452e8c6f0d5e 0x1a8c477865701f2) (w 0x4ac24b86271022 0x1e144528b731d5e 0xab455887a71066 0x1f143e3829d054a)) (q (w 0x68420b83e50f7e 0x232c0df82e905be 0x1644f580291c16 0x27844cb85e300ee) (w 0x72c368802513be 0xda4378860513ba 0xac00989cb00d6 0x244dc80430012)))) (q (q (q (w 0x2600489b909ce 0x24342168be3001d 0x13840044029a03e 0x18e01289bc80b3) (w 0x1a600980690085 0x1ae009805900c5 0x3a036c1a90051 0x1144504071892a)) (q (w 0x242c022cb7711d6 0xa1c1ab87750fbe 0x173c30285311376 0x4c021802b165a) (w 0x388c4dd407580b2 0x243c3ef804480f7 0xac03d83690086 0x2dfc03d85d70026))) (q (q (w 0x16403a807306d2 0x10c004802b00d6 0x137402c89b70026 0x33ac4db40458012) (w 0x15cc21e84910afa 0xf1202cc3b10aca 0x18cc01187eb0722 0x1f7c75781cf0256)) (q (w 0x1f1c54a88330f0a 0x6740df82e90f8a 0x162c2eb81cb0daa 0x15ec7db402386d2) (w 0x317c3d1800f0452 0x231c29985690eea 0x8c06880d9024e 0x175c141807306d2))))) (q (q (q (q (w 0x1f044dd86f10396 0x10c4df89b711d6 0x272402c8e2300c6 0x2427084dd008a) (w 0x26009802b00d2 0x80a009ca731c79 0x1cb417640238096 0x3d5a015c0090d96)) (q (w 0x1e4c451404384ae 0x232022c8c911da 0x1f540048e1d01f6 0x23043bb88b680b3) (w 0x40943bc82e880d3 0x13c2db406b8012 0x81c18f404f8b6a 0x1964021806a80eb))) (q (q (w 0x398409480828087 0x1d940e0406b894a 0x23627580088117 0x30c473082b716a5) (w 0x1adc548804e8123 0x24e32c86db0d6a 0x263204cc14513d1 0x27a2050c97d003a)) (q (w 0x162051ca21003a 0x7447f4059909a 0x14c40de40a591de 0x2de248841c8153) (w 0x12c403481531699 0x1160228b4c80d3 0xa4c0258f390055 0x2416681b30732)))) (q (q (q (w 0x284a015c0d501ba 0xe12025c9e1003a 0x1bbc499886f04b6 0x70206ac0090d96) (w 0x1b2c1ac40e199b6 0x156c1a440e38012 0x7a2072c00f04e6 0x3f5431e8c830032)) (q (w 0x665db858d0bf2 0x1b2c167835f05d9 0x8c58340e78012 0x25e2011c0090732) (w 0x1ae46389b700d6 0x3b64fc801d13b9 0x1a4423080cd16d5 0x19841c4839d0c46))) (q (q (w 0xa8c00486cb1d9e 0x8ec64c88ea819b 0x83467b40f3811a 0x102c079897b11da) (w 0x2eac52082cb071a 0x13a4376814906ce 0x1b2c377886f0ed6 0x1ac20540f98012)) (q (w 0x1ac0d080f880d7 0x13a4343808d0dda 0x1aa07cc0090db2 0x1bb407c816b0d0e) (w 0x3e600484e9011a 0x1dac3ea80e30046 0x1b2c36c86ef10de 0x40c03540238012)))))) (q (q (q (q (q (w 0x8c06e80d9024a 0x1f545278855019a 0x21bc432886d0fce 0x1b2c37686d90dde) (w 0x242748687011a 0x406400e840a8047 0x1bb44de89c70046 0x286a011c08d0012)) (q (w 0x3ca035c9e5003a 0x24e40a983571216 0x2404689c30b86 0x1bbc43787e70816) (w 0x2436586ed0db2 0x406400e844e819b 0x26f44e380cd01bb 0x8e04680090046))) (q (q (w 0x1b7c377865d10c9 0x187430c82310096 0x8e00486cb0046 0x30c42c688bb1efd) (w 0x157c10a81ae8097 0x2a40a9842906a6 0x12942e78b011a0e 0x3cc048804a81e7)) (q (w 0x242e184a5178e 0x8c4de89c70097 0x2344dc808d131e 0x352011c00909c6) (w 0x170c22c804b01a2 0x23400e89c90db2 0x34407c40d58012 0x170c0258459019a)))) (q (q (q (w 0x2400e89c901aa 0x8e0468023137a 0x271a025c27519ed 0x11a011c08d0046) (w 0x240118de7011a 0x1b2c3b580588047 0xc1406d82cd0012 0x231400c8c4280b3)) (q (w 0x272402c886f0dde 0x1b7c00e86cb137e 0x23401189bd0012 0x5ac09488c68033) (w 0x398447588c50382 0x25e441e87770122 0x26f404680090b86 0x406400c8023011a))) (q (q (w 0x2344e38009003a 0x640238de68033 0x2200cc08d0012 0x134095402389d2) (w 0x13c3ae87330036 0x24c0c18a1100fa 0xf1435a86b705a2 0x2eac0b580e71352)) (q (w 0xd9c0d08a2b0f22 0x1dac3c387e701b2 0x293c01e8ab110de 0x1b6c36586ef10ca) (w 0x345c395401b8012 0x223407b8357189e 0x21b41cc8e1d0056 0x21bc3b587d50fce))))) (q (q (q (q (w 0x293c263803d1562 0x1b6c36586ef10ca 0x198c203402b8012 0x1caa023c04f164a) (w 0x3dc085839f189e 0xbb401083570256 0x21bc3b5878705de 0x1b2c3778865149e)) (q (w 0xc26380090db6 0x1fa402340038002 0x8611f879d0f66 0x1144a580691385) (w 0xc0ce81a5077a 0x80401086b705da 0x1d7468b8ab10002 0x21bc3b580e30f66))) (q (q (w 0x219452784c7007a 0x2436d86cb0dde 0x24e452d872e8007 0x24c17489c306ae) (w 0x1e5c0018ed103aa 0x131c01e8ab10eaa 0x1dac0718865149e 0x1b6c36586ef10de)) (q (w 0x112001cd170012 0x188c0d289c300d2 0xc81280c10086 0x21b442a886f0ed6) (w 0x2436d86cb0dde 0xe263801b0056 0x344021c459136d 0x18e40a340038006)))) (q (q (q (w 0x1ae4007843307d6 0x468b89c3180e 0x843ec88470cb2 0x3a243d987b5009e) (w 0x2ac4437876b01c6 0x219452784c7007a 0x2436d86cb0dde 0x23402140018b16)) (q (w 0xac001800101a2 0x23400c84c70036 0x154c3eb88268003 0x1c0c2da84651af6) (w 0x1cdc39d86230d66 0x2ac43328183073a 0x1b2c3778865149e 0x2001c0090db6))) (q (q (w 0x234263800309d2 0x26e2000c0090032 0x4004800389c6 0x2040794001811a) (w 0x2344e189b70037 0x6400480010bb2 0x512000c00909d2 0x6004800109c6)) (q (w 0x26dc4bc80911375 0x8444c8c308043 0x2d4433882f136e 0x1784377886f0faa) (w 0x13a400486db0d96 0x400480030012 0x60468019131e 0xc00cc01d1391)))))))) (q (q (q (q (q (q (q (w 0x23400080090043 0x404689c68003 0x6600c89b88003 0xae46d801d1195) (w 0xf6153863319c1 0x26da021c4e30011 0x3444dc88c71be2 0x23402180df01b2)) (q (w 0x28ec4c78014808b 0x185c2a5855109d2 0x242c71d8a150fbe 0x561b480090d96) (w 0x6a42af85330b01 0x26e447588c7136e 0x93a00ac023002a 0x28ec17483730b26))) (q (q (w 0xfc2a58a4f152a 0x40e43ee87df0886 0x38ec1cf8a1502d6 0x1b641b486cb1216) (w 0xfe0d086fd0012 0x23ac4db877712f1 0x68427d803f1372 0x24365898f002a)) (q (w 0x1140118369011a 0x10c00c80010086 0x1102000c009011a 0x106400740098a32) (w 0xb6a00acc9f203e 0x94c7bf805d0002 0x16341728bb70412 0x3dc19840238002)))) (q (q (q (w 0x19641cc88650cfa 0x3a41f680e0807f 0x129443588351cc2 0x702021c00104fe) (w 0x10e41eb8ac501d2 0x11600082d9043e 0xe27580430005 0x12941f981d30115)) (q (w 0x11e0398a1c8087 0x3c407a404d8006 0xfd402d804c809f 0xbdc79a40038006) (w 0xc0008e250dea 0x19645c24003809a 0x40f38b62809b 0x47c030821280b3))) (q (q (w 0x26c5a58193040a 0x14cc0b481910766 0x40d5856509a6 0x1284288802680b7) (w 0xb7407482fe804f 0x209451c875280bb 0x144428c85b10fba 0x29041e6827b0cc6)) (q (w 0x30f40d08d0b1a4e 0x1bf41cc89bd118e 0x644df80230d06 0xc1406d87171372) (w 0x436f80030d8e 0x13a030c4eb1386 0x138c030404f8002 0x342c3448a4080c3))))) (q (q (q (q (w 0xe6461e81a11a66 0x1bf436f86c70e2e 0x26e400c8683118e 0x138c27580010006) (w 0x387c6c2406180c2 0x3e6c10a846e80d3 0xc203ec00100ca 0xf7c068825d04c2)) (q (w 0x12fc2ff875f00fa 0x24140f881ff1b6a 0xc2c28585110a32 0x32146e78cfb03ee) (w 0x1f743f18a39149e 0xf1413d86630cca 0x164437e83991a16 0xa442528a0b01b6))) (q (q (w 0xd40ec81e1056a 0x235c001830506de 0x8c50086e90d06 0x403089e7142e) (w 0x3fa418886548063 0x2fc6718fcb135a 0x8c1488031143e 0x76450b81e1056a)) (q (w 0x1844f3804f094a 0x1d4415840238002 0x7ec5e38e490b8e 0x195c32c8a010b1a) (w 0xdbc25286fd1a16 0x434188d70006 0x288c3568ade8063 0x23ec28586e91c6e)))) (q (q (q (w 0x3dc66082b11402 0x3efc6718fcb0166 0xdbc0188a1f0aba 0x235c02784a50006) (w 0x1a1c03089e70d06 0x8e7bc80010046 0x231a018c00100b9 0x1a0c1cc8e4d1626)) (q (w 0x78c4df8019137a 0x1f5418280db09d6 0x1b1c5f886ef10de 0x3e0a02ec0010dbe) (w 0x290402a8ac1101e 0xe6461e8ceb1b86 0x6434184a5176e 0x1b1c38b84eb03c6))) (q (q (w 0x163402c86df0006 0x382202ac0010bf2 0x1bf47d18ce70b4e 0xc02a805c80b3) (w 0x1642d7805c80ab 0x21bc43287e7149e 0x310c52086ef06da 0x1b1c02a806b0732)) (q (w 0x233a02ac6df0006 0x231a02cc9df0d06 0x427581e30d06 0x15602a81a100bb) (w 0xc0c0e182470031 0x21cc015835709a6 0x1eac2f986c715fe 0x369443787e7174a)))))) (q (q (q (q (q (w 0xc02a82af0dbe 0x88c4de40618002 0x396402c407d8032 0x1a1c121807d00ee) (w 0x26e202cc001055e 0x1f600088c70d06 0x22941ab805b172d 0x134c341830311de)) (q (w 0x3974044405b8002 0x22dc25280431746 0x70c018805b1196 0x1642c6807d0bee) (w 0x55c5d28061034a 0x21bc43687e70f56 0x12c402a8da5055e 0xc1419a86df0006))) (q (q (w 0x10e27180010046 0x1565c1822f00dd 0x235c02cc0010d05 0x69c699405b8086) (w 0xb4c234851909da 0x1e7c7998d0f0d5a 0x6841cc8ad5170a 0x7e418280db06de)) (q (w 0x1dc50580618dfa 0xc2040c9c50bc6 0x1e9c5ab81c3066a 0x378c1c6830b0fa2) (w 0xb02018c1f9060a 0xc450b8089872e 0x330408d88fb032e 0x3efc67183b501ee)))) (q (q (q (w 0x16442d78081143e 0x271401183050006 0x279c027805b094a 0x9445e440238086) (w 0x1d4413184bf14ea 0x12940118a01178e 0x3de4000804313ce 0x78a018c15b0047)) (q (w 0x52402e4043808a 0x1ddc4d888ea808b 0x26e400c8011187a 0x400186c70e2e) (w 0x44408c81c080b7 0x16a040c055009e 0x138c018804509d6 0xc4061804317e2))) (q (q (w 0x2044f340318002 0x3de401880231312 0x30ec16088d48047 0xe6467d836f187a) (w 0x30dc17a40318e2e 0x2b40188981130e 0xc840e0850b099a 0x15403780f7030a)) (q (w 0x1c5c711842b0d06 0x13c11980250006 0x8a018c0010046 0x3fc56d40439c46) (w 0x1a2022cc6111d6 0x16e46a88f906de 0x2241c683f111fd 0x2b4012805b15b6))))) (q (q (q (q (w 0x16e00081f90d06 0x3e7c04f8c0503dd 0x1a0c1f886f1089a 0x3247e58479004a) (w 0x16c50240818002 0x133404089c9131a 0x3dc0c2831b0382 0x10c215805500de)) (q (w 0x1c5c119804f0062 0xc601180250006 0x232a027c2330045 0x361450688ef1952) (w 0x1e843d38a390fc6 0x17744f589b9175e 0x10c4f2847d055e 0x25f4001804f03f2))) (q (q (w 0x8c012803113be 0x156000834e8063 0x30f41858a790799 0x41427081f9118e) (w 0x223c51e89c280b7 0x13840fc830b0faa 0x9443c8003020a 0xc402183990046)) (q (w 0x554022406f809e 0x109c4e18ca90076 0x11651c8d828077 0x28346f687dd0cae) (w 0x16c463838d18c2 0x40247a889c30076 0x9478c80030e2e 0x10c082806f0046)))) (q (q (q (w 0x13c0fc803109c2 0xc43c80308007 0xc2001c023004a 0x23ba001c0031c22) (w 0xe341cf8761018a 0x944ef89eb158e 0xa018c0010022 0xe00080231cde)) (q (w 0x4e2011c5dd0099 0xee2b880a71c6a 0xabc01186b50ed9 0x417d404383f2) (w 0x13e00082fe809b 0xc02037c00105f9 0x418140818002 0x22e00084d28113))) (q (q (w 0xbda046c00101d1 0x407840918002 0x26e00082d88127 0xe02053c00105e5) (w 0x440940b58002 0x30e00088528183 0x1dc2064c0011105 0x411a40cd8002)) (q (w 0x36600088f681ab 0x13c2067c001019d 0x416b40df8002 0x38e000823881c3) (w 0x251a073c0011229 0x44a440e98002 0x3d6000823c81e3 0x1ee207cc0010c1d))))))) (q (q (q (q (q (q (w 0x440c40fb8002 0x40e000826681fb 0x2942084c0011495 0x413e410b8002) (w 0x44e0008a8c821f 0x2a1208bc0011cdd 0x428e41198002 0x47e0008ae08237)) (q (w 0x27a090c001150d 0x4195409f8002 0x49e00085c4824b 0x2cea094c0010b71) (w 0x4115412d8002 0xce0008032825f 0x76a057c001015d 0x404e41338002))) (q (q (w 0x460008010813b 0x74209ac001043d 0x41a541378002 0x4ee000837e8273) (w 0x320a2c0010871 0x41a6400d8002 0x2ce00080b2828f 0x312a000c00101d5)) (q (w 0xdb425740eb8f9e 0x199c5048a5f06ba 0x242c53c8e4c8293 0xf6c1e1414b8732) (w 0x2c2c44787e70faa 0x1ebc21084b50296 0x7e437486650cc6 0x53e289850d0732)))) (q (q (q (w 0x27ea0a8c0030b85 0x388c0a8c1510006 0x235c01a833e82af 0x55c1ea415d8d9e) (w 0x1b0c3b241578006 0x49e044804d024e 0xeda0afc12f0de9 0x8cc0a84161812a)) (q (w 0x1034091815882cf 0x17740218023075a 0x248c1cc81f90cb2 0x8e0b381570006) (w 0x542021c1310741 0x112011c023004a 0x279a091cab10b76 0xc6f941318d02))) (q (q (w 0x8c00c89c482b3 0xc76d8acc8033 0x8cc00cc1590032 0x59e2748acc82b3) (w 0xf2456d82c50fb9 0x7940e04169855e 0x133418e84630a86 0x2e7201dc10f0076)) (q (w 0x248a011c0230006 0x5b45aa819502d2 0x15740db8687004a 0x7e407f87ca821f) (w 0x5ae4db831511da 0x157401281691379 0x11ac1c6810f015a 0x6401186f10b9e))))) (q (q (q (q (w 0x139c001815702b2 0xe3415786ed02d6 0x6401186f108d6 0xec001815702b2) (w 0x940ac8003021e 0x6dc0ab8687084e 0x11ac1c685cf0aba 0x6601180190de2)) (q (w 0x6439284e708e1 0x58402840198006 0xaec09481c1022a 0x1e453d80b50a72) (w 0x8e0d5855f019e 0x644bc80031c09 0x661578e628007 0x1600280e10f6d))) (q (q (w 0xee058848f00e1 0xe001811702a1 0x14636c86e51311 0x1c604680930381) (w 0x13e0498133009d 0x70404681110235 0x26c09a8145009e 0x44c06481c080f3)) (q (w 0x24c0998088811b 0x1c2044c1190382 0x31406183230416 0xc2a049c09b009e) (w 0x133c07b83fb03ba 0x2d02058c1f909a2 0x52c5be8f330c66 0x1b341b78d330f3e)))) (q (q (q (w 0x7e41cc85d70dfa 0x19640fc8b808187 0x82c06a8088818b 0x27d2044c135040e) (w 0x26ea064c0031bf6 0x24e2067c00309d6 0x26ec01b84590122 0x27cc06789f50dea)) (q (w 0xc4fb800313ba 0x1ee270807a81c3 0x27cc07084c70192 0x15140c540c98006) (w 0x233402c803681c3 0x4bc2e7807700c2 0x1bd437889ed1376 0x27bc06789f5004a))) (q (q (w 0xde00189dd0192 0x25fc067811713e9 0x138c01bc003006e 0x18403d89f480c3) (w 0xde00189f3006e 0x24e421480f3066d 0xf2030c003089e 0x1dec01ec5d30d92)) (q (w 0x3314234854b0292 0xe7c44a8a5f1412 0x339c4328a4f105e 0x28ec0a1886f0fce) (w 0x1b6436486ef10ce 0x93203dc0370dfa 0x964187803d05a6 0x21bc3ea807b02e6)))))) (q (q (q (q (q (w 0x219c51d8143105e 0x293c70483990dfa 0xdc36486ef10ca 0x3a40dd403d8db2) (w 0x34fa064c42b0a72 0xab482040e99abe 0x12940788d2c81e7 0x18413f410f8006)) (q (w 0xe6401b86c90db2 0x6c2e140618b86 0xa9419d8b788037 0xca4485818b1f46) (w 0x1f9c0ce80ff0c46 0x2194527886f0faa 0xdc36485ed0dde 0x1f541cc8e4d0db2))) (q (q (w 0x1b242f686ef10de 0x23aa089c6d9006e 0x9fc05484eb0abe 0x6941568afe822b) (w 0x44c08a85c28233 0x2c4c02e406180c2 0x36c52f8619007a 0x13a42908399060a)) (q (w 0xf46e78258807b 0x28242a284e90a42 0xdc36486d90dde 0x386c038403d8732) (w 0x9ec6758545097e 0x177c61e81a1178e 0x1484252805900fa 0x1bf401e85eb09d2)))) (q (q (q (w 0xdc1cc80610e2e 0xb201ec0030db2 0x4441708103041a 0x4ec07c81c1095a) (w 0xc04d8135028a 0x18649c85c2805b 0x25ec472855f0151 0x12c10380d480fb)) (q (w 0x26c09d8033005a 0xd5c030827e8097 0x1bbc43787e71216 0x18601b86d90d92) (w 0xca081c4e91699 0x40c03e80338156 0x18601e806109d2 0x1842f6801b04fd))) (q (q (w 0x143d8401b806e 0x188c676807b198a 0x293c43787e7033a 0x219c51d814310ca) (w 0x1bf436c86c90dde 0x1e42e14005806e 0x14019815a80c3 0x1600d803d0462)) (q (w 0x315403c84e918ad 0xdc01e80050bda 0x270a002c1e30006 0x34ba002c00509d6) (w 0x2f1c0388dc90a46 0x12942af876505d6 0x15c01d401b8006 0x1c40d7821d012e))))) (q (q (q (q (w 0x341c43080d508a6 0x24e461884590852 0x37cc00184a500b2 0x11c0af89c502e2) (w 0x157c0548df2807b 0x57c4e2803d11f6 0x7ac026407b808e 0x32435f833501f2)) (q (w 0xc1405a80af0212 0xae401d404d8006 0x1c40d78057012e 0x10a468380d508a6) (w 0x129449c8c3108b2 0x335a02bc003180e 0x34c3ad835b0086 0x4ac0e6829f0802))) (q (q (w 0x1e145ab8baf192a 0x1f443e987a7107e 0x39340fc80770f9a 0xc544e889b71192) (w 0xe6418280db0dca 0x2ea021c0ff033a 0x1fc400382d5093e 0x32540958049080e)) (q (w 0x20fc3c2862518ee 0x1f343e887d3105e 0x2d244de858b1c9a 0x19442738025118e) (w 0x10c07f830501b6 0x1340b8819d00ae 0x11c372839900f6 0x11c02b82f88087)))) (q (q (q (w 0xab40748bae8093 0x7e403b81ab1146 0x275c18a89b702f6 0x3cc450407d8abe) (w 0x26f40d581f917a2 0x1944273802502f6 0x157c054807d0abe 0x1ec02680430092)) (q (w 0x1402380370732 0x54c06489fa8087 0x27ec08b8e068093 0x11c0248057009b) (w 0x157c054804c8093 0x1402180470092 0x7e00f89e68087 0x12647d801b1be5))) (q (q (w 0x17bc2ea803d1402 0x10c2e786f1138a 0x1401b8047003e 0x1c64319824c803f) (w 0x1f540a78a3b111e 0x1bf47268b850f9a 0xe6418280db0d9a 0x10e02c8df2807b)) (q (w 0x15e002804d938a 0x144431a828501dd 0x1a4685827b0a32 0xdbc69380699a66) (w 0x3fc25d805711ae 0x1b3437e88fb021a 0xc1406d86e5006e 0xe6400f80051416))))))))) (q (q (q (q (q (q (q (w 0x280428c8b4080f7 0x6c6938d0b04f6 0x235c01a89d706de 0x1ec0b8804d02ba) (w 0x36c37286cd0dfa 0xdc0028a0b060a 0x1e0a03dc399003e 0x4ac2be877d0a8a)) (q (w 0x12fc6e480d106d6 0xc25280ff1b6a 0x3fc25d803c812f 0x23ac4df89bd17d2) (w 0x1b9437e8037136e 0x35d412640a9804a 0x1f343ea882f111e 0x162c72680ff0976))) (q (q (w 0xc54476839917d2 0xc1406d86e50dfa 0x1401b80a909ce 0x2f9c2bd800e8153) (w 0x164054819502aa 0x1ec2158297003e 0x30f41cc83c68157 0x23ca057c6e50e2e)) (q (w 0x2bc03b809713a6 0x92c34286a3053a 0x114405386c50e2a 0x15dc0078d2f1b6a) (w 0x43c2a2855b0af2 0x1cc405484a50852 0x1bd4182801f0e2e 0x946aa842b052e)))) (q (q (q (w 0x2b400180ab00f6 0x30c4de40978156 0x36c01b89bf118e 0x2c2053c025060a) (w 0xe646938c3b0b16 0xc8428586cd0e2e 0x65414b8025094a 0x139c03e40a982f6)) (q (w 0x6a405380a90732 0x25c2af817b032a 0x1401b807b052e 0x1cd4500407b803e) (w 0x1c4689883d0a8a 0x293c25284bf1b92 0x145c31a87dd13ae 0xf1428585190a22))) (q (q (w 0xe7c1b7903b1a66 0x25e4d586cd0dfa 0x23ec02b88d7032e 0x7c00280371312) (w 0x16470240a780f6 0x29c03d811712f2 0x1514087897a8153 0x230481c827b0a2e)) (q (w 0x6741cf80a9186e 0x45c47289810dc2 0x1bf438b80a7004a 0x1ec01b801f0d9a) (w 0x2a63bb89fa814f 0xc844bd40ab9312 0x28ec38e850b0a2e 0x230444d87230fbe))))) (q (q (q (q (w 0x45c0d481ab186e 0x157c055829702f6 0x1c5c002807b014e 0xdc00f86cd0dfa) (w 0x40ec25d806880f7 0x65c36686fd06de 0x2624034c3a501fe 0x23ec4d58a0b00a2)) (q (w 0x23ec0cb809711ae 0x144457e40a791ae 0x349c685827b0a32 0x1bf401a836f0732) (w 0x14446b89ab1416 0x5c405480ab9312 0x1b340028057014e 0x173c3788037003e))) (q (q (w 0xa5c4f3405780f6 0x150203dc00500ae 0xab44e588a50a66 0x1ec5f48d57007a) (w 0x1bf401b819d0976 0x4c437089e1003e 0xc4c1d2800500ae 0xf602b88ef12fa)) (q (w 0x45c01e806d1965 0xf602b800513ce 0x232c14b81a10185 0x265c01b801f007a) (w 0x45c4be813113c2 0x7e02b800513ce 0x4c400f85d51371 0x7e002803700ae)))) (q (q (q (w 0x7c002815f142d 0xf60128224806f 0x285c01b80578006 0x2712002c01f000a) (w 0x1200fc9891156 0x22c46b40379ef2 0x1ee1ab836f00de 0x4040826d03d5)) (q (w 0x6001808b02de 0xa5c01b40818d86 0xc4558fc4814f 0xe401d81ae815b) (w 0xfdc047856308fe 0x1314321869d0282 0x161c2be8a47097e 0x1bc407d80b70122))) (q (q (w 0x14c407e8861050e 0x23aa01cc0030dea 0x7e402d80eb00da 0xe40398025137a) (w 0x1470884e10732 0x17a01dc0a7006e 0x1202dc073015a 0x1401d84e11d4a)) (q (w 0xec08b80368077 0xee0488286806f 0x16002803702ed 0x1201bc08b00dd) (w 0xc063405f818a 0x25fc02f89ec80db 0x30ec769408f8006 0x24600282af00be)))))) (q (q (q (q (q (w 0x14275803f1379 0x43c07088ea807f 0xfc2e1801b09d6 0x2194527886f0faa) (w 0x14406785e51cea 0x99201fc15b000a 0x70415d81eb012a 0x2740948a7b024e)) (q (w 0x37cc0018286812b 0x11c485809d86ae 0x2741e640a7938a 0x29c47d802311ae) (w 0x1a1c398889f1162 0x141cc89c5008e 0x165c66c40239312 0x1c0c30d843f0c56))) (q (q (w 0x2f6442186b50d56 0x20bc42a8c8507fa 0x1f8c51c8ab1149e 0x7f401187dd0fbe) (w 0x1432c858b16fa 0x282c4fa805101b6 0xc4e289890732 0x271405380488047)) (q (w 0x12601f80231402 0x6c08780e111f5 0x28e45278df31312 0x2804024801b8fba) (w 0x8e01f89c50046 0x1401185e71389 0x8e001803f13ea 0xd42af85390129)))) (q (q (q (w 0x23ec4588357032a 0x6408c893f15fe 0x280415783990d0e 0xc0028c8700be) (w 0x17c50089c50036 0x11c0118c87066a 0xc002803f1312 0xdbc02e85c28037)) (q (w 0x235c03480aa8047 0x2624505805101b6 0x13400189f50d9a 0x242a00dc01b007e) (w 0xfe016804b06ae 0xca024c0790956 0x6c00280490032 0x314c73a89ba8067))) (q (q (w 0xcc3f08aa709d6 0xce00180050db2 0xfc00c80a911f5 0xcc023801b000a) (w 0x4cc03281b88033 0xc7c07b8bcd14a6 0x35446b820701b2 0x1e4016808d13ae)) (q (w 0xb604d8135028a 0x12940788e610105 0x37cc00180050d0e 0xc1a01fc9c51402) (w 0xfc32c89090836 0x21540168c87138a 0x1f843f18ab10f02 0x27d402380190fba))))) (q (q (q (q (w 0xc00d80050066 0xb6030801a8033 0x321c157802310e5 0x1436c86c7005a) (w 0xc00c801b0022 0x25c02188d68047 0xc4e289f50022 0x23ec3bb8df2805b)) (q (w 0x6401189c5005a 0x8940af40198036 0xc01280050d0e 0x8e0018af68037) (w 0x27a200cc01b0031 0x160200dc01900da 0x229428580b9035a 0x2ab40b181650a8a))) (q (q (w 0x1b944f385e51412 0x6c31486cd0732 0xc00c89dd000a 0x4fc20a85cc805b) (w 0x221c1ae845f105e 0x28f423980410556 0x162c82183bb1c9e 0x944ef86590ba2)) (q (w 0x6c37e8629005a 0x644f089dd000a 0x644be80030732 0xb600c80988037) (w 0x2e454980371395 0x19841ab835d06da 0xce40b28867103e 0x265c36c85e50dde)))) (q (q (q (w 0x6c09a809b13c2 0xb431486cd0dfa 0xc00c89dd000a 0xd741b689548067) (w 0xc7c1c68d331c9e 0x162c1dd8c1503e2 0x4c437086590ba2 0x1bf436686290066)) (q (w 0x27740028135005a 0x26c182801913c2 0xce001801b0022 0x4740d480011395) (w 0x23bc1ab80b90a16 0xce4311887302c6 0x26c4f089970db2 0x6c0088be90bd2))) (q (q (w 0x1b3431489730dfa 0xcc157801913ba 0x6001802d000a 0xc452a83570199) (w 0xb400089e70262 0x277400d8033055e 0xc00287310032 0x3532008c4e30003)) (q (w 0x6600080050cbe 0x27b400285dd011d 0xc00889f5004a 0xc00889f502be) (w 0xb637a801e8037 0x4263812f003d 0x131c01680030022 0x7e00180110002))))))) (q (q (q (q (q (q (w 0x1664405802f000d 0x20bc24481070b9a 0x221c15984350faa 0x25a47278041111e) (w 0x18a436686fd0732 0xffc2c586590016 0x1482184050776 0x3de400040078002)) (q (w 0x32da016c12f0017 0x173c1ab859d178a 0xf7c37b806f0386 0x15426286c3023e) (w 0xbe00285330116 0x233c61d81a103ed 0x1e2e880068063 0x1b8c1cc81050062))) (q (q (w 0x4402386290002 0x14ec2394031800a 0x260442f8a552086 0xbc0188c371306) (w 0x11c016800b004a 0x440008005003e 0x401a00fc01b01b6 0x1434383350076)) (q (w 0x71c21f402d8006 0x151c67886b705a6 0x1e9459882930032 0x28e45278d53105e) (w 0x1f743ef87e103e6 0xe640828aff171a 0x4845058989006a 0x4371802d0dea)))) (q (q (q (w 0x6c2f480db0022 0x66002801f055e 0x1541ab81a90101 0x24476988f30a66) (w 0x1415785e90f2a 0xb60128011008e 0x35840a682a71b15 0xeec2d0813d14aa)) (q (w 0x260c4c086590b16 0x36c3718025005a 0x6c31486cd0dfa 0x4400c80471882) (w 0x7c0008005055e 0x14cc0d480e6805b 0xdbc03d88d70d86 0xcd447d8ed306ae))) (q (q (w 0x11c620802d1312 0x6c00f82af0032 0xc0088001000a 0x275c26c80008033) (w 0x12008c0190022 0x131c02d4005800e 0x30d400040078002 0x14033401b8006)) (q (w 0x3f0401280010036 0x4400380db0002 0x45c00540018032 0x33c4fa40018002) (w 0x42c18b40058006 0x2eb409c8745001e 0x4062003c147001a 0x2840368001003a))))) (q (q (q (q (w 0x2e27180010146 0x364f380bd1439 0x2e000800b143e 0x2b32003c0e3000d) (w 0x2e7bc800b0ca2 0x27a007c00101b9 0x108c147892b01ca 0x1c42ae8fcb08f2)) (q (w 0x4600184a519c6 0xf7c00882e3142d 0x1c46e48ba30a16 0x14040878cc106de) (w 0x4b446b83b519c6 0x355402c84a51f7e 0x2c38b80050b5e 0x3c50f89e70aba))) (q (q (w 0x27146f980030002 0x2dd2002cf79001e 0xc7a005c1c101be 0x27ac09d80890442) (w 0x409a809b0146 0x3e002807909c6 0x4d404d83af00e9 0x2e038800a8023)) (q (w 0x255c1c6831f0416 0x29400880f50056 0x3b44f585d30126 0x1e436d85af1aaa) (w 0x404d8135009e 0x1400784e30006 0x6e4060400f82ce 0xc7c0298221026e)))) (q (q (q (w 0x3d4005820b0646 0x4409a809b009e 0x35540028a1f13f6 0xc000800f0b5e) (w 0x2e0009018800b 0x2c007c01d03c5 0x287c06589e68017 0x4002800b1402)) (q (w 0x2cc32883148023 0x287c4f380110aba 0x4002800b1402 0x2722002c15f1ef2) (w 0x338c146400b8002 0x12947df842908d6 0x4600180f10de2 0x2dc67581410025))) (q (q (w 0x4e00a8c9f203e 0x560028bd1010d 0x33843d68b190011 0x19a431388491096) (w 0xf0414e829f0d46 0x6b44638c3d004e 0x101432b8015092e 0x1f7464a82c918ee)) (q (w 0x1e3441787a7107e 0x2d643e687d11472 0x270c4758c61033a 0x7e42eb898f137e) (w 0x26ec36689790dd2 0x2600180050002 0xc34185828919d1 0x11406b80d3080a)))))) (q (q (q (q (q (w 0x34fc264807f1472 0xab43d187a11716 0x2f444508015118e 0x240ca81ab1952) (w 0x444dc81050026 0x175c0fc86e90d9a 0xe403180730b16 0x26fc4dd800f138a)) (q (w 0x25e400589c3131e 0x2712004c003000a 0x2c0048117001e 0x3ebc0024009936e) (w 0x2a2c3c288e28017 0x361407f85770fa6 0x28140fc88ff1a5a 0x654252898d004a))) (q (q (w 0x2f92007c0050002 0x6ac7e588b507f6 0x27ac214800f0abe 0x94502900901e2) (w 0x1dc4c684eb143e 0xc000800513f2 0x13ac08b8a1e801f 0x400489db001e)) (q (w 0x14bc0c080be801f 0x157400b8429021e 0x125c60940119f7e 0x105c32b88a519c2) (w 0x3254164829d055a 0x20bc3d3883f044e 0x1dc6c287cd0fa2 0x1b340fc85d5010a)))) (q (q (q (w 0xc00289dd0132 0xb241c783c08027 0x1e843d38ab10fc6 0x6ac45282ad175e) (w 0x32a401480b9032a 0x17540fc801311de 0x25f409889dd0132 0x138400180050022)) (q (w 0x195c7d3401189d6 0x2c44768a3f1b0a 0x157421b838d00fa 0x942ea858b03f2) (w 0xc544e6897b0e4a 0x240088acd0b86 0x460018005001e 0xbc2009c4eb0011))) (q (q (w 0x6bc3a882bf12c2 0xc943bb80170852 0x102c002811700b2 0x4400781170026) (w 0x3c08b8acc801f 0x15c002400f8022 0x285c26f806a8023 0x4004800f0022)) (q (w 0x4401089c48013 0x3e00080090d0e 0x400180ed13e9 0x2cc0808a008023) (w 0x279c02c855d11ae 0x42758a1e8027 0x54275800c802b 0x5e275800e801b))))) (q (q (q (w 0x5400b89ab0025 0x243438011001a 0x13840028acd001e 0x24343803d001e) (w 0x12c4004c003000a 0x3e3288008801b 0x600480011731 0x1d3451f838d0161)) (q (w 0x8c0044011800a 0x1894639830a8027 0x20b43ea800b1722 0x48c42087dd10ea) (w 0x7e400886570592 0x142c2ae858b0dd2 0x3400480051336 0x943dd400b8006))) (q (q (w 0x2c723400d8012 0x1bc42e78013001a 0x65437a812501b6 0x10dc1c681b702f6) (w 0x1cc004855d004a 0x40128d55000e 0x941228003001e 0xc002800f0de2)) (w 0x2426e8009141e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h28 h32 h44 h64 h76 h100 h112 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z957,Z4151,Z957,Z957⟩,Z1775,Z2680⟩,⟨⟨(R Z270 u5 5),Z3879,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2009,Z2855⟩,⟨⟨(R u12 Z519 12),Z3981,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1339 u122 122),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨Z756,Z4058,Z756,Z756⟩,Z1545,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3747,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z4167,Z1005,Z1005⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z346,(R Z3906 u100 100),Z346,Z346⟩,(R u32 Z1190 32),(R u57 Z2076 57),(R Z2907 u128 128)⟩,⟨⟨(R u12 Z566 12),Z4003,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1390 u123 123),(R Z2355 u48 48),(R Z3184 u64 64)⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z4090,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,Z1566,Z2580,Z3508⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3792,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u37 Z1912 37),Z2792⟩,⟨⟨(R u65 Z440 65),Z3945,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,(R (R Z2167 u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R Z666 u69 69),Z4021,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1467 21),Z2375,Z3252⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4109 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u32 (R Z1627 u28 28) 32),Z2626,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),(R u37 Z1960 37),Z2815⟩,⟨⟨Z478,Z3963,Z478,Z478⟩,(R u121 Z1277 121),(R u44 (R u12 Z2232 12) 44),(R u57 Z3010 57)⟩,⟨⟨Z711,Z4039,Z711,Z711⟩,Z1507,(R u112 Z2416 112),Z3328⟩,⟨⟨Z926,Z4127,Z926,Z926⟩,Z1724,Z2656,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z4155,Z969,Z969⟩,Z1808,Z2688⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,(R u21 Z1144 21),(R Z2033 u48 48),Z2860⟩,⟨⟨Z531,Z3985,Z531,Z531⟩,Z1355,Z2325,(R u121 Z3132 121)⟩,⟨⟨Z767,Z4062,Z767,Z767⟩,(R Z1550 u96 96),Z2488,Z3447⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1015 u28 28),(R u101 Z1894 101),Z2764⟩,⟨⟨Z379,Z3911,Z379,Z379⟩,Z1195,(R u121 Z2100 121),(R u57 Z2914 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4008,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1422,Z2361,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u112 Z807 112),Z4096,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1592,(R Z2591 u122 122),Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1065 85),(R u101 Z1933 101),Z2796⟩,⟨⟨(R u65 Z447 65),Z3950,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1234 u96 96),(R u44 Z2172 44),(R u57 Z2948 57)⟩,⟨⟨Z671,Z4026,Z671,Z671⟩,(R u85 Z1482 85),Z2395,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z897,(R Z4113 u100 100),Z897,Z897⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2642 u123 123),Z3570⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3860,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2830⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,(R Z1309 u28 28),(R u44 (R u12 Z2239 12) 44),(R u57 Z3014 57)⟩,⟨⟨Z720,Z4044,Z720,Z720⟩,(R u32 Z1513 32),Z2421,Z3337⟩,⟨⟨Z930,Z4131,Z930,Z930⟩,Z1732,Z2660,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4159,Z980,Z980⟩,(R Z1813 u100 100),(R Z2698 u100 100)⟩,⟨⟨Z300,Z3896,Z300,Z300⟩,(R u85 Z1159 85),(R u112 Z2051 112),(R Z2884 u64 64)⟩,⟨⟨Z554,(R Z3993 u100 100),Z554,Z554⟩,(R Z1365 u28 28),Z2339,(R u121 Z3144 121)⟩,⟨⟨Z774,(R Z4080 u100 100),Z774,Z774⟩,(R u32 Z1556 32),Z2541,Z3456⟩⟩,⟨⟨⟨Z61,Z3778,Z61,Z61⟩,Z1033,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨Z402,Z3915,Z402,Z402⟩,Z1201,Z2117,(R u57 Z2922 57)⟩,⟨⟨Z621,Z4012,Z621,Z621⟩,(R (R Z1441 u76 76) u96 96),(R u112 Z2367 112),Z3211⟩,⟨⟨Z830,Z4100,Z830,Z830⟩,Z1598,Z2601,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z2802⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,(R u57 Z1245 57),(R (R Z2219 u108 108) u123 123),(R u57 Z2953 57)⟩,⟨⟨Z697,Z4030,Z697,Z697⟩,(R u85 Z1490 85),Z2402,Z3317⟩,⟨⟨Z903,Z4118,Z903,Z903⟩,(R u37 (R u1 Z1672 1) 37),Z2648,Z3577⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3866,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2839⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,(R Z1314 u28 28),(R u37 Z2291 37),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z724,Z4048,Z724,Z724⟩,Z1517,Z2427,Z3384⟩,⟨⟨Z936,Z4143,Z936,Z936⟩,Z1757,Z2664,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4163,Z985,Z985⟩,Z1822,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z333,Z3901,Z333,Z333⟩,(R u85 Z1169 85),(R Z2060 u100 100),Z2892⟩,⟨⟨Z558,Z3997,Z558,Z558⟩,Z1373,Z2349,(R Z3179 u64 64)⟩,⟨⟨(R u32 Z780 32),Z4084,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1560 32),Z2563,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u37 Z1908 37),Z2777⟩,⟨⟨(R u1 Z408 1),Z3941,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2152,(R u57 Z2929 57)⟩,⟨⟨Z647,Z4016,Z647,Z647⟩,(R u21 Z1449 21),(R u112 Z2371 112),(R Z3234 u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4104 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1603 u96 96),Z2618,Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u101 Z1941 101),Z2811⟩,⟨⟨(R u12 Z471 12),Z3959,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u121 Z1265 121),(R u44 Z2225 44),(R u57 Z3000 57)⟩,⟨⟨Z702,Z4034,Z702,Z702⟩,(R u32 Z1501 32),(R u112 Z2412 112),Z3322⟩,⟨⟨Z922,Z4122,Z922,Z922⟩,(R u101 (R u65 Z1698 65) 101),Z2652,Z3591⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,Z1129,(R u101 Z1996 101),Z2849⟩,⟨⟨(R u12 Z513 12),Z3977,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1328,(R u101 Z2307 101),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z749,(R Z4053 u100 100),Z749,Z749⟩,Z1533,(R u112 Z2470 112),Z3408⟩,⟨⟨Z945,Z4147,Z945,Z945⟩,(R Z1762 u100 100),Z2674,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z959,Z4152,Z959,Z959⟩,Z1782,Z2682⟩,⟨⟨(R Z272 u5 5),Z3880,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1141 21),Z2011,Z2856⟩,⟨⟨(R u12 Z520 12),Z3982,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1340 u122 122),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z761,Z4059,Z761,Z761⟩,Z1546,(R (R u112 Z2485 112) u128 128),Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1011 u28 28),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3907,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1191 32),(R u57 Z2083 57),(R Z2909 u128 128)⟩,⟨⟨(R u12 Z570 12),Z4004,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1391 u123 123),(R u112 Z2356 112),Z3192⟩,⟨⟨(R u32 Z791 32),Z4092,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1571,Z2583,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u37 Z1913 37),Z2793⟩,⟨⟨(R u65 Z441 65),Z3947,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1229 u96 96),(R Z2168 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R Z668 u69 69),(R Z4022 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1470,Z2380,Z3253⟩,⟨⟨Z883,(R Z4110 u100 100),Z883,Z883⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2630,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1102,(R u37 Z1961 37),Z2823⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,Z1282,(R u44 (R u12 Z2233 12) 44),(R u57 Z3011 57)⟩,⟨⟨Z714,Z4040,Z714,Z714⟩,Z1510,(R u112 Z2417 112),Z3331⟩,⟨⟨Z927,Z4128,Z927,Z927⟩,Z1726,Z2657,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z4156,Z970,Z970⟩,Z1809,Z2691⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,Z1154,(R u112 Z2045 112),Z2863⟩,⟨⟨Z538,Z3986,Z538,Z538⟩,(R Z1362 u28 28),Z2329,(R u121 Z3137 121)⟩,⟨⟨Z771,Z4063,Z771,Z771⟩,(R Z1552 u96 96),(R u57 Z2490 57),Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u101 Z1895 101),Z2765⟩,⟨⟨Z395,Z3912,Z395,Z395⟩,(R u32 Z1197 32),(R u121 Z2102 121),(R u57 Z2915 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4009,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1424,Z2362,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u112 Z812 112),Z4097,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1595,(R Z2592 u122 122),Z3515⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u101 Z1934 101),Z2797⟩,⟨⟨(R u65 Z449 65),Z3951,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R u44 Z2175 44),(R u57 Z2950 57)⟩,⟨⟨Z688,Z4027,Z688,Z688⟩,(R u85 Z1484 85),Z2398,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z898,Z4114,Z898,Z898⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2644 u123 123),Z3572⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3861,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z2832⟩,⟨⟨Z502,(R Z3969 u100 100),Z502,Z502⟩,(R Z1310 u28 28),(R u44 (R u12 Z2243 12) 44),(R u57 Z3015 57)⟩,⟨⟨Z721,Z4045,Z721,Z721⟩,(R u32 Z1514 32),Z2424,Z3339⟩,⟨⟨Z932,Z4132,Z932,Z932⟩,Z1734,Z2661,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4160,Z981,Z981⟩,(R Z1814 u100 100),(R Z2699 u100 100)⟩,⟨⟨(R Z326 u5 5),Z3897,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1166 85),(R u112 Z2052 112),(R Z2885 u64 64)⟩,⟨⟨Z555,(R Z3994 u100 100),Z555,Z555⟩,(R Z1366 u28 28),Z2346,(R u121 Z3150 121)⟩,⟨⟨Z775,Z4081,Z775,Z775⟩,(R u32 Z1557 32),Z2554,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1035,Z1905,Z2770⟩,⟨⟨Z403,Z3916,Z403,Z403⟩,(R u32 Z1202 32),(R u44 Z2128 44),(R u57 Z2923 57)⟩,⟨⟨Z622,Z4013,Z622,Z622⟩,(R (R Z1443 u76 76) u96 96),(R u112 Z2368 112),Z3231⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4101,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1599,Z2613,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u101 Z1938 101),Z2803⟩,⟨⟨(R u12 Z460 12),Z3956,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1248 57),(R (R Z2220 u108 108) u123 123),(R u57 Z2954 57)⟩,⟨⟨Z698,Z4031,Z698,Z698⟩,(R u85 Z1493 85),(R Z2404 u48 48),Z3318⟩,⟨⟨Z904,Z4119,Z904,Z904⟩,(R u37 (R u1 Z1677 1) 37),Z2649,Z3578⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3868,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2840⟩,⟨⟨(R Z506 u76 76),Z3974,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1317,(R u37 Z2296 37),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z731,Z4049,Z731,Z731⟩,Z1518,Z2428,Z3395⟩,⟨⟨Z941,Z4144,Z941,Z941⟩,Z1758,Z2665,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4164,Z989,Z989⟩,(R u44 Z1823 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z334,Z3902,Z334,Z334⟩,(R u85 Z1170 85),Z2064,Z2897⟩,⟨⟨(R Z559 u76 76),Z3998,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1375,(R Z2351 u48 48),(R Z3180 u64 64)⟩,⟨⟨(R u12 Z782 12),Z4087,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u32 Z1561 32),Z2565,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,(R u37 Z1909 37),Z2778⟩,⟨⟨Z429,Z3942,Z429,Z429⟩,Z1220,Z2161,(R u121 Z2939 121)⟩,⟨⟨Z648,Z4017,Z648,Z648⟩,(R u21 Z1452 21),Z2372,(R Z3235 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4106 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u32 Z1608 32),Z2619,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z1957,Z2812⟩,⟨⟨(R u12 Z472 12),Z3960,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u121 Z1268 121),(R u44 Z2226 44),(R u57 Z3001 57)⟩,⟨⟨Z705,Z4036,Z705,Z705⟩,(R u32 Z1503 32),(R u112 Z2413 112),Z3325⟩,⟨⟨Z923,Z4123,Z923,Z923⟩,(R u101 (R u65 Z1703 65) 101),Z2653,Z3613⟩⟩,⟨⟨⟨Z179,Z3876,Z179,Z179⟩,(R u21 Z1130 21),(R u101 Z1997 101),Z2850⟩,⟨⟨(R u12 Z515 12),Z3978,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1336 u122 122),(R u101 Z2310 101),Z3105⟩,⟨⟨Z751,Z4054,Z751,Z751⟩,Z1536,(R u112 Z2476 112),Z3428⟩,⟨⟨Z946,Z4148,Z946,Z946⟩,Z1765,Z2675,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z962,Z4153,Z962,Z962⟩,Z1785,Z2684⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,(R u21 Z1142 21),Z2017,Z2858⟩,⟨⟨(R u12 Z522 12),Z3983,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1341,(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨⟨Z763,Z4060,Z763,Z763⟩,(R Z1547 u96 96),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1013 u28 28),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3908,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1193 32),(R u121 Z2093 121),(R Z2910 u128 128)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4006,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1392 u123 123),(R u112 Z2358 112),Z3193⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z4093,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,Z1572,(R Z2588 u122 122),Z3510⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1915 37),Z2794⟩,⟨⟨(R u65 Z443 65),Z3948,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1230 u96 96),(R (R Z2169 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4023,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),Z2382,Z3257⟩,⟨⟨Z894,(R Z4111 u100 100),Z894,Z894⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2639,Z3568⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2824⟩,⟨⟨Z491,Z3965,Z491,Z491⟩,Z1288,(R u44 Z2237 44),(R u57 Z3012 57)⟩,⟨⟨Z718,Z4042,Z718,Z718⟩,(R u32 Z1511 32),(R u112 Z2418 112),Z3333⟩,⟨⟨Z928,Z4129,Z928,Z928⟩,Z1728,Z2658,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z4157,Z971,Z971⟩,Z1810,(R Z2696 u100 100)⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,(R u85 Z1156 85),(R u112 Z2046 112),(R Z2880 u64 64)⟩,⟨⟨Z550,Z3991,Z550,Z550⟩,(R Z1363 u28 28),Z2335,(R u121 Z3138 121)⟩,⟨⟨Z772,Z4064,Z772,Z772⟩,Z1553,(R u121 Z2516 121),Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R u101 Z1896 101),Z2766⟩,⟨⟨Z400,Z3913,Z400,Z400⟩,(R u32 Z1199 32),(R u121 Z2106 121),(R u57 Z2918 57)⟩,⟨⟨Z618,Z4010,Z618,Z618⟩,Z1429,Z2365,(R Z3209 u122 122)⟩,⟨⟨(R u112 Z818 112),Z4098,(R u112 Z818 112),(R u112 Z818 112)⟩,Z1596,(R Z2593 u122 122),Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u101 Z1935 101),Z2798⟩,⟨⟨(R u65 Z450 65),Z3953,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),Z2196,(R u57 Z2951 57)⟩,⟨⟨Z692,Z4028,Z692,Z692⟩,(R u85 Z1487 85),Z2399,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z899,Z4116,Z899,Z899⟩,Z1659,(R Z2646 u123 123),Z3574⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3862,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1108 85),(R u37 Z1974 37),Z2837⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,(R Z1311 u28 28),(R u37 Z2278 37),Z3052⟩,⟨⟨Z722,Z4046,Z722,Z722⟩,(R u32 Z1515 32),Z2425,Z3341⟩,⟨⟨Z933,Z4141,Z933,Z933⟩,Z1755,Z2662,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4161,Z982,Z982⟩,Z1819,Z2700⟩,⟨⟨Z331,Z3899,Z331,Z331⟩,(R u85 Z1167 85),Z2053,Z2886⟩,⟨⟨Z556,Z3995,Z556,Z556⟩,Z1368,Z2347,Z3155⟩,⟨⟨Z777,Z4082,Z777,Z777⟩,(R u32 Z1558 32),Z2560,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u37 Z1906 37),Z2771⟩,⟨⟨Z404,Z3917,Z404,Z404⟩,Z1205,Z2135,(R u57 Z2925 57)⟩,⟨⟨(R Z644 u5 5),Z4014,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1445 u76 76) u96 96),(R u112 Z2369 112),(R Z3232 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4102,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1600 u96 96),Z2615,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u101 Z1939 101),Z2804⟩,⟨⟨(R u12 Z462 12),Z3957,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1251 57),(R (R Z2221 u108 108) u123 123),(R u57 Z2955 57)⟩,⟨⟨Z700,Z4032,Z700,Z700⟩,Z1496,(R u112 Z2409 112),Z3319⟩,⟨⟨Z906,Z4120,Z906,Z906⟩,(R u37 (R u1 Z1678 1) 37),Z2650,Z3579⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2841⟩,⟨⟨(R Z507 u76 76),Z3975,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1325,Z2299,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z736,Z4051,Z736,Z736⟩,Z1519,Z2434,Z3397⟩,⟨⟨Z943,Z4145,Z943,Z943⟩,(R Z1760 u100 100),Z2666,Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z990,Z4165,Z990,Z990⟩,Z1841,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z335,Z3904,Z335,Z335⟩,Z1182,(R u57 Z2070 57),Z2898⟩,⟨⟨(R Z560 u76 76),Z4001,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1384,(R Z2352 u48 48),(R Z3181 u64 64)⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4088,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,(R u32 Z1562 32),Z2567,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),Z2790⟩,⟨⟨(R u65 Z434 65),Z3943,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,(R (R Z2164 u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z650,Z4018,Z650,Z650⟩,(R u21 Z1461 21),Z2373,(R Z3236 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4107 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u32 Z1609 32),Z2620,Z3557⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z1958,Z2813⟩,⟨⟨(R u12 Z473 12),Z3961,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1271 121),(R u44 (R u12 Z2227 12) 44),(R u57 Z3002 57)⟩,⟨⟨Z709,Z4037,Z709,Z709⟩,(R u32 Z1504 32),(R u112 Z2414 112),Z3326⟩,⟨⟨Z924,Z4125,Z924,Z924⟩,(R u101 (R u65 Z1704 65) 101),Z2654,Z3614⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3877,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z2851⟩,⟨⟨(R u12 Z517 12),Z3979,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1337 u122 122),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z753,Z4055,Z753,Z753⟩,Z1543,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3432⟩,⟨⟨Z954,Z4149,Z954,Z954⟩,Z1771,Z2677,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z967,Z4154,Z967,Z967⟩,Z1787,Z2686⟩,⟨⟨Z285,Z3882,Z285,Z285⟩,(R u21 Z1143 21),Z2030,Z2859⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,Z1352,(R u101 Z2322 101),(R u57 Z3124 57)⟩,⟨⟨Z764,Z4061,Z764,Z764⟩,(R Z1549 u96 96),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3753,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1014 u28 28),(R u101 Z1891 101),Z2753⟩,⟨⟨Z378,Z3910,Z378,Z378⟩,Z1194,(R u121 Z2096 121),(R Z2911 u128 128)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4007,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1393 u123 123),(R u112 Z2359 112),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z805,Z4095,Z805,Z805⟩,Z1591,(R Z2589 u122 122),Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2795⟩,⟨⟨(R u65 Z446 65),(R Z3949 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1233 u96 96),Z2170,(R u57 Z2947 57)⟩,⟨⟨(R Z670 u69 69),Z4024,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),Z2394,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z896,(R Z4112 u100 100),Z896,Z896⟩,(R (R u32 Z1630 32) u64 64),(R Z2641 u123 123),Z3569⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3859,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2829⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,Z1296,(R u44 (R u12 Z2238 12) 44),(R u57 Z3013 57)⟩,⟨⟨Z719,Z4043,Z719,Z719⟩,(R u32 Z1512 32),Z2420,Z3334⟩,⟨⟨Z929,Z4130,Z929,Z929⟩,Z1729,Z2659,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4158,Z979,Z979⟩,Z1811,(R Z2697 u100 100)⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z2047,(R Z2881 u64 64)⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,(R Z1364 u28 28),Z2336,(R u121 Z3143 121)⟩,⟨⟨Z773,(R Z4079 u100 100),Z773,Z773⟩,(R u32 Z1554 32),Z2537,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u101 Z1898 101),Z2767⟩,⟨⟨Z401,Z3914,Z401,Z401⟩,(R u32 Z1200 32),Z2112,(R u57 Z2919 57)⟩,⟨⟨Z619,Z4011,Z619,Z619⟩,Z1435,(R u112 Z2366 112),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4099,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,Z1597,Z2594,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1069 85),(R u101 Z1936 101),Z2799⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R u57 Z1242 57),(R (R Z2217 u108 108) u123 123),(R u57 Z2952 57)⟩,⟨⟨Z694,Z4029,Z694,Z694⟩,(R u85 Z1488 85),Z2401,(R Z3263 u123 123)⟩,⟨⟨Z901,Z4117,Z901,Z901⟩,(R u37 (R u1 Z1666 1) 37),Z2647,Z3575⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3864,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2838⟩,⟨⟨Z504,Z3971,Z504,Z504⟩,(R Z1312 u28 28),(R u37 Z2285 37),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z723,Z4047,Z723,Z723⟩,(R u32 Z1516 32),Z2426,Z3378⟩,⟨⟨Z934,Z4142,Z934,Z934⟩,Z1756,Z2663,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z4162,Z983,Z983⟩,(R u44 Z1820 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z332,Z3900,Z332,Z332⟩,(R u85 Z1168 85),(R u112 Z2057 112),Z2888⟩,⟨⟨Z557,Z3996,Z557,Z557⟩,Z1372,Z2348,Z3158⟩,⟨⟨(R u12 Z778 12),Z4083,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u32 Z1559 32),Z2562,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u37 Z1907 37),Z2776⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,Z1215,Z2142,(R u57 Z2927 57)⟩,⟨⟨Z645,Z4015,Z645,Z645⟩,(R (R Z1446 u76 76) u96 96),(R u112 Z2370 112),(R Z3233 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4103 u100 100),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1601 u96 96),Z2616,Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u101 Z1940 101),Z2806⟩,⟨⟨(R u12 Z470 12),Z3958,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1256,(R Z2222 u123 123),(R u57 Z2956 57)⟩,⟨⟨Z701,Z4033,Z701,Z701⟩,Z1500,(R u112 Z2411 112),Z3321⟩,⟨⟨Z920,Z4121,Z920,Z920⟩,(R u101 (R u65 Z1692 65) 101),Z2651,Z3589⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1128,(R u101 Z1995 101),Z2842⟩,⟨⟨Z512,Z3976,Z512,Z512⟩,Z1326,(R u101 Z2304 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z747,Z4052,Z747,Z747⟩,Z1532,(R u112 Z2465 112),Z3399⟩,⟨⟨Z944,Z4146,Z944,Z944⟩,(R Z1761 u100 100),Z2667,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,Z4166,Z992,Z992⟩,(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z344,Z3905,Z344,Z344⟩,(R u32 Z1187 32),(R u57 Z2074 57),(R Z2906 u128 128)⟩,⟨⟨(R Z562 u76 76),Z4002,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1389 u123 123),(R Z2353 u48 48),(R Z3182 u64 64)⟩,⟨⟨(R u32 Z785 32),Z4089,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u32 Z1563 32),Z2579,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),Z2791⟩,⟨⟨(R u65 Z437 65),Z3944,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R (R Z2166 u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨(R Z665 u69 69),Z4020,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1462 21),Z2374,Z3251⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4108 u100 100),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u32 Z1614 32),Z2623,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3839,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),Z2814⟩,⟨⟨(R u12 Z475 12),Z3962,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u121 Z1274 121),(R u44 Z2231 44),(R u57 Z3003 57)⟩,⟨⟨Z710,(R Z4038 u100 100),Z710,Z710⟩,Z1506,(R u112 Z2415 112),Z3327⟩,⟨⟨Z925,Z4126,Z925,Z925⟩,Z1712,Z2655,Z3615⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z2852⟩,⟨⟨(R u12 Z518 12),Z3980,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1338 u122 122),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨Z754,Z4057,Z754,Z754⟩,Z1544,(R u112 (R Z2483 u108 108) 112),Z3433⟩,⟨⟨Z956,Z4150,Z956,Z956⟩,Z1773,Z2678,Z3660⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
