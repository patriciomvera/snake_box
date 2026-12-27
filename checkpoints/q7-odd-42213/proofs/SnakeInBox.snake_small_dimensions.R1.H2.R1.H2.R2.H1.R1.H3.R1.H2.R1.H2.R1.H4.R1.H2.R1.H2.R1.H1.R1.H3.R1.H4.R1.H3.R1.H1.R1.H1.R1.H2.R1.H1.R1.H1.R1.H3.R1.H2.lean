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
private def s2751003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (lf 8486285992611741450374) (lf 14027432133) (lf 16175194349)) (node (node (lf 9887797121270329483268) (lf 13087604776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 118211594469526) (lf 16980599021)) (node (node (lf 47832447049751) (lf 15435874376) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297269) (lf 17114587295) (lf 3375401)) (node (lf 2214846493) (lf 1144019321196232862) (lf 62129453998121) (lf 3408231))) (node (node (node (lf 1089541) (lf 100066161770526) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 6375989263) (lf 2056403)) (node (node (lf 113811198713999) (lf 116560312827956) (lf 113811198713999) (lf 113811198713999)) (lf 1080961229026328744) (lf 8255135771) (lf 140204578824415)) (node (node (lf 1261025489326342152) (lf 125358687682646) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 16845856923) (lf 59930430971941) (lf 3424565)) (node (lf 1368227) (lf 1728707) (lf 909419) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 12080021539) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 16174948559) (lf 8121147495)) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (lf 11363464594523139899412) (lf 12839352759550854397980) (lf 3318163)) (node (node (lf 1286173) (lf 15772467302) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 99517145063557) (lf 56630687883271) (lf 139104396091621) (lf 3506557))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 121510330785989) (lf 8389615675)) (node (node (lf 99516339626131) (lf 15436636262) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 139103053717661) (lf 3408153)) (node (node (lf 34636696870935) (lf 138555109113976) (lf 34636696870935) (lf 34636696870935)) (lf 4228309023) (lf 57731273498697) (lf 3424599)) (node (lf 56628540203047) (lf 1695949) (lf 110620845065368920025317422) (lf 13087408144)))) (node (node (node (node (lf 548883) (lf 117658213859356) (lf 548883) (lf 548883)) (lf 10920940888539839889416) (lf 15906480325) (lf 958515)) (node (node (lf 112710479126669) (lf 125355600674856) (lf 112710479126669) (lf 112710479126669)) (lf 3288703017) (lf 8120885333) (lf 1139548160517701820)) (node (node (lf 118209782145171) (lf 16643981384) (lf 118209782145171) (lf 118209782145171)) (lf 136351858475188) (lf 140202699579551) (lf 3522857)) (node (lf 2214830097) (lf 1441185969645944864) (lf 128108608659625) (lf 3178861))) (node (node (node (lf 4630814725) (lf 116558836432926) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 14027448463) (lf 1728691)) (node (node (lf 82209907429036952849072136) (lf 12080472116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557187603) (lf 16846151899) (lf 2089213)) (node (node (lf 50029859676187) (lf 131955757547606) (lf 50029859676187) (lf 50029859676187)) (lf 4094124061) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 29140078370853) (lf 55531042086981) (lf 1958123) (lf 3408249))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 14027432081) (lf 8523800663)) (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (lf 11363716799950764670996) (lf 16980353243) (lf 3449251)) (node (node (lf 86322065875085) (lf 139653412798566) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021045) (lf 131407277777095) (lf 3227975)) (node (lf 125906229502117) (lf 127007486173319) (lf 139104127590573) (lf 3408255))) (node (node (node (lf 1140924421) (lf 1925283) (lf 1140924421) (lf 1140924421)) (lf 4228243471) (lf 120960574963860) (lf 16980599003)) (node (node (lf 117108525670533) (lf 1925315) (lf 117108525670533) (lf 117108525670533)) (lf 11437512784544503480342) (lf 69825364418639) (lf 3522841)) (node (lf 86441664369572614550765582) (lf 8523341855) (lf 62129454243881) (lf 3178845)) (node (lf 88859811120685952352403462) (lf 1794255) (lf 132507192058031) (lf 125353990062096)))) (node (node (node (node (lf 1335429) (lf 131951865233436) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 15906480269) (lf 1007715)) (node (node (lf 1171471) (lf 131952670539816) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 991319) (lf 14093884496544902529086)) (node (node (lf 118209782145159) (lf 125358553464916) (lf 118209782145159) (lf 118209782145159)) (lf 4228341787) (lf 1810641) (lf 3260715)) (node (lf 10805829777) (lf 175925887369248) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 11074084997) (lf 10604077086) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 16040845519) (lf 8121131061)) (node (node (lf 7674638247921714299016) (lf 138550545711156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 9224371956933029675162) (lf 2072825)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 1062977070778040484) (lf 3506487)) (node (lf 55528088969221) (lf 125908377182341) (lf 68727060930661) (lf 3539321))) (node (node (node (lf 10134560903) (lf 589859) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14698586323) (lf 7986667575)) (node (node (lf 1220629) (lf 1597512) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 14832804045) (lf 3383707)) (node (node (lf 121506572181645) (lf 16644923512) (lf 121506572181645) (lf 121506572181645)) (lf 139100905971869) (lf 1071984270166999238) (lf 3539273)) (node (lf 8412490009117514285188) (lf 44535120453701) (lf 1957999) (lf 3539327))) (node (node (node (lf 4899086345) (lf 16644333688) (lf 4899086345) (lf 4899086345)) (lf 11879702671) (lf 1761367) (lf 16846119099)) (node (node (lf 954848892909928580) (lf 16644595832) (lf 954848892909928580) (lf 954848892909928580)) (lf 101717107859607) (lf 14967070935) (lf 3359007)) (node (lf 7010483411371519295630) (lf 105015911309471) (lf 66528037642341) (lf 3318163)) (node (lf 127005875314855) (lf 1679437) (lf 9372026984762365821102) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 101716168319113) (lf 7449747535) (lf 811059)) (node (node (lf 96216999387271) (lf 100067638165556) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 991305) (lf 17114816751)) (node (node (lf 2214780949) (lf 131955623329876) (lf 2214780949) (lf 2214780949)) (lf 16845873339) (lf 6913040483) (lf 3178801)) (node (lf 319523) (lf 680003) (lf 1080992019110461608) (lf 3457393))) (node (node (node (lf 13221601413) (lf 138549069316126) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 62127843434569) (lf 7852564565)) (node (node (lf 1543675923) (lf 12214403126) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 68725718556749) (lf 3195139)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094009373) (lf 1892455) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 56630151028807) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 8043744303020015894674) (lf 16712007864)) (node (node (lf 5704491029) (lf 14362894422) (lf 5704491029) (lf 5704491029)) (lf 828761849185206420) (lf 14832738461) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 17047576702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228341815) (lf 1071983720075411622) (lf 3293515)) (node (lf 56628003282983) (lf 745549) (lf 69826572574799) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 17046986878) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 118211661586583) (lf 14020088513050675347516)) (node (node (lf 5838725143) (lf 17047249022) (lf 5838725143) (lf 5838725143)) (lf 828762948696850582) (lf 17114587351) (lf 3227941)) (node (lf 8191210140627843072142) (lf 140200551833775) (lf 66527500738601) (lf 3424613)) (node (lf 127005338427527) (lf 6241755205) (lf 13577312605488510992464) (lf 10940022812))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (lf 1384489) (lf 15906513101) (lf 974965)) (node (node (lf 86321394720901) (lf 11274879016) (lf 86321394720901) (lf 86321394720901)) (lf 3288719401) (lf 122060220711062) (lf 139105067180253)) (node (node (lf 84023517546408279781031942) (lf 876616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614297257) (lf 122610245099679) (lf 3408169)) (node (lf 270367) (lf 4228358193) (lf 66527500509225) (lf 3424615))) (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 14027448519) (lf 2056371)) (node (node (lf 113810124955783) (lf 117659824472116) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 14967087323) (lf 140204578824383)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 59930162274341) (lf 3473717)) (node (lf 1466531) (lf 1859779) (lf 876643) (lf 3424627))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 14027448465) (lf 8121147479)) (node (node (lf 14161191059) (lf 12214689846) (lf 14161191059) (lf 14161191059)) (lf 11363716799950764785700) (lf 12839492372788973043740) (lf 3326211)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 68723570810909) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 125906229469349) (lf 98530627489893313900199942) (lf 132507057823949) (lf 3539325))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 117112149942421) (lf 8523833435)) (node (node (lf 117108525670547) (lf 876611) (lf 117108525670547) (lf 117108525670547)) (lf 11437512784544503578662) (lf 1826911) (lf 3424537)) (node (node (lf 86440483642843358226989070) (lf 139654620758136) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 8523341879) (lf 57731273498665) (lf 3490135)) (node (lf 56628540137479) (lf 1679555) (lf 110621361574202983892762670) (lf 9664266256)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929608) (lf 13758931085) (lf 1007735)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 7583703085) (lf 712789) (lf 2089087)) (node (node (lf 100615985488007) (lf 16912449608) (lf 100615985488007) (lf 100615985488007)) (lf 136351858475176) (lf 1827037) (lf 3162411)) (node (lf 270353) (lf 175926021685296) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 78582687194285503361908741) (lf 117658348077086) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532077) (lf 14966972615) (lf 137454121795762)) (node (node (lf 114910844559501) (lf 15772057652) (lf 114910844559501) (lf 114910844559501)) (lf 3959873587) (lf 14967070875) (lf 2089209)) (node (node (lf 10404369013426366930962) (lf 136353804124246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8389107771) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 55528357437477) (lf 125908377247941) (lf 1925347) (lf 3424633))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 16174948497) (lf 8523800631)) (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 101716973740181) (lf 14832853149) (lf 3457285)) (node (node (lf 103914386186381) (lf 16107044971) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021021) (lf 128108608413863) (lf 3293511)) (node (lf 125905692565637) (lf 127008023044231) (lf 130307497500845) (lf 3441023))) (node (node (node (lf 2751537157) (lf 16107044899) (lf 2751537157) (lf 2751537157)) (lf 91277957943850287122137102) (lf 117112082825364) (lf 16980598971)) (node (node (lf 117110136348821) (lf 16107044931) (lf 117110136348821) (lf 117110136348821)) (lf 101717107957927) (lf 69825364418591) (lf 3277083)) (node (lf 87421577519247) (lf 69823216672815) (lf 66527500755017) (lf 3293533)) (node (lf 100617059377319) (lf 1925327) (lf 140203773452495) (lf 126453501706256)))) (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 1695823) (lf 1007699)) (node (node (lf 9961593105863934074886) (lf 136350717116456) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7583703057) (lf 8120868937) (lf 14093884496544902398014)) (node (node (lf 819742003734659206) (lf 126458065109076) (lf 819742003734659206) (lf 819742003734659206)) (lf 8254873627) (lf 1810593) (lf 3309867)) (node (lf 10805813393) (lf 1597507) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 13221568645) (lf 15771877406) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 16040714383) (lf 8389566565)) (node (node (lf 7674638256168252850316) (lf 139650057355316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 1810525) (lf 2072817)) (node (node (lf 120407194837147) (lf 15301697636) (lf 120407194837147) (lf 120407194837147)) (lf 4094074925) (lf 1044961022799544484) (lf 3522871)) (node (lf 55528894341157) (lf 954875284410613892) (lf 62129722662989) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1335368) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14295916691) (lf 2039929)) (node (node (lf 3556941843) (lf 14227767363) (lf 3556941843) (lf 3556941843)) (lf 103915996881045) (lf 16980353237) (lf 3293453)) (node (node (lf 6936696433977169445004) (lf 16912449643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905906333) (lf 1071984270166999206) (lf 3162443)) (node (lf 8412526040113556504708) (lf 5436416071) (lf 69826572574823) (lf 85771570872336))) (node (node (node (lf 40134926016521) (lf 16912449571) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 6376054855) (lf 9372081034554964132026)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 17114587355) (lf 3490079)) (node (lf 8191075032088930599054) (lf 140200551866551) (lf 62129454227529) (lf 3514795)) (node (lf 127004935774343) (lf 5436448837) (lf 1974385) (lf 139647641436176)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 6375989319) (lf 679987)) (node (node (lf 113809185431687) (lf 12080144436) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 1549304248285167688) (lf 17114816735)) (node (node (lf 2214780937) (lf 136353669906516) (lf 2214780937) (lf 2214780937)) (lf 12819325083) (lf 15504023779) (lf 3227955)) (node (lf 417827) (lf 811075) (lf 1117024664621465768) (lf 3482023))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 62127843418185) (lf 7852564533)) (node (node (lf 82814444134824463330082835) (lf 116560447045686) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6863008549520194945170) (lf 51132995575837) (lf 3227907)) (node (node (lf 981886983952629915) (lf 138553766936676) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107757) (lf 61029942616103) (lf 3440961)) (node (lf 88255274414894044026257412) (lf 56630687899719) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 1744981) (lf 2056315)) (node (node (lf 3556941829) (lf 15301640259) (lf 3556941829) (lf 3556941829)) (lf 846776247694688404) (lf 16980353181) (lf 3358995)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228341791) (lf 1908841) (lf 3342667)) (node (lf 30239321546759) (lf 647235) (lf 69826572574767) (lf 92368640737296))) (node (node (node (lf 92368171745412) (lf 98967321215016) (lf 92368171745412) (lf 92368171745412)) (lf 12819226767) (lf 122609976533143) (lf 14020088513050675216444)) (node (node (lf 3691175943) (lf 14227767368) (lf 3691175943) (lf 3691175943)) (lf 855785096552431766) (lf 14967038111) (lf 3309861)) (node (lf 8191210140077751713934) (lf 140200551833759) (lf 57731139051561) (lf 3457381)) (node (lf 127005875298439) (lf 7315497029) (lf 13577312605488510992432) (lf 92369446043676))))) (node (node (node (node (node (lf 548869) (lf 10469572636) (lf 548869) (lf 548869)) (lf 26940786663461) (lf 14027432077) (lf 1007733)) (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (lf 3288719377) (lf 999917328870719638) (lf 139105067180221)) (node (node (lf 100615985488019) (lf 1925192) (lf 100615985488019) (lf 100615985488019)) (lf 136901614280873) (lf 140202699612319) (lf 3424553)) (node (lf 2214846481) (lf 4228358177) (lf 132506789404901) (lf 3457383))) (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (lf 8560118009301034123400) (lf 14966989007) (lf 1859795)) (node (node (lf 113811198828687) (lf 125356405981236) (lf 113811198828687) (lf 113811198828687)) (lf 3691421747) (lf 16846135515) (lf 1148555359906676926)) (node (node (lf 17044376608787) (lf 14362173526) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 107598678076773038304280644) (lf 3506485)) (node (lf 1859747) (lf 1613893) (lf 1007723) (lf 3252619))) (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 132505178595473) (lf 8121147447)) (node (node (lf 10403111059) (lf 15772074038) (lf 10403111059) (lf 10403111059)) (lf 11363716799950764785684) (lf 12839492372788570325020) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 131407277777123) (lf 3162439)) (node (lf 125905424130181) (lf 127008023109831) (lf 132507057823917) (lf 3359103))) (node (node (node (lf 1140924423) (lf 1925155) (lf 1140924423) (lf 1140924423)) (lf 3154436111) (lf 121510330671253) (lf 8523833403)) (node (node (lf 117110136283283) (lf 1925187) (lf 117110136283283) (lf 117110136283283)) (lf 11437512784544503578646) (lf 69825364451415) (lf 3473689)) (node (node (lf 86441664369572614550798358) (lf 139654889193596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228243487) (lf 66528037642343) (lf 3539287)) (node (lf 88858040197222780681601030) (lf 1794253) (lf 140203907735783) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 15906611405) (lf 974931)) (node (node (lf 918828891648401540) (lf 11275165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 8120885321) (lf 69826438225983)) (node (node (lf 118208171532423) (lf 17046683720) (lf 118208171532423) (lf 118208171532423)) (lf 136351858458792) (lf 1827025) (lf 3195179)) (node (lf 88521357631633) (lf 175926021685280) (lf 132506789404841) (lf 3211631))) (node (node (node (lf 9463472261) (lf 125354929586206) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 16040714439) (lf 8389599349)) (node (node (lf 6493974569610265067656) (lf 131953475846196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 14698569883) (lf 2089201)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064504349) (lf 128108474179749) (lf 3424567)) (node (lf 29139809902597) (lf 117111747289221) (lf 2056427) (lf 3449251))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1080978823360118928) (lf 7986798679)) (node (node (lf 14161240211) (lf 139650191573046) (lf 14161240211) (lf 14161240211)) (lf 99517816152213) (lf 121510733455517) (lf 3514795)) (node (node (lf 121508719730843) (lf 16108052592) (lf 121508719730843) (lf 121508719730843)) (lf 103915996946589) (lf 127008828350631) (lf 3375433)) (node (lf 125906229436549) (lf 963883583311200390) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 4899020805) (lf 16107462768) (lf 4899020805) (lf 4899020805)) (lf 11879702695) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 117110136283269) (lf 16107724912) (lf 117110136283269) (lf 117110136283269)) (lf 101717107957911) (lf 69825364353055) (lf 3293467)) (node (lf 122606218076311) (lf 69823216672799) (lf 66527500754985) (lf 3211615)) (node (lf 127005338443943) (lf 1794243) (lf 140203773452463) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 5436465223) (lf 1007667)) (node (node (lf 9961593105864873598982) (lf 138549740404776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 91882494582086001678942224) (lf 696393) (lf 14093884496544365527102)) (node (node (lf 963857191810515078) (lf 14227955796) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819341499) (lf 122060556337312) (lf 3326251)) (node (lf 1335331) (lf 565315) (lf 136904835899561) (lf 3408241))) (node (node (node (lf 10000375941) (lf 131951999451166) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 8781650092566125265038) (lf 8389566549)) (node (node (lf 7674638256168252850312) (lf 12214362166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 68725718605909) (lf 2040049)) (node (node (lf 102814874558611) (lf 15772450916) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 1062975421309026468) (lf 3277119)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 62129722662957) (lf 3219847))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 14698602707) (lf 1693419988264583272)) (node (node (lf 29139004465171) (lf 14228676692) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571364) (lf 14832803997) (lf 3211535)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1135011022429847708) (lf 1044962122311188646) (lf 3195211)) (node (lf 1368103) (lf 5436416069) (lf 62129856897103) (lf 86871082516496))) (node (node (node (lf 4899282953) (lf 16912769148) (lf 4899282953) (lf 4899282953)) (lf 12819226791) (lf 52232641470535) (lf 2072701)) (node (node (lf 3691175955) (lf 16913031292) (lf 3691175955) (lf 3691175955)) (lf 855785096552530086) (lf 14967070879) (lf 3522847)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 62129454227497) (lf 3375461)) (node (lf 100617059360903) (lf 6241787981) (lf 62129856946281) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 92369580261406) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 7449731143) (lf 111830139851395718072385586)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 1794139) (lf 17114718431)) (node (node (lf 270359) (lf 138552693194836) (lf 270359) (lf 270359)) (lf 16845889723) (lf 8634112179769926238370) (lf 3375413)) (node (lf 811043) (lf 1614019) (lf 1117024664621449384) (lf 3539313))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 62127843385361) (lf 7852433461)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 68725718556701) (lf 3252619)) (node (node (lf 981886983818403986) (lf 139653278580836) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107741) (lf 108203214782563847118798918) (lf 3473729)) (node (lf 99517413531813) (lf 56629748359175) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 11208417415) (lf 15301640227) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 6241820693) (lf 8523849851)) (node (node (lf 5704687637) (lf 15302418532) (lf 5704687637) (lf 5704687637)) (lf 846777897163456660) (lf 139103053717709) (lf 3293463)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 62129454243941) (lf 3178833)) (node (lf 56628540153895) (lf 745539) (lf 69826438291535) (lf 100065222246416))) (node (node (node (lf 92368641532038) (lf 100066832859176) (lf 92368641532038) (lf 92368641532038)) (lf 16040583343) (lf 122060220809414) (lf 14020088513050138345532)) (node (node (lf 5838921751) (lf 14362001480) (lf 5838921751) (lf 5838921751)) (lf 855784546461073558) (lf 17114587343) (lf 3211559)) (node (lf 1318945) (lf 140200551768223) (lf 66528037642313) (lf 3539301)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 13577312605488242360368) (lf 98966515908636))))) (node (node (node (node (node (lf 548871) (lf 116558702215196) (lf 548871) (lf 548871)) (lf 10920940892388331929636) (lf 14832738501) (lf 958563)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 7583703087) (lf 5839167561) (lf 16980484317)) (node (node (lf 118208171532435) (lf 16107044936) (lf 118208171532435) (lf 118208171532435)) (lf 101717040857256) (lf 122609976598687) (lf 3457321)) (node (lf 270365) (lf 4228259873) (lf 136904835916005) (lf 3539303))) (node (node (node (lf 2483200005) (lf 10603790366) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 16040730831) (lf 1859763)) (node (node (lf 927837190414786694) (lf 126455917625396) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 14832853147) (lf 17114833145)) (node (node (lf 32437673631771) (lf 15772336214) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 1351717) (lf 55531042054213) (lf 1941739) (lf 3375481))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 16174948557) (lf 8523800679)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 11363716796102272647188) (lf 14832853205) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 138553901154406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399665309) (lf 128108608643271) (lf 3211591)) (node (lf 99517413499013) (lf 118211393151111) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 4899020807) (lf 1335403) (lf 4899020807) (lf 4899020807)) (lf 7449468967) (lf 120960574963908) (lf 17114833147)) (node (node (lf 99516339626117) (lf 1597547) (lf 99516339626117) (lf 99516339626117)) (lf 11437512780695877238806) (lf 69825364451359) (lf 3490073)) (node (lf 86441664369572614550798350) (lf 8523341871) (lf 62129454243913) (lf 3227993)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 132507192058063) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 14832738445) (lf 974899)) (node (node (lf 918828892453707908) (lf 15771959336) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703081) (lf 712777) (lf 14093884496544902529118)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 1826977) (lf 3244331)) (node (lf 10805829789) (lf 175926021586976) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 13893165199) (lf 8121131109)) (node (node (lf 7674566190327676371080) (lf 136351522422836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 16846119067) (lf 16980582641)) (node (node (lf 87421711769747) (lf 139652339056726) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860085) (lf 1062977070778040516) (lf 3473719)) (node (lf 55528894308389) (lf 125907840311429) (lf 1941613) (lf 3473785))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 14430150867) (lf 7986798647)) (node (node (lf 7748434236364146507923) (lf 589891) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 139103053766813) (lf 3547567)) (node (node (lf 88521223348365) (lf 16643981419) (lf 88521223348365) (lf 88521223348365)) (lf 139100905971885) (lf 131407143297191) (lf 3408201)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 9298240007368015970476) (lf 3506559))) (node (node (node (lf 2751602697) (lf 16643981347) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 120960574849172) (lf 17114816699)) (node (node (lf 810733704834072708) (lf 16643981379) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015777091751) (lf 12913148743045081579550) (lf 3490077)) (node (lf 105014032031887) (lf 96114251522628260181950494) (lf 57731273269289) (lf 3244383)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 131407143362735) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (lf 101716705222821) (lf 6376005711) (lf 811091)) (node (node (lf 87420906365063) (lf 139649252048936) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 991317) (lf 14093884494345342271550)) (node (node (lf 963870385950048390) (lf 15772319828) (lf 963870385950048390) (lf 963870385950048390)) (lf 12685107355) (lf 1859683) (lf 3457327)) (node (lf 303139) (lf 581699) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 11074117765) (lf 136350046027806) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 1712209) (lf 8389566517)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 68725718605853) (lf 139654890193136)) (node (node (lf 120407194820755) (lf 131956697071716) (lf 120407194820755) (lf 120407194820755)) (lf 8389107765) (lf 1062977070777794724) (lf 3375425)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 10134610055) (lf 14228414548) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 14430134419) (lf 16712016057)) (node (node (lf 3557007381) (lf 14362001475) (lf 3557007381) (lf 3557007381)) (lf 846777897163571348) (lf 16980353229) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 17046683755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 1071984270166769830) (lf 3244363)) (node (lf 30239724216359) (lf 99135754491495030974873608) (lf 62129856897071) (lf 9663963152))) (node (node (node (lf 92918464454791) (lf 17046683683) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 103367511432038389123694614) (lf 14020088513050675347548)) (node (node (lf 3691241495) (lf 17046683715) (lf 3691241495) (lf 3691241495)) (lf 855785096552530070) (lf 14967038159) (lf 3178789)) (node (lf 8191210140627843104910) (lf 105015642808479) (lf 66527500738633) (lf 3391845)) (node (lf 127005875364007) (lf 7315529805) (lf 62129856946225) (lf 10469269532)))) (node (node (node (node (lf 873787397950718084) (lf 98966650126366) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 7449862223) (lf 2056419)) (node (node (lf 113810124972175) (lf 12080185396) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 6376104027) (lf 17114587327)) (node (node (lf 270357) (lf 139652204838996) (lf 270357) (lf 270357)) (lf 12550824091) (lf 1876069) (lf 3391797)) (node (lf 1351843) (lf 1630403) (lf 893035) (lf 3359091))) (node (node (node (lf 13221798021) (lf 11275624488) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 12396576851988690042896) (lf 8523817079)) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 68725718491165) (lf 3293443)) (node (node (lf 981886983952621714) (lf 15435915366) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 108203214782563847118798886) (lf 3506497)) (node (lf 125905692598437) (lf 56630687948871) (lf 110016382146554406048989228) (lf 3473789))) (node (node (node (lf 13355901063) (lf 15302156388) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 51132995510293) (lf 8389615707)) (node (node (lf 46732801187861) (lf 15435874371) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 121510330736797) (lf 3375385)) (node (node (lf 52229017165847) (lf 139654083887216) (lf 52229017165847) (lf 52229017165847)) (lf 4228309039) (lf 66527500755045) (lf 3211601)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 69826438291503) (lf 9664225296))) (node (node (node (lf 92368641532036) (lf 11274838056) (lf 92368641532036) (lf 92368641532036)) (lf 16040452239) (lf 122060220809366) (lf 14020088509751603462204)) (node (node (lf 47832446984211) (lf 15301640264) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 14966972575) (lf 3227943)) (node (lf 2214846493) (lf 1144019321196298414) (lf 66528037642281) (lf 3359079)) (node (lf 8486322024707362447522) (lf 7315496973) (lf 13577312604388730732592) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259e0c083610719 0xcd434484e11025 0xd3416e4969864a 0xbda4b5c0e7038e) (w 0x1974349496d8562 0x25c6325836d12df 0x25ce129825502a5 0x1e543bbc7bb0eed)) (q (w 0x236205808c92eb 0x18f44bbc0dd0589 0x18641734979854a 0x1f1c394497b8a82) (w 0x25fe3dd87b892fb 0x1a424c0c6270aa5 0x26c05849838ba6 0x4fa4c2c3ef011e))) (q (q (w 0x261e0aa815b062e 0x2626349861505c9 0x1b2436687cb0e62 0xfba364c7610ec6) (w 0x7a4c5c4ff09ea 0x119c234803d01c6 0x263e15282e4931b 0x1f1c3e249918202)) (q (w 0x4824cac7b71327 0x1e5206cc18701b2 0x17e433b899792fe 0x266e06b82c49333) (w 0x14f24cec3050cb1 0x1f1c3d3499f8a32 0x1eec39c49a18f8a 0x1d563da87549347)))) (q (q (q (w 0x1b46368879f0c39 0xbda3cfc7ad0e41 0x268c38f49a586f6 0x1284189812c934f) (w 0xc4e27d847e825b 0x1cda250c3630d25 0x1f1c3db49a98f8e 0x26b64be87369357)) (q (w 0xb8a4d7c38f05c6 0xb1a134c26904ca 0x182416049b1854a 0x1f1c3c942c18592) (w 0x1b0636086dc8593 0x1d62366c6cd0ddd 0x89c1ef87130ee2 0x1bbe0f782f88dbb))) (q (q (w 0x3944d9c2b505ad 0x26de072801e936b 0x1c524dcc1bd05b9 0x1ea238ac2270d8a) (w 0x11a24ddc71f0f76 0x186429449bd889e 0x27062708468937f 0x270e26684df07dd)) (q (w 0x1c7a4e2c24b0471 0x23c400f49c78f76 0xd4416b48f190e2 0x272e1b982389393) (w 0xe3c4d4c9a90f89 0x273e3148480939b 0x1cec4e8c7ad0f55 0xe3c4eac65513a7))))) (q (q (q (q (w 0x27663e3877e93af 0x12c24edc62905f1 0x1c4c11349dd8cd2 0xb2616487c48e27) (w 0x26a44c149df8d22 0x209400f49e18c8e 0xac44e448259036 0x278e4d6838c9393)) (q (w 0xb143cfc79f0f79 0x26364e1898c93cb 0x19ea4e1c7ad0f79 0x27a616089e78f3e) (w 0x19ca4dbc0ed136d 0x8cc11884a90d36 0xb8c4be87b68d37 0x19741b1864b0cf6))) (q (q (w 0x27b61b182e293d7 0xb8a4f7c7370719 0x278e325836313c6 0xe344d1c9a30f71) (w 0x27ce3dd870293e3 0x1eb439d49f58e3e 0x1b3c3b249f78e0a 0x18aa3b2c73308ee)) (q (w 0x1b3c3e146718ce2 0x7a4fdc67b13f3 0x11a423f803d017a 0x113c25284a908ce) (w 0xf7c3aa878c93fb 0x81a4ffc5e10f1b 0x113c4c64a01834e 0x1840d0839f079a)))) (q (q (q (w 0x1d863d68760931b 0x27e639989f90cf1 0x1cb63e587ad0e59 0x2c38787a50d75) (w 0x14cc12b85ce9407 0xd3c11c4a058a5e 0x28263d68704940f 0x281a505c4b308d9)) (q (w 0xec45024a078692 0x283e15282c2941b 0x149a508c7b90cf1 0xac416c4a138c22) (w 0x192c1b189ae942b 0x4cc26784b0935f 0x285e32589ec899f 0xb8a50cc363071d))) (q (q (w 0xa941714a1b8c32 0x287e04480ae943b 0x8e2510c64b1439 0xdfa1a5c34b06a6) (w 0xc6e0bc81730636 0x33a1a9c6c50d85 0x94c11c437f856a 0x25b416c82d706e2)) (q (w 0xadc31546c38562 0x1d8e3b987628d8b 0x8e24d9c0e11365 0x39c4e44a23856e) (w 0x289632e86769393 0x18aa510c3631441 0x1edc33d4a278cd2 0x28ae4f8867a9453)))))) (q (q (q (q (q (w 0xb14516c9a70719 0x26463288990945f 0x84e136821303f9 0x19e2518c66f0471) (w 0x18dc1c88a339346 0xa3c1054a35866e 0x28e62dc8678946f 0x1b1c5084a3b866e)) (q (w 0x28f62fb86789423 0x2a374c6cf0dd1 0x5d235dc6bd0d76 0x16c448346bd8262) (w 0x11543384a3f91fe 0x22fc1d388b88ce3 0x290e1fd86769483 0x22aa522c2b105a9))) (q (q (w 0x1b3c3844a478562 0x1cce36787328e13 0x1b3c3934a4985c6 0x1c9e50182268d9f) (w 0x2852501c1c91489 0x1c3c1134a4b8602 0x220c0f888b88e1f 0x293e3088524949b)) (q (w 0xf7a528c57b126d 0xd1c11c47578eae 0x268c33f4a53869a 0x1e663cd879894ab) (w 0x19b428281330961 0x295e3bb87028a0b 0x1ea52cc03b05ad 0x94c16b4a5b8062)))) (q (q (q (w 0x32e06582ba94bb 0x25b252fc3011489 0x17242984a618602 0x192c07b82e88b93) (w 0x299630a869294c7 0xdb453149ed93da 0x1c1e3cd870694c7 0xfba518c5ad1461)) (q (w 0x1eb43714a678266 0x84e0d082128dc7 0xb86174860f05c1 0xba606884b308d1) (w 0x7a534c3b10a65 0x18a422982db007e 0x26de4db846908de 0x28aa4fdc9fb0e81))) (q (q (w 0x19744f183630c12 0x18dc19b86789457 0x29b61bd86a494d7 0x2ca537c39f0799) (w 0x185433d4a71810e 0x1ee453ac2c514e7 0x2ca363c6c70e3e 0xec42374a77853a)) (q (w 0xb14068846c94f3 0x114c15c862a94f7 0x29fe1ba86a494fb 0x18dc3e0872514e9) (w 0x1f0622a83ee8e4b 0x1ca453ac7c70e01 0x2a0609981568e53 0xb0a541c3611439))))) (q (q (q (q (w 0xda43494a2d945a 0x2a1e2d88676950b 0x18aa544c44f08fd 0x1db2545c321063e) (w 0x29fa3aac3df0eaa 0x9dc0534a7f8cde 0x2a361468390814f 0x17ea547c25306a9)) (q (w 0xb82548c68f0592 0x19e2549c38f135a 0x125448f49e593ca 0x5d42178a66952b) (w 0x299e1cf898b02f2 0xf3454bc4fb0a29 0x299c1f084d90892 0x1fcc32c830705e2))) (q (q (w 0x61c0c5883b102e 0xe441ab817d0306 0x1c143d6873b0716 0x243403a85810416) (w 0xaf44ac8061073e 0x259444b828f066e 0x1ad42a581d512be 0x14c449e4a998d62)) (q (w 0x24ba54dc5af0b62 0x26341e28a9d891e 0x25e406b891f102e 0xcdc31b8959058a) (w 0x233415286b112ca 0x2a7e4868a9903e2 0x262c1e287c108fd 0x3cc07e883b125e)))) (q (q (q (w 0x19e430582e71506 0x1eec3d6872b0f7a 0x2a6c54f871f0e42 0xe7c0ea8659041e) (w 0x257c4ac854d0a96 0x259419b86370d6a 0x7c446682a50d62 0x113c54a47c19532)) (q (w 0x3cc41d84fb08fe 0x19e430582e71506 0x1eec3d6872b0f7a 0x1c7c39083cd1536) (w 0x196454f83e1041e 0x2334152890d0f82 0xe7c0ea8a9903e2 0x257c2a6854b00c2))) (q (q (w 0x259419b86370d6a 0x102429843cd8d62 0x243238fc5330a9b 0xe942374721892a) (w 0x262e390891e8f83 0x26dc541c4d5102d 0x14524dbc325067a 0x13542158a998846)) (q (w 0x5f40c38817131a 0x1eb439d89b70722 0x1d42c0820b0e0a 0xe7c0d081d5121a) (w 0x1ac44b2895900c2 0x19641828897051e 0x257c1e688b30a96 0x11aa1e6c98b0d6a))))))) (q (q (q (q (q (q (w 0x61c1c84705889e 0x1aac1e6498d867a 0x26de3e38774879b 0x149a542c4eb1509) (w 0x1d41054a9b8c32 0x17ea550c581153f 0x174c34749df93be 0x49c09486dc9547)) (q (w 0x4a64db87c4824f 0x1f1634782c90bf9 0xa824dbc7ad0f95 0x2a9613783810456) (w 0x2a9e114822b0701 0x2aa62c3851b0aa9 0x2aae007800d0229 0x8e2556c08702b5))) (q (q (w 0x270c3bc4aaf8bda 0x2ace18a83549563 0x2ad601d80e7148a 0x297a55bc4f708f9) (w 0x11f252cc2b114b2 0x120255cc45509e2 0x23c255dc10908ae 0x19744b14abd8212)) (q (w 0x1d403787e2957f 0x19e44d5877e9583 0x26ae28c85b10a7e 0x26aa3dcc9f30f71) (w 0x74416a49ab8c66 0xbe24f9c22b0566 0x17c2561c05f00c2 0x177c36e4ac5885a)))) (q (q (q (w 0x146c2a94ac78bba 0x17ec3d687969593 0x9d410047978f06 0x2b2e31489db05ee) (w 0x26aa3cbc7970a7d 0x1e5a4d5c65d0ba6 0x2b3628c85d30b62 0x17ea567c4eb12e1)) (q (w 0x184429e4ad192ea 0x1de63d6877895a7 0x1f124dbc9b70f05 0x1e6c3c247c58cba) (w 0x1dfe53a877e8f0b 0x1dea53ac5b10cf1 0x161c32c477b8f36 0xb5c18a8a8e95ab))) (q (q (w 0x7dc17a4a8f85b2 0x1eae4e187aa95af 0xb724e1c1310645 0x55a56cc02f0062) (w 0x15b44804adb8262 0x174c4894add8b06 0x9bc4e24adf9232 0x15602a8554938b)) (q (w 0xb52570c0330a65 0xd4c0054ae38c4e 0x2b9627c848286a7 0x5e2573c1fb05f1) (w 0xc541c04ae9813a 0x272e1bc89ca8703 0xb62575c23106a9 0x9e417a4aed839a))))) (q (q (q (q (w 0x25b413a82f895df 0x19ac11c8af18562 0x2bd628c853e95e7 0xe064b68af10701) (w 0x11fa52eca5d05b1 0x1d8c23b4af789f2 0xd5c17d47638f9e 0x174c2fd4af983aa)) (q (w 0x2bf62e886a495f7 0x2bfe147828d0fd9 0x1d02580c3190c55 0x10f42ff47418e86) (w 0x2c164e5896c9607 0xa82583c03702b5 0x1b0c1c04b098496 0x2c2e15882d715e2))) (q (q (w 0x2b2586c65d0cf5 0x2422587c05300b2 0x340784b11891e 0x17417a4b13802a) (w 0x1e0e3d68782962b 0x154258bc4d308d1 0x1d0c37a4b198a36 0x1d0e32e86908deb)) (q (w 0x1ffa542c65d1509 0x203258dc8cb067a 0x201258ec947067a 0x273258fc90b067a) (w 0x241a4e6ca8506d2 0x742590c5830afe 0x232591c03704aa 0x164053408d8072)))) (q (q (q (w 0x2c8e0cf8b22814f 0xaea0ffc1a103fd 0x16b433942bb8346 0xf3e1cf83ce8ce7) (w 0x116228ec3a30a39 0xe741d944598742 0xed61ce83b48767 0x8020fec1a103f9)) (q (w 0x16a42f842018342 0x17362d385cc8be3 0x7422e7c5a70b9d 0x67c0e741d1833e) (w 0x74e0cf81d2839f 0x2712065c31f0195 0x16a4562431f833e 0x16fe2cf85be938b))) (q (q (w 0x7a20f2c19903c9 0x6640f341e98332 0xabe0cd82ae83cf 0x6da1e1c3970785) (w 0x16842f141b7832e 0x17862d085e08bc7 0x6ea0dcc1970371 0x18c44d841bb832e)) (q (w 0x29661808a589363 0x1282562c6471305 0x192454244a18c96 0x1b2632586c8950b) (w 0x27ca533c18f14cd 0x157456649f3846a 0x26ae2ae89aa959b 0x27324fec3ed13f9)))))) (q (q (q (q (q (w 0x168456349cd8c92 0x1b0e57886c2958f 0x2a4c2c0191309 0x1ae400546bf8d7e) (w 0xae365802a8017 0x89a05dc6db0175 0x1c3411346b98e16 0x89e38882268d97)) (q (w 0xaba135c71704d5 0x1d4c1ef42af8e36 0x1c2e3ac83de8db7 0x18721efc75b07bd) (w 0x1e8c30e470d8f42 0x1bc63e386f08c3b 0x1c3205dc7c70175 0x1e6c36c470d8f76))) (q (q (w 0xae3cd802a8db3 0x1872135c79b04d5 0x1dcc373461d8f5a 0x1bce3b986f28dcf) (w 0x1ae2388c7b30e89 0x1ecc36d46b98f66 0x2e3da800a8db7 0x1be2365c7b50d95)) (q (w 0x1e9437f46f98f4a 0x1c5e3d287488dff 0xaba38dc7a50ecd 0x1e3c11342af8f4a) (w 0x1b4e3b886d2844f 0x1bb236bc7710dad 0x1dc43a546ed8ee2 0x1d263b8876a8e8b)))) (q (q (q (w 0x1c2a35fc7710d7d 0x23a400f470b8ee2 0xf9e1f3801e8e97 0x7a1d0c3a1003d) (w 0x212c00f439d873a 0x1d66473801e8ea7 0x7a1c9c393003d 0xe8c00f439f873e)) (q (w 0xf8e1f1801e8747 0x7a1f6c3ed003d 0x237400f475b9102 0x1dae468801e8ecf) (w 0x7a3b8c8d5003d 0x23e400f477391ea 0x1e6e476801e8f1f 0x7a3d0c8d9003d))) (q (q (w 0x238400f47a3916e 0x1eb644e801e8f4b 0x7a3d9c7e1003d 0x741f7401f9006) (w 0x1ed642783ee803b 0xfba009c01307dd 0x21a43da40198032 0x1d2e434874a87df)) (q (w 0x32a28ec1a50a39 0x6543a940cb8346 0x1d6643387588ea7 0xe8a1c9c84d0725) (w 0x20fc3ad43a3834a 0x1d9e42f87668eb7 0x1dc23dac8530ed5 0x21d43b9477190ae))))) (q (q (q (q (w 0x1e3e43c878e8ee7 0x1e823cdc86d0f35 0x211c3d147a190b6 0x1e9643187a48f47) (w 0x1eca3d6c8430f59 0x1fe400f47b38fb2 0x1eee3238acc803f 0x26123e3c6471355)) (q (w 0x27541c847d9801a 0x6bc4df82c28fc3 0x212e1b489d69007 0x213e19a83371029) (w 0x217e2c1857911fd 0x218e15482a70e4d 0x21a616082c5035a 0xb6452e803103a1))) (q (q (w 0x271c3bb88029103 0x7447848038c76 0x22764a880130032 0x12f41c886c70e71) (w 0x22de06f863d066a 0x1b3c3bc8a9b0585 0x16c433c87c30f7a 0x234631b81af0aea)) (q (w 0x155246ac63314e9 0x13f400c48d983e2 0xd5416b48dd89e6 0x2386311866f14ba) (w 0xa9432a89bb0589 0x70c15a82d891cf 0x23b64e582f691d3 0x1f8247ac9d30719)))) (q (q (q (w 0x23d432a48f9866a 0x2c0a4c2c36911eb 0x23ea4d5c2930b62 0x229a4ddc489091a) (w 0x23324dfc8ad0ba6 0xb624e9c36906c2 0x15f447f49d58382 0x15dc45c49d78ae2)) (q (w 0x15dc47d4a75917e 0xcf43fe4a9b9222 0x18bc49d4acd866e 0xd8445c4b038c5a) (w 0x49405d4b25904e 0x7c42a940bb8552 0x1c8c3bd8526964f 0x15d446882c30c22))) (q (q (w 0x18542d881af0c76 0x199425048d191a2 0x9bc13d80ac9653 0x9fe13f80ac9657) (w 0xacc596c03b05a9 0x2c8c0ad49f393e6 0x184433b4b2f85ba 0x18cc3bb897f0a4e)) (q (w 0x7640ef87269663 0xacc4f982d68e4f 0x2cce07a86ba93e7 0x120259ac0e10ee1) (w 0x77457a4b378c42 0x270e15989c29673 0x2cee1b680f71311 0x17ea59ec28f0721)))))))) (q (q (q (q (q (q (q (w 0x81a59fc59f0b42 0x133a5a0c199032e 0x133e334850308aa 0xad422b8107019d) (w 0xb92067c0e1025e 0x2d0e07a8669855a 0x2d162bf85751271 0xe725a3c13f02a5)) (q (w 0x92c0e84b49812e 0x2d36205808e9697 0xe4a5a7c1dd0a81 0x11a25a8c0e501da) (w 0x3b42344b5381d6 0x2d5e30a82e296ab 0x256400980190f1d 0x2d6e2e9853c96b3))) (q (q (w 0x21c0564b5d8a32 0x149c42e4b5f812e 0x2cca5b0c197033a 0x3445054b3381f6) (w 0x2d8e07b82e49417 0x14924c4c9931311 0x236c4798b658b62 0x254a5b3c3950736)) (q (w 0x2da62cf85a50cf2 0x24445b5c65d11a9 0x3442344b6d923a 0x102c01c83b496df) (w 0x2dc6075815b08da 0x2dce19886610cf5 0x2dd6083810d11e1 0x2d4a55ec1111579)))) (q (q (q (w 0x98c3484b77889e 0xac41854b7984c2 0x12025bdc2dd05b6 0x168c2934b7d821e) (w 0x6640cb820896ff 0x12402585408413 0x2e0628c85248097 0x2dfa5c1c44f08d9)) (q (w 0xd741c64b7f8b3e 0x2e1e5278678970b 0xe325c4c03f0739 0x8325c5c32b06b6) (w 0x1dca0d8c1b100d6 0x67c5c44b8d81da 0x2e3e08782fc9713 0x2e461db84e30905))) (q (q (w 0x2e4e2cf85a30a49 0x2ca332c6650d21 0x16fa222c09f088a 0x17823c5c70b0f16) (w 0xcac5c24b958f22 0xa0c1448712970b 0x17a40fb8552972f 0x4c00c87a09733)) (q (w 0xdba5cdc927003a 0x27dc105436f8e6a 0x187c3524735871e 0x2e7e55e847e973b) (w 0x1a525d0c7410719 0x26a434ac6970c16 0x26dc34a4697871e 0x26264be89889747))))) (q (q (q (q (w 0x82a59cc64f1671 0x264c349477f8efe 0x2e9e5588524974b 0x18cc2dd83f30cee) (w 0x2ea61db848287e7 0x2eae339831913e5 0x11a423584070769 0x2ebe00780e5175b)) (q (w 0xd8c4f8c9f11619 0x291452c81d09763 0x17c0894bb38602 0x2eca5dac47f08fa) (w 0xe065308381154e 0x101c5dbc0130769 0xe325dcc46908d6 0x745ac4bbb9466))) (q (q (w 0x192c3484b5992b2 0x25f44c989ec977b 0x142441149ed8c96 0x16045284bbf91ee) (w 0x2f065c4846a94a3 0xb625e1c6e30241 0x18a416b4bc58c46 0x2f261e58480978f)) (q (w 0x2f2e07580ed003d 0x3ac5e5810d0fe9 0x2f3e14c80b2979b 0x2f4639b897d05c9) (w 0xe7a4c4c64b1311 0x29541c84bd381ca 0xe4252ac33b0b72 0x3945e54bd59346)))) (q (q (q (w 0x26261b189889797 0x9e40fe4bd78dbe 0x14725ecc5550aa2 0x1cdc1c74bdb8b56) (w 0x2f7e072846a97bb 0x28025f0c1dd0e69 0x2cb416b4a019412 0x19744f0838e965b)) (q (w 0x2f8e252867293c3 0x149c57a82050bf5 0x115c1d04be58f32 0x2fa632e868e97cf) (w 0x2fae14c809d0165 0x2fb60758a5305ad 0x2fbe591862905b5 0x79a5f8c0f71055))) (q (q (w 0xb925f9c70f0dfe 0xed25fac0f706c2 0x1341e14bf78812 0x3dc1b0816897f3) (w 0xd7c0f082e282d3 0x78c1734bfb8c9e 0x1c4c38786bf1666 0x106420a853c97fb)) (q (w 0x2d401680b297ff 0x3dc1b082e0805b 0x2ff63278bfc9803 0x1544601c3cd0aa5) (w 0x10b41e74c058d16 0x4c1cf45498a92 0x11ac26884c7017a 0x2662603c05f08ce)))))) (q (q (q (q (q (w 0x1f22604c5d30cba 0x19745484c0b8e1a 0x2352548c6470ba6 0x23a606c7c912fe) (w 0x93c01a840f02a2 0x277a01ac0af016a 0x2e1a0a8c5b10cba 0x14c02a424f8b62)) (q (w 0x18ec19b824e80ab 0x16c45d3867e849f 0xf3a4efc63b066e 0x14f25d3c47f0856) (w 0x1a521dcc5d50772 0x14b40e84c0f8ba6 0x2ac433f4c11807e 0xb6452e81d09827))) (q (q (w 0x17140e48530982b 0x30662be8890982f 0x306e2c3851b0a5d 0x1202577c27d15dd) (w 0x3943ad4c1d889e 0x7ec5544c1f81da 0xac458a8a609843 0x308e02e8200962b)) (q (w 0x2d92551c6471545 0x17e25b2c5190c66 0x174c55182c98592 0x309e2278466984b) (w 0x280a614c9b70d21 0x39c5764a03869a 0x30b60888c1c9857 0x44424184fb0701)))) (q (q (q (w 0x149a1c0c2b11586 0x2f02617c5190aba 0x4aa5e0c109089e 0x18aa618c7130dda) (w 0xd8c47b4c338a36 0x26f401e8c06986b 0x2134467849511a6 0xe4c25383e911ca)) (q (w 0x12b4255847f08fa 0x30e619b88d0986f 0x12b423f80c5186d 0xf42344c378956) (w 0x12544674c3b88ce 0xad45c44c3d91a6 0x11a261fc2dd05ae 0x1aac61a4b5196a2))) (q (q (w 0x310624788ce986b 0xd841c74c4391ae 0x13ac3648476988b 0x30de61b8c428d93) (w 0x1edc1c58a3d0d21 0x1c3436887390f92 0xe6c1cc82a5066e 0x1d8a51ec3630cba)) (q (w 0xe5c0808a8509d6 0x27ba275c6510732 0x23dc32e83630da2 0xe6428a817d0d5a) (w 0x1d8e19b82a50736 0x5e24f7c499119d 0x1b445144c47814a 0xe6c1cc82a5066e))))) (q (q (q (q (w 0x28a627b8a988da3 0x1b22045c08b130d 0x1b260808399072e 0xe4a54cc48d119d) (w 0x1104624c01d0026 0x10a621481789897 0x195206fc0df0589 0x1c3632e870d0f52)) (q (w 0x2d3e1cd8397169d 0x311a625c4471895 0x13843444c4789fe 0x2fc0748392989b) (w 0x27bc35888ee989f 0x314e367877c98a3 0x315623f842b0901 0x11aa5b1c2a516c5))) (q (q (w 0x2d3a62bc469080e 0xe3262cc64f0ade 0xa341c74c5b97a2 0x317e2e8853c98bb) (w 0x1282625c8e51895 0x312c3b14c618cba 0x28f436888eb0966 0x1b4632e864b0c6e)) (q (w 0x1d923b1c567119d 0xd8408089910ca2 0x140427c882311ae 0x4062718399072e) (w 0x192c32e8c0b18c1 0xe64271810111ee 0x40631b82a50736 0x174c56289b70a79)))) (q (q (q (w 0x2d9a3b2c39b072e 0x2b544c8c8db0c66 0x23cc32e876511be 0x1e143e68c609817) (w 0x319624788d698c7 0x234c46b8c4f1379 0x1df2627c495091e 0xcf4605838d0e82)) (q (w 0x23cc325818706c6 0x313e627880118cf 0x1354634c49511a5 0x233c6278c671002) (w 0x10dc2598514989f 0xe3c2ff867702fa 0x1dec3a087950f7e 0x16c45b3877d0eee))) (q (q (w 0x319e47988db0c66 0xe4c0e68a691879 0x60c4008823025e 0x1d041c5838f067a) (w 0x11c408b439386c6 0x4bc3b6817909de 0x60c40086cb1046 0xcf419d832b02fa)) (q (w 0x21241ed838b071e 0x314447983dd11c6 0x282455088ce8edb 0x9dc13a876d0e76) (w 0x176c2a981d503fa 0x1f4425086910ba2 0x195c633851b0726 0x237c182887f051e))))))) (q (q (q (q (q (q (w 0xd8c36887651136 0x30dc35a88eb189e 0x314432588f30cba 0x1db645a89ef11de) (w 0x235c23bc0fd08ed 0xe3c0c1882309f6 0x1d043b0887f051e 0x226c3e887cb060a)) (q (w 0xe5c1b1810118c2 0x138c479864b0732 0x1f243bb8c0a989f 0x192c479836318c2) (w 0x1db42718c4f1817 0x27bc47786b511d6 0x19623b6cc51116a 0x146c1c94c6b8ab6))) (q (q (w 0x15a42ba88df11b6 0x1f44182887f051e 0x156c0808c611136 0x11da1c9cc6b09c6) (w 0x2d8a23bc399072e 0x1ad44754b6386da 0x11ba1c9c39318db 0x16044674c6f89a2)) (q (w 0xc1435a887f11d6 0x19644f788ef0eda 0x27bc477876d0ab6 0x31c4368889a98e3) (w 0x30dc45a876d0726 0x314447989ef11de 0x1b4626a89bc8727 0xe4c3b6c6ab11ed)))) (q (q (q (w 0x1dfa1c9c9ef11de 0x237c1478b4f03ba 0x156c2c8858711d6 0x11f402f847e8eff) (w 0x319c2c388de969f 0x302c147876509c6 0x195c35a88eb06c6 0x156c35588f70cba)) (q (w 0x4fa605c8b511e6 0x2d3c54584ab0a12 0x23dc6348015089e 0x2d9c3ba89d916ba) (w 0x237c28e88eb0c66 0x163c2cb88db119e 0xe5c605887f0b2a 0x23cc2ad839311ca))) (q (q (w 0x2a2c27d813e96cf 0x2d3c25580150a3a 0x14764728393089e 0x165443f80750efd) (w 0x147646788b50a3a 0x313423384090b99 0x8ac18b832109c2 0x12040b6813f0272)) (q (w 0x14741e5858b0b0e 0x542278b4f0956 0x4e661e8b670726 0x23da18bc44f169d) (w 0x1ad435588eb147a 0x15a43b243218c6a 0x19741b18c6d0a3b 0x226c182887f0eda))))) (q (q (q (q (w 0x1ac447986590642 0x1cc2190c31711a6 0x1dfe1b081650de6 0x2d9e07b8c010306) (w 0x2efc6318c59119d 0x2d9e27181dd16ce 0x1dfe07b877f17e9 0x21fc080899d1135)) (q (w 0x406190812316ce 0x174c1b18ba30a79 0x1abc35388eb11ee 0x23aa5b3c39b072e) (w 0x138c5b386af0ec6 0xd8c3b246af916a 0x40435788f28ec7 0x4e41c988b50642))) (q (q (w 0x7e421885f08203 0x1212190c5550aa2 0x313c47b46af821a 0x2d3c47586b10d56) (w 0x2d9e31286b50cb2 0x2b9424186b50641 0x2b961e5855500ba 0x2b925dfc3b30a65)) (q (w 0x4e408088df16ce 0x1db2080c393116a 0x40645a81010c96 0x4e629289750bf1) (w 0x28f23b6c5cb039d 0x313c63349758c6e 0x23cc32e88db0aea 0x310a51ec28f06c6)))) (q (q (q (w 0xd8c17241018202 0x159c3b14b67854a 0x23dc47988eb0cba 0x1d8e35586b10d6a) (w 0x1e1c605c733142d 0xa9431b82c4986f 0x310e19a82c4987b 0x2a660808a9911dd)) (q (w 0x235c24b831711a5 0x31463108b4e989f 0x4044778a99189d 0x1f3c25043938726) (w 0x5943bf86f30c2a 0x23dc07b818306c2 0x138c27d84f91046 0x23bc32281230726))) (q (q (w 0x2a6446b88b50202 0xe4e0c3838c8203 0x135423444a1867a 0x1f3e0c1838c8eff) (w 0x646254a9986c2 0x313e22984689897 0x312a624c0191891 0x3122625c44111ca)) (q (w 0x96c2e74c4991ca 0x31b627f851498c7 0x31224eec4f113b9 0xe2a638c4f109ee) (w 0x19b42584c7386c6 0x13d46244c7589e6 0xe643864c7789fe 0x192c4ba43998736)))))) (q (q (q (q (q (w 0x23dc47988eb0e1b 0x25d635586b10d6a 0x31e645a89ef11de 0xcf419d82651861) (w 0x2e2c600816902ca 0x208c07b81831532 0x1d8423b88d709f6 0x1f2c3a087330dea)) (q (w 0x192c1b18c610fa2 0x1aac35888f711e6 0x24471884909c6 0x2240ac426587ba) (w 0x20043ef84d90326 0xe3c192833d0526 0x1ac447981011532 0x23dc1b186b511d6))) (q (q (w 0x23bc0c188b50d56 0xa3c5f9447793de 0x1c47188490516 0x48403a849a8ec3) (w 0xcf44f88143097a 0x79c04981630256 0x1bfc38d86d50dd6 0xf6c38786cb044e)) (q (w 0x2400388e31092 0x28e2095c18307ba 0x26f446941438676 0x58e06884b308ba) (w 0x16c42fa81bb0419 0x1bc09081630cee 0x4ac37c86ff03ce 0x99c3b081430e1e)))) (q (q (q (w 0x2b1434886090556 0x28243718bf51802 0x1bc44be899312fe 0x11dc39b87390e76) (w 0x3dc0c184eb11ae 0x1c00288e31092 0xd8c32586b511d6 0x23dc35888f30cba)) (q (w 0x22d44f788ef0d56 0x13640c78514800b 0xc5c2278b50800f 0x4ae25984bd11a6) (w 0xb8409580fd11ad 0x161c2a981d51456 0x237c2e888db0a36 0x25fc562869111aa))) (q (q (w 0x1cdc39c899312fa 0x200419e8187071a 0x19740028823000e 0x23cc475864b06c6) (w 0x1aac35886b511ee 0x23bc63c889b04ca 0x208a002c8b513de 0x31c446b84eb18ee)) (q (w 0x58e12c85ce8257 0x14742ad899d10fd 0x23cc32e88eb0eca 0x21fc1478c668377) (w 0x9962ad85870b1e 0x233c42689fd18d1 0x2b945ec83c51892 0xc1443f8a3d0a36))))) (q (q (q (q (w 0x23ac32e82650cb2 0x192c1b181bb11be 0x235c35a89751136 0x1ac4479812b1882) (w 0x27bc47786ab11ee 0x31a21edc8b5000a 0xf6c25883dd898e 0xf1462488cf08aa)) (q (w 0x310446b8ae517b2 0xc1443f8a3d0a36 0x6ec46f82650cb2 0x192c32e83630256) (w 0x23dc47988eb1136 0x1aac35886b512ea 0x23bc08088b5000a 0x27f4258400593de))) (q (q (w 0x125446b88d308aa 0xf74080884d091e 0x4ae22a8b4e8203 0x406467810118ca) (w 0x75446f8aa91321 0x1ddc4ec820b18b2 0x1d443a7874d0e12 0x1604148807307ae)) (q (w 0x108c47588cf0fbe 0xe5c6248c4b0886 0x40433a8437072a 0x22d44f788ef000a) (w 0x1cc35888f280e7 0x1b22039c9ef11de 0x13d447b882306da 0x235c624865109e6)))) (q (q (q (w 0x22d40398c71084a 0x1ad44774073800a 0x163c32c410193de 0x6ec18288df04cb) (w 0x23dc61a889b0c96 0x40435586b112ea 0x21fc4f788ef116a 0x15cc633407380e6)) (q (w 0x1d8c46f8c1b11b6 0x30d4325865d0526 0x1ac428688f711e6 0x233c47587df0d56) (w 0x100422384030892 0x23bc45a800500e6 0xa3c2fe400593de 0x40619b867e80e7))) (q (q (w 0x304a0ddc3370585 0x11f2148c5b10c66 0x115423f4395879e 0xf6e268846687af) (w 0x2d6a1eec4d308cd 0x7a21cbc39b072e 0xdec17e41e98dfe 0x24b4243891c8737)) (q (w 0x743b844259216 0x117648b80190026 0x2f9a23bc3751385 0x126e241847f0796) (w 0x13ae26c808902a9 0xf7a279c2730be1 0x73a28ec3fd093e 0x99c0f246c9807e))))))))) (q (q (q (q (q (q (q (q (w 0xb62375c53d0a82 0x1c6e158830101d6 0xb921dcc5670771 0xdfa3a6c6090c06) (w 0x27723a7c45301ca 0x250a264c4c908aa 0xaea3a8c56b0afa 0xb123b0c0c10596)) (q (w 0x66c0dd476390c6 0x1fda0ddc637032e 0x123c4284765867a 0x2182424c8590fbf) (w 0x39c3a9484d8ba6 0x61c40c87f70216 0x2162431c0bd0306 0x21543a981110916))) (q (q (w 0x21fe05e80eb01ce 0x2a1445ac6ab10ed 0x218c1c687371326 0x21cc43f87f7067a) (w 0xd5c08588190d62 0x44442c8301162a 0x21fe24a885090c7 0x218c3a980ed10aa)) (q (w 0x4445e04863817a 0x292c43f88551092 0x30b442c484990c6 0x1d4c5618851091e) (w 0x21fc42a80e501da 0x21940ca8a53151e 0xc041588af10d62 0xe32431c84914c2)))) (q (q (q (w 0x125442a80eb0eca 0x1d410487070e7a 0x2c3a104c55b10a2 0x8e418f875304aa) (w 0x1fdc3eb837101c2 0x60c0c3818b1032 0x656432819502fa 0x82610882091079)) (q (w 0x53e05a814f0161 0xd5c0ca82090cb1 0xb5417c86b110e6 0xac443182d714b2) (w 0x2124530830115e2 0x2d0452b8b60832b 0x217414786330b62 0x156c2c78587107a))) (q (q (w 0x84618086588413 0x1bba3a9c0ed13a9 0x126442846ef8222 0xcf40c088f48ecb) (w 0x65c1d385288faf 0x1d9443747f7833a 0x20660c0838c8ecb 0x21aa424c1f71591)) (q (w 0x6543b24863851e 0x219631482d8832b 0xeca437c6b10ec9 0x7242e4487f839a) (w 0xc2e101830a91a7 0x992471cba30a7d 0x192c45a4975860a 0x21aa4c8c195108a))))) (q (q (q (q (w 0x2a82104c58b0412 0x1cbc428858b8e0e 0x21ac43b828f142e 0x66c0cc86b50d56) (w 0xc1441e8195108a 0xd8c3968690933b 0x66c0cc865d142e 0x21bc4398195108a)) (q (w 0x66e2ca8658832b 0x21aa4e1c4090765 0x196435a8209109a 0x21cc3558877032a) (w 0x1d944ce899110de 0x8262168a6e832b 0x271c0dd484d8aa6 0x21aa437c1951082))) (q (q (w 0x165c42e8b610b62 0x210431b855b0b2a 0x6ec4204991832a 0x15fc32a41bb832a) (w 0x27561818658933b 0x1736208825b0b99 0x1fde42887f710b9 0x11b2431c8631681)) (q (w 0x3443e049dd8c42 0xe94068846a8f83 0x27f6358887293df 0x16044284a398376) (w 0x1c1c35a886290a3 0x21ac4288a390e46 0x21bc4fe48638d6a 0x21dc437ca210e56)))) (q (q (q (w 0x156c4ea88450d56 0x20f40ca88410332 0x66443749fd90c6 0x275442281951082) (w 0x21be45a8863107a 0x21cc0dd8c531321 0x218c41e886f0d4e 0x21cc1d283dc8377)) (q (w 0x1e043bb89910a52 0x21dc2e986470a7e 0x2174430863b0376 0x27f443785950b1e) (w 0x65c0cc8863107a 0x21ac0ca8841033a 0x1f7c42c844f0d6a 0xa3c4288b40832f))) (q (q (w 0x1c8c38386b510d6 0x211451088b4833b 0x654420819913aa 0x67441e871d12fa) (w 0x156c2ca87f68333 0x21040cb88550c7a 0x67441e8199032a 0x65651c87230ef6)) (q (w 0x1d920cbc44f162d 0x26dc5514195832a 0x6762088c628333 0x13aa0ddc3011629) (w 0x191c1cb44eb8326 0x14762cf851c872f 0x2d7205dc0d50175 0x15cc4d540d58aba)))))) (q (q (q (q (q (w 0x1d9633388e08d4f 0x2f320b4c18302d1 0x191447347df817a 0x20f61b189ec8fef) (w 0xe621f9c3f507e5 0x18c447c43998c7e 0x211631f89849083 0x2e1a425c63f1095)) (q (w 0xa2c52a48518c66 0x1f4006807e90ab 0x1fe2b18b3880fb 0x2eba06ac64701a9) (w 0x18c43fb485988a6 0xe6631683988fef 0x238a1c0c3010701 0x18ec294485d8c8e))) (q (q (w 0x56a430c519035e 0x2f6c31545cd8b9a 0x21ae2ca821e90c7 0x984437ca1b0a7d) (w 0x14b41da487384c6 0xeec29e452d807e 0x18aa45ac51910ef 0x1140f248e18cce)) (q (w 0x238e0768bd2808b 0x15dc48348e788d2 0x18aa47cc9d7126e 0x17b435249858d32) (w 0x26ae50988d49323 0x27b62ac85a9155d 0x192c1528bd10715 0x23a442c49fd86c6)))) (q (q (q (w 0x18424148e981ca 0x268432a4a1380ba 0x13ec083849a9343 0x1b7250dc01b001e) (w 0x14a429383fb0b6a 0x139434743fb832a 0x6440b945298cc6 0x139427486dc82e7)) (q (w 0x1d041c54a39832a 0xa9c4bb4a3d8f86 0x1124221801292ef 0x295e312846c94ab) (w 0x2b1a093c195024d 0x6544344aaf832a 0x1c9e0ca872690d3 0xd4a005c1950015))) (q (q (w 0x65435d4353832a 0x1afe0ca86be8d77 0x1c52389c1950e25 0x6543874715832a) (w 0x1ae60ca86b88e1f 0x89a365c1950d95 0x65436e4227832a 0x2b1e0ca8b968dbb)) (q (w 0x2ff2564c1951665 0x6543b14b0f832a 0x1d8e1b487ce832b 0x27523e7c60f14c9) (w 0x17744a14a658b2a 0xef42a04b158bb2 0x24e0498166877b 0x28ba0b3c58f13a9))))) (q (q (q (q (w 0x2e843e84b3381ba 0x6e435f86fa9673 0x1c3c37f81e48df7 0x2d06274869483cb) (w 0x11fa5a8c6190a7d 0x87a5adc4570212 0x220a018c2250062 0x2d764428225892a)) (q (w 0x2d8624c84951235 0x2e1e06e80d7100d 0x130636d87690981 0x1b6e24d83cf0905) (w 0xb0c16280270df5 0x1a3c20b85f8804f 0x1e643d389930bb2 0xbfc52246fb8f5e))) (q (q (w 0x7cc1e585548ed3 0x178613185e0972f 0xbec17b81eb1445 0x272c3524a238606) (w 0x2e8e4d689669743 0x37a5d7c36105ca 0x243a06fc63d066a 0x26ee4dd88fd0926)) (q (w 0x11b23a9c2ff0ea5 0x28243e54bc181da 0x15a40ee8691040e 0x2f3632e864b0ba6) (w 0xa9432880fd05c9 0x2f4e0fe855897a3 0x8325f3c0d11361 0x1842a84bf3835e)))) (q (q (q (w 0x16ac2d48bfd8aa6 0x1abe1e586ae9827 0xb82618c1dd1439 0x260a61ac1dd01ee) (w 0x174c0a849838cba 0x25bc2738aae9883 0x113c1ca4c498d22 0x2ea42a14c4b862e)) (q (w 0x31662dc86dc9753 0xbda631c1dd0415 0xbd2611c2f51846 0x8340ea81af148e) (w 0x1b242974a478416 0x169c11686c98a62 0x60c4254c658b56 0x16ac2d48b2698cf))) (q (q (w 0x31a622783dc964f 0x31c6269844f1875 0x31de1b48183071d 0x1a9263cc9db08fd) (w 0xbd263dc9590a12 0x31ec4194c7d8562 0x16b41ab836106c6 0x13545bb4c7b8b52)) (q (w 0x31fe08782fa96ef 0x31024d3c9a70715 0xaa43934c418aba 0xe9c4304c81854e) (w 0x321631786549907 0x6de0db86f90e1d 0x321e32f84b50ced 0x2312644c48f1209))))))) (q (q (q (q (q (q (w 0xda41b1883318fe 0x276c2424c7f86ae 0x1d410649db821e 0x20ce0c188329917) (w 0x8040ff80611859 0x1e4638a879083ff 0x1b72646c061079d 0x169c2984c8f8bae)) (q (w 0x304c0fe45a78b56 0x16ac11985a90aa6 0x324632e86789827 0xb1417280b9004d) (w 0x23540f182a51862 0x18dc19b8a210286 0x1f4436787330cba 0xd8c4c187c912fe))) (q (q (w 0x23140ea8a208173 0x16ac2d48b270aa6 0x25041478c40964f 0x304c447864b06c6) (w 0x25541808305118a 0x1aac4ac86590d62 0x2502618c6b5129a 0x2c9c649c64b0172)) (q (w 0x1f0c1818733118a 0xcdc46888d5111e 0x19644728c311156 0x255435589590cba) (w 0x234635a894d0d62 0xd8c4a0828f1799 0xc144628c13111e 0x196435889550602)))) (q (q (q (w 0x1ad44a686ab12b2 0x234449a85a7034e 0x23142a98c92964f 0x22ac6328303041e) (w 0x234449a85a7164e 0x1aac4ac86b5129a 0x16a435889550cb2 0x2f922d3c8e50b56)) (q (w 0x1ef43df89d90ef2 0x2b122d4c5190f6e 0x1f3446a85fb0706 0x27643c2897f0f26) (w 0x19742e985b10f02 0x14941e885f88707 0x1f243e687770f32 0x249c0ea8c7f1306))) (q (q (w 0xe0c06a88b515ea 0x1ac44aa86330b62 0x1aac4ac86470ba6 0x24d4482894d0a32) (w 0x163c2ca85971282 0x223e2d3855b111e 0xc9419b8bb31155 0x22ae4478203045a)) (q (w 0x1b7245ac6b51299 0x291a2d9c5b50b66 0x1d04384838b06ae 0x156c45588d50f86) (w 0x223c45a828f0b4e 0x47417248ab926a 0xa8c3a08733071e 0x192c630862b0fa2))))) (q (q (q (q (w 0x245c4628c7b089e 0x123c24a88ab124e 0x16ac2d6890500ea 0x197445a888f051e) (w 0x1aac4ac86b112aa 0x11ac1aa8c3e823b 0xaec5aa80ed09aa 0xc5c31580c70e96)) (q (w 0x22ac48b844f1512 0x8b44828075092a 0x223c2d582370b5a 0x138c35589590cba) (w 0x255408e8c89124e 0x20cc4f0411d8d62 0x312c4aa8c7f09f6 0x249c48b86b103fe))) (q (q (w 0x2504482848f092a 0xfac119811d0b0e 0x80c45a828f0b4e 0x195c3558959111e) (w 0x18ec161411d8b4e 0x27dc10641ff835e 0x2e632380b8845b 0xe2a119ca3d11a9)) (q (w 0x8de32389831352 0x5e415dc05b079d 0xd5c5e843eb8906 0xb8e15582e28b4f) (w 0x1e222d5c4d5152d 0xa2410645ad8d72 0x12644a8474b8356 0x199208ec905023a)))) (q (q (q (w 0x76c35d478986ba 0xa3c1c548338e1e 0x197c24f8676911f 0x2b242ed870e9157) (w 0x231617f896c916b 0x29ba468c23f0db9 0x197455148e580be 0x18fc4d0896e920b)) (q (w 0xa2c1c549178c5a 0x1b2c37e49278676 0x19dc1fa85f8926b 0x1e643d4897f0b6e) (w 0x24d40f349418f5e 0xd9c1ae871283cf 0x25365698ac4926b 0x150a4a8c0e914f1))) (q (q (w 0x256617d895583aa 0x2a8c4fbc6110a7d 0x81450e4a478ba6 0x105c2fe4a798716) (w 0x9dc1004417883e 0xe6c1bd817900b2 0xe6c3fa4b27831e 0x2c9a5e6c7ff102e)) (q (w 0x13640ad4b278a02 0x2f962de867897a3 0xb02609c6610cf1 0x2f92618c3330366) (w 0x81457a4be58676 0x31961958c12840b 0x2bca59fc28f167d 0x7ec2aa4af3823a)))))) (q (q (q (q (q (w 0x105420e85f898f7 0x6a419982c0883b 0x32262ed869498ff 0x324e25c84b50ead) (w 0x32561ad83650e1d 0x14fa64bc0590401 0x186415482a70e4e 0x68c0d082f49933)) (q (w 0x6a419f82c09937 0x32761548352867f 0x8e207fc0ff0cd1 0x4743ec4239823a) (w 0x1f6608e8a0c8cd3 0xd2a361c11d0d85 0x474529434b823a 0x281608e8a04941b))) (q (q (w 0xc7a529c11d14cd 0x4744e5431f823a 0x281e08e8a069397 0x2c12533c11d1615) (w 0x4744764b05823a 0x4e08e801291db 0x7200cc11d0031 0x47446e401d823a)) (q (w 0x2c2e08e8bb891bb 0x2fb25dbc11d176d 0x4746034bb9823a 0x295608e8a5497db) (w 0x2e82511c11d1445 0x4c3d6411d823a 0x301e1af87129743 0x327e009801d0f45)))) (q (q (q (w 0x1e92650c01d0ee5 0x328e009801d0032 0x2e8600e80191741 0x164c0df85c50a61) (w 0x4c00e875a994b 0x32a61be8238994f 0xb0a655c0dd1131 0x646504cad8c2a)) (q (w 0x8f41c54ca18026 0x1c4a013c2c3004e 0x1fea657c3270666 0x32b433d4cb1867a) (w 0x1f4e0c587d2995b 0x32ce0d1819f05b1 0x264265ac0dd1159 0x16c4295499186fa))) (q (q (w 0x272c50689b88a57 0x4c411c49b986f2 0xd2c0ad8157010e 0x32e60e18768996f) (w 0xdc61bb83710471 0x327a653c019194d 0x2b6c11c4c9f8032 0x2f43d6434b8696)) (q (w 0x32ee191823895b7 0x2b1265ec5db0d21 0x17841c54cbf8c22 0x1af411c45e18d22) (w 0xd5c4ac46bd86e2 0x33062ed85fa92b3 0xb1c16282430371 0x7c429f893e9987))))) (q (q (q (q (w 0x33162d185a103aa 0x331e085810511e1 0x154a426c84d0aa9 0x41400f4cc9938a) (w 0xb5c5038a8e803f 0x333624489089997 0x333e32c859511fd 0x23522e4c1bf0b91)) (q (w 0x17a42a94997932e 0x3346265889c8bd3 0x334e22184491139 0x11de11c8a3108ed) (w 0x2d7a66ac4ff1139 0x174c5694b5f80ee 0x335e137817895a7 0x242266cc4070765))) (q (q (w 0x2a1a243c489090e 0x1d043ce4a4f949e 0x33762e8855299b7 0xb9266fc18b0fc5) (w 0x8f42fd4ce18e56 0x14c401e89c299c7 0x18543484ce58a66 0x1ccc4c98ce785ca)) (q (w 0xacc0de823899d3 0x33ae50682d705ba 0x14fa5afc29b16bd 0x3162676c5d703c2) (w 0x136400e4c598b6e 0x10642fd4cef8996 0xecc50244198bfe 0x334626c8cd099e3)))) (q (q (q (w 0x3302679c12302c9 0xeec06a4cc1850e 0x33de2f58a6e99eb 0x9a67cc12f11e1) (w 0x288a013c7410d9e 0x69c6174a2386e2 0x33f6561839e99f7 0x1f4267fc2510b9d)) (q (w 0x1e7c0804027804e 0x340631e84bd01be 0x340e25c84b50db9 0xbf22d6c5ad0b7d) (w 0xa5c11c45bf86ee 0xa1434b42978536 0x301e1ac8c06850b 0x792682c369181d))) (q (q (w 0x341e1ae83670516 0x17bc21884330635 0x342e1048bd89a13 0x25ca686c33f10d1) (w 0x193443b4973825e 0x343e2ed86dc90ef 0x220a02ec05d0aa9 0x15fc4084d119642)) (q (w 0x264c5234d138ff6 0x9cc4244d1593b2 0x332666485549a2f 0x7400980190f69) (w 0x346e4d487ce9a33 0x34761b189e3071a 0x1a4c347835d155d 0xdd61ba8ca88d1f)))))))) (q (q (q (q (q (q (q (w 0x187c3358b990471 0x2abe5688c2e8cd7 0x2dc05782710541 0x2b4635f8cae84e3) (w 0x16fa654c1930169 0xa1c6574d1f83ee 0x34862f68848995f 0xd841b281e91929)) (q (w 0x17562ea8c8e83d3 0x28ba647c1a90585 0x12ac09f4d1b9a36 0x33425684588957) (w 0xadc3628323019b 0xd8c4d382c4856f 0xe45a64323854a 0x1d4e1588752934f))) (q (q (w 0x14a2430c56310c1 0x18b451245298c92 0x3fe32880fe944b 0x16aa328c57f167d) (w 0x192c5b345ab831e 0x2676316899c967f 0x25da57dc56515f5 0x15b463149778c7a)) (q (w 0x2d9e3238c40969b 0x260a1c1c55d0705 0x15ec64149838c8e 0x28ee31b8a3a9883) (w 0x11da295c6330a55 0x18dc0804477941a 0x2a1e3198a868203 0x33aa631c64f19d9)))) (q (q (q (w 0x32cc3614c839966 0x26e617f89b88d87 0x3162675c5eb1a11 0x167c2d94c598b3e) (w 0x33b63238d148b67 0x299a2eac5a10ba9 0x7844394a679966 0x2cce31e8b3290e7)) (q (w 0x332a523c647148d 0x15745574ccb9966 0x16a62b485a8955f 0xfea347c6470d1d) (w 0xd444d943fb96fe 0xb5c314846896ff 0x34261a880eb09c2 0x21ca5afc18d16bd))) (q (q (w 0x186452448738c9e 0x174c607885d0fa2 0x16042b7894290bb 0x345631182fc9493) (w 0x17ea66ac4f519a9 0x2ba435e4247848e 0x1e442f14ae986e2 0x1e460d682c68bc7)) (q (w 0x1b7268dcd1b0719 0x176c34b4d238cc6 0x335e66b831a9a4b 0x3442693c733167d) (w 0x1e3a60ccb211832 0x157c4804d118216 0x15ac4984d298aee 0x20922b5cd2911fe))))) (q (q (q (q (w 0x4c1d14d29803a 0x2cfa695c019003a 0x15944804d2d81e6 0x34943894d2f920e) (w 0xc9c1998d25926a 0xb040da81949a63 0x34c2699c63b1862 0x185465e4d31995e)) (q (w 0x123c35889089a6b 0x34e622185149a6f 0x270607184531381 0x29a469dc03b08dd) (w 0x68417c4d3d8762 0x32bc1c74d3f8346 0xd9c65e4caf871a 0x5ac52a80ae9a83))) (q (q (w 0x124469b416b8266 0x13fc04f81789a87 0x89e113836e9a8b 0x29a21b7c26f0471) (w 0x201a6a3c51b038a 0x23626a4c4d309b6 0x5aa46cc3a3073e 0x1c4a0b5c083031e)) (q (w 0xed2194c3290672 0xda468d4d4b8802 0x353615382c49a37 0xe426a7c44308b9) (w 0x354619982c1047a 0x1a4e39987d10d25 0x119a6a9c4911621 0x12444094d5588a6)))) (q (q (q (w 0x6400e839c9aaf 0x35661d883ab07de 0x23fa6adc1d5153d 0x357652889070aea) (w 0x2ba6afc2a517e9 0xed46b0c0390066 0x32de0c68cb69ac7 0x35961b581d71439)) (q (w 0x1f6e14782930fb5 0x359e3ed8aff1121 0xb026b4c097015d 0x2e523e0c8030f82) (w 0x27d416048038e2a 0x940dc49f5841a 0x2e5631482f4804b 0x35ae3f780711211))) (q (q (w 0x641d080ef08d9 0x35641f7801d0026 0x314c1604d6d8b8e 0x29427f817a98a7) (w 0x7e41e48558814b 0x1d44697417b8bde 0x34be05e80ee8ea3 0x24026b7c48f1105)) (q (w 0x2b041064d71891e 0xfbc1d04d7395fe 0x241c2b489009aeb 0x159c4454a499492) (w 0x35de52488911106 0x35e610e877719f5 0xe3a6bdc0a30869 0x8e2141c3670506)))))) (q (q (q (q (q (w 0x9341504d7d8532 0xe341458c069aff 0x2fbc0ad4d818722 0x17346264bef96e2) (w 0x19444a545cd89c2 0x2bf657e85fa8ca3 0x11d630b84750a79 0x149230bc1051a21)) (q (w 0x10042974c4d8052 0x1afc19444038806 0x344607e8b3e8653 0xbf2282c4510a09) (w 0xcd440c4d838216 0x264c65f88769033 0x2f6265fc5d313b2 0x7ec6c14d858c4e))) (q (q (w 0x7c417f8c7c9b07 0x7341d8853498fb 0x3626247889e9b0f 0xa5614a86b90e31) (w 0x21f238cc35d0db9 0x2eea6c5c89706c6 0x12644814d8d866e 0x2bde2278af69b1f)) (q (w 0x255c6c786ab129d 0x1eae3d586549b23 0x364e48a84951205 0x2bb26cacd8f129d) (w 0x113c23e4d9781da 0x366e19b88a89b33 0x31e41ab84e30d29 0x125448a4d9d85f6)))) (q (q (q (w 0x368624c894e9b3f 0x36826cfcd991b3d 0x2e4a6d0c9030d62 0x179c58c4b93874e) (w 0xc9452f88a89633 0x83433c8a6b034e 0x1e743ca870912fe 0x223403a828f0bf6)) (q (w 0x1e762d085a50b3e 0xc945c98ab116d1 0x1d4c5968933122a 0x1bbc4ea87590b2a) (w 0x276a6d1c3030562 0x14f46628831076e 0x1edc3a089d90ec6 0x22a453583370f86))) (q (q (w 0x167c3ce83031b46 0x254c2d185a10b4a 0x22a22d1c56716b6 0x19e4535832514b2) (w 0xda434887c912fe 0x43c08888310eb2 0x168c49f83c50906 0x2d6c2d085a50b3e)) (q (w 0x254c6c7894f1206 0x168c35a894a8b47 0x367a2d1cd8f129e 0x168c323893f078a) (w 0x2bb43ac45a39206 0xc5c158830111c6 0x245445489331b32 0x168c31a86370c66))))) (q (q (q (q (w 0x254c6c7894f16b6 0x24946c888671b42 0x131c5db45a39186 0x1d6461d83ad0762) (w 0x2a246cc831717da 0x366a3cec867089e 0x364a433c32514b2 0x230c4928b5b0f3a)) (q (w 0xda46c645a38b46 0x1bbc3ac479d8306 0x22a440782b11366 0x29ac192833d10ce) (w 0x1d044bf83030ec6 0xa3c3e887c9111a 0x60c1b486970d2a 0x16942cf86b51296))) (q (q (w 0x36546d089530b42 0x168c27184fb1062 0x168e46189251b22 0x1d661558c590cf1) (w 0x2572418c1d71065 0x17dc53548338d6a 0x1b3c4c987c30d22 0xa9416283230e3a)) (q (w 0x219e325865d0c6e 0x10a627f84290a29 0x11a422680bf1691 0x114428a817502f2) (w 0xeac2148d5909ea 0x145c29840bf8762 0x1e14103853f034e 0xffc04045178e0e)))) (q (q (q (w 0xffe15882f88103 0x22362d885750bf5 0x36c4188ac905cd 0x7f24edc2a501a6) (w 0x2d262a9855100c2 0x24225b1c64b16c5 0x2d8447d4cc596c2 0x363e17885529b1b)) (q (w 0x18aa6c8c3351089 0x1f526c9c1a3034a 0xbf26cac18b0306 0x3bc58b4d9b80c2) (w 0x2e026cfc44f18e2 0x125c6624da18eee 0x18ac2a38bda9b47 0x116c6d1454788fa))) (q (q (w 0x36961d38b809b47 0x369e5cd848b08b9 0x36a623e86250ab1 0x36ae2118019079d) (w 0x741f7839d18d1 0x112452a845d0032 0x36b6006811287df 0x19f633e86050cfd)) (q (w 0xe72282c4cd0a09 0x1d3233fc1110212 0xd8c4f8838d135a 0xcec1958a389b5f) (w 0x146c2c385509b63 0x1e0c10285269b67 0x2a443e487cb0eee 0x18cc28c89050ba6))))))) (q (q (q (q (q (q (w 0x35641ed42058b62 0x323a6dbcd191b6b 0x18a462b4c8f8682 0x11e02385409b73) (w 0x11f22a0c62908f9 0x8ca6ddc39f0742 0x1ed26dec3630cba 0x122c45d4dbf8b06)) (q (w 0x2e965d287369b83 0x14ca6e1c38d0c0a 0x197c62c4dc58b0e 0xcdc1c54dc78cc2) (w 0x372e14782369b93 0x2a326e6c0bd0229 0x6942aa4a8d8316 0x11240034dcf8342))) (q (q (w 0x18fc4d086909ba3 0x21324d0c62d0cba 0x21360d281a1002e 0x13ba6e9c3fd0981) (w 0x112428a47558eaa 0x375e1478dbc9bab 0x376623784b30cf9 0x376e0d2819f0a61)) (q (w 0x148e1d285231bb1 0xf3a6ecc5dd0ea9 0x158c1024ddd8846 0x6940cf871e9bbf) (w 0x68c5e582d88e3f 0x206a6f0c19f002e 0xd8c1b487a3171e 0x5c00881a30036)))) (q (q (q (w 0x19ca6f1c3570342 0x8d46258d9307d2 0x2fe429e4c4b889e 0x13542374bf98a7e) (w 0x312c27886729bcb 0x8d62278d93046a 0x154c625c6ab1389 0x215a6c9c5871552)) (q (w 0x312c2aa4de7892a 0x6940d085f30aa6 0x2f2c6f34c4b845e 0x68c192833d05b6) (w 0x19741198017033e 0x210c35588791bc6 0x21d20d1c28f1872 0x1d6c3da81a30d62))) (q (q (w 0x364c3b38c4b0b1e 0x17cc0d081a5045e 0x68e00b80110036 0x68c42d848f0f69) (w 0x68e00b80110036 0x17ea0d2c48f10b5 0x15742e9865d132e 0x379c3da422f8b62)) (q (w 0x8ce00b80110036 0x8cc35582350349 0x4400d81a30f6a 0x1ed20d1c6b1002e) (w 0x6c00881a58932 0x440d188f1002e 0x215a0d1c0170036 0x6944784233892e))))) (q (q (q (q (w 0xa4c0c58390834b 0x215e248885a846b 0x36ea42dc10f15d1 0x13e46dd49978346) (w 0x13ec0c188249897 0x68c6254997932e 0x1ed46ae8d5a9897 0x17445048db30ab2)) (q (w 0x278434b873b0f4a 0xe8c2f9828f071e 0x23621d1c1a3073e 0xf44292458f8b1e) (w 0x35428c8c251ab7 0x1ed43b385b10c66 0x196432e855b0b2a 0x1f243e587770f06))) (q (q (w 0xc0c2c787a51a0a 0x1ac43b983a30eb6 0x20941b4847d09c6 0x265c0d183a1073e) (w 0xe7c5be8c4b0f1e 0x11f21d1c1a30742 0xe8c240811309f6 0x6940d183a1073e)) (q (w 0x154413c85f08227 0x1c5c5fc42798aaa 0x163e04381528747 0x1daa3b3c4d508cd) (w 0x123c5cd476b8346 0xfb41f183e70226 0x21da3b5c76b0346 0x13dc5a747738ba6)))) (q (q (q (w 0x21de2788b4e8f4b 0x724cbc1831399 0x146c1e2862b095e 0x1d3c2298a8a96fb) (w 0x19f44d18b3c9737 0x11aa625c33d030e 0xb74296cc570a5a 0x32b64bf8cac9bc7)) (q (w 0x271c4bf8a7303fd 0x29ce4e38cac83ff 0x32b6221844916b1 0x2eb46f3c44f1539) (w 0x12fc36e4de9921a 0x1ac44b24deb896e 0x23343778a9c9bdb 0xcc41a28dea8ddf))) (q (q (w 0x18ac32d8679150e 0xee4247892f089e 0x1efc377864f18c6 0x149c3ba877b13b2) (w 0x24346f686330b62 0x255c32c859712be 0x252428c81a711ee 0x205c3c78c6b04ca)) (q (w 0x37a407580e5059a 0x704182826517b6 0x288a166c1c3127a 0x247a198c8790c2e) (w 0xb364b188b3059a 0x160459e828f0459 0xc940d386b512be 0x225c4b1890d00ea)))))) (q (q (q (q (q (w 0x30446f28816845b 0x258c1168659030e 0x8b616982cf04a6 0x2432129c3c51631) (w 0x32b463642d3891e 0x55c59181331ab2 0x1354075846f02b6 0x62c40b883b0fe6)) (q (w 0xd160be81870306 0x1c1c19e873d1679 0x1d4075820d102e 0x24bc227890d1bc6) (w 0x1ad44af828f05a6 0x156c44b86b112ca 0x24346f3852c8b2f 0xd140d3859705a2))) (q (q (w 0x23465685148b2f 0x2fc099816d04aa 0x55c0ad846f17de 0x20ec40b818f09aa) (w 0x2cf41ab89d3067a 0x834383873d071e 0x1ad44af828f0b02 0xc0416886b112ca)) (q (w 0x165c48680750cb2 0xb3444b822d068a 0x258c0d388791166 0x47c59e408d923e) (w 0x1c1c4e3873d0582 0x160419b820d0e06 0x1ac44af8965051e 0x225c0d380750d6a)))) (q (q (q (w 0x34ea0b6c963121a 0x170c297422d807e 0x28b21a2c591059b 0x37222c8c637066e) (w 0xa942c84597851e 0x25ca30bc8cd13a6 0x1bbe5af878f01c6 0x243426a8a971539)) (q (w 0x5dc2d3892e92e7 0x38c3c7809710ee 0x32b4228813308d2 0x1c744be89730a1a) (w 0xcdc19888cd141e 0x8b44b286ef0c6e 0x205c3f984d50d62 0x69c0be81870316))) (q (q (w 0x123c43b892e8663 0x11a405f80bd0f1e 0x1444656845108ce 0x2fe0c886b510f2) (w 0x269c3c7840f1aa9 0x2dc4b98097011e 0x74c48680bf016a 0x4dc25840bf8322)) (q (w 0x32b432d878f08a2 0x235404b85110a1a 0x95449e80ad016e 0x1fcc0c880bf037e) (w 0xd5c39c87c3046a 0x283c51689c70d9e 0x86410b88cd054a 0xcc415e81a70606))))) (q (q (q (q (w 0xcdc31b86b512be 0x235205fc6b112ca 0x1efc16181378c2a 0x30bc3be877b0d9e) (w 0x24f20e9c6370b62 0x9944a481d30336 0x1f0c08042c3866e 0x24f425986cf0b62)) (q (w 0x23340e2822d141e 0xcdc1618303017e 0x1ac44af89650c6e 0x2340b681a70d6a) (w 0x11aa05fc91f12c6 0xee227803f0076 0x257a198c6b112c5 0x185c18186b50586))) (q (q (w 0x69c19889650306 0x2fc41d816d12c6 0x10ac6ac408d811a 0x113c24d84810946) (w 0x1544218847c817f 0x10b4218848282db 0x17602e8bd88587 0x234198c4991219)) (q (w 0x137c2668012811b 0x10ae1e28ab6881f 0x8b426884c70025 0x2f406281528b4f) (w 0x35c1a182c08c2f 0x129e253813e8ddf 0x322a3bdc45317bd 0x18544fd45838b06)))) (q (q (q (w 0xcf40c4839092e7 0xf5e27883d68313 0x35624d3c51b1b89 0x133423445038a06) (w 0x114c072846893f7 0x8fc11e82c0945b 0x146c6018db2956f 0x61c06b8a2e9633)) (q (w 0x18dc1b18bdf854a 0x13ec36d4bef867a 0x6160c28c5c9807 0x11a461d8d2f07ad) (w 0x227a62ec455098e 0x119a635c8a1092a 0x3562636c44f0a16 0x30462a8c330952))) (q (q (w 0x5b269dc44f017a 0x128c05f8ba108f6 0x31b41d58d3b08d2 0x210c2278b970f5a) (w 0x228a23dcd470a36 0x21ec453847b091e 0x15cc2c08567114a 0x31ba23dc89f0ab6)) (q (w 0xd8c11b44a38756 0x31b62638ba08f5b 0x285a637c9951305 0x191c0ee856916a2) (w 0x159c44f4a178ba6 0xf9426c808a9a77 0x191c614807e8117 0x1a9c66d81849853)))))))))) (q (q (q (q (q (q (w 0x27c61b489f0830b 0x2b346064d55867a 0x340a606c65d18c2 0x36f42ec832b0676) (w 0x192c1b1828f02a2 0x17646814dc58aea 0x37961c180d49b93 0xbf26f3cd891145)) (q (w 0x14f40ea83b7139e 0xe8c38749cf8a7e 0x192c5ab8c288747 0x1fc3c3873303ba) (w 0xd8c0ee885c80ff 0x36ea5abc5690c8e 0x30a624d810d020e 0x2eb2077c00d01dd))) (q (q (w 0x1e0c4374de99a5e 0x1ac4458486f8e66 0x37be25e8c4a9bd7 0x1ff45668a331319) (w 0x72c32b85309467 0xf1c1b88dbb1596 0x120c5298ba10c4a 0x1c1eb81cb88fe)) (q (w 0x1ff463b881f021e 0x10dc5ad8741131a 0x226445285af0fa2 0x81454889050f8a) (w 0x26fc6f5884316ae 0x229c2b486470be6 0x72a102c87b051e 0x2d6c0878007093a)))) (q (q (q (w 0x16dc21b88a50eaa 0x223420b88990b5e 0x1e6450b85fb0bfa 0x210c3e587cd0f06) (w 0x11c46f588a91136 0x229c2b485f3137e 0x207c102887b051e 0x10bc64682fc800f)) (q (w 0x11fc24181790c52 0xd5c1b18899021e 0x1ccc00341cb831e 0x37ac0e589830fa2) (w 0x2c32003c81f114e 0x181c2db8755096e 0x43c4e785fb082e 0xd5c4ec897f0f32))) (q (q (w 0x1cdc39c873d1132 0x2b344c687ad046e 0x226c40f80070ffa 0x26fc2388deb1152) (w 0x229c2b486470be6 0x1e102887b051e 0x1c0c1836913c1 0x21ec4538deb051e)) (q (w 0x72e0878a88800f 0x27643bc8d5b133d 0x81628c87b70f7a 0x30b21e3c9931545) (w 0xaac418449d8796 0x1f4443787ca8c0f 0x84a3e2c64b0d22 0x84e2a8855300c2))))) (q (q (q (q (w 0x227a3fec9c51691 0x36d45d0486f8932 0x11fc254862a9137 0x18aa254c0bd0182) (w 0x11ac25280bf018e 0x146c22784a908d2 0x11a461d8ada817f 0x226c26383d710ee)) (q (w 0x2fa063c44f0856 0x1eac51244a9801e 0x28960878484939f 0x2b2e03680670d75) (w 0x22864508493113d 0x2532566c3631779 0x25362e989d91326 0x18b431f87ab1619))) (q (q (w 0x2d5e300868895b7 0x216a129c58504a5 0x16245cb485b831a 0x42417c4bbd8a36) (w 0x36843ca4d5b8572 0x1a9c02180929b43 0x1e6408981230dae 0x176c0ac8d250de2)) (q (w 0x1cdc39e80e30bb2 0x1a5c192833b0656 0xa3c5dd8c771466 0x227c32e88a910f6) (w 0x31c45285b10c66 0x24e0c183691bd6 0x1f440ac86f519e5 0x318460680f7064a)))) (q (q (q (w 0x99418188991776 0xda40c1840b0126 0x2c2c40f8c3b08ce 0x13ec285850f1742) (w 0x10ac32e84e309e2 0x22942d88633089e 0x24e6f588ad018e 0x26f41da80bd07c5)) (q (w 0x31b2091c44f1876 0x2a245f68123080e 0x10ac049847d062e 0x24e2278843018e) (w 0x191c1c1855d133d 0x186469d853c818f 0x1f2c399878305ca 0x22641b18acd0fa2))) (q (q (w 0x31c452859513aa 0x2a2400383b701e6 0x22b432e844f08fa 0x229c32389bf1bd6) (w 0x1ddc5b240078126 0x1f2423d88a5074a 0x142c482889b08ce 0x1c27184f109ee)) (q (w 0x113c4568093114e 0xe7a003c6b51bd6 0x366418b8a89017a 0x1c43788ae8127) (w 0x3be00a80ee800f 0x48e6078af9148d 0x324223dc0970165 0xec45c146d78c5a)))))) (w 0x103f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,968391029953650740),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,55314223014629288371585052),(18,10773348923201055662093),(19,521331861957220994496963768412722857918470),(21,128450877253388956818538501),(22,7674638256168252850309),(24,8560118009301034123397),(26,66800826099900788803485832),(29,118211795525765),(34,10846928735012546469897),(35,886400735277397600360252645383),(37,108203214755541699262603271),(42,1044962122310688903),(46,70126220951332925597876375),(57,13577312605488242360361),(62,11275468937),(63,38387453520386983515840553),(64,9887945740058032709636),(69,61963351925008394980835461),(70,139649050722388),(73,8191322759755786788996),(82,7637807826662893764758),(83,113260906021007),(92,38388006967746290856157237),(93,124824616379946375282081811),(95,571997517233660919837176782980),(99,38388006967750141630259270),(101,100067639189659),(102,117661972979867),(103,968373436358566035),(106,13208440776058035019846),(108,1261054626854256648),(111,1387155418031472669),(119,98966516703367),(127,1396163717401862163),(128,1711436585126035509),(137,968354193227153521),(142,77078245444448234050519202),(145,63477898356985088577031112086896042078),(147,2150128559605231334346751075393563),(148,3137893),(149,122060489285767),(150,1270082716897075218),(155,14020088508101865996339),(156,2353039321721917269672125079879748),(161,14020088513050675388461),(167,62870636581021727692275848),(168,2576175540341064627155385100779568),(177,1135039063399170237),(179,136904701305001),(180,1288081174165708814),(181,48060594305461619596001413),(182,70126220951342273326080198),(185,8191070525740255682702),(189,1040455772629491847),(194,309519165702320281748706156561),(196,1441220603456757777),(202,419247152002633912475140212974032112369668),(203,139102651064468),(204,13245334269153927553118),(205,136904567095465),(206,138554573168781),(209,1335409),(210,136349240836228),(216,10920940921525859852293),(219,262460819671553603842240454660),(220,10773348923201055662084),(221,1121500773102297223),(229,999917329071923359),(231,810742502202318980),(232,1026915284316102788),(233,37783101291044111051563044),(242,262460819745340580137078677510),(243,262474118076930293647676858374),(244,32040297639329678275895302),(254,819750800968704134),(255,1032479775975969645672121409577),(256,1035923583082487942),(258,63306876910825187903366614014541570121),(260,131406002446470),(264,136904768413877),(265,71939646596776408280121521),(274,11274985512),(275,311992928758686608703401328670),(278,120960574595205),(279,38388006967746293205008432),(281,14228414585),(282,175929444237329),(283,38388006967746290587762736),(284,102266259734690),(291,111225344864159680141066285),(295,940942028867029693286547226677),(297,1085494519158989007),(306,136904701313193),(308,11437512780695877312527),(309,128452426897000134244352014),(312,594274089346039146732810502280),(316,76775645027646455489872070),(319,72239811764105944402854024),(321,1441221702901375008),(322,38387453479833145385943057),(328,13171538280711226884156),(330,277330607474187983474303238160),(331,837766848812695697),(343,14646976032994075500562),(347,619038331847659695132846284983),(349,126457663250575),(352,1387141674136010772),(353,131406069620886),(356,14130714927699797540944),(358,8892375604550803497156),(361,17046683735),(368,1396149973036613654),(369,11437512784544772055078),(372,117112081981461),(389,136351858475049),(393,118211594150038),(395,122060220833927),(397,628940642055360348704992313486),(399,105015844151461),(400,628946084066479763374172848263),(401,38387674687635794682052628),(404,262463237855234218179547938820),(408,17046683769),(415,11363433064927097757716),(418,9187564042126802657476),(421,5131994375935777747448446611333268),(425,1842008532686258180),(439,860289795288826018),(440,860288145685758111),(442,1148522919883980959),(447,7748447747163028619411),(448,628948804001927862463782781063),(449,13245334270803194994789),(457,175926021685277),(458,8486502191235264528518),(459,13208440776058102145091),(460,4686036011203080773682),(461,9408663734191356371094),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,32702415028987521927355516848328005818250493804588),(473,116561924366468),(474,125358017388676),(476,108203214796074095909396553),(478,886400735277397600362601693191),(481,12027664488512367419398),(483,15237582629114559127646),(486,1121523314164293758),(487,126457663250566),(491,14698602646),(493,117112082899140),(494,139102516822212),(495,15053020595190753755202),(497,923326993851793540),(499,932334193106534532),(501,569519521387291336055482212502),(502,986377388634980484),(503,76472601839430265340043348),(505,37783433336941040001228877),(509,3969690555134157295794631275832246199942234148),(511,828762948898177174),(513,1044961022799651021),(519,995412629462950021),(523,13577312602189103489072),(524,13577312604388730724400),(526,13577312604388730724423),(530,138552828133500),(532,8117499742019411763350),(533,127008023134415),(546,72845418376549429549342860),(556,981902380739747986),(558,981901280825409620),(570,886400735498763035596999549011),(571,77075699505508196780597405),(573,62870636594538024132509831),(579,16643711061),(589,8523395679379461947524),(590,1040449725718257799),(592,175930249560093),(593,125908377247892),(595,995397782834733202),(596,69823915677937124003561619),(597,1004404982089474194),(608,262471399174598936929398964252),(612,139102919516314),(615,1139531116677685405),(629,923324245609709713),(633,1144046262788145329),(641,69219231389185426411004063),(642,1148538315798208669),(651,578519240697557083158538168222716399001638),(654,15053034108739421585474),(657,940898810617582739228304310309),(660,1720444884026613847),(661,107599010140684363212816420),(662,1049455825259896980),(672,122060220711091),(675,75566460935595447331471538),(676,131407277514886),(678,8560320698774472663204),(693,126459139006569),(705,10921017467326362361892),(709,15680241409546407714854),(711,56825896815999337094086801),(712,4611965270744698748960),(715,11806479219254102499369),(721,7181353014),(723,117111814135941),(724,7727890247903576009709022910128169),(725,968391031832961181),(726,277331515939669825596911108140),(729,279807395833728110513388732462),(735,6752310067929776644246),(740,9335097462319832473769),(742,5132068672287477158941551637012628),(743,1135039063399170220),(746,279808000370424893023302664236),(752,520012275326686678888326205888518318178364),(753,311994441502579288907440308268),(756,8892375605650314879142),(760,1144046262788145326),(771,2150098842696874520912291057254404),(779,6936696433976968110220),(782,127243944051482240049889330),(808,1657456612388724777),(818,14093884494345342009403),(820,4422080338314117699579800034803847),(821,626473528865958842727098843298),(824,1017933926738911410),(825,1144052860663316666),(830,1711436585126035516),(831,7932987261437885997188),(839,7748194942240954539450896461873196),(841,11474446838078146068542),(842,1720444884026638398),(843,4685968442362444513312),(845,138555311251631),(851,13577366650332836864017),(855,8523395679382683246727),(860,1751958533056086060),(861,1787965337157812228),(862,4503148070659668846165739286274198),(863,1823994134176776196),(864,3318039),(865,6789226077373397647508),(866,1126024165750956215),(867,126035128903311657187844116),(868,71335183677961894102401192),(869,1769972931565568044),(870,3514653),(871,3547445),(872,118211795460244),(873,3318029),(875,14020097521899533074492),(876,3481873),(877,67103316016394208050987140),(878,262470492037476332793191841836),(881,3449113),(883,3514649),(884,3547417),(885,59488916131983744046680402108340305926),(886,3318043),(887,1387177408263913501),(888,3383583),(889,3514655),(890,3547423),(892,3252517),(893,933445177517486532621052477519),(895,3252519),(898,118211795779732),(899,3481897),(900,3547433),(901,14942340130748496445506),(902,4686036006802551136309),(903,1783483730447679532),(904,3187015),(905,1819512527466643500),(906,1842030525603495980),(907,3252551),(908,2576128490155799620174094440710188),(909,9187437916045448609949),(911,127558718431395),(912,17046683733),(914,15790975927630359339028),(915,2150190453584585897409895756611588),(916,2548009),(918,3137847),(921,3547447),(922,31434358922440823179313160),(928,3547457),(929,14093884498194169970750),(930,3318087),(932,3318109),(933,10920940921525658525704),(934,1396180210076278806),(935,959366236768223379),(936,131956831363177),(937,959367338091946117),(938,262472003637517751443241058334),(939,14610298737421724516418),(940,4237311749177358841159161402085757467436146734),(941,756685010740740136),(944,837771247731761301),(945,175930383761439),(946,9408969982265559056532),(947,117112082825373),(948,846777347407683748),(949,80273342496881),(950,71637304344289428509073540),(952,954843394345042004),(953,886403455692537632955101274185),(955,3416421),(956,3449189),(957,117111143178387),(959,117112082505876),(961,3449191),(962,3481959),(964,1720444884563640379),(965,2271899778577775274351287710793772),(966,13540387581146570522690),(967,1143994578694602878),(968,93091567993669817861308421),(971,2393604140929220610521119093817382),(972,3481969),(973,1080944183911415920),(974,38388007008285837146628127),(975,3121461),(976,963850593599782998),(977,819735405523927094),(978,118211594543239),(981,1715937986401435752),(982,38388006967746290453504048),(985,657604719426961424),(986,80273342496840),(988,3121449),(989,38388006967746293204910118),(992,69292256807204661012440982612533911588),(994,314473646274736963220564008998),(995,38388006967746293205008422),(999,1720444882952634419),(1001,85771570913308),(1003,309521584181342487388310724637),(1004,623994323909329235074650570885),(1005,92368641335345),(1007,64987621932496274090868764),(1008,36574359997418663395590176),(1019,4464580473187998277652),(1022,5152326320672602221548028760015016),(1025,277332120402588641210264829996),(1036,1441185969176043549),(1039,8449599695888791535749),(1042,711649014467035166),(1048,2150098843603716459575852614696964),(1049,138555176222832),(1054,1860056471401062438),(1056,36574359943347429515198493),(1058,38387859407305049414828063),(1060,8781695141208258961583),(1061,38387859407305048609521695),(1062,127558852722851),(1063,138548934582325),(1064,940942028867007175288410374204),(1066,4612208498112744235040),(1067,14362632313),(1068,125358621237395),(1069,549710363957796167558068674705),(1070,2576158207669025284389225705693222),(1071,125352446599209),(1072,13134545706772720951337),(1073,1126026365982359730),(1074,950360688592978068),(1075,314474553079592963810383011860),(1076,419247152002633912475140212974033521770502),(1077,75264081708555524902273188),(1081,108210298305266000844955695),(1083,120410953367687),(1087,8449563661043385147557),(1088,68915560935102388437680265),(1094,111225787599531549271654441),(1095,1441214007326769193),(1102,1117012568181407864),(1104,116560313131060),(1109,14020088509751603486811),(1114,21103786620225479811911508569652125700),(1115,4612068853535994019869),(1122,855784546662424726),(1128,2150158270771006118243477641109550),(1129,9335097462319832539309),(1130,14020088513050473963580),(1132,574474000446768720772995268740),(1134,140202699489415),(1136,1148557008368713906),(1137,7859209291242790887558),(1138,117661570228375),(1139,66498779337645340180627590),(1140,959367887847760019),(1142,77075810226508334890238102),(1144,1116972980930379896),(1146,36574359997418663529906208),(1148,131956697145449),(1154,14093884498193834369118),(1163,4686036011203080994878),(1171,1441220607819104301),(1178,1819524075560099884),(1184,933444573054567718107344601165),(1190,1022576860198437436877838008382),(1192,1031445275242373253),(1194,108205022599515166275854406),(1196,59486685227873450670415155984895361087),(1203,1441184869798633501),(1204,626473226892776360600414953525),(1205,828761848849604741),(1206,855785096552554646),(1207,14093884498194169839678),(1208,14093884498192558907423),(1209,11843372709052802367539),(1210,136904701288617),(1211,1387155418501308469),(1212,1387155418501275701),(1213,7261870196598804012851693875413014),(1214,3383607),(1215,3416445),(1216,1071984270166614182),(1217,14093884498193834369086),(1218,1148549311787319474),(1219,544759509646406076895413289100),(1220,1860056471401062422),(1221,17047388286),(1222,175930249445405),(1223,11437512784544503603222),(1224,9408965504507206557855),(1225,3383679),(1226,3137917),(1227,572025877991653407),(1228,2535603292889062664220725840937040),(1229,11363716799950764785693),(1230,13872514559911377379369),(1231,108203214782563847118823494),(1232,4686036011203483729982),(1233,3121473),(1234,9408668240540568117398),(1235,1121523316177797284),(1236,3137857),(1237,63145550647122476797166260155119534116),(1238,2629943),(1239,4685720720192743718944),(1240,11363739315200122454036),(1241,846777897163399315),(1242,959370087072440467),(1243,3137895),(1244,631407152995754114171500994708),(1245,14363033721),(1246,120960709206164),(1248,139102516387987),(1249,130306356584580),(1250,1144046262788087982),(1251,3416373),(1252,9334881264245931221125),(1253,1148522920622260386),(1254,4686035992507624718367),(1255,314474553374993101358751350876),(1256,3449209),(1257,139650191056927),(1258,136904768413865),(1259,125352446664809),(1260,3383655),(1261,540419908648873741938555603450339256508437),(1262,1130524467044843668),(1263,309519165813126866775161995317),(1264,38388006967746290587664416),(1265,4685743240939793858592),(1266,309521886338974361763887595540),(1267,11400650854583918886972),(1268,309521886338902304169849552916),(1269,314474553190408536241461411878),(1270,631419243840446821342454792354),(1271,117112081784853),(1272,38388006981251042021474335),(1273,8412562077158187901096),(1274,257509664014224383754369138696),(1275,108203399286036679835312166),(1276,11474437830878757224508),(1277,986405430476644500),(1278,4685743240939995267094),(1279,2271904730338006202848682145497134),(1280,15532901661179784798246),(1281,8449437548707872874653),(1282,76171182117838041390874820),(1283,1139514621721690274),(1284,3449129),(1285,959382182504931349),(1286,851279847053607069),(1287,11363716799950899028004),(1288,15385147574505182167100),(1289,122060220457095),(1290,828762948898160788),(1291,108210298408854293053890601),(1292,1441221703438303264),(1293,127008022716563),(1294,11437512784544503603238),(1295,62871706505693199774892168),(1296,1396185707164639270),(1297,75262384554053699334561942),(1298,8191322758108935544991),(1299,1139534965237235890),(1300,990910129414660256),(1301,38388006873147058443042848),(1302,120960574726291),(1303,35061136435334504106950676),(1304,1148555905367113890),(1306,4612235516959112167456),(1307,10920981455571303841800),(1308,2576128491667288936085707345477676),(1309,14020088513050473570349),(1310,209461126332464),(1311,1080989263283986504),(1312,1026920776303419446),(1313,114852565098911131373248581),(1314,846777897297813668),(1316,131956831232041),(1317,1121496924677243028),(1318,1040423327975784488),(1319,63145550647122476797166260155119796292),(1320,1080989261941514281),(1321,7527167902863620022422),(1322,119860794368133),(1323,1022438075987951764),(1324,1121499673590669445),(1325,92370050818182),(1326,828761849185280148),(1327,1121499673590669476),(1328,1121500773102297238),(1329,1396185707164516383),(1330,136904567087273),(1331,9371774752393350267028),(1332,8560320698775009263749),(1333,1711436586065690677),(1334,9408965508355497320607),(1335,117661570228358),(1336,62870636653085369849487502),(1337,126035128903311657187844132),(1338,1026920778719633462),(1339,72845455256526777146785932),(1340,6491138631658490816576476275875877),(1341,6247526915925048467655973241528370),(1342,1126024165952250003),(1343,1148548761762881695),(1344,66499000599473590939918484),(1345,1144035815682195484),(1346,1720444885033213983),(1347,14020088513050473963612),(1348,122060220833942),(1349,124258908332187),(1350,175925887311889),(1351,76169374120719644240347284),(1352,314474553079800153585719427120),(1353,2287643989510319243286),(1354,139652204838985),(1355,990910129481449631),(1356,175925887426591),(1357,1026937271394050132),(1358,139652339056713),(1359,10920940906132697063462),(1360,10920981438529343397926),(1361,14093884496544566927454),(1362,9372026958370261237918),(1363,139650795937950),(1364,1121523316177813670),(1365,117658348609669),(1366,66497856833787026402869393),(1367,287236245327382478658266857508),(1368,3121509),(1369,1135012122142802076),(1370,623979512796944334466520883333),(1371,1387137825576951828),(1372,14698602694),(1373,118210789040275),(1374,9150553435095270719608),(1375,1144050653183565944),(1376,9664012297),(1377,896317493198864519),(1378,14093884496544566927422),(1379,1819512527466668073),(1380,1787965339640979460),(1381,1787969188669833225),(1382,1720444884832075831),(1383,14093884498192089145375),(1384,262463237855265752722788368388),(1385,886403456061535570322036416582),(1386,136904701681848),(1387,8523251547150365376687),(1388,846777897163235461),(1389,4686036011203080978492),(1390,126451958226985),(1391,8855473099851636269140),(1392,8560320698771720708229),(1393,1022420481855627428),(1394,9187523510829668032647),(1395,8523224525002509566087),(1396,4503148070054836992469201363058833),(1397,1135011021691650204),(1398,8449437547608159715461),(1399,1076461478293684399),(1400,828762948898250902),(1401,626473526762809314453939830934),(1402,108203214782563847118823462),(1403,140202162692246),(1405,111225861422538290866479152),(1406,7464558159129905195981896342634544),(1407,131951059410985),(1408,1017928977191755954),(1409,138553766912117),(1410,77075810226509984157679766),(1411,66497856797758229383905413),(1412,1080961229026295973),(1413,8412697199442405212308),(1414,14020097521899197399100),(1415,421967749342159459622661963987299036446724),(1416,16643981399),(1417,116558702747783),(1418,1080990362929848399),(1419,139102516822164),(1420,9187550532977523728510),(1421,1135007172124975158),(1422,1135033560404377661),(1423,138548934672445),(1424,131949516365865),(1425,125355601207437),(1426,100066161918015),(1427,631418940022481845457115127958),(1428,1720444882952609847),(1429,7047444454062500708488),(1430,846777897163571333),(1431,4624934140076169162931527503552660),(1432,126035128867289459990429732),(1433,3136225748696426758176),(1434,64079746868077093224218708),(1435,138003139313814),(1436,210560637960224),(1437,115463853326544816277217311),(1438,1441214007192395808),(1439,1396185707164639254),(1440,14093884489945752133694),(1441,1396180759832092691),(1442,1117018059497611305),(1443,4422030815271789737242769252040844),(1444,71939646596776408078729384),(1445,1026918033095172228),(1446,89464975227449398050234376),(1447,122060220809351),(1448,108203214782563847118413862),(1449,990909030104211613),(1450,990909030104211589),(1451,9335178533711067709628),(1452,1144034165945630846),(1453,122060220588179),(1454,14228455464),(1455,6383334645262242160775),(1456,16644735049),(1457,1396185707164639263),(1458,107599010140684363347304516),(1459,38388006967746293205024816),(1460,1711506404651393084),(1461,14020097521898996146236),(1462,940910600596194861120471334972),(1463,120960574963733),(1464,564567156693471044646867304605),(1465,14020088509750529450013),(1466,9150553421901131186296),(1467,118211795656861),(1468,14093884496544902029359),(1469,9150431836806961201300),(1470,4685803659969039927738732335292563),(1471,1139511872942481555),(1472,107598678076773038438522948),(1473,990910129817288852),(1474,1441221708136013856),(1475,116558701961237),(1476,108312969494662),(1477,1441220604194979871),(1478,76170185763930494244798588),(1479,7932955736241568268447),(1480,118207567093831),(1481,107598678072269438676803657),(1482,950363987329343654),(1483,8560329705974398263431),(1484,8892375605650314944687),(1485,8338887690853832376467),(1486,1148548762098712766),(1487,74961592138865116760277112),(1489,1400652473152299037),(1490,11843381719552337100862),(1491,8486470663288355209350),(1492,7261652348470038079608838326902822),(1493,628949711544901366863113920680),(1494,1026937827122905220),(1495,35665525535645875176710166),(1496,38388006981251042021662752),(1497,75264044833085625088704680),(1498,8191322758107861598354),(1499,1026940575633998021),(1500,64382089111547529435299997),(1501,37783433390988081404280864),(1502,1040457422433755271),(1503,70126147164364328817426564),(1504,8117526774614708363397),(1505,1896033036785582088),(1506,1130504673687797908),(1507,950362887817699476),(1508,1040449725516660871),(1509,959366236432547868),(1510,440756830163169145189180882972),(1511,72845455265533976401526924),(1512,7564011834922329342092),(1513,589329282504743889796995547270),(1514,209460992016416),(1515,1265581320588156950),(1516,70126220951332925597876358),(1517,15436906723),(1518,226503556464672),(1519,4279923881266553200669),(1520,257522660298858163390787092488),(1521,1144052860663341242),(1522,14020088513050675290157),(1523,11363865452273706901540),(1524,14093884498194169970782),(1525,72845455265533977341075596),(1526,64383048454840899364733079),(1527,572025875844210717),(1528,963857187447693335),(1529,89464348029142593159110664),(1530,1396180759362289695),(1531,130307430326404),(1532,59489565169092874325779411905010057288),(1533,1396172513025081391),(1534,1071984270166999175),(1535,108203214755541699263078479),(1536,170427993604127),(1537,64987363592515247351578756),(1538,9408961004756541432034),(1539,1819512527802261548),(1540,2576175539736601708340871393149008),(1541,1950128461331185702),(1543,14093884491596093440062),(1544,1049447026616762533),(1545,14020088509751603200059),(1546,68915560935102388437680260),(1547,8892375604550803300525),(1548,131952670613609),(1549,1121526065091354820),(1550,118211795796118),(1551,7859128219301800099880),(1552,9187519006128649724039),(1553,69520245219352135872135336),(1554,314473646385435442613838397520),(1555,120960709206212),(1556,8523395679379462021252),(1557,8449437547608159789189),(1558,968391031162069127),(1559,107598678099293235598630948),(1560,1387164214124453908),(1561,1126026915805282482),(1562,11437445230550092947487),(1563,1616862088905768998),(1564,563012082606710825),(1565,120960574963845),(1566,11363757332347545362452),(1567,7268863942938726662278),(1568,107598198429891477224464425),(1569,11363716796102272589844),(1570,1441182120549810207),(1571,7637807826662960914582),(1572,4259615217133407037068699517697311712884391967),(1573,4612194984565083021341),(1574,881448370804924729788666781701),(1575,120960574455955),(1576,138003609215111),(1577,1607818055877165076),(1578,118211594543254),(1579,117112082899092),(1580,309519165997544756919495245870),(1581,35665599345142918205931542),(1582,986406530189787292),(1583,108207678930658481849253958),(1584,1720444885033271351),(1585,108203030288100962167349295),(1586,1711436585663037499),(1587,4686017994055792066591),(1588,139102651064516),(1589,14228553780),(1591,14056991010046415265854),(1592,139102651064453),(1593,1441221703773904944),(1594,1148538865957093530),(1595,175930383663135),(1596,8191322743814277611670),(1597,8560329705973257527431),(1598,1040435979809628329),(1599,1387137825308483604),(1600,2150190453584401461496005454520324),(1601,6789217066326523355284),(1602,1693419988264484965),(1603,14020088509751603454037),(1604,14093884491595489198127),(1605,10920940906132697063460),(1606,126457663250599),(1607,93091900318791571029205033),(1609,119688268305299409180672066),(1610,1783483730783207455),(1611,1035923583082487951),(1612,3991994022093203360272889059534160422334963716),(1613,104465954168995),(1614,15089733919010300411908),(1615,981897982156128310),(1616,1135026966690889852),(1617,1035947774888738918),(1618,1085493419445690537),(1619,981897982156013608),(1620,7674638254518985408648),(1621,819754093932625941),(1622,1144034166146474110),(1623,122113314206249756928679968),(1624,756690507694317608),(1625,101167217795220),(1626,1080962874132307989),(1627,626464157218677831915835392145),(1628,1031427681043259561),(1629,619027450555899340452879679642),(1630,115457101795695841719599151),(1631,1022576860013929463193266626622),(1632,13577375657532561621039),(1633,6247705149970195509013553187291140),(1634,16644735096),(1635,9150409306713055330424),(1636,76775645027646455489609894),(1637,57732997103667068974366868),(1638,136345281011784),(1639,1121497473627226184),(1640,1117014217448464504),(1641,1117012568382251128),(1642,1117015316825890936),(1643,628940642055373859503874424974),(1644,121510263562372),(1645,3023169),(1646,1044962122310926447),(1647,9664266273),(1648,15348222528170928521238),(1649,111225344864161882049978405),(1650,8560320698774942154901),(1651,945879886451055143739527192598),(1652,1072180900298019008480486547478),(1653,72241841050081336164081814),(1654,124826276857169123925016614),(1655,121509860581523),(1656,623994323909329235074583462020),(1658,108203546837467422882717769),(1659,9408915964910768808070),(1660,74959267587872811111186552),(1661,107600485893726007131431013),(1662,60150848751903525773131908),(1663,1135039063399170225),(1664,4612172453919945277469),(1665,2535563671855448907461402672087084),(1666,14093884491596093440031),(1667,2576145826151499392545709246177286),(1668,1139527816062607517),(1669,591805464999363113123472277638),(1670,419247152002633912475140212972383449022470),(1671,21103786620225480697445307646606786604),(1672,1396185709312139317),(1673,8855193845888011018268),(1674,1130507972356915350),(1675,8560329707621518287023),(1676,119860593524808),(1677,314471832295513545044687839252),(1678,4685896366076239069216),(1679,8523220018653901873302),(1680,9408884439714383716527),(1681,2576170584952838601561957374214188),(1683,1950128461331210262),(1684,65894058146376852752597022),(1685,124809201172684),(1686,1396198906136027189),(1687,810733704968315012),(1688,1000293939306801620494789812256),(1689,6247244631740855176926266120110086),(1690,115457101777678691008405551),(1691,16979525719),(1692,999920077448151185),(1694,8560320698775479427205),(1695,101167352012950),(1696,14093884496544902553647),(1697,2072663),(1698,7637807818416556523665),(1699,8560329707623531487365),(1700,139103052660764),(1701,125358352932996),(1702,11363716799951167463444),(1703,8043735294171023548500),(1704,11807303344999421444116),(1705,2031703),(1706,38388006981251040142417949),(1707,136349911539740),(1708,1031444175731146949),(1709,968375087236694163),(1710,131956697014313),(1711,1396180759362314271),(1712,7674732831760427630725),(1713,68916446482411162749247630),(1714,93696437024583479422476329),(1715,131952670801969),(1716,62870046294216368882516103),(1717,136349106503689),(1718,5132036482521614609740739795910812),(1719,11275001896),(1720,15435874391),(1721,10921553434718440333348),(1722,65894242622850078675615876),(1723,131956831748201),(1724,567621563838150974273397636781054133854309),(1725,71939277558301698171330695),(1726,8892168410377017901201),(1727,1080967826297438376),(1728,122113314206249756794478624),(1729,8523251546600273862791),(1730,70126220825223339737153670),(1731,8707894651364685815941),(1732,12080308276),(1733,1144014372185038888),(1734,16644735060),(1735,71939646596776408280129687),(1736,314473344264642960957980794909),(1737,75264487748623469882228902),(1738,10604380193),(1739,8449568153646822473861),(1740,122060220833990),(1741,7342659925882862485639),(1742,945851176566060885467527635054),(1743,9335020892326987006098),(1744,111527686990520583256318020),(1745,2031701),(1746,881448370804924730888380129353),(1747,981902380739707084),(1748,8781690632659889864870),(1749,1035947775090065607),(1750,819742003734659205),(1751,38388006873147058442993686),(1752,2576175536713622981926657091674158),(1753,1121527164602982598),(1754,8449590687589824315597),(1755,8449590687589824315464),(1756,117111747141780),(1757,8191322731717166416004),(1758,38388006967745190941876272),(1759,5387052824449145184297),(1760,116560447070262),(1761,38387748731338709361197088),(1762,172884213875445637779684103594325680963625),(1763,37783470270965980770877486),(1764,172884213875458018691234231915361341915180),(1765,38388006967746290587762729),(1766,963857191810539654),(1767,127558852591779),(1768,999911827889692817),(1769,269902968529932455462302138396),(1770,999920077313933457),(1771,38388006967745190941876265),(1772,21103746043025966491407435462085197854),(1773,129757943210147),(1774,126457864577158),(1775,314474553264290111771061764137),(1776,959367887847710748),(1777,70427788251386837885952148),(1778,4686036006804967432262),(1779,14362771508),(1780,68916630976864151491764356),(1781,136901278269492),(1782,139654687867004),(1783,4612194984564613259293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751003,get4 s2751003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c61d80931379 0x21be0c985149087 0x227c24c86ab115d 0x1e5a43dc0071166) (w 0xd8c2e987c50c22 0x25fc42847978c9e 0x9f42f848518eee 0x15746d085fa9133)) (q (w 0x102c1d9489b8ba6 0x26dc06a489f8072 0x1c443ae48a59a0a 0x1054149843f0786) (w 0x31c6128a91009a 0x174c2ae83830a7e 0x16c432e85190c8e 0x8843008cfe818f))) (q (q (w 0xff438547118aa6 0x19e433d84e9126a 0x1f0c2948be90d22 0x192438e86cf1326) (w 0x9341b745298cba 0x75466e424d862a 0x2e3a1b7c20b0bf6 0x120c31483b712aa)) (q (w 0x1ae23aec10f08fe 0x130a1adc36506b6 0xdfa1b2c4c507b2 0xdfe15882d705e2) (w 0x7dc424827d05f9 0x146c104855484fb 0xb5a104c457002a 0xbbe158831505de)))) (q (q (q (w 0xb3c29989c30a61 0x3c28d82b712da 0x32422b84530c42 0xbbc1048552856f) (w 0x82628d80c3056e 0x10b415bc10914dd 0x542aa855305fa 0xac4104862b063a)) (q (w 0xb4467242ef8a36 0xdfc07280bd12da 0x2a2c18c831d05de 0xac428d82090c56) (w 0xbbe19e88068413 0x96416d80e519c9 0x7dc11c81c90a62 0x82400d82b10a36))) (q (q (w 0x14c42e28898862b 0x18ac11c82d10d46 0x30c13e82fd05f2 0x82400d82b1017a) (w 0xc542a98555085a 0x96416d40c38a36 0x9f212cc1c90a62 0x30c12c8239056e)) (q (w 0xc542aa8553085a 0x146c00a801b0412 0x116458040c38562 0x17141f482db0472) (w 0x7342988a6f19ca 0x33642974209801a 0x281c2e0866b16ae 0x17c1e4827d0be2))))) (q (q (q (q (w 0xac40fd85550aa6 0x1e8215bc51b11a6 0x30c15b87710916 0x17bc5378554856f) (w 0xb6c50381f71092 0xadc00681cd19ca 0x8e215bc2b10a36 0x96416d85cf0692)) (q (w 0x14cc2988ce5075e 0x7ec1cf81cd0412 0x154c2a888490342 0x82606182b10a36) (w 0x272c0668a071975 0xadc47086670bda 0x824158851b11a6 0x281443f8530819b))) (q (q (w 0x18ac22c83e50b9e 0x30c158851b1462 0xade10485e5019a 0x146c0e48ce504b1) (w 0x180429743158562 0x11641f283b306ff 0x271417e831d0c56 0x146c0fd855500be)) (q (w 0xf6610480c30562 0xf9c1ce837f04f1 0x30c28d83d9073e 0xc5415b82390412) (w 0xebc30085ce856f 0xadc0e685330a62 0xc5406682090a36 0x9f44728554819b)))) (q (q (q (w 0x146c06681f70bde 0x14c2066c2090562 0x67c0d1886d0c02 0x33628d8209019a) (w 0x11446ac82cd0031 0x17c17e831d0c56 0x8e4158854f14de 0x213428d8b99182e)) (q (w 0xe72104c5e7019a 0xdfa15bc53314d2 0x15540fd82b71712 0x2134061851b0412) (w 0x73415b4209819a 0x154c2a881fb073e 0x33442680c30a36 0xdfe3b5879a859b))) (q (q (w 0x14ca1ecc2b7039a 0x18ac0e4825908c6 0xbf44e286a31396 0x7ec2aa805f04fa) (w 0x30c158851b07b2 0x82416680cd109a 0x18042a840cd859a 0x7345c4839f0a5e)) (q (w 0x146c06182b707b2 0x376c30085528413 0x8240d081a310da 0xf2c63d42098a36) (w 0xd242f385ce84fb 0xebc16d85310026 0x146c1ce803d1712 0x44c300879a856f)))))) (q (q (q (q (q (w 0xadc299852f039a 0x7dc18a82390ce2 0xac42aa85511b9e 0x33413e82090186) (w 0x1a142e742b78a36 0x8e431581f70bd2 0xb6c009867108aa 0x14cc2988ce5075e)) (q (w 0xac418a839f039a 0x146c13e82090186 0x30e06682b7078a 0x440cf871f177d) (w 0x33413e82090186 0x68c43640c38a36 0x171c4e58672819b 0x67e1f2831d0b96))) (q (q (w 0x32a20d1c455144d 0x39c02042098892 0x30c2c38da28083 0xade06185871b1a) (w 0x24aa166c9bb1235 0x13d40b943159622 0x126447e41738266 0xe7a1a4c92b063b)) (q (w 0xdc417e805f020a 0x130e15881cd0392 0xd2406185871aa5 0x33f2262c0c30b0e) (w 0x17061588d5b15da 0x361c252840d0025 0x130c09d44a5903e 0x67c236853509be)))) (q (q (q (w 0xbf45be84af0756 0xe7c084874f1736 0x113c471862b094a 0xadc26283cb078a) (w 0x334158851b0a96 0x2aec09dc0c30b0a 0x44e089879a833f 0xb6c341840d02c5)) (q (w 0x58e40f81cd1b0e 0xbf421886a11131 0x4440fd84850ab2 0x58e0768162873f) (w 0xe7c0b1819f0225 0xac428d844f0c56 0x44e09d80c30b0a 0x4ee0e4834f05b5))) (q (q (w 0x1fb20b1c4910639 0xd220cfc891151a 0x161c08983499aa6 0x19bc4f640c38186) (w 0x19cc1f485f08227 0x209c542890c873f 0x1a22218c90b11fa 0x28dc494448589ba)) (q (w 0x60c3fa44a5910e 0x29744768a668987 0x126447d44c58562 0xdfa2e2c49709bb) (w 0xada2e5c0e101ce 0x2bfc10540c38186 0x110c05842b79582 0x356429745e5813e))))) (q (q (q (q (w 0x246c245892a8bcf 0x119c26f80ee8bdf 0x269a26fc6291b72 0x146c6ac85e70eda) (w 0x102c60d46018b0e 0x8c433944118822 0x13446534667938a 0xff43c6466b898e)) (q (w 0x18b456d86790bc2 0x19ec24f865d0c7e 0x25fc3d887410cba 0x19543d389930f52) (w 0x245c20f862d0c7e 0x161c58c45e19342 0x184462f86a48d07 0xa5c05a46858cb6))) (q (q (w 0x131c268889c852f 0xe2c4d18b0c8d43 0x5da351c363067a 0x16246a3471f8262) (w 0x20612480808e9f 0x35120e5c4fb0395 0x18e45c9476d8322 0x115622a88768f1b)) (q (w 0x2e23cdc635190d 0x183423a40b98e1a 0x183631c8da488eb 0x323a1f7c44307dd) (w 0x3c045470d8c6e 0x5b61e2816c8117 0x44a3b9c5670ee5 0x168440141138c3e)))) (q (q (q (w 0x200e0c68ae88c3f 0x364a424c567197d 0x18dc539484d8a36 0x21de323894c90db) (w 0x7fa262ccb30989 0x158410241ff8c66 0x2176327885c840b 0x22f23cec6370f39)) (q (w 0xdfa43fc92f18e6 0x4cc09788998026 0x22a61148aea914f 0x22b632f849f0cf5) (w 0x2484469c48b1221 0x2a144d4876291c3 0x136c1a8815a91cb 0x3c00a807a91db))) (q (q (w 0x255632e8a86929b 0x266e31b83431335 0x26de22184491a31 0x2d3a4dfc3630f89) (w 0x134468c49c389f2 0x2ce45664a27898e 0x313a519c18706c6 0x379445f4a3781c6)) (q (w 0x2552523c8cb119a 0x112c5e74a5d9b8a 0x2a1e24a890094e7 0x13ec4214a8b9226) (w 0x24b427d8838951b 0x49a548cd1116c6 0x14640b283390772 0x2a6407b83f103c2))))))) (q (q (q (q (q (q (w 0x328442e893b0302 0x165440a890b1072 0x13ec27884f70ab6 0x23cc4a9865916ee) (w 0x1e0c37a87410c96 0x1ccc5488deb0f96 0x9944a38c0f0fa2 0x138c35a895d06c6)) (q (w 0x18643b9890a824f 0x49c49680fd05ca 0x1f443e587330f06 0x9944ae8947181e) (w 0x138c1b1864b0d6a 0x213c0c980ae824f 0x18c03882c50fe2 0x242c49d81210c76))) (q (q (w 0xeac205840101a2 0x113c268846708d2 0xce624a890a80e3 0x24403886f5923a) (w 0x271c37386f302d2 0x1cac398818301ee 0x13dc54888391942 0xa9427184fb09e2)) (q (w 0x24624a891c80e3 0x242a0b4c3131071 0x1cc649686f3891e 0x1e1439987cd19cd) (w 0x24b23c3c3630f0e 0x1e1c4cf47cd891e 0x11fc23e80f3076e 0x25942e98647024e)))) (q (q (q (w 0x113c35a895d0d56 0x206443b8736824f 0x135423e8815076e 0x1d4c61d88b10a16) (w 0x72c41c8369089e 0x120240cc6ab12ca 0x229423383b70cfe 0x2eb404984e30a16)) (q (w 0x232c0e588391032 0x259443a844f024e 0x156c35a895d0d56 0x165449d8265128e) (w 0x24444a87310cb2 0xa9451741279216 0x213c0c38c5a8903 0x210c07984d5102a))) (q (q (w 0x1c415288751512 0xd8c32583051162 0xc0c46586ab12ca 0x242c0488895024e) (w 0x62c1498a1880e3 0x1c60388730824f 0x2b32398c57b17e5 0x328240cc5530ba2)) (q (w 0x18945e4484f89a2 0x16bc28b485d95ca 0x774325828f0f2e 0x20c228bc5690ba6) (w 0xa3c2ba81b10e96 0x1e5e0798a888e97 0xd8c41e82e109c6 0x3dc0b4483d92fa))))) (q (q (q (q (w 0x131c427416981e6 0x5a44c484e31086 0x276450b89470856 0x61c1c7873712fa) (w 0x24b42278b77102a 0xc1c43a828f0de6 0xd8c038820305be 0x1aac4b2484f9066)) (q (w 0x20f4380484f909e 0x1f7c6f1483d953e 0xc940c38deb0626 0xe2c1c787311072) (w 0x259439b870118ee 0x1c448580750d56 0x2eaa3efc659089e 0xa8c4218547098e))) (q (q (w 0x2cfc17284e31bd6 0x24ec3ef897d1312 0x20f40ee894715aa 0x19640b4828f0b02) (w 0x123c496844f1066 0x259432583631216 0x80c43a884f0d56 0x144c421416980e2)) (q (w 0xaac3a545478a1e 0x1fa3efcb4305ca 0x1ca4170407f8ba6 0x5a437a483d9542) (w 0x35641ed8ca082d3 0xe045c68a4a87b7 0x8346f581a710b2 0x31dc39d8a090e62)))) (q (q (q (w 0x259441c8833051e 0x123c49686ab0396 0x24ec2bd8339123a 0x1d40b488cb0406) (w 0x1702106c0711216 0x138c0ea8d990126 0x60c1b486970e6a 0x1d443a81cb1072)) (q (w 0x1c4147890b0b02 0x174c15883011b2e 0x259410680c3128e 0x1f340b488cb0d56) (w 0x13c465043399216 0x1d9c42183ab09ee 0x15ee227887509aa 0x4840798c5507b5))) (q (q (w 0x15ec40a8c5d01ae 0x60c63b873b0dc6 0x113c0e589651072 0x22c4379892d0d56) (w 0xa3c48580750672 0x1c40b488cb041a 0x5a6537827880e3 0x20cc48580710121)) (q (w 0x2461d8870480e3 0x1e9c39989d912f5 0x124c485420d8f62 0x1d0453c4339923a) (w 0x3467843db8e66 0x146c13c8bd907c2 0x17063c980728af7 0x622379c4fb1851)))))) (q (q (q (q (q (w 0x28f460941898526 0x14fa37ac32b06ba 0x316a2ebc5d703b2 0x11ba398c32b0556) (w 0x2bbc61143ad875a 0x1f3614e8d7c8ecf 0x1a8e31a84bd0d45 0x2ec2419cd030ced)) (q (w 0x1c635484f897a 0x362445186ab1166 0x113c0498bac800f 0xa245ea8be490eb) (w 0x29da451c6330676 0x28c436248b1810e 0x21ec45046c58472 0x1e6f38007115e))) (q (q (w 0xaea43dc4d510dd 0x106c29e42bb885e 0xfe61fc8a429143 0x23f4457c495121d) (w 0x11543d280189167 0x146c2c28c168f4b 0x5dc0a58bea91e7 0x29520a5c09d031a)) (q (w 0x23fa49dc5ab0a0a 0x13345404947891e 0x254e4a38920899b 0x107c36e8cbd0f15) (w 0x1e2a4aec96f0d22 0x283a4bdc6dd050e 0x23fa1edc6cf07b6 0x42417e4a17892a)))) (q (q (q (w 0x16245de88d90572 0x28c65e4837e91b3 0xeb251ecad31545 0x1d940034a4389a2) (w 0xab615686068ecb 0x38e07480e306fd 0x2f9a303c3a510c1 0x21cc1354861834e)) (q (w 0xdac13485df03c2 0x2d8c396897084d3 0x444084837e84d7 0x21ce26a881086d7) (w 0x201a3d5c7ab0dad 0x14417d4971892e 0x9141604a7780a6 0x1b5e1a086d714f3))) (q (q (w 0x11a4516822d0741 0x114c08a8a669503 0x2a4624a88ba88a7 0x29bc4218aa39172) (w 0x2dc13c850d0a22 0x8d43ee81910bca 0x7cc10a87c30e82 0x1e744268a6b1042)) (q (w 0x8a442388cd0cba 0x16bc652819d118e 0xcdc0df853104a2 0x161c28d85c91196) (w 0x1aac56a8305000e 0x14c41d585ce837f 0x7ce2c3851b134e 0x210c0a185291179))))) (q (q (q (q (w 0x30cc367869b0f86 0x11a406887610582 0x211c00284c708a2 0x17440d388c71186) (w 0x161c2a989c50462 0x18dc1078aa90a36 0x2b541828007066e 0x1aac46688cb0cba)) (q (w 0x29ac3cf82c0842b 0x179c25185af01a2 0xcdc32e8215193e 0x233418280071196) (w 0x2aa421681a70d56 0x161c56a820f0aa6 0x10346b642158a36 0x2fc4e08c9f0bce))) (q (q (w 0x350c45e8b970ed6 0x2aa42a9842d042a 0x211c2c3851b041e 0x1d3c4638ad5060a) (w 0x1dac060862a842b 0x22f45cb844f137a 0x7cc34086871a86 0x146c3a782150a62)) (q (w 0x30646381bf0b0e 0x14c420486b10b9d 0x6fc2c3851b134e 0x14a437988bc837f) (w 0x1f0c3b181431042 0xb044e386cf0e72 0x1ac446583370cba 0x71410785530ba2)))) (q (q (q (w 0x32ac31e81bf034e 0x1aac46680c11176 0x142c3851b118e 0xc1400388c3108e) (w 0x56a060c6b515aa 0x10244d382d1059e 0x6760ce85cf081a 0x22f40dfc48f1171)) (q (w 0xf2c02e8bc8842b 0x35643bd860084a3 0x211c3d180bf193e 0x304227825102da) (w 0x29a205fc51b0b0e 0x161c28d80bf0076 0x1d40c18734817f 0x22e405f8a908183))) (q (q (w 0xc9c4bb40bf842a 0xec42068c1a842b 0x161c28d8d3d0fb2 0x146c53e837f04a3) (w 0x10362e786c88797 0xb0a251cd210d89 0x115c61945c985e2 0x146c13e8b890572)) (q (w 0x340b445e78b0e 0x281412b81cf07c2 0x161c28d8c1b134e 0xb043cf867882d3) (w 0x32d419b86018cba 0x1c31b891912be 0xcdc06e86008d03 0x18dc47d890d0c03)))))))) (q (q (q (q (q (q (q (w 0x19e43dc8c8a8de7 0x247c19b828f0cba 0x18dc3798581092a 0x1c4340800700e2) (w 0x69c12b81cf0076 0x30c60d85af134e 0x221430088968d03 0x1c03886370d02)) (q (w 0x73c01d81a70b5e 0x269c0618c1b04ae 0x18a423c82fc8c03 0x348436289cb079a) (w 0x146c35886010d16 0x269c12b80cd0b0e 0xbc424143cd9836 0x15442aa8ad50d3a))) (q (q (w 0x2b52300c51b0b0e 0x154430082790b92 0x161c28d83cd0aaa 0x2714114840c879b) (w 0x11e400989850346 0xbb41788aa9078a 0x30c2c3851b15aa 0xebc56a8d8f06d6)) (q (w 0xf342c3851b06d6 0xebe1d7801285db 0x1b2411586b10ce5 0xecc22b84090c56) (w 0xf5c6ac83af06fe 0x30c13e8ad505d6 0x30142a982ed079a 0x146c2c38551078a)))) (q (q (q (w 0x2cdc34c89c48767 0x14c436485e70452 0x172606185870a36 0x103413c82291389) (w 0x172420486b10d56 0xf3417683b30586 0x2fc06185870a36 0x243c6f788088587)) (q (w 0x33c2176c929110e 0xf2c3158459001e 0x308417583e90767 0x271442685f1073e) (w 0x1ac420682290456 0x30c2c38ad50a36 0xf2c67843cd8812 0x17c41cf8c2107c2))) (q (q (w 0xfc114822b138a 0x1ac41e685310d92 0xe7e06185870a36 0xe7a1e5c61514d5) (w 0x128c0b4439f8d56 0x281412883e508b2 0x3c06685870a36 0x30c60d8257039e)) (q (w 0x23944144169934e 0x8ac33983b2839f 0x29bc1f083e9081a 0x154460281fb05d6) (w 0x1ac40b4839f0aa6 0x30c2c3851b15aa 0x30cc115867282d3 0xbae0098cf084af))))) (q (q (q (q (w 0x5a605f82c302d1 0x247a161c65d0f39 0x5a20e7c90f039e 0x2fe05f8a650d6a) (w 0x2a420b4c48f11f5 0x22e424788bd089e 0xece24a88b8873f 0x1ffa1cfc167073d)) (q (w 0xb144cd80d10efe 0x22f42158c9e879b 0x119c24784d1098e 0xf3430c8525074a) (w 0x1b3c3bc83b31176 0xcdc53587c30f7a 0x2334465865d0b62 0x1c31d86ab0d62))) (q (q (w 0x22e42b98265060a 0x59c45f88c7073e 0x19745dd4167817e 0x13e44e98183119a) (w 0x2ddc42188211636 0x19d424788bd151a 0x99645f86330b62 0x12cc26a8c4b0ffd)) (q (w 0x22fc2d8887d04ca 0x120c312805c84cb 0xe7e1e284f70856 0x2f221e6c2bd060d) (w 0x3341324409821a 0x231c61c80071172 0x1ac4465816710fa 0x2fc45f83b31176)))) (q (q (q (w 0x103619d871484cb 0x18dc30d861313c9 0xf2c1624459866e 0x89661c82248797) (w 0x207427c8763112d 0x221a251c1cb1086 0x1d0425185259ade 0x30e419b80cd0f86)) (q (w 0x123c44345c989aa 0x180635588968bcf 0x30e419b85c916d6 0x89661c8225110a) (w 0x72c2e4c48f1241 0x3e45e489208c27 0x1cec371812101e6 0x184c4168183167a))) (q (q (w 0x30ec234876b01a2 0x23fc03a84d5146e 0x113c2e440f9866e 0x244207cc8ff01f2) (w 0x222407c85c9942e 0x9940b380bf044a 0x3ac1168c1481f3 0xac4180871b09aa)) (q (w 0x2caa309cb5d044b 0x1cec5048d730326 0x283456b8357111e 0x22040d38b23064a) (w 0x3341588a4b05ae 0x10c230dc3011aba 0xd344e581cf092a 0x64c05641cf8cea)))))) (q (q (q (q (q (w 0x69c591831f1ae6 0x28240e78a4513e6 0x223c39b873b1326 0x73e1ab8d5d019a) (w 0xc945d986ab154d 0x6ec1128301039e 0x42c02b80510b96 0x186c2e58ae70222)) (q (w 0x1c18082b10c26 0x59c13280bf01f2 0x1f0c38482b681f3 0x2dac58485e503aa) (w 0xec2d38b95022a 0x2c8c19288a9001a 0x14b44408a67151e 0x19d452582d7182a))) (q (q (w 0x196442c8d5d0562 0x2eca0e7c6ab0602 0x2b9c0858aa71566 0x10c615883010376) (w 0x23401d81cf12a5 0x10c43b580ed1496 0x19d422d88590d56 0x201c1d3852a839f)) (q (w 0x1cf44c6880b100a 0x81c38187070eee 0x2a3c0d382f503aa 0xac418086751496) (w 0x122c47d4207851e 0xbb430dc48f0c27 0xffa176c8e10b62 0x13ec08784830a96)))) (q (q (q (w 0x1a066f788048a97 0x30234cc5b1092a 0x23ec41480c186d2 0x1254402469d923e) (w 0x20b4060893c8d8b 0xa3c34e869911fe 0xbd45538ab48183 0x8442a580c103aa)) (q (w 0x81c158867505da 0x3e41808d5d039e 0x30613280bf02ce 0xbb651f868111f5) (w 0x201a060c6ab0181 0x1cd40c3854b892a 0x298417c835703aa 0x1d406080f1017a))) (q (q (w 0xa3c0e7820705da 0x3e40b380bf1aba 0x30613283010562 0x1d042f287db1319) (w 0x169c4548d7f08a6 0x22043e18b230076 0x19e452582d70a5a 0x197460f875b067a)) (q (w 0x196435588970862 0x16c43198b5d10b2 0xac406088890ff6 0x59c13280bf0602) (w 0x19aa060c0f90cea 0x221c22784a30856 0x3c61a18741091e 0x12cc233844f0bcd))))) (q (q (q (q (w 0x1f0c1278101074a 0x16c42b980f10efa 0x3c644487fb1106 0x73e0038c3911fd) (w 0x24f2103cc391015 0x2bdc43481e9197a 0x18540798049105a 0x2a8409081cb0c1e)) (q (w 0x1b8c4908c7f058a 0x123c4c989c71412 0x263439b87390e76 0xa3c0c388db1266) (w 0x35c03a86371872 0x3c40e782070686 0x99406680bf0a72 0x30400380f902ce))) (q (q (w 0xa3c45b891081e3 0x73e0c38b5d1872 0x3c40e782070ff5 0x2fc07c80c1000e) (w 0x1ac403840c182ce 0x241a060c0c101e3 0x73e48c80f9892a 0x20443e186cf0ddd)) (q (w 0xcdc25984d5161a 0x6bc4e387c083d3 0x93e2478928840f 0x12cc0ff42ed889e) (w 0x25c03d41ff840e 0x100420580b3016e 0x30ec41a83b50322 0x18ec0f4876308ce)))) (q (q (q (w 0xa046b98739066e 0x24dc0d787031916 0x257c4488d5d120e 0x73c48382ed0d56) (w 0x7a600386b100e2 0x271c10386ef10e5 0x73c19b8d5d03d2 0x1c0d786b100e2)) (q (w 0x93a0f4c891126e 0xdfc0768a4b0076 0x89442c86ab0862 0x73c0f489070d62) (w 0x9940b380bf0182 0x2fe1bc8ad68077 0x26aa060c36b1461 0x16c4319877712fe))) (q (q (w 0x7a6253815282cf 0x4a103c211000d 0x209a108c4d90996 0x18cc4884225892a) (w 0x1ad401d42658c6a 0xbb60c18d1a8077 0x23f2218ca0d02b5 0x2cd2229c90b1a86)) (q (w 0x2232251c80701ce 0x26f454e452d851e 0x1c8448f85a7921a 0xe2409283288bcb) (w 0x1c1c39f81650362 0x1b9437381d70de2 0x24f4090883d0dbe 0x20ec6ac80f306c2))))))) (q (q (q (q (q (q (w 0x10ac22a8bc909c6 0xb4c4978843151a 0x205c03a8043030e 0x118c01e80eb0f1e) (w 0x160414785e501a2 0x144ba8a2d112e 0x255c43c803b05be 0x247c35a895f121a)) (q (w 0x2a3454e41258e42 0x271c39c8a991076 0x259431b8337058a 0x247c43c80d10d62) (w 0x1c152890d0e42 0x24ba092c03b024a 0x4942d3416585a6 0x2c2a092c721123e))) (q (q (w 0x1194194c4c70856 0x1c8448f812508c2 0x1ddc4bf8a4e8713 0x2a722d3c5b10c66) (w 0x2a721c4c90d0712 0x173c11485f102da 0x161c34185310d0e 0x243404683890a36)) (q (w 0x101c390891f08c2 0x2d62092c6b5024a 0x309c21584c709a2 0x494390891f089e) (w 0x103c1d6412582ca 0xcdc61e41658026 0xe261ac873082db 0x20621d6c5091851)))) (q (q (q (w 0x27ac3db81d51326 0x219a203c65d161a 0x1364175440f86c6 0x264c56642eb8996) (w 0xb445e88cf08a13 0x306c298889f039a 0x1ff22f2c5870a36 0x15ec2f2819d0452)) (q (w 0x161c28d803b05be 0x5442ed8a5c833b 0xb7c002864b06c6 0xb822f2c575051e) (w 0xb7c00282e5055a 0x8a42f88b48855b 0x62466d86a68bcf 0x1a063ed838a8be3))) (q (q (w 0x59a341c45113f5 0x25fc2d888510a46 0x15362a689a68a47 0x5da0fcc1f913d9) (w 0x163a343c09d06fa 0x1a1c2c7c477141a 0x163a343c0e1025e 0x163e33681331322)) (q (w 0x1a6639988b50559 0x1d6234ec1b11061 0x25fc3a682e5197a 0x1cdc39c897d1326) (w 0x197416f80050716 0x3f45f846a786c6 0xd8c6b38a928d93 0x3654364c6c90dbf))))) (q (q (q (q (w 0x202c19e888e8dcb 0x1d044bf89551112 0x7f2378c7d10f92 0x155e2ab84350142) (w 0x2044379c33d1465 0x19741b18acd0de2 0x174425984d50de3 0x1c6e0098d748e2b)) (q (w 0x62398ccb11129 0xd1c0fc473f8d06 0x7e600b8a0d069a 0xd1e5d686291829) (w 0x269a383c707056d 0x7ca3acc46f05a2 0x1144114846905a2 0xf240308d59109a))) (q (q (w 0x334516851b07b2 0x1ac456a87590d6a 0x95c0f9475b8b0e 0x2b5423482d10596) (w 0x1974379880883e7 0x95c07e86de84af 0x64c36442578cd2 0x9641508257031e)) (q (w 0x5f40f9862908c6 0x109c2e881d50a2a 0x2aa419083e902f6 0x4943ad82791b66) (w 0x15435886ab00e2 0x2b543ac83ab15ca 0xec28d858707b2 0x1ad40668975145a)))) (q (q (q (w 0x1d04340819e83e7 0xc9456683630fa2 0x8a405881d105b6 0x154c66485d109e6) (w 0x15413c805b00c2 0x34092803b0cae 0xed41f084010816 0x2eb423786290c4a)) (q (w 0x19740f986b501d6 0x25d43588071024a 0xcac34e405b801a 0x249c5b5828f153e) (w 0x20443fd880b14a2 0xb7c0028805101e 0x25fc5a184a106c6 0x1f243a087330e12))) (q (q (w 0x93c51f40618fa2 0x67e4bf885111aa 0x23540cf8d5d1121 0xe3439c897f12a6) (w 0x67e1b1865d067a 0x93e402848f1011 0x96628a817d033e 0x220c4838b1f111d)) (q (w 0xd8c4c4848f0e6e 0x96401d427981fa 0xd8c325806084b3 0x189432b8bfc80c3) (w 0x2b342e883a508ce 0x1c409280610cba 0xb2e35a803b0d62 0x138c43a8187033d)))))) (q (q (q (q (q (w 0x1c4092806118c2 0x334006803b0d62 0x21d412782cb0d6a 0x4940308c6109c6) (w 0x3401d86b100e2 0x7cc02d86b5019a 0x154202dc00712ea 0x108c213819f8cae)) (q (w 0xff462c89fe8597 0x2da45dd88ad159a 0x18244c9898912fe 0xe2462d87370e72) (w 0xb7c002838d1b5e 0xb461b1865d0c96 0x5f428a84ff130d 0xc94506825d05a2))) (q (q (w 0x138c13c42d18826 0x14e407e82d104b2 0x1ad406689750076 0x375c494425980e2) (w 0x96444382d19242 0x1c435a89750076 0x1c6c1658325024a 0x290c16d83a50072)) (q (w 0x1894228844f08de 0x2d54076822d0c52 0x1ad4516805b06fe 0x16e00386b103e6) (w 0x16a12cc48f120d 0x8b4432405b8d56 0x1c1a116cb5501da 0xb8421a872f0886)))) (q (q (q (w 0x17442ac81d500b2 0x18413c869109c6 0xf2432e864b06c6 0x61c5dd42cb81fa) (w 0x22443fd86330b62 0x1a9a190c8891b16 0x13a412c864b051e 0xb4407e827909ca)) (q (w 0x197416f832107b3 0x176c1f88db08847 0x1a4400c8811101e 0x18413c82cb067a) (w 0x192c16f800506c6 0xcf440444278cba 0x1cc4213c42708c7 0x1894228844f0846))) (q (q (w 0x20444078d0e8847 0xcac34884e509d2 0xd8c0308279067a 0x2b8c608823b08c6) (w 0xb7c0028325084e 0xf6432e864b0ab6 0x36545eb812087b3 0x14402b80af1582)) (q (w 0x2f242a384e301e6 0x3341ec88750812 0xd1c06880eb0846 0x1c409286590ab6) (w 0x25d435a86b10d56 0xfc42058d4b0076 0xc821ecc3b507ca 0x119c1ec83218e62))))) (q (q (q (q (w 0xdfc1a380eb0846 0x4942ad865d045a 0x1ac4355865900e2 0x28b435a81f300b6) (w 0x1c4ba803b05be 0x11842328de280b7 0xd1e6bd87f483e7 0xb2c19e8acf0a8a)) (q (w 0x641e48d5d00c2 0x3b4049837f08c6 0xb2e03880cd0076 0x7cc1658bc708d5) (w 0x144426884c70cae 0x197419088590a16 0x135403886ab024a 0xb7c4ba86b509a6))) (q (q (w 0x2c7a0f9c3250076 0x134c2278463091e 0x17441a342cb89aa 0x18419e86f1159e) (w 0xdfc23180190792 0x33401d80ed0126 0xb9c39482b680c3 0x10bc0ea80ad05cf)) (q (w 0x189c6c289810426 0x3f416d87150546 0x3401f80330072 0x2eb42358b0b08c6) (w 0x196416580610652 0x134426384b303e6 0x192c28585130a22 0x19741908d5d10b2)))) (q (q (q (w 0x135403886ab024a 0xec16f897509a6 0xb9a01fc3250d6a 0xb6c151898103aa) (w 0x30fc5c48d630cae 0x1b7a030cd5d0076 0x9d409e80a51b2a 0x154c058823103aa)) (q (w 0x2c8c52d8b490426 0x189459682db0cae 0x10bc030846b0c52 0x494325897505be) (w 0x21641bf80130d56 0x18601d80fd0d6a 0x18a4312819f1659 0x2c62278328814b))) (q (q (w 0x28c09ecd951b5d 0x3f438a84350136 0x6418b83c905a2 0x144426884c70966) (w 0x49432e83210a16 0x134c26a80710d56 0x1ad401d82df12ea 0x1a9c40840a3807e)) (q (w 0x2bfc6d784e5030e 0x67e07e864b04f2 0x28432b8d7f1bc5 0xec16f842f0aae) (w 0x67c05b8d6112ea 0xec23580330072 0x21641bf80ed12ea 0x22a46bf40398826))))))))) (q (q (q (q (q (q (q (q (w 0xc8421a802d00c2 0x1c435581250cba 0x3b401d82df12ea 0x1ad442c837f0026) (w 0x10bc0508bd2833f 0x25d401d82df033e 0x1ad442c837f0026 0x156445481fc8143)) (q (w 0x189401d82df014a 0x22a418d813c814b 0x284052842f00c2 0x3f438a80390c4a) (w 0x4c05882d1022e 0xfc051837f01da 0xec16f88590642 0x131c35a89750966))) (q (q (w 0x144c28884d509a2 0x1aac092865d0a16 0x2f8a01cc4d300e2 0xad45a48c330462) (w 0xec16f837f1a16 0x95a01fc5870a36 0xa8404782711b2a 0x2ff42e880550076)) (q (w 0x1b92030c5870a36 0x724298825b015e 0x1740ea8ceb00c2 0x1541e4884d0866) (w 0x10ac01f817b17fa 0x94450284611ab2 0x49401c851b0b0e 0xb7c35585110a26)))) (q (q (q (w 0x131c35a89750076 0x134c03884d509a2 0xfe00c88988073 0xe6003803900b5) (w 0x2b2415640558c36 0xcec34c87c280b7 0x36f42f286f502a2 0xb7c002864b06c6)) (q (w 0x6c202ec28f0c72 0x179402e87c30e12 0xec51f86ab024a 0xa3c47d890311fe) (w 0x2fd4413405d920e 0x192c27184fb0f9e 0x174078406186c6 0x1364625880680bb))) (q (q (w 0x12cc488845d0b62 0x132c01f408f892a 0x2462050c4d919de 0x7401f40a3892a) (w 0x135c0478070807f 0x296224886e811f 0x172058c8a702a9 0x23c6ea413d892a)) (q (w 0x20a4271845d0322 0x3cc07b8b2907ae 0x28245a187df0e96 0x1cdc39d897d1326) (w 0xb7c0028a190e6a 0xec1b1864b00ea 0x23e1478911122a 0x3407380830161))))) (q (q (q (q (w 0x28427d8c29014a 0x61c0c188071052 0x2464066808f02fa 0x17440a880f0811f) (w 0x3cc41e81d51b52 0x23c1e284f70906 0x244401d83630c96 0x252047c919051e)) (q (w 0x2ca407b84210daa 0x1d2c3ef80a90016 0x282436c8b430362 0x76c0eb897d1326) (w 0x1cd439b873b0e7a 0x1f940c5843d024e 0x2464488828f011e 0x192c1b1813d122a))) (q (q (w 0x1d445786ab024a 0xec16f800500ba 0xe402a85870ab6 0x25d401c8b5d000e) (w 0x123c4874055800e 0x23f204ac4950072 0xe404a80a98c26 0x220c6ae805c812b)) (q (w 0xebc4d3405d92ea 0x5f40ce40b1839a 0xa3c447838f064a 0x5ee01d812506c6) (w 0x3cc41380a514a5 0x9d41708c01056e 0x17442a98b4903aa 0x264c50480610d22)))) (q (q (q (w 0x5ec39b873b12fa 0xd8c351880505d6 0x4942bd864b0cba 0x23ec32c86ab073e) (w 0x220c483828f1216 0xb7c4ba805d0a36 0x1bd441940618076 0x32f40a185d90bea)) (q (w 0x1ce44c9897f0d22 0x1a8c402817b0e6e 0x494325865d06c6 0x240c01d82df000a) (w 0x18d44418907051e 0x184355890b11f6 0x17632c897500ba 0x30cc34d86671691))) (q (q (w 0xdfc36d82b508ae 0xe7c06683d70162 0x2b944ba803b05be 0x8c45a440618a36) (w 0xf9461986670ce6 0x146c1bf8cf1056a 0x5ee01d82df0af6 0x14c41f285e70b9d)) (q (w 0x11e40bd81cd0162 0x15ec1cf8ae500c2 0xec16f851b0d56 0x17c4403406192ea) (w 0x246404787e51222 0xc845288125027a 0xb7c03881250cba 0x1132058c9750076)))))) (q (q (q (q (q (w 0x3445381550106 0x56c167804082f7 0x294200840500fa 0x172c0c7851502f6) (w 0xe7c27d80b10142 0x25d401d82df0d56 0x34030805d0cb2 0x10427d8dba8083)) (q (w 0x1f60668a1b021a 0x1f9441481851221 0xec1b1813d011e 0x23e4ba8b5d024a) (w 0x23c448813d1231 0x15cc444408f92ea 0x23a052cd5d1122 0x29403886ab00fa))) (q (q (w 0x15404a805d00c2 0x1f600389750072 0xe7c42e80411805 0xb7c03880cd011e) (w 0x17403080a50076 0xe403e86ab12ea 0xe604a800700aa 0xe2020c6630ea9)) (q (w 0x153201cc6b50d62 0x2b3202ac5870a36 0xcd45ef405d8e5a 0x1f61938a2e80c3) (w 0x17632e805d167d 0x2eda047c6b5120d 0x2fb426384d11ab2 0x3346cc8a891086)))) (q (q (q (w 0x256227842b0d6a 0x29601c8bef0075 0x294058c6ab0249 0x492052c6b100e2) (w 0x13ec27c87f504d6 0xe401d809509c6 0x616402854b027b 0x3e20cec2251051)) (q (w 0xd8c19b80dd10ce 0x1f0c08c8d26833f 0x219c5b681db9776 0x67c48889190b62) (w 0x197435a833706c6 0x1ac403886370076 0x103a0cfc0b10072 0x9ac41a81f3866e))) (q (q (w 0x13ec27c80d1024a 0x25435a89bd09c6 0xe40c2819f09aa 0x25635880710076) (w 0x4f43a78a3706fd 0x101c2598ae50d6a 0x49428d8637066e 0xe415285870d56)) (q (w 0x9fc6ca413d8076 0x1644426855302fa 0x69c10b820f0432 0xdfc02a84111436) (w 0x1ac401c82a519e2 0x2b5428d8ae50d6a 0x1aac092803b06c6 0x302c3e141858b0e))))) (q (q (q (q (w 0x16bc388867903aa 0x269c02a85310066 0xcdc09e8185038a 0x18dc358803b054a) (w 0x49432e851b0072 0x2b5418385870d56 0xec16f8071012a 0x2943588039057a)) (q (w 0x219a04ac8b300ab 0x19741b18b6b03b6 0xec2d886ab024a 0x24a401c83370c6e) (w 0x154358892d0d6a 0x1a440698026827b 0x19741b185d110ce 0x10c5fe82030c96))) (q (q (w 0x1aac3d08307024a 0x146c2c3895115aa 0x1ad4494813d1242 0xcdc04a84d5146e) (w 0xa9415e82df000a 0x18dc05288090076 0xe43588055125a 0x19e43cf8c3c804f)) (q (w 0x123c01340438c6e 0x1742fb89f880ab 0x3f419b89fd1a22 0x2c402ec65d0c6e) (w 0x1c401380390076 0x276c38740278d62 0xb7c002870d187a 0x1540474039854a)))) (q (q (q (w 0xc140034027804e 0x1564ca8b6a8077 0x13ec4904095920a 0x97c0f240a5905a) (w 0x117c33e40b1809a 0x271c4bf8851058a 0x10744cf41258c6e 0x1e6c25c8d030baa)) (q (w 0x15742d8867d18ca 0x17fc1fa85d4827b 0x86c14b41858bf6 0x26dc11880990cb2) (w 0x8b464188650742 0x13540758b530d06 0x2660c9830511d2 0x24d20cfc65d1469))) (q (q (w 0x30bc2fd8745047a 0x1de43cc8bf91306 0x1ef43df8bff1326 0x191c4aa89990f6e) (w 0x16c42e983830a32 0x324a0edc65d0aba 0x31c20d8bf90e2e 0x174c2ae81db0972)) (q (w 0x241c03883831bca 0x240c46786b50d62 0x240428c86390c8e 0x184c355890d004e) (w 0x2e403840c791f6 0x83e0638cce83fb 0x1ad448386b103f9 0x22e41078305000e))))))) (q (q (q (q (q (q (w 0x240406388ff14ca 0x31e355890d004e 0x9c48080b9011d 0xc0c45c8305000e) (w 0x23e07886ab121a 0x2644028b1f0725 0x1f443a081270fc6 0x174c4298acd06c6)) (q (w 0x9c48086b5120e 0x31c35880710cba 0x35e204cc6ab121a 0x2d9c02887c90502) (w 0x7bc1ab82f91306 0x28fc3da86330376 0x29943a982b111fe 0x240447480991172))) (q (q (w 0x241c355890d004e 0x23c35880710d6a 0xafc0ca408f818e 0x8f4143861d0d9e) (w 0x11d43e187bd036a 0x23540e9822f0782 0x14641c18de5012a 0x29944ea88ff0ab6)) (q (w 0x240c467805d1172 0x9c48085d30c8e 0x17619b86370cba 0x29944138a3f0f39) (w 0x2e447e88b90396 0x2404047800700ba 0x197435a8907004e 0x243406386b100e2)))) (q (q (q (w 0x15744ef405d8d56 0x135451b408f8a32 0x25fc09b81248133 0x26a44c140c78b62) (w 0x11fa092c3690ec6 0x1f7209bc457020e 0x1f4a0dac8c7046a 0xd8c51741fd830e)) (q (w 0xf04683420f854a 0x35fc050815a8427 0x358405b809d013e 0x20c0c6803d0066) (w 0x85e3e6802c807b 0x119a10cc3190ce5 0x2d9210dc66b1ab2 0x3564613422d8aba))) (q (q (w 0x94659680068463 0x95e2da8ce30a4d 0x96e05a802d00f5 0xd8c3d88ce90f4d) (w 0x2ddc003426b8c96 0x9fe075800684f3 0xa5e33a8731066e 0x1adc2e980271115)) (q (w 0x1b1a15bc8971122 0x298400342bf8c6e 0xad615a80068597 0x229a167ca59000d) (w 0x5d40bc8dd1012e 0x3ac21842d18eda 0xb9e1228afa81d7 0xbae0c380d71aa1))))) (q (q (q (q (w 0xb32182c4491a9d 0xb32183c4fb0d62 0x145418286b1099e 0x5040c88d49060e) (w 0xc161a68006859b 0x1a0e3c1c7000d 0xb5400341bd837a 0xb6616c800685ab)) (q (w 0x1a183c96b000d 0xb5c003431992da 0xc06180800685af 0x1a16dc2db000d) (w 0x39c00342dd85ba 0x386070800681cf 0x1a072c0e5000d 0x70400340ed81da))) (q (q (w 0xbfe17f80068383 0x1a158c2b1000d 0x70c00342b38566 0x7260e480068387) (w 0xc320e6c1cd000d 0xaf4184430d857a 0xc6e1a880068613 0x1a190c34f000d)) (q (w 0x297c0034347948a 0xd3e3618006869b 0x1a1a8c9c9000d 0x292c003438f941a) (w 0x32e15e80ca873f 0x1a1d7cad9000d 0x299c00343c9940e 0xf96582800687b3)))) (q (q (q (w 0x1a1f8caf1000d 0x33c00343f595da 0x10164408006819f 0x1a203cb7b000d) (w 0x2164003440f96e2 0x10765dc80068823 0x1a210cbcb000d 0x2cbc00341bb8376)) (q (w 0xe061c080068847 0x1a213ca03000d 0x30ac003443196aa 0x10f650a80068867) (w 0x1a228c8e3000d 0x1da4003445d9782 0x1186462800688bf 0x1a232caf3000d))) (q (q (w 0x332c003447588ee 0x11e615e8cb488ef 0x1a250c9b3000d 0x26e400344d79972) (w 0x14c6684800689e7 0x1a2a2cb7f000d 0x239c003454798fa 0x15366f080068a97)) (q (w 0x367a2abc2bd1a5d 0x28b40034559857a 0x161e4da80068af7 0x137a2c8c2bd1bd1) (w 0x131400344df857a 0x4ee09d8006898b 0x3ba2dac5cb000d 0x365c00340ef857a)))))) (q (q (q (q (q (w 0x30e0618006857b 0x1a2e5c8ed000d 0x2f1400343ff87fe 0x179643280068b9f) (w 0x1a251c4a3000d 0x23cc00345e79502 0x17fe34380068bef 0x1a2c7c58f000d)) (q (w 0x2d4c00341f983f2 0x1e07580068c27 0x3ae48d80271225 0x25bc30ec41f0ea9) (w 0x1e82313c65d0d22 0x1e42333c10b020a 0x1ac41a4466981b6 0x2de4468466b925a))) (q (q (w 0x1bec2fd88ab061e 0x1e643d4897f0f56 0x264c5f489a10f5e 0x18fc32a89410f4e) (w 0x3642187c65d0c5a 0x4c69445fb8c62 0xafc39c46738032 0xea42d34681967a)) (q (w 0x25fc3cd8d030dba 0x2ab423a43a98b62 0x13cc2a34683871e 0xb143cf813c8d0f) (w 0x74c0d986150c16 0x157406387950f02 0x114023413d866e 0x1c3c02586ff0242)))) (q (q (q (w 0xb144bb8d330c1e 0x10c53587c30d9e 0x16c41c88287027a 0x74c0d9851901ba) (w 0x31c3c086e10e72 0x27da021c3370aba 0x1aa44b040458c16 0x11e449828f131a)) (q (w 0x2c5c05e8b4f1b75 0x2bdc27c844f18e2 0x11e023895a817b 0x322c2598b310e05) (w 0x2c8c0c7890902b6 0xc941478407034e 0x2d1419e8813066e 0x256c49c85b11126))) (q (q (w 0x4f6195840c818f 0x6ce1a081b303a5 0x1820e9c1dd1455 0x25fc1e5406186c2) (w 0x2b2a1a0c637138e 0x3cc48481210176 0x32546a9892b15ee 0x263437084590516)) (q (w 0x35c1a08739071a 0x23bc38e85a5030e 0xcd44cd865d12c6 0x2ee30a8d011236) (w 0x258c05d86ad12b5 0x153c01840bb8cba 0x11f45ba8549079e 0xd242278af71386))))) (q (q (q (q (w 0x1b7416f84130612 0x256c023828b044e 0xa041ab86a50d5a 0x1ce41c6898d04c2) (w 0x196c0c380d70682 0x12fc330865f0b4a 0x1404680891b11de 0x19744b180bb106e)) (q (w 0x266c36787c30cfa 0x30a2018c3350c2a 0x209c47d88f90e9e 0x1ab40668c190ea2) (w 0x243424c816309f2 0x1d3c46c40478932 0x2c9447d88f9149a 0x33460c8b210ea2))) (q (q (w 0x12640b183570d5a 0x11c0ae8061121a 0x18dc01886550932 0x1ce40c3838d0f52) (w 0x197430580d70682 0xc619a86151a02 0x11e4b182ed106d 0x3762030c65d1891)) (q (w 0x268448b80bb896e 0x12fc56d422795b6 0xdfa113c33d044e 0xa40db4309825e) (w 0x25fc59885a716e6 0x72c46541b78b62 0xf2e48e8839125a 0x31a462a83d71ab1)))) (q (q (q (w 0x18fc65e440d889e 0x7a60f4815a8827 0x103a22cc44b04b5 0x9fc27085cd0c42) (w 0x185451944e18636 0x15261b1864b18b6 0x348a03fc36300fd 0x10ec4c98ac50cca)) (q (w 0x1dd4143828b0872 0x18e4306889b0272 0x15843238519074e 0x31bc53541398ba6) (w 0xbe417d82b106ae 0x19741c18af503aa 0xbee2d886470ba6 0x11202ac0551305))) (q (q (w 0xe9e3e28615186e 0x1e14022443986c6 0x28842e9872f0f8a 0x7744df443b86c6) (w 0x18642eb81948a9f 0xb0416281a9035a 0x5860b08120832b 0x1a022d3c05f1b35)) (q (w 0x76468645cd866e 0x1f0c2a186cf03be 0x197415f867b0f02 0x7661a186370ba6) (w 0x77e1c781c7080d 0xd0e27384ed0981 0xb6a260c4991105 0x18c462141c7838e)))))))) (q (q (q (q (q (q (w 0x130435888928a87 0x130430088928c1b 0x222414b80548c03 0x207410d8b0b06d2) (w 0x222c27d84f709e2 0x180444a844f004e 0x224c30686b51122 0x72c43e421b8982)) (q (w 0x1cc40928a33103a 0x86c42184d50ff6 0x197435a8891056e 0x183444a86010d16) (w 0x224c013888b107e 0x1f0c51d421b8982 0x18dc32e86cf0a52 0xade26a8612852f))) (q (q (w 0x79210dc21b0a49 0x7241a6404d809a 0xc9e1938d4c8393 0xa2c1ba865b15f9) (w 0x8ee11d81430b72 0x56a1bac3671911 0x283a260c08301ce 0x11541e7423d847a)) (q (w 0x107c3c445259572 0x2fe2294c78b0b5a 0x1a4436586110e8e 0x1122d6c6470cca) (w 0x18063238b7904be 0xfa601383e90a49 0x2212306c9d90eb9 0x86e441821b092a)))) (q (q (q (w 0x12650e8049131d 0x68a007c00f1b59 0x328a0d1c4c90196 0x2272264c89d004e) (w 0x1e34499461389e2 0x1ac449546399206 0x199624784990cc3 0x198618e8d430cc1)) (q (w 0xbd20ccc19901a9 0x2a1234cc2b109e6 0x16fa34dcb6b132a 0x2b122dfc11103ea) (w 0x174c4ec8993008a 0x1a8e01787048d3b 0x19ea353c99d0435 0xa1c02642e985d2))) (q (q (w 0x86a361c53f0a7a 0x18b43eb44d789ae 0x65439383bc8d8f 0x186415382a9035a) (w 0x15bc16282c10c1e 0x14c286814e832b 0x2a9417c848300b2 0xac456186b50222)) (q (w 0x35c2a1414f8602 0x33dc2aa43bd854a 0x1a74380450d8aa6 0x129408d87868aa7) (w 0x1cdc38080451432 0xa3c2e9869d0a9e 0x248c32789290ad2 0x12961018363004e))))) (q (q (q (q (w 0x1a422aac1c310d5 0x70c10d42c98592 0x182430a8a108387 0x1b261c68c5b0e72) (w 0x86a311c62305ad 0x18cc49c46d58336 0x25fc1748c3c8db3 0x1322174c637138e)) (q (w 0x88c10d44c99b6a 0x1b6e36789b08447 0xcdc22fc1bd08bd 0x25c67c46df864a) (w 0x187a372c17902ea 0x1bc6566861f883e 0x102379c6150f9e 0x1a4c4c7404187ee))) (q (q (w 0x9c49143f78c96 0x159c2be89448d27 0xbd40f5838e8dff 0x1c1e17f82b11936) (w 0x308a386c9930c4d 0x1c4615882511152 0x82405a84430e7d 0x9cc257811c8413)) (q (w 0x5544c388dd0452 0x540558449000e 0x62055c27f09aa 0x9cc21a811d0cda) (w 0x22446e86ad0542 0x82405580af010e 0x185c0f440ab84fe 0x4761158305010e)))) (q (q (q (w 0x5564148489106d 0x5e4230809d192d 0x1fd45e6850106f6 0x5f415882df03fa) (w 0x7a60c381830d16 0xa3c3848aa1104d 0x18b432a88350f62 0x190435488390d5a)) (q (w 0xde416588370ada 0x20bc10d81d50402 0x16d2104c2b1164e 0x2d1a115c15b0d5a) (w 0x2cc14e85b5129a 0x2be0438305015e 0x20ac057842f0905 0x19cc41484430912))) (q (q (w 0x8ac26584d909aa 0x20dc18280870d3e 0xbf418089cb06e6 0x36540be820905f2) (w 0xac40f48b271036 0x13540ce40af8306 0x12245a7882a8413 0x4fc25686ab106e)) (q (w 0x1c0ac88290956 0xde418280870412 0x2c9c40d89cb06e6 0x284a09fc0150562) (w 0x20a4244882b09f2 0x14c02c88370156 0x4fc17e82cb0b4e 0x2c9c6ca881b015e)))))) (q (q (q (q (w 0x7a40c1817d0562 0xc1c0708824815f 0xbe41f284f303de 0xbfc23089a51a7e) (w 0x60c15881e9015e 0x7ac22f8474815f 0xbfc3838c9b05ea 0xdfa09fc37b0562)) (q (w 0x12243f241e98d5a 0xd22104c7e70fde 0x8ae057810f0602 0x5340b5845d0411) (w 0x188c0bb84051712 0x9dc35586210b9e 0x1d9c611843314da 0x7a4073822b05ea))) (q (q (w 0x43c0858105027e 0x2bc158850106f6 0x34e209fc17d0316 0x13ac63a867309fa) (w 0x20946e680c50192 0x2ac0aa40c59556 0x169c02b80510376 0x20ac40d82b1018a)) (q (w 0xc7c1a688368193 0x21c41480ad0912 0x272c1b980ab060a 0x32402b805f00a2) (w 0x15e415881b018a 0x20a424486ab106d 0x7ac34c40ab89aa 0x1224414827f083a)))) (q (q (q (w 0x15c17f86ab106e 0x206c158882b0156 0x15c13c819c80af 0x60c057813f1b2a) (w 0x1aac6ab405782fa 0x15c3fa810f1012 0x15e0c18187015e 0x178c1338a9f1009)) (q (w 0x8ec632852d0832 0x1ebc384897f0f32 0x16c414787b10f52 0x18b43218d130d4e) (w 0x202c40a88091022 0x1a2c0c3880f1026 0x1ab406680c30a72 0x86c01386a90a02))) (w 0x2ae02b837b0a8e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,544757999005658408721193205812),(5,1769950938648330244),(7,100066162565253),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,55314223014629288371585052),(18,10773348923201055662093),(19,2040039),(21,128450877253388956818538501),(22,7674638256168252850309),(24,9150148078140572213277),(26,66800826099900788803485832),(28,422001312795394800300169552841032769847337),(29,136901614182452),(30,594274090268376349869337616517),(31,131956026753228),(32,21103989439369757241511498303222071326),(33,170160459558582872646378147664422525796384),(34,13208422760010325221414),(35,5152346105344007452123732333994004),(36,11437512784544503603207),(37,108203214755541699262603271),(38,262464748901864310168371920935),(42,38388006967746293205024828),(43,1148544361098018849),(45,65969227129989470451501852709714468868),(46,16711491656),(48,519972560685220443149892958278675641761823),(56,16913473660),(57,13577312605488242360361),(62,35061136430830904479580180),(63,4685981958111746252841),(64,1207024624592855044),(69,7563885733033251340421),(70,139649050722388),(71,37783101291044113199169589),(72,1031442526463230085),(73,8191322759755786788996),(74,38388006967746293205286972),(76,14295474323),(80,131956228079773),(81,131955623329865),(82,1026943317298561054),(83,113260906021007),(84,14363033672),(85,77076917031142311028228129),(88,262464748901864311817639362599),(92,4686036006804967055413),(93,1416267479735343670697308123708081345682194461),(94,1148557007630540962),(95,9408879910273146044591),(96,72544072541029185182908548),(97,127008962437172),(99,5030631861839441787867212268109885),(101,100067571884085),(102,1966243),(103,968361341596360756),(106,13208440776058035019846),(108,1261054626854256648),(111,1387155418031472669),(112,86321663205428),(113,1080981019094589574),(114,117107988783156),(115,86321663090740),(117,116556286443604),(118,117107988668468),(119,85771907293237),(120,2039932),(124,16107044949),(127,1396163717401862163),(128,1711436585126035509),(137,77078282306397989200248994),(142,428375616455404435738861903924),(145,63477898356985088577031112086896042078),(146,4686036006804967096351),(147,1441221707330674705),(148,3137893),(149,122060489285767),(150,1270082716897075218),(155,122060220391571),(156,21103786612797840941451959653362057278),(157,9335083923479846879284),(158,1842040974185308206),(161,14020088513050675388461),(165,4888610422728648514998616997470353),(167,2832533597177719173775392387827402017908777012),(168,2576175540341064627155385100779568),(176,84627131806909561951125512),(177,1753209),(178,8043739796118229385349),(179,126035128889807458127020068),(180,14227791956),(181,48060594305461619596001413),(182,1387177408398270484),(185,8080390062947265814670),(189,39881302521181483182598833949612605573),(194,500914421643819640010615308132436888911916),(196,1441220607818833937),(202,32704533607949322257717609316852706240407930216468),(203,139102651064468),(204,38387896287281850947977286),(205,136904567095465),(206,14228373534),(207,4686036004052832485408),(209,9335070435223771988021),(210,136349240836228),(216,10920940921525859852293),(217,4612194981816908029997),(218,11806997171149904248886),(219,38091780377421361216578730962790555272452992466973),(220,10773348923201055662084),(221,1121500773101920308),(222,95119098552372),(223,12214526006),(224,92919806599220),(225,125905154768936),(227,6936777507566152359988),(228,9187509976388399898676),(229,118211795673247),(230,125905155432500),(231,16107864176),(232,1026915284316102788),(233,314474552710793190325012996128),(236,95044101763244070989860468178763065620455105371545620),(237,21104030021522241120936937458699518024),(239,5030468437131526111485522659549236),(242,262460819745340580137078677510),(243,262474118076930293647676858374),(249,4686036006801745813524),(252,631419243840446822990715346996),(254,10470162465),(255,1032506372676056076587421311017),(256,1035923583082487942),(258,7727890247903465320234632484626505),(259,136904768413748),(260,1117010369560313872),(262,933442456770242035414397665302),(263,38387674687635794681921556),(264,121509860581509),(265,172882219891467661308025218158220500336679),(266,169330495414325),(267,596749969941091719748711989381),(268,1144052860663316669),(269,1376296),(273,8560118003803140194344),(274,10603896862),(275,172884214037704915515960771081949860315165),(278,13134644792563942072388),(279,38388006967746293205008432),(280,8449599697538193727694),(281,14228414585),(282,175929444237329),(283,38388006967746290587762736),(284,102266259734690),(285,517290347380196713870463967391318759243821),(286,93091568025197764837515309),(291,111225344864159680141066285),(294,105016045478050),(295,14362574876),(296,846777896961876020),(297,1085494519158989007),(299,7464808182514804135206361469042733),(300,16107044951),(301,62870636630567370907304070),(306,125358553669749),(308,70622499146272975151635090492348579887),(309,1697926885889466390),(312,594274089346039146732810502280),(316,118211795460148),(318,8560329705974398378119),(319,117108525670452),(321,1441221702901375008),(322,38387453479833145385943057),(328,13171538280711226884156),(330,277330607474187983474303238160),(331,51344007512731205387563696612996251701),(342,6287839163020111044943508718927876),(343,14646976032994075500562),(344,12282388532),(345,12550823988),(346,12013690932),(347,117112082505780),(349,15436669071),(350,8449568153646620778548),(351,15385147558008749203476),(352,1387141674136010772),(353,572025879400980511),(356,2576168112700828914875934930763838),(357,1121500773102043188),(358,9335007351839747350612),(359,1121499673590276148),(360,594278321250454555242496442513),(361,17046683735),(362,846777896962129972),(363,846777896961998900),(364,828760198978109492),(365,846774597487591476),(366,846777896022474804),(368,1396149973036613654),(369,11437512784544772055078),(371,911162256773433676025727131685),(372,1032506375812097156255091974197),(373,1441321209106374685),(374,38387674840760930791579668),(375,954848891298807869),(381,3732416498465690078742306402132069),(383,101717107875892),(384,136901614297140),(386,103915459944500),(387,828757449729155124),(388,8855153314043402436740),(389,136351858475049),(390,136351858360373),(391,2576175541247758991868556340953154),(393,118211594150038),(394,16644751480),(395,122060220833927),(396,855785096552300596),(397,139100905775156),(398,14362288214),(400,139100905906228),(401,38387674687635794682052628),(403,1387172460864380948),(404,69823878793456175839592596),(408,17046683769),(412,138552693194873),(415,11363433064927097757716),(416,15385147566804842225684),(417,2576128491667510333048886973947932),(418,9187564042126802657476),(419,846777897297674292),(420,2031830),(421,5131994375935777747448446611333268),(422,1121499673590530100),(423,6789226065278165745716),(424,9334881264244320411700),(425,1842008532686258180),(429,1751958533391613983),(434,1567320846287667228),(437,1080982120351064196),(439,500944830249556484759200505876703185543176),(440,860288145685758111),(442,1720444884227964975),(447,131951194325124),(448,628948804001927862462910095412),(449,13245334270803194994789),(452,4612217475622701891606),(455,851275997957562420),(457,175926021685277),(458,8486502191235264528518),(459,13208440776058102145091),(460,4686036011203080773682),(461,9408663734191356371094),(462,887298196832829572),(463,1121496923536261172),(464,950348591616016516),(465,32702415028987521927355516848328005818250493804588),(467,38387453524891682654838822),(468,4649875533854591027643909413584288548213080108),(470,9408879927314166833284),(471,846777894210412596),(473,12214509622),(474,125358017388676),(476,108203214796074095909396553),(478,1387175209375014941),(481,12027664488512367419398),(483,15237582629114559127646),(484,1139514621251829812),(485,9297717506788045537310),(486,101717040758837),(487,126457663250566),(491,14698602646),(492,9371774752391269875764),(493,1072091741612741830889848610857),(494,139102516822212),(495,15053020595190753755202),(497,923326993851793540),(499,932334193106534532),(500,16711901399),(501,569519521387291336055482212502),(502,986377388634980484),(503,9335034404227326812244),(504,828762948495392820),(505,37783433336941040001228877),(506,8449437545956878884916),(507,38387896201690914952224790),(508,14020088513050675093573),(509,3969690555134157295794631275832246199942234148),(511,828762947891413044),(513,1044961022799651021),(515,9150431829659867054132),(516,1040449725516734599),(518,1139536614236266646),(519,564567156693471044645457993780),(520,125358620958772),(521,115457101795697490987040815),(523,13577312602189103489072),(524,13577312604388730724400),(526,64382089098034530724585524),(528,959348643239198748),(529,4624934140076169104380334099824692),(530,138552828133500),(531,8449437548707335872564),(532,8117499742019411763350),(533,127008023134415),(536,990909030103818292),(540,4685968447862754172966),(541,38387564205356124442370086),(542,828762947757178932),(546,72845418376549429549342860),(552,7859209280796557885492),(553,14362312776),(554,14698602631),(556,72844274642388061598630022),(561,963856090553565245),(562,626473526762809309505466318900),(571,57732997090154069860974644),(572,1080925488924762133),(573,62870636594538024132509831),(576,35061136435335603819905044),(578,9335178530960543686844),(579,16643711061),(589,8523395679379461947524),(590,1040449725718257799),(592,846777895552704564),(593,7822090597270244720668),(594,616566683009074722633301696550),(595,995397782834733202),(596,69823915677937124003561619),(608,66497856775238581174181940),(609,86871887847452),(610,828762946817654836),(612,69219046912735840792674406),(614,66196547783641049131622548),(615,1139531116677685405),(619,1031427681042202664),(622,14228070484),(623,7859236321088033054773),(624,76473413554718499652476980),(641,69219231389185426411004063),(642,1148538315798208669),(644,1860056473280561207),(646,77077581330138584218648710),(651,1052319159539291687197358874665),(654,15053034108739421585474),(657,1032506373524700886170258415676),(658,126458535796942),(660,34894767849227302456351526789156392205895061585964),(661,107599010140684363212816420),(662,13577366650333441073193),(664,1139527816062410804),(672,122060220711091),(673,11363739314100409442324),(674,1139511871331786804),(675,1040435979809529908),(676,38387453326706908757991446),(677,66498779337645338905329716),(678,959367886638841884),(679,38387896273771601955577897),(681,89767428088344877858275366),(682,75264081708555524902273076),(683,702644564997996597),(684,9335020892325376311349),(693,126459139006569),(701,120960574447668),(705,10921017467326362361892),(707,959370087072161844),(709,15680241409546407714854),(711,347126400220972720893749396340695752646708),(712,68916630976850957016530997),(715,11806479219254102499369),(721,7181353014),(724,7727890247903576009709022910128169),(725,968391031832961181),(726,34897343597547565584627032955580259486736526458924),(729,279807395833728110513388732462),(730,1080950232232017972),(735,7932924208295196221575),(736,15200626083974682902569),(738,1736825),(740,15302557796),(741,9334773163559008436276),(742,37783101241478125596180500),(746,279808000370424893023302664236),(747,886400735609443500039457857577),(752,21104030033901339282340340698035241020),(753,311994441502579288907440308268),(754,950360687451996212),(755,66498779134963013769019444),(756,8892375605650314879142),(759,136353804877944),(760,4612194980715517157393),(763,1085494519158644788),(765,38387859353233814460817437),(767,5172564143276018035603335202086964),(768,945894393560854487196821233711),(771,13134969046239419998249),(774,68625898509699940230862837066196910183),(777,9150589481488167305336),(781,1736791),(782,274854728760860953956114251806),(783,33854018585813373099032620),(785,1130506872912248884),(787,519972560685220444057103921903401056059422),(796,1603406818850963541),(808,1657456612388724777),(816,16980295766),(818,16980295753),(819,7896030709700805820502),(820,11363716796102272688133),(821,14362312790),(824,1017933926738911410),(830,1711436585126035516),(831,7932987261437885997188),(832,309519165370220336678976094228),(833,42373604926609097886983108837594243124),(834,7261734054629726861080875672330310),(835,631419242253896213419093295156),(839,7748194942240954539450896461873196),(841,136903559790678),(842,1720444884026638398),(843,4685968442362444513312),(845,38388006967745192753856543),(846,124826276857169123924754470),(848,1117014217918627960),(849,968391031027474565),(851,13872708216894578933873),(855,8523395679382683246727),(860,1751958533056086060),(861,1787965337157812228),(862,4503148070659668846165739286274198),(863,1823994134176776196),(864,3318039),(865,32702415033071574984971967466806770913572894900264),(866,10469679132),(867,37783396506504934216425501),(868,309520677117799676372635090966),(869,1769972931565568044),(870,3514653),(871,3547445),(872,118211795460244),(873,3318029),(874,136904567095336),(875,940927521831035346569444827156),(876,1117018060303040629),(877,15975425333627510358036),(878,262470492037476332793191841836),(879,824253850907025469),(881,3449113),(882,41210571034729980558852987841370161272),(883,3514649),(884,3547417),(885,59488916131983744046680402108340305926),(886,3318043),(887,1387177408263913501),(888,63473212966840619965446290012455157804),(889,63473212942078795389283487209023193132),(890,4686036008454570074160),(892,3252517),(893,933445177517486532621052477519),(895,1117019159009239113),(898,118211795779732),(900,3547433),(901,14942340130748496445506),(902,562167574183416813526562373224940314279966),(903,1783483730447679532),(904,5111736729969057879526273090363444),(905,1819512527466643500),(907,3252551),(908,2576128490155799620174094440710188),(911,67102393593621030745907342),(912,17046683733),(914,15790975927630359339028),(921,3547447),(922,31434358922440823179313160),(928,3547457),(929,14093884498194169970750),(930,3318087),(932,3318109),(934,1396180210076278806),(936,131956831363177),(938,262472003637517751443241058334),(939,14610298737421724516418),(942,59487456038678643604649163526769541223),(945,175930383761439),(946,9408969982263881269300),(949,80273342496881),(950,932349587141869713),(952,954843394345042004),(953,108203546837467422681391177),(955,3416421),(956,3449189),(961,3449191),(963,13245334266954702577686),(964,1720444884563640379),(971,122060220833815),(972,3481969),(976,963850593599782998),(978,118211594518663),(981,314474553374993101358751350844),(982,38388006967746290453504048),(985,657604719426961424),(989,38388006967746293204910118),(995,38388006967746293205008422),(998,1085469776657268881),(1008,36574359997418663395590176),(1019,4464580473187998277652),(1025,549700692145365843257385468049),(1039,8449599695888791535749),(1042,711649014467035166),(1056,36574359943347429515198493),(1057,999920077985456290),(1058,38387859407305049414828063),(1060,124826276857168573095288894),(1061,38387859407305048609521695),(1063,314474553190377011044069670941),(1066,4612208498112744235040),(1067,14362632313),(1069,549710363957796167558068674705),(1071,125352446599209),(1072,11363937525265336819765),(1073,1126026365982359730),(1078,15385147558008749203492),(1083,124826276857169123924820030),(1085,999916229224538257),(1087,96723437479030160015982640),(1095,1441214007326769193),(1101,314471832996706020120186093616),(1102,1117012568181407864),(1104,886400735498763035597200941135),(1105,4612235513110284541984),(1106,38387564200851427920756767),(1108,138551150108828),(1111,117661971955785),(1112,72845455256526777952116878),(1113,14363033686),(1129,125358553464919),(1130,14020088513050473963580),(1144,1116972980930379896),(1146,36574359997418663529906208),(1148,131956697145449),(1154,14093884498193834369118),(1163,4686036011203080994878),(1171,1441220607819104301),(1178,1819524075560099884),(1181,77076954059738447336317061),(1187,15301640279),(1192,1031445275242373253),(1194,14020097521898996146268),(1196,59486685227873450670415155984895361087),(1198,285857938298936282707408083334315654616395251412582444),(1203,1441184869798633501),(1204,626473226892776360600414953525),(1208,116558702518300),(1209,11843372709052802367539),(1212,1387155418501275701),(1213,18112881625602677411431079099358388268),(1214,3383607),(1215,3416445),(1217,14093884498193834369086),(1220,1860056471401062422),(1221,17047388286),(1222,175930249445405),(1223,11437512784544503603222),(1224,9408965504507206557855),(1225,3383679),(1227,572025877991653407),(1229,1387177408264028189),(1230,13872514559911377379369),(1232,4686036011203483729982),(1233,3121473),(1238,2629943),(1239,4685720720192743718944),(1245,14363033721),(1246,120960709206164),(1248,139102516387987),(1249,140202162667655),(1251,3416373),(1253,1148522920622260386),(1254,4686035992507624718367),(1255,314474553374993101358751350876),(1256,3449209),(1259,125352446664809),(1260,3383655),(1262,1130524467044843668),(1264,38388006967746290587664416),(1265,4685743240939793858592),(1267,11400650854583918886972),(1268,309521886338902304169849552916),(1271,117112081784853),(1272,38388006981251042021474335),(1274,257509664014224383754369138696),(1280,15532901661179784798246),(1284,3449129),(1285,959382182504931349),(1291,15301640277),(1292,1441221703438303264),(1293,127008022716563),(1295,62871706505693199774892168),(1296,1396185707164639270),(1297,75262384554053699334561942),(1298,8191322758108935544991),(1299,121510330744904),(1300,990910129414660256),(1303,35061136435334504106950676),(1305,4686022494353931821085),(1306,4612235516959112167456),(1308,2576128491667288936085707345477676),(1310,7748766872050815147554488925798470),(1312,1026920776303419446),(1315,628949710696143916159818317878),(1316,131956831232041),(1322,119860794368133),(1323,1022438075987951764),(1329,1396185707164516383),(1330,136904567087273),(1332,8560320698775009263749),(1336,62870636653085369849487502),(1337,8892118861433455886476),(1338,1026920778719633462),(1339,855785096552194183),(1340,11363685274753373151252),(1341,6247526915925048467655973241528370),(1342,1126024165952250003),(1343,1148548761762881695),(1345,1144035815682195484),(1347,15435874389),(1348,122060220833942),(1349,15436775526),(1352,116560446955574),(1353,2287643989510319243286),(1354,139652204838985),(1355,990910129481449631),(1357,1026937271394050132),(1358,139652339056713),(1361,14228570166),(1365,117658348609669),(1367,287236245327382478658266857508),(1368,3121509),(1371,1387137825576951828),(1372,14698602694),(1374,9150553435095270719608),(1375,1144050653183565944),(1378,14093884496544566927422),(1379,1819512527466668073),(1381,1787969188669833225),(1382,1720444884832075831),(1384,262463237855265752722788368388),(1390,126451958226985),(1391,8855473099851636269140),(1392,8560320698771720708229),(1395,8523224525002509566087),(1402,108203214782563847118823462),(1403,140202162692246),(1407,131951059410985),(1409,138553766912117),(1411,66497856797758229383905413),(1412,1080961229026295973),(1413,8412697199442405212308),(1414,14020097521899197399100),(1415,421967749342159459622661963987299036446724),(1417,116558702747783),(1418,1080990362929848399),(1419,139102516822164),(1421,1135007172124975158),(1422,1135033560404377661),(1423,138548934672445),(1424,131949516365865),(1426,100066161918015),(1433,3136225748696426758176),(1437,115463853326544816277217311),(1438,1441214007192395808),(1439,1396185707164639254),(1440,14093884489945752133694),(1441,1396180759832092691),(1442,1117018059497611305),(1445,1026918033095172228),(1446,89464975227449398050234376),(1447,122060220809351),(1448,108203214782563847118413862),(1453,122060220588179),(1455,6383334645262242160775),(1456,16644735049),(1459,38388006967746293205024816),(1461,14020097521898996146236),(1463,120960574963733),(1466,9150553421901131186296),(1468,14093884496544902029359),(1472,107598678076773038438522948),(1473,990910129817288852),(1474,1441221708136013856),(1475,116558701961237),(1477,1441220604194979871),(1479,7932955736241568268447),(1480,118207567093831),(1486,1148548762098712766),(1487,74961592138865116760277112),(1489,1400652473152299037),(1490,11843381719552337100862),(1491,8486470663288355209350),(1492,7261652348470038079608838326902822),(1494,1026937827122905220),(1495,35665525535645875176710166),(1496,38388006981251042021662752),(1498,8191322758107861598354),(1501,37783433390988081404280864),(1505,1896033036785582088),(1508,1040449725516660871),(1517,15436906723),(1518,226503556464672),(1520,257522660298858163390787092488),(1522,14020088513050675290157),(1525,72845455265533977341075596),(1527,572025875844210717),(1531,130307430326404),(1532,59489565169092874325779411905010057288),(1533,1396172513025081391),(1534,1071984270166999175),(1536,170427993604127),(1539,1819512527802261548),(1540,2576175539736601708340871393149008),(1543,14093884491596093440062),(1545,14020088509751603200059),(1550,118211795796118),(1555,120960709206212),(1556,8523395679379462021252),(1558,968391031162069127),(1560,1387164214124453908),(1561,1126026915805282482),(1562,11437445230550092947487),(1564,563012082606710825),(1565,120960574963845),(1566,11363757332347545362452),(1568,107598198429891477224464425),(1570,1441182120549810207),(1571,7637807826662960914582),(1573,4612194984565083021341),(1574,881448370804924729788666781701),(1576,138003609215111),(1577,1607818055877165076),(1579,117112082899092),(1581,35665599345142918205931542),(1584,1720444885033271351),(1585,108203030288100962167349295),(1586,1711436585663037499),(1587,4686017994055792066591),(1588,139102651064516),(1592,139102651064453),(1593,1441221703773904944),(1595,175930383663135),(1596,8191322743814277611670),(1599,1387137825308483604),(1600,2150190453584401461496005454520324),(1602,1693419988264484965),(1605,10920940906132697063460),(1606,126457663250599),(1612,3991994022093203360272889059534160422334963716),(1614,15089733919010300411908),(1622,1144034166146474110),(1623,122113314206249756928679968),(1627,626464157218677831915835392145),(1630,115457101795695841719599151),(1632,13577375657532561621039),(1633,6247705149970195509013553187291140),(1634,16644735096),(1635,9150409306713055330424),(1636,76775645027646455489609894),(1638,136345281011784),(1640,1117014217448464504),(1641,1117012568382251128),(1642,1117015316825890936),(1643,628940642055373859503874424974),(1647,9664266273),(1648,15348222528170928521238),(1654,124826276857169123925016614),(1658,108203546837467422882717769),(1661,107600485893726007131431013),(1662,60150848751903525773131908),(1665,2535563671855448907461402672087084),(1674,1130507972356915350),(1675,8560329707621518287023),(1678,4685896366076239069216),(1679,8523220018653901873302),(1685,124809201172684),(1686,1396198906136027189),(1688,1000293939306801620494789812256),(1689,6247244631740855176926266120110086),(1690,115457101777678691008405551),(1691,16979525719),(1695,101167352012950),(1696,14093884496544902553647),(1701,125358352932996),(1702,11363716799951167463444),(1704,11807303344999421444116),(1705,2031703),(1706,38388006981251040142417949),(1708,1031444175731146949),(1709,968375087236694163),(1711,1396180759362314271),(1713,68916446482411162749247630),(1714,93696437024583479422476329),(1716,62870046294216368882516103),(1717,136349106503689),(1720,15435874391),(1723,131956831748201),(1728,122113314206249756794478624),(1729,8523251546600273862791),(1734,16644735060),(1738,10604380193),(1740,122060220833990),(1742,945851176566060885467527635054),(1745,2031701),(1747,981902380739707084),(1749,1035947775090065607),(1751,38388006873147058442993686),(1752,2576175536713622981926657091674158),(1755,8449590687589824315464),(1757,8191322731717166416004),(1758,38388006967745190941876272),(1759,5387052824449145184297),(1760,116560447070262),(1761,38387748731338709361197088),(1763,37783470270965980770877486),(1764,172884213875458018691234231915361341915180),(1765,38388006967746290587762729),(1769,269902968529932455462302138396),(1774,126457864577158),(1775,314474553264290111771061764137),(1778,4686036006804967432262),(1782,139654687867004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fc12e81df0471 0x319420c85d10bc6 0xa3c34585b10a5a 0x1432057c23b0436) (w 0x1c52b859d03ee 0x20c52a803d09aa 0x2bc3f489110b1e 0x1ebc4bf87990ca2)) (q (w 0x122432186a70f52 0x9c06680c30a72 0x1ab42da85470436 0xac41bd8d830a02) (w 0x3164c88682815f 0x235433e865b0966 0x17445ce40c98b62 0x1c243cc852d06de))) (q (q (w 0x1d406487c30f7e 0x24e42d889090b3a 0xa3c05787ef018e 0x86c01380cd0186) (w 0x140435685b50a8e 0x2be158837b1b06 0x135400389dd1321 0x295401e8919000f)) (q (w 0x1fb4244858f0106 0x334280802712b6 0x2bc58186d8818f 0x31c35480c3004e) (w 0x151c1588d830b6a 0x312057c6ad06f6 0x141452a803d13ba 0x140421287f109aa)))) (q (q (q (w 0x2d1405740c5819a 0x86c0618027018e 0xac46c185b5018a 0x1aa4356837b0a8e) (w 0x23f400388ae815f 0x163c0418a55007a 0x16d40c580af0fce 0x151c066837f0156)) (q (w 0x360c08781050d5a 0x5f4158850106f6 0x1244415400780ae 0x9c0c18837007b) (w 0x130a055c00700ae 0x144413840af830e 0xe3c3568423075e 0x1a1c06182b1017e))) (q (q (w 0x19bc35240bf8106 0x54c10884a70bd6 0xfa062c0830982 0x19b408986ad078a) (w 0x3141c785ed0d4a 0x4744e580bf05e2 0x20946ca80e70116 0x44405781831036)) (q (w 0x1c05584f90212 0x2022003c05702fa 0x9c409808b8922 0x25c2055c18700ae) (w 0x61c40980ab15ee 0x2ae02b8007004e 0x16d409781c706fd 0x1ab40ba86bd071e))))) (q (q (q (q (w 0x347c1cd85010342 0x2fe158837b1b06 0x20a4062c493104d 0x9c41b80c789aa) (w 0x130409a88248193 0x55c0ad80870472 0x7dc2da838f0192 0x56a064c81b03f6)) (q (w 0x31e0138837018e 0x21c063827f0339 0xbf41bc89cb071e 0x206c6ca82b10192) (w 0x60c0be8007017e 0x1e05586ad00ae 0x31202bc2790b89 0x9e401e40ab8306))) (q (q (w 0x60c01ec0ab1052 0x199c24484a28157 0x12243d040bf8216 0x5ac0a940c58946) (w 0x35a2063c083075e 0x42c2f340c980a6 0x9fc2a682d9069e 0x50415889bb09aa)) (q (w 0x33f424141138156 0x34fc18c8371060e 0x44c08784fb019e 0x5ea055c2b10156) (w 0x29cc22184490142 0x2740738083005a 0x20c22c837e8107 0x41408581eb04da)))) (q (q (q (w 0xac41bb82f5013a 0x31e07380c68143 0xfb41f183e71b4d 0xac420e838f018e) (w 0x31e082810b021e 0x31c06686b510e1 0x60c40d40a18142 0x44e245882a818f)) (q (w 0x20a208ec183106d 0x209413f81110226 0xac416782d70942 0x5f4050811d0306) (w 0x155441641138156 0x20bc35a883500aa 0x14412d4135804e 0x372c41a844b016a))) (q (q (w 0x9ec13781350436 0x20ec0be835704ea 0x4d6013882f000e 0x424415848f104d) (w 0xfa452a413f904a 0x9dc09f802d1556 0x4d40dd82f504da 0xc941c7831b00e2)) (q (w 0x31c15881830226 0x2ac0be80a1023a 0x1f1c35a87ec805b 0xdc419282f503aa) (w 0xc1c12887e900e2 0x4407383f506a2 0x41401387b30fd6 0x36543f787f30216)))))) (q (q (q (q (q (w 0x1c158802d0316 0x122c3f3402d8156 0x1f943d981ef0702 0x39c13f80e1084e) (w 0xf6469f82f906e2 0x62c6ca87ef0596 0xb405580070562 0x21242e985c08143)) (q (w 0x20ec41788351056 0xdc40a78d77104e 0x2b405a8087086e 0x1640f7821b1612) (w 0x1c0be837f00a6 0x3840738357004e 0xfc435a838f069a 0xb2c1ec8d3f05f2))) (q (q (w 0x28401680070562 0x128447840538306 0xddc1b8838f060e 0xb52056c31910e2) (w 0x109c5af8a711696 0xc641bb8371071e 0x3404b817319a6 0x14c41b8871015a)) (q (w 0x2ac01680a10306 0x204a016c17d0562 0x12644024053830e 0x722050c02d030e) (w 0xbec6e5880b064a 0x61c40b880d1022 0x196435a80710ab6 0xbe40f786b10436)))) (q (q (q (w 0xd5c1b880a100a6 0xac45738017000e 0xc6401680af0216 0x2ae01680af0216) (w 0x2042056c1cb12e1 0x21401780b70896 0xdc423b824d1b96 0x1c4419288a906ae)) (q (w 0x20343fc82b104a2 0xfc4100402f8436 0x1c2063c2b105f2 0x31c00f8027005e) (w 0x66c405401f804e 0x1ad41dd88111bca 0x1ac4038801f00ba 0x7e013880d1012))) (q (q (w 0x1b7c40587c71021 0x1c453286b503aa 0x1ac41ff80c71446 0x205c406801f021e) (w 0x9c0c381fd0ff2 0x2bc05580a100a6 0x7e003817d005a 0xc0402981870159)) (q (w 0x14c0c3808b003e 0x1712016c01f0602 0x15c016402f8396 0x1fbc669851480af) (w 0x5f427d84cf00ae 0xb426d818b0602 0x9fc65b4057803e 0x138202ec7ef0bde))))) (q (q (q (q (w 0x172045c27f0276 0x7c18080571376 0x22c11484db0316 0xac40be802d0d66) (w 0x17bc24b82cc80af 0x171c242405d8412 0x311c0fa803f1a2a 0x17413f84cd0696)) (q (w 0xdc408584db0636 0x22c270805c8117 0x55c01b830880bb 0xc6c2da85cb080e) (w 0x16fc35e403789b6 0xdc085805d09f6 0x5f402b86b30562 0x62c00f830105fe))) (q (q (w 0x1acc0664037805a 0x8cc4384037806e 0x1ec10884c080af 0x22c405b8445012e) (w 0x21c225829d060a 0x1fba02ec4fb10b6 0x15c02e87e5092e 0xbfc180817d04f2)) (q (w 0x15e0c5802d003e 0x1b9440183050981 0x130406488f080bb 0x33540448beb071e) (w 0xbf43b68cd100ba 0x56202ec44b0562 0x22c4222816f19a2 0xdc41c78087053a)))) (q (q (q (w 0x17203dc44b06ee 0x17603d84c1198e 0x274539808919a9 0x22e225838f0296) (w 0x27c663871f042d 0x13646688cd50eda 0x3840ab409f8896 0x27c02e80a1825e)) (q (w 0x1763f7807b0116 0x31405f809702e1 0x13040a0815704fe 0x52423d407b8142) (w 0x22e0a0827f018a 0x27e085876d0031 0xe84244846d0ee1 0x22404f87a1073a))) (q (q (w 0x4c43e6808b02b6 0x1304225807b0266 0x22c0ac407b8142 0xdc4043829d02b6) (w 0x112c26080a100f6 0x741d0862a80f7 0x22400c8d2b0432 0x29cc04184ff09ea)) (q (w 0xdc414c814b013a 0x112c1588305071e 0x1ec26a89ba8107 0x62c02e80370106) (w 0x5f400f8301005a 0x1f9a03dc00700ae 0x5f402e807b0922 0x62c016801f0602))))))) (q (q (q (q (q (q (w 0x215c438402d80ae 0x7c1808057005a 0x24f41168948805b 0x1ada02bc96512be) (w 0xc0401b802d000e 0xf40574007803e 0xc04003811d0306 0x12644134007803e)) (q (w 0x20e43588837003f 0x2d3c6388dba805b 0x1ad40d24037889e 0x1084251403d86fe) (w 0x1ee087866680bb 0x263a041c64b1ac9 0x3a40b240878c8a 0x27e3238dde8117))) (q (q (w 0x175a055c63317c9 0x191402440ad8ad2 0x2fe0c18c448093 0x832062c64b0f0d) (w 0x18fc4e740c78c9e 0x33631f87aa8193 0x17ea089c01b0bfd 0x98c300412f8302)) (q (w 0x4d619b83408263 0x28f209dc60b0d09 0x192c59d413f8c8e 0x52e0c686828293) (w 0x9a20a6c24112f5 0x157417d414f8c8e 0x55614d821a82a7 0x86a0abc1bd0435)))) (q (q (q (w 0x164c10d41598b2a 0x5ae2c4821a82cb 0x86a0b7c58d0435 0xa7c10d41718606) (w 0x1e603c821a82ef 0x86a03bc0770435 0xbfc10d417b8382 0x6360f5821a8303)) (q (w 0x86a0cdc1ed0435 0x71410d41a183e2 0x6f60f7821a834b 0x86a01dc03b0435) (w 0x87410d41c1843e 0x71e110821a838b 0x7420e4c2030401 0x80c2cd41d18406))) (q (q (w 0x7a6101859883bf 0xf320f5c2030619 0x191c03041ed8406 0x6de31981b680c3) (w 0x7620f7c59f12b9 0x70c29941d98ad2 0x21e1b0808683e3 0x32143d4833703fd)) (q (w 0x21b450582c083eb 0x12cc30a8a7a83ef 0x14d42d7867d0cf2 0x7de4bf81f7034e) (w 0xa520f8c16503e1 0x99c37941fb96f2 0x2ac17282e10556 0x7f632e8363159a))))) (q (q (q (q (w 0x2da0ffc4991215 0x216042815500f2 0x9c23f844f1989 0x253c013893e82ab) (w 0x19c02581208403 0x1b843c082611a66 0x146409a8bbb146a 0xcdc16286150c1e)) (q (w 0xcdc02341358c76 0x13dc309404792c2 0xd8c32582e48407 0x243c27d88288413) (w 0x170c1d58536841b 0x23f42b389288423 0x248c2338625068a 0xeac268892b004e))) (q (q (w 0x24a42be88fc842f 0x119c312852f0b86 0x309c10b855b0756 0x2ca10bc4d10756) (w 0xfa027c0b7009e 0x15e40fa40b3898e 0x7d60ee80c6816f 0x2f8210cc3610901)) (q (w 0x86e2b38075051e 0x8b210ec03b0da9 0x148c3d4421f8522 0x8863fb8c8501a2) (w 0x29a2114cba71839 0x8ae0b5851b034a 0x612119cc3b0aad 0x312c609865f0356)))) (q (q (q (w 0x18cc2d888d502ce 0x1ce44bf828f0ad2 0x61c59e873d0f32 0x30e40214167867a) (w 0x8b41ea85f88087 0x16c42b087750f26 0x138c0ea8ba8830b 0x27644c981231b3a)) (q (w 0x2e4443b41238ba6 0x7f211dc993181e 0x1e9c399897f1326 0x213a0fec7b10f52) (w 0x1c041054241867a 0x6bc6298c4084b7 0x33f4616803c835f 0x48c1ab8bdc84bb))) (q (q (w 0x1c323810f0596 0x48e103855b0602 0x1a8a114c44f0451 0x9d40e440338066) (w 0xae40848d5b05ee 0x15a4676825a84c3 0x15a42a9820a84b7 0x174c14b420b851e)) (q (w 0x27644ac887684c7 0x70c21e42698ba6 0x9be1978d4c84db 0xa245638c0705c5) (w 0x1ac0d689f484e3 0x15a40ee843a80d7 0x5bc0cd85e8835b 0x6400e803c82df)))))) (q (q (q (q (q (w 0x270c1ca40138026 0x315c059401989f2 0xab200ec45108d2 0x55c1a340b38356) (w 0x6ae0bd82d88337 0xffa139c6bf195d 0x9d60c081bd0222 0x66e0c083210335)) (q (w 0xb7c0028b4304e5 0xa8c0bd82da84e7 0x43417285b5007a 0xfa13dc0cf01e6) (w 0x13c05a80890136 0x64c0c787d48113 0x4400b803c8137 0x9340e240118036))) (q (q (w 0x1914460401785e6 0x1afc6c0401b8c82 0x64e13b81c8816b 0x7160738b0705b5) (w 0x19c2125c24b14e1 0xa3c05f42778566 0x16602c81928513 0x1b3c39983370071)) (q (w 0xf6a01cc35f06b2 0x1e41bf4193866e 0x21c41c407780ee 0x5940e340799196) (w 0x6040d540878386 0x1fa20d5c36b0562 0x21ec07489510a46 0x6446b1429189aa)))) (q (q (q (w 0x41c1bf83b10fd2 0x47c0f180b4820f 0x5b406380db01a6 0x22e43a086cf066e) (w 0x241c48089031216 0x3cc32a84990f62 0x18c43a883b708fe 0x1714227847d0d52)) (q (w 0x1bba05ac01b000a 0x1bdc40288d50372 0x27641ad82910276 0xa4c1ab86cf12fe) (w 0x1ec43d487a70516 0x60c32a87e111ea 0x242c4138641066e 0x8424c89071202))) (q (q (w 0xb7c1b5810f0b46 0x11c431886a9016a 0x37743a883b708fe 0x1714227847d169e) (w 0x1ea40db81068043 0x19541498287164a 0x18b43f088f510aa 0x2c7c402890b030e)) (q (w 0x9e424c89071206 0x11ac00d84b30d52 0x8422881ab08d2 0xf3c15d8ddd07c2) (w 0x11f45a7847f0ea2 0x6e00885c5089e 0x35645c188610a65 0x32c619402182d6))))) (q (q (q (q (w 0x113c010866d0962 0x22e2010c51b0b8a 0x141404540b58932 0x171403c8815075a) (w 0x24ec00740798022 0x14542008d4b089a 0x2bdc26a802108de 0x6c2e2844f0856)) (q (w 0x191432a87b10d9e 0x202a007c631016a 0x20441d682210456 0x4432285c50fea) (w 0x63c11a88348043 0x344010800f0136 0x357c03c816d066e 0x1aa457b80f3077a))) (q (q (w 0x171400d844f0856 0x1ec436787330e82 0x18c405a86450caa 0xfc254803c801f) (w 0x3c47c82170456 0x113c23889c30856 0x3e00885c50036 0x1264010ca271875)) (q (w 0x113c57b842b06d6 0x3e2e2800f0036 0x270c6cc842b0039 0x3c00ec011089e) (w 0x207a007c5c50036 0x1ab4007401b81d2 0xe601c8192801f 0xe201fc0110179)))) (q (q (q (w 0x1ab459040399206 0x7d44804079801e 0x11442348a270856 0x18b432a87b10072) (w 0x126445c86451216 0x3cc22789c3001e 0xfc6cc83b715ee 0xe600880790b8a)) (q (w 0x86227842b0041 0x1b3c1d88b9d03ed 0x1ec43d488ff06ae 0x190432a80b711ea) (w 0x8400c8901085a 0x366400783370306 0x2bdc084803d00f2 0x72c413844f1386))) (q (q (w 0x1264485862d0072 0x241a00cc5c5007e 0xca448086ad02ce 0x10c4402809111fe) (w 0x242c00c827908a2 0x42401e8499119e 0x270c6cc803f0072 0x1714227800f15ee)) (q (w 0x168a007c4f90022 0x662d285a1159a 0xd8c1ed804915a1 0x1ccc04186450c62) (w 0xe6153807c8043 0x3542025c04b0205 0x18e203cc7410d9e 0xfda03ec0190252)))))))) (q (q (q (q (q (q (q (w 0x159c486408389c6 0x180c5d7408b9292 0xcd4152821901ee 0x1814107409b81ae) (w 0x8a205bc3351466 0x26f461d855701de 0x141c28140bd889e 0x2f601380bc818f)) (q (w 0x292065c1dd1441 0x138c31b833705da 0x3a6176883481a7 0x3a404a82ed105d) (w 0x138c31b833701a6 0x1df43678134812b 0x20ec02b85b10306 0x24f44ab88f7121a))) (q (q (w 0x2544a4895f0116 0x13c427c84fb1ab2 0x26f41d280d109ee 0x9c2388843184e) (w 0xfaa02bc01100e2 0xd5c0c7810f0852 0x372c45d820d1052 0x9c23880b9024a)) (q (w 0x1aac48f408b866e 0x22e48c808b012b 0x145424181bd1bb9 0x5c40c7810f18f2) (w 0x49445d820d1052 0xcdc01384710172 0x3ac48c808b012a 0x1ac403886b500ae)))) (q (q (q (w 0x34b411d40578966 0x982045c36312fa 0x1c7200ac027002a 0x2e941c640d38e1a) (w 0x31e432b840281d3 0x18945148c8d1b56 0x43c18983d70906 0x3be27d8515004e)) (q (w 0x41e22184490025 0x2bfc1d980dd0645 0x18f407783e9020e 0x4ee27d8515066e) (w 0xd5c45f860d0f25 0x372c3d6864700e6 0x24c42b4828f0ba6 0x6bc4834193926e))) (q (q (w 0xcdc61c894308f2 0x9c09d81928357 0x13ec28a8437066e 0x1c8c2c5890c8277) (w 0xa3c466816d03ba 0x24f44af80ef01ba 0x63c0d5813b1292 0x892077c0270d56)) (q (w 0x3bc19b80f9024a 0x183c4c981ee81f3 0xe409dc7370b72 0xda463b82c3145e) (w 0x20bc06e828f0306 0x147c07c88df1286 0x3bc19b863d004e 0x49449b40f98cba))))) (q (q (q (q (w 0x64e19b81ab105a 0x64c4988c391285 0x3e6077802701f2 0xb142ea860f1931) (w 0x27644e3821518fe 0xe4403587370e72 0x255c0c18569051e 0x18f441d895f11ee)) (q (w 0x3bc19b86ab01ba 0x3bc355894881df 0x9c25986b501f2 0x1ac403884b9096a) (w 0xda441040ef80ae 0x3e61478dcb0f5a 0x31e42418a291919 0x13ec0138171021e))) (q (q (w 0xd8c06989788327 0x1419b894b118e 0x34c05c83b281a7 0x57435a84710c8e) (w 0x7ca069c18f0326 0x34c4a188c101ba 0x1ad4013818f0326 0x271c53c806081a7)) (q (w 0xe439b87391326 0x60c1b482c30ec6 0x18f44758479106a 0x49441041ab866e) (w 0xe1c02141af82e2 0x208c4168055045e 0x6de19b863d024a 0x2e42d181af0daa)))) (q (q (q (w 0x4ea0d5c3370356 0x1d8c59980390b62 0x3740c183690586 0x6ac46f8943105e) (w 0x9c238865d01a6 0x34e35a83370c7a 0x8d43f983e91959 0x23344bc89c70e72)) (q (w 0x63c4af81930a2a 0x1ad419b86ab09f6 0x2524021893c8277 0x86446681710daa) (w 0x20ec4ab80dd0306 0x4ec355895f11ee 0x18f401386b501a6 0x12d425c80ef066e))) (q (q (w 0x12cc02b86b100e2 0x8343ae88288087 0x49445d835713b2 0x278439b864715be) (w 0xa3c59e891f041e 0x1ad448c86ab0ad2 0x18dc19b802708e2 0x54c4884057830e)) (q (w 0x20a40b8810f0daa 0x247c5f781251176 0x15c35a89190d56 0xcdc0758807170e) (w 0x1b1202bc0bd01e2 0x12cc02b80f1097a 0xff41a140438086 0x4741b482c301d2)))))) (q (q (q (q (q (w 0xcdc477894f106e 0x34c462d40578cba 0x138c15283630c96 0x2d3c464811d01e6) (w 0x3043a484091792 0x1acc1b2803d12b6 0x253c33a8c711382 0x10c48d844f0282)) (q (w 0x34e0718468817b 0x3be4b189c30d5a 0x138c1db88a51271 0x2e7c6168837081a) (w 0x31c422781cb06d6 0x4ee4ad803f12c6 0x47454b84cf07dd 0x49c3f78caf02fa))) (q (q (w 0x232404583630e6e 0x2f437f89450276 0x258c01e895b0e92 0x31c44e086b306ca) (w 0x253c2598675007e 0x10c48d89090282 0x1104292889c8117 0x191c02b85ab088e)) (q (w 0x258448d81410a72 0x28ba05ec0430116 0x15c1b4860f16de 0x12cc0e58837023a) (w 0x246c2278637066e 0x30ec61441538086 0x2324325805709f6 0x12cc05e894502a6)))) (q (q (q (w 0x258448d844f0282 0x1adc00880430116 0x3bc021808b0d16 0x10c259891b089e) (w 0x71a02bc0431b46 0xf468b81a515c2 0x5ac28d827d1992 0x18dc023408b8342)) (q (w 0x180c6e140bd92c2 0x20dc077c36905da 0x138c27c84fb12c6 0x204c06b8053066a) (w 0x246c0e588c882a7 0x15c40984bd17de 0x3cc5e141938086 0x20dc3b1847f0e76))) (q (q (w 0x35c02983350326 0x12f448d844f02a6 0x69602180571026 0xf7a0d5c6ad12c5) (w 0xda42768a2f193a 0x1b40338837017a 0x24244b181a50326 0x18dc25b84bf0d5a)) (q (w 0x23bc4a786b312c2 0x204c06b8053066a 0x251205ec04300ae 0x17f42ac85d31436) (w 0x24246d185811236 0x12cc0a98515086e 0x2cf439e8799051e 0xcd405e895b00a6))))) (q (q (q (q (w 0x6e602180571026 0x15a40d682691191 0x5541db89450c8e 0x1bc09080f30906) (w 0x2cf439d86e30e6e 0x1fbc0c881b880df 0x2f44ad81eb00de 0xcd402980d702a6)) (q (w 0x1be02180571026 0x85436e860f1a69 0x156448d84bb01be 0x232424f84ed16b6) (w 0x20dc1b4809b01de 0x54c477894f00de 0x271c19f87371326 0x256c0298b3d0e72))) (q (q (w 0x204c06b8335017a 0x1a2c35b804300ae 0x3312037c043017a 0x8cc23440df807e) (w 0x12f448d844f15ee 0x37e4b180df12c2 0x12cc02b881300de 0x174c05b406f8086)) (q (w 0x72c50d88c9128a 0x204c06b80530ab2 0x22c49c40b7998a 0x2b1436e89451862) (w 0x8543078615197a 0x156448d84bb1666 0x13b44c989c716b6 0x1cdc39c88c9093e)))) (q (q (q (w 0xda43b1809b01de 0x23bc4a780b7106e 0x204c06b8053066a 0x1a2c037805702a6) (w 0x1be02180bd12b6 0x1d5c51782a91595 0x20dc27683691212 0x12fc0d28193008e)) (q (w 0x1bc4b08637096e 0x14c19a88ef129e 0x1a2c02b881301ae 0x204c25980df0086) (w 0xb22021c04300ae 0x652023c6470ba6 0x8c202bc9c713b2 0x2e7a037c4f109ee))) (q (q (w 0x1b72045c44f0036 0x176c6e4409b89da 0x193c63183a2816f 0x18dc4f38c3c817b) (w 0x2cfc07d827281bf 0x2ec2077c64b06c6 0xbf207dc3370c6e 0xaec512862900b2)) (q (w 0x556008823880b3 0xf220c9c0111395 0x4420e41a58022 0x71e008849a8373) (w 0x11920f5c01108a1 0x441b841f38022 0x7de008854a83eb 0x30a210ac0110cfd))))))) (q (q (q (q (q (q (w 0x4404942178022 0x866008824c8127 0x52a110c0111085 0x4401b414b8022) (w 0x8a6008825c806f 0x2d82008c011002d 0x103200bc963007e 0x2d840cb8c710aae)) (q (w 0x584096422b9212 0xc4040800300da 0x1bb437c802513d2 0xc44389870f0da6) (w 0x6244c6838d050e 0x1b3439c8145028e 0x1c9415f88550dce 0x147c11589610c6e))) (q (q (w 0x256c484894f0086 0x204c19a80d700a6 0x16440a9847e804b 0x368c48d844f18e2) (w 0x20dc033816080db 0x232436781cb1a66 0x2eec3e18287028a 0x28d437386cd01be)) (q (w 0x1c9448d80310202 0x1b44b084950b62 0xcd401289390c76 0x10c409805301ae) (w 0x256c48488ef129e 0x1bc5a780e2804b 0x136c48d844f032e 0x19e01280319b46)))) (q (q (q (w 0x25a432d808318a1 0x65c068820f01ee 0x4ec4a2406d86d2 0x47403688c90182) (w 0x2fdc6a585ab106e 0x31c463489c101c6 0x24e431d844f032e 0x944848b6100db)) (q (w 0x5e484801700ce 0x23244e18abf01bd 0x11a404580d101c6 0x113c19b804300de) (w 0x270c069406789aa 0x2d8422784d50d6e 0x5e4848025002e 0x72c41b40258d66))) (q (q (w 0x10c5f789f11192 0x18dc409833500a6 0x25845b081ab0103 0x9600b8909004a) (w 0x258c464865d01bd 0x11a43568b9f01a2 0x113c26a801b00de 0x25845b083370086)) (q (w 0x9400b89090d66 0x2cfc08c80fa8037 0x20dc0e588c902da 0x1d0439986cf0ec6) (w 0x1ab44b18b0d0f86 0x965b083370086 0x24e431d86b312c2 0x5e48480170036))))) (q (q (q (q (w 0x25144ad81ad1191 0x54c0e386b3173e 0x65c63889630aae 0x256a00dc44f007e) (w 0x258434080810356 0x35c19a8cc50036 0x5c021881300a6 0x258a018c0310037)) (q (w 0x125448d803f00da 0x1acc00d89090062 0x2d8403389388063 0x5c484895b1872) (w 0x9401889610036 0x242401889610c6e 0x6e02c8178802f 0xda458689a30b2d))) (q (q (w 0x15cc4984025866e 0x1ac400b40318ace 0xba408c8ce080b3 0x192c07d836301be) (w 0x19e19b82a50cba 0x2fec1dc8dc70201 0x184439587810f86 0x5b406f82bf0d9e)) (q (w 0x1b63278337054a 0x34406b8a831379 0x9c033894900da 0xd40484081889e) (w 0x144c28882bb0066 0x366418b876b036a 0x13ec09b87410442 0xcdc33d81af0f86)))) (q (q (q (w 0x20446088cd0cba 0x9c36a8171000a 0x81460440338c6e 0x16c44aa85d30c8e) (w 0x1b44f7808e806b 0x140338949127a 0x1b6227802705be 0x16c40e582c3105d)) (q (w 0x20e4a489311182 0x291c6f281cb1059 0x24142718d99076e 0x2c3409287b71326) (w 0x1b3c06881348117 0x20ec3e1846b0306 0x23c0e58101074a 0x23dc49e88cd0b62))) (q (q (w 0x168c19b80830116 0x11c4019803100da 0x113c0388637004e 0x1d043b188348067) (w 0x2c3446387c30396 0xcc4af833700ce 0x1aac22780710c6e 0xce00b804300b2)) (q (w 0x2a42036c4951225 0x1b454a80838172 0x23e01386d502e2 0x2a8c3ae81b71051) (w 0x24144c184e306ae 0x1edc2d189d91326 0x4942e986470172 0x1b419b8a95161a)))))) (q (q (q (q (q (w 0x9c238808f0062 0x16402180710c6e 0xcc0518033002e 0x1b52018c0170d56) (w 0x23fc45c803382e2 0x242c31b81db0172 0x240448184710d62 0x1aac4868907004e)) (q (w 0xc600b80430062 0x31c4269806f0125 0x4a047c44f162e 0x34e27b806f09a2) (w 0x14040806712bd 0x5c227804305be 0x191c06b81d880cf 0x231c46687ff1182))) (q (q (w 0x944174081800a 0x65206fc6371292 0x1f0c0d483970d9e 0xafc33d89e90f02) (w 0x1a02071c6370cba 0x37c0718817030e 0x61c4f840fb866e 0x3ec4af8811106a)) (q (w 0xdac19b809101a2 0x19c2d180810396 0x2a246cc84d5076e 0x18dc1f480d30442) (w 0x10c238808f00e2 0xc400b80271492 0xcdc045893c80cf 0x20631b80df1872)))) (q (q (q (w 0x20d419b818313e1 0xb7c0e5808112be 0x1ac403881ed0c6e 0x10c03381e90cb2) (w 0x19e00b80270062 0x2e1c087818f0035 0x38c1ab8829041a 0x18dc19b8dcb004a)) (q (w 0x1b404182df0b46 0x2a54013849508e2 0x1c405180271492 0x5c018804300b2) (w 0x2d6c01b401b80ce 0x1a5c4f084e300e2 0x72c41383690306 0x174c0d6828f1172))) (q (q (w 0x9c4808907121a 0xd5c27d875c806f 0xafc11b88270f02 0x1644858337004a) (w 0x3740d6828f1172 0x191c01b88fb0c7a 0x2404483890d0ba6 0xc452480430036)) (q (w 0x5c3558017004e 0x6c35a80168037 0xefc2748198802f 0x5c1a4401b8cba) (w 0x2c346e98678804b 0x177c14240318cba 0x1aec35f870f126a 0x24ba01bc06500d2))))) (q (q (q (q (w 0x16605c80438d56 0x1ac449188bd00e2 0x1960128027002e 0x2432033c0f10049) (w 0x1b605c80698d56 0x19c6b8848f1172 0x196012802700ca 0x194040c2591251)) (q (w 0x97c38c4065802e 0x6cc25b84bf0772 0x1f1c1c18055045e 0x159c19a80350a32) (w 0x15a041c6470c6e 0x67c39b87390b72 0x15e31b828f167a 0x20c02b80331241))) (q (q (w 0x248c49288d7066a 0x10c00b8025004e 0x5c35888fd00e2 0x15e0c380d7004a) (w 0x2c46f24083891e 0x23fc3e3822f0366 0xcd4131826f0066 0x233c31b82df01ae)) (q (w 0x1a401389011206 0x22e012808300ae 0x9bc64085d516a1 0x27644e38c7f1336) (w 0x12dc25f87370e72 0xa3c2e68b3d00d6 0x2404326808b1492 0x18dc04188cf1206)))) (q (q (q (w 0x94013805700ce 0x2040c380d7066a 0x4fa02bc01700ca 0x16dc4ec89931472) (w 0x2cf451a87370b72 0xd9c1ae865d051e 0x122c48940659b96 0x15c00b824e80d7)) (q (w 0x20e085803c80af 0x9c00b80591245 0x240202cc067004a 0x9c02c848f00da) (w 0x13202cc067004a 0x1543e3836706ba 0x24bc036c1b31bca 0x22f401986ab1242))) (q (q (w 0x9c00b89251246 0x35c2045c337004a 0x1b448640b1804e 0x22e401986ab11fe) (w 0x2c424783371206 0x9403380590116 0x1b626f82fc8067 0x96c0098d5903aa)) (q (w 0x1b2045c4e309ea 0x4cc053844d1ab2 0x5d40bc82d10a2a 0x63c03d84290116) (w 0x4946e5882b06ae 0x23f403a828f066e 0x135461c892112a2 0x24844a8803d0086))))))))) (q (q (q (q (q (q (q (q (w 0x135400b8923117a 0x9401380570132 0xcc0338c3900b2 0x1b4058802480db) (w 0x4c0318a1e814f 0xb440b9808b020e 0x13540858429012e 0x11cc1e34013831e)) (q (w 0x62c11a80650e6e 0x209c1ab80130fc6 0xcdc32e81251b96 0x23fc4678903051e) (w 0x254401e80691872 0x29c24788b911fe 0x19c02c8c3900da 0x292402b809909aa))) (q (q (w 0x4e01280270066 0x4e00980170101 0x22ca019c1050079 0x5a200bc0170026) (w 0x5c24580170026 0x79a009c0250d6a 0x8fc12340178092 0x20a416687e4804b)) (q (w 0x3d40104049900e 0x863998013167e 0x4c55b82e70581 0x14f4026853e80af) (w 0x1660c682f4809b 0x962e9802500ad 0x113c63889c10181 0x196357803c80af)))) (q (q (q (w 0x1032033c4990025 0x1b66348c71042a 0x185430c8d410099 0x24b2040c5d30c82) (w 0x82045c965001e 0x3c41d40218cd2 0x1acc1e540999056 0x1241e540a788b6)) (q (w 0x249400789568093 0x1ec412186da8163 0x4c31886550fee 0x37e3d2803c8173) (w 0x38e0098631064d 0x4c318823d18e5 0xcb416240f58666 0x3ee0098631054e))) (q (q (w 0x4c1b180171441 0x23ec02b88b8802f 0x3c4904057900a 0x1042094101927a) (w 0xd9c63385fd082e 0x18c466085db06ea 0x209a020c2870026 0x42e03385591436)) (q (w 0x22ec41481a1171d 0xa8c1ab83490216 0x50419a854311ea 0x1ec436784970ca6) (w 0x42e00986310caa 0x42a02bc0570691 0x19c3298057030e 0x4c31f84970be6))))) (q (q (q (q (w 0x4bc2f980568217 0x125c03386530216 0x38c00b810b8026 0x19543d886cf0e66) (w 0x5e00986310c7e 0x35c08f80ef00ad 0x1e64020801701b6 0x1ebc3a087331326)) (q (w 0x18fc32a87b10f4e 0x17cc03386310ca6 0xd2200bc013092e 0x242c00b8331001e) (w 0x19c00986531202 0x24a4007895e802f 0x15e35989068083 0x3c18e40db80ce))) (q (q (w 0x36c48540ef8662 0x1e9a00bc067002e 0x2c432286550a12 0x5c2d285a10b46) (w 0x356200bc0130c62 0x2c6634851b0346 0x2c208cc6b311f1 0x113c215811900da)) (q (w 0x242c058c0130b8a 0x19c46780171202 0x4c248806711fa 0x2c406880b8802f) (w 0x243431f85c5032e 0x2e60098067001e 0x65c06d80d10215 0x243405c85c50162)))) (q (q (q (w 0x5c4808013001e 0x7d45c7401780ce 0x19c00b890a8163 0x5c0338452802f) (w 0x18c43678020802f 0xb7c00282a50026 0x19543598b208043 0x240c48680210f62)) (q (w 0x4c322800f0c62 0x2012010c067002e 0x217c01e812f1382 0x72c0368c71104e) (w 0x4c2e288b9093a 0x5c033890100ce 0x4c00783310042 0x19c22980671216))) (q (q (w 0x8624b8012802f 0x1a3401b804b0241 0x24d40fd804d0d82 0x186415480810262) (w 0x3ec420838d0c2a 0xef41758543025e 0x1d0406b8335030e 0x27643d886cf0dd2)) (q (w 0x19543d389930032 0xde00986410c62 0x16b434a86111141 0x12e1b18019159a) (w 0x12c05cc5d300ad 0x1ebc15280f5029e 0x1ec436787330e82 0x1e9c4c9847113b2)))))) (q (q (q (q (q (w 0x4c32086310caa 0x1bac2ee83c28097 0x1a7402b40f5809a 0x8c090810306d2) (w 0x1ec436786e9058e 0x190431886550f4e 0x400184710026 0x1c4c3a280f48007)) (q (w 0x241a011c6cb0dfa 0xe14024869d014e 0xb1400181830316 0x40f280230c32) (w 0x38c38986c113b2 0x11c400c87b10d9e 0x18c432a87a71326 0x15a000c0130c82))) (q (q (w 0x1bdc0008cc30102 0x11c400c89d90d72 0x1b3c07187a71326 0x190431886550f62) (w 0x29c02440018026 0x94633818b120e 0x1b3c0008ab700f2 0x19543d787990f62)) (q (w 0x12c00986410c62 0x23ea000c471006e 0x40688003832e 0x30c405c804c8003) (w 0x27643d886cf01c6 0x1e9c4c984710032 0x4c32086310caa 0x19c00140198a32)))) (q (q (q (w 0x12c000801901a2 0x1dba000c067002e 0x106c5fc84ef0e2e 0x319c30886630a7a) (w 0x4c41b386910d2a 0x1e9c4c989d90bbe 0x4c32086310caa 0xc24b80008007)) (q (w 0x4c00b806708e2 0xe24888fc8003 0x603380010026 0x4c000856501b5) (w 0x1b447f4001802e 0x31a200cc8fb1172 0x1ddc47d80190c0e 0x1ec439980cb0f52))) (q (q (w 0x1904318856d0caa 0xc00984970026 0x5c46780010026 0x3c486400180ce) (w 0x4c00cc003002f 0x242a000c0670002 0x23f2000c00100ce 0x3c4044017802e)) (q (w 0x16ec5c04023902e 0x1244009402587f2 0x201436888fa806f 0x37406b80d111fa) (w 0xc2024c067006e 0x13b424b897f119e 0xbb439c859f09ce 0x4c31887630586))))) (q (q (q (q (w 0x112c66f4031866e 0x72c45c86b7041e 0x209c40288fb0b56 0x18c4329803111fa) (w 0x1a2c19b86750026 0x14840f740318042 0x271c4bf82c10dae 0xff401c84e71326)) (q (w 0x4bc4f887370e72 0x1d8c161836905da 0x4c31f83370c62 0x22e201cc1870cba) (w 0x23f441388fb0396 0xc40c3820f0072 0x19c0098631119e 0xdc0248021066e))) (q (q (w 0x19c01b80170002 0x42401e40018026 0x55400082768027 0x94c0b781f11ab2) (w 0x86000851b0bee 0x1e9c13580f30475 0x37a018c5d306c6 0xf7463880e50756)) (q (w 0x40ff844f162e 0xaf4072803c806f 0xac40c0827504da 0xdc00140398002) (w 0x31c03240038932 0x87201bc44f0762 0x1c44b040498002 0x8a202bc0030097)))) (q (q (q (w 0x3b40484015802a 0xc54047805680cb 0xe02b86b10006 0x29a202bc5d30a9d) (w 0x7e2033c001039a 0x5e4311811700be 0x52c1be809d1322 0x140413f84d50226)) (q (w 0xb6202fc0010322 0x298a036c2b501ca 0x14ec39b875512fa 0x3a42ee84b7097e) (w 0x28cc5d888f50726 0x24044028b1f030e 0x8413c865d06c6 0x19d447e80171206))) (q (q (w 0xc31682df000a 0x126448380010c8a 0x196000806480f3 0x23d203cc49100f1) (w 0x61c5dd8a330bea 0x18b433a8363163e 0x9e4402865d0c8a 0x400188fd002e)) (q (w 0x1e603c84910932 0x21a040cba31801 0x40318d6b02ee 0x914124802a810f) (w 0xd4c04383a501a2 0x78c61384690a52 0x12dc25f851d03aa 0x36bc36482e10966))))))) (q (q (q (q (q (q (w 0x25f44c98b430f2e 0x17742ef87370e7a 0xd8c519838d01d2 0x253c002851f0cba) (w 0x5941088203089e 0xb7c19e80530386 0x193c13c88130006 0x24ac4ad8021128a)) (q (w 0x256c0d5800100f2 0x1a840fb402180f2 0x5ac2158bfd0aa2 0x17442e989450a36) (w 0xcf4227865d1466 0x413c88130006 0x259c30489728057 0x20dc259864f175e))) (q (q (w 0x3cc5ba81f7128a 0x2bdc4e18d99003a 0xcf4015896309f2 0x204c032844f0006) (w 0x17cc03c892b04f2 0x866a980010042 0x2012015c00100d9 0x9e41b18c35044e)) (q (w 0x58c48180171202 0x1ccc16f80050932 0x18b456e86550f62 0x36fa036c0010c8a) (w 0x23d4037857b0256 0xd8c58f8a271b6e 0x5c13c844f04a6 0x18b433a849902c6)))) (q (q (q (w 0x146c03386450006 0x3182033c0010b0a 0x19741418b850de2 0xc033806c80df) (w 0x1bc29c806c80cf 0x1ec43d387411326 0x2c8447a86550676 0x18b4033804106c6)) (q (w 0x2032033c6450006 0x2012036c92304f2 0x424c816304f2 0x19e033818700df) (w 0xb740d38c8b002d 0x1f84011832504fe 0x1c242bf862d1432 0x26743d88741131a))) (q (q (w 0xc033828f0c8a 0x145c48040798002 0x2d340364087802e 0x17cc0ef808700ea) (w 0x23f2036c001051e 0x21e000880504f2 0x1f9c192805f10fd 0x9fc13c82dd1056)) (q (w 0x102402e405f8002 0x1fd422780370e0a 0x69c015805f1012 0x1b428d80870b06) (w 0xa244c680790316 0x1ec43d787410e12 0x116c033899d051e 0xb7c18586450006))))) (q (q (q (q (w 0xde24880010042 0x17654483d701a5 0x204c02fc00104f1 0x5345dd4067806e) (w 0xaac20f84bf093e 0x74c68e87350c12 0x61c1b189e30a9e 0x77416f8005067a)) (q (w 0x15bc03a894f0cba 0xd8410d406d9212 0x5fc356895b00eb 0x258c57b8b75106e) (w 0x84001851f00da 0x24ac03280671212 0x7ac55c4021806e 0x1a84264846908aa))) (q (q (w 0x113c01089450856 0x354c00080371256 0x29da01bc0b50043 0x6040e082230432) (w 0x58a033c001037a 0x50403740398072 0x72c422882680db 0x23f400b8007163e)) (q (w 0x4001862d0cea 0x424088803c80f3 0x1e2047c05d00ca 0x124401b806d0932) (w 0xdc061803915ba 0x23c49540378002 0x354c01b80211192 0x2c7410d88108043)))) (q (q (q (w 0xd8c6d7833d163e 0x2c6c07c40378cea 0x2bc01b88c1118e 0x88401e84b3026e) (w 0x17406980f3062e 0x19d435a83e904f2 0x19402480270006 0x8201bc0010042)) (q (w 0xcf404040398d6a 0x20ea02ec811106a 0x2bc02e80750d56 0x252400081dd04f2) (w 0x4dc355890d119a 0xfa40698317007a 0x12403280370072 0xde01080270006))) (q (q (w 0x10a02ec0490041 0x1740ee8039094a 0x9c01b8923117a 0x415b40378042) (w 0x1f444c189068087 0x123c0ee82e10e66 0x9c6b8800301fa 0xdc01c83630042)) (q (w 0x1aac169405d80ba 0xdc02e802100cb 0x1740df803680bb 0xac033803c806f) (w 0xac415e81c309ae 0x17600080210602 0x172033c07b1055 0x24a202ec02102b2)))))) (q (q (q (q (q (w 0x1b601c8037011e 0xd5c1b480670595 0x9c491892f13c2 0x52033c001000e) (w 0x5600083010562 0x1b4355828f00cd 0xaf402e80150006 0x8401b83010562)) (q (w 0xcc16540158002 0x265c1ab88270376 0x9c480890d13c2 0xa3c2478001000e) (w 0xac415e801504b2 0xc01080390602 0x1aac000803700ba 0x15a402b40038042))) (q (q (w 0x5430a89ae802b 0xb52010c1dd051e 0x416c40338002 0xe600082d6806f) (w 0xb7202bc00105b5 0x413f405d8002 0x1d600080e480db 0xac203cc00101d9)) (q (w 0x4159408f8002 0x276000831a8123 0xd32053c001068d 0x416540af8002) (w 0x31e000834e8173 0xe7a065c00106a1 0x416740d18002 0x35e00081a481a7)))) (q (q (q (w 0x33a06dc00107e1 0x43b240cf8002 0x37e00082ae81bb 0x1042071c001081d) (w 0x40dc40e58002 0x3d600081ba81db 0x109a07cc00104a1 0x40f940fb8002)) (q (w 0x42e00083d88207 0x161a088c0010a89 0x426241138002 0x30e00080c2822f) (w 0x179208cc00107fd 0x4103411f8002 0x4ae00085308243 0xc02070c00101c1))) (q (q (w 0x42da412d8002 0x39e00080e6825f 0xea098c0010981 0x40bd403b8002) (w 0x28600080a08267 0x602003c001000d 0x40ab41358002 0x4ee000827a826f)) (q (w 0x48a09fc0010335 0x413a41238002 0x76000801c8283 0x187a000c0010389) (w 0x245c4d0832b0676 0x26b461a41458bc2 0xe2a0a3c3630ec6 0x1f443a0873304e2))))) (q (q (q (q (w 0xf7c09e81470c4e 0x193c2ef85dd0e16 0x12e425a836303ba 0x51e00185c4827b) (w 0x51e0a380031989 0x14c120414b8d6a 0x39c01e414d9026 0x53631a814c81cf)) (q (w 0x52e001814b039d 0xcc09786290d5d 0x25c66b412f80ba 0x1260248146829f) (w 0x82c022811b0189 0x174c2b48021002a 0xc545836303ba 0x51a010c0490296))) (q (q (w 0x24aa010c021004e 0xc5b040458d26 0x8400b8908818b 0xc6668d8c802f) (w 0x363200bc0c5002e 0xc4c540c5892e 0x1aac00b40218042 0x53c04440178042)) (q (w 0x41c098803d021a 0x1dc267809d09b6 0x860c884fb019e 0x5c45c80031521) (w 0x1de1478c76802f 0x1ac4044c0031b19 0x22204ec003123a 0xda441440cf8d6a)))) (q (q (q (w 0x1aac48f812313c2 0x2240678919051e 0x30c0018913013a 0x22600b80070092) (w 0x37c1cc409d9b46 0x3ec58940098012 0x46406d81f50392 0xc08780c70172)) (q (w 0x5c09680490186 0x241c24a8088819f 0x2a1a06fc09d0d6a 0x1c4044836913c2) (w 0x124147809d0d62 0x5c061800701be 0x27435580890e42 0x22404e80cf044a))) (q (q (w 0x12645481c8802f 0x5e00b80031165 0x5c245800302d2 0x18fc32588c88007) (w 0x44c07c803c802f 0x1d403c803c8113 0x1e40998036813b 0x1d408481168187)) (q (w 0x4d40a080c3007a 0x32c01e4075811e 0x4cc02e40cb8222 0x33e089803d00f2) (w 0xed46a5840b009d 0x39a006c003001a 0x4cc009404f81c2 0x50402780d10216)))))))) (q (q (q (q (q (q (w 0xec32c40138076 0xbe40de809c81bf 0x30c03d80c701c3 0x13c02b407b811e) (w 0x31e2418541021a 0x39e2e981dd0871 0x33a07dc4b30441 0x4d40c681bd01ae)) (q (w 0x43607a809c819f 0x38604780e10215 0x42e001849911fd 0x24dc08586b51271) (w 0x138c0a441118006 0x157c31780248227 0x20ac02f87f4804b 0x51401286dc822f))) (q (q (w 0x245c5bc841f09ce 0x1ddc1b4884b1342 0x1d045c287a71326 0x1ea44bf80ab0f62) (w 0x197431f862f0caa 0xaac03041198222 0x57c0fe82e5004a 0x1ddc3d887330232)) (q (w 0x19743d4897f0156 0x1e9c4c98c6106c6 0x18fc088862f0caa 0x113c0728bb4804b) (w 0x1acc0ff411b8006 0x62c1468a188247 0x94113806e828b 0xb7c00289a10b42)))) (q (q (q (w 0x9624b84dd06c6 0x1374012879703f9 0x195448b84e3092e 0xd8c088862f0c7e) (w 0x11a45a7809c804b 0x10ac0748a2709c6 0x21c2b58b1f030e 0x125c26e844f00be)) (q (w 0x19d432e80250aee 0x18fc08883630246 0x68443140258006 0x115c0848d5b0206) (w 0x50409f80f9007a 0x3e6001808f026a 0x3e4058818d01ad 0x2c6047813f005a))) (q (q (w 0x1c3a016c02f0059 0x2e2c08c8b790012 0x1ec43a0818318ce 0x25fc05587a71326) (w 0x18fc31786550f52 0x1712004c1110cba 0xbc00f40ab80ea 0x942d18009016a)) (q (w 0x125c54d40098246 0x242bc8a7500ea 0x58c0018111004a 0x2424c89068013) (w 0x30ec2638b0a8013 0x1abc10b842b013a 0x7e001844f09f6 0x9600486b30095))))) (q (q (q (q (w 0xbe41b801f16c1 0x1f4433b85bb00c1 0x1cac399813d12fe 0x18cc32e8c350a9e) (w 0x1861b182df000a 0x2424081c05f16c1 0x26a08cc0090213 0x12fc25b85bd04ce)) (q (w 0x2eec0408a3301d2 0x204c19e8bb10103 0x47407b83890232 0x444319865d106e) (w 0x253c16f80050c96 0x26e1b180250012 0x3a44a284bf0175 0xcf400f8bb11466))) (q (q (w 0x53440980531236 0x197404d815d0212 0xb7c002864b0c66 0x940888009129e) (w 0xe24030409b86c6 0x1ad404d406181ee 0x138c34789448137 0x30ec04e8b9f093a)) (q (w 0x246c4c9844f08d2 0x12dc25e85bd0e6e 0x2eec1c684b3097e 0x19741b4833d1aaa) (w 0x5fc05dc8ef0c66 0x232441b81191026 0x26c01280090222 0x72c66240258d6a)))) (q (q (q (w 0x9435a88c90233 0x202012c0090136 0x197419e8d550712 0xdb407b817f0c66) (w 0x12fc25b861c8103 0xd8c5d88a3301d2 0x253c32e8053067a 0x232400b881311de)) (q (w 0x9435a892a8137 0x17c05140258012 0x4760128929120e 0x231c25e80751231) (w 0x47440880811aaa 0x44435880710c66 0x250c323894b11d6 0x244ad8183004e))) (q (q (w 0x182091c0251252 0x60c32e88a30c8e 0x231c0f4812080c3 0x2464358807100c2) (w 0x4444a5894300be 0x944ad80271252 0x20d400181230012 0x88448c4061804a)) (q (w 0x3a425984bd09c6 0x1974319833d1aaa 0x18440886b100e2 0x44441a818306d2) (w 0x9c4a186471252 0x186012800912b6 0x12fc25b8b150ea9 0xd8c5d88a3301d2)))))) (w 0x3a619e865d030e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117414167029421940869),(1,229),(2,1491011),(3,1499169),(4,69827109453910),(5,1769950938648330244),(6,887305894353838215),(7,17114521721),(8,472950223541218124266982146088),(9,9372067503961449668648),(10,4686022496006084943913),(11,136351656697975),(12,8456708168),(13,38388006967746293205229647),(14,9408920468510933180629),(15,127008023158943),(16,5152358509530884786673700266188840),(17,702630819223224348),(18,132499674890326),(19,2040039),(21,117110337732755),(22,968374533521088542),(23,9150625510279413833758),(24,113949191170649776886439991),(25,103366442500260),(26,2576175539736601690325922993635401),(27,101167016476820),(28,103366442500244),(29,16711622696),(30,9798992004),(31,140204712845525),(32,1080933187922559062),(33,14295908509),(34,117655798071382),(35,314473646385435442613838282814),(36,76170812989267693664256041),(37,16912449656),(38,3991994022093203360272890240148300787284803624),(39,10537312390),(41,136349911810081),(42,38388006967746293205024828),(43,103366039732372),(44,7010591510958326538280),(45,65969227129989470451501852709714468868),(46,103366442385556),(47,14430150813),(48,711638567629946966),(50,16711139415),(51,5152348598151371859317018006831152),(52,16711139400),(53,126458065109079),(54,14295474325),(55,14295179292),(56,16913473660),(57,13577312605488242360361),(58,118211795673128),(59,1441221707330560031),(60,14295408773),(61,7859141738347690115112),(62,8412287313595083702357),(63,4685981958111746252841),(64,2576175540340806332185062712533021),(65,824246153117843588),(66,7674624745369370665000),(67,117103760310300),(68,959370087072415878),(69,1134976383652405334),(70,139649050722388),(71,1499315),(72,1532083),(73,999917329071644804),(74,136903425769556),(76,711638018477965342),(77,5030488239032707144540173544112158),(78,14295408774),(79,38388006967746293205286953),(80,8117414157133750182035),(81,131955623329865),(82,1026943317298561054),(83,103366442541220),(84,14363033672),(85,118209781899304),(86,108203214796074095909134377),(87,136901815623844),(88,9335020875830553542686),(89,51509978423472536965222422688752123908),(90,12214804534),(91,21104030014093996422269803700605632556),(92,136901949841558),(93,41210429040521619554607618527250866205),(94,32702359277124525600797663009032324197346728927276),(95,175925551824927),(96,72544072541029185182908548),(97,959367887646138408),(98,16644735097),(99,67103315980379705622913181),(100,38388007003782237519675484),(101,1139511873076699270),(102,38388007003782237519675452),(103,1139527815995383848),(104,136901479923860),(105,136901815623813),(106,13208440776058035019846),(107,16980091054),(108,1261054626854256648),(109,101167352111254),(110,1148555906038071444),(111,16712007720),(112,9371905357332434042920),(113,68916889244808477129572509),(114,15302566035),(115,4685981958661636284457),(116,2676402504705272066845580469723229700046962717),(117,116556286443604),(118,959367887646474397),(119,8456708182),(120,2039932),(122,136901949841543),(124,1139528915842687016),(125,122060220833885),(127,1396163717401862163),(128,1026889992394014806),(129,136353871536201),(131,14631444625),(132,136353871536248),(133,991332),(134,1121513417955795093),(136,917604),(137,14094708710802652061727),(139,959353587820118044),(140,1117010917370093688),(141,999917329071915166),(142,86320186523734),(143,116010826104980),(144,16712007863),(146,4686036006804967096351),(147,1441221707330674705),(148,3137893),(149,139102516609181),(150,16711622839),(151,4868350300277866682775854029987997),(152,8117414157133615865989),(153,11074052136),(154,12416639016),(155,11611185192),(156,21103786612797840941451959653362057278),(157,421990016183020820471246358988295663706152),(159,139100503253032),(160,118209782013992),(161,14020088513050675388461),(162,1441221703438245905),(168,2576175540341064627155385100779568),(177,1753209),(179,37783101291044111454117917),(194,124523971615292470328074313),(198,100617059360808),(201,140200551833772),(203,139102651064468),(206,14228373534),(213,136355616112760),(216,10920940921525859852293),(222,100616522227752),(228,1035923583015108649),(229,118211795673247),(232,1026915284114505769),(244,1080992019110461481),(256,8053940326),(260,1396185707164614678),(262,1004419270908215326),(265,172882219891467661308025218158220500336679),(271,37783101291044113199169596),(278,13134644792563942072388),(279,38388006967746293205008432),(293,62870525936592130573213838),(299,7464808182514804135206361469042733),(300,16107044951),(306,125358553669749),(342,6287839163020111044943508718927876),(375,954848891298807869),(389,136351858475049),(391,2576175541247758991868556340953154),(408,17046683769),(412,138552693194873),(449,13245334270803194994789),(457,175926021685277),(467,38387453524891682654838822),(468,4649875533854591027643909413584288548213080108),(476,108203214796074095909396553),(500,16711901399),(505,37783433336941040001228877),(508,14020088513050675093573),(509,3969690555134157295794631275832246199942234148),(561,963856090553565245),(579,16643711061),(615,1139531116677685405),(661,107599010140684363212816420),(676,38387453326706908757991446),(721,7181353014),(724,7727890247903576009709022910128169),(729,279807395833728110513388732462),(738,1736825),(740,15302557796),(760,4612194980715517157393),(781,1736791),(816,16980295766),(818,16980295753),(821,14362312790),(845,38388006967745192753856543),(865,32702415033071574984971967466806770913572894900264),(867,37783396506504934216425501),(868,309520677117799676372635090966),(881,3449113),(890,4686036008454570074160),(893,933445177517486532621052477519),(898,118211795779732),(903,1783483730447679532),(912,17046683733),(921,3547447),(929,14093884498194169970750),(934,1396180210076278806),(945,175930383761439),(953,108203546837467422681391177),(955,3416421),(956,3449189),(961,3449191),(964,1720444884563640379),(972,3481969),(989,38388006967746293204910118),(995,38388006967746293205008422),(1008,36574359997418663395590176),(1095,1441214007326769193),(1101,314471832996706020120186093616),(1105,4612235513110284541984),(1108,138551150108828),(1129,125358553464919),(1171,1441220607819104301),(1187,15301640279),(1194,14020097521898996146268),(1214,3383607),(1215,3416445),(1217,14093884498193834369086),(1220,1860056471401062422),(1225,3383679),(1227,572025877991653407),(1249,140202162667655),(1254,4686035992507624718367),(1256,3449209),(1259,125352446664809),(1260,3383655),(1264,38388006967746290587664416),(1280,15532901661179784798246),(1284,3449129),(1291,15301640277),(1292,1441221703438303264),(1312,1026920776303419446),(1342,1126024165952250003),(1348,122060220833942),(1349,15436775526),(1353,2287643989510319243286),(1358,139652339056713),(1367,287236245327382478658266857508),(1368,3121509),(1374,9150553435095270719608),(1378,14093884496544566927422),(1382,1720444884832075831),(1391,8855473099851636269140),(1402,108203214782563847118823462),(1403,140202162692246),(1415,421967749342159459622661963987299036446724),(1421,1135007172124975158),(1422,1135033560404377661),(1423,138548934672445),(1438,1441214007192395808),(1440,14093884489945752133694),(1441,1396180759832092691),(1442,1117018059497611305),(1456,16644735049),(1459,38388006967746293205024816),(1461,14020097521898996146236),(1466,9150553421901131186296),(1494,1026937827122905220),(1501,37783433390988081404280864),(1517,15436906723),(1531,130307430326404),(1555,120960709206212),(1565,120960574963845),(1574,881448370804924729788666781701),(1576,138003609215111),(1584,1720444885033271351),(1586,1711436585663037499),(1587,4686017994055792066591),(1588,139102651064516),(1592,139102651064453),(1602,1693419988264484965),(1634,16644735096),(1658,108203546837467422882717769),(1661,107600485893726007131431013),(1665,2535563671855448907461402672087084),(1691,16979525719),(1705,2031703),(1734,16644735060),(1745,2031701),(1752,2576175536713622981926657091674158),(1758,38388006967745190941876272),(1760,116560447070262),(1778,4686036006804967432262),(1782,139654687867004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3a446381cb0145 0x1ac403889070c66 0x24a44a588eb0222 0x256c01389430c8e) (w 0x2044030815d0012 0x37a030c025023a 0x250c030855b0ac6 0x24012895b004e)) (q (w 0x966a980098222 0xcf401c806d1025 0x9540e84061864a 0x1b40ad800100ae) (w 0x15e31480018006 0x2a2012c6b50049 0x962051c0710cca 0xe2004c009004a))) (q (q (w 0x124044402580da 0x23c01380f505ea 0x39c0044049825a 0x22458e8dbc8113) (w 0x4e2054c009051e 0xcf41778b1d101e 0x240206fc0090b62 0xc600484990062)) (q (w 0x126408d8113104d 0x1ccc01885c5003e 0x32143d389930f62 0x2400b810b0ae2) (w 0x25c1254031816a 0x4bc01e810703a2 0x25e0508131099e 0x34344850f18a1)))) (q (q (q (w 0x31c4634809d17ee 0x2d84001819709a6 0x1d8c006c281064a 0x1fbc484804b017e) (w 0x28600488c9024e 0x14c1c9800d1431 0x28441b80211026 0x17cc34581270fde)) (q (w 0x241b189090096 0x3134587400d9192 0x198c12b83fb0b66 0x2b143c486150c0a) (w 0x1ddc3cc8b430772 0x1cf44be89d91326 0x78400687370e72 0x242e98519074e))) (q (q (w 0x253c49c8017000a 0xc48488c906c6 0x2424050802e801b 0x86018800d128a) (w 0x7c08d8113106d 0x25f44c98b611192 0x2514010801f8e6e 0x360188909001a)) (q (w 0x2400685731211 0x3600180311272 0x14c27d84db012d 0x20dc3f7832502fa) (w 0x1dc0a2888f1432 0x251414783630be6 0xc0048b450112 0x2244a28909003e))))) (q (q (q (q (w 0x12c0068b450616 0xc00480311192 0xcf403785c4801b 0x204c040809a803f) (w 0x23244a78017000a 0x5e00189390c66 0x50c4aa8c65016d 0x1ce44c9897f0e86)) (q (w 0x16c4319865d0e6e 0x42400b40218012 0x1d8a006c00d0062 0x5e07c80b1064a) (w 0xb2017c0750672 0x34004802f00ee 0x275c64288fe805b 0xb439d89d10932))) (q (q (w 0xb600180090c7e 0x5c03b8119106d 0xb4025800d0012 0x4cc0318010802f) (w 0xbd40798abd01b2 0x35c409818d01b6 0x1d407c80cb1236 0xbe04781350282)) (q (w 0x113c0728c710181 0x2d8400180090be6 0x1ca018c909128a 0xc42e980d507a6) (w 0x1e640178b451212 0x1cec39e89d90dc6 0x24e402580170e6e 0xc0068009005a)))) (q (q (q (w 0xb6055800c802f 0x2d14147801f0fc1 0x2431f862d005a 0xc00b800d000e) (w 0x2ec0818812803f 0xc4848939000e 0x20dc0e58b60805b 0x5c00f8909005a)) (q (w 0xcf4092400d801a 0xc004880b1262 0x3184094822c802f 0x16c45dd8b1b163a) (w 0x309c1d280170c66 0x17c08d84e30a16 0x57432e86750012 0x61200bc3690306))) (q (q (w 0x2b7c47d89831326 0x242f980eb1222 0x285a00fc00306d2 0x105405e402d8006) (w 0x37941c18139008e 0x16c432e85d30a32 0x9c545802f8012 0xcac01d86590ab6)) (q (w 0x242d88bbb0676 0x60c1b482650cba 0xc6001800d01e2 0x22e2031c00300f9) (w 0x18c01888c10272 0x5c00f802d0b62 0x194c013800906d2 0x19642ad800501e2)))))) (q (q (q (q (q (w 0x152200bc00d0076 0x174c0c3833d01e6 0x294498880b1512 0xc02f8009117e) (w 0xd427d80fa803f 0x240438117101a 0xb6319805f004e 0x174c28c82570099)) (q (w 0x27643bc87990c8e 0x1ef43df85a31182 0xd8c1b3835d0f6e 0x61c19e8bbb16d6) (w 0x7c31985b1005a 0x3c432e80270012 0x3401d86590ab6 0xc2e4401f802e))) (q (q (w 0x120c399813a805b 0x37c1db87d1064a 0x8346f2898300aa 0x17cc41480eb11f6) (w 0x19d432980270012 0xd8c325800d01e2 0x154195802e8063 0x249c54583630012)) (q (w 0xd8c01880630042 0x156c01380090c96 0x34078803b0cb2 0xd741458d028043) (w 0xd444d83b906ce 0x191c28c83830272 0x230445d88b91482 0xb42d880210b46)))) (q (q (q (w 0x156c00b801f04ca 0x9c004803b0cb2 0xc002800d01e2 0x228c0d882ac802f) (w 0x282432580f70aea 0x2304100893112fa 0x1dc4f087370e76 0xa3c32e818306d2)) (q (w 0x24c200fc0030012 0xc00488bf002a 0x1c0c0d8805a802b 0x2b7c38783a90e56) (w 0xcec02f85db0bb2 0x36f405481510402 0x17cc32583630112 0x16c437a85750cea))) (q (q (w 0x86004828f0c66 0xedc19281a7018d 0x8bc27d8aaf0ffe 0x20842e981671bca) (w 0x18cc2d880211182 0x5c147801f002a 0x194c0138009000a 0x5600680f10cba)) (q (w 0x2c7458f88010271 0x19d45dd833d05de 0x242d882650cba 0x43c0ce40178006) (w 0x5c1ab83690172 0x1a2c03a8013005a 0x7a400380f1004e 0x5416f81210b46))))) (q (q (q (q (w 0x242f9800d004e 0x4e335800d8006 0x19d42f9868b0d6d 0x8b200ac0090026) (w 0x10543bb80bd07a2 0x11c14587c90656 0xe0c5b3898300aa 0x174c2ae85191bca)) (q (w 0x16c400a80271246 0x248400480130cba 0xc1b1800d124a 0x243a00ac00d117a) (w 0xcec23183a9004a 0x1bec2ed83250656 0x195418780cd0f52 0x249446b863f0ae2))) (q (q (w 0x197400a8135011e 0x2400985b10c66 0x5e001800d1242 0x2d9c195833b0d85) (w 0x75417a83571776 0x157428c838315ea 0x5c02286470ba6 0x4c32e86330b62)) (q (w 0x24944908009026a 0x1c04782df001a 0x243a00bc003002a 0x12cc05b818f0002) (w 0x324415832508c6 0x18fc1878c670fc2 0x15d4047892511ae 0x197400a80071146)))) (q (q (q (w 0x248431985b10dea 0x2400b828f001a 0x34a000c0030026 0x114033822f064a) (w 0xa3c00980011256 0x344908015002e 0x600180090d16 0x17645a0400d8922)) (q (w 0x23fa009c0010012 0x3f410486190ee6 0x1f443e587330f06 0x24c435880711306) (w 0x24e445f802706c6 0xc00680010012 0x3469b8000802b 0x1d7c014800a802f))) (q (q (w 0x10fc07f822d0a4e 0xa4c1f987330eee 0x2d9c02387d10f92 0x18cc32e8363159a) (w 0x14642e9801b0b62 0x37941e0838319ea 0x20ba005c0010012 0x200dcb1d0d36)) (q (w 0x8601d801f9aa6 0xc942958ab116d5 0x196401c81a70ab6 0x11bc314811f074a) (w 0x2426a806d0086 0x2c740c386c8804b 0x15740054029901a 0xd8c07e80290017))))))) (q (q (q (q (q (q (w 0x12c2d880010c92 0x152014c009001a 0x1f1c1178de50426 0xa458d88c31182) (w 0x8400f8027004a 0x400480170096 0x5e00a8005001a 0xfea010c6b10615)) (q (w 0x6c430c82ab0166 0x1d34104801309ca 0x264c4c487771412 0x1ce439d81d712fa) (w 0x3f450c8a930e6e 0x253c464805306c6 0x192401086b10256 0x15d4002800d0002))) (q (q (w 0x2400b828f002a 0xc940c780568027 0x36f441784d50086 0xa3c2ba807f0152) (w 0x9c006804b0012 0x2b41fc8db08043 0x226c04f822f0b52 0x23042e985190706)) (q (w 0x192401380211186 0x16c4319865d000a 0x4c0258997002a 0x4004828f001a) (w 0x63c0714021802e 0x184409862909aa 0x20dc6de8325067a 0x265c01088c90616)))) (q (q (q (w 0x5c14780130096 0x340008009002a 0x121c00040138006 0x56009800d1236) (w 0x28a005c00b0011 0x200bc00108e2 0x1aa010c00311a6 0x9c00080210016)) (q (w 0x5c00280011b82 0x12a002c013002a 0x2e00f800d0d62 0x3600189470001) (w 0x379402a83bb163d 0x2c33a80010012 0xd5c00680250036 0x384072811501ea))) (q (q (w 0x423880090d16 0x1400f812d004e 0x36001800b0cea 0xc943bb8cfb015d) (w 0xd5c4c180550f92 0xe0c57a81d505ea 0x432485d30aba 0x1400f812d011e)) (q (w 0x1ac00580090b62 0x400682650042 0xc005801f004e 0x3840728082801b) (w 0x4b4047868b0186 0xc0068005003e 0x342006c0010c36 0x2cf4027873b1402))))) (q (q (q (q (w 0xf406983251152 0x7243dd882d020a 0x2e407a82f503aa 0x23c2b489e106ae) (w 0x19d400f812d004e 0x34004828f139a 0x14003800b0002 0xd5c5dd40138006)) (q (w 0x4b40128049163a 0x1c006865d0cea 0x24c42d88633000a 0x2400f80270026) (w 0x4c03580030016 0x600f80270002 0x16001810b1271 0x1984000800f0661))) (q (q (w 0x1e24880010116 0x26495803f12c1 0x1e000800712c6 0x354c0038da31b19) (w 0x2e00080ee800f 0x256a006c3610d91 0x12cc1d286ad043e 0xcf404e8c3b0e0a)) (q (w 0x204c4e1811b16ea 0x1402f844f15ee 0x258c49584f9000e 0x24245b080010016) (w 0x29f2002cd530016 0xbd2003c03d01ba 0x24bc09f80cf0326 0x409a808f0116)))) (q (q (q (w 0x2e00280750922 0x4d4047837900b1 0x1e04e80068027 0x1b1c1ab82f5037a) (w 0x26400980ed0046 0x404497855f00f6 0x1d4320853917b6 0x404781350186)) (q (w 0x1400584910006 0x44053400b818a 0xbd40288193026e 0x3b400381bd05f2) (w 0x4c09a808f0186 0x2f6c0028963198a 0xc000800b0a72 0x1e0008330800b))) (q (q (w 0x1e003800f02c5 0x3aa005c0010356 0x2c27c801d1b46 0x1c4a289631256) (w 0x166a98001000a 0xcc01e80510021 0x2e09a808f0056 0x3e0008ded0009)) (q (w 0x12008c0011219 0x2141aa40138d6a 0x2eb423480910a26 0x1401d803700ba) (w 0x3dc00640158006 0x1e404984fb1076 0x17c43f98107002a 0xfa440b8187067a)))))) (q (q (q (q (w 0x2524327844f00be 0x16c433a8005004e 0xc000890d127a 0x4c4af890d153a) (w 0x233448f808d001e 0x3600286ab0002 0x3e002800100d1 0x3600784950019)) (q (w 0x30c068800b0219 0xec48f808d01c2 0x4002800d011e 0x439080050d56) (w 0x241a002c0050d56 0x258a005c0110d5a 0x2c00084990d6a 0x1234020400d8d5a))) (q (q (w 0x344af86ab12b6 0x2422005c0010016 0x448686ab0032 0xc0808938801b) (w 0x59c4a2400f8002 0x17c27c8813003a 0x12644b140119256 0x126400440138002)) (q (w 0x23bc00840098026 0x3c0048013000e 0x3634006800b0be6 0x1e006848f000a) (w 0x252402f8167102d 0x3c4355893d125e 0xc0028001004e 0x404a80068007)))) (q (w 0x1aac47b8002800b 0x4003800b000a 0xc00080648007 0x166d18003800e) (w 0x1aac00180010e41 0xa 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2751003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,Z985,(R u101 Z1932 101),(R u128 Z2887 128)⟩,⟨⟨(R Z270 u5 5),Z4021,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R (R Z2220 u108 108) u123 123),(R u128 Z3186 128)⟩,⟨⟨Z531,(R Z4107 u100 100),Z531,Z531⟩,Z1424,(R u112 Z2418 112),Z3508⟩,⟨(R u32 Z780 32),(R Z1603 u96 96),Z2666,Z3786⟩⟩,⟨⟨⟨Z35,Z3965,Z35,Z35⟩,Z1038,(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4039,Z336,Z336⟩,(R Z1230 u96 96),(R u37 Z2296 37),Z3251⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4125,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u85 Z1493 85),Z2554,Z3566⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,(R u21 Z1080 21),(R u112 Z2045 112),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1309 u28 28),(R Z2351 u48 48),Z3326⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,Z1518,Z2618,Z3619⟩,⟨Z923,Z1785,Z2790,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2148,(R u57 Z3112 57)⟩,⟨⟨Z491,Z4090,Z491,Z491⟩,(R Z1362 u28 28),Z2374,Z3433⟩,⟨⟨Z736,Z4165,Z736,Z736⟩,(R u32 Z1559 32),Z2650,Z3719⟩,⟨Z954,(R u101 Z1889 101),Z2829,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1013 u28 28),(R u101 Z1937 101),(R u57 Z2918 57)⟩,⟨⟨Z288,Z4026,Z288,Z288⟩,(R u32 Z1193 32),(R u44 Z2226 44),(R Z3209 u122 122)⟩,⟨⟨Z554,(R Z4111 u100 100),Z554,Z554⟩,(R (R Z1443 u76 76) u96 96),Z2427,Z3515⟩,⟨(R u32 Z791 32),(R u32 (R Z1627 u28 28) 32),Z2677,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3970,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z378,Z4044,Z378,Z378⟩,(R u57 Z1245 57),(R u101 Z2316 101),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,(R u32 Z1503 32),Z2565,Z3572⟩,⟨Z894,Z1729,(R u101 (R u85 Z2742 85) 101),Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1086 21),(R u112 Z2052 112),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1314 u28 28),(R u112 Z2358 112),Z3333⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,Z1533,Z2626,Z3645⟩,⟨Z927,Z1810,Z2797,Z3882⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4008,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1143 21),(R (R Z2166 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z503,Z4094,Z503,Z503⟩,(R Z1366 u28 28),Z2399,Z3439⟩,⟨Z749,(R u32 Z1563 32),Z2654,Z3742⟩,⟨Z962,(R u101 Z1895 101),Z2839,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,Z1201,(R u44 (R u12 Z2233 12) 44),(R Z3233 u64 64)⟩,⟨⟨Z558,Z4116,Z558,Z558⟩,(R u21 Z1461 21),(R u128 (R u112 Z2475 112) 128),Z3522⟩,⟨(R u112 Z812 112),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2684,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R u57 Z2950 57)⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,(R u121 Z1265 121),Z2325,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨Z647,Z4141,Z647,Z647⟩,Z1510,(R Z2589 u122 122),Z3578⟩,⟨Z899,Z1758,Z2764,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3993 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R u57 Z3015 57)⟩,⟨⟨Z459,(R Z4080 u100 100),Z459,Z459⟩,Z1328,(R u112 Z2366 112),Z3341⟩,⟨⟨Z715,Z4157,Z715,Z715⟩,Z1545,(R Z2641 u123 123),Z3660⟩,⟨Z932,Z1819,Z2806,Z3886⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4012,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1158 85),Z2170,(R u121 Z3150 121)⟩,⟨⟨(R Z507 u76 76),Z4098,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1375,(R u112 Z2409 112),Z3460⟩,⟨Z771,Z1591,Z2658,Z3756⟩,⟨Z971,Z1905,Z2856,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1029,(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,Z1218,(R u44 (R u12 Z2243 12) 44),(R u128 Z3239 128)⟩,⟨⟨(R u12 Z566 12),Z4120,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u85 Z1482 85),(R u57 Z2490 57),Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),(R Z2696 u100 100),Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2017,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z408 1),(R Z4053 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),Z2346,Z3319⟩,⟨⟨(R Z666 u69 69),Z4145,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1514 32),Z2594,Z3615⟩,⟨Z906,Z1771,Z2768,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),Z2112,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z472 12),Z4084,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1338 u122 122),(R u112 Z2370 112),Z3395⟩,⟨⟨Z721,Z4161,Z721,Z721⟩,(R u32 Z1554 32),(R Z2646 u123 123),Z3668⟩,⟨Z943,(R u37 Z1875 37),Z2814,Z3899⟩⟩,⟨⟨⟨Z179,Z4016,Z179,Z179⟩,(R u85 Z1168 85),Z2211,(R Z3180 u64 64)⟩,⟨⟨(R u12 Z519 12),Z4102,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1391 u123 123),(R u112 Z2414 112),Z3491⟩,⟨Z775,Z1597,Z2662,Z3778⟩,⟨Z981,(R u37 Z1910 37),(R Z2880 u64 64),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u101 Z1934 101),(R u57 Z2914 57)⟩,⟨⟨Z284,(R Z4022 u100 100),Z284,Z284⟩,(R u32 Z1187 32),(R (R Z2221 u108 108) u123 123),Z3192⟩,⟨⟨Z538,(R Z4108 u100 100),Z538,Z538⟩,Z1429,Z2421,Z3509⟩,⟨(R u32 (R u12 Z783 12) 32),(R u32 Z1608 32),Z2667,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,Z1235,(R u101 Z2304 101),Z3252⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1496,Z2560,Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3837⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u21 Z1081 21),(R u112 Z2046 112),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1310 u28 28),(R Z2352 u48 48),Z3327⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,Z1519,Z2619,Z3620⟩,⟨Z924,Z1787,Z2791,Z3879⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R u21 Z1133 21),Z2152,(R u57 Z3117 57)⟩,⟨⟨Z492,Z4091,Z492,Z492⟩,(R Z1363 u28 28),Z2382,Z3434⟩,⟨⟨Z745,Z4166,Z745,Z745⟩,(R u32 Z1560 32),Z2651,Z3722⟩,⟨Z956,(R u101 Z1890 101),Z2832,(R Z3906 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1014 u28 28),(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨Z291,Z4027,Z291,Z291⟩,(R u32 Z1197 32),(R u44 (R u12 Z2227 12) 44),Z3211⟩,⟨⟨Z555,(R Z4112 u100 100),Z555,Z555⟩,(R (R Z1445 u76 76) u96 96),(R u128 (R u112 Z2464 112) 128),Z3517⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2678,Z3816⟩⟩,⟨⟨⟨Z61,Z3971,Z61,Z61⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z395,Z4045,Z395,Z395⟩,(R u57 Z1248 57),(R u101 Z2317 101),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R Z643 u5 5),Z4130,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1504 32),Z2567,Z3574⟩,⟨Z896,Z1755,(R u101 (R u85 Z2745 85) 101),Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u112 Z2057 112),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1317,(R u112 Z2359 112),Z3334⟩,⟨⟨Z705,Z4154,Z705,Z705⟩,Z1536,Z2630,Z3649⟩,⟨Z928,Z1811,Z2798,Z3883⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4009,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1154,(R (R Z2167 u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z504,Z4095,Z504,Z504⟩,Z1369,Z2401,Z3446⟩,⟨Z761,Z1571,Z2655,Z3747⟩,⟨Z967,(R u101 Z1896 101),Z2849,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,Z1958,(R u57 Z2924 57)⟩,⟨⟨(R Z323 u5 5),Z4031,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1202 32),(R u44 Z2237 44),(R Z3234 u64 64)⟩,⟨⟨(R Z559 u76 76),Z4117,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u21 Z1467 21),(R u128 (R u112 Z2477 112) 128),Z3524⟩,⟨(R u112 Z818 112),Z1659,Z2686,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,(R u121 Z1268 121),Z2329,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z648,Z4142,Z648,Z648⟩,(R u32 Z1511 32),(R Z2591 u122 122),Z3579⟩,⟨Z901,(R Z1760 u100 100),Z2765,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u121 Z2100 121),Z3052⟩,⟨⟨(R u12 Z462 12),Z4081,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1331,(R u112 Z2367 112),Z3378⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,Z1546,(R Z2642 u123 123),Z3661⟩,⟨Z934,(R u44 Z1823 44),Z2811,Z3896⟩⟩,⟨⟨⟨Z160,Z4013,Z160,Z160⟩,(R u85 Z1159 85),(R u44 Z2175 44),Z3155⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1384,(R u112 Z2411 112),Z3465⟩,⟨Z772,Z1592,Z2659,Z3763⟩,⟨Z972,(R u37 Z1906 37),Z2859,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1031,(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨Z333,Z4036,Z333,Z333⟩,Z1220,(R (R u44 Z2244 44) u48 48),(R u128 Z3240 128)⟩,⟨⟨(R u12 Z570 12),Z4121,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u85 Z1487 85),(R u121 Z2516 121),Z3557⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2698 u100 100),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2023,(R u57 Z2955 57)⟩,⟨⟨Z429,Z4054,Z429,Z429⟩,Z1282,Z2347,Z3321⟩,⟨⟨(R Z668 u69 69),Z4146,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1515 32),Z2601,Z3616⟩,⟨Z908,Z1773,Z2770,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2117,Z3105⟩,⟨⟨(R u12 Z473 12),Z4087,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1339 u122 122),(R u112 Z2371 112),Z3401⟩,⟨⟨Z723,Z4162,Z723,Z723⟩,(R u32 Z1556 32),Z2647,Z3670⟩,⟨Z944,(R u37 Z1878 37),Z2815,Z3900⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4017,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1169 85),Z2214,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z520 12),(R Z4103 u100 100),(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1392 u123 123),(R u112 Z2415 112),Z3495⟩,⟨Z776,Z1598,Z2663,Z3780⟩,⟨Z982,(R u37 Z1911 37),(R Z2881 u64 64),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3949 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,Z990,(R u101 Z1935 101),(R u57 Z2915 57)⟩,⟨⟨Z285,Z4023,Z285,Z285⟩,(R u32 Z1190 32),(R Z2222 u123 123),Z3193⟩,⟨⟨Z550,(R Z4109 u100 100),Z550,Z550⟩,Z1435,Z2424,Z3510⟩,⟨(R u32 Z785 32),(R u32 Z1609 32),Z2674,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3968,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1040,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z346,Z4042,Z346,Z346⟩,(R u57 Z1239 57),(R u101 Z2310 101),(R Z3263 u123 123)⟩,⟨⟨Z619,Z4127,Z619,Z619⟩,Z1500,Z2562,Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3985,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),Z2047,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1311 u28 28),(R Z2355 u48 48),Z3328⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1520,Z2621,Z3642⟩,⟨Z925,Z1808,Z2792,Z3880⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4006,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1141 21),Z2161,(R u57 Z3118 57)⟩,⟨⟨Z495,Z4092,Z495,Z495⟩,(R Z1364 u28 28),Z2394,Z3436⟩,⟨⟨Z747,Z4167,Z747,Z747⟩,(R u32 Z1561 32),Z2652,Z3724⟩,⟨Z957,(R u101 Z1891 101),Z2837,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨⟨(R Z296 u69 69),Z4028,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1199 32),(R u44 Z2231 44),Z3231⟩,⟨⟨Z556,(R Z4113 u100 100),Z556,Z556⟩,(R (R Z1446 u76 76) u96 96),(R u128 (R u112 Z2469 112) 128),Z3519⟩,⟨Z805,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2680,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R u57 Z2947 57)⟩,⟨⟨Z400,Z4046,Z400,Z400⟩,(R u57 Z1251 57),(R u101 Z2320 101),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R Z644 u5 5),Z4131,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1506,Z2583,Z3575⟩,⟨Z897,Z1756,(R u101 (R u85 Z2746 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R Z2060 u100 100),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1322,Z2362,Z3337⟩,⟨⟨Z707,Z4155,Z707,Z707⟩,Z1543,Z2636,Z3652⟩,⟨Z929,(R Z1813 u100 100),Z2802,Z3884⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4010,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1156 85),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z505,Z4096,Z505,Z505⟩,Z1370,Z2402,Z3447⟩,⟨Z763,Z1572,Z2656,Z3752⟩,⟨Z969,(R u101 Z1898 101),Z2850,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨(R Z326 u5 5),Z4032,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1205,(R u44 (R u12 Z2238 12) 44),(R Z3235 u64 64)⟩,⟨⟨(R Z560 u76 76),Z4118,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1475 85),(R u112 (R Z2483 u108 108) 112),Z3525⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),Z2688,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),Z2009,(R u57 Z2952 57)⟩,⟨⟨Z404,Z4051,Z404,Z404⟩,(R u121 Z1271 121),Z2335,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨Z650,Z4143,Z650,Z650⟩,(R u32 Z1512 32),(R Z2592 u122 122),Z3610⟩,⟨Z903,(R Z1761 u100 100),Z2766,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z465,Z4082,Z465,Z465⟩,(R Z1336 u122 122),(R u112 Z2368 112),Z3384⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,(R Z1550 u96 96),(R Z2644 u123 123),Z3663⟩,⟨Z936,(R u44 Z1829 44),Z2812,Z3897⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4014,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1166 85),Z2181,Z3158⟩,⟨⟨(R u12 Z515 12),Z4100,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1389 u123 123),(R u112 Z2412 112),Z3467⟩,⟨Z773,Z1595,Z2660,Z3775⟩,⟨Z979,(R u37 Z1907 37),Z2860,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,(R u37 Z1970 37),(R u57 Z2929 57)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,Z1224,Z2276,(R u128 Z3245 128)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4122,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R u85 Z1488 85),Z2537,Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2699 u100 100),Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),Z2030,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2348,Z3322⟩,⟨⟨(R Z669 u69 69),Z4147,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1516 32),Z2615,Z3617⟩,⟨Z920,Z1775,Z2771,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u44 Z2130 44),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z475 12),Z4088,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1340 u122 122),Z2372,Z3428⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,(R u32 Z1557 32),Z2648,Z3689⟩,⟨Z945,(R u37 Z1882 37),Z2823,Z3902⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4018,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u85 Z1170 85),(R (R Z2217 u108 108) u123 123),(R Z3182 u64 64)⟩,⟨⟨(R u12 Z522 12),(R Z4104 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1393 u123 123),(R u112 Z2416 112),Z3500⟩,⟨Z777,Z1599,Z2664,Z3783⟩,⟨Z983,(R u37 Z1913 37),(R Z2884 u64 64),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3950,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1011 u28 28),(R u101 Z1936 101),(R u57 Z2916 57)⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R u32 Z1191 32),(R u44 Z2225 44),(R u128 Z3198 128)⟩,⟨⟨Z551,(R Z4110 u100 100),Z551,Z551⟩,(R (R Z1441 u76 76) u96 96),Z2426,Z3512⟩,⟨(R u32 (R u12 Z789 12) 32),(R u32 Z1614 32),Z2675,Z3792⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3969 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R u101 Z2311 101),(R u128 Z3291 128)⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,(R u32 Z1501 32),Z2563,Z3570⟩,⟨Z883,Z1726,(R u101 (R u85 Z2736 85) 101),Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u112 Z2051 112),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1312 u28 28),(R u112 Z2356 112),Z3331⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,Z1532,Z2623,Z3644⟩,⟨Z926,Z1809,Z2796,Z3881⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4007,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1142 21),(R (R Z2164 u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨Z502,Z4093,Z502,Z502⟩,(R Z1365 u28 28),Z2398,Z3437⟩,⟨Z748,(R u32 Z1562 32),Z2653,Z3727⟩,⟨Z959,(R u101 Z1894 101),Z2838,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1200 32),(R u44 (R u12 Z2232 12) 44),(R Z3232 u64 64)⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,(R u21 Z1449 21),(R u128 (R u112 Z2471 112) 128),Z3521⟩,⟨(R u112 Z807 112),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2682,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R u57 Z2948 57)⟩,⟨⟨Z401,Z4047,Z401,Z401⟩,Z1256,(R u101 Z2322 101),(R u128 Z3301 128)⟩,⟨⟨Z645,Z4132,Z645,Z645⟩,Z1507,(R Z2588 u122 122),Z3577⟩,⟨Z898,Z1757,Z2753,Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨⟨Z455,(R Z4079 u100 100),Z455,Z455⟩,Z1325,Z2365,Z3339⟩,⟨⟨Z708,Z4156,Z708,Z708⟩,Z1544,Z2639,Z3653⟩,⟨Z930,(R Z1814 u100 100),Z2803,Z3885⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4011,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1157 85),(R (R Z2169 u108 108) u122 122),(R u121 Z3144 121)⟩,⟨⟨(R Z506 u76 76),Z4097,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1372,(R Z2404 u48 48),Z3456⟩,⟨Z764,Z1579,Z2657,Z3753⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),Z2851,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1026,(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨⟨Z331,Z4033,Z331,Z331⟩,Z1214,(R u44 (R u12 Z2239 12) 44),(R Z3236 u64 64)⟩,⟨⟨(R Z562 u76 76),Z4119,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u85 Z1481 85),Z2488,Z3540⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2691,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),Z2011,(R u57 Z2953 57)⟩,⟨⟨Z405,Z4052,Z405,Z405⟩,(R u121 Z1274 121),Z2339,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z657,Z4144,Z657,Z657⟩,(R u32 Z1513 32),(R Z2593 u122 122),Z3614⟩,⟨Z904,Z1765,Z2767,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u128 Z3096 128)⟩,⟨⟨(R u12 Z471 12),Z4083,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1337 u122 122),(R u112 Z2369 112),Z3388⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,Z1553,(R Z2645 u123 123),Z3665⟩,⟨Z941,Z1841,Z2813,Z3898⟩⟩,⟨⟨⟨Z173,Z4015,Z173,Z173⟩,(R u85 Z1167 85),Z2196,(R Z3179 u64 64)⟩,⟨⟨(R u12 Z518 12),Z4101,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1390 u123 123),(R u112 Z2413 112),Z3488⟩,⟨Z774,Z1596,Z2661,Z3776⟩,⟨Z980,(R u37 Z1908 37),Z2863,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨Z335,(R Z4038 u100 100),Z335,Z335⟩,Z1227,(R u37 Z2278 37),(R u128 Z3247 128)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4123,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R u85 Z1490 85),Z2541,Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R Z2033 u48 48),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,Z2349,Z3325⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,Z2616,Z3618⟩,⟨Z922,Z1782,Z2776,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2135,(R u57 Z3111 57)⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,Z1341,Z2373,Z3432⟩,⟨⟨Z731,Z4164,Z731,Z731⟩,(R u32 Z1558 32),Z2649,Z3690⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),Z2824,Z3904⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4020,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u85 Z1171 85),(R (R Z2219 u108 108) u123 123),(R Z3184 u64 64)⟩,⟨⟨Z528,(R Z4106 u100 100),Z528,Z528⟩,Z1422,(R u112 Z2417 112),Z3501⟩,⟨(R u12 Z778 12),(R Z1601 u96 96),Z2665,Z3784⟩,⟨Z984,(R u37 Z1915 37),(R Z2885 u64 64),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
