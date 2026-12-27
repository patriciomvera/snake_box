import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2742596 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607919) (lf 6510338129) (lf 3227941)) (node (lf 783713206245908614) (lf 139100905971885) (lf 136904835915945) (lf 3342703)) (node (lf 981871590655615122) (lf 7315628109) (lf 9445818464107210014928) (lf 117658348077086)) (node (lf 6641602578041397330052) (lf 999917328870719638) (lf 1153060609606910140) (lf 138550545711156))) (node (node (node (lf 4630683653) (lf 17047576702) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 107598678076773038304280644) (lf 3391797)) (node (lf 10403111059) (lf 17248559295) (lf 1925347) (lf 3506553)) (node (lf 86441664369572614550798358) (lf 14966989007) (lf 111830139851395718072385586) (lf 1597475)) (node (lf 10920688686960707141640) (lf 68725718605853) (lf 1153061709118554302) (lf 1597512))) (node (node (lf 13355786375) (lf 12953493673) (lf 128108608413863) (lf 3342661)) (node (lf 1482901) (lf 1613893) (lf 139104127393965) (lf 3539327)) (node (lf 15100813471) (lf 132506252353741) (lf 8523800679) (lf 16643981347)) (node (lf 4094042157) (lf 14832738461) (lf 141304224751809) (lf 17046683715))) (node (node (lf 9887797121271134789636) (lf 16845856923) (lf 66527500754985) (lf 3539297)) (node (lf 14429708439) (lf 40136939708425) (lf 140203907735727) (lf 10469572636)) (node (lf 417827) (lf 14765670596) (lf 17114833147) (lf 131952670539816)) (node (lf 7449468967) (lf 123710025162959) (lf 3293443) (lf 15772336214)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 1153045214564942032) (lf 3375401)) (node (lf 82209907356971112272592904) (lf 8523341883) (lf 136905372803241) (lf 3457393)) (node (lf 33537051025429) (lf 15906513101) (lf 9445818464106941382832) (lf 10604077086)) (node (lf 2751782919) (lf 8120967241) (lf 2089087) (lf 1572936))) (node (node (node (lf 11074117765) (lf 138555109113976) (lf 11074117765) (lf 11074117765)) (lf 11363716799950764785700) (lf 130307766132933) (lf 3522869)) (node (lf 1220629) (lf 12953460897) (lf 68727060930637) (lf 3375485)) (node (lf 8191075032088930599054) (lf 16040714439) (lf 1728691) (lf 1335368)) (node (lf 10920940892388331913224) (lf 15101305051) (lf 141304359002361) (lf 15033983072))) (node (node (lf 13356032135) (lf 2039989) (lf 1044962122311188646) (lf 3244363)) (node (lf 12147925125) (lf 13758931077) (lf 1957999) (lf 13087408144)) (node (lf 10805813393) (lf 1080987069898670284) (lf 974951) (lf 17046683683)) (node (lf 11879686309) (lf 69825498701915) (lf 141303956250849) (lf 15301640264))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 66527500738633) (lf 3375461)) (node (lf 10134659209) (lf 1679555) (lf 131407143362735) (lf 15771861020)) (node (lf 1466531) (lf 14765555860) (lf 17114816699) (lf 12886376500)) (node (lf 11745419407) (lf 123710025097375) (lf 3514795) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 132504104607889) (lf 1153045214430625952) (lf 3522857)) (node (lf 7674638256168252850312) (lf 69823216607263) (lf 1117024664621449384) (lf 3473779)) (node (lf 88521223397525) (lf 13758931085) (lf 958515) (lf 138549069316126)) (node (lf 6912532487) (lf 14832853147) (lf 14093884496544902529118) (lf 15436611686))) (node (node (lf 13221798021) (lf 11363716799950764670996) (lf 1044961022799544484) (lf 3473719)) (node (lf 12147925139) (lf 565315) (lf 139104396091621) (lf 3473789)) (node (lf 53328528793629) (lf 8781650092566125265038) (lf 8121131061) (lf 15033720928)) (node (lf 1532077) (lf 14832853149) (lf 141304358969585) (lf 15436636262))) (node (node (lf 22541129293829) (lf 2039977) (lf 62129454243941) (lf 3490135)) (node (lf 5838659603) (lf 56630687899719) (lf 69826438291535) (lf 86871887822876)) (node (lf 123708011454621) (lf 6107586579) (lf 17181909224) (lf 11274838056)) (node (lf 11611185293) (lf 69825364451359) (lf 9482770506747171700928) (lf 16107044936))) (node (node (lf 918828892453707908) (lf 68723570745373) (lf 66528037642281) (lf 3539301)) (node (lf 1220745) (lf 1794255) (lf 1974385) (lf 10603487262)) (node (lf 55528357437477) (lf 52232641470487) (lf 14020088513050675347548) (lf 117659824472116)) (node (lf 1450033) (lf 140202699612319) (lf 3522833) (lf 15772418144)))) (node (node (node (node (lf 1409359877) (lf 16644923512) (lf 1409359877) (lf 1409359877)) (lf 3959857203) (lf 15504023779) (lf 3309867)) (node (lf 82814444134824463330082835) (lf 140200686117039) (lf 876643) (lf 3408249)) (node (lf 8117414157133615939732) (lf 7449747535) (lf 1007715) (lf 12080021539)) (node (lf 127005338427527) (lf 16846119067) (lf 14093884494345342271550) (lf 16644571256))) (node (node (lf 2617434119) (lf 1396180759832051750) (lf 108203214782563847118798918) (lf 3178813)) (node (lf 10537312389) (lf 1614019) (lf 139104396091565) (lf 3383707)) (node (lf 106113677910173) (lf 62128917192777) (lf 8523817079) (lf 1925155)) (node (lf 1925307) (lf 139103322218701) (lf 141304358904001) (lf 16643981379))) (node (node (lf 756683911430455428) (lf 12819341499) (lf 66528037642343) (lf 3375457)) (node (lf 10256777031044682629126) (lf 127008023044231) (lf 140203907735783) (lf 98966515908636)) (node (lf 123708011454609) (lf 14698602707) (lf 8389615675) (lf 123156577386536)) (node (lf 1433647) (lf 105785658228184424664121374) (lf 3187075) (lf 123159664394326))) (node (node (lf 96216999387271) (lf 139101174472885) (lf 136904835916005) (lf 3457383)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 12886196254)) (node (lf 55528894275589) (lf 122060220809414) (lf 114852565098911132447113276) (lf 12080472116)) (node (lf 62125695639569) (lf 140202699514015) (lf 3490077) (lf 139653010145376))))) (node (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 132503030849681) (lf 12986944728738600452128) (lf 3309861)) (node (lf 927837190414786694) (lf 7084401006900703232156) (lf 136905372803301) (lf 3375473)) (node (lf 981886983818403986) (lf 7315496973) (lf 9445818464107210014896) (lf 123155906297886)) (node (lf 8412490009117514285188) (lf 6510272585) (lf 1153060609606779068) (lf 139650057355316))) (node (node (node (lf 9463472261) (lf 136355548954736) (lf 9463472261) (lf 9463472261)) (lf 837768498751226002) (lf 107598678076773038304280612) (lf 3424565)) (node (lf 12013723795) (lf 12953559217) (lf 2056427) (lf 3539321)) (node (lf 86441664369572614550765582) (lf 16040730831) (lf 2056419) (lf 1335363)) (node (lf 10920940892388331929636) (lf 68725987057741) (lf 1153061709118423230) (lf 14362001475))) (node (node (lf 13355835527) (lf 1581237) (lf 127008828350631) (lf 3457353)) (node (lf 99516339626117) (lf 55530236715013) (lf 8855504637150434525356) (lf 10939924496)) (node (lf 106113677910161) (lf 123709085556881) (lf 8523800663) (lf 16644333688)) (node (lf 7315267629) (lf 16980353181) (lf 141304224686305) (lf 17047249022))) (node (node (lf 86321394720901) (lf 1548349) (lf 57731273269289) (lf 3228003)) (node (lf 14429642887) (lf 99135754491495030974873608) (lf 132507191861423) (lf 117658213859356)) (node (lf 811043) (lf 14765670548) (lf 16980599003) (lf 136350717116456)) (node (lf 7449600047) (lf 140202833862871) (lf 3326211) (lf 131955757547606)))) (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 1013431976714698912) (lf 3408169)) (node (lf 114908697059465) (lf 4228243487) (lf 1080992019110461608) (lf 3482023)) (node (lf 33537050976269) (lf 14027432077) (lf 9445818463007429755056) (lf 15771877406)) (node (lf 6912548903) (lf 6376104027) (lf 69827243663455) (lf 14362869846))) (node (node (node (lf 13221601413) (lf 139654620758136) (lf 13221601413) (lf 13221601413)) (lf 11363716799950764785684) (lf 130307497435301) (lf 3359031)) (node (lf 29139004465171) (lf 17248559281) (lf 68727060930605) (lf 3391869)) (node (lf 8191210140627843104918) (lf 13893165199) (lf 137454121795762) (lf 14362001443)) (node (lf 128104984289447) (lf 139103322218715) (lf 141304359002353) (lf 15301640259))) (node (node (lf 1122313) (lf 1581225) (lf 1071984270166769830) (lf 3293515)) (node (lf 1237015) (lf 15369543813) (lf 69826572574823) (lf 117657408552976)) (node (lf 12953329821) (lf 1080978823360118928) (lf 974935) (lf 17046986878)) (node (lf 12685025453) (lf 69825498701903) (lf 141303956250817) (lf 15435874376))) (node (node (lf 95118293049477) (lf 33538661785629) (lf 66527500738601) (lf 3391845)) (node (lf 1237141) (lf 1794253) (lf 8855513644349823500462) (lf 136349911810076)) (node (lf 1859747) (lf 1761367) (lf 16846119099) (lf 12080144436)) (node (lf 16040452263) (lf 140202833862815) (lf 3547567) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 16107044971) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 1859683) (lf 3162411)) (node (lf 7674638256168252833928) (lf 106115691405471) (lf 1925227) (lf 3539315)) (node (lf 103914386186389) (lf 15906611405) (lf 1007735) (lf 139648580960286)) (node (lf 88859811084653856798556166) (lf 16846151899) (lf 14093884496544902529086) (lf 1572971))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 1062975421309026468) (lf 3506487)) (node (lf 1220755) (lf 581699) (lf 132507057823949) (lf 3506557)) (node (lf 1297054836638056464) (lf 1712209) (lf 8389566565) (lf 15302156388)) (node (lf 1925293) (lf 15101305037) (lf 141304358969569) (lf 1925187))) (node (node (lf 40134926016521) (lf 136352328220840) (lf 66527500755045) (lf 3539287)) (node (lf 2080563207) (lf 127008023109831) (lf 69826438291503) (lf 10469269532)) (node (lf 12953329809) (lf 1761491) (lf 2056315) (lf 13087604776)) (node (lf 15906218149) (lf 69825364418639) (lf 9482770506746634698944) (lf 16643981384))) (node (node (lf 17043571204103) (lf 11658617006051033448476) (lf 62129453998121) (lf 3359079)) (node (lf 87970997764232) (lf 1925327) (lf 62129856946281) (lf 10940039198)) (node (lf 29139809902597) (lf 103367511432038389123694614) (lf 14020088513050675347516) (lf 123157382692916)) (node (lf 62125695688745) (lf 140202699579599) (lf 3490067) (lf 131956428636256)))) (node (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 483379) (lf 8634112179769926238370) (lf 3326251)) (node (lf 10134659219) (lf 140200686117023) (lf 1007723) (lf 3424633)) (node (lf 8117414157133615890572) (lf 7449731143) (lf 1007667) (lf 12080930868)) (node (lf 783718705347707014) (lf 9224371956933029675162) (lf 115457101795695841518534718) (lf 16913006716))) (node (node (lf 4764917767) (lf 1396180759832051734) (lf 108203214782563847118798886) (lf 3547567)) (node (lf 1286293) (lf 1630403) (lf 132507057627309) (lf 3408255)) (node (lf 123705863954589) (lf 62127843385361) (lf 8121147495) (lf 1925283)) (node (lf 1053944579064430754) (lf 123709890863261) (lf 141304358772929) (lf 16644595832))) (node (node (lf 1155085) (lf 12685107355) (lf 62129454243913) (lf 3408225)) (node (lf 10671546515) (lf 963883583311200390) (lf 132507192058063) (lf 12886179868)) (node (lf 1335331) (lf 14430134419) (lf 8523833435) (lf 125355600674856)) (node (lf 3288719399) (lf 123710025195735) (lf 3227907) (lf 125358687682646))) (node (node (lf 96217938927759) (lf 106115557073053) (lf 128108608659625) (lf 3539303)) (node (lf 120407194837147) (lf 1679437) (lf 13577312604388730732592) (lf 10603749406)) (node (lf 88255274378863047984037892) (lf 122060220809366) (lf 14020088509751603462204) (lf 15772057652)) (node (lf 11216124826914795126800) (lf 9371954918371161129118) (lf 3490079) (lf 126459138850916))))) (node (node (node (node (node (lf 1204357) (lf 139653278580836) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 123710025212113) (lf 3211559)) (node (lf 927837191354310790) (lf 1564735) (lf 132506789388457) (lf 3408241)) (node (lf 981886983952621714) (lf 14027432133) (lf 8892402629997261095088) (lf 125354929586206)) (node (lf 1368103) (lf 8120967255) (lf 1139548160517701820) (lf 1572931))) (node (node (node (lf 11074084997) (lf 138554572243056) (lf 11074084997) (lf 11074084997)) (lf 1482805) (lf 107598678058756990325784612) (lf 3473717)) (node (lf 14161240211) (lf 12953559201) (lf 1941613) (lf 3187075)) (node (lf 105014166282395) (lf 14027448463) (lf 2056403) (lf 1597603)) (node (lf 10920940888539839889416) (lf 68725987057693) (lf 1153061708313116862) (lf 14362894422))) (node (node (lf 11208417415) (lf 16711688373) (lf 1071984270166999238) (lf 3490121)) (node (lf 10537312389) (lf 11953832472922519257092) (lf 9298240007368015970476) (lf 98965710602256)) (node (lf 123705863954577) (lf 132505178579089) (lf 1040503) (lf 16912449571)) (node (lf 7315234853) (lf 9298167940976811278492) (lf 141304224686273) (lf 14362001480))) (node (node (lf 95117487743109) (lf 33539064504349) (lf 66528037642341) (lf 3309923)) (node (lf 118208171532435) (lf 12175328519692063703106) (lf 140203773452495) (lf 123155772080156)) (node (lf 1351843) (lf 14094467220) (lf 16980598971) (lf 138549740404776)) (node (lf 11879702695) (lf 123710025162911) (lf 3350935) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 1153045214564941984) (lf 3424553)) (node (lf 6493974569610265067656) (lf 8523341871) (lf 1117020816129425576) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 1007733) (lf 131951999451166)) (node (lf 56627600613383) (lf 14967087323) (lf 69827243663423) (lf 15033958496))) (node (node (node (lf 11074183301) (lf 139654889193596) (lf 11074183301) (lf 11074183301)) (lf 11363716796102272647188) (lf 1062977070778040516) (lf 3408183)) (node (lf 29139004465157) (lf 9445602264933595480224) (lf 68726792429613) (lf 3416479)) (node (lf 8191210140627843072142) (lf 16040845519) (lf 8389599349) (lf 14362632278)) (node (lf 10994736881380318609442) (lf 123709890977949) (lf 141304359002337) (lf 15302418532))) (node (node (lf 22541129293831) (lf 16711688361) (lf 1071983720075411622) (lf 3342667)) (node (lf 2080563219) (lf 1026932878448541828) (lf 69826572574799) (lf 15771762704)) (node (lf 15100813469) (lf 1728595) (lf 2039929) (lf 98967321215016)) (node (lf 15906250925) (lf 69825498701855) (lf 141303956119745) (lf 876616))) (node (node (lf 112711552966797) (lf 68723570810925) (lf 57731139051561) (lf 3424613)) (node (lf 1319063) (lf 1925325) (lf 9372026984762365821102) (lf 138548935098396)) (node (lf 1351717) (lf 6376054855) (lf 2072701) (lf 13087703092)) (node (lf 12819226767) (lf 140202699612375) (lf 3383707) (lf 126458870415456)))) (node (node (node (node (lf 873787397950718084) (lf 16108052592) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855234388183685070992) (lf 6913040483) (lf 3195179)) (node (lf 1543675923) (lf 140200686117051) (lf 893035) (lf 3252619)) (node (lf 103914654638229) (lf 1695823) (lf 974947) (lf 11274616867)) (node (lf 127005338443943) (lf 14967070875) (lf 14093884496544902398014) (lf 1925312))) (node (node (lf 1105927) (lf 4228276263) (lf 1892455) (lf 3522871)) (node (lf 10537312403) (lf 680003) (lf 132507057823917) (lf 3539325)) (node (lf 1297089471455674396) (lf 62127843418185) (lf 8389566517) (lf 15435874339)) (node (lf 1532079) (lf 16980386013) (lf 141304358969537) (lf 16107044931))) (node (node (lf 9731907719) (lf 4228358203) (lf 57731273498697) (lf 3211615)) (node (lf 5838725143) (lf 118211393151111) (lf 110620845065368920025317422) (lf 10940022812)) (node (lf 15100813457) (lf 1794259) (lf 8523849851) (lf 11274879016)) (node (lf 12684992653) (lf 69825364418591) (lf 9482761497348356702400) (lf 16912449608))) (node (node (lf 25840603766799) (lf 139101174472891) (lf 66527500509225) (lf 3408231)) (node (lf 17044376608787) (lf 1794243) (lf 13577312605488510992464) (lf 92369580261406)) (node (lf 55528894308389) (lf 118211661586583) (lf 14020088513050675216444) (lf 125356405981236)) (node (lf 26941055115281) (lf 122609976598687) (lf 3178773) (lf 136354475212896)))) (node (node (node (node (lf 1409392645) (lf 16913358972) (lf 1409392645) (lf 1409392645)) (lf 417811) (lf 1876069) (lf 3178801)) (node (lf 10403094675) (lf 864796144299262110) (lf 1941739) (lf 3449251)) (node (lf 1302559) (lf 7449731087) (lf 811091) (lf 1572899)) (node (lf 1384489) (lf 1810525) (lf 141304358887647) (lf 17047224446))) (node (node (lf 9597689991) (lf 1396180759026647062) (lf 108203214755541699262988326) (lf 3227973)) (node (lf 12147925125) (lf 1728707) (lf 139104127590605) (lf 3441023)) (node (lf 10805829777) (lf 132506252353743) (lf 8121147479) (lf 16107044899)) (node (lf 1417261) (lf 139103322218653) (lf 141304224751857) (lf 16912449603))) (node (node (lf 15944059559941) (lf 12819325083) (lf 62129454243881) (lf 3490145)) (node (lf 14429642899) (lf 1035941177349128326) (lf 132507192058031) (lf 10469531676)) (node (lf 303139) (lf 14698569875) (lf 8523833403) (lf 126455112319016)) (node (lf 4228259887) (lf 140202833862875) (lf 3252619) (lf 126458199326806))) (node (node (lf 113810124972175) (lf 139101174472877) (lf 136905372803303) (lf 3178861)) (node (lf 120409073901723) (lf 7315529805) (lf 132507192107217) (lf 13087522846)) (node (lf 125905692598437) (lf 118211594469526) (lf 141304224768221) (lf 131953475846196)) (node (lf 132503030849705) (lf 9371950412022486253726) (lf 3211553) (lf 15772450916))))) (node (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 141302345490593) (lf 3309863)) (node (lf 1187857) (lf 4228341791) (lf 136904835899561) (lf 3441009)) (node (lf 1286173) (lf 14832771277) (lf 9445818464107209818288) (lf 126454441230366)) (node (lf 3154452519) (lf 8120885321) (lf 1153060608667254972) (lf 1597632))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 11363464594523139899412) (lf 107598678076773038304034852) (lf 3506485)) (node (lf 7748434236364146507923) (lf 17248559293) (lf 68727060930661) (lf 3219847)) (node (lf 105014166282391) (lf 14966972615) (lf 1859795) (lf 589859)) (node (lf 10920940892388331929608) (lf 68725718491165) (lf 1148555359906676926) (lf 15033172035))) (node (node (lf 13355901063) (lf 1482921) (lf 1071984270166999206) (lf 3195211)) (node (lf 12147990677) (lf 15369609413) (lf 9298226494919463764140) (lf 12886081552)) (node (lf 123708011454623) (lf 132506252353681) (lf 7986798679) (lf 16912769148)) (node (lf 7315365933) (lf 1826911) (lf 141304224555201) (lf 15033172040))) (node (node (lf 95118293082253) (lf 68723570860085) (lf 62129454227497) (lf 3342691)) (node (lf 118208171532423) (lf 1695949) (lf 140203773452463) (lf 126454307012636)) (node (lf 1368227) (lf 120960373522580) (lf 17114816731) (lf 139649252048936)) (node (lf 12819226791) (lf 140202833862863) (lf 3416479) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 1153045214564843680) (lf 3457321)) (node (lf 7674638256168252850316) (lf 8523341855) (lf 1117024664621465768) (lf 3391859)) (node (lf 85837127663781805736230924) (lf 15906480325) (lf 958563) (lf 136350046027806)) (node (lf 6912598055) (lf 16846135515) (lf 69826975227999) (lf 15302393956))) (node (node (lf 13221666949) (lf 93091568025196665124454420) (lf 1062977070778040484) (lf 3424567)) (node (lf 1243008891726479364) (lf 1597507) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 18144022470673) (lf 14966972559) (lf 8121131109) (lf 15033172003)) (node (lf 1433773) (lf 16980353243) (lf 141304359002305) (lf 15435874371))) (node (node (lf 40134925950983) (lf 2040001) (lf 1908841) (lf 3473751)) (node (lf 47830836371475) (lf 1630279) (lf 69826572574767) (lf 136349106503696)) (node (lf 106113677893777) (lf 5839151123) (lf 1693419988264583272) (lf 12886278184)) (node (lf 12684992677) (lf 69825364451415) (lf 141303419248833) (lf 1925192))) (node (node (lf 918828891648401540) (lf 68723570810909) (lf 66528037642313) (lf 3457381)) (node (lf 1319061) (lf 1695939) (lf 9372022478413690945710) (lf 139648446742556)) (node (lf 29140078370853) (lf 5839052823) (lf 68726792364093) (lf 12080185396)) (node (lf 16040583343) (lf 122610245099679) (lf 3178765) (lf 15033262176)))) (node (node (node (node (lf 1089541) (lf 16643981419) (lf 1089541) (lf 1089541)) (lf 434227) (lf 106993846205060452603936802) (lf 3244331)) (node (lf 1812111379) (lf 106115691307167) (lf 909419) (lf 3375481)) (node (lf 6936696433977169445004) (lf 6376005711) (lf 974899) (lf 11275624488)) (node (lf 127004935774343) (lf 14698569883) (lf 14093884496544365527102) (lf 16107700336))) (node (node (lf 4764803079) (lf 1396149972701069334) (lf 61029808136231) (lf 3391803)) (node (lf 12147925139) (lf 811075) (lf 139104396091597) (lf 3359103)) (node (lf 10805829789) (lf 62128917192781) (lf 7852564533) (lf 15436374118)) (node (lf 1925295) (lf 15101304989) (lf 141304358904033) (lf 16107724912))) (node (node (lf 9731907717) (lf 94905178124558541550665754) (lf 57731273498665) (lf 3318163)) (node (lf 5838659591) (lf 127007486173319) (lf 110621361574202983892762670) (lf 92369446043676)) (node (lf 15101075617) (lf 1728659) (lf 8389615707) (lf 117659019165736)) (node (lf 15906349229) (lf 69825364353055) (lf 3162371) (lf 17046683720))) (node (node (lf 87420906365063) (lf 139100906021045) (lf 132506789404901) (lf 3424615)) (node (lf 32437673631771) (lf 1925339) (lf 13577312605488510992432) (lf 98966650126366)) (node (lf 55528088969221) (lf 122609976533143) (lf 14020088513050138345532) (lf 126455917625396)) (node (lf 62125695672361) (lf 140202699579551) (lf 3277079) (lf 138553498501216)))) (node (node (node (node (lf 2483200005) (lf 17046683755) (lf 2483200005) (lf 2483200005)) (lf 12148170899) (lf 59930162274341) (lf 3375413)) (node (lf 12013707411) (lf 12953575601) (lf 1958123) (lf 3473785)) (node (lf 34636696870935) (lf 14027448519) (lf 811059) (lf 1573027)) (node (lf 26940786663461) (lf 68725987057755) (lf 1153061709118554334) (lf 589891))) (node (node (lf 10134560903) (lf 1396180759831953430) (lf 108203214782563847118569510) (lf 3293509)) (node (lf 1220741) (lf 1859779) (lf 139104127590573) (lf 3473791)) (node (lf 12953329823) (lf 123709085573265) (lf 991351) (lf 16107462768)) (node (lf 3288703013) (lf 16980353229) (lf 141304224751841) (lf 16913031292))) (node (node (lf 24740957921293) (lf 12550824091) (lf 66527500755017) (lf 3514795)) (node (lf 10671546503) (lf 4899528773) (lf 140203907735759) (lf 13087506460)) (node (lf 319523) (lf 14832787653) (lf 8255135803) (lf 15771959336)) (node (lf 7449485359) (lf 123710025195679) (lf 3260675) (lf 14362173526))) (node (node (lf 113810124955783) (lf 139101174472861) (lf 132506789404841) (lf 3285391)) (node (lf 837756402579759250) (lf 7315497029) (lf 132506789224625) (lf 10603790366)) (node (lf 125905424130181) (lf 122060220711062) (lf 1153060609606910172) (lf 136351522422836)) (node (lf 106114751783057) (lf 1843297) (lf 3178789) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa3c417c5550b29 0xa640dd48318a8a 0x16ec2084833852a 0x19ae356866a906b) (w 0xde2037c31100dd 0x147c11e483787e6 0x1ae43154839887a 0x20f61e688309077)) (q (w 0x196c41fc6ad0d55 0xa340c382388cb7 0x17fc30b817b035a 0x175c2ed85d90bba) (w 0x164a2ffc5450002 0x14942cf48418996 0x12c401782cc9087 0x158c2bf836106c6))) (q (q (w 0x27407f484586aa 0x146c11d41118222 0x2d400a48478b2a 0x21261b08363005e) (w 0x15fc425c52506c5 0x213e10b823a909b 0x15842bf485181aa 0x2156070837a90a7)) (q (w 0x1aa442bc6b90d6d 0x36c06f801490b3 0x15c441f868490b7 0x9443a7485d89ea) (w 0x16a4429485f8f32 0x1e04258877490c3 0x16fc3c648638efa 0x17343cd48658b82)))) (q (q (q (w 0x1d3a433c8650fee 0x6ea123c2470486 0x1a5a149c293052e 0x160a14bc6b70d72) (w 0xd8a434c5610b5e 0x93c42f486b8182 0x16d42d4879a90db 0x20b42e0879c90df)) (q (w 0x92c3b1486f90de 0x1c0a42fc85f10da 0x160a438c157027e 0x1a3429048738ac2) (w 0x16ec206468d8bda 0x21de0a383eb10eb 0x13e2311c69d0c45 0x143c2a7487988b2))) (q (q (w 0x20ac2d7879890f7 0x187a437c86f1052 0x13642d0487d9076 0x100c32f865c90ff) (w 0x22061f2837a8cbb 0x21ca441c5610b01 0x1ae435448858b5a 0x222606086d8910f)) (q (w 0x222e36d824b0dad 0x8b2315c62b0471 0x1444113488d842e 0x3043a642278462) (w 0x144635c86828463 0x17e2447c4b10b0d 0x92c3a645e98bd2 0x192a123c2470ed2))))) (q (q (q (q (w 0x6b417286190cae 0x2de05b80148bf3 0x4b2448c2790b05 0x179430d4893827e) (w 0x1ab434c461b835a 0xd4c1b148958c42 0x226614d812c912f 0x215244dc51f0849)) (q (w 0x4dc079485587ee 0x222605d8888826f 0xbe244ec3c306c5 0x188244fc3b10782) (w 0x1eec00a48a18d5a 0x55c3b447bb8e86 0x55c3c548a38ee6 0x52c3c648a58fb2))) (q (q (w 0x12942c348a7829a 0x22ae1f2837e9153 0x19a4456c6b90ce5 0xe6a458c43d115f) (w 0xee420448b38ac6 0x186630c81ac916b 0x22de0a083eb081d 0x1032288c5110d6d)) (q (w 0xca427746b78722 0xe3418682f89173 0x103c20883271177 0x51c1f58898917b) (w 0x38c06e80149133 0x1bcc37e8014917f 0x38407180dd0dfb 0x1e9442d87009183)))) (q (q (q (w 0x43a42dc8c10e5a 0x188c357410f874a 0x212644f88488c47 0x15d244fc69d0d5d) (w 0x32405b48c38c46 0x3261d28574816f 0x231605f80b30029 0xd92463c24f0f15)) (q (w 0xe3c1e248c98596 0xd941b188490592 0xdd445f82230a56 0xffc15d80eb01ba) (w 0x21261a9837a86eb 0x23141b288bb06c5 0xdd445dc35306f6 0x6dc0da82bb0492))) (q (q (w 0x67402481670336 0x88c2be852a917f 0x22ec07580dd06c6 0x6d40db857d86a6) (w 0x6740b382490336 0xb4c02482bb117e 0xdd245fc443118e 0x1d7c0da88bb0afa)) (q (w 0xaec12482510336 0x231c169804902ce 0x11042a888bf0886 0x1884356860a86eb) (w 0x110e12787888883 0xdd61ba857d8706 0x8a22b5c56b0a55 0x14d413783a51186)))))) (q (q (q (q (q (w 0x22fe2b0859e9177 0x18be35e869d0c5d 0x176a461c5950472 0x231600086170d2a) (w 0x10b421881d30989 0xa0614081ba9197 0x1836343869d0c19 0x232a13bc2770501)) (q (w 0x85c11442818596 0x233e28c8422919b 0x1092468c2170471 0x17942f148d382ea) (w 0x179632f86508bc7 0x68a328c5530b29 0xa3c46148d582ea 0x235e2aa8545079a))) (q (q (w 0x23660ba846d0849 0x73628481cd0a01 0x131a428c54b10a1 0x6ea280c501039a) (w 0x197c32248db8ad2 0x17742ed80008c8b 0x17762f6862a8bb7 0x18d22f6c5eb0c21)) (q (w 0x17ac31446118bd6 0x18a646281ac8bd7 0x8e230bc6170359 0x1464210462b8a3e) (w 0x192632482e48c6b 0x190a344c68b0d11 0x175c00046438d16 0x1a2c30745d78bb2)))) (q (q (q (w 0x183e25188da8bb3 0x8da462c5610b41 0x8f211bc23f0a2e 0xe741b1423f842e) (w 0xb2c21845178152 0x2376147870c91b7 0x237e0ba846d0349 0x32c470c3c706f5)) (q (w 0xb6e15d82da91c7 0x23a07cc0f90231 0x146c2ba406780ce 0x1aac473c22b11cb) (w 0xda22f3c5e70c42 0x189c47346218596 0xd22355c5350d66 0xc2e048808d0616))) (q (q (w 0x15c21a4c6b90c11 0x97c29546b3894e 0x9b42b9425f84c2 0x9bc36d48e78956) (w 0x164428884f691d3 0x21f643e822a8a23 0xda2475c3e51091 0xc7c20548ed8582)) (q (w 0x183630681a691df 0x108a478c35306c9 0x23d611688f38a3e 0x23de28483090a05) (w 0x1af247cc4cb0b21 0x106422448fb8d3a 0xf841bc48fd88f2 0x24061a9837c91ff))))) (q (q (q (q (w 0x168a481c3550205 0x221c339490587d6 0x1054253843b0ae6 0xca427648878a66) (w 0x2de15d80b6920f 0x19dc27b869d0d0d 0xa341e785f88d0f 0xc5c17e84ab0512)) (q (w 0x13e427b85930b22 0x1ae434e86830d7a 0x62c21f86730cee 0xbf626585410aaa) (w 0x10ea35cc51d06e5 0x105426584a70d0e 0x24261ea88308d0f 0x1602336c69d0cd9))) (q (q (w 0x23ec33b490b894a 0x19e6345867891f7 0x103a486c33d081d 0xf84207490f87ca) (w 0xd243394911867a 0x1cc03a86288693 0x48409180f701ea 0x129c2b94073825e)) (q (w 0x48e345866e80eb 0xda2097c02706c9 0x227c34d466f804e 0x1a2e2e785028ce7) (w 0x1f2a34dc3b50b0d 0x160244fc47508c2 0x3041b249138962 0x113429185a0922b)))) (q (q (q (w 0x24661a98914922f 0x248dc3090821 0x11dc22445e38bc6 0xccc207491d8832) (w 0x248620a843a923f 0x46a491c3e306f5 0x105421e40298052 0x1682492c54705a2)) (q (w 0x1a7433b49278c1e 0x1a761da83628cef 0x24a613e82750375 0x164a495c4190889) (w 0x1384307492d8aaa 0x1f42497c5a50b46 0x1ba498c47508e2 0x5a4111406f8056))) (q (q (w 0x88e24f84ee82d3 0xb72275c49f09d5 0xafc20d42dd8576 0xb3615c82cc8837) (w 0x13b20cdc1670335 0x127426144ed893e 0x131624e84c48987 0x60a263c49d098d)) (q (w 0x5940c0418382ca 0x13be24f88b88303 0x12ba45cc49f120d 0x57c0c944af892a) (w 0xb1615882c48327 0x135226bc49709ad 0x126420b44d5892e 0x5ee0ae817a882f))))))) (q (q (q (q (q (q (w 0x2492446c5311119 0x1534436490788aa 0x236629b88d890db 0x1a1a45ec2b91179) (w 0xbd4422468788a2 0x230e2a288c2908b 0xbf2443c451110d 0x5742ff42fd88ba)) (q (w 0x17862f080008bff 0x262000c5df0001 0x184c0d640998be6 0x6b630a81ac8bbf) (w 0xb9212bc63704ad 0x192c17245f38c8e 0xb9632682e48c27 0x105a30ac663082d))) (q (q (w 0x199420b46378cce 0x191e3478520882f 0x1482325c6930a41 0x1ab412b45218d22) (w 0x191e356864684af 0x2622fdc65f0bf5 0x18ec2f840998cbe 0x177e35285de8be3)) (q (w 0x17ca0d6c6a70359 0x1a5430045f38d4e 0x18ee34a863c8c03 0x230ac6950c29) (w 0x195c31f40018cfe 0x178632b85e08c7b 0x52309c6570c25 0xaf400a42ef85de)))) (q (q (q (w 0xae615c8014857b 0x5231fc7210029 0xaec00a42af855e 0xafe15f80148577) (w 0x52174c2e90029 0x1d4c00a42f585ea 0x195e3d680148c9b 0x5232fc7a10029)) (q (w 0x1efc00a46638f0e 0x199e3e180148ccb 0x5233fc7b70029 0x1ec400a468f8f4a) (w 0x1a4e3d480148d23 0x5234ac76d0029 0x1b7c00a46a58d92 0x4e00982f8802b))) (q (q (w 0xbe2353c72505f1 0x3c17c40098012 0xbe639d86a6801f 0x18fa20dc16b0835) (w 0x1c8c157463f82b6 0xafe0b582be855f 0x105a31bc1630c6d 0x58c30a441782c6)) (q (w 0x185638b864c82c7 0x197a326c7330cad 0x1c7c33146578e52 0x19963a386648cc7) (w 0x19fa333c74b0ccd 0x1cb4347467f8e7e 0x1a4639b86908d1f 0x1a52349c7310d25))))) (q (q (q (q (w 0x1b0c35246958e36 0x5636a80148d4b 0x2112343c5410d0d 0x5d447a46a785d6) (w 0x15ec25284328d5b 0xda41b2839d0a4e 0x1b260ba84268d87 0x1b560ba889b0451)) (q (w 0x1b7e23a846b0f91 0x14dc450866b0da9 0x3c00987ba8dab 0x8a2390c8190012) (w 0x1abc2f5866d11e6 0x119c25385730d6a 0x1d2392c53502ea 0x184411d40758a66))) (q (q (w 0xa3c48486c10e67 0x14f439dc0d5042e 0xf741f3800e8ea7 0x1e1e0eb85828edb) (w 0xc3c29287a18986 0xed4426836306d2 0x1ea614788508f4b 0x85c2a788950455)) (q (w 0x2cc05f86148f5b 0x1df426587768f63 0x119423787c88f6f 0x1e863d0857e8f7f) (w 0xf9c3e1c33d0811 0x14bc2988774908b 0xd8418787a09137 0x1dbc234877491e7)))) (q (q (q (w 0x85c43e885091eb 0x1894091842290fb 0x119c39282290a32 0x249625381750a6e) (w 0x2492499c2c106cd 0x15c2392c7250a36 0x19ac41f84230a32 0x15842d149258a66)) (q (w 0x81c0ff81ba926b 0x132c0c5843a83ff 0x62c4904937882a 0x24ee1f687209273) (w 0x16bc1fb829b1269 0x24fe0c5843c927b 0x151449b4941882a 0xfd41f78720926f))) (q (q (w 0x198a4a2c37b1287 0x251e004800f0026 0x24d24a4c1890479 0xa6c156494b8b5e) (w 0x10542658438929b 0x125424b84f4929f 0x184442b884692a3 0x1082423c6610cb2)) (q (w 0xadc3d587bd094e 0x155403a49538562 0x9ce31c827292ab 0xd9c188802b0599) (w 0x15c2063c0c70236 0xfd41bf46398936 0x25661e0872092af 0x39607280e70f75)))))) (q (q (q (q (q (w 0x256e0ee81df0b25 0x2532441c5af1105 0x177c30e494d8b72 0x8421341fb83f6) (w 0xb142f186408c3b 0x25762d588be8c83 0x10f24afc4990845 0x77411c49618a3e)) (q (w 0x18e624a863892c7 0x25960af815d0349 0x10f20a1c1431299 0x76c49049678076) (w 0x48c34f41df83be 0x259e01c896692d3 0x14224b5c2850471 0x5dc30e496d89b2))) (q (q (w 0x126c24b859082ef 0x187626c85a48937 0x257a4b7c35306cd 0x7042b9495f892a) (w 0x18d42b94971895a 0x25ce01882b88c6b 0x25d625688cf12e1 0x25ca4bbc01f0349)) (q (w 0xf1c1bf416582ca 0x251e3ca894692e7 0x32c4b9c2cf12e5 0x25ee2ae859292f3) (w 0x25f61b2830d0789 0x1a7a4bfc4df117d 0x82415649818cf2 0x16e414d8139125e)))) (q (q (q (w 0x135634084d48273 0x4c004800f0d1d 0x148c2d349838fc2 0x16642898596930b) (w 0x3944a1837e8b2f 0x16662a4893881cb 0x261e2dc8833125d 0x8241008833124d)) (q (w 0xefc39049278b72 0x24e418d843c9313 0x62c2a4841508ae 0xd9418682cc8637) (w 0x15942c0493986c6 0x263600482cc9317 0x263e1b18365061a 0x184a4c8c6110cf5))) (q (q (w 0x19224c9c3cb0792 0x18221e4c3cb0792 0x11f42a845dd8bba 0x15424cbc5b1132b) (w 0xfdc37d45b18b62 0xfd44a349998f82 0x16a449a499b87de 0x82410081ba933b)) (q (w 0xf261e485908413 0x24fa4cfc2d906f9 0x151442349a18a92 0x11140f5819a908f) (w 0x128420d41eb8892 0x26960f784ea9347 0x269e1bf80cb046d 0x13da485c2631215))))) (q (q (q (q (w 0x1a242118921033e 0x26ae1ad82bc9353 0x14024d6c5550b21 0x1a408d450189be) (w 0x12dc1df885280d3 0x26c618782cc935f 0x1c820c8c1910479 0xca416e49b3860a)) (q (w 0x26de0508104936b 0x23c048802300e1 0x132c2aa885c8047 0x4a40f68082811f) (w 0x191c35d40838256 0x132c2aa85108123 0x13ac2d041ed8a82 0x21762e1857e8a23))) (q (q (w 0x15fa4dcc3b506d1 0x136449349bb8962 0x26f602082dc924f 0x100a440c0e11101) (w 0x16bc462465b8cb6 0xdec19382dc937f 0x270e1ad89c186fa 0x1d922cbc4cb0b2d)) (q (w 0x117c3ae49c5905e 0x11bc3b049c78eaa 0x11141ba84469393 0x272e20c842e86eb) (w 0x273623c84190859 0x273e13f83c310d1 0x274623c841906e9 0xd8247cc54111f1)))) (q (q (q (w 0x23ec2c949d386a6 0x1054228842293ab 0x57c0b0823893af 0x276e41d869693b3) (w 0xbe1b0802f06c5 0xd8c04ec09d055d 0x50420649dd805e 0x2fc04e49df8b7e)) (q (w 0x27861c4879e813b 0x11942a789690841 0x108615b82b10a5e 0x10824b4c46f0f3d) (w 0x27843d34421894e 0x2796235842493c7 0x21524f3c4d90b3d 0xd4c4ee485586a6))) (q (q (w 0x27a6199840a93bb 0x402477c3e111dd 0x1e7a4f5c14d0282 0x27be3d189ed870e) (w 0xf9c2d249dd93ba 0xaba4f9c4df13e3 0xcf44fac0130012 0x27e6192812c93ef)) (q (w 0xadc158817513c9 0x11d43cf49e58a62 0x1a642a749fb8ea2 0x27fe2aa864713fb) (w 0xed449187bd0f82 0x1e7c05083890f4e 0xad41b282cb055e 0x85c04e853f056e)))))))) (q (q (q (q (q (q (q (w 0xd4c121876b0a62 0x279433589fc813b 0x14fc4fd809d0f56 0x1d44121876b0a62) (w 0x60204ec7850496 0x2744f740a183a6 0x279613f8586813b 0x24fe15b82b3127d)) (q (w 0x27da04ec09d13b9 0x10843da49dd8682 0xfac2d249f78b9e 0x137c1fc85a493f7) (w 0x158413e858087f3 0xe0c3cf44bf897e 0x1d42501c7a31403 0xac44694a0584a2))) (q (q (w 0x15143e048d3856e 0xad42a985610d1a 0x17ac3384a07856e 0xdf2505c22d1413) (w 0x8aa506c37b064e 0x225a507c68d0c3e 0x28043d34a11877e 0xd8c18683649427)) (q (w 0x25f64be8362942b 0x20da50bca090451 0x118c49f4a1985a6 0x1ecc4ee4a1b8a92) (w 0x98412e85a293bb 0x287e1db840c943b 0x1542510c3531101 0x23ec21c4a238b66)))) (q (q (q (w 0xadc15984cb11f2 0x93c3c242b38aaa 0x274513c7b9144b 0x28a623c8550813b) (w 0xda2515c5c90aa1 0x5d45054a2d8766 0xd4c1bc48d391a6 0xde4023837a9417)) (q (w 0xe541fb8104945f 0x2c1a98a2f04be 0x120c15987b49463 0x97c08e89a31332) (w 0x285405d81030202 0xb6416a87af001e 0x28bc1be83c7072a 0x1ecc3de80e306a6))) (q (q (w 0x2666227809d0016 0x40c163841b04bd 0x28441df80bb06c2 0xdf416c82d5001e) (w 0x28bc1ca800b01c6 0x1ecc04e899906a6 0xb5616a837e84bf 0x40400780e781ce)) (q (w 0xef600583bd0772 0x18ca20dc353145d 0x117415949998bf6 0x172c2da87b50f82) (w 0x1e1412687510aa2 0x1e122e5c41b078e 0x172c3de85510b82 0xdf22e5c25f013a))))) (q (q (q (q (w 0x284616c852701c6 0x284422480451201 0x97c2e587af05b2 0x2844518425f813a) (w 0x15242a287af0f82 0x103212fc09d04be 0x3fc1c885cb829a 0x22643c24a11820a)) (q (w 0x10341dd800f00fe 0x2c3d981030276 0x103244cc5b3143a 0xe641c885a3024a) (w 0xa72092c5b31132 0x168c20684e702a2 0x3fc1cc83910b3e 0x2c50e8125020a))) (q (q (w 0x1e1207fc5b3013a 0x93410a412582a2 0x10441a18785055a 0x9742d084d9024a) (w 0x6c40da825b04c2 0x1db408281010776 0x2c3d9839507d6 0x37c50841258b66)) (q (w 0x16cc0928a1d01fe 0x1e8c509809d0016 0x17343c240ff84be 0xe6650087a7024b) (w 0x1544334847912a5 0x1ef42aa85350d1a 0x173610b82b7056a 0x130c0d883c30205)))) (q (q (q (w 0x160c2c083910626 0x17ac503822904c6 0x5d446c86710cd2 0x11e43a887ab0a6e) (w 0xadc15885510902 0x11cc50242b1842e 0x9243b582b10b9a 0x1032158c54b09e2)) (q (w 0x26543da44818276 0x1f041cc879f0562 0x1e8c04e800b01fe 0x94424540ff84be) (w 0x12f412d869a8563 0xfa41ca800f0206 0x35437d89df0176 0x24fc33d8611047a))) (q (q (w 0xac424387510316 0x152c092800b0f66 0xed4124876b042e 0x1ebc3da845b0f4e) (w 0xe663d381250aa2 0x21344dc84290aa1 0x4941cc87a50853 0xb321ccc7a7076a)) (q (w 0x26e4243c4b1096e 0x1542261c3b5109a 0x14dc46987510912 0x2a43b587ab08aa) (w 0x44c08144558986 0x130c22a888f04b6 0x2c1da83990d4e 0x85c3d381250006)))))) (q (q (q (q (q (w 0x44e3d782490ed6 0xe541908341001d 0x4b21ccc40d0822 0x97400589eb01be) (w 0x40408183e900fe 0xe441d983b7001e 0x11563d3800b0f66 0x1ed43e0845b0565)) (q (w 0x10341cc83c707d6 0xace2a587b30282 0x6d4130825d0a21 0xe54190810507fa) (w 0x2c20684110732 0xe660ab878484c3 0x1ef422a82b304c2 0x1e9c3d981250226))) (q (q (w 0x168a089c7a30f5e 0x1e7a092c59f134a 0x3fc12f809d0226 0x3fc12f8a0281ff) (w 0x85c29a822a81ff 0x5b405486c28227 0x8aa12fc2290456 0x2ec44e42618152)) (q (w 0x1ee222ac3530567 0xd8a261c0ff13c2 0x1ee21cbc3970722 0x160a288c0ff13da) (w 0xf9408045cd8a4a 0x14945174101872a 0x4844cc823a9133 0x227648d85868243)))) (q (q (q (w 0x234e00584550201 0xef420685c70f09 0xef600587b313d6 0x23662e381570819) (w 0x234c1de83910f0a 0x1e9c04e85110f46 0x85c11543bd8986 0x2ec1db83628a23)) (q (w 0xd4c1bf810111a7 0x148433c8a1a8203 0x85c3d787510aaa 0x1dac16c824b0f82) (w 0xd4c12181011246 0xad41c387a301c6 0x14b429f800b056e 0xe561ca86b68203))) (q (q (w 0x1ef43c281010f3d 0x27426187a7077a 0x142a04ec0ff0f72 0xd4c4f740ff841e) (w 0x27721dec86b0203 0xd4c43544c3801e 0x14861c387a30a17 0x2c410f835b014d)) (q (w 0x3c4fa40a781ba 0x87e258898a8163 0xc1c19e87b30985 0x2c63d980b08987) (w 0xea4058891113dd 0x55c2e783bd0766 0x38c16a43bd8f0a 0xb2c15783e105ab))))) (q (q (q (q (w 0xecc48c80a70162 0x29e1c387a30752 0x148235bc5c71121 0x29c2904751876a) (w 0x14fc04e84210f56 0x1ed43cf87510f7a 0xc8c2d240a7877a 0x22c04143bd8642)) (q (w 0x4a4079803d064a 0x37451782ba807b 0xe1c3d18923106e 0xf9c1af82cb0f3e) (w 0x15540b687c10d86 0x17ac41f86470452 0x153c05486a30d32 0xadc15a87230f5a))) (q (q (w 0xea40588531042e 0xedc36e826f0766 0xed43de84210f56 0x23fa041c9690a7e) (w 0x1ebc3d182d306a6 0x2c43cf845f070e 0x27fa045c3b30752 0x103a1afc2b7056a)) (q (w 0x1f042db83e70732 0x20c3da808b06be 0xea41d987bd0162 0x14c410b853f076a) (w 0x130c04187b48117 0xaba041c08b0752 0xdfc07180dd005e 0x1e7c1c387a306a6)))) (q (q (q (w 0x102a045c321063e 0xe1c3d183e10732 0x1dac3cf80830116 0x155404888308117) (w 0x24629f82b7056a 0x1a5c1318a070b09 0x85c29f854f0f5a 0xd7e23482af8a62)) (q (w 0x2a418782c70f56 0x1ef434e879f06c2 0x1bec3e080b10122 0xd4c1f283e307b6) (w 0x85c1e389ed0f46 0x22c3b580830a62 0x14942bf4091814e 0xe66182830906c2))) (q (q (w 0x108605883551165 0x8ac13780bb0db9 0xd8c34680a90c3e 0xad41aa839b0aa6) (w 0x1e1215ac531056e 0xb1c20487ab13ee 0x40429f8361060a 0x22c04882b50162)) (q (w 0x29c3b582170106 0x10b2058c09d0a7e 0x2a429382af089e 0xb1c25e836906c2) (w 0x2a4187835e8203 0xd4c34e83610f3e 0x4043d589ed0f46 0x2c43de84210106))))))) (q (q (q (q (q (q (w 0x20c04e808b0122 0x103a041c0a70ed6 0x5041fe408b82ae 0x2761d984108123) (w 0x29e0a683b70821 0xe62041c083144d 0x38442440b1860e 0xabe05d88968203)) (q (w 0x278a15ac19d0919 0x20e51287b90106 0xde21afc0bf1191 0xd641bd439985ba) (w 0x10c4050842c8843 0x170c44740a18a4e 0x14861a989228987 0xd82323c3b306c1))) (q (q (w 0x16b442946dd876a 0xf8c2cf46fb876a 0x1d461f3897e8e47 0x16dc173833d0a01) (w 0xdec16c89aa8a03 0xe2c17247a786fe 0xa342fc43018602 0xc40c047ab8512)) (q (w 0x73e21681cf0063 0x202a081c25d0205 0x6ea12ec45f08de 0x160c2bf81d704b2) (w 0x7c2f1830083af 0x8a42ba822b0ae6 0x4a608181288603 0x3262aa826f0191)))) (q (q (q (w 0x5ea3d7c26d0ae9 0x178430080d71292 0x15ea300c6190c2e 0x22841368229038a) (w 0xc0c03047b5907e 0xc0e1c4872680c3 0x1ef62ec869f0a9d 0x1f062a789810875)) (q (w 0x142a447c4750e4d 0xed42bf4891876a 0x23264ed854e9167 0x24fe39e846f0e4d) (w 0x2400780130c7d 0xc0e181872e92a7 0x164a4b4c4d91189 0x90c38e497f8c5e))) (q (q (w 0x262e29f854e9303 0x1cba4ccc3870e81 0x9bc36949a58712 0x58405480bb045e) (w 0x260438c853502ba 0x26ae19482da845f 0x1c9c38e824f1331 0x2776127871c9333)) (q (w 0x8a24efc4710a9d 0x22a24f0c6a30bd6 0x16fc2a848a984c6 0x23b605488ec93c7) (w 0x1a724f5c8a113f9 0x10422e6c3b50b9a 0x55c46c89ed8642 0x1b74187871d001e))))) (q (q (q (q (w 0x2cc29285630c7e 0x173434d8583017e 0x18fe1da873904c6 0x8f24a9c73912a5) (w 0x5840af80cb0a7e 0x1d024f7c9dd0e82 0x262a4fac9dd0712 0x1c644ee87410a62)) (q (w 0x1d0423786a31302 0x18fc11449f793ba 0x1d04298815d0c7f 0x5844c0871913ba) (w 0x1d044fb85eb134a 0x1cf639e872713ba 0x223e4ee888f0e81 0x27743a085311191))) (q (q (w 0x25924d2c9810e32 0x4fc079804b0f7a 0x1d24378c28f0de2 0x26944ec828512d2) (w 0x14fc4c087190a62 0x8b24d2c9dd0e82 0x269405489eb93d6 0x14c40ae8161111e)) (q (w 0x14fc39e89810e32 0x1c524d2c9dd0e82 0x27aa4d2c9a50496 0x1c64298815d02c2) (w 0x27743a0853f1302 0x254c25b888293d7 0x138426f83ed1252 0x1ce40ad88c5126a)))) (q (q (q (w 0x1bc20adc9990e56 0x14fc4c087190a62 0x13864ee874108c2 0xa14270815b0e91) (w 0x1d0423089eb0152 0x2324468415b93ba 0x92c38a846102b6 0x57c29f89a50e6a)) (q (w 0x1c644ee87410a62 0x56e38e873d1302 0x14c40ae88a10c7d 0x260438c89dd0e82) (w 0x27743a0830302c2 0x56e0ad89ef0c5a 0x7c438e814b0559 0x2272270c28504c6))) (q (q (w 0xd1c207463f8772 0xd4c34e46f182aa 0x1c9e4fa87268e6b 0x27620adc15b0e89) (w 0x92c38a81a109c2 0x57c4f780f30096 0x9bc369815102ba 0x57e4c0871902b6)) (q (w 0x25f20d0c3110599 0xea44a944e1817e 0xd044a946d38766 0x2444206841107b6) (w 0x244436989990e56 0x1c9c39789990e56 0x1c74393872f02ae 0x14c449f854e8da7)))))) (q (q (q (q (q (w 0x1d0436989810e32 0x14fc3a046d393ba 0x57c38e473993ba 0x17b42f58229045e) (w 0x1ce436986a30c22 0x1d04298815d02c2 0x56c4c0871913ba 0x23e20adc7270e5e)) (q (w 0x92c38e415f91f6 0x56c2dd871c845f 0x8bc44787148da7 0x1a8c30889ee8e3b) (w 0x27743a085310a9e 0x3ca393c9810e32 0x2664395837b080e 0x2a42f689650096))) (q (q (w 0x153c35185eb045a 0x14c4117871502b6 0x1c640b089dd0e82 0x1c74393815d1302) (w 0x56e4cc872b06a6 0x56c29c86d30e91 0x1d0418189dd0e82 0xadc20b415b93ba)) (q (w 0x58615b816282bb 0x12fa0b1c2b70c6d 0x16ac4b4422f8b5e 0xc0e2db8844856f) (w 0x1a9a0a1c2110285 0x117449b4407875e 0x1146228894e882f 0x25c225fc5370d91)))) (q (q (q (w 0x2c4e146378a66 0x140617985008d4f 0x1eb2064c5350191 0x14dc35646c98a7e) (w 0x18d629986348d5b 0x16620dfc1bf12e9 0x1504228459988ae 0x1b2629886c888a3)) (q (w 0x10920dfc533037d 0x1b4e20a81750a6e 0x18a238ac89f138d 0x77412a809512ce) (w 0x8f40d1822d0452 0x18442f685eb11a2 0x56c0c58549042e 0x68c0e0822884ab))) (q (q (w 0x85c2f685eb04aa 0x17740d141c18316 0x152422b81df03c6 0x17820efc5990316) (w 0x8f40108967012a 0x19ac41d822d084a 0x14dc30586091142 0x152420a8083042e)) (q (w 0x56c0c5845702ea 0x70400c822c83c7 0x70604182170bd6 0x6c17082ff0589) (w 0x70433884250846 0x186431e81e3034a 0x62c22b843d0a6e 0x85c0ef84150a92))))) (q (q (q (q (w 0x56c2cc849702ea 0x157c1a8864a84ab 0x192431d82c486a3 0xd4432042c585fe) (w 0xbfc0e18255058a 0x19c4212842305c2 0xc6c04185370382 0xdc0d18599092e)) (q (w 0x62c22b843d034a 0xde0ad84150a92 0x161a162c1790459 0x282421242e1861e) (w 0x10ea17fc537045a 0x374333431b8c56 0x19541ec435181c6 0x87411e43d98be6))) (q (q (w 0x11a43e840d181a2 0x1f922afc7bf0ffe 0x1d22ccc53f0a96 0xe1c3e345dd919e) (w 0x1f12314c7d90be7 0x1a92315c3850712 0x1b3400780090026 0x18f64f6840c8c77)) (q (w 0x1ab2320c29b1209 0x1041bf464b8cd6 0xa5c2a7403f807e 0x195629c8831052f) (w 0x156e2ad83cf0b21 0x1a961a1833f0011 0x1ca366c5bd0aa1 0x56c17e407382b6)))) (q (q (q (w 0x175e0ad85d685fb 0x178a000c15b0001 0x56c2ed45e382b6 0x17860ad85e08bb7) (w 0x186a30cc15b0c31 0x56c30b461b82b6 0x177e0ad85de8c2f 0x17e20d6c15b0359)) (q (w 0x56c0fd45f982b6 0x1c660ad87aa83f7 0x1802180c15b0601 0x181c0c9415b82b6) (w 0xe341fd46018bc2 0x21241b1837d064e 0x1c761c187d28c0f 0x1c9e3ed81750ead))) (q (q (w 0x7260e981c90a09 0x14160bd85e10c05 0x1a4a395c33909f1 0x1fc40098009001e) (w 0x1ce64bf88d08e5f 0x1cf60c784d3051a 0x8b2170c30d05c1 0x14ec408430d82ea)) (q (w 0x55c20847418a72 0x29605289028e8b 0xfe071803f01e5 0x8a4115801f0a09) (w 0x7fc032808c8a0b 0xc5c27a474980ae 0x215c26685910f57 0x1eb634f86890d2e))))))))) (q (q (q (q (q (q (q (q (w 0x6d60d781b50505 0x65e0cb82d90891 0x211640a820f0ebd 0x220e24e84a30b01) (w 0x2064447c3890f9d 0x233e23b8446913b 0x240e22380490889 0xf1c1ea837b1305)) (q (w 0x241617b82f305da 0x1f3a49bc8c90475 0x234249fc819070e 0x1184422494f8316) (w 0x1554420484588b2 0x10bc12280309083 0x12740d98483085a 0x9e42c049538942))) (q (q (w 0x14b4298881d0ef6 0x6a22c0c49d0946 0x1f3c02987bd8f7a 0x12740f8843302da) (w 0xbcc108863b0942 0x20642c082ed05ee 0x1c2c32a882092cb 0x260c1e383e507c6)) (q (w 0xbcc1768387081e 0xc4217496985ee 0x1f3c4b484ff0486 0x20744b2889d0fe2) (w 0xaa415185811106 0x128424e81b30556 0x2064422853b0ebe 0xd4c1cc42a992a6)))) (q (q (q (w 0x10ba44ec41b09ff 0x254e250849d091e 0x259624f84a30b41 0x146c19b85db0791) (w 0x8a427c818d0156 0x215c34481a3044e 0x1a5c34f85ed0bd6 0x5c397854f0d46)) (q (w 0x1ba43bd8181076a 0x9fc13c857f04c6 0xbb425181b31106 0x127424982f705e6) (w 0x14ec3af845d0f66 0x9e6265816d0b02 0x1a242c8840109f1 0x117434b869f10ae))) (q (q (w 0xcde2aa84cb0a76 0x164427c83c7123d 0x1a5c34f88570d12 0x20542c081590a9e) (w 0xf2640e85551032 0xf2439783370a9d 0x20842658279103a 0x14ec2c0895312ca)) (q (w 0xbcc17681f11032 0x85421a829f05ee 0x205422e81b70366 0xaac3af87fd0552) (w 0x85625585f88367 0x22ca0d9c24f0365 0x208213cc4a3093a 0x16d42d042a98b42))))) (q (q (q (q (w 0x127c14f85a0866f 0x223c39743c98946 0xcdc40c83c90b76 0xbcc176849f0946) (w 0x69a19bc29f05ee 0x99c30c43c98316 0x108c0f181df038e 0x228433588ad0452)) (q (w 0x5d40d1860b0c12 0x62c10b881d0a6e 0xa8c12288830ef6 0x105424981f10556) (w 0x77e3af81b308ae 0x8a414481c704a9 0x22842a08217129e 0x108c30488ad1076))) (q (q (w 0x10540ba860b0cd6 0x9160d181e388ae 0x68a200c52f03c5 0x7c40ba84010316) (w 0xcdc410875f08ae 0x6ce0d981df1032 0x6ce0d982430ef5 0x1a2443c833b0f9d)) (q (w 0x1524265854f0d3e 0x206442282a90a62 0xaac120824d0ef6 0xa7c24f84a303e2) (w 0xbdc179820d0c76 0x6cc107881505da 0x5660ac84108367 0x85c0d484410451)))) (q (q (q (w 0x15c20efc53702ea 0xc4216420d8aaa 0x2a43644031885e 0x18c16580328483) (w 0x93617982da8067 0x1f3c1c48a210fe1 0xbcc127881905b6 0x1a8c06587328553)) (q (w 0xa3c32a854f120a 0x11d429882170a7e 0x1d7c40c8821103a 0x93c3bd85a11106) (w 0x90c15582a30496 0xa7c24f84a306a6 0x9343e782a90e16 0xe1c1278818849b))) (q (q (w 0xb643f082a38f9e 0x9360d98809049a 0xdf40d580450335 0x1f841a9844d088a) (w 0x12840db849f0546 0x1e5412681b31012 0x6ce1a986dc8357 0x9361da8353005d)) (q (w 0x127c25183e30b4d 0x127c25187228547 0x5d429b82448553 0x153a122c4570316) (w 0x258411c42ab8a5e 0xdf44de80f285db 0x6dc14e82a285e7 0x1a020dbc8550372)))))) (q (q (q (q (q (w 0x22bc12a41b98c36 0x9b4133817513ae 0x95629a84a70e4a 0x26a2151c5550ae5) (w 0x1abc35888ad0cda 0x1e5217bc4150d52 0x14dc1144337849e 0x10c16e440182ea)) (q (w 0x124e153811a8883 0x164210cc2190451 0x19f21e5c3cb09a2 0x6242ed44a18bbe) (w 0xe2c2b844a38c2e 0x99c2b9438b8aae 0x171c13c44d18ab2 0x13e62aa88f884f3))) (q (q (w 0x14b429c8297105d 0x64c0d686048ae3 0x160619b893e8327 0xf1c1f288310e15) (w 0x181612187948b6b 0x1882305c2630481 0xa3c38540c5818a 0x14e406580e10476)) (q (w 0x85c42483371032 0x14c42a786a30c22 0x206429c86050ef6 0x16043f085b5066e) (w 0x20742a7869710ae 0x1dec298879504f2 0x206429c87f10c0a 0x16ec0db4279866e)))) (q (q (q (w 0x20842c087e10552 0x20520dbc7f104f2 0x127c3e7846f0d16 0xcdc40c81ab093a) (w 0x1e540db844f0fe2 0x6de28c843a8357 0x2ba13cc4cb11f2 0x6aa057c5d70bea)) (q (w 0x6ae19b8819111e 0x5d420a81c10349 0x16142a985908383 0xcde27a88128553) (w 0x4e609c827b125d 0x25da21dc19f1241 0x5bc2ff449d8032 0x24aa24fc175042e))) (q (q (w 0x1a322c0c47709b2 0x99c10c459182ba 0x170c2e2878c8433 0x16bc2d6878c8b6b) (w 0x106426c88ce8baf 0x17fe0c5843e8beb 0x26607a80cf0131 0x33e3b985c30ef9)) (q (w 0x162e2c584cb0b21 0x10b22c8c5230859 0x20ca302c41908ee 0x6ac0dd463b8356) (w 0x19b60d588bc8377 0xa02149c1ab0525 0x6ac46542818356 0x1a060d589288cfb))))) (q (q (q (q (w 0x2213bc1ab04ed 0x6ac0ff40098356 0x3e0d5800e83ff 0x1db2009c1ab0025) (w 0x6ac4c7468b8356 0x1ba60d589868d5f 0x822385c1ab1319 0x6ac49342098356)) (q (w 0x75e0d581d68e47 0x1d22352c1ab0d49 0x55c37241ab8356 0x2434a47338296) (w 0x9ce2ef82728e93 0x1c642fc828707b1 0x22609a808887b3 0x24009800f0d21))) (q (q (w 0x16ec2dc87f2826b 0x4c00787488e33 0x2400986148e93 0x1d7e20a84228c2b) (w 0x37c03f81290259 0x4a630d816280ff 0x109a0b1c4c90b49 0x54437c4427894e)) (q (w 0x53436d413b8276 0x3c30a476d82ae 0x1dee25284228c2b 0x164a3cac09b0d29) (w 0x71411447b3899e 0x173c2e1879a8f9f 0x13de26784f68fc3 0x26ec24284b10b21)))) (q (q (q (w 0x1fc645c84468b23 0x21ca21fc8fb087d 0x37c3dd47fd8b52 0x1374223480981b6) (w 0x20561f4872089bb 0x26ea271c4e30a0d 0xc3c26248198b86 0x244204481d885e)) (q (w 0xb9c17583090822 0x13da048c7a10afe 0x12a410a44f792b6 0x7860f08592842b) (w 0x20861ee83e70e41 0x20ce1d583b90e91 0x12ba422c9d51241 0xd0420844a18942))) (q (q (w 0x1c842b38640895f 0x10342078307077a 0x190614d83eb028e 0x111a240c3eb0901) (w 0x37c33148738826 0x22b401b487981b6 0x127e0b9849e9107 0x19c433485ed1105)) (q (w 0x85c20a81750846 0x8be117863a8cd3 0xcb449a48838b46 0x7aa447c5610b42) (w 0x22a435648af9356 0x11422446ad844e 0x22ce4988754808b 0x202a273c4e7137d))))))) (q (q (q (q (q (q (w 0x9e245ec75d08e2 0x1122465c8ad10ae 0x18ec27344498fe2 0x195a273c68104fa) (w 0x1fc60098009001e 0x251a10fc21f0411 0x6ea467c3ab0772 0x1b439048f98972)) (q (w 0x1b608c811b01f6 0x272a07dc4570ebd 0x13ac462411988ee 0x15fc48d87a089d7) (w 0x253c31785968ebf 0x231618487a08c5f 0x13aa482c14d0821 0x96414144eb911e))) (q (q (w 0xa0e462857e84b3 0x69a462c16f0451 0x1543dd491b809e 0x1d462d68750923f) (w 0x156a369c4570da5 0x152c068455b8a86 0x248629c89ac81a3 0x1442106c52d0419)) (q (w 0x14d43d745118a62 0x249e29689de8f5f 0xf22162c5370589 0x150442043c988c2) (w 0x24a62a4894e9083 0x239a2ffc5490bfd 0x15041e548e78a6a 0x2661a780988797)))) (q (q (q (w 0x1aca1a7c533084d 0x14d43da44278a66 0x6ae00381aa8d67 0x1fa39ec5450e79) (w 0x125410a400b8016 0x8562dd864080ff 0x1952320c5411195 0x150413c46558a62)) (q (w 0x4e614d813884f3 0xda334c4570cd1 0x117417b403782ea 0x162e2c7858a85ef) (w 0x56a2c7c5450c5d 0x14d4180415b8a96 0x6ae0a981aa8603 0x2a0f1c53703c5))) (q (q (w 0x16e409c400b85e2 0x18be29b86688273 0x19a623984631015 0x160c2c3856511f1) (w 0x158c1d580908f6b 0x22b42ec80369197 0x24d6127874e91f3 0x135a40ac3df1029)) (q (w 0x15c07941b98372 0xb4426585fe89af 0x184433c82ec927f 0x18c2176c6530c9e) (w 0x16f44ca464f8d12 0x253e36f87548ca7 0x254e22c84610ec1 0x1b7c4a784690eb5))))) (q (q (q (q (w 0x24c44e488b28eb7 0x10640e781189167 0x11a422987ca839f 0x1f2422f87fa88a7) (w 0x11643e5445388a6 0x19ac35647fb8fa2 0x192a356c1751142 0x158c2bf464b9142)) (q (w 0x12c40e784c2929f 0xe0c3b944c388ee 0xf0c4f2495b8ede 0x139e27388688787) (w 0xb2c46d802d06d1 0x15843c38852805b 0x258610082ac8f0f 0x262203ec07d0259))) (q (q (w 0xcd427a4965875e 0x10640bf88da866b 0x25c6187836092d3 0x25d6132826b0c31) (w 0x3e24bbc3050599 0x14dc18640f9816a 0x25fe191844c861b 0xbe400780130571)) (q (w 0x261e16582c71303 0x1c2c00982bd06cd 0x1c2e17c800f0012 0x56a4c4c2c10da9) (w 0x1e920adc17502de 0xa4a4c6c5bf1452 0x19e0a7829f00ce 0x56a0a7c6531319)))) (q (q (q (w 0x1d220adc083042e 0x2ba4c6c3af077e 0x61c46840af8106 0x2fc349498f851a) (w 0x1e404649998166 0x23606b894880f3 0x8ec2ca83710b15 0x1784144855d12f6)) (q (w 0x85c0468857093e 0xaf415c86dc81af 0x3c004801305f2 0x104431e84070682) (w 0x24ca1b8c5c3076a 0x162e35686d50152 0x89e36a88ed044d 0x178226ac61b09a9))) (q (q (w 0x1b72476c0ab015a 0x2c42928933859a 0x3bc23c84110122 0x278c1da85bf017e) (w 0x25d20a7c653029e 0x85c20048ed91da 0x25d6476830c9293 0x1da24d2c24f0f39)) (q (w 0xb124d4c24f0492 0x2b401b42c5815a 0x22842ec8679061a 0x26ae10b862d0c62) (w 0xb6a4dfc3210a0d 0x59c0b5844d064e 0x11dc0e749c3801a 0x12e40e58506839f)))))) (q (q (q (q (q (w 0x6bc0d8829c8397 0x17ac24e830c853b 0x18bc07d86710bda 0x85c29b845702ea) (w 0x1442ed40fb8316 0x70c144861703f6 0x694068808d131e 0x115c4d580fb11a2)) (q (w 0x152c0c581e3048a 0x70e0ba8083042e 0x10020edc1db03f5 0x18be10b80fb1216) (w 0xd26483834911bd 0x26ec2c88563130d 0x242e18783688b23 0x1e862b088530f42))) (q (q (w 0x12fa4e3c15706e1 0x12941b389c98582 0x1dec42e43678a4a 0x162c20085250a3e) (w 0x162e0ba866b076a 0x98c34d83670b05 0xed435680a90b16 0x42418643678cd6)) (q (w 0x1a0410484e28213 0xf744f344e384ea 0x1ab615e86dc8b17 0xd9e29b88a106cd) (w 0x1ed23bdc18b120d 0xa6c1fc47b58d02 0xebc1df872e87f3 0x272e1c38788920f)))) (q (q (q (w 0x24ce1da802f1265 0x20d24eac99906c5 0x158414189d782ae 0x3043d049d9876a) (w 0x4c35649dd876a 0x1a2c4c382f90012 0x12f41da88d907ba 0xae41b046ad8df6)) (q (w 0x2cc05882f9001e 0x10444658525017e 0xed40ab80910f4a 0xbd402a80788df7) (w 0x23660ab863c80f3 0xb5c22649df876a 0x1fea0ccc4e90332 0x236437d425d84ba))) (q (q (w 0x98c13042d7876a 0x1dea130c58306c6 0x1da43c483670cea 0xd9e2a6885f049e) (w 0xd9a274c9c70f21 0xd9e32984e90492 0x53c07785610ebd 0x122c0a7c7a5076a)) (q (w 0xd9e2a8836b06ce 0x1042274c5251265 0x160c14182a5854a 0x2c415282e08ceb) (w 0x19d4292893306c2 0x1dba152c3b5138e 0x13a2170c75501f6 0x13a61da82830162))))) (q (q (q (q (w 0xaf2214c3b50851 0x11743e5467585f2 0x1e42334c6690fa2 0x1bee3cb878908b6) (w 0x45412c81b509d5 0x4561da88850f0e 0x18be33d85eb0c5d 0x7062f6818b0381)) (q (w 0x7022f9c3850be5 0x6ea3afc17512be 0x62c32042038406 0x10ce29384328c83) (w 0x3fa2adc4cb0ab5 0x125c19b40ff8b8a 0x17141e14337892a 0x1e223c3c7890dc2))) (q (q (w 0x1dba3fdc79108be 0x1e3a442c77708be 0x272a4afc79708ca 0x1dba4f1c5f3138e) (w 0xe1c3aa49e5870e 0x1e244ec82d693d7 0x17cc4f1836b070e 0x1ab64ef86ac93b3)) (q (w 0x13d43f884a5129d 0x1a7c19980b10d12 0x55c46c854f0822 0x1f443b784cb0a62) (w 0x22cc29e83870fae 0x1ab64e586ad076a 0x276435683870f95 0x272a356c5f313c6)))) (q (q (q (w 0x1ab62f986ad0b8e 0xed435b852510d5 0x1ab64e586ad0be6 0x28235bc0c10f49) (w 0x2ec1b140a1817e 0xa0c08a8410929f 0x15842d687a113ba 0x13a441a4115876a)) (q (w 0xed42e3815705ae 0x278c1b589cb0507 0x92c3c442d78be6 0x1ab635687a1870e) (w 0x20d63f584690f8d 0x10ae2c2842b0465 0x66615c819904ed 0x158c1aa821704c1))) (q (q (w 0x236420880b10fe2 0x94c1da85c702ae 0x14c42a786a30bd6 0x1534261876f1166) (w 0xed416b86ad0a7a 0x10aa130c3870be6 0x26e44c382cb0332 0x1494294835706aa)) (q (w 0x1ca4130886b0182 0x1ab416b8419070e 0x6663d085f3076a 0x200440680fb0efd) (w 0x9de22187d284c3 0xb5e2de85c50f31 0x1e443c780fb0ed1 0x98613087628857)))))))) (q (q (q (q (q (q (q (w 0x10ae127842b10d9 0x1704261c3830f11 0x10ac130453d90ca 0x77447642618332) (w 0x24a446a830d0802 0x18442f685eb009e 0xf0c33d83490dd6 0x115c3bd818b042e)) (q (w 0x1d8c406877f0f32 0x1dea0eec1991002 0x15440ee43498c5e 0x776041819904ee) (w 0x14f413bc71d0fe9 0x125425281dc8787 0x7760cc83c304c2 0x9863e582e10f91))) (q (q (w 0x1e22170c19904ed 0x26a43c8878f0692 0xd262b08935049e 0xe0c1e1c24f0f19) (w 0x1e1a1c1c1dd091a 0x1f5c13081c3094a 0x1f2c3e487cd0eaa 0x16f41a484f10706)) (q (w 0x256c0ee848d0916 0x7764e3874e8387 0x6643cc83670f1d 0x271c0ee846304c3) (w 0xb9c1fe41dd8b86 0x104429281411266 0x13a446580910812 0x16fc3cc4091876a)))) (q (q (q (w 0xdac14181150122 0x2460e181dd0332 0x20342df82a50f21 0x2460e181990122) (w 0x1f4c2df82a50f11 0x2460e181990122 0x456048824905c1 0x115c08a89c704c1)) (q (w 0x6643b1880d1002 0x92404881150d6e 0x171c3cc40918122 0x66408a80910b7e) (w 0xf0c2be82e08123 0x26540a7411585c2 0x454048836b0b7e 0xdac14187988123))) (q (q (w 0x53e0cc8091022a 0x53c0cc89c70f31 0x1652048c091022a 0xcda08ac55d0512) (w 0x153a0a7c8130672 0x19cc2a741c38a62 0x53e0a787cc83bb 0x126424b84610f81)) (q (w 0xa0e26d892a84c3 0x2ba152c1870945 0x20c2ed86490742 0xcde07b825685c3) (w 0x18442f5815b0451 0xea41b14349842e 0xf7c1d4840a86cf 0xda405083608707))))) (q (q (q (q (w 0xfa44fc840a8143 0x10ae239872a87fb 0xdec1be83f505b9 0xa340c788448917) (w 0x1240cd418f8a8a 0xd2a246c447088a 0x102417582f1080e 0x5161d5840d028a)) (q (w 0x44224cc1990f15 0xd5434e839b04b6 0x158c2c183ab0ac6 0x4460a283ab081a) (w 0x51625c827d0b0d 0x141a12dc3db0221 0xa443d9427d8652 0x1f9423587da8523))) (q (q (w 0x149c226439b8eae 0x3c16e44a386f2 0xae40d944b9863e 0x1a94007801305f2) (w 0x2c41a5453d8686 0x18f41ed853d06e2 0x171c1da8745081a 0x14342bd437182ae)) (q (w 0xb4c222453d8aee 0x129c282457789ca 0x10ec21144ab8956 0x1aec35e866b0cee) (w 0x105427c84cb03da 0x1dfa0f6c4a70a66 0x1242fa443b9352 0x261c32340498b02)))) (q (q (q (w 0x170613688c48b0f 0x10341ca83b70205 0xe561cf82e48207 0xe7e15d82bd06f1) (w 0x195a2edc5c91329 0xe2432b462f88ea 0x192623c84308c8f 0x15662ac855700fd)) (q (w 0x19ce1f983ed0e91 0x198a352c1990ee1 0x1ab600680070022 0x155429c82970b25) (w 0xe1c39646b78a5a 0x4400680070cae 0xda41ce853c8e3b 0x1dee1c386568e57))) (q (q (w 0x107e160841f0e55 0x1cae2b085ab1225 0x1ca23c3c32b0259 0x1ece39887a18712) (w 0x1c379885b11d5 0x1bce3d0873106d6 0x1844494824b0e2d 0x1ca422f854f0d46)) (q (w 0x152435686f3051e 0xc7c16e46f38a62 0xf8c207800d1416 0x1ecc35681570b76) (w 0x1c00886f30cce 0x1bce38e8435001a 0x1bcc38bc24f0e85 0x115c0f646f38d5a)))))) (q (q (q (q (q (w 0x1c763bd87ba83db 0x1ab437982430e35 0x16ec1f1840e8de7 0x1e8613787248e87) (w 0x1ab23d9c28912f5 0x1c5e39483890e2e 0x85c30f88f90c49 0x204e1db83688f83)) (q (w 0x22e2422c28f0b1d 0x11e447e84471446 0x22ce183840c90b7 0x103245cc24f0d59) (w 0x232e1ed88c58752 0x13fe17883db09fd 0x1ca2475c2430d59 0x1c45c87bb08de))) (q (q (w 0x1c72394c00d0022 0x3400880071172 0xecc1d482f88e3b 0x59c18f897e85f3) (w 0x1cdc20682f902d6 0x16ec37981570e86 0x1c5c39883e30d5a 0x44003871d0d1e)) (q (w 0xa3c49b416b801a 0x14c442480cb042e 0xd4c44086fd0a72 0xf1c32a86fc85f3) (w 0x1d1c1a982f91102 0x1a5438b873106e2 0x1c74347872911d6 0x22e43dd816b0e96)))) (q (q (q (w 0x1ab40068011000e 0xbe607088aa82d7 0x195622c84cb0d6d 0xae41be80eb06c9) (w 0x3ae0b582bd0576 0x190232fc16b0cbd 0x1b0413c471788ba 0x9e631886110cf2)) (q (w 0x198a38ec1f909f5 0x13dc2fc4729849e 0xe9c1d0826904e2 0x3ac1c3898284d3) (w 0x5ac17a82e905de 0x3ae32f87290f76 0x2e1f481410015 0x28ba27bc3e1145d))) (q (q (w 0x55c43a465f87b6 0x4462d681108e8f 0x5662e7834702b1 0x28bc06e835f057d) (w 0x1d21afc52706f6 0x155410687ad04d2 0x215c34c883f094e 0x9a634f86890d2e)) (q (w 0x1002240c5b30901 0x16b6450883f11ca 0x10f23a5c5190ae9 0x1764456869f10f6) (w 0x10a43d246098c12 0xa0e16982828f4b 0x10823d6c18b047d 0xecc25c487587de))))) (q (q (q (q (w 0x21ee206840f0752 0x261a455c3890fad 0x1e9c1be838d064e 0xcb41bc432786a6) (w 0xcb41bf48e5888a 0x1140f548eb8652 0xf041d88008808b 0x23e616988fe83d7)) (q (w 0xbfa47ec35306cd 0x13bc0e448ff882a 0xecc25741c9835e 0x4161c88104895f) (w 0x10821c8c17511fd 0x172420444ef87b6 0x106432448ff867a 0x24ae1f789868c93))) (q (q (w 0xd8a499c0bb0ddd 0x62c45849378762 0x22c622b84150da6 0x100445882c30f81) (w 0x204a4adc549042e 0x16dc4b648138176 0x25fe06e837c92f7 0xf1617382f10789)) (q (w 0x1d224cac46f0edd 0x26e61c68321060e 0xe741d2888906c5 0x27761638a2c93b3) (w 0xdfa4f1c3a90e91 0x18f420480ed063e 0x6bc24649ed87c2 0x20c442c842693df)))) (q (q (q (w 0xecc3a448598aaa 0x38c06e869493eb 0x27e6423840293ef 0x19de30886770635) (w 0x27f619e83410e91 0x27fe206841107b6 0xea44ff891113e9 0x173c0ab89f593fe)) (q (w 0x280602983c893ff 0x17fa09cc3f70271 0x93c3bf43f7859e 0x1b0433b86bc9407) (w 0x1d0a33bc5450b26 0x1b1235ec7731146 0x1c8c10887771402 0x2806501871b03e2))) (q (q (w 0x8061008681043d 0x27d210fc9e50ee1 0x27961c487731146 0x1dcc4fac3890edd) (w 0x281608388889407 0x14aa2c3c5870e91 0x26c04f837b0726 0xc9c051852a813f)) (q (w 0x27c1b18365071e 0x181204fc41906a6 0x1d24193c9870966 0x25a434a809f0506) (w 0x10643a6877d032e 0x1dbc442847508de 0x65e47a844f0e36 0x1e521c7c9950ef9))))))) (q (q (q (q (q (q (w 0x13bc32f8363005e 0xd4c47c85870752 0x27e002809e8727 0x1da21c9c3931405) (w 0x8344ec877313fe 0x107443184a506a6 0x14ec0cb81dd09e2 0x218c29683930eee)) (q (w 0xdea259c4f1083a 0xe243b945878ce6 0x14c36283470c0b 0x5b40e48609034a) (w 0xb3c21780310316 0x14ec0cb837f06be 0x12cc3a683930eee 0xb2c4fb85870f06))) (q (q (w 0x7263b78353058e 0x724259c3db1405 0x27dc50641c9930e 0x72616583530392) (w 0x91a106c1dd0419 0x27da0e4c1c9033a 0xe241bf8773049a 0x26e418f876f0d4a)) (q (w 0x12416d4587931a 0x27f41c742db8b02 0xe143b9438f8752 0xe3e0cb8771071e) (w 0x1dcc1a988f913c5 0x1dbc1c383890ee2 0x16e44f34581860e 0xa3c3db86b68c13)))) (q (q (q (w 0xbe441b86f70f06 0x1dbc1c3877106a6 0xea43a489fd063e 0xe3c2c38781060e) (w 0xe3e4fa87730b02 0x20da2c0c2a7022d 0xe3c21d45879086 0xc8c18f85868d4b)) (q (w 0x1dc607084208e93 0x1e5617883db1139 0x1da214bc2970b2d 0x244c1c7883309c6) (w 0xa3c2ca85531032 0x26a43bf85390e36 0x6421c7c7810962 0x1714100419192ce))) (q (q (w 0x8be117888e8403 0x8ba271c5af1105 0xb3c21c422f8b5e 0x137c1f9895c8b2f) (w 0xa0e23b82829067 0x1c2431c5ab135d 0x1a94206407183aa 0x2fc09741d5881e)) (q (w 0x19be05f866e825f 0x23c22b8c28f0ae1 0x3a64fb80e9004e 0x23c450a838d1301) (w 0x10434a80b3112e 0x2124097837d141a 0x1dd2074c0e906a6 0x7d41c987bd02e2))))) (q (q (q (q (w 0x8740c582a50eee 0x1dac11d82370436 0x153c35186110ef2 0x27920fac1970a7e) (w 0x69c0fc877d0b72 0x153c35185ed046a 0x7d414787830a7e 0x65c3b4824700a6)) (q (w 0x27dc00b843b0a5a 0x8d607086f70196 0x136448b83770b49 0x129c38e43778b72) (w 0x1dd41bb877d0676 0x6140c587770726 0xa3c3c18235047a 0x5c02981f5050a))) (q (q (w 0x1a243518611048e 0x1bdc3b4854f0d3e 0x14b44fb80cb01c2 0x7d621d81970a7e) (w 0x8d619983390d79 0x67c26488730845 0x129c11a84fb09ea 0xddc3ba877d0922)) (q (w 0x6140c587770726 0x91c3b4824b0a9a 0x1a7c34486990cd6 0x65c29f852d0a9e) (w 0xa3c3c182850876 0x1dd20cfc0e10dee 0x9cc3528075018a 0x1de40f881f70126)))) (q (q (q (w 0x1dd203ac063020e 0x13ec0b684a70066 0x91c11a80750346 0x1a2434c883f0bda) (w 0xa1c0fa86c50d3e 0x146c14787830516 0x1a8c308819f047a 0x1bdc3b4814b0a9e)) (q (w 0x27dc05f80cb01c2 0x65c29f852d01d2 0x19cc49740338876 0xab4049827b068a) (w 0xcc3be85b91402 0x1c6c142828f0f06 0x153c35185ed048e 0x38437b87690296))) (q (q (w 0x65c29f852d01d2 0x7d436280630876 0x12b4211403393ee 0x1ddc1c9877502e2) (w 0x86c10e818b054a 0xcc11d82370a3e 0x1a8c34c86110cd6 0x1de43b582470a9e)) (q (w 0x65c296853f002e 0xce06589f70876 0xe4c2b984ad0ee9 0x62c152877704e2) (w 0x8dc28d821b043a 0x1a64308883f0476 0x1de43b5854f0d46 0x18e296853f032e)))))) (q (q (q (q (q (w 0x75203ac3891145 0x1e0c30283e30b76 0x1d41238063051e 0x1da400b80330db2) (w 0x27dc07086f70876 0x93430240338196 0x10ec4fb80330f02 0x248c50140338ede)) (q (w 0x261a031c03306a6 0x263444d83610966 0x1d61a9852d0f02 0x1edc3a684850391) (w 0x65c21e84390316 0xe4c3bb850f0a72 0x206430240c59136 0x14b43c0876f1136))) (q (q (w 0xa3c44986f682e3 0x1edc2c98769050a 0x31433c86bf02e2 0x1d41bf82cf0086) (w 0x2cc4c386950ac6 0x2634017836306c2 0x1e0c29c803306a6 0x14b43c0850d00c6)) (q (w 0x2832021c89b0726 0x10e019804306a6 0x6cc1c789b110b9 0x1dcc067824d076a) (w 0x16543c0855313ea 0x14e434b8857105e 0x18c3c1828f09e2 0x1bdc1f28a0280eb)))) (q (q (q (w 0x10c2a783c700ea 0x65c03187830a72 0x1d6019835306f6 0x31636c8889026d) (w 0x1edc32089730bfd 0x9a43ba83930eee 0x1de43b580c5048e 0x1d43be803301d2)) (q (w 0x10c2a78697115a 0x65c03187830a72 0x1bdc470883080eb 0x153c34b885700ea) (w 0x14e40cb803306a6 0xce02180630f06 0x1dbc3b483710c09 0xce21d80330f02))) (q (q (w 0x106c424809b0575 0x173c25740439416 0x1d629682a280c7 0x25ba04dc5670249) (w 0x16e430e40c58596 0x75c0f788be819f 0x225a074c5610b46 0x10e1a9802f0086)) (q (w 0x18d209bc5ab01d1 0x12aa0b8c66b107e 0x15d42bd85190322 0x18442f5883f115a) (w 0x1a8c34c86970156 0x14b422c854f0d92 0x64613782170a7e 0x19fa0cbc35d0ad5))))) (q (q (q (q (w 0x5ac39f40eb81d6 0x67e1df858482d7 0xbba0e4c3870fa9 0x18520eac0b3017e) (w 0x28a20ebc3a90766 0x276c11b41ef8b92 0x14fc296828f0a9e 0xea41d9872083eb)) (q (w 0x85c14788c2843b 0x9c64a988bc846b 0x241a151c5b907f1 0x17cc13b435d876a) (w 0x4461ee811084ef 0x6aa1bbc3ef0ee1 0x16fc21441ab8362 0xe4e0ab8742871f))) (q (q (w 0x4521fcc53509a1 0xd6432f41158a8a 0x10e62df87a48853 0x1eca21dc35b12fd) (w 0xfcc3a4443d8a8a 0x12462e287b488b3 0x1702046c54b0119 0xb4c47244ab8a6a)) (q (w 0x12ce2a488b0895b 0x1352268c3f30b0d 0x85c01b4497892e 0xbb62a482ec806f) (w 0x216a130c53b04c1 0x115c1c844d58832 0x143e29985ac8723 0x1d7a179ca0d05e5)))) (q (q (q (w 0x115c0e0456b88ae 0x9a623282688383 0x162a06bc54501ad 0x111a2bdc5b70ace) (w 0x796291860f03ca 0x1fc2198c33d0661 0x3aa09ac13508be 0x71446645878012)) (q (w 0x17ac296826d00ea 0x71634c883f0d46 0x162e3f586d30fd9 0x68a213c555084d) (w 0x38c34941a392c6 0xedc24045ab81ba 0x16b61d685ca8903 0x1f0400d801905fd))) (q (q (w 0x62c0f188cd034a 0x6e0ba8415042e 0x1fc22e0c3e3145d 0x1a6a2e5c3a90766) (w 0x120c51546058b86 0xf94459890e8c1f 0xb9c44c83988c2b 0xc5c490461d8a4a)) (q (w 0xebc09a43178632 0x140c1918591077e 0x113c25880ff0b8a 0x97438a820f08a6) (w 0x4d61ef88c481ff 0x103a18cc24f0f35 0x19da1efc40d060e 0x23c2281c18b0996)))))))))) (q (q (q (q (q (w 0x22b441c45918596 0x190635186970c22 0x1f5232fc28f0e21 0x5cc2f146738712) (w 0x2334476888c8cff 0x16e44b646958a62 0xd541d4886a8d37 0x1af6121879a8d4b)) (q (w 0xd6e06e835b1245 0xda2019c033043d 0x82c101421f8592 0x82e24185b08407) (w 0xce4d480330efd 0x26a05cc0b909ad 0xa84096409b85e2 0x1e1c467407780ee))) (q (q (w 0xb72164c37101c2 0xfe01f80e10f0e 0x22ea195c32b0881 0x17b40d144418aaa) (w 0x24320d1c1870c22 0x90c01944d787ce 0x1afe13785108487 0x136420c84770919)) (q (w 0xea41ee87468d8b 0xf741f389828db3 0x10a427b800e8def 0x13de2b385a28853) (w 0x157410d828904ad 0x95e2e188b48437 0x18238dc3890f91 0x760e3810b003a)))) (q (q (q (w 0x24ea030c1990f89 0xc9c4a3410b87e6 0xd4c0f583628e3b 0x1d0e237898a8e7f) (w 0x1e243cd852d0d32 0x93405980ea8e93 0x87a3a6c3530d3a 0x1cfc474421f8766)) (q (w 0xb043c784a70c6a 0xea40198369018a 0x1e6c10f89470d4a 0x20fc33580bf049a) (w 0x13ba062c35311f2 0x251c21482f501ba 0x1db408d42f58e3e 0x18d4131826f0db6))) (q (q (w 0x1e3c1608311094e 0x1a743cd89dd06d2 0x21ac019883f0cd6 0x38c4cf46358766) (w 0x18d405982e90e7f 0x1c7c47c80c505ea 0xf1c44c40c586a6 0x215c18785850552)) (q (w 0x1e7434b86dd0996 0x9bc2e087430f36 0x1b6c174853104c6 0x2ec05980330d92) (w 0xecc31a886b0152 0x1e4429f83530e3e 0x1e341c3878b018a 0x3aa154c46f0712))))) (q (q (w 0x13c41a980b30852 0xe243c683870f16 0xf1c16a42f58552 0x1e7447e84f9128e) (w 0xd4c34e879b0b82 0x1be40a0887a8853 0x21041f0828f06fe 0x23f43ce85d1128e)) (q (w 0x10a407580dd06b6 0x14b43a1869710ae 0xaa417a869d0f36 0x1e4427883530a9a) (w 0x1e341c3878b018a 0x154c46f0712 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,1013423726283423879),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,314471832664642107693014097961),(14,1207024627612819469),(17,515044718053547161499015979150),(20,66497856797758229383905413),(22,1044961022799741061),(23,14765670533),(24,71335183677961894102401192),(25,1474612),(27,108209781791927237704228868),(30,67103094448298091678449812),(31,569519521387259810858090619028),(33,122060556394658),(34,8560329705973257404567),(36,1148550411634647175),(48,139102583201864),(49,1085491219013312672),(51,515041394060900506934109675662),(52,66498484090639526938181777),(54,41210530509533317509903960959219826808),(55,108313439240333),(56,918838238302544004),(57,389300641935207681905832873525591345864708),(58,14020097521899533074492),(59,636368282696837949030854172807),(60,4442283510990026350577335271522436),(62,67103020796430335752716433),(63,309519165997544756919495245870),(65,67),(68,47857724901377831845008427745496104968),(69,1153045214564843713),(70,1396163716596441095),(71,2576175539736601708340871393149008),(72,139103523110999),(76,129660504112334830194294803),(77,9445881515601102094555),(78,1153045213625295008),(79,8523427206779433664659),(80,8560320695475333660840),(82,116010960257179),(83,140752589553821),(87,126112335646474244),(88,140754468610253),(91,896315842521899142),(92,720662262109577349),(98,126039040104015271820140648),(99,68916889231285583149793437),(100,14020097521897922011165),(103,9408924972110560370878),(104,170430141087763),(107,309071608233921923618160084809281547011707353434308612),(114,74961333834901890245099640),(115,999917328669073543),(116,9445881522747390787746),(117,131951194325124),(124,8117414157133750182035),(125,486445391383273513),(127,1139537162514931817),(128,14899929247),(129,77379554490073567854813330),(130,995397782834733202),(132,762601591827481013987880181787),(133,9408956492909435781240),(135,703187724824897537175839735820),(136,140204712927451),(137,1387177408733814804),(138,210015244501051),(140,1085497268072390820),(144,292182261315732151377418469398),(145,3481957),(146,77380661420845722727334094),(148,32040297805993102333558828),(151,14093983877),(154,1153045214363123871),(155,9408979020803647176866),(156,77077913299456171521073309),(157,123705863938078),(161,9408924951217557463185),(162,9445872508950931841197),(167,1657456611449176161),(172,1085491220019945617),(173,51509734987502575367690101888523583492),(174,222108194734179),(175,13245334269153927553118),(176,218259904036963),(177,1153061707239112815),(178,108312969494662),(180,102266662445202),(181,1966243),(184,126035128867289459990233148),(187,881448370804924729784841445381),(189,10773348923201055662084),(192,810742502202318980),(193,1026915284316102788),(199,38387896273771601955954735),(200,2535600816101920712779843510796317),(201,262474118076930293647676858374),(203,1017933924859789459),(204,16979533911),(205,95668787273862),(207,1139548160517578940),(208,125357547167876),(209,130870573873286855807803428),(213,869289845570257029),(214,1769972931565568044),(217,139103322169540),(218,864795044384989340),(219,108203399286036679835312166),(220,311994441502579288907440308268),(221,102266259734690),(223,114861087508177387602190381),(224,1072164277162116890666522288169),(225,1693419988264484917),(226,13909417057457275314221),(228,138546787590231),(229,77380587593335930254500013),(230,9445818464106941382829),(231,72846488535441619373424808),(234,113810326331526),(235,1013431426019033128),(237,33853833920188962692194320),(238,1715937986401435752),(239,31435797822528365793714184),(240,115457101795695838296924199),(241,10957937993567776972841),(242,631425288912419899384035377314),(245,121509860581509),(246,314474553264290111771061764137),(247,1121528813870424289),(250,38388007003775635751690262),(253,33853833920188962826453008),(255,869296994543485073),(256,9335137994714264248482),(257,1085469776657268881),(260,1085473625552068770),(261,140204444623077),(262,314474553374993101358751350876),(266,9408956494007470645368),(268,11363757363134139375652),(269,1878070867628875802),(270,1117016417478754424),(271,123708816654469),(273,1144045712428351662),(275,8458527442281703817503829112725540),(279,9408979014205570556066),(280,92368976379944),(282,4686022485557368897567),(283,170428463366166),(287,1396180759227973654),(288,671102871911497781),(289,1581108),(290,4685936921012739637289),(291,426024),(294,139103322169477),(298,4612194981816908029993),(299,9335137992517187403981),(300,7084410015749225414812),(301,1153060607929049303),(302,131956831363177),(303,7708078289670069414977436868059186),(304,4464634542225271103526),(308,62642445476905408454064726708182335517),(312,1080990365681393769),(313,32038784983802034472189980),(315,16644833367),(316,93998668456996079970009126),(318,77380144848943670346965168),(320,76171182117838041390874757),(321,1085494519158989007),(328,115457101795695841719476255),(329,869299742987010207),(331,2576165636820861038088427181686846),(334,105565935476894),(337,1148550410023739551),(338,262463237744544753136515039236),(340,15385449321178109714505),(341,1693419988264484965),(343,14765711517),(344,1121528264248836324),(345,16980263069),(346,1117020816129425449),(347,1148557009375518910),(348,887298196832829572),(349,896305396087570564),(350,950348591616016516),(351,124804368744580),(354,11363649242107862032389),(356,5132006769845088456258192042885279),(358,125358017388676),(362,122060220784775),(363,141304224686200),(365,9408924972111030304974),(366,126457663250566),(368,2535563671855190644012429787316228),(370,15053020595190753755202),(372,923326993851793540),(374,12654934865555545899046),(375,932334193106534532),(377,8486470663285737963668),(379,7727890247903576009709022910128169),(380,123709488152735),(382,21104030014092485154287791127778426921),(383,257522057164172478927826354196),(384,34714098371530974360876913147404806476809793323014),(385,1148550411231920335),(389,594278926303732231058777817224),(390,11363649242107862130708),(395,14093884498194371059791),(396,16913473660),(397,886458764233279465124794974246),(403,8892371100950639263949),(405,15436669071),(408,72846562295392469364818062),(410,111225344864161882050240585),(411,1032478867289171909012273487901),(420,589388335463155137688662001628497389436932),(423,107599010140684363212816420),(424,1144032512986611838),(429,140202833797267),(430,139103053660256),(431,125909316911319),(435,123709756686484),(440,139103322169537),(442,9187550532977523703905),(443,14698602655),(449,1013430326641557663),(453,14020088509751603486811),(455,1139547610292166804),(456,31133566403653505653219348),(457,1148541614467711169),(458,1010196854899879905402200621122),(459,14698111124),(460,8486502191235264528518),(461,9150611998933997396054),(463,8191322731717166416004),(478,1153061706366836926),(481,16711942240),(482,1135030266232430748),(484,10921017483819036778504),(485,14093884496543895789647),(492,17614218290707897049534109230584676396),(495,1153045214564819104),(507,13208765033582005379113),(508,1711436585125765173),(510,68010194853064910488985750),(512,11363649245956354228265),(515,140754468872411),(523,13208440776058035019817),(525,14899929223),(527,114853413662641073013882917),(528,122060489285782),(531,14020097521898996146268),(533,111225344864155832655675433),(537,1062975420302393508),(540,1139547611030364308),(541,14430027923),(542,210015244632123),(543,115759001155155279460483110),(544,38388006895661207953637405),(545,2039880),(548,76775645027646455489609894),(552,13208440776058035019846),(553,126459139006569),(554,16980304029),(556,1153061706769506511),(576,1148554809277931677),(579,1139543212782297220),(581,8486470663285670854790),(582,8781695141208057561256),(584,9335137989766461898914),(585,77681601346915056227614860),(587,33854018585804027250196524),(588,139102583783545),(589,1720444884563615838),(590,10920940888539839766533),(591,51510160965148391581751650419803832326),(592,277331515939669825596911108140),(593,8781690632659889864870),(597,11363757328498919055401),(598,8560329705974398599375),(599,1153054010859167904),(601,3800484181234002862121),(604,1035947775090065607),(607,107598382910851808959569961),(609,12885696599),(610,1135039063399170220),(611,1135037413527748780),(616,9445881514500583710918),(618,75264487748623469815120038),(619,9445881516150522241184),(622,8892375605650314879142),(624,9298167939327006572677),(625,77078356178959722744389794),(627,9408979015305954599074),(628,9445872508401713160401),(629,77380661434356521609183406),(630,1144046262788145326),(631,123709756727446),(635,1153061707239350462),(636,14093884498193834369118),(639,1035951624051941510),(640,77078319244940828349309135),(641,38387896287282400837746729),(642,419247151880939454853230208444748456411142),(645,14765711541),(647,126035128835757662777286697),(648,1387175209710559252),(651,14093623317),(656,140202833797270),(670,1711436585126035516),(684,37783470270965980770877486),(685,14093884491596093415511),(687,131956697145449),(693,1072164286016599082043380768809),(696,4686036011203080994847),(699,9408884439714182652111),(701,1148550411634614491),(702,16710901847),(704,77680605074114638739832972),(707,8855419053362740609158),(709,881482829618542753614930550825),(711,38387564200847577482436649),(712,125908510998661),(715,108206203191135883687157858),(716,16644751479),(725,1008924524165496928),(726,1153045214564933789),(728,140204444623080),(730,141304224686176),(736,1148541614467727495),(741,123709890871368),(742,1153060607928795284),(747,141304359002208),(748,3481897),(749,136905372786913),(750,63145550647122476797166260155119534116),(751,1751958533056086060),(752,1823994134176776196),(753,1842008532686258180),(754,3514711),(755,126035128903311657187844116),(756,3514653),(757,3547445),(758,3547433),(760,3547409),(761,15033376855),(762,1148550411634647206),(764,262470492037476332793191841836),(765,3514655),(767,13208364209916567142441),(768,252559716987521837668862312452),(770,1139543212715417788),(771,76775054655263353682968724),(772,9408965510005369061569),(773,851262251310317621),(774,13614165527149926465544),(775,136905372770529),(776,3547447),(777,14942340130748496445506),(778,9445746393866707402911),(779,1783483730447679532),(780,1819512527466643500),(781,1842030525603495980),(782,1130529965207118029),(784,125908846542981),(785,3121461),(788,123159664599136),(789,14362288225),(791,5387052824449145184297),(795,14020088513049668231213),(796,1711436585663029340),(797,1148524020670759074),(798,1153045214430617760),(799,9445872500153832145056),(800,113945612398711185963532310),(801,3481929),(802,3514697),(803,657599221734514785),(804,1121523316177797284),(805,126034501659974902867107860),(806,1026900988382969956),(807,3023159),(808,14094442945647475408958),(809,139104932995303),(810,4686036011203685048382),(811,80273342496840),(813,14056855885013754445856),(814,15827743316089871400992),(815,1134993976039800895),(817,105562915258500),(818,1134987379439861884),(819,1143994578694602878),(820,131956831232041),(821,3416421),(822,9445746390018014355616),(823,14765072517),(825,138546787590241),(826,65894242622850078675615876),(827,38387896273771601955635238),(828,3481959),(830,76171182117838041390874820),(831,123615100264526885496700934),(832,1139516821281816738),(835,38388006967746293204910118),(836,3481969),(837,1148541615004549255),(838,124826092412252981700476978),(839,963850593599782998),(840,1035908187637710950),(841,1008886589873487968),(842,6247281771453190981323753208913926),(845,77077913376038258994585776),(846,139103322128532),(850,15101288629),(851,126458266828947),(853,15790975927630359339028),(854,1573027),(855,1026940575902449812),(857,15385147558008279416877),(859,4686036011203483729982),(860,103367511454560235886788630),(862,16912916604),(863,11363757365882515595284),(865,940903648091924295048869347388),(866,9408924972111029977256),(868,544992733543440404),(870,139104932995304),(873,13134545706772720951337),(874,126034354072493372836585513),(876,140202833830081),(879,125352446599209),(884,9408924967160811716770),(888,1153054010859307153),(889,1335399),(891,9408852910117939150934),(893,131956831944809),(894,711649014467035166),(901,8412706209390170570900),(906,126455112474729),(907,15237582624166085640233),(908,1157565304919687264),(909,125352446558305),(910,8892371100950639263936),(912,1117012568181407864),(913,9408924972108614082722),(914,4612194980714644938793),(915,8412679160296561352741),(916,136898996650116),(917,1148557009375502524),(919,1008926177124515936),(921,106113677393948),(922,139103322169492),(924,38387896309803694757945382),(925,4686036009552672366623),(926,572024229797994543),(927,127008023134343),(928,139653412757623),(929,1693419988130340937),(930,1153045214430625985),(931,1148541614937571521),(932,1873635996337119345),(933,14020088509750999482428),(934,1139542662221324422),(936,1148557009375469775),(937,4686036011201939808287),(941,125355600846953),(950,15100813340),(957,657599221734514775),(970,126458938482903),(976,4612194980714175078429),(979,8523395679379461947524),(980,1396185709312122911),(981,111225344864161882050388047),(982,11437512807084357656598),(983,14020088513049064284205),(984,92368977051688),(989,1116972980930379896),(991,125352446664809),(992,11400551763843016368132),(993,9445818456959444811983),(999,93091568245876895357747245),(1008,141303419248764),(1016,119860593524808),(1021,126456723087465),(1022,1148557009912299708),(1028,1116980128896811128),(1033,15101100189),(1034,9150598493085333971064),(1038,623994323909329235073576566948),(1040,9408956494009484279928),(1048,1720444885033271327),(1049,1148557009375387855),(1050,1026943868463816800),(1051,1148536116574019782),(1053,3383607),(1054,1720444885033295903),(1055,3416445),(1056,14093884498193834369086),(1057,1153061708313116883),(1058,38387564200847576878358559),(1059,1589840493758890006),(1060,14899929238),(1061,16846127252),(1062,1153060608667254932),(1063,1396180759832076310),(1064,1396163717401845791),(1065,1153061709319864540),(1066,17114521759),(1067,3383679),(1068,38388006967745193223880735),(1070,9335178533710866424028),(1071,983080),(1072,1148557009912430812),(1073,140204713058509),(1074,141304224751712),(1075,141303955292256),(1076,1148557007965921468),(1077,14765670581),(1078,2039848),(1079,141295700902008),(1080,106113677393950),(1082,120410952949910),(1083,1148541614803132575),(1084,105563787812996),(1085,9445768917363543564448),(1086,35062058781549237331288084),(1087,9445881521099398504638),(1088,123709488251039),(1091,2535603293493525574025291447631910),(1093,10469310492),(1094,1387175209240657940),(1096,139103322169525),(1098,3088693),(1099,14765711508),(1100,138003609215111),(1102,126458737123534),(1103,126451958226985),(1104,3416373),(1106,117658549485654),(1107,10805813344),(1108,1153060607592603709),(1109,139646433435745),(1110,3383655),(1111,72241878051680067519840390),(1115,1153061707440586911),(1116,2039971),(1119,1153061709319880926),(1120,118207634505758),(1123,16711860310),(1124,1400686012485501032),(1125,1153045214363574432),(1126,1387172460931489828),(1128,1396180759832076326),(1129,15101214877),(1130,89464348029142593159110694),(1131,4686035998005317124127),(1132,1153045214430617793),(1133,1044961022799282309),(1134,1080950780511256639),(1135,89464237222577360865640456),(1137,118211593625623),(1139,14020088513050473570349),(1140,864776898751209525),(1141,131406069620886),(1142,262463237855265752723526688774),(1143,8302025743298712887456),(1144,14430011540),(1145,633901773896658357116427010258),(1147,9445818464106941358256),(1148,1040455223410835663),(1149,3137895),(1151,9187564039927511089359),(1152,14430027926),(1153,1071984270166999175),(1154,1153045214430625949),(1156,1720444885033213983),(1157,130306893521044),(1158,9445818456959444705440),(1160,9445818456958974943392),(1162,14094467253),(1164,14430011573),(1165,89464347903039054343880711),(1166,1085494519158849702),(1167,9150242665829321703544),(1170,126035128867289459990429732),(1171,13872514559911377379369),(1172,1396172513494868009),(1173,8449613206687204286623),(1174,14093884498194169970750),(1176,131949516365865),(1177,139647976980508),(1178,16711483432),(1179,120410617389204),(1180,125358419640452),(1182,1148557007630377119),(1183,886403455692537632954362961961),(1184,108203214755541699464314921),(1185,9150589481488032718968),(1186,74961333861926786544353400),(1187,119860593524928),(1188,1387164214594281513),(1189,1148557008100139198),(1190,77077913200374231879385247),(1191,14765670557),(1192,1657386792460812368),(1194,14020097521898996146236),(1195,968387732626989206),(1196,9150580475938179620984),(1197,31133566426180850310094889),(1199,1080989267780378729),(1200,77380144655278989490118816),(1202,1139547059999326328),(1205,1396220895764561958),(1207,120960709066900),(1208,130306893562061),(1210,419245490366227133614272204014627229769734),(1211,125358352932996),(1212,118203875909655),(1213,77077913376038260135559344),(1214,9298167939327006572692),(1217,981902380337037398),(1218,1148548762098712766),(1219,125908712800453),(1220,126037785180420023637155881),(1223,11437553347727341248553),(1224,2941239),(1225,122408425186410819356295234),(1227,140204444623079),(1228,123155302629472),(1229,1004420928095387807),(1230,1148557009912316094),(1231,1040449725516660871),(1232,13208337187768711561257),(1233,15436906723),(1234,17047691390),(1235,11437981243027986300966),(1236,2039860),(1237,11474338740137854574621),(1238,14093884498194169970782),(1241,9150566960191495512184),(1242,131407076188294),(1243,981886983952621719),(1245,9445872513900143747292),(1246,126457663250569),(1247,77380144857966263838302384),(1248,1035946125889290374),(1249,1071983719874216099),(1250,945862358539344282457517572136),(1251,139104395993281),(1252,107601666449312979251273769),(1253,12885893207),(1254,1121526065091354820),(1255,140204712665245),(1256,1121527164602982497),(1257,14765711556),(1258,1008927276904005728),(1259,1148541614803255489),(1262,125909182554260),(1263,1153060607928950977),(1264,13909367482122682908708),(1267,9445881521099398504670),(1268,1013431976714305617),(1269,92367097618472),(1270,1153045214430683343),(1271,8781695141208057553064),(1272,9445881514501254799550),(1273,9445881516150522241214),(1276,314466089898014505589604089878),(1277,9445881514501254660255),(1282,10537312308),(1284,2924853),(1285,14899929286),(1286,118211594543254),(1287,2474746160557239841457292339200020),(1290,14094540948),(1291,13171497719174300844068),(1292,1148544913002610895),(1295,1153045214564450461),(1296,15101255839),(1297,140204444549345),(1300,140754200355045),(1303,122060220809351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742596,get4 s2742596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be417c8141007d 0x13e4142828f078e 0x91a17ac7911082 0xe741db888b0322) (w 0x19040c580ed0816 0x32c4a382cf063e 0xf8c29084ff1416 0x1a5c42b82f50f3a)) (q (w 0x87c3cd852d0e86 0xaa400180bf049a 0x1e1429f80c50f22 0x1e341c3878b08de) (w 0x14c401940c58712 0x1a643a487431122 0xe1c3c6878b018a 0x188c3d740c58712))) (q (q (w 0x9bc36441918956 0xbd60a88a1e8553 0xe742b789c906d1 0x10861f684208817) (w 0x25f2214c3a90e8d 0x77403a44ff8842 0x77618984c680eb 0x19221fcc3f90bf1)) (q (w 0x60423c8419103a 0xb64022899e898f 0x11e023812c808b 0x27320cbc1970025) (w 0xb414082cb0626 0xc2016c4790832 0x16fc12d4031898a 0x16161ee84f68adf)))) (q (q (q (w 0x249432580a90815 0x1342205c1750cd6 0x89a268c4e505a6 0x143a113c1751142) (w 0x2552113c227073a 0x46c09182630d62 0x143e160802b069e 0x14cc335883f0bb9)) (q (w 0x41408b45d1894e 0x45e0f5802e820b 0x45c33180b51271 0x85c0ba82fe816b) (w 0x2e402a82bc83d7 0x28241a7405581e6 0x1aba05cc175061a 0x45c49c434f91f2))) (q (q (w 0xfe647383f8822f 0x77a2eec0e301d5 0xb2420645f984de 0xb260a082f907ca) (w 0x28a416480910f15 0x1c2a164c78d10ca 0x2ec053863d060a 0x9bc36d83b71026)) (q (w 0x176c01987970e4a 0x28a43c78249026a 0x682053c1410e9e 0x204c05d811b0a1e) (w 0x1c94131826f0db6 0x12320d0c41d02ea 0x131c1fe81af09da 0x106423c802d10f2))))) (q (q (q (q (w 0x5044d281a10f1e 0x1d3c3c48473044a 0x27ba276c5c90f2e 0x106423c8031115e) (w 0x2c13787250f1e 0xedc1d989470db6 0x1e5c3a784ed0752 0x29c4d482250b92)) (q (w 0x1be416483191442 0xa144d2828f0f1a 0xcc2fc86da8063 0x14c18c82491026) (w 0x1e24363886103f2 0x101418283430612 0x2743a7878f08ce 0x16cc514894707be))) (q (q (w 0x27c204ec9970f2e 0x14c2fc40a789ca 0x267418c87891352 0x16cc514878f08ce) (w 0xb264cb879703f2 0x24401985f90631 0x119c3c480530492 0x1e2c3a781f90f1e)) (q (w 0x1db436382c907c6 0x1d3c3cb809d02aa 0x29c51489970b0a 0xc43c682850b66) (w 0xb8a018c24f04a2 0x3bc21c4091859e 0xed4274841082ab 0x194c0aac1550593)))) (q (q (q (w 0x17743d343099452 0x13960eb840c880b 0x103c1ef84590011 0x9bc36d876d0b5a) (w 0x108c33885eb0802 0x1e3c253846702ea 0xd6c5148797080a 0x1e2c2d9899707c6)) (q (w 0x14542a2854b134a 0x1b6a1efc535042e 0x272274c76d143e 0x1db427483e707ba) (w 0xfac37c409d8b66 0x1e2c0778851081a 0xb041ce852106d2 0x8ec25f85790196))) (q (q (w 0x17ac41d81230d6a 0x9bc200861f0c4a 0x85c01885b3013a 0x1ab41e183df0a6a) (w 0x93c3a78467094e 0x102c35d412384a2 0x10063928467094e 0x1b6c3b683b70341)) (q (w 0x48c4d2872504de 0xf0c128874f08ce 0x176c3cb4123849e 0x48e12783c30246) (w 0x12340c284c90e71 0xb426381af09aa 0x11e40f78a23134a 0xc4091878f0832)))))) (q (q (q (q (q (w 0x1d3c1ef82250ada 0x93c35683c304a2 0x108c1378a168063 0x129c233809d02ea) (w 0x265c51487970f1e 0x14642aa89a50b66 0xf0c10b85350062 0x26a4128824f0e9e)) (q (w 0x1e6c43383088063 0xc612783c30062 0x1be4098828f13f1 0x269406580e1078e) (w 0xb4c50c8a0d1416 0xe741d783bf128e 0xae204ec3530062 0x274c01780b30e7e))) (q (q (w 0x1e2a091c353112e 0xc422a81a18986 0x68401841ef8f36 0xce404e81228613) (w 0x7bc36d83090f12 0x1e5c35680310f36 0xd4c5068116813b 0x110436d80e10176)) (q (w 0x20f437c8175042e 0x1e5c514878f0802 0x16242e982490066 0x9443a783ff0ada) (w 0xc40d08031013a 0x6e418a894683df 0xda40f983550782 0x2ec27d84f506ca)))) (q (q (q (w 0x99c20586db0d0a 0x10d4392826d04de 0x129c3a784730f26 0x6e601882510672) (w 0x273433e83130141 0x6e43c7841908f2 0x2742b689a90492 0x1e5c128878903de)) (q (w 0xec450c86ae8143 0x9bc09183530db6 0x85c05c87250152 0x2e63c7874f08e6) (w 0x6e620280dd0f4d 0x2744514859d005a 0x1ab412889a90172 0xc43cb809d0ada))) (q (q (w 0xb0418481ef134a 0x682016c7890142 0x110436d83c10246 0x1e6c4d2821702ea) (w 0x194c4cb89a90f1e 0xc417582e70e3a 0xb4128874f0d5a 0x61446b86f8813b)) (q (w 0x2861bc844b1336 0x2e616982d90169 0x28407184db0169 0x110436d80b906fa) (w 0x149c20c878f02ea 0xcc10b809d0e9e 0x1e6c128847d0492 0x265c4d280310ca6))))) (q (q (q (q (w 0x48a050c02d0612 0x8ec065837b071a 0x20f414786c10c22 0x251c1bb83590df2) (w 0x1514050837509b6 0xcc3cd89a5042e 0xc241248653132e 0x1ab4016847d013a)) (q (w 0x3844ab402d8062 0xb6127802c8063 0x174204ec355126d 0x20fc2538171083e) (w 0x2d606080328143 0x211a05cc5a901d1 0x2433a40c18196 0x4c007858681d3))) (q (q (w 0x3a600780e88247 0x48a0b8c4cd00fd 0x139c0d0c3af077e 0x11220f7c16b09a2) (w 0x10d40c2819303b2 0x65e11081968327 0x14d413687cf0ae5 0x88613886b683b3)) (q (w 0x26a124c98706c1 0xbfa04dc02d07ba 0x261c4e9417982f2 0x22fa136c1a104a3) (w 0x9c61f988370652 0x1d8c16cc3890ea9 0x14941b242ff849e 0x10441f381d68613)))) (q (q (q (w 0xbfc3ac85bb081e 0x116427243598ece 0xe1c3ab437587c6 0x1d8c1ac875506ea) (w 0xbfc3ac85bb049e 0xbfc3ac81570ece 0x1d74265822085ff 0x1d8417f824f0ec6)) (q (w 0xd6605486be8443 0xcc3ac88910ead 0x14c41c483870eca 0x1d5438a854f0a5a) (w 0xd8a1bac7630a8a 0x1d6c20c80450f62 0xcc298854f089e 0x2712022c35310d6))) (q (q (w 0xdec3d883c70d3a 0x215c11d80cb133e 0x1a8c34b82170c22 0x21ac022828f0066) (w 0x23e444081d70dea 0x2442022c53f06a6 0x55c14782210b9e 0x8863b2874f05fe)) (q (w 0xfc43d82a10e9d 0x88437a814105f2 0xfe1a9869d07c2 0xd4c01f81d706c5) (w 0x88649a8762807f 0x1a643a7824f06e9 0x1d9c137822b1142 0x14d410b85c10dae))))))) (q (q (q (q (q (q (w 0x2a411887b10176 0x23fa01fc353007e 0xd0412b423187c2 0xdd629a85e684af) (w 0xdde17883ed1139 0x87a1efc4b70c09 0x17140a24401817e 0x101615083fc828b)) (q (w 0x116220fc26f0485 0x5a2211c3930b76 0x8cc0194169844a 0x30e06180328467) (w 0x94a05ec0bd0065 0x8940c04253844a 0x112648a80328303 0xca225c9190065))) (q (q (w 0x224401940c7818e 0x11f6285803288f3 0x6d205bc0b70065 0x8940e741b5844a) (w 0x8961128258839f 0xca12cc6a50065 0x11bc3e240338d7a 0x12fe36287dc891b)) (q (w 0x1862261c1f31235 0x17dc06c82870516 0x48a000c0010bc2 0x27206cc3b10782) (w 0x9041b144c78176 0x18f2120c35504b2 0x13561ff88a5054e 0x178c0bd81890985)))) (q (q (q (w 0x156430982e50c06 0x14f405585570952 0x5ee37186b30aea 0xe741da83b70fce) (w 0x2774091831509aa 0x13c43d187df083a 0x1a6441f85ed0152 0x1a8c2f58229003e)) (q (w 0x85c298853f0a9e 0x171c16444c38d92 0x22943ed80a10fce 0x1a6436480a909e2) (w 0xffc29f85310a9e 0x13562e385cc8143 0x1f7c1ce83b702f5 0x7c41f82170f46))) (q (q (w 0x86c21a812882f7 0x10bc4c78097091e 0x1294254875705c2 0x1d4125868d0aea) (w 0x1fa401a8555038a 0x149c1ab85bb0d1e 0x5ec1b1863d069a 0x13543f386c30596)) (q (w 0x27742618123062a 0x5b400f80a1083a 0x17b42f5883f0452 0x1a8c34c86970c22) (w 0x1b24298854f0152 0x22942a687df042e 0x90c27883ff0a7e 0x7c1d48240803f))))) (q (q (q (q (w 0x18fc31e8122803f 0x144c0db40358b8e 0x28638b8658812f 0x4a61c683070e41) (w 0x5b61d2865b0191 0x1a620bdc0bf0c41 0x26820dbc54f06ea 0x184445682390a3e)) (q (w 0x252210dc6a30d2e 0xfb42cf4241912a 0x121c0d942e18ace 0x269a0d9c605049a) (w 0xa4218ac2cf086e 0x152410d42918a72 0x58c2ff421b8316 0x1a5c10d88ad050a))) (q (q (w 0x9ec082811a82c7 0x47c46841058362 0x624069823c823f 0x85c08f823c84f7) (w 0xe4c1838746823f 0x18ac3ec430787c6 0xe361c488a486eb 0x1f9221bc2430f15)) (q (w 0x93c3f24487918e 0x19dc33c80968987 0x14c3e244d58c62 0x1b4c010803689cb) (w 0x24a201bc217061a 0x1f8a26ac18b09aa 0x11c4230839b097e 0x1b8a25fc7570a9a)))) (q (q (q (w 0x121c05480bb0d7e 0x98c4f082aa89cf 0x25343ed87270736 0x1f740c287230bea) (w 0x153439689290472 0xe6e29f87570a62 0x11dc2a782410fb5 0x260c13188f7089e)) (q (w 0x1c8c26c83f1129a 0xa6c2dc872d019e 0x90629f85310546 0xec0b183eb06e9) (w 0x127404a816f0002 0x1f7c13186c90452 0x85c1cd85b90f46 0x17ac0c58611047e))) (q (q (w 0x11842a786a30bda 0x9043ee85310a7e 0x92c3ab84870486 0x13941e4403b827e) (w 0x50c4a686cb03e2 0x153c35185ed0076 0x14fc12087dd08c2 0x92c3ab84870a62)) (q (w 0x1f1201dc13f0486 0x204ac487071a 0x1b24114849d02de 0x20a1c2170a62) (w 0xf2436584ab00a2 0x1cac0f882110fce 0x1f6c0a18263055a 0x8fc13d8037019a)))))) (q (q (q (q (q (w 0x17ac33588ad1252 0x1a6434b86110bda 0x62c230854f0d46 0x14c42dc87a30fbe) (w 0x12940e74051842e 0x20fc11485730e4e 0x98c35186990bd6 0x23dc1de89828287)) (q (w 0x50c2a7844f0d36 0xab43f385530ace 0x1c8c26c82b70b42 0x16e439680510fba) (w 0x1463ab82170a62 0xccc22680910f89 0x129421285070826 0x2bc00c81770042))) (q (q (w 0x1f6c393830d0d2a 0x6140c384d90d8a 0x8ec11c87dd019a 0x19ac322892904f6) (w 0x1a6435086110bd6 0xa6425f854f0d46 0x1d5c0288285053e 0x90c29882170496)) (q (w 0x1c042dc87a30fbe 0x254243853f0076 0x1aaa00cc7e30f16 0xd5407440218cba) (w 0x16ec207403b86ae 0x11e401940519042 0x234a048c5310a5a 0xdc4129409586a6)))) (q (q (q (w 0x153401f876508f2 0xbfc129847c807f 0xfc47c804503ae 0x27ca01fc3530a9a) (w 0xec1b140458b6e 0xfc4f58756815f 0xfc16c8758807f 0x3a6138826c807f)) (q (w 0x12e201fc03f0441 0x14941bc84090c3a 0x58e01687948287 0xe64688039109d) (w 0xfa0bbc5c713bd 0xf6c39041cf8496 0x160c2b1803483af 0xed44e381570b8e))) (q (q (w 0x1a740598078806b 0x1c4091803b03fe 0x10440bd80b10696 0x9d413f86810592) (w 0x5ac0ab83b5006a 0xd62e38177138e 0x1e2a038c4bd0245 0xd43cc4079806a)) (q (w 0x160a0ffc27702ef 0x8862b084eb036a 0x20ec42b81e111a1 0xd2a0f0c28d0a8a) (w 0x15d2120c2f105d6 0x11b4113424b8a2e 0x9d601a837484db 0x240203ec13d00f9))))) (q (q (q (q (w 0x1bcc39b40418082 0xa664c889a084ff 0xa7e06e80e30f75 0x9da151c9b50b4d) (w 0xe243e842ad87fe 0x17a408f810c856f 0x13e447d85fe823f 0x5b2164c4cb08ba)) (q (w 0xc94042416d879a 0x6bc10381ab0126 0x1a9a042c05702a6 0x15fa0d5c02d01ba) (w 0x92c08941af91e6 0x81e29a88a1107e 0x141a125c95b0fd5 0x20ec08f42d9896a))) (q (q (w 0x101a08fc61f0c4e 0xaa43fb42eb85ae 0x1fb41c487ca8553 0xd744b8885285e3) (w 0x10841f985d70e5e 0xefc1d7800e85ff 0x21c414787f8864b 0x11dc47b872e8667)) (q (w 0x266435743558506 0x13441a983758e7e 0x1cc439182e106aa 0x18221aac4d90b72) (w 0xe361f985770a46 0x1f6401683870fe9 0x1cba1aac7c706aa 0x23a1cdc3f507de)))) (q (q (q (w 0x2032047c4a90746 0x1f1a1dec45b08de 0xd4c517839f049a 0xfb41f98122849b) (w 0xfc6167821a8793 0x111c33684fd0231 0x9fc2e78157123a 0x59415f80eb0d5a)) (q (w 0x9fa0b2c2b902ce 0xae40b2816788ee 0x173c3a2416581d6 0xae435683b301d6) (w 0x5960b28977059a 0x93c13fc6470f75 0x11361c48692884b 0x1a4c13f88b90571))) (q (q (w 0x1094349416582ca 0x9fe3318665006a 0x26a15cc3e30ded 0xfd4073409b8b66) (w 0x4a6190812881cf 0x263a190c3e50735 0x14fc427439b8a8a 0x86629a8218884b)) (q (w 0x8fa193c2e7064d 0xb4092423f8a7e 0x7b62a081ec824b 0x6e2252c56109c5) (w 0x14fc01c41b982d6 0x125624a84a08073 0x63a001c0030109 0x1524320408589a6)))))))) (q (q (q (q (q (q (q (w 0x83629c820c831f 0x5c203ac53900e9 0x18ec27b4171899e 0x12f629b856a8943) (w 0x1122134c53904d1 0x115c00d44498076 0x1560a480548037 0x56a14bc539052d)) (q (w 0x20c000415b82e6 0x89e20582268003 0xfa205c489007d 0x83c01f4205840a) (w 0x1216242803e841f 0xfa23dc47b007d 0x7f401f447f88fe 0x6560ca803e83fb))) (q (q (w 0xfa0bec17d007d 0x6740cd403f82fe 0x60e0ce818282ff 0x84a0c0c19d0301) (w 0x674247419b833a 0x1660ce80588427 0x199a0cec19d04a5 0xe7c06582b903ea)) (q (w 0xaf415d827f06fa 0xbe437e836b05d2 0x113c15d83890d26 0x62c24187bb0cae) (w 0x3ac24284770d22 0x94e0b2844a83eb 0x10b421881d30301 0x59415f82530303)))) (q (q (q (w 0x73c33141d383ea 0x54409844c83eb 0x153c34c826d04de 0x7d413f852d02ca) (w 0x59c0c040158a7e 0x3ac00a864d03a6 0x1a3c0fa82bf02ca 0x1dec0fa862f0cae)) (q (w 0x3ae0f3817e802b 0x1ab417482ef0891 0x560b280150486 0x5600a87290f75) (w 0x6a40d281bf03b5 0x46625a811882cb 0x59e016824f0f21 0x5fe10281fd0375))) (q (q (w 0x520dfc3e103ad 0x26009800f0012 0x582007c7530391 0xd34166868d083a) (w 0xd8c30b83110056 0x4e13182670236 0xe1c37f8199001d 0x99c1528600801f)) (q (w 0x3340dc8301002e 0x20fc21288d10072 0x71426786110bd6 0xf1c1eb86a30d32) (w 0x14c42b8854f0d6e 0x1f343cf84f10a72 0x19543e582170aaa 0x27c00a41c5851e))))) (q (q (q (q (w 0xfe417d87f10502 0x8d431683d1107e 0x11140c282d311a2 0x133427984471206) (w 0x13c40b584c9099e 0x1f542aa87cd0f3e 0x74e20c844f051e 0x3340c982670a09)) (q (w 0x1094468803903b2 0x1aec30885eb107e 0x10640e9892d0d82 0x113c498855f08ca) (w 0xa3c32a87cb038a 0x14e42c48531042e 0x15543e6879f09e2 0x15c20c9c7c50faa))) (q (q (w 0x1fdc147842511c6 0x48c1d4802e838b 0x48a0e9c3530802 0x541ed80b3142a) (w 0x71447c81d30372 0xe2427883530e7e 0x11bc2a786a30c22 0x14e4298800f0326)) (q (w 0x75e253822683a7 0x1b9a0ecc28f0ca9 0xf5c180826f11a6 0x109401c8571019a) (w 0x201c3f68217051e 0x20c1c4855503b2 0x20fc35185eb0c22 0x14c4237854f0d32)))) (q (q (q (w 0xdfa01cc3530a72 0x32c1e385190b2e 0xa3c21282970b26 0x215c45686a30c22) (w 0x14e4298854f0d2e 0xe440781db8996 0x3c0e9819308de 0x204c1db80128073)) (q (w 0x9bc371821709ce 0x22944738291003e 0x17ac41f88570f16 0x76435186990d2e) (w 0x1f9c3ec85550a9e 0xe2423780390fbe 0x3c29c85310326 0x1f6401a80c48073))) (q (q (w 0xe400787c50c56 0x3160628788801f 0x64e14780cb0849 0x26641b1835d141a) (w 0x1fb4351873f0c22 0x14c41a981db0a9e 0x1f1c23783710a72 0x3c01c80c506e2)) (q (w 0xd8c059801483a7 0x28340ecc1a1005e 0x1cfc30884250196 0x76c2a787cb0d46) (w 0x13c429c8531051e 0x12b40ec41db86a6 0x3fc2af873f0832 0xd4c3c481db089e)))))) (q (q (q (q (q (w 0xe427881d30712 0x73c3c6400f801e 0x37c06d80148073 0x19c4308823e81b7) (w 0x37e3f6858b0316 0x11ac0eb8699124d 0x1ae035810481ff 0x13c42d287190f19)) (q (w 0xe410d854e820b 0x14ec22f8105050a 0x137c50c82cf0fda 0xd4c3e383f3106e) (w 0x1f6422a87f70a5a 0x41404e872e820b 0x2ec1a98a150176 0xd4c50a41058fb2))) (q (q (w 0x74e2f987d90176 0x76650c80d906c5 0x32c493818b031d 0x1cbc41b8a0d059e) (w 0xd4c3f683770a76 0x63e3e3846f0fb2 0x63a0edc53f01fd 0x1fcc0e9803903b2)) (q (w 0x115405d87f7020a 0xe62f987d906a6 0x41601682b10aa1 0xe40c7c3c30fe9) (w 0x8f41b789a08073 0x62c2a3883b115a 0xf04163836883a7 0xd740bd85aa83cf)))) (q (q (q (w 0x1cc411784a505fe 0x6020fac78d06a6 0x22b44c389a10826 0x1afc2d5861f141a) (w 0x1fdc4be80a9017e 0x1f641a9837703ea 0x1b941e187f504ee 0x118c12584350072)) (q (w 0x26640fa897c83fb 0x240406580e301be 0x1fd40fe82cf05be 0x9dc3ec837706a6) (w 0x37e21a80390786 0x175c434827106b9 0x98c13787f70f1a 0x175c0f741f586a6))) (q (q (w 0xb2c2d5842083df 0x1c943f588f112fa 0xd543f981ef0fee 0x266437281f50f1a) (w 0x1fb40f7c3530e7e 0x9dc3ec81f501be 0x37e01c86e50786 0x85c4a481d30c3d)) (q (w 0x1f1a0e9c457082a 0x107415a40df81be 0x14c40db41fd8a9a 0x261c1b0839d036f) (w 0x2a405f85ab141a 0x7f43f5837712fa 0x37c22787ed0a76 0xe437281f506a6))))) (q (q (q (q (w 0xe601c81ef0fee 0x286439f835d13a9 0x20cc10941ef86a6 0x10844c382b483eb) (w 0xd741b0802f0b56 0xd4c01c81ef03ea 0xe6314854d01be 0x63a06fc35301d1)) (q (w 0x90c3c640398072 0x1d2c4d040398072 0x187c2f588ad0d6a 0x147c4b585a681d3) (w 0x22b42ff89a10992 0x63e0c585491076 0xe63c68039039d 0x11ec20c803f11b5))) (q (q (w 0x2f605e8590807f 0xf1c19085710e05 0x1fe4007870283df 0x93c3fa82430072) (w 0xaa4372400f8f1a 0xd8405480bb077e 0xfd41908987142a 0x93c3fa824307de)) (q (w 0x3a0fac78d06a6 0xdd43f641018202 0x22b41be82cf08a2 0x1fe429c82ab0d2e) (w 0xfbc07083530072 0x4040fa87eb07ea 0x1fcc3e3846f001e 0x3e3c6824f0fea)))) (q (q (q (w 0xc4080c1930e05 0x70a0c9c2d3141a 0x90c01c87f90a72 0x93c3fa81cf08ea) (w 0x1fe20e1c7c70f1a 0x1fd412180390326 0x1f20c9c78d049e 0x3cc381805907ea)) (q (w 0xa14199828f0b56 0x1fb42c589290596 0xd9439782c10326 0x1fe42da8407142a) (w 0xd4c00782430072 0x18443c681cf1332 0x70c34c866b0d46 0x4bc03e805883fb))) (q (q (w 0x32c0798703040b 0x8f41428333051e 0x7bc3f6818b1252 0x1fe429c82e70326) (w 0xd4c12182170072 0x1fd40e784751332 0x18443e3878d049e 0x7f43fb81c30d46)) (q (w 0x1c0c0fa837e8327 0x8f414787eb0196 0xb740c589290382 0x14e429887ef0fda) (w 0x90c10b80390ff2 0x93c3fa81cf08ea 0x1a8c30887c70f1a 0x64c0e18697115a))))))) (q (q (q (q (q (q (w 0x107c00e80888327 0x17f42f78317063a 0xc340ba8165044e 0x6b42ef849704da) (w 0x7d44d681150fd6 0x3cc1bd804b078e 0x714381887101c2 0x1fdc2558193086a)) (q (w 0x20fc42b839b03fa 0x17b42f585f10cd6 0x1a8c34c86970c22 0x26640e784750386) (w 0xe43fc85390fde 0x90c10b800f09e2 0x93c3fa87c706a6 0x14c0fd401d8f1a))) (q (q (w 0x3ec0f181a5038e 0x62c0ba801b048a 0xdfc195812c8113 0x2243f581f502cb) (w 0xe6c49482850512 0x14c401c87f90fde 0x38c121800f09e2 0x7439f87ed08be)) (q (w 0x93c3fa87c706a6 0x23243c688710e06 0x1fe429c8531039e 0x1fb422f82430072) (w 0x1f1c1a9801d0e7e 0x3e3c6824f0fea 0x106c1fd832d137d 0x24a2044c4b10402)))) (q (q (q (w 0x3c14781cf1192 0x7439f87ed08be 0x14e429887c706a6 0x1fd412180390ff2) (w 0x24a2007c78d049e 0x3c314401d8532 0x3e3c6824f0fea 0x122a0c9c3531381)) (q (w 0x10601683530082 0x116c42084cb087d 0xe03280028387 0x12a410c867f05c9) (w 0xc7c13e406580fe 0x69402681fa838b 0x1a5405582a511aa 0xc340d1826b04ca))) (q (q (w 0xb142f6894902ea 0x702026c2170bd6 0x7063518697115a 0x71e26f84590a11) (w 0x65623f819509b9 0x6841f6807110a5 0xc6a038c22f094a 0x22b435186110316)) (q (w 0xeac00441ef8d2e 0xf843e141f58772 0x128c0f4808083f7 0xcc437882d505f2) (w 0x141a040c3e105a6 0x66e11181cb0336 0xa3c10d831503dd 0xe620e5c6a30c22))))) (q (q (q (q (w 0x7920f4c3e30b82 0x73626c897b039a 0x1614250829b0005 0xc1c0dc81230696) (w 0xf8c0b584230726 0x169419481e88007 0x5ae1f183531416 0x48e05385850245)) (q (w 0xc1c21183770011 0x12bc36c800883cb 0x12ec28341ef82ae 0x25c428341fd8682) (w 0x270c10483b30682 0xf8c29285690012 0x15ec067887f014e 0xa3c494420989b2))) (q (q (w 0x20b440787110427 0x89e25780088433 0x103419e83a90011 0x8d60ab808b095e) (w 0x4d4125c9110011 0x89a0a3c1470c2a 0x22113c9111196 0x462129c13507d2)) (q (w 0xf9c0f7411982fa 0x22644da837883df 0x99e2d185a50a4a 0x22135c4b70011) (w 0x3400a426d8776 0x22003c011000e 0x7342bb800d8682 0x16dc1f189e70a46)))) (q (q (q (w 0xe3400440118af6 0x23dc26c85b905c2 0x83c2dc84d908fe 0x83e13a878a839b) (w 0xdfc29282cf031d 0x63e3d680cb06f6 0xa034c14900d1 0xa411940038b76)) (q (w 0x14ec0db40298186 0x85c0d186948187 0x14c42a786a30bd6 0x127444641498a7e) (w 0x62c066800102e6 0x17ac2f689290f5a 0x184410b853f04f6 0x17d402480ea8003))) (q (q (w 0x3ae10b84aa8093 0x1142d185670011 0x1e3a022c3e30b6e 0xeb413641738486) (w 0x282c51782a2836f 0x98c0cf426d86a6 0xd84054830f0a22 0x10920cfc3bf142a)) (q (w 0x9de0658275850a 0x67c1e4837b04da 0xdea0cfc56106a6 0x99e1a9826704ee) (w 0x4dc13bc3af0011 0xb7213ec8631066 0x5a2023c32b008e 0xca429583810146)))))) (q (q (q (q (q (w 0x252c45f89a3052a 0xd4c2b0822f0b5e 0x3143cb40a3800e 0x28640d0802e818b) (w 0x3120b4c3530372 0xe243c4422f839e 0x99a140c03904ff 0x14c42a786a30c22)) (q (w 0xa0411785b90a7e 0x6144c284468503 0x32c11d823f050a 0x85c29f835306f6) (w 0x14fc2a786a30c22 0x8bc23f84d90a62 0x1fec0c2c2470502 0x5f41af842e8503))) (q (q (w 0x1ba42278453096a 0x6141408007045e 0x8bc0e6827e82fb 0xa720bec03902fa) (w 0x71424281dd039e 0x167c2b4817f038e 0x5ac26f8303024e 0x148413e835303d2)) (q (w 0x1c2db82271416 0x1c23f8010824f 0x46117817d024e 0x17ac308819f0f35) (w 0x14c4498854f0d46 0x203a093c0110a7e 0x32c09380a30f5a 0x153c351861106f6)))) (q (q (q (w 0x4429f85311262 0xd4c5178a0b05ba 0x15342ea82668147 0x24c42a786a30c22) (w 0x15b4008853f0a62 0x52c2c041278146 0xc244be89b70056 0x215413685a50ad2)) (q (w 0xdec06e8015017e 0x28bc16e832906ee 0x49c13a8a0b06a6 0x1a8c308837b0196) (w 0x14c41a989310a9e 0x28c2b680110a7e 0xadc07f871a8147 0x16440b486730a7e))) (q (q (w 0x28c00881b9017e 0x1fcc0ed87f6824f 0x2fc2c881270fd6 0x28c00881690372) (w 0x184413a80ce8147 0x70435187cb0f12 0x164436f87c90a9e 0x32c06e8015017e)) (q (w 0x1f3429f837b145e 0x4429883530712 0x9fa051c0390146 0x28e05181278486) (w 0xe20b4c2430f11 0x11406240a38146 0x17041ad80150802 0x11614280a306a6))))) (q (q (q (q (w 0x16ec0b582090005 0x18442128285008a 0x32c29f854f0d46 0x4423a80a30a42) (w 0x140406240458a62 0xd6c00a80bd056a 0x2447c87350a9a 0xd8c00883a9142a)) (q (w 0x28c50585c1016e 0x90c022800706a6 0x33c3e84045808a 0x3fc3e582850f12) (w 0x1484065818f084a 0x1f241ff824d0faa 0x153c35186110d2e 0x5405f85910dbe))) (q (q (w 0x14fc1a985c106b6 0x440518091008a 0x460228169000e 0x1a2022c071035d) (w 0x16bc02240698176 0xd4c2b08863077e 0x2fc00a4045800e 0x28e4c3896e8123)) (q (w 0x441f183890071 0xd4c05a8a14816f 0x98c4c48802819f 0x2ec03480a306d2) (w 0x2ec50a40698012 0x1f2c1d280c28147 0x2fc00a873f0dc2 0x2dc1a980a90166)))) (q (q (q (w 0x5ae50a80088187 0x73c0bec0b70f11 0x30e0618a1482ff 0x61644f83270dbd) (w 0x5f402280b70fa9 0x441f983ed0012 0x1b8413780c2808b 0xfb400483530146)) (q (w 0x11405b801107e6 0x11c40c287d0808b 0xfcc1f68009008a 0x33c0bf80b70022) (w 0x441f983ed0012 0x4600883e30072 0xe6027818d0349 0x11626781f30855))) (q (q (w 0x1c09b88630215 0x2de1de87d2809f 0xd4c059873f0029 0x2e41f6826a8187) (w 0x33e003883310c2 0xf2411084c10449 0x218405c87fd0b52 0x2e60678007005a)) (q (w 0x33e1a9894f0dd5 0xc9c3904137873a 0xfd4495417d8506 0x20040be882282ff) (w 0x7aa0c2c46d08e6 0x274c44b82c10152 0x320c6c41508ae 0x1724482818f82c6))))))))) (q (q (q (q (q (q (q (q (w 0x50c092419f8462 0x26c1f1840908b2 0xd0c00441258b66 0xb40924143867e) (w 0x88c10181fc824b 0x6d40cd85650376 0x12dc1a083df10ba 0x2e401682310012)) (q (w 0x66e003856f0b7e 0x49420488ff031d 0x552092c5b307c6 0x27b42b789d3130e) (w 0x7ec00441558b7e 0x63e2e1825704b6 0x14dc07d88a90035 0x132c14284d481f7))) (q (q (w 0xf6c1f08250834b 0x9bc3928800836b 0x6d40f6878e8383 0x4943ce8043078e) (w 0x71e003802d0f22 0x11a0e6c1cf0f31 0x5fc072882b034a 0x203449e813f01ce)) (q (w 0x2de1638823016e 0x1c20d2c3cd1089 0x1c3c0d2882b10de 0x85c1c88801016e) (w 0x30c1608015101a 0xbc1b080a90166 0x1e641ce835306c6 0x73400388231052)))) (q (q (q (w 0xa7c50640b78fea 0xbc1b0898703b7 0xe744dd85250ac6 0x115c0f541dd85ae) (w 0x30c160880d082a 0xd8c01783610152 0x774400839d06a6 0x1e6441480b7039e)) (q (w 0x2dc1d280ce816f 0x17fa05bc39d0fea 0xa242b9882302e2 0xdfc49485cf059e) (w 0x20ec45686b5081a 0x200430f85eb036a 0x118c2aa801b0226 0xa7c0f2880d1056))) (q (q (w 0xe7405480bf0186 0x73429a81570106 0x20a43e983a104de 0x2de05b879906e2) (w 0xd8a067c5cf044d 0x4dc1ce8353016e 0x1e5a09bc86d016f 0x261c37c82eb034a)) (q (w 0x28340c6878f02fe 0x2cc00a879d01c6 0x274c44b802f0172 0xe943cd83530086) (w 0x1e340b3839d0db6 0x1c09b80b7049e 0x2e607d878e8087 0x10e1ce82af0085))))) (q (q (q (q (w 0xc6209bc39d038d 0xe743cb813702aa 0x6a09bc86d049e 0x1e3c18c853711d2) (w 0x59c09b860f0336 0x93c1ce81250f3a 0x23bc023413790da 0xa3c37c83e505f2)) (q (w 0x117426584d5050a 0x4dc453819f0f2e 0xffc092879d10da 0xb412781670086) (w 0x13a021c39d016e 0x18ea023c83312ca 0x1c0dd404f800e 0x4960038292816f))) (q (q (w 0x1c8a09bc0070dd1 0x1c2484155800e 0x19e003806682e3 0x80204fc007013d) (w 0x1c0ea417f800e 0x1560038054831b 0x4e2038c00700e1 0x1c0444139800e)) (q (w 0x62c306842a800f 0x922044c4730996 0xd4c50688750342 0x520cfc0e10337) (w 0xfec0bd81bb813e 0x267c506837b0342 0x30420141c786a6 0x69440681c70262)))) (q (q (q (w 0x67c38783cd051e 0x16243e983390086 0x30a060c8230fea 0x684017c6af005e) (w 0x3841a98a0d10ea 0x7cc2f58974833f 0x9140f180390cf6 0x14dc239801b082e)) (q (w 0x252201cc21702ea 0x17ac0d1830d11da 0x100c423866101a6 0x1c3c09883cd051e) (w 0x151401c880d033e 0x1ee440b8043042e 0x208c3e984730672 0x1fd4060880102ea))) (q (q (w 0xe6c32780448073 0x6bc13881a0808b 0x21bc2b0835300e2 0x15b442f80391056) (w 0xa7a01cc7990dd6 0xd4c0c9837709c2 0xa7c06184fe80e3 0x30e054897c8183)) (q (w 0x9bc07088750226 0x1bac06486b50bd6 0x34e1a987f51052 0x1c3a0b6c13102d9) (w 0xce4414816d01a6 0x34e37587f50fa6 0x28bc05483c70041 0x10c1bb807112fa)))))) (q (q (q (q (q (w 0x4c41a9882904de 0x1bac3fa88550e1e 0x1c605f85908043 0x7041a980210182) (w 0x1fd441483390dd6 0x217c069882b0fa6 0x100a010c8230072 0xfdc17c40398142)) (q (w 0xa3c354870f115a 0x132c2aa84d50aea 0x10c40681e51056 0x11cc1b888290a6a) (w 0x6fc0dc40a18fa6 0x44c054807113ba 0x200435a85eb04de 0x20ac2aa87250aea))) (q (q (w 0x9bc42f80a10006 0x1e641b888290a6a 0x1bac01088230086 0xd8416388008007) (w 0x2512010c3bf01f6 0x141a050c35301c2 0x2134475837f0252 0x12c40c6829f038a)) (q (w 0x2004003807102fe 0x1c3c14789291356 0x217c01087210142 0xc37582d705d6) (w 0xd4c2c4880d0f32 0x3941e289bc8043 0x1c450a836301e6 0x6c08988010152)))) (q (q (q (w 0x1c3c070813f10be 0x1aa42f58857107a 0x14d413780c90d6a 0x1bac1a980211052) (w 0x6e40687f50f32 0x25f4054811f0225 0xd4c40685490086 0x11c414826f06ee)) (q (w 0x215438781310006 0x7340c586eb0fea 0x6e00d882b101a 0x861a98965005d) (w 0x18b445081090da9 0x4c414781210476 0x23c41e3870f0582 0x63450580310196))) (q (q (w 0x151401082d3141a 0x1cfc41581851002 0xd4c023840702fa 0x85c3e980030dd6) (w 0x6ea010c00305ae 0xd4c39f817d00e2 0x17c02e82a4805f 0x3c4189890a808f)) (q (w 0x54c1a280930a0e 0x14c02388de80bb 0x11c02e86ce808f 0x43402d80f501ee) (w 0x17643dc8817021e 0x252431385e90c4a 0x110441585b904de 0x30c098821702ea))))) (q (q (q (q (w 0x2864170870f0012 0x16e426c815510aa 0x20040ba84411056 0x1bac0218353005e) (w 0x20a410b87f50006 0x1f4c00d885f0042 0x33a00dc7f50f32 0x1e6400d802182ae)) (q (w 0x136c04040038006 0x14c0fc80888037 0x11e22a8002805f 0x17f44c981330071) (w 0x23c0c881ad0c32 0x11c41485350aaa 0x1354022802f0512 0x1ee4021811d042e))) (q (q (w 0x116c0018107102e 0x132c3fa87d30672 0x217c40688231056 0xe40d2870e8073) (w 0x208c3fa880d10be 0x164440040399056 0x20a41798255053e 0x20344e780bb06a6)) (q (w 0x1e6442f80030296 0x1f201cc0391046 0x16419584b900ce 0x250c097803101ce) (w 0x3cc1d883c10e42 0x235c38780e1055e 0x115405d83531052 0x85c406818b0296)))) (q (q (q (w 0xc642f87990006 0x37414f806b026d 0xd4c05182f30216 0x20ac09c814b0176) (w 0xe400187990062 0xc600180950fea 0x3841578a0d01b1 0x764415403986a6)) (q (w 0x2745068720808b 0x200411d81e70196 0xf3436088590c22 0xd4c2a2883d051e) (w 0xe4414870f008a 0x85c22a80bb06a6 0x1fd401880030086 0x28344ac40399046))) (q (q (w 0xc43a8353055e 0xb84390404581c2 0x13642dc8a190146 0x32c303405b86a6) (w 0x151436086110476 0x85c415883d051e 0x20a405d835300b6 0xc40018799008e)) (q (w 0x11438780390fea 0xc404a80028063 0xc62d480de8007 0xf840da83b30011) (w 0x11643680028073 0x104480832b0615 0x1c5c341842b03e2 0x4f40b283c707ea))))))) (q (q (q (q (q (q (w 0x1be414286c701c2 0x19a40d284d5005e 0x93c01687910996 0x44a017c24f0f3a) (w 0xbc3c6404181d2 0x5040b2402f849e 0xa3c37c80e107ca 0x132c3c884d5050a)) (q (w 0x1e74127802d0f22 0x1140168669049e 0xc022802f0006 0x11e1278796805f) (w 0x412017c003005e 0xb41bb85a90062 0x2ec47480408063 0x240450a82cf0152))) (q (q (w 0x5420d80e30792 0x14d4127835300e2 0xc43cd82550f1e 0xb43c886690356) (w 0x10c0178047049e 0x93c3c480450006 0xb0c0bc402f8006 0x20cc43180088063)) (q (w 0xc601887c08083 0x2e2022ca0d0d5d 0x16f436683250906 0x8aa02dc02d0f22) (w 0x1e6c29a88e901d2 0xb43c8821700b6 0xb3c50a80a90176 0x24040c98a0d1336)))) (q (q (q (w 0x21b423183531092 0x93c01687910f12 0xdc3c7405b81c2 0x19ac2ec86790906) (w 0x18b431886cd1142 0xa3c46b82390f36 0x1e442a082170316 0x21b402d86f9005a)) (q (w 0x11201bc24f0f3a 0x172411380ed01de 0x1161a981630c1e 0xdc02dc24f0f1a) (w 0xb0416784b2806f 0x2ec08b88f1106e 0x1e3c016879106a6 0xc4114405d849e))) (q (q (w 0x1744be88e90152 0x14dc0ba8415042e 0x1e243c8878f0f36 0xd4c0168377049e) (w 0x16c4020844f0816 0xb401b83770416 0xc017805b07fe 0xcbc10e40038086)) (q (w 0xc615687e4805f 0x4944b040378006 0x56a020c14502e2 0x7e40d481a7030e) (w 0x242021c47300a6 0x15c48f405b8166 0x1ec07e80b680af 0x1f4096812b0e42))))) (q (q (q (q (w 0x18f44d9405d827a 0x208202fc1350822 0x19e2068411060a 0x902035c473127d) (w 0x261c40a838300ee 0x1de10e82c700be 0x184c30b83d30229 0xd34507815d02c2)) (q (w 0xe84035807706c2 0x15cc47385750952 0x22b442b81e10d6a 0x2c30f85eb043a) (w 0x1ee4054805b0226 0x14d40ab8217102e 0x166439d870f0aaa 0x1e84400826f020e))) (q (q (w 0x208c01a882910be 0x1fd400187e50fa6 0x94219407b806e 0x17402c812f004e) (w 0x1c82012c125098a 0x4ac1cb80a5040a 0x14081402781e6 0x103c0a1803d00b2)) (q (w 0x6c401382a1026a 0x55c0798035004a 0xda2002c9dd102a 0x14005821d00ee) (w 0x41c3d0880100f6 0x20a439d870f02ae 0x217c01b87f5006a 0xc3f288230b32)))) (q (q (q (w 0x3e402a806e800b 0xff41b1806d0236 0x2ec02f82a1054e 0x1bac0ab83b71026) (w 0x20a439d870f000a 0x166401b87f5006a 0x20ac0ce80030fca 0xd0c4eb400590be)) (q (w 0x29c091821d004b 0x1eb4021880d0d9e 0x189c41d85d90132 0xa14143861f0c4a) (w 0x166440b887d0226 0x14d42dd8823042e 0x1f9410a870f01aa 0xd4414826f0006))) (q (q (w 0xdc3fa885f033a 0xc8c421812e804f 0x19bc0288821043a 0x217c04380590802) (w 0xdc3fa85bb02ae 0x1694191821c807b 0x16ec0ab8747081e 0x961d9802480ab)) (q (w 0x9402883670285 0x15e0ab805706ae 0x17ec171836d00e5 0x18c431982c10c86) (w 0x210c42881bd06ca 0x1541918285009e 0x144345804f8696 0xf40ef880113ba)))))) (q (q (q (q (q (w 0x15c36781f90676 0x2a405680f30096 0x205c3dc826f004e 0x55c3e9882308e6) (w 0x35401a88290b76 0x217c0ce82150e1e 0x1f9401b87f5000a 0x19c40940278006)) (q (w 0x9c01ec6eb076e 0x217c0ce81570b76 0x1601b87f5000a 0x233408980ab01ad) (w 0x1ad435486110bd6 0x20040bd839d0aea 0x205c3dc826f0f42 0x14d442f80030fca))) (q (q (w 0x124a00bc0170aaa 0xedc40982f50056 0x2fc40a80170dd6 0xd441481570802) (w 0x1c3c40480370fea 0xc2cc87e50e76 0xdc3fa80351052 0x208401286ce802f)) (q (w 0x176404c80550086 0x189c14282871076 0x44c43e861f0c4a 0x217c00187e5102e) (w 0x20a41378535042e 0x9e01b87f5006a 0x27740288821009d 0x7e419d81df1002)))) (q (q (q (w 0x205c3dc86cf00a6 0x217c23980030fca 0x20a413785bb02ae 0x9c05680a9006a) (w 0xdc3fa82150e1e 0x50a013c7d31046 0x9402888210852 0x9c01e402582ae)) (q (w 0x1fd42dd8157004a 0x208c00b882b006e 0x217c0ce80050196 0xb640178022800b) (w 0x1324108834702b2 0x1cc2cd88010d9e 0x17ec360894901d6 0x18cc30880ad1142))) (q (q (w 0xa3c428887d0c5a 0xf1c40a870f01aa 0x8d429a855504de 0xd42e780631052) (w 0x1f9440b87b902ae 0xdc3fa885f0006 0x166442f819d0dd6 0x236405740178006)) (q (w 0x2ec0ce85cf00c6 0x217c00b814d076e 0x5e00280370fea 0x55c03188210469) (w 0xdc3fa87990b6e 0x1600280171056 0x8b200bc1771051 0x121a011c22911da))))) (q (q (q (q (w 0x9600280030afa 0x93c3c94027801e 0x17fc286815e8057 0x3440ad836f0046) (w 0xa34144823d011a 0x1c5c2c782790c3e 0x117426582170316 0xbe127878e8047)) (q (w 0x1a2c4d280230f2d 0x103420883c70162 0x217c12780ef00b6 0x231c2a383b50872) (w 0xffc001831910ce 0x1401581670106 0xde12780048047 0x10f42b983d300fd))) (q (q (w 0x215c35a84f90ab6 0x1cf4115861f0bd6 0x155426582170a6a 0x2b41448348807b) (w 0x70c39e867b0156 0x151c2aa806b007a 0x62c168826f0a6a 0x13244fd86f8807b)) (q (w 0x1eb42ff828501aa 0x151c41d88ad1252 0x3cc19f80588087 0x50445b800b10f2) (w 0xb2c42183648017 0x16cc45b800b0646 0xe74425400b87ce 0x146426485750b3e)))) (q (q (q (w 0x18c433c89a10bfe 0x2c37c80d50f5a 0x2a44ee800907ce 0x10c354861f0226) (w 0xf44d285b30136 0x20c42f8255005e 0x9bc29a85470056 0x1e24168802d0df6)) (q (w 0x140b38003090e 0x9c0118037004e 0x1b6a005c005008e 0x12005c00b006e) (w 0x2ec21c402390da 0x2c00280270632 0x1fc3418334806f 0x22b40fb828907b2))) (q (q (w 0xbf40e183cf07a6 0x132c164873d00d6 0xb440c585470aaa 0x10e12786f8807b) (w 0xdcc1e388a70819 0x19e42f289a10a3a 0x3543d686310c66 0x26942d984810086)) (q (w 0xedc1ff82d1007a 0x59c2a3802b0106 0x121c01686690886 0x1401b80030046) (w 0x12005c00b004e 0x22005c00b008e 0x12bc09a8253121a 0x22013c5c90282)))))))) (q (q (q (q (q (q (w 0xae43187510222 0x1724482863d0019 0x5342e4840d07ba 0x17240a684d7036e) (w 0x7417686b8801b 0x62c2a383d5051e 0x1e24168846301aa 0x59c24380270086)) (q (w 0x2c00289a5049e 0x8c0018025001e 0x74c4748318803b 0x21b412781670056) (w 0x3c006820b005e 0x7400184870afa 0x3a001c0050016 0xd43c940058712))) (q (q (w 0x1e43f3400b9036 0x16ec14d89fa801b 0x6600c87e8803b 0x8e41680110fcd) (w 0x1c4a012c5cf028d 0x1e2a013c7010022 0x1fe2015c79d0022 0xa017c7d90022)) (q (w 0xe240014037870e 0x10e1df8276807b 0x16dc16d8049014d 0x3600687d8808f) (w 0x3400880350ff1 0x443ed40358046 0x444134049900a 0x664006404b8fc6)))) (q (q (q (w 0xd601a802a809f 0x14637780110dc5 0x17fa029c3a30729 0x15638b87ad12f2) (w 0x15e001853104bd 0x1763e284690fb5 0xd8a02fc7bf0005 0x1cfc02d88f90b96)) (q (w 0x176001805d06a6 0x17423481cf0f1d 0x114c00188350006 0x73c3c5405d8006) (w 0x544ee819680cf 0xd4c05b873f00b6 0x654141803f0232 0xf6c01c406b8832))) (q (q (w 0x1ac01fc03f0372 0x176033805d001e 0x1ae40580210f21 0x17602e87ed0fba) (w 0x1b602e848d0005 0x17c036803f0f8d 0xc02e846f09e2 0x174278825c807f)) (q (w 0x109201fc03f0006 0x1be4147883111c6 0x215c1a980031102 0x17635186970c22) (w 0x14fc29881cf0a9e 0x1cd43cd405f8006 0x89c39f815700b6 0xaa036c7e106a6))))) (q (q (q (q (w 0x1b402f806f839e 0x1e5a036c03f0006 0x1ac033806d039e 0x1d32035c00f00ce) (w 0x13c43cd83530e7e 0x19c01f805f039e 0x73c3c8403f80d6 0xfe001806f007e)) (q (w 0x17e00180e10201 0x8d201fc03f001d 0x55c2e7806304a6 0x1ae01b878880cf) (w 0xa01fc1cf007e 0xe14001406d8c56 0x10d413f803e80df 0x1aa01fc1cf0006))) (q (q (w 0x1ae0e7878b039e 0xaa01bc0370fa9 0x1ce035800306d6 0x6ca03bc27f0005) (w 0x1743cd87350c16 0x1cc03b800f018a 0x443a085310a9e 0x176001803f00d6)) (q (w 0x17401f87fb0005 0x17600286fe807f 0x1bb201fc1cf007d 0x672035c6e506e2) (w 0x1ce001803f0a9a 0x127c2ae8265066d 0x9ec11d8149019a 0x1a640418217051e)))) (q (q (q (w 0x14e42a786a30c22 0x1de001803f0a62 0xc1a9899f113d 0x1c0a03dc0e3007e) (w 0xc01787ed0426 0x1dc373407d807e 0x12f4147870480ff 0x1a8c308803f1252)) (q (w 0x1a5c45686990cd6 0x1a8c30880548103 0x14c42a78697115a 0x1562658003007e) (w 0x20406580070325 0xc008803f0f5a 0x101c1b886a30c22 0x1fa003c0730b8a))) (q (q (w 0xacc0038707100e 0xc298854f06a6 0x153c35186110432 0xfc29880110a7e) (w 0xf9400240078006 0x203c494828502ca 0x184401f80030faa 0x1cc09f80e10d46)) (q (w 0xd8c30580408103 0x1062e2813f0006 0x2040208a0d0085 0x10603980e106a6) (w 0x1c00185310a9e 0x1a52003c0030a7e 0x9ec000828b02de 0x11540288041004e)))))) (q (w 0x207c40880231252 0x18441b58083000e 0x14fc2a786a30bd6 0xc01f85310022) (w 0x20f402e4007842e 0x153c34b885707fe 0x20c0030a62 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,71946919705895337673267071284368711711),(1,983093),(2,15033376841),(3,8892366589648121430069),(4,14631420108),(5,15100510315),(6,117656066457686),(7,1835104),(8,17114521721),(9,169909394450195031169730728657500720390949696107524479524557668396),(10,9798992004),(11,136354542354552),(12,117656200806486),(13,9445818460258180980943),(14,1148548761964257439),(15,4564072057493575405581422025056316),(16,132506252402881),(17,1134976383652405334),(18,1085491219684401311),(19,711638018477965342),(20,66497856856305024539598900),(21,105561572974678),(22,2040039),(23,1008875593884500054),(24,136353804124257),(25,16912449588),(26,567521730890563670),(27,138546787311669),(28,1031448024693031127),(29,14161658060),(30,6510157877),(31,434216),(32,47757255910787406214471733),(33,16980353230),(34,136905372737751),(35,77077913371533560996610089),(36,1026889992394014806),(37,1080933187922559062),(38,589389166474103329411211122815816859721757),(39,1139528361791397984),(40,702630819223224348),(41,123315045764145496264917058),(42,64984448808767925783420981),(43,940927525594490895379229745202),(44,648593671881523241),(45,1220742),(47,93700016129835724455018549),(48,139102583201864),(49,1085491219013312672),(50,28135300469020532069232304747031250388287192449030),(51,132506252222623),(52,4650048415077683212736633275812990131433283625),(53,7932969232193418952732),(54,14362091573),(55,6510272565),(56,15369691269),(57,1572917),(58,38388007003782237519675452),(59,4685950433460889051165),(60,139103322161238),(61,118206560542773),(62,93700237531300851826212917),(63,569499570864190330455588249631),(65,67),(66,4686022491058282995759),(69,1153045214564843713),(70,1396163716596441095),(74,15101255837),(75,13208422760010325221414),(78,14698127508),(79,1040457422702567571),(90,1220660),(94,125908510875700),(99,68916889231285581740482612),(107,309071608233921923618160084809281547011707353434308612),(109,10671546500),(117,1387177408263987241),(127,37783396506509884636176425),(145,77380661375804778315612350),(147,8120967220),(157,123705863938078),(164,2454434036764687140827306878279686),(167,1657456611449176161),(178,69521425950588288814538902),(180,589876),(181,119860861976724),(185,15301640244),(192,70126147164355527891656745),(193,1026915284114505769),(199,9335137992517187502295),(204,16979533911),(205,9335133491116113125526),(228,138546787590231),(229,7647018130938571267433146859462687),(231,1581096),(235,126035128889807458126962729),(237,9150553449942435790968),(243,125907839983764),(246,38388006967746293205286953),(247,9445881516150522372289),(250,139103322218702),(255,139104864895063),(259,15385530382123178360885),(262,38388007003782237519675484),(263,139102583201878),(268,767599600444676227323700617257),(269,13909313462567795408937),(271,123708816654469),(281,846774597487591476),(282,1153054010859307201),(283,170428463366166),(287,1396182408495415318),(289,1581108),(291,426024),(293,77380144799409572540940448),(300,15101288500),(301,1153060607929049303),(304,4464634542225271103526),(308,7646782895130054720405976321114141),(313,32038784983802034472189980),(317,11437512777946494132231),(319,12885893217),(321,1085494519158989007),(348,1148541615004549206),(376,126458870571110),(378,1153045214564720797),(379,7727890247903576009709022910128169),(380,123709488152735),(396,16913473660),(400,1004420928095117408),(423,69823878811472223750733972),(424,1144032512986611838),(428,11363865454477159342109),(440,139103322169537),(453,14020088509751603486811),(455,1139547610292166804),(461,1396185707030372393),(485,14093884496543895789647),(492,17614218290707897049534109230584676396),(504,13909741305084366012457),(508,4237311749177297981555786200275051154778791982),(510,68010194853064910488985750),(512,15101173893),(514,636369190387538527857906278550),(523,13208440776058035019817),(530,1396182409099517974),(531,14020097521898996146268),(539,14362001460),(540,1139547611030364308),(541,14430027923),(549,14430011444),(554,16980304029),(572,139103322169396),(574,14765711412),(579,14362280022),(586,33853944789819433645621292),(588,139102583783545),(589,1720444884563615838),(606,130879429445378483172057129),(609,117660697165910),(611,1794205),(627,11364158201647346663477),(631,123709756727446),(641,38387896287282400837746729),(696,4686036011203080994847),(716,16644751479),(741,123709890871368),(757,3547445),(771,76775054655263353682968724),(776,3547447),(778,9445746393866707402911),(781,1842030525603495980),(795,14020088513049668231213),(796,1711436585663029340),(798,1153045214430617760),(808,14094442945647475408958),(815,1134993976039800895),(821,3416421),(835,38388006967746293204910118),(836,3481969),(863,11363757365882515595284),(879,125352446599209),(921,106113677393948),(927,127008023134343),(937,4686036011201939808287),(980,1396185709312122911),(981,111225344864161882050388047),(982,11437512807084357656598),(1008,141303419248764),(1033,15101100189),(1048,1720444885033271327),(1054,1720444885033295903),(1055,3416445),(1060,14899929238),(1064,1396163717401845791),(1067,3383679),(1070,9335178533710866424028),(1078,2039848),(1080,106113677393950),(1082,120410952949910),(1083,1148541614803132575),(1091,2535603293493525574025291447631910),(1103,126451958226985),(1109,139646433435745),(1110,3383655),(1120,118207634505758),(1125,1153045214363574432),(1129,15101214877),(1134,1080950780511256639),(1143,8302025743298712887456),(1144,14430011540),(1148,1040455223410835663),(1156,1720444885033213983),(1171,13872514559911377379369),(1172,1396172513494868009),(1176,131949516365865),(1177,139647976980508),(1184,108203214755541699464314921),(1192,1657386792460812368),(1194,14020097521898996146236),(1199,1080989267780378729),(1212,118203875909655),(1219,125908712800453),(1236,2039860),(1253,12885893207),(1257,14765711556),(1262,125909182554260),(1268,1013431976714305617),(1282,10537312308),(1286,118211594543254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742596 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xdac020802100f9 0x153c351861100e6 0x1c00185310a7e 0x83417d84948043) (w 0xfd41f780530012 0xa1414481650c36 0x24a425e83cb04c2 0x19ac04185310316)) (q (w 0x1a5c42b88ad0d32 0xe6c2f5800301d6 0x15543518611007e 0xbc4039813f01c2) (w 0x832020c00307fe 0xbec1b08495073a 0xfbc19087eb130e 0xa240b283e507ea))) (q (q (w 0x14c449484bd050a 0x1a5c45686990cd6 0xe6c2f5800301d6 0x3843518611007e) (w 0x1041a98073027e 0x14c01287ec80a7 0x8427880730082 0x14c429f854f000e)) (q (w 0x9bc49940218006 0xfbc4c3805711e2 0xc008816507ea 0x1a6441f86a30bd6) (w 0x124012c073027e 0x12f401380cb050a 0x204400087ad1252 0x1c0758021103e)))) (q (q (q (w 0x1a8c2f5861106d6 0x1a5c45686990cd6 0x14c4008853f0a9e 0x1e10b8003007e) (w 0x1844494805511b9 0xfc298854f0d46 0x1fc38340218006 0x1f40a784550042)) (q (w 0x1cc1b5821906e2 0x1a7c34486a30c22 0x14c4008853f0a9e 0x1060038003007e) (w 0x241df82c713a5 0x20940b283f507de 0x12f402a82850ffe 0x19ac35186111252))) (q (q (w 0x153c34b88ad0d32 0x384001803f0a62 0x1202bc073027e 0x15c3e5880f06e2) (w 0xc29f80730082 0x131c0044041800e 0xfe41ce82fb11de 0x3341bf8065041a)) (q (w 0xf1c1eb83d10196 0x1ccc373842500fa 0xa3c41e883104f6 0x1c1c403880b00ee) (w 0x1cc1b580830042 0x1a5c42b8699107e 0x18441cd8007042e 0x14fc2a786a30bd6))))) (q (q (q (q (w 0x1554001803f0a62 0x15402940218082 0x14e00185310a9e 0x9bc37380950009) (w 0x1a640018353040e 0x155401080530f96 0x14c429f854f0082 0xe2401a40218006)) (q (w 0x17ac1b5800101d6 0xc00887d7103e 0x66c0114041807e 0x9c012800306d6) (w 0x32c14280490082 0x20443d68929097a 0xdac10b80070042 0x1a6433586a30c22))) (q (q (w 0x14fc2a78697115a 0xc01f85310022 0x1cfc02d8606800f 0x134368402186a6) (w 0x1c24388870508aa 0x109400a828f00e2 0x184404180cb01ba 0xfc298854f0d46)) (q (w 0x4401040238006 0x1b42010c0070006 0x1c1422a81750292 0x624038814f0e22) (w 0x8fc00a84f1051e 0x32c06e8023084a 0x1a8c30880830042 0x14fc2a7869f0d12)))) (q (q (q (w 0x1cfc001803f0a62 0x8e1ff800706a6 0x38443a8a0d02d5 0x1cfc02d8023004b) (w 0x44455800706a6 0xf437f40238006 0x1a5c42b88ab107a 0x4429f854f0046)) (q (w 0x16c01280030a62 0x8e00383530e7e 0x1dc02c806900d5 0x3cc388821f0766) (w 0x55c1b8800b0012 0x2834424802107b6 0x14c429f854f0d32 0xd4c39f805b007e))) (q (q (w 0x1cc0018035000e 0x197a005c02306d6 0x32c02f842506e2 0x1cc1b580350016) (w 0x14fc2a786a30c22 0x2e01180030a62 0x1c1403180ff0e19 0x1c0c27780390012)) (q (w 0x21241e3857110e2 0x14fc039803f141a 0x2c01183530006 0x232c2e7870c8043) (w 0x1004382800901fe 0x55c47c828f00e2 0x37402f8425002a 0x184403980210196)))))) (q (q (q (q (q (w 0x14c429f854f0d46 0xd4c39f8003007e 0x860058023000e 0x12403180ff104d) (w 0x212427780390012 0xc008836b007e 0xd4c47c807302ae 0x232c2e7804a804f)) (q (w 0x1004024800901fe 0x23e4013835100e2 0x2c010802f02ae 0x14fc039836b007e) (w 0xd4c00380030022 0x1cfc02d80250046 0x261a003c00706a6 0x1c400a8181013e))) (q (q (w 0xa0c20c844f00f6 0x1c44f89310dbe 0x1b4003c03f0006 0x1bc10787e68017) (w 0xda010c003000e 0x1c010800d009e 0x15c4380400d8006 0x173c11a8067078e)) (q (w 0x1c02010c0070006 0x4065828507fa 0x4c01d87ad1252 0x79c40983b706c6) (w 0x75c13787db0dc6 0x155401087e3003e 0x184434b86990736 0x3c0ab80eb042e)))) (q (q (q (w 0x17ac27387df0016 0xfc298854f0d46 0x600387c50006 0x1440f382b905e9) (w 0x7c0eb826f0fb6 0x43f480190b76 0x17ac34c84e70f8a 0xfc298854f0d46)) (q (w 0x1c005800f0006 0x4e03386fe8003 0x2c00783870fa2 0x153c35186110f52) (w 0x6600180010a62 0x36c00484050c79 0xedc0f382cb013a 0x1b843e480bb1026))) (q (q (w 0x35a00fc6ff02ae 0x1afc0a480ab015a 0x17ac34b80830a62 0xfc10b8003011a) (w 0x7a010c6a30c22 0x18443d48021070e 0xc34c81d70d46 0x27a200fc00f007e)) (q (w 0x126c4a8839d078e 0x20fc00c801f0c72 0x1a2434b88570d32 0xc298854f0d3e) (w 0x4005800f02ae 0x8d40f787d68033 0x200fc7d10b9e 0x16640068073070e))))) (q (q (q (q (w 0x7c00380030a9a 0x1cc00c800b001e 0xc2a68599001a 0x2ec0f3401f800e) (w 0x27741ac86e08043 0x1f243e581230042 0xe1c00187d70b76 0x214406a82850f5a)) (q (w 0x435185eb0c22 0x7c0eb84f10032 0xfc298854f0d32 0x1664039800b001e) (w 0x3400380030a9a 0x172c191808a803f 0x21dc1f5801d0b76 0x7c1c386ff0fae))) (q (q (w 0x2c00780190002 0xc2a6859900e6 0x722000c00d000e 0x1c030400d8332) (w 0xfc001800108ea 0x11d400387c48033 0x7601f80030002 0x1f5c3a980130f11)) (q (w 0x1f54498889f008e 0xc00084750032 0x2c007801d007e 0xc00086df000e) (w 0xe1238001807e 0x11e40078001024d 0x52003c0010066 0x2e39f82d30876)))) (q (q (q (w 0x76c009c0011351 0x11f405e8043000e 0x1e000803306a6 0x1c01982430931) (w 0x26a401840198002 0xe3c0ff401d8002 0x121c05a801d001e 0xcc00380190002)) (q (w 0xa141f840078002 0x6613f8798801f 0x5404f800b130d 0x2f422583530e7e) (w 0x3c0b2400b8002 0x230437c837f0282 0xe42a787910396 0x11d405e800b04b2))) (q (q (w 0x1e243c5878d0a5a 0x151400380190f32 0x1e62003c0010006 0x90a003c0071396) (w 0x90c003400b8002 0x90c01540078002 0x40b4400f8002 0x1c0078015870e)) (q (w 0x4c00082430f32 0x25c2c68238800f 0x421b400f8a36 0x7600082328033) (w 0x31a00fc0011409 0x413940218002 0x9600080328047 0x962013c00108f1))))))) (q (q (q (q (q (w 0x405a402b8002 0xc60008172805f 0x15c2000c0010051 0x11842a481cb078e) (w 0x8dc4bc821a8053 0x62c00788570b2a 0x1a5c45686a30c22 0xce18c8828801f)) (q (w 0xd63c8824f1019 0x2c3cc80050f11 0x1c01840058026 0xbc015834e8063) (w 0x2002015c00706a6 0x96c12540378026 0x170c0a086150b86 0xf1c328885c8073))) (q (q (w 0x7d4004818f096e 0x3c42b87910036 0xc235854f0d2e 0xe412d86f9051e) (w 0x14bc29c80250fc2 0x1e42004c0050016 0x14014800f8056 0xc235854f0012)) (q (w 0x14bc00c800b0f2e 0x3a004c5390062 0x1be417c82cf1282 0x153c34b88ad0012) (w 0x14bc29c800308d6 0x2c00280190062 0x1e5c02287988013 0x1400c80090016)))) (q (q (q (w 0x3e04a86da8013 0x1e4a00dc00b0db5 0x5400440298016 0x740e881828013) (w 0x1c00f811b0002 0x7600587988003 0x14a400040098012 0x4c004401f8042)) (q (w 0x1401380788013 0x9a40074021804a 0x1e3c3c9895f0a9e 0x20c00484f1000a) (w 0x1c010852d0a72 0x1c01b400f8016 0xe9c3d583d8804b 0x109c31b80230d06))) (q (q (w 0x221c343838b115a 0x105c04282f70512 0x132c281818b03da 0xb42a280350047) (w 0x15541ff87930f32 0x119c25385330106 0x960048005004a 0x155400283ff0045)) (q (w 0x2423384a70a66 0x94127801c8047 0x3e010800f0006 0x73c000852911a5) (w 0x98c13486e302a2 0x83403a854f073a 0x1e8c002853908ca 0x129c299878b0fbe))))) (q (q (q (w 0x84004800f0fb6 0x3c3c584c3000e 0x7a006c00d0003 0x9a4484801b0276) (w 0x20c00080050052 0x2554131869710ae 0x20fc0068427073a 0xc400380090d32)) (q (w 0x342a18009124e 0x74001c0010006 0x10e2007c86d001b 0x140198017005e) (w 0xe001800909e2 0x1e3c3c980230f21 0x3c04180010a86 0x1c006802d0006))) (w 0x1e72000c00d049e 0x62000c0010016 0x740008011002a 0x26))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h27 h28 h32 h44 h64 h76 h92 h100 h106 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742596 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4145,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1217,(R u44 Z2440 44),Z3491⟩,⟨(R Z347 u69 69),Z1544,Z2682,Z3825⟩,⟨(R Z666 u69 69),(R u37 Z1913 37),Z2906,Z3971⟩,⟨Z930,(R Z2222 u123 123),(R Z3206 u122 122),Z4048⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4161,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2562,Z3564⟩,⟨(R u65 Z443 65),(R u92 Z1639 92),(R u101 (R u85 Z2745 85) 101),Z3863⟩,⟨Z747,(R u101 Z1986 101),(R u57 Z2929 57),Z3990⟩,⟨(R Z1010 u28 28),Z2339,(R Z3259 u123 123),(R Z4080 u100 100)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1431 92),Z2630,Z3641⟩,⟨(R u106 (R u76 Z501 76) 106),Z1712,Z2799,Z3886⟩,⟨(R u76 Z810 76),Z2051,(R u57 Z3010 57),Z4011⟩,⟨(R u21 Z1078 21),(R u106 Z2373 106),Z3303,Z4101⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1493 85),Z2656,Z3764⟩,⟨(R u76 Z545 76),Z1822,Z2841,(R Z3949 u100 100)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3132 121),Z4030⟩,⟨(R u21 Z1142 21),Z2413,Z3325,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1223,(R Z2482 u108 108),Z3508⟩,⟨Z375,(R u27 Z1566 27),Z2691,Z3829⟩,⟨Z677,(R u101 Z1934 101),Z2910,Z3975⟩,⟨(R u27 Z944 27),(R u44 Z2240 44),Z3211,(R (R Z4067 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4165,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1310 u28 28),Z2579,Z3570⟩,⟨Z459,(R u92 Z1649 92),Z2767,Z3873⟩,⟨Z772,(R u101 Z1996 101),(R u121 Z2944 121),(R Z3994 u100 100)⟩,⟨(R Z1015 u28 28),(R u106 Z2356 106),Z3291,Z4086⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u76 Z1436 76) 92),(R Z2644 u123 123),Z3665⟩,⟨(R u106 Z505 106),(R u106 Z1756 106),Z2806,Z3905⟩,⟨(R u76 Z814 76),(R Z2058 u100 100),(R u57 (R u27 Z3014 27) 57),Z4015⟩,⟨(R u85 Z1103 85),Z2385,Z3307,(R Z4106 u100 100)⟩⟩,⟨⟨Z288,Z1510,Z2661,Z3775⟩,⟨(R u76 Z593 76),(R u101 Z1890 101),Z2851,Z3956⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3144 121),(R Z4035 u32 32)⟩,⟨(R u85 Z1167 85),Z2417,Z3337,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1228,(R Z2487 u108 108),Z3515⟩,⟨Z404,Z1573,(R Z2699 u100 100),Z3839⟩,⟨Z698,(R u101 Z1938 101),(R u57 Z2918 57),Z3979⟩,⟨(R u27 Z956 27),(R u101 Z2311 101),(R Z3232 u64 64),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1314 u28 28),(R Z2591 u122 122),Z3577⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1666 1) 37),Z2790,Z3877⟩,⟨Z781,Z2009,(R u57 Z2950 57),Z4000⟩,⟨(R u85 Z1062 85),(R u106 Z2362 106),Z3295,Z4090⟩⟩,⟨⟨Z153,(R u92 (R u76 Z1440 76) 92),Z2648,Z3722⟩,⟨(R u27 Z528 27),Z1773,Z2823,Z3940⟩,⟨Z819,(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4020⟩,⟨(R u85 Z1108 85),Z2398,Z3312,(R Z4110 u100 100)⟩⟩,⟨⟨(R Z298 u69 69),Z1520,Z2665,Z3783⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z1895 101),Z2859,Z3961⟩,⟨Z896,Z2183,(R Z3179 u64 64),Z4040⟩,⟨Z1182,Z2424,Z3399,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4157,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1242 57),(R u121 Z2516 121),Z3524⟩,⟨Z429,Z1588,(R u37 (R u21 Z2719 21) 37),Z3859⟩,⟨Z720,(R u37 Z1961 37),(R u57 Z2923 57),Z3983⟩,⟨Z981,(R u101 Z2322 101),(R Z3236 u64 64),(R Z4076 u32 32)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u27 Z1363 27) u28 28),Z2615,Z3598⟩,⟨(R u76 Z496 76),(R u101 (R u65 Z1692 65) 101),Z2794,Z3881⟩,⟨Z806,Z2028,(R u57 Z3000 57),Z4006⟩,⟨(R u85 Z1073 85),Z2369,Z3299,Z4097⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1475 85),Z2652,Z3758⟩,⟨(R Z534 u12 12),Z1811,Z2837,Z3944⟩,⟨Z823,(R u121 Z2102 121),(R u57 Z3112 57),Z4025⟩,⟨Z1129,Z2406,Z3318,Z4124⟩⟩,⟨⟨Z332,Z1539,Z2675,Z3789⟩,⟨Z645,(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),(R Z3966 u32 32)⟩,⟨Z903,(R (R Z2217 u108 108) u123 123),Z3183,Z4044⟩,⟨Z1201,Z2428,Z3456,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1218,(R Z2459 u64 64),Z3495⟩,⟨(R Z349 u69 69),Z1547,Z2684,Z3826⟩,⟨(R Z669 u69 69),(R u37 Z1915 37),Z2907,Z3972⟩,⟨Z932,(R u44 Z2228 44),(R Z3207 u122 122),Z4049⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4162,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1282 u91 91),Z2563,Z3566⟩,⟨(R u65 Z446 65),(R u92 Z1643 92),(R u101 (R u85 Z2746 85) 101),Z3864⟩,⟨Z749,(R u101 Z1987 101),(R u121 Z2939 121),Z3991⟩,⟨(R Z1011 u28 28),Z2343,(R Z3260 u123 123),Z4083⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1432 76) 92),Z2636,Z3656⟩,⟨Z502,Z1728,Z2802,Z3899⟩,⟨Z811,Z2052,(R u57 Z3011 57),Z4012⟩,⟨(R u21 Z1080 21),(R u106 Z2374 106),Z3304,Z4102⟩⟩,⟨⟨Z284,Z1500,Z2657,Z3769⟩,⟨(R u76 Z547 76),Z1841,Z2842,Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3137 121),Z4031⟩,⟨(R u21 Z1144 21),Z2414,Z3327,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R Z2483 u108 108),Z3509⟩,⟨Z386,(R u27 Z1570 27),(R Z2696 u100 100),Z3830⟩,⟨Z688,(R u101 Z1935 101),Z2911,Z3976⟩,⟨(R u27 Z945 27),(R u37 Z2278 37),Z3225,(R Z4069 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4166,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1311 u28 28),Z2586,Z3572⟩,⟨Z465,(R u92 Z1650 92),Z2768,Z3874⟩,⟨Z773,(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3997⟩,⟨Z1022,Z2358,Z3292,Z4087⟩⟩,⟨⟨Z141,(R u92 (R u76 Z1437 76) 92),(R Z2645 u123 123),Z3668⟩,⟨Z512,(R u106 Z1758 106),Z2811,Z3908⟩,⟨(R u76 Z815 76),(R Z2060 u100 100),(R u57 (R u27 Z3015 27) 57),Z4016⟩,⟨(R u85 Z1104 85),Z2390,Z3308,(R Z4107 u100 100)⟩⟩,⟨⟨Z290,Z1517,Z2662,Z3776⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1891 101),Z2855,Z3958⟩,⟨(R u85 (R u65 Z875 65) 85),Z2170,(R u121 Z3150 121),Z4036⟩,⟨(R u85 Z1168 85),Z2418,Z3339,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1229,Z2488,Z3517⟩,⟨Z405,Z1582,Z2700,Z3841⟩,⟨Z703,(R u101 Z1939 101),(R u57 Z2919 57),Z3980⟩,⟨Z959,(R u101 Z2316 101),(R Z3233 u64 64),(R Z4073 u32 32)⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R Z2592 u122 122),Z3578⟩,⟨(R u106 (R u76 Z489 76) 106),(R u37 (R u1 Z1672 1) 37),Z2791,Z3878⟩,⟨(R (R Z798 u12 12) u32 32),Z2011,(R u57 Z2951 57),Z4002⟩,⟨(R u85 Z1064 85),(R u106 Z2366 106),Z3296,Z4092⟩⟩,⟨⟨Z160,(R u92 (R Z1442 u91 91) 92),Z2649,Z3724⟩,⟨(R u27 Z529 27),Z1808,Z2824,Z3941⟩,⟨(R u76 Z820 76),(R u121 (R u106 Z2093 106) 121),Z3105,Z4021⟩,⟨(R u85 Z1109 85),Z2399,Z3314,(R Z4111 u100 100)⟩⟩,⟨⟨Z305,(R Z1521 u32 32),Z2666,Z3784⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 Z1896 101),Z2860,Z3962⟩,⟨Z897,Z2196,(R Z3180 u64 64),Z4041⟩,⟨Z1189,Z2425,Z3408,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2537,Z3525⟩,⟨(R u65 Z434 65),Z1589,(R u37 (R u21 Z2720 21) 37),Z3860⟩,⟨Z723,(R u37 Z1970 37),(R u57 Z2925 57),Z3984⟩,⟨(R Z983 u91 91),Z2325,Z3237,(R Z4077 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u27 Z1364 27) u28 28),Z2616,Z3620⟩,⟨(R u106 (R u76 Z498 76) 106),(R u101 (R u65 Z1698 65) 101),Z2795,Z3882⟩,⟨Z807,Z2030,(R u57 Z3001 57),Z4008⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2370,Z3300,Z4098⟩⟩,⟨⟨Z247,(R u85 Z1481 85),Z2653,Z3759⟩,⟨(R u76 Z539 76),(R Z1813 u100 100),Z2838,(R Z3946 u32 32)⟩,⟨Z830,(R u121 Z2106 121),(R u57 Z3117 57),Z4026⟩,⟨(R u21 Z1130 21),Z2409,Z3321,Z4125⟩⟩,⟨⟨Z334,Z1540,Z2677,Z3792⟩,⟨Z648,Z1905,(R Z2885 u64 64),Z3967⟩,⟨Z906,(R (R Z2219 u108 108) u123 123),(R Z3184 u64 64),Z4045⟩,⟨(R Z1206 u32 32),Z2432,Z3465,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,Z2463,Z3500⟩,⟨(R Z352 u69 69),Z1553,Z2686,Z3827⟩,⟨(R Z670 u69 69),(R u101 Z1932 101),Z2908,Z3973⟩,⟨Z936,(R u44 Z2229 44),(R Z3209 u122 122),(R Z4065 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1288,Z2565,Z3568⟩,⟨(R u65 Z450 65),(R u92 Z1644 92),Z2753,Z3866⟩,⟨Z753,(R u101 Z1988 101),(R u121 Z2940 121),Z3992⟩,⟨(R Z1013 u28 28),Z2345,(R Z3262 u123 123),Z4084⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1433 92),(R Z2641 u123 123),Z3658⟩,⟨(R u106 Z503 106),(R Z1734 u42 42),Z2803,Z3901⟩,⟨Z812,Z2053,(R u57 (R u27 Z3012 27) 57),Z4013⟩,⟨(R u21 Z1083 21),Z2379,Z3305,(R Z4104 u100 100)⟩⟩,⟨⟨Z285,Z1506,Z2658,Z3773⟩,⟨Z551,(R u37 (R Z1888 u5 5) 37),Z2849,Z3952⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3138 121),Z4032⟩,⟨(R u85 Z1156 85),Z2415,Z3328,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,(R Z2484 u108 108),Z3510⟩,⟨Z400,(R u27 Z1571 27),(R Z2697 u100 100),Z3833⟩,⟨Z694,(R u101 Z1936 101),(R u57 Z2915 57),Z3977⟩,⟨Z946,(R u101 Z2304 101),Z3226,(R Z4070 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4167,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1312 u28 28),(R Z2588 u122 122),Z3574⟩,⟨Z476,Z1656,Z2771,Z3875⟩,⟨Z775,(R u101 Z1998 101),(R u57 Z2947 57),Z3998⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2359,Z3293,Z4088⟩⟩,⟨⟨Z147,(R u92 Z1438 92),(R Z2646 u123 123),Z3670⟩,⟨(R u27 Z524 27),(R Z1761 u100 100),Z2814,Z3913⟩,⟨(R u76 Z816 76),Z2064,Z3052,Z4017⟩,⟨(R u85 Z1106 85),Z2392,Z3309,(R Z4108 u100 100)⟩⟩,⟨⟨Z293,Z1518,Z2663,Z3778⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 Z1892 101),Z2856,Z3959⟩,⟨Z883,(R u44 Z2175 44),Z3158,Z4037⟩,⟨(R u85 Z1169 85),Z2420,Z3341,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4155,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1231,(R u57 Z2490 57),Z3519⟩,⟨(R u1 Z408 1),Z1583,(R u37 (R u21 Z2710 21) 37),Z3854⟩,⟨Z709,Z1958,(R u57 Z2920 57),Z3981⟩,⟨Z969,(R u101 Z2317 101),(R Z3234 u64 64),(R Z4074 u32 32)⟩⟩,⟨⟨Z88,(R u27 Z1352 27),Z2594,Z3579⟩,⟨(R u106 Z492 106),(R u37 (R u1 Z1677 1) 37),Z2792,Z3879⟩,⟨(R (R Z800 u12 12) u32 32),Z2023,(R u57 Z2953 57),Z4003⟩,⟨(R u85 Z1066 85),(R u106 Z2367 106),Z3297,Z4095⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1449 21),Z2650,Z3752⟩,⟨(R u27 Z531 27),Z1809,Z2829,Z3942⟩,⟨(R u76 Z821 76),(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57),(R Z4022 u100 100)⟩,⟨(R u85 Z1110 85),Z2401,Z3316,(R Z4112 u100 100)⟩⟩,⟨⟨Z308,Z1530,Z2667,Z3786⟩,⟨Z619,(R u101 Z1898 101),(R Z2880 u64 64),Z3963⟩,⟨Z898,Z2211,(R Z3181 u64 64),Z4042⟩,⟨Z1194,Z2426,Z3412,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4159,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2541,Z3545⟩,⟨(R u65 Z437 65),(R Z1600 u91 91),(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z724,(R u37 Z1974 37),(R u57 Z2926 57),(R Z3987 u32 32)⟩,⟨Z989,Z2329,Z3245,(R Z4078 u32 32)⟩⟩,⟨⟨(R u65 Z115 65),(R (R u27 Z1365 27) u28 28),Z2618,Z3635⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1703 65) 101),Z2796,Z3883⟩,⟨(R u76 Z808 76),Z2045,(R u57 Z3002 57),Z4009⟩,⟨Z1076,Z2371,Z3301,Z4099⟩⟩,⟨⟨Z258,(R u85 Z1487 85),Z2654,Z3762⟩,⟨(R u76 Z542 76),(R Z1814 u100 100),Z2839,Z3947⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2109 121),(R u57 Z3118 57),Z4027⟩,⟨(R u21 Z1131 21),Z2411,Z3322,Z4126⟩⟩,⟨⟨Z335,Z1541,Z2678,Z3810⟩,⟨Z660,(R u37 Z1908 37),Z2888,Z3968⟩,⟨Z922,(R (R Z2220 u108 108) u123 123),Z3187,Z4046⟩,⟨Z1215,Z2434,Z3470,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,Z2471,Z3505⟩,⟨Z353,(R u27 Z1565 27),Z2688,Z3828⟩,⟨Z671,(R u101 Z1933 101),Z2909,Z3974⟩,⟨(R u27 Z941 27),(R u44 Z2231 44),(R Z3210 u122 122),(R Z4066 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1309 u28 28),Z2567,Z3569⟩,⟨Z455,(R u92 Z1645 92),Z2764,Z3868⟩,⟨Z756,(R u101 Z1995 101),(R u121 Z2942 121),(R Z3993 u100 100)⟩,⟨(R Z1014 u28 28),Z2349,(R Z3263 u123 123),Z4085⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u76 Z1434 76) 92),(R Z2642 u123 123),Z3663⟩,⟨(R u106 Z504 106),(R u106 Z1755 106),Z2804,(R Z3903 u32 32)⟩,⟨Z813,Z2057,(R u57 Z3013 57),Z4014⟩,⟨(R u21 Z1085 21),Z2382,Z3306,(R Z4105 u100 100)⟩⟩,⟨⟨Z287,Z1507,Z2660,Z3774⟩,⟨Z556,(R u101 Z1889 101),Z2850,Z3954⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u106 Z2168 106) u122 122),(R u121 Z3143 121),Z4033⟩,⟨(R u85 Z1166 85),Z2416,Z3331,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,(R Z2486 u108 108),Z3512⟩,⟨Z403,(R u27 Z1572 27),(R Z2698 u100 100),Z3835⟩,⟨Z697,(R u101 Z1937 101),(R u57 Z2916 57),Z3978⟩,⟨(R u27 Z954 27),(R u101 Z2310 101),Z3228,(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1313,(R Z2589 u122 122),Z3575⟩,⟨(R (R Z481 u12 12) u42 42),Z1659,Z2776,Z3876⟩,⟨Z779,(R u101 Z1999 101),(R u57 Z2948 57),Z3999⟩,⟨(R u85 Z1060 85),(R u106 Z2361 106),Z3294,Z4089⟩⟩,⟨⟨Z151,(R u92 (R u76 Z1439 76) 92),Z2647,Z3721⟩,⟨Z525,Z1765,Z2815,Z3915⟩,⟨Z817,(R u57 Z2080 57),(R (R Z3074 u28 28) u64 64),(R Z4019 u32 32)⟩,⟨(R u85 Z1107 85),Z2394,Z3310,(R Z4109 u100 100)⟩⟩,⟨⟨(R Z296 u69 69),Z1519,Z2664,Z3780⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 Z1894 101),Z2858,Z3960⟩,⟨Z894,(R u44 Z2179 44),Z3178,(R Z4038 u100 100)⟩,⟨(R u85 Z1170 85),Z2421,Z3372,Z4135⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,(R u57 (R u27 Z1239 27) 57),Z2511,Z3521⟩,⟨(R u1 Z411 1),Z1587,(R u37 (R u21 Z2716 21) 37),Z3858⟩,⟨Z718,(R u37 Z1960 37),(R u57 Z2922 57),Z3982⟩,⟨Z972,(R u101 Z2320 101),(R Z3235 u64 64),(R Z4075 u32 32)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u27 Z1362 27) u28 28),Z2613,Z3591⟩,⟨(R u106 Z495 106),(R u37 (R u1 Z1678 1) 37),Z2793,Z3880⟩,⟨(R u76 Z804 76),Z2025,(R u57 Z2955 57),Z4004⟩,⟨(R u85 Z1068 85),(R u106 Z2368 106),Z3298,Z4096⟩⟩,⟨⟨(R u76 Z178 76),Z1470,Z2651,Z3756⟩,⟨(R u27 Z532 27),Z1810,Z2832,Z3943⟩,⟨(R u76 Z822 76),(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57),Z4024⟩,⟨(R u85 Z1111 85),Z2402,Z3317,(R Z4113 u100 100)⟩⟩,⟨⟨Z331,Z1533,Z2674,Z3787⟩,⟨Z621,(R u101 Z1901 101),(R Z2881 u64 64),Z3964⟩,⟨Z899,Z2214,(R Z3182 u64 64),Z4043⟩,⟨Z1195,Z2427,Z3427,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1271 121),Z2560,Z3563⟩,⟨(R u65 Z440 65),(R u92 Z1637 92),(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨Z736,(R u101 Z1985 101),(R u57 Z2927 57),(R Z3988 u32 32)⟩,⟨Z990,Z2332,(R Z3258 u123 123),(R Z4079 u100 100)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u27 Z1366 27) u28 28),Z2619,Z3639⟩,⟨(R u106 (R u76 Z500 76) 106),(R u101 (R u65 Z1704 65) 101),Z2797,Z3884⟩,⟨(R u76 Z809 76),Z2046,(R u57 (R u27 Z3003 27) 57),Z4010⟩,⟨(R u21 Z1077 21),(R u106 Z2372 106),Z3302,Z4100⟩⟩,⟨⟨Z261,(R u85 Z1490 85),Z2655,Z3763⟩,⟨(R u76 Z543 76),(R u44 Z1820 44),Z2840,Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z2148 106),(R u57 Z3124 57),Z4029⟩,⟨(R u21 Z1133 21),Z2412,Z3323,Z4127⟩⟩,⟨⟨Z344,Z1542,Z2680,Z3823⟩,⟨(R Z665 u69 69),(R u37 Z1911 37),Z2904,(R Z3969 u100 100)⟩,⟨Z925,(R (R Z2221 u108 108) u123 123),(R Z3205 u122 122),Z4047⟩,⟨Z1216,Z2435,Z3488,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
