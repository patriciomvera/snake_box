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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 10920940888539839889416) (lf 1761491) (lf 9372026984762365821102)) (node (node (lf 774704907479523460) (lf 10940039198) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318390276241) (lf 139103053766813) (lf 17181909224)) (node (node (lf 10671546503) (lf 12080472116) (lf 10671546503) (lf 10671546503)) (lf 8523341855) (lf 6913040483) (lf 3260675)) (node (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (lf 1794255) (lf 136904835915945) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 6376054855) (lf 132507057856689)) (node (node (lf 82209907429036952849072136) (lf 11275624488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482805) (lf 53332689936415) (lf 14020088513050675347548)) (node (node (lf 50029859676187) (lf 1925187) (lf 50029859676187) (lf 50029859676187)) (lf 175926021586976) (lf 1062975421309026468) (lf 3211543)) (node (node (lf 1008894837821505680) (lf 139654889193596) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15906480325) (lf 1925347) (lf 3342667))) (node (node (node (lf 1543577607) (lf 92368640737296) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 8120967241) (lf 1007715)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 2039989) (lf 140202833862863) (lf 14093884496544365527102)) (node (node (lf 51129237069845) (lf 1925192) (lf 51129237069845) (lf 51129237069845)) (lf 13758931077) (lf 1044962122311188646) (lf 3211559)) (node (lf 55528894341157) (lf 14027448463) (lf 139104396091597) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 16846119067) (lf 8389566565)) (node (node (lf 12147925125) (lf 123156577386536) (lf 12147925125) (lf 12147925125)) (lf 103915996946589) (lf 6510321697) (lf 141304358969569)) (node (node (lf 52228882882575) (lf 15033262176) (lf 52228882882575) (lf 52228882882575)) (lf 40136939708425) (lf 62129454227497) (lf 3391797)) (node (lf 2751782919) (lf 62128917192777) (lf 69826438291535) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 11342766217) (lf 14430134419) (lf 62129856946225)) (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (lf 797232803100295312) (lf 139103322218701) (lf 8389615675)) (node (node (lf 118208171532423) (lf 138550545711156) (lf 118208171532423) (lf 118208171532423)) (lf 8523341871) (lf 59930430971941) (lf 3350935)) (node (node (lf 6509830173) (lf 16108052592) (lf 6509830173) (lf 6509830173)) (lf 1053962173398220994) (lf 136905372803241) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 103367511432038389123694614) (lf 9445818464107210014928)) (node (node (lf 7674638256168252850316) (lf 1335363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363716796102272647188) (lf 69825364451359) (lf 1711436585663037532)) (node (node (lf 102815008792731) (lf 16107724912) (lf 102815008792731) (lf 102815008792731)) (lf 581699) (lf 108203214782563847118798918) (lf 3162395)) (node (lf 417827) (lf 15906480269) (lf 62129722662989) (lf 3359063))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 6376104027) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11585104751532957909018) (lf 122610245099679) (lf 141304358985919)) (node (node (lf 10478164980977407000588) (lf 17046683720) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1630279) (lf 62129454243941) (lf 3408169)) (node (lf 125905692598437) (lf 16040845519) (lf 139104127590573) (lf 3473761))) (node (node (node (lf 9731907717) (lf 10469572636) (lf 9731907717) (lf 9731907717)) (lf 3288719401) (lf 53332555816989) (lf 8121147495)) (node (node (lf 12147990677) (lf 15771959336) (lf 12147990677) (lf 12147990677)) (lf 851282596235411612) (lf 123710025212065) (lf 141304224686305)) (node (node (lf 105014166282395) (lf 138553498501216) (lf 105014166282395) (lf 105014166282395)) (lf 5436416069) (lf 66528037642313) (lf 3522869)) (node (lf 6912532487) (lf 123709085573265) (lf 110621361574202983892762670) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (lf 385069) (lf 14832672917) (lf 13577312605488510992432)) (node (node (lf 113809185431687) (lf 125354929586206) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 14832738461) (lf 17114833147)) (node (node (lf 1319063) (lf 14362001475) (lf 1319063) (lf 1319063)) (lf 105015844126878) (lf 107598678058756990325784612) (lf 3547567)) (node (node (lf 123705863954589) (lf 16913358972) (lf 123705863954589) (lf 123705863954589)) (lf 6241755205) (lf 1117024664621449384) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 122060220809414) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 69825364353055) (lf 1153060609606910140)) (node (node (lf 837756402579759250) (lf 16913031292) (lf 837756402579759250) (lf 837756402579759250)) (lf 1630403) (lf 108203214782563297027211302) (lf 3359007)) (node (lf 1466531) (lf 7449747535) (lf 68726792429645) (lf 3539287))) (node (node (node (lf 13355786375) (lf 15771762704) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 104576584825608357357961242) (lf 2056371)) (node (node (lf 1243008891726479364) (lf 16912769148) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819325107) (lf 140202699579551) (lf 1153061709118554302)) (node (node (lf 6936696433977169445004) (lf 14362173526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 56630687948871) (lf 66528037642343) (lf 3162411)) (node (lf 125905692565637) (lf 1712209) (lf 9298240007368015970476) (lf 3375461))) (node (node (node (lf 756683911430455428) (lf 126454307012636) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288702993) (lf 68725987057693) (lf 8523800663)) (node (node (lf 5838659603) (lf 139649252048936) (lf 5838659603) (lf 5838659603)) (lf 1135011022027194524) (lf 141302345375905) (lf 1157564759124345056)) (node (node (lf 7010483411371519295630) (lf 15772450916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436416009) (lf 108807751488355205487820872) (lf 3473719)) (node (lf 127005338427527) (lf 132505178579089) (lf 140203907735759) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 120960373522580) (lf 132507192107241)) (node (node (lf 783713206245908614) (lf 136350046027806) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550840499) (lf 1826911) (lf 17114816699)) (node (node (lf 1319049) (lf 15301640259) (lf 1319049) (lf 1319049)) (lf 175926021586976) (lf 130307497435301) (lf 3457297)) (node (node (lf 10805813393) (lf 138554572243056) (lf 10805813393) (lf 10805813393)) (lf 14027432133) (lf 876643) (lf 3162443))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 999917328870719638) (lf 958563)) (node (node (lf 82814444134824463330082835) (lf 15301640227) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396180759026647062) (lf 123710025195679) (lf 2089087)) (node (node (lf 981886983952621714) (lf 15033172040) (lf 981886983952621714) (lf 981886983952621714)) (lf 55530505183301) (lf 127008828350631) (lf 3178789)) (node (lf 55528357437477) (lf 100949364644900102929432590) (lf 110016824868412175078228012) (lf 3277145))) (node (node (node (lf 13356032135) (lf 139647641436176) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 14967070931) (lf 137454121795762)) (node (node (lf 10537312403) (lf 11274838056) (lf 10537312403) (lf 10537312403)) (lf 9224227824150620029082) (lf 9371954918371161129118) (lf 141304359002361)) (node (node (lf 8117414157133615890572) (lf 138552827412566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 127008023044231) (lf 66527500754985) (lf 3326251)) (node (lf 8412526037914533249156) (lf 62127843418185) (lf 62129856897103) (lf 3539301))) (node (node (node (lf 86321394720901) (lf 136349911810076) (lf 86321394720901) (lf 86321394720901)) (lf 62125695639569) (lf 139103322218715) (lf 974935)) (node (node (lf 5838659591) (lf 117659824472116) (lf 5838659591) (lf 5838659591)) (lf 516143) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 139653278580836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1679555) (lf 136904835916005) (lf 3391803)) (node (lf 26940786663461) (lf 1728595) (lf 140203773452463) (lf 3342703))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (lf 10920940892388331929608) (lf 1794259) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 92369580261406) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 15101305037) (lf 2056315)) (node (node (lf 14429708439) (lf 15772057652) (lf 14429708439) (lf 14429708439)) (lf 4228341791) (lf 15504023779) (lf 3293443)) (node (node (lf 2214846481) (lf 138553901154406) (lf 2214846481) (lf 2214846481)) (lf 1925327) (lf 136905372803301) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 6376054807) (lf 141303419347121)) (node (node (lf 6493974569610265067656) (lf 12080021539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 69825498701855) (lf 1711436586065756268)) (node (node (lf 10404369013426366930962) (lf 1597547) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 21475229728) (lf 1062977070777794724) (lf 3227927)) (node (lf 1335331) (lf 13758931085) (lf 2056427) (lf 3391821))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 189122443133000) (lf 1007667)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 2039977) (lf 123710025097375) (lf 14093884494345342271550)) (node (node (lf 51129505521685) (lf 16107044936) (lf 51129505521685) (lf 51129505521685)) (lf 125907840311429) (lf 1071984270166769830) (lf 3227943)) (node (lf 55528894275589) (lf 14966972615) (lf 139104396091565) (lf 3318163))) (node (node (node (lf 9731907719) (lf 98966515908636) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 9224371956933029675162) (lf 8389566517)) (node (node (lf 1220741) (lf 125355600674856) (lf 1220741) (lf 1220741)) (lf 139100905971885) (lf 6510223393) (lf 141304358904033)) (node (node (lf 86441664369572614550798358) (lf 15772418144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436416071) (lf 66527500738633) (lf 3424565)) (node (lf 6912548903) (lf 53331750363153) (lf 69826438291503) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (lf 11879653541) (lf 14698569875) (lf 62129856913457)) (node (node (lf 43433863667727) (lf 10603790366) (lf 43433863667727) (lf 43433863667727)) (lf 1080961229026328744) (lf 123709890863261) (lf 8523833435)) (node (node (lf 10805764245) (lf 139650057355316) (lf 10805764245) (lf 10805764245)) (lf 8523341855) (lf 59930162274341) (lf 3416479)) (node (node (lf 6509830161) (lf 16643981419) (lf 6509830161) (lf 6509830161)) (lf 1679437) (lf 1080992019110461608) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 122609976631495) (lf 9445818464107210014896)) (node (node (lf 7674638256168252850312) (lf 1597603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387172460461588500) (lf 69825364418639) (lf 141304224768221)) (node (node (lf 120407194837147) (lf 16643981379) (lf 120407194837147) (lf 120407194837147)) (lf 680003) (lf 108203214782563847118798886) (lf 3293467)) (node (lf 811043) (lf 8707854109071898083468) (lf 62129722662957) (lf 3424599))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 6241869907) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 140202699612319) (lf 141304358887647)) (node (node (lf 88521223397525) (lf 123159664394326) (lf 88521223397525) (lf 88521223397525)) (lf 56630687899719) (lf 66527500755045) (lf 3424553)) (node (lf 125906229469349) (lf 14966972559) (lf 130307497500845) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688745) (lf 68725718605853) (lf 8121147479)) (node (node (lf 12147925125) (lf 131952670539816) (lf 12147925125) (lf 12147925125)) (lf 1135011022429913260) (lf 141302345490641) (lf 141303956250849)) (node (node (lf 105014166282391) (lf 139653010145376) (lf 105014166282391) (lf 105014166282391)) (lf 44535120437257) (lf 66528037642281) (lf 3359031)) (node (lf 88859811084653856798556166) (lf 132505178595473) (lf 140203907735783) (lf 3260781)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (lf 368675) (lf 14765670596) (lf 13577312605488510795824)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 16980353181) (lf 16980599003)) (node (node (lf 1237129) (lf 14362894422) (lf 1237129) (lf 1237129)) (lf 139650796044462) (lf 128108474425541) (lf 3383707)) (node (node (lf 10805829777) (lf 17046683755) (lf 10805829777) (lf 10805829777)) (lf 7315497029) (lf 1925227) (lf 3375433))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 122060220809366) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 14362632278) (lf 1812111379) (lf 1812111379)) (lf 1396149972701069334) (lf 105785658228184424664186910) (lf 1153060609606779068)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 1728707) (lf 128108608643271) (lf 3490079)) (node (lf 1859747) (lf 7449731143) (lf 68726792429613) (lf 3178841))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (lf 91277957943850287122137102) (lf 14967087323) (lf 1859795)) (node (node (lf 10537312403) (lf 17046683683) (lf 10537312403) (lf 10537312403)) (lf 12819325083) (lf 140202699514015) (lf 1153061709118423230)) (node (node (lf 8117288054694580748428) (lf 15772336214) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127008023109831) (lf 62129454243913) (lf 3195179)) (node (lf 125906229436549) (lf 62127843434569) (lf 9298226494919463764140) (lf 3391845))) (node (node (node (lf 42333143965709) (lf 10469859356) (lf 42333143965709) (lf 42333143965709)) (lf 7583703085) (lf 68725718491165) (lf 1040503)) (node (node (lf 2080563207) (lf 12080144436) (lf 2080563207) (lf 2080563207)) (lf 1564735) (lf 1153045214564942032) (lf 1157564758855909600)) (node (node (lf 8191075032088930599054) (lf 131956697071716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 99135754491495030974873608) (lf 108807751488355205487591464) (lf 3506487)) (node (lf 783718705347707014) (lf 132506252353681) (lf 140203907735727) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 14765555860) (lf 141303419363565)) (node (node (lf 927837190414786694) (lf 138549069316126) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 69825498701915) (lf 16846119099)) (node (node (lf 87970997764232) (lf 15302418532) (lf 87970997764232) (lf 87970997764232)) (lf 21475344432) (lf 1062977070778040516) (lf 3490067)) (node (node (lf 15100813469) (lf 139654083887216) (lf 15100813469) (lf 15100813469)) (lf 14832771277) (lf 1007723) (lf 3195211))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 6510272585) (lf 958515)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 1396180759831953430) (lf 123710025162959) (lf 14093884496544902529118)) (node (node (lf 1286173) (lf 15301640264) (lf 1286173) (lf 1286173)) (lf 55530236715013) (lf 131407143297191) (lf 3195173)) (node (lf 29139809902597) (lf 14027448519) (lf 139104396091621) (lf 3293529))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 16846151899) (lf 8389599349)) (node (node (lf 12147925139) (lf 13087604776) (lf 12147925139) (lf 12147925139)) (lf 103916399665309) (lf 9371950412022486253726) (lf 141304359002353)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 963883583311200390) (lf 57731273269289) (lf 3457325)) (node (lf 1368103) (lf 44535388905489) (lf 62129856897071) (lf 3359079))) (node (node (node (lf 112709673787525) (lf 138548935098396) (lf 112709673787525) (lf 112709673787525)) (lf 7583703057) (lf 123709890977949) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 123157382692916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 516127) (lf 1153045214564843680) (lf 3195139)) (node (node (lf 1318945) (lf 15435915366) (lf 1318945) (lf 1318945)) (lf 1794253) (lf 128108608659625) (lf 3522875)) (node (lf 22542605918217) (lf 5839151123) (lf 131407143362735) (lf 3375473))))) (node (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (lf 10920940892388331913224) (lf 1728659) (lf 1974385)) (node (node (lf 918828892453707908) (lf 98966650126366) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 16980386013) (lf 8523849851)) (node (node (lf 14429642887) (lf 131953475846196) (lf 14429642887) (lf 14429642887)) (lf 8523341883) (lf 8634112179769926238370) (lf 3318163)) (node (node (lf 6509830175) (lf 139653412798566) (lf 6509830175) (lf 6509830175)) (lf 1794243) (lf 132506789388457) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 5839052823) (lf 141303419314353)) (node (node (lf 7674566190327676371080) (lf 12080930868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387172460461703204) (lf 69825364451415) (lf 1711436586065756252)) (node (node (lf 10404369013426501148690) (lf 1925315) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1597507) (lf 1892455) (lf 3277079)) (node (lf 303139) (lf 15906611405) (lf 1941613) (lf 3359055))) (node (node (node (lf 1543626759) (lf 9664225296) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 189124053745736) (lf 811091)) (node (node (lf 12013756563) (lf 1925283) (lf 12013756563) (lf 12013756563)) (lf 16644473000) (lf 140202833862815) (lf 141304358985967)) (node (node (lf 51129505521677) (lf 16643981384) (lf 51129505521677) (lf 51129505521677)) (lf 15369543813) (lf 1071983720075411622) (lf 3309863)) (node (lf 88255274378863047984037892) (lf 16040714439) (lf 132507057627309) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 1810525) (lf 7852564533)) (node (node (lf 1482901) (lf 126455112319016) (lf 1482901) (lf 1482901)) (lf 139100905971869) (lf 12986944728738600452128) (lf 141304224751857)) (node (node (lf 86441664369572614550798350) (lf 131956428636256) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 44535120453641) (lf 66527500738601) (lf 3473717)) (node (lf 56627600613383) (lf 62127843385361) (lf 110620845065368920025317422) (lf 3260777)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 15637815465) (lf 14832787653) (lf 62129722695761)) (node (node (lf 9961593105864873598982) (lf 117658348077086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1466419) (lf 139103322218653) (lf 8523833403)) (node (node (lf 10134659209) (lf 589891) (lf 10134659209) (lf 10134659209)) (lf 140200551866527) (lf 107598678076773038304280644) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 16644923512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436448837) (lf 1117020816129425576) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 118211661586583) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 589859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058213) (lf 52232641437727) (lf 141304224653533)) (node (node (lf 120407060603027) (lf 16644595832) (lf 120407060603027) (lf 120407060603027)) (lf 811075) (lf 108203214755541699262988326) (lf 3490077)) (node (lf 1351843) (lf 1695823) (lf 68727060930637) (lf 3473751))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 6376087579) (lf 2056419)) (node (node (lf 29139004465171) (lf 16644333688) (lf 29139004465171) (lf 29139004465171)) (lf 12685107379) (lf 140202699579599) (lf 141304358887615)) (node (node (lf 103914386186389) (lf 125358687682646) (lf 103914386186389) (lf 103914386186389)) (lf 47833655336967) (lf 57731273498697) (lf 3457321)) (node (lf 125905424130181) (lf 16040714383) (lf 139104127393965) (lf 3514795))) (node (node (node (lf 11342520453) (lf 123155772080156) (lf 11342520453) (lf 11342520453)) (lf 7583703087) (lf 68725987057741) (lf 991351)) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 1135011022429913244) (lf 123710025113761) (lf 1157564759124410608)) (node (node (lf 122606218076303) (lf 126459138850916) (lf 122606218076303) (lf 122606218076303)) (lf 4899512329) (lf 62129453998121) (lf 3408183)) (node (lf 127005338443943) (lf 132506252353741) (lf 132507192058063) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 483373) (lf 14765670548) (lf 13577312605488242360368)) (node (node (lf 113810124972175) (lf 15771877406) (lf 113810124972175) (lf 113810124972175)) (lf 483379) (lf 139103053652125) (lf 16980598971)) (node (node (lf 1319061) (lf 15033172035) (lf 1319061) (lf 1319061)) (lf 139650796044446) (lf 130307766132933) (lf 3293453)) (node (node (lf 15100813471) (lf 17047576702) (lf 15100813471) (lf 15100813471)) (lf 7315628109) (lf 893035) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 11068532859376786243596) (lf 118211594469526) (lf 974965)) (node (node (lf 1812127763) (lf 15033172003) (lf 1812127763) (lf 1812127763)) (lf 1396180759832051750) (lf 123710025195735) (lf 1139548160517701820)) (node (node (lf 981886983952629915) (lf 17047249022) (lf 981886983952629915) (lf 981886983952629915)) (lf 1859779) (lf 131407277777095) (lf 3522847)) (node (lf 1351717) (lf 7449862223) (lf 110016382146554406048989228) (lf 3211609))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 16846135515) (lf 1859763)) (node (node (lf 12147925139) (lf 17046986878) (lf 12147925139) (lf 12147925139)) (lf 12550824091) (lf 9371954918371161194702) (lf 1153061708313116862)) (node (node (lf 8117414157133615939732) (lf 131955757547606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 118211393151111) (lf 62129454243881) (lf 3244331)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 1957999) (lf 3424613))) (node (node (node (lf 24740957888517) (lf 15771861020) (lf 24740957888517) (lf 24740957888517)) (lf 3288670225) (lf 12839366271999406604316) (lf 7986798679)) (node (node (lf 47830836371463) (lf 13087703092) (lf 47830836371463) (lf 47830836371463)) (lf 516155) (lf 1013431976714698912) (lf 1157563659344281824)) (node (node (lf 8191210140627843104918) (lf 136354743648356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12175328519692063703106) (lf 108807751488355205353373736) (lf 3522871)) (node (lf 1035923583015338118) (lf 1080987069898670284) (lf 132507191861423) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 1761367) (lf 132507192107217)) (node (node (lf 927837191354310790) (lf 139648580960286) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824083) (lf 69825498701911) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 21475344416) (lf 1062977070778040484) (lf 3178773)) (node (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 15906513101) (lf 1941739) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 86871082516496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 8120967255) (lf 1007735)) (node (node (lf 10403094675) (lf 15435874339) (lf 10403094675) (lf 10403094675)) (lf 11437512784544167936022) (lf 140202833862871) (lf 14093884496544902529086)) (node (node (lf 18143888236565) (lf 15435874376) (lf 18143888236565) (lf 18143888236565)) (lf 11953832472922519257092) (lf 1071984270166999238) (lf 3227941)) (node (lf 55528894308389) (lf 14966989007) (lf 132507057823949) (lf 3539291))) (node (node (node (lf 40134925950983) (lf 10469269532) (lf 40134925950983) (lf 40134925950983)) (lf 16040452263) (lf 14967070875) (lf 8121131109)) (node (node (lf 10537312389) (lf 11274879016) (lf 10537312389) (lf 10537312389)) (lf 139100906021045) (lf 1843297) (lf 141304359002337)) (node (node (lf 17044242358287) (lf 125359358771296) (lf 17044242358287) (lf 17044242358287)) (lf 1035941177349128326) (lf 66528037642341) (lf 3457327)) (node (lf 3154452519) (lf 62128917192781) (lf 69826572574799) (lf 3408231))) (node (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 16980353243) (lf 1693419988264583272)) (node (node (lf 10671546515) (lf 125356405981236) (lf 10671546515) (lf 10671546515)) (lf 1040447) (lf 1153045214430625952) (lf 3227907)) (node (node (lf 18144022470673) (lf 15772467302) (lf 18144022470673) (lf 18144022470673)) (lf 1925325) (lf 136905372803303) (lf 3375425)) (node (lf 10920688686960707141640) (lf 6107586579) (lf 140203773255855) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653543) (lf 14698602707) (lf 62129856946281)) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (lf 132503030800529) (lf 15101304989) (lf 8389615707)) (node (node (lf 118208171532435) (lf 136351522422836) (lf 118208171532435) (lf 118208171532435)) (lf 4228243487) (lf 1876069) (lf 3326211)) (node (node (lf 2214830097) (lf 16107044971) (lf 2214830097) (lf 2214830097)) (lf 1925339) (lf 136904835899561) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 52232641372183) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387172460461703188) (lf 52232909938719) (lf 1711436586065690716)) (node (node (lf 87421711769747) (lf 16107044931) (lf 87421711769747) (lf 87421711769747)) (lf 565315) (lf 61029942616103) (lf 3293463)) (node (lf 319523) (lf 14832738445) (lf 68727060930661) (lf 3277139))) (node (node (node (lf 2617434119) (lf 9664266256) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 189124053827656) (lf 811059)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 8254873627) (lf 140202699612375) (lf 141304358985951)) (node (node (lf 10478164982626875818004) (lf 16912449608) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1026932878448541828) (lf 1908841) (lf 3375401)) (node (lf 99517413531813) (lf 13893165199) (lf 139104127590605) (lf 3408225))) (node (node (node (lf 11342520455) (lf 13087506460) (lf 11342520455) (lf 11342520455)) (lf 1450033) (lf 68725987057755) (lf 8523817079)) (node (node (lf 10537312389) (lf 11275165736) (lf 10537312389) (lf 10537312389)) (lf 139100905906333) (lf 123710025212113) (lf 141304224751841)) (node (node (lf 86441664369572614550765582) (lf 136354475212896) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4899528713) (lf 57731139051561) (lf 3506485)) (node (lf 6912598055) (lf 132506252353743) (lf 110621361578709332567638062) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 14161584277) (lf 13577312605488510992464)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 434227) (lf 16980353229) (lf 8255135803)) (node (node (lf 1237141) (lf 1597512) (lf 1237141) (lf 1237141)) (lf 140200551768223) (lf 107598678076773038304280612) (lf 3514795)) (node (node (lf 10805829789) (lf 16912449643) (lf 10805829789) (lf 10805829789)) (lf 7315529805) (lf 1117024664621465768) (lf 3293509))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 1335368) (lf 1204243) (lf 1204243)) (lf 12685058197) (lf 69825364418591) (lf 1153060609606910172)) (node (node (lf 120407194820755) (lf 16912449603) (lf 120407194820755) (lf 120407194820755)) (lf 1614019) (lf 108203214782563847118569510) (lf 3522845)) (node (lf 1368227) (lf 6376005711) (lf 68727060930605) (lf 3490135))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 8255135771) (lf 2056403)) (node (node (lf 29139004465157) (lf 16912449571) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 122609976598687) (lf 1153061709118554334)) (node (node (lf 103914654638229) (lf 126458199326806) (lf 103914654638229) (lf 103914654638229)) (lf 56629748359175) (lf 57731273498665) (lf 3522857)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 8855504637150434525356) (lf 3539297))) (node (node (node (lf 11342585993) (lf 125354795368476) (lf 11342585993) (lf 11342585993)) (lf 3288703017) (lf 53332555702301) (lf 8523800679)) (node (node (lf 2080563219) (lf 138549740404776) (lf 2080563219) (lf 2080563219)) (lf 1135011022429847708) (lf 141302345474257) (lf 1157564759124410592)) (node (node (lf 122606218043535) (lf 15301697636) (lf 122606218043535) (lf 122606218043535)) (lf 7047094345) (lf 66527500509225) (lf 3424567)) (node (lf 127004935774343) (lf 123709085556881) (lf 132507192058031) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 14094467220) (lf 13577312604388730732592)) (node (node (lf 113810124955783) (lf 131951999451166) (lf 113810124955783) (lf 113810124955783)) (lf 417811) (lf 9298167940976811278492) (lf 17114816731)) (node (node (lf 1220745) (lf 15033983072) (lf 1220745) (lf 1220745)) (lf 139650795946142) (lf 128108474179749) (lf 3293455)) (node (node (lf 123705863954577) (lf 136355548954736) (lf 123705863954577) (lf 123705863954577)) (lf 100344827939109294114897932) (lf 909419) (lf 3539273))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 122060220711062) (lf 1007733)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 1396180759832051734) (lf 140202833862875) (lf 1153060608667254972)) (node (node (lf 981886983818403986) (lf 14362001480) (lf 981886983818403986) (lf 981886983818403986)) (lf 1613893) (lf 128108608413863) (lf 3293473)) (node (lf 29140078370853) (lf 7449731087) (lf 110016824881924623630434348) (lf 3227993))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 14832853147) (lf 1728691)) (node (node (lf 1220755) (lf 98967321215016) (lf 1220755) (lf 1220755)) (lf 16845856923) (lf 8265145767599913156766) (lf 1148555359906676926)) (node (node (lf 8117414155484147122316) (lf 136353804124246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 127007486173319) (lf 66527500755017) (lf 3309867)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 69826572574823) (lf 3457381))) (node (node (node (lf 9887797121270329483268) (lf 131951865233436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703081) (lf 15101305051) (lf 974951)) (node (node (lf 5838725143) (lf 12080185396) (lf 5838725143) (lf 5838725143)) (lf 8523341883) (lf 1153045214564941984) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 138553766936676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1695949) (lf 132506789404901) (lf 3359035)) (node (lf 1384489) (lf 1080978823360118928) (lf 140203773452495) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 1925293) (lf 5839151127) (lf 132507192074449)) (node (node (lf 1187857) (lf 11274616867) (lf 1187857) (lf 1187857)) (lf 837768498751226002) (lf 53332690001951) (lf 2072701)) (node (node (lf 32437673631771) (lf 15436636262) (lf 32437673631771) (lf 32437673631771)) (lf 175926021586976) (lf 1044961022799544484) (lf 3293461)) (node (node (lf 15100813457) (lf 139654620758136) (lf 15100813457) (lf 15100813457)) (lf 14832738501) (lf 1958123) (lf 3293515))) (node (node (node (lf 1105927) (lf 9663963152) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 8120885321) (lf 974899)) (node (node (lf 12013707411) (lf 15436374118) (lf 12013707411) (lf 12013707411)) (lf 1482921) (lf 123710025162911) (lf 14093884496544902398014)) (node (node (lf 51129505521691) (lf 876616) (lf 51129505521691) (lf 51129505521691)) (lf 15369609413) (lf 1071984270166999206) (lf 3309861)) (node (lf 55528088969221) (lf 16040730831) (lf 132507057823917) (lf 3178845))) (node (node (node (lf 40134925950981) (lf 10940022812) (lf 40134925950981) (lf 40134925950981)) (lf 12819226767) (lf 14698569883) (lf 8121131061)) (node (node (lf 1286293) (lf 117659019165736) (lf 1286293) (lf 1286293)) (lf 139100906021021) (lf 6510338081) (lf 141304358969585)) (node (node (lf 52228882915351) (lf 126458870415456) (lf 52228882915351) (lf 52228882915351)) (lf 1035945575395639430) (lf 62129454227529) (lf 3375413)) (node (lf 56628003282983) (lf 53331750395921) (lf 69826572574767) (lf 3424615))) (node (node (node (lf 112710479093893) (lf 10603487262) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849681) (lf 14832853149) (lf 17249018089)) (node (node (lf 14429642899) (lf 126455917625396) (lf 14429642899) (lf 14429642899)) (lf 8523341871) (lf 1859683) (lf 3252619)) (node (node (lf 2214846493) (lf 131956831289446) (lf 2214846493) (lf 2214846493)) (lf 1695939) (lf 132506789404841) (lf 3408193)) (node (lf 10920940892388331929636) (lf 12470404365078690807826) (lf 8855513644349823500462) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc4d1c2fb0639 0x269e34286be934b 0x5424d4c6730616 0x1f4a4d5c23d047e) (w 0xe8c04147d39046 0x26b626684308107 0xae23d4c82f0f51 0x1daa4d7c52d0c8e)) (q (w 0x128c4d449b1905e 0x26d641188209367 0xc244dbc1dd0569 0x1ce43aa81c5042e) (w 0x1bdc37e86f90dfe 0x26a4dcc673000e 0x175c35e49bb84c6 0x26fe32786ce937b))) (q (q (w 0x10542dd8039068d 0x100c34986af0826 0x52c05e81309383 0x56416781388297) (w 0x190c15b49c382a6 0x20cc3b989c58d7e 0x1eac3d7870d0e1e 0x215413a88ec8e1b)) (q (w 0x6a4e3c06300ce 0x104c20a803901b2 0x272e32784149393 0xa3c15b49cd8d5e) (w 0x1aba4e8c0f7139f 0x40c21949d38d22 0x275e417882c93ab 0x40400d49d9903e)))) (q (q (q (w 0x26d43fe49db81fa 0x277e36c89d293bb 0x278648389091216 0x241448485bb11f9) (w 0x2796280852893c7 0x279e416882f101d 0x1dfa4f4c0e50829 0x20743cd49eb9046)) (q (w 0x1fae3fa87ea93db 0x1f124f7c6910d65 0x192a4f8c82d105e 0x23b2403c713100e) (w 0x46a4f9c2bf0582 0xc3c11549f5832a 0x27e636c868093ef 0x10ca3b1c8150ec5))) (q (q (w 0x2214485840109a2 0x154430a49fb91f2 0x27fe31c867c93fb 0x146a500c9b10ebd) (w 0x1c4c3af4a038b76 0x1f2e3e687ca940b 0x492503c9eb0ec1 0x10ca092c44f058e)) (q (w 0xb0c48342c7897e 0x1ac2227c9f311ae 0x25c411549f38d22 0x71e0d681c70396) (w 0x1df20e5c2fd0d7d 0x1b744f74a09905e 0x28364d8877c9417 0x28461908a0f856a))))) (q (q (q (q (w 0x284e43c82c310c1 0x3ea50ac0e510c5 0x63c0b947218e42 0x28663b582b4942f) (w 0xa8a50dc28f0551 0x235a151c2ab0c76 0x20bc3fd42ab81ca 0x241a50fc7db143b)) (q (w 0x16ec35b4a2181ca 0x1c1638287269447 0x242a387c70f0e59 0x1f0c3cf472781ca) (w 0x1cb610b83750eae 0x1d62512c0db0035 0x46a3acc2170e12 0x208c4084a2781be))) (q (q (w 0x100420a4a298ec2 0x28b632385109457 0x267a517c2e50d65 0x13444ea4a318ce2) (w 0x13944f889a893ab 0x28ce0c7811a93e3 0x2852391c80d0e45 0x124c20a4a1581be)) (q (w 0x11fc2488388946b 0x28e64118760946f 0x24b6466892d0035 0x28ee46e82c31289) (w 0xc84504ca091059 0x28fe5038322947b 0x29060cd818f111d 0x1e04521c8151025)))) (q (q (q (w 0xc84523c67d148b 0x65424284f69493 0x29360cd811a9497 0x1f6a527c4bf086d) (w 0x294e3e88a51905e 0x1afa52ac2c311e1 0x294c2964a578d16 0x296e349846294b3)) (q (w 0x85a52ec48909e5 0x131427d47578eae 0xb0c4b34a5f832a 0x28744164a6191c2) (w 0x298e22b84f6943b 0xe22532c3c50c05 0x6a533c453073e 0x6a534c10501fe))) (q (q (w 0x3fc444c8811112 0x2232535c103020a 0x29ac459891313b6 0x29b6506831c93b7) (w 0x2722537c7631049 0x205441249c9946e 0x29be53786a4946f 0xa8a075c0eb1449)) (q (w 0x28960de8277147e 0x29c607180d70035 0xbf44aa86df12b5 0x29ce191831d04ee) (w 0xbf433982771421 0x1b64372895b12aa 0x29d60bd83229423 0x9dc2d387fd0c2d)))))) (q (q (q (q (q (w 0x1d844aa870b07c2 0x1a7c2e982a50c5a 0x159c332850712a6 0x44c0bc4a77837a) (w 0x614424888d0156 0x256a53cc17b0316 0x174435186df0d0a 0xa940da851d0b4a)) (q (w 0x1dfc38587611042 0x198c53b8a73129a 0x95453c8a1112b2 0x23e4147821904b2) (w 0xb0c16088df03e6 0xf1c1dd83c30d02 0x24dc4a9835b06ee 0x1640ed81af0662))) (q (q (w 0x29ce23286a49423 0x125a53bc345082d 0x10544e4834108aa 0x29a414f8659082e) (w 0xcc408780ff085a 0x1004219442d89ba 0x105c53384149393 0x1b1c34e4a6794e2)) (q (w 0x1b1e112822308b6 0x207a534c9d90d45 0x299c2194a719362 0x193c36b4a678802) (w 0x1a9253cc4d113aa 0x207c18e8a7b89c2 0xad43b5882f0efa 0x29f634282fd0ce6)))) (q (q (q (w 0xcc4160842d14cd 0xad253fc2250446 0xbf433986a514e2 0x29fc0f94a718d0a) (w 0x29fe0fb8059035e 0x105414f86ab0cb1 0x1004533810f01fe 0x7cc11182251503)) (q (w 0x29fc0fb81af0582 0xad253fc0590662 0x1df418e4a8385fa 0x28441a98a7e950b) (w 0x29fe29b853b0a72 0x19cc17e8a6d0569 0x299c540842c950f 0xb0c0f988e90446))) (q (q (w 0x1640d783310582 0x14ec29c8a1106a6 0x2082216ca7f0a6e 0x284618e89eb93d6) (w 0x10b629b842d0d01 0x299e3b088230e91 0x9dc2b082a503fe 0x20543c04a7f837a)) (q (w 0x117426a4a818e96 0x13560bc81710786 0x1aae32c86ab0829 0x1dd421487110f61) (w 0x1aac15c83f91513 0x3b408780fd053e 0x61426f888b09aa 0x76c0d784dd0692))))) (q (q (q (q (w 0x1aae21d841d0a72 0x2a2e19082fd1291 0xbf407684d51139 0x1dac15a82b905f6) (w 0x1aac545877d0e26 0x10ec20e81db09ba 0xbf45078a8a89ab 0x1bc426a894902f6)) (q (w 0x135621d81db09ba 0x147428d834503a9 0x17443318a7f1276 0x1352355c605128e) (w 0x14e40ed86ab0db2 0xddc12d82230582 0x96420e833106b6 0xb0c0f98219044a))) (q (q (w 0x10ec3408059035e 0x9dc3028537085a 0x1aae3318a7c89ab 0x1b7c3728949128e) (w 0x13544a14a0f851e 0x19e40ed828f141e 0x14dc33d86811476 0xb0447b842d0876)) (q (w 0x1962216c42d0876 0x29bc15244d58d36 0x283e33184710d37 0x1fc251dc189150d) (w 0x17944f6c37513da 0x29f609c815494df 0xc823d5c8150f55 0x1b3a545c1850602)))) (q (q (q (w 0x20543b74a8d8d22 0x1afc15a876f9066 0x1d5440686fc951f 0x9042e84a91800e) (w 0x8aa549c51b0a3e 0x20543a54a9585c6 0xb7616e8a948e97 0x2a5638588210d49)) (q (w 0x2a5e389876b0571 0xa9254cc3451525 0x19042874a9b851e 0x2a7e14782b4953b) (w 0xb9c1154aa18ce6 0x6f428842df85be 0x5cc16983129547 0x1c24383431382f2))) (q (q (w 0x1c263e687ae8e0f 0x1ebe2b081bd03fd 0x1962550c2fd1541 0x1a143524aa58d26) (w 0x6f42b38510954f 0x2aae40f86a49553 0xc72556ca110d49 0x2ac61538aaf940e)) (q (w 0x18ac1dd85c50711 0x18a2559c3310c62 0x274211dc6310476 0x8ec2e949d18cf2) (w 0x1a641154ab58c52 0x2ae64f586a2956f 0x1a8a55dc6630646 0x18243514abd8b5e))))))) (q (q (q (q (q (q (w 0x2b061478a86957f 0x1bf637f86fd000d 0x75237fc7131431 0xe4c35047138076) (w 0x2b0e1f188429433 0x1dd23a7c7110e9d 0x2b1615a87758e22 0x1da2563c1ed0455)) (q (w 0x2a4410b47698e22 0x1d563aa82169523 0x1432564c6470569 0x159c4b94acb8c82) (w 0x1e763ce8374959b 0xb6e17082db0455 0x2002567c9eb0d51 0x1b644bc48019006))) (q (q (w 0x1b7c4cc4ad192ee 0x1b944cd4ad38db2 0xac2569cad31342 0x4ac2314ad58ca2) (w 0x1eba56bc6970996 0x1c4440247af84ee 0x2a0a388c7870c2e 0x31414f4a838ce6)) (q (w 0x2b662e4851c818b 0x1a56dc6430d7d 0xc8a37bc6f90dee 0x200c3a646f98efe) (w 0x2ade2d18ab695bb 0x2b7e33c82fb0575 0xaca570c6910da1 0xae2159c2bb0c7e)))) (q (q (q (w 0x119420a42bb851e 0x11f41c44ae38196 0x100420b8415073e 0x147a572c33106b6) (w 0x18ec5564ae7868a 0x2ba63428a8705fa 0x80255dc2771575 0x2a7a575c1bd0ace)) (q (w 0x12642194a6d94da 0xcc41ad4aed81da 0x1a92578c05915df 0x2bd61538af38c86) (w 0x1c2e38587611042 0x106a394c81b0e51 0xc3436b4af7868a 0x20a43b38af495f3))) (q (q (w 0x1a405248298cc6 0x2bee417874695eb 0x9d442b4afd8ed6 0x2c0616188ee95ff) (w 0xa92581c2fb153d 0x169c3504aaf955e 0xb5c16a8658960b 0x10ac3638658960f)) (q (w 0x40c0b88179018a 0x1e457a41718446 0xbae16782ea8857 0xc8a363c69915f1) (w 0x200c4134af984ea 0x1ebc321874d0d46 0x1d362d3866314fe 0x5de0bb80fd026d))))) (q (q (q (q (w 0xbb6176821d05e1 0xaca178ca01054d 0x1a023d7c321141a 0x5c444e4b098a6e) (w 0xc6c19182fb02f6 0x2c2e1d0851c82e3 0x1d8415281b50a3e 0xd6c0b8877f1046)) (q (w 0x198c150833106ee 0x9dc14786e71342 0x1bac4cd82c311e2 0x2a4c389851c82e3) (w 0x25e40b887138ba2 0x86412d82590e9a 0x76c16181f311e2 0x26844ca8059035e))) (q (q (w 0xa84375899b0dce 0x10b44b585390a6e 0xcdc20d41719612 0x1904232850d161b) (w 0xf0c1dd84f4961f 0xb044854b11890e 0x14720b8c1711627 0x18f40da86a30b4a)) (q (w 0x1d844108a9f054a 0x1dfc41788230ed6 0x223c17d831b0efa 0x1c4c1bb835b14f2) (w 0x198c3a6828f12ba 0xcc40d781db11f6 0x7dc4b4896300b2 0x964160896504ee)))) (q (q (q (w 0x1640d781f30432 0x1b6429d85390a6e 0x1b8421686df03ee 0x105a1adcb0902e2) (w 0x19ec53045378802 0x2c240b886e1085a 0x20bc3e8417186b6 0x5ec18e435b8ed6)) (q (w 0x12bc18086be8a73 0x1c4e323850e8a77 0x1d36318839d0c55 0x1cb23b0c5d70d75) (w 0x18523b5c11f0242 0x20544194821943a 0x15e42818540943b 0x2c2625d843094f3))) (q (q (w 0x4da58ac4010869 0x13143694b178806 0x2c6e1e286009633 0x14b258ec23f02b1) (w 0xcc40754b1f8c8a 0x2c8625789a881d7 0x1eb415e86490851 0x190429442bd8ee2)) (q (w 0x3dc25782bc9647 0x20543ea42bd8616 0xd961b286148fab 0x1f7a416ca051059) (w 0x126427d4a05943a 0x1f8640187e0943b 0x13ea592c3e709f5 0x12ec27d4b27897e)))))) (q (q (q (q (q (w 0x2bec3ed4b2987ce 0x21e043876a8fb7 0x1f5a3b5c5a70d45 0xc420b47d79006) (w 0x204e51b881295f7 0x4a416c4a378d4a 0x2cae24286b685b3 0x552596c3370a21)) (q (w 0x156449e41298252 0x1442a04b2f8ade 0x2cce24c81789663 0x185a59ac0e5082d) (w 0x1b4259bc6a113ba 0x100459a4b398c9a 0x2cf61ce84fc9677 0x1a59fc3a90109))) (q (q (w 0x78c4c047078e0e 0x2d0e25e84369683 0x2d1628185770a81 0x2d1e4cd827910b1) (w 0x1b425a4c0f7112d 0x28243614b4b8baa 0x14aa5a6c5d7063e 0x12f42194b4f8a02)) (q (w 0x20dc384842896a3 0x12bc1808b4c8e13 0x2d4e2eb8610906f 0x2d5613b827510a5) (w 0x185a3c3c7890f0d 0x14042964b5787ca 0x2d6e33a834b16b3 0x2d7642b82791331)))) (q (q (q (w 0x10523efc8150fbd 0x126427b4815890a 0x2d86281853c96bf 0x269a39ac7890e69) (w 0x14543574a6994d2 0x2d9634286bc96c7 0x14ea518c66b1461 0x17cc55b453b8d0a)) (q (w 0x1b4a2f9c6d50da6 0xc0451e4b6785e6 0x15ac4a1453b8a76 0x27dc2f94b698ade) (w 0x226a4fbc5eb0d8e 0xc343694b6b81ee 0x75a5b6cab70456 0x26ea5b7c033047e))) (q (q (w 0xd404149bb879a 0x2dbe0d68b6e8107 0x1a7214fc1b1053d 0x167c301469d8b46) (w 0x17fe2cf85fe8c07 0x14121aec33106b9 0xcbc1a34505866a 0x7ce0d781f2868f)) (q (w 0xd7a0fac1af03e9 0x167c300435f8662 0x173e2ce85ce8c03 0x174a2e8c59d0ba1) (w 0x6b40eb45d38b3a 0x7560d681d483af 0x29920ecc1ad03b1 0xb540624a658b3e))))) (q (q (q (q (w 0x2c6e2cf8b1a818b 0x16da2dcc5950b71 0x16542da45b78b2a 0x7ae0d381ea8b6b) (w 0x179a1ffc32b07fd 0xc9c19e45e78b2e 0x17a62cb85e8867b 0x7122f2c5970bc9)) (q (w 0x197c50d41c5834a 0x10ae0cc842a9437 0x26f25adc54d16b5 0x199c35f4b718cde) (w 0x72e33981ca96e7 0x2b7a554c6651551 0x19cc15e4adf81ee 0x1c36339870c857b))) (q (q (w 0x2702559c21f1565 0x19cc54749c1870a 0x20de33a8836951f 0x14ea5a6c66f1699) (w 0x6944dc453b8ce2 0x1c0e38180069373 0x1a37dc6fb000d 0x1c6c05c40078e02)) (q (w 0x1c063a882168173 0x8d210bc753042d 0x1d7412942358eb6 0x1c6e3bb82c884a7) (w 0xb223a8c7790591 0x1e641ba42c98ef6 0x1d6e3cd83748ea7 0xdd23aec79f06e9)))) (q (q (q (w 0x1e8c1cb43758f42 0xee63d283b8872f 0x11421ffc7a707fd 0x202432544518f7a) (w 0x192e405864a8eef 0x1c6a398c82f0e61 0x20bc1dc471b905e 0x1d4641187508773)) (q (w 0x1dda1cbc823072d 0x200c38c47779046 0x8d640182348e33 0x1cca129c80304a5) (w 0x1f3405c47338f9a 0x1cbe3c4872e8173 0x1fba164c7890591 0x206c38047799036))) (q (q (w 0x1d4e40d87528e03 0x1bea39dc81d0e75 0x207410b46fb903a 0x1d6e40e875a842f) (w 0x1d0a39ec80d0e79 0x20343c64743901a 0x1e2640687b68ef7 0x1a3c6c7f50fc9)) (q (w 0x1f0c38a40078fea 0x1c5e3e187168e2b 0x1caa38fc7c30e3d 0x1f0c39b472b8f86) (w 0x1e3e3e1878e8e6f 0x1c0a3ccc7c30f75 0x1f0c3ae47038f86 0x1e6e492801a8ebb)))))))) (q (q (q (q (q (q (q (w 0x6a1bfc37f0035 0xcbc00d43338666 0x1e7e453801a865f 0x6a3d0c9230035) (w 0xcc400d4325864a 0xcd619a801a8663 0x6a1bcc3790035 0x236c00d4385870a)) (q (w 0x1e9648d801a8f47 0x6a3d3c90f0035 0x24d400d47b79262 0x1ef6494801a8f77) (w 0x6a3e1c9130035 0x245c00d47cd923e 0x1fbe47a801a8fcb 0xe2200dc8670035))) (q (q (w 0x22ac1c440198032 0x3e00783888feb 0x1fd200ac0150711 0x23143cd4389918a) (w 0x14160d985048f37 0x1e7a062c1b10189 0x230c3d041a38346 0xc9645483248f3f)) (q (w 0x1e8a19ac1b30669 0x22ec3d247a19142 0x1e9645787a68f47 0x1eea3d3c8d10f6d) (w 0x23243de47b791aa 0x1ef645987c28f77 0x1f923e1c8bf0f99 0x22943f747cd916e)))) (q (q (q (w 0x6e42f801a8fcb 0x29fa3f7c37b1381 0x3c19947f58cca 0x26fc2f88803802a) (w 0x16942904809880a 0x105c23286530d52 0x291c191480b8836 0x27445068318901b)) (q (w 0x28b4152481b85f6 0x1304401481d837a 0x100c2ce85c11012 0x121420a89cd080a) (w 0x20261808a489007 0x208e2b785651275 0x20be14982911521 0x199451c87d31039))) (q (q (w 0x5400c892c903b 0xa9242fc98d001e 0x20943b487d50e26 0x15842d386a31056) (w 0xada433c663037a 0x1daa453c2fb01ee 0x1dd415b476b8cc2 0xa3c1858b211072)) (q (w 0x18a2455c66b01ee 0x52462c5bd07da 0x1aca46dc4b70982 0x243e2e788f5848a) (w 0x106c489c3a10c9e 0x245e24289cd082a 0xa9a48dc30b13a1 0x247e147867d1452))))) (q (q (q (q (w 0x248e33e8a450639 0x38c3d049258602 0x169c5ab492981ae 0xd2c47f493184f6) (w 0xf6c1cb493591ee 0x16c4239833900e6 0x12b4253875c80e7 0x24142eb88fe872f)) (q (w 0x270652389a487b7 0x28a64a4856312f1 0x291e44885631115 0x29262ae85691275) (w 0x25da487c90f0d5d 0x13ca53fc65b0cba 0x2dd62608b5787ce 0x106c4f48405065d))) (q (q (w 0x2de617d888a96ef 0x2dee32e865f11f9 0x2df647b856311f9 0x2dfe4bb8563128d) (w 0x26d43548b0f0ed5 0x24c42d387fd0fa6 0x21c0b34b0f8cc2 0x21e0b3808902c6)) (q (w 0xbec14782f113a1 0x1d943eb850e8113 0x158443382a50c82 0x59e2d381bd0cca) (w 0x1062178c4930d6d 0x190c0b34b81866e 0x1e2c19e416790ce 0x143c2868753037e)))) (q (q (q (w 0x1a1c23683e107aa 0x1dac35486170c82 0x1e0c3e989b51002 0x19842b083230efe) (w 0x2a423c5c2770b4e 0x1b4a433c1df03ca 0x126c52b4b838d22 0xf541ee83748937)) (q (w 0x295e0f18b4e87ab 0xc8a14cc29905b1 0x165c30842d984ee 0x6940ff4b858b2a) (w 0x41c0644b87834e 0x1fb42dc4b898812 0xa5c15b45b98eba 0x15ac2b089749717))) (q (q (w 0x2e3e2688b82971b 0x131c42f4b919122 0x2e5602d82049727 0x2125cbc6950d65) (w 0x78c2964b998746 0xc2c25186c29737 0x126407689c4973b 0x2e7e3398431086a)) (q (w 0x3a624980e90829 0x217a5d0c3a50d65 0x10cc5d1c4cf0992 0x2e9e32182b4974b) (w 0xae25d4c0ed0865 0x543db4bab83c2 0x14a25d6c995001e 0x2b25d7c5010bae)))))) (q (q (q (q (q (w 0x143c45c407b80f6 0x58a5d8c1a50356 0x275c4e24bb38e6a 0x1f3c3e28775138b) (w 0x2ede2d3850c976b 0xc9c1968919125e 0x166c351898e9773 0x1a143b54bbb8b2a)) (q (w 0xe8c01a8346977b 0x2f062cd86a0977f 0x1a925e1c4cf086d 0x124442f4bc58d12) (w 0x41c084892c978f 0x1d4c3f385b69793 0x1c1c3c84bcb8b2a 0x1b6c5464791867a))) (q (q (w 0x2f3e323852c979b 0x8025e0c5951781 0x14b25e8c1a7034a 0x9245a74bd38092) (w 0x1f5c40b4bd58496 0x2f4e0238bd297af 0x2f664d084d11135 0x18c25edc2f30569)) (q (w 0x19443594bdd8bd6 0x1a345b946518562 0x191c2864bdf85ee 0x2d663348b5897c3) (w 0x1a8a5f1c5a50d5d 0xec1974acb9596 0x2f9e013820097cb 0x3c00c80150f45)))) (q (q (q (w 0x2fae3348b4e97d3 0x10da5f2c1ad17c9 0x1af25f6c3490932 0xe7c24b4bef8d1a) (w 0x17c45464bf1882e 0x2fd604880aa97e7 0x2fde3ae87ed0b69 0x1ef25fcc7f90bc9)) (q (w 0x254c00c800f002a 0x2ff6540820297f7 0x1e1c18e4bff8642 0x300e3c0831c9803) (w 0x1b06361863d0d81 0x1ad2361c3211412 0x28143604c058d2a 0x27164d889c4980f))) (q (q (w 0x295a5a0c5451681 0x1f6c1014c098cee 0x303632784129817 0x1afa607c48f10bd) (w 0xecc2964c1193ae 0x19dc280854f14ae 0xd2421b43b383c6 0xe7c1a34a5781da)) (q (w 0x36c609c415082e 0x284455340db8016 0x268260ac2fd1423 0xd1a60bc89b0946) (w 0x105c1cf8c19801e 0x193429f4c1b882a 0x15f436f85eb0d9e 0x1b3c326853c983b))))) (q (q (q (q (w 0x30742f5842d183f 0x1f8a60ec6df0afa 0x11c45564c218eea 0x2ae655c831c955b) (w 0xc6237fc6ff0e8d 0x645d64c239502 0x19cc35e4bad932a 0x32c2328a2a984b)) (q (w 0x2524268888a984f 0x30ae2be86809853 0x1b7c3404c2d8dbe 0x24cc2688886985f) (w 0x78c605852c9863 0x302e2a785010cee 0x2b32619c6d913e5 0x1b645c14acd8ada))) (q (q (w 0x30de2d38616986b 0x265261cc3bb07e9 0x30ee2cf85a30d9e 0x10e621c86530a81) (w 0x2e6a61ec3590869 0x543dd4c3f8cee 0xada620c9890032 0x2712621c77d1362)) (q (w 0xbec25189c58ce6 0x2ed63398bb4988b 0x2b3e2d78acf0645 0xcc40d88aa50711) (w 0xbf44e24aa5866a 0x14f412e81f2938b 0x1684282425d8a82 0x27143be8320988f)))) (q (q (q (w 0x78c3d74c4985fa 0x2ffa625c2fb0f5f 0x9842ff4c4d83c6 0x2e865d08c32989f) (w 0x1a72628c0ed0565 0x10241994c5388aa 0x315e34286ba98ab 0x274a55ac5f11569)) (q (w 0x1b0a62cc5c1091e 0x1b5a62dc4a30602 0xe841a34c5d8622 0xbe40f382b498bf) (w 0x7a415c4c618cee 0x2ac01580a898c7 0x319e1cc885e98cb 0x14fa634c4c70861))) (q (q (w 0x1ae429e817182e2 0x31b61e2835c98d7 0x10bc5774c6f8a6a 0x7aa638c0570786) (w 0xac0424c7381f2 0x26a015c0a90156 0x12e40ba817304be 0x1ddc4184c758702)) (q (w 0x31e62ff86d098ef 0x31ee41889b50ed5 0xc5618a8223062d 0x106a18bc6e90d5d) (w 0x16ec3574c7d890a 0x320628a890e98ff 0x4da641cc6f0d9d 0x1441ae4c85859e))))))) (q (q (q (q (q (q (w 0x322608182c6990f 0x2102598c04f1661 0x2a544184c8b87c6 0xf0c1ae4c8d8d0a) (w 0x1024647c4350866 0x324e2eb86c09923 0x325646e855711c9 0x147264bca1f0a5d)) (q (w 0x23aa64cc5bf039e 0x10b429f4c9b8ad2 0x140c28e442d8a7a 0x15e4281851a993b) (w 0x328633889a6993f 0x328e2bc85030859 0x19bc3b04ca591ca 0x14043308bb68ec3))) (q (q (w 0x329e2008412976f 0xad2654ca050d79 0x203a655c1a70352 0x140c32c4cad9362) (w 0x32c617e8932995f 0x32ce20980390829 0x32c627b86e11961 0x1c36257870d0851)) (q (w 0x105465ac0bd0649 0x115c22f8cb79966 0x32ee08a84f69973 0x2afe18d8abf0d79) (w 0x201c3bf8831103e 0xcb4195828f0eee 0x1c2265ec2fd0d0a 0xca407b8b21095e)))) (q (q (q (w 0x13da384c6790656 0x33063738cbf832a 0x243265ac0e31969 0x2f5c2864cc38882) (w 0x19742ae8bd78cfa 0x2432662c32d064e 0x2ea44884cc78ad2 0x2ea617d88a7056e)) (q (w 0x2a12662c5a71989 0x24cc34282fd100e 0x13d4279817b0dc6 0x2a16147832d0656) (w 0x1442664ccc31229 0x74c46c89190aca 0xb5415882bf036a 0xcb41938325026e))) (q (q (w 0x332e2f586ce85ab 0x30625d9cbb30f61 0x10044ea4ccd868a 0xa3c4038aaa999f) (w 0x32da555c32d0656 0x1fc4e14cb78802 0x66c0ca813299a3 0xcac194870c99a7)) (q (w 0x2ecc214470d81ee 0x24325d9c32b0652 0x335e4888cd5887e 0x130436a4cb7996e) (w 0xb4c66dc5f119b3 0x337609981350032 0xc9266fc485125d 0xf9c670c019001e))))) (q (q (q (q (w 0x3396490839b19c7 0x297c241848719b9 0x21266ec9210dc6 0x25418980a90432) (w 0x339e00580c10032 0x12646738c8505a9 0x1f5418d89a704ce 0x221c422878713ae)) (q (w 0x23cc415881f104a 0x1a940bd817f030e 0x196c3428a111556 0x120c243892f10ca) (w 0x19b42328921090a 0x339466e893305fa 0xb5665c8cc9196e 0x14840e681d30589))) (q (q (w 0x87420b85d10ca6 0x32e41928137068a 0x209621f89108fab 0x26d4553893316a2) (w 0x24342b4867d1022 0x24643ea80c70182 0x120c243892f198a 0x32dc232867b090a)) (q (w 0xb54493866d1992 0x1f5632d8cde85ab 0x32dc3ea8cb505a9 0xf040bc42d59992) (w 0x204433e4c8589f6 0x33763428777196f 0x219266fc24103a9 0xca45cd4ce5824e)))) (q (q (q (w 0xfb46714b9b865a 0x339e24986b499c7 0x33a605e80e70649 0xa9a672cce5110d) (w 0x134c0074ceb8ed2 0x88c1678b6d1742 0x22a409b8133043a 0x2db634886d91242)) (q (w 0x31f4261839d1999 0x64467484f709fa 0x1abc1678139026e 0x1214659864f0d66) (w 0x333619289210dce 0x127e07b849f1765 0x2444676c43b1219 0x38c2498a2b19df))) (q (q (w 0x33ce16188d899e3 0xc743bf87d31552 0x246448682b111e6 0xcb4193834517ca) (w 0x33ba67ac32501c6 0x33d420b8cf78802 0x624167893305fa 0x33c4432813716da)) (q (w 0xc94666891501c6 0xcb41938aa296db 0x24ac65c8b6c9547 0xb040624b6d85aa) (w 0x2db616a892b16da 0x1f62666c3e909f5 0x33d61548cf18ed2 0x33e621983c30869)))))) (q (q (q (q (q (w 0x6267dc4851229 0x304063892119f2 0x123c05e8a2a99fb 0x6246724cfd99fa) (w 0x33b467d4ce5830a 0x2f605e80c7082a 0x244224fc679093d 0x28aa05eccfd017a)) (q (w 0x33b448a4cfb891e 0x33fe3a4820499fb 0x2f665c80bd16d9 0x28aa5b6c39f082d) (w 0x1052680c40117e2 0x2fc420a4b6d96da 0x32d46808cee97e3 0x33c41524cb5922a))) (q (q (w 0xa3c680c1bd1552 0xb0c16088d911e6 0xd1448c890d0cc2 0xcb41938cf7082e) (w 0xb5449580bd125e 0x2b267bc32519d2 0x33dc65a4d03850e 0x33de48a8cb9017a)) (q (w 0x10ca682c3531359 0x24cc4888d07899a 0x339417d8a11093e 0x1194060811d0cc6) (w 0x23ca24fc0c7082a 0x6424f8ce58582 0x31c093888716da 0x248465a8ce919ee)))) (q (q (q (w 0x24bc16a892b1972 0x2e6a24fc915017a 0xc7265ac6770ab6 0x9d41904ce99886) (w 0x23cc0f18b0299ef 0x19dc16182c111b2 0x342e2ea85289a13 0x17ca671c92119c5)) (q (w 0x66c09a821d05a6 0x22a467184fb14be 0xb5c16986d2826b 0x343e24384f69a1b) (w 0x3222688c6850395 0x338c5424d138802 0x32f4555892708ca 0x19cc16088f30cc6))) (q (q (w 0x154c4864a858d0a 0x345e37086809a2b 0x3dc4e886791511 0x12f4443891105f6) (w 0x12641958329098a 0x1a1463b8d109a33 0x126468c89330ce6 0x198c147832d0656)) (q (w 0xc6c3418b669a37 0x1f8c3ee87870eee 0x243448e8cb50cee 0x59c48c86810af2) (w 0x1b8409a892704ee 0x198c68d8a851266 0xb0446c88f3051e 0x4d6196832b0586))))) (q (q (q (q (w 0x2dc4542ca050a51 0x2d9e19683290bae 0x347648c86611771 0x2f44978cb90269) (w 0x2f616a892b093e 0xca42eb8a850ec1 0x1a0209ac685065a 0x119427a42d58af2)) (q (w 0x185c350817b07a2 0x1e1c3fe88270642 0x2ee43ec87d30fae 0x24bc48c86610b4e) (w 0x2a163758680893f 0x33d25dcc4830835 0x10c2551caa3037a 0x15c2194cb98802))) (q (q (w 0x15e448e4cf58862 0x117426881389a3f 0x442008cf5160e 0x160c09a89269a43) (w 0x2c1c0ad8c471862 0x2db406f81370266 0xd641aa891d002a 0x33d421a849908ba)) (q (w 0x248449781050802 0x348e2a380bd0022 0x4dc19f8505160d 0x33ec24780df0826) (w 0x10d41ac8355002a 0x33d422e8011020a 0x248405e8d230802 0x2c1e1aa84368a0b)))) (q (q (q (w 0x122409980150212 0xc82691c011091a 0x33d2692c2fb030a 0x15545b34d278802) (w 0x1f8c0658cea9a53 0x243400a8cb516da 0x23cc1aa828f0cc6 0x248408282c1086a)) (q (w 0x349c22e8cf30802 0xbf4603852899d7 0x1b6449389330bae 0xcb419486810dca) (w 0x1b9468a89269a57 0x345624c8d2b0d02 0x24ba695c2fd16cd 0x2f46938ceb1a2a))) (q (q (w 0xf243004ceb8a0a 0x34562a0853d03e2 0x194c696c1050869 0x2a1468a4d2f86b2) (w 0x150402a8b43086e 0x16ec28e4b4386b2 0x150402a8b149a2b 0x33ac48e83591a5e)) (q (w 0x3482282c0bd0a0a 0x19cc48e89331a5e 0x141605e85050cee 0x1a042a38579093d) (w 0x211434182f304f6 0xfa449386cf0daa 0x122c00a83e70bee 0x64427b84fb091a))))))))) (q (q (q (q (q (q (q (q (w 0x34340088921026e 0x5a427b4ceb8dc2 0x33ac23084570da6 0x17e418841698dc2) (w 0x4e423086cf0da6 0x2f40088d0d02d2 0xbec5d941698dc2 0x118607b867902f6)) (q (w 0x211417d818302c5 0x1cd423084fd07de 0x122c07b84290f62 0x131446d88870266) (w 0x2484194849908ba 0x19e4008811d0656 0x244405e81690dc2 0x59c47941698a0a))) (q (q (w 0x118616182c111b2 0x33f239ac5cb03a9 0x5a6282891102d2 0x33945d9c6631979) (w 0x1bac4978927197b 0x19e467689150dce 0x1da41524ceb9266 0x34063328d0099db)) (q (w 0x16042bc88d91232 0xa3c19683270d02 0x13da686c2c111e6 0x34344864d218322) (w 0x1414488816919d6 0x1a142a98d2a82d3 0x1bac499892f124e 0x1472675c6e10dce)))) (q (q (q (w 0xb0c2c542ad855a 0x171c1678b2a9a1b 0x130c22e8015026e 0x3dc4438cc101be) (w 0x2e6c3f187750572 0x34342c388d903c6 0x19e467580111242 0x121416088f3051e)) (q (w 0x24744938553122a 0x247433c8ceb0d02 0x14543404cc1922a 0x245c695c9cd18fa) (w 0x19e448e8ceb1982 0xd1a660c915090a 0x31f4697c5bb0b82 0x1a02698c485139a))) (q (q (w 0x2a8c46c8d338b12 0x23cc48c854d0cca 0x4da551cd310196 0x2a8c51182cf029a) (w 0x121466087ef1a62 0x245467580090022 0xb04479828f0cf2 0xfb400a414d923a)) (q (w 0x13dc27e845d077a 0x334c08081789547 0x130c04b82d30022 0x121c00a8133026e) (w 0x4449084570906 0x154c09a4cc1922a 0x126426289271266 0x24840ca84f71546))))) (q (q (q (q (w 0xb4c63c41358cf2 0x4e426d822305ae 0x13f4551845d077a 0x24ca16bc01109ee) (w 0xb4c38483f70be6 0x117409884f3043a 0x66c0cf838106f6 0xb5c44388a919a6)) (q (w 0x5344978cc1026a 0x19e4008892119d6 0x4c6488891d122a 0x4d63678c4f0da5) (w 0x5363f187751505 0x175c69485310c86 0xbf40f1832d0652 0x2f4098890c85af))) (q (q (w 0x33ba098c1690a0a 0x3442098c1310a0a 0x198c1534169893a 0x37c51a4505851e) (w 0x24aa2f9c4010a63 0x1052384c1311986 0x24aa627c45f08ae 0x33060988c7999aa)) (q (w 0x4ca661c64f0d65 0x33d2099c45d097e 0x1ba45514cef8c9e 0x442f981329547) (w 0x14a450f89fc9a53 0x24cc42285d704f6 0x1b741e883ef124e 0x5427b84f51546)))) (q (q (q (w 0x24841948cd31a46 0x155c1aa8011065a 0x10dc4868359123a 0x18dc33e49fd820a) (w 0x2a8e33682fd16e2 0x23cc065865f123d 0x117c22b89e9189e 0x243448e855713fa)) (q (w 0x414694843706b2 0x19b405e8cc11222 0x1c2448a81311256 0x269450688a688af) (w 0x6540cd888710ca 0x33d463c891093fb 0x209222fc45d08be 0xa3c1534825820a))) (q (q (w 0x3306243841498f3 0x10dc0998d2381be 0xfb427a4d298802 0x37c24189270266) (w 0x46c00a855716ce 0xd640288355123a 0x24cc34282fd1a52 0x10fc488840116a2)) (q (w 0x44669866d1242 0x24bc22f890d104a 0x2f4098892b08ae 0x298a05ec709122a) (w 0x100466b413188ba 0x338a22bc9e90267 0x10044f4445d802a 0x1c2621f891108bf)))))) (q (q (q (q (q (w 0x2944412c80f0cf9 0xa6c20480c894c7 0x13ca06ac0ff01aa 0x101420a4b67897a) (w 0x338600a8ce099a7 0x11761f3892108b9 0x1a1454a4ce38736 0x34a649789331022)) (q (w 0x335a670c92119c1 0x335e23b8ce11652 0x10c2531c7d514c5 0x11dc2008ce106a6) (w 0x2474486843f1222 0x19b42748a631736 0x13a648c88d90aca 0x1ba43718d290cf9))) (q (q (w 0x119433684e919ae 0x246446c85650faa 0x13a615f84570906 0x12ec3eac105160d) (w 0x3546708345064a 0x244423b84831676 0x13a44868a63887e 0x174222bc0bd08ae)) (q (w 0x121438444e9848e 0x24645318708960f 0x24bc33680bd198a 0x115c493890d160e) (w 0x12d425d8ce088af 0x298e17e831a8e13 0x2c1e25b869708c5 0x335e1de83bf0da9)))) (q (q (q (w 0x26b407f8cf50661 0x243421f891116a2 0x202c260840d068a 0xa9434281b51266) (w 0x20443b489b50eee 0x247c33e80cb1032 0xa3c196832b1152 0x120c23b8ce10cbe)) (q (w 0x12144978cc51232 0x2c22662ccc70cda 0x247448883530802 0x33844868557087e) (w 0x3372663c48308ee 0x221a66ec32d0656 0x24cc3718a5f1382 0x33144938cc719ba))) (q (q (w 0x1214243892f10ca 0x331e32f828f0cda 0x249a555c6851555 0x331c23b8ce3198a) (w 0x3fc6598324998b 0x24442008437020a 0xef41dd890d087e 0x1df44d88ba8998f)) (q (w 0x6544328887134a 0x100425d84f50336 0xa3c336843f1222 0x23cc4868cc5198e) (w 0x3dc544891a9753 0x1a1463b89a89237 0x2a26336832d0656 0x31de32f866d123d))))) (q (q (q (q (w 0x32c19f89190ac6 0x24bc40a890d0826 0x221c4998ce11512 0x100425f84bd096a) (w 0xa3c24c8cd51222 0x2ea44798cc50cbe 0x193c3574a8988ae 0x331e1cc839d0826)) (q (w 0x331c670840314b5 0x32c3af82a694b7 0x118c3418415100e 0x197c196832b0806) (w 0x24642b1891e99ab 0x104c065833f121a 0x4cc32f866d082a 0x2ea45448cd519c2))) (q (q (w 0x115c479828f198a 0x32f2099c0bd0cda 0x24cc49789270ce6 0x115e37086e70dd6) (w 0x136a48fc48309e6 0x19cc5d94a89832a 0x24cc49789271753 0x2ece37086e70dd6)) (q (w 0x24bc26d811519f5 0x13f40ca8d1b1a32 0x120c16088f31766 0x24ac1bd8377123e) (w 0x9dc624491f8266 0x243465a891c9893 0x347c48c4cbd8afa 0x335633b8b9a998b)))) (q (q (q (w 0x33760cd848709f9 0xb04479828f1a01 0x24742bc890d1232 0x24ac196832719aa) (w 0x33cc2a38a510266 0xada66ac1331256 0x1a02671c28f05fa 0x3356099892b19aa)) (q (w 0x340609986811255 0x23cc5818a5f110d 0x78c5cd87e30eea 0x34042a382c10cee) (w 0x24cc67981331256 0x24aa5cdc1331256 0x236268cc1330586 0x19dc5cd8d1905ae))) (q (q (w 0x9ec1f286149737 0x347e5548ce49a37 0x1604486891911b2 0x34045cd891d0af2) (w 0xcb41938cd50fa2 0x221a5cdc1331256 0x12e466ac9331236 0x12641958329096e)) (q (w 0x130c2608cd49a03 0xcac1948d0119c2 0x339438489110932 0x198c5554cd58cee) (w 0x1214617892f1266 0x19dc099892b08ca 0x294c5544ce591e6 0x243448c88d9196a))))))) (q (q (q (q (q (q (w 0x23cc67285830b12 0xc9c66a84f30582 0x249c615891d065a 0x4cc495891f1736) (w 0x294e12285d0923f 0x247a5cdc47708c5 0x115e099892b08ae 0x13da48fc40719e9)) (q (w 0x23cc1478bb313fa 0x19e423b840313d2 0x4cc495891f1222 0x2ece06b832493fb) (w 0x11dc2018cb3082a 0x151448e49fd93fa 0x29441018cb503b6 0xdcc3cb87930e9e))) (q (q (w 0x21142b6827900c2 0xefc1dd8927121a 0x27f4670845d07d2 0x115c1e883270652) (w 0x247453c8d1c93fb 0x29441018cb503b6 0x1e543c9874f0fa6 0x9e403083730f2e)) (q (w 0x249c48688450ada 0x338422e83e90776 0x1a7c1e883270652 0x19343298b9a99ab) (w 0x115c66a80bd13fa 0x243a4fec1331256 0x247453c85450c9a 0x29441018cb503b6)))) (q (q (q (w 0xdcc3cb87930e9e 0x2434422827900c2 0xfa41df83bb124e 0xc9c1948ce108ba) (w 0x296a13cc6e707a2 0x151c24282790702 0x1b9c22b80bd0d02 0x4cc49589fd125e)) (q (w 0x221c185870c817b 0x19e425b84b91266 0x1c241de891119c2 0x34ca05ec457017a) (w 0x346446c42798dd6 0xe6c66340bd817a 0x117468e892e88bb 0x294465a891d193e))) (q (q (w 0xdcc3ca87930fa6 0x346446c856d00c2 0x4cc49583270652 0x24341ce839907a2) (w 0xfbc42283ed124e 0x127a384c457017a 0x247464f89190abe 0x19cc342827b19d6)) (q (w 0x13ac499892f1962 0x1c2437086e709e2 0xfbc4868927108a 0xe6c1cc83ed073a) (w 0x4cc4958457017a 0x32d45548cc4817b 0xb0c16088d911e6 0x1f843eb832d064e))))) (q (q (q (q (w 0xb5c6184133921a 0x244420084331a12 0x78c15c80ed0876 0x243409987710cee) (w 0x23cc14780bd122a 0x199415244578582 0x15e448c849f837a 0x23cc1478457123a)) (q (w 0x33cc09987650582 0x115e21d89108267 0x1a02275c0bd19f9 0x9dc30a41338266) (w 0x1c26179817489e3 0xb5a386ca510a59 0x38c5d942d78ce6 0x2e7c1a9835915ca))) (q (q (w 0xc743be89b113ae 0x24842f988650312 0x244420080bd122a 0x1b6449982fd09d6) (w 0xb5c67947938266 0x1b644998793123a 0x26c468442d78266 0x61417d831d0efa)) (q (w 0x244448a8ccf110e 0x2f416b86f109d6 0x2a623c9c1330c0a 0x30c19280e316da) (w 0x1b142198cf5195e 0x24642818ca30d96 0x2474378867f08c2 0x100416b892f0f26)))) (q (q (q (w 0x181405e89151242 0x4ce27589110266 0x1b7c49986731555 0x1f743e98d1e85af) (w 0x2364196890d197a 0x249c2c189190b12 0x2722192c3270266 0x37c51543278206)) (q (w 0x1194238886508c3 0xb04479866305ae 0x1b9449780bd122a 0x245422b8133124e) (w 0xc94340890d017a 0xb5e2fa862a8267 0xc72192c1f70b19 0x2f466444578312))) (q (q (w 0x29da05ec1331256 0xd74218413381c6 0x1b1607682b889d7 0x146a3c9c4070865) (w 0x194c3cac51f19be 0x16ec36d86ae908b 0x93c2f348878d22 0x24662008b508bcf)) (q (w 0x104a48ec4830825 0x1b744e94927890a 0x1b3a52dc48513fb 0x13045f94a77897a) (w 0x2b9611f81d49557 0x2ad2064c12d0191 0x4b6371837707ce 0x315214cc30d0531)))))) (q (q (q (q (q (w 0x2ad621b843306b2 0xae417a80b11521 0xdd2548c2b518c2 0x7525cdc3950892) (w 0x146c11e8b9f8076 0x288c357864d0a3a 0x20f25d9c6e50b76 0xada5f9c18b030a)) (q (w 0x3012618c63b0c6a 0x4da602c22b05be 0x1b7458c42d385a6 0x15a44bf4c558c9e) (w 0xb2c1154cb18aae 0x1acc3578245196b 0x26240078c40997b 0x9c3838b9a9883))) (q (q (w 0xa9435282a70d46 0x20be41782a69737 0x28ca634c40718d1 0xb4c0b94cc58202) (w 0x3e45d581c4998f 0x1d5c3aa87030e7a 0x335611986a89993 0x337e13183cd0bfd)) (q (w 0x26d451c8cd50549 0x14b43ed8b8699ab 0x22f4463834b04ee 0x69c2a385790b06) (w 0x6a41524ce18356 0x10ec4564ce5834a 0x12744e488b099d7 0x69c17e8a8f0932)))) (q (q (q (w 0x46a679c6850352 0x7f4190805b02f6 0x1dc44d88add0efa 0x227c13b8a8305fa) (w 0x6940d481a70586 0x20fc037889e99fb 0x33f2680c27b04ee 0x233c37288c70196)) (q (w 0x28fc6724cf399e6 0x7f45338ce4947f 0xb0c451889f0cc6 0x7f60d281a70582) (w 0x1b7c463805b1a02 0x33cc46986d9119e 0x228c3318a3e9a03 0x28fe08d817b0582))) (q (q (w 0x9dc684c2c3113d 0x231c4678d01147e 0x33cc46986df0db2 0x33f44694a3f8196) (w 0x22d437586e1118e 0xc6a51fc0cb147e 0x198c6724cf38efa 0x33f616088a299cb)) (q (w 0x22d437388cf19ca 0xae43b68a3919d6 0x69c08188b10cf2 0x3122675c0ed0352) (w 0x22d446384a3030a 0x1b6437386e511a6 0x1db451c8ce5119e 0xb0c44f82fb0566))))) (q (q (q (q (w 0x3b4675887f034e 0x1df251fca3f19fa 0xd2c296470d8e1a 0x31260d581a70cea) (w 0x248a675c43f1159 0x11044564cfd82fe 0x33ae67588ca9a03 0x2aa68cc17f0639)) (q (w 0x2a0a68ec3f3033e 0x9dc5c34d1f95fa 0x22b2698c56b1a53 0x34de44f8d358ade) (w 0x22b269cc48508bd 0x12143574c499892 0x34f6656867c9a77 0x22b269fc5631159))) (q (q (w 0x34c26a0c8c70ad2 0x1b7446388d31a3e 0x347e0d481a70dd2 0x234c43f84c51495) (w 0x1d1c4d88a8315be 0x68a6a1c1a9034e 0x68e00780150032 0x13f41e583a708a6)) (q (w 0xfcc68e80ad09f6 0x99c13a883f033e 0x2f445c388c700b6 0x347c4608d431a62) (w 0xafc465889f1a6a 0xe9e69c88b10582 0x2f462be8c491179 0x175c1798ae111a5)))) (q (q (q (w 0x31262958cab0baa 0x232c1d38d011169 0x34a444f43a78582 0x340416088ca9a3f) (w 0x301c2954d01916a 0x34c62d28c9c980f 0x33aa69aca510a55 0x155c4564d438582)) (q (w 0x350c68988b09a8b 0x121c4f44d019a02 0xafc69b4d438802 0x32ac4d8880f0cfa) (w 0x19b4680887f05f6 0x233c16088cb0cb6 0x19b433e43a7874e 0x34061e28aee9957))) (q (q (w 0x28e46724d378a7e 0x231a6a3c3a71146 0x162445c8bb10b4e 0x228c33185470b0e) (w 0x33944514bb1874e 0x151c5e84d49874e 0x62442e4bd1985e 0x46c37080df116a)) (q (w 0x151c0bd805b0d02 0x9dc694832303fa 0xb0c44f8bd1118e 0x228c55088d319d6) (w 0x1f743a4877f074e 0x351c3b682b901da 0x19f20fec1a9034e 0x17ac635456b8ad6)))))))) (q (q (q (q (q (q (q (w 0x352e55088d29a53 0x35361d482470b9d 0x1a02670cce11159 0x7f44678d4f8dce) (w 0x2c360658b0c9aa3 0x2a3c51c86370551 0x69c54182fd0eda 0xe9c45181a50352)) (q (w 0x1b64469849d147e 0x22d40fe88cf0d02 0x33b20fecce11aa2 0xe9c45181a50352) (w 0x26c45e88d4a99c3 0xa943fa875f118e 0xb0c44f81a9034e 0x19940d28ce10fc6))) (q (q (w 0x22e25e8c3a71146 0xb0c44f8bd103fa 0x330c40a41fd99d6 0xef427e4bd1890a) (w 0x3386180831c9987 0x34a20fec67903f9 0x11942304ceb8afa 0x20ac42e8aa71a53)) (q (w 0x33943428769141e 0x233c45a88d30cc6 0x6a437286eb0dbe 0x228c0fe88b1034a) (w 0x19dc2964ce5874e 0x1f5c100851106c2 0x1d7c3b28a5115ba 0x19940d581a5034e)))) (q (q (q (w 0x199415283a71146 0x15f445c88ad117a 0x339434085470b06 0xe9c45181a50352) (w 0x32c20b4ce59a12 0x15b44564d09866e 0x18d451f8c489a97 0x15e415282a3117a)) (q (w 0x22e44d88a510eca 0x2e1c3fa874715ba 0x69c161889f04ee 0x228c0d581a50352) (w 0x151c67288c7074e 0x31266a488ce9173 0x2ec468f4d519172 0x1d246a887650fae))) (q (q (w 0x151c67288c71a8e 0xa8a45cc8b9119e 0x2ec61d388a3034a 0x1d9456e8d4b170d) (w 0x28fc44f82771762 0x231c45c86810586 0x23040d1489f99ca 0x3b433682b88347)) (q (w 0x227c46581a9034e 0x227c22088ca9173 0x232c32f8caa9183 0x20641d388a3113e) (w 0x28fe44f88cb0ad2 0x232c32f81a50549 0x6a41d388a3113e 0x22b451f8769170f))))) (q (q (q (q (w 0xefc30148c7918e 0x217251fc62b0c66 0x115c42e4bb18be6 0x7f445884010a62) (w 0x21fc1f98b2690bb 0x5ec0c3817f107e 0x2ec40fe88b1063a 0x28e43bf885d116a)) (q (w 0x231c0fe88b1170e 0x217624786ae907f 0x133426381a30b82 0x68e0fe88b10d22) (w 0x231c0d182fd11a5 0x7f445889c9107e 0x69451c82a48347 0x228c44f88cb0cbe))) (q (q (w 0x22e43b681a9074e 0xfb431941a38346 0xfcc27d483f8b82 0x100440a487f833e) (w 0x22b25c3c0cb118f 0x68c46748ad9182 0x19a46a2867c8347 0x20441d388a30cbe)) (q (w 0x227c4658d491472 0x34fc2da48c18346 0xe5422583ff0fd6 0x2a9c33e86a3100e) (w 0x140d486670d0a 0x197c0fe82130356 0x1d7c1d388a30c0a 0x1da44158a391022)))) (q (q (q (w 0x68c44f88cb1a92 0x26fc45c8b50800b 0x1446984bd0bd6 0x7f445888c1117a) (w 0x68c6a4875f1362 0x2fc2002c8ad116a 0x350433e41ab81c6 0x141d388a30cbe)) (q (w 0x232a002c89f1196 0x3522109c89f0cda 0x84c00288190ed2 0x22b445a40058346) (w 0x6a43af82a48347 0xe9c451865f034a 0x2a0a0d2c89f1196 0x6a40d381a51362))) (q (q (w 0x1436e8c48834b 0x3b454b875e800b 0x10040d18b51000a 0x69c0d288d30cda) (w 0x232c0fe88b10352 0xea42744005913e 0x6963718b748347 0x2faa0d3c54b16b1)) (q (w 0x100468341a98a96 0x84e23e87ee83fb 0x2eba1d3c6731739 0x19e445343ff8a92) (w 0x13a60bf881a8897 0x32423f5c55f1261 0x1a445d047ef8022 0x4b61c1812c9037)))))) (q (q (q (q (q (w 0x2dda401c6e31005 0x16542dc489f81ca 0x228e0c48aac8b73 0x2a8a453c18518b5) (w 0x199c49248ad8aa2 0x22d633689c09163 0x2b2a404c6671011 0x9cc56748b98cc2)) (q (w 0x23062a78c08917b 0x36a1ffc66f07fd 0x1b6440d40db880a 0x232e2c18bb29037) (w 0x233e2ac856512d9 0x1442469c66f180d 0x249628081bd0cca 0x173a498cb2f1929))) (q (q (w 0x35340ac49c18752 0x2a8e1478cec952f 0x2f5412886ff03fd 0x23040f186770a9e) (w 0x2f4c058870284a3 0xaa428882b90052 0x1d1c51c87d31362 0x2f414786650e92)) (q (w 0x153c0de86770a02 0xcf237fc00503c6 0x143c01283610726 0x80455187d90a22) (w 0x19943ab878f0dfe 0x19dc0f1854f0a5a 0x6f414782510a02 0x94600288c10b2e)))) (q (q (q (w 0xff634783fd0c95 0xe4c3ce877b0679 0xcf41fe8790867b 0xd841c9823104a2) (w 0x2a8c3ec85110a1e 0x165c1d980bd0cca 0x80402181ff1182 0x19dc0f1854f0a5a)) (q (w 0xaa2021c0050a02 0x1b74546433d8386 0x2c0c8813886c3 0x2dbc0eb815702b2) (w 0x1a4c2408a2e8273 0x75e1d086b682af 0x19941548cf10a21 0xece564852a8727))) (q (q (w 0xff601d8517068d 0x2fa2240c34b0a51 0xb8c35b451792e2 0x12f443f464b8b86) (w 0x41407f87b68d1f 0x1dee2b288f08dff 0x19e45ad8c210571 0x3c414b82b88f1f)) (q (w 0x2ab612785e88f23 0x29244b985631285 0x19b433c89569593 0x2b3e54e876a9597) (w 0x252c5acc43f1271 0x10f4220893696eb 0x1aae14786aa96ef 0x2a325ceccc309ed))))) (q (q (q (q (w 0x123435a4ba18db2 0xfb424584f8975f 0x2ece621831a9763 0x2f5617e8673051e) (w 0x55412f82431969 0x5560ba8a1702a6 0xadc15a804701f5 0x15402c843684bf)) (q (w 0x1340288436942f 0x279e4f3867c97d3 0x2c25f81071569 0x20843604beb802e) (w 0x1a2c25286ba9043 0x1294255872c8d77 0x1e1c18d4c07800a 0x3a621c82b1813))) (q (q (w 0x1a02624c3ef07d2 0x144334c5b8dca 0x1bde00286f690cf 0x1bea003c005000d) (w 0x1438346fb800a 0x1bf600286fc8e0f 0x1d5a381c0050e05 0x140434757800a)) (q (w 0x1d660028758810f 0x1c023aac0050ea9 0x1410b4701800a 0x1cb6002872c842f) (w 0x20ba548c0051521 0x145cd482f800a 0x160028cc89737 0x21da56dc63f15b5)))) (q (q (q (w 0x17cc4384c918be6 0x185c1ca872c992b 0x25d41f081c109ca 0x17744c0857b128a) (w 0x151c2cb8b4d0bbe 0x1e143e587831002 0xe542724b4d863e 0x1cb419c83d70a1a)) (q (w 0x25d42f085e30382 0x15fc2c28981128a 0x1f4c3e58b4d132e 0x165c18f877f0f0a) (w 0x61455843398a8e 0x128c35f863715b6 0x28ac4ab4b4d8602 0xf8c272843b08ca))) (q (q (w 0xf8e0378855128a 0x13940d084651809 0x14741ef81b30236 0xa1c13e85bb10aa) (w 0x1784107899706ea 0x7ac19c89750bae 0x1d14116822f0382 0x1bf438187070eaa)) (q (w 0x2c407981db049e 0xf8c4e28aa101da 0x13740ad898d133a 0x126c4d386c10b2e) (w 0x1afc34686410c6e 0x6d40fb80cb0946 0x1f2c3be89b1004e 0xc045a6831d0f0a))))))) (q (q (q (q (q (q (w 0x7aa0d0c0bd030a 0x149c19cc7030e8a 0x2a8405880f3049e 0x19f44d884a3138a) (w 0x1b0405e81a107bf 0x7dc25186bf0c6e 0x1e04521877d004e 0x6141808b4d063a)) (q (w 0x59402287068343 0x33c0a080cd02c6 0x58c022816487c7 0x6843b182a48e8b) (w 0x128c56d86bf0c6e 0xc040c28c030602 0x1d8e22984d88343 0x272420a84350786))) (q (q (w 0x2f41ef88ec9807 0x301621d894487bf 0x271405880f31371 0x2f41ef81bd036e) (w 0x18dc360859715b6 0xc0425186bf0d1a 0x1e04521877d1362 0x1dfc51c82a5004e)) (q (w 0x2b6c0c281a1063a 0xc0425186bf0c6e 0x1c0c3ab41a1969a 0x15d43c687b887bf) (w 0x1e243ce4575888a 0x32d61f083dd088a 0x32961618ca511c5 0x58a661c6e51a65)))) (q (q (q (w 0x1c72059c0b10166 0x48e06881230e52 0x58e0e285710405 0x15c60de85730a19) (w 0x112a2b9c3b702c9 0x1ca618084a315b6 0x5041f1857306e9 0x32921f1c59708de)) (q (w 0x92c5e58bff0a1a 0x2f4c02385e50422 0x1e743ad86fd0fe2 0xdbc1eb836906e2) (w 0xf8c27283b1196a 0x1ecc0688729088a 0x18dc2cb85d50e3a 0x1afc013867b0c82))) (q (q (w 0x2cc36089a70936 0xda618084a3030a 0x178c125857102c5 0x15d45e941638422) (w 0x1d542f281c1036e 0x1e2439d878d02c6 0xe3422287b50f72 0x32d43a9838f07ae)) (q (w 0x48c0a084e50762 0x11c020804502ca 0xda43bc86f701ea 0x190431b8597188a) (w 0x2cc52880270cf6 0x126c39889b1030a 0x128c35f868d0d82 0x1d2c3e580bd0602))))) (q (q (q (q (w 0x1dfc3c087850fa6 0xc040c2831d0efa 0x61455781a1169a 0x128c35f863715b6) (w 0xd3c29640b38602 0x179437e87f281eb 0x58e0658a2a8247 0x6864a681bd11bd)) (q (w 0x20e2059c6730165 0x61418080b31802 0x90411b862c8167 0x714381873e86d3) (w 0xe361f0861486df 0x6400780150f99 0x191c29543d792c6 0x75e1cf81d687c7))) (q (q (w 0x2612154c1bd0551 0x562222c6670cd2 0x2b1a122c247048a 0x31c58b4571835e) (w 0x1d4c3df8474818f 0x2ad41ae843688eb 0xa9c013836e8ae7 0x88c174436f854a)) (q (w 0xd642a045758432 0x92c2f2472983de 0xadc50689a48e77 0x11044a0475385f6) (w 0x2bba3c4c98d0ef3 0x15dc29f478d80a2 0x14fc02c853c8f67 0x1efe2d0859f0f73)))) (q (q (q (w 0x80a3f9cd3d056d 0x10fc4a04ac795fa 0x2a7a58bc98d15fb 0x1a144de4b4d83c6) (w 0xdf422083d6937b 0x19f21bec3870706 0x13aa1c3c685146e 0x1cb251bcd270802)) (q (w 0x167469d4bcb8b5e 0x2bf44a94c018b46 0x31160f1820295fb 0x6f43a48a391535) (w 0x299c1524ca583fe 0x6f41478cb5840a 0x1a143504cc98cca 0x33b60da851c99cb))) (q (q (w 0x2e7e28e8b9f0a35 0x341e2d0859d043e 0x148268fc0cb18ed 0x344c4b14d33868a) (w 0x202269dc9410882 0x197443a8d3f82fe 0x1a3c4b88487132a 0x1894313857709fa)) (q (w 0x87c144828b033e 0x8342a38267044a 0x258c2008c89112a 0x250421f844112a6) (w 0x81e103853e8c4f 0x7cc2d0859f0c4e 0x167c313853f0f7e 0x189e4c685a1044a)))))) (q (q (q (q (q (w 0x16842cf8581040d 0xfcc31442078c4e 0x15f421689630dd6 0x189c10382890516) (w 0x1674112859f043e 0x71c28e42078b42 0x1674114822512e2 0x2b6c15a41c78b42)) (q (w 0x2064407877513ae 0x1efe20089268c4f 0x350624284011965 0x35164ca84d10dad) (w 0x167c2d184bd0dad 0x109e21382b29a8f 0xbec17e8d451129 0xc6c2cf85a305e6))) (q (q (w 0x155c4a04d4584ce 0x20643c38d449a93 0x25f43348d490cfa 0xafc481865f040e) (w 0x168c53b4afd95fa 0x124c1744a778b3e 0x2bf4161898c9a8b 0x352e503831a95fb)) (q (w 0x32926a6c2c11a0d 0x153c0f181bd0cca 0x32941608902994b 0x23a46a689711aa3) (w 0x2bf4133820712fa 0x78c5e78a829a9b 0x294440c87750cde 0x31141b38d53901e)))) (q (q (q (w 0x20643a782671282 0x1ba44c8865b0cfa 0x167414483f30c52 0x89410f828b0b3e) (w 0x19bc474855912c6 0x263457e820712fa 0x1bec39043679a9a 0x26343bc83668e43)) (q (w 0x1b8c31443679a9a 0xdf42ce859f07e6 0xa241458367132a 0x2504112821f15fa) (w 0x134421d895286fb 0x353611482250622 0x26541be8c2f1319 0x87c57e828b06ce))) (q (q (w 0x35343684367844a 0x25042cf85a30d9e 0x2bf632e867c86fb 0x87c112820d0515) (w 0xd9c1be86258c4a 0x353639e875486fb 0xad2312c62506cd 0x13141884bcf979e)) (q (w 0x258c31286d10d9e 0x8942cf85a306fa 0x99c6a8437d8452 0x25c4474820712fa) (w 0x89410f828b0b06 0x18961b3820d06ce 0x272425f89630f12 0x18ec31b8a8e8f13))))) (q (q (q (q (w 0x1e226a8c6270cfa 0x1e1c53147898206 0x99c6abc8191aab 0x23a26acc37d132a) (w 0x22b40f189890b0a 0x1df44d889d71506 0x3a443a817f0642 0x264448189710802)) (q (w 0x18ec32d865f0cba 0x151c1338d590cfa 0x81c4be866f06ce 0x26341be899505fa) (w 0x1e2444a40e98c4a 0x321c08d40e981d2 0x189458b4207886a 0x109a074c0e912a6))) (q (q (w 0x20646a986270eea 0xd9e0f182fd0cde 0x8a411283111a8d 0x1d643fc437d999e) (w 0x18962ed872c884f 0x189e4d8827719e5 0x240c683816712e1 0x1a14351478991d2)) (q (w 0x9dc652897090eb 0xb044748d071206 0x25f437289890586 0x1a043738963085a) (w 0x2652643c5a10b3e 0x78c4c486ab0dbe 0xb0447489030f12 0x167c216897d0586)))) (q (w 0x321c4c886810b42 0x3296058836e8f13 0xa3c5a682a7056e 0x2a8455e876b03d2) (w 0x1da43ba86850cc6 0x26f441889b51072 0xd4785fa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317910111549298036120025332288463987451904540676),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,515044718053547161499015979150),(33,7261835529744121292993717613133828),(57,126035128835749417312296977),(61,62871706577752443080212613),(65,108313439240333),(67,3189150858733424164177580376726053472253952017),(68,522465389087809556),(89,69825498357791),(92,129660319644891343849947155),(94,67),(98,12081062043),(99,116010960257179),(100,66196437058138960729112723),(106,118209647952019),(109,15302303891),(116,1925297),(117,896315842521899142),(122,886400735277397600362601693191),(145,2271904729128194831414527776571396),(146,1270082716897075218),(148,66497856896837421320347796),(150,77078319244940828349309135),(152,1153045214363123867),(153,15369650309),(154,77380661420845722727334094),(156,310374907631947240924395466014091417723028),(165,837758051981418645),(166,197370860421158),(170,38884422116383384638206448489983033492),(171,1153060607526084765),(177,14765711381),(179,563012082606710825),(180,1720444885033295959),(184,75264413966151874183225470),(187,4503234731298638601069813579309198),(208,8412679160296561352741),(209,138554573168781),(210,1148550411231920335),(211,13208413748962578186278),(212,13208413752811003355174),(213,9298167939327006572677),(226,10773348923201055662084),(227,1058473467928977508),(229,210015244730462),(234,810742502202318980),(235,1153060606586691772),(236,1026919682362613892),(245,10847144907794660253702),(249,95668787273862),(250,126455515504774),(254,140202162643094),(259,69521167673662054836912276),(265,140754468872411),(267,1769972931565568044),(282,15680218877804174147596),(285,9445818464106941382829),(290,8744747577974843482260),(296,108202661339683947062591529),(297,128452426897000134244352014),(302,8560329705973257404550),(303,767606849055217932216723292178),(316,136905372737705),(332,77078245219249011094184093),(335,102266662445202),(337,169328347742228),(340,93091568209844249846685716),(341,92368976379944),(342,8707908163813707849909),(345,170428463366166),(349,1396180759227973654),(350,15643410979491829563423),(355,1013428127752511638),(356,15975429841075831193626),(361,981889732597473426),(362,140754200355045),(363,77380144848956864486310063),(364,175929444081696),(365,8633927506343123763357),(366,9335106447525834768546),(367,9335106447525364908189),(373,1135011022027194523),(374,138551150149788),(376,1153060608666992797),(393,76774980683611986398986382),(394,17047216286),(395,9335178533710866424028),(402,1117020816129425449),(403,14899929247),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(412,252559716987521837668862312452),(414,93091568209844249846513669),(419,125358017388676),(429,2924855),(430,126457663250566),(431,126458200121478),(432,1148557009174143198),(434,911158025127196106314228301833),(435,13909417045911195541545),(436,8892402627796626940069),(439,51177630844841241789245522049671249926),(442,15053020595190753755202),(444,923326993851793540),(446,140203504967895),(447,932334193106534532),(450,986377388634980484),(451,38388007003783337568174172),(452,119860593524899),(454,111225344864159682557190192),(457,257522057164172478927826354196),(459,122407650373614628820762655),(467,1720444884026662943),(473,886458764233279465124794974246),(476,124825649582289029129879566),(490,123314603042287727034376258),(491,1008926177124515936),(493,8855473082259450224692),(495,262463237744553761983627837444),(497,108203214782563847118413862),(510,128106796458149),(511,13208440776058035019846),(531,1652879341253935148),(533,936835043887792261),(534,9187550532977523703905),(540,70126220933327874010955926),(546,139653412757623),(549,170430141186079),(551,8053489704),(552,130568489947322884614144026),(555,175928370511901),(558,140754468610253),(559,14765711541),(560,14765711517),(570,262472305979671133941301526556),(576,886400735498763035597200875593),(589,14093884494344469831742),(591,1387164214124494889),(618,1017933926403367090),(628,391842307860848669),(629,8486502191235264528518),(632,13577312605488242360361),(642,169333179719700),(651,1026940575633997924),(664,16980263069),(667,14430011540),(668,21476155454),(669,4686035992507624718367),(693,13872496543863466237993),(696,8634116660276118233255),(697,67103316016394208050987140),(698,103915929854108),(730,13429734148748914294828),(731,13429788193594314162220),(732,307042076661112988414421516332),(743,1080994217999302828),(744,1135039063399170220),(745,1135037413527748780),(754,13503521126143398363182),(755,13503584177088541343783),(756,13503584176538181550126),(761,16980304029),(767,1080995317645164718),(768,1144046262788145326),(769,1144045712428351662),(786,18777597050402363529304283675741339692),(787,170981641928745),(805,9445872508950931742893),(808,77380587498732848476881044),(839,9445881516150522306705),(845,37783433390979284707196964),(846,1144052860663316666),(853,572025878662783014),(861,14093884494345342246999),(864,1720444884026638398),(865,4685968442362444513312),(866,1396198905532006438),(867,1148548761762881695),(891,1751936540138848260),(892,27917680672),(893,1769950938648330244),(894,1787965337157812228),(895,1144032512986611838),(896,1751958533056086060),(897,1823994134176776196),(898,3318039),(899,1842008532686258180),(900,8191075032088930598975),(901,15385147571205036220436),(902,97020650924106379396956198),(903,3514653),(904,11843318661460032880688),(905,107598678076773038303895588),(906,3318029),(907,3318031),(908,3481873),(909,15237560078127449128986),(911,3318037),(912,25994340227052891329839108),(913,3252503),(915,139647976980532),(916,8560329705974398263431),(917,3318043),(918,262470492037476332793191841836),(919,3547421),(920,3383583),(921,3514655),(922,71637304344289428509073540),(923,3318049),(925,13503521126143398363185),(926,3252517),(929,3252519),(930,86441664369572614550798343),(933,3449129),(934,9445818464106941358256),(935,3547433),(936,15385134030717125541914),(937,531452245901025302),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(941,14499618272979467206722),(942,14942340130748496445506),(944,14093884496544566927454),(945,9371954918371362455710),(948,3547445),(949,1711436586065731685),(951,3137847),(954,3547447),(955,126035018231867610875183154),(956,15771574369),(957,9371702663459204046949),(963,3547457),(964,136904970141793),(965,309519165886913842518499336224),(966,117661570228361),(967,31133566489232893689511958),(968,1396180761509675027),(969,122060489285782),(970,70126147164355531113824388),(972,3318105),(973,129202415255684),(974,14610298737421724516418),(975,80273342496875),(976,756685010740740136),(977,1026900988382969956),(978,80273342496840),(979,1134987379439861884),(980,3383639),(981,3449175),(983,3800308528752095395862),(985,8892402627248280846502),(987,1143994578694602878),(988,1071984270166999175),(989,1080944183911415920),(990,963850593599782998),(991,139103322169540),(993,1035908187637710950),(997,3514721),(998,1008886589873487968),(1001,3416421),(1002,122060220784775),(1003,3481957),(1005,2941225),(1007,3449191),(1008,3481959),(1010,810728206269186100),(1013,13577366650332836864017),(1015,126458266828947),(1017,36574359997418663529824278),(1018,4169419053361137000486),(1024,3481969),(1025,9408979020803848028308),(1027,124826092412252981700476978),(1028,38387859407305048609521695),(1029,114856402354971227422957684),(1030,4464643554372395335712),(1033,3121529),(1034,139103322128532),(1037,1148557009912176828),(1038,15385052987364913618985),(1040,314470926191642825358326612016),(1041,125352446599209),(1042,1855549574849921128),(1044,1927609366165757972),(1046,3137845),(1047,51177630859696522260652070948608983044),(1051,38387564200843728252043295),(1055,77380587593332632860598448),(1058,70126147096801536703266948),(1070,1153060609606910157),(1071,1117012568181407864),(1075,2150190453584585897409895756611588),(1082,1711437685778710636),(1087,1153054010859307153),(1091,1148557009375502556),(1092,711649014467035166),(1103,990891434696556676),(1105,4612235521360111583261),(1107,572017632325533727),(1109,4686036011201939808287),(1110,14095005895601098203239),(1112,4686017994055791935519),(1114,544999333565816861),(1116,114861087508179586827198532),(1118,4612208498112744235040),(1120,1612349146651205673),(1122,77380144857964065217847501),(1123,139103322169492),(1125,76473745654667421699965096),(1127,1035953266741813289),(1129,314470019275912684102266372134),(1133,9408893443614701092999),(1146,9445872513899875238061),(1159,77380587633869427754893516),(1161,633901773527709959895014596805),(1163,9445872508401713160340),(1164,140202833797270),(1165,314472436758544965494683115551),(1166,123709152665796),(1167,122060489285767),(1169,4464643554372395450400),(1170,107598235332395619655786537),(1171,139103322128580),(1172,92368977051688),(1174,1116972980930379896),(1176,126455112474729),(1178,1035926876180766772),(1233,21475098655),(1234,21475090461),(1235,14093884498194169839678),(1236,1720444885033271327),(1237,6383316631413488566420),(1238,1148536116574019782),(1239,886458764233252442975060148246),(1240,3383607),(1241,1720444885033295903),(1242,3416445),(1243,11437512784544168009769),(1244,3456788386828941772213592664506104151971774468),(1245,131401304367238),(1246,115457101809206640602046526),(1247,1153061708313116883),(1248,1080994217999040653),(1249,544759509646406076895413289100),(1250,227057674731542),(1251,1116968033195065393),(1252,14899929238),(1253,16846127252),(1254,1153060608667254932),(1255,1396180759832076310),(1256,1396163717401845791),(1257,1153061709319864540),(1258,140202162667679),(1259,3383679),(1260,3137917),(1261,83021986971678),(1262,3121521),(1263,1148557009912430812),(1264,71334740735372763992096820),(1265,8744567407048492089396),(1266,108203214782563847118823494),(1267,1724945185656176744),(1268,14765670581),(1269,3121473),(1270,13540387581146570522690),(1271,1153061709319733436),(1272,314474552489441286233616810015),(1273,1153061709319864508),(1274,1013397337400311944),(1275,5192928280801277920932169986097311),(1276,140204713124072),(1277,6641503475754548494366),(1278,1148557009039925468),(1279,1693419988264484963),(1280,2548021),(1281,9335137996365948010692),(1282,3137895),(1283,2629941),(1284,3137857),(1285,1148557008301686972),(1286,2629943),(1287,37783433305389451108974621),(1288,4686036008453496356896),(1289,85769960357916),(1290,9999646748),(1291,122060220457095),(1292,114852565098911131373248581),(1293,1387175209240657940),(1294,1153045213624926303),(1295,3023207),(1296,136349442048052),(1297,9445872508951536042172),(1298,4169419053360532946964),(1299,87971467542664),(1300,1144039658134380649),(1301,14765711508),(1302,107598678058756988312379428),(1303,9445872513898734067869),(1304,139654620700759),(1305,716158662482231432),(1306,139102315061396),(1307,126458737123534),(1308,3416373),(1309,572010482345754653),(1310,210560637861920),(1311,633902075796053850299794063534),(1312,88521222914078),(1313,3449209),(1314,3088705),(1315,1026907584580100126),(1316,125352446664809),(1317,1153060607929073823),(1318,1013396237888684168),(1319,1013428126947205270),(1320,3383655),(1321,1135039063399170237),(1322,139654687866920),(1323,122060219670551),(1324,107900983300638041969311782),(1325,140204713017569),(1326,9445872500154973159629),(1327,1153061707440586911),(1328,123153356161064),(1329,21475876912),(1330,1144045712428294318),(1331,2531625),(1332,314474553411886589506170372158),(1333,118207634505758),(1334,531458844447260704),(1335,2271904730338006202848682145497134),(1336,4686036008453496258598),(1337,1711489362825265268),(1338,21476155440),(1339,1153061708111814871),(1340,1121523316177813670),(1341,14020088513050675257377),(1342,4462669911486872350414054800654482),(1343,138553766912117),(1344,2629929),(1345,170432825540646),(1346,136905372795105),(1347,69822344118304),(1348,76775091584784699926102177),(1349,1441221706256875551),(1350,1153061709319880926),(1351,4686022485557972975654),(1352,421969743245091975788000593872597645574148),(1353,623994323983129723818510745796),(1354,1878069772278464604),(1355,594282856124500891624589729940),(1356,623994323983129723818510745733),(1357,169332575739940),(1358,107598936367221066481573924),(1359,1396180759832076326),(1360,170432825565222),(1361,238052052475940),(1362,626461136084909589234153734276),(1363,1711437685778710620),(1364,107598124629397786098835497),(1365,9445881522748665897167),(1366,13503584176538181550119),(1367,4279923877417926819872),(1368,4279923877417926787092),(1369,633898146676441616215547707565),(1370,8523395679379461947524),(1371,1148555905367113890),(1372,4612235521360849780768),(1373,37783433377477281918033952),(1374,14020088513050675388461),(1375,63478344906699133715569549956510261310),(1376,69822545444896),(1377,6641476438213530296372),(1378,1950123513998622758),(1379,11474343214599618478088),(1380,131956697145449),(1381,16644751479),(1382,1080989261941514281),(1383,7708197100478817968404084491591716),(1384,9482747975546707083364),(1385,1157562001888608368),(1386,1130506872711053460),(1387,9408830389920510238877),(1388,9335097462319832473764),(1389,1720444882952634419),(1390,3481897),(1391,170430141087775),(1392,1153061709319880894),(1393,14093623317),(1394,810740302977540228),(1395,1044961022799282309),(1396,572025878327115808),(1397,89464237222577360865640456),(1398,118211593625623),(1399,117661570228358),(1400,117661570228391),(1401,1711436585662906419),(1402,7674566190327676371077),(1403,125908846542981),(1404,175924612169745),(1405,115458654150789),(1406,1693419988264484965),(1407,1134986279256465449),(1408,138555176222760),(1409,1396180759227973663),(1410,114852565098911132782731356),(1411,9408852908469007302810),(1412,1013428127752904902),(1413,8560320698774472663204),(1414,14764515349),(1415,44734867520723646128136209),(1416,1013423728967811229),(1417,139654687866932),(1418,14430027926),(1419,16644923479),(1420,9445881521098324426911),(1421,1144046262788087982),(1422,66497856833789775383339156),(1423,108203214755541698256355366),(1424,1720444885033213983),(1425,108203399286036679835312198),(1426,9445818456959444705440),(1427,9445746393866908729503),(1428,9445818456958974943392),(1429,1153060608667295932),(1430,107601666485341776270606372),(1431,126451958226985),(1432,1044962122310688903),(1433,7010483411371250794591),(1434,14094467253),(1435,2535603292889062655211326757535792),(1436,1153061708313157822),(1437,14430011573),(1438,9445800442560800989344),(1439,1067447680156934276),(1440,614090198910635812096315826215),(1441,75264192600716641195188359),(1442,1085494519158849702),(1443,9372026932528314458153),(1444,1080950779504418839),(1445,1153061709118161007),(1446,11437512807084961734697),(1447,108203214782563847118823462),(1448,1148541614467727510),(1449,111225861386506744800010288),(1450,131951059410985),(1451,9445818456959444811983),(1452,123153423269975),(1453,13208332683068834390054),(1454,9298239956233342033961),(1455,1153045214430232671),(1456,1071984270167023814),(1457,77380587633865579531305157),(1458,14093884498194169970750),(1459,9445881507354093740240),(1460,131949516365865),(1461,1134993975838171159),(1462,14094540948),(1463,125355601207437),(1464,14093884496544566927422),(1465,14093884496545103724606),(1466,123159664599136),(1467,14362288225),(1468,10603790399),(1469,125356406153333),(1470,1026919679208005684),(1471,1135032458745421929),(1472,120960373129285),(1473,1153061709319749822),(1474,1657386792460812336),(1475,139103322169365),(1476,7932901679850289528979),(1477,1396180759831822355),(1478,1117018059497611305),(1479,9445881522746920779935),(1480,633902378470194573580564201502),(1481,77078171589914098054824056),(1482,10921089541962830520356),(1483,1153060607593251003),(1484,887303695062114436),(1485,34714098371530974563728249003163271323870872879110),(1486,1153045214430617760),(1487,71335183677961894102401192),(1488,1148557009912447198),(1489,9150589481488032718968),(1490,74961333861926786544353400),(1491,1396183512369315878),(1492,572025879736639541),(1493,11437512777946494058503),(1494,1144034165945630846),(1495,9335178530961348853917),(1496,77380144799411770892746909),(1497,531458844246016022),(1498,1589840493758890006),(1499,107599010140684363347304516),(1500,123708817047700),(1501,208924121661547),(1502,1711437685778686053),(1503,15302434957),(1504,1711436585663029340),(1505,968387732626989206),(1506,1711436585662906427),(1507,9150580475938179620984),(1508,9150553421901131186296),(1509,20771479616327491572077834781940203566),(1510,1148557009375576286),(1511,886458764233252442975060344870),(1512,1153060607928795284),(1513,108203214755541699262603271),(1514,69822545526806),(1515,299617157098871729127997325380),(1516,9298163434072474353694),(1517,1396220895764561958),(1518,77380661380308928101482672),(1519,1720444884764835899),(1520,107598678076773038304034867),(1521,1153060609606778989),(1522,108312969494662),(1523,89464347758918367367462917),(1524,122060220211335),(1525,1040455223410417811),(1526,118207567093831),(1527,14093884494345342009403),(1528,9298167939327006572692),(1529,86871083065377),(1530,62871780364728737918419079),(1531,2271899778577775274351287710793772),(1532,15053047628335000698926),(1533,981902380337037398),(1534,11843278096073809510408),(1535,31434358922440823179313160),(1536,140754468823265),(1537,76775054655263353682968724),(1538,136347495702615),(1539,2576128491667288936085707345477676),(1540,29058646064),(1541,3800484181232660586504),(1542,16846127300),(1543,9335169515515287289976),(1544,15237582629114894598206),(1545,125358419640452),(1546,572025879938170912),(1547,9372080983420290474079),(1548,8634103167071704154309),(1549,8634103167071972606100),(1550,9408961006405741690977),(1551,77380661366798129219485894),(1552,2941239),(1553,163281637867552),(1554,1720444884832075838),(1555,14429167637),(1556,1004420922859913246),(1557,140754200436967),(1558,140204444623079),(1559,140204444623080),(1560,170432154550294),(1561,1148557009912430780),(1562,1148557009912316094),(1563,111225787599528250737033264),(1564,1080987069898653895),(1565,140753260757118),(1566,1040449725516660871),(1567,13208337187768711561257),(1568,1080983771162443888),(1569,25568985136),(1570,10920940922625371480072),(1571,15436906723),(1572,8634089656273022886021),(1573,3800245474508417523734),(1574,31435871618509110637756424),(1575,14698111124),(1576,170434436251686),(1577,1144052860663341242),(1578,9408979012006815711391),(1579,14093884498194169970782),(1580,1153061709319905485),(1581,139104932995304),(1582,77078245444448234251862174),(1583,130307430326404),(1584,170431214927919),(1585,11437512807084156174343),(1586,7674638256168252850309),(1587,9150566960191495512184),(1588,140202431144134),(1589,9408961004756541432034),(1590,131407076188294),(1591,131407277514886),(1592,14966907031),(1593,88859811269304740122779671),(1594,557139212270719285252192338054),(1595,66527433236500),(1596,169332575739924),(1597,1724947384947843173),(1598,139103322013844),(1599,9445872513900143747292),(1600,5192923331761425261500518847054021),(1601,77380661420841873899577478),(1602,633893310382754741953678794902),(1603,139104932946152),(1604,123709488251039),(1605,6198754580444501057576),(1606,1724948484660822108),(1607,1035946125889290374),(1608,1139542661549391900),(1609,14093884491596093440062),(1610,1139537163991171100),(1611,111527760786504077349011494),(1612,8892375604550803300525),(1613,8855193826645483528232),(1614,1062977070912282788),(1615,1121526065091354820),(1616,14093884498192559169598),(1617,1121527164602982497),(1618,419247151880939452737499316630907215060998),(1619,14765711556),(1620,13245334269154263154750),(1621,206716307144808),(1622,3088695),(1623,1126026915805282482),(1624,1080990362527146057),(1625,14765670533),(1626,287233523141098282320751001608),(1627,1873563973359403112),(1628,14899929286),(1629,1153045214564941973),(1630,633901773896631326170330546338),(1631,1153045214564941983),(1632,123709152272532),(1633,139104932995241),(1634,716158662347915399),(1635,4503234731599910820776388678795406),(1636,3837377660034230853640),(1637,9445881521099398504670),(1638,9445746397715132317841),(1639,17114521759),(1640,4462669916623847844076646281920645),(1641,14765162643),(1642,126035128903311656718057517),(1643,1153061706366836926),(1644,9445881514501254799550),(1645,9445881516150522241214),(1646,140752589553821),(1647,131957436235919),(1648,175930383532063),(1649,1396185711392497686),(1650,14020097521899197530204),(1651,1139548160517439645),(1652,531458844245884950),(1653,1148554810352263394),(1654,1062977070778040357),(1655,138003609215111),(1656,2924853),(1657,27649359920),(1658,122060220809351),(1659,1441185968370745361),(1660,118211594543254),(1661,139102650998932),(1662,36574359997418663529668637),(1663,15348159470078624301064),(1664,131406002446470),(1665,72845455238512378637287560),(1666,1148544913002610895),(1667,1058473471150293160),(1668,14093426709),(1669,108207678930658481849253958),(1670,1121528264248836324),(1671,1153045214564450461),(1672,210015244755038),(1673,15101255839),(1674,9335137996365948010660),(1675,140204444549345),(1676,175926021447709),(1677,13577312605488242302993),(1678,8892344050210917433480),(1679,81921737293877),(1680,9445746397716004724893),(1681,15101214877),(1682,175928370397215),(1683,14899929223),(1684,14429691997),(1685,77380587629359780612243604),(1686,118211594469511),(1687,1139543212782297220),(1688,1044962122512236653),(1689,1062975421308764293),(1690,124825944802264998271008806),(1691,70126220951341722831732870),(1692,139103322169525),(1693,129207045972089),(1694,1400686012485501032),(1695,38387859407305048609513501),(1696,139103322169477),(1697,123709488013469),(1698,9335047900731014545580),(1699,38388006990269789034266677),(1700,129200737296487),(1701,20737146928),(1702,1319612968828518444),(1703,139104932921569),(1704,38387859416312250951516198),(1705,13909417045911195402281),(1706,29059178544),(1707,25301082160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167c29f81db1541 0xbf44de4d598b42 0x1dd46ac897d0cde 0x1dac40f89d71056) (w 0x240c37089950d0a 0x258c37589890582 0x1a0464389910f12 0x25c41618d068f13)) (q (w 0x2aba3c4c2c10f12 0x287c2404c87851e 0x341e0378850943f 0x104c20b80df092d) (w 0x16ac2d4872c9ab7 0x1abc1608d449abb 0x2654114821f13e6 0x1e242ce867f0b46))) (q (q (w 0x351650082a4843f 0x19dc0de828f169a 0x264433082c11206 0x23a44be8971043e) (w 0x26242c4857d0b06 0x19fc4ca86d105e6 0x87e2cf85a30f12 0x25f42bc849f12e1)) (q (w 0x1dfc4d88a39169a 0xc6c33c8d5f8efa 0x134413b828f12a6 0xb0418888e91206) (w 0x1b44179821f0586 0x167c2d189951876 0x1e2433f8229044a 0x8a617e8c4c843f)))) (q (q (q (w 0x351a540ca810409 0x310c3b54c3b8cde 0x3136504831a9887 0xd726a3c66f137a) (w 0x19946a24d6180a6 0x25f44b88b4d037a 0xb0c474857d0b06 0x1e2410f82fd0ce6)) (q (w 0x25c61608903051e 0x262413b8d5f0635 0x19cc17e828f12e2 0xb0c16088e91206) (w 0x23a210fc789043e 0x2c41ef41c7838e 0x1c043f34789804e 0x6e4137820492e3))) (q (q (w 0x2fbe17b8bee9a8b 0x1bf26afc24f0eb1 0xc6a6b1c75503c2 0x1a243514d6584ee) (w 0x35a634287609acf 0x196c33389e7134d 0xadc14686589ad7 0x168c20089c901da)) (q (w 0x87c4c6866d0b42 0x1686139831a851b 0x1d022d1c26d0ead 0x35b62ef81eb042e) (w 0xbde17f82f70ead 0x175c17fcb2316e1 0x2c5e10f8b169647 0x30026b7c1870639))))) (q (q (q (q (w 0x254a600c9890dd2 0x35c64c88b171a72 0x196c33e8c091031 0x302610f898d0cce) (w 0x1824350846509ed 0x1ae430286ed1812 0x1af440889b50d3e 0x19f440789d70d0a)) (q (w 0x87c4c686670cb6 0x15dc06d46a18932 0xfcc034862d0f36 0x39408d804b0136) (w 0x16741c182250b3e 0x654112831301d2 0x78400e81228137 0xacc3cd829703ba))) (q (q (w 0x3b407e8101056e 0x24841b3897d0136 0x126440c87750d72 0x262434286bd076a) (w 0x2c8444a81950d42 0x19f440789d71a22 0x87c4c686670cb6 0x23a204dcd7105fa)) (q (w 0xa3204dc09b057e 0x254c688849905fa 0x1dd440789d70136 0x199c32d867d1032) (w 0x26e6b8821f131a 0x2254428827b1011 0x197c0bd8195033e 0x87c4c6809b1206)))) (q (q (q (w 0x9ec683811a8247 0x1e1c63b8a630196 0x1dd417e82b701da 0x199c32f867d1032) (w 0x896147821f131a 0x240a146cd6d0d81 0x48e091809b044a 0x48c474827714c5)) (q (w 0x197c33e88190f0e 0x240c10f898d0cce 0x258c4c88c010136 0x11240a184748247) (w 0x31dc35e831d076a 0x2a9c1ca82fd1a22 0x275c09186850d46 0x20444078787136a))) (q (q (w 0x24842c9867d1032 0x26c481865f0cce 0x26e10f898d12c6 0xaca091c0e715ed) (w 0xdf44a9422583b6 0x258c04d8995162e 0x15bc2b181c68137 0x25042a3821f131a)) (q (w 0x35244c641c78136 0x33821bec09b043e 0xfcc44a88510306 0x1df44c4862d1a76) (w 0x35644a089b10ad2 0x16742cf8b1712a6 0xdf44be896301d2 0x87c4c6809b0a8e)))))) (q (q (q (q (q (w 0x2622074c1c71206 0x29dc37189410ad2 0x3a44ca8b1712a6 0x87c4c689630136) (w 0x3a6320852a8137 0x1cb20e3c5d70ec2 0x3e437e437d88ce 0x119e17a87548707)) (q (w 0x164e37b871d01a1 0x87c4c687790135 0x2a7c0fc82a48137 0x1e1c3ba87690636) (w 0x97c0038724843f 0x16763368afc84bf 0x33da2cfc1bd1545 0x6e43ab46a18316))) (q (q (w 0xebc30a47798eba 0x1b745c143af876a 0x21462d986a28f37 0x80a307c60f130d) (w 0x9ec30b489584ee 0x240e0de82a291d3 0x1d5a490c1c10545 0x77c3964941852a)) (q (w 0x845f3435186a2 0x6540cf883c8043 0xa3c0db89b892a7 0x17ac5b04963837a) (w 0x65442d497d8aee 0x26360198ae49313 0x201a4c8c1b70545 0x3c405c48078522)))) (q (q (q (w 0x140c2f587b28173 0x26560f1852e8f67 0x26e647d86e91209 0x146a53bc64d0a35) (w 0x3c45c54aa38aee 0x2c5e0a1831c95cb 0x8aa551c5031545 0x26c54c422b8136)) (q (w 0xb7e04d82de9533 0x2a4a16dc09b05b5 0x26c4fb4a938136 0xb7604d82dc93ef) (w 0x52007c09b001d 0x26c00c40158136 0x236e04d88da8033 0x30625c5c09b1835))) (q (q (w 0x26c65e4be78136 0x302604d8c489803 0x15c20aac09b02a9 0x3c3f2409b8136) (w 0x306613b86168ae3 0x1e9a60dc2f90ead 0x543e14c498032 0x1b3a65ec00f0032)) (q (w 0x542b84d078c9a 0x1e8269dc0190ae3 0x143a6a4c00f0032 0xc3c1154d598a02) (w 0x25c66381789adb 0x190c15240978202 0x3c00a8c48998f 0xdbc117831a9893))))) (q (q (q (q (w 0x331c3524d71854a 0x35ce2808510998f 0x340e0cf83f31a05 0x2626520898910d9) (w 0x35d60c781931075 0x35d442d81991079 0x9f4141822a907b 0x35de39c81c49aeb)) (q (w 0x2e0c57083c909ad 0x49e093815489af 0x55626584d307ad 0x20ea6bcc1c10549) (w 0x35226bdc19b033e 0x176c30a4d49802a 0xb7c094822a9afb 0x7ae12681ea8253))) (q (q (w 0x1f9216fc5a50a1d 0x3f40934d7f8176 0x36062ef86bc824f 0x2dc2093c017024d) (w 0x130c69d4d838c82 0x8cc1524d858972 0x1af439d831a9b0f 0x16142dd8a768e77)) (q (w 0x34dc2a04a7798fe 0x2c6c29f4d378b02 0x148c0d1803c9b13 0x36362d389049b17) (w 0x2b624f7c6d913dd 0x4044964d8f8392 0x17bc29f4d9181fa 0x96c12c81788bdf)))) (q (q (q (w 0xfa41f7885e9b27 0x8ac55b82989b2b 0x365e1f984fc8533 0x13e26ccc4c310bd) (w 0x131448786af073a 0x31d26cdc6910dba 0x19c496412f825e 0x36763748c7e98eb)) (q (w 0x367e2dd85850a39 0x17426d0c25702f1 0x369628e8da38742 0x2a242794da78a3e) (w 0xddc1bd839d09fa 0x2012544c90f0d5e 0x173c6194da98f0e 0x175429f45cf9036))) (q (q (w 0xada6d5c6bd1867 0x1fb42db4be197c2 0x16b45e545b78e06 0x11ec24580189797) (w 0x36be6d483209b5b 0xec630b83b10c21 0xd822fec5fd0dad 0x130442f4db18bee)) (q (w 0x36b42b84db3896e 0x122469d457188f6 0xd2c1ff4dad88f2 0x36de21087609b6b) (w 0x1b5a6dcc5f715dd 0x35c266fc17919be 0x1eda6ddc7870ed2 0x2d3a6dec10101fa))))))) (q (q (q (q (q (q (w 0x25c42da4b4f9952 0x36fe1f3885e92e3 0x34826e0c3ed09f9 0x4ac0a94d21898a) (w 0x16242c0897e8257 0x37160f483de9b87 0x7126e3c7110635 0x122442f4d4d9a9a)) (q (w 0xbe41ef4dc988f2 0xbd460d4dcb85ea 0x37361808c929837 0x23226e7cb1b1945) (w 0x10a6cfc1ad1b3e 0x6ec4b14dd194a2 0x374e0298aee92c7 0x17ec1e483cd0625))) (q (q (w 0x15f42c1896c9bab 0x1f443a78dd09baf 0x14040de850f0fb2 0xf245c14dd1851e) (w 0x972368c6910da2 0x2dbc56a4b839a02 0x120633a848095ab 0x265a5b7c0f71131)) (q (w 0x15022afc9750abe 0x2da446e405580aa 0x1dee3bd89789bb3 0x71a6edc5f90a7d) (w 0x1e920e3ca5113ae 0x377600c800f002a 0x376a642c4c31909 0x356204dc22b0136)))) (q (q (q (w 0x282456d4d598a9e 0xbf4543831d1bb7 0x378600481d49bbf 0x378e5cf82370a39) (w 0x72a186c30d1ad9 0x15dc64e4d6d93ae 0x17fe2ff8ae0993b 0x2cf63578b3d121d)) (q (w 0x379640e877f0635 0x12562e384950d5d 0x379e357864d173d 0x37a65a6876f1925) (w 0x16e24b1c9630549 0xe74487438f871e 0x37b60cd84fc9bd7 0xba22ffc6d10bfd))) (q (q (w 0x37ac3574def8596 0x37c66268b709bd7 0x16645c28a1f12f5 0x12246c245998b2e) (w 0x65437384fd09f6 0x18962ec8624943f 0x2ac25c2c1b70549 0x1741014ddb9bb6)) (q (w 0xbf46a582a69be7 0xd5c2a04df5851e 0x37e6031892c9bef 0x2aaa5ccc0351731) (w 0x153c4924aab8dba 0x1aee33886ba924b 0x20fa347c6e30d1d 0x19e43c8483f8dd2))))) (q (q (q (q (w 0x339632d8ce48f23 0x340a572c67915c9 0x19cc6714d0380de 0x367e0d98d9e99c7) (w 0x15aa63cc65f18f1 0x199419e456b8cb6 0x2d4e2a88b52867b 0x26f2622c5591889)) (q (w 0x19dc5a649bd8cde 0x265633b8994969b 0x2e26fdc6631579 0x19946bc40b9852e) (w 0xa6616d82989af3 0x1aa216dc6630d45 0x19845824dfd8cc6 0x4be008812e960b))) (q (q (w 0x25a66ac66319a9 0x17dc6ea40978022 0x2f2e2ca8bca9bab 0x71a6aec5951ab9) (w 0x165c31241c78cde 0x37462a78dd08c4b 0xd42021c1bd0085 0x19cc6f443298652)) (q (w 0x21e0be808686a3 0x120bec6771521 0x198c5cd40058cf2 0x2e61fd80b89523) (w 0x49a04bc381012d 0x19946e8412781a6 0x2e6e0bf883687f7 0x2b125afc17b16bd)))) (q (q (q (w 0x324c46988390c8e 0x156c4bf48d38bae 0xfa46a44ac58ada 0x37a62578dcc9ba3) (w 0x37fe34984791511 0x10a700ca011699 0x2652701ca5115ba 0x1db43ee82b9084a)) (q (w 0x30844ca4e0583c6 0x366625c8d989c0f 0xad4704cc210a59 0x38362aa81fe9c17) (w 0xc72213c4270bd1 0x10941ff45e99bb6 0x20cc3ba87df19c6 0x30846714ddb9072))) (q (q (w 0x324c21084230a52 0x14042eb85491bb6 0xc3c2fe4ddb85fa 0x1a408d45fd89a6) (w 0x15e42fb8c6a9c1f 0x90409c4e118a06 0x55c35b86510d2a 0x17fc16583108273)) (q (w 0x4e451741578aea 0x2eba09cc2e5091a 0x123454b815915aa 0x4e609c86e905ca) (w 0x2c92165cda10625 0x19462448dc91b32 0x13f427b83ed1b31 0x1432328c1950ca2)))))) (q (q (q (q (q (w 0x1f845e74a2f9aba 0x1eb63d887ad0eea 0x2dc23d8c8010ee1 0x1b946154a9781d2) (w 0x2ebe41188dc95ab 0x233c471854b11c9 0x2ebc2b188e2919f 0x326c6ec4baf9046)) (q (w 0x12e427b4bcf96d2 0x2acc04d4c9b88f2 0x152c4c2409b9aea 0x2e5c1154da192f2) (w 0x152c49e4b9785ba 0x155c4b64dd98ac6 0xdba6eccdd91276 0x3b46714215842a))) (q (q (w 0x250c2a8893c9c27 0x235c2b388fc9c2b 0x6f451c82a29c2f 0xa8c0e1882e9c33) (w 0x13d270dc6651242 0x123c6a44e1d87d2 0x10ec47d4e1f88fa 0x3642028a349c43)) (q (w 0x389601b841a9c47 0x274a713c34515ce 0x25aa47ac69111ea 0x5e2714c6e90db6) (w 0x38b62618e2b812a 0x38be119822f0c2d 0x2b9a607c47d181d 0x28b2718c503039a)))) (q (q (q (w 0xcf60e1833d0676 0xaa2516c399068d 0x117469d42a98cca 0x9cc6fa4e33973a) (w 0x108c5ef828c9c6b 0xbf46718aa101f2 0x338c6398aa0851b 0xfdc604834698e7)) (q (w 0x36aa71bc3990776 0x27326d5c64d0d06 0x124c51a841b1226 0x5400c832e9227) (w 0xd1419f8a358712 0x6419984189c73 0xe2400a800f17ce 0x6f40db80048833))) (q (q (w 0x1b9c16a89169c77 0x250c2b0893a9c7b 0x2b5471e4acd959a 0x38fe2018e389c7b) (w 0x38ee05e828f1c75 0x39062fb84d31741 0x390e23e848f1a75 0xce2722c2cf05d1)) (q (w 0x2a8407c827704da 0x1dd43c38ce314c6 0x1d543a18c729c8f 0x164e05e85928e87) (w 0x13f42d283d11831 0xf2c27a4c738d5e 0xd14604841915ea 0x100c20d8341006a))))) (q (q (q (q (w 0x9ec4204e49882a 0x2d544754e4b84ee 0x3343814e4d9c96 0x35c07187cc9c9f) (w 0x394e04780a49ca3 0x46c63ac06d18e9 0xa940138e469cab 0x1da4147865f18f2)) (q (w 0x391e3ba8ce301e2 0x249a5d5c0f91755 0x641c48333065e 0x84c1f68015001e) (w 0x1ba424284fd173a 0x6f4389849e9caf 0x20740658b808e27 0x2c341514b819c32))) (q (q (w 0x1d645fc4b0d903a 0x39661a3892697f3 0x13f4544845d0c9e 0x1b9c07181150af2) (w 0x2b5471e8d4f090a 0x352e6a5849e9c7b 0x104a72dc28f093d 0x10a72ec47d0806)) (q (w 0x2b743f082a9019e 0xa3c3b687711472 0x398620186589cbf 0x398e0d881b30712) (w 0x8e62e182390c5d 0x170e10c821d0621 0x30022e7cdef0b9d 0x104a187c691061e)))) (q (q (q (w 0x39963578cb318be 0x1d3c3b480210551 0x6f41fd8d590fb2 0x78c14786650a9e) (w 0x2d6c3ed8aea8043 0x29dc3498e388fb7 0x33ac45f4a7798fe 0xe8420d4aeb8366)) (q (w 0x399e34889d3121e 0x193c32382df062d 0x1f4c2428b81093e 0x20443b482df837a) (w 0x33c41514e699032 0x39ae25b8cca99e3 0xb7a736c333124d 0x33da16fc6651472))) (q (q (w 0x5ec44c88550602 0x39be72b8651033e 0x2522738c19f1cad 0x78c5ad4e73887e) (w 0x23c4072880296b7 0x6947314e759142 0x2f82731c4851006 0x1e1c3be87d91362)) (q (w 0x9d407b82fb0632 0x1dec42c889d0cba 0xe842d28e6312f2 0x67c0ca864f066e) (w 0x27a463e89cd02f6 0x19ac24280e51cae 0x2d023ecce750ef7 0xf0c07b82b303b6)))))))) (q (q (q (q (q (q (q (w 0xf9c2fa89b109e6 0xc04737885f0efa 0x194c20185c1133e 0x27a44e688031132) (w 0x2e5c47680e50ca2 0x17d6242864b119a 0x159c0df833b0a21 0x11f424783d68a23)) (q (w 0x35d416b822a8ca3 0x16ec32686951b1e 0x170420c42d78b0a 0x252220cc213139a) (w 0x2d061098ddd18b2 0x39420c4be1887e 0x6947394d75890a 0x32cc72c4d8f890a))) (q (q (w 0xb5c53b4e59890a 0x39be72884149cc7 0x39d624280e51ccd 0x2c1c4f485311c89) (w 0x2c1e2428a0b0806 0x335c4df89e91bdd 0x2e74279819b077e 0xd5c2a24e458982)) (q (w 0x7c62fd81f106af 0x38522fdc6470901 0x45427e4cb19962 0x1a446f58e671c2b) (w 0x1844254e77890a 0x1d2444782051ca6 0x19940de8e190112 0x32c7288117022a)))) (q (q (q (w 0x25741608e6711f6 0x259413b86911bd6 0x39e64e983a911c2 0x173c2c58e410b85) (w 0x1b4416082c30d02 0x232c32682ac9c83 0x160c2dd8c7f1446 0x4543488b3c9197)) (q (w 0x288e48b84851c7a 0x249a59ec64f1cb1 0x246c4414e3d8c9e 0xfee33c83fb11e2) (w 0x78c5ad87e10579 0xfec46b88851216 0x8447b43fb8696 0x13a21fdc3fb11ba))) (q (q (w 0x213c438891b84ea 0xfec47288ff1126 0x317c279801d0932 0xfe41f38aab0b4a) (w 0x205420c89cd18fa 0x6540cf819b022a 0xfee56a84851cae 0x2244426891b10dd)) (q (w 0x395c0ca819f0336 0x39ee47182c111fa 0x12146f5845d1679 0x39f62c18d4e967b) (w 0x3972695c4851a55 0x38f25b1c69316c6 0x121459586b30a2a 0x39761c483329c7b))))) (q (q (q (q (w 0x24f271ece3d1a9d 0x2b1656289430aaa 0x23ac46e855311c9 0x15d42ff4e7f958a) (w 0x282c47a814f1bde 0x1da472d4e81890a 0x13046d84e838fc6 0x192e3258b969b63)) (q (w 0x2d625cbce011cb5 0x9fc0154b59887a 0x2540154e858432 0x35640fc81a88057) (w 0x9fc11541a98cba 0x2d4c2eb81a884ff 0x203c52888110fa6 0x2f8a0d4c8171002))) (q (q (w 0x30343594d598d06 0x71e0f181c6981b 0x2d4a743c2f30da1 0x203c4eb87611ab2) (w 0x379a3b0c8171002 0x14945a985a50b1e 0x193c5f14d598cf6 0x1c4e3e98b810e26)) (q (w 0xc8a5c0c0931d09 0x21142094be384de 0x3a1606f841a9bcf 0x164a744c14318ed) (w 0x93c3a14e8b804e 0x3c41c147438d82 0x16542cb860e8707 0x3a3617a82168c1f)))) (q (q (q (w 0x1eda747c2bf11ed 0xe6428d4e91811e 0x21ba749c3f5073a 0x155c4a44e958ac6) (w 0x155c47b4e97930a 0x167c47d4e9991fe 0x23da2cfc8e112ba 0x235c47f88fd16b6)) (q (w 0x2374734893a9d37 0x29442cf8e9b087e 0x2dec33e8819101e 0x167e467843d0cd6) (w 0x19743bd83670cf9 0x10fc46e893b127a 0x19ac2cf8b590dd2 0x2694441459f919e))) (q (q (w 0x377c3ec477b90c2 0xf2c13281db0dd2 0xc5430c862109b6 0x6544e688030806) (w 0x5ec20e80e513d2 0x1214374864b0932 0xc5621f88f684cb 0x12144e680cb18ee)) (q (w 0x167c49885bb0dd2 0xc5c32789e916b2 0x167c2dd8b59090a 0x188621f88dc8b3f) (w 0x24ea325c43f1279 0x121421f88f70e26 0x19f440888190ed2 0x2f3c310866b16f6)))))) (q (q (q (q (q (w 0x245a389cb590b3e 0x167c38987d981ca 0x29d4639471396b2 0xe3a467c2770d22) (w 0x13c435d84ab045a 0x175c3b08d5916a6 0x275c40088cf1292 0x206440788170f0e)) (q (w 0x23dc13b865f0cfa 0x2f421f88dd1286 0x12145e7866b0d3e 0x1c4c5ac859f0a0e) (w 0x65441b888a871f 0x39145ce894902f6 0x31f420182e31c72 0x121407289e917a2))) (q (q (w 0x10fc46e894304ee 0x2d642cf8713071e 0x1aec5f78328871f 0x16ac2d483ff0a56) (w 0x203c0d48a5113ae 0x197428085d70cfa 0x250c49f893b1292 0x2f3c335843f11ba)) (q (w 0x2d641c786dd0b3e 0x146c32989268353 0x16a607188448653 0x130c25c8e390651) (w 0x16941e8819509ea 0x37a45a984f11116 0x203c40b89d71002 0xca62eb8277090a)))) (q (q (q (w 0x29444eb8db70a51 0x1c4e31c86370bae 0x2d4c2d282ad0d69 0x193c32987130ff6) (w 0x19f432f88f713d2 0x9dc242866b0652 0x10fc46e89431292 0x2f3c1c786dd0352)) (q (w 0x2d6433d859f0b1e 0xab606f84148353 0x13f20d4c1a90c95 0x399c73a8deb1d02) (w 0xca624286910dba 0xc3e36e830f18a9 0x318a1c7c40315ad 0x306c3aa87030706))) (q (q (w 0x363c5f0459f85ea 0x1df467047138dd2 0x222c25780f7138a 0x395c0bd81950e26) (w 0x324c4a14761887e 0x1dd44eb8ce30846 0x197c33e8819101e 0x20de17e843f0cd6)) (q (w 0x211625780f71389 0x250c1ff84211925 0x19f44078a5113ae 0xbf421f866b0cba) (w 0x1d8419489491276 0x24ea3b0c43f16b2 0x37643b048cf887e 0x12147318d9c8ec3))))) (q (q (q (q (w 0xe5a53ac6051b3e 0x38e463e439787b2 0x282c36e8e45160e 0x2b5e52d85c9090a) (w 0x5471c83891cd9 0x391458380d701c6 0x121450586dd15ae 0x172652d85c90b8e)) (q (w 0x282e3b08b591ce6 0x282a53ac6e914e9 0x1d845ac8a75106e 0x29d449c48378352) (w 0x1202505ccb10aae 0x175c52889d71b06 0x20dc21f8e8e95af 0x6a43b0843d1416))) (q (q (w 0x85614882148353 0x39da0d4c1a90c95 0x1f32389c7130dba 0x14fa3b0ce5119a6) (w 0x24e241bc53d15e2 0x2072505c95d0ac6 0x240a578cc7d066e 0x24ec47b8af10196)) (q (w 0x20443b4843f11ba 0x2dec335867d1032 0x1ae4389490396b2 0x2f7c3a1471396b2) (w 0x2a8417e8d790846 0x23dc4a4828f19c6 0x1c4c21f893b127e 0x275c0fb81a90a4a)))) (q (q (q (w 0x206440787750ed2 0x240c5bd866b0cfa 0x240e11382e88e87 0x972583cb310235) (w 0x3400483c304ca 0xc5c1f38c5f09e6 0x6a43748e571aea 0x194c32780e518fa)) (q (w 0x2d643a1848513d2 0x1f6436e8e7284cb 0x2d4e5ac874304ca 0x197413b8d570cf9) (w 0x10fc46e893b1286 0x996132866b16a6 0x99613282bf0e85 0xf9c29e83c309e5))) (q (q (w 0x205420c86530bda 0x17a220cc6e9090a 0x1c4c51484af0602 0x65452384190196) (w 0x2dec5be8e5702f6 0x2b242a38b590352 0x9945d782bf04ca 0x22ec2b188ae84cb)) (q (w 0x1c4e05885928833 0x1ad43a1c5190561 0xcbc0f882dc96a7 0x2f3e0e98d3285bb) (w 0x2d4a5e8c67b0589 0x31f471c834505ba 0x193c32b84050806 0x22bc5e889e901ca))))))) (q (q (q (q (q (q (w 0x6a41328503087e 0x37da16ecb59090a 0x100c1998e3903de 0x140c40a8c7d080a) (w 0xa325a9c57b1c62 0x38d463c88391402 0x2d4c065865f1c8e 0x3a3c4a185c91292)) (q (w 0x2f421f893f115e 0x2d6453a81f70a4a 0x6a616e81a904ca 0x259a132ce8316b5) (w 0x624557428d980a 0x2d4e0d4828c85bb 0x23dc4a482fd172d 0x2f4649e893b11ba))) (q (q (w 0xd425efc68116a5 0x25244a1849d05fa 0x24f449c88dd11ee 0x25ac6ed896486a3) (w 0x10ec4af895d11f6 0xa3436c86e506a2 0xd460d4867917be 0x23da5efc43b11c1)) (q (w 0x9944ae4be18876 0x2f7c710843b12be 0x2d047438b96980b 0x24f449d88dd11ee) (w 0x162c37286b9180a 0x2a821a8c3510b1a 0x25ac0f18b5b1842 0x2f7c21d895f12ba)))) (q (q (q (w 0xd445e883511c42 0x163621d88dc86a3 0x238a5a0ce79121d 0x1ba40d488ed07f6) (w 0x9d40308cfe97a3 0x25d442a81bd05be 0xb7c1fd8e7a85bf 0x395c0cf8bd10ab6)) (q (w 0x136a5e8c6e90352 0x193c0ca8e5906ee 0x37fc54484f309fa 0x13c226dc485167a) (w 0x1fec102892506d6 0x1f74528874f0fa6 0x175c13b8db50fc6 0x23b44cf8997037a))) (q (q (w 0xca426d86e712ea 0x2f4473f81a9083a 0xfec2c5432986a2 0x25b41b5c6e71a9e) (w 0xd440d483291302 0x25141b5893a8653 0xca61a881a90652 0xca4483836b11f9)) (q (w 0x2d4a194c1a906a2 0xca21a8c3290582 0x1f640d483510bea 0xca4160832906a2) (w 0x1d7417b831a8653 0x1aec1ec83d30b56 0x1fec41a84f10c22 0x1f8c52887e10f0e))))) (q (q (q (q (w 0x267c13b85d71b6a 0x23b44c08e7f132e 0x24ac4c5894512ea 0xca437386e90dba) (w 0x267a17bc1a906a2 0x2b545a9432985fa 0x3904328435185ee 0xd4449c8b410926)) (q (w 0x1a445a986810a8e 0x6240c5883a86d7 0x23dc512894287b3 0xf6421d893b11ba) (w 0xccc2e784d71ca6 0x38c06f8115022e 0x27041bd80cb01ae 0x243c6f58e671cca))) (q (q (w 0xd4420e89d311ea 0xdac3488b530582 0x390421d8ddc87f7 0x135e249847d091e) (w 0x399c1fd80df1205 0xdac26b88f50d66 0x2d4c16083510d22 0xc8c503849e86d7)) (q (w 0x37c48943fb8312 0x9dc1fd887d09af 0x25e4478899b051e 0xb041b5896b1216) (w 0x21a21b5c35116a6 0xa3c1fd44db8876 0x2f8413b84db0b57 0x1aee21d893a89b7)))) (q (q (q (w 0xbf464344db89b6 0x21dc0de86650312 0x163426d8973120a 0xb041b5835109ae) (w 0xa3c6a544d796a6 0x23ec41dc2fd09b7 0x9dc47ac95d0582 0xdac26b88e112ca)) (q (w 0x2a021b5c35116a6 0x159c6f2831b06da 0x21143be436d837a 0x1b6447a896a89af) (w 0x23841a8896504ee 0x23c247acb5306d6 0x10ec4a4490385fa 0x1be640e86f8921f))) (q (q (w 0x1b0a489c43b11e9 0x175417e882109c6 0x1274566867f085a 0x250c13b86d91292) (w 0x21a2410c5310ca6 0x250c13b88210b56 0x244c49d88dd11ee 0xd441b588f50582)) (q (w 0x288a1a8cb5305ee 0xbdc20e86e71856 0x5ec512436b86a2 0x2cf448380cb09fa) (w 0x12144cb87d9122e 0xdac476897506a2 0xb7c48345ab8352 0x159c72b819f0bea)))))) (q (q (q (q (q (w 0x16ac0d488ed12ea 0x6a41b5894506a2 0x227c6c88b0685bf 0x61c44c88551c92) (w 0x5ec09c887902fe 0x27a432980e5119a 0x2cc444f4139890a 0x16ae4f486530062)) (q (w 0x97424c8e3709e9 0x46c0768101138a 0x211444c81950b56 0x100c09c83210efa) (w 0x27a41948c7d0ca6 0x233424282f701ca 0x9dc36e899f0b22 0x23b416f86e9132e))) (q (q (w 0x4e61a881a906d6 0x159c578876d19c5 0x226217bc0ed128a 0x37c6c8887909d2) (w 0xbde0d482f701c6 0x199413b80cb1be9 0x46c3a48b948653 0x159c17b832915e2)) (q (w 0x6f413b81a9128a 0x2264180836c85ef 0x4e448382f7032a 0x1b744cb899f04ee) (w 0x25d447682df0dd2 0x6a41a8836b128a 0x1a3418286be8273 0xce40e182a485bf)))) (q (q (q (w 0x2b9415b80f90cca 0xa3c3ba8769153e 0x261c1f0860e81f3 0x263c55d898685ef) (w 0x166c2ca86d90dbe 0xca6409867c860b 0x24fa1a8c2db1201 0xeec65c42f785ee)) (q (w 0x16462f68b6086db 0x16ae56980b31135 0x1a8a2fac1851345 0xad431d82951796) (w 0x23f4281853f03b6 0x12c425488ff0baa 0x2dc435e8d810ed6 0x24143428d110ce6))) (q (q (w 0xbec37086eb1216 0xf5425084e48c1f 0xad40ee87591796 0x22f4321863d0d0e) (w 0x5fc45186a9178a 0x26d43be89b105f6 0x26943c287cb0efe 0x1b2c65144a188e2)) (q (w 0x23e40f189c911fe 0x30c422582b501da 0x23f4250863b0c6a 0x242c36f89050f16) (w 0x26d430788fb1366 0x1df43bf89b113ae 0x24040bf82fb134a 0x23dc21d89fa8c1f))))) (q (q (q (q (w 0x23fc65185d50d7a 0x30c415a80ed03c6 0xc743be89b113ae 0x23f431b86350c76) (w 0x2f8447c46358cc2 0xbf44858ccf0f17 0x221416188d70c6a 0x15b447b46358582)) (q (w 0x2f2c1ea84e5075e 0xebe48080bd0eb2 0x1a1c1d782f9136d 0x1aa45e286430c7a) (w 0x26d440087cb0d4a 0x1dfc3c187851362 0x9dc45e83230efa 0x305448586df120a))) (q (q (w 0x183c0c484710c6a 0x2f433f82c311ae 0x3b46c943af8582 0x76c02c82b303e6) (w 0x23f4281853d0a7e 0x1af43b584990baa 0x26c44eb89b51a22 0xc6c47f877d0efe)) (q (w 0xbf433982771a8e 0x65448589050d0a 0xebc47d86e10dd6 0x242446b860f110a) (w 0x19fc16180bd10c6 0x7746b143d58582 0x181c30683b88c1f 0x11402484b30406)))) (q (q (q (w 0x2f2c37e87c10082 0x94a1dcc755042e 0x10402282030c0e 0xacc33c83b90e42) (w 0x1c6c30782b51542 0xb6c352846b0282 0x1df44d88783017a 0x6dc3c0874b136a)) (q (w 0xa9c06682a50376 0x1dfc51c828f0cc6 0x2a7a022c2770636 0xee631e86890c1e) (w 0x26c405e80cd008a 0x6ec0db82a70efa 0x28e41478663054a 0x11613b831b0efe))) (q (q (w 0x147434285a505b5 0x21c4370850310fa 0x6d4022886d10de 0x19fc33182a51776) (w 0x26d451c828f1a96 0x1df44d88b4d0efe 0x2cca259c2770636 0x2c6c360826104c6)) (q (w 0x76c53c853f0baa 0x26846718aa101da 0x260c28186e1032a 0x12cc4bb89691136) (w 0xa3c6a586050cfe 0x1df44d88b4d13ae 0x98e1ea82770636 0x14fc24c85d50d85))))))))) (q (q (q (q (q (q (q (q (w 0x2a8407681db1392 0x5fc37089a119c6 0x25a44c189590a06 0x274433f897710f6) (w 0x12ce18d877d1362 0x183607784b11521 0x1a146718d1101e6 0x94c3aa4635851e)) (q (w 0x2a4438d83b50c1e 0xa940dd86fd036e 0x5840af828f0cc6 0x6ec07783b901e6) (w 0xa3c33182a5036e 0x11ac2c9415f9362 0x58605e86fd0f3a 0x22c0ae871b0ead))) (q (q (w 0x21b4370887c8117 0x22c0a0816482bb 0x1a942d6815f02c2 0x3bc38183b905b6) (w 0x1cc43c180bd01e6 0xa9c4da877d1362 0x198c15281bb036e 0xc6c3bf8a39051e)) (q (w 0x1d42045c17f04ee 0xacc1dc860f023e 0x18d40ae808b019a 0xa9c5dd81b70376) (w 0x98c2598663054a 0x275c51c89b5169a 0x352c3be877f1362 0xa3c05e82770636)))) (q (q (q (w 0x1bac43b408b87aa 0x3cc159415f90da 0x1c6c3f3860f0dee 0x1a941ca81410b6a) (w 0x33406783b905b6 0x6f468c877d1362 0x198c0bf8aaf036e 0x198c5588bbb051e)) (q (w 0x1dfc4da817f051e 0x1bac4cc42539a32 0x6dc307426392d2 0x1df45578a870e36) (w 0xa3c0a08b170286 0x258a259c0cf019a 0x7843ba87690592 0x3054538882b027a))) (q (q (w 0xa3c06684b3154e 0x1cb209ec6850cc6 0xed41ca813f0e36 0x1af455382db0892) (w 0x9bc4eb882b1a22 0x37d43af876904d2 0x19cc09e8ab1054e 0x261c4cd813d8d0a)) (q (w 0x198c14786e10dd6 0x1b7c09e896a8593 0x198c164896112ca 0x2f4045815f04c6) (w 0xb6a045c3d5051e 0x275c41586bd0c12 0xa9c6fa875f0ed2 0x19cc3428663051e))))) (q (q (q (q (w 0x2abc2818cec827b 0x1dac0a185a511c6 0x1a143318aa705b6 0x3604023833882bf) (w 0x1dd44eb8ce31542 0x33c0af882b103e 0x19cc472813d019a 0x23c447586851876)) (q (w 0x218447086e10dd6 0xb0c05e808b11de 0x22e1ea828f0cfe 0x57e4818d1711c1) (w 0x1dd43b48e3b0549 0x50c3544263851e 0x306c3bf85af17c6 0x2eac15287031472))) (q (q (w 0x20ac33c828f1c76 0x198c06680cf04c6 0xdca164c2f905ea 0xd34396856d07a6) (w 0x1a1c2d6893900ba 0x1a9435483370e06 0x6dc0a1880b1836 0x1df41528323036a)) (q (w 0xb243b689b11472 0x252c13187971056 0x32c06680cf199e 0xbd417c828f017a) (w 0x198c17d888f12c2 0xd360b3895d04ee 0x147428f83a107ad 0x10dc0bc8653078e)))) (q (q (q (w 0x134408189d50f26 0x6d40db80051296 0x25744b0828f017a 0xf5c034807a800b) (w 0x1f3410e828b1d26 0x31c0498053078e 0x5d40bc86530812 0x40c4ea8793086e)) (q (w 0x1aa203dcd1709a2 0x306c2d78235028a 0xbcc05e80050e06 0x223c4b082f505f2) (w 0x26c43b2816705f6 0x5ec3b4882b0ebe 0xa9c51c877f0646 0x9dc331828f069a))) (q (q (w 0x16bc03a8234800b 0x132c71c8de680eb 0x1d84080808f02f2 0x11cc235872d075a) (w 0x5164b080bd08ca 0x7c102856d1271 0x51435281250292 0x6ec03a8c1b0e56)) (q (w 0xbe41798005003a 0xbec447896105ea 0x1d9456e816712ba 0x1da441587670e1e) (w 0xc8c0c3884b02f6 0xd341538a390efe 0x345c13b8663051e 0x1d60808174800b)))))) (q (q (q (q (q (w 0x31ac28e86cb17ca 0x257c2d28503193e 0x47409f81e30d52 0x1405780b90f22) (w 0x1ec4a586791756 0xc8c0bd81871096 0x1da44d8877f1056 0xa9c3af87671472)) (q (w 0x9dc0b3895d069a 0x25a444789650cc6 0xa3c16086df1a2e 0x57417d82f307aa) (w 0x19fc045815f05fa 0x12e403a40058586 0x4741a28e390f6e 0x1dc414870f0292))) (q (q (w 0x6540578001019a 0x8142b689488003 0x52403b81bb003e 0x20a43b2870f15ba) (w 0x105200fc663054e 0x38e4201807588ee 0x4092801f0196 0x34d43af4001913a)) (q (w 0xa940f185550c4a 0x148c64f81b5130a 0x11dc27a401f851e 0xcfc71c83f70972) (w 0xeb400f8001013e 0x18f432086871796 0x198c14780bd0d4a 0x25e413b889d032a)))) (q (q (q (w 0x16b42d785a502ce 0x3a440bc40019336 0x10541fb810f01ae 0x38e425c840309ea) (w 0x7e0ca833f068a 0x7c28d86530825 0x11942358bcb075a 0x1de2d2899b017a)) (q (w 0x14744ad86531911 0xa9415381b50592 0x441587750ed2 0x306c38a872b00ee) (w 0xa3c05e85a50b5e 0x264c17a82f905e6 0x25e433182fb113a 0x617e899b02ce))) (q (q (w 0xa9c1648d1312b5 0xa3c05e87750ed2 0xbec17e889d1326 0xeb400f40778cc6) (w 0x6dc065872d1016 0x2f415282a7036a 0x104a03dc6631326 0x3872092c41b0b52)) (q (w 0x49400f813f8986 0x1dfc191818710b2 0x11cc235807b1472 0x1dc41586a908ca) (w 0x9dc0b389790002 0x1bac33181951336 0x144b589a1113a 0xbe417a815d02be))))) (q (q (q (q (w 0x22c17982fd05f6 0xb0433f82c3051e 0xb24446400187aa 0x33433184a10772) (w 0x220c22588de800b 0x114c1c08a37000a 0x194c281841517e2 0x9c06585a50a3a)) (q (w 0x2eec35486a5036a 0x28e44da82a5054e 0x22f43be877f1362 0xa3c26e81890646) (w 0x34c443840058cc6 0x26c44da8b4d0d52 0x2abc3be877f036a 0x284c17d81850bea))) (q (q (w 0x2f433d800510b6 0x16331828f0586 0x26c4515844b10d5 0x17d4558877d0196) (w 0x11c442d82fb030a 0x7e331828f08ca 0x2ac434480271a99 0x62417d88a305ba)) (q (w 0x9b447388611106 0x7c002827704e6 0x198c283828f0586 0x1de17d8252800b) (w 0x1ee475889710ee 0x1616180bd000a 0x251c045c56d0719 0x2d344c18ca30baa)))) (q (q (q (w 0x1df43c189b11002 0x226c13b82fb134a 0x14477887b15a6 0x1ae4161867f07aa) (w 0x1600084dd0de2 0x2b4c092c27707f5 0x516477897710f6 0xc140b384a11121)) (q (w 0x1aa20a4c1890cc6 0x238c3bf85a7136a 0x524437415d8ef6 0x198c00f815d02ce) (w 0xa3c002814500f6 0x1ae41ea80bd0586 0x1600084dd0de2 0x305444e807711e1))) (q (q (w 0x7e331818908e2 0x7c42d80b310f9 0x1430286df0b56 0x41ea82c3017a) (w 0x10d4267835c800b 0x1584308401f8866 0x79c5a740778b4e 0x7ca03dc6730612)) (q (w 0x51629f853d00b2 0xdec1c0821307ed 0x11e427b819709e6 0x5766d486128293) (w 0x205423182cf0295 0x1acc23c86930806 0x52423c84f70d26 0x52e6d48c188293))))))) (q (q (q (q (q (q (w 0x57e0d881b30cb1 0x18ba0bac4b50291 0x15944a64235878a 0x1512129c8df12ae) (w 0xd72139c4310ca6 0x3332145c3bb002a 0x18dc35442c98976 0x11fc1c742cf8d4e)) (q (w 0x17dc1a9853c860b 0x16bc2d3836e8613 0xc745068c30869b 0x2eca1b9c2fd1422) (w 0x12f43cd438f9836 0x1ad434886f28773 0x15e429e43fb8d6e 0x1643d944a18a06))) (q (q (w 0x38e448e405992fa 0x4c424382d28967 0xccc218413189ee 0x1af43db42d38662) (w 0x30aa2d4c5d50bd6 0x1a1462145ab8dd6 0x15bc3d245f585fa 0x18d622087a48c27)) (q (w 0x26c45218c310cf9 0x1df2353c77d0f02 0x15e428f46a99822 0x18461182048de7) (w 0x1a1c5e5420584ea 0x325c04546fd8d12 0x131c69d470f8aaa 0x6a447c4715899a)))) (q (q (q (w 0x1cae2c187948e43 0x1d660d981af0a89 0x369a3b0cccf1101 0x1a7c0b388bb0af2) (w 0x23240d981ad0436 0x1e56200815e8ef7 0x1dec46887978d22 0xb0c3d088bf15d6)) (q (w 0x3400982c10fca 0x31bc21b479b802e 0x13440818ba10f83 0x160c45d47d993f2) (w 0xc4417d85ff172e 0x27e436c87d91112 0xb0c3d082270442 0x4c00682c10fca))) (q (q (w 0x1f663cd8525002e 0x22ec2c18d651191 0x26c451c877d093e 0xa3c17d8b030eda) (w 0x193c3e086ce8fcf 0x22044ed89d509a2 0x1e8420e867f0fce 0x3416087e50586)) (q (w 0x368a3e0c0170026 0x22ec28f851d185e 0x2c0c3b68a39093e 0x1f643e08ccf1112) (w 0xa3c3cd81e30cee 0xb0c16087a10fca 0x5c0d981ad0436 0x1eea3cdc013001a))))) (q (q (q (q (w 0x1f944548c3b150a 0x5c00680130582 0x2c401383388f83 0x7e412487d9808e) (w 0xc6c6718a9b054e 0x20e43c387750ed2 0xbf414786ab0b52 0x4c00680170ce6)) (q (w 0x22fc33186851152 0x14fc58d85ab116e 0x6cc0d788bf0a82 0x22820fcc8d50442) (w 0x1aac0f185a98586 0x1f940fc87c1116e 0x4c00680170582 0x2a6a0fcc79b11aa))) (q (q (w 0x1f060de82fd1c02 0x160c2c487a30f42 0x3400b8c3b0f76 0x1f9e33188a90026) (w 0x15f42c0877b0f41 0x3400b87e7117e 0xb0445247e78026 0x1e6c46a81f90fce)) (q (w 0xb0441d87e483f3 0xb0c3d088c904ee 0x1f9e00b8013001a 0x8840d78dcf14f1) (w 0x2d343d884f09027 0xf8440987c30bae 0xbf4009800d002e 0x1ec6464856d11aa)))) (q (q (q (w 0x200410183650a5d 0x2d343b88add0fc2 0xb543e185d703c6 0x22ec3d888b70dce) (w 0x23242b682770fce 0x1f9446a82fd0ce6 0x3416187a10582 0x1e8a1b2c0170026)) (q (w 0x2b542c187c3172e 0xb0c3d0836518b6 0x7e446882c10fca 0x1e943cd88d505fa) (w 0x7e6009800d002e 0xd965a68c2116b5 0x98a3cdc43b116d 0xbd43f180f100be))) (q (q (w 0x2d6c3c787db05f2 0xa3c0f187a506ca 0x22cc46182c30f42 0xb043f2866503f2) (w 0x17e00b800d0026 0x150429f85ed15dd 0x6bc02f88bf0afa 0x4c46681f90366)) (q (w 0x1a04375879a80bf 0x4c00680170f4a 0x22cc02f88bb0b06 0x233202fc8cd03f2) (w 0x20e454b40f18586 0x15543b887750fc2 0x3c43d081e3169a 0xb043f285d705fa)))))) (q (q (q (q (q (w 0x232400b800d0026 0x7e4459867500be 0x26c467940f1919a 0x233416087e5169a) (w 0x4c006801704ee 0x17fa131c05f1192 0x10ec0c647b18db2 0x306c39b8703019a)) (q (w 0xa9c0dd806100ba 0x1d7c0ff8203170a 0xa3c46188a90e8e 0x17633182fb03c6) (w 0x175436a84c50f35 0xd2c33a8a510a5e 0x1df402e8322831b 0x634370879a80bb))) (q (q (w 0x1ec446887a500ba 0x98c17982fb1102 0x8840f1855504ee 0x22cc292805f1192) (w 0x1f9407887b703f2 0x3400b88cd0582 0x17646685a90026 0x6cc0d780131a6d)) (q (w 0x29e44fc8d8881e3 0x1dec468836b0af2 0x17445f80f10f42 0x22cc16087e500be) (w 0x6cc0d788cd03f2 0x4c00680170442 0x17e2dd8c9c80bb 0x203c4eb8dab0f29)))) (q (q (q (w 0x197420c82fd0cfa 0x2c6c333805f0f46 0x150411081ad11aa 0x23440d487bd0a7e) (w 0x6cc0098017001a 0x6a43de8797035e 0x5c009800d11a2 0xbec3b087b680bf)) (q (w 0x3400b80f185fa 0x13cc45b418d8026 0x1874220845508b6 0x32742f5869d0c36) (w 0x10642b487bb02be 0x1e9445f8227035a 0x1a7c00b8013001a 0x199c4f386bc83f3))) (q (q (w 0x28d2131c65b0d0a 0x27a459a8b6d08ee 0xadc14788a501ca 0x3425e89c901da) (w 0x110445b866d0802 0x343d288190eea 0x1edc65580170026 0x63420081f904c6)) (q (w 0x150429f83530baa 0x4c00681b3035e 0x22fc02f865b002e 0x63621f88b280bf) (w 0x4c00687a500be 0x6343d2405f802e 0x6be00b8013001a 0x12a40d9c39508e9))))) (q (q (q (q (w 0x2a9c35189a51366 0x1e1c4da89d713b6 0x2064408880f0866 0x35ac33e8499076a) (w 0x22a432d868504c6 0x34200841d1186 0x31dc3f241f98cce 0x2db422f80cb06d7)) (q (w 0x7e44688aa5091e 0x4c00b800d0802 0x32c072836a83f3 0x5c34b838916da) (w 0xdae2008013001a 0x110445b84bd18b9 0x7e43db8ccf06d6 0x5c00682270442))) (q (q (w 0x3400b80f10026 0x12f41b040f18026 0x1d641a980f083f3 0x343d288bf035e) (w 0x17c2a380170026 0x2354180826281e3 0x32e421a84bd13b6 0x3422088b70802)) (q (w 0x6be20e85d50a8e 0xf240858e570c01 0x32e440a8797086a 0x88422088b70802) (w 0x31bc3d281af11a2 0x3400b80f100be 0x5c3d2818d0026 0xb3a02fc013001a)))) (q (q (q (w 0x1e92078c41b08ca 0x3400b818d887e 0x3c20d7c05d0026 0x22ba078c3370a16) (w 0x1a0c0af42218aae 0x32c20a84650d4a 0x57e32f840118f2 0x32c40a8441116d)) (q (w 0x1e940af88d118f2 0x4c00b800d0802 0x20644088769136a 0x19a432f82210cfa) (w 0x3400b87bd00be 0x121c177405f8026 0xac431a88b7090a 0x17c45280e508be))) (q (q (w 0x89c0d681b10436 0x4c00680170f7a 0xd72006c05d035e 0x36bc1c640138776) (w 0x1d7c7018764802f 0x121c20d405d851e 0x57e1cd84f680bf 0x9dc3b589dd00ed)) (q (w 0x6c62c58d16835f 0x12d410dc47709ed 0x1a1417e8abe8443 0xc2c3f942278cb6) (w 0x293a177c0ed051e 0x175c131436b8206 0x43c20b43898aa2 0xccc198832f086a)))))))) (q (q (q (q (q (q (w 0xa3c6744419801a 0x71e2aa81c68a17 0x104a2d4c4bd0861 0xccc59a461d890e) (w 0x148234ec00d065e 0x2c7239bc1d50ba2 0x9142908759847a 0x106421d8bfa8ec3)) (q (w 0x11426287088ef7 0x45413b84e91112 0x10645fd879f021e 0x87409b841709ba) (w 0x6c0b385170e6e 0xdfc3f287a10f4e 0xde434e82c3124e 0x18741c28605066a))) (q (q (w 0x116006832f0666 0x1da452885fb054d 0x175c352882b103e 0x1f0c02287b70d0a) (w 0x59c28b8a930af2 0x119406587a70cc6 0x18142098417124e 0x2fec199832f066a)) (q (w 0xe141bc837f0832 0x15b434e87e5001a 0x1163d282c30f42 0xdfc022877b07ad) (w 0x1e94006838506f2 0x4de2eb8480808b 0xdfc20c843f17f5 0x342fdc38506f2)))) (q (q (q (w 0x1163d28045125a 0x18762618195012d 0x33d234ec4bb19e9 0x60c29d4709896a) (w 0x1a6404d853c8a77 0x17ac2bf864d0d2e 0x398204dc6e31996 0x1b740a447378d2e)) (q (w 0x3fc09983348ef7 0x4ce329843319ea 0x1e5603480630f79 0x1e5e37184871a41) (w 0xb3a3cdc6e11a41 0x1f6e3bf879f936a 0x1f9e16789eb05b1 0xff65b683fd082d))) (q (q (w 0x127a3f9c28f0725 0x204e51c89b515e6 0x331a410c18b15f1 0x3a1241dca39136a) (w 0x2eb42458ded0732 0x220668784b90986 0x28e43bf818705b1 0x26840658663054e)) (q (w 0x2eb41cc845d0836 0x1a92454c4c309ce 0x294429688af8c82 0x80c3a48747136a) (w 0xb544c2834b03c6 0x26843318cc912f2 0x22a427b8465090a 0x15b442c8b4700c2))))) (q (q (q (q (w 0x19e4147899b1292 0xfa41f78bac9177 0x22a4193895a917f 0xb04485828f1176) (w 0x2164440887d1336 0x27fc2964327917e 0x1d1c56e8a51102e 0x22a669589169103)) (q (w 0x193c1d08c810d01 0x22ee20a841b139a 0x25aa45fc90f12b5 0x10ec4ad48c38876) (w 0x16461a985909193 0x28fa47ac55b1291 0x240610c82370482 0x32d2487cb13133d))) (q (q (w 0x268413b856d0cc6 0x244e37586e71336 0xaea493c2d915a5 0xec712496383c6) (w 0x24062c18900930f 0x263e05683c10145 0x268e2c185bd0a35 0xec20b8401117d)) (q (w 0xd2c07d48bf81c6 0x2c431c852d17a6 0x26de33b82a31536 0x1ac432783fd0d01) (w 0x2a6c06586631342 0x90411e81b50546 0x38321fec2a103aa 0x24044cd86b184ee)))) (q (q (q (w 0x78c1fe876515ba 0x23c40da82d5130a 0xff615081d503b2 0x23c40f189b71291) (w 0xae45818c1b0e0a 0x28e44d88a51153e 0x15540ff87490e8e 0xa3c4c9899b04ee)) (q (w 0x1c1647881e30cee 0x46c05180d71d21 0x23d410049018326 0x227442c890100b6) (w 0xae4581882101da 0x28e44d88add0efe 0x198c54d875f0eca 0x78c382860515a6))) (q (q (w 0x1c1614788f10cee 0x1e3447ac4c90f25 0x2cc46ea825d1c72 0x2b4a08cc5030232) (w 0x200454d808b0cc6 0x20843bf87831472 0x464480885904ea 0x328c2ea867f11e2)) (q (w 0x198c55741199292 0x9dc2b68016936f 0xbec4db8ad31383 0x4624e9c28f030a) (w 0x25244e9889d1b7a 0x26146518c9f0baa 0x90411f83fd0e0a 0x7640ea822d046e)))))) (q (q (q (q (q (w 0x46647882a1036a 0x4620ecc1671341 0x261c1fe4119917e 0x4644b586e7090a) (w 0x18448088588e0b 0x8dc11f891300b6 0x25240ea83fd1b7a 0x23c415081b5130e)) (q (w 0x8de147811912d6 0x427d83e7064d 0x11dc2438bad0986 0x22740ca82370906) (w 0x2a6c3af89b10896 0xa3c38289a10cc6 0x4644b588f1036a 0x16ac6b2899a846f))) (q (q (w 0x26c43bf8b4d130a 0x22743af8a3905f6 0x198c2008c891536 0x1c1411b89a112b6) (w 0x6d4478811912d6 0x243c4cf82c3133e 0x41c08487b68233 0xc9e739895a846f)) (q (w 0x15bc281872911e1 0xff64a485471d2e 0x197c4d08d391215 0x24745d647058cb6) (w 0x100425d84b51c72 0x23c40e687b6917f 0xff64a4856f07fa 0x11044b587051955)))) (q (q (q (w 0x3fc45f89c88e0b 0x25241fe844112d6 0xff4382894887fb 0x120c14543fd8232) (w 0x1c1627b84fb08ee 0x286c51c881107f9 0x4640da80cb0e4e 0x1bfc45f843287fb)) (q (w 0x10041fe84170076 0x22fe220894887fb 0xff61fe896b0232 0x10d422983c31c71) (w 0x10c21e1c401156a 0x10da480c53d0792 0x972487c3c50792 0x11fc007405580aa))) (q (q (w 0xd4c58449138922 0x120c23b800e923b 0xa843934987930e 0x1d6200807493a7) (w 0x27fe01d84011825 0x1fca503c3fd0e4e 0x25e40da89850a02 0xff44ff80cb066e)) (q (w 0x35c3db47f3940e 0x281e200843506b2 0xec5038da10fe5 0x1bfc08c83fd13fe) (w 0x29941b447f38076 0x32c50d43698432 0x20643b481b50e4e 0x25e432e8a290cfa))))) (q (q (q (q (w 0x100420b811907fa 0x120c6e043fd8fe6 0x46433683fc8fe7 0x2ec060815087fb) (w 0x16be2d782ce82a3 0x46608c83fd064d 0x562093c18f024d 0x46a175c15305d6)) (q (w 0x7ee02d81fb0d8a 0x1e4a193c1870645 0x1bac27943fd896a 0x140c37946c587ce) (w 0xb1e11b82c68de7 0x33e44ffc4c91c71 0x10041a282371392 0x1f2c0c484e4940f))) (q (q (w 0x266c1f087271052 0x148c43e85831292 0x123c1d284911342 0x33e424c84c9175a) (w 0xb1c11b896b1392 0x119429b80cb0232 0x8de2008a070826 0x1052163c0df10f9)) (q (w 0x78c52c482988fe 0x281e2a78501124a 0x127c503833b00b9 0xab219dc677051e) (w 0x1a0426c800508a6 0x10042c1823718b6 0x1eda11bc6ff1392 0xcec06b898506b2)))) (q (q (w 0xd2411b89791826 0x252437f843519f2 0xb0448582c311e2 0x1a9456942378802) (w 0x26145548c2b0c82 0x1da402e87d71056 0x25e4332849f0eca 0x105c2328337068a)) (q (w 0x8dc00e80e31966 0xb04478890b051e 0x256c4cf84010586 0x13744a4843b0882) (w 0x2378c0a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1157563659410702432),(2,1157563659410718876),(3,1805979735667294212),(6,163),(7,119860593524869),(9,126457864577158),(10,119860593524871),(11,279807698175895001061283725344),(12,119860593524883),(13,702641815212294172),(15,8486470663285670854790),(16,486445391383273513),(21,4219253766397522424581977686638737),(33,886454532439467931273647169540),(34,80273342496881),(42,8560329705973257404567),(44,1148550411634647175),(46,11400551763843016368132),(47,123708212748436),(57,126035128835749417312296977),(58,123709756727444),(59,111225787599531549271654441),(61,38387896273771601955954735),(65,108313439240333),(67,389300641935232441916208542080267184160785),(68,522465389087809556),(69,111225344864155832655675433),(75,8191286701821508419719),(77,77077913371531361771659426),(89,69825498357791),(92,1932092070642745363),(94,67),(98,12081062043),(99,116010960257179),(100,66196437058138960729112723),(106,118209647952019),(109,15302303891),(116,108203399286036679835312166),(117,896315842521899142),(120,14020192097490365358117),(122,886400735277397600362601693191),(124,71946858848762099119222168868694114344),(140,17047003262),(145,125908846616709),(146,34155881083294467783729181),(147,999920074226901139),(148,5131994375935777747448446611333268),(149,66499000473372251483439244),(150,77078319244940828349309135),(151,68010157747890537482051728),(152,77379554490073567854813330),(153,125909316911319),(154,77380661420845722727334094),(155,886403455692537632955101274185),(156,139103523110999),(158,4686036006802215575572),(159,8302025738897511932049),(162,8781695141208057561256),(164,1153060607929073883),(165,11843318661460032880681),(166,197370860421158),(168,6936696433976968110220),(170,9408848406517640323168),(171,5192928284428276736183200992444572),(174,11843318662559812943920),(175,9445746397715266904224),(176,2535563671855190644012429787316228),(177,14765711381),(179,563012082606710825),(180,1720444885033295959),(184,75264413966151874183225470),(186,1153060607929049303),(187,4503234731298638601069813579309198),(190,51509735027119074365772026651791638532),(198,657599221734514775),(208,8412679160296561352741),(209,138554573168781),(210,1148550411231920335),(211,13208413748962578186278),(212,16979533911),(213,9298167939327006572677),(215,4612235519711716876329),(216,77078208559971686953001128),(217,269902968640626434001976442908),(226,10773348923201055662084),(227,15237582624166085640233),(229,210015244730462),(234,810742502202318980),(235,1153060606586691772),(236,76776087272057784441937961),(245,10847144917140509089798),(248,1040455772629491847),(249,95668787273862),(250,126455515504774),(252,1148557009174143191),(253,767571186850488053669044723721),(254,140202162643094),(258,31434764813860839438417937),(259,69521167673662054836912276),(265,140754468872411),(266,6247269390239409425124506778877958),(267,1769972931565568044),(269,1153045214564933792),(271,130870573927336648808742953),(272,1153045214363574432),(274,170435509993494),(275,945901049773382152848914956401),(276,38387232159428960533610504),(277,102266259734690),(282,77380144848943670346965168),(283,139654150996065),(284,77380587593335930254500013),(285,9445818464106941382829),(290,8744747577974843482260),(296,108202661339683947062591529),(297,9150611998933997396054),(302,8560329705973257404550),(303,51509978373944357292863059640782471172),(305,4686036011203483729982),(306,3800484190580187242537),(313,8781690632659889864870),(316,136905372737705),(319,8892168410377017901201),(325,1035947775090065607),(326,136354475212887),(332,77075699505508196780597405),(335,102266662445202),(337,169328347742228),(340,11363649242107862130708),(341,92368976379944),(342,14765670557),(345,170428463366166),(349,1396180759227973654),(350,15643410979491829563423),(355,139647976980508),(356,9445746393866841620625),(357,76774980697122785281097870),(359,208915598770268),(361,8191322731717166416004),(362,140754200355045),(363,633901773933556344464017268898),(364,175929444081696),(365,1711436586065690677),(366,35062427716426863030337565),(367,1720444884563509307),(373,623988277361513036796581281932),(374,138551150149788),(375,373896279723601161868227813407),(376,1153060608666992797),(379,1657456611449176161),(383,63477898215840277688793395428265082942),(386,140202430685341),(388,9408884439714182652111),(390,1148522919883980959),(391,77078356066364783519350943),(393,76774980683611986398986382),(394,98964167385140),(395,9335178533710866424028),(402,1117020816129425449),(403,175925081907217),(404,1715937986401435752),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(412,252559716987521837668862312452),(413,3800484182883404521513),(414,7221300425026880611669835067326469),(419,125358017388676),(422,419248647587069647715527696895909065539590),(424,14020336212679850819691),(427,8781690634858375987335),(429,2924855),(430,126457663250566),(431,126458200121478),(432,1148557009174143198),(434,31133566489232894494941225),(435,13909417045911195541545),(436,628946386297930153534623686821),(437,123709488152735),(438,122060220801231),(439,51177630844841241789245522049671249926),(441,572025878327066646),(442,15053020595190753755202),(444,923326993851793540),(446,20771337609745775615891122542405337132),(447,932334193106534532),(449,1787976885251268612),(450,986377388634980484),(451,38388007003783337568174172),(452,4686036011203685048382),(454,111225344864159682557190192),(455,122105861690087993613058070),(457,257522057164172478927826354196),(459,8214655695967844510660144619077663),(467,1720444884026662943),(471,9482747918919911505949),(472,13577312604388730724400),(473,886458764233279465124794974246),(476,1148557008301646014),(481,571997517307447887335921991812),(490,1157563659410702388),(491,1008926177124515936),(492,85771571437601),(493,8855473082259450224692),(495,262463237744553761983627837444),(497,108203214782563847118413862),(509,76473708756679523212951740),(510,123709756727446),(511,13208440776058035019846),(524,118207298977924),(531,311994441502579288907440308268),(533,936835043887792261),(534,9187550532977523703905),(540,70126220933327874010955926),(546,139653412757623),(549,170430141186079),(551,8053489704),(552,130568489947322884614144026),(555,175928370511901),(558,140754468610253),(559,14765711541),(560,14765711517),(563,1783483730783223852),(570,262472305979671133941301526556),(576,108202919607636519910301769),(586,9445872513899338244253),(589,14093884494344469831742),(592,1121527164602982598),(601,8449622215535994978509),(618,1017933926403367090),(619,176480139796511),(621,454897650782044201),(628,391842307860848669),(629,8486502191235264528518),(632,13577312605488242360361),(642,169333179719700),(645,531458844447211542),(648,107598678045244540498288645),(651,1026940575633997924),(664,16980263069),(667,14430011540),(668,21476155454),(669,4686035992507624710161),(687,9150666049822886010953),(693,13872514559911377379369),(696,68010231742057156204273716),(697,67103316016394208050987140),(698,103915929854108),(710,92365487005736),(712,8892375605650516533455),(713,126112335646474244),(716,569488085552399661013181997104),(718,206716307046501),(719,3456776136663793517653618919299081717942468612),(720,175929444253741),(721,14905478176593219559468),(724,1148541614467727558),(725,136905372786913),(727,1711436585461579821),(730,13429734148748914294828),(731,2515296122367639844610651296153604),(732,307042076661112988414421516332),(737,12819210398),(740,140204712960225),(743,5172640921855542095617425226956956),(744,1135039063399170220),(745,1135037413527748780),(754,13503521126143398363182),(755,13503584177088541343783),(756,38387674840762030303215636),(759,8892375605650314879142),(761,16980304029),(762,572025879736918064),(765,5977402679103629238345),(766,1148555357825917087),(767,77380661434356521609183406),(768,1144046262788145326),(769,1144045712428351662),(774,34714098374253732081288633675789849248441403891718),(775,262463237744544753136515039236),(777,5387052824449145184297),(782,1013423726283423879),(784,92367097618472),(786,279808000370424893023302664236),(787,170981641928745),(794,657599221734514785),(805,126451958202455),(808,1139533865859792992),(839,1148550411231879313),(845,37783433390979284707196964),(846,1013428127752904839),(848,1441205211233591313),(851,11843354695754609836054),(852,11843381719552337100862),(853,572025878662783014),(856,10920981455021548027940),(861,125351037247575),(864,1720444884026638398),(865,4685968442362444513312),(866,9187564039927511089359),(867,1148548761762881695),(872,1153061709319626942),(889,1121523316177797284),(891,1751936540138848260),(892,31435797858557162812678176),(893,1769950938648330244),(894,37783470270965980770877486),(895,1144032512986611838),(896,1751958533056086060),(897,1823994134176776196),(898,9445768917363543564448),(899,1842008532686258180),(900,1013430327111729287),(901,15385147571205036220436),(902,97020650924106379396956198),(903,19608405122490663825724948916166008870),(904,11843318661460032880688),(905,126113435359428612),(906,9408843898519966613556),(907,3318031),(908,3481873),(909,15237560078127449128986),(911,3318037),(912,1139528365549494324),(913,3252503),(915,139647976980532),(916,8560329705974398263431),(917,616566985794377865346520776836),(918,262470492037476332793191841836),(919,3547421),(920,3383583),(921,3514655),(922,71637304344289428509073540),(923,140202900938930),(925,63478060952964682481485132554750771262),(926,3252517),(929,71637304308265030409142420),(930,86441664369572614550798343),(933,3449129),(934,9445818464106941358256),(935,3547433),(936,15385134030717125541914),(937,531452245901025302),(938,1783483730447679532),(939,1819512527466643500),(940,8117346605888185802900),(941,14499618272979467206722),(942,14942340130748496445506),(944,567044850418962585529831628948),(945,9371954918371362455710),(948,3547445),(949,1711436586065731685),(951,3137847),(954,3547447),(955,126035018231867610875183154),(956,17614319690372888063741565640026431525),(957,1148557008301703387),(963,3547457),(964,2150098843603384418180325745795078),(965,117659824562228),(966,117661570228361),(967,31133566489232893689511958),(968,170430141087763),(969,122060489285782),(970,963850594338021462),(971,1148550411231420573),(972,3318105),(973,9408960997608909955229),(974,14610298737421724516418),(975,229256563884124),(976,756685010740740136),(977,1026900988382969956),(978,80273342496840),(979,1134987379439861884),(980,3383639),(981,3449175),(982,103669742931986837978726438),(983,3800308528752095395862),(984,77078356174462170967818414),(985,1148550411634647206),(987,1143994578694602878),(988,1071984270166999175),(989,1080944183911415920),(990,963850593599782998),(991,139103322169540),(992,4685995468910628347945),(993,1035908187637710950),(997,3514721),(998,1008886589873487968),(1001,3416421),(1002,122060220784775),(1003,3481957),(1004,252559716987521837670137520149),(1005,176480005750876),(1007,3449191),(1008,3481959),(1010,810728206269186100),(1011,4612194984565083021344),(1013,13577366650332836864017),(1015,126458266828947),(1017,1153054010859167904),(1018,4169419053361137000486),(1024,3481969),(1025,9408979020803848028308),(1027,1022575349041176426090307477557),(1028,38387859407305048609521695),(1029,114856402354971227422957684),(1030,4464643554372395335712),(1033,126035128903316607137652777),(1034,139103322128532),(1037,1148557009912176828),(1038,15385052987364913618985),(1040,175928370339857),(1041,125352446599209),(1042,1855549574849921128),(1044,120410617389204),(1046,3137845),(1047,51177630859696522260652070948608983044),(1051,8781695141208057888974),(1053,15385147571205036220452),(1054,88512699531280),(1055,9335137996365679403184),(1058,227057674674207),(1064,14020088513050675290157),(1070,1153060609606910157),(1071,1117012568181407864),(1075,2150190453584585897409895756611588),(1082,1711437685778710636),(1087,1153054010859307153),(1088,89767206749933991480573990),(1091,1148557009375502556),(1092,711649014467035166),(1098,10920981455571303841800),(1103,990891434696556676),(1105,4612235521360111583261),(1107,572017632325533727),(1108,9445872513350320791700),(1109,4686036011201939808287),(1110,14095005895601098203239),(1111,1711436585662963804),(1112,4686017994055791935519),(1114,544999333565816861),(1116,114861087508179586827198532),(1117,9445872513350320750740),(1118,4612208498112744235040),(1119,139646433435745),(1120,1612349146651205673),(1121,1144037459110846537),(1122,77380144857964065217847501),(1123,139103322169492),(1124,1144031961552789577),(1125,77380587629366377950445736),(1127,125352446558295),(1129,314472437459597813035794153510),(1133,1148541615004549255),(1140,13577312604388730732561),(1146,120410952949910),(1152,70126220951342273326080198),(1153,139649251532840),(1159,131406069620886),(1161,121509860581509),(1163,9445872508401713160340),(1164,140202833797270),(1165,3209972182147781599249),(1166,1040455223410835663),(1167,122060489285767),(1168,1387164214124453908),(1169,4464643554372395450400),(1170,13134545706772720951337),(1171,96723548317089805455663136),(1172,92368977051688),(1174,1116972980930379896),(1176,126455112474729),(1178,1035926876180766772),(1184,1819512526996881452),(1193,123705862897680),(1201,11437512807084357656598),(1208,277331515939669825596911108140),(1214,1148550411634647238),(1219,123708883902597),(1220,88517128732700),(1222,98967322140813),(1223,7637744768020833730696),(1224,1387137825308483604),(1226,13208364209916567142441),(1233,9187564042126802657476),(1234,21475090461),(1235,14093884498194169839678),(1236,1720444885033271327),(1237,6383316631413488566420),(1238,1148536116574019782),(1239,886458764233252442975060148246),(1240,3383607),(1241,1720444885033295903),(1242,3416445),(1243,4611965270744698748960),(1244,9482765963555997745204),(1245,131401304367238),(1246,14093884498193834369086),(1247,1153061708313116883),(1248,34156213124698790477242400),(1249,544759509646406076895413289100),(1250,227057674731542),(1251,1116968033195065393),(1252,14899929238),(1253,16846127252),(1254,1153060608667254932),(1255,1396180759832076310),(1256,1396163717401845791),(1257,139650124652670),(1258,140202162667679),(1259,3383679),(1260,3137917),(1261,83021986971678),(1262,3121521),(1263,1148557009912430812),(1264,71334740735372763992096820),(1265,8744567407048492089396),(1266,108203214782563847118823494),(1267,1724945185656176744),(1268,14765670581),(1269,3121473),(1270,13540387581146570522690),(1271,1148557009912299708),(1272,314474552489441286233616810015),(1273,1153061709319864508),(1274,1013397337400311944),(1275,633902378027486230457500319903),(1276,140204713124072),(1277,6641503475754548494366),(1278,1148557009039925468),(1279,8449613206687204286623),(1280,2548021),(1281,9335137996365948010692),(1282,3137895),(1284,3137857),(1285,1026943868463816800),(1286,2629943),(1287,37783433305389451108974621),(1288,4686036008453496356896),(1289,85769960357916),(1290,9999646748),(1291,122060220457095),(1292,114852565098911131373248581),(1294,1153045213624926303),(1295,76473745582598280105418804),(1296,136349442048052),(1298,4169419053360532946964),(1299,87971467542664),(1300,1144039658134380649),(1301,14765711508),(1302,125358352932996),(1303,3969690555134157295794631275832247299990831150),(1304,139654620700759),(1305,716158662482231432),(1306,981897982156251268),(1307,126458737123534),(1308,3416373),(1309,572010482345754653),(1310,210560637861920),(1312,88521222914078),(1313,3449209),(1314,3088705),(1315,1026907584580100126),(1316,125352446664809),(1317,1153060607929073823),(1318,1013396237888684168),(1320,3383655),(1321,1135039063399170237),(1322,139654687866920),(1323,122060219670551),(1325,140204713017569),(1326,9445872500154973159629),(1327,1153061707440586911),(1328,123153356161064),(1329,21475876912),(1331,2531625),(1332,314474553411886589506170372158),(1333,118207634505758),(1334,531458844447260704),(1335,2271904730338006202848682145497134),(1336,4686036008453496258598),(1337,1711489362825265268),(1338,1139543212245655721),(1339,77380587593330983257620649),(1340,1121523316177813670),(1341,14020088513050675257377),(1342,4462669911486872350414054800654482),(1343,138553766912117),(1345,170432825540646),(1346,136905372795105),(1347,69822344118304),(1349,1441221706256875551),(1350,1153061709319880926),(1351,4686022485557972975654),(1352,4237560836368527143661732561939059442133909510),(1353,76171182117838041390874820),(1354,1878069772278464604),(1356,76171182117838041390874757),(1357,169332575739940),(1358,107598936367221066481573924),(1359,1396180759832076326),(1360,170432825565222),(1361,1085497268072390852),(1363,1711437685778710620),(1364,107598124629397786098835497),(1365,1148557009375469775),(1366,13503584176538181550119),(1367,4279923877417926819872),(1368,4279923877417926787092),(1369,633898146676441616215547707565),(1370,8523395679379461947524),(1371,1148555905367113890),(1372,4612235521360849780768),(1374,14020088513050675388461),(1376,69822545444896),(1377,6641476438213530296372),(1378,131956831232041),(1379,11474343214599618478088),(1380,131956697145449),(1381,16644751479),(1383,7708197100478817968404084491591716),(1384,9482747975546707083364),(1386,139104932995303),(1387,1022576860013929463193266626622),(1388,9335097462319832473764),(1389,1720444882952634419),(1390,3481897),(1391,170430141087775),(1392,1153061709319880894),(1393,14093623317),(1394,170430141284371),(1395,1044961022799282309),(1396,572025878327115808),(1398,118211593625623),(1399,117661570228358),(1402,7674566190327676371077),(1403,125908846542981),(1405,115458654150789),(1406,1693419988264484965),(1407,1134986279256465449),(1408,138555176222760),(1409,1396180759227973663),(1410,14020088513050473963612),(1413,8560320698774472663204),(1414,1032535088169153298034665529380),(1415,44734867520723646128136209),(1416,1013423728967811229),(1418,14430027926),(1420,9445881521098324426911),(1421,1144046262788087982),(1423,108203214755541698256355366),(1424,1720444885033213983),(1425,7748766872050815147554488925601854),(1426,9445818456959444705440),(1427,9445746393866908729503),(1428,9445818456958974943392),(1429,1153060608667295932),(1430,107601666485341776270606372),(1431,126451958226985),(1432,1044962122310688903),(1434,14094467253),(1435,2535603292889062655211326757535792),(1436,1153061708313157822),(1437,14430011573),(1438,9445872508401713160401),(1439,1067447680156934276),(1441,75264192600716641195188359),(1442,1085494519158849702),(1444,1080950779504418839),(1445,1153061709118161007),(1446,1396172513494868009),(1448,1148541614467727510),(1450,131951059410985),(1451,9445818456959444811983),(1452,15033376855),(1453,13208332683068834390057),(1454,9298239956233342033961),(1455,1153045214429700129),(1457,9445872504553489531099),(1458,14093884498194169970750),(1459,9445881507354093740240),(1460,131949516365865),(1461,1134993975838171159),(1462,14094540948),(1463,1116979577060253719),(1464,14093884496544566927422),(1465,14093884496545103724606),(1466,123159664599136),(1467,14362288225),(1468,10603790399),(1469,125356406153333),(1470,1026919679208005684),(1471,1135032458745421929),(1472,596749970605233053198351302801),(1473,72241878051680067519840390),(1474,11363716796102272720937),(1475,139103322169365),(1476,7932901679850289528979),(1477,1026940575902449812),(1478,1117018059497611305),(1479,9445881522746920779935),(1480,633902378470194573580564201502),(1481,77078171589914098054824056),(1483,463926291117547561),(1484,108313439338637),(1485,38387564200843728252035101),(1486,1153045214430617760),(1487,71335183677961894102401192),(1488,1148557009912447198),(1489,9150589481488032718968),(1490,74961333861926786544353400),(1491,1396183512369315878),(1492,572025879736639541),(1493,11437512798288063307783),(1495,125355600846953),(1496,77380144799411770892746909),(1498,1589840493758890006),(1499,107599010140684363347304516),(1500,123708817047700),(1501,208924121661547),(1502,1711437685778686053),(1503,15302434957),(1504,1711436585663029340),(1505,968387732626989206),(1506,1711436585662906427),(1507,9150580475938179620984),(1508,9150553421901131186296),(1509,309519165997544756919495245870),(1510,1148557009375576286),(1511,1062975421308903557),(1513,108203214755541699262603271),(1514,69822545526806),(1515,299617157098871729127997325380),(1516,9298163434072474353694),(1517,1396220895764561958),(1518,77380661380308928101482672),(1519,1008898681346793512),(1520,98962556772404),(1522,108312969494662),(1523,1026940575633998021),(1524,122060220211335),(1525,1040455223410417811),(1526,118207567093831),(1527,1720444884563640379),(1528,9298167939327006572692),(1529,86871083065377),(1530,62871780364728737918419079),(1531,2271899778577775274351287710793772),(1532,277332120402588641210264829996),(1533,981902380337037398),(1534,11843278096073809510408),(1535,31434358922440823179313160),(1536,77380587633858430155210914),(1537,76775054655263353682968724),(1539,2576128491667288936085707345477676),(1540,1013429776952729733),(1541,3800484181232660586504),(1542,1153060607593316540),(1543,1139547059999326328),(1545,125358419640452),(1546,572025879938170912),(1547,9372080983420290474079),(1548,13577312604388730732585),(1549,222108462866476),(1550,9408961006405741690977),(1551,77380661366798129219485894),(1552,2941239),(1554,1720444884832075838),(1555,14429167637),(1556,1004420922859913246),(1557,140754200436967),(1558,140204444623079),(1559,140204444623080),(1560,170432154550294),(1561,1044962122310926447),(1562,1148557009912316094),(1563,111225787599528250737033264),(1564,1080987069898653895),(1565,4686036006804967145525),(1566,1040449725516660871),(1567,13208337187768711561257),(1568,1080983771162443888),(1570,10921017483819036778504),(1571,15436906723),(1572,1135026966690889852),(1573,3800245474508417523734),(1574,25703202864),(1575,14698111124),(1576,170434436251686),(1577,1144052860663341242),(1579,14093884498194169970782),(1580,1153061709319905485),(1581,139104932995304),(1583,130307430326404),(1584,170431214927919),(1585,11437512807084156174343),(1586,7674638256168252850309),(1587,9150566960191495512184),(1588,140202431144134),(1589,9408961004756541432034),(1590,131407076188294),(1591,131407277514886),(1592,14966907031),(1594,1116985626119446648),(1595,66527433236500),(1596,169332911284244),(1597,1724947384947843173),(1598,139103322013844),(1599,9445872513900143747292),(1601,77380661420841873899577478),(1602,77379554422519023688474774),(1604,123709488251039),(1605,6198754580444501057576),(1606,1724948484660822108),(1607,1035946125889290374),(1608,1139542661549391900),(1609,14093884491596093440062),(1610,1139537163991171100),(1612,8892375604550803300525),(1613,9445872500154771439775),(1614,1085497268072390820),(1615,1121526065091354820),(1616,14093884498192559169598),(1617,1121527164602982497),(1618,419247151880939452737499316630907215060998),(1619,14765711556),(1620,13245334269154263154750),(1621,206716307144808),(1622,3088695),(1623,1126026915805282482),(1624,131956831363177),(1625,14765670533),(1627,1873563973359403112),(1628,14899929286),(1629,1153045214564941973),(1630,1035947774888738918),(1631,1153045214564941983),(1632,123709152272532),(1633,139104932995241),(1634,716158662347915399),(1636,3837377660034230853640),(1637,9445881521099398504670),(1639,17114521759),(1640,4462669916623847844076646281920645),(1641,14765162643),(1642,15385147558008279416877),(1643,1153061706366836926),(1644,9445881514501254799550),(1645,9445881516150522241214),(1646,140752589553821),(1647,5172633491494854327299237135769750),(1648,175930383532063),(1649,170432825565206),(1650,14020097521899533074524),(1651,1139548160517439645),(1652,531458844245884950),(1653,1148554810352263394),(1655,138003609215111),(1656,196266382622740),(1658,122060220809351),(1659,1441185968370745361),(1660,118211594543254),(1661,139102650998932),(1662,36574359997418663529668637),(1664,131406002446470),(1665,1085491216597000332),(1666,1148544913002610895),(1667,1153061708313157854),(1668,14093426709),(1669,108207678930658481849253958),(1670,1121528264248836324),(1672,210015244755038),(1673,15101255839),(1674,9335137996365948010660),(1675,140204444549345),(1676,175926021447709),(1677,13577312605488242302993),(1678,8892344050210917433480),(1679,81921737293877),(1680,9445881507354093281437),(1681,15101214877),(1682,175928370397215),(1683,14899929223),(1684,14429691997),(1685,9445872513349582594196),(1686,118211594469511),(1687,1139543212782297220),(1692,139103322169525),(1693,981897982156111924),(1694,1400686012485501032),(1695,38387859407305048609513501),(1696,139103322169477),(1697,123709488013469),(1698,10920940921525658525704),(1699,4686036006804967112752),(1700,981897982156013608),(1701,3726521555206640369705),(1703,139104932921569),(1704,38387859416312250951516198),(1705,13909417045911195402281),(1706,29059178544),(1709,9298167939327006965956),(1710,279807395833728110513388732462),(1711,15089936610131060293671),(1712,126457663250575),(1714,175929444253737),(1715,1711436585663037499),(1716,14093884498193834369118),(1717,4686036011203080994878),(1718,227057674960990),(1719,175926021431313),(1720,435612607289646074475240797942137170837510),(1721,107598678058758090038738980),(1723,14315123785353289572356),(1724,1387164214124494893),(1725,123705862881296),(1726,111225344837137533896097839),(1727,6641507992001781465140),(1728,115457101795695841719599151),(1730,8302039248048468779060),(1731,11363716826888799666221),(1733,5111761501465224958596606862622853),(1734,8855247872040303894580),(1736,1116980128896811128),(1738,9150598490336890331256),(1739,9445818456959310102673),(1740,9150598493085333971064),(1741,631425893449098665299302154399),(1742,9335178533710396661980),(1746,623994323909329235073576566948),(1748,3023169),(1750,9335065932723052249140),(1752,1148557008704381135),(1753,9408956494009484279928),(1754,108203546837467422882717769),(1756,9408915964910768808070),(1757,71946818278980552635422414790740557830),(1759,74962293160180313788874872),(1760,9445818456959310471328),(1761,1121524411662205030),(1762,2150190453584585906418744278794244),(1763,4169450606598088540208),(1764,9335169517714511872120),(1765,32038969473756369778688004),(1766,14093884491596093440031),(1768,68010121075103512023670824),(1769,117661570228367),(1770,8818584112557280452758),(1771,1121528814003601508),(1772,126459139006569),(1774,119860593524808),(1775,69825296908320),(1776,810742502202318983),(1777,71335183677961894102442152),(1781,77380587633869427754893521),(1782,1153045214430625949),(1783,860291444757594268),(1784,4686022496006085001264),(1785,89464347903039054343880711),(1788,9150242665829321703544),(1789,14020088513050473570349),(1790,1711436585126035509),(1794,1030001780055867147484760784937),(1795,11474370266987869290537),(1796,93998336375069806460190758),(1797,292185285143130395669453750310),(1799,720658413684662405),(1800,1148554809681158351),(1801,170434436784181),(1802,1153045214430625941),(1803,8412526037910505988148),(1804,1878056573507805204),(1805,762603104460553606615871422470),(1807,1139532215585407016),(1809,16979828883),(1811,1044961022799741061),(1812,1157564208629399648),(1813,67103020796430335752716433),(1814,68009715161141307633746065),(1815,13577312602188096577573),(1816,1044962122512277637),(1817,5192923324204900933564548378787892),(1820,125908712800453),(1821,51509734987502575367690101888523583492),(1822,9445872513349582594236),(1823,125908243038405),(1825,1139532215585505332),(1828,8302025713058183258245),(1829,92368641335345),(1830,131952670801969),(1831,122406174444905658178387972),(1832,123155302629472),(1833,62870046294216368882516103),(1834,74959636536262336344899704),(1835,139104395993248),(1836,1139536065151516876),(1837,169331569106985),(1838,65894242622850078675615876),(1839,11474338740137854574621),(1842,9445872513899271258322),(1843,77380661434356521475211412),(1845,77380661420846272550281435),(1847,1008927276904005728),(1848,139104395993233),(1849,139646433435735),(1854,1139547611097506017),(1855,131956831748201),(1860,4464580491329805754397),(1861,166648580784930822),(1862,1769972931901112364),(1865,72544109497576526230200526),(1866,8412417925680925843484),(1867,1144040757646008425),(1868,1035926878462746676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128202fc0df00bd 0x1af20b8c50302e2 0x275c0b08d11076a 0x1df401380cd008e) (w 0x26dc5588ce908e6 0xa3c5438c15063a 0x198c17e86730d0a 0x12864d581d4893f)) (q (w 0x10a24d5c2fb13a1 0xaf43d687e1163e 0x19c447781e30ab6 0xaf61a580f7095e) (w 0x33da04ec09d0855 0x1b8c5ee49d18306 0x2e641d48522940f 0x3fc21a43a9810a))) (q (q (w 0xddc1c084968a47 0x288e2b488f69437 0x114c1de839b1a75 0x11c450a8414947f) (w 0x31ec47e4a4f88ca 0x2ee252cc6851a22 0xbf46a34a65867e 0x1840c38bfe9503)) (q (w 0x335c1f482f31086 0x23dc24184771a76 0x242c2628a5f09ee 0x65413b85551502) (w 0x2a2616a88ff03c6 0xf9c54bc4771a75 0x1fcc6c284fb09ee 0xf545448905154b)))) (q (q (q (w 0x113c43181950d3e 0x326c7194a898cf6 0x6543738485143e 0x1bac0ca8aa4943f) (w 0x2aee6468d10954b 0x121c5328d8509ed 0x24240ca8a8901be 0x1e7c3fe4a89943e)) (q (w 0x242c52f83d11832 0x23f42d385610bea 0x9dc50f89091512 0x19ec2278aa5120a) (w 0xfbc1f48d3a8f3f 0xb0c31388d6957f 0x4d2566c583120a 0x193c4df8c6f06aa))) (q (q (w 0x3b425e8433086e 0x2b3456f82b311f2 0xb0c46b81e305f6 0xd562c182d511fe) (w 0xd561aa8a891109 0x9dc1aa8a811215 0xb5447f82c311ae 0x242a1aac583120a)) (q (w 0x17244428a151736 0x23fc47c8a1f1152 0xd5413b890905aa 0x160c48282c311ae) (w 0x13ec00984368b93 0x37c250fc4bb0faa 0x1abc4f0868305fa 0x24246d68d3b0b8e))))) (q (q (q (q (w 0x4441dd84369503 0x2a2625d8b9d09e6 0x242c42180610451 0x287c0fc817b033e) (w 0x9dc47b88ff121e 0x18456341f9920a 0xb2417d88430566 0x3b40818111110a)) (q (w 0x17240ba8a8103f2 0x23dc1aa890904ee 0x19ec2a38583120a 0x23fc16188d703c6) (w 0x2a0a0fcc68105aa 0x19bc0f1855507c6 0x19ec22743558bae 0x20cc3ef835507c7))) (q (q (w 0xbf44de88390eea 0x1b8448586e71212 0xd560fc86eb120a 0x2ad424c8c4d1a21) (w 0x1d8417545c985fa 0x37403fc07f0686 0xff469d848b0b92 0x9dc2818909114a)) (q (w 0x33422e4c19b11ae 0x5623b0c37b0916 0x2f9401a851d14a6 0x1d8469d8a9308f6) (w 0x40c07f810f0832 0x2d0c12e83530b92 0x1b8448586eb120a 0x66c2bc85030586)))) (q (q (q (w 0x1b9c1aa88ff07aa 0x8640a2441983f2 0x2bbc28e83c50ba2 0x15402b8a9317ca) (w 0x1fa0a2c00b0a06 0x1fe28181450916 0xe840d18a5302a1 0x30425086f30a3a)) (q (w 0x43c02b807f0fca 0x140c16186eb00aa 0x23fc1ea819b0af2 0x10640fc86e706aa) (w 0x9745888aee80ff 0x140c1618a271662 0x23fc1ea819b0af2 0x10640fc86e706aa))) (q (q (w 0x17d4484407f80fe 0x19bc65488c08183 0x1fac6d489d0828b 0x7e63ed832682a3) (w 0x2c121aac3011421 0x106634289a913b2 0x302a250ccb911f1 0x23fc49a88f700c2)) (q (w 0x235c03f88fd0afa 0x9d468b85c984f2 0x13f40cf87619086 0x1b8413c83ed11ae) (w 0x23dc0a889e0926b 0x190c6744151873a 0x19842d38ab91353 0x2784733890893c3)))))) (q (q (q (q (q (w 0x3dc0a884fd022a 0x23f433d82fb0cf2 0x24d448286e100fe 0x5460c1890b11f2) (w 0x24d60cf8abf09f9 0x210c161815111ad 0x120c48586e1126a 0x12f426088851a76)) (q (w 0x54648584c5096e 0x121448486611575 0x54424c807f11fa 0x1fc52c493588ca) (w 0x365a4f0c1510932 0x28244e84a11833e 0x54424c830b1a22 0x2a94442827911ae))) (q (q (w 0x24143758a111086 0x1a020a8c93513c2 0x45451588f90b92 0x284442182751cae) (w 0x2424373844f126a 0x34ea2e4c67b02a2 0x2e746f5845d0d26 0x1fc454811509fa)) (q (w 0x54448486e7126a 0x32ec45441518b92 0xbec6e345c9890a 0x13cc0ca83d1110a) (w 0x5fc442493589ee 0x121c3cf88630fce 0x24242d3893508ca 0x113c2b082770b92)))) (q (q (q (w 0x54403f88fd0cf6 0x3fc3f245c9920a 0x54443f87608f3f 0x1d862e4827911ae) (w 0x242c29d81391211 0x2a94442807f0ec2 0x54443f884304ea 0x14ee2e4827911ae)) (q (w 0x1d1c21b89b118a1 0x78c60582030692 0x385c03085ab11fe 0xbec29d88f911ee) (w 0x235c442884304ea 0x172413c8aa510fe 0x5460a8807f11fa 0x30213cc1050f3d))) (q (q (w 0x9dc03f88fd0dce 0x1b84485867b089e 0x1fe0a886eb120a 0x30623e847f07a9) (w 0x1fc47d82790f15 0xf5621d88f882a3 0xf5447d453b86a6 0x210a3b0c8f70b93)) (q (w 0x271457a877d0d42 0x126451f83cb05f6 0x26b421888851216 0x23dc29d87610206) (w 0x2db406080351a76 0x1fc47d8cb3082e 0x54416188d701da 0x10b2060c1110d02))))) (q (q (q (q (w 0x194c20080551a02 0xb0c03f88fb0182 0xf52060c1510012 0x1fc47d88f70a6e) (w 0x1d8668385448a77 0x172647b807f0b91 0x1b5c48584a30831 0x242432c829f05a2)) (q (w 0x31c45c5847d08aa 0x23f429983530a6a 0x2ed427242d188ca 0x242429888630312) (w 0x26b448584190616 0x10c424c84531716 0x1724081888505a2 0x3b4232853b081a))) (q (q (w 0x15e447e81510016 0x23dc2be890507c2 0x30603f88fb0182 0x23dc0608a2b07a9) (w 0x104a060c07f11f6 0x131c71c8d3b091e 0x242436c8c350da2 0x16940a541518802)) (q (w 0xf840c289f30642 0x17cc47d888502ae 0xbcc13b807f199e 0x241446b88f702a2) (w 0x151c2c185790b0e 0x52e48486d90d02 0x11f45d084cd1a75 0x206c4f986b30c32)))) (q (q (q (w 0x17cc2e18def0b9e 0x1b643408691199e 0x39920a8c14b1212 0x1b442638d3b091e) (w 0x10040a58151186a 0x172448486d90d22 0x54608188848297 0x78c3398ba70289)) (q (w 0x51646087e30eea 0x19bc17e81e311a5 0x5444e442d18aaa 0xb4a0a8c4990946) (w 0xf5655a8109020e 0xd8c15985011c11 0x13942ad81e311fa 0x19cc5da88ff068a))) (q (q (w 0xbec060853708ca 0x9e444280e31966 0x235c47b80ed0206 0x100443181890586) (w 0x242c5f088f902a2 0x78c6ef45338296 0x35c3f2835911fe 0x33e47218a2b1966)) (q (w 0x10040a88533086a 0x52c48582c311ae 0x2f8447c89090312 0x17cc484414b90c6) (w 0x52e0a58be111f2 0x5463ba87df0765 0xece1f383ed1a75 0x1a74218801309f5))))))) (q (q (q (q (q (q (w 0x1fc47d45338976 0x15c427b414b8296 0x64429dcb291762 0x160c47e4191897e) (w 0x15c60a586610d02 0x10b22e7c5831a2d 0xa5430746199672 0x1e7e2c186808f17)) (q (w 0x1af441c81511065 0x3b44e441518ce6 0x234e58288fc9183 0x202249ac31511f1) (w 0x110447b48098306 0x6444f9c8fb13c3 0x218c4048885126a 0x19f440c8787064e))) (q (q (w 0x2a520c8c65b0cce 0xc9c406877f0c7a 0x202632d8863030e 0x27cc25e819b0a75) (w 0x378a18ac31511f2 0x23fc35185030b4a 0x1dfc31e8669136a 0x218c0c38327101a)) (q (w 0x7dc0c8890b062a 0x26a29dc65b04ce 0x23ec47f88f9097a 0x203423886690cd6) (w 0x61c32d88a51012 0x644485409b90c6 0x26e133809b0323 0x235c04d83150321)))) (q (q (q (w 0x285204dc2670a76 0x12cc69d41918276 0x10cc22d8658862b 0x196205fc0bb017e) (w 0x105c22a83c30186 0x140c20080bf082a 0x38e42de8aa28187 0x30c2c88d3b0787)) (q (w 0x24143948e310fca 0x15bc2b4850311ae 0x151c45288f71d32 0x288c48244b396fa) (w 0x10546598d7e8a77 0xc5423b83fd0e12 0x30a18ac401123a 0x9e421a47298016))) (q (q (w 0x27ca404c7e506b2 0x16943514315862a 0x141c4f186850cb6 0x19a425983290c0a) (w 0x278c32d831511fe 0x10ca504c6050a0e 0x110447d4a1f8e2a 0x18442183f31447)) (q (w 0x6d41b488810402 0xd2428e8b9f03c6 0x19a425984370266 0x282446b831511fe) (w 0xd1413c8a1f1216 0xda647b8401067e 0xda4440c4b513e5 0x9e467c43699c72))))) (q (q (q (q (w 0xda61a2840106d2 0x18b628e820b0c59 0x278c32d832919c9 0x1054232862d0b4a) (w 0x1f541dd87e501ae 0x19a428384b3121e 0x242c302831511fe 0xda4200833f143e)) (q (w 0xd1413c84370266 0x188c04d88428c5b 0x278c28c820f050e 0x288a04dc6050a0e) (w 0x35bc421451994ea 0x1bbc03a8d1d142a 0x19c029820b0c56 0x10dc13185d50cf6))) (q (q (w 0x242c4848d6b0932 0x1e1c28e85730966 0x19f424c88190266 0x1464484865b1ad6) (w 0x19a425988a505fa 0x242c47b831511fe 0xcfc1a28279143e 0x14e71c83690802)) (q (w 0x26a03ac4b51445 0x1d42b98a1700ce 0x12cc4528e3900a6 0xda41a2827911ee) (w 0x18b425d8a2280a7 0x9e2029c8f700a6 0x110421b88fb1a82 0x28fc1dd88f70e42)))) (q (q (q (w 0x16457740759c86 0xecc29d409b92fa 0x10f447d436988ee 0xda625988f906d2) (w 0x23ec200891d152d 0x23dc21f844111f2 0x196c45a45198736 0x18ae25189f08a77)) (q (w 0x242c18583db04c5 0x10041b589ad110a 0xeec47b843f11f2 0xe6c23b8d3b0766) (w 0x14641b480751212 0x26b203ac9e111f6 0x1fc4834369937e 0xeec1b443b380ea))) (q (q (w 0xecc47d4519877e 0x1b3c30f83f48767 0x13741c084550d02 0xe6c03a89070766) (w 0xbf461243f5947e 0x275c0b4814a88ab 0x18ac442461f8f8a 0x18b60a587930206)) (q (w 0x23e424e861f09c9 0x40c3c9461f8c5a 0x62423f88628c5b 0xf441fa890b0c3e) (w 0x241c1d98a3f08ca 0x2f841d943f580ea 0xeec51f84a10c3f 0xfd61cd83f51a76)))))) (q (q (q (q (q (w 0x12861cd8c391971 0x218c076818906e5 0x52c232847f1392 0xfd425086df1216) (w 0x23e41cd836d1a76 0x1d44838a3f0c3e 0x28da1d9c3b309ba 0xbfa1fac381096a)) (q (w 0xbfe2eb8a5113ae 0xe1e32d8667070d 0x22d2250c9e71925 0x123431488630a8e) (w 0x1a0c2ea8d9d00ea 0x199c18586bf0d82 0x24242dd814b120e 0x187e5e98c6280eb))) (q (q (w 0x2f32377c3490a51 0x1642390c5f1099a 0x18c72945918aee 0x229636d8c588f8b) (w 0x13da47cc2430109 0x2bea487c4fb0766 0xc2c6b5497d81c6 0x434018853693c7)) (q (w 0x114c51a410d84f2 0x35c515853716da 0x10d467c80510fca 0x43420089c912fa) (w 0x18413a8c0a821b 0xf1c2158843089e 0x4141a4835d1436 0xecc06088ff0d3e)))) (q (q (q (w 0x1fc0a584011966 0x14dc47b834511fa 0x30613c80e3120e 0xf2c315842b1585) (w 0x1c5426c84971216 0x23dc060843108a6 0x23ec23283b3030a 0x1fc659869f16da)) (q (w 0x38c20089070296 0x306081888504f2 0x23f21d9c53b10c5 0x48c68186a31b1a) (w 0x23ec162848700f2 0x20444da867b0882 0xecc336865b0cfa 0x210c0c18922892f))) (q (q (w 0x1dd415b8643092e 0x19b417d867d1032 0x221406084b30cb6 0x125e07682790206) (w 0x125c4848d411445 0x30647b80c104f2 0x3042008b5113e5 0x104c4408e3884f3)) (q (w 0x196c4848e4316f6 0x161402944978802 0x14a40f183db11ae 0x18e433384b30a5a) (w 0x14e5bd831511fe 0x23dc5bd8d9d1445 0x24121edc65b1212 0x203c41a83db115a))))) (q (q (q (q (w 0xd240298a510fc2 0x38e43498497086e 0x3042008e430826 0x196c48482791216) (w 0x14e5bd831511fe 0x14c18ac40119f1 0x317c18b40538182 0x350424287bf00ea)) (q (w 0x1a0c4f088fb1372 0x275c4d386bf1212 0x18140298667101e 0x1d613c890b0616) (w 0x1d444284bf13e5 0x199c029867d0932 0x1d625982791216 0x10ca1edc0df1499))) (q (q (w 0x1d6060840100ea 0x125e4318a151465 0x30408683db0765 0x128c6b543b38966) (w 0x12cc18083b311f6 0x243a1d9c2791216 0x278447d84bf032a 0x19ec37683b3110a)) (q (w 0xece34f807504f2 0x275c17f8bed1b99 0x221447f8301104a 0x205406b8d131012) (w 0x24244f088fb1a82 0x14c03a89050766 0x100413c890b0cce 0x1c32029c4b30182)))) (q (q (q (w 0x19dc4d281e30a02 0x151c2c1844f11fa 0x27ec21a8349185e 0x202447f8a15083a) (w 0x287c5b680d701c6 0x241c20080c11216 0x13c41f1407580a6 0x16bc090811f0c4a)) (q (w 0x1cbc4da8801028e 0x13943e787c70f92 0x1d4482855307c2 0x35c40488ff11ee) (w 0x2db406580e3142a 0x27ec50f81850716 0x126420e88f31216 0x100452780c11392))) (q (q (w 0x241c0a5807f11f6 0xb54469407580a6 0xb4441888ff136a 0x2414378844f1a22) (w 0x3044e484990d3e 0x1fc47d8401149e 0x52c03a86850d72 0x105208fc053120e)) (q (w 0x285424b81218ec6 0xebc2b88aba828f 0x1d435c811f028e 0x33e424c88fb149e) (w 0x241c0a589c900fe 0x100408680c100a6 0x272405d833080a7 0x1d5a03accb91a4e)))))))) (q (q (q (q (q (q (q (w 0x11fc095407f849e 0x30632d88748177 0x2a32086c6970269 0x1a443698c0104c2) (w 0x32cc03a8a2a823f 0x67427a40758802 0x51e36d811e8257 0x29c05581990109)) (q (w 0x1f4c4da88b8810b 0x373450283fe84c3 0x19f431d844a84f3 0x1df43c089b11486) (w 0xbec19043af8cd6 0x26644778277075e 0x13a44ac43af8352 0x102e20584d48767))) (q (q (w 0xac2022c0450f75 0x2552171c1cf05c6 0x5224bc8df112a 0x223a259c5f70e6e) (w 0x146a26ac84b0306 0x14a62e584d99c72 0x2564296c43f128d 0x136439a86f28ae3)) (q (w 0x16be2bc85031c72 0x85c195832d100d 0x8c42f287f10eb6 0x1124125860b072a) (w 0x2a9c16d8bbb076a 0x2dcc35e831b0cfa 0x275c3bf88111056 0x199c3af8a390ed2)))) (q (q (q (w 0x85e342865b0d3e 0x18241da844914dd 0xc6c5b986bd0496 0x275c40c87870cce) (w 0xe5434f8bbb101e 0x196c553868505b6 0xdfa125c811136a 0x3522195c0d701c6)) (q (w 0xc9a196c4770906 0x34f454145e584ea 0x182633386430c6e 0xc2c33e8cad0565) (w 0x27b2305c66d0cb6 0xe1c351873b072a 0x112434286670cb6 0x20643c386850d4a))) (q (q (w 0x203c4eb8811136a 0xed432d86670cfa 0x5c2312c2631ad6 0x179c4f241718af2) (w 0xae22f3c669034e 0x1b5a0f5c2b703d6 0x1afe34186411a16 0x8c618d82310d45)) (q (w 0x1b6e23b848310bd 0xbf418d89eb154d 0xa3c1858a8e8e1b 0x194624286508e2b) (w 0x552146cb590519 0x12dc3bd4155898a 0x18b6264862c8e5f 0x34aa0cbc1971c59))))) (q (q (q (q (w 0x1b9c71e47358dce 0x1cee3318d668e6f 0x1c2216fc67305bd 0x1b9c4544709880e) (w 0x148e20485228eb7 0x30ea28cc4cd0a31 0x3416b477b9752 0x1eee33c8baa85af)) (q (w 0x2e123e3c47d16c5 0xd4c48047c98cc6 0x4de2a981368f9f 0xdb21b4c4cd06d1) (w 0x165c5fc436d877a 0x10e14780428fcb 0x2b5a3d6c6770f59 0x19b435347f18aa6))) (q (q (w 0x201e331883a8d4f 0xcf217fc66f05fd 0x1984409433d8cca 0x187e33b861e9013) (w 0x3812103ccf9040d 0x199c11348138cea 0x55e0ab82ec844f 0x3e2176c6630699)) (q (w 0x19d42cf40f98cf2 0x167e531895a869b 0x2634175823d02b1 0x68c12282ea82b3) (w 0x20e04182ea847b 0x39aa122c59506a1 0x14fa1a8c6e30d2e 0x9563268ab704aa)))) (q (q (q (w 0x21c2412c3e7079d 0x11241ac8690aae 0x15bc477483b801e 0x1b8c52f4843928e) (w 0x1a1c22486a490c7 0x12f436e811e90eb 0x3fc08287cc9103 0x1e6e243879a910b)) (q (w 0x22561f483ef1bb9 0x3772454c4bd19e9 0x2caa456c4770906 0x36466948b98dd2) (w 0x234e2c18a8481b3 0x57e25f815f164d 0x13dc65e84590a61 0x2604373848d173a))) (q (q (w 0x1cda22cc94f0352 0xf9c59e875b029e 0x11642768149197a 0x6a44c086e708ba) (w 0x75c1a34459929e 0x39c0a78c0d0e6e 0x1234373845909fa 0x39e4a781a91302)) (q (w 0x181409c8dc30d01 0x1b9c073875b0e6a 0x39e4a781a91302 0x193c1bb8cef09d5) (w 0x39e2f980e683af 0x312222cc0ed12c5 0x2c6427b86970736 0x32144d084c514be)))))) (q (q (q (q (q (w 0x12360ca82f305fa 0xeec5a685451305 0x1a5c6248b01077e 0x11dc62448d78c9a) (w 0xe6c46b86cf077e 0x6542628a5f09ee 0x19e42468a9f03b6 0x52e160814a91af)) (q (w 0x25da10dc4b90435 0xb444c18d4b193e 0xfbc1cc899916ba 0x31244d0839d07da) (w 0x13dc5ce8499098a 0x2c03842d1851e 0xcac0b9811b0262 0xf041f48c850c3a))) (q (q (w 0xb44273839b1892 0x23440ca848d0436 0xb044848b010586 0x2d7465c83b28263) (w 0x21ec1f383e90776 0xe6c23b84871892 0x10041d942d189ce 0x2d7402f841310f6)) (q (w 0xe761f683ef0732 0x2dac33c875310f5 0x12d420a895901be 0x13dc5ce8c490806) (w 0x226c1608909051e 0x215c48d89588767 0x67c276887b1392 0xe741d9819b0222)))) (q (q (q (w 0x2424580889b05a2 0x44427d82d18582 0x12f437089c9199e 0xece28c84fa873b) (w 0xe6e27b839b09f5 0x2ac21e0c2ff0ef9 0x2bfc274448d851e 0x13f4273c87b033e)) (q (w 0x52c16884831bda 0x130425b889b1892 0x23ce58086e1098a 0x2664484827717a9) (w 0x260c58085ab0582 0x7dc44d8b6b057a 0x23cc4d082fd1602 0x266413b8d4a91ef))) (q (q (w 0x2c041b289830b56 0x13f247dc28f05fa 0x17c08780010262 0x23ec4bb833f14ca) (w 0x312424182c11212 0x23dc0ca84b90986 0x12e647989a109ba 0x175c62483e71331)) (q (w 0x13ec27b852f0906 0x1dc40ca87e10436 0xd2c15e8b4d1136 0xb544c181e30ab6) (w 0x137400088fb12ee 0x12e433c8b0103ee 0xaf6160890905fa 0x14f44bb83651305))))) (q (q (q (q (w 0x8f41dd83bf0a3a 0x100c375867f1892 0x13d427b83990ca6 0x121c02f841502b2) (w 0x242415e819b01be 0x12e458081f70582 0xbcc66b42bd85fa 0x226c22c88d68973)) (q (w 0x52c33c8b011356 0x1e6c09844598dc2 0x17544df413194be 0xd2c2978345082e) (w 0x345c4a3810f0a8e 0x1e9c00e804312ee 0x1314098810101fa 0x2c040f1814b0cf2))) (q (q (w 0x11643b887e115ba 0x12dc2418c48821f 0x116627d84fd0982 0x25da46bc2d10222) (w 0xb5413a80611992 0x30244a3898310ae 0x3f410d87a7021e 0x4442a38a5f0202)) (q (w 0x52c580868111ae 0x1162087c39d12b2 0x1166087813105a2 0x226c22c819b09cd) (w 0x25640a58b010262 0x3122087c10f073a 0x18b40af8b270776 0x251a098c19506d6)))) (q (q (q (w 0x43c4d082bd857a 0x4c6098810f92b2 0x33e21cece151455 0x312448e85330222) (w 0xb441ce84770906 0x43e08781310802 0x121c51582bd12b1 0x1b844d0800101be)) (q (w 0x2302087c4dd021e 0x175c0a241318932 0xaf61a28536828b 0xb46087899d14fe) (w 0x203c3ba8a51135d 0x2914350439d9032 0x11044a344598cfa 0x14ce577825c89cf))) (q (q (w 0x2ffa1a6cc610699 0x17ac30c46a184ea 0x132c36946198dbe 0x10ec4a348c18d2e) (w 0x23ce296899c91af 0x23de08280ff0f4d 0x251c21f8d1312b1 0x1bb247dc2c1133a)) (q (w 0x12ec07684fb1232 0xebc19089590d4e 0x226c17d899d1086 0x266413b82c111f6) (w 0x1bb21d7c2bf11de 0x13d427e889f11b6 0x215c43d84871c92 0xddc1d7818302fe))))))) (q (q (q (q (q (q (w 0x226c16080e511a2 0x11dc4f443af91f6 0x117c2b848d18806 0x15c6087899d0906) (w 0xa22479c10f11e5 0x14542e948fd84ae 0x105c47e862f0c62 0x21fc36a89bf0b86)) (q (w 0xf9c37184c10be2 0x23ce479896891fb 0x19f431d86391c15 0x23fe0f1866d1aa6) (w 0x23dc15982d11a79 0x23fc1a4843701da 0x43c4ce866d1342 0x4c1d742d183c6))) (q (q (w 0x24644d688fd0222 0x12ec3ea898305a2 0x23cc4ac8401123a 0x23bc421889b05f6) (w 0x267407282bf11f6 0x23442b88c49021e 0x10ec4ac42d192d2 0x267427382d0875f)) (q (w 0x5ec40642d18582 0x3fc2048b5089cf 0x19f452289d08813 0x2f5a2b8c2fb0cda) (w 0x203632e854b0a02 0x9bc2d987db0645 0x1f6e6af87f884df 0x24d23fcc27b064d)))) (q (q (q (w 0x77c295484380a6 0xd0420d41df8bb6 0x8741218a7c91e7 0x90e20d89c30106) (w 0x320a13fc28504fd 0xe8c05242858cfe 0x24062c18c2e91f7 0x1e363c68b3104b9)) (q (w 0x115a029c0530b91 0x210c48345c985fa 0x374707405380a6 0x14840e6858e9087) (w 0xbe438049058a36 0x91e1238b3e920f 0x15646a98a570565 0x20643ba82fd03c6))) (q (q (w 0x4ae243812a9213 0x3582086c3810219 0x2ddc4ab490b878e 0x246e2608b24921f) (w 0x2fea1c8c3911431 0x54249ac4b70982 0x182617e81e30c12 0x136e17e827709b5)) (q (w 0x1c26384869d0029 0x258e28185771931 0x29724c6c6970da5 0x3cc2c949af8dd2) (w 0x26e6674802701de 0xbec14789b71562 0x46c03782c493c3 0x2b9417c846693cf))))) (q (q (q (q (w 0x1cfc39e871f01a2 0x24da233c027038a 0x13345c9471f8352 0x350406b80448e7f) (w 0x23ca4f6c401102a 0x41461e48f38906 0x1e2e14b878a93e3 0x29a24f9c2c100a5)) (q (w 0x281633189fb8d0a 0x3712504c5eb02e1 0x19b44e782b9049a 0x131c3c94a15851e) (w 0x286623b8c40942f 0x30250dca1717e1 0xe942e943298652 0x19ac334894e8ba7))) (q (q (w 0x1cb639d872c943f 0x253a39dc23712d5 0x6a44a54a238352 0x28ce0d4894c944f) (w 0x15e42818da50de5 0x56428e4a3583aa 0x66c24380df047a 0x15461e4a3f8002)) (q (w 0x27ac16d435986b2 0x8645cf4a458636 0x5741914a4d8c02 0x102e205801882bb) (w 0x5761f0827702b9 0x2a641a283a5193d 0x294e2bc85031c4e 0x5d2061c0c317c9)))) (q (q (q (w 0xd0c0074a578dce 0x296632182da8687 0x263252ec10f12d1 0xd4c1b4498d896e) (w 0x296415343698bee 0x29a60b3886e94b3 0x2c3253ec3ef1a91 0x2022540c1bd1472)) (q (w 0x250a404ca8108ca 0x2a5e4b28a958876 0x2a9646e843b11bd 0x19843e989b5159d) (w 0x244c6594ab78b4e 0x17b41a985429227 0x1de13b8076957f 0xe4e14781bd0725))) (q (q (w 0x14c561c28f0249 0x30ac5078926958f 0xe4c4cd877f0c82 0x159c0de81251502) (w 0x249e0c4828f1292 0x169430d815d1335 0x5c416a851d0baa 0x249c4bc85030af2)) (q (w 0x14c06f887d0312 0x25ac4a4811913a6 0x57619b8a550196 0x46c42180630665) (w 0x57451588c8924f 0x38520aec94912d6 0xe640b389a10dce 0x12d471c8be712f2)))))) (q (q (q (q (q (w 0x266c46a8075123a 0xb04029815d0b56 0x4e40ec48c9881e 0x28fa0ecc1f712f2) (w 0x140c2bc82d51a9e 0x7dc464895b03b2 0x5742d5899b09ba 0x232652a82c100a6)) (q (w 0x7642bc8a3f05a9 0x256c32982c311e2 0x232451584150eb6 0x16ac4cd82c100a6) (w 0x2e2a0aec15d09ba 0x235623b88c9923a 0x97400882c1053d 0x2c6c6298caf0586))) (q (q (w 0x1ab42e88219043a 0x140c2bc81710a3a 0x283e0b389f293a7 0x2b0c0a54a3f9336) (w 0x1d6c249896b10fa 0x1cea51fca3f1342 0x59c52a4acd8b56 0x49452a4acf9336)) (q (w 0x1d6c249896b10fa 0x10441478acf1342 0x27cc566899b02ba 0x103408c89d312f2) (w 0xe7e566815d073e 0x2b344cd8411147d 0x160447882d512f2 0x5760ae839f0d02)))) (q (q (q (w 0x7664cd81d913e5 0x76447885810d01 0x30ac08c815d0de6 0x1bfc61e87b68233) (w 0x100429b80d701c6 0x57408c895b03b3 0x7660ae81d88233 0x13740ae805f0001)) (q (w 0x252446181190dce 0x304a08cc1d912b6 0x92407c415d9226 0x28aa1cfc31b03b3) (w 0x1dfc06589b514e6 0x278418e8ab10c7a 0x1036331828f030a 0x285a208c4d107a9))) (q (q (w 0x32c3a98bf101da 0xbec4518ab10c7a 0x14fc2ea84548b03 0x29c440f81db13ae) (w 0x1cb237fc685154e 0x119437f472d9bf6 0x230e17e813c8dff 0x10e2489c0ed19d1)) (q (w 0x338c55080ed03b6 0x274e08280448873 0x1b4c2ea8683035d 0xbe421341af8daa) (w 0x1e2c15949e185fa 0x28ba3c5c0bd056e 0x190434585df0bba 0x2f40e586c105be))))) (q (q (q (q (w 0x1dfc3e9877d13ae 0x28be17e81188d17 0x1faa51fc5f719b1 0x297252ac7f91b52) (w 0x225c44681670272 0x12f426288911106 0x220c0d7889694e7 0x59c28b41af9122)) (q (w 0x6541cd8c411a92 0x29cc61a8a5d035e 0x28fc17d82c100a6 0x1b844c68c2d05aa) (w 0x4e44a541af85e6 0x14c0b38a5d171e 0xb54160896512ba 0x223c17988e1185a))) (q (q (w 0xb0c51781af05f6 0x14cc06f8cc4931b 0x210c4dd478d8f1a 0x40c20881790012) (w 0x43658a410f1a 0x140c2bc8e1102e2 0x238435c816712ba 0x259436c8a5d111e)) (q (w 0xbec4c689f30dbe 0xb0c1798a2f035e 0x352c4ae41af801a 0x2384616896504ee) (w 0x1e361608053051e 0x24e42d2856d0c21 0x200415281b50a3a 0x198c3bf87831472)))) (q (q (q (w 0x27e42ea8a5d0636 0x1e34281857902e2 0x9dc1608053051e 0x1ae44708c2d12ca) (w 0x25720b8c2c3035e 0x9dc37885f505aa 0x1a7c16188e10c0a 0x87a3c6c1710232)) (q (w 0x352c2da421f851e 0x29bc3f6821104d2 0x11241ca83b50eba 0x1a8c108cd110d7a) (w 0x87c4158839154e 0xb04029828f0cc6 0x25840d780bd0a4a 0x1a1433982c311c2))) (q (q (w 0x9a63c681710232 0x3b43c6cce313e5 0xf5c2e38c9e8fdb 0xd4c3c98ab50686) (w 0xb0402984390fda 0x30cc36043438af2 0x2a84211843983b6 0x464160805317aa)) (q (w 0x2a823f6c5790a06 0xd0c02984990872 0x15e43f6894b0582 0x275c4d881190a06) (w 0x259413b831b0efa 0x27ca1a1c8e115aa 0x28e41a1895d1cb6 0x259413b831b0efe))))))))) (q (q (q (q (q (q (q (q (w 0x9a452e88e115aa 0x6bc00682c302e2 0x67c5aa831882e3 0x4543ad426982f6) (w 0x121459e84fc8687 0x2b541a1c3430873 0x25523f6c6e705aa 0x13dc25e8a731356)) (q (w 0x28e44d8877f04d2 0x30b44b98e5b0ebe 0x84416d498d8dc2 0x20ac41c8aa71776) (w 0x2f43398685043e 0x1c6a108c663051e 0xed43f28a6f089a 0x17dc1dd8760889b))) (q (q (w 0x14641108c408e37 0x255425e84fb0736 0x28623b0c6e10cf2 0x1c6e27d839b0e36) (w 0x12f42628b4912a9 0x2a7c15b81db0e36 0x26c43bf82690ec2 0x25cc72d875f1472)) (q (w 0x30b4370828f131a 0x1fb452e82110232 0x5c429281af0586 0x84408c86e105aa) (w 0x5c43f68a5d0a4a 0x16ac4754269835e 0x9a6161817104d2 0x27ca2d5c9d31569)))) (q (q (q (w 0x784548426984d2 0x344422a8aa10bba 0x2c42ca89b11472 0x1df43bf882b1072) (w 0x359410f8bd5148a 0x1a1433980bd04ee 0x1c6e09e8663051e 0x1474000819b02b1)) (q (w 0x238c281857905aa 0x1a945de85a508ca 0x14c331868505b6 0x1f620acca5d0582) (w 0x338c55082a51b02 0x207c3ba876913ae 0x32c38d81591056 0x14c1478663027a))) (q (q (w 0x149433986850582 0x1fb452e8269017a 0x56616181af02e2 0x12f4164832d09ed) (w 0x9b40bd80f911be 0x291455c882b1c96 0x169c33180bd0ed6 0x9b402387888ec3)) (q (w 0x2a7c15b82a5054e 0x1dd43b4831b0b42 0x198c14780bd0f0e 0x2e7425b8a7c84db) (w 0x16860cf84f709fa 0x168442087eb11b9 0x20144158dfd08ca 0x1d8431e868904da))))) (q (q (q (q (w 0x149447388e30b4e 0x1b84160805305aa 0xadc058860e84db 0x2f431e8689153e) (w 0x50406845a1851e 0x183c37b87510e3a 0x2a7c15b81e10162 0xa940dd85a1017a)) (q (w 0x28e43e48663054e 0x1d2068c9b1051e 0x34433c894d097a 0x6ec2d086a508ca) (w 0x26d43e482a5054e 0x1dfc4b789b11472 0x9b46b281670efa 0xb04029828f0cc6))) (q (q (w 0x56408c86e105aa 0x343f68a5d04d2 0x3460b882c3035e 0x32cc06b89f1065d) (w 0x5662008a2b194e 0x37820b8c21d053d 0x2a4c29982c10b96 0x15e47088c9f0de6)) (q (w 0x3fc55a41af8a06 0x1b2c52982698b56 0x16ae229815884db 0x172e352846502b1) (w 0x256237bc1031785 0x3b467c471d91ae 0x38e405f832e8ea3 0x28ac71383590f9e)))) (q (q (q (w 0x140c1618401194e 0x100c41440bf8af2 0x9840788ab68ec3 0x462078c9b50b4e) (w 0x198c4f94261985a 0x1e260c987c48ed7 0x12ca3e2c2fd0421 0x1bc451a817182e2)) (q (w 0x147416086810c36 0x15e428184dd0586 0x1f6600880d11946 0x4643af89d702d1) (w 0x14c259828f054a 0x140c10e81cf053e 0x6d400880d11946 0x12ce16081d4843b))) (q (q (w 0x1a7c16187d9043a 0x14a416184b2843b 0xdec1bb85790a06 0xdec58586f286f7) (w 0x140c1618b83043a 0x8760688ca30af2 0x328c10e80091705 0x34416185030af2)) (q (w 0xdee5c18c6a843b 0x1dac068821d0d75 0x87c3dd8dca843b 0xa3c33c80bd0eea) (w 0x132e2658c1c8967 0x1bcc3ec8e9311f5 0x21240da8dd5011e 0xb644108a9b02f6)))))) (q (q (q (q (q (w 0x40440287870ed2 0x2e0c04580091662 0x140c34f84dd126e 0x253465185d50af2) (w 0xb04029866301a2 0x87446f895504ee 0x14a610e888d0586 0x181467587c50231)) (q (w 0x291235dc69f0a4a 0x26c428e85a10b4a 0x1df40da81bb036e 0x6146b289b71562) (w 0x2554294827705f6 0x14c14786630d76 0x253428185790582 0xb0c10e88df12a2))) (q (q (w 0x6f44db421d81a2 0xb04029828f0a53 0x34417d81850d77 0x1dae16188df043a) (w 0x1d3431883bd17f5 0x1b7c60e84cb0bd6 0x8446a5811904ce 0x874068869f0a4a)) (q (w 0x1dac44682c311be 0x132e147857d0c0a 0xbcc17e86190231 0x27ca30cc57d01a2) (w 0x2552265c6190996 0xb0c46f84cb141e 0x37c43044cb843a 0x1dae07280528e9b)))) (q (q (q (w 0x34416181670b19 0xb0402984cb043a 0x198454e82da8fb3 0x34454a84ca8fd7) (w 0x61428547ed8fb2 0x20e43c3839e9053 0x2f40b486ab0422 0x34429282610d3e)) (q (w 0x18643ec84cb043a 0x2720b4c7ed13e6 0x1b2c74982690012 0xb543788e110bf2) (w 0x224428185791946 0x2fcc160805302ce 0xb0c44b888310b6 0x5a434f800d09ba))) (q (q (w 0x238a04ec0d10312 0xb5438d821d8b4e 0x1bc433982fd140a 0x9a420884990232) (w 0xb0c00680d109ba 0x29a21cfc1690d3e 0x218401c80370de6 0xb0c03488430236)) (q (w 0xde068818902f6 0x46c018802f0de5 0xf640b380dd109a 0x40c1cf80371082) (w 0x62c0bd81690586 0xde160805301a2 0xbf4160821100a5 0x40c42184110232))))) (q (q (q (q (w 0xdc475887710a6 0x5ec0c4818b013a 0x3406882c30a4a 0x1f1201bc1690d3e) (w 0x333c08c40398d3e 0x5a429280530072 0x5a204ec2c311d6 0x87455c439f999e)) (q (w 0xbf434282d50e36 0x198c1cf81190de2 0x13741608053013a 0x276068869f0586) (w 0x20042ea808b1115 0xb6444887831946 0x220c13b80d102ce 0x27444b89f30586))) (q (q (w 0x3b41124037806e 0xbb204ec4350a86 0x22f46fe86a50b42 0x2ac44db8027017a) (w 0x28e43be89b1051e 0xc743bf89b51776 0x164a10ec69f0cc6 0x2c4079821d08e2)) (q (w 0xbec55889b7004e 0x8760c28663051e 0x874285863d0b95 0x198c18e877f136a) (w 0xbec0b4800d00a6 0xb040688037030a 0xb5413686f0843b 0x1a7c00684dd1946)))) (q (q (q (w 0x25ca112c16901a2 0x87447582250d76 0xb0c01b82fb030a 0x195437f403781a2) (w 0x5b40698b8902a6 0x2ad43c480a906f2 0x352442183f100fa 0x218455f862d0206)) (q (w 0x8440ed88831082 0x1a7c00685250d56 0x19842be860502d2 0x6140bd8457051e) (w 0xc6c133831d0316 0x1864160805301a2 0xda0a9c2c3006e 0x93c226416d985a))) (q (q (w 0x269c35e8d790716 0x18b44eb8a391a92 0x220c3be877f157e 0x8440a981db11ce) (w 0x19cc34280b30d56 0x14c147816d0232 0xb0c05e85250582 0x18140b480d10d3e)) (q (w 0x54e01b86190afa 0xb54316861b09b1 0x220c55f85031946 0x1aac10881db11c6) (w 0x149416080530166 0x5a4068869f0586 0xdc30c857d0c0a 0xde01b826102a6))))))) (q (q (q (q (q (q (w 0x1a446e385a510b9 0x247c142415384ee 0x2e420b4cc69098e 0x145c0a982f305f6) (w 0x24ec1f0816906d2 0x2b444fc86910a8e 0x3444bb897311c6 0x30b435c80370586)) (q (w 0xb544fc826c82a7 0x30b40a985791946 0x5c20a9c00d01a2 0xdec51a833f0022) (w 0xb044fc8a53035e 0x328c2bc85030586 0x5a635c8a0901a2 0x25dc0b6c1391299))) (q (q (w 0xdc161815302d2 0x29e46ea889082a7 0xad415b81db01da 0x1dd44eb86bd0c86) (w 0x270440287fb02f6 0xbf4339856d071a 0x34413b88a7078a 0x5a62ea81530232)) (q (w 0x1b0c24e83d5126d 0x9746ea800902f6 0x222c281857900aa 0x9dc45381691276) (w 0x46417e82c3001a 0xf242ea80d102a6 0x10dc46f4169878a 0x140c2bc80550876)))) (q (q (q (w 0xb0c0b488e311ba 0x5a61e283c901a2 0x29c042823f15b1 0x2552042c26716aa) (w 0x5ec361849d0dee 0x21445388971baa 0x15412e804f0012 0x25cc281857914f2)) (q (w 0xefc0b4899911d6 0x17542f683cd078a 0x46417e80370586 0x1561bb80d102a6) (w 0x1df44e280ed0629 0x1bdc44884a31516 0x9dc09c894d06a6 0x25dc4718ad512e6))) (q (q (w 0xdc16180551946 0x15606881530232 0x4e44a6848f02b1 0x3416189770a2e) (w 0x356a042c055006e 0x136420086ad074a 0x34426e80bf1c72 0xb542bc8503001a)) (q (w 0x5a656a8a4c817f 0x2fe0428055017d 0x2400a82c10b5d 0x15416180bf0a66) (w 0x15604285790a06 0x15e428182c102d1 0x3b42d58792810b 0x128c545877d138a))))) (q (q (q (q (w 0x464006862d1122 0x9dc02a80d102a6 0xdc4bb8ad512e6 0x25dc0b682c311c6) (w 0x32ba05fc0370586 0x18042018223053e 0x1c741c08ad50d26 0x328c0a980370582)) (q (w 0x15e4299801101a2 0x1541c080bf0a06 0x1ab40ac40118586 0xe040a9800d010a) (w 0xb0c0688ca300aa 0x21605f801105aa 0x147464f803b0185 0xd6404286f10c36))) (q (q (w 0x328c008840705aa 0x15405f85030af2 0x34426e82c302a6 0x210c6094011801a) (w 0x338c15480ed0196 0x215c3ba87690332 0x229c1d382751072 0x3124203862d1136)) (q (w 0x21ec28385d50bda 0x1994616811905ba 0x14c0de828f0c32 0xb0c477801105a2) (w 0x32202ac03701a2 0x33e43d38c4901a6 0x272042c8f7187a 0xcdc1a98aa906b6)))) (q (q (q (w 0x21406e853702ba 0x10b432a865309fe 0x15f44a3850700aa 0x186433282dd10f6) (w 0xb4402981bd051e 0x34416188ef0022 0x10040ae4055806e 0x199416e887b0a0e)) (q (w 0x440de828f0c32 0xdc06882c311de 0x21ec06f805506ee 0xa3c30c866505ba) (w 0x23bc1688053037a 0x34416180370022 0x2163298c1280ab 0x251c0688055075d))) (q (q (w 0xdc38e4055806e 0x1a2c545409d81a2 0x40c17e889b182e 0xcdc6828cf90232) (w 0x141c200853702ba 0x9dc33289470ace 0x2664092887b01be 0xb44029828f00aa)) (q (w 0xb0c01b801111de 0x47a02ac09d01a2 0x62442d409d8db2 0x393205fc3211516) (w 0x1df405f8267014e 0xef41e582fd138a 0x32e408c80ed0932 0xd4c68286f719f2)))))) (q (q (q (q (q (w 0xd423e8be70062 0x56467d85311826 0x3406884010a6e 0x2b5400885070586) (w 0xf743bc40bf80aa 0x18dc32086170a1e 0x126c0e582df1aba 0x17744eb87d31002)) (q (w 0x1dfc3c185970bbe 0x2f419086c30efa 0x30e17e867304ee 0x38c06b89f10089) (w 0x15456a80bf0802 0x2554563886a817f 0x4e406f80e511be 0x4406882c30a0e))) (q (q (w 0x32605f805515aa 0x22ec561849310d5 0x4401b80d10296 0x2b544aa82c311be) (w 0x46426d89f2806f 0x237c4aa80370db2 0x2b5405f80c90272 0x4428382c300aa)) (q (w 0xde0078e5c8023 0x15632b840f0e85 0x2fe00c80151075 0x2a32064c76f08a9) (w 0x1e2a068c5f7099a 0x26c43c540d38eea 0xde00a803681bb 0x206c3598453017d)))) (q (q (q (w 0x5a072c6910db2 0x24d200bc249049e 0x22cc4ef811f0b8e 0x123c05f41198dce) (w 0xa74205412588fa 0x1a140648ce282a7 0x1f5c41587ea8193 0x198c15287650ed2)) (q (w 0x5a617d850a82b3 0x5b63318d870d45 0x35a40b8c9d91779 0x2a9c0a182a6835f) (w 0x846331828f093e 0x142a10ec48701b1 0xbf4558422585fa 0x78c358425d851e))) (q (q (w 0x238468b88f084c3 0xa7617a890684db 0x1c040f480b10429 0x26c46308a9f056e) (w 0x1ce414e831b0efa 0xa941538027038a 0x85633b828f0cc6 0xe9c41c87750f19)) (q (w 0x23842eb81031106 0x1b9437388f111d6 0x4447288ef0db2 0x1a4414242c181da) (w 0xe6c1dd8d48850b 0x444217817509f6 0x238216ac69f0582 0x52c44182d50166))))) (q (q (q (q (w 0x1a0414288f10206 0x10bc02b869f0582 0x1f8c3378b2280af 0x131c6a4414b9072) (w 0xb0665987a0850b 0xcb416ace390825 0x443828cb885bf 0x4425b810c85db)) (q (w 0xd6e2a48bb6862b 0x4941bdce39194d 0x26b41e28a8c873f 0x110446e43a5899a) (w 0xebe2698e2a874f 0xcb21e6c64f082d 0xf6627d84fd0982 0xcb46a484b709ed))) (q (q (w 0xf663f983d907ce 0x1c840a388a50509 0x1d846e842859142 0x121c06f833f09ea) (w 0x5fc420886100be 0x60e470817b0306 0xcb41ac89290829 0x24c45d7891d0a06)) (q (w 0x23ba1acc4010a8e 0x23c21eec8610a76 0xf7444189d5070e 0xd645158465090e) (w 0xd66200881511de 0x23c413688fd0b15 0x5fc3d08373068a 0x33e443080ed01fe)))) (q (q (q (w 0x119419684870e12 0x23b420a841716da 0x1a7c20084dd06b2 0x5fc24f43599106) (w 0x22a443088f107bb 0xd64155892901be 0xd66441840111ce 0xaac1f8c66304b9)) (q (w 0x5fc3a644078196 0x350c0294407880e 0x237c08289188817 0xaac49486630112) (w 0x101e20388f10196 0x1dfc1558a390a09 0x101c4708185063a 0x2392203c0cb05f6))) (q (q (w 0x23ac37685d70022 0x12246e0440f91e2 0x1b12208cb291a92 0x12b41ba442d8976) (w 0x7a40438707094e 0x1e3c13880730e66 0x33c066876d0ee6 0x26ac17d80f709d2)) (q (w 0x220c42088610112 0x6540cf819b11c6 0x1a041ec858311ba 0x4447288e711b2) (w 0x19ec227828f0cc6 0x21e1f689ae80e7 0x9c62dd8e391545 0x2db426884071105)))))))) (q (q (q (q (q (q (w 0xddc0088401146e 0xdd41f888f086eb 0x10045b680cb11de 0xdd40c4874c86eb) (w 0xdd64f9840116da 0x2a921f8c6630e15 0x2cc441437586ea 0x352426384c911e2)) (q (w 0x24a467a810519f2 0x163446f82ab0802 0x131c51b42ab86ea 0x1fbc4938206885f) (w 0x220c43088410206 0x5ec0c281890316 0x383a226c0111142 0xe0421744578326))) (q (q (w 0xbec20689f28703 0x7f409d81031106 0x23bc1c08d4917e2 0x10041ba84dd0022) (w 0x89422741fd8556 0x19bc33d89c901da 0x18aa112c01111ca 0x220c3d0842b1916)) (q (w 0x133c1e580ff020a 0x35245f88cf906da 0x1374477822508a6 0x11942008375089a) (w 0x7f447882ab1456 0x133c6a441fd91ba 0xa6e14d8052844b 0x22e2155c1fd1549)))) (q (q (q (w 0x38c479436d8b82 0xb86170805286eb 0x14a14fc2a1053d 0x38402942b18562) (w 0xabe157805281c3 0xba215fc2bf00a5 0x73c02942e98542 0x74e0e98052839f)) (q (w 0x752162c2a10589 0xb9402941d58542 0x10364f4805285cb 0x14a062c2a10189) (w 0x2cec029442f966a 0x126e44f8052889b 0x14a06dc0db00a5 0x34e402940d581aa))) (q (q (w 0x117e22f8052893b 0x15d2075c0eb00a5 0xa6402944a78542 0x55e15081568533) (w 0x14a256c2a11bdd 0xa8439544cb979e 0xbae15082ea89b3 0x20a122c2a10489)) (q (w 0xb8c02940838542 0x8f6150823c85c7 0x14a26dc8d100a5 0xa8412142d185a2) (w 0xa8615089e68487 0x14a287c96300a5 0x15a449b405380aa 0x5a607b816880ab))))) (q (q (q (q (w 0x3ec18183070ead 0x1e00387030e4a 0xc0e23f8491017d 0x1dfa183c65f1161) (w 0xfc43bf451781e2 0x169c55c453385b2 0x3a631e80e88a87 0x15263078df30e05)) (q (w 0x2bda2bac1e315d1 0x26d452c457981c6 0x26da2bec6631472 0xbf41478ab90a12) (w 0x1ed22c6c6850cc2 0x126443f45938df6 0xad43238c3e8b43 0x2064407877514a2))) (q (q (w 0x1743eb85108b57 0x34bc3df45af8eca 0x38e22e5c8b91a82 0x10043df8cf907fa) (w 0xece25e83b287fb 0x16ae0f186770b55 0x17e65948dc909f9 0x16d20a2c2fd0289)) (q (w 0x198c35282db072a 0x18060f186aa8b6b 0x44487460f91be 0x202a307c60f129e) (w 0x1d244da89f30cc6 0x1cd44ac81e30406 0x16c008894f04ea 0x24dc424855b11be)))) (q (q (q (w 0xc4036879511be 0x253c4a5802d005e 0x396a005c00b0022 0x444a789f300ba) (w 0xb616188df003a 0xbe01687351299 0x2c0c07689f51119 0x202a018c28f0572)) (q (w 0x26d454d8345036a 0x198c018876d1472 0x78c33b802d129a 0x444a782c311be) (w 0x38c4f9802f12b2 0x199402e8a9a805b 0x237c4a689f30342 0x74016806d0016))) (q (q (w 0x2e26e8011129e 0x1f5c10080251249 0x396c3b2805d15ba 0x237c0d0854f03c6) (w 0xb0c4a68011129e 0x964ab89f312ae 0x3a2016c1711379 0xbf40a88643029a)) (q (w 0x5443f080e8805f 0xbf455085d70ee2 0x256c24281188063 0x39f44aa85550062) (w 0x444a788df03c6 0x38e41f482428233 0x3374243821d0f36 0xc5406f819b00be)))))) (q (q (q (q (w 0x2834581414d8b9e 0x1c408d4171934a 0x2fec30e83e90656 0x6542628a5f0736) (w 0x21ac0b8888d13b6 0x256c2e78315029a 0x78c33b800b1166 0x27cc08c8011129e)) (q (w 0x11945af400b91be 0x29c45438a8f029b 0x198c00582fd0d0a 0x27cc147811912b2) (w 0x237c008894f03c6 0x78c17e81508017 0x15540a8c5d70233 0x25644ad89550d0a))) (q (q (w 0x2c37386e10dd6 0x94008894f11be 0x2e4ab82c312ae 0x2232012c2c312ad) (w 0x101460941a185f6 0x90e14e8d768403 0x27ca14ec0b313e5 0x19dc0f182fb14da)) (q (w 0x9446f8011129e 0x24da195c17b12ae 0x2f4a2e7c20300c2 0x5f432089370ab6) (w 0x6ec3528cd50572 0x198c14783f1100e 0x26c452889b513e6 0x78c193877d0efe)))) (q (w 0x24444a884710cee 0x252c4ab8011129e 0x9d40c7886b0016 0x9446f81931092) (w 0x30cc32b111a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1157563659410702432),(2,1157563659410718876),(3,2150148363623434661911389267869700),(5,123709420404822),(6,163),(7,119860593524869),(8,2040039),(9,126457864577158),(10,119860593524871),(11,279805884528803069646210392096),(12,119860593524883),(13,702641815212294172),(15,8486470663285670854790),(16,486445391383273513),(18,117659086553174),(21,4219253766397522424581977686638737),(22,4686036006804967432254),(23,572017632795746342),(24,4685981958661636268070),(27,981900731069595794),(28,4686036006255144116265),(33,108209781791927237704228868),(34,131951194325124),(41,8744788131264694026292),(42,963836848294928470),(43,76473745537557335224016936),(44,1148550411634647175),(46,11400551763843016368132),(47,15101100189),(57,5192928283219387787527172536328232),(58,122060556394658),(59,13577366650333441073193),(61,38387896273771601955954735),(63,14905469169393964777511),(65,5111711973283449530799767854121013),(66,125359560491140),(67,1139543211977195725),(68,522465389087809556),(69,111225344864155832655675433),(75,8191286701821508419719),(77,9408924972111030304974),(78,9408979025201693687970),(89,69825498357791),(92,1932092070642745363),(93,8080394567646874599564),(94,67),(95,131956026753228),(96,1711437685778751596),(97,314470925970268387325136674848),(98,12013756469),(99,116010960257179),(100,572025879535198230),(104,9445881522747994726607),(105,1072091741243806940618624778244),(106,118207835955252),(108,14765236371),(109,15302025268),(110,1022574139672391729622659809284),(112,10000310324),(114,77078356174462170498187452),(115,1139537164662710374),(116,13208422760010325221414),(117,896305396288897076),(120,15385251158945677770853),(122,886400735277397600362601693191),(124,8782535928677774487155115175559208),(134,9445881515601102094555),(135,138555177050236),(140,4686022494356885004329),(143,9445881522747390787746),(144,76775054691292153923223700),(145,125908846616709),(146,139104328851662),(147,999920074226901139),(148,5131994375935777747448446611333268),(149,1013431975908974737),(150,77078319244940828349309135),(151,68010157747890537482051728),(152,14429184023),(153,125909316911319),(154,77380661420845722727334094),(155,108203546837467422681391177),(156,139103523110999),(158,4686036006802215575572),(159,8302025738897511932049),(162,572019281996062761),(163,9408979020803647176866),(164,1153060607929073883),(165,130568674500338612504674366),(166,1153045206041075745),(168,4686022496006152445993),(169,1017926779175133331),(170,1148540514217484384),(171,633902377990588220567572414517),(172,37782916828106973113630756),(174,1026936177587101844),(175,9445746393866707402911),(176,2535563671855190644012429787316228),(177,14765711381),(179,563012082606710825),(180,531472588342558751),(182,114859316620756203868667949),(184,531453895638245405),(186,1153060607929049303),(187,4503234731298638601069813579309198),(190,51509735027119074365772026651791638532),(193,69219194283963763933847583),(198,657599221734514775),(200,10537312308),(203,8301967182756440096913),(208,117658348077119),(209,138554573168781),(210,1148550411231920335),(211,13208413748962578186278),(212,16979533911),(213,9298167939327006572677),(215,4686036006804967432286),(216,77078208559971686953001128),(217,269902968640626434001976442908),(226,10773348923201055662084),(227,15237582624166085640233),(229,210015244730462),(231,125905692565556),(233,125905155432500),(234,774711505958502453),(235,1130529965207118029),(236,71946534327728328598774703518382358567),(239,886400735609443500039457857577),(245,767611684758568441729719123974),(248,1040455772629491847),(249,95668787273862),(250,126455515504774),(252,4612172457767900258321),(253,767571186850488053669044723721),(254,9298280527665604337704),(256,125354258882692),(258,31434764813860839438417937),(259,8486470663285737963668),(264,114859316629765055947644957),(265,140754468872411),(266,51177813401394139423601341664663535656),(267,93394205601241306692567093),(269,1153045214363123871),(270,15100780691),(271,15975411856364337012777),(272,1153045214363574432),(274,67405658192317795200655400),(275,115466436739914813580189809),(276,38387232159428960533610504),(277,102266259734690),(280,114859759342613977125863469),(282,77380144848943670346965168),(283,139654150996065),(284,77380587593335930254500013),(285,9445818464106941382829),(286,623994324093756107127457480757),(289,32040223852353383504846852),(290,1711436586065682485),(291,130302598029444),(293,933445177628180501812059029557),(296,108202661339683947062591529),(297,9150611998933997396054),(298,631425288912419899384035377314),(302,572020927907495956),(303,51509978373944357292863059640782471172),(304,1333127619021185060),(305,4686036011203483729982),(306,3800484190580187242537),(308,8855477608954727776388),(310,9187523476188339896360),(311,4612140932570307436576),(312,9335137995816192131278),(313,8781690632659889864870),(316,38387564200851427920756767),(319,1085469776657268881),(322,77078356138422377825763368),(325,1035947775090065607),(326,16644833367),(332,77075441242078467832651828),(333,12013690932),(334,136897721278495),(335,102266595065909),(336,9150305718973622263861),(337,169328347742228),(340,11363649242107862130708),(341,1135044006570106920),(342,14765670557),(343,12684795956),(344,846774597487591476),(345,170428463366166),(349,1396180759227973654),(350,125908510998661),(351,1384500),(352,8117513240722726240296),(354,16644374581),(355,139647976980508),(356,9445746393866841620625),(357,76774980697122785281097870),(359,208915598770268),(360,16912449588),(361,8191322731717166416004),(362,1031445275578351822),(363,77380587638373577205080233),(364,175929444081696),(365,1711436586065690677),(366,35062427716426863030337565),(367,69219305189670870863642664),(368,103915459944500),(369,9335083923479846879284),(370,139100905775156),(372,851282595698409525),(373,623988277066311086771828523061),(374,9445854485756463734944),(375,373896279723601161868227813407),(376,1153060608666992797),(379,1657456611449176161),(383,124826276857169123924820030),(385,131956228079773),(386,140202430685341),(387,4686017987455299616799),(388,9408884439714182652111),(390,1148522919883980959),(391,77078356066364783519350943),(393,76774980683611986398986382),(394,9445881520549575532763),(395,9335178533710866424028),(402,1117020816129425449),(403,175925081907217),(404,38388007003783337568206952),(405,963858838997090335),(406,1013431426019033128),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(412,252559716987521837668862312452),(413,3800484182883404521513),(414,881506399096678753204311326725),(417,9445872513350320816353),(419,125358017388676),(422,51509735027125421816706388805197905924),(424,1148550411634614491),(426,4686036008453496111135),(427,8781690634858375987335),(428,69521536631040636309446696),(429,13134644792563942072388),(430,126457663250566),(431,126458200121478),(432,1148557009174143198),(434,31133566489232894494941225),(435,13909417045911195541545),(436,1153061707843297487),(437,123709488152735),(438,1139543211977056444),(439,51177630844841241789245522049671249926),(441,572025878327066646),(442,15101173893),(444,923326993851793540),(445,1031445275578392782),(446,20771337609745775615891122542405337132),(447,932334193106534532),(448,140203169374423),(449,1787976885251268612),(450,986377388634980484),(451,572025880273813596),(452,4686036011203685048382),(454,111225344864159682557190192),(455,122105861690087993613058070),(456,14020088513050675093573),(457,31435797993673398306545684),(459,8214655695967844510660144619077663),(461,1153045214564819104),(462,113945612398711185963532310),(463,9335133491116314910926),(466,9445881522746920943823),(467,92367097700392),(468,70126146921143557438939268),(471,77076658808251026444042385),(472,13577312604388730724400),(473,9445881507353758130336),(476,1148557008301646014),(480,97020983006032652906577982),(481,8892371100950639263949),(486,16845930644),(490,8523395679379462021252),(491,1008926177124515936),(492,77380661380305075582533672),(493,123705595445384),(494,4686036002953320718365),(495,262463237744553761983627837444),(497,16710533160),(504,1878069770264682516),(506,126458938482903),(509,76473708756679523212951740),(510,1139536614907371670),(511,13208440776058035019846),(515,756686659403448351),(516,140202833797267),(517,123709487816756),(518,14765670452),(519,77682855991268427694989352),(520,5192923329040788679467099902705704),(524,38388006967745193223880735),(531,311994441502579288907440308268),(533,936835043887792261),(534,9187564039927376830671),(535,14094467124),(540,9445872508401713160352),(546,139653412757623),(549,170430141186079),(550,14430011444),(551,8053489704),(552,130568489947322884614144026),(554,210015244730478),(555,716154814057291909),(556,299617157098853710878579433489),(558,140754468610253),(559,14765711412),(560,14765711517),(563,6287809450646701754056857662750741),(570,262472305979671133941301526556),(576,108202919607636519910301769),(582,522451645192470548),(586,9445872513899338244253),(587,732933046702085125956226564104),(589,990880987457028148),(590,139103322169396),(591,4686036002953320726557),(592,2576165636820861038088427181686846),(595,103915594154037),(598,860291444220592181),(601,8782570592510031693764407253417988),(604,1153061706366836799),(613,1062975421308510260),(618,1008893187614048289),(619,176480139796511),(620,616566985794377865345715175477),(621,15101288500),(627,5940396592168358969392),(628,391842307860848669),(629,8486502191235264528518),(632,13577312605488242360361),(642,169333179719700),(645,531458844447211542),(647,1085494519158644788),(648,107598678045244540498288645),(651,11843476296793443860581),(652,1153061706769506511),(657,14430027923),(660,37782658384512368349880352),(662,138546787590231),(664,16980263069),(665,37783101241478125596180500),(667,14430011540),(668,21476155454),(669,563016480854368285),(673,37783433390990832800612384),(676,4516303814639266072809833827173697522455691268),(687,9150666049822886010953),(693,13872514559911377379369),(696,4464634540571842830353),(697,67103316016394208050987140),(698,4686036001306670604320),(700,15369732229),(702,1878069771338424340),(704,190836674918686786688015853498415714534878587329437725),(710,4686036002406786310176),(712,1085494519158989007),(713,1553778156534546436),(716,569488085552399661013181997104),(718,206716307046501),(719,1441291533097287728),(720,1153054010858676319),(721,14905478176593219559468),(724,1148541614467727558),(725,13909313462567795408937),(727,765082006927618030761226444841),(730,940944446718709459339522252844),(731,2515296122367639844610651296153604),(732,307042076661112988414421516332),(737,12819210398),(740,175930384064541),(741,1139543211977138364),(743,732925184625604608691699761169),(744,1135039063399170220),(745,1135037413527888044),(754,175924612145169),(755,60819442221795472521859221434713882694),(756,38387674840762030303215636),(759,8892375605650314879142),(761,16980304029),(762,572025879736918064),(764,5192923331156999191128259740041336),(765,5977402679103629238345),(766,1148555357825917087),(767,77380661434356521609183406),(768,4686036001307006246953),(769,1144045712428351662),(772,4686017990757257633833),(773,38388007003775635751690262),(774,34714098374253732081288633675789849248441403891718),(775,64683730027417305919176757),(777,5387052824449145184297),(780,963858839332913238),(782,1013423726283423879),(783,108210298305266003730644999),(784,92367097618472),(786,2576175541247722080363811120365630),(787,170981641928745),(790,14698602655),(794,657599221734514785),(805,126451958202455),(808,139103053660256),(839,1148550411231879313),(845,37783433390979284707196964),(846,1013428127752904839),(848,31434358890913976117501960),(851,1445722007819239446),(852,11843381719552337100862),(853,572025878662783014),(863,7261734054629726861080875672330310),(864,1720444884026638398),(866,9187564039927511089359),(867,1148548761762881695),(872,1153061709319626942),(877,1117016417478754424),(887,108206203191135883687157858),(891,118211393142943),(892,31435797858557162812678176),(894,37783470270965980770877486),(897,1823994134176776196),(902,572025879938170928),(903,19608405122490663825724948916166008870),(904,11843318661460032880688),(905,126113435359428612),(906,4686022485557368897567),(907,3318031),(908,3481873),(911,139102583201864),(912,1148557009375387855),(913,3252503),(915,139647976980532),(916,8523427206779433664659),(918,4237311749177297981555786200275051154778791982),(919,140204712927451),(920,3383583),(922,1139547610292166804),(923,1139547610292166844),(925,139654151798910),(926,3252517),(927,9408956492909435781240),(930,86441664369572614550798343),(933,3449129),(935,3547433),(936,118211594543127),(937,531452245901025302),(938,1783483730447679532),(939,1819512527466643500),(940,8117346605888185802900),(941,1139547611030364308),(942,14942340130748496445506),(944,14698127508),(945,9371954918371362455710),(948,3547445),(949,1220660),(954,3547447),(955,126035018231867610875183154),(957,572025879736934453),(963,3547457),(964,936836143399403655),(965,767558491579603392993440219140),(968,170430141087763),(969,122060489285782),(971,1148550411231420573),(972,3318105),(973,1148554809277931677),(974,14610298737421724516418),(975,140754200436965),(977,1026900988382969956),(978,80273342496840),(979,1134987379439861884),(980,3383639),(981,3449175),(982,12654934865555545899046),(983,3800308528752095395862),(984,77078356174462170967818414),(985,1148550411634647206),(987,1143994578694602878),(988,1071984270166999175),(989,1396163716596441095),(990,963850593599782998),(991,139103322169540),(992,4685995468910628347945),(993,1035908187637710950),(995,1153060608466002139),(996,11363757328498919055401),(997,3514721),(998,1008886589873487968),(999,8560329705974398599375),(1001,3416421),(1002,122060220784775),(1003,3481957),(1005,13540410107939457957927),(1007,3449191),(1008,3481959),(1010,33854018585804027250196524),(1011,4612194984565083021344),(1015,126458266828947),(1016,124826276857168573095288894),(1017,1153054010859167904),(1018,4169419053361137000486),(1020,175929443983377),(1024,3481969),(1025,9408979020803848028308),(1027,1878069770264682532),(1028,15385147564608570433577),(1029,114856402354971227422957684),(1030,4464643549974282149956),(1033,125732343992048642205040681),(1034,139103322128532),(1038,15385052987364913618985),(1040,175928370339857),(1041,125352446599209),(1042,72846562295392469364818062),(1044,4353868484647726604310),(1046,3137845),(1047,51177630859696522260652070948608983044),(1050,1035913684323213340),(1051,8781695141208057888974),(1054,88512699531280),(1055,9335137996365679403184),(1057,720662262109577349),(1058,227057674674207),(1064,14020088513050675290157),(1071,1117012568181407864),(1073,1148550411231821983),(1075,2150190453584585897409895756611588),(1082,1711436585662931035),(1087,1153054010859307153),(1088,9408979012007419895970),(1090,1008924524165496928),(1091,1148557009375502556),(1092,711649014467035166),(1098,1013429776952729672),(1105,4612235521360111583261),(1106,140204713058509),(1108,1148541614467727495),(1109,4686036011201939808287),(1110,123709890871368),(1111,1711436585662963804),(1112,4686017994055791935519),(1114,544999333565816861),(1117,9445872513350320750740),(1118,4612208498112744235040),(1119,139646433435745),(1120,1153061707037786271),(1121,572025879736524820),(1122,77380144857964065217847501),(1123,139103322169492),(1124,69823878811472223750733972),(1125,77380587629366377950445736),(1127,125352446558295),(1129,136905372770529),(1130,69823878811473873018175636),(1131,138546787393623),(1133,1148541615004549255),(1140,13577312604388730732561),(1146,120410952949910),(1148,918838238302544004),(1151,38387859353261304801902633),(1152,140204444623077),(1153,139649251532840),(1154,614090803742624650714901151877),(1156,113949449821391273751011369),(1157,15436669071),(1159,136353803935830),(1161,680108419080142880),(1163,9445872508401713160340),(1164,140202833797270),(1165,9445881516150522241184),(1166,1040455223410835663),(1168,1387164214124453908),(1169,4464643554372395450400),(1170,13134545706772720951337),(1172,92368977051688),(1174,1116972980930379896),(1178,9408852910117939150934),(1184,1819512526996881452),(1193,123705862897680),(1208,277331515939669825596911108140),(1214,14093983877),(1219,123708883902597),(1220,88517128732700),(1223,7637744768020833730696),(1224,1387137825308483604),(1226,13208364209916567142441),(1233,9187564042126802657476),(1234,21475090461),(1235,14093884498194169839678),(1236,554007629513621526),(1237,170430141210655),(1238,1148536116574019782),(1240,3383607),(1241,1720444885033295903),(1242,3416445),(1243,4611965270744698748960),(1244,292172589466394829779835781141),(1247,1153061708313116883),(1249,544759509646406076895413289100),(1250,227057674731542),(1251,1116968033195065393),(1252,14899929238),(1253,16846127252),(1254,1153060608667254932),(1255,1396180759832076310),(1256,1441185968370737169),(1258,140202162667679),(1259,3383679),(1262,3121521),(1263,1148557009912430812),(1264,33551602663459633196646444),(1265,4686036011203080994847),(1266,108203214782563847118823494),(1269,3121473),(1270,1139542662221324422),(1271,1148557009912299708),(1272,127008023134343),(1273,2039860),(1274,1013397337400311944),(1275,633902378027486230457500319903),(1276,140204713124072),(1277,38388006990271438637482046),(1278,1148557009039925468),(1279,8449613206687204286623),(1280,2548021),(1281,9335137996365948010692),(1283,77077913376038260135559344),(1285,1026943868463816800),(1286,2629943),(1288,1153054010859290769),(1289,85769960357916),(1290,421970241705590395131748121241119851954180),(1291,140202431144086),(1293,631425590627289396237514752148),(1294,1153045213624926303),(1295,126458199482487),(1296,136349442048052),(1297,1139537163924217958),(1298,4169419053360532946964),(1299,1139533865389334624),(1300,1144039658134380649),(1301,14765711508),(1302,125358352932996),(1304,139654620700759),(1305,1139536064412590180),(1308,3416373),(1309,572010482345754653),(1310,210560637861920),(1311,9445881510652964102334),(1312,88521222914078),(1313,3449209),(1315,1026907584580100126),(1316,125352446664809),(1317,1153060607929073823),(1319,945824647734861876),(1320,3383655),(1322,4612194980715517157393),(1323,1139547610023682263),(1325,140204713017569),(1326,138555176222816),(1327,1153061707440586911),(1328,123153356161064),(1329,21475876912),(1330,125909182554260),(1331,2531625),(1332,68914527665196939723743260),(1333,118207634505758),(1334,531458844447260704),(1336,4686036008453496258598),(1338,1139543212245655721),(1339,77380587593330983257620649),(1341,14020088513050675257377),(1343,138553766912117),(1344,15385575406573170630697),(1345,170432825540646),(1346,136905372795105),(1347,69822344118304),(1348,1153045214430683343),(1351,4686022485557972975654),(1352,4237560836368527143661732561939059442133909510),(1354,131948912320599),(1355,131956428636247),(1356,76171182117838041390874757),(1357,169332575739940),(1359,1396180759832076326),(1360,170432825565222),(1362,117659019255848),(1363,1711437685778710620),(1365,1148557009375469775),(1366,13503584176538181550119),(1367,4279923877417926819872),(1368,4279923877417926787092),(1369,633898146676441616215547707565),(1370,8523395679379461947524),(1373,572025879938187356),(1374,14020088513050675388461),(1375,8892375605649576943782),(1376,69822545444896),(1377,4169419077550594138141),(1378,131956831232041),(1380,131956697145449),(1381,16644751479),(1389,1720444882952634419),(1390,3481897),(1391,170430141087775),(1392,1153061709319880894),(1393,14093623317),(1394,170430141284371),(1395,1044961022799282309),(1398,118211593625623),(1402,7674566190327676371077),(1406,1693419988264484965),(1409,1396180759227973663),(1415,44734867520723646128136209),(1418,14430027926),(1424,1720444885033213983),(1426,9445818456959444705440),(1427,9445746393866908729503),(1428,9445818456958974943392),(1430,107601666485341776270606372),(1431,126451958226985),(1435,2535603292889062655211326757535792),(1442,1085494519158849702),(1445,1153061709118161007),(1446,1396172513494868009),(1450,131951059410985),(1451,9445818456959444811983),(1452,15033376855),(1453,13208332683068834390057),(1455,1153045214429700129),(1458,14093884498194169970750),(1459,9445881507354093740240),(1460,131949516365865),(1462,14094540948),(1463,1116979577060253719),(1464,14093884496544566927422),(1465,14093884496545103724606),(1466,123159664599136),(1467,14362288225),(1468,10603790399),(1471,1135032458745421929),(1472,596749970605233053198351302801),(1475,139103322169365),(1477,1026940575902449812),(1478,1117018059497611305),(1483,463926291117547561),(1486,1153045214430617760),(1489,9150589481488032718968),(1490,74961333861926786544353400),(1503,15302434957),(1504,1711436585663029340),(1506,1711436585662906427),(1507,9150580475938179620984),(1508,9150553421901131186296),(1509,309519165997544756919495245870),(1514,69822545526806),(1516,9298163434072474353694),(1517,1396220895764561958),(1519,1008898681346793512),(1523,1026940575633998021),(1524,122060220211335),(1525,1040455223410417811),(1526,118207567093831),(1527,1720444884563640379),(1528,9298167939327006572692),(1529,86871083065377),(1530,62871780364728737918419079),(1531,2271899778577775274351287710793772),(1533,981902380337037398),(1534,11843278096073809510408),(1537,76775054655263353682968724),(1539,2576128491667288936085707345477676),(1541,3800484181232660586504),(1543,1139547059999326328),(1545,125358419640452),(1546,572025879938170912),(1548,13577312604388730732585),(1549,222108462866476),(1551,77380661366798129219485894),(1552,2941239),(1555,14429167637),(1556,1004420922859913246),(1559,140204444623080),(1560,170432154550294),(1562,1148557009912316094),(1563,111225787599528250737033264),(1566,1040449725516660871),(1567,13208337187768711561257),(1570,10921017483819036778504),(1571,15436906723),(1573,3800245474508417523734),(1574,25703202864),(1575,14698111124),(1576,170434436251686),(1579,14093884498194169970782),(1581,139104932995304),(1583,130307430326404),(1584,170431214927919),(1586,7674638256168252850309),(1587,9150566960191495512184),(1590,131407076188294),(1594,1116985626119446648),(1595,66527433236500),(1596,169332911284244),(1598,139103322013844),(1599,9445872513900143747292),(1604,123709488251039),(1607,1035946125889290374),(1608,1139542661549391900),(1609,14093884491596093440062),(1610,1139537163991171100),(1613,9445872500154771439775),(1614,1085497268072390820),(1616,14093884498192559169598),(1618,419247151880939452737499316630907215060998),(1619,14765711556),(1621,206716307144808),(1623,1126026915805282482),(1624,131956831363177),(1625,14765670533),(1627,1873563973359403112),(1628,14899929286),(1631,1153045214564941983),(1632,123709152272532),(1633,139104932995241),(1636,3837377660034230853640),(1637,9445881521099398504670),(1639,17114521759),(1641,14765162643),(1642,15385147558008279416877),(1643,1153061706366836926),(1645,9445881516150522241214),(1647,5172633491494854327299237135769750),(1648,175930383532063),(1649,170432825565206),(1651,1139548160517439645),(1652,531458844245884950),(1655,138003609215111),(1656,196266382622740),(1658,122060220809351),(1660,118211594543254),(1662,36574359997418663529668637),(1666,1148544913002610895),(1668,14093426709),(1670,1121528264248836324),(1672,210015244755038),(1673,15101255839),(1674,9335137996365948010660),(1676,175926021447709),(1677,13577312605488242302993),(1678,8892344050210917433480),(1679,81921737293877),(1680,9445881507354093281437),(1681,15101214877),(1682,175928370397215),(1683,14899929223),(1684,14429691997),(1686,118211594469511),(1695,38387859407305048609513501),(1696,139103322169477),(1698,10920940921525658525704),(1700,981897982156013608),(1704,38387859416312250951516198),(1706,29059178544),(1709,9298167939327006965956),(1714,175929444253737),(1715,1711436585663037499),(1717,4686036011203080994878),(1718,227057674960990),(1720,435612607289646074475240797942137170837510),(1721,107598678058758090038738980),(1724,1387164214124494893),(1725,123705862881296),(1726,111225344837137533896097839),(1733,5111761501465224958596606862622853),(1736,1116980128896811128),(1738,9150598490336890331256),(1740,9150598493085333971064),(1741,631425893449098665299302154399),(1752,1148557008704381135),(1753,9408956494009484279928),(1754,108203546837467422882717769),(1756,9408915964910768808070),(1757,71946818278980552635422414790740557830),(1759,74962293160180313788874872),(1764,9335169517714511872120),(1766,14093884491596093440031),(1769,117661570228367),(1771,1121528814003601508),(1772,126459139006569),(1774,119860593524808),(1775,69825296908320),(1782,1153045214430625949),(1788,9150242665829321703544),(1789,14020088513050473570349),(1790,1711436585126035509),(1795,11474370266987869290537),(1801,170434436784181),(1804,1878056573507805204),(1805,762603104460553606615871422470),(1807,1139532215585407016),(1809,16979828883),(1812,1157564208629399648),(1815,13577312602188096577573),(1820,125908712800453),(1821,51509734987502575367690101888523583492),(1823,125908243038405),(1828,8302025713058183258245),(1829,92368641335345),(1831,122406174444905658178387972),(1832,123155302629472),(1834,74959636536262336344899704),(1835,139104395993248),(1836,1139536065151516876),(1837,169331569106985),(1839,11474338740137854574621),(1847,1008927276904005728),(1848,139104395993233),(1849,139646433435735),(1854,1139547611097506017),(1855,131956831748201),(1860,4464580491329805754397),(1861,166648580784930822),(1862,1769972931901112364),(1866,8412417925680925843484),(1867,1144040757646008425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c4fc85470b9d 0x2084543878112b6 0x253c0f1828f04ea 0x252c4ab89f30022) (w 0x64c424817b0016 0xcac446802511be 0xa9a195c61912b2 0x6dc011863902fa)) (q (w 0x29440ff84970a56 0x1fec3ba874f0ed2 0x1c3c045834f100a 0x252c4888951126e) (w 0x253c0f186770016 0x9dc4ab828f0022 0x22e01288df12aa 0xbcc295c6271699))) (q (q (w 0x22c2ea8ae10b9f 0x237c008894f12aa 0x255c4ad86d9004a 0x18662c189f88117) (w 0x140433285af1cb5 0x22c49b8619129a 0x255c008894f12b6 0x10a045c02511be)) (q (w 0xa3c15489250052 0xa43cf894c8053 0x1f4c56e87e10dca 0x1db43b889551472) (w 0x78c0458aa10062 0x237c4ab8011129e 0xbd41284043804a 0x1d7c4d88a51153e)))) (q (q (q (w 0x78c0108e5b0b66 0x253c4a6808b8cee 0x256446f89570022 0x3a2154c0250086) (w 0x1a9417986831696 0x26c4528882b153e 0x19dc331875f0ed2 0x183c480895a8b5f)) (q (w 0x2c4a5804312b2 0xaa64ab80250552 0x1d2424b81fb04c1 0x78c33b832b0eda) (w 0x444a7802511be 0x1bf2307c95512ae 0x37f435284f10bb2 0xb6417c84e109c6))) (q (q (w 0x26d4400877d1aca 0x198c3b687711362 0xb643208a7a8c33 0x2b7452887830c3e) (w 0x7ec0be84970e8e 0x2a6c3e480cb004e 0x254451c89b50a0a 0x78c33b86630656)) (q (w 0xaa44aa8619051e 0x9446f804312b2 0x444a7800b1296 0x1142195c91112ae) (w 0x2dc05a875d0dfa 0x306c3b485d90b5a 0x14142788617000e 0x138c0118041036e))))) (q (q (q (q (w 0x98406584e109be 0x1ff430782d9092e 0xae4195877f0e92 0x9dc30c8a9f18c2) (w 0x78c14782a912aa 0x253c48889510cee 0x9446f89570022 0x10c4ac800b1296)) (q (w 0x1c2ad8936800f 0x237c4ab8011129e 0x255c4f98007804a 0x31e2021cb770083) (w 0x2de02080b58196 0xacc024829701f5 0x78c2ac85ab1506 0x1dd43aa87e50e46))) (q (q (w 0x2bf2024c2fd1032 0x3ee33d894d04a6 0x20ba129c1e31581 0x6dc0dd864703be) (w 0x35f20dbc2a3054e 0x1214513426b84d6 0x101420180368553 0x2ca43f98d48806f)) (q (w 0x196c24e82d08657 0x100469144518cbe 0x23bc162849c892f 0x138e689867b06b2) (w 0x247419682c508bd 0x138e200867b09c6 0x237a2d5c6e319b5 0xac2271c4e30c42)))) (q (q (q (w 0xe9c47041cf839e 0x132411242b189c6 0xa143908e1e844b 0xe9e32f82a6850b) (w 0x4240838e1f0581 0x100465c8435099e 0x210413380a6820f 0x29443fd8d1b071a)) (q (w 0x23942a685d707fe 0xa4c2db40a78022 0xa9c490833d0a1a 0x35b4332875f0fa2) (w 0x1adc35782af0d06 0x140405388eb0dca 0xe641d088e30a9a 0x32c19b83a31c72))) (q (q (w 0x2db4209803f00a2 0x23c470f835d0716 0x1324267822511c2 0x236424c84bf09a2) (w 0x237434f840111ca 0x44083890b0692 0x10ca053c2b111da 0x100408380a700ae)) (q (w 0x220a02bc2b111da 0xac44768057053a 0x10044948814814f 0x4261d2839e820f) (w 0x1b641c089f90b16 0x238405388f1050a 0x23b42008011020e 0x61418e41078562)))))) (q (q (q (q (q (w 0x373441c87870602 0x126400888e511d6 0x23b4200810719ea 0x89602b88830562) (w 0x238452b869d05bd 0xac44768401044a 0xd246964225820e 0x23ac11288e304f2)) (q (w 0x15c441801111ca 0x23b40838cf50932 0x104202bc4010562 0x304c05388e1022a) (w 0x1b9462d85830426 0xac4476840100ae 0x162a02bc1070012 0xe044fc84cd073e))) (q (q (w 0x33d402b88f1050a 0x23b42008011020e 0x44417640578562 0x29e25e86e11232) (w 0x15c0fe88e111e2 0xd62083c2b111da 0x100400884330206 0x15c0fe88e111de)) (q (w 0xcaa112c2b111da 0x20e437587870a72 0x12d416f89a70b16 0x12fc25d88830602) (w 0x23bc20082250932 0x19bc02b81fd11c2 0x23b400888e5020e 0xb447142258562)))) (q (q (q (w 0x12d444182df0602 0x4447284bf0976 0x23ac08388ef0802 0x7f44708225150a) (w 0xb615888ed00ae 0xb403a84870001 0x7f447082250d02 0xac447688a100ae)) (q (w 0x23943bd844e805b 0x15e15888ed0022 0xac447686eb197d 0xf9c0ca84fa820f) (w 0x23ac3758107065a 0x15e15888ed00ae 0x15c47886e1197d 0x852083c2b111da))) (q (q (w 0x8b43bf89f31472 0x141c1868841064e 0x162c66b83e91c96 0x6541ec84fb11d6) (w 0x1e6c4308107065a 0x15c478826d0dc2 0x239446c88a111ce 0xac447684dd0022)) (q (w 0x43c3738a4a80af 0x15e15888ed00ae 0x19d40bd816907c5 0x44472802d11be) (w 0x15c44182b111da 0x20e43c38ce0820f 0xb446f81fd9642 0x36d446e421591de))))) (q (q (q (q (w 0x1f7c10a818311c6 0x23c44758b211066 0x1b9c37086eb11de 0x44472810709ee) (w 0x23b426e802d11be 0x41e02b88830562 0x237c33a816913e5 0x23b400888e5005a)) (q (w 0x121c430817f0562 0x15e02b8883020e 0x1b9434085830271 0x23840168aa4820f) (w 0x18e4153405780ae 0x27cc0658137051e 0x1da4419875b0fbe 0x10ec0a58c9311c2))) (q (q (w 0x15c24c88f11206 0x23741a586051cfe 0x44472802d11be 0x55a09bc2b111da) (w 0x1d6c39b84c501be 0x27cc5ef86d90022 0x15c15888ed026e 0x237c09c88dd0c0a)) (q (w 0xf243144137805a 0x16ec4658e1f077a 0x23ac37280570b06 0x4e415888ed026e) (w 0x338a09bc02d11be 0x20c43ba8777083e 0x240c3428ca11072 0xb446f867511e2)))) (q (q (q (w 0x140433080570932 0xac4476801111ca 0x52e147813711de 0x27cc0a580730361) (w 0x23bc01688df0022 0x23b409b82ab11c2 0x36ea039c8e30562 0x20e40f4877515ca)) (q (w 0x198c1478d11151e 0x23c434289f31206 0x23b400888e511b2 0x126401688df0562) (w 0x141c09b88ef00ae 0x101c20d414b80e6 0x12dc441832d1c72 0x1cc0a584c50982))) (q (q (w 0xaac47088ef00ae 0x1ce15888ed026e 0x23c437581af11d5 0xaac47080730dc2) (w 0x4dc47780570932 0xac4476801111ca 0x11c65282a68297 0x191455e842907c6)) (q (w 0x120429786470c72 0x52c46e8e7f0696 0x1da44da87ab0fbe 0x1a1441c88311066) (w 0x103c47888eb18ae 0x238403986e10dd6 0x126409b88ef0556 0xb446f867500ae))))))) (q (q (q (q (q (q (w 0xac4476801111ca 0x8bc54d402d91b2 0x13cc0eb828a80af 0x2fba039c64f0862) (w 0x4de5fb8971076a 0x273a0a5c01107e9 0x217a0abca9f008e 0x15243ab4183896a)) (q (w 0x69442f41af817a 0x395a0d8c485114a 0xbe474641d7832a 0x2c40f589cf0e82) (w 0x2c6336828f0006 0x5ec44688b112b5 0x22cc72b81d71006 0x3b40cf82a083d7))) (q (q (w 0x256c13d8ce31092 0x245c4aa86dd0b3e 0x19ec63b80cb03d6 0x19f440c87750f0e) (w 0xafc336894d0cba 0x964a680250ac6 0xc3c08d8e13133d 0xb0c44c8c75032a)) (q (w 0xa9c0658815080a 0x1dfc4d88a390896 0x7ae14784850efa 0x6541508e491b21) (w 0xfbc01b8e58842b 0x35c496808f0156 0x1bc09f821501c6 0xc6c133827b10aa)))) (q (q (q (w 0x366c4cb899f05fa 0x121444c819503ae 0x4fc33281ea827f 0x4fe1618975057e) (w 0x8743b08bbf1385 0x32c43c817b18fa 0x1994044875319d2 0x25d42428679051e)) (q (w 0xafc07b82fb02b6 0x10fc161800d027e 0x4e40054025804a 0x39c4424400b804a) (w 0x4e613b827512aa 0xc8209fc4e71cad 0x6860bd81950342 0x68421c86dd0b3d))) (q (q (w 0x20643c38139027e 0x197433681a901f6 0x94016856f1466 0x36cc08f400b8016) (w 0x121436e8a5b0b8e 0x27340b48a20804b 0x2264242800b0b76 0x28c472b817b03ae)) (q (w 0x107437482130362 0x135c44c40fb851a 0xbf40bd8195063e 0x18740f881288273) (w 0x21143f888991302 0xbf4171831b0efa 0x299442f81390cae 0x12142bc83330806))))) (q (q (q (q (w 0x267c40a8653080a 0x107400588cd004a 0x4a614680fb132e 0x2f5416280ed1ca9) (w 0x944cf81390252 0x20540058405119a 0x2fd2094c41d051a 0x271c42a819f1b2a)) (q (w 0x217c094826704f6 0x299420284030666 0x3ec4cb88cd102a 0xa34242800b0af2) (w 0x1a4c35a40fb883a 0xfbc6ca88f9048e 0x5a2051c0ab0146 0x35b2094c67902fe))) (q (q (w 0x108c09cc77d0c6e 0x19e4674831d04ba 0x1e2209fc28f05fa 0xb2c1d48d9907de) (w 0x28c106820b0502 0x2154031808f058a 0x6546c8813f030e 0x21e449681291132)) (q (w 0x32c51080df01ae 0x15e4012899f01f6 0x233414684850016 0x129c3594025883a) (w 0x2dc207dc6910bfe 0x175c52889d701d2 0x4fe57186a481d3 0x1a820d8c65b19f9)))) (q (q (q (w 0x219c07a41eb80c2 0xa4414981bb036e 0xa9c151863f0c8e 0xbf412540f58ab6) (w 0x14fc6dc8540836f 0x8362b388088417 0x29da10ac67b0081 0xba2112cc7f05ae)) (q (w 0x88c07280bf092a 0x1b4461a88c10432 0x1b6434880110f62 0x8661f288e881cb) (w 0x88e458865f0819 0x15bc11181d71119 0x31fc4ad864f126e 0x1ba4242817b110e))) (q (q (w 0x91e00589368447 0x89401682231cad 0x8963748485048e 0x255c53a82230059) (w 0x24dc0058e57042a 0x9b60288b148447 0x9e64118b45165d 0x30fa142ce9510d1)) (q (w 0x41449642919842 0x31b436b429381fe 0x13c407487fa853b 0xaae2eb82fd03c6) (w 0x2512157c4dd0519 0x4449e42b1804a 0x19e033802c8583 0xb5e00880ff0fdd)))))) (q (q (q (q (q (w 0x141216fc43b1279 0x198c51c89b5027e 0xb8e21d8040827f 0x1e8a174c33b10dd) (w 0xcec4ae42ed8676 0xc7e220893c861f 0x52193c4411115 0xce2195c48f08fa)) (q (w 0x76454f42498492 0x13241eb41d98eea 0xed43f2432d899e 0xce63218adb08aa) (w 0x260219dc0270e25 0x216a19ec5530ad2 0x13521acc189030a 0x61c436438d97e6))) (q (q (w 0xb4c6a08938873f 0x2fa1d2c40119ea 0x280a1d4c4c7099a 0x3419743c98b0a) (w 0xf663718b66865f 0xf2426c86351259 0xf261978335008a 0x269411b8ccf1111)) (q (w 0xa9c51c877f0b92 0x32c1e487a30cca 0x1f3429b801b051e 0xcbc02287bf0be6) (w 0x330c08343c98f4e 0xf243de81a910be 0xde41c2837f008a 0xcbc21787a7001a)))) (q (q (q (w 0x24d2083c00d0666 0x1b8418a43c9897a 0x9621f8024862b 0x1fba196c4bf0659) (w 0x166c12243e38022 0xfd633689ce848b 0xf0a1ffc1991085 0x19b415d437786ee)) (q (w 0x4d600881348577 0x20321e1c66110a1 0x15540ef44078cd2 0x9a6006826883bf) (w 0x55a207c597084d 0x155413541578cda 0x9e613c8b6884d7 0x1ea208c19f1c91))) (q (q (w 0x16545fb407b8bc6 0xe7633b839c883f 0x2aea194c6670651 0x165c4f044278cc6) (w 0xc1e0bf83068873 0x1afa227c037085d 0x152c2f344818c7a 0x13262ac8608892b)) (q (w 0x5a268c67902d1 0x199c2504017849a 0x12860dd8e3a849b 0xb21c7c28f071d) (w 0x162401642c38586 0xa06140802c89ab 0xb2141c2830059 0x161401644d98b0e))))) (q (q (q (q (w 0x14e62bd802c89c7 0xb22a4c57f0059 0x9f40164287850e 0x1be037802c84fb) (w 0xb2036c06d0059 0x194016406b80d6 0x7b60f6802c80cb 0xb20f7c1ef0059)) (q (w 0x73401641c98392 0x826104802c839b 0xb215fc2bf0059 0x7dc0f9402d841e) (w 0x7560fb81d483e7 0x163a107c1f70511 0x7dc2c5428983ee 0x1c60fb80708a97))) (q (q (w 0x1220fbc1f70589 0x182c3db42c5852a 0x10d416980ed0792 0xde41998331020e) (w 0x1f341b58889083a 0x1e942a383310882 0x1f0c0f18583125a 0xb4e02284e30aee)) (q (w 0x7522a6c32f0899 0x90628d851f0482 0xb4c19783350a9a 0x147e271851e85a7) (w 0x147c3d281ad0bf5 0x6b619a832f008a 0x41c1b5853b1111 0x10fc3de451f8662)))) (q (q (q (w 0x6b43d185630a3e 0x11043e6805f0036 0x6e006832f0f4a 0x196c33e820d1021) (w 0x6b6336801b020e 0x6b43d1800d05a5 0x184c3d287bd0036 0x7ca00dc18d0036)) (q (w 0xdfc227418d84b2 0xcbc00d800d06f2 0x6c161892c8037 0x90404587a2835b) (w 0xcd4197810713e6 0x6c49680110f86 0xcbc217408b835a 0x1f0a0f9c00d0666))) (q (q (w 0x1e8c33080110f82 0x41c022808b0b06 0x6c49681ad03e6 0x1f0c1a582ec841b) (w 0x6b40f987a50022 0x24b4022808b0b06 0x16a46ad408b8036 0x8343db808b000e)) (q (w 0xcc41bc838503e6 0xcbc00d800d0666 0xce2003c1070d3e 0xadc1598295049e) (w 0x1a1417e84550786 0x22e2df8c9c8037 0x41e141827d0455 0x9dc5a68a0d1a49)))))))) (q (q (q (q (q (q (q (w 0x12ec0c141ad85f6 0xbf433982b68307 0x54007800683e7 0x154c4aa400f8032) (w 0x104c32989a3126e 0x120c4ab8011129e 0x1544aa4019867e 0x104c329851b0b7a)) (q (w 0x329c00c8547067e 0x2a200cc483067e 0x752025c0ad0096 0x14841d5823f0066) (w 0x2564194895a8067 0xfb42de80328153 0x6a4455852c8067 0x2a42106c43f1116))) (q (q (w 0x26d41fa815701de 0x206440887750ed2 0x197c4f1867d0962 0x1a1449f890d0cce) (w 0x1a11fc30b051e 0x377454c82418e52 0x12a44da872d0716 0xd4c54f87150eda)) (q (w 0x14fc3dc853d03b6 0x17542ef85dd0c0e 0x24fc4868605001a 0x151c18589470d0a) (w 0x3bc1b742598a06 0x26d41fa815702da 0x20e441887750ed2 0x2b242ae825916ca)))) (q (q (q (w 0xe2449e823f16d2 0x199c32f828f0616 0x251c342890d0c0a 0x2bb44f1423f926e) (w 0x9664b4830b07ea 0xdd405f84771965 0x2db405f427d8802 0x9a400384b501ae)) (q (w 0x27c412c891d04fa 0x1dd422086050802 0x8fc2b4867d1032 0x966333865f041a) (w 0xe2213ec3010495 0x18344f142d38616 0xa3c18583f502ae 0x2f434282d312f6))) (q (q (w 0x26d440c87690eea 0x197c2b4867d1022 0x1bbc21b42ed8cce 0x1af407684990c82) (w 0x1dd418583f5049a 0x203c4eb8a511032 0x175c333865f0cfa 0x15a41768983049b)) (q (w 0x9661068259047e 0x256433e82d304f9 0x8fc2b480bd04b2 0x8fe10686670cbe) (w 0x7dc076806707b5 0xd43de867b07ea 0x17c0cd87611386 0x1dd44358e2301be))))) (q (q (q (q (w 0x19f440c83070602 0x2ddc4a58569090a 0x834333865f126e 0x30f44f6420d847e) (w 0x17cc43688710802 0x20643ba83f501da 0x197c183867d049a 0x93618086050cce)) (q (w 0x21a43a980ed07f9 0x2b242b489390be6 0xa3c3028667049a 0x836059823f041a) (w 0x8fe32f866705dd 0x9360bd84d11481 0x3f608080fd000d 0x159432e8809196d))) (q (q (w 0x9f617d83f484b3 0x15c41c6850b057d 0x196c667888f05f6 0x10ac33485571096) (w 0xf1c076888512be 0x26b467c8d050776 0x17cc4b484011272 0x1d841eb42d39296)) (q (w 0x10045b680df05a6 0x1052169c94b01be 0xb4a176cd050606 0xbec24642d396b2) (w 0x44295895e85df 0x223c16182fb13e6 0x1f84014432f93aa 0x1dc451c87d315ba)))) (q (q (q (w 0x2e5c26a43318eda 0x444af82fb0d02 0x27cc36f890112ba 0x2754447832f12ca) (w 0x446868680865f 0x259c200832e8667 0x189c581432f85a6 0x109461f433585f6)) (q (w 0x19d44d88a510572 0x299c13042b983c6 0x14541874339854a 0x277c16189f30836) (w 0x257c52e89f90926 0x27ca1bcc0df0022 0x252c1a582c3061e 0x24e4008895f065e))) (q (q (w 0x204a1bfc2d312ce 0x6d42ea880b136a 0x16bc0aa8a9b0d9e 0x106c1e684650922) (w 0xe160f1828f0cc6 0x1e743ae8383071d 0x1a9416786870b5a 0x381c0be43838cc6)) (q (w 0x1c4df803f0baa 0xe0c23280d9082a 0x1f242828a9b004e 0x9dc33a8a39136a) (w 0x3660f1828f0cc6 0x7fc1c5c2f50941 0x1d246b2879118c2 0x134c06c877f0eda)))))) (q (q (q (q (q (w 0xe1471c8345075a 0xa3c0f18335111e 0x19d44b0891513e6 0xde42a380df0ec2) (w 0x257c197894b0696 0x259413b89390022 0x259c1bf84d91202 0xb4c4b3867f05a6)) (q (w 0x124419f841a81b3 0x8f4329851c83ff 0x7ec101437f882a 0x1f743a38775100e) (w 0x19d461f82b90fc6 0x80a1c2c1e3051e 0x16943a78b3706e2 0x13fc352851d1056))) (q (q (w 0xdfc23283850c82 0x198c34f80df0696 0xce21c2c1e30ab6 0x93413b8385036a) (w 0xb0c4b2830f051e 0x3644f98c2f0cc6 0x252c49c834b06f2 0x259c008895f065e)) (q (w 0x434040d985a6 0x197c45a424d93f2 0xc3e146894a85a7 0x223c4b382d310d9) (w 0xa344a5855b199e 0x25a2197c0d9049a 0x223c19cc86d0a76 0x194420a4379999e)))) (q (q (q (w 0x34144f88e5106f2 0x10042b7832f12be 0x9344b3828d1296 0xae43af424d81b2) (w 0x153c280828f1cb6 0x93612689388573 0x9342a380d90671 0x39ba197cccf111e)) (q (w 0x100468289f10ca2 0xde639082888673 0x221450b8e390649 0xde432884131966) (w 0x934200832f0672 0x582197cb750cf6 0xf4c0f280cf019a 0x1854297847301ea))) (q (q (w 0x12042ea86a51bf6 0x1df452886630dae 0x20043bf89b51472 0x3d633a834b0f06) (w 0x7461a281d11015 0x4320f2c063000d 0x1014086cbf10cfe 0x4321bcc011000e)) (q (w 0xbcc07a410d8022 0x25c0bd82d914da 0xde4086864f006e 0x1a7c0f186770a8e) (w 0xe2c130403784ee 0x2b7415a879118c2 0x19dc3af87651362 0xda04bc1e3051e))))) (q (q (q (q (w 0x202c19f8155068a 0x3340da84b31056 0x2a6c3e480cb019e 0x333c4a580970a0a) (w 0x24e44b28335111e 0x21b44b089150b06 0x257c0f1828f0cee 0xde33189670022)) (q (w 0x333c3eb851116f1 0x252c3b2805d056a 0x140415c8e5b1cbe 0x21b4331803712ba) (w 0x9340f1828f0cee 0x259c008895f01b2 0x1c8410a4037865e 0x84c4ae83d70572))) (q (q (w 0x444af8901114a 0x173c072405d8db2 0x9dc4a584e9111e 0x78c4b287f512ba) (w 0x3d6147801112be 0x3d4084c4010211 0x25943fa895d0f8e 0xdc52e86d900ba)) (q (w 0x444af828f03c6 0x21b4126832f12ce 0xe045f8403781b2 0x15bc45a405d8802) (w 0xce44b4865b1272 0x312a07acccf111e 0x33e44b280ed04ee 0x257c02e86510e42)))) (q (q (q (w 0x117c447817f01ea 0x1dac4368401199e 0x259c5ba89f312ce 0xde06c803713e6) (w 0x294441588af187d 0x1b5a02ec75f0ed2 0x30fc2ea864717b6 0x19dc4d88a51132a)) (q (w 0x333c18740f583c6 0x43601b82c3111e 0x27c44af855705a5 0x5562008e510ed6) (w 0x364436817f0a15 0xf5a109c2fb0cda 0x3b450b8cf916da 0x10040aa82bf0426))) (q (q (w 0x24e45308b591296 0x364436810d006e 0x3660788810806f 0x43663b8afd0196) (w 0x14e428181cd15cd 0x84e07082bc82ab 0x22dc44281210ae5 0x4867288401006e)) (q (w 0x5e2126c40112f9 0x2d32169c4371216 0x274442542918522 0x21b44c481990602) (w 0x2a02187c03712d6 0x204412c89690ca2 0x25ac32e86670cfa 0x27c4090432f806e))))))) (q (q (q (q (q (q (w 0x155c4af81550b22 0x24e45ba84010ade 0x25a42328aa68243 0x37c29889b5082a) (w 0xc1c33e886d1022 0x197c10689650242 0x100401b896b0cce 0x1942090c88f16ea)) (q (w 0xc3c0d8896919f2 0x100401b896b0cce 0x24e42b78b7508be 0x126455a895e841b) (w 0x18dc5418b7303c6 0x275c521867d0c76 0x8343be87811362 0x46c1a282bf0ade))) (q (q (w 0x223c090876b089a 0x25ac17e8667116e 0x83649c8b75006e 0x9d4030822912bd) (w 0x64c196884b156a 0x2db41a282bf02f6 0x22dc3b5844d0236 0x2dd4200803712d6)) (q (w 0x248a0c9c20d1272 0xce632f830f82f6 0xce408d80cb074d 0x19f440c87690673) (w 0x199c0c9865f051e 0x64e01b896b05fa 0xf5447a83770659 0x155c4b2895f02aa)))) (q (q (q (w 0x8340c9856f0ad2 0x64e5ba88b71272 0x275c6498bed05fd 0x25ac11f8212841b) (w 0x40c4478885006e 0x5544af423f96ea 0x8fc49c856f0aae 0x64e5ba8193110a)) (q (w 0x7dc070423f9416 0x6e459640e18236 0x7cc3c5844d0c8e 0x2f9a17fc2fd19c6) (w 0x113422f834108a6 0x3b42198cf9065e 0x1dd432e896105fe 0x2bf440887d31032))) (q (q (w 0xdc4b5895d0cce 0x46a17fc401003a 0xcbe17e8667061e 0xcbc0768ce3057d) (w 0x1dd432e8e5105fe 0x199c11f8afd1032 0xdc4b5819312ba 0xbf418740098012)) (q (w 0x2574333823f0cba 0xbfe01b896b0326 0x221417f876b0235 0xbfe33d81f70012) (w 0x20643b482fd0671 0x2574333823f15fa 0x221401b896b0326 0xbfc15f828f0012))))) (q (q (q (q (w 0x16c41c8850c8013 0x191c14a824f180e 0x26d40f982b30462 0x108c3c387750fa6) (w 0x35ac13188191022 0x197417e866715fa 0x275c00d41938d0a 0x20444078775136a)) (q (w 0x245ba401b9032 0x257c2ad82c28013 0x244b389390022 0x2d34198895c847f) (w 0xbf462d89f30b06 0x444af803712d6 0xdc43a38202849f 0xbf40f182ab01d2))) (q (q (w 0x93c4b280e984ee 0x444af89390557 0x25a411f803712d6 0x24530800912ce) (w 0xc3e0048a6085ff 0xcbe00489f312cd 0xb6c1188395026d 0x20ac41c88750efa)) (q (w 0x87c5478a711362 0x198c1478b4d0f82 0x4642f185d7065e 0x1a1418782fd03c6) (w 0x258448a823f05fe 0x259c008895f0cde 0x2601b896b0012 0x1af209bc2770f5d)))) (q (q (q (w 0x1004647423f947a 0x1004136801e85ff 0x134136430f8022 0x1f3444283e284db) (w 0x9b6004824d04da 0x33e471c432f83ee 0x221460980d5189e 0xcbc226824d0f9a)) (q (w 0x35672884010012 0x304c090832d0865 0xafc442840116da 0x394406a800900da) (w 0xe7a06ac26d12ce 0x9d44b482290a62 0x18c13c884b1ad6 0x257c027805b00ce))) (q (q (w 0x12640268401187a 0xbf4136896717d2 0x25ac06a800900a2 0xe5420f404d806e) (w 0x11243be82db0462 0x29c454789b11056 0x198c1478b4d043e 0x3a408c85e113e6)) (q (w 0x19c448a82fd03c6 0x156c01b896b0d0a 0x259c008895f1272 0x13e026894b16ea) (w 0xaaa028c24f12c9 0x13c4b489390ab6 0x2dd44b3801112be 0x13e026803712d6)))))) (q (q (q (q (q (w 0xdc4b5814500a1 0x6a44b3801112be 0x146027804d1296 0x1d1a06ac5650325) (w 0x80c2108425138a 0x3a60f1854f1816 0x24e43e6836501b5 0x9d4425806900c6)) (q (w 0x259c008895f01d2 0x1444b482fd01aa 0x258448a804f0a0e 0x2402d803712d6) (w 0x2982004c04d1296 0x26004804d16ea 0x13e17e82270c49 0x2b9463081d91ae1))) (q (q (w 0xa3c10f81570636 0x1dd43c3866b05f2 0x78c01840518ed2 0xeec11a40318aaa) (w 0x17c428c863080c7 0x15240f685ee81ab 0x122423c800e81d3 0x18413a8c448243)) (q (w 0x64e25d8b56828b 0xdac139825b0131 0xd4c412887f0faa 0x83c31740998976) (w 0x47a0ecc6030472 0x12f400680d10242 0x18bc192810681a3 0xec0ea41ed8c52)))) (q (q (q (w 0x16fc14186328077 0x22a4275420f89c6 0x174c0314227897a 0xc4429b8257068a) (w 0x102408580070b86 0x5ac0d284011152 0x1a641d989190b56 0x12f465c83c50d9e)) (q (w 0x204019820e8217 0x104c1d5876b0ca6 0x284471c8a650b7a 0x1fcc0cd83ed06ea) (w 0x27943ed84948067 0x34241514081834e 0x1f8c3ee8769103a 0x15dc46241a7837a))) (q (q (w 0x281c11d8254841f 0xf1411342298bd6 0x12f42008cb90daa 0x8e648d800e846b) (w 0x8ee23b84b709f1 0x18ba127c3e7001d 0x3a12ac3ed0b8a 0x2ca411082578fe6)) (q (w 0x86c261800e8443 0x22e0e4808a84b7 0x9b6033806d000d 0x193c6778c6d0861) (w 0x1fa2139c6d30daa 0x2fa0e2c1c50e7a 0x12c055807d0122 0xfbc1f480be8097))))) (q (q (q (q (w 0x21c007404b8096 0x9e62e0800e8123 0x16d2141c48b001d 0x7a41ce41c5838a) (w 0x2242155c34f01e6 0x342188c86f134a 0x55c1b740d18dba 0xfb400742438486)) (q (w 0x19341148309065f 0xd4437184bd1996 0x307c0838ab28613 0x17ac26286c713ee) (w 0xce637183510a92 0x10dc327834901e9 0xbec10f40f58866 0x171c4fe43418cda))) (q (q (w 0x5ec1798cde869f 0x3a1b2c2d91aca 0xde63278697123a 0x21c40f18c5101e9) (w 0xe1633682fb0362 0x6320e7c2e1039d 0x1f2202cc7b300b2 0x524048418d851e)) (q (w 0x24625e86e31556 0x3a0a4c47b0505 0x17ac3718351041e 0x32e467a829c841f) (w 0x22d443b42838802 0x2db214ec65f112e 0xbcc1fa40b5816a 0x10cc14182e181da)))) (q (q (q (w 0x1a4420080b50752 0x9cc1708432816b 0x1ac02242738802 0x11f4007404580ca) (w 0x2294390814700cb 0x9f613e889a80d7 0x1b5c141c683027d 0x3b420083f505e6)) (q (w 0xb8665c83c51232 0xb8413ecccf04f9 0xf141b0891901da 0x8cc04042e19972) (w 0x196c1ad84071ae6 0x9cc05a86f48103 0x19f440c87750ed2 0x1374220893d0cd2))) (q (q (w 0x2d632f8cb10cf6 0x2064408877505c1 0xd74658865f0cfa 0x19b4200843119ea) (w 0x2d615f80b5006e 0x9a468281251965 0x9ce05a82338802 0x9a408681551275)) (q (w 0x11044a189470cda 0x13605a8273009a 0x134564815504d1 0xbac14e404d816a) (w 0xf441fb86150502 0xb4133811109ea 0x76c36b85d50a6a 0x20041fa82bb05e6))))))))) (q (q (q (q (q (q (q (q (w 0x19f440c88170eea 0x11dc20d80350cda 0x38c4c38379017e 0x27b4134826d06ea) (w 0x22a432f8ccf0812 0x2d4200891d1972 0x9ce026891901da 0x640aa8241017d)) (q (w 0x22a448e82731592 0x2d4200841d009a 0x20a2026c2bf001a 0x10cc4458b7901da) (w 0x333c33684010882 0x22d443d40b5806e 0xafa05fc65f1136 0x26d40e24241816a))) (q (q (w 0x138c2e185d2838b 0x1a6408380d500c6 0x17c40d2816b0d9e 0x1ac2008227046a) (w 0x1b8c1108cb91232 0x15241844063801a 0x90403180d5801a 0x3b43d7404d809a)) (q (w 0x2de41ac8433127a 0x100466782330be6 0x34035894304ee 0x18e0268441128e) (w 0x19f413780d31031 0x7410988231276 0x61407680ff000e 0x222c2198cf505f6)))) (q (q (q (w 0x196c2008ccf149e 0x1104026866d127e 0x7601b8063016a 0xfd417983b904f9) (w 0x1dd400e891901da 0x18e32f8cab1032 0xaf412c82fb1121 0x333c204800701c6)) (q (w 0x7420088a9009a 0x20643ba83f50cda 0x3b4031866d0cfa 0x1342b7801d1232) (w 0x20444940638cbe 0x84c1c28bc50622 0x1ae46678409000e 0x14dc19b840b0692))) (q (q (w 0x2db4007891d075a 0x20643ba878708ee 0x2f044078a510fa6 0x13433e8811136a) (w 0x3ac20a84650cb6 0x100400e8cb91152 0x231c168866d001a 0x100465c88a901d6)) (q (w 0x13400e856f00c6 0xd044454063801a 0x208c33e8819199e 0x102400380e3057a) (w 0x18c33684011152 0x1ae026801d08a2 0x102c20688d50709 0x2064407877500d6))))) (q (q (q (q (w 0xaf44a388230cfa 0x222c00383a501c6 0x13742288ccf0812 0x19b420088a9009a) (w 0x76006801d00c6 0xda026c0e3000d 0x18e00e84bd0882 0x1ae200876b16d9)) (q (w 0x251a040c0df16d9 0x32c17740b58be6 0x100432f800f16da 0x30a400e84cd098e) (w 0x34e031801d0d72 0x30a40c0808110d1 0x3c03184010d72 0x34c00e84cd098e))) (q (q (w 0x1334263800f00d6 0x7425e8037003a 0x51c452873e803b 0x199412e4063801a) (w 0x2e8c19f808192ea 0x35c0038cf501a7 0x2cc44c84010312 0x32cc20a84130196)) (q (w 0x21e4031899f0802 0x1964166829e81d7 0x27c41d08c4707f6 0x33e4003885f1c72) (w 0x1a4414980d7142e 0x100420984151966 0x3ac26e899f020f 0x172417e83c0828f)))) (q (q (q (w 0x260406984370692 0x62406b800713e2 0x2cc44c8bc90802 0x32cc20a84130196) (w 0x21e40758997028e 0xcf44a240d38802 0x35c4f88006828f 0x10540a3816b8802)) (q (w 0x34c07589971966 0x34e2f984650802 0x277c04e84c704f1 0x12b2075c00d0e42) (w 0x1b641d480fb0b9a 0x444ef809d13de 0x97204ec0eb001a 0x34a07dc5c90272))) (q (q (w 0x26e44db40d38586 0xa3c17782fb0cee 0x6064c081398cc6 0x8ce20082ad10f1) (w 0x34c4ce847108ca 0x8d629c851c81a7 0x217a069c2c301a5 0x2492120c59106ee)) (q (w 0x21c212cc1bd19e2 0x37c437426f81be 0x9e648083a884e7 0x216a13ec4cf13fd) (w 0xb1c059827d01be 0x964139833f04f2 0x28ac19b80cb04de 0x340088075194e)))))) (q (q (q (q (q (w 0x4e60c2813884e7 0x119423882730465 0x17642dc423381a6 0x20044c8861709e2) (w 0xb643bf87831472 0x156c0c4827707c2 0xa760f18a8684e7 0x265c0318253133d)) (q (w 0x25140c4892b04e6 0x17cc43c833704b2 0x11bc2348981133a 0x21e420980cb02d6) (w 0x10042f984151966 0x8cc4ce80d308ca 0x2cc13e8892853f 0x27437c898512da))) (q (q (w 0xcdc13785f30312 0x4403a8ca71456 0x2b14137c00d04ee 0x8cc4c180d308ca) (w 0xab614f801112fe 0x1abc41886830395 0x160c6eb8c5f1c32 0x32cc34084990196)) (q (w 0x100403a8ca71456 0x4407589850dca 0x11944c182ad001a 0xa7c008823301a6) (w 0x2894139894681d7 0x21ec23784690312 0x72e694892f1332 0x62451282731291)))) (q (q (q (w 0x24cc4cd846f08d2 0x9f44b9427390fa 0xc40598259112e 0x9cc03a8ca7066e) (w 0x72c0068465013a 0x8cc0698c271a52 0x146a0e5c0eb053e 0x31fc3268d150076)) (q (w 0xa3c0f18a3a8077 0x316c2c1886f12f2 0x143404273813a 0x1d4653858304fa) (w 0x16006827312ee 0x28ac19b80cb0725 0x14280854f194e 0x8cc06984651a52))) (q (q (w 0x160e580eb053e 0x1b942c185bb0075 0x34e073895e8077 0x39e4b5890112b9) (w 0x25e2075c14b065d 0x1cc09a41cb84b2 0xc5425e84f30a32 0x384c10640738dc2)) (q (w 0xb209ac2fd1362 0x171c007420d839a 0x9ce354831c8467 0x9f61f483ef001d) (w 0xa7e33b81e30669 0x952039c01100e5 0x1a54115860304fe 0xdb418b84a703b2))))) (q (q (q (q (w 0x10b400785c107da 0x295c373809d0022 0x1b14075409d801a 0x1b8425e807309e6) (w 0x3ae018887680e7 0x295c6538e390685 0x27412ac6e71512 0xbf40b185e8813b)) (q (w 0x13cc27e849902f6 0x1bac0a5800f07da 0x9644b94163885a 0x12d419b80cb1c72) (w 0x1d46538a2b0976 0x198c0b18031001a 0x12d471c896c84b3 0x1d465381670976))) (q (q (w 0x198c0b1825912fe 0x24008809d14ba 0x38e40e5409d801a 0x12ec25a83370196) (w 0x261403a8ca71456 0x240398011013a 0x9ca039c2c3001a 0x34a403940758602)) (q (w 0x882039c00508ca 0x231c2e586e9029e 0x12c03c8006813b 0x12e022819d131e) (w 0x12c056807d001d 0x116022819d1b2a 0x60a025c9d716c9 0x1ba42fc84f707da)))) (q (q (q (w 0x5d40c9800e80f3 0x7b203ec6e9010e 0xc5c0b586950c06 0x1ba44638d410066) (w 0x1e427684b50976 0x3403e81830b82 0x1f40c1836d094e 0x38e404040338d72)) (q (w 0x5fc25a84bb0f7e 0x215203cc4bf1132 0x346c0bd82670146 0x1df43fd831d0636) (w 0xbf409a890b0bae 0x27c421b8981028e 0x35044a2810517d2 0x1e44cb840113da))) (q (q (w 0x1e643c8033170e 0x1cc4b38d2908ca 0xedc0b04081800a 0x275c0b287450d82) (w 0x33c0a0877d0e62 0xc042f48d19019a 0x126425f889902fe 0x198c4c5800512ce)) (q (w 0x21e4040899d08e6 0x2152043c0731a52 0x5ec0c384f507e6 0x262c2328087093e) (w 0x2044ce800512ce 0x21e0398d2910f2 0x12fc051c3dd1131 0x5ec24f40ad9316))))))) (q (q (q (q (q (q (w 0x21c37680ad09ee 0x119435c8081133a 0x259c69488791316 0xe02040c00500e6) (w 0x6941f6800f06a2 0x34440408787b2 0x25d42af8516815b 0x15e40bf82fb063a)) (q (w 0x2514149889901c6 0x2b44ce8919199e 0x2044cf8087132e 0x1cc4b38d2910f2) (w 0x292002c465000a 0x1a02009c90b0026 0x12ec1bd40738a96 0xa4c67c4081896a))) (q (q (w 0x124423f800e815b 0x1c8460780628283 0x51e3318c1480c7 0x15ca0a7c00d0455) (w 0x3414c4161801a 0x596006872882c7 0x47a0c9c00d0619 0x3424d411f801a)) (q (w 0x6960068228833b 0xce20e5c00d0611 0x20403e400d801a 0x49416a407d890a) (w 0x7b62008cf911ea 0x5aa114c165000d 0x494115cb8b1966 0x40c2008cf911ea)))) (q (q (q (w 0xe040d5829284b3 0x286a0d5c40105fe 0x6ac0aa829302d6 0x38c15e416b8802) (w 0x4d43be85c881c7 0x1d4a09ac33d1302 0x41c44c81250ea2 0x19dc1478401199e)) (q (w 0x25144c08135133e 0xf7a0d5c99712ce 0x5c07780cf0d12 0x1d4c17788a303d2) (w 0x198c0c482fb02e2 0x226200bc677051e 0x22f400b827f999e 0x624495898b000a))) (q (q (w 0x198c19e898110f2 0x4d44cf81ab133a 0x259c4cb894510f2 0x40c0f68258826b) (w 0x2cc24f8899133a 0x4920d5c1891316 0x41e20081071a0a 0x157c3bf80cb01e1)) (q (w 0x5ac4d282ef12ea 0x26744f888990cc6 0x267c0838401199e 0x251443c81890356) (w 0x41e09a8967132e 0x9a40718ac312e9 0x1e143e584e50932 0x4d408382770646))))) (q (q (q (q (w 0x265c002894507c2 0x41e4b388790312 0x1dec4ce848500f1 0x226209ac107132e) (w 0x246466780ed0ea6 0x260433b828f02d7 0x21e40838135133e 0x5fc0a341359302)) (q (w 0x32244f68899133a 0x51e002840113e2 0x25d40bf82fb0a85 0x5ac0aa88990c7a) (w 0x9a44ce8663199e 0x51c4cf84bd01a2 0x41c09a828f132e 0x2e92068c1f710f2))) (q (q (w 0x4d620081078206 0x1904148836309c9 0x128c2ad81e30e2a 0xc2c5a687730f96) (w 0x1004607822a828f 0x904071822882d7 0x34520d5c40113e2 0xa8c24c81b50266)) (q (w 0x1dfc51c818901f6 0x33c12f41338b92 0x4ca114c28f019a 0x8a470d897509c6) (w 0x7a40f389b11472 0x1724543877d0efe 0x18c4cf80b305fa 0x344495898b083a)))) (q (q (q (w 0x21e40c48677051e 0x1a2466a83de8267 0x3bc0f3877f019e 0x269417788a301e6) (w 0x226417d875302e2 0x198c24f899f199e 0xa3c495898b000a 0x267a079c1890cee)) (q (w 0x26740318133053a 0x62414780d101e6 0x1e44cf40f390f2 0x1e60688091090a) (w 0x1dd43b482290a09 0x29c40bf882b03d2 0xa3c17e849f154e 0x89a099c6630cee))) (q (q (w 0x4cc4cf86e30216 0x10742008079133a 0x21e4495898b000a 0x2604079896701a2) (w 0x2afc47a816a81e7 0x22640ed81030356 0xa3c4cf80b3150e 0x62407980d100c6)) (q (w 0x2262085c87912ce 0xa3c66784010b02 0x267424f899f0cc6 0x21e44b381891316) (w 0x3442a4810b8216 0x269444c413381e6 0x1dfc2e4899f199e 0x15dc4ba8e5b1472)))))) (q (q (q (q (q (w 0x259c43c80d10216 0x2672085c13301e6 0x100403c8c890146 0x3544cf88791316) (w 0x1e6068810b01e6 0x372404cc5ed0131 0x1ba4048899f0066 0xce079810b01a2)) (q (w 0x1e406886050071 0xcc4ce80f30a4a 0x9d466489748067 0x21542a3857700c2) (w 0xcc4cf868f0396 0x2514085807901e6 0x6044ce403381a2 0x614019813b0be6))) (q (q (w 0x81a03ccccf1132 0x2cc44c818f0206 0x267c01980df0802 0x29b203cc96700f2) (w 0x28e33b81e305f6 0x1e6019849700f1 0x40c2308cf90605 0xbb44cf40d18802)) (q (w 0x1d8467c885e81ab 0x25d415b81ff01da 0x128c41c84190eea 0x100433989b30616) (w 0x3444ce889901aa 0xa3c2f980df0802 0x259c03c8033000a 0x33e45e340d1932e)))) (q (q (q (w 0xcc47a840108c2 0x34140ae40d58206 0x6ac059899f01e7 0x35444c80df0802) (w 0x1e4019896701a2 0x1e424b803280f3 0x2a9c4f58d648067 0x1b6408440798602)) (q (w 0x3561d686fc81a3 0x12ec0408483001d 0x261403c88928103 0x22f400b40798cc6) (w 0x224433181850272 0x5e05e897712de 0x142a084c2c30065 0x21c409281890ea2))) (q (q (w 0x1004008853104de 0x1a1409f877e8217 0xbf408589831aca 0x100400889850ce6) (w 0x32c02e85048217 0x2f645b686630267 0x7b467c80150692 0x7c4bc8b151392)) (q (w 0x22743fa81030c5a 0x42c01881ad03c6 0x10040088ac5051e 0x257c018896a803f) (w 0x95200fc011003e 0x57c145410b890a 0x43a09cc36b164e 0x10040858c8900f2))))) (q (q (q (q (w 0x20ac55340798022 0x57e17e8673043e 0x1004644829f1139 0x65409c416b8062) (w 0x4240b580788273 0x42400f80050066 0x324200fc0050066 0x2a0c4d8877d0b92)) (q (w 0xa3c30081e31332 0x266c4b2801112fe 0x57e331815e80f3 0x424002810b021e) (w 0x7c03c80331336 0xcca00fc1090066 0x441c086d901a2 0x2db41a4813280f3))) (q (q (w 0x349c08283a9162a 0x198c20080e3000e 0x2db413c8d2681a3 0xbbc07180cb000e) (w 0x198c0b3818512da 0x444af89831126 0x223a085cccf0802 0x34400b4133853e)) (q (w 0x333c0d6889b02ce 0x1e4667810b0266 0x29c0088ac505ae 0x1e60c280a2802f) (w 0x25fc03c8ccf112d 0x29c00b801112ca 0x4240198005003e 0x24f40188948802f)))) (q (q (q (w 0xd9200fc9430022 0x275407a864f0efa 0x6b44458c290206 0x250c008893d158a) (w 0xa7c44540a38d72 0x28c49c86e10272 0x24f44a1801f0702 0xcc0088109002e)) (q (w 0x128c0c280c2802f 0x78c3fa8978803f 0x942051c28f0062 0x229400740a78d12) (w 0x33e45c540c38e42 0x129c05281d881a3 0x45420986b70746 0x1b9419585c108ba))) (q (q (w 0x2965b680df0022 0x268443d818901f5 0x25242ad805c81eb 0x198c2138505130a) (w 0x32c06f80a501ea 0xd24485801516da 0xbfc1878cf90932 0x4420089c9162a)) (q (w 0x5631681030586 0x1761488641151d 0x10cc21a84990692 0x260a07ac1e3051e) (w 0x2cc44940398072 0x2c0a084c35904a6 0x21f433b81e31cbe 0x4244c2889d12f2)))))))) (q (q (q (q (q (w 0x442988c5b0b06 0x6140a341098802 0xe4300889b128e 0x261403c889c8217) (w 0x181400881090216 0x4e200ac0150586 0x42631680110dd6 0x242c052842714b9)) (q (w 0xc3c67c8499065a 0x10044e48b1505fe 0xb0c4b581030022 0x342052c0150212) (w 0x1bac1108111022a 0x346200814b11a6 0x2574071888501e9 0x2d343b68a391cb6))) (q (q (w 0x257c447855b0602 0x1004068896b1272 0x5405282c30022 0xbec0c28528802b) (w 0x260c449896d051e 0x25dc1988b02814b 0x38e33b81e31136 0x69c34d85b3014d)) (q (w 0x1e444881bd0042 0x29414780e30cc6 0x30bc061854709aa 0xe044808401199e) (w 0x2e5a03cc011002a 0x223c4af80e705f6 0x4435c8ccf01a2 0x5c00a80790586)))) (q (q (q (w 0x8d2002c0050066 0x11442a40158a06 0x5e4cb826704f6 0x1a8a019c7110645) (w 0x1163428aa70366 0x1403cc2af12ad 0x156c0f1805c814b 0x1b0202ec28f0696)) (q (w 0x1a344eb870300fe 0x70c0e080cd008e 0x377c28582730efa 0x6242e482dd01f6) (w 0x1fe33282fd051e 0x23c026c0d70099 0x1a60348df8814f 0xaa061c4e30419))) (q (q (w 0x27ac1c1402b87d6 0x36541fb40d78646 0x121427e8b9d08ba 0x109c13e8a1c81c7) (w 0x4f40c3814310aa 0x86c071899d093e 0x22640ca89971316 0x144ab88790252)) (q (w 0x39e052896705fa 0x251407380250dd9 0x39e4cf800512ae 0x2ac445e80cf01ad) (w 0x198c0c3827b05e6 0x267442a83ad19ae 0x38c6ca885f08ca 0x86c1cd84f714be))))) (q (q (q (q (w 0x265c147898b1256 0x4a444c84c5032a 0x2944b3800512ae 0x76c289802c81c7) (w 0x2a7c32c82810392 0x104c06282f30326 0x1a5c201846302f2 0x1fe442a827d011e)) (q (w 0x1d7c51c89b10efe 0x46c065804d0a0a 0x1b744ce80051596 0x36440ca84c509ea) (w 0xb605289670af2 0xb4136811719a5 0x68c3298904805b 0xd140e6803d082e))) (q (q (w 0xf608d8d9102aa 0x1dfc06b80cf07e1 0x61c13d87f9117a 0x13401e806f10aa) (w 0x119436d83ad0c3a 0x265c4c5892b005a 0x255c0948899032a 0x38c36e899d0cc6)) (q (w 0x39c0028acb10f2 0x168a016c0a512ce 0x20ac30b87031ace 0x1d9c3b487fd0172) (w 0x134282857d007e 0x47420a86630196 0x9f434b840308c6 0x13140ca84f507a2)))) (q (q (w 0x169c0ac81c30382 0xd3421c403f851e 0xc6c30880cd05ea 0x1da440082670a0a) (w 0x209c05587870eea 0x37f41d680951056 0xfc23286db09de 0x21540e081c300de)) (q (w 0x157c2d38a5502b2 0xa3c4c5892b12ea 0x4a444c8195132e 0x1b744ce8957128a) (w 0x14565887901c6 0xb4052896701ce 0x5b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1157563659410702432),(2,14429388853),(3,9798992004),(4,1835104),(5,1139536065151549513),(6,9408924972110761418792),(7,14631420108),(8,2040039),(9,69520577152638178315796614),(10,1062976521021718568),(11,5030631860934592088555312239747112),(12,1031448023484145750),(13,933445177628166996513151295510),(14,17114521721),(15,38387564205355027749216287),(16,486445391383273513),(18,139104864624713),(20,886472673890805450350734516265),(21,4888573283318027548572236979077265),(22,9150666010240466985000),(23,572017632795746342),(24,572019281995669545),(25,4169450606598088425504),(27,17114595424),(28,76170812710014276572979241),(29,626472924403035518565576253481),(30,41875712499086991374564788089778012200),(32,14362280022),(33,14362091606),(34,63140905975323240306330708308988018716),(36,34438048591644783738028951815928687817937840840734),(37,15237582630764162170942),(38,1220742),(39,63478344906699133715565039759007727682),(40,130870684607814835833839663),(41,8744788131264694026292),(42,963836848294928470),(43,1387172460461695021),(44,9408924972111030116393),(46,314467903286721405686938771497),(47,15101100189),(49,9408979024653212901496),(50,139103053660364),(51,9195020328),(52,1116972981668618360),(53,14430085172),(54,9195003944),(55,9731907624),(56,648593671881523241),(57,9445854494003337920553),(58,4686022498754259845151),(59,13577366650333441073193),(60,136353804124257),(61,4686022491058282995759),(62,1139543212245655767),(63,2576158205553294392577584896843805),(64,1031448024693031127),(65,5111711973283449530799767854121013),(66,125359560491140),(67,1148550411231920343),(68,522465389087809556),(69,1085494519158644776),(72,1148557009375469783),(75,93393689006828953293725737),(76,9445818460258180980943),(77,9408924972111030304974),(78,1139543211977138333),(81,9371972872288812310569),(82,136347495702581),(83,87421174816911),(84,628949710179360364168284536918),(86,9150553449942435790968),(88,6287846590661822487743855555944467),(89,69825498357791),(90,118208037093448),(91,1387226342974210101),(93,8080394567646874599564),(94,67),(95,76168156509478649936543797),(96,1711437685778751596),(97,72846230033291969760895016),(99,116010960257179),(100,572025879535198230),(104,136905372737751),(105,1139537160098857056),(106,62566523405080371067895854),(107,11419297439439636340637082663013371938248388247556),(108,13909511633048913641573),(109,15302025268),(110,1022574139672391729622659809284),(112,9150305718972816859177),(114,631425893781194104018612510773),(116,1085494518957334568),(117,72541305133042528944463900),(120,15385251158945677770853),(121,77077544423133590334972052),(124,8782535928677774487155115175559208),(126,10671546500),(131,9150553449942234685560),(134,37783396506509884837896245),(135,138555177050236),(140,4686022494356885004329),(143,1153061709319749852),(144,139103322218702),(145,125908846616709),(146,139104328851662),(147,999920074226901139),(148,47832312832029),(149,1013431975908974737),(150,77078319244940828349309135),(151,68010157747890537482051728),(152,14429184023),(154,1117010918779379832),(155,4169428065507590012950),(156,9445768917363275260063),(159,1878116501724020789),(160,14832746653),(162,10921017483820714500113),(164,123709890871453),(166,1153045206041075745),(167,12483674284),(168,4686022496006152445993),(169,1017926779175133331),(170,127008962027560),(171,1396182409099517959),(174,1026936177587101844),(175,572025878327238697),(176,8191322755906690662532),(177,9408623198495705374772),(178,1040457422702567571),(179,563012082606710825),(180,531472588342558751),(182,114859316620756203868667949),(184,531453895638245405),(186,1153060607929049303),(187,4503234731298638601069813579309198),(190,51509735027119074365772026651791638532),(193,9150598493086072537208),(198,1387177408263987241),(200,10537312308),(203,8301967182756440096913),(206,120955272724532),(208,11806929634748820799536),(209,138554573168781),(210,633902378396466153429483135184),(212,16979533911),(213,9150670555079096590456),(215,402911936814886646432656379286385699471364),(216,37783396506504934216425501),(219,113945944534690002662604853),(226,69288544883580419532083462829903224836),(227,15237582624166085640233),(231,8449410521610939695156),(232,114856402251379638893781108),(233,125905155432500),(234,774709854475821097),(235,139104395993247),(239,108203214796074095909134377),(242,80274080735364),(245,31434764813860839572635665),(247,127004801294376),(248,1040455772629491847),(249,170432825540630),(250,126455515504774),(251,16643432489),(252,4612172457767900258321),(253,767571186850488053669044723721),(254,572025877991522335),(255,125907839983764),(256,125354258882692),(258,31434764813860839438417937),(260,11208302632),(261,77077581330138584218648710),(263,9408924972111030395086),(264,114859316629765055947644957),(265,125908510875700),(266,16711860310),(267,93394205601241306692567093),(268,13577312604388730675217),(269,1153045214363123871),(270,15100780691),(273,1139543211977130070),(274,9335137992516649820246),(276,51509978373944357292876570440402903046),(280,114859759342613977125863469),(281,1139541013222342862),(283,139654150996065),(284,77380661380305078938337440),(285,9445881507354026573984),(286,623994324093756107127457480757),(287,38387896309803694757904416),(289,231997675133032524202117641626321971311508345852149764),(290,208915598762037),(291,1139536065151549526),(292,252559717098202302111119622148),(293,933445177628180501812059029557),(294,14429528197),(295,1085491219885859020),(299,9445818456959176261792),(301,9445746398264686805151),(302,572020927907495956),(304,1333127619021185060),(305,4686036011203483729982),(306,3800484190580187242537),(308,1080990919061856388),(309,13577312601638340780073),(310,9799016488),(312,9335137995816192131278),(313,4686022498754260090912),(318,123709689569425),(319,1148554258850709534),(321,1878139047416668213),(322,1026906485068472348),(323,132503030603816),(324,1117024664621465641),(325,1035947775090065607),(326,16644833367),(328,31435871780650793260458025),(329,1117010915222388856),(333,12013690932),(335,508963386298802207),(336,9150305718973622263861),(340,1139532216121892960),(341,13909313462567996481543),(343,16643792983),(344,139104864895063),(345,170428463366166),(348,463926292795269161),(351,426024),(352,16710942792),(353,2039848),(354,34438048591644783738028951815928656292740449247262),(356,9445746393866841620625),(357,76774980697122785281097870),(359,208915598770268),(360,16912449588),(361,69521425950588288814538902),(364,175929444081696),(365,1711436586065690677),(367,126450683093079),(369,117655798030409),(370,139100905775156),(372,564547809821456456335243943964),(376,1153060608666992797),(379,1657456611449176161),(386,140202430685341),(387,4686017987455299608605),(393,76774980683611986398986382),(394,1148554810285105371),(399,126451958202465),(402,1117020816129425449),(403,86869539561502),(404,4686036011203886415976),(407,1085491219885859022),(409,140754200428772),(413,166648580919173126),(419,125358017388676),(422,51509735027125421816706388805197905924),(423,9408979014206778736845),(424,1148550411634614491),(426,4686036008453496111135),(427,8781690634858375987335),(428,86871888371745),(431,126458200121478),(435,13909417045911195541545),(436,1153061707843297487),(439,51177630844841241789245522049671249926),(441,572025878327066646),(442,15101173893),(446,20771337609745775615891122542405337132),(447,41875550220003123746267125555144065077),(449,34712057843815907153570502702141484091332578607108),(451,572025880273813596),(452,4686036011203685048382),(454,123155906691105),(459,8214655695967844510660144619077663),(461,1153045214564819104),(467,1387175209240772628),(471,77076658808251026444042385),(472,13577312604388730724400),(481,1711436586065633325),(484,1148541615004549206),(493,123705595445384),(506,1396182409099517974),(511,86321730297989),(515,544994935452770372),(517,123709487816756),(518,14765670452),(519,38085258954455229361668140),(520,1013430872370716805),(533,936835043887792261),(540,4095636594410694066220),(546,139653412757623),(549,170430141186079),(550,14430011444),(555,716154814057291909),(556,299617157098853710878579433489),(558,140754468610253),(559,14765711412),(563,6287809450646701754056857662750741),(570,262472305979671133941301526556),(587,15101255837),(590,139103322169396),(591,4686036002953320726557),(601,8782570592510031693764407253417988),(604,1153061706366836799),(612,572023680512352297),(613,1062975421308510260),(616,47832312840223),(619,176480139796511),(621,15101288500),(627,5940396592168358969392),(628,391842307860848669),(632,13577312605488242360361),(642,169333179719700),(645,531458844447211542),(647,1085494519158644788),(648,107598678045244540498288645),(657,14430027923),(662,138546787590231),(665,37783101241478125596180500),(667,14430011540),(668,128108608659496),(669,563016480854368285),(676,132506789404712),(687,9150666049822886010953),(693,13872514559911377379369),(696,4464634540571842830353),(698,4686036001306670604320),(700,15369732229),(702,1878069771338424340),(710,4686036002406786310176),(712,1085494519158989007),(713,1553778156534546436),(716,569488085552399661013181997104),(718,206716307046501),(720,1153054010858676319),(740,175930384064541),(744,1135039063399170220),(754,175924612145169),(761,16980304029),(762,572025879736918064),(766,1148555357825917087),(768,4686036001307006246953),(777,5387052824449145184297),(782,1013423726283423879),(783,108210298305266003730644999),(786,2576175541247722080363811120365630),(805,126451958202455),(851,1445722007819239446),(853,572025878662783014),(867,1148548761762881695),(877,1117016417478754424),(891,118211393142943),(894,37783470270965980770877486),(902,572025879938170928),(907,3318031),(908,3481873),(911,139102583201864),(915,139647976980532),(919,140204712927451),(922,1139547610292166804),(925,139654151798910),(927,9408956492909435781240),(935,3547433),(937,531452245901025302),(939,1819512527466643500),(940,8117346605888185802900),(941,1139547611030364308),(944,14698127508),(945,9371954918371362455710),(948,3547445),(949,1220660),(954,3547447),(957,572025879736934453),(963,3547457),(965,767558491579603392993440219140),(969,122060489285782),(971,1148550411231420573),(972,3318105),(980,3383639),(982,12654934865555545899046),(988,1071984270166999175),(989,1396163716596441095),(996,11363757328498919055401),(999,8560329705974398599375),(1001,3416421),(1008,3481959),(1011,4612194984565083021344),(1017,1153054010859167904),(1020,175929443983377),(1024,3481969),(1034,139103322128532),(1041,125352446599209),(1042,72846562295392469364818062),(1046,3137845),(1050,1035913684323213340),(1051,8781695141208057888974),(1054,88512699531280),(1055,9335137996365679403184),(1058,227057674674207),(1071,1117012568181407864),(1073,1148550411231821983),(1087,1153054010859307153),(1098,1013429776952729672),(1105,4612235521360111583261),(1109,4686036011201939808287),(1110,123709890871368),(1114,544999333565816861),(1117,9445872513350320750740),(1118,4612208498112744235040),(1119,139646433435745),(1121,572025879736524820),(1123,139103322169492),(1124,69823878811472223750733972),(1127,125352446558295),(1129,136905372770529),(1131,138546787393623),(1133,1148541615004549255),(1151,38387859353261304801902633),(1152,140204444623077),(1156,113949449821391273751011369),(1157,15436669071),(1159,136353803935830),(1161,680108419080142880),(1163,9445872508401713160340),(1165,9445881516150522241184),(1166,1040455223410835663),(1169,4464643554372395450400),(1184,1819512526996881452),(1193,123705862897680),(1214,14093983877),(1226,13208364209916567142441),(1235,14093884498194169839678),(1236,554007629513621526),(1237,170430141210655),(1238,1148536116574019782),(1240,3383607),(1242,3416445),(1247,1153061708313116883),(1251,1116968033195065393),(1252,14899929238),(1253,16846127252),(1254,1153060608667254932),(1256,1441185968370737169),(1259,3383679),(1262,3121521),(1265,4686036011203080994847),(1270,1139542662221324422),(1272,127008023134343),(1273,2039860),(1274,1013397337400311944),(1277,38388006990271438637482046),(1280,2548021),(1285,1026943868463816800),(1288,1153054010859290769),(1289,85769960357916),(1290,421970241705590395131748121241119851954180),(1295,126458199482487),(1296,136349442048052),(1297,1139537163924217958),(1300,1144039658134380649),(1302,125358352932996),(1305,1139536064412590180),(1308,3416373),(1311,9445881510652964102334),(1313,3449209),(1315,1026907584580100126),(1316,125352446664809),(1319,945824647734861876),(1320,3383655),(1325,140204713017569),(1326,138555176222816),(1327,1153061707440586911),(1329,21475876912),(1330,125909182554260),(1332,68914527665196939723743260),(1333,118207634505758),(1334,531458844447260704),(1336,4686036008453496258598),(1343,138553766912117),(1345,170432825540646),(1346,136905372795105),(1347,69822344118304),(1354,131948912320599),(1355,131956428636247),(1357,169332575739940),(1359,1396180759832076326),(1363,1711437685778710620),(1366,13503584176538181550119),(1367,4279923877417926819872),(1374,14020088513050675388461),(1378,131956831232041),(1381,16644751479),(1390,3481897),(1391,170430141087775),(1402,7674566190327676371077),(1409,1396180759227973663),(1415,44734867520723646128136209),(1424,1720444885033213983),(1426,9445818456959444705440),(1431,126451958226985),(1446,1396172513494868009),(1450,131951059410985),(1453,13208332683068834390057),(1455,1153045214429700129),(1458,14093884498194169970750),(1460,131949516365865),(1463,1116979577060253719),(1467,14362288225),(1468,10603790399),(1471,1135032458745421929),(1472,596749970605233053198351302801),(1478,1117018059497611305),(1486,1153045214430617760),(1489,9150589481488032718968),(1506,1711436585662906427),(1509,309519165997544756919495245870),(1514,69822545526806),(1525,1040455223410417811),(1528,9298167939327006572692),(1533,981902380337037398),(1534,11843278096073809510408),(1537,76775054655263353682968724),(1545,125358419640452),(1546,572025879938170912),(1548,13577312604388730732585),(1560,170432154550294),(1563,111225787599528250737033264),(1567,13208337187768711561257),(1570,10921017483819036778504),(1574,25703202864),(1586,7674638256168252850309),(1587,9150566960191495512184),(1595,66527433236500),(1596,169332911284244),(1598,139103322013844),(1604,123709488251039),(1608,1139542661549391900),(1610,1139537163991171100),(1613,9445872500154771439775),(1614,1085497268072390820),(1623,1126026915805282482),(1624,131956831363177),(1628,14899929286),(1632,123709152272532),(1637,9445881521099398504670),(1639,17114521759),(1642,15385147558008279416877),(1649,170432825565206),(1651,1139548160517439645),(1660,118211594543254),(1666,1148544913002610895),(1672,210015244755038),(1676,175926021447709),(1678,8892344050210917433480),(1679,81921737293877),(1680,9445881507354093281437),(1682,175928370397215),(1695,38387859407305048609513501),(1698,10920940921525658525704),(1704,38387859416312250951516198),(1706,29059178544),(1714,175929444253737),(1717,4686036011203080994878),(1720,435612607289646074475240797942137170837510),(1724,1387164214124494893),(1725,123705862881296),(1733,5111761501465224958596606862622853),(1736,1116980128896811128),(1738,9150598490336890331256),(1740,9150598493085333971064),(1752,1148557008704381135),(1753,9408956494009484279928),(1757,71946818278980552635422414790740557830),(1759,74962293160180313788874872),(1769,117661570228367),(1772,126459139006569),(1774,119860593524808),(1782,1153045214430625949),(1809,16979828883),(1812,1157564208629399648),(1815,13577312602188096577573),(1820,125908712800453),(1823,125908243038405),(1831,122406174444905658178387972),(1835,139104395993248),(1837,169331569106985),(1849,139646433435735),(1854,1139547611097506017),(1860,4464580491329805754397),(1861,166648580784930822),(1867,1144040757646008425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c27e8b9d18cd 0x9b46c883da807f 0x1bb40058e230246 0x121c0cd8005007e) (w 0x2944b3802d00be 0x20e4688899c807f 0x26ac2578775004a 0x255c4cf803f1132)) (q (w 0x157c5874025800a 0x365401e885512ea 0x49c27a899d04da 0xc1469084c50dba) (w 0x121c4a2819b132e 0xf606f80a512ce 0x13dc27e83991b65 0x8743b08016807f))) (q (q (w 0xbec4d8877d0636 0x9401e88991356 0xb4002895701be 0x5e4a280a512ce) (w 0xa82012c0d50d49 0xa1c0378d1d014e 0x86c6df402d832a 0x65437188630fe6)) (q (w 0x25436d84f4807b 0x1bc68e802d02de 0x61c42a83f3050e 0x267401e899f093e) (w 0x5c4c5819503ae 0x2262047c0a512ce 0x144ab808f0252 0x2ec6df84f4811f)))) (q (q (q (w 0x66c1ba80351b32 0x29e06f805f090e 0x2ae1ed821d04d9 0x2944b380a71b22) (w 0x267c371803e8173 0x26ac3ba88391642 0x395c4ce80b91132 0x21e40cd848700be)) (q (w 0x259c0028957011e 0x5e0fb8017014a 0x21fa01fc17f03f9 0x67c37187f31b66) (w 0x2960c3849e811f 0xb0a05cc00505c5 0x250c4a480170062 0x5c00880b9127a))) (q (q (w 0xbcc54f40bb8012 0x78c3be80e51362 0x5a416182d91116 0x250c43483330312) (w 0x4433c80b9127a 0x1410a80bb0db2 0xd3205dc009002e 0x1df406680cf1362)) (q (w 0x78c16c853314da 0xa3c0c488bd0586 0x24f433a893f121a 0x1449b80170022) (w 0x251c43484710cc6 0x2405c89430176 0x13f4241825a8173 0x117413e83f68177))))) (q (q (q (q (w 0x31664d84fd173a 0x12143ad8893022a 0x1402080110252 0x227206ac0170dce) (w 0x30640bf87fb038e 0x116c35785a50066 0x126412d88db001e 0x13dc5ce83d108ba)) (q (w 0x1d6c08a804d09fa 0xce13b86e7090a 0x29741618ac501aa 0x35626e80170022) (w 0x57c4618143093d 0x1b3c141877e81c7 0x213c1df85e5137e 0x297c1cd827d001e))) (q (q (w 0x26143708315098a 0x4a4449819501c6 0x2ec27d40e38022 0x2ee0ca821b04fa) (w 0x50c5e582f514d9 0x176c35282db08d6 0x30fc4ca86410bb2 0x33c25987e31056)) (q (w 0x25c3e482a7019a 0x33e331828f03c6 0x119460c826b0049 0xe6c27b83d107ee) (w 0x6542628a5f0176 0x26d43708011158a 0x963c188010efe 0x2f4071834b019d)))) (q (q (q (w 0x4433c82770b32 0x4406a82c3158a 0x1402080b9002e 0xb0c5628032819f) (w 0x4449e84dd14ba 0x942f24033802e 0x297c1618895108e 0x252444586e1062a)) (q (w 0xcc331877b0252 0x5c00880cf127a 0x1402080bd0172 0x45406288968067) (w 0x1b9c242875b0252 0x31600b84dd14ba 0x2d540308bfd0bc9 0x4a444b80bb10a6))) (q (q (w 0x444bf82c303c6 0x13741618001158a 0x1a7c00b89430022 0x140208033018a) (w 0x117446d40018172 0x3ac27e84f710fa 0x444388115009a 0x1214509875b0dce)) (q (w 0x2e400b84dd14ba 0x450940338002 0x3c25c8d648177 0x32c532802514be) (w 0x216c28286e1062a 0x3ac14f809710fa 0x44438800510d6 0x29a4331887310ca)))))) (q (q (q (q (q (w 0x443b80330176 0x5a000c0170172 0x4416f40258586 0xc400480170067) (w 0x1400b8215004a 0x37c36c88ba8063 0x401884931292 0x5c10a843b002e)) (q (w 0x2446b80050012 0x2a5c0028017042a 0xc60028017042a 0xc408780df0eb5) (w 0xbda018c001002e 0x5f205cc24513ba 0xe0c41587750f76 0xbe4236837c8177))) (q (q (w 0x31653680d705ea 0x6ec06284e10175 0x25c0c685051536 0x9dc331828f03c6) (w 0x7fc00783ad0cea 0x37c3b0843b1276 0x2b140b380b90066 0x2f400b80010022)) (q (w 0x1400480310082 0x2a540204033804a 0xce01980050012 0x19fc28e875903a9) (w 0x1d840918e39173a 0x25e24384150ca6 0x25b405186e10665 0x66c02f823d012e)))) (q (q (q (w 0x59c243869f01be 0x5c01880250022 0x25ca051c0010066 0x17c11e809704ca) (w 0x250c01280df0336 0xcc24380310d3e 0x5c008897f0002 0x600280a312aa)) (q (w 0x86c12d8b25001d 0xb0400b40318fe6 0xbc4173803a8067 0x16ec00b86e50926) (w 0xee49d88690002 0x24ec2c18a851271 0x25e4469896a812f 0xa9c7458a9a8147))) (q (q (w 0x80400340b9851e 0x4401c89848177 0xe60008605002e 0x1a7c01c86011291) (w 0x297473e800a818b 0x1400480170002 0x11945af8a6c819f 0x198c17e8a7100ba)) (q (w 0xc202ec1e3051e 0x26aa018c6eb032a 0x25b44498e5b1402 0x1402080170022) (w 0x169404b802101ab 0x75c72b8115139a 0x1bac52e84851cfa 0x9400b80090002))))) (q (q (q (q (w 0x5c04b80008043 0x37b45ce832e81af 0x1bac27b84b70dd6 0x66c48d81490336) (w 0xec4a340e38dd6 0x1f843be80290b92 0x26c451c87d315ba 0xcc5a6876d0ee2)) (q (w 0x14020843b004a 0x314000823705fa 0x9400280410876 0x28a019c0cf0053) (w 0x9401c82b900ba 0x1a7c02086eb0cf2 0x1401480090066 0x84019c0170002))) (q (q (w 0xae406b40218052 0xa401280410072 0x8434f8033000a 0x240415c893a8043) (w 0x10421d82c10586 0x5c0008021000a 0x19142d08428804b 0x9d414887ad109a)) (q (w 0x224427480f705f6 0xd2c15c81e305d2 0x19e4161890101aa 0x1a042a380310082) (w 0x9400480e30dbe 0x5c0008021000a 0x25c15c82c08043 0x1401282c30082)))) (q (q (q (w 0x601080170002 0x260a002c4410011 0x744a740179446 0x744ac4021930a) (w 0x7444e40259342 0x744b54029911a 0xfb412740319296 0x254400e89928067)) (q (w 0x197c02b8a628073 0x10fc000403b8002 0x2a6c0ab833a80af 0xbf467182110a0a) (w 0x9c202ec0010cbe 0x123c03240978b22 0x26c02c8a3e80cb 0x34c43840598dc6))) (q (q (w 0x744a640a39306 0x744cd40c592f2 0x2744a140cf92aa 0x744a4409d90d2) (w 0x21aa06ac93701a7 0x250a06bc87d003a 0x24f44a4888b001a 0x3c4065857c81c7)) (q (w 0x158c4a640e58b4e 0x292400040e7926e 0x24111895881d7 0x3ee1438d1c81eb) (w 0x13448e88ad0829 0x4073840113e2 0x55c0b6836e8213 0x20c43ba8769136a))))))) (q (q (q (q (q (q (w 0x58424c89a71072 0x9b403680af01fe 0x19b414780bd0cbe 0xa12036c6850002) (w 0x46c1ed817b093e 0x8bc0e240ff8002 0x3b46718bd50eda 0x1414152802701fe)) (q (w 0x4147865f042e 0x158c036896f0d0a 0x231c1858b7f0212 0x2474644804d148e) (w 0x74514840113e2 0x4505800101ce 0x36ea036c0011bb2 0x1dd401d81570162))) (q (q (w 0x1694060882b0f0e 0xa9415381b5002a 0x432f82fd042e 0x3061478507017a) (w 0xf9c07fc1a51995 0x26c37180190792 0x25442a380c112b6 0x1b4004895501ea)) (q (w 0x1c53281528033 0x10040a789f1009a 0x3a42c881550116 0x9b408d408b8a06) (w 0x3a6081819517d6 0x55413484b50101 0x24045c08b0103 0x35c200cc01900da)))) (q (q (q (w 0x1db401d81570162 0x85c09f82a70efe 0xa3c05e865f05fa 0x141c20086850002) (w 0x1f44c1403b92f6 0x844a7897f0076 0x4036801912be 0x6402a80008033)) (q (w 0xec04089388077 0x642b4860501d6 0x1814658403b8002 0x6601d80010032) (w 0x3c41b83750109 0x256c1a885eb025a 0x31dc33e80cb036e 0x432f867b1596))) (q (q (w 0x1a7c4a78549017a 0x244aa80f512aa 0x2f40db403b8032 0x330405f40558002) (w 0x27c4644804d118e 0xe9a036c0010802 0x1da405e83070452 0x1dd417e8157051e)) (q (w 0x432f867d1032 0x19f402a806c80fb 0x4336865f00db 0x55c124831a810b) (w 0x3a444e82fb1606 0x2a6c06580b10386 0x19b405e865f0a0a 0x41478d79003a))))) (q (q (q (q (w 0x13f413384e6817f 0x3c09083ed107e 0x9471481750132 0x21401c80c5017e) (w 0x20643c387750ed2 0x152400c865f0cfa 0x3242042c0010cda 0x19f402a899900fa)) (q (w 0x406786670cbe 0x15601d8019010a 0x26d402e807d0145 0x206440887750ed2) (w 0x25ec00c865f0cfa 0x400e84450042 0x2401d805500bb 0x1a142d382da8077))) (q (q (w 0x154123895880ab 0x199c33e8811136a 0x253400080090cbe 0x2044565867c80ab) (w 0x432f867b01ca 0x1b7468f8916810b 0x2534302808512b2 0x24000805512b6)) (q (w 0x17202ac03b0032 0x15400c865f00da 0x27b2036c0010cce 0x2fc012840113e2) (w 0x1da43ba87870072 0x19b432f867d1032 0x31400086050042 0x15401d801900da)))) (q (q (q (w 0x3fa01dc0090002 0x1b8c02ac3e70982 0x19f40db895b0136 0x255407a85391596) (w 0x432f867b129e 0x1b601d8019017a 0xec036808b00ba 0x21ac07680aa80db)) (q (w 0x20643ba807d03e6 0x432f86670cfa 0x90a045c28f0032 0x542e8822d0162) (w 0x299454d81b5004e 0x197c34f8c770196 0xa3c28380bd0002 0x36c43978232802b))) (q (q (w 0x1da400a895914b6 0x2b2c33e88190eea 0x25444a7808b12b6 0x64000865f0cf6) (w 0x5603686050076 0x1b430280810075 0x2400a805d002a 0x20ac02880f8802b)) (q (w 0x10fc49d850905b6 0x6dc10b867d1536 0x19ac05e865f0d0a 0x14b417e8001002a) (w 0x6600a80010352 0x36000800d1451 0x1b8c096817b04ad 0x291c51484d106a2)))))) (q (q (q (q (q (w 0x152400081a9001a 0x112c21f80e2801b 0x19f414788190eea 0x64335865f001a) (w 0x3600080150012 0x3400cc43f1285 0x233a006c001002a 0x54000866b021a)) (q (w 0x176104820a8077 0x34075803b0a59 0x3600080150352 0x4060843f127d) (w 0x3400a81a90a5a 0x154107403b8002 0x429c8e730dc6 0x374c366817880ab))) (q (q (w 0x1ee4456854109ee 0x37c026861d03de 0x172036c4c5032a 0x2524036811b00ce) (w 0x15c00a405d832a 0x17607e805c80af 0x121c54d81b506fd 0x21a40bd80cb1472)) (q (w 0x4a426880890eda 0x15c02e888b1356 0x140c29c841d0cbe 0x15400081550352) (w 0x54004800d0076 0x3600080150c96 0x3201dcb770001 0x1560008525087a)))) (q (q (q (w 0x15402bc44101a9 0x1560008525001a 0x197c152833b054d 0x4c4285405d8002) (w 0x17cc434818900fe 0x2ddc4a3893b127e 0x149400680bd0882 0x15417e80010cda)) (q (w 0x142426f89fa80cf 0x19f4220893b0b1a 0x19c1258217054a 0x149400680bd0cbe) (w 0xbf4000866d051e 0x19420a406780aa 0x27c43e78947009a 0x2ddc49f84010182))) (q (q (w 0x19c28185390882 0x1540008525001a 0x19e2ae810c80ab 0x1df402389b10451) (w 0x17242858a8704ba 0x2f432f81890166 0xbf4000866d051e 0x1b621e8000808f)) (q (w 0x38bc1b780cd08cd 0xf44371894300ce 0x2f432f84f509ee 0x654282828f0002) (w 0x19e4d5888b098a 0x2f144348e4f0ead 0x1dd40338465090e 0x26d405e893f00a2))))) (q (q (q (q (w 0x9c40b88011022 0x19f440c87691536 0x6a44a38c770cbe 0xd340ab40518002) (w 0xa3c05e80510006 0x2a6c0138775127e 0x197c33e88190ed2 0x19a001c00118ee)) (q (w 0x5b423286410c3e 0x200454d800319aa 0x1dd43b489b514a2 0x2064408880f102e) (w 0x24fc147865f0cfa 0xe00081a9128e 0x86c3f9891b1bb9 0x38e2028c6e3032a))) (q (q (w 0x32c02f87611236 0x1344044886902f6 0x1b8c028888b0252 0x25240018dd91962) (w 0xec0068009087e 0x402a8a1f0cbe 0x3140e880fc8007 0x9b4042808307b6)) (q (w 0x13d409380cf04fa 0x17c2438797060a 0x197c33e8811136a 0x1a7c0008055143e) (w 0x19e4ad84c5032a 0xbec155805d056d 0x1da43ba828f0a76 0x197c2ab867d1032)))) (q (q (q (w 0x67c424407f8002 0x16941e4821909ee 0x2c36e8a5b069e 0x3d44ac80cf0552) (w 0x2064a5895b0002 0x1b8c48d839b17f5 0x9b43fc812f019e 0x19ec150811b1092)) (q (w 0x256c26281950002 0x8bc74483228107 0xfd417a8a1519aa 0x21ac066808301da) (w 0x2a6c446802700ce 0x20405b850500fe 0xa3c05e803b1296 0x1dd43c3881112a2))) (q (q (w 0x205c40088190ed2 0x8406a85570cfa 0x15450f865f0006 0x1fcc11c40038002) (w 0xee37181950436 0x12ac2528e8908e9 0x35ac4918595072a 0x432f8329070e)) (q (w 0x46a033c2fd017a 0x874091826d01fa 0x2060ca80df090e 0x40404981f50185) (w 0xb407d828701fa 0x21a4052884700de 0x155c49f888b0102 0x22ac0338dd91962)))))))) (q (q (q (q (q (q (q (w 0x3400080550cf6 0x15450f806d0012 0x6a429680010006 0x55c02e400d8002) (w 0x1da417e807d19c6 0x19e14788190eea 0x24dc2ab867d0006 0x287c32f800d129e)) (q (w 0xd52001c00100aa 0x7445f400d82fe 0x8a405c406d8002 0x9b417980af02ae) (w 0x65425f811b05a6 0x9403f80290206 0x1b401880d3118e 0x2f44c28c790196))) (q (q (w 0x20643b48775083a 0x74222865f0cfa 0x96001800100aa 0x111432f80670cf9) (w 0x10740128055003a 0x4e2012c0010006 0x2d441a406782ea 0x155c00180550002)) (q (w 0x32544c1406d8002 0x1074023806c80df 0x154023806f0006 0x1b60128003083a) (w 0x155c4a3809d1271 0x107403680150aa2 0x1be00080250006 0x97401385930885)))) (q (q (q (w 0x5fc55781e901de 0x197c03781710ea6 0x15400e8445017a 0x542ab82fd051e) (w 0x94001841d00da 0x1ba403340278002 0x251c65889391116 0x1b400a8557004e)) (q (w 0xc20e80550002 0x20b402e4027804a 0x7a429380c916ca 0x11c18f82fd051e) (w 0x74222841d0d56 0x9400080550006 0x125c49c4047804e 0x542ab8055106a))) (q (q (w 0x176001841d0002 0x5c43be85270095 0x74222805d1a32 0x5417e800100aa) (w 0x24e2025c003083a 0x211a02ec88b0102 0x17441a80a5005a 0x24e449f888b0206)) (q (w 0x155c0258dd91962 0x15433d8047002a 0x940008003083a 0x1540128e97004e) (w 0xe0008003003a 0x4001867b03ed 0x27c40268c028003 0xd4c37b40038802))))) (q (q (q (q (w 0x31f471f8814802b 0x9e0d4852c804b 0x246c3f9823b001d 0x67c1f9802d8dc6) (w 0x12e00082be808f 0x3542026c4991211 0xd2437b888b0946 0x24f417e81e311fe)) (q (w 0x19b4168845f00ca 0x2cbc22080558002 0x19e00e823700bb 0x254036cb810625) (w 0x25c033804a80df 0x4168845f08fa 0x4168849d0012 0xd4c291800680cf))) (q (q (w 0x17445f407d93e2 0x175c264407f803a 0x1fc4b5896512be 0x1f4025849d00ce) (w 0x84c168845f00ca 0x19e000801d0802 0x2b403fc00113e5 0x117c109806500ce)) (q (w 0x19e00082d10802 0x6a438f82250009 0x206000806705a2 0x20e00082e519cd) (w 0x404182e500a5 0x5c0ed835680a7 0x26c42ea85d7056a 0x18ec31b877d047e)))) (q (q (q (w 0x5fc17e8d3f0642 0x1b741e4811e802f 0x1874446801712b6 0x94532805310d6) (w 0x272c20d819d0ca6 0x24154840d0af2 0x2044aa827716ee 0x1c7c56582bf0ade)) (q (w 0xb443b5867b0352 0x251200bc00100ce 0x3642012c00113e6 0x27cc03c40538996) (w 0x1cd415840798002 0x1043b580790012 0xb4403380170002 0x73c0b140178002))) (q (q (w 0x1e632b85fd00cf 0x21a428187cf0281 0x10042a3856f165e 0x2722040c00108be) (w 0x35ac24c84a314d6 0x1a1432d88a30102 0x20600080170426 0x100422f8cf90281)) (q (w 0x6242ba40838002 0x2140418878810b 0x84c14981ab1302 0x400b8401149e) (w 0xe1a040c2fd0102 0x5c2008a4f16d2 0x2e8c3b140838002 0x5444c0826900fa)))))) (q (q (q (q (q (w 0x20c4a289970ada 0x117c03582130102 0x137434286b90802 0x12c0218001002e) (w 0x20e59783868103 0x1c0b2807d1c71 0x84c226840113e2 0x1b444c40858002)) (q (w 0x5ec0c3817f10aa 0xa2c48589970aea 0x10dc2ad815110f2 0xa4c4c0840b09b6) (w 0x20c4a289670306 0x1ac1098465010a 0x5c34286b908be 0x1194006406d8002))) (q (q (w 0x4ac27a804910d6 0x21241f38295033e 0x178c0a28955056a 0x98c4a8838903c6) (w 0x1dd46b58499075a 0x20643c382310e9e 0x20444da82fd0d0a 0x19cc2b7865b0cfa)) (q (w 0x26d44eb804f0082 0x2064408880f0f0e 0x29942b7867d001e 0x252c49b865b09b6) (w 0x5c036804112a2 0x1dac0258673017a 0x1892006c0010102 0x98c33e859706ce)))) (q (q (q (w 0x196c17e8673017a 0x48c3dc86128093 0x140c2a3821d090e 0xac423404f965e) (w 0x3054386818704ce 0x65426184f508ca 0x13c434803f1116 0x15bc59785ed0a1e)) (q (w 0x3c30283e70092 0x196c3b58a6509b6 0x3552027c001002e 0x19f4024881904ee) (w 0x19cc32d804f16d2 0x13e00b82af0012 0x12646cc8b6f0851 0x121c20684f507f2))) (q (q (w 0x2152036c0010336 0x20942ba8095030e 0x187427a835f08ca 0xfc44c81951b32) (w 0x1eb42ea806d10f2 0x26041a581e30232 0xbf420e86730d0a 0x136c00783e7128a)) (q (w 0x1ee40ce406d8002 0x428184870246 0x6d42d28c9c8103 0x61c13a820503f2) (w 0xc4c31180528107 0x215404a802b1702 0x13ec27a84650106 0xfc44c81951b32))))) (q (q (q (q (w 0x143c2bb808110f2 0x1ae403685030bda 0x13c4a282fd002e 0x299426d800f07ce) (w 0x415780090ed6 0x46c265807080db 0xdcc0fc80ed0b4a 0x1dac04f818704ea)) (q (w 0xb2a038c001002e 0x254015862300a6 0x13d4232807110aa 0x6546cc861d09f6) (w 0x20443c803f1132 0x260428185ed0a1e 0xf9c03685470ab6 0x136c00786b9002e))) (q (q (w 0xabc004876b14ca 0xae000804f128a 0x14e0cd84871739 0x11946ca807110a9) (w 0x366430e8b9d09f6 0x21e401f8899032a 0x5444c0850300a6 0xac37689970ada)) (q (w 0x1ae434f804f128a 0x136c00780170d0a 0xabc004876b14ca 0x36025800d0002) (w 0x35ec205802d12b5 0x1ba015c00101ae 0x130c4ad88590206 0x22d401489530076)))) (q (q (q (w 0xf9c32d802b0276 0xae00084db001e 0xa4042803b12b5 0xac0a285710042) (w 0x1dac02b803114ca 0x15bc33e88190e9e 0x19b400b865b01aa 0x67c164403f8002)) (q (w 0x13e00e86ed10b2 0xa5c55e81df035d 0x7ec3218647052a 0x3114011804f0342) (w 0xe434f814504c2 0x20643a787750f0e 0x203c5288811136a 0x19b432d856f0cfa))) (q (q (w 0x672011c0cf04ee 0x121c0ed84cb06ae 0x86406b82030b4a 0x3542b787f900c2) (w 0x3c2fb850304ee 0x256c26d876b14ca 0x1bf201cc001010a 0x359435282cf05f2)) (q (w 0x212413e84f508ca 0x256c0d083c90072 0xeb40118021010a 0xc426d8a65001e) (w 0xfc067827700ae 0x1e1c3a789b51002 0x19f440c8811102e 0x1dac05e80d50ade))))))) (q (q (q (q (q (q (w 0x433680170cb6 0x34025843d0043 0x2cbc2b888468047 0xec02c80471116) (w 0x362a018c0170cb6 0x46c07e8039868a 0x6d402d888b032a 0x984622828915be)) (q (w 0x1dac34f852503c6 0x1d3c3ba894304ee 0x196c5b4867d1032 0xfe000866d002e) (w 0x20643c382fb1ac9 0x195c0f88066809f 0x121c2068579033a 0x136c3b58a65001e))) (q (q (w 0x65a029c0010a06 0x211c179809502ee 0x14c43485e51aca 0x13c44581950d8e) (w 0x1e1c01f893d0bee 0x2da44a1867d1032 0x196c4a484c10062 0x8420e866d002e)) (q (w 0x136c3b58a65001e 0xa6c65740318002 0x5cc00386c9018e 0x2543b58457075e) (w 0xfe00085f70d8e 0x8c004843f0061 0x86025800d0042 0x84c39f82930865)))) (q (q (q (w 0x4020840100d6 0x23c6b289968047 0x13c2018c9d110aa 0x103c3ab8429072e) (w 0x15142b68abd0692 0x140c02c85f7132e 0x76c0f181dd1302 0x30c43218649052a)) (q (w 0x26d4400844b15be 0x1dfc3c189b10f52 0x107405e80310efa 0x267c17d80f70cf2) (w 0x299426d885f075a 0x5c4c58945051a 0x1e2018c0010ed6 0x1dac243840d1396))) (q (q (w 0x1845fe404f8002 0x14e13b856d0ff2 0x364408981d30071 0x297c1e786cd032e) (w 0x14c42a8d95012a 0x14940f1828906be 0x36644a280170d3e 0x187443c803d132e)) (q (w 0x1dac532885f009e 0x1fda01cc00109b6 0x13c40468aad0e2e 0x77438c88010142) (w 0x61c029878303c2 0x15b43fc83e500c2 0x68c57a405384ee 0x297c01f8d910996))))) (q (q (q (q (w 0x14c42a8d95012a 0x187401c89810a06 0x265c1d6804f10f2 0xf40ca8d9910be) (w 0x226414684db14ca 0x267c011841d0062 0x1dac0258021128a 0x400680170d3e)) (q (w 0xadc0ee8940801b 0x128c03a40178566 0x3603f800c8043 0x156433e804d1ad5) (w 0x62c0f5402385fa 0xe600081908063 0x113201ec0011441 0x406d403f8002))) (q (q (w 0x13e000845e809b 0xb42029c0010e4d 0x424e40578002 0x16e00084da80b3) (w 0x1aa030c0010ed5 0xffc0f240018002 0xe22033c0390236 0x29744ce406b85fa)) (q (w 0x3b44d4802080db 0x13c032840119f2 0x614010406f85f6 0x8a038c6850ce6) (w 0x19cc44888990cc2 0x278a038c071001a 0x260444985650946 0x1c6006807112da)))) (q (q (q (w 0xef4215838d06e5 0x33e465c80ed0796 0x15c038807d06a6 0x12c20084930282) (w 0x1ba03ac04f08ca 0xc9c44c406f8ce6 0x82037c35900de 0x6c2ce40218d0a)) (q (w 0x8444888990aca 0x2724076800d0ce6 0x2fc403884530a4a 0x1d41ac806f00ae) (w 0x1004030804f0096 0x57200dc0090086 0x100449e8869002a 0x382010c00d00c2))) (q (q (w 0xd1c22c824d107a 0xfc00081031046 0x29fc34288a30096 0xbf40ad867300ae) (w 0x5402e406f801a 0x1a7c027804b00ca 0x4d202ec06f002b 0x6c021805d0002)) (q (w 0x1c402a401b8012 0x1ae4001800d171a 0x82001c01b0096 0x29fc34288a300d6) (w 0x3417e801500ae 0x2de43538d24802b 0x5400180ed1116 0x6c0258277171a)))))) (q (q (q (q (q (w 0x2262001c441001a 0x12c5c6801f020e 0x344ba84010002 0x24487801b0006) (w 0x78c017400380fe 0x1fc1468002802b 0x25d451989768007 0x164001401b801a)) (q (w 0x25dc006894d003f 0x1fc00d4021801a 0x12a00dc021083a 0x6c32d86730046) (w 0x25344b980d112ea 0x2322010c00d0006 0x34200806100b6 0xc010896d0047))) (q (q (w 0x122010c00d129a 0x6c010804b1046 0x1fc4ba401b801a 0x89200dc00d0036) (w 0x1644aa402180b2 0x12a402240218042 0x35ac00184dd0362 0x20444da82630b2e)) (q (w 0x2a0c16286670cfa 0x165c05e81e300f6 0xbf46b58263076a 0x26d41e188190eea) (w 0x19742b2867d1022 0x189400d86850cce 0x12c2b282630b2e 0xc17e802100ae)))) (q (q (q (w 0x15a010c01b017a 0x5fc2ba401f803e 0x8c43c84651302 0x3440018497009e) (w 0x25f4609402f8006 0x3401e84010236 0xbc44c81950206 0x12c00f800301a2)) (q (w 0xbe03f8996803f 0x7e0108041003e 0x7a010c00b1289 0x1594024403d804e) (w 0x12c01e801f0036 0x10e03089f4807b 0x215418084d713a1 0x12140eb8a111132))) (q (q (w 0x111a022c0030dd2 0x5c32387990a22 0x1dd4118844b0f16 0x20e43be881f0fa2) (w 0x1374590884501ee 0x1a1400f86710006 0x5e17e801b0cc2 0x12644e38c4d134d)) (q (w 0x28b400384f507b6 0x29c243805f1b22 0x34001804d032a 0x10c2088d90800f) (w 0x2154553806908ca 0x9cc4188187136a 0x1843428003134e 0x215404a8c648087))))) (q (q (q (q (w 0x187413382750176 0x13d423286db0e1a 0x21e401980430932 0x22640ca804d000e) (w 0xc030805b002e 0x15c330898b0ce2 0x6c00f804b008a 0x1fc006803d05fa)) (q (w 0x265c00c801e800f 0x52003c07f000e 0x91a00ac0070bae 0x15c0018059001a) (w 0xe1c0a68922802f 0x29fc52480031ad6 0x3417e869f000e 0x5401189808033))) (q (q (w 0x64012855f0096 0x181434f86ed0006 0x6600686b9000e 0x39c32e85a70151) (w 0x19cc00c894d0082 0x1ae400380170d3e 0x544b64017801a 0x1fc00b4015801a)) (q (w 0x359200cc027002f 0x12c2b588190f0e 0x1c00b867105fa 0x155400a40198032) (w 0x25d4008896d000e 0x25d200ac00d0032 0x5400680190586 0x5c20e8020802b)))) (q (q (q (w 0x5e00680030032 0x137400b85f500d9 0x9dc00180150032 0xe03f80070096) (w 0x1044cb8063133d 0xc4a440078006 0x5e21e8944802b 0x664a2800301a9)) (q (w 0x1fc00c80170011 0x250c019802c802f 0x22d200cc05b0336 0x14444588230cba) (w 0x644a1893b10d2 0x340258015002e 0xc39d4015804a 0x660028014802f))) (q (q (w 0x159c17d81e30061 0x25d444c88551302 0x34025803700fe 0x10420080f28037) (w 0xe403f801b051a 0x3414009401b801a 0x25f401a8105135a 0x1340338c1302ba)) (q (w 0xa340208401007e 0x6c01c807f0332 0x18f44894013801a 0x198445187930c86) (w 0x402b8bf10e7e 0x10ec02080070802 0x226443c835905f6 0x18403f800912ea))))))))) (q (q (q (q (q (w 0x22003c00d0026 0x640038ccf05c6 0xba003c017002a 0x5421d8003019e) (w 0x512003c00712ca 0x19f401588190e9e 0x15c4c2866d0cba 0x1640118001133e)) (q (w 0x25e42b3895b01a2 0x600680030096 0x421f807f133d 0x60018007002a) (w 0x197442485710051 0x208c06280470076 0x34001804b003a 0x4b403f83248027))) (q (q (w 0x120c23b800f06d2 0x4c0208091010e 0x3e006804b0dc6 0x6fc06e4013887e) (w 0xc64102877d0372 0x159c13a80f705f6 0x2b2c42a889902f6 0xcc016898b12ea)) (q (w 0x16c03f80470076 0x4c006804b083a 0x1c00a8001001e 0x4437080728003) (w 0x33a007c04b001a 0x266c0078997087e 0xc00a80070002 0x1554008896c8003)))) (q (q (q (w 0x340258b8d0ac2 0x15c06c856a800f 0x35438f80610cd6 0x400380d31276) (w 0x9400680030096 0x3c002899e801f 0x3144ba40118006 0x2dda009c003001a)) (q (w 0x3b409b4015803a 0x341467c82fb1302 0x333c1ac81251132 0x255c20085f3009e) (w 0x12c3028057002a 0x400480110876 0x267a008c07f001e 0x9fa00ac0030b3a))) (q (q (w 0x5400289571a4a 0x20143ff87871486 0x9dc0038013186e 0x10ec025800907c2) (w 0x3c00080090022 0x34005400580fe 0x2612004c05700b2 0x14dc0118337080e)) (q (w 0x4c029899f12b6 0x18406c40038006 0x1984003866d0cfa 0x22640bf87e68017) (w 0x13c667887908ca 0xc0058957092e 0x1400480130b4e 0xe0258001001e))))) (q (q (w 0xc007843f12e9 0xdc46a2400b801a 0x185c1d882f50872 0x1ff418d8b5b00ee) (w 0x3c43bf87490fba 0x1842d38277000e 0x24001800b0096 0x1fc002800f0002)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  intro h27 h28 h30 h32 h44 h64 h76 h92 h100 h106 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1013 u28 28),(R u121 (R u106 Z2093 106) 121),Z2856⟩,⟨⟨(R Z294 u69 69),Z3962,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1220,Z2365,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z543 76),Z4044,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u32 Z1563 32),(R u57 Z2490 57),Z3323⟩,⟨⟨Z781,Z4151,Z781,Z781⟩,(R u101 Z1895 101),Z2682,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u44 Z2175 44),Z2898⟩,⟨⟨Z378,Z3982,Z378,Z378⟩,Z1288,Z2391,(R Z3179 u64 64)⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2592 u122 122),Z3424⟩,⟨⟨(R Z827 u96 96),Z4167,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u101 Z1937 101),(R u101 (R u85 Z2745 85) 101),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3900,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u44 Z2240 44),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u76 Z1436 76) 92),Z2416,(R Z3235 u64 64)⟩,⟨⟨Z678,(R Z4109 u100 100),Z678,Z678⟩,(R u106 Z1756 106),(R Z2644 u123 123),Z3500⟩,⟨Z901,(R u101 Z1988 101),Z2793,Z3752⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R u85 Z1170 85),(R u101 Z2322 101),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z499 76),Z4025,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1543,(R u44 Z2448 44),Z3296⟩,⟨⟨Z742,Z4135,Z742,Z742⟩,Z1822,Z2660,Z3564⟩,⟨(R u27 Z944 27),Z2028,Z2823,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1023 92),(R u121 Z2106 121),Z2863⟩,⟨⟨Z309,Z3968,Z309,Z309⟩,(R Z1229 u96 96),Z2369,(R u57 Z3112 57)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u27 Z1571 27),Z2554,Z3328⟩,⟨⟨(R u32 Z793 32),Z4155,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u101 (R Z1904 u69 69) 101),Z2691,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),Z2196,Z2906⟩,⟨⟨Z403,Z3991,Z403,Z403⟩,(R Z1312 u28 28),Z2398,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,(R u37 (R u1 Z1672 1) 37),Z2615,Z3441⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),Z2765,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,(R Z1470 u30 30),Z2421,Z3241⟩,⟨⟨(R Z696 u30 30),(R Z4113 u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,Z1765,Z2648,Z3509⟩,⟨Z922,(R u101 Z1998 101),Z2797,Z3761⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z3949 u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1187 32),Z2333,(R u57 Z3001 57)⟩,⟨⟨(R u106 Z504 106),Z4029,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1547 u96 96),Z2465,Z3304⟩,⟨⟨Z753,Z4139,Z753,Z753⟩,(R u44 Z1829 44),Z2664,Z3570⟩,⟨(R u27 Z956 27),Z2046,Z2832,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u106 Z2161 106),(R Z2881 u64 64)⟩,⟨⟨Z333,Z3973,Z333,Z333⟩,(R u57 Z1242 57),(R u106 Z2373 106),(R u121 Z3132 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4083,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R (R Z1600 u91 91) u96 96),Z2565,Z3339⟩,⟨⟨Z807,Z4159,Z807,Z807⟩,(R u37 Z1910 37),(R Z2699 u100 100),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R (R Z2217 u108 108) u123 123),Z2910⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),Z2402,(R Z3206 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4100,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2620,Z3460⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z2770,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3913,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),Z2299,(R u121 Z2941 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4014,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u85 Z1484 85),Z2427,(R Z3259 u123 123)⟩,⟨⟨Z718,Z4127,Z718,Z718⟩,Z1782,Z2652,Z3517⟩,⟨Z928,Z2011,Z2803,Z3775⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3954,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1196 32),Z2345,(R u57 Z3011 57)⟩,⟨⟨(R u27 Z528 27),Z4033,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1552 u96 96),Z2481,(R Z3314 u96 96)⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,(R u44 Z1836 44),Z2668,Z3577⟩,⟨Z981,Z2053,Z2840,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R (R u106 Z2168 106) u122 122),Z2886⟩,⟨⟨(R Z347 u69 69),Z3978,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1268 121),Z2382,(R u121 Z3144 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4087,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2586,Z3395⟩,⟨⟨(R u76 Z814 76),Z4163,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u101 Z1932 101),(R u37 (R u21 Z2719 21) 37),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R Z2222 u123 123),(R u57 Z2916 57)⟩,⟨⟨Z429,Z4001,Z429,Z429⟩,(R (R u27 Z1365 27) u28 28),Z2412,Z3211⟩,⟨⟨(R Z670 u69 69),(R Z4105 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1724,Z2636,Z3488⟩,⟨Z896,Z1983,Z2778,Z3729⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3917,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),(R u101 Z2313 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u106 Z492 106),Z4020,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1496,Z2432,Z3291⟩,⟨⟨Z723,Z4131,Z723,Z723⟩,Z1811,Z2656,Z3525⟩,⟨Z933,Z2023,Z2812,Z3783⟩⟩,⟨⟨⟨Z284,Z3958,Z284,Z284⟩,Z1201,Z2358,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z532 27),Z4040,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u32 (R u27 Z1558 27) 32),Z2485,Z3318⟩,⟨⟨Z775,Z4147,Z775,Z775⟩,(R u101 Z1890 101),Z2675,Z3591⟩,⟨Z990,Z2064,Z2850,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1014 u28 28),(R u121 (R u106 Z2096 106) 121),Z2858⟩,⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,(R u106 Z2366 106),Z3105⟩,⟨⟨(R u76 Z545 76),Z4045,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u27 Z1565 27),(R u121 Z2516 121),Z3325⟩,⟨⟨(R u32 Z785 32),Z4152,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u101 Z1896 101),Z2684,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u44 Z2177 44),Z2900⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,(R (R Z1309 u28 28) u30 30),Z2392,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4093,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2593 u122 122),Z3425⟩,⟨Z830,(R u101 Z1938 101),(R u101 (R u85 Z2746 85) 101),Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u44 (R (R Z2245 u12 12) u42 42) 44),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 (R u76 Z1440 76) 92),Z2417,(R Z3236 u64 64)⟩,⟨⟨Z684,(R Z4110 u100 100),Z684,Z684⟩,Z1757,(R Z2645 u123 123),Z3501⟩,⟨Z903,(R u101 Z1995 101),Z2794,Z3756⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3944,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1171 85),Z2325,(R u57 Z2953 57)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4026,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1544,(R u44 Z2453 44),Z3298⟩,⟨⟨Z747,Z4136,Z747,Z747⟩,(R u44 Z1823 44),Z2661,Z3566⟩,⟨(R u27 Z945 27),Z2029,Z2824,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1026 92),(R u121 Z2109 121),Z2866⟩,⟨⟨Z320,(R Z3969 u100 100),Z320,Z320⟩,(R Z1230 u96 96),Z2370,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z592 76),Z4049,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u27 Z1572 27),Z2560,Z3331⟩,⟨⟨(R u32 Z797 32),Z4156,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1905,(R Z2696 u100 100),Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2207,Z2907⟩,⟨⟨Z404,Z3992,Z404,Z404⟩,(R (R Z1314 u28 28) u30 30),Z2399,Z3187⟩,⟨⟨Z648,Z4097,Z648,Z648⟩,(R u37 (R u1 Z1677 1) 37),Z2616,Z3447⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,Z2766,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3909,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u37 Z2281 37),(R u57 Z2929 57)⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,(R u85 Z1475 85),Z2424,Z3245⟩,⟨⟨Z698,Z4124,Z698,Z698⟩,Z1773,Z2649,Z3510⟩,⟨Z924,(R u101 Z1999 101),Z2798,Z3762⟩⟩,⟨⟨⟨Z179,Z3951,Z179,Z179⟩,Z1189,Z2339,(R u57 Z3002 57)⟩,⟨⟨(R u106 Z505 106),Z4030,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1548 u96 96),Z2469,Z3307⟩,⟨⟨Z756,Z4140,Z756,Z756⟩,Z1831,Z2665,Z3572⟩,⟨Z959,Z2047,Z2837,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1045 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,(R u57 Z1245 57),(R u106 Z2374 106),(R u121 Z3137 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4084,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R (R Z1601 u91 91) u96 96),Z2570,Z3341⟩,⟨⟨(R u76 Z808 76),Z4160,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u37 Z1911 37),Z2700,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R (R Z2219 u108 108) u123 123),Z2911⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u27 Z1362 27) u28 28),Z2405,(R Z3207 u122 122)⟩,⟨⟨(R Z666 u69 69),Z4101,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2623,Z3465⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),Z2771,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3914,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1154,(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z486 76),Z4015,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1487 85),Z2428,(R Z3260 u123 123)⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,Z1808,Z2653,Z3519⟩,⟨Z929,Z2017,Z2804,Z3776⟩⟩,⟨⟨⟨Z262,Z3955,Z262,Z262⟩,(R u32 Z1197 32),Z2349,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z529 27),Z4036,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1553,(R Z2482 u108 108),(R Z3315 u96 96)⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,Z1841,Z2672,Z3578⟩,⟨(R Z983 u91 91),Z2057,Z2841,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2887⟩,⟨⟨(R Z349 u69 69),Z3979,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),Z2385,(R u121 Z3150 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4088,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2588 u122 122),Z3408⟩,⟨⟨(R u76 Z816 76),Z4164,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u101 Z1933 101),(R u37 (R u21 Z2720 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u44 Z2228 44),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u27 Z1366 27) u28 28),Z2413,(R Z3232 u64 64)⟩,⟨⟨Z671,(R Z4106 u100 100),Z671,Z671⟩,Z1728,Z2639,Z3489⟩,⟨Z897,(R u101 Z1985 101),Z2790,Z3730⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,(R u85 Z1167 85),(R u101 Z2316 101),(R u57 Z2947 57)⟩,⟨⟨(R u106 Z495 106),Z4021,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1532,Z2434,Z3292⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,(R Z1813 u100 100),Z2657,Z3531⟩,⟨Z936,Z2024,Z2813,Z3784⟩⟩,⟨⟨⟨Z286,Z3959,Z286,Z286⟩,(R u32 Z1202 32),Z2359,Z3052⟩,⟨⟨(R Z534 u12 12),Z4041,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u32 (R u27 Z1559 27) 32),(R Z2486 u108 108),Z3319⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,(R u101 Z1891 101),Z2677,Z3596⟩,⟨Z992,(R u57 Z2080 57),Z2851,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1015 u28 28),(R u121 (R u106 Z2100 106) 121),Z2859⟩,⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,(R u106 Z2367 106),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z547 76),Z4046,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u27 Z1566 27),Z2537,Z3326⟩,⟨⟨(R u32 Z787 32),Z4153,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u101 Z1898 101),Z2686,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u44 Z2179 44),Z2903⟩,⟨⟨Z401,Z3984,Z401,Z401⟩,(R (R Z1310 u28 28) u30 30),Z2394,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4094,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1659,Z2594,Z3427⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),Z2753,Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3904,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1111 85),(R u44 (R (R Z2247 u12 12) u42 42) 44),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2418,Z3239⟩,⟨⟨Z686,(R Z4111 u100 100),Z686,Z686⟩,(R u106 Z1758 106),(R Z2646 u123 123),Z3505⟩,⟨Z906,(R u101 Z1996 101),Z2795,Z3758⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,Z1180,Z2329,(R u57 Z2955 57)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4027,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1545,(R Z2459 u64 64),Z3301⟩,⟨⟨Z748,Z4137,Z748,Z748⟩,Z1825,Z2662,Z3568⟩,⟨Z946,Z2030,Z2829,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1033 92),(R u106 Z2148 106),Z2871⟩,⟨⟨(R Z326 u5 5),Z3971,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1235,Z2371,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z593 76),(R Z4079 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1595,Z2562,Z3333⟩,⟨⟨(R Z799 u12 12),Z4157,(R Z799 u12 12),(R Z799 u12 12)⟩,(R u37 Z1906 37),(R Z2697 u100 100),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z2211,Z2908⟩,⟨⟨Z405,(R Z3993 u100 100),Z405,Z405⟩,(R u92 Z1325 92),Z2400,Z3198⟩,⟨⟨Z651,Z4098,Z651,Z651⟩,(R u37 (R u1 Z1678 1) 37),Z2618,Z3456⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,Z2767,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u37 Z2291 37),(R u121 Z2939 121)⟩,⟨⟨Z465,Z4012,Z465,Z465⟩,(R u85 Z1478 85),Z2425,Z3246⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1774,Z2650,Z3512⟩,⟨Z925,(R u101 Z2000 101),Z2799,Z3763⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3952,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1191 32),Z2343,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,(R Z1549 u96 96),Z2470,(R Z3312 u96 96)⟩,⟨⟨Z765,Z4141,Z765,Z765⟩,(R u44 Z1833 44),Z2666,Z3574⟩,⟨Z969,Z2051,Z2838,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z2884 u64 64)⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,(R u57 (R u27 Z1248 27) 57),Z2375,(R u121 Z3138 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4085,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R (R Z1602 u91 91) u96 96),Z2579,Z3378⟩,⟨⟨(R u76 Z810 76),Z4161,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u37 Z1913 37),(R u37 (R u21 Z2710 21) 37),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1102 u30 30),(R (R Z2220 u108 108) u123 123),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z417 1),Z3999,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u27 Z1363 27) u28 28),Z2409,(R Z3209 u122 122)⟩,⟨⟨(R Z668 u69 69),Z4102,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2626,Z3467⟩,⟨Z883,(R u37 Z1972 37),Z2776,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3915,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u101 Z2310 101),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z488 76),Z4016,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1490 85),Z2429,(R Z3262 u123 123)⟩,⟨⟨Z720,Z4129,Z720,Z720⟩,Z1809,Z2654,Z3521⟩,⟨Z930,Z2019,Z2806,Z3778⟩⟩,⟨⟨⟨Z264,Z3956,Z264,Z264⟩,(R u32 Z1199 32),(R Z2351 u42 42),(R u57 Z3013 57)⟩,⟨⟨Z530,Z4037,Z530,Z530⟩,(R u32 (R u27 Z1554 27) 32),(R Z2483 u108 108),(R Z3316 u96 96)⟩,⟨⟨Z773,Z4145,Z773,Z773⟩,(R u37 (R Z1888 u5 5) 37),Z2673,Z3579⟩,⟨(R Z988 u91 91),(R Z2058 u100 100),Z2842,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R u85 Z1062 85),Z2170,Z2888⟩,⟨⟨(R Z352 u69 69),Z3980,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1280 121),Z2388,Z3155⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2589 u122 122),Z3412⟩,⟨⟨Z818,Z4165,Z818,Z818⟩,(R u101 Z1934 101),(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩,⟨⟨⟨Z87,Z3897,Z87,Z87⟩,(R u85 Z1107 85),(R u44 Z2229 44),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z437 65),Z4003,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1367 27),Z2414,(R Z3233 u64 64)⟩,⟨⟨Z672,(R Z4107 u100 100),Z672,Z672⟩,(R Z1734 u42 42),(R Z2641 u123 123),Z3491⟩,⟨Z898,(R u101 Z1986 101),Z2791,Z3741⟩⟩,⟨⟨⟨Z151,Z3941,Z151,Z151⟩,(R u85 Z1168 85),(R u101 Z2317 101),(R u57 Z2948 57)⟩,⟨⟨(R u76 Z496 76),(R Z4022 u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1533,Z2435,Z3293⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,(R Z1814 u100 100),Z2658,Z3540⟩,⟨(R u27 Z941 27),Z2025,Z2814,Z3786⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,Z1215,(R u106 Z2361 106),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u76 Z539 76),Z4042,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u32 (R u27 Z1560 27) 32),(R Z2487 u108 108),Z3321⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,(R u101 Z1892 101),Z2678,Z3614⟩,⟨(R Z1010 u28 28),(R u57 Z2083 57),Z2852,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1020 92),(R u121 Z2102 121),Z2860⟩,⟨⟨Z308,Z3967,Z308,Z308⟩,Z1227,(R u106 Z2368 106),(R u57 Z3111 57)⟩,⟨⟨Z551,Z4047,Z551,Z551⟩,(R u27 Z1570 27),Z2541,Z3327⟩,⟨⟨(R u32 Z791 32),Z4154,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u101 Z1901 101),Z2688,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),Z2188,Z2904⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,(R (R Z1311 u28 28) u30 30),Z2395,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z645,Z4095,Z645,Z645⟩,(R u37 (R u1 Z1666 1) 37),Z2601,Z3428⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),Z2764,Z3703⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3906 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u44 (R (R Z2249 u12 12) u42 42) 44),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1467 21),Z2420,Z3240⟩,⟨⟨(R Z694 u30 30),(R Z4112 u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,(R Z1761 u100 100),Z2647,Z3508⟩,⟨Z920,(R u101 Z1997 101),Z2796,Z3759⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3948,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1182,Z2332,(R u57 Z3000 57)⟩,⟨⟨(R u106 Z503 106),Z4028,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1546,Z2463,Z3302⟩,⟨⟨Z749,Z4138,Z749,Z749⟩,(R u44 Z1827 44),Z2663,Z3569⟩,⟨(R u27 Z954 27),Z2045,Z2830,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u106 Z2152 106),(R Z2880 u64 64)⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u57 (R u27 Z1239 27) 57),(R u106 Z2372 106),(R u57 Z3124 57)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4080 u100 100),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1599,Z2563,Z3337⟩,⟨⟨(R u76 Z804 76),Z4158,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u37 Z1908 37),(R Z2698 u100 100),Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z2214,Z2909⟩,⟨⟨Z406,(R Z3994 u100 100),Z406,Z406⟩,(R u92 Z1326 92),Z2401,(R Z3205 u122 122)⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,(R u101 (R u65 Z1692 65) 101),Z2619,Z3458⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z2768,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u37 Z2296 37),(R u121 Z2940 121)⟩,⟨⟨Z476,Z4013,Z476,Z476⟩,(R u85 Z1481 85),Z2426,(R Z3258 u123 123)⟩,⟨⟨Z709,Z4126,Z709,Z709⟩,Z1775,Z2651,Z3515⟩,⟨Z927,Z2009,Z2802,Z3764⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3953,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1193 32),Z2344,(R u57 Z3010 57)⟩,⟨⟨(R u27 Z524 27),Z4032,(R u27 Z524 27),(R u27 Z524 27)⟩,(R Z1550 u96 96),Z2475,(R Z3313 u96 96)⟩,⟨⟨Z768,Z4142,Z768,Z768⟩,(R u44 Z1835 44),Z2667,Z3575⟩,⟨Z972,Z2052,Z2839,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z344,Z3977,Z344,Z344⟩,(R u57 (R u27 Z1251 27) 57),Z2379,(R u121 Z3143 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4086,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R (R Z1604 u91 91) u96 96),Z2583,Z3388⟩,⟨⟨Z812,Z4162,Z812,Z812⟩,Z1931,(R u37 (R u21 Z2716 21) 37),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R (R Z2221 u108 108) u123 123),(R u57 Z2915 57)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u27 Z1364 27) u28 28),Z2411,(R Z3210 u122 122)⟩,⟨⟨(R Z669 u69 69),(R Z4104 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1712,Z2630,Z3473⟩,⟨Z894,(R u37 Z1974 37),Z2777,Z3727⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R u101 Z2311 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4017,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u85 Z1493 85),Z2430,(R Z3263 u123 123)⟩,⟨⟨Z722,Z4130,Z722,Z722⟩,Z1810,Z2655,Z3524⟩,⟨Z932,Z2022,Z2811,Z3780⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3957,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1200 32),(R u106 Z2356 106),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z531 27),(R Z4038 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u32 Z1557 32),(R Z2484 u108 108),Z3317⟩,⟨⟨Z774,Z4146,Z774,Z774⟩,(R u101 Z1889 101),Z2674,Z3589⟩,⟨Z989,(R Z2060 u100 100),Z2849,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1064 85),(R u44 Z2174 44),Z2891⟩,⟨⟨Z353,Z3981,Z353,Z353⟩,(R Z1282 u91 91),Z2389,Z3158⟩,⟨⟨Z621,Z4090,Z621,Z621⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2591 u122 122),Z3418⟩,⟨⟨(R u76 Z821 76),Z4166,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u101 Z1936 101),(R u101 (R u85 Z2742 85) 101),Z3668⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,(R u85 Z1108 85),(R u44 Z2231 44),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u76 Z1434 76) 92),Z2415,(R Z3234 u64 64)⟩,⟨⟨Z675,(R Z4108 u100 100),Z675,Z675⟩,(R u106 Z1755 106),(R Z2642 u123 123),Z3495⟩,⟨Z899,(R u101 Z1987 101),Z2792,Z3742⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,(R u85 Z1169 85),(R u101 Z2320 101),(R u57 Z2950 57)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4024,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1536,(R u44 Z2442 44),Z3295⟩,⟨⟨Z737,Z4134,Z737,Z737⟩,(R Z1815 u100 100),Z2659,Z3563⟩,⟨Z943,Z2026,Z2815,Z3787⟩⟩,⟨⟨⟨Z291,Z3961,Z291,Z291⟩,Z1218,(R u106 Z2362 106),(R u92 Z3096 92)⟩,⟨⟨(R u76 Z542 76),Z4043,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 Z1562 32),Z2488,Z3322⟩,⟨⟨(R u32 Z780 32),Z4150,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u101 Z1894 101),Z2680,Z3615⟩,⟨(R Z1011 u28 28),(R Z2086 u42 42),Z2855,Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
