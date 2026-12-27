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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 7583703087) (lf 6510338081) (lf 3375401)) (node (lf 927837191354310790) (lf 516145) (lf 136904835916005) (lf 3457383)) (node (lf 981886983952629915) (lf 15906480269) (lf 13577312605488510992464) (lf 131951865233436)) (node (lf 56628003282983) (lf 1794139) (lf 17114816731) (lf 117659824472116))) (node (node (lf 4630585349) (lf 417811) (lf 1876069) (lf 3522869)) (node (lf 12013723795) (lf 11953832472922519257092) (lf 876643) (lf 3375481)) (node (lf 7010483411371519295630) (lf 16040714383) (lf 974965) (lf 131951999451166)) (node (lf 11879653543) (lf 139103322218715) (lf 14093884496544365527102) (lf 15301640259))) (node (node (lf 4764917767) (lf 16644473000) (lf 108203214782563847118569510) (lf 3293511)) (node (lf 99516339626117) (lf 40136939708425) (lf 139104396091597) (lf 3408255)) (node (lf 10805813393) (lf 1728595) (lf 2056371) (lf 15033720928)) (node (lf 7315267629) (lf 69825498701915) (lf 141304224686305) (lf 876616))) (node (node (lf 11342520455) (lf 8389042205) (lf 62129454243913) (lf 3227993)) (node (lf 118208171532435) (lf 1925339) (lf 110620845065368920025317422) (lf 136349106503696)) (node (lf 55528088969221) (lf 6376054807) (lf 1040503) (lf 11274838056)) (node (lf 4228243471) (lf 140202833862871) (lf 3293449) (lf 126458870415456)))) (node (node (node (node (lf 1204357) (lf 16644923512) (lf 1204357) (lf 1204357)) (lf 7583703081) (lf 141302345490641) (lf 3506473)) (node (lf 82209907429036952849055752) (lf 1597507) (lf 136904835915945) (lf 3244399)) (node (lf 2214830093) (lf 7449747535) (lf 132507192107241) (lf 10603487262)) (node (lf 88859811084653856798556166) (lf 14967087323) (lf 14020088513050675347548) (lf 12080472116))) (node (node (lf 9463472261) (lf 1482805) (lf 107598678076773038304034852) (lf 3473719)) (node (lf 1220629) (lf 1026932878448541828) (lf 1925347) (lf 3473785)) (node (lf 1318945) (lf 62127843418185) (lf 1007735) (lf 11274616867)) (node (lf 10994736881380318609442) (lf 139103053766813) (lf 1153061709118554302) (lf 1925315))) (node (node (lf 13355786375) (lf 12550824091) (lf 127008828350631) (lf 3539273)) (node (lf 1237015) (lf 5436416009) (lf 130307497500845) (lf 3539327)) (node (lf 1335331) (lf 1728659) (lf 137454121795762) (lf 15436374118)) (node (lf 11879686309) (lf 69825364451415) (lf 1157564759124345056) (lf 16912449608))) (node (node (lf 756683911430455428) (lf 516127) (lf 57731273269289) (lf 3318163)) (node (lf 1319063) (lf 6241755205) (lf 132507192058063) (lf 10469269532)) (node (lf 99517413531813) (lf 118211661586583) (lf 2039929) (lf 123156577386536)) (node (lf 12819243183) (lf 140202833862815) (lf 3211543) (lf 136354475212896)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 1153045214564941984) (lf 3244331)) (node (lf 7674638256168252850312) (lf 811075) (lf 136905372803241) (lf 3441009)) (node (lf 990879889489084564) (lf 14966989007) (lf 141303419347121) (lf 10603749406)) (node (lf 1384489) (lf 16846151899) (lf 140754468946156) (lf 138550545711156))) (node (node (lf 11074183301) (lf 1396180759832051750) (lf 1062977070778040484) (lf 3408193)) (node (lf 1220755) (lf 98530627489893313900199942) (lf 62129722662989) (lf 3219847)) (node (lf 2214830097) (lf 53331750363153) (lf 1007699) (lf 1597475)) (node (lf 1433763) (lf 139103322218701) (lf 141304359002361) (lf 16912449603))) (node (node (lf 13356032135) (lf 483357) (lf 1071984270166769830) (lf 3293515)) (node (lf 5838725143) (lf 1695949) (lf 1957999) (lf 92368640737296)) (node (lf 811043) (lf 14161584277) (lf 8389566565) (lf 16107462768)) (node (lf 15906218125) (lf 52232641437727) (lf 3293443) (lf 126458199326806))) (node (node (lf 112710479093893) (lf 8523341855) (lf 66527500738633) (lf 3539297)) (node (lf 87970997764232) (lf 14027432133) (lf 140203773452495) (lf 10469531676)) (node (lf 125906229502117) (lf 118211594469526) (lf 2056315) (lf 15771959336)) (node (lf 11745419407) (lf 140202699579599) (lf 3293467) (lf 15772450916)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 1080961229026328744) (lf 1859683) (lf 3211569)) (node (lf 10134659219) (lf 1859779) (lf 1117024664621449384) (lf 3359091)) (node (lf 86440483642843358226989070) (lf 16040714439) (lf 9445818464107210014896) (lf 123155906297886)) (node (lf 10920940892388331929636) (lf 1810525) (lf 2089087) (lf 14362001475))) (node (node (lf 1105927) (lf 11437512784544167936022) (lf 1892455) (lf 3547567)) (node (lf 1286293) (lf 127007486173319) (lf 68726792429645) (lf 3441021)) (node (lf 10805829789) (lf 132506252353741) (lf 679987) (lf 1335368)) (node (lf 1925307) (lf 14832738461) (lf 141304358969569) (lf 14362001480))) (node (node (lf 40134925950981) (lf 1024053) (lf 66527500755045) (lf 3424599)) (node (lf 14429642899) (lf 1695939) (lf 69826572574799) (lf 117657408552976)) (node (lf 1859747) (lf 120960373522580) (lf 8121147479) (lf 16912769148)) (node (lf 3288719375) (lf 123710025195735) (lf 3449251) (lf 136353804124246))) (node (node (lf 9961593105864873598982) (lf 140200551866527) (lf 66528037642281) (lf 3539301)) (node (lf 120407194837147) (lf 15906480325) (lf 9372026984762365821102) (lf 123155772080156)) (node (lf 8412490009117514285188) (lf 8120885321) (lf 8255135803) (lf 139649252048936)) (node (lf 16040452239) (lf 9371954918371161194702) (lf 3227941) (lf 139653278580836))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 3288703017) (lf 6510223393) (lf 3408169)) (node (lf 1187857) (lf 516129) (lf 128108608659625) (lf 3539303)) (node (lf 981886983818403986) (lf 1695823) (lf 13577312605488510992432) (lf 136349911810076)) (node (lf 2751782919) (lf 6376104027) (lf 17114816699) (lf 123157382692916))) (node (node (lf 2483200005) (lf 12550840499) (lf 107598678076773038304280644) (lf 3359031)) (node (lf 12013756563) (lf 15369609413) (lf 1007723) (lf 3408249)) (node (lf 8191075032088930599054) (lf 8781650092566125265038) (lf 1007733) (lf 136350046027806)) (node (lf 11879653541) (lf 123709890977949) (lf 14093884494345342271550) (lf 15302418532))) (node (node (lf 9597689991) (lf 516155) (lf 128108608643271) (lf 3342663)) (node (lf 10537312389) (lf 5436416071) (lf 139104396091565) (lf 3441023)) (node (lf 15100813469) (lf 6107586579) (lf 1859795) (lf 15301640227)) (node (lf 368677) (lf 69825498701911) (lf 141303956250849) (lf 1925192))) (node (node (lf 9731907717) (lf 1564735) (lf 62129454243881) (lf 3293529)) (node (lf 118208171532423) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 138548129792016)) (node (lf 55528894275589) (lf 5839052823) (lf 7986798679) (lf 13087604776)) (node (lf 7449600047) (lf 123710025162911) (lf 3178765) (lf 15033262176)))) (node (node (node (node (lf 1335429) (lf 16913358972) (lf 1335429) (lf 1335429)) (lf 62125695639569) (lf 141302345375905) (lf 3522857)) (node (lf 114908697059465) (lf 565315) (lf 136905372803301) (lf 3342703)) (node (lf 6241394717) (lf 7449731143) (lf 141303419363565) (lf 10940039198)) (node (lf 127004935774343) (lf 16846135515) (lf 141304224768221) (lf 15772057652))) (node (node (lf 13221568645) (lf 11363716796102272647188) (lf 130307766132933) (lf 3506487)) (node (lf 29139004465157) (lf 1630279) (lf 2056427) (lf 3506553)) (node (lf 2214846493) (lf 62128917192781) (lf 974931) (lf 11275624488)) (node (lf 1433773) (lf 15101305037) (lf 1153061709118423230) (lf 16107044931))) (node (node (lf 13355835527) (lf 16845856923) (lf 1071984270166999238) (lf 3162443)) (node (lf 2080563219) (lf 99135754491495030974873608) (lf 8855504637150434525356) (lf 85771570872336)) (node (lf 303139) (lf 14698602707) (lf 8389599349) (lf 1925155)) (node (lf 15906250925) (lf 52232909938719) (lf 1157563659344281824) (lf 17046683720))) (node (node (lf 9887797121271134789636) (lf 1040447) (lf 66528037642341) (lf 3375457)) (node (lf 1237129) (lf 7315497029) (lf 140203907735759) (lf 10940022812)) (node (lf 125905692598437) (lf 122609976533143) (lf 1693419988264583272) (lf 125355600674856)) (node (lf 11879702671) (lf 140202699612375) (lf 3227927) (lf 138553498501216)))) (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 132503030833321) (lf 9445746397716005126304) (lf 3309867)) (node (lf 7674638256168252833928) (lf 1614019) (lf 1080992019110461608) (lf 3457393)) (node (lf 990878240020267148) (lf 16040730831) (lf 141303419314353) (lf 13087522846)) (node (lf 26940786663461) (lf 14967070875) (lf 140754468946140) (lf 139650057355316))) (node (node (lf 13221666949) (lf 1396180759832051734) (lf 1044961022799544484) (lf 3440961)) (node (lf 10537312403) (lf 98531217785703672605851654) (lf 62129722662957) (lf 3375485)) (node (lf 6509830173) (lf 62127843385361) (lf 1007667) (lf 1335363)) (node (lf 1532079) (lf 123709890863261) (lf 141304359002353) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 1024059) (lf 1071983720075411622) (lf 3342667)) (node (lf 5838659591) (lf 1679555) (lf 69826572574823) (lf 98965710602256)) (node (lf 1351843) (lf 14765670596) (lf 7852564533) (lf 16643981347)) (node (lf 1062946280693858444) (lf 69825364418591) (lf 3318163) (lf 14362173526))) (node (node (lf 918828891648401540) (lf 8523341883) (lf 66527500738601) (lf 3375461)) (node (lf 10404369013426366930962) (lf 14832771277) (lf 131407143362735) (lf 13087506460)) (node (lf 125906229436549) (lf 122060220711062) (lf 8523849851) (lf 131952670539816)) (node (lf 16040452263) (lf 122609976598687) (lf 3522847) (lf 131956697071716)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 6913040483) (lf 3375413)) (node (lf 10403094675) (lf 1613893) (lf 1925227) (lf 3391859)) (node (lf 86441664369572614550798350) (lf 13893165199) (lf 8892402629997261095088) (lf 125354929586206)) (node (lf 10920940888539839889416) (lf 68725987057693) (lf 14093884496544902529118) (lf 14362894422))) (node (node (lf 4764803079) (lf 1482921) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 12147925125) (lf 127008023044231) (lf 110016824868412175078228012) (lf 3473789)) (node (lf 123705863954589) (lf 123709085556881) (lf 111830139851395718072385586) (lf 14362001443)) (node (lf 1053944579064430754) (lf 16980353181) (lf 141304358904033) (lf 15033172040))) (node (node (lf 40134926016521) (lf 368669) (lf 57731273498697) (lf 3473751)) (node (lf 10671546503) (lf 1794255) (lf 69826572574767) (lf 123154966773776)) (node (lf 1351717) (lf 14765555860) (lf 991351) (lf 17046683683)) (node (lf 7449485359) (lf 140202833862875) (lf 3514795) (lf 138552827412566))) (node (node (lf 113809185431687) (lf 140200551768223) (lf 62129453998121) (lf 3359079)) (node (lf 120407060603027) (lf 13758931085) (lf 9372022478413690945710) (lf 125354795368476)) (node (lf 8412526037914533249156) (lf 8120967241) (lf 17114833147) (lf 12080144436)) (node (lf 1450033) (lf 9371954918371161129118) (lf 3309861) (lf 15772467302))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16108052592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703085) (lf 12986944728738600452128) (lf 3424553)) (node (lf 82209907429028706310520840) (lf 401441) (lf 136905372803303) (lf 3309933)) (node (lf 981886983952621714) (lf 5436465223) (lf 13577312605488242360368) (lf 138548935098396)) (node (lf 6912548903) (lf 6241869907) (lf 2072701) (lf 125356405981236))) (node (node (lf 4630683653) (lf 12148170899) (lf 107598678076773038304280612) (lf 3408183)) (node (lf 14161240211) (lf 13758931077) (lf 1941739) (lf 3424633)) (node (lf 8191210140627843104918) (lf 1712209) (lf 958563) (lf 138549069316126)) (node (lf 15637815465) (lf 16980353243) (lf 141304358887647) (lf 15435874371))) (node (node (lf 10134560903) (lf 12819325107) (lf 131407277777095) (lf 3375433)) (node (lf 12147990677) (lf 4899528713) (lf 139104127590605) (lf 3473791)) (node (lf 123705863938193) (lf 1761491) (lf 1859763) (lf 15302156388)) (node (lf 7315234853) (lf 69825498701903) (lf 1157564759124410608) (lf 16107044936))) (node (node (lf 11342520453) (lf 8523341883) (lf 66527500755017) (lf 3178845)) (node (lf 10134659209) (lf 6241787981) (lf 110621361574202983892762670) (lf 139647641436176)) (node (lf 88255274378863047984037892) (lf 52232641372183) (lf 974951) (lf 11274879016)) (node (lf 91277957943850287122137102) (lf 140202833862863) (lf 3211535) (lf 15772418144)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 7583703057) (lf 1153045214564942032) (lf 3162411)) (node (lf 7674566190327676371080) (lf 581699) (lf 132506789388457) (lf 3375473)) (node (lf 720662262378037388) (lf 7449862223) (lf 132507192074449) (lf 92369580261406)) (node (lf 127005338427527) (lf 14832853147) (lf 141304224653533) (lf 131953475846196))) (node (node (lf 11074117765) (lf 99517749035156) (lf 130307497435301) (lf 3522871)) (node (lf 10537312403) (lf 56630687899719) (lf 1941613) (lf 3539321)) (node (lf 2214846481) (lf 53331750395921) (lf 974899) (lf 12080021539)) (node (lf 1532077) (lf 16980386013) (lf 1153061708313116862) (lf 16643981379))) (node (node (lf 11208417415) (lf 1126004372998078618) (lf 1071984270166999206) (lf 3195211)) (node (lf 5838659603) (lf 876635) (lf 9298240007368015970476) (lf 86871082516496)) (node (lf 319523) (lf 14430134419) (lf 8121131109) (lf 1925283)) (node (lf 11611185293) (lf 69825364451359) (lf 3227907) (lf 123159664394326))) (node (node (lf 86321394720901) (lf 4228243487) (lf 62129454227529) (lf 3490145)) (node (lf 1319061) (lf 7315628109) (lf 140203907735727) (lf 92369446043676)) (node (lf 125906229469349) (lf 122060220809414) (lf 17249018089) (lf 126455112319016)) (node (lf 16040468655) (lf 122610245099679) (lf 3293463) (lf 139653010145376)))) (node (node (node (node (lf 1335443) (lf 139654083887216) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 1153045214564843680) (lf 3326251)) (node (lf 1543675923) (lf 1630403) (lf 1117020816129425576) (lf 3482023)) (node (lf 990879889489035404) (lf 14027448463) (lf 132506789224625) (lf 10603790366)) (node (lf 22542605918217) (lf 14698569883) (lf 139105000063196) (lf 589891))) (node (node (lf 13221798021) (lf 1396180759026647062) (lf 1062975421309026468) (lf 3473729)) (node (lf 12147925139) (lf 127008023109831) (lf 68727060930637) (lf 3391869)) (node (lf 6509830161) (lf 132506252353743) (lf 811091) (lf 1597603)) (node (lf 1925295) (lf 139103322218653) (lf 141304359002337) (lf 17046683715))) (node (node (lf 1122313) (lf 434221) (lf 1908841) (lf 3490125)) (node (lf 10256777031044682629126) (lf 1794253) (lf 62129856897103) (lf 9664225296)) (node (lf 1368227) (lf 14765670548) (lf 8523817079) (lf 16644333688)) (node (lf 3288719399) (lf 69825364353055) (lf 3326211) (lf 15772336214))) (node (node (lf 918828892453707908) (lf 8523341871) (lf 57731139051561) (lf 3391845)) (node (lf 87421711769747) (lf 15906513101) (lf 140203773255855) (lf 10469572636)) (node (lf 6641602578041397330052) (lf 6510272585) (lf 8523833435) (lf 136350717116456)) (node (lf 12819226767) (lf 140202699579551) (lf 3293473) (lf 136354743648356)))) (node (node (node (lf 1409359877) (lf 434227) (lf 15504023779) (lf 3391797)) (node (lf 12013707411) (lf 55530505183301) (lf 893035) (lf 3539315)) (node (lf 86441664369572614550765582) (lf 16040845519) (lf 9445818464107209818288) (lf 126454441230366)) (node (lf 10920940892388331929608) (lf 12839366271999406604316) (lf 14093884496544902529086) (lf 15033172035))) (node (node (lf 1543626759) (lf 2039989) (lf 108203214782563847118798886) (lf 3293509)) (node (lf 1220741) (lf 963883583311200390) (lf 139104396091621) (lf 3359103)) (node (lf 10805829777) (lf 132506252353681) (lf 2056419) (lf 14362632278)) (node (lf 1417261) (lf 9298167940976811278492) (lf 141304224751857) (lf 15301640264))) (node (node (lf 9740205138888510980100) (lf 1024045) (lf 57731273498665) (lf 3490135)) (node (lf 14429708439) (lf 1925327) (lf 69826438291535) (lf 15771762704)) (node (lf 55528357437477) (lf 1761367) (lf 8523800679) (lf 17046986878)) (node (lf 3154436111) (lf 123710025195679) (lf 3547567) (lf 139652339056726))) (node (node (lf 113810124955783) (lf 105015844126878) (lf 66527500509225) (lf 3408231)) (node (lf 837756402579759250) (lf 15906611405) (lf 1974385) (lf 126454307012636)) (node (lf 1368103) (lf 189124053745736) (lf 16980599003) (lf 13087703092)) (node (lf 3288719401) (lf 9371950412022486253726) (lf 3211559) (lf 131956831289446))))) (node (node (node (node (node (lf 1106053) (lf 16643981419) (lf 1106053) (lf 1106053)) (lf 3288670225) (lf 123710025212065) (lf 3457321)) (node (lf 82209907429036952849072136) (lf 175926021586976) (lf 132506789404841) (lf 3342701)) (node (lf 1286173) (lf 6376005711) (lf 13577312604388730732592) (lf 139648446742556)) (node (lf 6912598055) (lf 6376087579) (lf 8389501021) (lf 126455917625396))) (node (node (lf 4630814725) (lf 837768498751226002) (lf 107598678058756990325784612) (lf 3424567)) (node (lf 7748434236364146507923) (lf 15369543813) (lf 1958123) (lf 3449251)) (node (lf 8191210140627843072142) (lf 62127843434569) (lf 958515) (lf 139648580960286)) (node (lf 8560081976655523119240) (lf 14832853149) (lf 1153061709118554334) (lf 1925187))) (node (node (lf 11208302727) (lf 12819325083) (lf 128108608413863) (lf 3408201)) (node (lf 12147925125) (lf 44535120437257) (lf 139104127590573) (lf 3506559)) (node (lf 15100813457) (lf 1794259) (lf 1728691) (lf 15435874339)) (node (lf 892973) (lf 69825498701855) (lf 1157564759124410592) (lf 16643981384))) (node (node (lf 11342585993) (lf 516143) (lf 66527500754985) (lf 3211615)) (node (lf 1237141) (lf 7315529805) (lf 140203907735783) (lf 86871887822876)) (node (lf 88255274414894044026257412) (lf 103367511432038389123694614) (lf 974935) (lf 117659019165736)) (node (lf 11879702695) (lf 123710025097375) (lf 3490065) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 91882494582086001678942224) (lf 1013431976714698912) (lf 3195179)) (node (lf 7674638247921714299016) (lf 680003) (lf 136904835899561) (lf 3408241)) (node (lf 8117288054694580748428) (lf 14027448519) (lf 141303419347177) (lf 98966650126366)) (node (lf 783718705347707014) (lf 14967070931) (lf 1153060609606910172) (lf 136351522422836))) (node (node (lf 13221601413) (lf 1396149972701069334) (lf 1062977070778040516) (lf 3375425)) (node (lf 12147925139) (lf 56630687948871) (lf 68727060930661) (lf 3187075)) (node (lf 6509830175) (lf 62128917192777) (lf 1007715) (lf 12080930868)) (node (lf 1925293) (lf 15101304989) (lf 1148555359906676926) (lf 16644595832))) (node (node (lf 13355901063) (lf 483381) (lf 1044962122311188646) (lf 3244363)) (node (lf 2080563207) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 9663963152)) (node (lf 417827) (lf 14832787653) (lf 8121131061) (lf 16107044899)) (node (lf 15906218149) (lf 69825364418639) (lf 3252619) (lf 125358687682646))) (node (node (lf 112710479126669) (lf 8523341871) (lf 62129454227497) (lf 3514795)) (node (lf 1319049) (lf 100344827939109294114897932) (lf 132507191861423) (lf 98966515908636)) (node (lf 125905424130181) (lf 122060220809366) (lf 17181909224) (lf 11275165736)) (node (lf 12819226791) (lf 140202699612319) (lf 3244315) (lf 126459138850916)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 797232803100295312) (lf 1153045214430625952) (lf 3457327)) (node (lf 5570224147) (lf 1728707) (lf 1117024664621465768) (lf 3539313)) (node (lf 1302559) (lf 14966972615) (lf 9445818464107210014928) (lf 117658348077086)) (node (lf 10920688686960707141640) (lf 9224371956933029675162) (lf 140754468831452) (lf 1597512))) (node (node (lf 7231862348606289805445) (lf 1396180759831953430) (lf 1062977070777794724) (lf 3522881)) (node (lf 10537312389) (lf 118211393151111) (lf 68727060930605) (lf 3416479)) (node (lf 10625756950164884652048) (lf 123709085573265) (lf 811059) (lf 589859)) (node (lf 1532067) (lf 16980353229) (lf 141304358969585) (lf 17047249022))) (node (node (lf 40134925950983) (lf 434205) (lf 62129454243941) (lf 3359063)) (node (lf 10671546515) (lf 1925325) (lf 62129856897071) (lf 9664266256)) (node (lf 1466531) (lf 14094467220) (lf 8121147495) (lf 16912449571)) (node (lf 4228259887) (lf 105784551419033653416149022) (lf 3350935) (lf 131955757547606))) (node (node (lf 17043571204103) (lf 8523341855) (lf 66528037642313) (lf 3457381)) (node (lf 102815008792731) (lf 14832738501) (lf 8855513644349823500462) (lf 117658213859356)) (node (lf 8412526040113757855906) (lf 8120967255) (lf 8523833403) (lf 138549740404776)) (node (lf 16040583343) (lf 140202699514015) (lf 3178789) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 483379) (lf 8634112179769926238370) (lf 3473717)) (node (lf 10403111059) (lf 55530236715013) (lf 909419) (lf 3252619)) (node (lf 105014166282391) (lf 14966972559) (lf 9445818464106941382832) (lf 15771877406)) (node (lf 10920940892388331913224) (lf 15101305051) (lf 14093884496544902398014) (lf 15033983072))) (node (node (lf 2617434119) (lf 2039977) (lf 108203214755541699262988326) (lf 3342661)) (node (lf 1482901) (lf 1035941177349128326) (lf 132507057823949) (lf 3383707)) (node (lf 15100813471) (lf 1080978823360118928) (lf 2056403) (lf 15033172003)) (node (lf 401453) (lf 1826911) (lf 141304224751841) (lf 15435874376))) (node (node (lf 9731907719) (lf 1024029) (lf 66528037642343) (lf 3539287)) (node (lf 14429642887) (lf 1794243) (lf 69826438291503) (lf 131951059927056)) (node (lf 55528894308389) (lf 6376054855) (lf 8523800663) (lf 98967321215016)) (node (lf 7449468967) (lf 123710025162959) (lf 3383707) (lf 125359358771296))) (node (node (lf 927837190414786694) (lf 139650796044462) (lf 132506789404901) (lf 3424615)) (node (lf 981871590655615122) (lf 14832738445) (lf 62129856946225) (lf 15771861020)) (node (lf 3154452519) (lf 189124053827656) (lf 16980598971) (lf 12080185396)) (node (lf 3288719377) (lf 1843297) (lf 3227943) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x167a40ec3bb0e05 0x158413b881f8ae6 0x208e0e6810c9043 0x14ae29585310b3d) (w 0xf9c093804f0645 0x6cc0f481ed020a 0xc8e35b867483db 0xdb2298c2fb00e5)) (q (w 0x1afc32b467587e2 0x209635f86228caf 0x167235ac6b70d69 0x14fc2d3482789a6) (w 0x12f401982a89053 0x15f42c7835306aa 0x14cc119482b868e 0x1b0c315882d8b3e))) (q (q (w 0x196432e85d90bb6 0xf9c1ee82e28bb3 0xcc05980188bb7 0xd5232cc35306aa) (w 0x20c62c7882f8a7e 0x344419c21d0465 0x20de2bd858e906b 0x1af241cc0dd06dd)) (q (w 0x1ace359883b8d7e 0x20f606b80db0031 0x20da41fc6b50d1d 0x1e3c3c887930b62) (w 0x1e4425e87849083 0x106c21d48438f1a 0x1af435f86a0908b 0x212605f8354908f)))) (q (q (q (w 0x164a326c6b10c99 0x1afc335484b8af6 0x1a6429d484d8d7a 0x8f43ba46998bbe) (w 0x16c42b7484f8476 0x214e22f850490a3 0x186a42ac5250ad5 0x19bc3364857904a)) (q (w 0x21661f1836e8cdb 0x213c3af823f0f1d 0x216e2bd8590909f 0x5a40b687f10375) (w 0x9ac2cf416982a6 0x217635f862e82db 0x18ba42fc5b51095 0x218e1188861904a))) (q (q (w 0x8fc3764865850e 0x2fc37748678e06 0x7840ee823090d3 0x21ae311823083bb) (w 0x1a32436c21d0455 0x21c633d886f8d7e 0x165a439c0bf0f1d 0x174c2f64875897a)) (q (w 0x17b605f87928ba7 0xb3c30986690ca1 0x2d400c48778352 0x6a42eb861490f3) (w 0x21ee05c80f08c2b 0x20e243ec34506a9 0x2134410483987ea 0x4e4078484d880a))))) (q (q (q (q (w 0x17ae34f85ea90ff 0xd52434c0b910d1 0xee417148818776 0x1adc30e4883874e) (w 0x1d543d780188c3b 0x1d9411f87c68f5f 0x217642e86bc910b 0x4e438c4887850e)) (q (w 0x12b42cb48898286 0x223635386a49117 0xa1c2b5888f8c66 0x4fc1d684109123) (w 0x22560a180f09127 0xdca44bc2570de9 0x1afc33d489987c6 0x227611f87789137))) (q (q (w 0xe5a44fc5750b3d 0xec420648a18afa 0x184e30981a89147 0x1fa2452c3ad10bd) (w 0x1af2453c769047e 0x21be2ce86bd90de 0xb8a27dc31909f5 0x209a454c38905ee)) (q (w 0x62455c55d10ba 0x62456c0df01b2 0x37c06c870b0e26 0x20f438b470b81ba) (w 0x1c4e385873d0f36 0x1ae232cc8830cb1 0x31c43c46b98d4e 0x2f40588018818f)))) (q (q (q (w 0x15841048864907b 0x16f43ee87d704d6 0x3ac09348658b62 0x4bc36c87170122) (w 0x1f6a075c129026a 0x3ac432887984b2 0x1e0410e81ef03ce 0x8fc11e8767031e)) (q (w 0xc6c18783170ade 0x5f40aa8295057a 0xa9c1ab40eb80a2 0xa941c583bc90cb) (w 0x15241ab83550cb2 0x3641b488ad044e 0x19661ff829501ce 0xd52441c34506dd))) (q (q (w 0xdbc41e83571152 0x8f432c883d868a 0x63c0da81b3052a 0x22a60c8805102aa) (w 0xd54113858b0a91 0xd1441e80e701b2 0x63c0d981b5115b 0x22a40c88155047a)) (q (w 0x8c2454c051052a 0xad445448af84d6 0x22a6223844901d6 0x6cc41e88ad0cb1) (w 0x8f411f818f0ee2 0xad40288155052a 0x22a4223844901d6 0x18ca075c4470ade)))))) (q (q (q (q (q (w 0xfe232cc6050d4e 0x49c09083170726 0x15242c583548243 0xd9c2ee865e87f3) (w 0x8d41a0858b8c5a 0x39c06b822707f2 0x100438a81210192 0x5541ff82ab025e)) (q (w 0xdd41ae844902fa 0xa1c13587ca87f3 0x32409087268803 0x8c411a826904d6) (w 0x100431785df0c46 0xd740be83ff07f2 0x218c200412186ea 0x4843e5812904d6))) (q (q (w 0xdd40be83ff0b92 0xfe612c87c88243 0x8f41fc85b10241 0x63c0f781f10366) (w 0x15bc0288155047e 0x13f422380eb06ea 0x16f41fc41218412 0x7c409087c483e3)) (q (w 0x15bc4428567043a 0x3ac1ba84470ad2 0x3ac1ba823d0efe 0x4bc138828681d7) (w 0x7c62bd85a68243 0x100636186a70c4d 0x1732224c59f0462 0x189e00286110d3e)))) (q (q (q (w 0x10bc21981cf0999 0x18163538604907b 0x8c2431c2a71079 0x22a62b08885843a) (w 0x9fa456c15f084d 0x9fe0938123048e 0x19722eac5d70ba9 0x57c0cc45d78cde)) (q (w 0x9ac454465d88de 0x57c23a84269153 0x147c0e585169163 0x20d62b388348397) (w 0x22ce28b81cb099d 0x1245ac5830375 0x21aa2e6c5cf0b9a 0xbac2c445cf8bbe))) (q (q (w 0xcc619886d28bbf 0x18b2305c5dd0c15 0x21ae118862d8bba 0x6a22eec5dd0c41) (w 0x18440d446218c4e 0x189e29b82308c23 0xb3a45bc4750fe5 0x1a54349464f8c9e)) (q (w 0x1fdc2d887f88d27 0x16c42db88129173 0x206c2de88149177 0x150411648bb9176) (w 0x1976104865c917b 0x89a457c561115d 0x1b408a40a38146 0x23062638430917f))))) (q (q (q (q (w 0x181a461c5330b3d 0x12ac45a46078d2a 0x159c1348236916b 0x231e2bd85a8918b) (w 0x8be11b852d045d 0xd5211bc21d0469 0xa9c21948c98732 0xaf614a82bc9197)) (q (w 0xd6a07ac0f50221 0x18c04648cd854e 0x234635f8600919f 0x8fc3bb48d38c46) (w 0x235e134888491ab 0x152246cc4af0b11 0x199a46dc24b0492 0x233a326c2cf0c9a))) (q (q (w 0x2184117466780da 0x111c2b748dd850e 0x237e12c881a888f 0x111c07587ed0b7e) (w 0xc5c187840e91c3 0x8f43c948e3875e 0x1e0a470c8e111cb 0x16c411e87eb04b2)) (q (w 0x111c47085b901d6 0x23861a28356888f 0x188e31186bf0ce5 0x1afe1e982710b3d) (w 0x239e11585370849 0x166a437c86f0a05 0x1af428248e989a6 0x23ae35386c28d7b)))) (q (q (q (w 0x23b6240841d089d 0xdc2477c3df06d9 0xc6427c48f1868a 0x137426f887691e7) (w 0x14d629a843e89bb 0x2082063c295018d 0x14e41b348f587a6 0x8e6314865b0472)) (q (w 0x8e247bc52f0875 0x8e613b80d107a6 0x19fa47cc4ad0b21 0x176c38748eb91d6) (w 0x1a022edc77d0f16 0xcd420a46818d2a 0xcd41ef841491f7 0x19ee468867a91fb))) (q (q (w 0xd5a33bc6950ced 0x1ae435248d18056 0x93607b824c8d4b 0x109a35cc3ad0b2d) (w 0x119c3df48ff8536 0x12f42c8490188fa 0x24162c8880a9207 0xd5a483c049089d)) (q (w 0x20fc2834909817e 0x14f42d4483f8b12 0x24361a289089217 0x20fa2eac5d50009) (w 0xf841b9490f8ae6 0x107423f844e9223 0x1afe2af86be9227 0x10f248ac3250829))))))) (q (q (q (q (q (q (w 0xf841b749178836 0x1b1c2eb83669233 0x246e26985028baf 0x1b7e10482070dbd) (w 0x141a31bc6390c6d 0xb408a491d8666 0x248620d843e923f 0x15c42ca4923855a)) (q (w 0x248e2b18922924b 0xd5233fc6a70cfd 0xefc20846a7875a 0x24a620e844a924f) (w 0x16722f9c6390be5 0x13b445a46398ae6 0x1bf2276c5ad0b56 0x1bd2495c80104be))) (q (q (w 0x1f12496c7c904be 0x1c92497c47d08f2 0x7340bc493181a2 0xbc2984933805a) (w 0x24ce0a989328a63 0x13da113c157044d 0xa5415f44f7894e 0x107e14c841e857f)) (q (w 0x63a154c2930551 0x129c27c418f82aa 0x132e25284ca89f3 0x133a266c4a50999) (w 0x54c0bc44cf894a 0x5d60a9817482f3 0x5da0bdc15302f5 0x129c27d417782a6)))) (q (q (q (w 0x28e12480a289f7 0x12ea124c4a711e5 0x5340c444bb893a 0xac614682b08313) (w 0x138a159c28d0565 0xa2c15044e3893e 0x139624f84e48543 0x592270c49f09c1)) (q (w 0x52c0b341658296 0x21b62a7886c82cf 0x248a333c1410ccd 0x157441348f388b6) (w 0x24d62aa859e9247 0x22c20b6c56102d9 0x34446248b18aa6 0x8e62b08238918b))) (q (q (w 0x20aa2ecc5610bb1 0x1584224482b85be 0x137624f84dc8893 0x120f5c1eb03d9) (w 0x18340d440058ba2 0x6a630781a883db 0xb3a0f2c61703c9 0x194416745d18c96)) (q (w 0xb3e32982ce8c1b 0x14ea177c65505dd 0x1a7429d460f8d36 0x183e35b860e8a77) (w 0x179a0f2c69503c9 0x19bc17745e78cde 0x7b635781ec85df 0x6a22e8c6af0ba1))))) (q (q (q (q (w 0x1a7c2fc41a98d62 0x17fe34f85fe8bf3 0x198230bc69f0c75 0x19a42f0463b8d3e) (w 0x17c633485f08bc3 0x18f22fac6690be9 0x19a4320463d8cd2 0x192e33486628c83)) (q (w 0x1832002c6690009 0x1ea400c460d8cd2 0xb6616c80188ca3 0x6214bc2970031) (w 0x1cc400c42938526 0xa2614480188ca7 0x6214ac2950031 0xb4c00c42998532))) (q (q (w 0xb7e16f801885a7 0x6232ac7630031 0x1e5c00c46618f46 0x19a63d980188cc7) (w 0x62337c7b70031 0x1e7c00c46958f36 0x1a763be80188d37 0xb8a00cc6f30031)) (q (w 0x1cd41714017802e 0x3600682e28d3f 0x1a7a009c01305c5 0x1d3432842e38e9a) (w 0x107e0ac841e8ca3 0x194a051c1570145 0x1ccc14441498292 0xa660ac82988513)))) (q (q (q (w 0x1982329c72b0ca9 0x1ce433146558e8a 0x198e3ac86688cc3 0x1a52334c75d0cdd) (w 0x1d0434d466f8e7a 0x1a6e397869c8d2b 0x20aa00cc6eb0031 0x3c0f5469d85aa)) (q (w 0x1a7e0af88e683d7 0x1abe009800d052d 0x1ac61a4882909d6 0x1aba35bc15f0851) (w 0x129426086b107ca 0xd544188349068e 0x9c444846af875a 0x95c12c87048d63))) (q (q (w 0x11f423987bc8de7 0x4c00b87ae8e63 0x8ca39ac809001a 0x4a3a6c26901a2) (w 0x164a3b1c3db07ca 0x1e5e1aa877d8a7e 0x9dc41a479b875a 0x2c405e86528f3f)) (q (w 0x834257891c8f47 0x1dfc15687868f53 0xf441e5860c8f67 0x1e3426987868797) (w 0x1f2c23887f88f6f 0x11ac23b87bc9057 0x96412f86ee9123 0x152c2a687f691cf)))))) (q (q (q (q (q (w 0x24de19a840c923b 0xd24149493987ca 0x1c5249dc35b1092 0x153c3c2493d84d2) (w 0x11c43c2493f8a9a 0x11c43e449418efe 0xeec2cb49438fee 0x10942978588928b)) (q (w 0x251e2a883230d6a 0x10f24a4c57b0b55 0x252e20d84d3030a 0x245a44fc3c1113d) (w 0x88c126494d830a 0x5340a58198849b 0x183434284ba929f 0x254611082328d0b))) (q (q (w 0x254e23c846f0fe9 0x1cd24aac3f51291 0x1540cf495787d6 0x256e0c2843e92b3) (w 0x257613b83c70b45 0xd524a5c5611295 0x164a4afc3bb018a 0xfb439a496185fa)) (q (w 0x8c24b1c36f07e6 0x4c33449658a66 0x10ea4b3c80f001a 0x20b24b4c41b09a6) (w 0x19ac316882d9076 0x12bc211466b8ce2 0xa443d087b10ce3 0xbc154496b8516)))) (q (q (q (w 0x31408a835905f6 0x25b62518588818b 0x16724b7c3f306e5 0x7544b281d703b6) (w 0x175431f496583ae 0x16cc0f845d58542 0x128625084248c7f 0x25b24b8c537087d)) (q (w 0x52c0cd496d893a 0x10421f4973829a 0x76c0ea891692eb 0x25e633b86a892ef) (w 0x8c24bac03f12e9 0x139c28f497b84c6 0x25fe20d842292fb 0x164a08dc0f30235))) (q (q (w 0x24d24c0c22d0a82 0x24824c1c2650aee 0x12b42c749218aae 0x128624e84a0930b) (w 0x46a4c3c0350525 0x8c0cd411b83b2 0x5c009865483b3 0x155c48b4655801a)) (q (w 0x261e0a989869313 0x262e15583bf06e5 0x1672136c26d050d 0xbdc1de498d8aee) (w 0x13ac0f8498f86ae 0x264e34584e09323 0x80e0fe82030c25 0x5c00680130cdd))))) (q (q (q (q (w 0x19640ce49958faa 0x14a42d04659850e 0xa1c42e85a18b46 0x265e47585a08b47) (w 0x2532416c8251059 0x19ec0ce49998aca 0x267629f83529337 0x10fa4cfc3b70e69)) (q (w 0x106c22e894d0616 0xdca4a6c1850aca 0xaa24d0c0c90556 0x268e1aa835705ee) (w 0x206a05ac009016a 0x16424d2c725078e 0xaa2261c1bb0986 0xd5c17b89a7801a))) (q (q (w 0x18b434149a986aa 0xf141e0860c9357 0xf162e786008783 0x173e407801712cd) (w 0x15ba4b3c5610b39 0x26be2db89ad890a 0x1c424d8c5b70add 0x10fa4d9c7b507ea)) (q (w 0x106c2b281851336 0x16c442d499b88ba 0x22de23d88b6936b 0x141a4dbc5b11291) (w 0xaec1b849b9895e 0x26f62b2895a9377 0x19aa416c5611059 0x9ac416466b8ac2)))) (q (q (q (w 0x112c0f9818e905b 0x12a420f41f3889e 0x20b43178286937f 0x61446e49c184d6) (w 0x19624e2c2691387 0x7dc27b49c7830a 0x25864b089b483ef 0xa1a4e4c0c9045d)) (q (w 0xa5a455c5731156 0x15cc2cd49cb869a 0x273e27588b2939b 0x274626083b7106d) (w 0x274e1e382710b45 0xaa20ffc1ff04d9 0x61c118426d85f2 0x10ea4eac56504ce))) (q (q (w 0x1cd2184c309060a 0xfac1b649d785e2 0x111e223844c93b3 0xafa4edc5990896) (w 0x277e22289dd8632 0x13c18b836b0579 0x34e069818886d7 0x49409181f500fd)) (q (w 0x7d630786c0824b 0x21ba4f0c4f70b51 0x24d2437c4af0ae6 0x17042c749e3877e) (w 0x279e1d6835a93cb 0x169a4f4c4bd0b1d 0x12415f49eb93be 0x216606e885893db)))))))) (q (q (q (q (q (q (q (w 0xafa483c047120d 0x27be1b8836f062e 0x134c2d049f1869a 0x27d623b877293e7) (w 0x3ae22580eb0899 0x27de240841d085d 0x27e6240841d01d5 0x19c2474c55d11d1)) (q (w 0xd4a338c41b0aa2 0x23ac2ce49fb868a 0x5340a7823093fb 0x280641286a093ff) (w 0x1ed2501c41d0a91 0xcc1aa4a0584d6 0x16e4502403386a6 0x17641b34a058822))) (q (q (w 0xa22504c3d3140f 0x282e01983550136 0x1042506c38d072a 0xf4c2eb4a0f81da) (w 0xa3c14680d111ea 0x4fc20845d78ace 0xdec3ca4a118b7e 0x15ac4bc84229427)) (q (w 0xa2c2a6846b12f3 0x1e72235c4af0522 0x139c2d34a159426 0x20e61a28838942f) (w 0x452505c3451415 0x4fc07f4a1980e2 0xa345044a1b8286 0x1e52504c0d1051e)))) (q (q (q (w 0x287e3cc8a1d86f2 0xf942d64a0b9416 0x288e1d687b09443 0x289600b800d0511) (w 0x97c3784a27866a 0xeb4514c3af0f62 0x1e62505ca151416 0x152c5114a2b86f2)) (q (w 0xa44146895a9447 0x289e19c8a2692b7 0xca516c3bb0b29 0xa242df83ad0efa) (w 0x28c61ba8794945f 0xeec43e8a338f32 0x95c3bd4a35817a 0xa2405e8987045a))) (q (q (w 0xd5c1a28a32946f 0x2f451a86f1146e 0x28be1448a2f0f3a 0x22b6148828b1159) (w 0x15ec34c85610f69 0x1a66148828f0ae2 0x2dc08a802901e1 0x282c51787ac8053)) (q (w 0x28bc11e80a2945f 0x1052051ca0b0f5a 0x177433c4a2f866e 0xdc251bc22b146b) (w 0x1e7251cc36f062e 0x28e400b4a3b875a 0x28f604f80a50f4e 0x28f41db809b10f9))))) (q (q (q (q (w 0xd545188a3a947b 0x28f43cc809b014a 0x28ee1db887c8137 0x1e7251ec3bb10f9) (w 0x180c0cf4a3f9462 0x283404d80a29483 0xd5417b83568137 0x263e4c783548147)) (q (w 0x8f4506c2590ef5 0x26c522c7b11487 0x19d204dca0b0f5a 0x8f43bd4a0b856a) (w 0x1594234895a948f 0x292e10382869493 0x5b2513c7a7144d 0xd1442c4a4d8ae6))) (q (q (w 0x29462308794949f 0x10ea529c5b90add 0x134c4918a5591d6 0x25aa52bc291051a) (w 0x23a252cc7a10aa2 0xa4414684d314aa 0x12042b74a558ae6 0x2456094891494b7)) (q (w 0x4a41928399081d 0x1aec14385070b12 0xc8c33b86370d1e 0x1544257896b0cf2) (w 0x15ba35dc7b10f42 0xeac1ad496b8b86 0x22b40af8a3694bb 0x28de1a2836c915b)))) (q (q (q (w 0x297e1b6804f06dd 0x236c1c983f50209 0x2986007834514be 0x26cc2458a550f55) (w 0x3fc46d8117137e 0x4c05180b90206 0xe4c15d82b70f4a 0xd1452f8371077e)) (q (w 0x3c3d387b101be 0x236a4d9c4550136 0xd4c08182a3083e 0x4c51d83b70172) (w 0x37c1b882bb056e 0xd1452f8393001e 0x107e3d3809b1366 0x38c46dc2b706e5))) (q (q (w 0xed41d880ff0026 0x4bc14349b3801e 0xd1452f49bf84d2 0x9ac4cb843a94c7) (w 0x16c43d587b509a6 0xa44146856f0b7a 0x16f452887aa94cb 0x29461df8a650ade)) (q (w 0x1ec2532c26b14ad 0x26c5318a4314a2 0xc7427c4a43883e 0x2946227844b031a) (w 0x150c533c0df06e1 0x25ac5284a698576 0x113c026891106e6 0x13447849118576)))))) (q (q (q (q (q (w 0x1e9415d8a69089e 0x107e04d841f1486 0x1e943da8a6914c1 0x26c20f85650ac2) (w 0x290e2648174883f 0x1e74528c5bf1489 0xeec0814a319462 0xe3417e84cb035a)) (q (w 0x19cc34c85930b22 0x1d843d085531162 0xa2c2b784890902 0x1ec2530c21d0522) (w 0x8f43bd8a6104b2 0x26b43d54a6189fa 0x3c518879514c2 0x28c620f87990136))) (q (q (w 0x1eac2b9846114c9 0x16fc2e187b50f62 0x8fc2494a618b72 0x4c26286b894cb) (w 0x1c4450883e70726 0x1a0c316823501a2 0x123c3b0818512b6 0x159c53087a714ca)) (q (w 0xeb411e877b043a 0x1e943d584610f3a 0x1e942b38a610ade 0x10ac2b74a118f3a) (w 0xaa2534c83113ce 0x20c44f384bd0982 0x12442b74a6b875a 0x154c456876114db)))) (q (q (q (w 0x2a43bd87a108b6 0xeb4508887514d6 0x159c3ce8a61000e 0x1e9411e877b043a) (w 0xc4419c801290eb 0x22b620884170726 0x3c50d80db024d 0x40c1f3807d048e)) (q (w 0xeac1d7801301fe 0x1e7400787a7071a 0x1ed42308a549423 0x22b41df83e90f56) (w 0x159c3d3813f0822 0x92c12389e094ab 0xc4408283fd0366 0x104420b88ad0726))) (q (q (w 0x13b43da424b801e 0x6b412385d7067e 0xb541c980fd081a 0x286c0a1814705b6) (w 0x295412587110e66 0x298443a87b11422 0x1e742b3800f0f4e 0x16aa07ec7990f4a)) (q (w 0x22ba0fbc5a703ee 0x14cc125c6830c5a 0x26c07e879489db 0x28ca07eca31083e) (w 0x220207ec0fd083e 0x175e1a2841f8172 0x1cce07e8a130f59 0x21d61ca838d06a9))))) (q (q (q (q (w 0x3f44f0ca1d0f59 0xe4c1f180fe9423 0x284e29f8a5e81ff 0x3fa456c5c11159) (w 0x214a518c00f0bae 0x134c106843b10e2 0xcec3d587b50daa 0x103c45685b5064a)) (q (w 0x286c4d980130822 0x3c14887a7051a 0xaec3d28465056e 0x214e06f83730f2a) (w 0x9ac49185230ad5 0x95c37848718ab6 0x212420f877b115b 0x28c44298395071a))) (q (q (w 0x156c04d8a110f32 0x1ccc3ce80fd0f5a 0x297c4f0879890a7 0x28aa1c9c393072a) (w 0xebc1aa439581be 0x3fc4f0c0b91367 0x103a508c34506e6 0xeac3d580ff0672)) (q (w 0x4c2328a570172 0x12415b87a501e2 0x15cc1358a110576 0x1e641a289190f6a) (w 0x286c2ad87a706f2 0xe4c3ca8395001e 0x3f43d688530f62 0x26e399879d0136)))) (q (q (q (w 0x3f64248345143d 0x212207fc013144d 0xde43cc8393868a 0x1cce350856a872b) (w 0xd3405348539136 0x284606c80af044a 0xd5250dc3e10819 0x4c5124a278692)) (q (w 0xcd43d380fe944b 0x28963d38a2481ff 0xe7c51288fd143d 0x214e5118852943f) (w 0xd1451282b506d9 0x1e541bc8799073e 0x101c429895b0f4a 0x1e843b084730ab6))) (q (q (w 0x287c2e08a28880f 0x8ec07e83ab080e 0x214e06f88da880f 0x2894153828907be) (w 0xe7c1d5890d1422 0x1e5446dc3790f32 0x3f604d80fd080e 0xe52203c1d10999)) (q (w 0x236c1ca495b875a 0x156c04d846b0f42 0x1eac3ca895b0f62 0xf7c51240fd81fa) (w 0x22c092439587b2 0x48c0788043062a 0xebc13086f08117 0xa22092c3ad0f62))))))) (q (q (q (q (q (q (w 0xdcc06f80d90066 0x1e541bc8799068a 0x22b2144c311061e 0x1e641ef840f0286) (w 0x1e54092828906f2 0x162c3cf42898ef6 0x7d4410431581a2 0x156c148828f0ae6)) (q (w 0x1a8434c859483eb 0x153c10e855b0ad6 0x1e84148c471051f 0x1e541a982f90546) (w 0x1ed451281f50f62 0xf8c1f083d90e22 0xefc50e8799068a 0x1dec092854f043a))) (q (q (w 0x163a0fac0fd0512 0xbc417a83530a7e 0x28941a388a088d7 0x283234cc46b0b17) (w 0x115421746f181fa 0x13141a98543051e 0xbe4148428f8546 0x1e641a283530f2a)) (q (w 0x49414787a1143a 0x7d437887b10b16 0x1dec092809b0512 0x8244e040fd81fa) (w 0x50c1d78416824b 0x1eb411e877b115a 0x9ac11941f581fa 0x8fc3d64289843a)))) (q (q (q (w 0xccc282428f81fa 0xe7c1cb4291841a 0x1eb452881f4872f 0xd2c52f41f581fa) (w 0xd1c4248a0c8b17 0x114c3d246f1873e 0x226c0ce8a4902fa 0xb2c32486450c16)) (q (w 0x1b5423d820b00b6 0xc4c18787ab0f2a 0x1bc451280ff066e 0x7d4192828b051a) (w 0x1e944768a588de3 0x226c0ce8a4902fa 0x191c322860b0646 0x82c02d82cb0c92))) (q (q (w 0x1eac3ca86d508f6 0x289407f8337061e 0x1614192828b051a 0x14f42a183968f3f) (w 0x7d43cf809b0de2 0x164a1cbc0fd0f5a 0x5f43d284530a7a 0x182c44d819d1492)) (q (w 0x16c16586490c8a 0x1eac3ca86d50416 0x3fc19b8313061e 0xc94145828d144a) (w 0xb6c34c40ff8b7e 0x15bc22a83ad01fe 0x1ec42df81f50136 0x26e07e87ad072e))))) (q (q (q (q (w 0x1ed438882771411 0x28942b383db07ba 0x26c1ca83110f32 0x170c536409b83ea) (w 0x26c147876081ff 0x82e179846a8137 0x27dc1058a590f61 0xc8c44d8a490f4a)) (q (w 0x16c16586470c8a 0xa34147876108f6 0xc9407e87ad0516 0x1eac3ca82f505e2) (w 0x26c19d86d50672 0x11b435d428b83ea 0x29843d289f70f42 0x28142b08573041a))) (q (q (w 0x102c20487b50f62 0x1b5414585b90b7e 0xbd419d87950f56 0x26c17982f10672) (w 0x26e07e87ad03ea 0x82428240fd947e 0x1e642eb88ac83eb 0x3f65238a4501fa)) (q (w 0x1462145c0b910f9 0x64424a428f89de 0x1eb404d8a148597 0x2f4432409b81fa) (w 0xe5615f836c81fb 0xdba1cbc0c90469 0x77c27144098696 0x11ae1a289188817)))) (q (q (q (w 0xd4a322c3ab06a5 0x16d441b4647875a 0x264234cc3ad0c93 0x7340ba46bb87ca) (w 0x29e07d80a68dab 0x16ec1688335139d 0x93613c824c81f7 0xdcc1b782bb1395)) (q (w 0x1bc601a817484f3 0x148629385210465 0x1ff2081c2470205 0x2762123c46508ee) (w 0x40c09147118696 0xb6c1fb89490207 0x7e419084f68247 0xc1618282b28ec3))) (q (q (w 0x1e5645788d3129d 0x82421f867b129d 0x122c3a3874f055a 0x5440a684550902) (w 0x1d1e1ba87368cf7 0xefc1e188830e75 0x53c0a6826b0892 0x8243ca479f8ae6)) (q (w 0x15409480f08f2b 0x181c3178197050e 0x22bc1358629104a 0x53411f87290412) (w 0x2a40cbc14b029e 0x1e7c3ab85bd0e9e 0x1e8612c872c8f3f 0x16c43d2c757047a)))))) (q (q (q (q (q (w 0x1d6a3cfc79f0eb6 0x170c2dc874f032e 0x65e054879f0e7e 0x1e923cfc23d0e59) (w 0x1cec3a3873f0b7e 0x4bc092474781ba 0x1d6c39f874f078e 0x1d5c2d885bf0b7a)) (q (w 0x1c2411f872904b2 0x65c3cf80c90e8e 0x65e156843e824b 0x1cda3a3c3790e6d) (w 0x1d1c3a9479f86f6 0xcf40a380908e8f 0x1eae46988ae8f4b 0x1ec623c8209129d))) (q (q (w 0x1ca43dac47d0e6d 0x21961d68392906f 0x1ec2450ca010ad5 0x16d43a7875b0f56) (w 0x1eae0a7814d0b82 0x1d6c38483e91125 0x180441288af118a 0x522449c14f029a)) (q (w 0xe240068013002e 0x105420b831f05fe 0x51c19e87a50126 0x1540fd82070d9e) (w 0x1ec44b9894f0e9e 0x1ed43d5874b1126 0x8f411d87530e52 0x1cfa049c8650e76)))) (q (q (q (w 0x8f43a980930f3e 0xbfe25685948127 0x1cfc3cf823d0ea5 0x1d6c3ca874e8d9f) (w 0x53c0a685b10b7a 0x1e564cb843c8e9f 0x1cea3cfc23d0e8d 0x1b3e367879f149e)) (q (w 0x1e7e1a283af1091 0x1a842b5823b106d 0x1c2413489ff104a 0x1d4c2a5855b0d9e) (w 0x24e0498757047a 0xaf2367c55b0ad5 0x1eae22687538632 0x15aa3d0c0930f41))) (q (q (w 0x74426547b188f2 0x19ec39b47b58602 0x1cde2df856e8cf7 0x8aa41bc7a10eae) (w 0x1894224861d0a46 0x53c0a688af04d6 0x494049872d0296 0x15bc2d8875b0786)) (q (w 0x20dc39f87a10eae 0x253a33dc67b024b 0x18b430589ff0502 0x8fc394812508aa) (w 0x1d3c29f85908e7f 0x1e843ab823f0e52 0x1cfc33c8425095a 0x49422a814b02a2))))) (q (q (q (q (w 0x1646049872d0aa6 0x22a407681230eb5 0x11543a780930e5a 0x53c0a682350192) (w 0x8d4068870900fa 0x52430d8013104a 0x2c41db83a50456 0xd5c1a980a9017a)) (q (w 0x109c14d8591083e 0x53c0a6873f0cf2 0x1ca40a8814b0e96 0x11543d08757047e) (w 0x24c3968553024a 0x48c33d87428247 0x48e3a3823f0e52 0x1ba2092c311082d))) (q (q (w 0x159c091414984ae 0x52e1cc828a8247 0x24c396841f0291 0x24e091873b068a) (w 0x24e04987a10ead 0x48e0a3833d0829 0xaa20a4c3450d4d 0xc04203414d85f6)) (q (w 0x5462dd8938829f 0x2622145c4591241 0xe9434e440788b2 0x186e2b0895c8b23) (w 0x25a233dc4631295 0x159c3a6469d88ae 0x1ade2a986b68dd3 0x27c2384c46d0f51)))) (q (q (q (w 0x15ec4b04729801e 0x7fe09681fe8e5b 0x7aa07dc2dd01f5 0x16ec35741eb85b6) (w 0x1cee05f893a8d5f 0x2592342c49d0d09 0x4bc4e9473f8ac2 0x1d1e22f88708e87)) (q (w 0x1ac234fc5530d3d 0x11744cc46b18aaa 0x1a762ae869c8e97 0x1cb205ac3490169) (w 0x11cc3f7472d8b62 0x15743ca474d88ce 0x57c2a984268e9f 0x1ed408a47578836))) (q (q (w 0x2544ba86208eb7 0x66411581d70486 0x182c2ee8885046a 0x6142b2821d0c5a) (w 0x6fc0cc42438126 0x90e0c2860b0486 0x25dc0f183c50331 0x1d2c0c2856508ba)) (q (w 0x25d404a800483c7 0x8ac2138235004a 0x180430e8323104a 0x26c10e85530c06) (w 0x11740af85650836 0x8aa1e2c093030a 0x8742ee8243003a 0xbac15042438136))))))))) (q (q (q (q (q (q (q (q (w 0x109c21280210582 0xf140cd82430cf2 0x10fc2a986130c7a 0x106c2b2818508ba) (w 0x127c0af821d03c6 0x14ea0f1c0930e96 0xa821a1c5790686 0xa86175864f0c2e)) (q (w 0x78c15083430ba9 0x109416082eb0382 0x154c1218679084e 0x1d2c24f894d0136) (w 0x10fc0cd803b0332 0x106c2b2818508ba 0x12cc271403b8126 0x24c344849f0c22))) (q (q (w 0x58e0b1822a8383 0x412150c5b503e1 0x44c08a80090276 0x164a089c93302f2) (w 0x165a160c57d0752 0x28d4213434385f2 0x10f21e2c5530456 0x76c0eb84e38c4e)) (q (w 0x15642b187fe83af 0x15e63f886548a77 0x19a22eac3e10245 0x1f1230bc0df01b2) (w 0x188644887f308e2 0x189e2ad85670fb1 0x1f3431ec3790f75 0xddc1bd87b88c9f)))) (q (q (q (w 0x49609284108cab 0x16523cac5b103e1 0xecc20947a1876a 0xc8c34f47a98672) (w 0x8c401f80d48f6b 0x1441b948378466 0x1241b94871809a 0x211c2b54893808a)) (q (w 0x1af635e85a0908f 0x109417584b310ed 0x166a175c093084e 0x21da2cdc5750792) (w 0x22b604983c9079e 0x236e19d83370019 0x1372490c5bd0add 0x24c2e644dd8126))) (q (q (w 0x1604980048b9b 0x1852309c0930c25 0x24c30846158126 0x7b604981ec8c23) (w 0x21da0d4c0930351 0x24c10148778126 0x80e29688c28127 0x1bf2296c5d70e01)) (q (w 0xe241fd48c38bae 0xd541b883171273 0xdd43e3493b9106 0x13842e686889297) (w 0x73c0e4851a89c3 0x184c2f7811a8393 0x1af208dc0050b9a 0xcbc28245ef865e))))) (q (q (q (q (w 0x3400986948d13 0x10f24a7c7e5002e 0xbdc1a1495b8a6e 0xd0e0af822a85ef) (w 0x25762aa85571005 0xe724b0c1d10229 0xdca1cec5d10cca 0x113a2e8c279057e)) (q (w 0x1f0a332c18b0576 0x25a6404896586f6 0x11324b9c0490579 0x144225497588fe) (w 0x12a42538977889a 0x264645082329313 0x265e40483790f85 0x209a4ccc1851109))) (q (q (w 0xdec4a748278ae6 0xb5e17082dd05ae 0xb8653183450729 0x6724e0c4b710ed) (w 0x71c0f149cb830a 0x20942ae899904e6 0xc8c21286011136 0x117420d815f0c06)) (q (w 0x16224e9c199139f 0x28b437f49d98ae6 0x1bc421749f19016 0x12940d786f18862) (w 0xa9c21a49ff8952 0x281609586b09403 0xebc407854d0dfe 0x11fc20b85d50fe2)))) (q (q (q (w 0x8640a385130a2a 0x7ec0da81af042e 0x216438f81a508aa 0xdec3ea87e5068a) (w 0x11322eac7c306f2 0x129c2ea81a18342 0x11344c4818f0952 0x12a40da84a70baa)) (q (w 0x12240d045d59012 0x6862ea84a9094e 0x1f942e1833d0a2d 0x85c10c848501d6) (w 0x129c0d785d50342 0x68625484a5036a 0x6d43f881690861 0x5a625484a50372))) (q (q (w 0x175641d82030461 0x216635686a10c5a 0x12ac12c825713e1 0xd143234989894a) (w 0xeb41a2803293e3 0xc244ea88769413 0x14bc2ba82e7038e 0x246c282898d0a66)) (q (w 0x126c22f84d31246 0x1fec2ab81fb0f4e 0x20ec44d88250342 0xf842d7430984d6) (w 0x8ba506c4a70956 0x71c212436586ca 0x26243c541c78386 0x185250ac23b1313)))))) (q (q (q (q (q (w 0x27fa50ec24f04aa 0x154c4e94a1f847a 0x274e22e818502be 0x288e4e9823d0f15) (w 0x1fec3b88a1f0fe2 0x287e50a81fb0342 0x15740c28971115d 0x1a8444d86ad0c5a)) (q (w 0x1f0c4e582c5144b 0x15ac356860b03f6 0x145c2e0880b0a96 0x129c2528217067a) (w 0x1f940da81af0432 0x1fec2ae877108ce 0x287c4048a150342 0xb1650f880912ca))) (q (q (w 0x129c19e85bb0a2d 0xb1440782d7094a 0x6bc50a82170432 0x1f5216bc7c3036a) (w 0x6d413e83f506ea 0x26c44044a1f8372 0x864162880f05ae 0xb160da81af142a)) (q (w 0x12ac2d38a1f0b51 0x15aa16bc7c3094e 0x69410c4a158a9a 0x287e28981af036a) (w 0x184216bc2c505ae 0x287c1624a298bf2 0x25c64b88230943f 0x16a42d383e904f9)))) (q (q (q (w 0x12ac16b87e5143e 0xb5e0dc81b5094e 0x6843fd81fb1445 0x1fc43b882d7101e) (w 0x6d40d782190916 0x69616281a5058a 0x220c1f187e512d2 0x149c2918448835f)) (q (w 0xefc10cc8590ad6 0x6be06e81ae92d3 0x1dc41df818510b1 0x144c28a8215082a) (w 0x4b43f288050dba 0xa1c09083090252 0x1a8435486370d26 0x157416281fb0d5a))) (q (q (w 0x203c13581a10ff6 0xc260d2880905ae 0x614402848d0ee1 0x209441d88af0e8e) (w 0x1bfc09582870c5e 0x1e2c3f8834512be 0x152c2a7854d1016 0x7ec184856b0a4e)) (q (w 0x1fec2ae82c508aa 0xb5c407826b0342 0x1c7a0d0c1a51012 0x24120d0c1a1035e) (w 0x6be25284ab04b2 0xb161b889ed01e1 0x6843ea81a5132d 0x216431683648343))))) (q (q (q (q (w 0x9ac2ae86ad144a 0x9f450641a5830a 0x6e641c81b9036a 0x21da16bc6150d15) (w 0x274c3f8430989ae 0x1dc44ff878b0412 0x16c4407823f047a 0x3ac3fd85bd100a)) (q (w 0x129c2b785bf0fca 0x9643c543658952 0xd961b2880b047a 0x1b1428182811245) (w 0x12bc44d86810d1a 0xef2140c57309a6 0x144e1a983570172 0x145625984b110ed))) (q (q (w 0x1e2a36ec3290a0d 0xd942b6823d035e 0xd9613589c6835f 0x1dc2025c04b057d) (w 0x14049416982d2 0x1bfe132898c8127 0x17323c5c1df0c29 0x207a3f8c6110306)) (q (w 0x24162a58555108e 0x324119821b0a91 0x12a425583451106 0x12a60d788090ab6) (w 0x141a255c1a90bf9 0xb9428045fd85ca 0x1a8c35a84b50b12 0x6224afc6a90d26)))) (q (q (q (w 0x99430941898956 0x23dc491426584de 0x23de0d789968957 0x202c47b88650fa9) (w 0x12d42fe85889017 0x1e9c24d8253115a 0x1ad412e86a90d26 0x15cc2ce84db0d46)) (q (w 0x152c2b586a11076 0x126e0d788090aaa 0x13fc2c483990821 0x166427e85c50936) (w 0x167435186b50b0a 0x15ac350883b0ae6 0x6bc40485550a96 0x11fc05a449b877e))) (q (q (w 0xcf4031851b0ca2 0x2fc078804300fe 0x129416e81b5094e 0x4fc0da827f0342) (w 0x60c00d84e08087 0x8bc328822102fe 0x32406b80db0466 0x1e9c0d287fb0086)) (q (w 0xefc356862d0b32 0x20142b9859d061a 0x23d438f813f0936 0x15ac350883b149a) (w 0x6bc40485550a96 0x1dc2021c80b04d6 0x12a2021c0430476 0x1f5452683bf04d6))))))) (q (q (q (q (q (q (w 0x18b4350883b0086 0x15542a5856b0d5a 0x262440581af1012 0x30c46640438fca) (w 0x6860be822e80ff 0x203c47b81b90fa9 0x5a2021c7e50086 0x6bc404847d08e2)) (q (w 0x262402187c308aa 0x5a6297843c8087 0x6bc40489650085 0x6be0c180048087) (w 0x66a0dac55b1429 0x6e60af841b0486 0x184a121c1351495 0x141216ec60d02ba))) (q (q (w 0x2522183c30d060e 0x834283449b8b6a 0x129e10f8612894b 0x12a6157818110ed) (w 0x67a0ecc01d03b1 0x24a200ec01d0046 0x12ea011c47f09ce 0x78403c44bb85da)) (q (w 0x1386299858883c3 0x13fe09383210b5d 0x1b522c4c13f0dcd 0x139c4ba402d805a) (w 0x61422045fd883a 0x1e0c2e0878c8ca3 0x1c7e29e842e8dab 0x25423b8c47f085d)))) (q (q (q (w 0x10743b840cd819a 0x6ee02181ba8ee3 0x20f23d3c04310c5 0x10c45947c38086) (w 0x36021800c8fab 0x5a009c0430025 0x10c3b140178086 0x130e02184c28ec7)) (q (w 0x269a3f2c0431351 0x10c46d47fb8086 0x20160e281668087 0x141a404c00d0d35) (w 0x5c331480b8412 0x20260098808901f 0x5c329483d802e 0x106c2124863801a))) (q (q (w 0x1f40818126915b 0x4c407407d81b6 0x9543094103801a 0x97c376480f849e) (w 0x236e20d84269167 0x162644485890df1 0x222609c813d0d95 0x222437381410d99)) (q (w 0x2b405b86948d9b 0x84410981ba9113 0xfbc1fb894e91ef 0x254626b850287df) (w 0x1b2e0a181470d95 0x1a6a431c01310c5 0xf9c41e49658132 0x12f438f497587ba))))) (q (q (q (q (w 0x113a38fc9e9091a 0x11323d5c4890f56 0x53c01b42498492 0x16c44254437886e) (w 0x5ae0b588c09313 0x263606b80db0f5d 0x265e19b833b0e69 0x9360dd88b50499)) (q (w 0x1cd24d3c33d082d 0x1843d749a987ce 0x27b62e089e893a7 0x27fe25e848d0861) (w 0x283621882f90999 0x26d250fc6370d2d 0x10f2265c72d0996 0x2702511c4d7030e))) (q (q (w 0x35c34d49c1896a 0xe8c1d980169457 0x28ce50f82869463 0x16ba51ac62d0a41) (w 0x13c415044f589ea 0xf6c1f28734947f 0xe8c5188808948b 0x28c6156869c9013)) (q (w 0x16ba523c35f11d1 0x19a2093c1270ec2 0x245a3b0c0db01ae 0x17d4309491793fa) (w 0x292619a87348beb 0x43a528c339082d 0x9540b240f981f2 0x9c44f9410f8456)))) (q (q (q (w 0x54c4ff875082cb 0x295644d803a93ff 0x13cc18e832104fd 0x19cc3058a5484ff) (w 0x106c0af84250cf2 0xc744a44a55843a 0x7ca2d4c57b0b52 0x222c34f49498ea6)) (q (w 0x222e49988bc8d3f 0x204245ec0d10e45 0x113a236c7f508da 0x24bc3b24933809a) (w 0x29662b8844894af 0x1982530c249089d 0x29ae00b800d0026 0x172456c45d1159))) (q (q (w 0x1c0ba405d826a 0x13de27b88c694db 0x2212537c005101d 0x99c0bf865d11a6) (w 0x163c29e86f091a7 0x266420089f294e3 0xb9e173868494e7 0x13da342c143082d)) (q (w 0x15c42c944f78b52 0x249e0a1892694eb 0x105c20a83b112e9 0xc2253bc13f0b7e) (w 0x2dc45f430989aa 0x29e602b819c917f 0x1aea227c2b9089d 0x11743ab46bb8b6a)))))) (q (q (q (q (q (w 0x166e2af859a8eaf 0x27624e6c5551399 0x159c06649d98a96 0xa262b08288819b) (w 0x1ec24ffc15913fd 0x154c0b147b18a96 0x246e22f891a82c7 0xa024e5c4671395)) (q (w 0x1574413428188ae 0x26662b28998904f 0x2362328c5650ca1 0x159451148d98aa2) (w 0x21662b088589447 0x9fa03ec00f00f9 0x12744e0427f89e2 0x127624e85149383))) (q (q (w 0x75a184c49f0611 0x117452a41d7830e 0xee0af803a8a2b 0x29ca146c28d0951) (w 0x128417544a98ac2 0x12862a989ce85d7 0x3d203ec2db00f9 0x15940eb40f5815a)) (q (w 0x14562a9851483af 0x1d3c364853710d5 0x1ff23a7c4d313e6 0x147a435c47b08d2) (w 0xf4c0b249cf89de 0x15f41d0859294ab 0x20d42008a5494e7 0xf744d4440184d6)))) (q (q (q (w 0x29ee4d5843e9353 0x118c0cc4a7d8462 0xb5e16b84e494ff 0x19fc14483630d39) (w 0xd8e36486c30c5a 0xd8421d89ab0511 0x115c1b189f306be 0xd8e135841b09a6)) (q (w 0x234c32e81af101d 0x139641285d4835f 0x13d22eac2fb0229 0x3c213dc3f704f6) (w 0x13c44ed44f580c6 0x44a540c41d0902 0x165c4c0857f039e 0x44e1da85930582))) (q (q (w 0x1d6c08a888b0f41 0x44e08985c1076a 0x25c2160c49d0845 0x197c32d862d0d02) (w 0x197e0b489228cb7 0x1d923d0c5bd1359 0x11643b6488b8e62 0x1daa3a6c74d0ed6)) (q (w 0x222e398888b08e2 0x25c649789f514ad 0xe861d083dd0821 0x26063fc84591005) (w 0x27d623884590f7d 0x27d43de84650fdd 0x28ae06d8a2a93eb 0x1efa52bc0c90511))))) (q (q (q (q (w 0x1a7a541c7c508be 0x1ed234fc61d0646 0xedc43147b58c3a 0xdd43c14a85874a) (w 0x2cc1a48880950f 0xc6018835a9513 0x10d2545c2a71196 0x267a21ac4c50546)) (q (w 0x784043499f874a 0x10740b788ca810f 0x94412d861283c3 0xa7419482ee951b) (w 0x154c1a1429d8962 0x494105883c85df 0xa2406988a88687 0xcfc02182a881a7))) (q (q (w 0x2202547c2f1061e 0xa4a3bec3bb0efa 0x2a461718013002e 0xd62549c2a70546) (w 0x343fd8017052e 0x1e6a54ac2e30026 0x11bc3de4a978b7e 0x2a4a45bc8b70f8a)) (q (w 0xedc41e4a99868e 0xac0464a9b874a 0x17fc0694a9d805e 0xc7c20740d38c22) (w 0xa9c0218a95119e 0xd1c1ad82a5005e 0x834368404386aa 0x1b7c3b9420d8412)))) (q (q (q (w 0xc84029420d841a 0x1a52029c2b908a6 0x622ffc0b1017a 0x1944e94a9f84ae) (w 0x2a8612b86f893a7 0xb8c14b82930c8d 0xce4009800d002e 0xeb420b81250b22)) (q (w 0x18544c942e38b82 0x2a8e15486469327 0x105c2c9820b0a7e 0x16fc05e80ed0902) (w 0x2a9654b8737075a 0x23b402f804d01e1 0x25843ad82b900e6 0xbec5168695129e))) (q (q (w 0xd6c43a853f005e 0x44408a841f1512 0x95c37c80b90776 0x20742c94aa78f42) (w 0x2ac01d481d84ae 0x1874303868105de 0x2ae10e86250c52 0x9f2554c3470a91)) (q (w 0xd4a555c1ab035a 0x163e2c7803304da 0x182c2ee81d905dd 0x57c28a88ad0cf2) (w 0x61410e855308ba 0x2a4a33cc8f903b3 0x1c7e4f4871f0afa 0xd6447cc29b0d6d)))))))) (q (q (q (q (q (q (q (w 0x1ae42c9853f095a 0xc8c1d6869f0152 0x285a34fc6a306b3 0x51c17149e987b6) (w 0x2abe1bc87ca955b 0x1e6a479c18511e5 0xa7c2134ab1817e 0x253a0b0c47502c2)) (q (w 0x6ea14fc3a5076e 0x15fc0b588f7051e 0x5ae24684bd0a7a 0x164441884c11529) (w 0x29ac4e887ca851f 0x2aba213c3790b22 0x2a8a2bfc3ad02a2 0x1c7a47bc3ad0066))) (q (q (w 0x17fc1aa416b82d6 0xae615c84528e3f 0x2a0a0c6c4f3031a 0x3b420b4247848e) (w 0x29ae2d4894e89e7 0x191a541c53f11ed 0xc543864a958a7e 0xc562b385150ef2)) (q (w 0x61447986810471 0xc543af870f0f26 0x7643bf4315855a 0x1bf218ac3150eca) (w 0xc543c3851584ae 0x9b4206801b077e 0xd0419a86bb095a 0x1a9c147883113ce)))) (q (q (q (w 0xb8c09f814301da 0x1bea147c7a1075a 0xb8c0a1831584ae 0x2a0a551c23d0f0a) (w 0x2ace1d685930416 0x29a255ac48b0e6d 0x10ac54a4a69875a 0x1cdc1d686b90b26)) (q (w 0x1f1423187be952b 0x11843b6486b90d6 0x21ae43587730eca 0x6e251fc3e5147d) (w 0x18f20dcc60b030a 0x7f4143463d86ee 0x99e546826703fb 0x15344568193080d))) (q (q (w 0x7f613781fc8327 0xc8c48d84d30325 0x1a4c350889b0d46 0x15c44c241938d52) (w 0x101e4ce859284df 0x20ec474826f1235 0x9be35486930d42 0x246c256849714e1)) (q (w 0xbaa456c5690872 0x134c20d81810b36 0xeec3ad8a2c85d7 0x135415788448eb7) (w 0x16840ef80d2855f 0x23a611d877e81a7 0x8600f80210851 0x10a640184650f95))))) (q (q (q (q (w 0x26163c384650efd 0x1da43ef81b90f05 0x1dfa0dcc7e30fc2 0x1d7c3c3878511e6) (w 0x1d9434f87bc933b 0x6e44ce83790b82 0x15ac35686a11136 0x1d341bb8559127e)) (q (w 0x18f42e08ab08373 0xde43bf41b98372 0x12f42e086b88d3f 0x6e631e81b90d73) (w 0x1afa3a6c3790ec9 0xde43df46bf94ea 0x93c17587ca933b 0x19740af884b055e))) (q (q (w 0xde43e2877f0f7a 0x1ab430583ad0136 0x20ec44d86a30646 0x156449f856b0d42) (w 0x18f40dc89710e9a 0xb9a157c63d1562 0x7d42cd83cf037a 0x134c13788ad1236)) (q (w 0x20ec349885f0f96 0x153c2b586a10d52 0x1d943e2877f0412 0x15642c2809b06f2) (w 0x6e421083ad12e2 0x18f455882af0c7a 0x166c37f828c837b 0x12cc258869d087a)))) (q (q (q (w 0x1a840c9889b1076 0x153420d84d30ad6 0x1f143e087bd0f96 0x25c42ac83790eca) (w 0x18f40de85b50372 0x10bc2a186468327 0x103c1f383dd1526 0x1c542568325027e)) (q (w 0x1a4c52a891b03ea 0xeb435086a91076 0x10ea137c4d30412 0x134c44d883b148e) (w 0x246a146c5250a46 0x14fc146868d05fe 0x15ac2a7877f1092 0x8241d6855904de))) (q (q (w 0xde43b287c50f96 0x25c40de85b50326 0x18f42b481b9092e 0x6e605c83548327) (w 0x109a0c9c1931339 0x9be2e081bd8afe 0x6f62e0826b0379 0x1afc2b58a350d91)) (q (w 0xf4c068882d0d42 0x4fc0de826f0e2a 0xeb42ac85c105c6 0x27cc3e241bd86f2) (w 0x18b441d828906c2 0x153c2b586ad0d42 0x9be13583790ab2 0xa361e980d11059)))))) (q (q (q (q (q (w 0x1f1434e835f13e5 0x15ac350889b1076 0x9ac1bc85590a9a 0x6f445287cb0f7a) (w 0x6f64fa83790c7a 0x27fc1d6816b13d9 0xca41e5416b89fa 0x18f44528aae855f)) (q (w 0x5ae2e0816a85cf 0x18f40b5826f05cd 0x1eea137c193037a 0xb9e123846502d6) (w 0xb9c137837911d1 0x26740c981bd06ee 0x1f7c23887ba8327 0xa6c17f86b6837b))) (q (q (w 0xeb435389e70a7e 0x2e444b426f8646 0x1ef43bf826f05cf 0x15ac35183790eca) (w 0xbae31e893f0ab2 0x34a17fc8a50c79 0x9ac12a83611306 0x1dfc3e582891152)) (q (w 0x10e417f83790f82 0x18b441d81910326 0x15642b586ad0d42 0x3c2069c2eb127e) (w 0xd411642eb920e 0xbfe4248547017e 0x279c17f826d0b29 0xeb4424853f017e)))) (q (q (q (w 0x1d6a069c63d01a6 0xde444b42ff8a7e 0x18f44a082e30286 0x222c11d80d30c42) (w 0x10b411640d381a6 0x28021b0c59506bf 0x15a4120417382e6 0x151c1b089e6884f)) (q (w 0x109c42480bf0a7e 0xd8631e83ad01a6 0xa5c549818b089d 0x1a9c4f38349068e) (w 0xb9c24181e1083a 0x18f41bc873911d2 0x34e1b0819301a6 0x34c0c5c94b0fd1))) (q (q (w 0x1d9433c877e8327 0x64a173c7bf0f7a 0x9ac25443618ade 0x1dfc3e587c50786) (w 0x109e3df87bb0eca 0x1e0c3f683630fcd 0x109c1ba87e10fbe 0xd840c585b10b7a)) (q (w 0x1da21b0c0d30ace 0xdd43bf436386ea 0x1f8433c87de884f 0x2a1c2bd85bd06ea) (w 0x16f42bd82e706c6 0x113e1b084950926 0x61447989ab1151 0xdd43f087df0fda))))) (q (q (q (q (w 0xd8e2278a8706c6 0x87413583c314b1 0x1dfc3e582e7030a 0xd8c3df87bb0eca) (w 0x125424985bd089e 0xa3c3b542e786c2 0xd862e080d30eea 0xd64103805b1481)) (q (w 0x17043fa86e102be 0xd641478aa286b3 0xb8c0a3836108d2 0xff21acc5c101a6) (w 0x14fc09f88f705a2 0x29cc2c9840d082e 0x7d21b0c3ad1566 0x1a340cf8757058e))) (q (q (w 0x19f444d860b0646 0x134c1048a310d06 0x1dd440c881102be 0x22941b085bf0fea) (w 0xd6443580d306ba 0xa3c24942c785ce 0x1fbc147c5bf0e6e 0xb9c06982c70ffe)) (q (w 0x1f1c14787bc858f 0xb1e17380d3058e 0xb1c3c7828f0f09 0x64a147c0d305ce) (w 0xa3a163c28f047a 0x1672147c2c71562 0x12cc3068265124a 0x166c1948327095a)))) (q (q (q (w 0x1a3436281f50a06 0x134c518889b0d02 0x21ac40888190412 0x1fd43ba853b0ffe) (w 0x16d43d688070f8e 0xeb414785bf0b82 0x2062132c0d3058e 0x1e840c9428f84d6)) (q (w 0x2e43be42c784ca 0x95c1ba86f485cf 0x95c3804327884e 0x8f417383268653) (w 0x95c3c143278326 0xc9c17386f9047a 0xa3431742e78326 0x4a42c48287064f))) (q (q (w 0x1e0c1358257154e 0x16c43f68265047a 0x1da416387e70412 0x1f2a1acc19305ce) (w 0xdd41ac436386ea 0x1af420185a287fb 0x15b407584d104d6 0x16c43e583c3116e)) (q (w 0x107c2a187c50412 0xff43b2877f112e 0xb1c1738359047a 0x9920c9c19304ca) (w 0x1e3a163c193154a 0xd84558857b103a 0x34c163819306ba 0x1cec4c682ea85cf))))))) (q (q (q (q (q (q (w 0x4c439186e10086 0x4a408987030256 0x21242a180bf0eaa 0x241c39d4113875a) (w 0xbae42485430056 0x7cc1df8a8f081d 0x3c406480db105a 0xa34391813f05d6)) (q (w 0xd1c08982870c5e 0x212414789e70a86 0x1d541d68265017e 0x8242da88190932) (w 0x1dd417385c11022 0x44e0c980d3058e 0x11d413786250511 0x1c0a132c0c90f8e))) (q (q (w 0xbae05c828f84ae 0x2562132c0d304ca 0xbac13780f10c06 0x34c3e3847504ca) (w 0xa3a132c15f0412 0x44c3c782650286 0x17042da88111032 0xb1c3fa877505ce)) (q (w 0x167a089c0d30326 0x15aa0c9c57704e6 0xc3c51b42658d4a 0x9ce274892884df) (w 0x1e42173c4270f01 0x8f41acc6ef04be 0xff60bf87f086c3 0xd82201c39f06a9)))) (q (q (q (w 0x11ec344444f8de6 0x9d40c38916892b 0x1440c744998ac2 0x202a254c44d0896) (w 0xc6428e44b3943e 0x1f6423987ce8a07 0x4c15f453b8ece 0xf7c5174577861e)) (q (w 0x138629384e08aff 0xdcc1b8838f07f5 0x13c415a844a871f 0x126e1f0849a8b37) (w 0x180e20e84810895 0x14601180510bf9 0xdba306ca930c89 0x19f629f857113c6))) (q (q (w 0x66417281c310ed 0xdb2172c2090a0e 0x26b2341c295052e 0x11f433046a58b86) (w 0x2234290856a8d6f 0x14863178633104a 0x20f2219c4810865 0x1e0235ec3f107d6)) (q (w 0x120415446bf81a6 0x45434d82fb120e 0x2e4014835b01e2 0xd242a188e7075e) (w 0x1ce612c87588dff 0x4411e82590d35 0x1caa3bec0150016 0x175c375472b847e))))) (q (q (q (q (w 0x2c11e869b04ae 0x1df43ac80150022 0x26644d588f28dd7 0x1eb61ba87408efb) (w 0x1cf411f82c70e71 0x8f434d84210dd6 0x1d5400a800b0022 0x15bc2e187ac8fe3)) (q (w 0x4400580150cc2 0x1cf43f887450916 0x1d523d6c7550dd6 0x1b2432f47f1847e) (w 0x118c314862d0d02 0x1fc432981851332 0x8f434d84d304d6 0x1d4400a800b0022))) (q (q (w 0x1bac39e85630f5a 0xdd41f7465f8eaa 0x13dc21a88a504fa 0x9643ac85b10f2a) (w 0x1984156844109a2 0x181c340865d0e8a 0x5640a989990c52 0x158c21c81b70362)) (q (w 0x197c33486eb0e7a 0x6143aa823d0d36 0x44005801508c6 0x13da0dbc7ad0ea2) (w 0x6dc13187390b62 0x19a421c87ad0362 0x1d5411e869b0cbe 0x1cac008800b002a)))) (q (q (q (w 0x443d541b78eaa 0x92213ec15902aa 0xb1c24088ed10a2 0x1d2413e82590eb2) (w 0x8f434d87ad036e 0x5543aa86eb0e7a 0x2c00a81b102b2 0x211c2ce41558022)) (q (w 0x5662a585730aaa 0x97c39788690459 0x6c60a9815704b2 0x19820dbc64d07ad) (w 0x44005801506f2 0x175c54f415582aa 0x5400581b10eb2 0x2c00a866f0022))) (q (q (w 0x2fc116400b8022 0x54c0ab800b0e5e 0xe6446c400b82aa 0x5618782be8023) (w 0xd6a0a9ca330d11 0xe7c2084155875e 0x26420d8c3d902af 0x926064821d04ee)) (q (w 0x56213ec0dd1131 0xd5a163c45f09a6 0xa54149837101ce 0xd4a1ebc00b052e) (w 0xa5c4844435875e 0x2652220c00b0526 0x198a22fc3d706ea 0x10d4323801904c2)))))) (q (q (q (q (q (w 0x1a6c00582970526 0x117c4a740198882 0xb7c16982d90032 0x1f200cc6610016) (w 0x297a03ec3e7027e 0xf6452f42d387be 0x10d62c08aa885bf 0x2732220c5b514e5)) (q (w 0xa6222fc30709b2 0xdbc52f80d901fa 0x8741e240fd8a86 0x1aa442a843e8533) (w 0x13de30086071136 0x1fb21b1c3630fb9 0xdd43ee456386ea 0x9ce15a82728c8f))) (q (q (w 0xc2326c8e51031 0x12fc2174031806a 0xd141b1465d8916 0xd8e05e803506ae) (w 0x95c40d89450e0d 0x8a40ba81cf04b2 0x19861048a7e8cbf 0xeec05c81390229)) (q (w 0x235c39382570e0e 0x118c0cc8601104a 0x159440a85c90412 0x22ea337c779030a) (w 0xffc33784fd04b2 0x25cc1f684088cdf 0x241c13f81f31526 0x22ea375c41d01de)))) (q (q (q (w 0x2e427e870704c2 0x98613f80f109f2 0x4e4395c2570e0d 0x27e42b686eb04c2) (w 0x82423d815284c3 0x9a412c88bb0dd7 0x1d841304739825e 0x13443e587390e4e)) (q (w 0x19bc40189f913ee 0x6ac0e781cd0cbe 0x8a40ad817b02ea 0x197a0bdc3630ef2) (w 0x1fb42df83ad0062 0x8fc40c88df02f6 0x1f720bdc64d1032 0x19943bc4261955e))) (q (q (w 0x1154214847d083a 0x21943c943638f96 0x10a62a5854f1036 0xf6454986450b9d) (w 0x19a22e7c34507be 0x11f41b1877902de 0x10a436743638f96 0x220a214c37b0fda)) (q (w 0xdec3f680d90b9e 0x1f2a1b1c7cb06c6 0xd8e0bd83630852 0x10541cf83ab0aed) (w 0x1a8c1b144298822 0x2a42f6886d0c3a 0xdba1b1c17b02b6 0xd5c01a86170b9e))))) (q (q (q (q (w 0x1f2a1b1c34506c6 0xd8c3f6817b06f6 0xe2418b8a9286c7 0xc5e1a2827906e2) (w 0x15de225831d06d9 0x173e18c831d06e5 0x32322c93303e5 0x23ba326c3b9074e)) (q (w 0xe7c006465f856a 0x17b2337c0310756 0xd1420147398452 0xd41a289a28807) (w 0x1d261b185ed0e8b 0x56c401841b0531 0x1d14054829b0ff2 0x19a214cc74906c6))) (q (q (w 0xd141b882bb0162 0x1d244c082988e93 0x5ec1b18745006a 0x72214cc0350c2e) (w 0x21b20e4c1ab09f6 0x17740ad85ed0152 0x1534415856b0d5a 0xd5c0bd83630ff2)) (q (w 0x294214cc299068a 0x156c14c43638756 0x27c086429982f6 0xa6413044fb8132) (w 0x4e407a417b82f6 0x6541cb80f084c3 0xf64204419580aa 0xe5e20e84328533)))) (q (q (q (w 0x206a219c3a706a9 0x96412b8707083e 0x8f43a4c7930e8b 0xdec3ee8819068a) (w 0x24823a8c7cb06ea 0x2e40aa47618916 0x1074223860282ab 0x1eae4118174888f)) (q (w 0xd9a3d6c2691069 0x8e432d86810a6a 0x157c3bb818508d2 0x8e615680d107a6) (w 0x25f229ac12d1495 0x3641b847f18b76 0xb4416d83bc903b 0x20ae23b877e9047))) (q (q (w 0xe2418882f31079 0x215605c88e6906b 0xd6c178868511cd 0xf9441e83ab10aa) (w 0x53242ac3470b72 0x1b2c0aa81150086 0x97c47386d310d2 0x1dfc36286930e12)) (q (w 0x1ad4008414d8f0a 0x15cc52686c1029a 0xefc3c288550f26 0x5361518a5c8023) (w 0xcd4360c39f1079 0xd8c4ba84150822 0x29dc1d0834290ab 0xd0e09f85bf075a)))))))))) (q (q (q (q (w 0xe862e1813f10a9 0xebc0a689750821 0x1e4409f88e70172 0xebc47343438686) (w 0x94c514816690ab 0x138400f81c313aa 0x182c35a819d0332 0x202c34b868f0c5a)) (q (w 0x70e23181850412 0x7b4511853713a9 0x66400f81670bee 0x18b4305889b033a) (w 0x61410486970d1a 0xcdc41e44e188c6 0xf4117468f8676 0x214096828300f2))) (q (q (w 0x182441285e70112 0x59c03581990c02 0x14dc0cb80d4807b 0x1594118822f0a6a) (w 0xa0c043406b830a 0x179c31a806b04d2 0x182430388251136 0x67400180010c02)) (q (w 0x1a3c369805b007a 0x17a42f185f70efe 0xe040d481ed0bca 0x7d418484d509ae) (w 0x1e243bd825309c2 0x118c0c282090842 0x70c25a84b7064a 0x41c2108789064a)))) (w 0xca5b0f0e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2854834344703088455843563823737121993465954345),(2,1823994134176776196),(5,163),(6,119860593524869),(8,5050884559977485620506470919315508),(9,119860593524871),(10,126457864577158),(11,119860593524883),(12,9798992004),(14,10920940892388331790341),(16,107598678076773038303551493),(17,1148550411634647238),(20,990879889489051781),(22,98967322140813),(24,14765301893),(25,14765670533),(29,886454532439467931273647169540),(33,8302025713058183258245),(37,126457663250575),(40,1148550411634647175),(41,69823804943402543954854023),(46,79792683087193140900184068),(62,1013423726283423879),(63,125908846616709),(69,67103094448298091678449812),(73,262463237744567271133242507268),(77,67),(81,14094540948),(83,66196437058138960729112723),(85,11474338740137854574621),(90,15302303891),(98,8412706204990445977757),(99,896315842521899142),(102,170430141284371),(105,16979533911),(117,9187550532977523703905),(122,990879889623326867),(124,66499000473372251483439244),(125,77078319244940828349309135),(126,125909316911319),(127,136905372737705),(129,1135026966690889852),(135,6247705149970195509013553187291140),(137,139103523110999),(141,1753254225954763819422961832527388271059811970501207703556),(144,1441221706256875551),(145,1153054010859307153),(146,1153045214430617760),(147,5172633491494854327299237135769750),(164,139103322169492),(165,14429691997),(166,125909182554260),(167,138554573168781),(168,1148550411231920335),(169,279807698175895001061283725344),(170,15101100189),(171,1153045214564933792),(172,4686036011203483729982),(176,107598678045244540498288645),(177,11363649242107861958661),(178,14093884491596093440031),(179,10773348927599370608644),(180,108203399286036679835312166),(181,1139543212245655721),(182,210015244730462),(185,1062975421308903557),(186,810742502202318980),(187,1026919682631073957),(188,1026915284316102788),(189,17047003262),(196,262474118076930293647676858374),(197,136354475212887),(198,1040455772629491847),(199,95668787273862),(201,1720444884563509307),(202,767571186850488053669044723721),(208,170435509993494),(210,13909417045911195541545),(212,1769972931565568044),(215,49183829448181607333806186410901913604),(216,1153045214363574432),(218,206716307046501),(219,2150173131189928875084353894891550),(220,14765670557),(221,102266259734690),(222,1026943868463816800),(224,980486596373007170792585642030),(227,13134604255219359170605),(228,628946386297930153534623686821),(229,9445818464106941382829),(235,13209264929842041069615),(236,486445391383273513),(238,1396180759026720783),(240,1044962122512277637),(241,108202661339683947062591529),(242,128452426897000134244352014),(245,557135889458790364289495687303),(246,1751958533056086060),(248,1153061709319880926),(249,8560329705973257404550),(250,13577312605488242360361),(251,77380661420845722727334094),(254,1441221702901375008),(255,175925014814737),(257,1720444882952634419),(261,140754468610253),(262,131952670801969),(268,38387859416312250951516198),(275,102266662445202),(279,170428463366166),(283,1396180759227973654),(284,5111583206361390863820424969961503),(289,1441205211233591313),(291,131956831363177),(292,373896279723601161868227813407),(293,197370860421158),(294,77075699505508196780597405),(304,120956950651027),(306,1715937986401435752),(307,14906410421714944262173),(310,130307430326404),(311,122060220801231),(313,8892375605650516533455),(316,8523395679379461947524),(317,1148555357825917087),(318,123709488152735),(319,8818584112557280452758),(320,13245334270803194994789),(324,170432825565206),(325,13208413748962578186278),(326,227057674674207),(327,136349911810101),(328,13577312605488242302993),(329,887298196832829572),(330,896305396087570564),(331,950348591616016516),(332,123709756727446),(334,129661463572743782413180940),(335,1139533865859792992),(336,1148557009174143198),(340,125358017388676),(343,8214655695967844510660144619077663),(344,12027664488512367419398),(345,12027736546106405347334),(348,8781690634858375987335),(350,117661570228358),(351,126457663250566),(352,3969690555134157295794631275832247299990831150),(354,69521167673662054836912276),(355,4686036011203685048382),(357,1117020816129425449),(359,15053020595190753755202),(361,1013428127752904839),(363,311994441502579288907440308268),(364,932334193106534532),(366,17614319690372888063741565640026431525),(367,1013430327111729287),(368,126458737123534),(369,139104395993248),(370,275397331539769149254122847556426798613338083262013478),(371,117659824562228),(373,136349442048053),(375,11363649242107862130708),(379,140754468577477),(383,76473413554717400140849300),(386,12027736547755672788998),(387,13577312602189103489072),(394,125354795368501),(395,571997517307447887335921991812),(401,3416421),(403,176480139796511),(404,131951865233461),(408,6641476438213530296372),(417,77380439965332996344766516),(428,138550545973300),(431,8744788123567038808212),(432,138555176484916),(433,1153054010859167904),(434,38387232159428960533610504),(437,14966907031),(455,76775054655261157344133270),(457,14765711541),(458,8486502191235264528518),(459,1121523316177797284),(462,262472305979671133941301526556),(464,9187564039924692017204),(480,122408425186410819356295234),(482,257522057164172478927826354196),(485,122407650373614628820762655),(491,118207298977924),(503,9408848406517640323168),(508,16912023605),(510,262463237744544753136515039236),(512,4685981958110806712351),(513,123709756727444),(515,140754468700356),(516,122060489285782),(517,13503584177088541343783),(527,16980263069),(531,98962556772404),(532,9445768917363543564448),(537,120410617389204),(538,140202900938930),(539,5111761501465224958596606862622853),(544,140204712927451),(547,9187550532977523728510),(548,4686022485557972975654),(551,16913473692),(559,7748791630851859145610763730280496),(565,140202833797270),(566,9150666049822886010953),(586,111225344864155832655675433),(588,38387896273771601955954735),(589,1148557008301646014),(590,279807395833728110513388732462),(592,10957937993567776972841),(594,13577312604388730732561),(595,1819512526996881452),(596,8781695141208057561256),(597,63477898215840277688793395428265082942),(601,11843318661460032880681),(605,13429788191944442880044),(609,77380587633869974691758242),(613,9408979025202901713068),(614,1135039063399170220),(615,1135037413527748780),(622,314470321470415540720478142508),(625,886458764233279465124794974246),(626,15237582626914260467750),(630,197370861019174),(633,1153045214430625941),(634,720658413684662405),(635,89767206749933991480573990),(636,1144046262788145326),(637,720662262176702604),(639,631424986090556572836222460054),(641,77380144848943670346965168),(649,9298167939327006965956),(650,126454307012661),(656,11843354695754609836054),(661,1720444882952806462),(662,1139542661549391900),(664,108313439240333),(666,1441185968370737169),(669,9150611998933997396054),(689,1144037459110846537),(699,70126220951342273326080198),(700,1026940575633997924),(703,9445746393866841620625),(708,88517128732700),(709,122060489285767),(711,9445872513899271258322),(712,140754468872411),(717,9408884439714182652111),(720,1720444884026638398),(721,4685968442362444513312),(724,1153061709319626942),(742,1787965337157812228),(743,131406069620886),(744,67103316016394208050987140),(745,3318039),(746,8117490738668447703188),(747,16980304029),(748,1544804497485185046),(749,8302039248048467902494),(750,3547445),(751,114852565098911131373248581),(752,3318025),(757,3252503),(758,139647976980532),(759,2576145827361938038853907807453232),(760,3318043),(761,3547423),(762,1301598570319036460),(764,3252517),(766,1148550411634647206),(767,123155302629472),(769,1121527164602982598),(770,3449129),(771,3481897),(773,3547433),(774,8449622215535994978509),(775,126035018231867610875183154),(776,1783483730447679532),(777,1819512527466643500),(778,1842030525603495980),(779,1144032512986611838),(781,1720444884026662943),(782,3416373),(784,131956697145449),(785,2924855),(787,16644751479),(790,3547447),(795,3547457),(796,14093884498194169970750),(797,3252569),(798,15033376855),(799,1148557009375576286),(800,3318087),(802,8560329705973257404567),(803,1144031961552789577),(804,1148557009039925468),(805,3318105),(806,121509860581509),(807,123159664599136),(808,13208364209916567142441),(809,756685010740740136),(810,14362288225),(811,3383639),(812,31434358922440823179313160),(813,103669742931986837978726438),(814,9187564042126802657476),(815,1040455223410835663),(816,10920981455021548027940),(817,1134987379439861884),(818,8560329705974398263431),(819,936835043887792261),(820,1143994578694602878),(821,1589840493758890006),(822,3514721),(823,123708883902597),(824,107599010140684363347304516),(826,1148536116574019782),(827,3481957),(828,77380587633794102684196905),(829,13208440776058035019817),(830,115461677007078480159907902),(831,3449191),(832,3481959),(833,8191322731717166416004),(834,1153045214430625949),(836,111225344864159682557190192),(839,8302016732799110881332),(841,3481969),(842,1008886589873487968),(844,140204713017569),(845,810728206269186100),(846,13208440776058035019846),(847,98964167385140),(850,136905372786913),(851,139103322128532),(855,9408979020803848028308),(856,38387859407305048609521695),(857,3137917),(858,3416445),(859,5387052824449145184297),(860,139104396026081),(861,1148557009375469775),(862,9408843898519966613556),(863,1139528365549494324),(864,8302030241950336450612),(869,123705862881296),(870,88512699531280),(871,206716307144808),(874,9482765963555997745204),(878,111225344855152481960271920),(879,131951059410985),(884,170430141186079),(885,34156213124698790477242400),(888,71335183677961894102401192),(889,16912711733),(895,5050891987617278471307769397878836),(900,13577366650332836864017),(901,118207634505758),(904,140202431144134),(905,83021986971678),(911,1008927276904005728),(916,126458266828947),(917,139648446742581),(918,140204713124045),(920,125352446599209),(921,1855549574849921128),(922,1117012568181407864),(923,139104932921569),(924,139650124652670),(925,990891434696556676),(927,1720545490481061935),(929,572017632325533727),(930,139652070621237),(931,14095005895601098203239),(932,139652071063678),(933,1612349146651205673),(934,92367097618472),(935,314472437459597813035794153510),(936,17046683745),(937,131406002446470),(939,13134545706772720951337),(941,76473782543651415709163668),(944,139104932995301),(945,1148541615004549255),(952,1085497268072390852),(958,31133566489232894494941225),(965,15089936610131060293671),(970,1148557009912447198),(971,140754468700308),(973,140754468741268),(975,123709488013469),(976,139104932995303),(977,92368977051688),(978,8892344050210917433480),(979,76171182117838041390874757),(980,77380144799411770892746909),(981,445709195115306919975552450692),(982,170430141210655),(983,1116972980930379896),(984,13872514559911377379369),(985,1035926876180766772),(986,126034501659974902867107860),(987,8855473082259450224692),(993,76171182117838041390874820),(1002,633901471333153050184327495884),(1010,1026940575902449812),(1016,77077913376038260135559344),(1021,1026940575633998021),(1026,10773389486384832880644),(1028,68010231742057156204273716),(1029,13577312604388730732585),(1031,222108462784558),(1038,118211594469523),(1039,14093884498194169839678),(1040,1720444885033271327),(1041,1135030266232430748),(1042,3383607),(1043,14093884498193834369086),(1044,1153061708313116883),(1045,810714460964331572),(1046,227057674731542),(1047,16846127252),(1048,1153060608667254932),(1049,1396180759832076310),(1050,1004424226965717044),(1051,767606849055217932216723292178),(1052,17114521759),(1053,3383679),(1054,981897982156111924),(1055,2535603292889062655211326757535792),(1056,71334740735372763992096820),(1057,8744567407048492089396),(1058,108203214782563847118823494),(1059,1724945185656176744),(1060,14765670581),(1061,140754603188444),(1062,314474552489441286233616810015),(1063,8053489704),(1064,140204713124072),(1065,122060220784775),(1066,123709890658429),(1067,2548021),(1068,1697926884815781926),(1069,140754603188460),(1070,3137857),(1071,140204712927452),(1072,2629943),(1073,981897982156013608),(1074,139103322169525),(1075,85769960357916),(1076,9999646748),(1077,131956831748201),(1078,1387175209240657940),(1079,2576175540341064627155385100779568),(1080,122060220457095),(1081,136349442048052),(1082,14698111124),(1083,262470492037476332793191841836),(1084,138552827101237),(1085,87971467542664),(1086,14765711508),(1087,716158662482231432),(1088,139102315061396),(1089,14899929238),(1090,1396180759832076326),(1091,210560637861920),(1092,1008892638194090080),(1094,3449209),(1095,3088705),(1096,125352446664809),(1097,122060220211335),(1098,1013396237888684168),(1099,10469572661),(1101,3383655),(1102,139654687866920),(1103,14093884494344469831742),(1104,1400686012485501032),(1105,9445872500154973159629),(1106,17114833121),(1107,123153356161064),(1108,170432825565222),(1109,38388006967746290587664416),(1111,170432825540646),(1112,107598124629397786098835497),(1113,92369446740008),(1114,1148555905367113890),(1116,9482747975546707083364),(1118,1116979577060253719),(1119,990879889489010821),(1120,9335097462319832473764),(1121,1139537163991171100),(1122,170430141087775),(1123,1153061709319880894),(1124,14094073949),(1125,1044961022799282309),(1126,125908846542981),(1127,7674566190327676371077),(1128,115458654150789),(1129,4353940563682241404969),(1130,138555176222760),(1131,1396180759227973663),(1132,14020088513050473963612),(1133,107598678058758090038738980),(1134,279249567726436374),(1135,139654889193525),(1136,14430011540),(1137,1013423728967811229),(1139,12080873597),(1141,3137895),(1142,1121523316177813670),(1144,14430027926),(1146,1720444885033213983),(1147,1139536065151516876),(1148,107601666449312979251273769),(1149,9445818456959444705440),(1150,9445818456958974943392),(1151,107601666485341776270606372),(1152,126451958226985),(1153,1153060609606951141),(1154,4686036011203080994878),(1155,1044962122310688903),(1157,1153061708313157822),(1158,14430011573),(1159,2576175539736601708340870654853168),(1160,75264192600716641195188359),(1161,1085494519158849702),(1162,1153045214563803169),(1164,1148541614467727510),(1166,138553766912117),(1167,8117310574342186369157),(1168,139104932995304),(1169,14093884496544566927422),(1171,1153045214430208095),(1173,138553901416550),(1174,16912711752),(1175,131949516365865),(1176,1134993975838171159),(1178,14093884496545103724606),(1179,9445818456959444811983),(1180,9371954918371362455710),(1181,76775054655263353682968724),(1182,10603790399),(1183,125356406153333),(1184,1026919679208005684),(1185,1135032458745421929),(1186,140754468831389),(1187,126035128867289459990429732),(1188,72241878051680067519840390),(1190,1612345298226110505),(1191,1008926177124515936),(1192,111225344855152483704897583),(1193,1117018059497611305),(1194,9445881522746920779935),(1195,77078171589914098054824056),(1197,108203214782563847118413862),(1198,139653412757623),(1199,933444573054567718107344601165),(1200,8744747577974843482260),(1201,74961333861926786544353400),(1202,6641507992001781465140),(1203,1720444884832075838),(1204,67402300461510731793678374),(1205,136905372795105),(1206,1711436585663029340),(1207,968387732626989206),(1211,1071984270166999175),(1212,299617157098871729127997325380),(1213,1396220895764561958),(1215,107598678076773038438522948),(1218,1035926878462746676),(1219,108312969494662),(1220,140204713124060),(1221,118207567093831),(1222,1116980128896811128),(1223,9298167939327006572692),(1225,277332120402588641210264829996),(1226,981902380337037398),(1227,9150598490336890331256),(1228,1396172513494868009),(1229,3800484181232660586504),(1231,1139547059999326328),(1232,122060219670551),(1233,125358419640452),(1234,9372080983420290474079),(1235,9445818456959310102673),(1236,9150598493085333971064),(1237,2941239),(1239,140204444623079),(1240,140204444623080),(1241,123709152272532),(1242,140204713124076),(1243,1148557009912316094),(1244,111225787599528250737033264),(1245,1040449725516660871),(1246,13208337187768711561257),(1247,175928370397215),(1248,309519165997544756919495245870),(1249,3800308528752095395862),(1250,3800245474508417523734),(1251,31435871618509110637756424),(1252,170434436251686),(1253,10921017483819036778504),(1255,77380144830929271837294767),(1256,1153061709319905485),(1257,1116985626119446648),(1259,9150566960191495512184),(1260,14020097521899533074524),(1261,9408961004756541432034),(1262,131407076188294),(1263,131407277514886),(1264,15101214877),(1266,9335178533710866424028),(1267,139103322013844),(1268,77380661420846272550281435),(1269,77380661420841873899577478),(1270,9335178533710396661980),(1271,1035946125889290374),(1272,139103322169540),(1273,14093884491596093440062),(1274,126459139006569),(1275,1121526065091354820),(1276,1121527164602982497),(1277,14765711556),(1278,13245334269154263154750),(1281,1126026915805282482),(1282,38387859407305048609513501),(1283,314472436758544965494683189270),(1284,139103322169477),(1285,1148544913002610895),(1286,623994323909329235073576566948),(1287,1153045214564941973),(1288,118209647952019),(1289,138003609215111),(1290,1693419988264484965),(1291,9445881521099398504670),(1292,8117490718327281188997),(1293,9445881507354093740240),(1294,224857241853998),(1295,3023169),(1296,9445881514501254799550),(1298,13909417045911195402281),(1299,14765162643),(1301,810735354235617332),(1302,139105000063133),(1307,14899929286),(1308,118211594543254),(1309,139102650998932),(1310,139102650605716),(1311,1148557008704381135),(1313,71637304344289428509073540),(1314,9408956494009484279928),(1316,74962293160180313788874872),(1317,1441185968370745361),(1318,210015244755038),(1319,15101255839),(1320,9445818456959310471328),(1321,140204444549345),(1323,170434436784181),(1325,140754200355045),(1327,122060220809351),(1328,76775645027646455489609894),(1329,14899929223),(1330,1121528264248836324),(1331,118211594469511),(1332,9445872513349582594196),(1333,633902378470176560832262422624),(1334,810742502202318983),(1335,32038969428721473016610820),(1337,140754468741339),(1340,89464347903039054343880711),(1341,93998336375069806460190758),(1342,292185285143130395669453750310),(1344,1148554809681158351),(1345,1139548709736685772),(1346,1139532215585407016),(1348,16979828883),(1349,1044961022799741061),(1352,981897982156251268),(1353,125908712800453),(1354,1153060609539743969),(1355,139104932864148),(1356,125908243038405),(1357,1139532215585505332),(1358,7674732831760427630725),(1360,123155772080181),(1362,139104932913377),(1365,12819210398),(1366,139104395993233),(1369,1153060608130425041),(1370,1139547611097506017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a41f2874f0f25 0xe8c1df85db107a 0x434284150766 0x1e1c2b2818508c6) (w 0x7b2000c14314b6 0x42fb858712a2 0x7c12988e702ce 0x1a4c0ce819904ba)) (q (w 0x10843c486290c0e 0x115452d8787030a 0x1e3411f875f0412 0xadc0fb403d8916) (w 0xdcc29f882913be 0x1e0406483e106de 0x9a401e88c5045e 0x1e1c11f875f030a))) (q (q (w 0x1c3a01ec48b14b6 0x201ec03d0686 0x239c1df84110732 0x9ac455874f0252) (w 0x1594104803d0f26 0x1e1c11f875f030a 0x122c3c6845514b6 0x454a87908003)) (q (w 0x3a418783728003 0xf61ef8125081a 0x15ba035c05b06c9 0x256c45740018002) (w 0x134c2ae818508c6 0x1e42b4884e80f3 0x1b2431686c30cfe 0x16fc3c8826b104e)))) (q (q (q (w 0x170c3c685b90f26 0x1bc08a40798002 0xf5c05680f100d2 0x1a405b8a1880d3) (w 0x50c14c883d0766 0x1be1d98a1880d3 0x1f0c1d1802f0229 0x39c1eb806f107a)) (q (w 0x7cc15a806901b2 0x107411f85c31222 0x1e1c1b081430902 0x1a600085bf00f2) (w 0xc6426681ab0951 0x1f0c4c382bd0862 0x2420e8645009e 0x53c27d406f80de))) (q (q (w 0x1a6c04f87ab0862 0x1914073804f00de 0x120420e823f0b86 0x1e43c383610286) (w 0x1be03480010b7e 0x241c0f988e30579 0x120420e823f10f6 0x1e43c383610286)) (q (w 0x1bc03480010b7e 0x1dfc199890e8003 0xa403183990da6 0xb92014c0b701e2) (w 0x1b2446c8a4d0706 0x18b435a86070d26 0x15cc11786250c52 0x136426d8253095e))))) (q (q (q (q (w 0x1584135820910de 0xba41ce406988de 0x183c21188d9070a 0x8cc31283230d6a) (w 0xff422682210832 0xa4064806902fa 0x94c12e84d109b2 0x21bc2b98551095e)) (q (w 0x11bc3c881070286 0xd8413585610412 0x1e4c3c6875f0b7e 0x294c352823f0ade) (w 0x1e141ff87890ef6 0x202014c01b0002 0x1e9428f831f03f2 0x1b4c19e812300c6))) (q (q (w 0x18e00381fb040e 0x1be2ae89fd0e95 0xc0420b80ed006d 0x145c0bb82f905fa) (w 0x1aa01bc7d50396 0xcf4369877f025a 0xbf4077841680d7 0x1ac3ea8517006e)) (q (w 0x16141d0870f00c6 0x1bc268845d047e 0x15cc2b4884f04d6 0xa43c38a530f26) (w 0x1edc2e180010f0a 0x15a4427826b00de 0xa43c380010f0a 0xa652987930ae6)))) (q (q (q (w 0xa601487370f21 0x8fc50481130f01 0x215401bc7910002 0x1ae0a188e680c7) (w 0x14d203cc9c70f0d 0x1e34040c709143e 0x16c0968079090a 0x9a43bf8455040e)) (q (w 0x208435988d880f3 0x1c419f40858ae6 0x105c09288bf022a 0x13f403180290ada) (w 0xda038c0b70286 0x1c603886ef04be 0x9ac06887b3140d 0xcc1a083450f02))) (q (q (w 0x15741d0870f00c6 0x1c43c684850f0e 0x1b4a043c3bf0052 0x21c091807980f2) (w 0xa401b80010f0a 0xe8438780ff0ebe 0x21e038878d0b86 0x143441e85810b4d)) (q (w 0x2260a8840d0672 0xce420b814700f1 0x54404483db107a 0x1d7c38780870f26) (w 0x1e3407f85c30742 0xa401b806300e2 0x266a014c0010f0a 0x1e1c3d9877f00b6)))))) (q (q (q (q (q (w 0x1d7c0008785090a 0x1b4c1038a5301fe 0xce43af8417028e 0x210201bc5b901fe) (w 0x18e17a877f0102 0x1a14473884b0f21 0x1e142b4826900c6 0xdc3c685b90002)) (q (w 0x105a01bc7930f02 0x1d7a031c1470d1e 0x18c369823f006e 0x20f41d587930b72) (w 0xf6c1f083e50e1e 0xd6201bc79307d2 0xd52031c3ad075e 0x18c00080b90022))) (q (q (w 0x51c4d3401191ce 0x293442e853480e3 0x1d7c01b83bf04ee 0x1b4c1d0870f01fe) (w 0x443c685c300e2 0x15f441e401180c6 0x105c09285930416 0x16fc031879b01da)) (q (w 0x1e6a008c0110f22 0x104201bc3ad141e 0xdc3c8885500d6 0x36434d40378022) (w 0xa0434e406381be 0xdcc13c82ab0f0e 0x213a035c72f00c6 0x211203cc5690cf6)))) (q (q (q (w 0x1edc22b82810f66 0x1ac3c0855f0f0e 0x170c3c685bf0f22 0x43c280290022) (w 0x20601b85b90f26 0x20443486ff06a9 0x1e442278143020e 0x113c1d780370b7e)) (q (w 0x2322043c0370b7e 0xf4c22680850a86 0x28ac034870f02fa 0x134404380c901ce) (w 0x11bc104826b10de 0x157c040884f0ada 0x1e4c3c8806b0f02 0x170c2dc85bf0f1a))) (q (q (w 0x1e140148011006e 0x15a43c4877b0002 0xe941d383608003 0x1e0c03182e68023) (w 0xdd43c040298002 0x1e0a034c2b5006f 0x2063bf806b806e 0x233c31782430da5)) (q (w 0x20d418f8269105a 0xdb43878793077e 0x1a404080dd0cea 0x44017883d0efe) (w 0x1e0c01983570146 0x8fc3af80c90002 0x3aa008c0e90052 0x150c1a286450ea6))))) (q (q (q (q (w 0x8fc00087830022 0xda008c029000e 0x43c1877f11c2 0x1dfc000806a80d3) (w 0x1e4c1e3808480d7 0x152411382450b5e 0x1f941d2838b0f22 0x110c15a844506d6)) (q (w 0x1012040c3990f0a 0x1bbc09980878cd6 0x21413b8791083e 0xe243f286750f26) (w 0x1c3c040836d077e 0x1a41a7806b01ba 0xa400480c90732 0x1e3419784810f0a))) (q (q (w 0x1e0c008877f090a 0x21f401b40118002 0x43c1877f0022 0x9ac276806e8023) (w 0x213c0c284d300f2 0xedc1a940298ad2 0x16a41f58a93107a 0xd143c885b1136e)) (q (w 0xa1c25684b2806f 0x1c3c197812f10b6 0x82400088390f06 0x1d7c3bf803704c6) (w 0x1154245848f0f1a 0xde3c885b10ade 0xe943ca83f11079 0x1cb442d85930a12)))) (q (q (q (w 0x15ec41c8aab0996 0xdc3c885b10ade 0x20f41db858e80d3 0x1a44db85a907d6) (w 0x16c42bd8345006e 0x1c3a01bc06b0f22 0x8242f7406981ba 0xf1c034888280df)) (q (w 0x3843414069877e 0x29ea03cc27901c6 0x1e14161822f0836 0xa9c2028469030a) (w 0xe642b0866b0f0e 0xcc134801111c2 0x374031870f017a 0x8fc3af877f0192))) (q (q (w 0x1a41a286ef0266 0xdc3c984270f02 0x1e343db806e8103 0x9c416a82a90ec2) (w 0x1e441ff870f07f6 0x1e1c23480370f26 0x1be3bf823f0ebe 0x1e32042c5bd05ed)) (q (w 0x2a4c3c280850052 0x1e1c03783ed107a 0xcc058869b0576 0x28e454d887d06a6) (w 0x1a4040888306e2 0x1e4401b8793068a 0x1e42014c4270f02 0xa421387810bae))))))) (q (q (q (q (q (q (w 0x18b433f84e28053 0xcd419c883c806f 0xdb400a841480d3 0x1e0a037c3df05a6) (w 0x1042014c0290002 0x20647e87a91012 0x3aa042c3e30276 0x87c1fe40899216)) (q (w 0x3be245856e813f 0x167436480370d85 0x1a7c3c040378ac2 0x4ee09686b081ff) (w 0x1e0c0b3c37b0efd 0x1c3c07f808502ef 0x152c12f86ef0276 0xf840a18080810b))) (q (q (w 0x239c34f878102ee 0x2060fd80850f26 0x20f2042c10710d1 0xe442a4413b8c1a) (w 0x27604c809d06de 0xe2c18b80a10a91 0xd1404e835506ae 0x12fc3b840a1883a)) (q (w 0x284139883d1526 0x1e3433281e10d36 0x11f423b841d0ebe 0x1154397877f130a) (w 0x20ac3c641979282 0xd5401989648387 0x4ec1cf829905be 0x28209dc3450cbe)))) (q (q (q (w 0x18c1b840098012 0x5da0f0c69b0576 0x97c434413b8276 0x27641cc835503db) (w 0x108442184ad068a 0x155c0cb826509fa 0x210c2a5813b0f0e 0xdba0fbc4fd0842)) (q (w 0xdec3c141f98d7a 0x16c369833d048b 0x56c0e484f70336 0xaac21886f1030a) (w 0x155c0cb837301fa 0x7dc3af813b0f0e 0xa9c03181f90f26 0x66e3bf83450546))) (q (q (w 0x66c0e4c3d902ed 0x18c51c419b9526 0x66e15383450336 0x7de21881a30a35) (w 0x152c132c26513b1 0xe640fb84ad1086 0xc3c34d80b106aa 0x10840cb85cf10a6)) (q (w 0x13f409d87870aae 0xd1415181f90f26 0x18c1b980fd0336 0x20436941f7854e) (w 0x10b40d382150a22 0x20627e84211086 0x100a0b5c16b0489 0x68c28c85c703da))))) (q (q (q (q (w 0x1e440ac84d10ad2 0x3f421881970f26 0x5ac3c88905077e 0x1e4c3bf819704d6) (w 0xa8c153806303f2 0x3f6549819b068a 0x2020b5c3d90489 0x5ac2e8887100c2)) (q (w 0x65c3978a9301fa 0x66c15380630efe 0x7dc1ef82448103 0x18a040c77f0102) (w 0xdec1b987831412 0x20d4187877f0d7e 0x14415e40fd9536 0x1a40e140238046))) (q (q (w 0xddc3c1416b873e 0x5ae0cb878102d6 0x1e0c1a2865f0d81 0x1dfc1bc837b0f02) (w 0xf1c426419b85e6 0x9dc3db81588347 0x9f433a870f0f26 0x1dfc1bc8781068a)) (q (w 0xe7c41e8069061e 0x5ac07e879105e6 0x1a60b387830336 0x1e3a07ec8290ce9) (w 0x3f20b5c0690002 0x1e0a0cdc313061e 0x9ac4b3416b82d6 0x7de06e84088387)))) (q (q (q (w 0x239a0b5c42702d5 0x9bc41e8029074e 0x20d40b5878105e6 0xb82034c0690f1e) (w 0x12aa0b5c2db07b2 0x856269889b1076 0x27ca137c8bf11cd 0x15c4481427d908e)) (q (w 0x1e3c2aa82770b3e 0x10ea140c7910052 0xfc431f42838556 0x11fc139429989d6) (w 0xade2d989d084e7 0xb5620a80690821 0x241216fc0bd11a1 0xac47042e584ee))) (q (q (w 0x2a42072c06301ca 0x21f447080a30712 0x28e4024869b0162 0xd1444182df06e2) (w 0x81c4cd40e581ca 0x199c369884f00b6 0xaac15f88230636 0x443c3858501be)) (q (w 0xa41a2803300d2 0x1dfc15387850002 0x18c05e878f11c2 0x68c33383308023) (w 0xfec1de8793063e 0x441b683890d7a 0xe64034812f0efe 0xcc2c280a30f06)))))) (q (q (q (q (q (w 0xd143c780290002 0x3743878063017a 0x51c1d7826e8023 0x1a6473837b0f06) (w 0x47408c838701e5 0x184c2f8800500ee 0x1b4c09681ff04ba 0x884473810700d2)) (q (w 0x18b42f98233043e 0x9a4290856b0d5a 0x156c00d87890ef6 0x1c3c00881970a96) (w 0x1a6064806301ba 0x1a43c88a090489 0x463bf801100c6 0x441a2891902ed))) (q (q (w 0xd4c0e48a9280c7 0x152c3c88a9b127e 0x12340404069868a 0x10ec0c287b70ebe) (w 0x14942aa8197087e 0x1de49f813b0f0e 0x1dfc49f89ed0489 0x1e32040c54b0f22)) (q (w 0x1a8436280810e8e 0xaac03b889b0d02 0x2a4c2be806906e6 0x441a28a9b06a6) (w 0x152c3c880630f26 0x1a649f813b0f0e 0x1a403bc3451471 0x9b44f240698022)))) (q (q (q (w 0x28241d689f10502 0x15c40b387830daa 0x20ec40f859f0f22 0x9dc27e85550d42) (w 0x5da040c0630f26 0xefc040870f07c6 0x1e4c2aa80690ad6 0x2252040c19700c6)) (q (w 0x2041b740f38172 0x21fa040c011068a 0x239a08cc6ef10d2 0x47600880e501e6) (w 0x4743c183c71209 0x18c3c9819704e2 0xf8c09f82d4823b 0x47438781670f06))) (q (q (w 0x20403185690b8a 0x262c0b2411d8b0a 0x9c4399883b042a 0x293c0f0870f0f0e) (w 0x1e0c50486a70162 0x1e3408e879102ce 0x1e4c2aa80690102 0x65c008834500c6)) (q (w 0x7e40f680a280c7 0xa41a280110f26 0xd52034c0630f1e 0x20643481191272) (w 0x1664040810711cd 0x220c0008a3900d2 0x44031878f0052 0xa52000c34501ca))))) (q (q (q (q (w 0x28dc53188830132 0x18e1d380f88023 0xd14019801110f9 0x1a60a2840e8023) (w 0x90a040c5b31095 0x50403a409984d6 0x1a7203ac08f0122 0x8aa072c16511d6)) (q (w 0x187c1448837012a 0x1584135821d0c52 0x15ac29386e881f3 0x18bc3198825111a) (w 0x9a414341198ab2 0x204c3bb82090232 0xedc2ca411981a6 0x13c421a8012823b))) (q (q (w 0x516549842e8277 0x1f6c0b3c3790f91 0x514521839682ef 0x65e240841d1526) (w 0x72605880bd05b1 0x7861cf83ab10c5 0x14cc29188a1115d 0x120422341ed8aaa)) (q (w 0xa2c205884483f3 0x9dc22441ff8aae 0xeb414f422b843a 0x62e31e818a848b) (w 0x7da136c3e907dd 0x16fc53441f787da 0xa062df8a9484df 0x20720c9c5610325)))) (q (q (q (w 0xfc40cd4295869a 0xa7e15a85768337 0x264a07ec3f101f9 0x87401d42d5893e) (w 0xb9e2b2865a8077 0x85217ac55b0a41 0x28e416242158aba 0xb60168114858b)) (q (w 0x27a20a7c14f0229 0x1132180c5bb0b02 0x79e29e88b503ce 0xc2637a84650df9) (w 0x1dda18bc00d0031 0x1a52198c7c908fa 0x297a1a1c0d901be 0xcd42e2434f87c2))) (q (q (w 0x289a1acc125081e 0x122c4b540b38166 0xdae0988a4a86c3 0x88410f825d07f9) (w 0xa0417b82a88707 0xed42df80c3080e 0x2a5c3e880d30ffe 0x175c3e880d30ffe)) (q (w 0x8cc1c1822e8187 0xa21c1c09b04d6 0xf740ab4029847a 0x8f4379879082af) (w 0xe1e12b8704870b 0x5541c3438b875e 0x2e4379439185e2 0x40c1a38355073b)))))))) (q (q (q (q (q (q (q (w 0xe8611e8791024a 0xe841dec143070d 0x8f43c8838b0722 0x104417984148717) (w 0xeac342838685e7 0xf6c08180290716 0xaa21c3c5b907ca 0x1b417d82ab0c06)) (q (w 0x45437184d106ce 0xebc29a85a10a56 0x1b2405c81550286 0xa3431686f30c5e) (w 0x8f43c887ad0bb2 0x2004135856711aa 0x64439289310472 0x206c13583bf11aa))) (q (q (w 0x17540aa406d870e 0x1e441d586f30172 0xf741f38103047a 0x2002036c06d027e) (w 0x10c422587f70efa 0x40c0a7830f0626 0x150c1a385c30ada 0xb4207841105e2)) (q (w 0x2e41d7815506aa 0x8f43c883850286 0x9ac03688d50322 0xf6c1d5810280db) (w 0xe2c20a841707ca 0x1f2211cc029077a 0x8e440d806d80da 0x13cc43e42398fb6)))) (q (q (q (w 0x1bc0748a38870b 0xe7c1d581030cbe 0x8e41a2838b070a 0x21f403687da80df) (w 0x206c22780b9075e 0x2382036c06f0b72 0x205c48e806f854e 0x223c121423980da)) (q (w 0xdec3e442438ad6 0xaf615e81f2870b 0x2221c3c2070cb1 0x1f22044c5b709ce) (w 0x59c40b438b86ea 0x37c06c86628723 0xde452787da8743 0xef611e88170f92))) (q (q (w 0x32420a846b0b89 0xa1c3ed82f507be 0x9a440b83310232 0x82411e83bd0e4a) (w 0x46611d87771026 0x105c39d87630b89 0x1c141d78043081e 0x464096812b0dc6)) (q (w 0x8f405f875905a2 0x212208cc3bd0e4a 0x5da096c347073e 0x1b440b83ab0726) (w 0xe46036839082ef 0x133a0f4c1e9042d 0x7a428e851f0856 0x16b44148aab06ae))))) (q (q (q (q (w 0x16ec1f284eb0246 0xe443f54123866a 0x149c2928a7c83d3 0x6142ad8a250ad6) (w 0x8bc11c88a0842f 0xaac1b980c90742 0x205c2ad881b042e 0x46211cc18500da)) (q (w 0x19d409180e9002a 0x214c400823908d6 0x1f6c1a2865f07be 0xcc4392826903d2) (w 0x2fc11d83bd0eee 0x5dc081806d102e 0x1f6a08cc7eb025a 0xe1408c412386ea))) (q (q (w 0x246208cc23d102e 0x14d20bbc0d9069a 0x9a42ad856b111e 0x116420d897883d3) (w 0x1e2c34542398a9a 0x3fe00080fe8663 0x60626b81810879 0x27aa1a6c2a506b5)) (q (w 0x122c4d843578ada 0x6000806a8723 0x600080ff0f1d 0x8ba035c0b709e9) (w 0x6142338a251342 0x3fe356862d04d6 0x12a034c3af00d1 0x19543ec404b8636)))) (q (q (q (w 0xf5e1f288fa877b 0x2652174c2e90bbd 0xda1eec3db07ca 0x7b6135818503da) (w 0x8cc00e8095035d 0x18cc41287b50c0a 0x11bc104862f0c62 0xf9610e826b0ac2)) (q (w 0x60c010832f00b9 0x1a4c0cc819f1016 0x48407c86070cee 0x11bc3cc83e5050e) (w 0x174c2f0815f0aa6 0x1f4c1358209101e 0xbba010c56111a6 0x18b42ee8233012a))) (q (q (w 0x136424e889f0d92 0x93c0d7805d092a 0x9ac10e880f0bc2 0x60c0cf856111a6) (w 0x57c23782090332 0x20dc42b816280bb 0x1a4c02e8003003a 0x1e6409780f90c0e)) (q (w 0x174c0af855308de 0x9ac104821d101e 0x842b088d30fa6 0x20ec44f849c803b) (w 0xa1c2d1862f09b2 0x8425883c1003a 0x1f4c469824f101e 0x9ac2b082090f32)))))) (q (q (q (q (q (w 0x862e088a2803b 0x17607880670481 0x242033c37b0f79 0x1ee2048c33703d6) (w 0xfc44ab40f981a6 0x67e1d5834c82c7 0x27a0d7c0df1375 0x8f4000409f8442)) (q (w 0x7e627381f883d7 0x137c0c381d703c9 0x7920ebc27503ba 0x77426f81870e7e) (w 0x23e41ad418784ea 0x133a0eec3990b0e 0x155c3e841e585fa 0x1d443f642758ab2))) (q (q (w 0xf0606987d0869b 0x1f3a1f2c0d30f99 0x28341cb43e781a6 0x5d60ba8481083a) (w 0x2e40a7802d0861 0xb62278143075e 0x53e15d86451375 0x6ae27c81ab0de1)) (q (w 0x1e9c15382fd13ed 0xfbe240841d1516 0x29ca050c0a1130d 0x1b43f544038b7e) (w 0x1ed405481dc8817 0x7760af8323128e 0x3f627882b501f9 0x1852206c3b50b2d)))) (q (q (q (w 0xdd43e2442384ba 0x12b44da44278fce 0x10d63268032885b 0x57e10e815f0789) (w 0xa5a1e2c2570001 0x1d2221dc543120e 0xa5a21ec3510e72 0x10fe078806b00be)) (q (w 0x1fb421e887d0c8d 0x16fc279443d8f96 0x1fec17882591036 0x4432f83d91526) (w 0x8f4000843d0eba 0x44c46f401186a2 0x1cdc01644438322 0x1f74221841d0902))) (q (q (w 0x10f435281910022 0x4644e823d0002 0x1de422184810059 0x2a5c3ee8543047e) (w 0x4008887d06aa 0x4621e86a5047a 0xe7c016c65f0fc9 0x111e12c81ea887b)) (q (w 0x96440d83bb0e55 0x7aa008c1eb0022 0x12242b744438886 0x441cb84430ef2) (w 0x26ec334417b82f6 0x238405880bd0c2e 0x5ec3ee8443868a 0x44221417b8022))))) (q (q (q (q (w 0x440aa844e8887 0x1f2c2b1817b0b7e 0x268a008c4430fba 0x37c00c417b886a) (w 0x8cc04f822e886b 0x1364160409f8136 0x64c297857509b6 0x20ec04d816d0b42)) (q (w 0xb0631883230c5e 0x2882221c26b0021 0x44c205444989e2 0xf841f4871704b2) (w 0x112e12c840a87d3 0x8f400083e9136e 0x98c2dc8a5b04d2 0x255408987cc87d3))) (q (q (w 0x8f400082590816 0x9a438c826314b6 0xfa611f844307d2 0xfa40f585b10895) (w 0x2aac53543e98886 0x164c39684cb0752 0x15ec08b82570df2 0x110e12c840b0b62)) (q (w 0xea43ca84f1129d 0x95c39686f904da 0x16c422187190b26 0x26bc12c840b0af6) (w 0x112a136c23d0002 0x4136848110a2 0x10ec078426d847a 0xeec07a841f0036)))) (q (q (q (w 0xff406487190172 0xa2445487ad0df2 0x412b824f04aa 0x1f8c04d80cd047a) (w 0x95c2eb86f8819b 0xea63e6823d0002 0x162221dc4810225 0x412b80cd0f5a)) (q (w 0x13c32240cd847a 0xbc0398297087e 0xa1c094811512c2 0xbe406688250c5e) (w 0xd6c29f8543145a 0x2e41dd80b3083e 0x8f400082570df2 0x441d487690876))) (q (q (w 0x1da43d087e70412 0x21dc24e86dc809f 0x15d426d84d9038e 0x167c2d085230a5e) (w 0x1ce2b0809b0326 0x9b4223804f0815 0x13e1f4800b047e 0x105a066c0ed152d)) (q (w 0x3340e3c3ad1566 0x13c552844a819b 0x9b621a8278809f 0xa4a027c04f03d5) (w 0x27ec01980b1035e 0x89a1d4c34510fa 0x132453643e9835a 0xe5c3e182bd047a))))))) (q (q (q (q (q (q (w 0x10742408a8113ee 0x9b406c8278872f 0x10d62d283ef04db 0x25ba21dc3890751) (w 0xe2c3ed444381ba 0x2a4c04e82928897 0x21f4545814f053e 0x107411f834513f6)) (q (w 0xd1c219409d8902 0x4ee1f4813a8867 0x421f4c94913b5 0x13c131826b0112) (w 0x2fc0004089890a 0x114406481a0889b 0x162c1ab41a186e2 0x15e21abc71107d6))) (q (q (w 0x15ec1ab80fd0e5a 0x111c3fb88b910a2 0x214421a43578b32 0xd5c24089f914b6) (w 0xd5e005804f135e 0x5d4151800f0275 0x21441f7839707d2 0x120420e823f047a)) (q (w 0x16640fc804f13f2 0x5d608987ce8277 0x8fc1ab813b0fee 0x9fc38d413b888e) (w 0x8cc0be80c911da 0x20ec2ce85330462 0x1a5c34681290c5a 0x158423d86890dd6)))) (q (q (q (w 0x8243a1831904d6 0x134409d8011009e 0xf0c03c87b883f3 0x9fc00381290b46) (w 0x1074240864503e6 0x1d0c0fc87bd0e2a 0x9ac11f800b0412 0x1344027813b0022)) (q (w 0x1d9a03cc319063a 0x1204322837506e6 0x1e43b58765083a 0xc6418e804f047e) (w 0x1d40e688c080f3 0x1d60fd86df011e 0x168c1e184430fad 0x1d0c390827f0252))) (q (q (w 0x7cc023800700ea 0x107424088ed0c8a 0x1e440987730fe6 0x13a419083190626) (w 0x9ac223823f09a2 0xb44027813b0022 0x20b4064807680eb 0x1c6c1e381210c5e)) (q (w 0x44c3e782b50886 0x1dac3d087f30412 0x8fc03a89f90fee 0x13c09d8011088e) (w 0x1f3c1db83a880eb 0x8fc3fb85790226 0x1de03a84470016 0xd142c682fd0a25))))) (q (q (q (q (w 0xffc04e8a93028a 0x120420e800b009e 0x1e840d5407994b6 0x1dc03a8078813b) (w 0x4c11e819680f3 0x8fc03c82bd000e 0x1dc240841d00ea 0x107411e809c80eb)) (q (w 0x10ec20440778902 0x484317882d0192 0x2c0fb871b078e 0x1d4027813b0022) (w 0x1fdc3d087f30412 0x5d411f876b088e 0x1e6223823f0fee 0xd1c0d982271405))) (q (q (w 0xb6c3d0857d09f2 0x4ec223823d0896 0xaf4007804f13f2 0xb6c03c841d0902) (w 0xea2007c23f00ea 0x4ec00580770b1a 0x13c4fc807505b6 0x1e40078a5b047e)) (q (w 0x27dc01a80a080ef 0x1dc2e4850b0862 0x3c1a58a5b029e 0x1e420e848113f2) (w 0xffc11f813b00ea 0x268a007c00b009e 0xbbc06480a900d6 0x18b42ee81410512)))) (q (q (q (w 0x186c10386c90dc6 0xd2c0fb87250e86 0x108426884e90206 0x26bc00882570e0a) (w 0x3c08c8001043a 0x111c027823f0eee 0x40c05680a680eb 0xe844dd8a390cc6)) (q (w 0x22c431181a080ef 0x23840bd829b056a 0x150c20c8077016e 0x108403a80eb0a8a) (w 0x95c38284850f92 0x3c08c80010112 0x111c027823f0eee 0x10841a2817a80eb))) (q (q (w 0x111c00782570e0a 0x1c1405c807505a2 0x111c08c800104ae 0x111c3e4804f0246) (w 0x13c223844a80eb 0x2694160812080ef 0x4406e826b0e4a 0x5ec14d8a0b1472)) (q (w 0x11d4210834511c2 0x2e410485530f92 0x1d440982570e0a 0x3c3bb81190002) (w 0x1dc027823f088e 0x48409986e680eb 0x23c1064077850e 0x20b4317807703f6)))))) (q (q (q (q (q (w 0xefc188831f04d6 0x28e451b80110192 0xac15a8a0b0886 0x268c01783a50ff6) (w 0x23841d48a3b083e 0x8fc005804f068a 0x1d43d0800f0842 0x109419582dc80ef)) (q (w 0x1274291852f0a0e 0x1a4c44f816d0326 0x136c26c883b0646 0x18bc3188635093e) (w 0x82404d82870b46 0x6203cc26b0ac2 0xd1405e80b1035e 0xf1437b407780ee))) (q (q (w 0x108408980b9017e 0x1dc03a800f047e 0x95c1dd86f68113 0x27622380290f2e) (w 0x16c4008801d03d5 0x44c3b387d7013a 0x1d43d080770112 0x3c210823f009e)) (q (w 0x464598776801f 0x762a3835106bd 0xc5a027c25f0ded 0x27a00bc0170026) (w 0x13644e040758c5a 0x164c1c4801680ef 0x2262bd85b10e5a 0x62204ec5bf1095)))) (q (q (q (w 0xedc00b40a1849e 0xebc05940a7874a 0x2ce0c28660815b 0x39c12b88810dd9) (w 0x2de2c283690052 0xd4a073c0330ca5 0x28da075c1e11526 0x19c2081c00f0852)) (q (w 0x2a4c4fd412188ae 0x7c209dc0a70247 0x5161f886750632 0x13fa0a7c37b0ec9) (w 0xebc008416d87ee 0x22ca008c58510fa 0x2008c0110172 0xec452841758f3e))) (q (q (w 0x820cbc8fd10c6 0x2a4c3b840218672 0x9643bb41a1897a 0xfac17041ab83d6) (w 0xfcc43141b385b6 0x7c6112800083c3 0xe0a0cfc0bd033d 0x152c2b586ad0c5a)) (q (w 0x7ce2aa86a70fb6 0xeb4018822d0481 0x13a018c0bd0322 0xc43ed8359075e) (w 0x67c0f9800d0a8e 0x324389801b017a 0x16641df8381059a 0xf3438b813f0ad2))))) (q (q (q (q (w 0x13c3ed400d8792 0x3c401589e702aa 0x7442ca402b817a 0x45429f843f0a62) (w 0x2e4130841f02aa 0x22a018c3ad027e 0x72416c86a7014a 0x4fc1d6840f00fa)) (q (w 0x279c05f83c48117 0xac04540a585e2 0x1bdc0528995001a 0xeb4207873d0702) (w 0xb8c3eb8479077e 0xf241e68717027e 0xac00680308057 0x1cf417187d708f2))) (q (q (w 0xf241e68717027e 0xbc41ac8994801b 0x4fc1d78155081e 0xe043ed804f0e2e) (w 0x15a41e68599077e 0x2006c00d0792 0x304000402b845a 0x22e05780008063)) (q (w 0x2052c0bb0001 0x88c00040af8476 0x2fe0b880008177 0x2060c2290481) (w 0x243400041719092 0x74639d80008393 0x2062c0c50001 0x284400040b5816a)))) (q (q (q (w 0x7e6432800083e7 0x2106c3930001 0x93400040c7818e 0x5ce0b980008447) (w 0x2096c12d0001 0x8a402e41198232 0x600e800080bb 0x241200ec4770f71)) (q (w 0x20ec22f422588ce 0x89e35486930d42 0x8a61d383b9002d 0x402116c0bb0055) (w 0x14a40b44101871a 0x8ee129842282d3 0x8f61fe8a790009 0x26f2120c0bd1199))) (q (q (w 0x14dc4de424d8562 0x1a84316889b0462 0x9860c285650d5a 0x9fe0c180cf0469) (w 0x1f6a158c5bf10f1 0x95c12c86f7081a 0x1d9c15881d9095a 0x8fc3e7800f0fa2)) (q (w 0x7663ec81eb0fb2 0xdc299824b02d1 0x1a040b4424b84d6 0x22a42698629006e) (w 0xeb404e403784d6 0x1f5c23180370fba 0x1f443b38185156a 0x7640f58879001e))))))))) (q (q (q (q (q (q (q (q (w 0x2763ec823f0fb2 0x1c5a0ecc23f0fb1 0x139431742b184d2 0x157404e87cd0132) (w 0x1f440ec8767030a 0x7aa04cc7d9001e 0x50437b82bd84ae 0x1f6413b80990db2)) (q (w 0x26604e87cd078e 0x202c402821f0381 0x17ec4cc82310166 0x1441286050d26) (w 0x18bc31986350b9a 0x15c06584d709aa 0x23740a9828700b2 0x15940c282690cb2))) (q (q (w 0x1e64197820908c6 0x1f343ec800f0fa2 0x1f5c0ec8767013a 0x1604c81290f72) (w 0x26c424586790f9d 0x3c3e8802900af 0x16c42bd81d90ece 0x1f7400287d90fb6)) (q (w 0x111c3ec40058132 0xaf43ec4005800a 0x1438b81390dee 0x49c0b68088800b) (w 0x8d413187170192 0x1a5c316888511ae 0x2743e687b9092a 0x1f440c28565000a)))) (q (q (q (w 0x1f742bd821d001e 0x1d9c3eb82090fb2 0x10b4283400583b2 0x18a434987b9065e) (w 0x134446382631332 0x1f443eb8209000a 0x1d9c04e87cd001e 0x1f643ee85b103b2)) (q (w 0x1f742bd85b100ae 0x1d9c3ec800f0fa2 0x9401d400583b2 0xa610e82ef0eae) (w 0x16f401480ef0f9d 0x187419186070d02 0xdc31286290fae 0x1f440c280051152))) (q (q (w 0x7643b387d9001e 0x11a43dc400590f2 0x1f6400787d1000a 0x1f640f581d90ece) (w 0x35201dc655000b 0x22bc11780410442 0x17ac0c2846704c2 0x1ab4316861105aa)) (q (w 0x14ec50a404184d6 0x1faa02bc5690f9e 0x16612c86f3075e 0x462044c3ad07c9) (w 0x2662a7854b03f2 0x7e2077c34513c1 0x15a400887770182 0x443a687668023))))) (q (q (q (q (w 0x2fe05f802a8023 0x46008814f0ed1 0x2a12093c3ed03c1 0x39a0a7c0810532) (w 0xfcc07180e1150a 0x3861a28a3706e2 0x1a2436881fb011d 0x1a7444d868d0522)) (q (w 0x3c3b6845b09a6 0x1dcc2de8596811f 0xbc417c876b011e 0xd4c02482fb1526) (w 0x1da43bc8a85057e 0xfd41f683f3024e 0xaac3b2834507c6 0x1dd400780e10096))) (q (q (w 0x2dc1b7408f8022 0x1dd41a280e1011e 0xaf4376408f8022 0x1e8c0088775147a) (w 0x3860a2813a816f 0x21f43438a1d0899 0x101428083990976 0x54c1978201040a)) (q (w 0x1d942c2876f025e 0x1a4c269886b04e2 0x594363866d0d8a 0xefc007876d0ee6) (w 0x1dd41a280b714be 0x38e047870d0022 0x1da420182d301d5 0x1dd41a2842101c6)))) (q (q (q (w 0x299a071c0b70022 0x38c3b580e50556 0x1c34007876d0ee6 0x2dc52f83bf011e) (w 0x38e1a280110eea 0xffc1fd80df1471 0x16641a280b714be 0x1dd42de8591011e)) (q (w 0x65a047c0e30022 0x268c047876901da 0x16f4490848b0b22 0x443ba834501c6) (w 0x124a047c0b7000e 0x6cc42883f10276 0x297c0478779029e 0x1dd41a2800f016e))) (q (q (w 0x3a4081408f8022 0x2de1f085b908d6 0x443ba808f0355 0xdd41408768811f) (w 0x23c3b387650226 0x1dd40d580110eea 0xf5416740118022 0x3c0b5408f879a)) (q (w 0x221401f883281c7 0x26c11e8612807f 0x39e09f82e281cb 0x2e41aa82e305fd) (w 0x2a0a075c143076a 0xeb4203859305ee 0x95c07587028207 0x95c07586f6824f)))))) (q (q (q (q (q (w 0x40c2df812706f2 0x10c4c64127815e 0x272021c13f00ba 0x1b6202ec1270226) (w 0x82410387d7155a 0x40e2e08102813b 0x4a409f82b1050d 0x42414e81b68227)) (q (w 0xc1c37b812b0216 0x1cc0758287001a 0x71c2da87dd04d6 0x27408187d70226) (w 0x18dc191883b0d26 0x1a8c35086ab0d52 0x34c3e980570d5a 0xf9c2ad83ff0136))) (q (q (w 0x174093801108fa 0x20c412b8872801b 0x1c0c1d6800d097a 0xd742e082e30286) (w 0x10043ff40578316 0x244391804d14c2 0x274c021843f00f6 0x45408880c10a62)) (q (w 0x412b87030286 0x20442ca84c70856 0x14fc1ad88a51032 0x9043aa82970a86) (w 0x53439a8349075a 0x15c0c586a7068e 0x10e1ae818b001a 0x10e02182eb10e5)))) (q (q (q (w 0x226c41d81691245 0x16c1c3404d89a6 0x1762b4800480af 0x1ee2039c3330949) (w 0x24635c807b801a 0x240204ec04911e1 0x26f2075c7311226 0x37c3d741039356)) (q (w 0x27742d7410981b2 0x7d4026868c8217 0x49e269826b030a 0x1f1a09dc3ff0315) (w 0x3c3df41458086 0x54e1bd87c4829f 0x18400841658fce 0x5a61ba87be80c3))) (q (q (w 0x1efa0b5c3750009 0x1c520b6c7e106f6 0xe94009419786f6 0x253412641ab876e) (w 0xc3416a41b78836 0x80c0e3c1c30383 0x4bc37341d98a66 0x4c437c41338266)) (q (w 0x78606986f68263 0x297c3418a090f75 0xfc400b4201868a 0x2c149420387d6) (w 0x8d62dd8a1a840b 0x10a11ec3e107b9 0x3c394404386f2 0x9862ad8832849b))))) (q (q (q (q (w 0x8da035c14100d5 0x155c11c42378ab6 0x60623181808473 0xb5a136c00b04d9) (w 0x156c01f4281893e 0x3ae075892e807f 0x992148c4df0931 0x136c03b42658aaa)) (q (w 0x7fe22c81fe80ef 0x9f20f6c46703d9 0x15740eb427d8aaa 0x61e2b2818683af) (w 0x4211fc23f0021 0x84c00842938922 0xa5e24680108427 0x4214ec4830021))) (q (q (w 0x84400842b1890e 0x19603280108423 0x420b7c16f0021 0x69c00840af815e) (w 0x63e0c8818e8023 0x125a0bcc19102f1 0x64424941a78322 0x3060c880c0857b)) (q (w 0x8c4065821f0125 0x102049c269045e 0x7bc0c74041843e 0x84c10881ba831f) (w 0x266443089be8323 0x8ca0f7c2690412 0x1f5a108c26b0ac2 0x150c32e87b908c2)))) (q (q (q (w 0x1f6400787d106a6 0x1f5a109c2a30756 0x150c21784bf003a 0x84c22a82a306a6) (w 0x84e1d582a313f6 0x772151c0090031 0xa0c1b941dd895e 0x167406483bf0a5e)) (q (w 0x18b413b826104fa 0x1a8441d889b0d5a 0x134c2aa854f0ad6 0x32403080f284fb) (w 0xa0e2b482610182 0x922160c5d7112d 0x62124c54f0aaa 0x1ec206bc0db01ae))) (q (q (w 0x36e23981dd0d46 0x2ba0eec26904c1 0x20e438c81e904b2 0x199c23286db0a96) (w 0xc3c18d83430fc2 0x1eec33a8a391416 0x1f342eb87eb068a 0xb34219894e859b)) (q (w 0x2e41a280a30172 0x36a166c63d0f9a 0x1a0401442cf8ab6 0x1874191860705a3) (w 0x15ba169c6250c52 0x262216bc00f14ca 0x1fa4223840b0776 0xb6655082cd859a))))))) (q (q (q (q (q (q (w 0x282c0d782450e3d 0x17c00c42db868a 0x3861a280e085bb 0xb861a281b3131d) (w 0xb6e16d825f0fd5 0x1f9c06482091389 0xb8412282991472 0x1c6409582db0fc2)) (q (w 0x1be41a28839041a 0x7ac3f4864f089a 0x16ba166c2cd05b2 0x26f4268853712f6) (w 0x1594412889b0ca2 0xb6405742db830a 0x5bc46542cd859a 0x1ba0b7c29d083a))) (q (q (w 0xd1416f429d814a 0x40e081899885b3 0x50413885350db5 0xb343f686f90b12) (w 0x1fac20f8aa085c3 0x1641aa42eb84b2 0xbbe1a282ea80b3 0x28e412242f78c9e)) (q (w 0xd14170825f0fd6 0x1f82122c64f041a 0x24d40c283bf04f2 0x15ac2938523115e) (w 0x18cc412883b111a 0x2bc23e82450c5e 0x11340e480f1054e 0x9ac2aa874105ee)))) (q (q (q (w 0x1eec32782cd0fda 0x9e612b8588848b 0x20ec4f9898b0429 0x1fb4124829c842b) (w 0x37438c8343059a 0x5bc3f042498c9e 0x9243dd847d08ca 0x91632782450686)) (q (w 0x3040524249837a 0x57447f40a581e2 0x84404f81c90a6e 0x1fea0aec26b0512) (w 0x72410682a50712 0x3241b78a3905d6 0x18b42a687e302ba 0x285435183230d5a))) (q (q (w 0xb343f687df0aaa 0x6220aec3450036 0x64c01f825503be 0xefc05788590b42) (w 0x1ab4316826b06de 0x6261a286a11076 0x6240648289015d 0x18b43f1843902ba)) (q (w 0x15541248a150d5a 0xb343f682450fbe 0x6264448aa082bb 0x9e40c9c0cb14dd) (w 0x75c064818901e2 0x1e7410e8289007e 0x18b4354826b0fc6 0x2854350889b0d5a))))) (q (q (q (q (w 0x1fb412287df0aaa 0xefc42c4189859a 0x624057818501fe 0x1c00d815d0fc2) (w 0x15541248a1504d6 0xb343f682450fbe 0x73c080859482bb 0x4f40158179035a)) (q (w 0xdac12f86db0fd6 0x7c407882e1020e 0x1ab431b81f30116 0x9ac0ae83430cfa) (w 0x92450a86a11076 0x1fb412287df0aaa 0x584049408b859a 0x24e20d8185036e))) (q (q (w 0x150c0be8053071d 0x7640d782bb115e 0x4f438c80930fc2 0x94432082090db6) (w 0x7f4143836b04b6 0x1e7409482e104ce 0xd742a6826b0fc6 0xc8c356862d0c6e)) (q (w 0x1a8441d889b0d46 0x1f7c2aa8249142a 0xd0c16687ed048a 0x3c201cc03902ba) (w 0x22c34a8039089a 0x15a4060815d0686 0xe417780ae8073 0x11a411f40398c9e)))) (q (q (q (w 0x1fa43dd800f0fc2 0xc8c16840538072 0x189431484a10c3a 0x7ac24589990fbe) (w 0xb343f6826b1242 0x672045c00f0fc2 0x49c02682c90c02 0x1f9c104826b030a)) (q (w 0x1f843dd804d8116 0x14c16687ed001e 0x229c01c87e90fd6 0x7ac3f440538072) (w 0xe602982590072 0x1672029c2091385 0xd144f7408b910e 0x276022809c8127))) (q (q (w 0x27434a83430499 0x30404ec03905b2 0x21d451c8a928203 0x1a541a189a303e6) (w 0xe408081c905b2 0x2ba080c5ff068a 0x2743f4810105ee 0xd9420f81308203)) (q (w 0x1b6c48282070fd6 0x154030805f01d6 0xd144dd87e1008e 0x1fa444983bf008a) (w 0xe4024826b013a 0xe616687ed0202 0xe432784470fd1 0x1eec234804c808b)))))) (q (q (q (q (q (w 0x3c3f080450fd6 0xb343f6864f0fd2 0x193c45340458072 0x21b2022c0450072) (w 0x257a012c027004a 0x17d409b40278502 0xda023c25f04a6 0x140a01bc463030a)) (q (w 0x66c28f4049861e 0x81c4e5404d89d6 0xf7c49b405f80b6 0xf841a78394813b) (w 0x211419881fe81d7 0x72c0f341018516 0x3aa083c4e70fe2 0xd1451b85ad0632))) (q (q (w 0xf5c00b412787c2 0xe7c1ed84128263 0x4f619a8016826f 0x23f40d88363002d) (w 0x184032801882bb 0x284c4ee836c80c3 0x1962d585ad0a7e 0x62619d8337002d)) (q (w 0x5a0cdc021002d 0x97c37d41ad8766 0xfc0df80a08363 0x235c13489bf03aa) (w 0x6de19c80168143 0x285c29e81070b36 0x41e18085bb07c2 0xdcc29f82ab05b5)))) (q (q (q (w 0x64c13041bf86de 0x9fc46b826902fe 0x64e2ad821d0c5a 0xaa0e5c4c50c91) (w 0x5a018c031123e 0x73e29f85810cbe 0x1bf40c289c9037d 0x7d20dfc26904be)) (q (w 0x75618282b30616 0xd9c1e880270795 0x8ec309864303aa 0x14e40bf81850306) (w 0x34437488c50a66 0x1a8432b86ad0c5a 0x9e12986a90d26 0x1462fe8051031d))) (q (q (w 0x16ec35d8a730335 0xe8c0d6418387c2 0x28dc52f810a831f 0xbe408e410b868a) (w 0x98208ec3b706a6 0x42c0cdc0c904c6 0xd1408e820306de 0x66c1b7410b8af6)) (q (w 0x5a032c34500ca 0xadc14c8081074a 0x6b60ee87248337 0x32412c81d59072) (w 0x28dc18c82a108d6 0x236c0e2810083af 0x4062a581210472 0x18b4032810b0b95))))) (q (q (q (q (w 0x1efc2ab856b0d5a 0x91c2b483ff06f6 0x18b40eb41218a9e 0x91c2a7856b0d5a) (w 0xd141b68a5f057e 0x2bc09082cd0ab6 0x282c05380328243 0x484019c34504da)) (q (w 0x75e1bd83f8838b 0xca201cc1c50072 0x103c1928505022a 0x111400881fb01d2) (w 0x98c0be85af09a2 0x18b43498261046e 0x156c2b586ad0d52 0x5c1cf835b005e))) (q (q (w 0x67c05e866f039e 0x153c0bb826d00c2 0x4841a2865f146e 0x71601c846b0192) (w 0x84c0b782a3002d 0xd3c32f81c50c42 0x4841a2835d0072 0x75a01cc0af0016)) (q (w 0x2bc16680390336 0x7160cd83848243 0x12414b8aab03c9 0x169c2c18191009a) (w 0x49c2758151023e 0x11ac0cd834501d6 0x2c2dd815d146e 0x2c15881068093)))) (q (q (q (w 0xe601c81210092 0x32441c810b0359 0x15ac356862d06de 0x156c2a78345125e) (w 0x172c03240498072 0x15ac356862d0ad2 0xe42ad854f125e 0x19a024c0490b0a)) (q (w 0xe142ad815301b6 0x9b405e806f0066 0x1faa026c0490072 0x1343ef87e7059e) (w 0xcc13680bd00de 0x9640e280490072 0x3244e14049859a 0x24f4099836f0f7e))) (q (q (w 0xd1441c80330bae 0x1f240cd87c50412 0x1ab2019c03906f6 0x1cc42b5825d00ea) (w 0x36400c801b053a 0xdbc52f82690192 0x152c1a288390e2a 0xdec01c855b0f82)) (q (w 0xce16680330092 0x984131849b03a9 0x18b4019846b0192 0x9642a786cf0d5a) (w 0x1c72024c03908fa 0x6fc12981b10202 0x20e40bb8019053a 0xa6c0ba82ab0b32)))))))) (q (q (q (q (q (q (w 0x5c32f830311c2 0x1ab4316839f0146 0x25b4350889b0646 0xe42b586a30d6a) (w 0x31c1aa83990a96 0xd140198a37069e 0x52408c855b0016 0xd1451b834f018e)) (q (w 0xe4019847d0092 0x26c0c940498016 0x6c41c87150f82 0x1bc398856b0d5a) (w 0xd3c0bb8019017a 0x264024855b068a 0x6fa026c0390066 0x1340ba8171087a))) (q (q (w 0x15ac35686a10c5a 0x2f403787c90e62 0x5dc38a80190402 0xe41ff80991072) (w 0x1242ad8345069e 0x472019c00b0066 0x2f400c40398af6 0xf841bd82cc8093)) (q (w 0x1134051404d8066 0x175c3e44065868a 0xd1401c87c880cf 0xcc1f883eb002e) (w 0x5c0328259009a 0xce01983f107d6 0xe62e68095021d 0x136251849f0385)))) (q (q (q (w 0xa3a037c1db05a9 0x26611f80758bae 0xe641a281b90e05 0x8fc04c88170736) (w 0x2f605c86fc8133 0x1d612c8075102d 0x3c43e82570179 0x1bca05ec0750732)) (q (w 0xdc19440c78296 0x31c1cc89890e56 0x2f403a80990296 0x24842458314818f) (w 0x2a40af40d9889e 0x11744fd887d0536 0xe640a580d90836 0x31c05e80750132))) (q (q (w 0x2a606187e08133 0x9ac4128a570429 0x30e2628016817b 0x332063c0370e01) (w 0xf420189fb1526 0x52c02286f30b7e 0x5a01ec0990732 0x17040108a73013a)) (q (w 0x5c18081b28043 0x26611a81510672 0xf601e814b051d 0x5602580150119) (w 0x48a025c2bd0add 0x28e2046c3d907be 0x267c040409d8212 0x2c0dd40818532))))) (q (q (q (q (w 0x36600586ae819b 0x88a06dc00b0985 0x2c00440eb8016 0x40600581d08013) (w 0x82005c00b0321 0x1c8a010c3ad011a 0x18ec30841079072 0x43e06e89628217)) (q (w 0xb0c202411f868a 0x614115852f0206 0x18ac33683c708d2 0x205a081c2771332) (w 0x32c2e6412184b2 0xf1c04340cf819e 0x48e51c8228810f 0x382093ca0b02f5))) (q (q (w 0xeac00b40e18b62 0x21a046c3df011a 0x8fc03a408784ee 0x3c20f85148297) (w 0x9644004151868a 0x546007815102a7 0xd140a880370e89 0x14b20a8c0750296)) (q (w 0x54412c881304ae 0x16c407082d682a3 0x54a070c00f0366 0x9643f5415f801e) (w 0x7bc12c872482ef 0x3840af81771072 0x96440940b7816e 0x1d40a880b701c2)))) (q (q (q (w 0x4bc03c40b78296 0xadc00b4079878e 0x28e43f240e18532 0x6ac26085968297) (w 0x28c05c86f30b7a 0xd140498a390026 0x4e0fb80dd001e 0x95c34081e30df5)) (q (w 0x26643148255049e 0x235a051c51504d6 0x1c1c2b281850156 0x28c40187270ff2) (w 0x3c20f89210916 0x4bc08140a3868a 0x54c12c87250f92 0x8fc00780a311be))) (q (q (w 0x3b40a540138026 0xd842e1815d01d2 0xbbc051c34501c6 0xb4c46b40138026) (w 0x15940c287250fee 0x384149815304b2 0x6cc1c888391362 0x1d405b800f0026)) (q (w 0x4ec3ec4013807a 0x12203ac013007b 0x4944eb40498162 0x3ca055c157082e) (w 0x2a2403f8061131a 0x4c05585c5001a 0xa3c0aa83af0286 0x205a055c0750fd2)))))) (q (q (q (q (w 0x18b402186c9149a 0x2ac39187ad07a6 0x10e00987d91032 0x2912055c5b50241) (w 0x2c6208841705e2 0xebc0aa80430156 0x1d43f4828f0286 0x292420740438f8e)) (q (w 0x67c01789a900c6 0x2e40aa83af0286 0x3cc056806080c7 0x1fa4031898d0157) (w 0x16ec058406380ea 0x18b436488f51032 0x205c03187230f5a 0x50c1d7815505c6))) (q (q (w 0x4c3ec82570e06 0x30402180750fd2 0x225c009816a8087 0x82c3b14063808a) (w 0x31c20b84110e0e 0x3c37e80ed0092 0xeb44338a970b7e 0x18c02183ff0816)) (q (w 0x10a031c25904ae 0x3c0b44075847e 0x1d401b80450086 0xde009804300ba) (w 0x1f2c05c85b10f2d 0x10c03180370776 0x114021805d06ea 0x174022838b0026)))) (q (q (q (w 0x17421380130086 0x2a5a01bc0130086 0x10c01b806d0172 0x10a01bc25900c6) (w 0x16f44a2405d829e 0x1bd401b84bd0086 0x15ec33c40638f7a 0x1aec220801680db)) (q (w 0x3b43cd40b1856e 0xdc2e1840b05c6 0x6da05bc043008a 0xf6c2e18685024a) (w 0x63c0a185c30822 0x31e2e1814307ae 0xa412b80630f91 0x187419186070d02))) (w 0x1744cc86250c52 0x4c002837500ea 0x2dc12c875104d6 0x2984b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1067479019929772084),(2,14362280022),(4,1040457422702567571),(5,132503634845736),(6,1139536065151549513),(7,2040039),(8,8560081975006121230376),(9,14429388853),(10,69520577152638178315796614),(11,14631420108),(12,9798992004),(14,963836848294928470),(16,1139543212245655767),(17,9408924972111030304974),(18,1387175210314539013),(19,282116402763511393205277658110238964901548238450270239),(20,17046634549),(21,97867541938228),(22,69823878811472223750733972),(24,8117369121137342062644),(25,17114521721),(27,16107110453),(28,4427117198303550143053236998074961426319982596),(29,14362091606),(30,136353804124257),(31,1396182409099517959),(32,34438048591644783738028951815928656292740449247262),(33,16643981365),(34,1835104),(35,309517049897546908324474372112),(36,1220742),(37,9445854494003337920553),(38,25636626539),(39,117658214178902),(40,9408924972111030116393),(41,4169428065507590012950),(43,31434764813860839572635665),(44,1135022564751179829),(47,10921017483820714500113),(48,9799016488),(50,14430085172),(51,118208037093448),(52,1013431975908974737),(53,86321730297989),(54,77380661434281196404514857),(55,33854018585804027250221100),(56,1153054010859290769),(57,13577312604388730675217),(59,314474553079813667132507963450),(60,38387564205355027749216287),(61,1139536065151549526),(62,1013423726283423879),(63,125908846616709),(64,9408979024653212901496),(66,10537312308),(67,38386973855489924280868886),(68,1139532216121892960),(69,38387896309803694757904416),(70,1031448024693031127),(71,123315119551120690450546719),(72,1139543211977130070),(73,126458266828934),(76,1148550411231920343),(77,67),(78,9150553449942435790968),(79,767558491579603392993440219140),(80,53175407677990923663893528263642120223),(81,136905372737751),(82,9150305718972816859177),(83,16980353230),(84,1139537160098857056),(85,123705595445288),(86,15100780691),(87,426024),(88,140204713058529),(89,1333127619021185060),(90,15302025268),(93,12550823988),(94,124829523547181439458795573),(95,1031422182813761588),(96,16643432489),(97,1139541013222342862),(98,8412706204989036666932),(99,1148554810352214173),(102,12483674284),(103,1787965338030366724),(105,16979533911),(107,10671546500),(108,1148557009375469716),(109,9445872513900143394990),(114,402911936814886646432656379286385699471364),(115,139104395993247),(117,9408623198495705374772),(119,15101255837),(122,990879889623326867),(124,139102583201864),(125,77078319244940828349309135),(126,1153061707843297487),(127,113949449821391273751011369),(128,120955272724532),(131,1148554258850709534),(132,1117010915222388856),(133,1553800149451784236),(135,9150553449942234685560),(137,11806929634748820799536),(140,16912449588),(141,1753254225954763819422961832527388271059811970501207703556),(142,139104999850189),(143,1117010918779379832),(145,995413729243013270),(146,1153045214430617760),(147,77077544423133590334972052),(150,15101288500),(152,77380661380305078938337440),(153,86871888371745),(155,9445881507354026573984),(157,16643792983),(158,1085491219885859020),(162,139104864895063),(164,139103322169492),(166,125909182554260),(167,16710942792),(170,15101100189),(171,1153045214363123871),(172,4686036011203483729982),(176,107598678045244540498288645),(177,9408956492909435781240),(178,131956428710000),(179,138546787590231),(181,117655798030409),(182,126458870571110),(183,127008962027560),(184,14765670452),(185,1062975421308510260),(186,123709487816756),(188,1026915284114505769),(189,1026936177587101844),(192,108203214796074095909134377),(193,1148557009375469783),(195,128462463042712374295805999),(196,123709689569425),(197,16644833367),(198,1040455772629491847),(202,767571186850488053669044723721),(203,86869539561502),(208,9335137995816192131278),(209,38388006895682650443612191),(210,13909417045911195541545),(211,1117024664621465641),(212,1769972931565568044),(215,127008023134343),(218,206716307046501),(222,1026943868463816800),(224,33854018585813373099032620),(227,7748194942241286616875767823712300),(228,14430011444),(229,9408979014206778736845),(240,1139528363938881564),(244,4464634540571842830353),(245,2039860),(246,572023680512352297),(250,13577312605488242360361),(252,139103322169396),(254,1441221702901375008),(258,108311694327940),(262,14765711412),(264,170432825540630),(267,38387859353261304801902633),(268,38387859416312250951516198),(274,38388007003775089754226729),(275,933445177628180507861923258416),(276,14832746653),(278,102815344263220),(279,170428463366166),(284,544994935452770372),(285,224858517356590),(286,1148541615004549206),(287,2039848),(288,15369732229),(289,299617157098853710878579433489),(291,131956831363177),(293,572017632795746342),(306,38388007003782237519675484),(310,127008492937348),(311,1139547610292166804),(313,1085494519158989007),(314,126458199482487),(317,1148555357825917087),(318,532352604752107312460041986079),(320,38085258954455229361668140),(321,93700052762106296990679093),(324,170432825565206),(326,227057674674207),(328,4686022491058282995759),(330,14430027923),(334,125908510875700),(335,8560329705974398599375),(340,125358017388676),(343,8214655695967844510660144619077663),(348,8781690634858375987335),(352,139102649909301),(354,8486470663285737963668),(355,4686036011203685048382),(357,1117020816129425449),(358,17114595424),(362,33854018585804027250196524),(364,14429528197),(366,80274080735364),(367,14093983877),(370,4686036011203080994847),(371,12654934865555545899046),(372,14020088513050675093573),(375,123159731503157),(377,1153045214564819104),(378,1445722007819239446),(388,1035913684323213340),(401,3416421),(403,176480139796511),(404,131951865233461),(422,17047486590),(428,628949711434207393823413887136),(433,1153054010859167904),(456,140204444623077),(462,16912654389),(478,136353803935830),(480,1139537163924217958),(491,9445881516150522241184),(499,1139536064412590180),(517,138555176222816),(537,14698127508),(539,5111761501465224958596606862622853),(544,140204712927451),(545,118211393142943),(548,9445881510652964102334),(550,1220660),(566,9150666049822886010953),(595,1819512526996881452),(622,314470321470415540720478142508),(666,1441185968370737169),(703,9445746393866841620625),(708,88517128732700),(745,3318039),(747,16980304029),(750,3547445),(758,139647976980532),(761,3547423),(764,3252517),(773,3547433),(775,126035018231867610875183154),(776,1783483730447679532),(777,1819512527466643500),(781,1720444884026662943),(787,16644751479),(790,3547447),(795,3547457),(796,14093884498194169970750),(805,3318105),(810,14362288225),(811,3383639),(822,3514721),(826,1148536116574019782),(830,115461677007078480159907902),(831,3449191),(841,3481969),(844,140204713017569),(851,139103322128532),(858,3416445),(859,5387052824449145184297),(869,123705862881296),(870,88512699531280),(884,170430141186079),(889,16912711733),(901,118207634505758),(920,125352446599209),(922,1117012568181407864),(930,139652070621237),(936,17046683745),(941,76473782543651415709163668),(984,13872514559911377379369),(1029,13577312604388730732585),(1031,222108462784558),(1039,14093884498194169839678),(1042,3383607),(1047,16846127252),(1052,17114521759),(1053,3383679),(1055,2535603292889062655211326757535792),(1071,140204712927452),(1078,1387175209240657940),(1089,14899929238),(1094,3449209),(1096,125352446664809),(1101,3383655),(1103,14093884494344469831742),(1108,170432825565222),(1111,170432825540646),(1118,1116979577060253719),(1121,1139537163991171100),(1122,170430141087775),(1136,14430011540),(1146,1720444885033213983),(1147,1139536065151516876),(1152,126451958226985),(1154,4686036011203080994878),(1162,1153045214563803169),(1166,138553766912117),(1171,1153045214430208095),(1173,138553901416550),(1174,16912711752),(1175,131949516365865),(1181,76775054655263353682968724),(1182,10603790399),(1185,1135032458745421929),(1193,1117018059497611305),(1198,139653412757623),(1204,67402300461510731793678374),(1211,1071984270166999175),(1215,107598678076773038438522948),(1219,108312969494662),(1227,9150598490336890331256),(1233,125358419640452),(1236,9150598493085333971064),(1241,123709152272532),(1244,111225787599528250737033264),(1246,13208337187768711561257),(1247,175928370397215),(1248,309519165997544756919495245870),(1249,3800308528752095395862),(1253,10921017483819036778504),(1255,77380144830929271837294767),(1264,15101214877),(1267,139103322013844),(1274,126459139006569),(1282,38387859407305048609513501),(1285,1148544913002610895),(1302,139105000063133),(1307,14899929286),(1308,118211594543254),(1311,1148557008704381135),(1314,9408956494009484279928),(1318,210015244755038),(1348,16979828883),(1353,125908712800453),(1356,125908243038405),(1358,7674732831760427630725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe443de806d0f91 0xdd40a785b7047e 0xdc0148013000a 0x1bca009c2590086) (w 0x4c02280c70162 0x4e02180370052 0x2002014c37b0089 0x78438240378782)) (q (w 0x200c01987d08087 0x1c5c019872680bb 0x1f3401987ec80c7 0x1d619c813c80db) (w 0x2c63e980331019 0x8447b867d0239 0x2de1a2826b0026 0x1122063c2730341))) (q (q (w 0x8e2dd802300a2 0x14640080a90df9 0x2a63fc80330f9d 0x3863eb80331029) (w 0x1ee4071c0330f95 0x1c1c01986f681db 0xba425c897e81e7 0x1ee423887ce8207)) (q (w 0x4864488012823b 0x4f602280910fb5 0x1240a482591285 0x4c08e8345035e) (w 0x4c4fa8013037a 0x1f5c12c813c8297 0x9b41ec808c829f 0x52c022808d82de)))) (q (q (q (w 0x84400414f829e 0x1f843e887fd04b2 0x4a010c14b029e 0x1eea00ec021003a) (w 0x11dc090801d011a 0x91a00ec0130042 0x74009802109fa 0x5244d986f2803b)) (q (w 0x861a281af0092 0x14612c825700a1 0x11412c807b0fb5 0x48401080508243) (w 0x3240554021808a 0x18b412b82110dee 0x153c2aa856b0d5a 0x7610e801d0026))) (q (q (w 0x1a6451f84410185 0x743ee82590fb6 0x8200ec0210fa2 0x114028801d011a) (w 0x34c12c8166803b 0x14600e80218026 0x4a046c3790f89 0x28402840ab8caa)) (q (w 0x3b2050c0130ab6 0xb043e440c386f6 0x10e4028837b0caa 0x1b62028c2590026) (w 0x8f40398411028e 0x16d434c81cb095a 0x1f6c0708089001a 0x1f343ee8013027a))))) (q (q (q (q (w 0x1aa434980ab04b2 0x17407684650ad6 0x14413a854f0042 0xd8c09841218026) (w 0x4c62dd813f02ae 0x28b4005850f0021 0x183c2b8875b0b26 0x3dc210841b02b6)) (q (w 0x444030803910da 0x3d40018095012e 0x153c38b80d50272 0x1443e882750136) (w 0xa242ee86a3043a 0x5f4009826b007e 0x1ab431681211152 0x9643ed83bb0172))) (q (q (w 0x812001c5f90042 0x1f340aa8a890506 0xc067801b0156 0x93c40786110ba6) (w 0x95c12a82890086 0x1f6c3e9809b04d6 0x1ab4316818704b2 0x48410e86a11076)) (q (w 0x1ee4232856b0d52 0x9d42a780210fa2 0x1d12001c01300a2 0xc1a280130066) (w 0x1c1409c82c48017 0x95c1a2839d0e4a 0x1ab431682890192 0xcc4ae854f0ad6)))) (q (q (q (w 0x2c00980510006 0x175c05b87008023 0xa2406486a11076 0x16200dc6ad0c5a) (w 0x2f4177801b073a 0x153c2b586a104ae 0x4c028803312ba 0xc1ae801d068a)) (q (w 0x442eb86f48037 0x4c12b825906f6 0x12f437d40118006 0x1f242eb85950652) (w 0x10141cc82ed0472 0x9430c820f065a 0x61c08d84dd0352 0x26fc1e3861b0196))) (q (q (w 0x4409780a104fa 0x227c064867d049e 0x95c12a8289007e 0x1aa404d821d04d6) (w 0x17742f9862d0c6e 0xdec355866d0d5a 0x15ac350883b009a 0x144019895d0a9e)) (q (w 0x96400980030016 0x4400d800a8023 0x4c03383088017 0x4c232800300a2) (w 0x6e46188008023 0x95c00d82570021 0x964005800300a2 0xc2b480c08007)))))) (q (q (q (q (q (w 0x12449d40038026 0x110a005c345035e 0x2a643534011856a 0x34c0b3401393ce) (w 0xd8c09b80168037 0xcf400ec5bb07ae 0xc0574021828e 0xe61df80fe804b)) (q (w 0x110c38a83c70431 0x9ac0c282170556 0x46410680a70f7e 0xdec01fc0030ab6) (w 0xcc3a880439202 0xe9406380250093 0x1140018119041a 0x136001811903f2))) (q (q (w 0x6bc15a82950031 0x1f8426981ec80a3 0x13402487ed0fce 0x29c028802503f2) (w 0xd1414e8119041a 0x7aa024c0030066 0x12404e804d8006 0xd14106829d014e)) (q (w 0xa2024c0030232 0x46406980f90122 0x28b202cc0030092 0xae2000c0030002) (w 0x134c118803702fa 0x18bc045882509a2 0x281414385270a46 0x1f7201bc12b04d6)))) (q (q (q (w 0x1f438b803710be 0x150c00980010dee 0x904417835b0202 0x1954022808902e2) (w 0x11f402c87d70412 0x34c07c8627015e 0x12408c844d0ad2 0x7ac3e340018006)) (q (w 0x7ac01e40138006 0x9bc0a240378006 0x142268037008a 0x46402480010006) (w 0x2fc07540018006 0xf62a3827b006f 0x1bd420e829f0451 0xd1422a847d1202))) (q (q (w 0x220a024c003041a 0x24141df83c70e16 0x414e825f0092 0x48c10640498006) (w 0x97c3818003068a 0xc000829d0212 0x9401d826b0092 0x1f840ba892a8093)) (q (w 0x24142b583bf01fe 0x9ac2b085851202 0x2a4a02cc0030a96 0x6bc00c800900a2) (w 0xc14e81c9068a 0x6612f87028013 0x2402c87e902ea 0x13a02cc0030002))))) (q (q (q (q (w 0xebc1ac406180d2 0x24141df804f0286 0x4b40a6847d002e 0x16400287cd0f72) (w 0x1664000858504d6 0xc024844d004a 0x86c0ad802a8093 0xb540bf88af0332)) (q (w 0x182c12e825300de 0x15ac35681a50c5a 0x152c135856102b2 0x25dc35b40598006) (w 0x115405683af00fe 0x13a44968901083a 0x13f402c847d1202 0x4b400b83030b0a))) (q (q (w 0xc000844d029a 0x94c4e0850680cf 0x18dc3498287122a 0x136c35686a90412) (w 0x15ac02c83bf0792 0x1714497890502b2 0x26c2c2854b00ce 0x5c18185610b32)) (q (w 0x114226814d025a 0xc13580010276 0x26a445e836680cf 0x5c42078341077e) (w 0x640018143075e 0x1ffc156818505ce 0xcd43e3826b0ac2 0x1be001812d002e)))) (q (q (q (w 0xebc03f89770201 0x1f600c8003083a 0x403784e908fe 0x534096801700ce) (w 0xc09d8045089a 0x1ffc274807c80df 0x4037845508d2 0x11340a6812d002e)) (q (w 0x19c3e3813b008a 0xebc092406f8006 0x1bc2e280190286 0x42cc858500ce) (w 0x11340a6812d002e 0x124001813b008a 0x743ee4049804a 0xc07986cb02ea))) (q (q (w 0x4b400b833504be 0x4c43ee40678006 0x7a402e80630012 0x1b40a6806700be) (w 0x1ab4305844d0186 0x152c076847d0ad6 0x1be001855b0002 0x171437281470afd)) (q (w 0x604072407d8066 0x14dc10f822104ba 0x7c03e8113032a 0x161402f80b31396) (w 0x182c31686370162 0x15ac350889b0d5a 0x8242ad854b08fa 0xae4080401f81c2))))))) (q (q (q (q (q (q (w 0x12b41d7817d02e6 0x16c03980f3033a 0x3b423e800104be 0x5c278841d0412) (w 0x1f74096844d029a 0x18202dc0030012 0x8f402d86d90312 0x7c02e80090fba)) (q (w 0x1b4096814d002e 0x1a4c03780e10186 0x15ac35686a90c16 0x152c22680ed08fa) (w 0x26001855b0002 0x7e024802506ee 0x1c5448081e90dad 0x152c09880230042))) (q (q (w 0xa9c21b405b8002 0x1c5409f80f101ae 0x69c462815b00aa 0x10e40c280b31396) (w 0x1f14104844d0b0a 0x15ac356860b0c5a 0x156c000854b125e 0x97401340558006)) (q (w 0x63401b405d8136 0x5c412081010a8e 0x11340a68017075e 0x24b4001841d025a) (w 0x1543df805d0e2a 0x16c49787c50ad6 0x152c2c287cb0f82 0x241ae855b0002)))) (q (q (q (w 0x2400f804506f2 0xdba004c0250092 0x19414e81630212 0x7e0018005068a) (w 0x1b844cb80690031 0xde001812d0a6a 0x184c1b382af03e9 0x11ec12e82ab0502)) (q (w 0x8c278881108a6 0x6140bf87ff083a 0x231429c821f02fa 0x209432b86930dd2) (w 0x26c01b862f0c6a 0x9a4068856706ba 0x1cd41818819148a 0x1f1c0c5814d025a))) (q (q (w 0xc2268001100e 0x5c4417803c8047 0x64001844d075e 0x62c096814d0e6a) (w 0x206400f80230e46 0x422680250012 0x129a000c0030092 0x26117823302fe)) (q (w 0x7f412981c71499 0x2704405401f8ae6 0x602680008047 0x119c2b580391209) (w 0x25a407f403784d6 0xe61358467030a 0xaa01ec13500ad 0xc042402b8006))))) (q (q (q (q (w 0x15600180ba8093 0x31202dc0030391 0xc05a405d8006 0x1a6001820c80c3) (w 0x462036c0030bd9 0xc0fc406f8006 0x1f6001812c80e7 0x8b203fc0030899)) (q (w 0xc01840858006 0xe00180648063 0x124078806b05b9 0x94c12e81c080cb) (w 0xb1a035c90502b2 0x102c40b408984d6 0xc941cc883e8117 0xf3420a841100ee))) (q (q (w 0x158431c8a4d077e 0x24a03bc26b0ae6 0x1fc1a289a3000e 0xc9404340078002) (w 0x24e0fd89c2810f 0x33204ac9cf01b5 0x163428d81d309de 0x150402a8093012a)) (q (w 0xe6413480870056 0x15600084390596 0x1c8c22c80390369 0x1c06480550e36) (w 0x29c4d18035005e 0x1fc034805b004a 0x157421c83450266 0x5b43ff40078002)))) (q (q (q (w 0x4c02b86e0806b 0x114c22a817d0432 0xefc2748025053e 0x28e4074831f153a) (w 0xc441a2805100b6 0x1a405382b5146e 0xe42a2802a8073 0xa540d7898700fe)) (q (w 0x29c15a834500b6 0xdf201cc26900d2 0x7f411288070216 0x97412986c90c6e) (w 0x4bc13483c7103e 0x154401b40558ac2 0x42b0871b0e46 0x106c16189bc80af))) (q (q (w 0x1b0c3fa867f0346 0x15440f822508d2 0x15c0978269078e 0xb9202ac0010ac2) (w 0x1ffc38e8473078e 0x15600080550fde 0x3a404281050219 0x28e414a8987005e)) (q (w 0x1540d78051056a 0xeec219822900de 0x9402d807f068a 0xe2028c0690732) (w 0x65c39140398ac2 0x1c09980350072 0x24b41bd8702800f 0x144003806f04be)))))) (q (q (q (q (q (w 0x1c0b28810800f 0x5ea003c0450076 0xd143df86f50022 0x29201ac00100fe) (w 0xaa412182d90d9a 0x16c00180dd0e62 0x1bc48e825f004a 0x413581170ac2)) (q (w 0x29c00880428073 0x10e2c28069004a 0xc08f40398072 0x114003803b0072) (w 0xe6402a803e800f 0x2c000895300d2 0x2e00380250b32 0x1bc12f80890069))) (q (q (w 0xbd44df40358086 0x2c0648715127a 0x941048953006a 0x2e1bd8001000e) (w 0x254c03c810f0e45 0x1fd41a28003004a 0xef4003800b0002 0x92a003c04d008a)) (q (w 0x62c003400b830a 0xf9c3fb4007809a 0x1a01ac0010fea 0x43e7803980e6) (w 0xd201dc0010fee 0xd601d835d009a 0x152c2b080370049 0x1fcc05187f5006a)))) (q (q (q (w 0xde00080070f9e 0xd1403f807d0059 0xdc3f7802d8002 0xde00087cf000e) (w 0x1cc402c83cf1209 0xdc012807f04d6 0x1fd201ac001006a 0xd60008035009a)) (q (w 0x1f5a01bc0730121 0x40a01bc03700e6 0x23a01dc4590a9a 0x56424f89050476) (w 0x1bf401686f6807f 0x22bc01f80408087 0x26c0c282910076 0x24140ac830d093e))) (q (q (w 0xc8c356862d04d6 0x15ac35186b504ba 0x15cc2aa854d08e6 0x86c015403b806a) (w 0x10c457815b0092 0xa1412f817f0332 0x97401d801f00d6 0x18dc316860b1076)) (q (w 0x11cc2b586ad0d42 0x9ac01b806f004a 0xd42a68555000e 0xde01c806e803f) (w 0x1c01cc0ef0031 0xde01b80070146 0x1401b804d1021 0x343e3401f803e))))) (q (q (q (q (w 0xee00d801e806f 0x20ec52683cf00b1 0x1534239856b0d42 0x1fc00f855f006a) (w 0x5e201dc0250076 0x454018802b039a 0x14d2015c0010092 0x1c8c3708271064e)) (q (w 0x17041d680e700e2 0x5841bf4031800e 0x27c00485370c96 0x19cc316825d0dd2) (w 0x23d414680d10d92 0x7c2af800707fe 0x2613580350aa2 0x2784015c5470055))) (q (q (w 0x1c09f83af006b 0x201c00487230032 0x7c012803100de 0xac02e40098076) (w 0x2602680088057 0x24408808d003d 0x134c0054009809a 0x403d400b8012)) (q (w 0x7e037800700e6 0x24140278399124d 0x4419f403184ca 0x12bc041871b0fde) (w 0xbcc03b880b008e 0xa1c0948915082a 0x20ec34980250412 0x94c12e83bf0c6e)))) (q (q (q (w 0x136c35686a10d52 0x5642b58905093e 0xffc044891d1122 0x161404d800909fa) (w 0x46000800704d6 0x94005802d0ffd 0x1c008801308da 0x2427e85850b8a)) (q (w 0xc2005c0010b32 0x1408e854d095e 0x1c135800b0f9e 0x7c2c285c50ac2) (w 0x42cc800909fa 0x4600d800b809a 0xa1c12989150045 0xefc1e486370d26))) (q (q (w 0x1ab4354822709b6 0x1ec41048159120a 0x1c135802508f2 0x13f42e2800b0abe) (w 0x15a400885850012 0xda004c09b0b32 0x1c004800b06ba 0x50c01a400b8002)) (q (w 0x22c12f8703075e 0x1c00483ff0016 0x2062003c04d004a 0x1c00288110102) (w 0x2e00387ca8013 0x3b2008c3770f8d 0x11200dc7c7000e 0x46026801b0022)))))))) (q (q (q (q (q (w 0x50c3e280750039 0x3e4496401b80fa 0x2c01980110036 0x1c1a6400b8026) (w 0x7e014800a8037 0x11d413481850079 0x1fd439186e10ffe 0x401282cd009a)) (q (w 0x141a281268047 0x12402680230316 0x282c00a40238002 0xb7c01780df0cea) (w 0x18403289a302f6 0x62c002834500b6 0x8c024804d0282 0x97c03740158002))) (q (q (w 0x11438183750012 0xaa004c015009a 0x11200ac0250002 0x7c004883902d6) (w 0x17a004c01b0016 0x15ac03386ad0c16 0x1bc401855b0a9a 0x1cc01680031032)) (q (w 0x1fe423a87dd0146 0xe0008007004a 0xc1bc804d1031 0xe00380090016) (w 0x153436c81e900c5 0x1cc405480210262 0x400380250066 0x3ec02682ca8037)))) (q (q (q (w 0xeac1cf801701fa 0x6c00281830132 0xde400080250b76 0x205c0a18018800b) (w 0x13406c8075003a 0xc002807f00fa 0x52001c0090016 0x16e40254005875e)) (q (w 0x5e0128001001e 0x5c408837901c1 0x2c0048003102a 0x3c3f74003800e) (w 0x944a9846f08c6 0x162400240098002 0x97412f892d004e 0x15342ac806f0f62))) (q (q (w 0x1ef43e080ed01f2 0x26c001800901c6 0x1c012801107fe 0x2062005c0130002) (w 0x3e003800b0052 0x1c00080a90fe9 0x4e01986548023 0x9a43ff80c900a5)) (q (w 0x29c3918a0b1472 0x175c03488390266 0x1bc00987d9068a 0x1140078375004a) (w 0x3e026800b0006 0x4e00381b51031 0xa43ec89bf020d 0x1a4431b888d0026))))) (q (q (q (w 0x2400889b90d2e 0x94022832f0412 0xc022800f06ea 0x32007c04d0016) (w 0x603780730002 0xb414d82391005 0x1b440c87dd11c2 0x13a003c0070022)) (q (w 0x1ab431b8113000a 0x24019855b0ad6 0x1601285510412 0x1c00280390fb1) (w 0x3c0008011095e 0x52001c0030016 0xde400c83af0286 0x3c00580010006))) (w 0x9a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1191 32),(R u44 Z2442 44),Z3508⟩,⟨(R Z352 u69 69),(R u32 (R u30 Z1608 30) 32),Z2675,Z3789⟩,⟨(R Z668 u69 69),(R u101 Z1941 101),(R Z2880 u64 64),Z3957⟩,⟨Z943,Z2276,(R u121 Z3143 121),Z4040⟩⟩,⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1251 27) 57),Z2541,Z3570⟩,⟨(R u65 Z446 65),(R Z1734 u42 42),(R u37 (R u21 Z2719 21) 37),Z3858⟩,⟨Z771,(R u101 Z2000 101),(R u57 Z2914 57),Z3977⟩,⟨(R u92 Z1020 92),Z2358,(R Z3235 u64 64),Z4087⟩⟩,⟨⟨(R u1 Z103 1),(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2619,Z3649⟩,⟨Z502,Z1822,Z2793,Z3882⟩,⟨(R u76 Z814 76),Z2064,(R u121 Z2941 121),Z4000⟩,⟨(R u21 Z1080 21),Z2385,Z3304,(R Z4108 u100 100)⟩⟩,⟨⟨(R u76 Z175 76),(R u30 Z1519 30),Z2653,Z3727⟩,⟨Z551,(R u101 Z1901 101),Z2829,Z3915⟩,⟨Z899,(R u44 Z2177 44),(R u57 (R u27 Z3012 27) 57),Z4020⟩,⟨(R u21 Z1143 21),Z2414,Z3357,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4157,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1200 32),Z2469,Z3514⟩,⟨Z379,Z1659,Z2682,Z3821⟩,⟨(R u30 Z685 30),(R u37 Z1961 37),Z2886,Z3961⟩,⟨Z959,(R u101 Z2304 101),(R Z3179 u64 64),Z4044⟩⟩,⟨⟨(R u65 Z62 65),Z1288,Z2567,Z3577⟩,⟨Z459,(R Z1761 u100 100),(R u101 (R u85 Z2745 85) 101),Z3862⟩,⟨Z777,Z2023,(R u57 Z2919 57),Z3981⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2365,(R Z3259 u123 123),Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1490 85),Z2636,Z3660⟩,⟨Z512,(R u44 Z1836 44),Z2798,Z3886⟩,⟨Z830,(R u121 (R u106 Z2100 106) 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4004⟩,⟨(R u85 Z1103 85),Z2394,(R Z3314 u96 96),(R Z4112 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),(R u32 (R u27 Z1559 27) 32),Z2657,Z3756⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 Z1910 37),Z2838,Z3941⟩,⟨Z920,Z2211,Z3052,Z4025⟩,⟨(R u85 Z1157 85),Z2418,Z3424,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,(R Z2484 u108 108),Z3521⟩,⟨Z404,(R u37 (R u1 Z1678 1) 37),Z2691,Z3828⟩,⟨(R Z720 u94 94),(R u101 Z1986 101),Z2900,Z3967⟩,⟨Z989,(R u101 Z2316 101),(R (R Z3206 u94 94) u122 122),Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R (R u27 Z1363 27) u28 28),(R Z2589 u122 122),Z3615⟩,⟨(R u106 (R u76 Z489 76) 106),Z1787,Z2765,Z3868⟩,⟨(R u32 Z791 32),Z2029,(R u57 Z2924 57),Z3990⟩,⟨(R u85 Z1065 85),Z2369,Z3291,Z4099⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u30 Z1503 30) 32),(R Z2645 u123 123),Z3668⟩,⟨(R u27 Z531 27),(R u101 Z1889 101),Z2806,Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z2152 106),(R u57 Z2951 57),Z4010⟩,⟨(R u85 Z1112 85),Z2400,Z3325,Z4126⟩⟩,⟨⟨Z291,(R u32 Z1563 32),Z2661,Z3764⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 Z1932 101),Z2849,Z3947⟩,⟨Z927,(R (R Z2220 u108 108) u123 123),Z3105,Z4029⟩,⟨(R u85 Z1167 85),Z2425,Z3447,Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1230 u96 96),Z2488,Z3546⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1704 65) 101),(R Z2699 u100 100),Z3833⟩,⟨Z745,(R u101 Z1996 101),Z2907,Z3972⟩,⟨(R Z1011 u28 28),Z2329,Z3211,Z4083⟩⟩,⟨⟨Z88,(R u27 Z1367 27),Z2594,Z3620⟩,⟨(R u106 (R u76 Z498 76) 106),Z1810,Z2770,Z3876⟩,⟨(R u76 Z804 76),Z2051,(R u57 Z2928 57),(R Z3994 u100 100)⟩,⟨(R u85 Z1073 85),(R u106 Z2373 106),Z3296,(R Z4104 u100 100)⟩⟩,⟨⟨Z157,(R u32 (R u30 Z1513 30) 32),Z2649,Z3719⟩,⟨(R u76 Z542 76),(R u101 Z1894 101),Z2814,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u106 Z2168 106) u122 122),(R u57 Z3002 57),Z4014⟩,⟨(R u21 Z1132 21),Z2409,Z3333,Z4130⟩⟩,⟨⟨(R Z326 u5 5),Z1595,Z2665,Z3783⟩,⟨Z648,(R u101 Z1937 101),Z2856,Z3952⟩,⟨Z932,(R u44 Z2231 44),(R u57 Z3124 57),Z4033⟩,⟨(R u85 Z1171 85),Z2429,Z3491,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1193 32),(R u44 Z2453 44),Z3509⟩,⟨Z353,(R u32 (R u30 Z1609 30) 32),Z2677,Z3792⟩,⟨(R Z669 u69 69),Z1958,(R Z2881 u64 64),Z3958⟩,⟨(R u27 Z944 27),(R u37 Z2278 37),(R u121 Z3144 121),Z4041⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1268 121),Z2562,Z3572⟩,⟨(R u65 Z449 65),(R u106 Z1755 106),(R u37 (R u21 Z2720 21) 37),Z3859⟩,⟨Z772,Z2009,(R u57 Z2915 57),Z3978⟩,⟨(R u92 Z1026 92),Z2359,(R Z3236 u64 64),Z4088⟩⟩,⟨⟨(R u65 Z115 65),(R u30 (R u21 Z1449 21) 30),Z2623,Z3651⟩,⟨(R u106 Z503 106),(R u44 Z1823 44),Z2794,Z3883⟩,⟨(R u76 Z816 76),(R u57 Z2083 57),(R u121 Z2942 121),Z4001⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2388,Z3307,(R Z4109 u100 100)⟩⟩,⟨⟨(R u76 Z178 76),Z1553,Z2654,Z3730⟩,⟨Z556,(R u101 (R Z1904 u69 69) 101),Z2830,Z3916⟩,⟨Z903,(R u44 Z2179 44),(R u57 Z3013 57),Z4021⟩,⟨(R u21 Z1144 21),Z2415,Z3372,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1201,Z2481,Z3515⟩,⟨Z386,(R u37 (R u1 Z1666 1) 37),Z2684,Z3825⟩,⟨(R u30 Z687 30),(R u37 Z1970 37),Z2887,Z3962⟩,⟨Z972,(R u101 Z2310 101),Z3187,Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R Z1312 u28 28),Z2579,Z3578⟩,⟨Z476,Z1765,(R u101 (R u85 Z2746 85) 101),Z3863⟩,⟨(R u32 Z780 32),Z2025,(R u57 Z2921 57),Z3982⟩,⟨(R u85 Z1060 85),(R u106 Z2366 106),(R Z3260 u123 123),Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1493 85),(R Z2641 u123 123),Z3661⟩,⟨(R u27 Z524 27),Z1841,Z2802,Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2102 121),(R u57 Z2947 57),Z4006⟩,⟨(R u85 Z1106 85),Z2395,(R Z3316 u96 96),(R Z4113 u100 100)⟩⟩,⟨⟨(R Z272 u5 5),(R u32 (R u27 Z1560 27) 32),Z2658,Z3758⟩,⟨(R u92 (R u76 Z599 76) 92),(R u37 Z1911 37),Z2840,Z3942⟩,⟨Z922,Z2214,(R (R Z3074 u28 28) u64 64),Z4026⟩,⟨(R u85 Z1158 85),Z2420,Z3425,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1221,Z2485,Z3524⟩,⟨Z405,(R u101 (R u65 Z1692 65) 101),(R Z2696 u100 100),Z3829⟩,⟨(R Z722 u94 94),(R u101 Z1987 101),Z2903,Z3968⟩,⟨Z990,(R u101 Z2317 101),(R (R Z3207 u94 94) u122 122),Z4049⟩⟩,⟨⟨(R u65 Z70 65),(R (R u27 Z1364 27) u28 28),(R Z2591 u122 122),Z3616⟩,⟨(R u106 Z492 106),Z1788,Z2766,Z3873⟩,⟨(R u32 Z793 32),Z2030,(R u57 Z2925 57),Z3991⟩,⟨(R u85 Z1066 85),Z2370,Z3292,Z4100⟩⟩,⟨⟨Z139,(R u32 (R u30 Z1504 30) 32),(R Z2646 u123 123),Z3670⟩,⟨(R u27 Z532 27),(R u101 Z1890 101),Z2811,Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2955 57),Z4011⟩,⟨(R Z1128 u94 94),Z2401,Z3326,Z4127⟩⟩,⟨⟨(R Z296 u69 69),(R u27 Z1566 27),Z2662,Z3775⟩,⟨(R Z643 u5 5),(R u101 Z1933 101),Z2851,Z3948⟩,⟨Z929,(R (R Z2221 u108 108) u123 123),(R u57 Z3106 57),Z4030⟩,⟨(R u85 Z1168 85),Z2426,Z3467,Z4144⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,Z1235,(R u57 Z2490 57),Z3563⟩,⟨(R u65 Z437 65),Z1712,Z2700,Z3835⟩,⟨Z748,(R u101 Z1997 101),Z2908,Z3973⟩,⟨(R Z1013 u28 28),Z2345,(R Z3232 u64 64),Z4084⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u76 Z1434 76) 92),Z2615,Z3635⟩,⟨(R u76 Z499 76),Z1811,Z2778,Z3877⟩,⟨Z807,Z2052,(R u57 Z2929 57),Z3997⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2374 106),Z3298,(R Z4105 u100 100)⟩⟩,⟨⟨Z160,(R u32 (R u30 Z1514 30) 32),Z2650,Z3721⟩,⟨(R u76 Z543 76),(R u101 Z1895 101),Z2815,Z3909⟩,⟨Z883,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 (R u27 Z3003 27) 57),Z4015⟩,⟨(R u21 Z1133 21),Z2411,Z3337,Z4131⟩⟩,⟨⟨Z333,Z1599,Z2666,Z3784⟩,⟨Z651,(R u101 Z1938 101),Z2858,Z3953⟩,⟨Z933,(R u44 Z2240 44),(R u121 Z3132 121),Z4036⟩,⟨Z1182,Z2432,Z3495,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4155,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1197 32),(R Z2459 u64 64),Z3510⟩,⟨Z376,(R u32 (R u30 Z1620 30) 32),Z2678,Z3816⟩,⟨(R Z670 u69 69),(R u37 Z1959 37),(R Z2884 u64 64),Z3959⟩,⟨(R u27 Z945 27),(R u37 Z2281 37),Z3158,Z4042⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1271 121),Z2563,Z3574⟩,⟨(R u65 Z450 65),(R u106 Z1756 106),(R u101 (R u85 Z2736 85) 101),Z3860⟩,⟨Z773,Z2011,(R u57 Z2916 57),Z3979⟩,⟨(R u92 Z1033 92),(R u106 Z2361 106),Z3245,Z4089⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1484 85),Z2626,Z3652⟩,⟨(R u106 Z504 106),(R u44 Z1827 44),Z2796,Z3884⟩,⟨Z818,(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121),Z4002⟩,⟨(R u21 Z1083 21),Z2390,(R Z3312 u96 96),(R Z4110 u100 100)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1557 32),Z2655,Z3742⟩,⟨(R u76 Z593 76),(R u37 Z1907 37),Z2832,Z3917⟩,⟨Z906,Z2188,(R u57 (R u27 Z3014 27) 57),(R Z4022 u100 100)⟩,⟨Z1154,Z2416,Z3384,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1202 32),(R Z2482 u108 108),Z3517⟩,⟨Z401,(R u37 (R u1 Z1672 1) 37),Z2686,Z3826⟩,⟨(R Z718 u94 94),(R u37 Z1972 37),Z2891,Z3963⟩,⟨Z981,(R u101 Z2311 101),Z3198,Z4046⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1339 u94 94) u122 122),Z2586,Z3579⟩,⟨(R u76 Z486 76),Z1773,Z2753,Z3864⟩,⟨(R u32 Z785 32),Z2026,(R u57 Z2922 57),Z3983⟩,⟨(R u85 Z1062 85),(R u106 Z2367 106),(R Z3262 u123 123),Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R Z1496 u94 94),(R Z2642 u123 123),Z3663⟩,⟨(R u27 Z528 27),(R u37 Z1885 37),Z2803,Z3897⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2106 121),(R u57 Z2948 57),Z4008⟩,⟨(R u85 Z1108 85),Z2398,Z3321,Z4124⟩⟩,⟨⟨Z284,(R u32 Z1561 32),Z2659,Z3762⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 Z1913 37),Z2841,Z3943⟩,⟨Z924,(R (R Z2217 u108 108) u123 123),(R u92 Z3096 92),Z4027⟩,⟨(R u85 Z1159 85),Z2421,Z3428,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,(R Z2486 u108 108),Z3525⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1698 65) 101),(R Z2697 u100 100),Z3830⟩,⟨(R Z723 u94 94),(R u101 Z1988 101),Z2904,(R Z3969 u100 100)⟩,⟨Z992,(R u101 Z2320 101),(R (R Z3209 u94 94) u122 122),(R Z4079 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u27 Z1365 27) u28 28),(R Z2592 u122 122),Z3617⟩,⟨(R u106 Z495 106),Z1808,Z2767,Z3874⟩,⟨(R u32 Z797 32),Z2045,(R u57 Z2926 57),Z3992⟩,⟨(R u85 Z1068 85),Z2371,Z3293,Z4101⟩⟩,⟨⟨Z141,(R u32 (R u30 Z1511 30) 32),Z2647,Z3677⟩,⟨(R Z534 u12 12),(R u101 Z1891 101),Z2812,Z3904⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3000 57),Z4012⟩,⟨(R u21 Z1130 21),Z2402,Z3327,Z4128⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1571 27),Z2663,Z3776⟩,⟨Z645,(R u101 Z1934 101),Z2852,(R Z3949 u100 100)⟩,⟨Z930,(R u44 Z2228 44),(R u57 Z3117 57),Z4031⟩,⟨(R u85 Z1169 85),Z2427,Z3473,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1239 27) 57),(R u121 Z2516 121),Z3564⟩,⟨(R u65 Z440 65),Z1724,(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨Z749,(R u101 Z1998 101),Z2909,Z3974⟩,⟨(R Z1014 u28 28),(R Z2351 u42 42),(R Z3233 u64 64),Z4085⟩⟩,⟨⟨(R u1 Z99 1),(R u92 (R u76 Z1436 76) 92),Z2616,Z3639⟩,⟨(R u106 (R u76 Z500 76) 106),(R Z1813 u100 100),Z2790,Z3880⟩,⟨(R u76 Z808 76),Z2057,(R u121 Z2939 121),Z3998⟩,⟨Z1076,Z2379,Z3301,(R Z4106 u100 100)⟩⟩,⟨⟨(R Z163 u12 12),(R u32 (R u30 Z1515 30) 32),Z2651,Z3722⟩,⟨(R u76 Z545 76),(R u101 Z1896 101),Z2823,Z3913⟩,⟨Z896,Z2170,(R u57 Z3010 57),Z4016⟩,⟨(R u21 Z1141 21),Z2412,Z3339,Z4132⟩⟩,⟨⟨Z344,(R (R Z1600 u91 91) u96 96),Z2667,Z3786⟩,⟨(R Z665 u69 69),(R u101 Z1939 101),Z2859,Z3954⟩,⟨Z936,(R u44 (R (R Z2247 u12 12) u42 42) 44),(R u121 Z3137 121),Z4037⟩,⟨(R u32 Z1187 32),Z2434,Z3500,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1199 32),Z2465,Z3512⟩,⟨Z378,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2680,Z3817⟩,⟨Z671,(R u37 Z1960 37),(R Z2885 u64 64),Z3960⟩,⟨(R u27 Z954 27),(R u37 Z2291 37),(R u30 Z3178 30),Z4043⟩⟩,⟨⟨(R u1 Z45 1),(R Z1282 u91 91),Z2565,Z3575⟩,⟨Z455,(R u106 Z1758 106),(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨Z775,Z2017,(R u57 Z2918 57),Z3980⟩,⟨Z1038,(R u106 Z2362 106),(R Z3258 u123 123),Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),Z2630,Z3653⟩,⟨(R u106 Z505 106),Z1831,Z2797,Z3885⟩,⟨(R u76 Z821 76),(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121),Z4003⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2392,(R Z3313 u96 96),(R Z4111 u100 100)⟩⟩,⟨⟨(R u76 Z184 76),(R u32 (R u27 Z1558 27) 32),Z2656,Z3752⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 Z1908 37),Z2837,Z3940⟩,⟨Z908,Z2196,(R u57 (R u27 Z3015 27) 57),Z4024⟩,⟨(R u85 Z1156 85),Z2417,Z3397,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1205,(R Z2483 u108 108),Z3519⟩,⟨Z402,(R u37 (R u1 Z1677 1) 37),Z2688,Z3827⟩,⟨Z719,(R u101 Z1985 101),Z2896,Z3964⟩,⟨(R Z983 u91 91),(R u101 Z2313 101),(R Z3205 u122 122),Z4047⟩⟩,⟨⟨(R u65 Z68 65),(R (R u27 Z1362 27) u28 28),(R Z2588 u122 122),Z3614⟩,⟨(R u76 Z488 76),Z1782,Z2764,Z3866⟩,⟨(R u32 Z787 32),Z2028,(R u57 Z2923 57),Z3984⟩,⟨(R u85 Z1064 85),(R u106 Z2368 106),(R Z3263 u123 123),Z4098⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u30 Z1501 30) 32),(R Z2644 u123 123),Z3665⟩,⟨(R u27 Z529 27),(R u37 (R Z1888 u5 5) 37),Z2804,Z3898⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z2148 106),(R u57 Z2950 57),Z4009⟩,⟨(R u85 Z1109 85),Z2399,Z3322,Z4125⟩⟩,⟨⟨Z288,(R u32 Z1562 32),Z2660,Z3763⟩,⟨(R u92 (R u76 Z608 76) 92),Z1931,Z2842,Z3944⟩,⟨Z925,(R (R Z2219 u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4028⟩,⟨(R u85 Z1166 85),Z2424,Z3445,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1229 u96 96),(R Z2487 u108 108),Z3540⟩,⟨(R u1 Z421 1),(R u101 (R u65 Z1703 65) 101),(R Z2698 u100 100),Z3832⟩,⟨Z724,(R u101 Z1995 101),Z2906,Z3971⟩,⟨(R Z1010 u28 28),Z2325,(R (R Z3210 u94 94) u122 122),(R Z4080 u100 100)⟩⟩,⟨⟨Z87,(R (R u27 Z1366 27) u28 28),(R Z2593 u122 122),Z3619⟩,⟨(R u76 Z496 76),Z1809,Z2768,Z3875⟩,⟨(R Z799 u12 12),Z2046,(R u57 Z2927 57),(R Z3993 u100 100)⟩,⟨(R u85 Z1069 85),(R u106 Z2372 106),Z3295,Z4102⟩⟩,⟨⟨Z151,(R u32 (R u30 Z1512 30) 32),Z2648,Z3716⟩,⟨(R u76 Z539 76),(R u101 Z1892 101),Z2813,(R Z3906 u100 100)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3001 57),Z4013⟩,⟨(R u21 Z1131 21),Z2404,Z3328,Z4129⟩⟩,⟨⟨Z305,(R u27 Z1572 27),Z2664,Z3780⟩,⟨Z647,(R u101 Z1936 101),Z2855,Z3951⟩,⟨Z931,(R u44 Z2229 44),(R u57 Z3118 57),Z4032⟩,⟨(R u85 Z1170 85),Z2428,Z3488,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1248 27) 57),Z2537,Z3568⟩,⟨(R u65 Z443 65),Z1728,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z756,(R u101 Z1999 101),Z2910,Z3976⟩,⟨(R Z1015 u28 28),(R u106 Z2356 106),(R Z3234 u64 64),Z4086⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u76 Z1440 76) 92),Z2618,Z3641⟩,⟨(R u106 (R u76 Z501 76) 106),(R Z1814 u100 100),Z2791,Z3881⟩,⟨(R u76 Z810 76),(R Z2060 u100 100),(R u121 Z2940 121),Z3999⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2382,Z3302,(R Z4107 u100 100)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 (R u30 Z1516 30) 32),Z2652,Z3724⟩,⟨(R u76 Z547 76),(R u101 Z1898 101),Z2824,Z3914⟩,⟨Z898,(R u44 Z2175 44),(R u57 Z3011 57),Z4017⟩,⟨(R u21 Z1142 21),Z2413,Z3341,Z4133⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1601 u91 91) u96 96),Z2674,Z3787⟩,⟨(R Z666 u69 69),(R u101 Z1940 101),Z2863,Z3956⟩,⟨(R u27 Z941 27),(R u44 (R (R Z2249 u12 12) u42 42) 44),(R u121 Z3138 121),(R Z4038 u100 100)⟩,⟨(R u32 Z1190 32),Z2435,Z3501,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
