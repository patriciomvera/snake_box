import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738356260913) (lf 139104127590573) (lf 109962437656616)) (node (lf 3557007381) (lf 14027432077) (lf 2039929) (lf 139651399532616)) (node (lf 95119098552453) (lf 16846135515) (lf 3326235) (lf 95119098552453)) (node (lf 97318390276241) (lf 108203214782563847118569510) (lf 3375473) (lf 97318390276241))) (node (node (lf 11074183301) (lf 125907840344261) (lf 132507192058063) (lf 125356405981236)) (node (lf 14429708439) (lf 16040714439) (lf 2072701) (lf 139653010145376)) (node (lf 15503581351) (lf 16980353229) (lf 3350935) (lf 15503581351)) (node (lf 103915996995733) (lf 62129454243881) (lf 3375485) (lf 103915996995733))) (node (node (lf 4899020807) (lf 7896134315035445444742) (lf 141303419347153) (lf 1925184)) (node (lf 121506840682637) (lf 132505178579089) (lf 14093884496544902398014) (lf 16913358972)) (node (lf 1925295) (lf 69825364418639) (lf 3342667) (lf 1925295)) (node (lf 532521) (lf 128108608430249) (lf 123154966773776) (lf 532521))) (node (node (lf 113809185431687) (lf 12175328519692063703106) (lf 2056419) (lf 16107724912)) (node (lf 53330676293663) (lf 52232641470487) (lf 1157564759124345056) (lf 53330676293663)) (node (lf 7449485359) (lf 1876069) (lf 3514795) (lf 7449485359)) (node (lf 68723570745373) (lf 1958123) (lf 139648446742556) (lf 68723570745373)))) (node (node (node (lf 1204359) (lf 565315) (lf 1957999) (lf 126455112319016)) (node (lf 99516339626117) (lf 6376005711) (lf 2056315) (lf 15772336214)) (node (lf 125905424130181) (lf 68725987057755) (lf 3309863) (lf 125905424130181)) (node (lf 3557187603) (lf 131407143297191) (lf 3482023) (lf 3557187603))) (node (node (lf 1543577607) (lf 15369543813) (lf 8855513644349823500462) (lf 131953475846196)) (node (lf 1261025489326342152) (lf 62127843434569) (lf 14020088513050138345532) (lf 136354743648356)) (node (lf 89464347790445215167578120) (lf 1826911) (lf 3227973) (lf 89464347790445215167578120)) (node (lf 99517749035156) (lf 62129454227529) (lf 3473789) (lf 99517749035156))) (node (node (lf 4899282953) (lf 12101532530700077023300) (lf 8892402629997261095088) (lf 17046683712)) (node (lf 86441664369572614550798358) (lf 8855446076609906966728) (lf 140754603065566) (lf 139654083887216)) (node (lf 4094009381) (lf 140202699612319) (lf 3424599) (lf 4094009381)) (node (lf 94905178124558541550665754) (lf 136904835899561) (lf 98966515908636) (lf 94905178124558541550665754))) (node (node (lf 97316511015053) (lf 1695939) (lf 1859763) (lf 16913031292)) (node (lf 4362346513) (lf 12618104419007622332438) (lf 3227907) (lf 4362346513)) (node (lf 11879702695) (lf 107598678058756990325784612) (lf 3424613) (lf 11879702695)) (node (lf 103915996946589) (lf 68727060930661) (lf 117658348077086) (lf 103915996946589)))) (node (node (node (lf 1089541) (lf 1614019) (lf 69826572574799) (lf 138549740404776)) (node (lf 810733704834072708) (lf 5302181903) (lf 8523833435) (lf 139652339056726)) (node (lf 1368103) (lf 68725718491165) (lf 3309867) (lf 1368103)) (node (lf 1532083) (lf 1071984270166769830) (lf 3408249) (lf 1532083))) (node (node (lf 9597689991) (lf 56630151028807) (lf 13577312605488510992432) (lf 548928)) (node (lf 10404368998033204142098) (lf 53331750363153) (lf 1153060609606910172) (lf 15772467302)) (node (lf 1044931881915957412) (lf 53332690001999) (lf 3424585) (lf 1044931881915957412)) (node (lf 1458326) (lf 66528037642281) (lf 3408255) (lf 1458326))) (node (node (lf 110512261111941) (lf 13490512069) (lf 958563) (lf 14362894422)) (node (lf 122606218043535) (lf 5839151123) (lf 141304359002337) (lf 122606218043535)) (node (lf 12684992677) (lf 53332690051105) (lf 3178845) (lf 12684992677)) (node (lf 1548349) (lf 132506789159081) (lf 109961632350236) (lf 1548349))) (node (node (lf 7674638256168252850312) (lf 5436448837) (lf 8121131109) (lf 123158724870216)) (node (lf 123705863954577) (lf 1761481) (lf 3350935) (lf 123705863954577)) (node (lf 1450033) (lf 1062977070778040516) (lf 3408231) (lf 1450033)) (node (lf 1135011022429913260) (lf 68726792429645) (lf 11274616867) (lf 1135011022429913260)))) (node (node (node (lf 4630814725) (lf 1613893) (lf 110620845065368920025317422) (lf 13087703092)) (node (lf 5838659591) (lf 14966989007) (lf 16980598971) (lf 15772418144)) (node (lf 127005338443943) (lf 16980353243) (lf 3178813) (lf 127005338443943)) (node (lf 33538661834789) (lf 66527500755045) (lf 3506553) (lf 33538661834789))) (node (node (lf 11208417415) (lf 56630687883271) (lf 141303419363565) (lf 15033172032)) (node (lf 102815008776339) (lf 123709085573265) (lf 1153060608667254972) (lf 139653412798566)) (node (lf 483375) (lf 53332689936415) (lf 3195211) (lf 483375)) (node (lf 4362510377) (lf 128108608659625) (lf 3539327) (lf 4362510377))) (node (node (lf 95117487743109) (lf 13490495625) (lf 1007715) (lf 15302418532)) (node (lf 1318945) (lf 14832787605) (lf 141304224751841) (lf 1318945)) (node (lf 1433647) (lf 1585320401323032608) (lf 3408225) (lf 1433647)) (node (lf 68723839311917) (lf 893035) (lf 126454307012636) (lf 68723839311917))) (node (node (lf 14161207443) (lf 7315497029) (lf 8121147479) (lf 15772221512)) (node (lf 55528894341157) (lf 2040009) (lf 3375385) (lf 55528894341157)) (node (lf 62126769446929) (lf 1892455) (lf 3309933) (lf 62126769446929)) (node (lf 69823216705567) (lf 132507057823917) (lf 98967321215016) (lf 69823216705567))))) (node (node (node (node (lf 1106053) (lf 4362575921) (lf 8855504637150434525356) (lf 117659019165736)) (node (lf 99516339626131) (lf 15906480325) (lf 1693419988264583272) (lf 123159664394326)) (node (lf 125905692598437) (lf 14967070875) (lf 3522847) (lf 125905692598437)) (node (lf 132503030833321) (lf 131407277777063) (lf 3408241) (lf 132503030833321))) (node (node (lf 13221798021) (lf 15369576645) (lf 132507192058031) (lf 126455917625396)) (node (lf 14429642887) (lf 16040845519) (lf 14020088513050675347548) (lf 126459138850916)) (node (lf 15503515783) (lf 14832738461) (lf 3522881) (lf 15503515783)) (node (lf 103915996881045) (lf 66527500755017) (lf 3391869) (lf 103915996881045))) (node (node (lf 4899020805) (lf 1646665) (lf 141303419347121) (lf 16107044928)) (node (lf 8117288054694580748428) (lf 123709085524113) (lf 1153061709118554334) (lf 17047576702)) (node (lf 1925307) (lf 69825364418591) (lf 3359055) (lf 1925307)) (node (lf 991297) (lf 136905372803301) (lf 136349106503696) (lf 991297))) (node (node (lf 96217938927759) (lf 1695949) (lf 2056403) (lf 16643981379)) (node (lf 4362346525) (lf 12618104422856248672326) (lf 3162371) (lf 4362346525)) (node (lf 4228243495) (lf 59930162274341) (lf 3539297) (lf 4228243495)) (node (lf 95507501207548606221221916) (lf 1925347) (lf 92369580261406) (lf 95507501207548606221221916)))) (node (node (node (lf 1597575) (lf 581699) (lf 69826572574823) (lf 15771959336)) (node (lf 10537312389) (lf 7449747535) (lf 8523849851) (lf 131955757547606)) (node (lf 125906229502117) (lf 53332555816989) (lf 3375401) (lf 125906229502117)) (node (lf 1482931) (lf 1071984270166999238) (lf 3391859) (lf 1482931))) (node (node (lf 2617368583) (lf 8412634141899923931268) (lf 9372026984762365821102) (lf 136351522422836)) (node (lf 17044376608787) (lf 62128917192783) (lf 14020088509751603462204) (lf 138553766936676)) (node (lf 97318121824421) (lf 53332690034775) (lf 3293509) (lf 97318121824421)) (node (lf 846776247694688404) (lf 62129454227497) (lf 3506557) (lf 846776247694688404))) (node (node (lf 92918464454791) (lf 12101532526851584983048) (lf 9445818464107209818288) (lf 13422362691)) (node (lf 86441664369572614550765582) (lf 8855378520966094717072) (lf 140204511707358) (lf 138555109113976)) (node (lf 7315234853) (lf 140202699514015) (lf 3473751) (lf 7315234853)) (node (lf 12685107355) (lf 128108474212521) (lf 10469507100) (lf 12685107355))) (node (node (lf 6493974569610265067656) (lf 1925327) (lf 1728691) (lf 17046683715)) (node (lf 6509830161) (lf 12618104422856248573974) (lf 3252619) (lf 6509830161)) (node (lf 11745419407) (lf 130307766132901) (lf 3457381) (lf 11745419407)) (node (lf 139100905971885) (lf 62129722662989) (lf 123155906297886) (lf 139100905971885)))) (node (node (node (lf 2483101701) (lf 1630403) (lf 69826572574767) (lf 139649252048936)) (node (lf 1237015) (lf 7449731087) (lf 8523833403) (lf 125359358771296)) (node (lf 10846892702916925472774) (lf 12839366271999406604316) (lf 3326251) (lf 10846892702916925472774)) (node (lf 1466515) (lf 1071983720075411622) (lf 3424633) (lf 1466515))) (node (node (lf 10134560903) (lf 56630687899719) (lf 13577312605488242360368) (lf 1597504)) (node (lf 87421711769747) (lf 62127843385361) (lf 1153060609606910140) (lf 131956831289446)) (node (lf 1044928033423917192) (lf 69825498701911) (lf 3457353) (lf 1044928033423917192)) (node (lf 11946737814) (lf 62129453998121) (lf 3441023) (lf 11946737814))) (node (node (lf 110512261177481) (lf 15638012103) (lf 958547) (lf 15033172035)) (node (lf 720663361889681550) (lf 1794259) (lf 141304358969585) (lf 720663361889681550)) (node (lf 15906218149) (lf 1585320401457348688) (lf 3277149) (lf 15906218149)) (node (lf 68723839311931) (lf 136904835670185) (lf 117658213859356) (lf 68723839311931))) (node (node (lf 7674638256168252833928) (lf 6241787981) (lf 8389566565) (lf 125357748158536)) (node (lf 303139) (lf 2040023) (lf 3416479) (lf 303139)) (node (lf 62125695688745) (lf 1062977070778040484) (lf 3424615) (lf 62125695688745)) (node (lf 1135011022429847708) (lf 68726792429613) (lf 12080021539) (lf 1135011022429847708)))) (node (node (node (lf 9463472261) (lf 55530505183301) (lf 110621361578709332567638062) (lf 109963242962996)) (node (lf 10671546515) (lf 16040730831) (lf 17114816731) (lf 131956428636256)) (node (lf 11342766215) (lf 14832853149) (lf 3211583) (lf 11342766215)) (node (lf 4094074901) (lf 57731273498697) (lf 3539321) (lf 4094074901))) (node (node (lf 13355901063) (lf 127007083520135) (lf 132507192107217) (lf 15301640256)) (node (lf 120407194820755) (lf 132505178595473) (lf 2089087) (lf 16108052592)) (node (lf 10994736881380318609442) (lf 69825498701855) (lf 3244363) (lf 10994736881380318609442)) (node (lf 532533) (lf 136905372803303) (lf 92368640737296) (lf 532533))) (node (node (lf 95118293082253) (lf 14027399305) (lf 1007699) (lf 15436636262)) (node (lf 2214846493) (lf 1810581) (lf 141304224686305) (lf 2214846493)) (node (lf 3288719399) (lf 6913040483) (lf 3440993) (lf 3288719399)) (node (lf 68723839311901) (lf 909419) (lf 10469859356) (lf 68723839311901))) (node (node (lf 7748434236364146507923) (lf 7315628109) (lf 8523800679) (lf 131954818023496)) (node (lf 88253503491431971867082756) (lf 16711950537) (lf 3424537) (lf 88253503491431971867082756)) (node (lf 97318524493969) (lf 108203214782563847118798918) (lf 3211631) (lf 97318524493969)) (node (lf 11732417495893935505438) (lf 139104396091597) (lf 11274813480) (lf 11732417495893935505438))))) (node (node (node (node (lf 1204357) (lf 11806208975238779502624) (lf 9298240007368015970476) (lf 123156577386536)) (node (lf 10537312403) (lf 15906611405) (lf 17249018089) (lf 125358687682646)) (node (lf 99517145063557) (lf 9224371956933029675162) (lf 3326245) (lf 99517145063557)) (node (lf 132503030800529) (lf 128108608413863) (lf 3441009) (lf 132503030800529))) (node (node (lf 7231862348606289805445) (lf 125907571875973) (lf 140203907735727) (lf 12080472116)) (node (lf 963857191810515078) (lf 1712209) (lf 14020088513050675347516) (lf 15772450916)) (node (lf 1035923583082487942) (lf 16980353181) (lf 3547567) (lf 1035923583082487942)) (node (lf 103366241173668) (lf 57731273269289) (lf 3416479) (lf 103366241173668))) (node (node (lf 2751602697) (lf 44535120453701) (lf 132507057660081) (lf 16643981376)) (node (lf 8117414157133615939732) (lf 132505178546321) (lf 140754603163886) (lf 136355548954736)) (node (lf 128655344124076) (lf 140202833862875) (lf 3359063) (lf 128655344124076)) (node (lf 991273) (lf 132506789388489) (lf 86871887822876) (lf 991273))) (node (node (lf 113810124972175) (lf 1679555) (lf 2056371) (lf 16644595832)) (node (lf 6509830173) (lf 12617996332616565440534) (lf 3187075) (lf 6509830173)) (node (lf 7449468967) (lf 107598678076773038304280644) (lf 3375461) (lf 7449468967)) (node (lf 103916399665309) (lf 2056427) (lf 98966650126366) (lf 103916399665309)))) (node (node (node (lf 1597587) (lf 680003) (lf 62129856897103) (lf 131952670539816)) (node (lf 12147990677) (lf 6375989319) (lf 8389615707) (lf 136353804124246)) (node (lf 125906229436549) (lf 68725987057741) (lf 3162411) (lf 125906229436549)) (node (lf 12550840499) (lf 1071984270166999206) (lf 3252619) (lf 12550840499))) (node (node (lf 2617434119) (lf 1630279) (lf 1974385) (lf 138550545711156)) (node (lf 32437673631771) (lf 53331750395977) (lf 141304224653501) (lf 139653278580836)) (node (lf 92919941079177) (lf 69825498701915) (lf 3375433) (lf 92919941079177)) (node (lf 103366241058964) (lf 66527500738633) (lf 3359103) (lf 103366241058964))) (node (node (lf 110512261111943) (lf 12101532530700077023240) (lf 9445818464106941382832) (lf 13423370312)) (node (lf 122606352326807) (lf 1728595) (lf 141304359002361) (lf 139654620758136)) (node (lf 7315365933) (lf 9371954918371161194702) (lf 3490135) (lf 7315365933)) (node (lf 16845873339) (lf 136905372803273) (lf 10469531676) (lf 16845873339))) (node (node (lf 7674638247921714299016) (lf 1794243) (lf 137454121795762) (lf 17047249022)) (node (lf 6510092321) (lf 14430036119) (lf 3293443) (lf 6510092321)) (node (lf 16040452263) (lf 128108474179749) (lf 3506533) (lf 16040452263)) (node (lf 139100905971869) (lf 68727060930637) (lf 136350046027806) (lf 139100905971869)))) (node (node (node (lf 4630585349) (lf 1728707) (lf 69826438291535) (lf 12080119860)) (node (lf 5838659603) (lf 100949364644900102929432590) (lf 17114833147) (lf 126458870415456)) (node (lf 11745435815) (lf 12839492372788972978204) (lf 3375413) (lf 11745435815)) (node (lf 1482805) (lf 1908841) (lf 3449251) (lf 1482805))) (node (node (lf 11208302727) (lf 47833655336967) (lf 13577312604388730732592) (lf 13422362688)) (node (lf 102815008792731) (lf 62128917192721) (lf 1153060609606779068) (lf 136354877866086)) (node (lf 1044931881915957384) (lf 53332690001951) (lf 3490121) (lf 1044931881915957384)) (node (lf 1360022) (lf 132506789404901) (lf 3473791) (lf 1360022))) (node (node (lf 900812293645844612) (lf 13490512009) (lf 1007735) (lf 15033983072)) (node (lf 999887088878043278) (lf 1728659) (lf 141304358969569) (lf 999887088878043278)) (node (lf 12684992653) (lf 1585320401457348640) (lf 3318163) (lf 12684992653)) (node (lf 68723570860061) (lf 8855486620552901755048) (lf 123155772080156) (lf 68723570860061))) (node (node (lf 10134659219) (lf 7315529805) (lf 8389566517) (lf 126457259802696)) (node (lf 319523) (lf 1843401) (lf 3547567) (lf 319523)) (node (lf 62126769446959) (lf 1044961022799544484) (lf 3457383) (lf 62126769446959)) (node (lf 69823350956091) (lf 110016382146554406048989228) (lf 524323) (lf 69823350956091)))) (node (node (node (lf 11074084997) (lf 55530236715013) (lf 110621361574202983892762670) (lf 117659824472116)) (node (lf 14429642899) (lf 14027448463) (lf 17114816699) (lf 136354475212896)) (node (lf 15503532199) (lf 16980386013) (lf 3309887) (lf 15503532199)) (node (lf 93091568025196665124454420) (lf 66528037642343) (lf 3187075) (lf 93091568025196665124454420))) (node (node (lf 13356032135) (lf 127008023109831) (lf 141303419363505) (lf 15435874368)) (node (lf 1286173) (lf 132506252353741) (lf 14093884496544902529118) (lf 16643981419)) (node (lf 1433773) (lf 69825364451415) (lf 3260747) (lf 1433773)) (node (lf 434217) (lf 132506789404841) (lf 98965710602256) (lf 434217))) (node (node (lf 112710479126669) (lf 15638012041) (lf 811091) (lf 1925187)) (node (lf 4362346527) (lf 120960373522580) (lf 141303956250849) (lf 4362346527)) (node (lf 4228259887) (lf 15504023779) (lf 3473761) (lf 4228259887)) (node (lf 68723570810925) (lf 1007723) (lf 131951865233436) (lf 68723570810925))) (node (node (lf 1220629) (lf 14027432133) (lf 8523800663) (lf 136352864600136)) (node (lf 88255274378863047984037892) (lf 136354475983048) (lf 3473689) (lf 88255274378863047984037892)) (node (lf 132503030849705) (lf 108203214782563847118798886) (lf 3285391) (lf 132503030849705)) (node (lf 11732696719620923932702) (lf 139104396091565) (lf 11274838056) (lf 11732696719620923932702))))) (node (node (node (node (lf 1597573) (lf 1597507) (lf 9298226494919463764140) (lf 125355600674856)) (node (lf 12147925139) (lf 5436465223) (lf 17181909224) (lf 126458199326806)) (node (lf 125906229469349) (lf 1810525) (lf 3211559) (lf 125906229469349)) (node (lf 1466419) (lf 127008828350631) (lf 3457393) (lf 1466419))) (node (node (lf 1105927) (lf 13758931077) (lf 140203773452463) (lf 15772057652)) (node (lf 270345) (lf 53331750412361) (lf 14020088513050675216444) (lf 131956697071716)) (node (lf 1384489) (lf 9298167940976811278492) (lf 3178821) (lf 1384489)) (node (lf 103366241173652) (lf 66528037642341) (lf 3441021) (lf 103366241173652))) (node (node (lf 4899086345) (lf 57729796874311) (lf 9445818464107210014896) (lf 16912449600)) (node (lf 8117414157133615890572) (lf 132506252353681) (lf 140754603163870) (lf 138554572243056)) (node (lf 4094042157) (lf 123710025195679) (lf 3408215) (lf 4094042157)) (node (lf 4228358203) (lf 132506789388457) (lf 92369446043676) (lf 4228358203))) (node (node (lf 113811198828687) (lf 1794253) (lf 1859795) (lf 16912449603)) (node (lf 53330676293661) (lf 12618104422856248672278) (lf 3195139) (lf 53330676293661)) (node (lf 7449600047) (lf 107598678076773038304280612) (lf 3391845) (lf 7449600047)) (node (lf 139100906021045) (lf 1941613) (lf 10603724830) (lf 139100906021045)))) (node (node (node (lf 106662426886276) (lf 811075) (lf 62129856897071) (lf 136350717116456)) (node (lf 12147925125) (lf 7449731143) (lf 8389615675) (lf 138552827412566)) (node (lf 1026915284316102788) (lf 68725987057693) (lf 3195179) (lf 1026915284316102788)) (node (lf 12148170899) (lf 1044962122311188646) (lf 3375481) (lf 12148170899))) (node (node (lf 4764917767) (lf 47834058006599) (lf 13577312605488510992464) (lf 139650057355316)) (node (lf 50029859676187) (lf 62128917192777) (lf 139104127525053) (lf 15435915366)) (node (lf 792726454291169416) (lf 53332690034719) (lf 3408201) (lf 792726454291169416)) (node (lf 1458342) (lf 57731139051561) (lf 3383707) (lf 1458342))) (node (node (lf 92918464454789) (lf 12101532530700077006856) (lf 1007733) (lf 14362001475)) (node (lf 122606218076311) (lf 6107619411) (lf 141304359002353) (lf 139654889193596)) (node (lf 15906250925) (lf 1843297) (lf 3539287) (lf 15906250925)) (node (lf 1126003273486450842) (lf 136905372803241) (lf 13087506460) (lf 1126003273486450842))) (node (node (lf 7674638256168252850316) (lf 1053962173398220994) (lf 8389599349) (lf 117661166649416)) (node (lf 88521357631633) (lf 1843415) (lf 3326211) (lf 88521357631633)) (node (lf 1071953480082833550) (lf 130307497435301) (lf 3359079) (lf 1071953480082833550)) (node (lf 851282596235411612) (lf 68727060930605) (lf 139648580960286) (lf 851282596235411612)))) (node (node (node (lf 2483200005) (lf 1859779) (lf 69826438291503) (lf 12080144436)) (node (lf 5838725143) (lf 14027448519) (lf 16980599003) (lf 15033262176)) (node (lf 96218610196615) (lf 123709890977949) (lf 3440955) (lf 96218610196615)) (node (lf 3557187605) (lf 62129454243941) (lf 3473785) (lf 3557187605))) (node (node (lf 13355786375) (lf 56630687948871) (lf 132507192107241) (lf 14362001472)) (node (lf 120407194837147) (lf 132506252353743) (lf 1139548160517701820) (lf 138553901154406)) (node (lf 1044931881915941000) (lf 69825498701903) (lf 3162443) (lf 1044931881915941000)) (node (lf 11946737814) (lf 136904835916005) (lf 3506559) (lf 11946737814))) (node (node (lf 86321394720901) (lf 15638012101) (lf 974931) (lf 15301640259)) (node (lf 999887088878010510) (lf 1728661) (lf 141304224751857) (lf 999887088878010510)) (node (lf 15906349229) (lf 1585320401457250336) (lf 3375457) (lf 15906349229)) (node (lf 68723839311925) (lf 1925227) (lf 125354795368476) (lf 68723839311925))) (node (node (lf 10403094675) (lf 6241755205) (lf 8523817079) (lf 13422649416)) (node (lf 1351717) (lf 2040033) (lf 3383707) (lf 1351717)) (node (lf 62126769446957) (lf 1062977070777794724) (lf 3506535) (lf 62126769446957)) (node (lf 69823350956063) (lf 139104396091621) (lf 1597475) (lf 69823350956063)))) (node (node (node (lf 11074117765) (lf 11953940561512599404548) (lf 140203907735783) (lf 123157382692916)) (node (lf 10671546503) (lf 14966972615) (lf 9372081034554964132026) (lf 138553498501216)) (node (lf 11745419399) (lf 123709890863261) (lf 3326271) (lf 11745419399)) (node (lf 103915996995749) (lf 62129454243913) (lf 3219847) (lf 103915996995749))) (node (node (lf 1122313) (lf 127008023044231) (lf 141303419347177) (lf 876608)) (node (lf 121506572230797) (lf 123709085556881) (lf 14093884496544902529086) (lf 16644923512)) (node (lf 1532079) (lf 52232909938719) (lf 3293515) (lf 1532079)) (node (lf 991285) (lf 136904835915945) (lf 9664200720) (lf 991285))) (node (node (lf 87420906365063) (lf 8560226109437932765320) (lf 111830139851395718072385586) (lf 1597547)) (node (lf 6509830175) (lf 1761367) (lf 1157564759124410592) (lf 6509830175)) (node (lf 3288719375) (lf 1053968771944571074) (lf 3490145) (lf 3288719375)) (node (lf 68723570810909) (lf 1941739) (lf 136349911810076) (lf 68723570810909))) (node (node (lf 1946329093) (lf 15906513101) (lf 7986798679) (lf 138551887888456)) (node (lf 99517413531813) (lf 6376104027) (lf 3522841) (lf 99517413531813)) (node (lf 132503030849681) (lf 108203214755541699262988326) (lf 3342703) (lf 132503030849681)) (node (lf 11732696719620923834398) (lf 139104127590605) (lf 13087604776) (lf 11732696719620923834398))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156a368c23305c5 0x6c227dc4fb0b2a 0x122c26046d38316 0x115c22d84c08dab) (w 0x159e2d285668daf 0x115c17246d98b06 0x16bc2a242e585d6 0xb9422bc52d05d7)) (q (w 0x1b6e11983a50496 0x156436ec5a50b45 0x1b861aa84a30dbf 0xe32371c3f1061a) (w 0x102c25f46e588d2 0x1ba617584f88dcf 0x16b2375c4950961 0x1bbe2d086ed8b5e))) (q (q (w 0x11f41a184a70982 0x1b742c146f18916 0x1baa2c1c42f0946 0x18b431786f3899a) (w 0x136431c46f58c56 0x1be61ad837a8def 0x18ac37dc2f90c35 0x1bfe17c86348dfb)) (q (w 0x16bc2c747018c8a 0x133432347038b5a 0x14e2383c6490e0b 0x125425a47098b3e) (w 0x1c362d785568e17 0x1c461ab870f8b5a 0x152a389c7070c89 0x151238ac5750b12)))) (q (q (q (w 0x1c5e171870d8e1a 0x12f22afc5610abd 0x1c6e171871988b6 0x51238ec4950965) (w 0x1c7e07f81070d4a 0x512385c4d10e15 0x16bc2c0472181fe 0x14442aa853e8e47)) (q (w 0x69a288c13b04c2 0x1c9e0438725831e 0x1c6a394c087001d 0x144a148c2910526) (w 0x6d2149c13b09e2 0x64c0d845138236 0x1cae0f684b48e37 0x69a396c4990289))) (q (q (w 0x1994007472f8316 0x1cc608a81b48ccb 0x164a399c4cd090d 0x16bc2b747358b2a) (w 0x124624884c08adf 0x16b239bc46b0365 0x1b5c17345ad8e46 0x1ce62ca85a68e47)) (q (w 0x129a394c08f0e51 0xa0c202473b861e 0xc0e181834c8e7b 0x15ea1a6c22306e9) (w 0x1c2620c82610e12 0x16cc2a4c5950a91 0x14c23a0c2e30e7f 0x1d162ad87438b2a))))) (q (q (q (q (w 0x1d261ab8747849a 0xdc41ba81530809 0x53c0a981368e97 0x7ac0a2474d880a) (w 0x1d460d3874f83ce 0x12923a9c18b0242 0x168c253475587ce 0x1b7c253475789e6)) (q (w 0x6a23adc3590eb3 0x163429d47218e42 0x1d7622c83668b1b 0xb8a3afc18b0351) (w 0x4da3b0c47d0666 0xffc1b84763809e 0x1d9e38784c08ecb 0x1da60fb833b06ae))) (q (q (w 0x1ea277c4f109dd 0x110c39e44f1831e 0xdcc09b8375029e 0x20c007473d820e) (w 0x1db60c8846c8ed7 0x15323b7c2eb0b41 0x20c392454d8ac2 0x1c960c881448107)) (q (w 0xd5a3b8c48b094d 0x1b7c1ac4773855e 0x1c5e38b83548eeb 0xd523bbc2af06b1) (w 0x1c341aa47598eb2 0x1dee24e81448ef3 0x14d23bec2f90c01 0x13d427f45358ac2)))) (q (q (q (w 0x13fe1c2848689eb 0x13a627584e90001 0x111c226827f080d 0x13ae149857e888f) (w 0x6922b0c2790945 0x62c313477f8316 0x70408e85f88f03 0x1e160c7800e8f07)) (q (w 0x12415783b30499 0x1e263a283588f0f 0x1e2e0e0811d0c25 0x1a9a3c6c0490495) (w 0x14ec130478f875e 0x7a40f281448a77 0x69c082878483cb 0x73439041e9835a))) (q (q (w 0x161a390c3e508ca 0x10d42ae85878b12 0xca4265478586b2 0xd643a282488f23) (w 0xd2405b83048f27 0x159c297449b8936 0x1e5e01081a68f2b 0x14ca3ccc151034d)) (q (w 0x13f627e85338b12 0x172a200c40106e5 0x23cdc0ed01ca 0x1daa271c4e509c6) (w 0x7943bf81a70042 0x1e423644e58316 0x1e7607283548ed7 0x1b4a3cfc09305c9)))))) (q (q (q (q (q (w 0xf943bd47a18126 0x139609084e48ef7 0x1e8e19987790ec1 0x13aa3d2c4950989) (w 0x13040b3841903ea 0x1e8417244eb897a 0x180a2a2c3330a8a 0x1ea631b87a78382)) (q (w 0x4740e081bb0bf1 0x1eb60de86148f57 0x1eae08e87ab0bf6 0x46608c874f03d1) (w 0x1b0c08c81c10c25 0x1ca426684a10e0e 0x90208cc213007a 0x1d420f4c21305e6))) (q (q (w 0x1ca43a947518316 0x1d4e3d58213007a 0x1d4c3d7c1c10c81 0x155c2d785448ea7) (w 0x8f43d4833306ae 0xbe430081e9055e 0x8b42fd860d01da 0x4643a9811d007a)) (q (w 0x46627f84d70f56 0x132c16687a30c25 0xc3c0a281cd08da 0x69c2e3815101ca) (w 0x84c0c584e50ebe 0xe1c1c4803d045a 0x90414f81210c16 0xf439482f30c06)))) (q (q (q (w 0x47430882f90426 0x8a41ba41e98232 0x13960e08636847b 0x18ea3a9c1c10c91) (w 0x12409481c1075e 0x4a40e087008253 0x1d4c2a284f70a16 0x101c224817109ca)) (q (w 0x138416a800f021a 0x5140e684cb08da 0x98c1358297053e 0x54417982f90482) (w 0x1d7c24381a701ee 0x1ca40f481210316 0xd3c11682130902 0xe241c2803d0222))) (q (q (w 0x128a08cc119070e 0x312094c4f30b46 0x1c341ab40c58166 0xccc309415185ca) (w 0x64c23641e98c06 0x2cc03d426385aa 0x1e0c30a407b810a 0x4742fd41198232)) (q (w 0x4640de81bb04d7 0x1ac14082c88233 0xfa4251429780e2 0xfbc0ee84a4853f) (w 0x101e3868352870f 0x10c20e5c1cb03e1 0x1922279c4bd0b5a 0x70430244f78f16))))) (q (q (q (q (w 0x46431c811d0a17 0x13de27f84f709aa 0x13fe1a181f70981 0x1516119834305c9) (w 0x168e174845d06f5 0x16b62a286e90151 0x62c374c7970efd 0x1e0e0c581ae8e03)) (q (w 0x14423c5c40b0979 0x16ca056c0ad015e 0x137424340af8b2a 0x1400180a48f2f) (w 0x1ec639c85688f57 0x2a23d9c09d0cc9 0x24c0d847b58126 0x93427e80a88f6f))) (q (q (w 0xec01e81b289fb 0x105420b8510807b 0x1ee622e837e882f 0xe32394c2130e51) (w 0xbdc32247bb86ba 0x16542c247bd838a 0x15a62ca85688b0b 0x15ca3dfc7b106cd)) (q (w 0x16242ba40af815e 0x1f061f484a48aeb 0x14c22b5c5890ad5 0x11940d345318b0a) (w 0x162609081ae8b0b 0x120c25387390b25 0x163a2c9c46f0916 0x120c172873985d6)))) (q (q (q (w 0x1c0c24147c38466 0x120c39c82e68e07 0x11dc38186d48e73 0x1f1e10c83688f8b) (w 0x6a23e4c4690349 0x63c0d447cb88d2 0x13be27780008f9b 0x13fa1c0c2330701)) (q (w 0x107c09247cf88fa 0x1f4626281af084a 0x7ca378c1f70de1 0x4340d447d3827e) (w 0x1f5e20484c48fab 0x13143ecc16d035d 0x14c412647db892a 0xace159840b0866))) (q (q (w 0x6d2298c7990351 0x149429147998222 0x35a102c5b9040a 0xdfa291c1b502d6) (w 0xb9a3eec23306b6 0x122c1a184ff0e7e 0x11fc3ee473f88fa 0x1f7e01c81ae8fbb)) (q (w 0x1f860c587db0e9d 0x15ca3dec1c10f79 0x11bc3e245738b2a 0x122c10284fe8b2b) (w 0x140a102c47d03ee 0x71431545038a4a 0x122c27f4525837a 0x131c212877a89ff))))))) (q (q (q (q (q (q (w 0x163429447c58992 0x1dec263452984c2 0x127e1f2849e8b1b 0xd7a214c3e10851) (w 0x84c120435f842e 0x8ae108822a8483 0x100a215c3e10855 0xf7c202440387be)) (q (w 0xfd61ec83f4880b 0x87a07ac0f50225 0x3cc07d41138412 0x87e1ed841a81f7) (w 0x106220dc3db0839 0x3cc07e441987b6 0x3f604f851281e7 0x1b4220ec39b0fb9))) (q (q (w 0x11ec373451388fe 0x151604b85448da3 0x164a27fc47d09fd 0xf7c3a6459388ee) (w 0x1b8e23986e28dcf 0x1f0a148c3410521 0xf6c20b474d88fe 0xace1cf82b2882f)) (q (w 0x2276c4ed0001 0x143409d400189ce 0x4ee287813a89cf 0x9820e4c5170391) (w 0x14e4130450d8a6e 0x145e29e82608a1f 0x98229bc53f04c1 0x150c14a42618a82)))) (q (q (q (w 0x117e2c5845e852b 0x117a14ac5af0529 0x1674273445f8b4a 0x14362ce850c89cf) (w 0x4ea000c59f0001 0x167c287413b8b3e 0x145e2be85168a1f 0x13b2295c5550a55)) (q (w 0x155429b44ed8aaa 0x147e290851e8a6f 0x1402282c5210a09 0x9a400745018a42) (w 0x85610a800e84d3 0x3a108c211001d 0x197c00745218bee 0x81e103800e8a73))) (q (q (w 0x3a109c213001d 0x9940074217842e 0x9b6136800e84cb 0x3a29ec5ff001d) (w 0x1934007453f8cb2 0x150e319800e8a83 0x3a2aac669001d 0x1984007457d8cda)) (q (w 0x1676328800e8b17 0x3a2cfc65b001d 0x186400745a58caa 0x3e2e7800e8b5f) (w 0x9ba006c00d04dd 0x2c1374007800e 0x9be23e82908017 0x1d32148c0e10ed1))))) (q (q (q (q (w 0xf2439e45cf8746 0x14c400e810e8bef 0x3433245ff8352 0x186635f80070016) (w 0xe3a319c4730f81 0x55c25a464d823a 0x69a32ac4030ca3 0x119424e853103e6)) (q (w 0x196e08387cc8cb3 0x197e30d82330c45 0xb94168823509d1 0x4140d4466185ce) (w 0x1aca336c18b0cd3 0x85239ec399074e 0x12c239bc7370236 0x11c435546558caa))) (q (q (w 0x3b43bb474d88de 0xd9c22c84a28ed3 0x1f0623985670dba 0x100a3c4c789049d) (w 0x53c39647c382a6 0x131a0a7c4b9096a 0x54c087472d892a 0x11940d281a70042)) (q (w 0x1242010c4b9096a 0xca42614491865a 0xeac35444c38812 0xcb41aa43b18762) (w 0x7f409c81fe865b 0x7f614284028273 0xcb20ffc4990969 0x3bc2e5430b8616)))) (q (q (q (w 0xa1425a432d8b7e 0x2c00685428f9b 0x102c1bd47dd800e 0x7e426047e386b6) (w 0x16e428180c88fcb 0x199c1f483648fcf 0x83e104820f0cae 0x78a333c48b0c65)) (q (w 0x123c25341e38a32 0x28c3d9451983aa 0x5740b084be8f67 0xbe017837e82c3) (w 0xba3f4c56b0b2d 0xd6c1b2402f805a 0xf741ed84bc8fd7 0x1fb6267864287bb))) (q (q (w 0x5760ae815f0195 0x9320afc35b005d 0xa2c25e47ef8092 0x12923f8c33706ae) (w 0x8420a3c3f3028e 0x2c29f47f38046 0x15523fac007001a 0x19043ee47f7811e)) (q (w 0x7ac1fe871c8fbb 0x10662bf84188ff3 0x15fe21181210719 0x16723fcc4cf0ff1) (w 0x1a2400680070016 0xd5c3a2824e8ff7 0x1d1e3a383588e8b 0x18623fec21d0495)))))) (q (q (q (q (q (w 0x1c0408747ff8642 0x122c3ac48018efe 0x1c76266871c9007 0x1dfa3c7c3b30f1d) (w 0x23c007480582a6 0x5fc0374807811a 0x202e24684a29013 0xd7a403c087100d)) (q (w 0x1f3438e435f87c6 0xc06180849e8f9b 0x1c3e1aa870f0979 0x1312406c48b0979) (w 0xc84375480f884a 0x1f84400481187f6 0x2340f281a69003 0x205602f806a9027))) (q (q (w 0x1f8440088050965 0xd92400c4cd092a 0x2016239821b07e2 0x87a295c52b0af1) (w 0x924325421f8af6 0x1ba104c20b0412 0xd5a00dc0710036 0x4540d743398672)) (q (w 0x3ee0a580fa902f 0x12ec1c584f70719 0x206619a875889ef 0xd5a3bec2330ef9) (w 0x6d240dc0eb0562 0x122c2c1481d8126 0x122c27945838816 0x12c2279c47b0816)))) (q (q (q (w 0x8cc159481f87ee 0x208611987488567 0xb9a411c45b05cd 0xdea412c3550e1a) (w 0x1832413c40d0462 0xdb4087482989a6 0x130c1bd436d8046 0x97a415c2330a26)) (q (w 0x1dd4255482d854a 0x6a4298810e8eeb 0x20c61ae8262905f 0x15bc08887b90a25) (w 0x24c2c781b505d6 0x11e423785cf0906 0x121a1d1c2330746 0x4641c647b98776))) (q (q (w 0xbac17348338716 0x20de1e18486906b 0x5a4035483989a6 0x11f436a483b80c6) (w 0x4843be86088dab 0x20f60d782e50efb 0x171c40986d30126 0x3b43058355061e)) (q (w 0x183c0dd85f90316 0x180c2ac85470386 0x20fe0e1860f05e6 0x43404d809f0a79) (w 0x11cc39f86070bc6 0x181a420c09308a6 0x7d420b810d07e6 0x12f436a86090a7a))))) (q (q (q (q (w 0x178c2db85890136 0x17c4173873f0a9a 0x1b4c049818b0bfa 0x11222f8c48b08fa) (w 0x206c27085bb02fe 0xbe41b68601090e 0x16ee3af834f05ba 0x1cfc2f8809f0bc5)) (q (w 0x12941f385bb059a 0x1284309848b1082 0xc34184883f0dba 0x69c0e885310ebe) (w 0x204c3ec86d30126 0xd5c152818b0c16 0x171c04682f30c06 0x6ec2fc8307061e))) (q (q (w 0x16ee07681c30c1e 0x33c066801f0185 0xb5426580a50a7a 0xabc41445f188c6) (w 0xbe41b68601090e 0x6bc08f85f105ba 0x1d7c07683570b76 0x23417986d30a62)) (q (w 0x171c40987d9060e 0x17e40c5860b061e 0x16ee0e1860f0376 0xbcc301877d035d) (w 0x17e40c5860b1026 0xb940e1860f0376 0x24c2dd855705d6 0x171c17986d30c06)))) (q (q (q (w 0x183c0dd85f9061e 0x210430145bb8386 0x184c369875f05e6 0x62c0d381d10ee2) (w 0x6ec2fc81c30c1e 0x21043b845f18c26 0x28c0ed877f0c06 0x23429e85c703e6)) (q (w 0x184c2f88075011e 0x1b4c09f813d0942 0x14f22f8c1bb0bf2 0x20622fec075011e) (w 0x11fc412845308b6 0x27404d86030bc6 0x134c262477d8126 0x129c1f484890c1a))) (q (q (w 0x43430384730956 0x69c0e8877d0a7a 0x47c30485fd0ebe 0x1f642f881af0242) (w 0x17e40c580ed0da6 0x1b740e1860f0376 0x1f4208fc5bb107e 0x184c1f4860d09a6)) (q (w 0x73423987710956 0x14c43ea81450c0e 0x76c0018701011e 0x182c0c588130b8e) (w 0x18240e688308be3 0x14c43be810f028a 0x17f429e875f034e 0x204c2e381db01da)))))))) (q (q (q (q (q (q (q (w 0x47c2f8860b0316 0x183c41f86dd0b76 0x1f7c0dd85f90386 0x1b4c0dd85f90316) (w 0x182208fc1bb0bf2 0x20f22ddc2330b12 0x24c1aa855705d6 0x180c305874f0da6)) (q (w 0x3b40c581a705e6 0x6ec2fc811f0c22 0x10722f8c1c30c1e 0x15d430481af0222) (w 0xdac2a585890c0e 0x118c16684b105ce 0xbe423e82dd0c02 0x1f84243861306da))) (q (q (w 0x1b4c04985310ebe 0xbcc301860b0e9e 0x6ec2fc818b034e 0x5421b6c1c30c1e) (w 0xbe430082af0b76 0x180c1b684d70c1a 0x24c2f8830705e6 0x182c0d3874f0da6)) (q (w 0x6ec2fc818b01da 0x47c30881c30c1e 0x23c043853c823f 0x6ec2fc811f06db) (w 0x62c3ef86d2823f 0x6ec2fc811f0b77 0x17c626b8836823f 0xa442ab845b1069)))) (q (q (q (w 0x492148c47d06ae 0x1d9c1aa45fd8072 0xedc1ae88328ecf 0x25404c84ee8efb) (w 0x1f4629d82610cc2 0x8bc137c26f0529 0xa5637682eb0822 0xb943efc71506f5)) (q (w 0x1e2e23d878a9033 0x444172871506fd 0x20a60d881af0126 0x14c208fc11f0bf5) (w 0x1f142dd883186da 0x134c0c5811f0652 0x70c30781bb0bf2 0x1f643bd47c58bf6))) (q (q (w 0x49241ac4c9098e 0x13242dd81af0706 0xca42438835027a 0x6ec2fc818b023e) (w 0x20d62fd81c30c1e 0x17e42dd818b1061 0x1802418c5fb0376 0x157c3b48359105a)) (q (w 0x11cc1f484ab0b56 0x6a42ff86070046 0xe0c187836d0faa 0x79426581190b8e) (w 0xca4305877b024a 0x1f1430680ed023e 0x6bc41a84cd0c22 0x26c29e870103a2))))) (q (q (q (q (w 0x183c2dd818b0362 0x17ec0dd85f90386 0x1efc31940239062 0x11cc1f4839706b6) (w 0x1f540d4860701ee 0x182426580890912 0x4fc09087d903e6 0x1c040e888310046)) (q (w 0x16ec0d7809b0a7a 0x62c08f83290362 0x1f1430681bb0bf2 0x183c41a84cd0c22) (w 0x183a011c5fb0386 0x180c2fd81c305e6 0x47c01185e3066a 0x8c17981e88047))) (q (q (w 0x47c2fd81c30c1e 0x46602382b28047 0x47e175856f0b45 0x183c01182f70c09) (w 0xd9a011c5fb0386 0x30a159c35b072e 0x2092066c0cd019e 0x33e184832b059e)) (q (w 0xfb43bb86df0955 0x1fa42414383861a 0x83e32b83a7041e 0x1fca2d1c0e506b1) (w 0xb740d681a7031e 0x178e204877c8b8f 0x203a2ffc4250991 0x13343964603892a)))) (q (q (q (w 0x195e204837a8c0f 0x10ba3bdc3f706e5 0xdd236cc3650db2 0x55c202477d86ba) (w 0xe7c22b8208880b 0x83432582af0a26 0xb0402e80728413 0x115e26786028583)) (q (w 0x6d2301c33506a9 0x133c258464b823a 0x121a1fbc49507ee 0x4740d947bf89ae) (w 0x1fa623481b28f8b 0x1efa407c47f1055 0x41c3af482b8776 0x20c623281b0905b))) (q (q (w 0x696083818d0349 0xbfe13d82ff04c1 0x3d241ac1ed0b95 0xdfe1bd837f02ca) (w 0x6a241bc35d0c99 0x209a41ec18b011a 0x21c2784827873e 0x77c39d44f185aa)) (q (w 0xee441b473b8916 0x107438a82e4906f 0x76c3ac483f8466 0x23c2904841861e) (w 0x1daa421c5bb00ea 0x474290872106be 0x62c0d38039022a 0x6bc3af8105105a)))))) (q (q (q (q (q (w 0x210c0c581c10046 0x148615787468073 0xe636980390be9 0x62c334c08f0cd1) (w 0x1dae09087ba8e43 0x1e9238cc71905cd 0x134c243441f883e 0x12f2421c3cf0f77)) (q (w 0x902422c48b0666 0x17ca423c38d0542 0xb7201cc0390376 0xe42fa45f38446) (w 0xc5613983148073 0x1fc4143845b0ec1 0x2be057878a850f 0xbfa20fc4cf083d))) (q (q (w 0xe5c3f142ff87b2 0x196624a86588beb 0x1f320a3c473028d 0x11d439d47cd892a) (w 0x83e3a6820e8e77 0xa5208fc47f023d 0x11f438c42958682 0xa4619982908e33)) (q (w 0x1f322fac47b0be9 0x11f4422474d899a 0xa5615482948f9b 0xaa630780530b85) (w 0x1f8e307804d0cc9 0x2340f685850e55 0x115c2c64585864a 0xca419986490ff2)))) (q (q (q (w 0x1cae1e787be88af 0x20a23dfc2f30c6d 0x1ef40c5863908ae 0x11fc31d835b072a) (w 0xf3c2fd87bf0466 0xeec31e84d70786 0x135c24383cd0c6a 0xb4404a82e8879b)) (q (w 0x1dd222bc47f0466 0xdea3fcc2af07d2 0x20a61ad837b8466 0x11b23fac6a50fe9) (w 0x7ac25c4845892a 0x25417343fd87fa 0x11fc11982e88973 0x86c1f583649093))) (q (q (w 0xb721f5c45d08a6 0x1a42128c72904a2 0x17ba425c33b066a 0x17a642585e90666) (w 0xb922f7c4730ff1 0x1d74319470d8e1a 0x56c0b284328ebb 0x1fe608e81ae82b7)) (q (w 0x129a425c7110f15 0xd0c38c484d83b2 0xcfc173484f812e 0x119c16e433f812e) (w 0xd5c139835488cf 0x13ae01c84ea90a3 0x105a056c0390159 0xe427144178072))))) (q (q (q (q (w 0x601c800089c7 0x13a2277c03909dd 0xe427644e98072 0xa4e01c829289db) (w 0x4ea273c03909cd 0xe4330413b8072 0x144601c85108cc3 0x144201cc0390fa1)) (q (w 0x145c2a947d1854e 0x6e40114315862a 0x13b428480f48373 0xee41c6402b8056) (w 0x51207ac35d023a 0x119424c81b3022a 0x1c00585a48a2f 0x9822a9c699001a))) (q (q (w 0x1194258485389de 0x1496292802290ab 0xc4e28685510625 0x104425e8289085d) (w 0x165c2c3858f0dda 0x4f409f81ee8823 0xcc4195853a83df 0x6c408a87248aa3)) (q (w 0x25c1734597836a 0x902392c47d0686 0xb5c2364857806e 0x21661e4848685af) (w 0x216e1f083e50989 0x6c242ec3ef0a21 0x1a622fec1af0bfa 0xc7434c485f85ee)))) (q (q (q (w 0x218e119824890c3 0x128a3c0c781035d 0x8b43cf48658916 0x1ef4011479f836e) (w 0xf841f2879090cf 0x1a9438f83728f23 0xf8c1ef81430282 0x50e3e382dc8283)) (q (w 0x5260a4814d06cd 0x1c7e32081bb0f01 0x182a3c0c3331041 0xbcc34447c78382) (w 0x103e20785109043 0xf940c582d70ebd 0x4ae38f812b07c6 0x4ac31381bb0c81))) (q (q (w 0x1292095c6410f8e 0x15bc1bd471f8916 0xd5c425855708b2 0x102c23d82af073e) (w 0xbe434486790666 0x1aec26686c305e6 0xf8441986b109ae 0x136434c80ed07c6)) (q (w 0x21223e3c641090e 0x24c0a8484b85d6 0x1cdc3c882af0466 0x19a413186890cf2) (w 0x13dc35882f305f2 0x3b426986bb07c2 0x190424384d50d32 0xf8c1f2818b08da))))))) (q (q (q (q (q (q (w 0x7040dd860b0c4e 0x13b428444d58c82 0x15bc04a84f786fe 0x54402080430092) (w 0x8cc1cd87810aae 0x1ac4152835706b6 0x3b4224847d0666 0x138434486791066)) (q (w 0xbdc17982f90d32 0x19741f183df07c2 0x1f1c32084870256 0x182c31381410d86) (w 0x135432081c10376 0x144c22e837a8257 0x1f342d985490ae6 0xd4a0a0c47b0666))) (q (q (w 0x21841f0c2af0666 0xc1c41485770abe 0x1b0c410840b08f6 0xf7c1f284b110b6) (w 0x1a941df86b1072a 0x1aec1e986790792 0xe21efc12b079e 0x1a2423f880f059e)) (q (w 0x10bc10e840d05e6 0x15bc2c3880506ca 0x155c2ae856705d6 0xabc07683570ab2) (w 0x19e41ca865d07ae 0x1904358835b07a6 0xf7c36083e908e6 0xca435d83c90d4a)))) (q (q (q (w 0xefc1e783e5098e 0x1b421ebc85f0256 0x16d431984310402 0x15bc2ba86dd0b02) (w 0x122c20583e90ae2 0x80441488208403 0xf5c361847b0816 0x19041ca83df0d82)) (q (w 0xf3c35d83d30cf2 0xefc35883c90d4a 0x1e5412442018256 0x121410043d386ca) (w 0x4ae3d7812b0c16 0x80623d87410f15 0x16cc22e857306f5 0x102c23d878b0402))) (q (q (w 0xccc1d142018466 0xda407d83648747 0xcdc20a84bc81f7 0x64c04d807a87af) (w 0x5c1b4407b85aa 0x1afc0e18640802f 0xb44274412b8256 0x25404c84ee87bf)) (q (w 0x266245878a812b 0xdf21f1c30f0f39 0x102c3c583e588b2 0x58c0b3837c8963) (w 0xdf6157835282c7 0x254277823905d1 0x13861f984a489ab 0x1292284c18b0365))))) (q (q (q (q (w 0x764270460b891e 0x12c63cc84b089c3 0x1f92313c123071d 0x71c26046418926) (w 0xfdc31444938926 0x197631786210c5a 0x512334c4db0c71 0x4ac2fb41458256)) (q (w 0x111e09584468bef 0x1d2a0f2c12b03c9 0x4ac3a846798256 0x1a66095874e8d13) (w 0x1a352c12b0fc1 0x4ac0a740078256 0x2e095800a829f 0x204a006c12b0019))) (q (q (w 0x4ac40046b18256 0x165e09585968d77 0x10d2095c12b0a2d 0x106e217841b02e6) (w 0x6d228bc0070b5d 0x139c0f146bf813e 0x139e006855483c7 0x145a360c18b0ff1)) (q (w 0xdca28bc00d0016 0x40e1e3810307f2 0xdfa1fcc3c70261 0xee43be402f805e) (w 0x1c00584e686ff 0x139e083837e8773 0x512361c06300d5 0x1dfa0c1c17d0306)))) (q (q (q (w 0x2c00746d1820e 0x1932007c007001a 0x6ba39bc7c508d2 0x26c2a1474188d2) (w 0x1a6408a81b5013e 0x512336c66d0e5e 0x150c08a8077039e 0x3fc09580fd036a)) (q (w 0x19b40c5877f0dd2 0x1dc398869880ef 0x26c04f85a480ef 0x73e20984308257) (w 0x190c31e83bd0e6d 0x27c04d86648827 0x212438a841c8863 0xefc423838e8e2b))) (q (q (w 0x59c0a681e28e6f 0x78e04b873e829b 0x188a39fc3bf090d 0x178e3c584bd0bc6) (w 0x1d2e0be81170269 0x6943e484010289 0x4cc09b81690d32 0xfa41e941a5820e)) (q (w 0x5840e74401855e 0xaac11b815082c3 0xfb442e41cf8662 0xc5c18f800c8557) (w 0x1d4611985f48e9f 0x1cda11ac23510a5 0x3dc1594737823a 0x1e0601e82128efb)))))) (q (q (q (q (q (w 0x101e15784070a25 0x8cc28984590fbd 0x102c19987918402 0x3ac15a83588f2b) (w 0xade15b88568f33 0x30a0aac1550185 0x95409a479d816e 0x214a12ac11d0c9a)) (q (w 0x92a11cc239046e 0x1cb436640138026 0x1e423d7c3290666 0xb8a3c8c47d0816) (w 0x24c25847c58a9a 0xbac2b786ed05ce 0xa8c39644b188fa 0x8a151c495098a))) (q (q (w 0x11fc1bd47c7837a 0x1f261e6861486f7 0x1f7e35483a90d89 0x1f86112810d06e9) (w 0x896112810906fd 0x34003800b0a81 0x1a9c1ce86a286ff 0x8861108764873b)) (q (w 0x175221bc4370f49 0x7d420b454181c6 0x1e920fac4c1097a 0x1daa353c2a30852) (w 0x10342074427884e 0xfae1d483ea881f 0x21923b2c4771019 0xb3c19f476b88de)))) (q (q (q (w 0x1f9623f8828867f 0xf5a1c3c475070d 0x11cc14f43d788f6 0x10de21f8436853f) (w 0x952148c0e10521 0xf6415542558782 0x8e610582388557 0x20621e0c3db081d)) (q (w 0x11e439c43d988fe 0x8061cf8200881f 0x1e4221fc47f0f29 0x11fc26a4739873e) (w 0x13ae1ee84ea89ab 0x100a0fac47b03e9 0x8ac12c82570e96 0x43c0c681450506))) (q (q (w 0xdbc2e3800302a6 0x119425b846b05ba 0x2340d68325034e 0xe6c3f2418d83da) (w 0x13343ed85fc83db 0xe9435942578316 0x20ac31442838766 0x5d4149436f8c46)) (q (w 0x11a40d8417582ee 0x24c3f4838e82ef 0xbac3b082e7045a 0x27c2be45c78666) (w 0x1a640ff81448bfb 0xe7639e839c83ff 0x12b4257881703fd 0x7ac0c5810706ee))))) (q (q (q (q (w 0x1fc427544ad8da2 0x1ace0e08022895f 0xbdc30f473d8f5a 0x1cf639e80228e97) (w 0x194624a86510dd5 0x31a375c1210289 0x1c23b0c0570116 0xa6603280d70532)) (q (w 0xefc39b803b0c99 0x1e4618c87fe8e6f 0xbac37684090e31 0xd5c11685570722) (w 0x1cda3cac33302a2 0x191417c864b0e82 0x1e523d6c11d05be 0x192c31782af0126))) (q (q (w 0xdbc1df87330dfa 0x1eb407681bb0c56 0x18e21b7c11d06f2 0xdbc30f87338376) (w 0x136439f436f8e7a 0x1cfe0dd864489b3 0x1cf41b784d90c56 0x13660df861486df)) (q (w 0xdbe1b787958386 0x10241c886e50f3d 0xccc2e3845b097a 0x193225ec6ed05d6) (w 0x14ea2e3c2170426 0xb9c33082cf07d6 0xfae1758333052a 0x1b963e783431045)))) (q (q (q (w 0x8b420487410725 0xbac37682e50e32 0x1c6604285ae845b 0x1cfa062c0850189) (w 0x86c11a4741837e 0x185211ac24f049a 0x19ca315c62b0386 0x1e3e3c7867b0756)) (q (w 0x145a391c47d0e45 0x10623cfc3190642 0x65429244198526 0xb3422e81428a4b) (w 0x34c18180d68287 0x20fa069c0630532 0x6bc0d881110126 0x11943e184b281af))) (q (q (w 0xc8416d81a7035a 0x114c0a140218042 0xcc2d684128287 0x150c0978037007e) (w 0xb7403e80870346 0x36c39081150456 0x150a01bc635012e 0x2ec39080db81fa)) (q (w 0xdc2f38347060a 0x99c24b82d3096a 0x5f42c285cb085a 0xde18e83fd03fe) (w 0xaf442a87d90895 0x5f401b87dd07f6 0xc7426c83fd03fe 0x144c22e837a806f))))))))) (q (q (q (q (q (q (q (q (w 0x24603a80908177 0xa0c33d83a10ce9 0x18041cf86088347 0x18f20d1c1a30c1a) (w 0x8ae3218635073e 0x7fa133c5670ef9 0xb7c17e41ff87fa 0xa660e286048507)) (q (w 0x180a15ec72d0bc1 0x83417142db81c2 0x116c258420b8416 0x116c39c420d8f16) (w 0x48c0d742018402 0x34e0bf80d28607 0x1aba182c1c50045 0x87a1a3c3db03da))) (q (q (w 0x7b420e850f02ca 0x540894165868e 0x69210fc24d0492 0x205c34c41a58796) (w 0x11c424143478316 0x836376820c86f7 0x12d416c835f1089 0x62c1a381a70da2)) (q (w 0x103a16cc4950fda 0x18ec4228471059a 0xd1c3d086d106be 0x1e5418281c30316) (w 0x1dc2f343fb86f2 0x2a203bc093012e 0x4d411c803f00fe 0x13d417583d105ca)))) (q (q (q (w 0x166c2c7863505a2 0x11e424185cf081e 0x18ec08383f880ff 0x60c08a807f08e2) (w 0x8e603b81e70d32 0x53c24c8443096d 0x46c03f817d0306 0x21c31d854308e2)) (q (w 0x1dc11c872f0da2 0x1c8432485cb0616 0x21441828795031a 0x1fe3218355060e) (w 0x120c229807705cd 0x155c2ad82eb0e6a 0x1e54182847900fe 0x120c238863a80ef))) (q (q (w 0x834029858f034a 0xad432486350b7e 0x1dc23c8357055e 0x14e3ca830507f6) (w 0x14c2ab820d0c91 0x70c31f83fb00ee 0x19b404380da80a7 0xd3203bc5e70e42)) (q (w 0x70c03b407f8796 0xc143ca8053066a 0x1de04d85fc80a7 0xc1402987f90c79) (w 0x6ba029c7950316 0x14a06dc63d04d6 0x3f440340538386 0x20d40c6872f0b8a))))) (q (q (q (q (w 0x3b407280df0f2a 0x1c8a029c30500a6 0x18ea0a7c2eb0dda 0x14c0c1c63d0732) (w 0x8e624082fc841b 0x8e411184ad09b1 0xc141a782df041a 0xdba029c053072a)) (q (w 0x70c18280530d82 0x836119878c80a7 0x8e643380530531 0x6da14cc2d30935) (w 0x14c31c42b5813e 0x179c033816e8617 0xb643248545006e 0x44426c81ff02fa))) (q (q (w 0x18d40f6841d0812 0x14c334842d0472 0x15bc175830b063a 0x11c40c184830b1e) (w 0xc2c17a84790c76 0x19e0ca84d8806f 0x1c2c03383470c29 0x19e0298639063a)) (q (w 0x1d440c1c2f50c69 0x18e432180670c92 0x120c2c7856f00a6 0xe7423c863b08e2) (w 0x1ff201bc239006e 0xb4425c40538086 0x8cc22b84f680cf 0xde0e1803685b3)))) (q (q (q (w 0x6fc30a83470da1 0xde0e18239006e 0xde01b81c30c79 0x48c15a430b86de) (w 0xc2c3608036856b 0x135c32240378472 0x18d410086428473 0x1bdc185c3330c7a)) (q (w 0x8e425087130c8a 0x183410086128473 0xb7c302860903d2 0xd1e199820083d3) (w 0xe76175856f05b1 0xd5c02080430aae 0xfe6119847f0e92 0x183c1fdc1c10c89))) (q (q (w 0xf32207c03707fb 0x103e39e840f0d66 0x12407287af0e91 0x183c36285df055e) (w 0x161411980370d3a 0x103c0d183d5090e 0x70430741a38e7a 0x68c11c84d7081f)) (q (w 0x103c11c4413806e 0x7a2225c0370346 0x104c22584cd0382 0x68e01b81a30472) (w 0x1ad40f4c1c10799 0x121a209c609006e 0x1cf420983d587aa 0x104e0d180370d6a)))))) (q (q (q (q (q (w 0x104c11cc1c10471 0x68e01b81a30c12 0xdc33e81e90c01 0xdc33e873d07aa) (w 0x68c30082390346 0xdba0d1c867006e 0x7041b641e98b0a 0x16ec0d781210d12)) (q (w 0x8e60d1836f0316 0x8742b387a107d5 0xd5c3a285590aae 0xdbc0c6879b0092) (w 0x11f4199878f055e 0x18c431d863f0c86 0x128438385fb0c6a 0x63611c82830346))) (q (q (w 0xd5c049822d0aad 0x1a6419986d30242 0x39435d80210c92 0x18d432185cb055e) (w 0x6340f4823906de 0xdba010c1a30506 0x8431c418d879a 0x68c1418239031a)) (q (w 0x820c6c2f70043 0x23c3ea402190ce 0x54c21b84028347 0x1dfc38e874d06d6) (w 0x1d620a9c4870d4a 0x39418781e983be 0x8e613c83f4845b 0xf0213cc30f0bdd)))) (q (q (q (w 0x15d415981ed01f2 0xba42a3854b0ace 0x1294305845b091a 0x8cc23f83e908e6) (w 0x3e62d08565100a 0x902141c5f710b1 0x6cc21082ed007a 0x18da174c38d071e)) (q (w 0x1bac1c9436b806e 0x113c255436d86ba 0xc6c14c43938952 0xf361cf88628533) (w 0xf5608687cb0479 0x1c5a05cc0b903e5 0x1b5c15382ad062a 0x7dc27f82910922))) (q (q (w 0xb942a685b701c2 0xd6c07c41f3866a 0x130c17240f98736 0x292148c2eb023e) (w 0xcf4289431580ea 0xabc0a843eb859e 0xa3428843f58466 0x102c40e811e851b)) (q (w 0x104e38187648807 0x202a21bc1c30a85 0x71429e444b8612 0x12460e18664889f) (w 0x171a24dc18b1089 0x9141b244a9877e 0xd961798490848b 0xe3c1c5816d0855))))) (q (q (q (q (w 0x10ae0e2866482db 0x99413683650fb9 0x6fc332436584d2 0xe9c33c87f48923) (w 0x12421cac42d072a 0x9a4136837f05f2 0xbe41bf449184ca 0x12ae132826904da)) (q (w 0xc1c187880705b9 0x3dc0e8877e895b 0xe4e1f487c10726 0x10b433c84b18a7e) (w 0x85425685910dba 0xe5424182f50aa6 0x85c10884910b5e 0xdc2aa846f08f2))) (q (q (w 0x12ac33283650ff6 0x994134826d06fe 0x12e41e584b08973 0x154c2c886dd095a) (w 0xdfc10a82f50906 0xe542aa846f08f2 0x8442558665006e 0x9a41b287fb042e)) (q (w 0x12442d7826d04ca 0xe4e36e8392872b 0x18621cac395089d 0x9b41bf839505f2) (w 0x14f21bfc26504d2 0xecc2cf87f509ce 0x844136839f0752 0xe561bf826504d2)))) (q (q (q (w 0x1fd21d9c3c90cf1 0x156401f83930506 0xa0e15787770e8e 0xa0c1c9c0ed0fb9) (w 0x15f44228555095a 0x167c1198217068e 0x84410a83950952 0x9a41b287fb06fe)) (q (w 0xa0e0c5826d04ca 0xa0c227c2f70aa5 0xa0e136826504d2 0x124614187bd0a79) (w 0x4fc3ec836d021d 0x201c41e86b10a62 0x5b2255c18b001e 0x5b6010849b076e))) (q (q (w 0x158c27a87b70151 0x12b416e877700fa 0x3940b68555064e 0x10b40c584ab017a) (w 0x1241218213042e 0x84410a82830a7a 0x154c1b287fb06fe 0x9b413282690922)) (q (w 0x12b43b487dc82db 0x14cc12b855d0aaa 0x8cc1a3824d0afa 0x154c157816d0b3e) (w 0x85410880490922 0x99413483650ff6 0x14f41ca837f04da 0x664252416d8506))))))) (q (q (q (q (q (q (w 0x159c36e845f0566 0x11d424587510ae2 0x6661ad847f07d2 0x15da07cc84b01f1) (w 0x132c20e83290f8a 0x1cc423281110852 0x11fc11981b1036a 0x167c07c80930b3e)) (q (w 0xd943fd82070952 0x14fc1bf826d04d2 0x84413284a10766 0x150c0eb842d042e) (w 0x167a07cc16d0b5e 0x15f40cc81d78952 0x12841d9853f01f2 0x1fec1088217085a))) (q (q (w 0x9b4132826906ca 0x3e60b685af06fe 0xca432a8307080d 0x125426684c710b2) (w 0xbdc2a9843f0afa 0xdbc2cf839f085a 0x9a41b287fb02da 0x15541bf826d04ca)) (q (w 0xd4409440f981f2 0x10411a84fd0a5e 0x116c198855109d2 0x87410d82cf05a2) (w 0xfd422e845307a6 0xabc11983e90752 0x117417083f88253 0x10418387468333)))) (q (q (q (w 0x98403e84ef05ba 0xe4c0cc81cf0252 0x14e41e9821b043a 0x11742298127040e) (w 0xfa41d482cf05a2 0xabc1b287fb0466 0xecc29f82f70aa6 0x3e42aa842d042e)) (q (w 0x9941348211042a 0x4a60eb837f04da 0xca41c9819907e9 0x15f424a84cd098e) (w 0x49c10382af068e 0xdbc2cf839f01f2 0xd943fd816d0252 0xdfc136826504d2))) (q (q (w 0x994134826d089e 0x5b40de85ae81f3 0x199207cc0f90a7a 0x4ba07cc0f9086e) (w 0x58414941298236 0xb62097c1d503c2 0xbac2b7853500a6 0x11fc1ad85650ada)) (q (w 0x11fc1ce41618466 0x165a0b6c0430082 0x17a406b407780ee 0x1ab4317818b00ee) (w 0xbdc35082f90d02 0x18ba03bc2f30d22 0x3fc03b86b90d82 0x1b343178107020a))))) (q (q (q (q (w 0x1dc3a9861280ef 0x1cc14e806a80ef 0x66619a83f480d7 0x5420e7c1bb0c91) (w 0x1da0ebc331054e 0x37c0cc4077839e 0x6c40c88144840f 0xc8c18d8006846b)) (q (w 0x1dc0e1864884af 0x30c0e580c680ef 0x72e1388112818f 0x1872138c3331005) (w 0x24c2cb428385e6 0x197c1ad839b07b2 0xbe40c6836f0c46 0x10243cf86510dfa))) (q (q (w 0x181c3d282a30652 0x187431684cd0902 0x1852149c62105e6 0xa8c3cf429d8d66) (w 0xfd437d42b3899a 0x187c2f280df012e 0xca428b83450692 0x19741ff86070546)) (q (w 0xdbc31182b30dea 0xbcc30e829306c2 0x18b426684bb0902 0xd1c1b786228527) (w 0x18bc2f882b38c52 0xb6631686fb0526 0xb640c6872b0565 0x1bec12182930c5e)))) (q (q (q (w 0x6363a582830c5a 0x1be208cc1790231 0x169c2b78569048a 0x18820bcc35b0b42) (w 0x1b74376829f0bc6 0x122c1f085590aae 0x93a122c47d031a 0x188410e80430752)) (q (w 0xa543a185e30072 0x155c2ad82eb0dda 0xabc24586250c2e 0x914184830d08fa) (w 0x108c2234245831a 0xa4e2228136849f 0xa56021804109d1 0x128c08983ed0471))) (q (q (w 0xd6c2bc8527109a 0x13b4271845108b2 0x924020804302da 0x1d0c2ac86dd0e8e) (w 0x155c17584570ab6 0x2042021c0ed06b2 0x5343b24249899e 0x71c36e86ed0946)) (q (w 0x16542c985910b1e 0x53623b848b0906 0x17920e3c0a30369 0x21416e42b381fa) (w 0x14ea16cc22305aa 0xccc20a851307be 0xc9e197851085c3 0x532197c08b0e31)))))) (q (q (q (q (q (w 0x157c1aa80ed01ca 0x11dc23784830b32 0x14440ec81fa829b 0x130440681670926) (w 0x76629b851d0916 0x1e720a6c30f0299 0xbcc31543458636 0xd46237871e8693)) (q (w 0x7a219cc2a70671 0x7a6245830f08ea 0x1bb4175847d050d 0x72a143c33306ae) (w 0x52c1b182390a56 0xde40b2414b8032 0x8e6073884082cb 0x874167815f05c1))) (q (q (w 0x20141b4851305ca 0x16cc2b385490ae6 0x11cc199847b0b62 0xe6c0a0823306b6) (w 0xb8410e801282bf 0xb94402802d059e 0xe6c20e851303da 0x159c199823302be)) (q (w 0x15cc3a185490b62 0x120a016c35b0b66 0x11cc225415f875a 0xb8c22e802e83db) (w 0xbe2b782eb05ca 0x6da11dc23b0c4d 0x73439342e38242 0x62c1ae82d508da)))) (q (q (q (w 0x55c04381aa86c7 0x4840a2810b06e6 0x4861b1818b06ba 0x4840c580750365) (w 0xdcc0ab81aa80eb 0x125c006410b8216 0xc0412841578442 0x1e4120846d02ae)) (q (w 0x51421382e3013a 0xe3415080750216 0x241b18121071e 0x6da03ac18b06ba) (w 0xe24120803b8076 0x84203cc4210316 0x10aa085c375047a 0x14f4090c439090e))) (q (q (w 0x42c086883702af 0x1d403c838f0246 0x42c3f9837106ba 0xd7403c838f0246) (w 0x434085407980ea 0xe341c581230426 0x162a0d5c07506ba 0x42c086822181f2)) (q (w 0x48c01d838e8483 0x1d40c5835d0482 0x171c0ab83708077 0x1e411d87e10446) (w 0x1d41ae81ab0076 0xdc4090838a8077 0x4343f9853d0426 0x1d40858241020e))))) (q (q (q (q (w 0x8fc313407586ba 0xee1ae803b00ea 0x1d601d83850f05 0x7340a287d906d9) (w 0x1d40c587270a62 0x1d61ae8263010e 0x88203cc1c507f5 0xed40c581a30606)) (q (w 0x1f4201dc0750076 0x21441aa83570612 0x116432b84ca80eb 0x59c406410b8912) (w 0x2d406a410d8daa 0x486046832e816b 0x54a091c08f07a9 0xe9c1bd4153899a))) (q (q (w 0x6ae1d2820c82af 0x75a106c3db0831 0x82c33041d7845e 0x84e23e86e48417) (w 0x5e2116c4750459 0x11f425e41798736 0x5b6024816c847f 0x8820ecc3dd03b1)) (q (w 0x882112c193044a 0x2dc05982a1800e 0x4f609e87d2816f 0x202214fc48b053d) (w 0xa243b242e3858e 0x119c1ba42898516 0x512114c1090452 0x5dc39881038206)))) (q (q (q (w 0x11a40c881028517 0x6c40c8828a8207 0x9340e5824a8517 0x47412a82e88397) (w 0x1adc1a3867e84ab 0xc062f4835485d3 0x159c1f9814906a1 0xccc08641498dba)) (q (w 0x185409386b28607 0x38419d8766865f 0x80c3c240e183ee 0x76c13c42038bde) (w 0x1c3416d427981ce 0x116c3ab42db866a 0xd8e239827086a3 0x185407682450ee5))) (q (q (w 0x91617b861f0666 0x17e41b4c7370c95 0x20da1b6c6150382 0xdb21b7c64b05da) (w 0x8bc3a4436d85e6 0x1fe43594373854e 0xdb61b684690c2a 0xd2430e833301ad)) (q (w 0x188c30d82f70c3e 0x1e4a1a4c62106da 0x592118c2a70462 0x14cc2b7855d0ed2) (w 0x58407d41658a5a 0x6ac12580530082 0xd6c239861702ca 0x634076839b0462)))))))) (q (q (q (q (q (q (q (w 0x10617b861f0c2a 0x11cc15683f107a5 0xcac167871681f7 0x984282804082c3) (w 0x185c312823101f6 0x11fc0b0839b06b6 0x187c30a818d01da 0x5b42ab404185ee)) (q (w 0xa9c1aa874702cb 0x6ae1cd835b0662 0x44416e82cd0e29 0x86407e81af0242) (w 0xf4c2e485e5060e 0xfa413c81990086 0x1acc4218629055e 0x185c32f87b70382))) (q (q (w 0x185417b861f01da 0xe6c1ad818d08e6 0x18bc1b686230c36 0x8c631083490506) (w 0xb36199802d03b1 0x104245827101c2 0x185c31281ab02c2 0x11fc239861501da)) (q (w 0x187c1ad839b01f6 0x1faa020c18d05ee 0x7d41f984e10f62 0x11cc2458333005a) (w 0x11cc20043498736 0xdee42186b286eb 0xd2431783750c52 0x189407d80410612)))) (q (q (q (w 0xbdc30f818d0c2e 0x18841cd835b0c2a 0xbcc30e865f0c36 0x18ba020c36d0c46) (w 0xd2630a80fb86f6 0x7d4170876f09c1 0x122c199802d0282 0x172409080270692)) (q (w 0xc1c184830f05ba 0x185430f86170c4a 0x188c1cd818d08e6 0x1874118846b06da) (w 0x86c10c82f705e6 0x186c3108041043a 0x3b41668270805b 0xb6c07d847f08e6))) (q (q (w 0x6ac0b08261012a 0x63430b8625005a 0x185417b861f01da 0xbcc30e847f0cbe) (w 0x87410d836d0c46 0xb630d86210082 0xe6c30a80ed0405 0xfa417b861f055e)) (q (w 0xcd415940fb831a 0x187c076861707f2 0x4842fc861505ee 0x172407d830705ba) (w 0x18a4157832f04f2 0x18740208219005a 0xe6c118846b05e6 0x186c0c6862106b6))))) (q (q (q (q (w 0x188c30a82f70c3e 0x8a42d7402d86da 0xc3c2e4807b0242 0x10c1e480fd060e) (w 0x18540c686170bf2 0xe7c17b861f055e 0x662020c6150382 0x3b402085e5012e)) (q (w 0x10630a82f70c3e 0x10602088390c51 0x4242de81850ec5 0x26c0a885af0562) (w 0xccc1458093013e 0x10e1e182f70c3e 0x25c070830f03e5 0x18a414e80430bca))) (q (q (w 0x104317848b048a 0x185c312865f08fe 0x187c076861b031a 0xdb4311861505ee) (w 0x1bf2016c283005a 0x18ac240802d0486 0x10618785a2805b 0xc341a982750945)) (q (w 0x38616a85f28087 0x1c2207dc09705c9 0x9dc2b040fd8612 0x50604387f68243) (w 0x35c0c6c2f90cfd 0x6ae32c802c8333 0x21604580850441 0x6d20f9c6d30059)))) (q (q (q (w 0x7ea0fac0350066 0x95209dc13b0a36 0x15fc42c843d0206 0xb22081c35d076e) (w 0xdbc1b441fb8536 0xbdc34f420386ba 0x8c601d873c8453 0x80c3fc823b0449)) (q (w 0xedc11880f50206 0xbb41b440f586ba 0x6bc0da84690c9a 0xbe4081c3bf023a) (w 0x8963bc82e48407 0x3163b080c501f1 0x1b820fdc28103f5 0x1442118c48d0656))) (q (q (w 0x8bc0f081d502e6 0x1dd411887850436 0xc3c07287890a42 0xfa402482af0756) (w 0x11f420d417388e6 0xbac2c3857b0072 0x8bc2ab855d0a1e 0x124157874906ae)) (q (w 0x86e10188668073 0x1c0404182b50441 0x20e0c5858903ca 0x80c30681c10c85) (w 0x91610187c68477 0x20bc04385bb01f1 0x874184803881f3 0x122c3a286e10dc6)))))) (q (q (q (q (q (w 0x1241f484730666 0x18fc3248647055e 0x70431886350c76 0xbe4010878f06f2) (w 0x3e60c580f88073 0x1b4c05280830f35 0xe407c80050006 0xb401184e50046)) (q (w 0xe60e0863a800b 0x18d431f81730b95 0x1ac401c81c10c62 0x8c0c5858905f2) (w 0x20e0e086468073 0x139435d80230072 0x9140168023000a 0x8ec10180f505e6))) (q (q (w 0x159c36e875c800b 0x18e201cc3e908e6 0x1410180a58a16 0x1b0405240058436) (w 0xeec3cb8733005a 0x1b8c07e40a5800a 0x1f34181828706aa 0x1bb4245833308fa)) (q (w 0x3e62d5855f0b42 0x3f62ac85b1095d 0x1ac210dc7b90009 0x83211dc18b0b12) (w 0x1d9c28c81e102ce 0x3e43ac83730e1e 0x11f42e5879b061e 0xbcc31b823b0666)))) (q (q (q (w 0x1241d781bd005a 0x18fc318842d06f2 0x122c07a863b08e6 0x1410d84d70c8e) (w 0x90c08141e1814a 0x8320f0c1e10bf6 0x78437f420d851e 0x78417987a683c3)) (q (w 0x70430842458206 0x1410d84d70206 0x6e40f0425583c2 0x8ec2e841038206) (w 0x3d433984730472 0x914052833303c2 0x40c01682550916 0x91c00b80a88373))) (q (q (w 0xd5c14a845d043a 0x19c17382e50416 0x16dc27a85490abe 0x14ec27585b90b66) (w 0x1b4c04981d7019e 0x3e427080fd0ace 0x175c2ed84730dc6 0x11f419983790b9a)) (q (w 0x209200bc0ed0916 0xc3c11c84530f42 0x6e411d80ed002e 0x9542458103005a) (w 0x3d4122833308fa 0x78400280a5085a 0x134c3a9801785f2 0x184a033c0050436))))) (q (q (q (q (w 0x134c00b80670406 0xb2002c0050436 0x69c016401789e2 0x296003821480cf) (w 0x33e31b81db0ba5 0xc5c07ac00b0541 0x3d207cc31f0e9e 0x15c16540f5801a)) (q (w 0x2de00180b70186 0x1562046c08d0059 0x2c05240c38072 0xc6419080f4814b) (w 0x264377866681fb 0x40e0e6849e8133 0x69e1f483ed043d 0xb20dcc4ad0059))) (q (q (w 0x6c02a41cd8dd2 0xc240b041d780e2 0x63e0c7802c82c3 0x1f720f0c7010059) (w 0x3e00783b903b6 0xb207fc0ff0059 0x6b401641a98352 0x226044802c835b)) (q (w 0xb2043c0870059 0x414016408f811e 0x62e0c5802c820b 0xb20cfc19f0059) (w 0x79c01641a18342 0x41e083802c83cf 0xb20f8c19503e1 0x1dfc01641eb83d6)))) (q (q (q (w 0x7960f2802c8407 0xb2105c75f0059 0x1a64016421b8a62 0x87e352802c843b) (w 0xb211dc65b0059 0x1ac401642458e5e 0x9562dd802c848f 0xb2138c82d0059)) (q (w 0x9440164275907a 0x9e62c2802c84a3 0x7ba140c7290059 0x142401641ef832a) (w 0xa1e3d0802c8507 0xb2145c6d10059 0x694016428f8fc2 0x7fe0ff802c834b))) (q (q (w 0xb2091c1230059 0x654048415382a6 0x31e0ca80c68123 0xb20cac7270059) (w 0x904016403b8076 0x68e0d1802c8483 0x1672016c1410059 0x3d20a0c09f0136)) (q (w 0x104a14dc31b0646 0x74401c429d88ee 0xa8622a83e48073 0xace229845b0471) (w 0x24c21882130bd9 0x57a109c6ed05d6 0xb1c0eb415f88e2 0xf2c083837683af))))))) (q (q (q (q (q (q (w 0xc140df8106856b 0xb1c1498376858f 0x88c182825b078a 0xb5416980a48527) (w 0xd401981b6814b 0x9c4182403384be 0xce01e8032836f 0x85a01ec1bf036d)) (q (w 0x23c163834d0066 0x6fc0c5803d010e 0xf61e282230526 0xd3423482230065) (w 0x10c418a4033878a 0x6de0f9820b0246 0x11a4138c0870351 0xa4c09186648527))) (q (q (w 0xd3417c803d0066 0x1f41054033878a 0x158c27a82870152 0x114075833306ae) (w 0x1b340db81290c1e 0x10ec22085c3098a 0xa94162825b088a 0xd341bb84610066)) (q (w 0xf434682f50d3a 0x88c1e282f105f2 0xbe401e83fc8067 0x1d02019c033020e) (w 0x1a72019c03305f2 0xf632280ed05ea 0x88c15a840500cd 0xc94022c40f0066)))) (q (q (q (w 0x191416c818f0646 0x11203ec741011a 0xc8c192867908d2 0x23432280330446) (w 0x1f8a022c25d0e82 0x114233828f0382 0x1914111825d00fa 0x382022c741011a)) (q (w 0x1443cc8221060e 0x1b1401182a9009a 0x7d4332407d8066 0x144292812281c3) (w 0x2a427d807c8253 0xfc01e80930122 0x97409482f50d3a 0x6f402285df0102))) (q (q (w 0x4b40bb807e807b 0xf6292803d036a 0xf4043823b07f9 0xf612e812901c2) (w 0x24001818b0f01 0xb5412982408007 0xc140825108ce 0x103a001c0330446)) (q (w 0x1b9a004c6450796 0x88c15a81a504fe 0x2412f83fd0066 0xe001803d0446) (w 0xad40d282850dcd 0xc1fd860f0796 0xe01e80330446 0xa82004c33b0c81))))) (q (q (q (q (w 0x7bc25a403d82b6 0x17d201fc4950d4e 0x7f425a4045815e 0xd04137407d8966) (w 0x1bb41758289082a 0x246145802280ff 0x1d603a8339064d 0x704054c72b0045)) (q (w 0x26c18a40af8c6e 0x38612a81f30442 0x2be05781e1048a 0x205a094c19f102d) (w 0x874094820b0342 0x18da057c7a9015e 0x1302057c0af0376 0x4dc01141298fce))) (q (q (w 0x41e0838022825b 0x6a2099c1330045 0x3943ad413785ae 0x95c066415b861e) (w 0x3742f540cd8696 0x3b42a0419f81da 0x69607685c08343 0x79400e883b035d)) (q (w 0x22403381a900ae 0x6940f980ed0256 0x3640c5819f01d2 0xb0c07c80b6803b) (w 0x6c17182b9057e 0x6e031808900ae 0x10c411082fb03ad 0x27c08a81690036)))) (q (q (q (w 0x62c0d780630136 0x6c0c582468037 0xbdc06e85ec8037 0x70c06c801d0036) (w 0x3a417b85c28037 0x7cc00e81c30036 0x7607185de8037 0x70c00e82f70341)) (q (w 0x1cac110401b8036 0x742f88020803b 0x9b401b861905f2 0x1554110826504d2) (w 0x741b2859c803b 0x861e88022803b 0x502031c0050c79 0x11e40af40898142))) (q (q (w 0x2de23e810c8143 0xc0a06ec18b035d 0x11bc14e40e388fa 0x3e6238814881d3) (w 0x332062c0ef0189 0x6fc0a640cd8116 0x42e22a810a821b 0x1fa0a0c3090461)) (q (w 0x11fc017407f846e 0x5261e78022805f 0x8a0a6c1810045 0x3fc01141018202) (w 0x57e1e4802281ff 0x8a0b4c3c70045 0x6140114181877a 0x5f60be8022830b)))))) (q (q (q (q (q (w 0x8a0bdc17b0045 0x12c011404f809e 0x13602680228097 0x8a082c1050045) (w 0x45c0114115822a 0x47608e8022822f 0x8a084c1090045 0x46c011405180a2)) (q (w 0x4c609880228237 0x492011c1350045 0x49c0874125824e 0x1560938054821f) (w 0x121a093c11b0a85 0x199411081358292 0x14fc0078362833f 0x41c0c582470372))) (q (q (w 0x85400e84a10422 0x6ec134826d04ca 0x150c2be80ed022a 0x67c26e84d30b4a) (w 0x88433282f30b3a 0x67e0dd8542801f 0x88424381c10291 0x49400741a18a86)) (q (w 0x40c0d7813f0406 0x854136846d093e 0x8840c581a109a6 0x1400e84a1042e) (w 0x70c007c19f0cca 0x70c323401d8a86 0xbe119802e8207 0x1640a6804f00e5)))) (q (q (q (w 0x67e08d801c827f 0x6860bb81b504c6 0x19f4346823301f5 0x6de08e81ae834b) (w 0x1ba0dcc11b035d 0x71a018c0730062 0x3dc01c406f8236 0x426084823c8073)) (q (w 0x6440da81150289 0x46c00741918362 0x64e0d881b50326 0x8a0e3c1070415) (w 0x3a08ec11d0302 0x98c09b810504aa 0x15ac2d486330912 0xd6c239818b06ce))) (q (q (w 0x1a541cb836106be 0x3e1f4869d000a 0x3dc105808f01c1 0x3e21682df001e) (w 0x7440f080e100cd 0x70416f842d001e 0x3e0e181bb0316 0x152417c85450ce1)) (q (w 0x1434a87cf0b66 0x5243dd86a10916 0x4de0e1869d0382 0x4140ebc12b03e5) (w 0x7be043801c83cb 0x62c09581b30236 0x4dc2f581e50416 0x82c04781bb0382))))) (q (q (q (q (w 0x70409b85eb03ca 0x48c07041378376 0x1a4c0af80e1838e 0xb7c09b869b001e) (w 0x6ec0e1869d0382 0x75c047820a801f 0x8041a185eb03ca 0xbe433880a90d36)) (q (w 0x3c34f81530d42 0x70c34e80050d2a 0x2052007c1bb0382 0x53402d81238096) (w 0x20340b1828c826f 0xd6c20b84bf0df2 0x4b20b1c48b08f6 0x45c01a814501fe))) (q (q (w 0x1c00e40358262 0x67a003c00d0016 0x80a005c1b50202 0x28c141400d81fe) (w 0x7ac00640a38236 0x3fe02d806a801b 0x87c006809100f9 0x5d4130407d892a)) (q (w 0x17403080f4822f 0xe02018c03100e2 0x194003405d8222 0x16c0a6807280c3) (w 0x53407f407381de 0x12c027822081eb 0x4460dd85ca81ff 0x3bc160806100e1)))) (w 0x18415d800680c3 0x18607781850582 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(1,1117018615159128116),(2,2040039),(3,14631420108),(4,14093884494344469569567),(5,779213455311913000),(6,139099831173160),(7,123151745474625),(9,99135754459968184181366789),(11,84672462872628),(13,4362502177),(14,9798992004),(16,132506789158952),(17,1044931881714384936),(21,19948973304261589441044484),(22,1134989028707237940),(23,1022627332334852472087108984872),(24,4868318109604165922084120947654791),(25,16175112393),(26,70124560519167615516966952),(27,16979533911),(28,126037490307247619250651237),(29,15504023604),(30,7464813136390581461053062255345711),(31,633902378470248625024443580469),(32,1585335794821365789),(33,940940819941250617650820399181),(34,38387896287281850947977286),(37,79723788034088),(38,110510113611816),(39,79723788017704),(40,110510113595432),(41,12101532542244949114885),(42,900795251014271017),(46,886415545135228242131799433289),(48,72845824128356207287140392),(49,16710942784),(51,103366039601204),(53,7637744768020833730696),(55,14429511720),(57,62870525909568882736169000),(58,3925101313739088668212658934113614508121653279),(59,17047003262),(60,2031657),(61,10671595667),(62,9445881522748597370920),(63,124826276911221665302241359),(65,16912449577),(66,131951932645510),(67,10000425012),(68,87421308928086),(70,10537312308),(71,10000310324),(72,125906698272808),(74,1842020080779714564),(76,38388006967746293205286972),(80,1693419987123494985),(81,118206560108584),(82,14161658060),(84,139104932995112),(86,2150128559605231334346751075393563),(87,139104932773974),(90,8191196629828961017998),(91,14093884498192559169583),(92,76169300279688057769386131),(93,886468435344661454830715985993),(97,106692315775973391331721252),(98,66497856770734981546819697),(99,623988277066311086771828523061),(102,77077248964448146896814213),(103,963856090553565245),(105,42207877481547380605548880427079573640),(107,6567504816533865685065),(109,97863380500520),(110,1359924),(112,8855482116402577834024),(113,14093884498192760496175),(116,4686036011203483730014),(121,10773348923201055662084),(122,62568294459168825069862952),(124,1032480380771010924905849700397),(125,1540282755446259743),(126,139104328851662),(127,1080944184649654312),(128,95118829854760),(129,16912449657),(130,90718635196456),(131,125905154768936),(132,1044961022799028264),(133,108208269694853647229050950),(134,314474553374939051565414858781),(135,1026915284114505769),(136,10469416988),(137,1459221259950268420),(138,11745419304),(139,2292174755704676234238833057022001),(140,38387564200843729930035217),(141,11208286248),(142,1085494515601571880),(143,124825649627337670324174870),(144,14020088513050675093573),(145,53198639737299335484858408),(146,1035923583015108649),(147,752181410978594856),(148,2576168112700127722386565512773654),(149,1008893737839919200),(150,1044931881580167208),(151,37363895547520873333259524109595395623388837290013),(153,1044926384022028328),(154,140754200436776),(155,52291945372594961009139752),(156,1432213955031851038),(157,32038895686787773401235486),(158,138551150108828),(159,7674624745369370665000),(160,37783211994024354503122976),(161,107602515179684354985713700),(162,12483674284),(163,14020088513049668231213),(164,136905372803112),(165,504463087085592613),(166,97318390079528),(167,15237582613719651172374),(168,29319919505397767626555414),(169,140204713123892),(170,66497893727275173822021780),(171,1693419988264558693),(173,37783433390982035298287645),(174,86441664311034065799340054),(175,136904835899432),(176,37783285731457754636795936),(177,34897343597550057887119129673395410492580658888748),(178,874017103607259134218629300233),(180,132506789388328),(182,1022569908321504767206524207113),(185,20771479608898340437385982625389551645),(187,1859734),(188,7727890247903465320234632484626505),(189,97318524297256),(190,132503030849576),(192,132506789404712),(193,15100084288),(194,132503030603816),(197,1466420),(198,138555176222792),(199,12013690932),(200,11543953448),(201,82472231436328),(202,12617670708),(204,623997041999702062441305981015),(208,137449020882984),(209,125906027847732),(210,846825948168123464490605592607),(211,6653432572926306143540192479879238),(212,97867541938228),(213,1148555904158957620),(214,103365100077108),(219,15503605800),(220,11946483752),(227,125904013918248),(228,126941712344346214680379418),(229,812186592599971412728172576772),(230,103366039478324),(231,17046683701),(236,519972560685220440430326427030716512968734),(240,12617556020),(241,4686035992509906690079),(243,139100906020916),(244,38388006895683748143300637),(246,14020088505353087230043),(247,81922609938484),(248,1135011022429847605),(249,1228852),(250,1122439),(253,8855513638850856026253),(255,9445872508950931685428),(256,4685981958111276752969),(257,12617809972),(258,314474552120375782775898505247),(259,34155954870289455863029782),(260,60450460408816211336028227),(261,11007066164),(262,33854018585800178959499308),(263,9298185900393027739715),(265,1022613431422051469313648025665),(269,97868145918004),(270,139100905914420),(274,29319919527919614054105110),(276,138555176222816),(277,1080990367828746304),(278,4612235510914549719069),(282,11678351510),(284,37783433390982036237852701),(287,124830151204883445431672919),(291,97868213100596),(292,140204713058509),(295,5192920853160968421677524556570796),(298,1105972),(304,15053020595190753755202),(305,16779067539),(307,126036604642849102045700197),(309,127004800712744),(312,97867541930036),(314,11007139892),(316,140754468184116),(323,426007),(328,8377269068686498840691419730460694),(330,1787969188669833225),(331,4868332964281059952614886513688712),(332,140202430685341),(333,131956228079773),(335,14020097521898996146268),(337,140754603188431),(341,309519165997544756919495245870),(345,4612122919273859915805),(347,72846082630499809720066185),(350,9445872498501275861020),(370,1540282755446259734),(372,623991300413729154540505931863),(373,3383639),(383,15053034108739421585474),(384,106394844035934000012558368),(389,72544035579941407848849472),(393,262472305979671133941301526556),(406,725166955476254736),(415,1540295949854367775),(418,8080394567646874599564),(419,4685981958111478079561),(424,15385147571205036466236),(431,15436906723),(437,139102583201856),(446,12987016787982040137801),(449,309520072839514945129158246432),(451,14020088513050473570349),(465,38388007003775089955758153),(472,1117018059497611305),(480,279808000370424893023302664236),(486,99136086636478846428848196),(491,14093884496543895789647),(497,1585335794821480477),(501,12618144960200965808201),(506,279805582297442755326731616278),(507,1148557009375502556),(509,16643981353),(513,1022588647557220072839063461958),(515,279805582297442758076450619465),(520,933445177517486532621052477519),(523,314470321470415540720478142508),(527,140204713058535),(536,1116980128896811128),(547,633901471333153050184327233708),(555,1540287703248609299),(585,14093884494344268259387),(618,1012738319093439253098075930628),(626,14362001449),(631,1842008532686258180),(633,314474553079800153585719427120),(638,257515709381291294091685036040),(639,14093884498192089227295),(640,3350811),(641,3547423),(642,3350821),(646,14352044320389790793794),(648,262470492037476332793191841836),(649,12618036868861838114889),(652,14020088509750529450013),(655,3350847),(656,279805884528888644087987830792),(657,999895335282401430),(660,11990861078954968186946),(665,3481929),(666,3514697),(669,14610298737421724516418),(674,12618144960200697258015),(676,3449175),(678,3514711),(687,3514721),(691,3416421),(695,3383655),(698,3481959),(705,2576175539736601708340871393149008),(707,3481969),(710,1153061707238981804),(714,4686036011203080994878),(760,139104932995301),(767,1153061708514443439),(771,140204713124062),(773,14020088509751603200059),(800,14093884494344268242975),(808,1153061709319733421),(818,1116972980930379896),(819,14020097521898996146236),(863,11141374087),(865,53199193144132843315757192),(874,14093884498192559169598),(876,2353039321721917269672125079879748),(877,255044061059611549399232200712),(878,3416445),(879,3121505),(881,37783433323428041827393568),(886,3383679),(888,314474553190408551085539557407),(889,1148557009912430812),(895,16710697024),(898,1157565308677881920),(904,1724931989905735712),(907,292183169190877664491053039648),(909,1228947),(914,1540300897388216351),(921,15033172021),(925,14020097521897922011165),(927,16643981365),(928,2031669),(929,3449161),(931,257520848017045989606123896840),(932,257520848090832965900962103304),(936,108203546837467422882717769),(938,14020592917858611003452),(940,309521886338924840862301519904),(941,309521886338924839761984585760),(949,14020097521899533074524),(950,137454121795771),(952,14020097521899197399100),(954,309520072655047512638869700640),(955,12987016787981905764384),(957,9335137996365948010660),(963,12101573072442572193833),(965,14093884496544566927454),(968,1139547059999326328),(973,10469777441),(977,38386973855493775927328800),(978,140754603188462),(981,117658348609669),(985,1117010915222388856),(986,1261090910939283464),(990,1843241),(991,16710811712),(996,1139547611096154164),(998,14093884498193632993367),(1003,140754603163759),(1004,16040476847),(1007,9150666049822886010953),(1013,107598678076773038438522948),(1015,12101532530700077023273),(1037,1585320401457192977),(1039,9445872513900143747292),(1043,108203214796074095909396553),(1048,2056342),(1052,140204444623077),(1055,31133566520765789206003734),(1063,14094852773213029195807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1b0a098c04b0039 0x64089417582f6 0xa9c38883d68033 0x27604e871a8227) (w 0x67e23a81df02b5 0x18f20d9c2f30e81 0x6ec32141d78376 0xe7c1d486a283cb)) (q (w 0x7f60dd863483d7 0x102c23d81790b05 0x100a0bcc3e9053e 0x8cc205856f00ba) (w 0x3cc00c801280bb 0x9dc13986d88027 0x8dc1a080448033 0x9ec00c40458916))) (q (q (w 0x1b5405b813a8033 0xcf417586ed067e 0x4ee1a782fc81e7 0xc3c39d86df06f9) (w 0x69c20685288423 0x15620d3c4350866 0xabc1a9840706a2 0x9411382c8842b)) (q (w 0x4fc02c810100d6 0xacc38b4025829a 0x51202cc0e7061e 0xfdc328835f0eda) (w 0x1e943c880a5084a 0x133c24a841f0546 0xd1c36740a58492 0x1a3c363818d0d6e)))) (q (q (q (w 0xc3c3ad40e7800a 0x1742080c47503be 0x17742ec85e1068e 0x174c108866e827f) (w 0xc2a0c6c68b0d22 0x2bc0e780050376 0x18e20e7c73f0366 0x2bc0e78211801e)) (q (w 0x1a020e7c73f0366 0x7a435c86c9042a 0x63409f81df061e 0x11d439f80050366) (w 0x19bc157810083d3 0xccc245868b0ba6 0x636348868f031a 0xccc0f482e90d8d))) (q (q (w 0x6cc0c6873f000a 0x174c072818c83d3 0x148422c8164831b 0xe7c0ad877702cb) (w 0x77c1878233055e 0x19ac364868108ea 0x4fc0f480e70d72 0x140d981cf031a)) (q (w 0x63409f80e50e7e 0x73c39f80050366 0x6c414a87b482b7 0x4c0ce81870312) (w 0x14ec28281bd0a4e 0x199c18882ff0a1a 0x14b425384a5070e 0x1742d084f90a2a))))) (q (q (q (q (w 0x8cc23e839f0102 0xd0419e848b08ea 0x1a5c32981df0402 0x682009c0050d2a) (w 0x441b8812b08c2 0x57c12581cb0432 0x14340de80a70a4e 0x199c18883e70d26)) (q (w 0x168429684a7094a 0xd042f5801300ba 0x77c2458343067a 0x80423e823308ea) (w 0x1a0c2ea8229073e 0x1a8434a86530d2e 0x73c0ad869b0ce2 0x4e39f80050366))) (q (q (w 0x75a02ec30b0c91 0x29e39f8081800a 0x1e92095c3290c0d 0xbac2b780bb0812) (w 0xe7c09583570aae 0x133405782af014e 0x29e00981b30e7e 0xfe1a580fd007d)) (q (w 0x29e07280a703c9 0xaf205dc12b07e9 0x2ec04b85c5007e 0x17642ee84cd0976) (w 0x1cfc0d980af000a 0x7f400980a70f36 0x1cfc0d980af0422 0x1040b2819e8027)))) (q (q (q (w 0xe7c11982af01ca 0xf0401e403f861e 0x15bc2c388270556 0x1164246848f07de) (w 0xe0c2ab855d08aa 0xc3c1ac81010eea 0xe7c072847503be 0x193c343868f055e)) (q (w 0x1cfc00281b30d16 0x191c318803e807b 0x1cfc0f280810376 0x7f40888013007a) (w 0xbe439f40138e66 0xbdc39f40138026 0x1cfc17b8012807b 0xfe057868e8027))) (q (q (w 0xfc002805d0c71 0x16043eb842e8083 0x125411982af0522 0x20404981908103) (w 0xc94379865107ce 0x18e431a86470456 0x1403180410e0a 0x6cc39f803f0026)) (q (w 0x190c0de873f05f2 0x13240fd80308083 0x1634062817b02ea 0x206077829903e2) (w 0x1c042827d05b9 0x1cc0a6806b0246 0x118c24e808100b6 0x1e0778299098e)))))) (q (q (q (q (q (w 0x5d401881fb02dd 0x3bc05a814502f6 0xc6077813700be 0x31a02dc0690169) (w 0x10202fc057004a 0x5400040418376 0x144c28383cd05a2 0x156c175802f0e86)) (q (w 0x1d241ab80290aae 0x6157839f0466 0x18da00ac03d0081 0x46c35f40298366) (w 0x12ec002805c805f 0xbe4014873f0c72 0x5540f840418e7e 0x3fc04280c50166))) (q (q (w 0x131c003849d0096 0x51402d80c6800f 0xc40bd814d010a 0xf02018c2990046) (w 0x47c0cd81970392 0x1d0c29680eb09fa 0x12e1198047049a 0x24c04a80110325)) (q (w 0x4e405883870096 0x147c28084570216 0x98436e82eb0ade 0x934186852f0a5a) (w 0x2f407580470e8e 0x4611980150026 0x46c093808500bd 0x1214018404b81fe)))) (q (q (q (w 0x1ec07f80070096 0x51405f8174800f 0x19407a80d5016a 0xcb407f80070536) (w 0x179c03d80110b7e 0x18fc02e822b0c6a 0x128405e80050c62 0x4c00a804100c6)) (q (w 0xcc419583290e7e 0x18d2008c029066a 0x460088031855e 0xa5a000c00107e9) (w 0x6d41a5817101a2 0xc240258007034e 0x155c1be8307061a 0x152c17585330b0e))) (q (q (w 0x14115863f0942 0x1e03d80ff0c6a 0x6440c9808b0049 0x3fc00382e50126) (w 0x3ac2f385bf00f6 0x8cc00080d901be 0x824002805d0c6a 0x5401480630022)) (q (w 0x6018873f0026 0x1e028804d0039 0x18e439f82f90001 0x4604f801c8003) (w 0x60f281bb0001 0x4e18682ad0e8d 0x601e81bd0001 0x18200ac3370225))))) (q (q (q (q (w 0x960278057068a 0x191a014c1bb0051 0x1cfc000813509ae 0x1cfc09a80008063) (w 0x34c0058234807b 0x4c2005c185025a 0x72005c00b009e 0xcb4005809f004a)) (q (w 0x962e5807b0b7e 0xcb404580110015 0x172c03d85bf004a 0x6840bb81088017) (w 0x24c1cd88310c76 0x3ac15881510e92 0x18f41198333008e 0x7743aa4025800a))) (q (q (w 0x2420480750892 0x155c2db87cd01c6 0x153415282ad0dba 0x15140a8854705d6) (w 0x6142f3809701be 0x8cc01285bf0016 0x11d400081490366 0x18f423f863f0c62)) (q (w 0x122c116873f000a 0x18e401486490666 0x1cfc01e84d30dfe 0x1cfc17b80310002) (w 0x207c230877a8003 0x6f40dd80008013 0x4540d74001837e 0x9ac0c0823e8017)))) (q (q (q (w 0x1faa012c63d0c72 0x7ba014c12107e2 0x62c05181c70346 0x406e40318002) (w 0xc60e28030807b 0x40c01881c306d5 0x5f401a86648063 0x68c10e81e7010e)) (q (w 0x62c04881c702d2 0xc33e83470d8a 0x2201ac001020e 0x408384db02d2) (w 0x87421885228013 0x62c04880f10346 0x170c19483430bda 0x19f435a81190402))) (q (q (w 0xc7400486c50006 0x46c01640418002 0x40c581c7035e 0x68c3d981f2805b) (w 0x11e00080310316 0x1a3436583fb0069 0x191201ac031008e 0xd434e87bd0082)) (q (w 0x1b2c1bc80470d1a 0x401d40358062 0xc023813a8077 0x1f2001c0010062) (w 0x1a7418e84d10012 0xd436683fb0006 0xc4365803b0d6a 0x20c01640038002))))))) (q (q (q (q (q (q (w 0xb618586388013 0xbcc0af85f101c1 0xc600080030012 0x143e482f90059) (w 0x704179803f05ee 0x400180090062 0x40a98648805b 0x2401881c1005a)) (q (w 0x63c13840038006 0xc443b540098002 0x46c0fa8132805b 0x7408d803c8063) (w 0x41c004818b0346 0x7201ac001038a 0x6e433240318062 0x68c0e081070012))) (q (q (w 0x191400080350316 0x1bb40ec4035806a 0x114c2ab80970eb2 0x58400983e3044a) (w 0x122c19987a3002a 0x4e18780e50466 0xc200ac2f90069 0x62c0d181070012)) (q (w 0x2601a815f0002 0x6c404d82550039 0x18d2018c0010316 0x7040044015802a) (w 0xec3df80348077 0x1c406082dc807b 0x740b582d500da 0x9540d7817f00aa)))) (q (q (q (w 0x1fbc40d82a50b7e 0xbac10c85330aae 0x24c17286db0a96 0x172c046824703e6) (w 0x12423f83330026 0x18f432483a50466 0xcc41c86350c62 0x62c0d180050006)) (q (w 0xf401d80350012 0xe01d86430002 0xa1c01882070bcd 0x4e00080050c7a) (w 0x68c01e80150006 0x401d80350316 0x243de803b0c72 0x2600081a88007))) (q (q (w 0x6b200ac00100cd 0x404640318002 0xd600080868067 0x62a01dc001011d) (w 0x4101403d8002 0x11e00081f28083 0x782024c0010415 0x410d404b8002)) (q (w 0x146000821c809f 0x91a02ac0010355 0x412a40578002 0x17e00081cc80b7) (w 0x9d200bc001002d 0x413c40618002 0x19600081fe80c7 0x652033c00102a5))))) (q (q (q (q (w 0x408240698002 0x6e000801a80d7 0x1b2a000c0010019 0xf4005400d8452) (w 0x1c609e812480db 0x17e034805f0039 0xd601a803b0039 0x1ce01d806b0011)) (q (w 0x45408d805100bd 0x1a3203ac03d036a 0x27400e407d8386 0x1be01e806f00e6) (w 0x71432240818382 0x18da037c06f0102 0x1be037807d80fa 0x7401d806b0061))) (q (q (w 0xbcc037403180d2 0x2e00580568077 0x2240234069807a 0x157c180803d00e6) (w 0x11cc18787710b56 0x1a142e980ed019e 0x1a401d8637007e 0xfe001806f0976)) (q (w 0x1bc01f82f30d05 0xfc01d84e4807f 0xfe01e81b68077 0x40a035c1150369) (w 0x110c011406f806e 0x19401884b7009a 0xc2040c02100a2 0x14608a811b00a2)))) (q (q (q (w 0x2060a284990101 0xd416a825905b9 0x5f4011804d000e 0xc1c17e80210102) (w 0x1d4109855706aa 0x432280ed0666 0xb7c028803d00e6 0x1bc36286cb0076)) (q (w 0x5f422340018076 0x10240198057009e 0x43407480210b96 0xccc1d183990c6a) (w 0x18fc31d803d0942 0x5f412740078006 0x172c0198057009e 0x940c0855707c6))) (q (q (w 0xec19980070c7a 0x190c001803d0942 0x425084df0386 0x1f6422340078976) (w 0xf402784a10042 0x15c17e800302fa 0xf401d82df0066 0x191423982390bbe)) (q (w 0x137c00386a90d8a 0x12ec00084a10916 0x6001803b0666 0x1aac35b803d0331) (w 0x2a400180050666 0x1440d740078076 0x1b1c011c03d0043 0x162003c001000e)))))) (q (q (q (q (q (w 0x1a8c2eb86730466 0x35c2ec40258006 0x9423982390ba2 0x11f417c8069007a) (w 0x9624580050666 0xf417c80d70c69 0x94026c63b0c7a 0xc002803b0666)) (q (w 0x191a000c0070002 0x2003c645006e 0x13c087402580f2 0x1340e08000806f) (w 0x94002803b0666 0x40c36540018006 0x1c0e0803d0042 0x70c31d40218076))) (q (q (w 0x13600186a9004b 0x76407c845d0e49 0x7b424980430a22 0x157c0b383db0cce) (w 0x3a436e82eb0dda 0x163c2cc84110b2a 0x83c0ab83a70b22 0x122c250833308fa)) (q (w 0x10e00183e908e6 0x8e401e800b0bbd 0x13423980430c8a 0x122c000803b0666) (w 0x714354400b8042 0x10c1fd404d8006 0x401d800b009a 0xd1c339400b8042)))) (q (q (q (w 0xc00286a305f2 0xb7c01180e68043 0x4005842d0976 0x16c01a40438076) (w 0xbe40e0805c809b 0x10b401d84bb0086 0x10e00580050002 0x13cc33b81d3022d)) (q (w 0x82404c8397008a 0x1661f48333068e 0x3dc1ab81d10185 0x18415781eb002a) (w 0xcc02c8675007a 0x8e43718141027e 0xfa417c805d01da 0xccc25d802108e6))) (q (q (w 0xc2458005085a 0x2c000803b0086 0x4007803a8003 0xbbc000c0010c72) (w 0x1ec008806a8017 0x3e01e807300ae 0x1aa2008c0030049 0xc000801105ee)) (q (w 0xe6423880288043 0xbdc005807c804b 0x2dc106400b8002 0xd0c42780fb0c82) (w 0x3e2014c00b08fa 0xa6392802908ba 0x1d201dc1830001 0xcc2ef40438862))))) (q (q (q (q (w 0x560e881db002a 0x7402780b9002d 0x5e0398031006a 0xb2018c2f50001) (w 0x3e40b1402d87e2 0xa4010404f86b6 0xd0c0a740298016 0xdc004405983ee)) (q (w 0x2ac01540098006 0x153c28180c90196 0x8cc0d2883f00a6 0x19f433182df0736) (w 0xadc1c8402b812e 0x60408e8423089a 0x164296802b0d6a 0x5f41a1809703ee))) (q (q (w 0x1942ef85ed02b2 0xc7403180510086 0x6c16f802109b6 0x70c3de803d00e6) (w 0xae00580010062 0xfc411780ad0625 0x1524252815d01f6 0xb3c2d081470a06)) (q (w 0x81409485b90b66 0x13fc0f180590de2 0xd3c1a1809703ee 0x122c005847d0002) (w 0x5a01bc02108e6 0x17b40078431005e 0xac3658015006e 0x1af433180310cfa)))) (q (q (q (w 0x43de80730386 0x417b801b007a 0x3cc0128416802b 0x7e42b386dd01f2) (w 0x3a42ca85910b1e 0x11f41ad83990906 0x18c401084730916 0x5e00583430c7e)) (q (w 0x6e00a82430075 0x50a00bc0170051 0x52c1838027006a 0x182c28c84d509de) (w 0x934027826103aa 0xfac22b80530496 0xd6c119816d00fe 0xbac2b383ad08e6))) (q (q (w 0x14d42c786ed0ade 0x164436e802d0b32 0x36c010800b0142 0x5c2f3800f0b96) (w 0xf43de86310c7e 0x1bb41758591075a 0x6c31a80a10b1e 0x8400580150002)) (q (w 0x5400580070c8a 0x1b12007c00105ee 0x3c321800f0386 0x2007c00105ee) (w 0x1c402f401585ee 0xf4002805b035e 0x2c0e18006802f 0x6e402f40078902)))))))) (q (q (q (q (w 0x1b7433381d1007a 0x441d384830b22 0x11bc005847d001e 0x1e00087bd000e) (w 0x41a780230019 0x3600087bd000e 0x7442d882670081 0x11cc24580990f16)) (q (w 0x1aa4007800d07d2 0x199a008c003000e 0x16d41308313025e 0x6419e86dd0b02) (w 0x442b8856f0aea 0x1141ad875102f2 0x11f4000834f0816 0x122c33186bd0016))) (q (q (w 0x1aa400683e908e6 0x1c007842d0fbe 0x6dc35a400b8006 0xc433e800b001b) (w 0x43de8007007a 0x1541314001802a 0x15c0dc8035003a 0x1e036803d00e6)) (q (w 0xde41af81c30d9a 0x32005c0030002 0x2e005803d0386 0x403b804d0091) (w 0x141af8007001b 0x432480030016 0xfc1af80068017 0x714003c0030016)))) (q (q (q (w 0x3e0e080068017 0x2c00782f90c89 0x440e086348023 0x3343d54011800e) (w 0x2402385ff003e 0x134c030803300ae 0x292004c007007a 0xbcc322401580ce)) (q (w 0x1a00dc2fd0033 0x6400d8009002e 0x34007800b002a 0x190a004c0110486) (w 0x1c3de8009001e 0xe8400286a28013 0xc00383b10756 0x3603c80068017))) (q (q (w 0x56006800f0f7d 0x12c297803900c1 0x5cc00987870b96 0x19c32380110466) (w 0x54004800b0c72 0x18fc31d86310c92 0x3c00680050c7a 0x60008003000e)) (w 0x82f70019 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h64 h76 h81 h91 h95 h96 h106 h108 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1608,Z2797,Z4022⟩,⟨(R u12 Z471 12),(R u101 Z1935 101),Z3052,Z4113⟩,⟨Z921,(R u101 Z2310 101),Z3449,Z921⟩,⟨Z1220,Z2619,Z3826,Z1220⟩⟩,⟨⟨(R u65 Z69 65),Z1750,Z2838,Z4042⟩,⟨(R u91 Z557 91),(R u101 Z1996 101),Z3158,Z4140⟩,⟨(R u91 Z980 91),(R u106 Z2372 106),Z3613,(R u91 Z980 91)⟩,⟨Z1320,Z2654,Z3873,Z1320⟩⟩,⟨⟨(R u12 Z150 12),Z1813,Z2899,(R Z4074 u96 96)⟩,⟨Z712,Z2053,(R Z3234 u64 64),Z4159⟩,⟨(R u85 Z1068 85),Z2399,Z3670,(R u85 Z1068 85)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z2683,Z3909,(R u28 (R u12 Z1411 12) 28)⟩⟩,⟨⟨Z333,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z4096⟩,⟨Z787,Z2183,(R Z3314 u96 96),Z787⟩,⟨(R u21 Z1133 21),Z2541,Z3763,(R u21 Z1133 21)⟩,⟨Z1520,(R u101 (R u85 Z2742 85) 101),Z3960,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1666 1) 37),Z2806,Z4027⟩,⟨Z502,(R u37 Z1960 37),Z3105,Z4128⟩,⟨Z925,Z2332,Z3505,Z925⟩,⟨(R u57 Z1245 57),Z2639,Z3830,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z90 1),(R u106 Z1758 106),Z2855,Z4046⟩,⟨(R (R u12 Z587 12) u44 44),Z2017,(R Z3182 u64 64),Z4145⟩,⟨Z1012,Z2382,Z3635,Z1012⟩,⟨(R (R Z1338 u92 92) u122 122),Z2659,Z3877,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1839 u44 44),Z2908,(R Z4078 u96 96)⟩,⟨Z747,Z2058,(R (R Z3262 u95 95) u123 123),Z4164⟩,⟨(R u21 Z1081 21),Z2424,Z3719,(R u21 Z1081 21)⟩,⟨Z1470,Z2688,Z3944,Z1470⟩⟩,⟨⟨Z382,(R u101 Z1894 101),(R u121 Z2943 121),Z4100⟩,⟨(R u12 Z794 12),(R Z2194 u44 44),Z3321,(R u12 Z794 12)⟩,⟨(R u85 Z1156 85),Z2565,Z3778,(R u85 Z1156 85)⟩,⟨Z1543,Z2764,Z3971,Z1543⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1692 65) 101),Z2814,Z4032⟩,⟨(R Z506 u76 76),(R u37 Z1971 37),(R u57 Z3117 57),Z4132⟩,⟨Z936,Z2349,Z3524,Z936⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2645 u123 123),Z3859,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z115 65),Z1771,(R Z2881 u64 64),(R Z4065 u96 96)⟩,⟨(R Z640 u5 5),Z2029,(R Z3205 u122 122),Z4149⟩,⟨(R Z1037 u92 92),Z2387,Z3654,(R Z1037 u92 92)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2665,Z3882,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z183,(R u108 Z1846 108),(R u57 Z2916 57),Z4084⟩,⟨Z768,(R u57 Z2080 57),Z3293,Z768⟩,⟨(R u85 Z1107 85),Z2439,Z3742,(R u85 Z1107 85)⟩,⟨Z1500,Z2692,Z3949,Z1500⟩⟩,⟨⟨Z404,(R u37 Z1906 37),(R u57 Z2948 57),Z4105⟩,⟨Z812,(R u108 (R u106 Z2251 106) 108),Z3328,Z812⟩,⟨Z1182,(R Z2588 u122 122),Z3786,Z1182⟩,⟨(R Z1548 u96 96),Z2770,Z3981,(R Z1548 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1712,Z2829,Z4037⟩,⟨(R u12 Z521 12),(R u101 Z1986 101),(R u121 Z3138 121),Z4136⟩,⟨Z969,(R u106 Z2361 106),Z3598,Z969⟩,⟨Z1293,Z2649,Z3863,Z1293⟩⟩,⟨⟨(R u65 Z128 65),Z1785,Z2887,(R Z4070 u96 96)⟩,⟨Z656,Z2046,(R Z3210 u122 122),Z4153⟩,⟨(R u21 Z1050 21),Z2391,Z3663,(R u21 Z1050 21)⟩,⟨(R u28 Z1405 28),Z2677,Z3886,(R u28 Z1405 28)⟩⟩,⟨⟨Z285,(R u108 Z1859 108),(R u57 Z2923 57),Z4088⟩,⟨Z777,(R u106 Z2150 106),Z3302,Z777⟩,⟨Z1129,(R (R Z2461 u44 44) u64 64),Z3759,Z1129⟩,⟨Z1515,(R u37 (R u21 Z2710 21) 37),Z3954,Z1515⟩⟩,⟨⟨(R u65 Z447 65),(R u37 Z1911 37),(R u57 Z3002 57),Z4109⟩,⟨Z901,(R u108 (R u106 Z2263 106) 108),Z3432,Z901⟩,⟨Z1202,Z2594,Z3816,Z1202⟩,⟨Z1569,Z2792,Z4017,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z1617 28),Z2802,Z4024⟩,⟨Z491,(R u101 Z1937 101),(R (R Z3073 u44 44) u64 64),Z4124⟩,⟨Z922,(R u101 Z2317 101),Z3467,Z922⟩,⟨Z1221,Z2627,Z3827,Z1221⟩⟩,⟨⟨(R u65 Z71 65),(R u106 Z1752 106),Z2839,Z4043⟩,⟨(R u91 Z558 91),(R u101 Z1998 101),(R Z3179 u64 64),Z4141⟩,⟨(R u91 Z982 91),(R u106 Z2373 106),Z3619,(R u91 Z982 91)⟩,⟨Z1331,Z2655,Z3874,Z1331⟩⟩,⟨⟨(R u12 Z156 12),Z1818,Z2900,(R Z4075 u96 96)⟩,⟨Z719,Z2055,(R Z3258 u123 123),Z4161⟩,⟨(R u85 Z1073 85),Z2401,Z3680,(R u85 Z1073 85)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z2684,Z3915,(R u28 (R u12 Z1413 12) 28)⟩⟩,⟨⟨Z334,(R u101 Z1889 101),(R u121 Z2940 121),Z4097⟩,⟨(R u12 Z789 12),(R Z2191 u44 44),Z3317,(R u12 Z789 12)⟩,⟨(R u21 Z1140 21),Z2560,Z3764,(R u21 Z1140 21)⟩,⟨Z1521,(R u101 (R u85 Z2745 85) 101),Z3963,Z1521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1672 1) 37),Z2811,Z4029⟩,⟨(R u106 Z503 106),(R u37 Z1961 37),(R u57 Z3106 57),Z4129⟩,⟨Z927,Z2333,Z3508,Z927⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2641 u123 123),Z3835,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u1 Z100 1),Z1761,Z2856,Z4047⟩,⟨Z619,Z2019,(R Z3184 u64 64),Z4146⟩,⟨Z1016,Z2383,Z3639,Z1016⟩,⟨(R Z1339 u122 122),Z2660,Z3878,(R Z1339 u122 122)⟩⟩,⟨⟨Z173,(R Z1842 u44 44),Z2909,Z4079⟩,⟨Z749,Z2060,(R (R Z3263 u95 95) u123 123),Z4165⟩,⟨(R u21 Z1083 21),Z2428,Z3721,(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),Z2689,(R Z3946 u96 96),(R u85 Z1481 85)⟩⟩,⟨⟨Z400,(R u101 Z1896 101),(R u121 Z2944 121),Z4101⟩,⟨(R u12 Z795 12),(R Z2195 u44 44),Z3322,(R u12 Z795 12)⟩,⟨(R u85 Z1167 85),Z2580,Z3780,(R u85 Z1167 85)⟩,⟨Z1544,Z2765,Z3972,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1698 65) 101),Z2815,Z4033⟩,⟨Z512,(R u37 Z1974 37),(R u57 Z3118 57),Z4133⟩,⟨(R Z957 u27 27),(R Z2351 u42 42),Z3525,(R Z957 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2646 u123 123),Z3860,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1773,(R Z2884 u64 64),(R Z4066 u96 96)⟩,⟨Z645,Z2030,(R Z3206 u122 122),Z4150⟩,⟨(R Z1039 u92 92),Z2388,Z3656,(R Z1039 u92 92)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z2666,Z3883,(R (R (R u91 Z1391 91) u92 92) u123 123)⟩⟩,⟨⟨Z186,(R u108 Z1852 108),(R u57 Z2917 57),Z4085⟩,⟨(R Z771 u95 95),(R u121 (R u106 Z2096 106) 121),Z3295,(R Z771 u95 95)⟩,⟨(R u85 Z1109 85),(R (R Z2456 u44 44) u64 64),Z3746,(R u85 Z1109 85)⟩,⟨Z1504,Z2693,Z3951,Z1504⟩⟩,⟨⟨Z405,(R u37 Z1907 37),(R u57 Z2951 57),Z4106⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 (R u106 Z2252 106) 108),Z3331,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1189,(R Z2589 u122 122),Z3787,Z1189⟩,⟨(R Z1550 u96 96),Z2771,Z3983,(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1724,Z2830,Z4038⟩,⟨(R u91 Z550 91),(R u101 Z1987 101),(R u121 Z3143 121),Z4137⟩,⟨(R u91 Z970 91),(R u106 Z2362 106),Z3608,(R u91 Z970 91)⟩,⟨(R u28 Z1300 28),Z2650,Z3864,(R u28 Z1300 28)⟩⟩,⟨⟨(R u65 Z129 65),Z1801,Z2888,(R Z4071 u96 96)⟩,⟨Z657,Z2047,Z3211,Z4155⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2392,Z3665,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z2678,Z3900,(R u28 (R u12 Z1406 12) 28)⟩⟩,⟨⟨Z287,(R u108 Z1862 108),(R u57 Z2924 57),Z4090⟩,⟨(R u12 Z778 12),(R u108 (R u106 Z2156 106) 108),Z3304,(R u12 Z778 12)⟩,⟨(R u21 Z1130 21),(R u57 Z2490 57),Z3760,(R u21 Z1130 21)⟩,⟨Z1516,(R u37 (R u21 Z2716 21) 37),Z3955,Z1516⟩⟩,⟨⟨Z455,(R u37 Z1913 37),(R u57 Z3010 57),Z4110⟩,⟨Z904,(R u108 Z2266 108),Z3434,Z904⟩,⟨Z1214,Z2615,Z3820,Z1214⟩,⟨(R Z1574 u27 27),Z2793,(R Z4019 u96 96),(R Z1574 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1630 u64 64),Z2803,Z4025⟩,⟨(R u106 Z492 106),(R u101 Z1939 101),(R u108 Z3095 108),Z4125⟩,⟨Z923,Z2325,Z3496,Z923⟩,⟨Z1227,Z2630,Z3828,Z1227⟩⟩,⟨⟨Z87,Z1754,Z2841,Z4044⟩,⟨(R Z560 u76 76),Z2011,(R Z3180 u64 64),Z4143⟩,⟨(R Z985 u81 81),(R u106 Z2374 106),Z3620,(R Z985 u81 81)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2657,Z3875,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u12 Z158 12),Z1819,Z2901,(R Z4076 u96 96)⟩,⟨Z720,Z2056,(R (R Z3259 u95 95) u123 123),Z4162⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2411,Z3716,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z2685,Z3940,(R u28 (R u12 Z1414 12) 28)⟩⟩,⟨⟨Z335,(R u101 Z1890 101),(R u121 Z2941 121),Z4098⟩,⟨(R u12 Z790 12),(R Z2192 u44 44),Z3318,(R u12 Z790 12)⟩,⟨(R u21 Z1142 21),Z2562,Z3775,(R u21 Z1142 21)⟩,⟨Z1532,(R u101 (R u85 Z2746 85) 101),Z3964,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1677 1) 37),Z2812,Z4030⟩,⟨(R u106 Z504 106),(R u37 Z1969 37),(R u57 Z3111 57),Z4130⟩,⟨Z929,Z2343,Z3517,Z929⟩,⟨(R u121 Z1268 121),(R Z2642 u123 123),Z3854,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z102 1),Z1765,Z2859,Z4048⟩,⟨Z621,Z2022,Z3199,Z4147⟩,⟨Z1018,Z2385,Z3652,Z1018⟩,⟨(R (R Z1340 u92 92) u122 122),Z2661,Z3880,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z177,(R Z1843 u44 44),Z2910,Z4080⟩,⟨Z757,Z2064,Z3291,Z4166⟩,⟨(R u21 Z1085 21),Z2429,Z3722,(R u21 Z1085 21)⟩,⟨(R u85 Z1482 85),Z2690,Z3947,(R u85 Z1482 85)⟩⟩,⟨⟨Z402,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4102⟩,⟨(R u12 Z796 12),(R u108 Z2205 108),Z3325,(R u12 Z796 12)⟩,⟨(R u85 Z1168 85),Z2583,Z3782,(R u85 Z1168 85)⟩,⟨Z1545,Z2767,Z3978,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1703 65) 101),Z2823,(R Z4035 u96 96)⟩,⟨(R u12 Z516 12),Z1983,(R u121 Z3132 121),Z4134⟩,⟨(R u91 Z967 91),(R Z2354 u42 42),Z3563,(R u91 Z967 91)⟩,⟨Z1288,Z2647,Z3861,Z1288⟩⟩,⟨⟨(R u65 Z117 65),Z1774,(R Z2885 u64 64),(R Z4067 u96 96)⟩,⟨Z647,Z2031,(R Z3207 u122 122),Z4151⟩,⟨(R Z1040 u92 92),Z2389,Z3658,(R Z1040 u92 92)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2674,Z3884,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R Z191 u76 76),(R u108 Z1853 108),(R u57 Z2919 57),Z4086⟩,⟨(R Z774 u95 95),(R u121 (R u106 Z2100 106) 121),Z3296,(R Z774 u95 95)⟩,⟨(R u85 Z1110 85),(R (R Z2458 u44 44) u64 64),Z3756,(R u85 Z1110 85)⟩,⟨Z1510,Z2696,Z3952,Z1510⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1908 37),(R u57 Z2953 57),Z4107⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 (R u106 Z2260 106) 108),Z3339,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1191,(R Z2591 u122 122),Z3789,Z1191⟩,⟨Z1557,Z2776,(R Z3987 u96 96),Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1728,Z2832,Z4040⟩,⟨(R u91 Z554 91),(R u101 Z1988 101),(R u121 Z3144 121),Z4138⟩,⟨(R u91 Z971 91),(R u106 Z2367 106),Z3611,(R u91 Z971 91)⟩,⟨Z1313,Z2652,Z3866,Z1313⟩⟩,⟨⟨(R u65 Z130 65),Z1808,Z2894,(R Z4072 u96 96)⟩,⟨Z671,Z2051,(R Z3232 u64 64),Z4156⟩,⟨(R u85 Z1060 85),Z2394,Z3666,(R u85 Z1060 85)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z2680,Z3901,(R u28 (R u12 Z1408 12) 28)⟩⟩,⟨⟨Z288,(R u108 Z1864 108),(R u57 Z2926 57),Z4092⟩,⟨(R u12 Z783 12),(R (R u106 Z2168 106) u122 122),Z3307,(R u12 Z783 12)⟩,⟨(R u21 Z1131 21),(R u121 Z2516 121),Z3761,(R u21 Z1131 21)⟩,⟨Z1518,(R u37 (R u21 Z2720 21) 37),Z3957,Z1518⟩⟩,⟨⟨Z459,(R u101 Z1932 101),(R u57 Z3011 57),Z4111⟩,⟨Z906,(R u108 (R Z2274 u76 76) 108),Z3436,Z906⟩,⟨Z1215,Z2616,Z3823,Z1215⟩,⟨(R Z1576 u27 27),Z2794,Z4020,(R Z1576 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1659,Z2804,Z4026⟩,⟨(R u106 Z495 106),(R u37 Z1959 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4126⟩,⟨Z924,Z2329,Z3500,Z924⟩,⟨Z1235,Z2636,Z3829,Z1235⟩⟩,⟨⟨Z88,(R u106 Z1756 106),Z2850,Z4045⟩,⟨(R u28 (R u12 Z582 12) 28),Z2016,(R Z3181 u64 64),Z4144⟩,⟨Z989,Z2379,Z3632,Z989⟩,⟨(R (R Z1337 u92 92) u122 122),Z2658,Z3876,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u12 Z159 12),Z1824,Z2907,(R Z4077 u96 96)⟩,⟨Z723,Z2057,(R (R Z3260 u95 95) u123 123),Z4163⟩,⟨(R u21 Z1078 21),Z2412,Z3718,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),Z2686,Z3943,(R u21 Z1449 21)⟩⟩,⟨⟨Z346,(R u101 Z1891 101),(R u121 Z2942 121),Z4099⟩,⟨Z793,(R Z2193 u44 44),Z3319,Z793⟩,⟨(R u21 Z1144 21),Z2563,Z3776,(R u21 Z1144 21)⟩,⟨Z1533,Z2753,(R Z3966 u96 96),Z1533⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u37 (R u1 Z1678 1) 37),Z2813,Z4031⟩,⟨(R u106 Z505 106),(R u37 Z1970 37),(R u57 Z3112 57),Z4131⟩,⟨(R Z932 u81 81),Z2345,Z3519,(R Z932 u81 81)⟩,⟨(R u121 Z1271 121),(R Z2644 u123 123),Z3858,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1770,(R Z2880 u64 64),Z4049⟩,⟨Z622,Z2028,Z3204,Z4148⟩,⟨(R Z1036 u92 92),Z2386,Z3653,(R Z1036 u92 92)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2663,Z3881,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z179,(R Z1844 u44 44),(R u57 Z2915 57),Z4083⟩,⟨Z763,(R u57 Z2076 57),Z3292,Z4167⟩,⟨(R u85 Z1106 85),Z2435,Z3724,(R u85 Z1106 85)⟩,⟨(R Z1496 u95 95),Z2691,Z3948,(R Z1496 u95 95)⟩⟩,⟨⟨Z403,(R u101 (R Z1904 u69 69) 101),(R u57 Z2947 57),Z4104⟩,⟨Z805,(R u108 (R u106 Z2250 106) 108),Z3327,Z805⟩,⟨(R Z1180 u95 95),Z2586,Z3784,(R Z1180 u95 95)⟩,⟨(R Z1547 u96 96),Z2768,Z3980,(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1704 65) 101),Z2824,Z4036⟩,⟨(R u12 Z519 12),(R u101 Z1985 101),(R u121 Z3137 121),Z4135⟩,⟨Z968,Z2359,Z3593,Z968⟩,⟨(R u28 Z1291 28),Z2648,Z3862,(R u28 Z1291 28)⟩⟩,⟨⟨(R u65 Z118 65),Z1782,Z2886,(R Z4069 u96 96)⟩,⟨Z648,Z2045,(R Z3209 u122 122),Z4152⟩,⟨(R Z1041 u92 92),Z2390,Z3661,(R Z1041 u92 92)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2675,Z3885,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z284,(R u108 Z1858 108),(R u57 Z2921 57),Z4087⟩,⟨(R Z775 u95 95),(R u108 (R u106 Z2147 106) 108),Z3301,(R Z775 u95 95)⟩,⟨(R u85 Z1111 85),(R (R Z2460 u44 44) u64 64),Z3758,(R u85 Z1111 85)⟩,⟨Z1513,Z2700,Z3953,Z1513⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1910 37),(R u57 Z3000 57),Z4108⟩,⟨Z883,(R u108 (R u106 Z2261 106) 108),Z3341,Z883⟩,⟨Z1197,(R Z2593 u122 122),Z3791,Z1197⟩,⟨Z1563,Z2790,Z3990,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1737 u42 42),Z2837,Z4041⟩,⟨(R u91 Z555 91),(R u101 Z1995 101),Z3155,Z4139⟩,⟨(R u91 Z979 91),Z2370,Z3612,(R u91 Z979 91)⟩,⟨Z1319,Z2653,Z3868,Z1319⟩⟩,⟨⟨Z141,Z1811,Z2896,(R Z4073 u96 96)⟩,⟨Z706,Z2052,(R Z3233 u64 64),Z4157⟩,⟨(R u85 Z1066 85),Z2395,Z3668,(R u85 Z1066 85)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z2682,(R Z3903 u96 96),(R u28 (R u12 Z1410 12) 28)⟩⟩,⟨⟨Z331,Z1867,(R u57 Z2929 57),Z4093⟩,⟨(R u12 Z784 12),Z2170,(R Z3313 u96 96),(R u12 Z784 12)⟩,⟨(R u21 Z1132 21),(R Z2537 u81 81),Z3762,(R u21 Z1132 21)⟩,⟨Z1519,(R u101 (R u85 Z2736 85) 101),Z3958,Z1519⟩⟩,⟨⟨(R u12 Z470 12),(R u101 Z1934 101),(R u57 Z3013 57),Z4112⟩,⟨Z920,(R u37 Z2278 37),Z3439,Z920⟩,⟨Z1218,Z2618,Z3825,Z1218⟩,⟨(R Z1578 u27 27),Z2796,Z4021,(R Z1578 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
