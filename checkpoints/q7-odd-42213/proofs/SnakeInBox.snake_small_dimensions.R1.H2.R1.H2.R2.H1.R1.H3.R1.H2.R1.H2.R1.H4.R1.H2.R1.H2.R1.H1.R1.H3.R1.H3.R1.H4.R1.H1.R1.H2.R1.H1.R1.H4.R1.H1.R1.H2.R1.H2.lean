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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (lf 1384489) (lf 14832738445) (lf 136904835670185)) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 11215841098488869093392) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 2080563207) (lf 548899) (lf 2080563207) (lf 2080563207)) (lf 1126003273486450842) (lf 53332690034775) (lf 8121131113)) (node (node (lf 122606218043535) (lf 126457259802696) (lf 122606218043535) (lf 122606218043535)) (lf 47834058006599) (lf 130307766132901) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (lf 385059) (lf 16040730831) (lf 68727060930661)) (node (node (lf 918828892453707908) (lf 85771570872336) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030800529) (lf 14967038103) (lf 132507191877809)) (node (node (lf 172041) (lf 109962437656616) (lf 172041) (lf 172041)) (lf 12685058221) (lf 123710025097375) (lf 2072701)) (node (node (lf 10805829789) (lf 125359358771296) (lf 10805829789) (lf 10805829789)) (lf 8486466154191170060422) (lf 128108608413863) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3424613) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 62128917192781) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 92369446043676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074901) (lf 6376104027) (lf 958547)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 17248526497) (lf 53332689952801) (lf 2089087)) (node (node (lf 55528894275589) (lf 15772467302) (lf 55528894275589) (lf 55528894275589)) (lf 13490495625) (lf 66527500755017) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 123709085556881) (lf 110620845065368920025317422)) (node (node (lf 3556941843) (lf 92369580261406) (lf 3556941843) (lf 3556941843)) (lf 1360022) (lf 68725987057693) (lf 1859763)) (node (node (lf 8117288054694580748428) (lf 15435874371) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1859779) (lf 17248821457) (lf 17249067249)) (node (node (lf 1026919682362613892) (lf 139654620758136) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1053962173398220994) (lf 128108608659625) (lf 3211577)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 5436465223) (lf 9150634525732254580904)) (node (node (lf 900812293645844612) (lf 3416479) (lf 900812293645844612) (lf 900812293645844612)) (lf 132503030849705) (lf 1810581) (lf 62129722695761)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860061) (lf 53332690001951) (lf 2056315)) (node (node (lf 999887088878010510) (lf 136352864600136) (lf 999887088878010510) (lf 999887088878010510)) (lf 56629748359175) (lf 1062977070778040484) (lf 3391749))) (node (node (node (lf 78582687194285503361908741) (lf 3277149) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532077) (lf 13893165199) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 13087408144) (lf 96216999387271) (lf 96216999387271)) (lf 3959857203) (lf 999917328870719638) (lf 141303419347121)) (node (node (lf 50029859676187) (lf 126455112319016) (lf 50029859676187) (lf 50029859676187)) (lf 16980091053) (lf 140202699579599) (lf 14020088513050675216444)) (node (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (lf 40136939708425) (lf 1071984270166999206) (lf 3473689))) (node (node (node (lf 2617434119) (lf 3408231) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 62127843385361) (lf 9298240007368016167084)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996995749) (lf 14967087323) (lf 974899)) (node (node (lf 85837127537679366701088780) (lf 131953475846196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 17181409440) (lf 1585320401457250336) (lf 14093884496544365527102)) (node (node (lf 99517413531813) (lf 139653412798566) (lf 99517413531813) (lf 99517413531813)) (lf 8560226109437932765320) (lf 62129454227529) (lf 3162411))) (node (node (node (lf 1140924421) (lf 3482023) (lf 1140924421) (lf 1140924421)) (lf 11879702695) (lf 132506252353681) (lf 132507192058063)) (node (node (lf 10182836931262867980292) (lf 117658348077086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 991273) (lf 15101305051) (lf 8121131109)) (node (node (lf 8117414157133615890572) (lf 1925315) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11953832472922519257092) (lf 6913040483) (lf 141304224686305)) (node (lf 56627600613383) (lf 7315529805) (lf 136904835915977) (lf 3277119)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 6375989319) (lf 893035)) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (lf 11879686313) (lf 52232641470535) (lf 13577312605488242360368)) (node (node (lf 14429708439) (lf 1925155) (lf 14429708439) (lf 14429708439)) (lf 68723570745373) (lf 69825364451415) (lf 8523833435)) (node (node (lf 53328528793629) (lf 125358687682646) (lf 53328528793629) (lf 53328528793629)) (lf 98531217785703672605851654) (lf 1892455) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 8781650092566125265038) (lf 110016382146554406048989228)) (node (node (lf 113811198713999) (lf 126453501706256) (lf 113811198713999) (lf 113811198713999)) (lf 12148170899) (lf 16711950551) (lf 9445818464107210014896)) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 9371954918371161194702) (lf 141304224653501)) (node (node (lf 319523) (lf 126459138850916) (lf 319523) (lf 319523)) (lf 12101424440460528091144) (lf 1908841) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 132505178595529) (lf 1957999)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 103366241173652) (lf 16846119067) (lf 811091)) (node (node (lf 121506840682651) (lf 13422362691) (lf 121506840682651) (lf 121506840682651)) (lf 1597507) (lf 15101321425) (lf 140754603163870)) (node (node (lf 125906229469349) (lf 16644923512) (lf 125906229469349) (lf 125906229469349)) (lf 1679555) (lf 57731139051561) (lf 3326251))) (node (node (node (lf 4899086345) (lf 3252619) (lf 4899086345) (lf 4899086345)) (lf 16040452263) (lf 8855446076609906933904) (lf 132507191861423)) (node (node (lf 99516339626117) (lf 10604077086) (lf 99516339626117) (lf 99516339626117)) (lf 4228341787) (lf 15101305037) (lf 7852564533)) (node (node (lf 86441664369572614550798358) (lf 16644595832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15369576645) (lf 59930162274341) (lf 17249018081)) (node (lf 127005338443943) (lf 7315496973) (lf 132506789388489) (lf 3178821)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 7449731087) (lf 1958123)) (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (lf 16174686381) (lf 12617996332616565440534) (lf 132507192107185)) (node (node (lf 2214780937) (lf 17046683683) (lf 2214780937) (lf 2214780937)) (lf 16980091067) (lf 105785658223678075989245982) (lf 16980598971)) (node (node (lf 6509830173) (lf 131955757547606) (lf 6509830173) (lf 6509830173)) (lf 127008023109831) (lf 108203214755541699262988326) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 62128917192783) (lf 132507057823949)) (node (node (lf 927837191354310790) (lf 138548129792016) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 2040009) (lf 9445818463007429755056)) (node (node (lf 102815008776339) (lf 13087703092) (lf 102815008776339) (lf 102815008776339)) (lf 69823216607263) (lf 9371954918370892693662) (lf 1153060609606910140)) (node (node (lf 55528357437477) (lf 136354743648356) (lf 55528357437477) (lf 55528357437477)) (lf 13490512069) (lf 57731273498665) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 132505178595473) (lf 69826572574799)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (lf 12013854871) (lf 53332555816989) (lf 2056419)) (node (node (lf 121506840682645) (lf 15033172035) (lf 121506840682645) (lf 121506840682645)) (lf 811075) (lf 15101305041) (lf 141304359002353)) (node (node (lf 125905692565637) (lf 136355548954736) (lf 125905692565637) (lf 125905692565637)) (lf 1794255) (lf 66527500509225) (lf 3326257))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 5839151123) (lf 140203773255855)) (node (node (lf 810733704834072708) (lf 138549069316126) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685107355) (lf 14832738461) (lf 8523800679)) (node (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (lf 13758931077) (lf 107598678076773038304034852) (lf 3187075)) (node (lf 11745419399) (lf 14027432077) (lf 128108474212521) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 15906480269) (lf 9150666052579048063176)) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 11216124826914795126824) (lf 14698569875) (lf 1974385)) (node (node (lf 5838725143) (lf 1597475) (lf 5838725143) (lf 5838725143)) (lf 1548349) (lf 69825498701915) (lf 1693419988264583272)) (node (node (lf 720663361889681550) (lf 13422649416) (lf 720663361889681550) (lf 720663361889681550)) (lf 56630151028807) (lf 128108474179749) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (lf 483363) (lf 14027448463) (lf 62129722662989)) (node (node (lf 9961593105863934074886) (lf 86871082516496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16174686353) (lf 14430036119) (lf 132507057856721)) (node (node (lf 270345) (lf 117659019165736) (lf 270345) (lf 270345)) (lf 12685058205) (lf 140202833862815) (lf 68726792364093)) (node (node (lf 10805829777) (lf 126458870415456) (lf 10805829777) (lf 10805829777)) (lf 8486466157489704943750) (lf 127008828350631) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3457381) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 53331750395921) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 98966515908636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557072917) (lf 6241869907) (lf 1007735)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 17248428193) (lf 1585320401457348688) (lf 14093884496544902529118)) (node (node (lf 88253503491431971867082756) (lf 131956831289446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15638077641) (lf 66527500754985) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243471) (lf 132505178579089) (lf 110621361578709332567638062)) (node (node (lf 1946329093) (lf 98966650126366) (lf 1946329093) (lf 1946329093)) (lf 11946737814) (lf 68725718491165) (lf 1728691)) (node (node (lf 8117414157133615939732) (lf 15436636262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 17248821409) (lf 17249067233)) (node (node (lf 1026919682631049348) (lf 139654889193596) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1679437) (lf 136905372803303) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 6376005711) (lf 9150666052579047833768)) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (lf 11879702673) (lf 1613973) (lf 13577312605488510992464)) (node (node (lf 14429642899) (lf 15301640227) (lf 14429642899) (lf 14429642899)) (lf 33538661785629) (lf 69825498701903) (lf 8523849851)) (node (node (lf 999886538786652302) (lf 138551887888456) (lf 999886538786652302) (lf 999886538786652302)) (lf 56630687948871) (lf 1044961022799544484) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 16040845519) (lf 68726792429645)) (node (node (lf 113809185431687) (lf 109960827043856) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 1843415) (lf 132507057660081)) (node (node (lf 10404369013426366930962) (lf 11275165736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16980091037) (lf 122609976598687) (lf 14020088513050138345532)) (node (node (lf 15100813457) (lf 136354475212896) (lf 15100813457) (lf 15100813457)) (lf 57729796874311) (lf 1044962122311188646) (lf 3522841))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 62128917192721) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996995733) (lf 16846135515) (lf 1007715)) (node (node (lf 85837127663781805736280084) (lf 136351522422836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140750106263712) (lf 1585320401323032608) (lf 14093884494345342271550)) (node (node (lf 95119098552453) (lf 16107044971) (lf 95119098552453) (lf 95119098552453)) (lf 647245) (lf 62129454227497) (lf 3195179))) (node (node (node (lf 4899020805) (lf 3506545) (lf 4899020805) (lf 4899020805)) (lf 11879702671) (lf 8855446076609906966728) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 123155906297886) (lf 99516339626131) (lf 99516339626131)) (lf 171531867422760) (lf 139103322218715) (lf 8121131061)) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (lf 11953940561512599404548) (lf 15504023779) (lf 17249050865)) (node (lf 10846892702916925472774) (lf 6241755205) (lf 136904835915945) (lf 3309887)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 7449731143) (lf 909419)) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 52232641470487) (lf 13577312604388730732592)) (node (node (lf 14429642887) (lf 16107044899) (lf 14429642887) (lf 14429642887)) (lf 11658617006051033448476) (lf 52232909938719) (lf 8523833403)) (node (node (lf 6509830175) (lf 126458199326806) (lf 6509830175) (lf 6509830175)) (lf 127007486189767) (lf 61029942616135) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (lf 128655344124076) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 113810124955783) (lf 15771762704) (lf 113810124955783) (lf 113810124955783)) (lf 1532083) (lf 16711868617) (lf 8892402629997261095088)) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (lf 139100905906333) (lf 8265145767599913156766) (lf 141304224522429)) (node (node (lf 417827) (lf 15301697636) (lf 417827) (lf 417827)) (lf 12101532526851584983048) (lf 62129454243941) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 114912858284177) (lf 69826572574823)) (node (node (lf 10403094675) (lf 10469859356) (lf 10403094675) (lf 10403094675)) (lf 99517749035156) (lf 9224371956933029675162) (lf 811059)) (node (node (lf 103914386186381) (lf 13423370312) (lf 103914386186381) (lf 103914386186381)) (lf 565315) (lf 17248821471) (lf 140754603065566)) (node (node (lf 125905424130181) (lf 16913358972) (lf 125905424130181) (lf 125905424130181)) (lf 1794253) (lf 66528037642313) (lf 3178801))) (node (node (node (lf 4899282953) (lf 3375481) (lf 4899282953) (lf 4899282953)) (lf 16040452239) (lf 8855446076609772716176) (lf 140203773452495)) (node (node (lf 10537312389) (lf 15771877406) (lf 10537312389) (lf 10537312389)) (lf 8254906427) (lf 16980386013) (lf 8523817079)) (node (node (lf 86441664369572614550765582) (lf 16912449603) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13490495621) (lf 107598678076773038304280644) (lf 17248952545)) (node (lf 11342766215) (lf 14027432133) (lf 132506789388457) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 1925347)) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (lf 132503030833297) (lf 12618104422856248672278) (lf 132507192074449)) (node (node (lf 270359) (lf 98967321215016) (lf 270359) (lf 270359)) (lf 103916399665309) (lf 140202833862875) (lf 17114816731)) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (lf 127008023044231) (lf 108203214782563847118569510) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 53331750412305) (lf 132507057823917)) (node (node (lf 1187857) (lf 139647641436176) (lf 1187857) (lf 1187857)) (lf 4094074931) (lf 16711950537) (lf 974965)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 1432179320012783646) (lf 1843297) (lf 1153060609606779068)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 110514274869385) (lf 66528037642343) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1458342) (lf 68725718605853) (lf 2056403)) (node (node (lf 121508719763613) (lf 15033983072) (lf 121508719763613) (lf 121508719763613)) (lf 1614019) (lf 17248821469) (lf 17249067261)) (node (node (lf 125906229436549) (lf 138554572243056) (lf 125906229436549) (lf 125906229436549)) (lf 1925327) (lf 132506789404901) (lf 3375413))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688721) (lf 1761491) (lf 9372026984762366017742)) (node (node (lf 1237015) (lf 139648580960286) (lf 1237015) (lf 1237015)) (lf 16845873339) (lf 16980353181) (lf 8523800663)) (node (node (lf 122606352326807) (lf 117661166649416) (lf 122606352326807) (lf 122606352326807)) (lf 15369543813) (lf 130307497681093) (lf 3195139)) (node (lf 15503581351) (lf 15906480325) (lf 136905372803273) (lf 3375433))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (lf 2751782949) (lf 8707854109071898083468) (lf 9150666052579048063144)) (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 1810643) (lf 62129856946281)) (node (node (lf 5838659591) (lf 13422362659) (lf 5838659591) (lf 5838659591)) (lf 33539064504349) (lf 53332690001999) (lf 17249018089)) (node (node (lf 999887088878043286) (lf 15772221512) (lf 999887088878043286) (lf 999887088878043286)) (lf 56630687899719) (lf 130307497435301) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 14966972615) (lf 62129722662957)) (node (node (lf 9961593105864873598982) (lf 92368640737296) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8855234388183685070992) (lf 118211661586583) (lf 132507057856689)) (node (node (lf 1261025489326342152) (lf 123156577386536) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 16980091061) (lf 140202699612375) (lf 14020088513050675347548)) (node (node (lf 15100813471) (lf 15033262176) (lf 15100813471) (lf 15100813471)) (lf 1646665) (lf 131407143297191) (lf 3408153))) (node (node (node (lf 4764803079) (lf 3506533) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 10469531676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 8255135771) (lf 974947)) (node (node (lf 33537319477275) (lf 12080472116) (lf 33537319477275) (lf 33537319477275)) (lf 12617908384) (lf 12986944728738600452128) (lf 14093884496544902529086)) (node (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14027399305) (lf 57731273269289) (lf 3326247))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 132506252353737) (lf 110621361574202983892762670)) (node (node (lf 3557007381) (lf 13087522846) (lf 3557007381) (lf 3557007381)) (lf 434217) (lf 12839366271999406604316) (lf 137454121795762)) (node (node (lf 8117414157133615939724) (lf 1925187) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55530505183301) (lf 9445746397716005126304) (lf 141304224751857)) (node (lf 1368103) (lf 5436448837) (lf 132506789404873) (lf 3211583)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 7449747535) (lf 9150666052578913616040)) (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16174686383) (lf 120960373522580) (lf 13577312605488510992432)) (node (node (lf 10671546503) (lf 15435874339) (lf 10671546503) (lf 10671546503)) (lf 68723570810925) (lf 53332689936415) (lf 8389615707)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 56630687883271) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 14966972559) (lf 68726792429613)) (node (node (lf 96217938927759) (lf 117657408552976) (lf 96217938927759) (lf 96217938927759)) (lf 1482931) (lf 1761481) (lf 141303419314385)) (node (node (lf 10404369013426501148690) (lf 15771959336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996946589) (lf 140202699579551) (lf 114852565098911132447113276)) (node (node (lf 1008894837821505680) (lf 138553498501216) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 44535120437257) (lf 1071984270166769830) (lf 3277083))) (node (node (node (lf 4765048839) (lf 3457383) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 14832853147) (lf 1007699)) (node (node (lf 85837127663781805736230924) (lf 138550545711156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17181311136) (lf 15101321437) (lf 1153061709118554334)) (node (node (lf 125905692598437) (lf 16108052592) (lf 125905692598437) (lf 125905692598437)) (lf 12175328519692063703106) (lf 66527500738633) (lf 3244331))) (node (node (node (lf 40134925950981) (lf 3539313) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 10537312403) (lf 125354929586206) (lf 10537312403) (lf 10537312403)) (lf 1531963) (lf 16980353243) (lf 8389566565)) (node (node (lf 34636696870927) (lf 16107724912) (lf 34636696870927) (lf 34636696870927)) (lf 13758963909) (lf 1053968771944571074) (lf 17249050849)) (node (lf 11745435815) (lf 7315497029) (lf 128108608430249) (lf 3350935)))) (node (node (node (node (lf 106662426886276) (lf 3359063) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 5302181903) (lf 1007723)) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833321) (lf 47834326425623) (lf 141303419363565)) (node (node (lf 963857191810515078) (lf 16643981347) (lf 963857191810515078) (lf 963857191810515078)) (lf 12685107381) (lf 69825364418639) (lf 17114833147)) (node (node (lf 53328528793617) (lf 14362173526) (lf 53328528793617) (lf 53328528793617)) (lf 113812943986823) (lf 108203214782563847118798918) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 53331750412361) (lf 110016824868412175078228012)) (node (node (lf 113811198828687) (lf 131951059927056) (lf 113811198828687) (lf 113811198828687)) (lf 1466515) (lf 1843401) (lf 9445818464107209818288)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 9298010295745849426076) (lf 9371954918371161194654) (lf 139104127525053)) (node (node (lf 811043) (lf 15772450916) (lf 811043) (lf 811043)) (lf 12101532530700077023240) (lf 66527500755045) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 14161191059) (lf 15771861020) (lf 14161191059) (lf 14161191059)) (lf 846776247694688404) (lf 1810525) (lf 679987)) (node (node (lf 121508719730843) (lf 14362001475) (lf 121508719730843) (lf 121508719730843)) (lf 581699) (lf 15101321377) (lf 140204511707358)) (node (node (lf 99517413499013) (lf 17046683755) (lf 99517413499013) (lf 99517413499013)) (lf 1925325) (lf 66528037642281) (lf 3211569))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1071953480082833550) (lf 1728595) (lf 140203773452463)) (node (node (lf 12147990677) (lf 131951999451166) (lf 12147990677) (lf 12147990677)) (lf 8254873627) (lf 15101304989) (lf 8121147495)) (node (node (lf 88521357615255) (lf 16913031292) (lf 88521357615255) (lf 88521357615255)) (lf 125907571875973) (lf 107598678076773038304280612) (lf 9482770506747171700960)) (node (lf 15503532199) (lf 14832771277) (lf 136904835899593) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 14027448519) (lf 2056427)) (node (node (lf 774704907479523460) (lf 3506559) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879653521) (lf 12618104419007622332438) (lf 132507192074417)) (node (node (lf 188425) (lf 11274838056) (lf 188425) (lf 188425)) (lf 139100906021045) (lf 140202833862871) (lf 17114816699)) (node (node (lf 6509830161) (lf 138552827412566) (lf 6509830161) (lf 6509830161)) (lf 7896134315035445444742) (lf 108203214782563297027211302) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 82209907429036952849072140) (lf 86871887822876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661834789) (lf 136354475983048) (lf 1007733)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685025441) (lf 53332690051153) (lf 1139548160517701820)) (node (node (lf 55528088969221) (lf 139653278580836) (lf 55528088969221) (lf 55528088969221)) (lf 128106595147913) (lf 62129454243913) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 114912724066449) (lf 69826438291535)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 1458326) (lf 68725987057741) (lf 2056371)) (node (node (lf 121508719730829) (lf 15301640259) (lf 121508719730829) (lf 121508719730829)) (lf 1630403) (lf 15101304993) (lf 141304358969585)) (node (node (lf 810742502202318980) (lf 139654083887216) (lf 810742502202318980) (lf 810742502202318980)) (lf 1794243) (lf 136904835916005) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672337) (lf 1794259) (lf 8855513644349823500462)) (node (node (lf 2080563219) (lf 11274616867) (lf 2080563219) (lf 2080563219)) (lf 12550824091) (lf 9298167940976811278492) (lf 7986798679)) (node (node (lf 87421577519247) (lf 123158724870216) (lf 87421577519247) (lf 87421577519247)) (lf 8412634141899923931268) (lf 130307497681061) (lf 3227907)) (node (lf 15503515783) (lf 13758931085) (lf 136905372803241) (lf 3408201))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347790445215167578120) (lf 1695823) (lf 8855486620552901755048)) (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318524493969) (lf 1810629) (lf 62129856946257)) (node (node (lf 10671546515) (lf 14362001443) (lf 10671546515) (lf 10671546515)) (lf 68723570860085) (lf 69825498701911) (lf 17181909224)) (node (node (lf 999887088878043278) (lf 131954818023496) (lf 999887088878043278) (lf 999887088878043278)) (lf 47833655336967) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 16040714439) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 98965710602256) (lf 87420906365063) (lf 87420906365063)) (lf 1466419) (lf 122609976533143) (lf 141303419347153)) (node (node (lf 1269787) (lf 125355600674856) (lf 1269787) (lf 1269787)) (lf 12684992669) (lf 140202699612319) (lf 14020088513050675347516)) (node (node (lf 10805813393) (lf 15772418144) (lf 10805813393) (lf 10805813393)) (lf 44535120453701) (lf 1071984270166999238) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 53331750363153) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93091568025196665124454420) (lf 104576584825608357357961242) (lf 974931)) (node (node (lf 85835946946058649289785356) (lf 15772057652) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 17181409456) (lf 1585320401457348640) (lf 14093884496544902398014)) (node (node (lf 88255274414894044026257412) (lf 138553901154406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15638012041) (lf 66528037642341) (lf 3375401))) (node (node (node (lf 4899020807) (lf 3457393) (lf 4899020807) (lf 4899020807)) (lf 7449468943) (lf 132505178546321) (lf 140203907735783)) (node (node (lf 3556941829) (lf 109961766567966) (lf 3556941829) (lf 3556941829)) (lf 991285) (lf 12839492372788972978204) (lf 8389599349)) (node (node (lf 8117414155484147122316) (lf 1597547) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55530236715013) (lf 1859683) (lf 17249050873)) (node (lf 56628003282983) (lf 6241787981) (lf 132506789404841) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 5436465167) (lf 1925227)) (node (node (lf 9887797121271134814221) (lf 3506557) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 132503030849681) (lf 1761367) (lf 13577312605488510795824)) (node (node (lf 118208171532423) (lf 876579) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810909) (lf 69825498701855) (lf 8389615675)) (node (node (lf 2214846493) (lf 123159664394326) (lf 2214846493) (lf 2214846493)) (lf 98530627489893313900199942) (lf 1062977070777794724) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 16040714383) (lf 68726792233005)) (node (node (lf 113810124972175) (lf 123154966773776) (lf 113810124972175) (lf 113810124972175)) (lf 12550840499) (lf 2040023) (lf 9445818464107210014928)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 140202699514015) (lf 14020088509751603462204)) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (lf 12101532530700077023300) (lf 1071983720075411622) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3506535) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 123709085573321) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 103366241173668) (lf 14967070875) (lf 1007667)) (node (node (lf 103914654638235) (lf 139650057355316) (lf 103914654638235) (lf 103914654638235)) (lf 140750106263712) (lf 123710025212065) (lf 140754603163886)) (node (node (lf 99517145063557) (lf 16643981419) (lf 99517145063557) (lf 99517145063557)) (lf 1695949) (lf 66527500738601) (lf 3309867))) (node (node (node (lf 2751602697) (lf 3391859) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 12147925139) (lf 126454441230366) (lf 12147925139) (lf 12147925139)) (lf 4228358203) (lf 14832853149) (lf 8389566517)) (node (node (lf 86441664234464075638292494) (lf 16643981379) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 125907840344261) (lf 1876069) (lf 17249018097)) (node (lf 96218610196615) (lf 7315628109) (lf 136905372803301) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 7449862223) (lf 1941739)) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 12618104422856248672326) (lf 132507192107217)) (node (node (lf 188437) (lf 16912449571) (lf 188437) (lf 188437)) (lf 12685107357) (lf 69825364418591) (lf 16980599003)) (node (node (lf 2214830097) (lf 15772336214) (lf 2214830097) (lf 2214830097)) (lf 127007083520135) (lf 108203214782563847118798886) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 62127843434569) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 136349106503696) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550824083) (lf 2040033) (lf 9445818464106941382832)) (node (node (lf 120407060603027) (lf 12080144436) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705567) (lf 9371954918371161129118) (lf 1153060609606910172)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 12101532530700077006856) (lf 57731273498697) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 123709085573265) (lf 62129856897071)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 103366241058964) (lf 68725987057755) (lf 111830139851395718072385586)) (node (node (lf 103914654638229) (lf 14362894422) (lf 103914654638229) (lf 103914654638229)) (lf 680003) (lf 141302345490593) (lf 141304359002361)) (node (node (lf 125906229502117) (lf 17047576702) (lf 125906229502117) (lf 125906229502117)) (lf 1695939) (lf 62129453998121) (lf 3244337))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 6107619411) (lf 131407143362735)) (node (node (lf 12147925125) (lf 136350046027806) (lf 12147925125) (lf 12147925125)) (lf 12685107379) (lf 16980353229) (lf 8121147479)) (node (node (lf 122606352326811) (lf 17046683715) (lf 122606352326811) (lf 122606352326811)) (lf 15369609413) (lf 107598678058756990325784612) (lf 3162371)) (node (lf 127004935774343) (lf 15906513101) (lf 136904835899561) (lf 3342661)))) (node (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (lf 1044931881915941000) (lf 14966989007) (lf 1941613)) (node (node (lf 918828891648401540) (lf 3539327) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686377) (lf 12618104422856248573974) (lf 141303419363537)) (node (node (lf 270357) (lf 13087604776) (lf 270357) (lf 270357)) (lf 139100906021021) (lf 140202833862863) (lf 9372081034554964132026)) (node (node (lf 88521357631633) (lf 139652339056726) (lf 88521357631633) (lf 88521357631633)) (lf 8486430125394151096454) (lf 131407277777063) (lf 3227925))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 82209907429036952849072136) (lf 10469269532) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094074917) (lf 1794139) (lf 958563)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 17248526513) (lf 53332690051105) (lf 1153060608667254972)) (node (node (lf 55528894341157) (lf 15435915366) (lf 55528894341157) (lf 55528894341157)) (lf 15638012101) (lf 62129454243881) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 1946329107) (lf 10603487262) (lf 1946329107) (lf 1946329107)) (lf 11946737814) (lf 53332555702301) (lf 1859795)) (node (node (lf 6936696433977169445004) (lf 15302418532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1728707) (lf 141302345474257) (lf 17249067257)) (node (node (lf 1026915284316102788) (lf 138555109113976) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1925339) (lf 128108608659657) (lf 3522869))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (lf 62125695639569) (lf 1728659) (lf 9372026984762365821102)) (node (node (lf 5838659603) (lf 12080021539) (lf 5838659603) (lf 5838659603)) (lf 16845856923) (lf 1826911) (lf 2039929)) (node (node (lf 122606218076303) (lf 125357748158536) (lf 122606218076303) (lf 122606218076303)) (lf 1630279) (lf 125909316706469) (lf 3252619)) (node (lf 1035923583082487942) (lf 15906611405) (lf 132506789159081) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a1e1c3c308d5 0x141424b49e5870a 0x21e441949e78716 0xab416e47a78f4e) (w 0x3c40e782d693d3 0x27ae385874681e3 0x27b636386cd0e8d 0x218c41fc889107d)) (q (w 0x127c363849893df 0xff61fe809e8933 0x205224fc5090931 0x27ce3fd89f1912a) (w 0xe142e283b30932 0x27de444888693eb 0x27ee39289f99062 0x18ac26e89fd8a8e))) (q (q (w 0x280613980b693ff 0x1d12501c6e10b51 0xbe40a04a058ca6 0x126a503c16102d2) (w 0x1cda364c6c90daa 0x22544494a098e2a 0x218a506c8851417 0x1a2c3928a0f93ee)) (q (w 0xad4159813e9423 0x127e081849e9427 0x253c50ac7571411 0x250250bc94b129a) (w 0x28664a4894d0c6e 0x286e3b387711359 0x24ea50ec5690b29 0x28864a58a1f8972)))) (q (q (q (w 0x1ece41888890f65 0x288e449889510e5 0x289638a875b0e75 0x289e4d581a511ed) (w 0x28a63af876713c5 0x2892515c883100d 0x22544174a2d864a 0x1524518c893145f)) (q (w 0x28d62dd86909467 0x28a44ef875b13c1 0x2134434881a946f 0x28ee2fc85869473) (w 0x125c517ca2f1029 0x20de41c8836947b 0xbd626282f50259 0x125c262c6cd0e85))) (q (q (w 0x290638a8738947f 0x7240e889b50465 0x291644a88849487 0x2182523c2910465) (w 0x18dc39f4a49912a 0x293641785489497 0xf343e7882d1019 0x7cc16f4a4f844a)) (q (w 0x3bc15882d094a3 0x2956077801494a7 0x105620a8419147d 0x1cea20cc29f068d) (w 0x1e1c3e84a3f864a 0x7cc17047d1844a 0x296615a82dc94af 0x278252dc3310e75))))) (q (q (q (q (w 0x1c641194a5d8df6 0x298615682d094bf 0x523eec8890fb9 0xad400a4a6392e2) (w 0x299e0f682e094cb 0x1cea534c6e30919 0x187c39f45578aae 0x29b643c887694d7)) (q (w 0x1d1a537c895108d 0x1c5c2694a718e22 0x1f3e3e7822494e7 0x872449ca491125) (w 0x29d62f68a4983ee 0xb7a53bc4270d01 0x29960fa839714ca 0x29e6241813709a5))) (q (q (w 0x1ae253dc29f0699 0x62253ec63f052a 0x126a53fc1a50a46 0x239400a49ed93da) (w 0x2a06270814c91cb 0x2a0e2ff829f0439 0x2952542c8791115 0x13843944a5581ee)) (q (w 0x2a261fd864c950f 0x60c21284cf0a61 0xdc42c544cf8312 0xf3451588569517) (w 0x21e440c4a8d8cc2 0x125c547c8991033 0x2a4e43c87fe9523 0x2a5e1da8a959066)))) (q (q (q (w 0x1c543a64a998a92 0xcdc19c82249537 0x1f34438877c953b 0x9343264a9f800e) (w 0x87a550c5870b16 0x2a8e3268247049a 0x8ca552c71f0dc9 0x150a553c31d065e)) (q (w 0x221c39449fb93f6 0x27e43944aa98f16 0xb4a556c54b1557 0x21c440441d583aa) (w 0x2ac63658574955f 0x125a559c2ad05a5 0x87a55ac6fb0a0e 0x190c2c34ab780fa))) (q (q (w 0xc7c19982329573 0xcce5188746863f 0x36a3c2c7870f09 0x1aa454447878562) (w 0x162410f858b048e 0xacc37246a983a2 0x2aee4f888849513 0x8ca40ec8391039)) (q (w 0x11142a44abd8566 0x2b064fc854a957f 0x152a561ca3d0a8d 0x19041f04ac5888a) (w 0xd7435b86b1083a 0x2aae5558546958f 0x8ca564ca2f0a8d 0x12e44904acb8e3a)))))) (q (q (q (q (q (w 0x2b3e41c8802959b 0xd323d5c78d0f55 0x112c2a44ad18342 0x2b562d0870695a7) (w 0x1df63bf877d000d 0x193a3bfc269068d 0x2b5e35886b707ee 0x1ca256cc1310309)) (q (w 0x187c3594adb8606 0x2b7e1f6872495bb 0x2b860fd8abd05b9 0x229a571c2ad059d) (w 0xab44a34ae5888e 0x2ba60f8823295cf 0x2504310876f1291 0x1dbc310892e95d7))) (q (q (w 0x175c1da4aed924e 0x2bc60398aef888a 0x1f7a0b2c13102c9 0xa741a2478d8f1a) (w 0x2a7e54f82248fbf 0x1b92579ca950a95 0x89215bc71d056e 0x1b3439247cd8f9a)) (q (w 0x2bde0fa892095eb 0x8ca404c8090799 0xc6c1194af9862a 0x21a4433431b865a) (w 0x1a4c433c835065b 0x13fc3aa4afb8a96 0x2bfe09984d295fb 0x1ff2580c71b0a4e)))) (q (q (q (w 0xe41684b03907e 0x2c1e0178088960b 0x2002584c24905a1 0x2c2e3d4880190d2) (w 0x2c36222844b1155 0x1a587c6450b11 0x151a3bbc7790eee 0x3ec24c47798332)) (q (w 0x2c4e07d89e89623 0xd12565c61d1595 0xacc1804b158346 0x141c5648ab4962f) (w 0x2c6e38a874e9633 0xe7258ec8810f71 0x2b5258fc35d095e 0x20bc2a34ad58ece))) (q (q (w 0x2c8e1bd858a9643 0x12e41ce83db15f1 0x2acc1688249095e 0xd7452a81fb055a) (w 0x221c3924b2580c2 0x4bc0b1478b8f16 0x2c9e03280c8910f 0x8cc193809702d1)) (q (w 0x61c00a813101e6 0x2bc447088c1020e 0x126440a878f0ff6 0x1841bf835d01f6) (w 0x126451785488f1f 0x239a595c5071653 0x3ec0c44b2d8206 0x248c2838934965f))))) (q (q (q (q (w 0x11fc15a86e49663 0x3b409780da9667 0x17245508940966b 0x1fec1d883b506c6) (w 0x2cac40a8123112a 0x141c1e783db0932 0x284a1d8c949088a 0x133c16e818b0342)) (q (w 0x3ec08188e3099f 0x1d7c3b7894f0762 0x16841bf893d1276 0x2c9456a853b0b46) (w 0xe64214842507b2 0x133c47043b18726 0x10a421283d903ea 0x3ec08184cf8732))) (q (q (w 0x1e3c26745a38a76 0x6340c9819909aa 0x24bc22285490a86 0x225441781f503f6) (w 0xdfc2d18499102a 0x10a421283db0a76 0x2bdc1cc8b311246 0x1dbc3af81f50726)) (q (w 0x168438383b105ca 0xec625c8061163e 0x2aaa267c76f13b9 0x168e377830f0322) (w 0x1b923c7c6210e49 0x1c9a17ec2ff05fa 0x150a56ac629061a 0x1b0c51e4af7945e)))) (q (q (q (w 0x28ac4154a3d8a8e 0x1d5228cc519079a 0x1b3424b482b8e3a 0x2c7e1908af89457) (w 0x224c3464b2585a2 0x196c13c8b2b8e86 0x2cde362857284f3 0x2ce635b83f70d61)) (q (w 0x2be259dc26f0171 0x520eac2d103aa 0x2b8c16880d10072 0xd740fd82ad163e) (w 0x145c24c4af980c2 0x1b442ca4b3d870a 0x2c7a5a0c49d167f 0x2d0e1a683490516))) (q (q (w 0x61a5a2c4490769 0xf8409f8b47816a 0x123427884e90a9a 0xb4401d822d0646) (w 0x69452a82d303aa 0x2c1457141d5802a 0xb6a5a4c2ad160b 0x194c3a14b4b855a)) (q (w 0x2d3e25a8988969b 0x252a5a8c8930d21 0x2d4e17482e51696 0xd34135826d0861) (w 0x156c2a6855d07c2 0x10cc24684f109d2 0x1fec09283b501ba 0x20541b188950f46))))))) (q (q (q (q (q (q (w 0x17141c28b3d13ea 0x145c0c7810300e6 0x15365a8874284d7 0x22622adc4b716a5) (w 0x15ac2d5455d90f2 0x4525a8c5dd102b 0x29825a9c00b0012 0x2d4c0f081df0492)) (q (w 0x2d5633a823283c3 0xd2413682450549 0x2a144204b57869a 0x59a5adc72716b3) (w 0x8a404d8141064e 0x71c58e87c88137 0x2c760858a62838f 0x3ec0924b5d80ba))) (q (q (w 0x2d8628e875096bf 0x12dc5b1c4ab1335 0x15543a94b6585d2 0x12d44c4826b13c2) (w 0x694513811508fe 0x2744247853b0682 0x9ac4c44b6792e2 0x11fc08384b511ee)) (q (w 0x23644e88b1f14c6 0x25c452a82d10646 0x11f409f426b855a 0x2c5a981d5030e) (w 0x1d8c4f0855304d6 0x7ec4e28b67069a 0x2364138826904de 0xb441918b1f062a)))) (q (q (q (w 0x123c16e805d14aa 0x756156897113a2 0x156c17482e51296 0x274c58f426b96ca) (w 0xc9c119455b864a 0x12dc1354b65862e 0x1c9c522884684d7 0x29162b486210b2e)) (q (w 0x2d9e2cd8a390939 0x29125b4c0fb05b9 0x77c1674a458dda 0xe8a5b5c229055e) (w 0x7ec3a984250a3a 0x27a416d805d04e2 0x27444f082330ec6 0xab41908315096e))) (q (q (w 0x252a5b6c35d05d2 0xb945b68b6f896e 0x2dba5b6c26b05d2 0x7fa5b8c2e905ca) (w 0xb6c02e826915f2 0x27843b189e9068e 0x2dc415684b713a2 0x2db413582e90402)) (q (w 0xed4585812495f3 0x2c7c52a82d09617 0x2d2c0308b6d83f6 0x12dc4e882ad06ba) (w 0x17c03082de96e7 0x76c5ae89e896eb 0x2dde1568b4b05a6 0x27a419284a51549))))) (q (q (q (q (w 0x2dd40ff822d0efe 0x2ddc2b68b4b055a 0xf6452a89d106ba 0x8045b9839f0742) (w 0xab45ba84b706ba 0x71c54e44a5874a 0x1a343a286210c52 0x1f1c4308899040e)) (q (w 0x225443c88f7002e 0x211c425811116ba 0x1be4329859b13d2 0xd741bf89c50742) (w 0xab45ba8915139e 0xd745b681e50e16 0xe941568b7513a2 0x298a0e3c5d700e6))) (q (q (w 0xb4457180d10072 0x109c33f4207855a 0x27640e382da8f8f 0x12943b6877313be) (w 0x12dc3a082e905ca 0x92c0b441c7855a 0x197432f8a4e894b 0x211e36885988cbf)) (q (w 0xba425b81c7169d 0x29520e3c26b15f2 0x184170426b86ba 0x2a7625a83a094ab) (w 0xba417281c716dd 0x2a962b585a8838f 0x1a3457cc87910c9 0x194c31085971096)))) (q (q (q (w 0x2d941a44b4f8ad2 0x16525aec34d051a 0x21e44204b6d8d96 0x1cb45ac85749083) (w 0x6e6376862d0372 0x15322aec55d1095 0x21a4426454d8e16 0x6e618881b88e5b)) (q (w 0x21363a7869d0699 0x16ba5b7c6210e4d 0xb6a5b9c65106fe 0x210a5bbc74f0b3e) (w 0x2be43ff484390d2 0x21a6134834c8fff 0xb4257cc0ad04e9 0x7ec16d4b798dba))) (q (q (w 0x1ca4542887696f7 0x21de373870b0e06 0x1d4c542c5550699 0x1d8c16d827104d2) (w 0x2dfe4f8887296fb 0x2e061c287030932 0x126a5c1ca230e05 0xc025bfc70316fe)) (q (w 0x13cc39f4b858262 0x1bcc5c189ea970f 0x2e2e1b185769713 0x58a5b0c76316c1) (w 0x170c4c041638262 0x18dc39c4b8d8bb2 0x26641c28986971f 0x2e4e02a85aa9723)))))) (q (q (q (q (q (w 0x200e41c88030769 0x20e63928a0f0d25 0xb3a507c0310b15 0x11241db4b958dc2) (w 0x2e6637082d2972f 0x1ada5cdc2b105a5 0x2825cec5f108ca 0x1e140034b9f8806)) (q (w 0x2e8638588388f0b 0xb6a5d1c28d163d 0x173c4db486990d2 0x7f416f4ba58baa) (w 0x2ea61c2859a974f 0x3225d5c0ad0311 0x199c0ff4bad814e 0x2ebe3a782db0cde))) (q (q (w 0x1d3a5d8c1db05a5 0x9c416d4bb38ca2 0x2ede38a874f176b 0x194c34887ff0769) (w 0x15a42cb4bb98892 0x2c2658482d29777 0x1a325dec1e505c1 0x19443aa4bbf8ca6)) (q (w 0xb8413781889783 0x2f1613482e09787 0xe145e3c5690b31 0x17416d4bc98dfa) (w 0x2f36565874e9797 0x1740fd8a9d03a9 0xab416d8971091e 0x12dc5b189d1163e)))) (q (q (q (w 0x9fc4ec41d585d2 0xd1c0d58773116e 0x75425b8277068a 0x71e4f482e9038e) (w 0x4520eac1a50699 0x212a4b8c0d11796 0x9b4565484b90f2 0xca418c823290f3)) (q (w 0x2d8e3738b88953b 0xcd25c4c51711c5 0x2c6a5e7c227045a 0x1d3a5e8ca9d04da) (w 0x15ac2d34bd38dba 0x2f165e2834c97ab 0x252a3dbc7ef0f6d 0x2dc25ebc2e505d2))) (q (q (w 0x1bdc52e41c7838e 0x1d443378aca94bb 0x2abc3f94b718ea6 0x2e8c1a44aaf879a) (w 0xa641a74ba3869a 0x2f6e36c858c97b3 0xd225eecacb0ea1 0x145c4f54bdf864a)) (q (w 0x28062178a0097c3 0x2cea1fec03707f9 0x187438f4b3b80b2 0x1a0630c86808e3f) (w 0xe8a33dc6190cf5 0x186433e43a386ba 0xe7e1ae839e8cfb 0xe722b6c3610ad9))))) (q (q (q (q (w 0xd6c1be439d86ba 0xe861ae83a086fb 0x192a33fc6190cfd 0x185c326464b8c2e) (w 0x192630b86488c9b 0x29da327c6170c9d 0x18643e34a778c32 0x18d630886348f8f)) (q (w 0x18c2319c6110c65 0x6c40f546318c22 0xdae1a9836a83d7 0xe421c7c355071d) (w 0x6bc0e1439186aa 0x198e30986628387 0x19921b4c35306d1 0x184c33046658c26))) (q (q (w 0x7160d781c48cc3 0x29d25f1c10d14ad 0x16dc5e44a7580f6 0x279637e89e49793) (w 0x2cf24f3c6fd13cd 0x1bcc43b4b3d8206 0x2f8637d8be090ef 0x2a8a563c22b158d)) (q (w 0x68c1a44aa38c2e 0x2d3e2d98b4e97cb 0x29924ffc6ed13fd 0x145420a4a6586ba) (w 0x168e27085a2882b 0x2d9a04dc3d30135 0x1bf45c04b678dfa 0x2f4619f8bd09703)))) (q (q (q (w 0x291232fc6130cbd 0x16f45dc4a458b66 0x1e0e3c180069773 0x1a3bdc77b000d) (w 0x1e2401440078f02 0x1e063e482248053 0xf32112c7cb0449 0x201c1e64789900a)) (q (w 0x1f2e40583cc8f93 0xf32402c80d0799 0x204420d43cd901e 0x201e41084c68837) (w 0x131a405c823098d 0x21bc36b44c7904a 0x106e44a841a8daf 0xa2403c895100d))) (q (q (w 0x222440540299112 0x1b5e44486d69017 0x1e723dac7ef0f69 0x22043c0479d8fde) (w 0x1e2644087888f03 0x8923bdc8830ef5 0x220c3e442259106 0x1e4e43887928f93)) (q (w 0x1eea3cfc8710f3d 0x21c43e047bb90e2 0x1fbe43887f28f83 0x1a3f9c8710ff1) (w 0x216c3e5400790b6 0x1e6e416879a8f97 0x1e0a3fac82d0fe9 0x20b44024783905a)))))))) (q (q (q (q (q (q (q (w 0x1ef63f687bc8ff3 0x1f123d7c7ed0f5d 0x1fb43ca47c58fda 0x1f663f687d88f2b) (w 0x523f6c9690029 0xd7c00a43d787ae 0xd6e1ad801486bf 0x52402c9030029)) (q (w 0xd4400a480d92ce 0xd761ae801486a3 0x521b0c3610029 0xf7400a43d187a2) (w 0x203e48f801487bb 0x52408c95f0029 0x25d400a482192a6 0x20964bc80149047))) (q (q (w 0x52416c96d0029 0x258c00a485b92ae 0x21c64ad801490df 0x52440c9390029) (w 0x231c00a48839152 0x4e00983e0802b 0xf82006c00d07c1 0x2b8417040118022)) (q (w 0x222637c8b4e87c3 0x26a20ac6fb0829 0x17045c0409b8016 0x21363b0884c912b) (w 0x15e2354c5f70d51 0x173c4bf41bb8376 0x4c53148a98bb2 0x231e4e8800d0022)))) (q (q (q (w 0x16aa481c6ed16dd 0x94439d491f83ea 0x78a4a9c64b1273 0x17b453a821b0486) (w 0x7445cd495783ee 0x24ec1c2894292b7 0x179c33386b092bf 0x11e41c3877c92c7)) (q (w 0x250a4b3c49b0932 0xb4a4b4c9490ca6 0x171c4a0496d839e 0x171c4e149759292) (w 0x254c39b49798b6a 0x1b9c37489ba92a7 0x1ba4375894094eb 0x24ec2e6894095c3))) (q (q (w 0x2dbe50182da969f 0x2e060fa86670bce 0x21e25cdc1f50b51 0x2f441a64879848a) (w 0x2a74145834c97cf 0x2f9c1a44be98692 0xabc01c82ce97cf 0x1b2c3924b6b96d6)) (q (w 0x1bb441f89f70aea 0x2fb622283b697d7 0x192a579caf3076d 0x2fc61ff8bef849a) (w 0x1cfc39d824714bd 0x79c0f48a9e94bf 0x2fce38a8750953f 0xb4401c824d03bd))))) (q (q (q (q (w 0x1cfc39d86dd059e 0xabc5b582d097eb 0xa5c145823296d7 0x29c62818a7097ef) (w 0x2fe621c84410799 0x2fda5fdc6230d15 0x28c42a34bfd96d6 0x300608882dc97ff)) (q (w 0x301647b8c03855a 0x17562ea85cb1371 0x151a603c18d0691 0x13545354c098a06) (w 0x302e29288c694d7 0x31a606c7190e75 0x29c0c44c0f815e 0x1e8600387a09823))) (q (q (w 0x1cea604c4d91811 0x444124c1387fe 0x32a60ac9d7001a 0x2fca60bc09100fe) (w 0x1e45d64c198eb6 0x15a43298594975b 0x3422980ca9837 0x1d1a60ec09100fe)) (q (w 0x15d44854c1f866e 0x15ca610c1af036a 0x25744b98c238c42 0x240a612c35306b2) (w 0x1f8c1894c278e16 0x30ae38787289853 0x2eb45314c2d8612 0x111457d4bad982e)))) (q (q (q (w 0x2c760898b1c95f7 0x30be12d825d0e89 0x30c612d825d0e95 0x18ca619c75b1481) (w 0x18ce308878910a2 0x204a61ac7610695 0x1fda226c44d0f12 0xd4c01283690f0a)) (q (w 0xd1c1908b709027 0x1f641e64c378ec2 0x1e863d080e88fb3 0x2eea025c04b0b31) (w 0x21ea61cc25d04b2 0xc945304c3b9086 0x126024804a987b 0x2b8a025c4351011))) (q (q (w 0x37c2734c3f864a 0x20243e5877d1052 0x1854309874281bf 0x310633387528c2b) (w 0x2f1a621c47b0919 0x1cc1da4bc78dea 0x15242068742988b 0x8e43934c478a16)) (q (w 0x33c3d04c498c5a 0x312e01d835a819f 0x3122626c447076d 0x2042627c62d1562) (w 0x314600680130022 0x208a629c3631885 0x6840a04c5581ee 0x11ec07a848c98af)))))) (q (q (q (q (q (w 0x316e31f8a4098b3 0x116433483990861 0x2dc262ec52b015e 0x2f663b081a117b2) (w 0x16a262fc85f0cc1 0x2dc2630c66b03f6 0x30de3b08c370532 0x4c006801110b5)) (q (w 0x2a541db4c63932e 0x2eb2632c549152b 0x1b643aa4bad833e 0x2a5e54b854a98cf) (w 0x1d263a586c30e91 0x2f323a5c76116e1 0x2f363b08299051a 0x2982634c3670765))) (q (q (w 0x231a635c32301ea 0x2d642b94c6d89ee 0x1bb431583e50e4a 0x32c0bc80c498df) (w 0x31ce181834698e3 0x31d6228845b118d 0x1ce263bc2fb16d5 0x2ffc4f54c798e32)) (q (w 0x2b8c5a481de97ff 0x31f63858aaa98f7 0x446254c7f8a1e 0x142c28188089903) (w 0x275c0098c149907 0x32163ab8a40982b 0x3192643caf113b9 0x18843494c8986c6)))) (q (q (q (w 0x323620e846a9917 0x152a5a1c1a31685 0xa341194c8f8886 0x324e1a38c918532) (w 0x325655587090e9d 0x5254aca950a85 0x1c9264bc0f501ee 0x3bc64b4c998e1a)) (q (w 0x15b630d856c992f 0x1c7a609cc131909 0x80c3464c9b8996 0x80e19685751776) (w 0x32762a38a310e85 0x1d0a64fc6530df2 0x2540b44ca18e16 0x3296337874e9947))) (q (q (w 0xa3e14780ad018d 0xc6e07a831b05a1 0x1d2c33784ff1929 0xd1c1818321163e) (w 0x324e5b58c92992b 0x1522626c0711899 0x329e21a83af0822 0x1bb41b2862b0ae5)) (q (w 0x32ae1fd837c9953 0x214a1c7c04d071d 0x10242ca47f58fea 0x215c3314853881a) (w 0xd4c1d78950995b 0xac0634caf86aa 0x14342a44cb18192 0x32d60f682da9967))))) (q (q (q (q (w 0x1b2c3aa86510b2d 0x27dc53787290e12 0x1bd4381887510e6 0x32e65368702996f) (w 0x151c55588330d86 0x1094253839c9977 0x35c0a0442580be 0x32f62848aaa894f)) (q (w 0x21f265fc50911c1 0xdc40ef4cc1906e 0x66427089fc9987 0x331e5de8596998b) (w 0x332624c83851599 0x332e0ce84470a91 0x31c064802b0141 0x333607d82e08057))) (q (q (w 0x1c2c5084ccf83ca 0x1c2c5954a118ca6 0x1d3a595c6f90ca6 0x15c05c4cd18cfa) (w 0x16c4346442d885a 0x153c2ab4cd38ca2 0x155e2e087028a9f 0xd3266ac6370e6d)) (q (w 0x335e1a483191922 0x1c0a66cc4b71261 0x2cde5368841166e 0x2ee266dc6671799) (w 0x14c5c94bb9870a 0x337631c86b89727 0x151c517ca2f0935 0x33862238b2899bf)))) (q (q (q (w 0x338e3818cc10a91 0x339649385c7125d 0x2a741a386991865 0x168a34ccb1b0cde) (w 0x248a2d1c50f0e16 0x1d6c5f34cbf997e 0x33a63ad8b1a99cf 0x335a675c5d30e05)) (q (w 0x11146714cd78ed6 0xe0c2ca4ced8ba6 0x194c3a443838caa 0x1a44433854a99df) (w 0x1c94361870299e3 0x20c441989f714da 0x33d62b58b9299e7 0x33de49085c11251))) (q (q (w 0x33e601d858303bd 0x337a67dcb590e5d 0x33fe5558cfd8d9a 0x162a661c3731985) (w 0x2b043974d019732 0xb4c58481de9583 0x341621480b89a07 0x150a683c6450e79)) (q (w 0x1bdc28487031982 0x342e4b388089a13 0xd12686c2a30699 0x211c4f24d0f864e) (w 0x27c453781e5108f 0x1c0c07d887305c2 0x170437b86e7112a 0x75c2c44d11870a))))))) (q (q (q (q (q (q (w 0x1b045554d138c76 0x18c41e586609a2b 0x345e2f187068797 0x34662d383b10b51) (w 0x1d7468dc5ef0e0d 0x347e37d89ea9a3b 0x337c36086cd1979 0x248c47086fd197b)) (q (w 0x348607d810b020e 0x203a691c4af1245 0x7945e440eb81d6 0x3bc4074d2585b6) (w 0x2f2c4f44d2781ee 0x1d9468d4d29855a 0x12341e7837c9a57 0x55c0ad8b530a66))) (q (q (w 0x2dc45e78ad10942 0x21a414686db0e36 0x7fc5d782270efe 0x347416d82dd00ba) (w 0xb9c49887070bf6 0x1440624baf9236 0x6b421681151a5b 0x2f22697c17b0942)) (q (w 0x1514491882f14de 0x22940d684470a5a 0x7fc0298059018a 0x138469782e103ca) (w 0x2d9411988c1049e 0x19bc34d818d068e 0x1d3c3a8884d1922 0x2ebc36e82b3056a)))) (q (q (q (w 0x34742fd89271242 0x24c429d892d0e0e 0x24a4499891b05ce 0x28406281ac80b3) (w 0x2894194832b17a2 0x1441e984c90786 0x4545a9853300ae 0xa921e1c17b0942)) (q (w 0xd1c136824717ee 0x12622fdc92d19d2 0x40c670484d870a 0x6840d388e1114a) (w 0x2ebe60383850692 0x33861738c6b1235 0xcb43498277068d 0x18842228549106a))) (q (q (w 0x2ebc49485e3125e 0x12bc4918707180e 0x13844608ce11262 0x2f4e5e982da975f) (w 0x181a698c1fb0cea 0x2d946988d3380b2 0x24b43838baf0646 0x3384498856f0e42)) (q (w 0x24841d284e11182 0x1d7c38385b10972 0x13844608ce11262 0x34d602e81fe975f) (w 0x2bea69bc75f0e0d 0x2d94603834704ee 0x178c49786211a62 0x15bc390892d1a66))))) (q (q (q (q (w 0x34dc2d889210ebe 0x298469480ea95f7 0x12e457d83231692 0x338449840eb975e) (w 0x24b464940eb81d6 0x171c6794afb8ade 0x1d3a649c6210dda 0x324c498870719a6)) (q (w 0x1c94384834704ee 0x1bb457d892f0c42 0x20d4196883113ee 0x3ac46081990a8e) (w 0x324c4974afb975e 0x334e3af87611262 0x1884497828d1929 0x2bec1818b1f0e5e))) (q (q (w 0x20c44fb86ed125a 0x23040cc854719a6 0x16257dcbaf01d6 0x1c243a7892f0cce) (w 0xc3c39787290c42 0x27dc6698afb1236 0x23040cc85471062 0x1c843768baf01d6)) (q (w 0x1b044f28d2280b3 0xc5c5fb8ad081d7 0x238445288c115f7 0x64c0ce8199180e) (w 0x47454c4baf925a 0x12bc49183851652 0x24a44908445175e 0x16c42ee85f5125e)))) (q (q (q (w 0x249c3af87071a3a 0x33844604c0780b2 0x34844944c9589c2 0xc0c58f880f03f6) (w 0x23045308bb10332 0xab44968ce11a4e 0x325402e82e71236 0x246c4f482ad05b6)) (q (w 0x249c603893105ce 0x13ec512405980b2 0xad41e14c078656 0x9c433c82e1176e) (w 0xd346748bf30d32 0x1c1c4968a9d17a2 0x9dc34643c38eb6 0x1d6c67483470ca2))) (q (q (w 0x1a6430f85b1125e 0x13542a38835065a 0x1c1c1e18c85144a 0x1d6c5d7853b125a) (w 0x4f21e1c0591266 0xc0406881590992 0x2fcc34c85fb02f6 0xab45f38c3d1866)) (q (w 0x246c1928a2d13d2 0x1c541e1893105ce 0x24b402c89330eb6 0x34402e880e80b3) (w 0x151a09ec2dd05b6 0x4f461e41598666 0xb9c48d82ad160a 0x2294151892e8667)))))) (q (q (q (q (q (w 0x6340ce8689068a 0x1c9438185470a86 0x22744fb8a6d106e 0x1b9c38588971132) (w 0x1bcc1998933192a 0x1dd21e1c059126a 0xd241a288a50546 0xccc29d818d033a)) (q (w 0x19822fdc0591262 0x110c21d86310b6a 0x15bc5b5443b8d0a 0x3740b681488887) (w 0x18c41f88a61017a 0x3244452843b0886 0xb9c48d892d0546 0x2f6342892f04ca))) (q (q (w 0x24842e685c10795 0xd1435981ad08ce 0x50c4978283017a 0xc4c2d8868502d6) (w 0x1f8c42887030676 0x29b43ea87e510ae 0x8943c087b50f3a 0x904177883b1066)) (q (w 0x27f455585470c3e 0x1d0c13286510bf6 0x1b9c64a83c313d6 0x23f419989330e16) (w 0x1bcc173853b1256 0x2f64988059126a 0x1b9c64a81991555 0xc8c49988c10e16)))) (q (q (q (w 0x246c05e8303064a 0x16449a893105ce 0x5b63b78d1a817b 0x15ac68c4283924e) (w 0x194c49483138bba 0x249c141892f0667 0x1f8417542838ca2 0x32744f58265044a)) (q (w 0x282c37f892b11fa 0x27f41208547105e 0x16449a870b1556 0x1bec69143c3817a) (w 0x2aac18483c30797 0x2f402c89350e16 0xf0c63588c08787 0x1c409243c39236))) (q (q (w 0x2294490843b8206 0x12bc0d384b91246 0x15bc14144438692 0x20ec3d5844315da) (w 0x1f9419d88c10606 0x24ac4fe8241044a 0x282c4f5826511fa 0xb0464e8547105e)) (q (w 0x2aac1e1830f060e 0x16449a80bd0e16 0x16449a80bd0796 0x12e407589208507) (w 0x249c32883131252 0xa0c35d86ed193a 0x2f402c89350e16 0x3ae2a3882f13e2))))) (q (q (q (q (w 0xa0e3298d2b125d 0x165449083851a45 0x1b2c38385b10bea 0x1d9c37c82830e86) (w 0xf0e2ee87068507 0x1d9c14184439252 0x3ec5de8bc88507 0x2f425c8cc91242)) (q (w 0xa0c4938d230bf7 0x1f8e02c8935017a 0xd941c084771a15 0xedc54b8cdf06ce) (w 0x20bc4f88121022e 0x21462a388331526 0x327413282f10675 0x20243888a71100e))) (q (q (w 0xe0424a877d0fce 0x2a5c08180ff020a 0x282c41d87ab024a 0x125637d8547105e) (w 0x125408e83a90931 0x20bc4f8836706ca 0x125637d88510a8e 0x11dc2b986231011)) (q (w 0x337c4b386c10da2 0xebc08e806b0702 0x248c37d8495152a 0x24844978445095e) (w 0x1f8c49485e90bc6 0xa0c49387070b62 0x2a4c07589330ece 0x20fc4f88a6f1416)))) (q (q (q (w 0x151c418882f1066 0x24d4495891d11fa 0x2022075c0bd00b2 0x1b44261857307de) (w 0x126c4b383810d82 0x12bc05e42838df6 0x1f8e32c8742892b 0xebc14184951245)) (q (w 0x1ac41f89f11526 0x20c44178833023a 0x23f4222854918ca 0x16449a892b123a) (w 0x1a941a3428381d6 0x29bc2fd44958e7e 0x8fc31945fb93e2 0x20f465385730aee))) (q (q (w 0x137c2fd87fb105e 0x125419588c109b2 0x15a426a891d0de2 0x12bc49185e31252) (w 0xa0c497876f01d6 0x125639080bd0b62 0x125448d832517e9 0xa0c497876f09aa)) (q (w 0x2f4075856f0b62 0x22944178cca892b 0x24b45ae81a70bf6 0x2f42f189290ede) (w 0x24cc27088c10c67 0x24bc2578923092a 0x16c407580bd0506 0x1a960728124892b))))))))) (q (q (q (q (q (q (q (q (w 0x23843f0810305d6 0x10d445281a30f92 0x15246658cd7075a 0x13643d1882f1266) (w 0x18cc46085fb09c2 0x247449685910c0e 0x15bc1d286ff1256 0x12bc49180eb07d6)) (q (w 0x1e121d6c495017a 0xf344b380ff020a 0x91c1a345fb9012 0xcac1f0873f0c67) (w 0x136424d88c101f6 0x1bec26a892d0986 0x105620a841a90a3 0x282c4f886590702))) (q (q (w 0x135c42889328837 0x20bc4f8841b0bf6 0x178c49784450a92 0x248c37d83ad1252) (w 0x24ac48e88fd095e 0xfac05e8059126a 0x1c1424a836701d6 0x13742fd43ad817a)) (q (w 0xa0c26b83670836 0x24cc49784450b92 0x27c438387670ede 0x2f4495891d11fa) (w 0x24d437d83ad01d6 0x28e42ca40eb80b2 0x1c1a24ac4990507 0x111449788518ede)))) (q (q (q (w 0x2f4075882f0a92 0x3ae05e8d23075a 0xcca1d6c6f91699 0x282c3a183338ca2) (w 0x29c62228549105e 0x1dbc499892f0e16 0x1bec5384a958ece 0x3ac49384af1246)) (q (w 0x29c602c8935017a 0x1c2c5388d1b125d 0x12bc49186fb152a 0x24d405e80eb124e) (w 0x27942214b4d80b2 0x1524366882f13e2 0x34ac497844514e2 0x1bec54a8b4d1266))) (q (q (w 0x3ac49384af1246 0x3ae05e8059126a 0x110e0d38bf7069d 0x3ac49084b90179) (w 0x15a43768c2281d7 0xed408e849894e3 0x1a2a08ecacf103a 0x194c1d688939126)) (q (w 0x196c3ec8280952b 0x1a2c34982390cb2 0x226c4fb832d1206 0x246a3ecc70b112e) (w 0x1e343698323058e 0x8dc4488575068a 0x9dc1408c490472 0x1bb4421832d0d26))))) (q (q (q (q (w 0x246c5fe83448473 0x210e181892d061a 0x210c527830705d5 0x1f8411c888d1206) (w 0x196432d87c90faa 0x249c38588a511fa 0x1d0a11cc91d1256 0x1f6411c82eb8796)) (q (w 0x17244fd84d709ba 0x1bb425c8921088a 0x24ac48e892715da 0x47c0ce818d0dfe) (w 0x24bc07581991182 0x1d9c499870b0ede 0x8e602c8935017a 0xd12175ca0b05d5))) (q (q (w 0x9dc39383cb8606 0xcb424d868f0d82 0x1d0c44c889b1032 0x1c2c25789230df6) (w 0x1f662de8acc8fab 0x248449183850769 0x2a4c3ec84b9095e 0xa23ecc3ad1132)) (q (w 0x1e242fd8797011e 0x126c2a183810986 0x227440c88370932 0x1bec3a188971132) (w 0x24844918363036e 0x12e425785870b12 0x1f6449485dd0ad6 0x1f5430f86290c4e)))) (q (q (q (w 0x634495891d11fa 0x48c08f8199033a 0x24cc38580eb0236 0x24bc11c83330ece) (w 0x16449a80bd0ede 0xa42228acc8053 0xa605e876f125e 0xccc01482eb1109)) (q (w 0x24cc497870b0472 0x16449a87670ede 0x2bec5f24029817a 0x664460802900b3) (w 0x64c470819d114a 0x2d92014c92d01d6 0x6841a4875304da 0x2ed4565408f95a2))) (q (q (w 0x7fa05ec7530ea2 0xd12075c2db0b3e 0x30211cc1a317ee 0x2382175c02f006a) (w 0x1d42199c50f1806 0x12a459887d58ebe 0xb8436e86e300c2 0x32fa3ecc4ff05ba)) (q (w 0x1f663ec8113021a 0x1d4c36e8bb501d5 0x3ae3af87070ea2 0x62c0c481a1027d) (w 0xe7c13783d90fc3 0x12a41d884b303fe 0xb8437182b3056a 0x143c470811105ba)))))) (q (q (q (q (q (w 0x1f6407589351662 0x2cc21d8c02909fe 0x32da199c9350666 0x24a43738c950b76) (w 0x2c7c19281fb1266 0x30dc497892d0606 0xccc16d81e509fe 0xb9c48d82ad0052)) (q (w 0x2982014c3b11262 0x4f61568b05027a 0x24c4173891b0052 0x2df449240298762) (w 0x24b458f82ad0052 0x249c5ce89208763 0x16ec2da85c1125e 0xb6c0fd82691252))) (q (q (w 0x12ce0148925176a 0x248a3ecc0711771 0x12d44908b3d0956 0x24a4470887313e2) (w 0x12cc0fd81a50e06 0xa449282db10d2 0x24b458f82ad0dce 0x24d437983251266)) (q (w 0x7e416d44b38762 0x24760388b969087 0xddc05080cb114a 0x203c23f848d06c6) (w 0xb4c5d88561160e 0x240c49388431a4e 0x21d443e89f7159e 0x174c43b870309aa)))) (q (q (q (w 0x1b9c01489251242 0x28638586f3055a 0x28401484b51249 0x1dcc19f8341125e) (w 0xc0c01489250966 0xc9449983230642 0xec449a892d163e 0x27c45378b408143)) (q (w 0x24940508cd88763 0x9a40ff40a18052 0x22963fd83b48967 0x4f2566c4650d71) (w 0x2a3c1d640a18142 0x2a3e0d58be8827b 0x28448d82e719b1 0x15d2014c029124a))) (q (q (w 0x337a050c5690b66 0x135c2808aed88ee 0x2b144fc872e95f7 0x1c0a583c4dd0c4e) (w 0x25742e38c251876 0x2d060cc854a9663 0xb5c16882b11895 0x19441894b4d891a)) (q (w 0x1d4c139818896fb 0x2ebe0ca8ad2973b 0x169a046c7970119 0x1e5e2b586730726) (w 0x7725e8c6670e99 0xcac39f4be5849a 0x2fa6195873a97cf 0x1d4a5fec5230ea5))))) (q (q (q (q (w 0x1cf2611c66d0a5e 0xca439c4c3b89f6 0x3292624c6450e2a 0x1d5c5f94c858e2a) (w 0x32963288594992b 0x27be2b989ef0d15 0x17241d78b031849 0x30961a9835512ba)) (q (w 0x2b4a653c3710b0d 0x19b43a94cb7833a 0x33260c98546997f 0x1592669c0fb0309) (w 0xa7c35c4cd98a46 0x31e631b8c7899c3 0x162a685c2530c99 0x1db451f4d218ad6))) (q (q (w 0x107c21087529a47 0x16f44f98cae9a4f 0xd5c4a8844513ca 0x32be519874893e7) (w 0x1ac2699c4510d6d 0x14242a34d398ce2 0x34f60fa82e09a77 0x1b7c2c58be50b0d)) (q (w 0x34fe0fa821a97cb 0x1cda6a0c7691495 0x350e38a86370eb2 0x1c1a6a2c2610cc5) (w 0x7d416f4d478eca 0x14de1e985369a93 0x29026a5c6e105bd 0x178c6a346338c66)))) (q (q (q (w 0x353626a873c9483 0x36a6a7c24b03b9 0x167209bc483026e 0x4e4180448383ca) (w 0x16760e88ab28273 0x86a6a8c6dd05b9 0x19fa6a9c5ed0102 0xabc1674d5584da)) (q (w 0xa145234d5783a2 0xfbc26083cc948f 0x356e01d81dc9ab3 0x7aa6aec0650249) (w 0x357e2ca859904c2 0x15226b0c56b123d 0xb4a08cc3b50232 0x32726b1c2ad01ea))) (q (q (w 0x16f41c14d658e16 0x11fc07787868707 0x17042e989c28f0f 0xe401682149acf) (w 0x1c2c1878a869ad3 0x111c0ca8548950f 0x35862f08d609ad7 0x35b6139842f0cf9)) (q (w 0xe426b7c6dd10d1 0x12dc4844d718812 0x2f2451c84989ae7 0x12e44824d75870a) (w 0x24242838d751aef 0x20126bcc1b1096e 0x35ee5a482d101a2 0x35f606880f71009))))))) (q (q (q (q (q (q (w 0x35fe61e89e91a52 0xd326c0c4330189 0x1d7c0758d8382f6 0x242c0f08d791232) (w 0x2434134805d01f6 0x2acc4888b1f03f6 0x44446f40eb891e 0x3274283850f120e)) (q (w 0x244c38586f90ca6 0x7863af876f1232 0xe1446fc445152d 0x17bc482891300e6) (w 0x12bc48380eb0bea 0x13840f087070b62 0x245c0e389090332 0xc8c45f82011afe))) (q (q (w 0x244458f81fb121a 0x1746bd805d1afa 0x3ae15682db055a 0xb440688d291009) (w 0x2c7a0f0c2ad1692 0x3ac47e81e1196a 0x3ae4f482ad1222 0x16620f0c4af120d)) (q (w 0x6d40d886fd070a 0x22fe31085748beb 0x18846108b590e49 0x135443b49079216) (w 0x25b607b896c96b3 0xd1a528c11314a1 0xba447e4d798ed6 0x20164b688049af7)))) (q (q (q (w 0xab416f81f301de 0xb6c02e88049afb 0x20161568d7d01a2 0x35f60f980d70229) (w 0x2c926bfc2ad12d9 0x32d440282ad1222 0x13fc24d4805855a 0x24544028d7a964b)) (q (w 0x7ec55240eb81d6 0x1316262849a900b 0x2c6a552c4f30e6d 0x1d743834d7b8cce) (w 0x1bb44834d858bfa 0x2df448649079216 0x1d0a6c3c743075a 0x152a6c4c70b0a0e))) (q (q (w 0x3ec2544d8b89c2 0x242c3108c209b1b 0x355e18a8d569b1f 0x36462d484270739) (w 0x241c2a18a311b0d 0x28c6328868a920f 0x243444d8313065a 0x1c8c6108a951b0e)) (q (w 0x3ac47f86ef120e 0x188448947238a0e 0x17dc2fe890b1842 0x3ac47f86ef0b62) (w 0x484644848c9843 0xb1c26a80dd023e 0x1f740d78723120e 0x1bbc36b8475107e))))) (q (q (q (q (w 0x6cc0da80eb11fe 0x8720d7c507088a 0x109c1ce8d551726 0xc4c2b581f51ac2) (w 0x17242de890b121a 0x244c1d2848f035e 0x1c1c3af89190ede 0x23fc17288fd1842)) (q (w 0x35dc6b9883f01d6 0x23fc3778d8e835f 0xdc424641b381d6 0x1c8e6c8891e836b) (w 0x6bc644c2e71229 0x34ea0d7c0eb11fe 0xb9c47f4d3b8326 0x19b46994d5581d6))) (q (q (w 0x35ce2d88d369a67 0x23f407582e511fd 0x24643af87071842 0x2452610c83f0e16) (w 0x6be0d78c211aaa 0x2434610c5e310a1 0x212425c89050bea 0x361e6aa8915035e)) (q (w 0x64c3e587e90675 0x152432c84d709ba 0x141c6c4890713d6 0x240411182210e16) (w 0x111444b8831121e 0x12e448284b71212 0x244c6aa8915035e 0x1d7c48c42219b0e)))) (q (q (q (w 0x355448a87070442 0x17ac17288fc8443 0x3ac47f85f5121a 0x21241108d770447) (w 0x8866aa8915035e 0x245411085b110a1 0x35cc48c45f59aaa 0x242c18986511b12)) (q (w 0x24242fa89130b92 0x24540d78897096e 0x244a0d7c2211aaa 0x6bc48685bd10a2) (w 0x355448a84b9120a 0xb6a0d7c2210b62 0xa7410e42218566 0x100c129864a8beb))) (q (q (w 0x21463b387068fd3 0x1232480c1af122e 0x325448c49078db6 0x213c08e84ff0a0e) (w 0x242422283851792 0x24144858913121a 0x17dc2fe85eb096e 0x6c417288fd0c02)) (q (w 0x6bc48b80eb11fe 0x2a720d7c9010b62 0xf9c27341b18cde 0x10243668ab491fb) (w 0xacc5c24901988e 0x30cc6988a9c9213 0x1312485c9110eb6 0x3ec370849916e6)))))) (q (q (q (q (q (w 0x243e28382e105b6 0x3ac47f81af1911 0x1774123864a835f 0x242c38383471826) (w 0x244438a8d7b153a 0x1bdc48a875f1a62 0x1bf448686fb1232 0x29bc111490b835e)) (q (w 0x17a40d98905107a 0x243438385b10bba 0x1bdc48a875f0dfa 0x245c0d786fb1232) (w 0x345c48941b39216 0x1bf4486875f0366 0x1bdc48a86fb1232 0x1d7468b41af835e))) (q (q (w 0x32240d781e08367 0xeb2075c0eb11fe 0x60421641af8aba 0x7862018d0a8303) (w 0x35ea111c75b1891 0x16d45e3442d8eb2 0x1d663088d588abb 0x6ea47fc5b31835)) (q (w 0x1bbc54341bb8de2 0x242e0048956920b 0x33ca486c3e718dd 0x1ba459b49118dce) (w 0x24563b08ba29227 0x2a3a48bca751661 0x1bf41d849198eda 0x255e11b8c4e8763)))) (q (q (q (w 0x131220dc5150835 0x1b9c65d44c58df6 0x1a663ad869894eb 0x243a543c5551a5d) (w 0xf3c238490f8dee 0xf6429c447188e6 0x1be447f44738a6a 0x14e637d8d888a6b)) (q (w 0x255a47fc07b1215 0x10dc20d490b8dda 0x24c404188b68837 0x24c403d8a6292af) (w 0x2cc60e48c3e951f 0x296a59bc0131901 0x13ec07a833116f2 0x2dce5c68cf694b7))) (q (q (w 0x1cfc5bcc7e902d1 0x20243f78368978f 0x18fc14d86b89827 0x31262fe8d469837) (w 0xe1423c80ff0939 0x17f43834c4f8dfa 0x11143108ac098df 0x1bdc37e89c49903)) (q (w 0x32ee1c285949913 0x1d6c3a84cf38ad2 0x31464da8c5099ef 0x7aa685c7150dc9) (w 0x3fc24d40438086 0x1ddc28084771a5f 0x3ac1b487f10f12 0x2b145f588309a8f))))) (q (q (q (q (w 0x33042a54d558c42 0xe1424e4d598e06 0x188c2b94d738dfa 0x35de36886c106ca) (w 0x9ac1dcc3b90919 0x35ee2238d5884d7 0x267a6c3c19119d9 0x23ea6c4c50f0a12)) (q (w 0x36266c488e90a0e 0x240a6c7c6ed1901 0x33ec0504ab19562 0x364e3108a1099f7) (w 0x2d562d7861916a9 0x112c4c28bf71155 0x111c4c34d95888a 0x4c4414d978896))) (q (q (w 0x36664598011001a 0x1a426cdc7571535 0x1f8a6cec25904c2 0xb6a363c6cd0d8e) (w 0x28cc1d647e383ea 0x1c4428887429b3f 0x40c28b84c49b43 0x40c289849a9b47)) (q (w 0x144428a8a4e9b4b 0x1b7c2464da781d6 0x15241f385469b53 0x197e075865e9b57) (w 0x1dda54fc0eb153d 0x3ac003477781d6 0x1dee075877a800f 0x1df23c2c0eb0f09)))) (q (q (q (w 0x3ac3c1477d81d6 0x1f3e07587ce8f07 0x1f323e8c0eb0fa1 0x3ac3c047cd81d6) (w 0x89607582248f03 0x293a4b3c0eb12cd 0x3ac4094a4f81d6 0x37e07580de9027)) (q (w 0x33a3d0c0eb0f41 0x3ac2fd40cf81d6 0x17ee264853281d7 0x15ca6d6c1f30439) (w 0x20a26d7ca4f06ca 0x23f647e88298f96 0x16a26d8ca0305bd 0x36ce2b581f50bc2))) (q (q (w 0x1c6416f81ed0465 0x5040b34db58dba 0x5060058039006a 0x36de12682430d65) (w 0x1dde03a87770f21 0x1e463e687c103d5 0x1d226dcc4450d21 0x444384dbb8a0e)) (q (w 0x36f64d38013001a 0x5a26dfc7850799 0x33a20bbc16702ee 0xbc10b41b18362) (w 0x1b7439b4dc1843a 0x37165eb80289b87 0x371e37986f51391 0x3726129825102d1)))))))) (q (q (q (q (q (q (q (w 0x372e3c4882709c9 0x1a2a0ecc1d90b1d 0x282c32c87430816 0x373643d832d10e6) (w 0x7de0fb839b0b55 0x373e28285011011 0xb8416e81ed1579 0x374607b848c957b)) (q (w 0x374e36c86e10601 0x1bec28b81030935 0x375e0fa85ae9bab 0x37664e6829f1259) (w 0x376e30b861d0e71 0x2e6a6eec0550739 0x16a25cdc61b0c32 0x1842d34ddf8bb6))) (q (q (w 0x378630d86190b52 0xb4437280d50fd9 0x35630d861d160a 0xe4640487f30721) (w 0x37662dd85c31bb1 0x28126f1c2e91259 0x185c6534a058e16 0x17dc3834ca78c36)) (q (w 0x12c625889a69bcb 0x274c4a383250e71 0x185c30e86e70dd6 0x186430e874e9bcf) (w 0x37ae3148a4e9bd3 0x2a9630e86171549 0xb6a6f6c75f0e9d 0x34d416e4def83fe)))) (q (q (q (w 0xab46f74df185b6 0x156c6ed4def9a52 0x37ba6f9c22f13a6 0x269a6fac591045e) (w 0x12e44c24df7896e 0x37ee17289469bf3 0x376a6fac92d1bea 0x8bc4e9855b0eb6)) (q (w 0x37fe2fc8ca69bfb 0x21f441b8afd0a91 0x36f4225819d0e06 0x36643738de90ec6) (w 0xf541ef83db053a 0x1bd46fa829f139a 0x18646f689d11bb2 0x33a44e94afd8c3a))) (q (q (w 0x251a57ec61915fa 0x1ce42ad8e0185ce 0x274c30b822f0c3a 0x20dc6a6854a9c07) (w 0x112c0ce8a3510d6 0x9dc19f876d1b7a 0xa746cc86170c3a 0x194c1ea83df07b6)) (q (w 0x275c6fa829f139a 0x35364e98e0315fa 0x1c42578bb9132d 0x35344e884b9130a) (w 0xf6c14e8d9904ee 0x2bf44eb83d507be 0x2ee66fa829f139a 0x8f417784c1149d))))) (q (q (q (q (w 0xe0c12f87250aea 0x22243108ca91206 0x1be44b2860f0ad2 0xeba444c5bd0e16) (w 0xd8c4cb8d4d870a 0x185c2fb8587095e 0x1bb44444e038c36 0x2a4c3a28e0318a2)) (q (w 0x20fc4fb8a6f1416 0x1a44431886110ca 0xf542de84490a9a 0x194c37c83df07b6) (w 0x26d2444cdf90e16 0xcb45df86211bfe 0x11ec3724bbf90f6 0x37e6156861b0c3a))) (q (q (w 0x376437c8bbf0e05 0x275c44489d10dce 0x366414f89cd15fa 0xf541ef83db053a) (w 0x2efe5dc82771bea 0x28d44328a6d19d5 0x1b9c5df89850892 0x366413b888913a2)) (q (w 0xf541ef83db053a 0x27345dc86530df2 0x2bf44eb8df5053e 0x28d657382da9113) (w 0x1bb446a84e11071 0x31ec191870b0c42 0x36f44a38d951be6 0x8ac13b81c705ca)))) (q (q (q (w 0x18646f689d70462 0x178c4e685b10c3a 0xf541ef85dd18a2 0x27042f5892d07b6) (w 0xe721efc7051112 0x169c6f08d190962 0x186c1ed861907be 0x269a1efc8891382)) (q (w 0xf7c2f48d190976 0x22244e0861b0c32 0x12c6385872487bf 0x12ee171837f1621) (w 0x24b40fa82e71469 0xf7c4e8883985d2 0x161a1efc8891382 0x2702444c5891ab6))) (q (q (w 0x71c0144a359736 0x26d4521858895cf 0x186c30b8231045e 0x186c30c8dd695fb) (w 0x2e2e5c5848c9623 0x186430e851d0ea9 0x8f412085749773 0x2efe1328a4e847b)) (q (w 0x1262423c385108d 0x12bc4cb4d5b999a 0x27c453788469b2b 0x36663e8885e908f) (w 0x375e10782090b1d 0x1c9a6ecc657149d 0x141c4cb4de18e16 0x16f408c84989beb)))))) (q (q (q (q (q (w 0x351a6ffc445070a 0xe341c583e7004e 0x14d454a85730e4a 0x18842d985690142) (w 0x183c65389b50dda 0x20fc37c870b12ca 0x2614425889713ee 0x2a4c44e88371bfe)) (q (w 0x194c29c88991032 0x34644e08d950a0e 0x275c4d389cd13a6 0x1d7c3b8876f0ece) (w 0x183e383861b0c32 0x20bc3658a6f1975 0x11142de85491b3e 0x186e28386530df2))) (q (q (w 0x1f0e6af87830f85 0x186430e8ded13ad 0x329e19188d492cb 0x223453788410405) (w 0x80e2b488851116 0x6340cc8ca7069d 0x1b4465d4ca787be 0x226440c884b13ca)) (q (w 0x346637c85070a72 0x351e28781931b3d 0x17ac4968df31bf5 0x138446a4dfb8c1e) (w 0xc0c1918c811bff 0xb944a38ca718f6 0x24b41158dfb0dda 0x17a44c285dd136a)))) (q (q (q (w 0x2b9c4d385e3139a 0x265a115c60f0bd6 0x1c141154c819bf2 0x37bc4a3422b8c1e) (w 0x17f46fdc92d05ca 0x8ac307822f139a 0x265c30d89649c07 0xcac46a8199095e)) (q (w 0x8ac4e089d31bb6 0x34646ca4ddb9c06 0x16c46ed89650ca6 0x2614701822b1382) (w 0x37ec6fb860f0c02 0x183a115c22b045e 0x150a115c22b0e0a 0x183e22286018a0e))) (q (q (w 0x25962b98b03075d 0x2c0e3128623149d 0x2a4637c8a910759 0x2264368884b1975) (w 0x194c37c83ad1522 0x16c1cf4d95870a 0x8ac17389d09bb7 0x69c191834e9bef)) (q (w 0x329c6ac84e111aa 0xf6c1ea89a708da 0x27442198de707be 0x1d846f4434f8456) (w 0xd3e1a78df287ab 0x8ac4e885e71bc5 0x185c4e686190d62 0x17fc6f1446d87be))))) (q (q (q (q (w 0x185c30c86b1194f 0x37ee11589d107be 0x37ec1a78df7128d 0x274437986b10b62) (w 0x1ad41ea89d70456 0x27341ef86170c32 0xed41c28c80869f 0x1bcc381887d159e)) (q (w 0x16c46f383d513ae 0x8ac4e884330d62 0x261423488b300e2 0x185c30c86b508ca) (w 0x772234c9cd07be 0x11a47004de78072 0x274423689c1069e 0x12b44cb434f8456))) (q (q (w 0x22cc0ce85490a0e 0x378a234c43308ce 0x11b611589d11736 0x1bcc3818cc108d1) (w 0x11a611589d10dce 0x170c2da8afd1259 0x1acc11589d108d2 0x380430b861907be)) (q (w 0x8ac4e8846d1382 0x22ce2838d1088d3 0x265c57ecdf91c01 0x274423689c11166) (w 0xba44e8446d8456 0x2612496c92d0456 0xf544eb846908da 0x1dcc4d3876b13a6)))) (q (q (q (w 0x22cc6404469939a 0x21da236c22b13a2 0x274418183231bfe 0x11b44a34cc18456) (w 0x274c2f389c11bee 0x269c1ea89d70ed6 0x27342348de30ee6 0x1d0a1eac22b13a2)) (q (w 0x2612236c50b0cba 0xd3c23483d5194e 0xd3e4e6822b13a2 0x11fc15a81071669) (w 0x11a603983b687ab 0x261652783091b95 0x66446a832b1875 0x1c924e6c6170c3a))) (q (q (w 0x2fe259ac70d0982 0x329e2a3854909ae 0x344607f81050f09 0x378e38783070e4d) (w 0x28d62d885bb1469 0x274c4d3876d1549 0x8ac51a89d0954b 0xe7251ac92d069e)) (q (w 0x17b41708df780be 0xf6c5cd81f51622 0x2c4638583ac87b7 0x2c444eb87631bd1) (w 0x21cc50583db1382 0x269c4968a350e06 0x123c1a78aa50dce 0xf6e11589d10dee))))))) (q (q (q (q (q (q (w 0x282c1d688391381 0xd3c373870310e6 0x8ac4e886f3146a 0x269c5dc89d70e16) (w 0xf6e55283db132e 0x20e6348823b0d15 0x151a4e0c75b1bd1 0x1c0c43e8837139a)) (q (w 0x290c37984d50dd2 0x30fc2ad89d70e7a 0x28d417389471382 0x8c4117861d13a6) (w 0x27441ed892d0c2e 0x13843bc42318456 0x20dc63588d50c2f 0x1b9c37b870310fa))) (q (q (w 0x251c640822b13a2 0xf6c1188a3505ce 0x352118c22b13a2 0x32a06ac2ad14a2) (w 0x37d44d3408b8116 0x156c3b689d701aa 0xb9c4a38df31bfa 0x24b411589d1045e)) (q (w 0x1d4a06ac9d30462 0x18743aa422f8ec6 0x3bc3f643db8c32 0x240c4da896d0b3a) (w 0x6944fb83450606 0x1c0c479887517c6 0x1b9c49683df0a2e 0x251c1568a35069e)))) (q (q (q (w 0x275c38586f305ce 0x13fc11589d107b6 0x27422adc0d50462 0x265a30cc22b15fa) (w 0xd1a2adc6190ab6 0x156c4d387751982 0x251c51a83db13ae 0x13fc06a872105ce)) (q (w 0xf7c1a786830462 0x163a06ac22b13a2 0x166a115c3bd0776 0x1b2c2cb423183ca) (w 0xeee32983ad069f 0x323a1dec5ed0439 0x9942cb43db89ba 0x11142a1425f84be))) (q (q (w 0x1e141c6849c87bf 0x104c650455b9a22 0xe8a30cc515092e 0xf240648429014e) (w 0x1de631687268c3b 0x1fb639e87090e85 0x23aa46ac70f0e4d 0x60a479c1a10352)) (q (w 0xc9c5b8492d8262 0x2ef41dd494797b2 0x269e0fe85aa932f 0x26d620484130d15) (w 0x1d1a4e0c713183d 0x2f524e6c71305de 0x163a4e8c5db0cce 0x26b24e9c6370be2))))) (q (q (q (q (w 0x275e4d7893f145a 0x252251ac76319b1 0x253c4a0894d1a86 0x278c61e894e9487) (w 0x2bf638b8c14954b 0x26ba5cdc0351a9d 0x377a5dcc75b0eda 0x24fa5ecc56b0cce)) (q (w 0x253a60ac9ad187e 0x1b642c34c1f97e6 0x253c3ad8c1e9903 0x15ac2ed8586983f) (w 0x250c50c8949191f 0x3541194cc19282 0xf8606a83e08467 0x2b5a354c0d50d51))) (q (q (w 0x35418f4ad781aa 0x2a8606a8aa0863f 0x2d9258fc0d5163d 0x3545d14b6581aa) (w 0x2a7606a8a9c9747 0x32553c0d5154d 0x35452f400d81aa 0x2fde06a8bf694bf)) (q (w 0x4a008c0d50021 0x35460e401381aa 0xc6e06a831a983b 0x2d0a34cc0d50d31) (w 0x3546484b4381aa 0x245606a89149923 0x339a66bc0d519ad 0x3545ae4cd981aa)))) (q (q (q (w 0x8e606a823896bb 0x23a02cc0d500b1 0x35448c408f81aa 0x110e06a84429233) (w 0x2cda523c0d5148d 0x35455e4b3781aa 0x2ba606a8ae8957b 0x36d20d8c0d50361)) (q (w 0xc8c53040d581aa 0x344404ce7919a 0x353e08682e09a87 0x1f8a614c7811851) (w 0x6844504db5855a 0x1d844d44ddf8346 0x2c7c1a44de98ec6 0x23726f9c34d050a))) (q (q (w 0x7b458f4df58646 0x4c0088d429bf3 0x73431d85889a87 0x18ec2c74dfb8be6) (w 0xed26fec5f3039a 0x1b743a84dff8082 0x291c1a24e0185ba 0x3816523834c9c07)) (q (w 0x1d6c703c3490632 0x382e1f6868a9c13 0x35f2706c1d30435 0xacc18082db02ea) (w 0x357a6becabd0466 0x17e468040498092 0x34862f08d209a03 0x383e2f986370b1d)))))) (q (q (q (q (q (w 0x2f72708c5690aed 0x17fc5664b9d973a 0xa842ff821c959b 0x385631085789c27) (w 0x37ca690c1d11a41 0xc5c7024df38ec6 0x302702c7630692 0xa541194e17815a)) (q (w 0x74457142958512 0x357e2b48d5e9c33 0x6a470dc32b0691 0x380e0988e029c3b) (w 0x35f2687c2911a1d 0x35f61a382850522 0x2fcc58d842b0a65 0x4c00880149c3f))) (q (q (w 0x7446804e21801a 0x388e1fb83c89a03 0x2202405c70d1015 0x17fc35b4e25856a) (w 0x1b8448f4e2788ca 0x38ae2f68e299a92 0xb6a716c61f0ae9 0x30f44d64e2f8dc2)) (q (w 0x1940c681249c63 0x38d618082329c67 0x381a70ec76d1c39 0x87a71bc76d034a) (w 0x7446ab85f9148e 0x38ee0f98a829c73 0x85410e85f303c5 0x28642f986b09c7b)))) (q (q (q (w 0x21c250cc9491282 0x1d1271fc107021a 0x1dcc5ae4e418cb6 0x2b6656c82329c87) (w 0x1a32701cb651c05 0x179c714465b8cb6 0x17cc31b8c809c53 0x78c10b4c8199aa)) (q (w 0x29947154e459b82 0x10cc2a44a659b82 0x391e1f383ae9c57 0x3926086810714c5) (w 0x28e66b98a391791 0x36462f58d910b55 0xf2725c7c70b51 0x1a42726c58f03c2))) (q (q (w 0x9046144e4f90ce 0x2c7a728c2651853 0x7b45654e53996a 0xab47294e558dca) (w 0x395e6b681869ca7 0x1c1a6eecddd0439 0x2df44a14e598bd6 0x2c3a5bec3ad0e86)) (q (w 0x20c7094b0f839a 0x19ae33585a89c27 0x396e22b8461118d 0xa2614481ef0439) (w 0x231a72ec6710d69 0x32445b4e5f8a4e 0x398e4ab89889cc3 0x2292732c05314c5))))) (q (q (q (q (w 0x3352733c41b0702 0x194c5b64e698ed2 0x39ae322823296db 0x85a736c1a70689) (w 0x196a0f8c1f1050e 0x8dc3464287985e 0xabc0e482328cb7 0x2ca2346c2d105ae)) (q (w 0x39be28284390716 0x337a738c75f1391 0x189c6f54e738326 0x34044ad835a9bd7) (w 0x39ce2848e729a03 0x231a73ac32b1185 0x19e43aa4e778cda 0x1b8c58088c70a5e))) (q (q (w 0x2c060f98a628cf3 0x39e631c836f0b1d 0x147e28d851f118d 0x2b5a72fc52f1cbd) (w 0x2b5e5b283270cde 0x377273dc4ff0fa9 0xacc5018427052a 0x37760fa8d491c52)) (q (w 0x1252714c3850a69 0x39f637d85150716 0x39fe0c48d6d0ea9 0x17e40e983750b1d) (w 0x3a0e1c38dbe9d03 0x2aaa742c1f51b21 0x6dc0504e878d86 0x41c08688229d13)))) (q (q (q (w 0x2dbe0fa8b6e9d17 0x2292746c5e11a7d 0x229632983850762 0x15d2687cd0f1579) (w 0xad45314e8f8586 0x111457b89e49d23 0x2794365828295ef 0x141c141cd95070a)) (q (w 0x112c2a54e938ca6 0x6846874e95833a 0x3a5e1108a469a1f 0x381274cc45b0d71) (w 0xc0c4814e058352 0xe341c58dbe9d37 0x3a7637085ae9b7f 0x32274fc01b0765))) (q (q (w 0x1ffc3454ea1815e 0x1db428389aa8fff 0x22da751c721146e 0x3a960c6819d0fbe) (w 0x2782753c6751635 0x3aa627f850717e6 0x145c755cc1913c1 0x1c546be4ead89fe)) (q (w 0x20c10f4d7d9c0e 0x1bec32982829d5f 0x3ac618f873a8507 0x219e34588670a91) (w 0x1c1a759c1a10691 0x3ec4cb45e98bd2 0x27c45378a0b0936 0xcac51249978df6)))))))))) (q (q (q (q (q (w 0x1a7634e8bcc9d6b 0x1c543a7842b17e5 0x3ae617280289d6f 0xd241a6831917ed) (w 0x1dfc6f84ebb8346 0x9c41704ebd85b6 0x32ee37e8cba9d7f 0x16b2760c2710cf9)) (q (w 0x19dc1194ec38cd2 0x3b1e15382da9d8b 0x2762764c24903b9 0x162a765c9b90b92) (w 0xd1a1bac37503b6 0x114435c4ecd850a 0x1c5c648836f166e 0x268259bc5890b0e))) (q (q (w 0x3392767c9250b9e 0x291c10e4ba5974a 0x31e436c8b3699cb 0x33a259bc637171e) (w 0x19d42d44b8f8cea 0x25042e7891a9da3 0x29bc50583ba9da7 0x3b5613688048777)) (q (w 0x2a72725ce4b0b55 0x17c459b4b8f971e 0x3b5e0288086966f 0x4c00680111041) (w 0x268471b88ec9db3 0x39160f68e449db7 0x26c276ece3711c5 0x324276fc9b70b76)))) (q (q (q (w 0xe4c7614c7998f2 0x8cc5748ed08727 0x2ae61b78ab89d87 0x35636c8b0f01a9) (w 0x1cfc31fc63f0465 0x1cec36c871918c2 0x242648482329da3 0x2c6a357c6710d5d)) (q (w 0x1c647354ee18cfa 0x1cf432289089cd7 0x194418989408c8b 0x3b8e1fb89529213) (w 0xc7c39d8e6b0e7d 0x3b8675b8ee09cd7 0x1632771cee30e6d 0x19d44024ee58492))) (q (q (w 0x376632a8dd8900b 0xe4a73cc5f11cf1 0xfac40943938bca 0x204e2978b468bcb) (w 0x35da5a3c6fb1b41 0x1bcc6504d778b92 0x12c637384b09b43 0x33ca6d2c4771b49)) (q (w 0x1b9c6754cf38dfa 0x281637c8a0499d7 0x2b52660c7211981 0x1be42364ad58dde) (w 0x3b9e374878e88db 0x390a70ac6ed1c29 0x1d8453d4e438352 0x1e3e376878e9dd3))))) (q (q (q (w 0x211a775c50f175d 0xd541c848478dfa 0x37ae3088dea8723 0x36fa581c6111605) (w 0x1dac20c4dbf86aa 0xeee37c83ba9ddb 0x12526ecc6131bb1 0x1bdc5bf44958dfa)) (q (w 0x36562de8d9496ff 0x3a4a701c1a11c05 0x16f41414e938dfa 0x399e21b8e668507) (w 0x37726bec75b1af9 0x17246aa4ddd8bce 0x80e2df82029aab 0x19e22adc6fd0ab5))) (w 0x6798dba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(20,1376296),(21,515044718053547161499015979150),(33,1324083581899038729),(36,7261830582517546880698291272876055),(37,980480551227314684194674253890),(44,140748159950993),(69,7674638256168252801037),(70,14315015698960621871108),(71,1153061707238858909),(77,66498484023084433015996549),(80,107598678099293235598630948),(94,1153061707239014572),(103,19949194611138482535448580),(106,9335183032362221248662),(111,20605184100368234123130393486312914948),(117,465525886210949823445525536671426889138180),(120,846776247090651269),(140,7140220300586809600402774811000855),(142,129661131499822509671915590),(155,8080475631340185878675),(156,9224218816401005338771),(158,12655038458795221901406),(160,544759510679549850211432243333),(172,314473646569853338256736239648),(177,66497856896837421320347796),(178,66497856896837421320347788),(182,16712081637),(187,67405731857672160349945996),(192,122607224676495),(215,13245334269153927553118),(216,140204713058493),(217,140204444623079),(218,1031445275041407124),(220,2535603289261842429467073706270749),(221,107598382910851808959569961),(225,10773132750418941878276),(226,10773348923201055662084),(227,1843241),(234,140752589291679),(236,8707908163811694452869),(240,138554573168781),(245,1324083581899038726),(248,8560329677933764706449),(251,8560329705974398263431),(257,7727890247903576009709022910128169),(259,9150431836805820104824),(272,1532070),(273,140204712960173),(274,1769972931565568044),(277,8707894637619850805385),(279,140203706294494),(280,108205022599515166275854406),(281,12483674284),(284,103366576562321),(286,107598678058756990325727277),(303,108203214755541699262930991),(309,8117513258868225253510),(316,2576168112700828905866535981408297),(321,38387564200847579160395849),(323,7748791630851748451635522859499567),(324,8892375574860163776647),(327,72845455265533977341075596),(330,132503634845865),(347,1148542163887808659),(373,6493997095854940471429),(378,1270082716897075218),(382,124258908332187),(393,1121527164602982497),(397,99517749117085),(399,139100905914525),(406,3481969),(409,9371761233342493351976),(423,108203399286036679835312166),(424,80273342496835),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(436,1459208065542299652),(437,1459221259950268420),(442,8560320698774204096645),(446,1026932878649892996),(449,108203214796074095909396553),(455,12027664488512367419431),(456,262474119257666047147497807878),(457,1085494517682479270),(462,963883583378350214),(463,1035941177416278150),(464,1035945575462789254),(465,1035945575865442438),(470,14093884496544566927454),(472,124825649627337670324174870),(476,990907380232937620),(477,124826276857169123925016614),(478,8523301082347280318600),(481,140754200355045),(485,11812470845),(486,15053020595190753755202),(488,112709740839044),(490,10671595667),(491,113809252466820),(493,12987070831176427241489),(494,120406322233476),(495,12987016787982040137801),(496,15503556758),(510,108313439240333),(522,68629144009654251201440942259461283910),(524,140753663131817),(525,15237582624165011775561),(530,122608969900183),(534,140204713058535),(541,84628017435273234756042769),(545,1153024871183392913),(550,2271892346101135253292025345753104),(564,12101532530700077006889),(566,14093884496543895789647),(568,1080987069898621072),(569,1144037465621446814),(577,108205022599515166208704582),(586,272378244514564324466885181462),(588,1540282755446259734),(591,1540284404713701407),(594,66497856833789775383339156),(595,981886983952621719),(600,14020097521899533074524),(601,1035925232349929606),(605,12618469260610855747671),(610,115465033918161135642271766),(611,126941712488478997090025498),(615,1157564758922084464),(652,2555846082063747991168796903096350),(655,9408956494009484279928),(666,13208440776058035019846),(667,9371954918370355814558),(668,14093884498193632993367),(678,2576175540341064627155384631164976),(679,9335178524913900683425),(683,13872496543863466156105),(685,1012738319093439253098075930628),(686,13208413748962578186278),(694,15436906723),(718,125906229469332),(721,4686035998005518393373),(746,1117018059497611305),(754,3431418694817707868166),(756,140754200355017),(762,1044928033423761544),(765,8265145769249180598430),(768,12987079838376689066064),(775,106390158108042179981795401),(778,1720444884563615838),(779,1585335794821480477),(780,945889557857643590370040889423),(781,38387564200849228427763744),(782,315820256148460409418912161102249963167880),(792,13429734148748914294828),(793,1153061709319471277),(794,13429788191944442740780),(799,1139543212782207150),(802,626473226191728014465143398557),(804,1135039063399366828),(805,1080994217999302828),(806,1135039063399170220),(807,1135037413527748780),(813,111225344864161882049978405),(815,314470321470415540720478142508),(816,13503521126143398363182),(817,13503584177088541343790),(818,13503584176538181550126),(821,8892375605650314879142),(828,5172628533689108663350128387793016),(829,1144046262788341966),(830,1080995317645164718),(831,1144046262788145326),(832,1144045712428351662),(838,846776247426293908),(844,17114833137),(846,140203907686577),(850,10330415389651731922952),(852,636377351706831180215142916232),(855,77380144848956864553672879),(867,14093884491595489370191),(868,1540282755446104086),(875,126035018231867610875183154),(911,1144052860663316666),(913,574474002033391393987513073798),(918,3481959),(932,1720444884026638398),(933,140203907596460),(940,15053034108739421585474),(955,178283314408939000453610389508),(956,114852565098911131977089069),(957,1769950938648330244),(958,1787965337157812228),(959,140750106255527),(960,1751958533056086060),(961,1823994134176776196),(962,1842008532686258180),(963,99516138307731),(964,14352044320389790793794),(965,15385147574505182167132),(966,3547445),(967,14020088513050473963612),(968,32038674249289998237229062),(969,3252489),(970,3350793),(971,9408884439714383913161),(973,3318031),(974,3547409),(975,3252501),(976,19949194611137382822494212),(979,2892057),(981,3547417),(983,3350811),(985,2892061),(986,3547421),(987,3547423),(989,3252517),(990,3350821),(992,3252519),(993,487303957653347351237809703411875531767812),(994,3350823),(995,1144046262788087982),(996,14499618272979467206722),(997,14794766178158820032578),(998,1783483730447679532),(999,1819512527466643500),(1000,1842030525603495980),(1002,140204511797470),(1004,38387564200843729929895953),(1006,3416373),(1007,103365435719825),(1008,67103426606785008493543566),(1009,15503605929),(1012,131957302001805),(1014,7748506937589557275769059312255070),(1015,3252549),(1017,3252551),(1018,2990405),(1020,14942340130748496445506),(1023,12138466567739165966416),(1024,3481929),(1025,15827774833589406449672),(1026,1148545463832322223),(1027,124826092304153396034289690),(1028,14610298737421724516418),(1029,126035128804232467466305562),(1030,80273342496875),(1031,756685010740740136),(1032,1026900988382969956),(1033,9408771818932743168154),(1034,1044962122512515238),(1036,3449175),(1038,3514711),(1040,900800198816596040),(1041,1134987379439861884),(1042,1143994578694602878),(1044,12876304794493026664514),(1045,140203706269883),(1046,1080944183911415920),(1051,3514721),(1052,13577312605488242360365),(1055,3416421),(1056,3449189),(1057,11946811527),(1059,124825428261900238379884582),(1061,3449191),(1062,12618036868861838041110),(1064,16980582632),(1065,108203214755541699263078479),(1069,963850593599782998),(1075,279807698323500492044639010848),(1076,140749435166880),(1079,1035908187637710950),(1080,1008886589873487968),(1083,4686036011203080978492),(1084,1148555909729329329),(1088,810728206269186100),(1089,657604719426961424),(1091,66497856775239681491239059),(1092,71335183677961894102401192),(1097,14130714927699797540944),(1098,36574286151890077655572502),(1106,2576145825548512370900123770863624),(1108,1026930674324283433),(1113,38388007003775089955758153),(1119,881451091183207301929778298916),(1123,1117012568181407864),(1130,14020088509751603200059),(1135,279805884528888644087987830792),(1138,711649014467035166),(1145,88521222914078),(1150,2515281262251981717995589676318748),(1151,8523422693281852891271),(1152,63477777053699592938987387461638414368),(1153,14020088513050473963580),(1154,14020097521897922011165),(1155,138003474841748),(1156,75264155477481682472017972),(1157,114861087508177387602190381),(1158,37783433336941040001228877),(1159,945889561694751010236433965143),(1160,13023964332520066842716),(1161,15532703504998962339908),(1162,140203907260576),(1163,9298185900393027739715),(1164,16980385937),(1166,12101573076290862874641),(1167,1044962122311188649),(1174,6899802946929463312526),(1180,9445872513899875238061),(1187,9445881516150320521373),(1193,77380587633869427754893516),(1195,9150490359409638965264),(1197,1031423831812767891),(1199,8486403092793753395252),(1201,77380661380311127124476073),(1202,2353026940507877404997256078737476),(1203,8052963399303364416785811996065796),(1204,8855473082259450224692),(1206,99517749076101),(1208,963868187396595861),(1210,8855464075059792781364),(1212,1080990362527146085),(1218,170158797678754987868579696304014959689772),(1227,1022576860013929463193736503378),(1235,1044962122311188615),(1242,13577312604388730724423),(1248,14093884494344268242975),(1254,14093884494344268259387),(1256,1148550411634647238),(1257,9335137994714801275044),(1259,8265132206217455468596),(1266,12618036868861838114889),(1267,12618036870511105556559),(1268,1482902),(1269,14093884498194169839678),(1270,945889557857612051978509598742),(1271,2353039321721917269672125079879748),(1272,3383639),(1273,60450460408816211336028227),(1274,255044061059611549399232200712),(1275,3416445),(1276,3121505),(1277,309521886338974382107604516944),(1278,309521886338974382107604516896),(1279,37783433323428041827393568),(1280,131401304367238),(1281,1071984270166614182),(1282,14093884498193834369086),(1283,544759509646406076895413289100),(1284,1153061709319864540),(1285,3383679),(1286,3137917),(1287,8560320698771720708229),(1288,2576175539736601708340871393149008),(1289,119858781192347),(1290,1148557009912430812),(1291,71334740735372763992096820),(1292,5192886172401683367290121199845428),(1293,141303955292256),(1294,108203214782563847118823494),(1295,136901277843508),(1296,98964100153396),(1297,3137913),(1298,140204712886460),(1299,1116981226327769118),(1300,141303955308668),(1301,12618126954048994861126),(1302,140204712886453),(1303,13023932792477858807830),(1304,13577880060690827116624),(1305,1724931989905735712),(1306,9408852908468268695711),(1307,141295700902008),(1308,31133566489237843035340822),(1309,8707894651363880632489),(1310,304562569583731467240044281888),(1311,1153060609606779061),(1312,139104932995303),(1313,66497561474192870334038068),(1314,2535603293493525574025291447631910),(1315,12483698857),(1316,8560329678483520290951),(1317,9445872508951536042172),(1318,1855536379099480096),(1319,262470492037476332793191841836),(1320,118209446748295),(1321,12617949331),(1322,13355892871),(1323,11342626951),(1324,1228947),(1325,140754468380829),(1326,139654620700759),(1327,9445872497403912134830),(1328,12617949332),(1329,1116972980930379896),(1330,70126220838730839413276822),(1331,11745435798),(1332,120959433859220),(1333,1153060605445120093),(1334,3449209),(1335,3383655),(1336,107599010140684363347304516),(1337,9335052421375286984858),(1338,309521583664748079435978604576),(1339,1144045712428294318),(1340,9224371956933029240979),(1341,140753662976160),(1342,77380587593332631719485609),(1343,1148541610709139598),(1344,703187724824897537175839735820),(1345,1085478022457639048),(1346,140752589676720),(1347,4523492377869821477881241731743884),(1348,137454121795771),(1349,1044961022799585444),(1350,2271904730338006202848682145497134),(1351,74960817064825511073480744),(1352,314473646385412919117069566022),(1353,3449161),(1354,314473646385435442613838397520),(1355,257520848017045989606123896840),(1356,257520848090832965900962103304),(1357,1153061709319880926),(1358,16980091054),(1359,2150190453584585897409895756611588),(1360,76171182117838041390874820),(1361,76171182140357687318487176),(1362,1143995677669294132),(1363,139100905971886),(1364,15385147574505182036028),(1365,309521886338924840862301519904),(1366,309521886338924839761984585760),(1367,11990861078954968186946),(1368,63145550647122476797166260155119534116),(1369,12148048020),(1370,12618144956902162448454),(1371,8560081976655388745861),(1372,9335097462319832735945),(1373,3121495),(1374,11544109206),(1375,12987016787982039982112),(1376,309520072655047512638869700640),(1377,292183169190877664491053039648),(1378,12987016787981905764384),(1379,633898146676441616215547707565),(1380,1544788004811014176),(1381,140204578291884),(1382,77380144848953015792959657),(1383,3514697),(1384,140749300818077),(1385,12987016787982039646225),(1386,14020088513050473570349),(1387,5192928284126082183796331453481117),(1388,67101803230256677629698198),(1389,14020376745076497219676),(1390,8892402627796626964589),(1391,114852565098911131373248581),(1392,125356406153333),(1393,12617949348),(1394,6641476438213530296372),(1395,1843368),(1396,1040433780048076967),(1397,77682671415708311308050484),(1398,292183169190877666690411528214),(1399,99136086609449551411879944),(1400,12101573072442572193833),(1401,257520848017045989605989679112),(1402,14020088509751603462227),(1403,279805582297442758076450619465),(1404,8781442908838572581009),(1405,37783285731457754636484630),(1406,9372085538152712339582),(1407,75566055071195379098968221),(1408,9150346260715983110264),(1409,279807395833728110513388732462),(1410,103366241173637),(1411,309520072839514945129158246432),(1412,99517749108884),(1413,257515709381291294091685036040),(1414,900799097895395409),(1415,9335097462319832473769),(1416,14093884498193834369118),(1417,1482775),(1418,103365905473681),(1419,137451571470490),(1420,38386973855493775927328800),(1421,140754603188462),(1422,1117010915222388856),(1423,12685058222),(1424,1855536379099578400),(1425,1044961022799282309),(1426,12618577314011262107670),(1427,7674638256168252850185),(1428,29319919505397767626555414),(1429,314474553079800153585719427120),(1430,900806792731754519),(1431,999887088877944855),(1432,139100369035433),(1433,16779067539),(1434,14020088509751603486811),(1435,9445872508951535886524),(1436,9445818464106941358256),(1437,113260906135695),(1438,12618144960200697258015),(1439,108203214782563847118676038),(1440,1585320401323032605),(1441,140749636362385),(1442,99136086640974748803276808),(1443,1720444884026613847),(1444,12617949317),(1445,1482918),(1446,8117513251720191443078),(1447,8412616116501197168692),(1448,1121523316177813670),(1449,117658348609669),(1450,77077544414117043620905126),(1451,9445813961052774465680),(1452,8154032906459895627836),(1453,13171538285660035973180),(1454,140753662902429),(1455,1261090910939283464),(1456,140204511600855),(1457,4686036011203080994878),(1458,12685000861),(1459,272378244514514778272773226518),(1460,1458199),(1461,1026924081684324520),(1462,886403456061535570322036416582),(1463,130857454854313),(1464,1153061708514443436),(1465,1035937876733272169),(1466,13356122247),(1467,9445881521098861633714),(1468,594282856124500891624589729940),(1469,15503605935),(1470,519992833521680273716852104938723656581172),(1471,36574286156393677283016726),(1472,140203907670185),(1473,1724945185656176744),(1474,9224218816401005338781),(1475,1153060608667295932),(1476,6641539505101927538740),(1477,7221082575991346526734764930252836),(1478,1035937873579024425),(1479,140204712976573),(1480,8855401035659521876039),(1481,1044962122310688903),(1482,124807187701924),(1483,99136086640974748669059080),(1484,124806717800596),(1485,98967322140813),(1486,77380661294707545067479190),(1487,1067447680156934276),(1488,2576175539736601708340870654853168),(1489,140753663074464),(1490,1080989266169765993),(1491,127005539614855),(1492,886400735498763035596462563366),(1493,8191142586633432514705),(1494,5030552625516973389041000359534712),(1495,12987016787982039638033),(1496,1031423832416747653),(1497,140754603163759),(1498,16040476847),(1499,1153061709319389359),(1500,141304223744096),(1501,108203214782563847118823462),(1502,1228839),(1503,2251609936497372893390938420232236),(1504,140204511576175),(1505,999895335282401430),(1506,140749233717398),(1507,5192923328738667914020240177209492),(1508,13208332683068834390054),(1509,11946614919),(1510,140203907727537),(1511,1135011022027219100),(1512,9445881521099398504670),(1513,140754603065510),(1514,1071984270167023814),(1515,16644472873),(1516,1148550411634647206),(1517,1130533264211607716),(1518,1153061707238981804),(1519,140754468380832),(1520,14093884498192089202719),(1521,11342700679),(1522,70126147096801536703266948),(1523,1153060608667254941),(1524,1153060609606779037),(1525,126035128867289459990429732),(1526,99136086640987943144554504),(1527,1080994217999302821),(1528,1080994217999442085),(1529,140754603188446),(1530,77380587534779238151790760),(1531,12483698833),(1532,123314603042287727034376258),(1533,111225344864159682825683021),(1534,1153061708313141407),(1535,314474553264218049228617269280),(1536,14429864095),(1537,14429888671),(1538,1117010917235556382),(1539,17114833053),(1540,12987079838376621506589),(1541,77078171589914098054824056),(1542,1153060607593251003),(1543,62871780364728738858016908),(1544,8191075032088662122631),(1545,262470492037476336092465086468),(1546,1008896484806754356),(1547,62871559003799854209179781),(1548,17114833118),(1549,77380587593332631719485585),(1550,539803519761609985081052635269),(1551,1139532763596046388),(1552,16712081639),(1553,1153061708514320543),(1554,76170738873498934113280067),(1555,14020097521898996146236),(1556,32947139568993738032529436),(1557,14020088509750529458235),(1558,14020088509750529450013),(1559,14093884496544902029359),(1560,14093884494344268161071),(1561,140204713017532),(1562,1148550408748531872),(1563,140203907596469),(1564,108203214755541699464142895),(1565,1139548160517439645),(1566,16980025492),(1567,16980025508),(1568,1153061708514517214),(1569,120960709066900),(1570,12101532530700077023273),(1571,945892580172179116144766607392),(1572,139104932995241),(1573,108312969494662),(1574,12101532540045925842961),(1575,1540287703248609299),(1576,1026940575633997924),(1577,120960708673605),(1578,9297974246605583335548),(1579,8043618174189278814354),(1580,990910128676315293),(1581,9445881522748665594029),(1582,8892371093253319286929),(1583,15053047628335000698926),(1584,1085495069049110703),(1585,981902380337037398),(1586,257520848090832965900827885576),(1587,140203706310878),(1588,99135754586070623149162501),(1589,1482909),(1590,9335169515515287289976),(1591,140754200436905),(1592,62870636590030026458628232),(1593,17181311037),(1594,9150670547930928717944),(1595,1130528863346401448),(1596,9445872508951535780017),(1597,1026924081281597608),(1598,314474553190431072933779046432),(1599,314474553190431071832119705631),(1600,77380587593330983257538729),(1601,119688342092277903713206338),(1602,1153061709319905455),(1603,812165441415759651551266258985),(1604,136354877857879),(1605,111225787599528250737033264),(1606,8855446076609772716231),(1607,1085497268072390852),(1608,16174760113),(1609,13023964332520402362460),(1610,140204713124062),(1611,99515802632220),(1612,14020088509751603462235),(1613,1144052860663341242),(1614,314473646569911886701293961248),(1615,314473646385412920766806851616),(1616,14093884498194169970782),(1617,66498484090639526938181777),(1618,108207678930658481849253958),(1619,8276094665860639745236720700375072),(1620,107599010100150317097787465),(1621,1067478469435760772),(1622,14462814868921438027822),(1623,38387453493361538668937248),(1624,7674638256168252850309),(1625,12986944721041146249247),(1626,11946811561),(1627,1585329197751713809),(1628,1896081971496255592),(1629,108202919607636519910301769),(1630,20771580998661322183949483926203129878),(1631,1153061708514443471),(1632,76471790025011701868167220),(1633,905331838540906661),(1634,37783433390988083753369629),(1635,108204395410216660151099490),(1636,1585320401457348639),(1637,1585320401457192977),(1638,1359895),(1639,319511),(1640,77380661420845722727202990),(1641,999887088878043159),(1642,9445872513900143747292),(1643,16980517024),(1644,17114833056),(1645,140203907670193),(1646,77380144830940816776732848),(1647,292183169190877664491052728342),(1648,9445818463007429755049),(1649,299617157098853710880727236640),(1650,1044937379474096264),(1651,1008905832266203164),(1652,17114833134),(1653,13872514559911377379401),(1654,299617157098894243277373513760),(1655,14093884491596093440062),(1656,279807698175895011507852148768),(1657,108202919607636520111628361),(1658,1044962122512015495),(1659,140204713132254),(1660,1049447026616762533),(1661,2535588436701712375976671587041316),(1662,304568916554973918433837842454),(1663,20771581045703950444968154482511970326),(1664,69218419579299602711494788),(1665,8412530547011919970436),(1666,896311993962717318),(1667,9335178527112722612397),(1668,299616552193190517850470219807),(1669,1148557008368713906),(1670,140753662902417),(1671,92919404142742),(1672,1842020080779714564),(1673,8892375604550803300525),(1674,309521885637935054162340839456),(1675,140754200436967),(1676,314474552969101674194794111049),(1677,140754200436965),(1678,140204444623077),(1679,14093884498192559169598),(1680,1040457421158785193),(1681,1139548159779504309),(1682,13208670454141338443849),(1683,140754602827983),(1684,1482887),(1685,139104932995301),(1686,62870636553997930703454343),(1687,12618104422856248672275),(1688,140754603008175),(1689,77380661380308926490812592),(1690,1035923583082487959),(1691,17114800360),(1692,77380144848956864486310063),(1693,1585320401323089951),(1694,15503532182),(1695,1044962118485704840),(1696,9335137994716412084412),(1697,981897982156111924),(1698,13503584177088541343783),(1699,38387896287281850679427103),(1700,127005539770518),(1701,15235072150),(1702,99135754595085519656919108),(1703,11141374087),(1704,2056342),(1705,8523301078498788278405),(1706,309519165702428384634584989728),(1707,125906632220841),(1708,299617157098853710880593018912),(1709,1540322338334761030),(1710,1261083214357905428),(1711,7261830582517546880699940540317702),(1712,127008962560169),(1713,12148048029),(1714,314474553264276597673174990880),(1715,1080990362527146057),(1716,792726454291046533),(1717,12986944728737324982289),(1718,131957436235919),(1719,140754334113952),(1720,12027736547755672788998),(1721,12618036865013211799574),(1722,31133566520765789206003734),(1723,13134590742770001485897),(1724,139104395690160),(1725,2454463750953809599533817541165073),(1726,1148557007563227305),(1727,12148088965),(1728,6493907013966452818001),(1729,1153044111965806743),(1730,140204444623017),(1731,2454463750954141640928243824713757),(1732,1144031963700273247),(1733,12987070831176628568093),(1734,999917328870719511),(1735,309519165702428384634585186336),(1736,616563963369094323334083297414),(1737,2576175539736601690325922993635408),(1738,38387896287281850478157897),(1739,1080973868241920017),(1740,1652879341253935148),(1741,1148557009912447198),(1742,13577312602188096593959),(1743,314473646385412920766806753312),(1744,14093884498194371297374),(1745,14094852773213029195807),(1746,1540295949854367775),(1747,2576128491667288936085707345477676),(1748,124809335308436),(1749,1585320401457225760),(1750,1044931881915711623),(1751,266401423530833523479219857332663364526229284976967724),(1752,1071984270166507670),(1753,130857387729065),(1754,15503630505),(1755,8892402627796626940069),(1756,111225344864159682557190192),(1757,14093884489946423287870),(1758,1008926177124515936),(1759,262474421489161483201370275844),(1760,1044931881915957381),(1761,1153060608667254963),(1762,16644473000),(1763,139653412757623),(1764,8744747577974843482260),(1765,262472305979671133941301526556),(1766,933445177517486532621052477519),(1767,119687567288493311217205314),(1768,990907379897245829),(1769,124807187751066),(1770,1540300897388216351),(1771,8707894634869595381927),(1772,279808000370424893023302664236),(1773,1035941177416278159),(1774,8892371092703093792918),(1775,88521356574736),(1776,14020097521899197530172),(1777,14020088509751603191861),(1778,140754200338601),(1779,810742502202318997),(1780,141304357847136),(1781,309519165997544756919495245870),(1782,140204511797486),(1783,126455985324200),(1784,126455783997608),(1785,1148541612185690272),(1786,1144018221348667420),(1787,963883583378350231),(1788,103915996913831),(1789,1085493419445690537),(1790,1085493417432424617),(1791,99135754491495030974504967),(1792,140754602934422),(1793,783719254566609051),(1794,140202833420445),(1795,140754468282528),(1796,140204712468640),(1797,111225344864159681416372293),(1798,8560320667435773526149),(1799,9335137994714465509540),(1800,107598678058758090038738980),(1801,1085478022457639057),(1802,107599010140684363212816420),(1803,53199193144132843315757192),(1804,125906699329705),(1805,140754468208797),(1806,16980385949),(1807,77380661434347724711051422),(1808,981897982155915292),(1809,71637415024765417651994760),(1810,810746348211044404),(1811,77380144857960215047700649),(1812,108203546837467422882717769),(1813,1585381974309847072),(1814,107603142224867673034735652),(1815,1859750),(1816,1008905832266432608),(1817,1261096415543869460),(1818,9224218811452934684826),(1819,139103321792671),(1820,1031434827734524040),(1821,1085478022457393287),(1822,596741507091464576815783280772),(1823,1008893737839919200),(1824,115457101795695841719599151),(1825,16175079581),(1826,70126110063690805383889065),(1827,99135754550044025355288644),(1828,1116980128896811128),(1829,76775645027646455489609894),(1830,5111761501465224958596606862622853),(1831,13023910283276955811888),(1832,274855635860932423614562992156),(1833,12685058217),(1834,77077359874607716431634599),(1835,72544367756494954472661146),(1836,140754200354985),(1837,9150598490336890331256),(1838,77380144848943670346776751),(1839,9408956492908697215096),(1840,614081130122143145027645145104),(1841,9150202119684417191952),(1842,9150337241971252297848),(1843,38387564205347329960124424),(1844,9335178533710396661980),(1845,9445872502353861918877),(1846,103365905457297),(1847,34155954870289456265691158),(1848,1157562008867946598),(1849,35666890761360860283920406),(1850,1139514621653581852),(1851,77078171670992086292332664),(1852,1085493418036633764),(1853,140204511797343),(1854,314470019275912684101796749334),(1855,631424986754742959873381884054),(1856,1062975419631083653),(1857,17614096576439607659686152916426702852),(1858,75264155684703896891367558),(1859,309520979644560129890420490272),(1860,107600485893726007131431013),(1861,1134994527406293116),(1862,1040457419346706568),(1863,881448370804924729788666912789),(1864,1116991122872238200),(1865,314470925970277394523921989705),(1866,1585329197751697425),(1867,11879653542),(1868,77380144848956864352297136),(1869,14020376745076497195109),(1870,1071983718196207782),(1871,99135754459968184181366789),(1872,62871780364728738858016904),(1873,9482766000939929952343),(1874,9150431830206669660193),(1875,1153061709319823535),(1876,77380587624796249010200663),(1877,1139547060065779832),(1878,9335169459981694722079),(1879,8560194570494699405457),(1880,9445872513898734010525),(1881,140750106124445),(1882,140204712886429),(1883,140754603188431),(1884,1376309),(1885,140754468200593),(1886,1153047961061965992),(1887,16040452246),(1888,1080995317645164711),(1889,77077581330138582339649705),(1890,1076487318427615404),(1891,1359923),(1892,851279296895164548),(1893,9150666049822886010953),(1894,140750106255529),(1895,8412724196295184293984),(1896,77380587593332633263374524),(1897,8412526037911579992116),(1898,1044962122512343215),(1899,900802948266795140),(1900,981897982156275784),(1901,9335079414927517810718),(1902,9335065910180579803166),(1903,8855473108647326589028),(1904,9445881522748598829230),(1905,77380587633869427754893521),(1906,8707894651363545030829),(1907,114852565098913881561800796),(1908,140203907162272),(1909,12987079847173117173777),(1910,139104395690153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a56bc76115ad 0xdf41e083bf0512 0x77c157823307f6 0x16145a68009049a) (w 0x1b7439e86e3091a 0x3d416b84fb05a2 0x16dc67942898662 0xefe3b089468663)) (q (w 0x2b5a2c2c1031ce5 0xc7c32249478656 0x1d5c5db8df0863f 0x7944234645855a) (w 0x175c2e289c295af 0x1cfc38c863e969b 0x19c435b463f8e76 0x29044a4473f88a2))) (q (q (w 0x1b741714a419286 0x37742138df699e7 0x2b626eecdb31ac2 0x36643324bab9756) (w 0xc7618e8b6a8ccb 0x23b26ccc8a91241 0x249a6fbc8e10b9e 0x22a64548d990b9a)) (q (w 0x249e49a85c31391 0x250a6ccc6e105b9 0x16aa739c9410b6a 0x126c1bf80fb1a96) (w 0x3bbe28389f1156a 0x2092778c593092d 0x30341194ef3821a 0x16d44c04c0d954e)))) (q (q (q (w 0x17044d84ef58b9a 0x3b7a77acef512fe 0x1b6439d497992f2 0x1b841598ec29dbf) (w 0x250a77bc1f505b6 0x303277cc9490b76 0x163c3988735196a 0x386419782ad03a2)) (q (w 0x261c2dd8980865f 0x246c2e889408b77 0x3bee38b89528e63 0x307a727ce4f0a91) (w 0x229a77ec4ff0a0e 0x64c0ce88e31d76 0x36e413380a49dff 0x1e64453827f017e))) (q (q (w 0x3fc471877d1d76 0x1e7419681250206 0x20ec41a83670f56 0x152463283870702) (w 0x1cc2e589371532 0x1d9c5108eff088a 0xb9452089411dfa 0x12dc49f40a58b22)) (q (w 0x2960528eb9017f 0xa405285dd10a1 0x99e27d8be6814b 0x28922e5c1a70699) (w 0xa2c52f4799971e 0x2946e2479d8696 0x1c5449c8a08814b 0x2efe2098bbe9273))))) (q (q (q (q (w 0x5a25f3c1fb0465 0x62277fc09101e6 0x177c5454f01815e 0x1bfc6e24f038ad6) (w 0x247a052c0a51e0b 0x3c1e2f58e8500be 0x85c6e0824d03c5 0x31b62768c6c9e13)) (q (w 0x27c450586510989 0x15241bf882f0b5a 0x1c8a785c5071652 0x1d9c72c472383ea) (w 0x37042f684bc9e1b 0xb6c72482b3148e 0x17d2787c1f505c2 0x112c4c488b712ae))) (q (q (w 0x3c2c77689d9088a 0x8042478d7d13c2 0x1c8a2facf0d03ea 0x20c03b8f118ad6) (w 0xcf40d68ce51c8a 0xcac1948319153a 0x26ac0fa8e070bea 0x17d62478f0d1e1e)) (q (w 0x874222844b1cc5 0x28dc74b89d91e16 0x80439085f50ed6 0x17d678689ab03ea) (w 0x188c3628da501d5 0x8540db85790aee 0x1ac1d488b7053a 0x27c4092806500e2)))) (q (q (q (w 0x20bc1c087ab107e 0x1524594883b1062 0x26244dc84450de2 0x179c2f685e113b2) (w 0x40c0c985f50b62 0x26ac78788f70a12 0x25bc4e781f5091e 0x2a72311cf0d1296)) (q (w 0xa7c6ee83291c8a 0x1db427984b51da2 0x247c5da87c69cc7 0x1cec76f86dd0b52) (w 0x1447484ed183ea 0x339453382db1b82 0x3b4418c8a9d067a 0x13cc3cc81f51cc6))) (q (q (w 0x3a46786876d1c0e 0x2e5c6bb836701d5 0x27c44008da50936 0x1e943d187a9107e) (w 0x26e403881251cce 0x17b42f089d91312 0x297474885b10bce 0x40c756818f13c2)) (q (w 0x236447b8799116e 0x387471b84f31232 0x3c344e7896f0c46 0x2c8a311c0a5091e) (w 0x12ea5cbc56b03a6 0x1d0c32885ad1406 0x27c42838eef0d9a 0xd7448f44bb9416)))))) (q (q (q (q (q (w 0x1c4426345ad86c2 0x1f3a263c51108ee 0x2022182c3050616 0x126c4b384771aee) (w 0x27c4283841b0617 0x3824487894e8e23 0x10ea487cced031a 0x381c47188a7031a)) (q (w 0x10ee3b68e371232 0x10ec49f8efd121d 0x282c17389491276 0x21fc43987ab13e2) (w 0x17b42f08ae10e06 0x7d437b85b10bce 0x37040288e248877 0xcf46728a6705b6))) (q (q (w 0x1e647688319153a 0x381c17384f31cc6 0x243e0fa848f0eda 0x2a0a5c7cb8f1af9) (w 0x25d45a78cd71c66 0xb6c02f8e249aef 0x7d46b08b9705c2 0xa7c07d8a649c13)) (q (w 0x7d44ba8b4f1aee 0x2994570870294cb 0x12ec3d188731c12 0x2e3c173893f129e) (w 0x123c0fa843b121e 0x29631186f7014a 0x16ba21dc01d0aed 0x13141bf86511c5e)))) (q (q (q (w 0x188e4f88a0b0932 0x221a487c0ed1101 0x1e6c051488781da 0x1e6e0418ea08147) (w 0x247a532c4fb1d61 0x17b436c86db0772 0x44009835a8773 0x12ea5c7c37b06ee)) (q (w 0x179c25dc6fb03ea 0xdfc6d4891e9aef 0x38761db83b506c6 0xedc1da83651d05) (w 0x38be02f82e09c4b 0x5a46e4879d07f9 0xee475c43fd8656 0x12341fe81a9097a))) (q (q (w 0x13ec133873b0db6 0x123c17388d90656 0xee605280e501ba 0x17b44178abf1311) (w 0x23dc08185f50c46 0x123c78781f51d4a 0x27641958eb91356 0x1dac17388d91d46)) (q (w 0x29407283b90eda 0x145c76e893e8773 0x178457043fd9dfa 0x174c22487031c3a) (w 0x12d448c893b114e 0x20c1de45f589e6 0x1114453893b053a 0x17d449f854915a6))))) (q (q (q (q (w 0x188c3fd882f10e6 0x1bec06e81170242 0x371408f83fd03ea 0xee44a4894b014a) (w 0x17d60c988e2877b 0x35dc35c882f1c55 0x38240c6893f1e12 0xa7c1fe8e071cc6)) (q (w 0x1dac24781f50bce 0xee61dc83bd1b8a 0x13ec38b847d15fd 0x3ae478683b8877b) (w 0xd541ab8ab487fb 0x27b637d89ec956b 0x644a085c917d9 0x11e43d08b7d004a))) (q (q (w 0x2ca424d83870d9a 0x282c4f889370df6 0x15244198a93105e 0x11a200cc507088a) (w 0x33c48d80250bae 0x6407d81051a7a 0x11142a488331526 0x386a00cc507126e)) (q (w 0x287c00c818d0ece 0x6625b893f1186 0x1bec38889090989 0x27c42838937128a) (w 0x20bc41f81171416 0x141c22285491062 0x24fc00c819901c6 0x16445208a1f096e)))) (q (q (q (w 0x661fe80a50772 0x33e38a8ea714c9 0x38e00c82e713c1 0x45e07282e711b1) (w 0x45a1b6c36d0919 0x29605280e3180e 0x2960528f0d1d71 0x38e339852f1b35)) (q (w 0x45e1e783d30a65 0x149c6a184f70f31 0x644a78bf31d6e 0x644a7875b014a) (w 0x13dc6a14387814a 0x253c27987988773 0x253a1fec0a50032 0x11a605280190f32))) (q (q (w 0x24ec2d8879712e9 0x1b045368ced0e06 0x34ec2c28d431066 0x11a426a84ed09ee) (w 0x1bdc00c894f1292 0x24fc28481931296 0x2941c388e307fa 0x64052894f085a)) (q (w 0x25042e4868a870f 0x350c41a8643065a 0x13fc29386510a92 0x24e430f8bdd1636) (w 0x11144a78721142e 0xee627683b887fb 0x2524461819907fa 0x38c2168ea7019e))))))) (q (q (q (q (q (q (w 0x1d5c2f4893b0dfe 0x13b470f40cf929e 0x253c3ab848f0f32 0x12dc49f8019019e) (w 0x126a00cc0a5070e 0x38e28880cf88ee 0x12f21c3c23507c1 0x302402543fd874a)) (q (w 0x30a025cdab0a92 0x1f4462f4469814e 0x387c27689528bd3 0x1c4638a8c19022e) (w 0x3064770817b14cd 0x321454e47979c0e 0xae46e247a18832 0x290637182da9213))) (q (q (w 0x299623a86d11715 0x262255fc1c9059d 0x32aa57fc8b700e2 0x3e42464b8b8016) (w 0x4c006801106be 0xb8262fc643171e 0x321664a8cd902f6 0xb740f280fb1ae9)) (q (w 0x13ec5f44cab85b6 0x320438b8b8e97d3 0x1c445d4d7799aa 0x2fbe5f787389b37) (w 0xc9418e8c91068d 0x1b745f7431d9a56 0x13dc24482d105ae 0x12325f7c32517ea)))) (q (q (q (w 0x39726f3c58d1bce 0x382618c8a9d1922 0xab461f8b0503bd 0x1b045324e1b864a) (w 0x6f41b3857694cb 0x18fe54e863e837b 0x387627684f71b79 0x2c3c14a8d390465)) (q (w 0x17cc31b86d90e32 0x2d4c76b8e3c852b 0x39140f68a670bfe 0x89c14f8e371232) (w 0x35da587c63f1233 0xb9c4eb4295852a 0x254a4ebc9ab0e42 0x155460c4afd95fa))) (q (q (w 0xb9c60f4d399c0e 0x16ee6b385ba9c57 0x27a40778bcb07a1 0x253c55282ad1afe) (w 0xb3a552c72115fa 0xc9451f81d10dba 0x2f2e06880f895fb 0xc9455f864b170d)) (q (w 0x192e27989530dba 0x2a725c3cc5702cd 0x16fc4c04c5783da 0x24a25a6cb4d130e) (w 0x2d3449789210b7a 0x359e41f8e889253 0x2492719c48f0979 0x36ac1c84e3d85d2))))) (q (q (q (q (w 0x240637b89009cbb 0xae063824f0055 0x1b6419483251111 0x222631b8cd51496) (w 0x2fca731c1a3018d 0xd5c24b4e8389fe 0xc9473a435786aa 0xeb4179833a9ceb)) (q (w 0x1b344cb42f399de 0x1b341414997875a 0x20dc56942839b2a 0x36560fe82da99df) (w 0x2fb2273c82909cd 0x30ea036c06d06ce 0x1522414c4fb16f2 0x21cc50589f11202))) (q (q (w 0x356a480c87d106e 0x9943304b7983ca 0x12424c46618e86 0x30ee4f283850da2) (w 0x2fe26adc2e90051 0x3a462a4854709b2 0x1d22750c653168d 0x11b440447498672)) (q (w 0x30ec36684770f82 0x185453789f113ca 0xe041854c3b9416 0x33863b58ce08617) (w 0x11143608a2f0a91 0x350a517c6f719da 0x13b427b8d590dd6 0x10cc2108d7709aa)))) (q (q (q (w 0x1dac14f8ce10d62 0x229a375c6370be6 0xcc44df4ce18fbe 0x9846564d778c26) (w 0x35dc1988bc90f92 0xebc00e836a995b 0x1fbc6e74d77876a 0x3843c24ea59aee)) (q (w 0x3e40da4ea781ce 0x18fc53e8e4481f3 0x1bac3b5829f0bfe 0x17e41b883c894fb) (w 0x3ac637487029c8b 0x124636884910b29 0x3ec3ad8a671dc1 0xad407c893a9da3))) (q (q (w 0x2ed423e8a2f16a6 0x17ec768871114ce 0x1e5c7708e1f1292 0x301c75b87a119d2) (w 0x1d041738c1f0eb6 0x646ad853b091e 0x30ec53e893a81f3 0x151c6d5843309aa)) (q (w 0x21cc43e88370a92 0x1bdc3758ae10e06 0x1bae49b8d5b0402 0x39123d0ca0b132d) (w 0x2b840418a9106fe 0x10cc45386bd0d82 0x21cc2a48ad30e06 0x186c49d87a1105e)))))) (q (q (q (q (q (w 0xb9c4a786eb1292 0x3e66ad86f701f2 0x3e400c82e71285 0x141c27f8e2a81f3) (w 0x35142cc40f981f2 0x1c545e046eb8922 0xd541ac89770b2a 0xd661928d7c86ab)) (q (w 0x265e07c8d5b091e 0x3e4517c3251dd9 0x34a44164a7d9ab6 0x35fc53e8c3d01de) (w 0x1dda53ec0f91ab6 0x12644de80450876 0x20fc4f887a1024a 0x21cc36884790f56))) (q (q (w 0x1c0c5bf887f10ea 0x11622584450dee 0x1ba424d813d1379 0x1bdc02286bd0d82) (w 0x386406e81b71626 0x8041928c3d187e 0x15246ad80f9132e 0x38644de404594fa)) (q (w 0x29b438183250dd2 0x11441788330f42 0x3e46ad86f714fa 0x3bc4124045932e) (w 0x36246bf8c3d17c6 0x2a2a09ec4ff1832 0x141c09e443b8bf2 0x356c07c8045027b)))) (q (q (q (w 0x41c7794045891e 0x25740e88c3e8eef 0xd524cbc7030dd2 0x29bc1ab8ab509fe) (w 0x1144cb887313e2 0x11607c8d5b0dee 0xd5600d801d0af1 0x20dc24c8da51cb9)) (q (w 0x21f4480810313e2 0x1c0c67688ef10e6 0x21bc374803f17c6 0x30f470c80ef1362) (w 0x1bdc4df89c9064a 0x1141ac8a7d1afe 0x1f8c2478d5b01f2 0x4f407c82ad1ab6))) (q (q (w 0x11607c8d5b091e 0x39d207cc7a110e5 0x1f7c45d413d85ce 0x4f41738ce086b3) (w 0x6740cc818d1ab6 0x2f8c64b413d808a 0xc941448a61117a 0x1140cc8193027a)) (q (w 0xb9c77c40459ab6 0xfdc1f98586827b 0x27c450589ec8513 0x28bc1738e7287e7) (w 0x12f23efc0451ab6 0x315c59b49018dfe 0x2d1a4cbc76b05b6 0x265a4f6c4771de2))))) (q (q (q (q (w 0x24041b885870dc2 0x14ec24787df0c6e 0x1f7e02285b11ab6 0x1f7c480cdb50031) (w 0x170449d47df9ab6 0xcbc09e49979286 0x356c4bc85bb06e2 0x1163ef80450b62)) (q (w 0x356a09ec22119c9 0x379a022c0451202 0x11471e432f9dca 0x29f627f82828fbf) (w 0xb8a3efcae70fbd 0x32d454e4a91821a 0xb9c49f4ab58dc6 0x1143ef8a2f1877))) (q (q (w 0x123c5178918987f 0x30fc27987df0c7e 0x3adc70e49198ed6 0x14d45dc89af13ae) (w 0xe14381887314de 0x26844d4897d0dd2 0x275e02286f70dfe 0x30fe49d8e291291)) (q (w 0x253c55283cf0c95 0xf42552c76d09e6 0x35fc32580ef1a52 0xb9c5528c3f187a) (w 0x1ba4381887314de 0x275c3b68d390dee 0xa0c28b8eda8c97 0x192c4db897f137a)))) (q (q (q (w 0x1144eb876d1a72 0x1c463cb87108c97 0x7941738b4b127d 0x1c444d786531776) (w 0x29bc4d487df091e 0x2684374870310e6 0x1bdc48c8979008a 0x38fc6bf8c3a8e23)) (q (w 0x368c0f288eb05c2 0x1c445dc86531776 0x21cc4f88a6f1416 0x26844d486e90e06) (w 0x25e43ef80450dee 0x1f7c32584b51232 0x31a2325c91912f2 0xe3424c471180d6))) (q (q (w 0x11e46974797820a 0xe1462787c29233 0x4141c683b08f87 0x13cc14a8e6893af) (w 0x2a96667859a852b 0x3e43814c3b8762 0x1da414a40f98dee 0x30fe3b68afc8ed3)) (q (w 0xb9c49f81d11829 0x253a60ac0450e42 0x2ee42798d39187e 0x192c1738c15008a) (w 0x38dc5c44bb98fbe 0x13cc61f89490506 0x1da61738c150ed2 0x30fc5c4c4b51275)))))))) (q (q (q (q (q (q (q (w 0x13cc1738bb90ed2 0x192e3ef864b182a 0x348c38c8a47068d 0x1db41738943064a) (w 0x1144d184f30fbe 0xa7458a40458c96 0xc2e18584988c97 0x2a423b4c0190089)) (q (w 0x36d40224a9183fa 0xa0a022c7df0ed2 0x26244e289d91d46 0x1d9c3b58721146e) (w 0x1f7e28382828ed3 0x49469d8c0901bd 0x1eac41781e906ce 0x207c4f88d7513ea))) (q (q (w 0x238c461849f0206 0x229c1518ebb0b96 0x2a6421a843d088e 0x63434c894f0a0e) (w 0x1cc383860719ae 0x24dc49d895f0b8a 0x250c4a0893f128a 0x1da40148dc51d72)) (q (w 0x1f0a06fc0450e42 0x20bc0f4c9f114de 0x2a642a4806700d6 0x1f4a34cc3850dfa) (w 0x2b9c06f47c38f02 0x22dc60d8e1a81bf 0x3aa454c8433088e 0x23642dc80730332)))) (q (q (q (w 0x26ac4dc89310c12 0x37c52d8385008a 0x2a622dcc0df063a 0x111403981991d52) (w 0x26ac49889d911b2 0x1c1c52d8385008a 0x37c2dc89290c0e 0x27122dcc0450ed2)) (q (w 0x1c1a304c045063a 0x37c30489f58c0e 0x1da42dc8045138a 0xc744c445b9808a) (w 0x262406f89f5008a 0x1143b485b9008a 0x2fbc00c40df95ce 0x1d9418e80188b73))) (q (q (w 0xc743b385b8863b 0x12dc18ec0df1c66 0x1826573831c8b73 0x8ca3b4c4270cf9) (w 0x1c7463085a7158e 0x336c3a786d90e36 0xd1a4fac7610cce 0x1d7c1a64a5b96ca)) (q (w 0x2ee607b8bb0958f 0x1c0a5f7c2e71289 0x27a45f74c098dce 0xba44b6892a982b) (w 0x42c089880d055a 0x24ae60a8bef132a 0x265449584af139d 0x2fbe10483469257))))) (q (q (q (q (w 0x138460ac30f1555 0xa7c52d4c1b8332 0xfb43184a5b83da 0x102c3688496987f) (w 0x1dcc53d485390a6 0x31a62708d8e98af 0x28419881bf1bb1 0x205c40d883f0e5a)) (q (w 0x2354366870d093a 0x1bf431086ed0e4e 0x221441e8ca9070a 0x1aa63548de4999f) (w 0x338610e87050699 0x35c17c814f0275 0x1cec54e8a6702ea 0x2b9c27587170eda))) (q (q (w 0x5d655a873a829f 0x134a55ac2e71335 0x1db457381750a9e 0x53e0a784eb0e2e) (w 0x87410a858103c5 0x2d4c39b8ed702eb 0xcf454e81ed14ce 0x13ac51f814f0652)) (q (w 0x694255876d0e2e 0x4520a7cae70356 0x2d4c15a817500f6 0x2a740f68a6705b6) (w 0x1cec39b8329067a 0x13ac573814f147e 0x694255876d0e2e 0x134e28d8750829f)))) (q (q (q (w 0x53c3b68e0715cd 0x13ae59788a4829f 0x1db425b8e071261 0x6425a80de8a9f) (w 0x1db470380df97be 0x10cc21184ea8b03 0x13fc756856511ee 0x27644f0828300e6)) (q (w 0x12dc4c48929138a 0x1cdc62f8eb7096a 0x13cc5f4854f19aa 0x16045ef8019008a) (w 0x53e3b68e07029e 0x1db436e88691539 0x22dc13b87d889d7 0x26244ec879d0696))) (q (q (w 0x12dc6a089c513c2 0x11427984b509d6 0x1db45ef80190e2a 0x1db470380df029e) (w 0x1db45178b0e81bf 0x24044e2414f89e6 0x18240a789d90506 0x1144f08989091e)) (q (w 0xa0c4e2414f896e 0xa5457e89d90032 0x2b9c27980450eda 0x30644c489e1029e) (w 0x289c7568555096a 0x37c25b80450a76 0x24f425b8ab501bf 0x3b3460640df81be)))))) (q (q (q (q (q (w 0x1db406f83251662 0x37e25584f315ce 0x8720a7ca671539 0x16ba14acdc1010e) (w 0x3902275c56b17ce 0x441cf454f8672 0x1af43974555883a 0x17e42c745818e56)) (q (w 0x16f46a6472b86e2 0xe8625183a08f3b 0x21a633983990b4d 0xa6e233829b0195) (w 0x4e2480c1ab0191 0x2f6209cc7190632 0x2c8a494c9d100c2 0x36a51fc1db1732))) (q (q (w 0x36e24082b50216 0x13542708c590029 0x1f4442a86348903 0x2ad62208bfa8c6b) (w 0x2dda57ec76f1745 0x9141198acb05ee 0x2c3e698834d0692 0xf82597cd4b1725)) (q (w 0xacc6484b31844e 0x2f666f8834d16ef 0x2f7e1a48bcf1dd2 0x37aa5f3c4471531) (w 0x1a2a5fdc70f0e1a 0x15a46674c0d9bb2 0x2d941a44c598b6e 0x452691c1a9199f)))) (q (q (q (w 0x14444f24d2f81a2 0x69462b4d3988ee 0x35060188aa298af 0x350a346cb1f0d19) (w 0x24f26a5c5290a4a 0x1d5c7704d4d808a 0xe142228b289afb 0x386e1f58e469bcf)) (q (w 0x213a70fc411149d 0x12a2401c4491006 0x1d4c36d866d073e 0x33341d84e2b8ea2) (w 0x2e0c6d04e338ca6 0x28c651885ae9707 0x9743e1c7c30501 0x188418386930d16))) (q (q (w 0x20cc35e8cb89c6f 0x32e63798547193a 0xe3e2cb838f0b29 0x203a2cac4d71931) (w 0x4445d54c9985d2 0x390625788c69757 0x1c92723c4ad1db1 0xab46854e5d8c4e)) (q (w 0x39d62f585ac9cd3 0x293a2b9c3a70ae5 0x32645314ea38706 0x3ab62ee85e11d53) (w 0x16ac2d382710cfd 0x3b361748a628cff 0xb42754c1f51d51 0xd1a768c2ad163e))))) (q (q (q (q (w 0xb3c121871f0ece 0x2c7c63d86e516d6 0x3ae44404b6b855a 0x7ec0fa8ea916d6) (w 0x19fc75683dd06be 0xd841ae83d70e82 0xb9c5314b6b8d06 0x3aa675c8e7518f7)) (q (w 0x2dac7548b4b1101 0xb6c5f78ae296d7 0x391a5f7c2ad1ca6 0x1b943848d47088a) (w 0xd8460182ad11ca 0x36f45b5886f06be 0xf741e883d70956 0xe3e3f9838e96d7))) (q (q (w 0x2dae5b582e71101 0x37942fb87671541 0xf5c5b58e409c8f 0x1c7a5b5c3dd07a2) (w 0x3142720c325062a 0x1a0c2d885c71542 0x3ab67298e189d53 0x394c16d8abf1ca9)) (q (w 0xb9c4078881055a 0xd842578a6305d2 0x2afe5b5882506be 0x1d4c1a688790691) (w 0x9f42828a4e90f3 0x1a4c2a484d704f6 0x6742258e9507b6 0x3b6425c8c7a87b7)))) (q (q (q (w 0x2dae1e883d707ba 0xf5c1ee84b91db1 0x325c2464e5587a2 0x2b8a76bc4d509c2) (w 0x2fac2c081b70606 0x3b764088edb8c42 0x21d44fb86831542 0x12d46de835f1dae)) (q (w 0x2dac4408ea90e06 0x1b9c37b836106b6 0x2afc63180451046 0xf7476c8e5514c6) (w 0x3b7276fc3d107ae 0x27dc76b8edf0bf2 0x12d43818dbd10ea 0x1b9c37b8ed906be))) (q (q (w 0x298c0228ea91046 0x318c1b0835b1caa 0xf741e883d7157e 0x3b6a5b5cb6b1102) (w 0x2dac64c4e5593ee 0x2dac25c88c696d7 0xf441eb83dd1db2 0x3144690880e96d7)) (q (w 0x16f42e485d710de 0xf441eb835b07ba 0x17dc5504c9996d6 0x39543548c509d53) (w 0x2b1454b883100ca 0x31ac71046a9888a 0x3b5c3548c518332 0x1f7c4128d0b1046))))))) (q (q (q (q (q (q (w 0x39d4437838506c2 0x2dac1ad835f1932 0xf441eb8abf18c6 0x36f2354c2ad07ba) (w 0xf5c3548d0b896e 0x203a354c3dd07a2 0x77a72ac6a9038e 0x2c241168bb509d6)) (q (w 0x388464b8d630636 0x177433f4e21855a 0x4922eec6091cd2 0x37441d87ab16d2) (w 0x13f476b848d158a 0x50c0cc85dd1046 0xd8434182ad1c42 0x203c03983a506ba))) (q (q (w 0x2dac1ad835f0d52 0x39546de8abf18c6 0x17761ee83d107ae 0x208c76b8c511589) (w 0x20944008645106a 0x21bc1c287df076a 0x39546de84450bba 0x318c1af835b00e6)) (q (w 0xf741e883d7157e 0x1aa44078c9916d6 0x163412484a48bbb 0xf6c71b44a59b92) (w 0x20bc62c8de3061a 0x206c4f889f7065a 0x16c42228d73102e 0x1c1c4088dbd10de)))) (q (q (q (w 0x1d7c72384b71cb2 0xd4440683610d06 0xf5c55f8c6306b6 0x8045b583dd07a2) (w 0xf6e2ee88810dde 0x19fa322c7df1a15 0x2094322886f0bd6 0xd741b0868307b6)) (q (w 0xf441eb8abf18c6 0x1c9a1edcb6b07ba 0x27dc36b80a1057a 0x1c2c7148849107e) (w 0x15a437e86210dde 0x299c36e8cd0857b 0xaf4412875f05ba 0xf5c55f8c6310de))) (q (q (w 0x17744408b6b07ba 0xf443908ea91022 0x3ec341836106b6 0x39643af867e857b) (w 0xd741ed82bd0bd6 0x3aa4408862107ae 0xd841ad83d10e42 0x39d443742bd8d06)) (q (w 0x254c26a8af687b7 0x1d5c3a88de509fe 0x36f474988250e2a 0x21bc2de8683096e) (w 0x2afc63185dd0032 0x2dac1ee83d107ae 0x342a15ec2bd1046 0x2afc63186531a32))))) (q (q (q (q (w 0x17241ee83d107ae 0x14fc3c5464596d6 0x19c7128b0b0ffa 0x1b342828dcf0efa) (w 0xd9c1b2847708f2 0x19fe36886c112ca 0x674441829d158d 0x19fc6f346a9831a)) (q (w 0x11141c286210b92 0x1b4424986988cff 0x19c26a8a968927 0xf3406e8785091a) (w 0x1aa42498e6f0cfe 0x20344b2836506ce 0x1b44360820106a2 0x18842e4847708f2))) (q (q (w 0x111455f8c63070a 0x191441284b71b7a 0x1a0c1b08ea91022 0xd6c1af82bd1046) (w 0x2dac1ee83d107ae 0x124c6f343db87b6 0x1d5c3a884ff0d52 0x11143ef88250e2a)) (q (w 0x16f415e820106a2 0x17741ed801910de 0xf441eb8abf18c6 0xf746858b6b07ba) (w 0x220215ec3d107ae 0xaf440785dd05ca 0xaf455f83fc857b 0x194c65d43db96d6)))) (q (q (q (w 0x177615e8c7a8927 0xeb42488aa51ae5 0x27c42e983850ca6 0x33ac4398a0b14de) (w 0x208c3858b6b0dee 0x318c15e8a63008a 0xf741e883d7157e 0x19161438a4e8923)) (q (w 0x138c26d83090622 0x13542468c970cff 0x204477386211206 0x106c248886f1a42) (w 0xd6c1a8880d0e16 0x21d44fb85d306be 0x21ec19688731416 0x1bdc022882319d6))) (q (q (w 0xf441eb8abf18c6 0x2dac15e8a6307ba 0x27a40d281148923 0x220424888251be6) (w 0xf6c55f880f0bba 0xf6e15e8a6305d2 0x16bc2d381f50c19 0x11dc59a84968923)) (q (w 0x1b0c366849c8bbb 0x1aa60f982148c1b 0x1c9a3c5c45d0791 0x2afe3e88deb0622) (w 0xc2418882870fa1 0x373433f8902966b 0x27dc310870b0962 0xcb44398a0b10ea)))))) (q (q (q (q (q (w 0x1e4234467f90f6 0x2dae2e7870288d3 0x7a2628c4b913c1 0x7a603580670dfa) (w 0x32aa62cc7771579 0x253c1568c591b12 0x26bc25c898d137a 0x318e257899f096e)) (q (w 0x237263dcdb5129d 0x28dc1918d5509c2 0x292264cc9e1099e 0x31ec4e44a4980ee) (w 0x7440e781c918c6 0x2372631c9e1129e 0x35545bd84e10636 0x178c4de89e313ba))) (q (q (w 0xf0c4cf89af063a 0x6dc25784b70e0e 0xc6e25c898d0592 0x209218ec1b71931) (w 0x8cc17d8d291666 0x76c2b58313176a 0xb24124831d137a 0x278418d84b9131a)) (q (w 0xc6c0e389ae8637 0x6646fa431b926a 0x178e25b89ae863b 0x278418d831d863a) (w 0x31ee0e389348637 0x26346c48de7099d 0x32644de44cf933e 0x3ec2678777147e)))) (q (q (q (w 0x12bc382898d13d2 0x31ec4d781b70972 0xb3418d89c9063a 0x132c720431d93c2) (w 0x28e423a8dd10dca 0x2ec40f289bd0ada 0x27a407d877705b6 0x200464344cf9392)) (q (w 0x127c681881b1a36 0x27a426788fb16a6 0x26341c2870719f2 0xc74257899f0972) (w 0xc6c4e48c7b135e 0x278412482cd0592 0x34a4412431b926a 0x152a18ecb4914a6))) (q (q (w 0xc6c18e44cf89ba 0x30218dc94f18c6 0x15b60d380cb0846 0x379a382c28b16c9) (w 0x366c5854a398a12 0xb841a680fb0346 0x2b4446e4bb1870a 0x267c2228bb101ca)) (q (w 0x8344ee898d135e 0x12bc4e485b10422 0x1c1c63784b9096e 0x10d4594420d9cb2) (w 0x16445d4bb18a0a 0x178c0cc819d11ba 0x68c14e834c98c7 0x836631820c98f7))))) (q (q (q (q (w 0x2632104c2091d2d 0x6841a24c639aaa 0x7b40178ce0990f 0x321c1248b6518b2) (w 0x318a104c1a10412 0x31640e989bd0972 0x26bc3b789dd036e 0x29644124c598ee2)) (q (w 0x2f8c62c81cb0eee 0x26bc10488dd09c2 0xbaa104c20d0ee2 0x343c5b28777015a) (w 0x237445d829d06b2 0x8240c68199033a 0x83451b8771135e 0x82618d89e11d72))) (q (q (w 0x9346f2814103c5 0xcac13387190e2e 0x1c8427d8a3717d2 0x50675c82b913c2) (w 0x26bc4ee81931471 0x263438384b70bfa 0x267c4e481030972 0x83647d84af1cb2)) (q (w 0x26f42b385c9117d 0xdfc41f8d61123e 0x152459485eb1062 0x40c2848a391392) (w 0xbae22281930dde 0xbae17584af133d 0x26bc4ee84b9131a 0x6dc10687710ede)))) (q (q (q (w 0x27840a089e311f6 0xbac4ee41419d72 0x1a62106ca290ede 0x27742d88569088a) (w 0x267c6c489c9137a 0x39646f28c6f0e0e 0x12e44c6820d095e 0x50446e818f0bc6)) (q (w 0x3ae4100820911f6 0x6dc4bb89e10636 0xb7415982328283 0x42c15a8d488413) (w 0x13bc2b6800c841b 0x7cc41242eb89f2 0xab472982db14a6 0xb9c49a894f039e))) (q (q (w 0x7d409e431b85d2 0x50618d8140827b 0x66c37384e11af5 0xd661f2836a8637) (w 0x3a621f2c29f042d 0xf6427e45e38c82 0x141c63e4641879e 0x22fe257893c8eef)) (q (w 0x132420f83f51a85 0x31663958940926b 0x318e23084571a85 0x1d3a139c2730171) (w 0x13c46a14b5796ae 0x125407d8abc98fb 0x250c4af85690b6e 0x288425c85b90032))))))))) (q (q (q (q (q (q (q (q (w 0x13fc32883b91272 0x1bfc64a8b1b1d6e 0x12bc49e894d0eae 0x3adc1dc49399282) (w 0x379c50f4a218eae 0x24fc47181930206 0x13fc6a1851b0a4e 0x290c3218c951d6e)) (q (w 0x644a18a21142e 0x12bc49e89390ade 0x25343ab87410dfe 0x1f7c00c89428a37) (w 0x253c69589399292 0x285e4a68a1f0a36 0x285c2dc8c491271 0x287c1d2851b129e))) (q (q (w 0x36c228dc8bf129a 0x16e62518b310f8e 0x16e448f86e10fc5 0x117c6a145b983ea) (w 0x146c05f445588aa 0x146e1818ebc817f 0x2da3e3ca7b15cd 0x61c0c280570846)) (q (w 0x153427f851711c6 0xa1414e8a4705f2 0x10cc1a6834904ee 0x15965ac8564816f) (w 0x13fc2a684491711 0xa7418188a70aca 0xd341a480b704ee 0x1f1c4a489691df2)))) (q (q (q (w 0x35344a689430df2 0x2b9c25b894b091e 0x252477c80f8816f 0x35344a686e71286) (w 0x1c9a07cc517091e 0x368444b89f718e6 0x2b34713861f0ca2 0x225449d80f9053e)) (q (w 0x69447185170206 0x1c2c4a18ae7016e 0x123c6a6894d0dce 0x38ca05bc4b71296) (w 0x12d44af859b03ca 0x1be4381887314de 0x3be44b489491286 0x123c6a6894d0dce))) (q (q (w 0x12dc4a580b70ee6 0x21042b98a1c816f 0x15a4442888b14de 0x16f472c894281f3) (w 0x15ce3b78c6e8acb 0x35023e3c29d156d 0x74c2c4858b07f6 0x24e628388be87f7)) (q (w 0x285e4a584b7127e 0x312c0b4833f043d 0x2400580370062 0x12bc6d48e849443) (w 0x2fc3858a951286 0x28841a1821e9487 0x3cc52180311896 0x250c4618e590bd6))))) (q (q (q (q (w 0x27ec54a84d509c2 0xe942e486ed0c42 0x252422280bf0e16 0x2c25b893f0ae6) (w 0x6746cf4a218012 0x1f1c2b588a71286 0x25042fb81d307f6 0x2fc38587211442)) (q (w 0x24fc2b98949088a 0x1f7c45f43fb896e 0x1e3c5be89409443 0x20c441789f71416) (w 0x1bec05f870b0c1e 0x1ac2e483b69487 0x2df4075894106ce 0x27c4505841b1526))) (q (q (w 0x251449b882f1066 0x137437d84450e16 0x29ee05f8a4309ae 0x7c41be857f1b21) (w 0xc5c5b2809515d2 0x221c2468161064e 0xaf423f80ed025e 0x229c471829d1492)) (q (w 0x1524665818d0326 0x135427088c314f6 0x250c257893d1486 0x111405f83a51442) (w 0x25043108a9482c3 0x16c42f585f71286 0x1c2c50b83fb02c2 0x15cc4a48445017e)))) (q (q (q (w 0x5864a584b7127e 0x1f5c54c819d0501 0x9dc10a87bb00ca 0xd9c0db82370386) (w 0x15d43498c3903ca 0x2114427859912ca 0x47437e856910d6 0x24f472c895f1286)) (q (w 0x11142b28621095e 0x80425b893f074a 0x1d7c6f289410dda 0x36144a4411d817e) (w 0xc0c634411d823a 0xd341a388c3031a 0x1c744718a47011e 0x361473d85091292))) (q (q (w 0x250405f84af127a 0x47427f875f1bca 0x5844a784b7127e 0x14c062408f9296) (w 0x2a1c17081ff1676 0x8cc127842b023b 0xacc15a87510e9e 0x2f3c0d18df10dba)) (q (w 0xa8c2e58bdf068e 0x1c842198447114e 0x1d7c25b893f017e 0x93c08e41618366) (w 0x1c1c119842b0d36 0xacc15a87510e9e 0x2f3c0d18df10dba 0xa8c2e5834d068e)))))) (q (q (q (q (q (w 0x24f208ec1b30ebe 0x1b7416e8cab0942 0x19bc5b8874f09fe 0x25043af8b65064e) (w 0x7c60d989431a3a 0x24f41708ad7105d 0x13fc296817b0a8a 0x13846f886dd0ea2)) (q (w 0x7c44618bcf035a 0x1cc43af834d068e 0x6740d989431a3a 0x2fc390811d114e) (w 0xacc6f8411d927e 0x474648828d03e3 0x4760b081b3096e 0xd8c0b0c0d10919))) (q (q (w 0x5ec5a982bd09aa 0xb746ca89fb18ca 0x1b6c36e870909fe 0x2c3c3a78753031a) (w 0x188430384af00e6 0x175c1d2856f0dda 0x1c1c05f84451236 0x24fc3af811d1292)) (q (w 0x2da424c41b3896e 0x1d4c4f886dd09fe 0x1cc57787fb0e9e 0xe94257893d12be) (w 0x1d7c08e89491236 0x24fc0d989410626 0x167c69a41b3896e 0x1b7438382db176a)))) (q (q (q (w 0xaf63af87511c02 0x3ec2508de71279 0x9c41a682e1031a 0x25244a1867d04da) (w 0x219a1fdc42b09fe 0x2c3c4a0818d0c42 0x1d7c38383fb0786 0x194405f8949088a)) (q (w 0x175c0d982bd09fe 0x12dc49f811d1292 0x46c590411d9236 0x34320d9cd75108e) (w 0x332c2a388a7031a 0x313c4e68a9e857b 0x282c0de87290c5a 0x20fc4fb8beb13e2))) (q (q (w 0x81415e8831105e 0x1c2c4a289370366 0x1bb42e286fb0a0e 0x2b9454c41b38ad2) (w 0x2d740c681a7037b 0x1cc0d984e11186 0x141c05f816d1282 0x24f44af811d129e)) (q (w 0x250c2e283a5095e 0x246c25b893f1a2e 0x64c02c88e28367 0x29ec6658549114e) (w 0x111452184e11186 0x24f428381b31292 0x24fc08e894f095e 0x2be202cc0bf096e))))) (q (q (q (q (w 0x8e40d9cb6503f6 0x194419d82ed17ee 0x1bec38585390e8e 0x2a4c036830a840b) (w 0x225c44c883f1032 0x25045758279040a 0x175c3858945126e 0x230c3ef89430df6)) (q (w 0x1dbc4a48a4309c2 0xcba036c8e3017e 0xd1423a83630c3e 0x9dc24d8bed0d16) (w 0x153440c8a93065a 0x15ac32888991136 0x1f94036831316fa 0x229c0c681930236))) (q (q (w 0x399c66585490f92 0x251449b807314f6 0x111448d85d70e16 0x13543ef89430df6) (w 0x252452184d709ba 0x4744a780590ede 0x22fc05f84b7127e 0x23c08e894f1272)) (q (w 0x287c4a584b7127e 0x2fec39440599296 0xc0c5b282570e5e 0x19bc2f18aca80db) (w 0x324469986b71a86 0xefa047c71d0e36 0x2ddc1a3411d8a5a 0x9e61818776840b)))) (q (q (q (w 0xd2215ec1331a85 0x1c7a189c34d0e0a 0xbf617e86e509a2 0x31e2197c45b19b9) (w 0x323a1e1c28d153a 0x87a1fdcb8f0c72 0x83444045458d56 0x16c4106c1f7172e)) (q (w 0x15ac49d85d91236 0x15362568b4f132e 0x246a15bc2b71d85 0x1c6c599456585d2) (w 0xadc0e6858b171e 0x11ec43485e10ad6 0x22042dc85e10ad6 0x3c142f081f7172e))) (q (q (w 0x176c10642b78ad6 0x8362b2856b056e 0x77426a80390919 0x253430f863b0962) (w 0x15bc6608c8f0b16 0x176c341856b0b22 0x159608884a8856f 0x1df2139c42f04e5)) (q (w 0x25222bfc06b00ce 0x10ea2cfc93b0ba6 0x12b46a645b983a6 0x265c5ea8b4e8b97) (w 0x6b466b469b8b62 0x1d0c106896908b2 0x1c0c35e8ae109f6 0x20bc4198a0b14da))))))) (q (q (q (q (q (q (w 0x1354219850f0a86 0x5ac20e85cb0d36 0x353421084f3127e 0x253c3ad8a9a8d37) (w 0x1a6e49a84210d36 0x1a6c382c6f3183d 0x11ec2b2469b926a 0x24d420e869b11c6)) (q (w 0x74c739469b9a9a 0x6643828d588e5f 0x1a6e34d83b88e0b 0x2d3c4e889290739) (w 0x167a398c46b132e 0x13a46a18455089e 0x10846d9459f87ea 0x176448d83f51a86))) (q (q (w 0x1f5e5a789971276 0x141c2a184bb105d 0x1f5c1ec8731129e 0x24ec4cb85d91236) (w 0x16c41fa84d50866 0x153449e859f127e 0xdc42b58aa08e63 0x253a3ebc5b112ea)) (q (w 0x20bc2d884bb13ea 0x119c453819b0a96 0x230c39883f50fae 0x1a6c21984d509de) (w 0x153449e859f127e 0x27d415b894e908b 0x27dc4228ed306e2 0x229c0cd854b1062)))) (q (q (q (w 0x135421987d708ce 0x24fc34d85b107ea 0x230c23e87310b3e 0x3ec6cc42b789de) (w 0x187c2c985871652 0x253c28384b10a72 0x246c6fe85b10e96 0x282c41889f70b86)) (q (w 0x24fc1b8854b105e 0x229c0cd854d127a 0x250c7398ef908ce 0x10cc27788c3056e) (w 0x1a6c4a6893509aa 0x66e398859f127e 0x350c22887d71df1 0x1a6c1fa87310336))) (q (q (w 0x229c0ce8d588337 0x350c2278453127e 0x1b9c1fa84d50866 0x1bdc0cd869b129a) (w 0x356215bc4ad127a 0x24fc461844f8332 0x1bdc15b84e909de 0x135421984ad127a)) (q (w 0x1a6c4a6819b0dce 0x24403e856c856f 0x42478283d7053a 0x190423d84a9021e) (w 0x24d42358c8d08e2 0x156415b869b07ea 0x1b441582388adb 0x101c2108641129e))))) (q (q (q (q (w 0x24fc23584710c1e 0x21f44fb88370ab2 0x24f437b870310ea 0x24d426a89370ada) (w 0x25240cd86e707ea 0xadc49d869b129a 0x324c10689408843 0x64c684854b127a)) (q (w 0x1b9c26a8433127e 0x1a6c4a689490336 0x10862ac842111c6 0x1084235c4e908a9) (w 0x167e3b08bd08adb 0x13bc398c1991185 0x31740ce88a68faf 0x143c47187d71a86))) (q (q (w 0x356443e88370a86 0x135421986f30e06 0x10840cd86e707ea 0x1a6c4a6856d127e) (w 0x37142f385a68faf 0x24d420e859f0db2 0x1f5c4a786670dfe 0x132c2cf441d8842)) (q (w 0x253c20e8d43108b 0x10841fa89350fae 0x21141df84fc883b 0x20dc2a18507129e) (w 0x342438188e310fa 0x10cc20e893d0dee 0x1b9c1fa893509aa 0x15b449f84210336)))) (q (q (q (w 0x1d5220ec69b129a 0x13bc6a144219cae 0x67446188a708b2 0x1bd46ac83f50332) (w 0x1b9c0cd841d1286 0x1354219869b129a 0x15b4255893e8adb 0x64c2b288e28adb)) (q (w 0x24fc6468d5908f6 0x10cc15b856d0ab2 0x1b9c1fa893509aa 0x1bd40cd869b129a) (w 0x229a15bc41d1286 0x61c098819d0472 0x108c0c688e300da 0x350c6ac8d09080e))) (q (q (w 0x24dc27a84ef127e 0xfd449a84d50866 0x21d44fb82b7127a 0x2534373819b0e06) (w 0x10744a186f50d36 0x1b9c26a844e80db 0x230c4a689430dea 0x13a46938d428473)) (q (w 0x10cc11c893f0abe 0x66c20e869b07ea 0x1a841a6406d80da 0x35640c687610ea6) (w 0x1b44a4846b127e 0x1b9c49a84d50866 0x250c37a869b129a 0x369a036c19b083a)))))) (q (q (q (q (q (w 0xeb4313869104f6 0x25244b48c2d114e 0x13a423588c318c6 0x904300893f09ea) (w 0x282c41b832d0962 0x21cc43e887b13ee 0x1c2c43b870310ea 0xadc49e806d129e)) (q (w 0x66c20e89430dea 0x24dc34d894d0dce 0x1b626a8433128a 0x90c77b419b80b2) (w 0x7d469f894f043a 0x188462c42398976 0x12ac49e42418c3e 0x33aa15bc95f04f7))) (q (q (w 0xebc3628acf10fa 0x107631086e712ca 0xf0a084c1091101 0x1e644a143c38ed6) (w 0x252c37986f5129e 0x32e2211c721017e 0xaa0c8c50f0322 0x113e14581a3015a)) (q (w 0x11ae28781930a91 0x1c8405f85cb1295 0x1b8c16c84a8817f 0x12ee1e7853685b3) (w 0x2eaa29bc6610e8d 0x39446d04559833e 0xbbc4fb8a0b0e4a 0x2d8c43b887510e6)))) (q (q (q (w 0x15b6379870b0e06 0x282c6d0865116dd 0x17840fb45cb905e 0xc6c4a641f78ad6) (w 0x198649e8d4d0dee 0x1acc35c87610d01 0x1d2c0d88c5a8d03 0x44c17046918ed6)) (q (w 0x1a86256893a8d37 0x229c296810f1821 0x6340c9819d11c6 0xad408582de8d8b) (w 0x8546258c428faf 0x1f5c440807d1ad2 0x1dac31f484589aa 0x1354270894d0c7f))) (q (q (w 0x22fe5b2834490d7 0x7b443588c3034e 0xa8c37f8dc5108a 0x6d42bb8940908b) (w 0x3b42f2802310d7 0x5c0348881024a 0x7d44a187971b7e 0x135424c894503e6)) (q (w 0x9443540239276 0x220409280ed01d2 0x3704032807b036e 0x1e7c0118a83042e) (w 0x135449d88090bfe 0x151c6d58d6b0812 0x27c441b84990a92 0x1b4423c87ab107e))))) (q (q (q (q (w 0x21d4439887d08ea 0x24dc3818b7f10fe 0x16437b829f128a 0x40c721893f0286) (w 0x6d43f18e728047 0x9615a847f01da 0x135449d807b1102 0x63402c85471ad6)) (q (w 0x6844718e43127e 0x16c414f8dc1043a 0x86c11c872e81d3 0x16c401288810102) (w 0x2d3a012c54d127a 0x16c401289971e22 0x33d411c40258a9a 0x3be403d8a828473))) (q (q (w 0x24f42d88239132e 0x23fc5a742398a9a 0x9601282391ce6 0x8e603d83951c89) (w 0x1acc6d1866d129d 0x3be430f8593053e 0x1b3440a89fd1286 0x127c284858506fe)) (q (w 0x63437381a111c6 0x153449e86f70b62 0x25d41c98b4e872b 0x13bc6a183951ce6) (w 0x9426a806d09f2 0x9641789f11416 0x34ea036c0811c19 0x3b42464025804a)))) (q (q (q (w 0x13541c9c37108fe 0x22043eb893d004a 0x2fc4a685b100da 0x143c2e580e8804b) (w 0x39cc4ba89f5129e 0x6a449f81a111c6 0x4f477c406d8b62 0x1b4012807b1506)) (q (w 0x68447181a9127e 0x9605f894d0b62 0x161c26a861f13f9 0xb740688371036a) (w 0x253c36d87090a1e 0x4d43b083011ba6 0x220411982b514b6 0x2fc4a681d3039a))) (q (q (w 0x1b60f68b6503e6 0x37f40a886d91c69 0x11fc07681b50876 0x220415a8b6506e2) (w 0xa7c036821f0102 0x7b40fa8e731df2 0x238c0c6802503e6 0x16c40d4893f0342)) (q (w 0x37740fb8294804b 0x174c0fa8949053e 0x9449d8997169e 0x371405d85b10e02) (w 0x33bc4a4406d8dfe 0x2bec381802310fa 0x1424081894d0dce 0x3a649e8d4d0dee)))))))) (q (q (q (q (q (q (w 0x4d6379850f1b0d 0x4220a8c0f3121d 0x6642b64109821e 0x7de2878cc8821f) (w 0x21f441b810f0a8d 0x43e37986e70e06 0x328413289cd0675 0x1fe43f5870b0e8e)) (q (w 0xc06270810e852b 0x43a1cace0f12d1 0x335c02a894d108a 0x3bb223ac9450192) (w 0x230c180894d029e 0x11144a48475034e 0x11d614e89450866 0x25a43b5814f068d))) (q (q (w 0x2b843a1894d041a 0x29b438186bd0dce 0x11ac41788331416 0x12b449d84a308ea) (w 0x24fc28786f30a9a 0x252c6e2829d0956 0x74c1ca4475895e 0x2b843a1820d06f6)) (q (w 0x282c53687030d7a 0x1bcc2a6882f1066 0x25221cac4af1296 0x11ac0fb8445108a) (w 0x29b4604894c8bcb 0x17941cac833072a 0x24ec08581131102 0x3714379854d095a)))) (q (q (q (w 0x24fc28784af1296 0x299c05c47018956 0x12a423a805b0852 0x12bc6e2847b0e02) (w 0x3634092405b91c6 0x20ec54c87ab06fe 0x229c6658071088e 0x238c287819300b6)) (q (w 0x1534256893b08f6 0x12bc4a584ab127e 0xf6421487e088eb 0x7d415982b5073e) (w 0x1c061708be305ba 0x371423a85650222 0x11d625784ad08f6 0x238c02d850f0379))) (q (q (w 0x11ec254837f0e02 0x24fc2a684ad1276 0x12bc4a58dc50956 0x229c1ca8cca837b) (w 0x2204471805b0a1e 0x6f408581130222 0x24ec6e28121023e 0x24fc379854d095a)) (q (w 0x16e257894b0956 0x6240c280af0579 0x66447188c3023f 0x11d2090c18d0326) (w 0x1dac50c405b80b6 0x25a41e18683037b 0x1d0c4a6820d0ca2 0x1b9c3748ae11b8a))))) (q (q (q (q (w 0x282c53687030d7a 0x1bcc2a6882f1066 0x16c27f84af1296 0x19440de8968857b) (w 0x250c4a68743075a 0x53c06a8738837b 0x3562f986370ed6 0x212c06a8969198d)) (q (w 0x8344a181bd1132 0x1b9c3748ae1129a 0x1bcc2a686bd0d7e 0x332c453829d0942) (w 0x24fc02d84ff057a 0x3714256893b0956 0x22fa06ac4af1296 0xc0446181a714ce))) (q (q (w 0x238a0a7c29d128a 0x2a740f9864b0bca 0x53c4a68a6705c2 0x252c66588a71b8a) (w 0x6f60488880829f 0x2540bb828f16c9 0x37820bbc1a302a2 0x2d940b2428f8dce)) (q (w 0x53a0b2c28b17ee 0x16c27f84a1057a 0x252c49d893f0a9a 0x16e25784ad0956) (w 0x14b40b483270ab1 0x1b140a8805b129e 0x64c471805b129e 0x53e0c684ab127e)))) (q (q (q (w 0x25404881090241 0x64c471852d029e 0x16c4a784ab127e 0x67445381991186) (w 0x33b2090c4ab127e 0x13fc2928c5f15c2 0x6c44a48bf31d6e 0x1d6c49d84230e6e)) (q (w 0x253405f8715144a 0x16402d894f09c2 0x53e46184d50242 0x244a0d8c37b1885) (w 0x1a2c621886506c6 0x19440d889410c42 0x111408588810eaa 0x15343a887611292))) (q (q (w 0x16c4a78c07129a 0x24ec255893f00b2 0x59a15ec151095a 0x244c253888b1d36) (w 0x25042a686210222 0xe560a888810362 0xe544a48761197d 0x253402c8881006e)) (q (w 0x350c38e8709180e 0xd8c02d894f0e36 0x42c0a882bd1886 0x2b3c62983b2857b) (w 0x15fc37a870310fa 0x101c1cc88091286 0x1642a68945126e 0x1c6c53c439586fe)))))) (w 0x1b9c06683951a86 0x24ec02c8c07129a 0xaf42548151095a 0x33623d805b129e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,139103724535895),(17,22015875709421561452514455247523218167406858067985),(18,33400504646297066942905123113393356817),(20,1376296),(21,515044718533180521813973803150),(33,1324083581899038729),(34,16979533911),(36,7261830582517546880698291272876055),(37,65803925514002631188525785215066701853),(44,12080578612),(45,118209580621876),(54,54407602441381716334903313),(69,7674638256168252801037),(70,14315015698960621871108),(71,5192928283823850728881679848865844),(77,66498484023084433015996549),(80,107598678099293235598630948),(81,14942214005765513011206),(82,1139537711398051893),(91,8486515682787122143284),(94,1153061707239014572),(95,139101711269940),(102,302207299956900639470573904794661954355252),(103,12618104422856517148694),(106,968372884454940724),(109,118207835963539),(111,2072801),(113,12618144968447303016470),(116,291311617142344458095100313661471115698193),(117,465525886210949823445525536671426889138180),(120,846776247090651269),(124,63306876910825187903366614014541570121),(132,7932910687049342812212),(135,2576175541247500710423878523650100),(139,1008928926440464542),(140,7140220300586809600402774811000855),(142,1148550410560331933),(143,4503200065954264826189011028680756),(144,990910127601516577),(154,314473344264683517546634403869),(155,8080475631340185878675),(156,1139513522008613011),(158,127558852354184),(160,17047003262),(167,7932910685396451172404),(168,810734254589788212),(172,314473646569853338256736239648),(176,990907379897000083),(177,66497856896837421320347796),(178,66497450946870059881078924),(182,16712081637),(186,586837986777181534616590286980),(187,328069258404812341132450325923725977894964),(192,122607224676495),(200,314473344043282056266748518429),(205,121510062096436),(215,13245334269153927553118),(216,1031445275376517253),(217,71939609514109586975727761),(218,1031445275041407124),(220,2535603289261842429467073706270749),(221,107598382910851808959569961),(222,54407454817902727313539124),(225,10773132750418941878276),(226,10773348923201055662084),(227,1843241),(234,140752589291679),(236,8707908163811694452869),(240,138554573168781),(244,8376892688969767052955846304923657),(245,1324083581899038726),(248,126456387977384),(251,1585336894333091871),(257,7727890247903576009709022910128169),(258,140753663131827),(259,9150431836805820104824),(260,11678351510),(262,8523427204578061262900),(272,1532070),(273,140204712960173),(274,1769972931565568044),(277,8707894637619850805385),(279,140203706294494),(280,108205022599515166275854406),(281,12483674284),(284,8449545648294411444359),(286,107598678058756990325727277),(288,497706303690343684802087854132),(303,108203214755541699262930991),(307,140754468831389),(309,8117513258868225253510),(313,131402243891334),(316,467979722856854997704817434656),(317,123707138424884),(321,4685981958111276752969),(323,7748791630851748451635522859499567),(324,1044961022799651021),(327,14020097521899533074492),(330,4259615217133325877717004401635241367171473438),(333,72845197002109745213046920),(347,8486515693785795059764),(350,4503239690615246288039891761676340),(364,999917328065257639),(373,66799645494767073151221893),(377,945882304302671851153596465182),(378,1270082716897075218),(382,9372081020809457844379),(384,2576175541247500710423878523322397),(386,14905446626656480772125),(389,3969998171224803875597914686909062012364570628),(393,140748227059857),(397,309521584181288440345229762577),(398,139650594676862),(399,76473782494107422701117597),(406,3481969),(407,77380144830940816575373488),(408,13208364209366677250121),(409,9371761233342493351976),(423,108203399286036679835312166),(424,80273342496835),(426,107598678076773038303551493),(427,1540295950055694403),(428,1459221260285812740),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(436,1459208065542299652),(437,1459221259950268420),(438,990907380501389460),(442,8560320698774204096645),(446,1026932878649892996),(449,108203214796074095909396553),(451,15503376429),(455,65970200685651656059639037635917889608),(456,262474119257666047147497807878),(457,1031445274437066899),(462,963883583378350214),(463,1035941177416278150),(464,1035937878813892742),(465,1035945575865442438),(470,14093884496544566927454),(472,124825649627337670324174870),(476,1139532215585505332),(477,124826276857169123925016614),(478,1139532766213562525),(479,1148550411030093981),(481,139104396026033),(485,11812470845),(486,15053020595190753755202),(488,112709740839044),(490,10671595667),(491,113809252466820),(493,80273342496881),(494,120406322233476),(495,12987016787982040137801),(496,15503556758),(498,1085495064887869604),(505,15237582613719651172374),(509,8892371100950639263949),(510,136354475982921),(522,68629144009654251201440942259461283910),(524,140753663131817),(525,15237582624165011775561),(526,2535600816101957646808085500051524),(528,631424986754742959873381884058),(530,122608969900183),(534,140204713058535),(541,1031448572972048548),(545,1153024871183392913),(550,2271892346101135253292025345753104),(551,62871669742819338093822097),(554,8892344073304956895284),(564,62871558931741709610090631),(565,1585336894332993567),(566,14093884496543895789647),(568,1080987069898621072),(569,1144037465621446814),(576,4361203391989789400602839052197981),(577,108205022599515166208704582),(584,614090803816416130059610947782),(585,886403455692537632955101274185),(586,272378244514564324466885181462),(588,1540282755446259734),(591,1540284404713701407),(594,567044850418962585529831628948),(600,14020097521899533074524),(601,1035925232349929606),(605,1144037465621373086),(610,115465033918161135642271766),(611,15495837029652341907482),(615,12987070831176628936736),(617,1153061709118447835),(627,307041169708493860410606764060),(629,8781690636507039613100),(652,2555846082063747991168796903096350),(653,1153047960390795325),(655,9408956494009484279928),(666,13208440776058035019846),(667,7748786679091591310113873104453710),(668,14093884498193632993367),(674,72846525433422369961312392),(678,968372884052189236),(679,115457101795695841719476255),(682,8486484173537817460935),(683,13872496543863466156105),(685,1012738319093439253098075930628),(686,13208413748962578186278),(690,999917328870719647),(694,21104030033902548208159950930908184604),(697,16712081577),(703,1787969188669833225),(704,1711436585126035516),(706,4353868501142683140127),(714,14020088509751603503195),(718,125906229469332),(719,1148555360108077278),(721,4686035998005518393373),(726,8560329674633686073476),(732,1031448572972048517),(733,1080990367828877417),(741,874055793956173062789131083870),(746,1117018059497611305),(750,7708162438157791778243480163901510),(753,77380144830927622167199917),(756,277332120402588641210264829996),(762,810734800855269409),(765,8265145769249180598430),(768,12987079838376689066064),(772,1139536063473451095),(774,1540298698364862486),(775,106390158108042179981795401),(778,1720444884563615838),(779,1585335794821480477),(780,945889557857643590370040889423),(781,38387564200849228427763744),(782,315820256148460409418912161102249963167880),(785,124830114018639879542071318),(792,13429734148748914294828),(793,1153061709319471277),(794,307042076882518952194490089516),(799,139104395952302),(800,1135030266232430748),(802,2341928568337607267378997527106624151769555512739267821612),(804,1135039063399366828),(805,103365435711633),(806,1135039063399170220),(807,1135037413527748780),(813,111225344864161882049978405),(815,314470321470415540720478142508),(816,4340881350169443610622839100776465),(817,13503584177088541343790),(818,311994441502579288907440308268),(821,8892375605650314879142),(828,5172628533689108663350128387793016),(829,1144046262788341966),(830,1080995317645164718),(831,513166913346809106055698241195081309110301),(832,596758434119235748101247860910),(838,99517480640660),(840,140204713058526),(844,141574580437472461531079393268395602673696),(845,14429765767),(846,140203907686577),(848,118209580171316),(850,10330415389651731922952),(852,792726454156722311),(855,77380144848956864553672879),(867,14093884491595489370191),(868,1540282755446104086),(875,126035018231867610875183154),(885,33435841958856862548429836807236202815307750424646),(898,344402645052006101649902050195227441266717),(904,12101532542244949114885),(911,1144052860663316666),(913,70126220951341722898866310),(917,1062975419631083684),(918,3481959),(920,810733701343641633),(927,77380144830928721678827695),(932,14093884489946221633567),(933,140203907596460),(940,15053034108739421585474),(948,1080995317645107374),(955,314474553190431071833931874336),(956,114852565098911131977089069),(957,1769950938648330244),(958,1787965337157812228),(959,140750106255527),(960,1751958533056086060),(961,1823994134176776196),(962,1842008532686258180),(963,99516138307731),(964,14352044320389790793794),(965,70125261608051102956265608),(966,3547445),(967,14020088513050473963612),(968,32038674249289998237229062),(969,3252489),(970,3350793),(971,1540287703718486023),(972,140204712976604),(973,515045625670267095502954946705),(974,99136086636478846428848196),(976,124826276857169123925016663),(979,2892057),(981,3547417),(983,3350811),(985,2892061),(986,3547421),(987,3547423),(989,3252517),(990,3350821),(992,3252519),(993,32038674262801896899411984),(994,3350823),(995,1044928033289543813),(996,14499618272979467206722),(997,14794766178158820032578),(998,1783483730447679532),(999,1819512527466643500),(1000,1842030525603495980),(1002,140204511797470),(1003,14429765779),(1004,38387564200843729929895953),(1006,3416373),(1007,4685981958111478079561),(1009,15503605929),(1012,131957302001805),(1014,7748506937589557275769059312255070),(1015,3252549),(1017,3252551),(1018,2990405),(1020,14942340130748496445506),(1023,12138466567739165966416),(1024,3481929),(1025,108505261742988124907249672),(1026,1148545463832322223),(1027,124826092304153396034289690),(1028,14610298737421724516418),(1029,126035128804232467466305562),(1030,80273342496875),(1031,756685010740740136),(1032,1026900988382969956),(1033,9408771818932743168154),(1036,3449175),(1038,3514711),(1040,900800198816596040),(1041,1134987379439861884),(1042,1143994578694602878),(1044,626473226597592412882832957588),(1045,140203706269883),(1046,1080944183911415920),(1051,3514721),(1052,13577312605488242360365),(1055,3416421),(1056,3449189),(1057,11946811527),(1059,124825428261900238379884582),(1061,3449191),(1062,12618036868861838041110),(1064,16980582632),(1065,7261949424761318277198635013365830),(1069,963850593599782998),(1075,279807698323500492044639010848),(1076,9408884439714182652111),(1079,1035908187637710950),(1080,1008886589873487968),(1083,4686036011203080978492),(1084,1153061709185532064),(1088,810728206269186100),(1089,657604719426961424),(1091,8117414157133750182035),(1092,77380587593332633129156776),(1097,14130714927699797540944),(1098,36574286151890077655572502),(1106,2576145825548512370900123770863624),(1108,1026930677478531177),(1113,38388007003775089955758153),(1119,96768701497501),(1123,1117012568181407864),(1130,14020088509751603200059),(1135,279805884528888644087987830792),(1138,711649014467035166),(1145,88521222914078),(1150,2515281262251981717995589676318748),(1151,8523422693281852891271),(1152,8301971678658546483336),(1153,14020088513050473963580),(1154,14020097521897922011165),(1155,138003474841748),(1156,16644374581),(1157,114861087508177387602190381),(1158,37783433336941040001228877),(1160,13023964332520066842716),(1162,140203907260576),(1163,9298185900393027739715),(1164,1540295950055694355),(1166,12101573076290862874641),(1167,1044962122311188649),(1171,9371981909726180876393),(1173,876630),(1174,6899802946929463312526),(1187,77077913376036608451936413),(1193,77380587633869427754893516),(1195,9150490359409638965264),(1197,1031423831812767891),(1199,8486403092793753395252),(1201,77380661380311127124476073),(1202,2353026940507877404997256078737476),(1203,8052963399303364416785811996065796),(1204,8855473082259450224692),(1206,99517749076101),(1208,963868187396595861),(1210,8855464075059792781364),(1212,1080990369707925609),(1218,170158797678754987868579696304014959689772),(1227,8486403092796035375156),(1235,1044962122311188615),(1242,13577312604388730724423),(1248,14093884494344268242975),(1254,14093884494344268259387),(1257,9335137994714801275044),(1259,15237506058024617959431),(1266,12618036868861838114889),(1267,12618036870511105556559),(1268,1482902),(1269,14093884498194169839678),(1270,7748727257969557979356344775041111),(1271,2353039321721917269672125079879748),(1272,3383639),(1273,60450460408816211336028227),(1275,3416445),(1276,3121505),(1277,309521886338974382107604516944),(1278,309521886338974382107604516896),(1279,37783433323428041827393568),(1280,131401304367238),(1281,1071984270166614182),(1282,14093884498193834369086),(1283,544759509646406076895413289100),(1284,1153061709319864540),(1285,3383679),(1286,3137917),(1287,8560320698771720708229),(1288,2576175539736601708340871393149008),(1289,119858781192347),(1290,1148557009912430812),(1293,141303955292256),(1294,108203214782563847118823494),(1297,3137913),(1298,140204712886460),(1299,1116981226327769118),(1300,141303955308668),(1301,12618126954048994861126),(1302,140204712886453),(1303,139104395632809),(1304,7464498730753579028238997021065296),(1305,1724931989905735712),(1306,9408852908468268695711),(1307,141295700902008),(1308,279805582297411222430007156758),(1309,8707894651363880632489),(1310,304562569583731467240044281888),(1311,1044961019779252357),(1312,1728678),(1314,2535603293493525574025291447631910),(1315,12483698857),(1317,9445872508951536042172),(1318,1855536379099480096),(1319,262470492037476332793191841836),(1320,118209446748295),(1321,12617949331),(1322,13355892871),(1323,11342626951),(1324,1228947),(1326,139654620700759),(1327,9445872497403912134830),(1328,12617949332),(1329,1116972980930379896),(1330,107602515179684354985713700),(1331,11745435798),(1332,120959433859220),(1333,1153060605445120093),(1334,3449209),(1335,3383655),(1336,107599010140684363347304516),(1337,9335052421375286984858),(1338,309521583664748079435978604576),(1339,1144045712428294318),(1342,8227819876156455968841),(1343,1148541610709139598),(1344,703187724824897537175839735820),(1345,1085478022457639048),(1346,140752589676720),(1347,4523492377869821477881241731743884),(1348,137454121795771),(1349,1044961022799585444),(1350,2271904730338006202848682145497134),(1351,74960817064825511073480744),(1352,127005539688583),(1353,3449161),(1355,257520848017045989606123896840),(1356,257520848090832965900962103304),(1358,16980091054),(1360,76171182117838041390874820),(1361,76171182140357687318487176),(1362,108203214782563847118569495),(1363,139100905971886),(1364,15385147574505182036028),(1365,309521886338924840862301519904),(1366,309521886338924839761984585760),(1367,11990861078954968186946),(1368,63145550647122476797166260155119534116),(1369,12148048020),(1370,111225344864159682825822285),(1372,9335097462319832735945),(1373,3121495),(1374,11544109206),(1375,37363872916020383205422857533858124810202204454941),(1376,309520072655047512638869700640),(1377,292183169190877664491053039648),(1378,12987016787981905764384),(1379,140204444090528),(1380,1544788004811014176),(1381,140204578291884),(1383,3514697),(1384,140749300818077),(1385,12987016787982039646225),(1386,14020088513050473570349),(1388,67101803230256677629698198),(1389,14020376745076497219676),(1390,8892402627796626964589),(1391,114852565098911131373248581),(1392,125356406153333),(1393,12617949348),(1395,1843368),(1396,1040433780048076967),(1398,292183169190877666690411528214),(1399,99136086609449551411879944),(1400,12101573072442572193833),(1401,257520848017045989605989679112),(1402,14020088509751603462227),(1403,279805582297442758076450619465),(1405,37783285731457754636484630),(1406,136905372377248),(1407,1117002668415320073),(1408,9150346260715983110264),(1409,279807395833728110513388732462),(1410,103366241173637),(1411,309520072839514945129158246432),(1412,99517749108884),(1413,257515709381291294091685036040),(1414,900799097895395409),(1416,14093884498193834369118),(1417,1482775),(1418,103365905473681),(1419,137451571470490),(1420,38386973855493775927328800),(1421,140754603188462),(1422,1117010915222388856),(1423,12685058222),(1425,1044961022799282309),(1426,12618577314011262107670),(1427,7674638256168252850185),(1428,29319919505397767626555414),(1429,314474553079800153585719427120),(1430,900806792731754519),(1431,8560329672984687091847),(1433,16779067539),(1434,37363895547520873333259524109595395623388837290013),(1435,9445872508951535886524),(1436,9445818464106941358256),(1438,12618144960200697258015),(1439,108203214782563847118676038),(1440,1585320401323032605),(1441,140749636362385),(1442,99136086640974748803276808),(1443,1720444884026613847),(1444,12617949317),(1445,1482918),(1446,1080990367828746281),(1447,8412616116501197168692),(1448,1121523316177813670),(1449,117658348609669),(1450,77077544414117043620905126),(1451,77380661420845718566076560),(1453,13171538285660035973180),(1454,140753662902429),(1455,1261090910939283464),(1456,140204511600855),(1457,4686036011203080994878),(1458,12685000861),(1459,272378244514514778272773226518),(1460,1458199),(1461,13872496543863466139689),(1462,886403456061535570322036416582),(1464,1153061708514443436),(1465,1035937876733272169),(1466,13356122247),(1468,1540282755446259751),(1469,15503605935),(1471,36574286156393677283016726),(1472,140203907670185),(1473,314474553374993101358885568606),(1474,9224218816401005338781),(1475,4462669911486872354917104068214924),(1476,123707138310196),(1477,1067478469435760787),(1478,1035937873579024425),(1479,125908712800453),(1480,8855401035659521876039),(1481,1044962122310688903),(1482,124807187701924),(1484,124806717800596),(1485,98967322140813),(1486,77380661294707545067479190),(1487,1067447680156934276),(1488,2576175539736601708340870654853168),(1489,140753663074464),(1490,1080989266169765993),(1491,127005539614855),(1492,886400735498763035596462563366),(1494,5030552625516973389041000359534712),(1495,12987016787982039638033),(1496,29319661214948090383171606),(1497,140754603163759),(1498,16040476847),(1499,1153061709319389359),(1500,125906229543045),(1501,108203214782563847118823462),(1502,1228839),(1503,2251609936497299083896645445173292),(1504,140204511576175),(1505,999895335282401430),(1506,140749233717398),(1507,5192923328738667914020240177209492),(1508,13208332683068834390054),(1509,810733704968315012),(1510,140203907727537),(1511,1135011022027219100),(1513,140754603065510),(1515,16644472873),(1516,9445818459705002229920),(1517,1130533264211607716),(1518,1153061707238981804),(1520,14093884498192089202719),(1521,11342700679),(1522,70126147096801536703266948),(1523,257520848090801439051752808456),(1524,140754468946077),(1525,126035128867289459990429732),(1527,17181352105),(1528,1080994217999442085),(1530,77380587534779238151790760),(1531,12483698833),(1532,123314603042287727034376258),(1534,1153061708313141407),(1535,314474553264218049228617269280),(1536,14429864095),(1537,14429888671),(1538,1117010917235556382),(1539,17114833053),(1541,77078171589914098054824056),(1542,500914421643819640010504582637496452988972),(1543,62871780364728738858016908),(1545,262470492037476336092465086468),(1546,2535603292888472296343973581291549),(1547,62871559003799854209179781),(1548,17114833118),(1549,37783433390982036237754397),(1550,539803519761609985081052635269),(1552,16712081639),(1553,1153061708514320543),(1554,76170738873498934113280067),(1555,14020097521898996146236),(1556,32947139568993738032529436),(1557,14020088509750529458235),(1558,14020088509750529450013),(1559,14093884496544902029359),(1560,14093884494344268161071),(1561,140204713017532),(1562,1148550408748531872),(1563,140203907596469),(1564,108203214755541699464142895),(1565,1022646675664506670913795317830),(1566,16980025492),(1567,13429734148748914237484),(1568,1153061708514517214),(1569,120960709066900),(1570,12101532530700077023273),(1571,945892580172179116144766607392),(1572,139104932995241),(1573,108312969494662),(1574,12101532540045925842961),(1575,1540287703248609299),(1576,139651466641528),(1577,120960708673605),(1578,9297974246605583335548),(1579,132506252026015),(1583,626469297182814283415147675804),(1584,1085495069049110703),(1586,257520848090832965900827885576),(1587,140203706310878),(1589,1482909),(1590,1139547059999326328),(1591,140754200436905),(1592,62870636590030026458628232),(1593,17181311037),(1594,9150670547930928717944),(1595,1130528863346401448),(1597,140748831056017),(1598,8302030248547540434996),(1599,314474553190431071832119705631),(1600,77380587593330983257538729),(1601,119688342092277903713206338),(1602,1148557009911857311),(1603,103365905473693),(1604,136354877857879),(1605,111225787599528250737033264),(1608,16174760113),(1609,13023964332520402362460),(1611,99515802632220),(1613,1144052860663341242),(1614,314473646569911886701293961248),(1615,314473646385412920766806851616),(1616,14093884498194169970782),(1617,66498484090639526938181777),(1618,108207678930658481849253958),(1619,8276094665860639745236720700375072),(1620,107599010100150317097787465),(1621,6567504816533865685065),(1622,3992146471252161624255490651304732565120294978),(1623,38387453493361538668937248),(1624,7674638256168252850309),(1625,12986944721041146249247),(1626,11946811561),(1627,1585329197751713809),(1629,108202919607636519910301769),(1630,20771580998661322183949483926203129878),(1633,905331838540906661),(1634,37783433390988083753369629),(1637,1585320401457192977),(1638,1359895),(1639,140749166608541),(1640,77380661420845722727202990),(1641,999887088878043159),(1642,9445872513900143747292),(1643,16980517024),(1644,17114833056),(1645,140203907670193),(1647,292183169190877664491052728342),(1649,299617157098853710880727236640),(1650,1044937379474096264),(1651,1008905832266203164),(1652,17114833134),(1653,13872514559911377379401),(1654,299617157098894243277373513760),(1656,279807698175895011507852148768),(1657,16845684886),(1659,140204713132254),(1661,2535588436701712375976671587041316),(1662,304568916554973918433837842454),(1663,20771581045703950444968154482511970326),(1664,69218419579299602711494788),(1665,8412530547011919970436),(1666,896311993962717318),(1667,9335178527112722612397),(1672,1842020080779714564),(1673,8892375604550803300525),(1674,309521885637935054162340839456),(1675,140754200436967),(1676,314474552969101674194794111049),(1677,140754200436965),(1678,140204444623077),(1679,14093884498192559169598),(1681,140752589275293),(1682,13208670454141338443849),(1684,1482887),(1686,62870636553997930703454343),(1687,963857191810539654),(1688,140754603008175),(1689,77380661380308926490812592),(1691,17114800360),(1692,12618144960200965808201),(1693,1585320401323089951),(1694,15503532182),(1697,981897982156111924),(1698,13503584177088541343783),(1699,38387896287281850679427103),(1701,9408843898519966613556),(1702,1139528365549494324),(1703,11141374087),(1704,2056342),(1705,8523301078498788278405),(1706,309519165702428384634584989728),(1707,125906632220841),(1708,299617157098853710880593018912),(1709,1376377),(1710,1261083214357905428),(1711,7261830582517546880699940540317702),(1712,127008962560169),(1713,12148048029),(1714,314474553264276597673174990880),(1715,126036604642849102045700197),(1716,792726454291046533),(1717,12986944728737324982289),(1718,131957436235919),(1719,140754334113952),(1720,12027736547755672788998),(1721,12618036865013211799574),(1723,812186592599971416576866459718),(1724,139104395690160),(1726,9408979025202901729454),(1727,12148088965),(1728,6493907013966452818001),(1729,1153044111965806743),(1730,140204444623017),(1732,1144031963700273247),(1733,12987070831176628568093),(1735,309519165702428384634585186336),(1737,2576175539736601690325922993635408),(1738,15503605895),(1739,1080973868241920017),(1740,1859734),(1742,13577312602188096593959),(1743,314473646385412920766806753312),(1744,14093884498194371297374),(1745,14094852773213029195807),(1746,1540295949854367775),(1747,2576128491667288936085707345477676),(1748,124809335308436),(1749,1585320401457225760),(1750,1044931881915711623),(1751,266401423530833523479219857332663364526229284976967724),(1754,15503630505),(1755,8892402627796626940069),(1756,111225344864159682557190192),(1757,14093884489946423287870),(1759,262474421489161483201370275844),(1761,1153060608667254963),(1762,16644473000),(1763,139653412757623),(1765,262472305979671133941301526556),(1766,933445177517486532621052477519),(1767,119687567288493311217205314),(1769,124807187751066),(1770,1540300897388216351),(1771,8707894634869595381927),(1772,279808000370424893023302664236),(1773,1035941177416278159),(1775,88521356574736),(1777,14020088509751603191861),(1778,140754200338601),(1779,279805582297442755326731616278),(1780,141304357847136),(1781,309519165997544756919495245870),(1782,140204511797486),(1783,126455985324200),(1784,126455783997608),(1787,8412471989218493407262),(1788,103915996913831),(1789,1085493419445690537),(1790,1085493417432424617),(1791,99135754491495030974504967),(1792,140754602934422),(1793,783719254566609051),(1794,140202833420445),(1795,140754468282528),(1796,77380587593334830743019709),(1797,111225344864159681416372293),(1800,107598678058758090038738980),(1801,1085478022457639057),(1802,107599010140684363212816420),(1803,53199193144132843315757192),(1804,125906699329705),(1805,12101532537847171063878),(1806,1139533865859792992),(1807,2150170653798176453410861072367660),(1809,71637415024765417651994760),(1812,108203546837467422882717769),(1813,5192928280801130306443337251602566),(1814,107603142224867673034735652),(1815,13356023943),(1816,1008905832266432608),(1817,1022588647557220072839063461958),(1820,1031434827734524040),(1821,1085478022457393287),(1822,123156577591392),(1823,1008893737839919200),(1825,16175079581),(1826,8449545644995675234440),(1828,1116980128896811128),(1829,76775645027646455489609894),(1830,5111761501465224958596606862622853),(1831,279807698175895012607363776544),(1833,12685058217),(1837,9150598490336890331256),(1838,114852565098911132782657613),(1839,9408956492908697215096),(1840,614081130122143145027645145104),(1841,7674638255618497036428),(1842,9150337241971252297848),(1843,38387564205347329960124424),(1845,9445872502353861918877),(1846,103365905457297),(1847,34155954870289456265691158),(1848,1157562008867946598),(1849,8486529193585601749044),(1851,77078171670992086292332664),(1852,1085493418036633764),(1854,314470019275912684101796749334),(1855,631424986754742959873381884054),(1856,1062975419631083653),(1857,140754603188319),(1859,309520979644560129890420490272),(1860,107600485893726007131431013),(1861,1134994527406293116),(1862,1040457419346706568),(1863,881448370804924729788666912789),(1864,8276094662233603991441753449431069),(1866,1585329197751697425),(1867,11879653542),(1870,1071983718196207782),(1871,99135754459968184181366789),(1872,14093884491596093415511),(1873,32702415033070910310111986987623380248706257633324),(1874,3657466509564589099473720602013188220797894722),(1875,1842008535035191302),(1877,1139547060065779832),(1878,15369412777),(1879,8560194570494699405457),(1880,1693419988264484965),(1881,140750106124445),(1882,140204712886429),(1883,140754603188431),(1884,1376309),(1885,140754468200593),(1886,1153047961061965992),(1887,16040452246),(1888,1080995317645164711),(1890,1076487318427615404),(1891,1359923),(1892,851279296895164548),(1893,9150666049822886010953),(1894,1116972980930379817),(1895,8412724196295184293984),(1896,12148129940),(1898,1044962122512343215),(1899,63475837468670134038831197),(1904,9445881522748598829230),(1905,77380587633869427754893521),(1907,114852565098913881561800796),(1908,140203907162272),(1909,12987079847173117173777),(1910,139104395690153),(1914,1035953272043544681),(1915,1148545463831855273),(1916,8855473082259047522356),(1917,77380587588826833874542796),(1919,8117414157133615865989),(1920,8191286701821508370577),(1921,127008962584740),(1923,75264155684703896891367575),(1924,71637415128336662732808358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25242228c530839 0x1c6c1cf859f072b 0x301c4a6854d07b2 0x24fc02c805b129e) (w 0xdfc256893b0956 0x10760a881b11282 0x15d434982370385 0x198c222862115e2)) (q (w 0xcb450e855d04c2 0x21ec41f8a6f159e 0x1c0c43a887310fa 0x1ee442e86f50ad2) (w 0xe643c487f91286 0x250420e8d43080e 0x33444080170362 0x54415e84a906fe))) (q (q (w 0x153423d8945126e 0x253c603894d0dce 0x12ac49f805900b6 0x1a6a066c4ad1276) (w 0x18608984a900c2 0x182066c47b019a 0x1d84620406188f6 0x8344a08395046f)) (q (w 0x16c4a7837f073e 0x12ac49f80590a9a 0x101215ec3cf1276 0x1d2c32481a708e2) (w 0xde40d8809b140e 0x159408588810132 0x1840a882bd0952 0x11ec25680cd07a6)))) (q (q (q (w 0x16c4a78c07129a 0x2c50340618956 0x32c02781510112 0x2541518ee9018e) (w 0x332c21988a7034e 0x21f44a488370a92 0x2534373870319da 0x13e1d28059180e)) (q (w 0x1bfc2508d3d1b89 0x149402786f51286 0x24fc27f852d1a96 0x253c2a681210956) (w 0x184350805900b6 0x301c4a684dd09ae 0x253c255893f029e 0x31f2027c4d500b6))) (q (q (w 0x1bbc60a406189d2 0xb6a044c70b09c2 0x26e3aa80998dba 0x1c0a066c40910a5) (w 0x1174234414f8dee 0x67c4968bf6857b 0xde607288ca833f 0x17744c24395927a)) (q (w 0x1b9c37b84b1051e 0x21cc4f8887513ee 0x30fc3fa83588813 0x8fe013823f0ae2) (w 0x1c0a20ec5911959 0x1bb42ca44238b9a 0x11a600e836888bb 0x126424b86d10091))))) (q (q (q (q (w 0x1df2024ca6f13e2 0x269a07ec0fd0202 0x7ec1714101872e 0x1b9417d8a5288eb) (w 0x129e156856b08fe 0x162412880ef05a9 0x15ac0fd823303ae 0xb7a0fdc4a7055a)) (q (w 0xb7e0fd82ad01a2 0x75c2c4825105a9 0x2ae438b801285ab 0x156464d826a8ab3) (w 0x42c06c839d0dca 0xb54119880508ea 0x16ac2d4842705be 0x15ac00784a703f6))) (q (q (w 0x17c17140d9855a 0xab42d2839d03f7 0x2c8c1ad426b8cd2 0x1c1c76642d58b16) (w 0x109e40782df8d2a 0x7f416a81db1ac2 0x15ac06c826b0b56 0x7f416a8c4b0b0e)) (q (w 0x3642b5826b0b56 0xd740ed82d484d7 0x15ac2d485a703fa 0xf6c416447581b2) (w 0x156616a81db094f 0x15640fe81fb0b55 0x7ee06c82ad0ad6 0xdc42d684270b0d)))) (q (q (q (w 0x7ec135810106ea 0x40606c856b08ea 0xd742c382df0b4d 0x7440ed8c4b101e) (w 0x15ac06c82d50ab2 0x7ee1cd89a681b3 0x3662b5810101b2 0x40606c85a11695)) (q (w 0xbec1198bb509d5 0x4041568a531612 0x4062b58b3301de 0x129a135c2e913b1) (w 0x176c1568bb91b2a 0x2e9a06cc10101b2 0x3646e241018226 0x129c0fe8b511ac2))) (q (q (w 0xb7e5c7858685ab 0x129c16a81fd1c5d 0xdd61778c2885ab 0xe6e1e783d30a61) (w 0x76c16882b107b5 0xe9c518442785ae 0x1b442b3849d06fe 0x21d441f85790aea)) (q (w 0x21ec196887313e2 0x15746a28a1c874f 0x36447744758dea 0x1b2c652875489d7) (w 0xd9c1d745318e12 0x1fe420d840d0c62 0x37fc3be45598c26 0x11e45278559081a)))))) (q (q (q (q (q (w 0x328424c849708ee 0x1f443e68da710aa 0x156650589f10f9e 0x157668f82651941) (w 0x13a627484f1118d 0x3ada2c4c131030d 0x1d8461145958eb6 0x13ce2798e1c8b43)) (q (w 0x5421d0c05f0741 0x3dc51f415181ea 0x134e38d84d28b4b 0xcba2d6c6ef1bc5) (w 0x1d7c700432f8be2 0x17763b58b368bb7 0x18d22f2c5c71d61 0x16f424946318c22))) (q (q (w 0x18d63748b6a8927 0x17a21bac61106e9 0x197473e45e98c26 0x19263b58e088c23) (w 0x332334c76b1111 0xe045d840cd8dfa 0x5960d381648d2b 0x229235fc35712cd)) (q (w 0xf9c47e46c58b7a 0x1cbe3778c1a8e03 0x27b207cc5b701f1 0x171c33f47398dfa) (w 0x7a603981e88cff 0xa52185c3570615 0x16d447642958c2a 0xad43f1435791de)))) (q (q (q (w 0xa7c78486b88c2b 0x2d3c4ba84650ee6 0x3282232cae70b62 0x2ba41f246598cb2) (w 0x15ac68981d11aae 0x4de15a813687cb 0x1e6a39cc5110e71 0x3425342a18542)) (q (w 0x2afc27284b08e87 0xf3438586e71bd6 0x1ca2272c789104e 0x1e3a3cdc70d0982) (w 0x10342f4479f8e16 0x150c32f82650d0e 0xaf22f4cb631b42 0x104c6d042bd812a))) (q (q (w 0xfac72e47b98822 0x10342058da08f9f 0x10366d4858a8817 0x8ca3e8c1d306f6) (w 0x366453387e19bf6 0x1b8415987e08feb 0xb7415987f48fc3 0x203e14e8eae900b)) (q (w 0x112c0ca850919c5 0xd641d948158dee 0x1c445c4359876a 0x355c5238216904f) (w 0x74c10f482d83a2 0x1e2e1b7878a908b 0x108638d81330841 0x9145ab8d6f0549))))) (q (q (q (q (w 0x1d42122c34d0692 0x262a152c71b0a4e 0x3792429c9c70fbe 0x100406348558ebe) (w 0x219617489328803 0x21ae1b78e230b0d 0x126a35fc6bf0f99 0x1aee36086bb0a0e)) (q (w 0xb4c18181b719f5 0x18ca3e6c62105a2 0x2fe426746338652 0x329c2828501079a) (w 0x94c201864e899f 0x18b411e828e90f7 0x15b2444c9f7107e 0x131c2a38877028a))) (q (q (w 0x21f441b8a6d09ae 0x141c2ae41458a0e 0x16245fb8cb0898f 0x350c08f80af0212) (w 0x13e427788a70a5a 0x4840ce88e30336 0x16c4a7818d0326 0x250c14f89628213)) (q (w 0x1c0c3b086f51b8a 0x324c536861f1292 0x1b9c37f88331222 0x17d42a3411f80b2) (w 0x230a090c4ff0a5a 0x1ca2084c1990212 0x1c0c43a89f718e6 0x1d444a187090dea)))) (q (q (q (w 0x1d8402c86e7046e 0xd320cdc9490546 0x66c45345898346 0x4842a68ac5088e) (w 0x4242a5805b129e 0x66e3508059009e 0x1c0c10686f51285 0x20cc08f8a6d1282)) (q (w 0x153402786e70336 0x47e02d894f00b2 0x13dc2228d4b0e09 0x13c21687991292) (w 0x301c46180590a9a 0x2fc49d805b129e 0x1a420cdc11f129a 0x111441b89490242))) (q (q (w 0x1bd43818d5910fa 0x1534027819b1286 0x42402d894f00b2 0x47c4a680bf1276) (w 0xee462f8736809f 0x301c67b8eb70a4a 0x16c4a7875b0e2a 0x424570804e8213)) (q (w 0x13e02c811f129a 0x42622581950a95 0x250c77c86f50e05 0x20ac02b8a00823f) (w 0x4c40d08187030a 0x141c46188e3129e 0x152427084ff0a12 0x229c225819d1d2a))))))) (q (q (q (q (q (q (w 0x1646a6894d127a 0x15c14e8dc480af 0x16443e88370dfe 0x15c5238dc480af) (w 0x1baa02bc0590dfe 0x1d52090c6fd0da2 0xebc1f687250e12 0x215c3e484dd087a)) (q (w 0x141427f8937128a 0x656283894f0a02 0x253c27f8d510ea9 0x66e6b980fb0a0e) (w 0x250417187e11235 0x166c19881e503ce 0x252412b819b0ca2 0x66e2e083850dea))) (q (q (w 0x17043288bbd0b35 0xe146b980fb14de 0x1bd42ab887313e2 0x123c6a6894d0dce) (w 0x198c1188cf283cf 0x66c0f381950eaa 0x27dc2e08d7301f6 0x21f45678a6f10ea)) (q (w 0x1bd42ab887313e2 0x123c6a6894d0dce 0x253c28284ff070a 0x10f41da41958a0e) (w 0x215c42c87c90afe 0x141428081950242 0x170449b89450a0e 0x21f45678a6f070a)))) (q (q (q (w 0x155c43989f1189e 0x35344a686e70dea 0xba40244121891e 0x33421e88090f82) (w 0x279424c84770232 0x29bc56788370242 0x155c439887d13e2 0x170437a8937128a)) (q (w 0x35344a686e7070a 0x1bfc02c4119891e 0x3532090cbd700b3 0x13c49f4195809e) (w 0x79e37d86188337 0x37c2106c05b1279 0x1b3455443b9976a 0x10b67838d3c87db))) (q (q (w 0xe0621a83811531 0x2b0a2a6c5071955 0x20ba2fac50108ee 0x40c51c461983d2) (w 0x1a860e58d528d23 0xa5429b8687051d 0x141c38586f30a72 0x2202147c4dd09ae)) (q (w 0x4f437087230102 0x37142d887e317c6 0x2534373848f0e06 0x1a1e02c894b0032) (w 0x1fe442e888b051d 0x282c41b8549188e 0x1a1c439887d14da 0x24dc4a288e307aa))))) (q (q (q (q (w 0x252c38586f30b22 0x137426b850700b2 0x644a684e11186 0x11140238d70851f) (w 0x2174095853702de 0x20243fc87af0fe6 0x127c623846b079a 0x27c450588371232)) (q (w 0x21fc439887d0f6e 0x452095c1030a0e 0x1b8415a82e11726 0x16c43f181f5027a) (w 0xcdc09587031b8a 0x1bcc2c8828f02d6 0x252c38586e7091e 0x135c4a2893700b2))) (q (q (w 0x644a684e109ba 0x11c1d583908257 0x40c0b9849f081e 0x206441b8549051e) (w 0x227c44c889d0f6e 0x1374095874716c6 0x1c2c379859109ae 0x252c00c894d0a0e)) (q (w 0x3712023c94500b2 0x43c2a385b10b96 0x644a68945008e 0x11e28380591296) (w 0x16434386151b89 0x12c41ba87288257 0xd2a0b9c70b0dce 0x1a0c02b87750366)))) (q (q (q (w 0x194429d848f00b2 0x25344398a0b0a72 0x126202bc94f0032 0x15c54687b90236) (w 0x347c0b984d709ba 0x27c45058539098e 0x4ac43a887313ee 0x64c45388c311c6)) (q (w 0x11c0c6819d0332 0x164449b89450a0e 0x252c00c894d0de6 0x1f82023c94f00b2) (w 0x11942b587e30cd6 0x252c37386f30e06 0x15e0fa85e700b2 0x19446d18c5711c5))) (q (q (w 0x27c40fa85e71406 0x253402b88731416 0x25240fa82db0032 0x1c8a02bc93f15ce) (w 0x15ac2f0813d1726 0x6a474b83448257 0x240c33f83031186 0x24dc4a2812b1282)) (q (w 0x252c385848f0de6 0x21d44fb894f00b2 0x33ac1d2893f03ea 0x15c00c894d0de6) (w 0x1644a5894f008e 0x2e24023893f15ce 0x253c1068047127e 0x21c01881d88033)))))) (q (q (q (q (q (w 0x3a3414982470456 0x17c77b81cd042e 0x11e0fa8d610bc2 0x13540308e95127d) (w 0xdfc248848d0ce6 0x645678837076a 0x112402c894b169e 0x66a02bc93b1292)) (q (w 0x1c0c37b893d16c2 0x2d3c570805710fa 0x1644a58d3d008e 0x1f8c37186e10dba) (w 0xa4410b85e70032 0x1f4018802d114e 0x85202bc1f500ca 0xb6a030c1f50522))) (q (q (w 0x5ce440812b856a 0x7d4030805100ae 0x18844a640579a7a 0x24f46a686f7074e) (w 0x24f40a780591296 0x1f8c15a88810226 0x6dc0e58b811292 0x250407d81f500ae)) (q (w 0x11c5a7893b15c2 0x1644a580191a7a 0x19d4212875480af 0x1b84159823316aa) (w 0x6402b87e30dba 0x5ca02bcd3d03ea 0x17b447f8ef70d42 0x6469e804700ae)))) (q (q (q (w 0x6602c8dc503ea 0x2d02023c76309a5 0x2b2c544405789c2 0xffc55040618466) (w 0x1646e2414f8b0e 0x66e053888082e7 0x1b9c29c8a23023d 0x6ce4b480591296)) (q (w 0x13742a183e90e49 0x7b420380b883b3 0x384c22680c903e6 0x1a0c21980bb0106) (w 0x8ae23f81b4841b 0x2a0c0288151022a 0xc5c5b287f503da 0x229c0118e73068a))) (q (q (w 0x24dc4a2829f041a 0x40c44a893b02d6 0x253437380191286 0x1644a5848f1a9a) (w 0xc0c48189408047 0x20c1bf83451c8a 0x1b344fb8049053a 0x21d443987c5114e)) (q (w 0x47c267881516fe 0x251401189491df2 0x36ac6e28bd7126e 0x10cc26a86f515f6) (w 0x225449d81930a92 0x142400c89430206 0x34ec27088c30dce 0x252c2478d4d129a))))) (q (q (q (q (w 0x94074402380b2 0x230c01181a7114e 0x34ec44a84e11276 0x250c6e281930206) (w 0x253437385090032 0x1644a5848f1a9a 0x252c03681ac8047 0x3912012c8a700b2)) (q (w 0x253a036c4670106 0x1b429c80251dd2 0x246c24f837f0b26 0x1c0c49d85c31ce6) (w 0x282c536811f0aae 0x8c417883313e2 0x123c6a6894d0dce 0x14ec00c89430dea))) (q (q (w 0x8e0b580591296 0x963b0808f0ea1 0x8c036c04f1279 0x141c012894e8047) (w 0x151c27f804f127a 0x25240c6854b0866 0x2fc4a684e11d2a 0x68c45381a11186)) (q (w 0x21f441b802311c6 0x942ff8dc4804b 0x25342708e951292 0x21f441b8059017e) (w 0x68446181a3114e 0x1982012c02311c6 0x9449d8997009e 0x68c0d088a71186)))) (q (q (q (w 0x238c02c894b0032 0x98402140258046 0x35dc09083311792 0x373c1da87c10fde) (w 0x29bc49b89450a7a 0xe944af8e1b10e6 0x250c2e0887d159e 0x10e02c894b0032)) (q (w 0x1b9c0218ced0231 0x1bd449e8d4d129a 0x1644a580191286 0x4644a54043809e) (w 0x23e00c894300b2 0x10c2a5844500da 0x462021c87d106e 0x21f441b8543088a))) (q (q (w 0x13c49e80191286 0x3a92074c0591296 0x253c2988ee70f9e 0x1504283808f075e) (w 0x253437380e909fe 0x13c49e8d4d12be 0x27dc37a8937128a 0x2b3c4398a6f10ea)) (q (w 0x252c2e083a510fa 0x10c00c894300b2 0x257c5bc8846811f 0x17041d2887313e2) (w 0x644a180591296 0x1b4021808f0a7e 0x22045f18dc48087 0x230c1ea8059002e)))))))) (q (q (q (q (q (q (q (w 0x24ec05f894d09c2 0x3a615e8176811f 0x11b44a78ee91b89 0x36fc1e684970d9a) (w 0x1e5c48c808f0f0a 0x250c37a8937128a 0x27c402c894b0032 0x137401288731416)) (q (w 0x253401188e309ae 0x23e021893b017e 0x13fc28383bf129d 0x238c27088c3011e) (w 0x24ec05f894d0046 0x2b6c61a408f8086 0x1d2c3a882990e12 0x13fc283894f0ec2))) (q (q (w 0x1b9c012887513ee 0x10c49d80bf129a 0x46604780591296 0x512090c3bf0e61) (w 0x76439482950e72 0x24dc4a2840b0e16 0x8c00c89430dea 0x282c4f8887513ee)) (q (w 0x2fc4a686e710e6 0x20dc2a180431276 0x5de02c894b10fa 0x230c45384f901d1) (w 0xa946a18199033a 0x253c3b085a10242 0x151c2a1843302ee 0x8c471808f0232)))) (q (q (q (w 0x24ec012887d106e 0x23e4a4806d0086 0x644a78d511cfd 0x3a6471817d02fe) (w 0x6407481b300d9 0x2fc4a680250046 0x23c34180431276 0x250412080a080db)) (q (w 0x8042dc81cb0386 0x1b9c565823502e6 0x1644a580bf129a 0x3712074c0170db2) (w 0x1b7444080e9196a 0x6143aa8107021a 0x646b680591286 0xf540cd40e98d06))) (q (q (w 0x112c4618017114e 0x24642a484e10f0a 0x3a427f85470f2e 0x6cc267894f0f7a) (w 0x2514036804f127a 0x8c47186f5126e 0x21cc4f88875107e 0x2534012887d106e)) (q (w 0x1a0c021893b017e 0x250c02c894b011e 0x594063404f8032 0x14bc4538d43012a) (w 0x10cc22588c30a4e 0x152426a84e1129e 0x250c27f85471622 0x282c01188e30032))))) (q (q (q (q (w 0x9443e883710e6 0x10c49d80bf129a 0x362c461406d811e 0x30406480910866) (w 0x2fdc14e81f08193 0x20dc03f80c90516 0x41c086888110fa 0x238c012806d0312)) (q (w 0x24ec05f894d0046 0x32d2064c0190086 0x5440b98e0314d2 0x3a5426a84e11186) (w 0x22041b980c9114e 0x6240c38107021a 0x8c471804f00da 0x2534012887d106e))) (q (q (w 0x23c021893b017e 0x41c0de80c0809f 0xc9c5b28abd015a 0x2f8c14e80830c96) (w 0x230c0ce88a702e6 0x10c49d804f0332 0x9601188e3004a 0x1b9c06a8d4d1299)) (q (w 0x1644a58683023e 0x1640ca894a8087 0x1b60408844809f 0x220415a810705b9) (w 0x10c4a4829f00da 0x39cc2d885571276 0x1c0c2e1891b17c6 0x1bd4027894d0dce)))) (q (q (q (w 0x252c00c8943004a 0x10e01188e300b2 0x1684152832f1a85 0x47c14f894f0ec2) (w 0x170c739891b0086 0x1b9c2ab87031276 0x238c012804f129a 0x644a186f50046)) (q (w 0x265a011c0591296 0x1644a58019096a 0xcdc2ac8408804b 0x282c5f088890cba) (w 0x20fc654887d159e 0x15a465d826110ea 0x155c4398a6f1792 0x253a021c6e70dea))) (q (q (w 0x19440f2804317a6 0x21cc5378cbb1792 0x257c4a085570ad2 0x25142ff85f31276) (w 0x644a186f5126e 0x1dcc06f894d0dce 0x238c02c894b004a 0x10e011893f18ae)) (q (w 0x1c9c3a586cd1649 0x1ae4081861f04a2 0x115418189f713e2 0x134c1a3887510e6) (w 0x10c05b894f0e06 0x1bd462b829f11c6 0x253437380191286 0x943b9894b01be)))))) (q (q (q (q (q (w 0x2b9c02c8023127e 0x24fc13d8023127e 0x79416d40258046 0x194436e859b0087) (w 0x29bc3a98751056e 0x9477c870310e6 0x1b9c00c89430dea 0x8c49f80df129a)) (q (w 0x30ea027c0591296 0x16c4b4893d12be 0x3be4381887314de 0x644a186f5004a) (w 0x24fc06f894d0dce 0x16e02c894b0046 0x257c047c1030931 0x1474291893d11c6))) (q (q (w 0x1d8c02740b789fe 0x27c402d894f016e 0x250c37a870310e6 0x24fc06f894d0dce) (w 0x640128ef90046 0x91200cc0591296 0x963b18e050626 0x161c2c681d30c15)) (q (w 0x24fc25a8018809f 0x8ec31840198046 0x1661298b9e8047 0x2fd202dc4291bb5) (w 0x245400c40b79496 0x32658f8018817f 0x2b7a06ac3250031 0x294c62a40e987d6)))) (q (q (q (w 0x7cc08ccb1f0d1a 0x47e0228b4b03da 0x3152090c6410bf5 0x45c27e415181de) (w 0x160c38d80bd091a 0x31ac69b8ded0ebe 0x5ce15682d3096e 0x186c0bbc4b91315)) (q (w 0x5b44ed817313c6 0x2d4c08a8d0308fe 0x26b40cc848f055a 0x54463588db096e) (w 0x5fe3298e4e82e7 0xab42838cab02ed 0x2f20cac4b7135a 0x6544f18a371b06))) (q (q (w 0x5cc7458bb91376 0x2ed40fc8269138e 0xab41138b7b13d2 0x34a40a8417393be) (w 0x219416d81731da2 0x12bc4ce4173855a 0xba44ef417382e6 0x385a0b9c93302e6)) (q (w 0x302a0b2cb6502ca 0x2db41d641958a52 0x3dc69484a68337 0x12e457e89868367) (w 0x3b425341bd8032 0x12e44c341c381e6 0x345c5e78bd883e3 0x2d741a48c6f19ae))))) (q (q (q (q (w 0x6f40f8876f0572 0x836257897a837b 0x337a11dc5731d71 0x146c55542418d82) (w 0x262c38584e10dda 0x31bc464897f0c12 0x141c1568c6b02da 0x345c0c684b712fa)) (q (w 0x3bc68142458ede 0x27a46948b53022a 0x26346c28d1d055a 0x6f425c8245091e) (w 0x27a2128c23b0032 0xd1c190874b02f6 0x263469b869d04a2 0x643b784b9048a))) (q (q (w 0x8320dec1bd0476 0x7c40de820d8972 0x28b45f882d6837b 0x24ba0f8c3251866) (w 0x37e4416423b84d6 0x8ec70c85f9048b 0x3c43e381ac84a3 0xb9c4ec40f1839e)) (q (w 0x36d44bc4253837a 0x185c4ed4261974a 0x2662134c0450a12 0x31ac46b8269095a) (w 0x270c6da892e84d3 0x276438186f504d6 0x21f441b826884f7 0x26dc374826104f6)))) (q (q (q (w 0x261c0de89d904a2 0x9464d482530032 0x62129c04513b5 0x27644f4826985ce) (w 0xa3e4f4801884f7 0x27641348d7f0475 0x9ec0868107094e 0x2440b2423b91ea)) (q (w 0x94411d427b80fe 0x42c253423b837a 0x17b409e42518226 0x261c25a823a827b) (w 0x8161028ebc8477 0x62149c2990bc5 0x14417042999746 0x42c1e842b780a6))) (q (q (w 0xe4661b80188697 0x9a21d3cc5715cd 0xeae3b98ae717de 0x8ea0b1c0f302c5) (w 0x394c13443ab8756 0xebe3b0834c84d3 0x621dfc5ad149d 0x28bc00c43e998d6)) (q (w 0xffe17482e71242 0x1dac5178325016d 0x12345c58b86816f 0x59c36d84d105fe) (w 0x22a42b58c6082cf 0x9d217fc5b116e6 0x29d2192c1f90152 0xc0c7298b1f05fe))))))) (q (q (q (q (q (q (w 0x5ec0d682a3068e 0x245461b89e909fe 0x386477a42ff8ec2 0x1ddc2838303021e) (w 0xc02203c0190dce 0x3ab44738ef50a1e 0x36d4203897b1806 0xbfc4c682e91242)) (q (w 0x31ac464819909c2 0xffc4c582e70032 0xeac11d898312fa 0x1acc23381ac85ff) (w 0xa40b5829f068a 0x16c43f282e90676 0x187c132810f044a 0x184c18183110612))) (q (q (w 0x2aac4fe81590ca2 0x1c2c37386f3193a 0x38621ffc1990286 0x29bc1c74245848a) (w 0x21cc32f8c83071f 0x1c0c48683110612 0x15a42da8d5910ee 0x1bcc4aa89931322)) (q (w 0x140c283870b0dce 0x3c41a244078a16 0x300c4f4810b11ca 0x9a4078c2ad14a2) (w 0x17fc6da8245080e 0x24ac2878199053e 0xba419942698a0e 0x8ec1ff82690667)))) (q (q (q (w 0x1d0400c82ff0756 0xcce3a0833284d3 0x300c1a283231195 0x22f419180f087ff) (w 0x68446540f19b12 0x17fc0788c0307fe 0x143c2838333053e 0x1d0417f83ab0476)) (q (w 0xcce1918c8681e3 0x234c46785b5021d 0x9941ba43ff91a2 0x31fc64e89fd02b2) (w 0x15b21bac70b0326 0xffc199835711e2 0xa7c2ff8db5048a 0x1bcc37383750032))) (q (q (w 0x37dc2e184ea848b 0x6447088f1021e 0xccc1468dee86af 0x170c469856c880f) (w 0x36420388d11182 0xffa204c6e70032 0xd5c2048019080e 0xffe37986e706ea)) (q (w 0xccc6488c771709 0x173c0874407855a 0x101c46988c1119e 0x10241ff8b7b163e) (w 0x3c41ba824506ae 0xab417f823b04d2 0x3c637386f30032 0x3c427082e91181))))) (q (q (q (q (w 0x299a122c01918d6 0x325c00a868d020e 0xa7c5f1833312da 0x3c42708245055a) (w 0x27a2122c23b0032 0x2a0a134c47f022a 0x3b5c1e08cc303da 0xb441698b1f04d2)) (q (w 0x12b41568c971612 0x1ec71d426989c2 0x9a417488c10667 0x3c4270824518d6) (w 0x3c600c82ff0476 0x47e4ce811f02e5 0xab45288cb50231 0x640788173023e))) (q (q (w 0x12c40ec85e881e3 0x5144fb8a0b106e 0xc2443a887310fa 0x1bcc43b87030622) (w 0x466270870b0dce 0x21c45298e531c79 0x17615682db00ba 0x20fc3088c130aed)) (q (w 0x21d427184db0ad2 0x18d443b81b71346 0x3b3c16989a116f6 0x2ee41818b1f124a) (w 0x5c582896d01ee 0x1bcc63588cd00ba 0x3ec37389a512b2 0x12b44c7405d855a)))) (q (q (q (w 0x38f202ec01900ba 0x38f20a2cb1f14ce 0x51452988710666 0x26b402e8145160a) (w 0xbfc1d5823b01e2 0x12ca02ec019055a 0x3c61a3841919b6 0x45c03f810b10e1)) (q (w 0x17c443d864f018a 0x6b423386b70d6a 0x2c7c19e866f04de 0x5ec07883230642) (w 0x30dc4f48d2905b6 0xab44d78de9122a 0x45c03f834a828b 0x17c443d864f018a))) (q (q (w 0x6b423386b70d6a 0x245461b89e902f6 0x324419083230ec2 0x9c413781f9062a) (w 0x18bc1124173963e 0x104c33188570f92 0x1b2c38685970b32 0x29bc2c08729185a)) (q (w 0x138443a887313ee 0x27246e386e70e06 0x25dc49389e311ba 0x2dec0f6817313aa) (w 0xab40f28b1f04ae 0xb6c1918303028a 0xbfc18e8145855a 0xb6a0b9c23b0756)))))) (q (q (q (q (q (w 0x5cc3b08d2901e2 0xeac11d805d028a 0x17600c82ad05fe 0x17461e8489016d) (w 0xd1a02ec23b0032 0x1144c840f1851a 0x8943f2833a828b 0x7e675c801882e7)) (q (w 0x10b2112c4b71359 0xb84370891f0946 0x12e42f581f505b6 0x9a65648498848b) (w 0x9be77f888707b5 0x27f217fca3d13f9 0x9218ac70d0a02 0x3bc0d940258352))) (q (q (w 0x7e41568b7b1da2 0x1fa40b341b3848a 0x13ec5f48267178e 0x26741ca87670656) (w 0x27dc55841f981ba 0x91631086ed107e 0x33a0d9cc210365 0x358c00c40cf8a02)) (q (w 0xcce56a83be863b 0x5a211ec23d1b5d 0x1e1c00c434b970e 0xb46168801886af) (w 0x1d0a1bac00d06bd 0x22d21cac0130022 0x3d400c43ab9b2e 0xdd6008837481eb)))) (q (q (q (w 0xefe28084d915d9 0xffe27684f70729 0x309a203c4e11195 0x62204cb11141a) (w 0x116432443238646 0x104e1e98efa881f 0x109631086271aed 0xb3e0eb8321059d)) (q (w 0x104a190c5b314e1 0x3b5c00c442989da 0x30613980c0885b 0x12f2226cb050031) (w 0x14bc780436d86da 0x2a440fe8e9c88ab 0x196c2ba41fd872e 0x194456e44598c4a))) (q (q (w 0x12ce2968b7088cb 0x17d2263c7cd0031 0xac400c44cf89ae 0x1c3426b8aaa8563) (w 0x134e5a4801889a3 0x620e4c1c90031 0xb5c00c42d385a6 0x3be077801885af)) (q (w 0x6207bc0f70031 0xab400c41cf839e 0xcd615c8334855b 0x62164c2c90031) (w 0xabc00c42cb8596 0x7460e88018855f 0x620ebc1d70031 0xae40ee41db83b6))))) (q (q (q (q (w 0x78e15c81e283bb 0x62166c2cd0031 0x2acc00c44eb95c6 0x1406584801889ef) (w 0x6228dcaa70031 0x2e5400c4207840e 0x14c65cc80188a3b 0x6229bc2b9179d)) (q (w 0x256c00c453d980a 0x150661e80188a7f 0x622abca610031 0x28b400c45599806) (w 0x164e5a180188adb 0x2f922cccd290031 0x167400c459b8572 0x16e66f780188b3b))) (q (q (w 0x622e1ce310031 0x2c4c00c45cb9c72 0x17a670c80188b9f 0x622f5cce70031) (w 0xae4052460b9a02 0x184615c8c5e814b 0x622d2c5a50031 0xae40ba44818902)) (q (w 0x185615c8bca82eb 0x3b2230dcbef0031 0x3b4400c462f8572 0x18d652980188c63) (w 0x62327c2b91735 0xf9400c40d981b2 0x109e213801887cb 0x7e232dcbb90031)))) (q (q (q (w 0x47c00c41f98572 0x9861308018823f 0x620a8c1510031 0x7c400c40b7816e) (w 0x66167801883e3 0x216a15ccbc5199d 0x248a167c10d020e 0x1dcc17382e90c36)) (q (w 0x13e41ca461b9332 0x1bcc5c1466189de 0x29c09783d08cc7 0x11540c48185118e) (w 0x322210ce490842 0x112c730444f889e 0x1b0c1a7466b8866 0x13241fa88c6869f))) (q (q (w 0x108e37484228ce7 0x19d638d85250e99 0x18ca2a7c6f30a9d 0x17c42c346338eb6) (w 0x27a1b7c36f0c72 0x1d84078409f806a 0x106620c820481e3 0x17c403686151009)) (q (w 0x114411c4687853e 0x11fc1ba859b06be 0x74211cc5f106e2 0x163a2cdcd5b05ce) (w 0xf142f8859b0a8a 0xdd22a2c3711ab6 0xcba1bac47f08fa 0xb8a346c29f0ec2))))))))) (q (q (q (q (q (q (q (q (w 0x14e1e4805300a2 0x75e31d81d70b1d 0x8e2171c0f51b51 0x13243a5423988fa) (w 0x327423289fc88fb 0x375c16d44658e16 0x16762ce8d5a8d3b 0x1672029cb7500a5)) (q (w 0x14c1b0459d85ce 0x3bc07b859b1516 0x151417382ad0b3a 0x14a2a2c5f106e2) (w 0x17c454586e106e2 0x16947248d2e80a7 0xb4a2cdc28f09ee 0x1a86370859d81de))) (q (q (w 0x14c35085a514c5 0x17c454584b90a8a 0x49406e84f680a7 0x152441d87ab0b9e) (w 0x24c4037819d0a0e 0x1d3c4f0859b0d52 0x1aac34b86a7116e 0x14c2198467078a)) (q (w 0x26ac545858f0db2 0x12e42a2899b096a 0x14e1b885f1095a 0x155c35d830319fd) (w 0x36a4266835701f6 0xdc42168a6301de 0x31d4644805303b6 0x27c422d845106ea)))) (q (q (q (w 0x22dc0ce8549105e 0x26ac283843308ce 0x364256899b096a 0x16e2037c5450972) (w 0x36403782ad1086 0xb8a037c05303a2 0x1a7c5b842e389de 0x6b405f43578eaa)) (q (w 0x278417183571cbe 0x75c25a86d900de 0x116c23383710be2 0x1be25c854518ea) (w 0x155a0ebc2cd068d 0x20c44fb85810606 0x75c0da84d50a96 0x161c30f86ab0d4e))) (q (q (w 0x22dc1ba819d00de 0x10cc233845b08a2 0x12e42a284b51356 0x1be02983710be2) (w 0xb841e486351cc9 0x160407d837f0606 0x1b044fb8cdf1632 0x141c30b89fd1062)) (q (w 0x75e27081990e16 0x1d841dc8bcd0d6d 0xfa446c81d713c2 0x17c41b885870c3e) (w 0x76c0e884b51356 0x36464482ad00a6 0x12e425685451336 0xa3435941d780de))))) (q (q (q (q (w 0xab406c85b90772 0xb8e06b8dd283b7 0x1bc0eb857d03b5 0x14e02981d10be2) (w 0x1be0da82cd0e79 0xb4439986af0a35 0x1bc2448c6d08a2 0x161c36c86e10dbe)) (q (w 0x14c4ef863713a6 0x12e42a285f106e2 0x114432485dc80a7 0x12e42a2863718da) (w 0x1d3c34683b880df 0x1d2c3b085fb1cbe 0x664320877713c2 0x13544cd89ab0286))) (q (q (w 0x75e18189df0dde 0x2d9414686710d65 0x13bc27c8c75118e 0x15ac2be81d711b2) (w 0x12b425a85f10dc2 0x14c25c854500de 0x303c47b41d78492 0x1ddc0ce8193116e)) (q (w 0xa3439f876113c2 0x57463a88c716ca 0xc0c26a84ef02b6 0xcd417b86e482b7) (w 0x17c40eb836f02b6 0x12b44cd84b51356 0x1bc4ef86ef090a 0x92402984b90a8a)))) (q (q (q (w 0xdbc0ad84fc82bb 0x17c40ae86d90996 0x12b44cd84b51356 0x151403789df0dde) (w 0x27820aec0530972 0x66426487770e96 0x26ac0ad88d909fa 0x18ec18189df09aa)) (q (w 0xdc40ae8e790b1e 0x12b44cd84b50be2 0x151403789df0dde 0x39da0adc0530972) (w 0x1d843a5874f0992 0x22dc151834482bb 0x141c4fe818d033a 0x18ec0ae89e10e16))) (q (q (w 0x2a2c2c786d90c3e 0x26ac2f883711cf2 0x1354256899b096a 0x151403789df0dde) (w 0x56e0ad80530972 0xa841518c1d03b9 0x6740c988b711ee 0x5764638c75031a)) (q (w 0x11940ebc29f1211 0x1cbc46c86ef02ba 0x57663a85070e16 0x6340ce80c7116d) (w 0x36dc1258465085e 0x31d4463815d0486 0x1cbc46c84ef09f2 0x278452e870b0a0e)))))) (q (q (q (q (q (w 0x1d420aec6ef09aa 0x1ae469986d90ce6 0xdc431d82430b0e 0x277c0ad815d0ec2) (w 0x12b44cd805300de 0x12e42a284b51356 0x1a3448441db8be2 0x75c69941dd89fa)) (q (w 0x11f40ee84f9118e 0x17c40ae876103b6 0x12b44cd84b51356 0x151403789df00a6) (w 0x3202037c15b0972 0xb720adc6690ed6 0x55c19a861505ee 0x8e40da8347069a))) (q (q (w 0x17c4037815b065e 0x74c1b88dfd00a6 0x2a3c6d64157853e 0xe4c0aec20114c6) (w 0x141c39788d903af 0x55c3b089e10e16 0x12d44d581d3053e 0x277c02984ad1336)) (q (w 0xdc42f8806f02b6 0x12e448484b90a8a 0x2424029415780a6 0xe4c580415b8972) (w 0x12e434382db00da 0x36a437080530a8a 0xdc40ab806f1516 0x14e0ad829f0be2)))) (q (q (q (w 0x1312036c4b51355 0x60a037c9f11416 0xaf41ca8133021a 0x22dc0c68053014e) (w 0x23640c988f7033a 0x9ba099c06d0332 0x67a0abc4a704f6 0x4cc2298bad021a)) (q (w 0x14c4ec8157014e 0x23dc0ce88b7031a 0x1b40cc88d90326 0x57c32783e8821b) (w 0xc5c0988dd30b1a 0xa5c5fb829d0c9a 0x13e427d8453175a 0xdc408686610912))) (q (q (w 0x67445b818d00a6 0x66446c819311ee 0x66446c83d500da 0x436036819311ee) (w 0x20c098c90907d1 0xb141608cfe8267 0x1eac64481250c16 0x1424081883b0ad6)) (q (w 0xf1c4cd81091542 0x3c0768085095a 0x19408683710016 0x13ec4ef84d5116e) (w 0x13d44d5805313b2 0xc0c16082d08213 0x32242c286c119fe 0x40c28486e10ad6))))) (q (q (q (q (w 0x2a842fc813082af 0x20ec3d5812502ae 0x12b44cd81031a76 0x277c26a810d06e2) (w 0x13d44d5805309f6 0x3cc1728a8e82af 0x55c0afc0f502b7 0x4261e780650212)) (q (w 0x4cc084839302bd 0x129404f8a8a8307 0x60c6d48a07078e 0x4cc1b881090726) (w 0x27e47b83d9079e 0x5fa084c0ed02b5 0x7f40adc9c50b7e 0x10ac4d589e10896))) (q (q (w 0x62427f85211cbe 0x2cc0288a8f04fe 0xf3c4ec800f0012 0x3c0c13f815a8167) (w 0x434040802f1262 0x56e02989d90896 0x56e0ad83d514c5 0x148472f89ab13c2)) (q (w 0x5fe1e788b709fe 0x22dc4f0850702b5 0x319a0adc4ad1336 0x17e40c38aa1085e) (w 0xdc45318085025e 0x4c2097c3cf00a6 0x56c603812f0102 0x2cc0bf84b51356)))) (q (q (q (w 0x4cc45b810d00a6 0x18bc191409f813e 0x100c531816900f6 0xdd45458587005e) (w 0xdc40da8da9078e 0x14c04f86610726 0x27c330839302be 0x13e40ab409f80a6)) (q (w 0x1ec0408a630726 0xfa447b80651212 0xfa4084809f0342 0x129c26a822a813f) (w 0x255c03d80811d2a 0x2ce02989d90052 0x113c14580ad0801 0x298a084c1a30192))) (q (q (w 0x24242d2412f856e 0x1e9c05941318102 0x43407d8615024a 0x4c425a89ab00ca) (w 0x27c46c80e5078e 0x366421d40b385ca 0x242405982e10416 0x40c2848cbc8167)) (q (w 0x42464489df11ee 0x21426a80d90a82 0x3bc181853f036a 0x3c23f80b30c6a) (w 0x266c4d58131025e 0x12b425a83c7078a 0x32f2042c10d013e 0x150418189df09c2))))))) (q (q (q (q (q (q (w 0x142408182ad05a2 0x3bc2cc8a62813f 0xfa446c8c89013e 0x2ce128828e813f) (w 0x27c47b8e4905b9 0xab432d8ae71356 0x196c059899b01b2 0x172c0868053055a)) (q (w 0x177c0a7409f810a 0x3592084c9c50ad6 0x19f2097c5070ca6 0x2a843708c67196a) (w 0x2952098c3f50ce6 0x4c472283a300be 0x24242fc813d095a 0x14c1b881430c82))) (q (q (w 0x1b429d809f010a 0x2d9417182328263 0x1a7465a81cd02ba 0x1b846cc872b1d02) (w 0x24242fc8aa11546 0x27c042805306e2 0x4c446c84f90267 0x4be37c812e8263)) (q (w 0x4bc09ec4ad1335 0x135409889e10212 0x43402989d906e2 0xbfa084c9df00da) (w 0xb52098c9fd0d9a 0x183468880171666 0x1c241bf856b12de 0x377c13788d88287)))) (q (q (q (w 0x3a54181830f116e 0x27c44fb882f0b02 0x27644ef8143102e 0x32c14e89088287) (w 0x20dc74a88b70346 0x23dc0a18725111e 0x4c42828509079a 0x27644e7896f062a)) (q (w 0x4c61bf89df0dde 0x129c07987d11211 0x4c427088d90726 0x100c1fb861f072e) (w 0x2a842c383e310d6 0x4341b8856b0bbe 0x27c4ef8053010a 0x1b408484ad1336))) (q (q (w 0x29bc59f84968263 0x141432a838b13e2 0x53e484809e8287 0xf3c1fb83a31c89) (w 0x55e2fc80531546 0x3a040adce491b31 0xdc45f181571476 0x53c09884ad010a)) (q (w 0x189c57a8584829f 0x1e4c03a415f89ba 0x20bc4048125175e 0x207c4f884dd0f56) (w 0x11e4070891919be 0x2bec2848003000a 0x27e40af40038206 0x2362002c5091b56))))) (q (q (q (q (w 0x22dc397878b0266 0x126c034837f0d9a 0x1eac4f88125093e 0x214086883b105e) (w 0x40c0988c8913be 0x1b40a788f70a12 0x24242fc84ad1336 0xa740eb40e1813e)) (q (w 0x2ebc30b88b711b2 0x27644ef801701c2 0x53c47b850900a6 0x424256899b00da) (w 0x38604f89090bf2 0x23647408393094d 0x9a401f84e102ae 0x14240428dbf0efa))) (q (q (w 0xe9417280031212 0x27c37780051012 0x271473789cf12de 0x53c47b810315f6) (w 0x1b402989d913be 0x12b44cd81311912 0x382001c10d0212 0xe04f800301ce)) (q (w 0x112c45b829d02b9 0x2782070c0171652 0x126c3668eb51b3e 0x10cc2a4882f13e2) (w 0x434070837f1c8a 0x14c4ec806d010a 0x27c0528c89138a 0x17e400184fb0726)))) (q (q (q (w 0x38407d8a5681c3 0xc27d839314c6 0x38604f8909002e 0x3392084c3030c95) (w 0x4c618c8a9d03da 0x87c0f681cd0465 0x52a099ca4719ca 0xb1a0a5c5470f66)) (q (w 0xeb400f86cf0d7a 0x1e343da8a0b028e 0x34120a7c83b105e 0x55e10e80c503e6) (w 0x10cc14e864b1c8a 0x53c65b8549116e 0x289439e89e100b2 0x39c00b814b09aa))) (q (q (w 0x1c6458b8127045a 0x24242fc81310266 0x2944e280e111b2 0x14c4ec810d00da) (w 0x53e04f80850006 0xa74722805902ad 0x22dc219873d0212 0x151c65b854909aa)) (q (w 0x14c4ec806d021a 0x4cc38c822d0262 0x42600180850bf2 0xacc5f18139094d) (w 0x1a405183048273 0x5c4737812504c6 0x4e447b810302de 0x42441d87ab0f6e)))))) (q (q (q (q (q (w 0x1c6458b8127029e 0x24242fc81310266 0x4344e780e111b2 0x39c0008017010a) (w 0x271402989d900da 0x6001809f014a 0x428384ff1d55 0x609e800300da)) (q (w 0x203c14e81d302b9 0x1bc4178cb7116e 0x278406b85070ca6 0x4cc60c8719162e) (w 0x21448485f90262 0x271402989d900da 0x27c256899b014a 0x1312051c0fb0006))) (q (q (w 0x35e50589f10a0e 0x203c53381cd0411 0x32dc45b89090bf2 0x27c60c89e10a0e) (w 0x1b4256899b0006 0x20bc051805313b2 0xe5405a831e81c3 0x190c1de81a10312)) (q (w 0xeb43f688f70e12 0x278428386531b46 0x276427d8c070656 0x52205aca0b13e2) (w 0x202434784df07e2 0x30c44f387b5065a 0x1b3417a883b106a 0xeb474882f317f2)))) (q (q (q (w 0x27842838653168e 0x1df43f587ad1832 0x40c6888783000e 0x273c4b7810501fe) (w 0x141c329806e8213 0x236407281091d56 0x1b4000810d016a 0x32244e2805313b2)) (q (w 0x266c001809f014a 0x282c4f880a3095a 0x1844504406f81c2 0x1d6c2ca852707fe) (w 0x192c23740a3980e 0x16fc1e48931083e 0x95c12f8a9d0b62 0x1c4c24b833b06fe))) (q (q (w 0xeb46dd86cb0d9a 0xe6c23986531b46 0x27644cd853b13c2 0x282c53789f109fe) (w 0x24246b48174816b 0x28240da827104da 0x45c1ff83751dc2 0x88c05185951636)) (q (w 0x1df43f380b50eb6 0xdc44f887971232 0x429d808512de 0x32244e2805300da) (w 0x266c001809f014a 0x603784ff095a 0xc6448485f90265 0xc04f8085144a))))) (q (q (q (q (w 0x4417854709aa 0x434036806f09fe 0x17e414e861c8147 0x2141b889090346) (w 0x22dc001809f014a 0x20bc2a48433196e 0x14c4ec899b0002 0x28c23984ff021a)) (q (w 0x1b429d84ad00de 0x1be28381188003 0x328a042c50f1381 0x69c77f40a389f2) (w 0x1e4205ac4fb0656 0x36741a7404d809a 0x30bc12c834e81c3 0x97c75141098df2))) (q (q (w 0x2624426899a821b 0x49e30d899a8233 0x1c0a098c1af0a69 0x145420a41338cfe) (w 0x282c4f8840b0cba 0x4f62f480288273 0x6cc06a87671d79 0x1d941a34149855a)) (q (w 0x3ae20a7c63f051a 0x53e0a780d51892 0x53c75c84890a81 0x2fdc2c4414f9892) (w 0x52675c814882af 0x1d3c0aec2711909 0x53c0d98d7d0e2a 0x10a4299415f8eae)))) (q (q (q (w 0x5240a780df10aa 0x16543a8815f0eae 0x219a0afc7570e2a 0x1d120b7ca150c3e) (w 0x41c69741719126 0x5d62cc828f094e 0x5fe0a784d30aae 0x32d20c1c2c91969)) (q (w 0x146c0c184f70596 0x2d4a0bfc14902fe 0x85445681e318f6 0x1a2a0c1c06500e2) (w 0xcb416383b70ae2 0x1e943d487dd1002 0x26443788183024a 0x7b46f280fb054e))) (q (q (w 0x16f42228a67196a 0x26640af899f0ca6 0xc0c0d98993029e 0x291c54e83290ece) (w 0x5fc1bc81490632 0x60e19588cb0332 0x60c0c4c4b912f5 0x60c25b898e8307)) (q (w 0x1a2c5358ac48307 0x1ea43d5832d1076 0xa441a3419f888a 0xd1a0d7ca670412) (w 0x49403888ad053a 0x7e40cf81af01f6 0x1c847038de5031a 0x57c4cf86530292)))))))) (q (q (q (q (q (q (w 0xe943b3818302fe 0x263c0d989930b7a 0x6240a7899901be 0x53e10f80288293) (w 0x21bc01483e51021 0x16c42e085d90b9a 0x744014415f894e 0x60e58683aa82ff)) (q (w 0x2084441815f0635 0x44dc4189802a 0x1d7c43c87d4833f 0x6d60b689a0835f) (w 0x7463b8875f135d 0x75e18784e10b01 0xa20edc21b0051 0x1b642cf41dd9506))) (q (q (w 0xdf20fcc52910d2 0x2dec10240a38146 0x2ab20fec63f1dda 0x2812102c4e10332) (w 0x282c2d68ad5021a 0x218c43089f714de 0x284434584dd09ae 0x1c2c37786210ad2)) (q (w 0x16f432986f9088a 0x82e0d98992821b 0x86e2de85d31389 0x28d210fc5170505) (w 0x122405b41a5834a 0x208c25382e70a82 0x5b42b986088447 0xe9425384af10b6)))) (q (q (q (w 0xf7411188c7037a 0x208c1ed83d107ae 0x8ae2ff80288447 0xb3a11cc1b31ce1) (w 0x6cc6be42438222 0x9661e783fa8493 0xc4a131c6f70845 0x1bec2ae426f834e)) (q (w 0x9fe15682da84f7 0x198a14bc6130cc9 0xd6c24042a18dce 0xb160d98490857b) (w 0x2a32164c6e91111 0xd4c60942cb8c26 0xb3e04882ea859b 0x50a16ac5050701))) (q (q (w 0x97408441438dfa 0xb8e379867e8213 0x11d2175c2e70601 0x68c0b242f38b6a) (w 0x66e37c819a82cb 0x4e2002c1930009 0x1bf402441398716 0xbd637684c68093)) (q (w 0xa20b3c16702d1 0xa4401442f78bfa 0x72e0e580288523 0xa20e4c1c90051) (w 0xa740144285850a 0xa7e14f8028853b 0xa217fc5f70051 0x178401443018be6))))) (q (q (q (q (w 0xc4e2f38028860b 0xa218ac5ed0051 0x83c01442118422 0x20e0418028841f) (w 0xa203ec07d0051 0x1ec014407780ee 0x73e0e7802880f7 0xa20f6c1ed0051)) (q (w 0x7d401441ef83de 0x7360e6802883eb 0xa20e9c1d30051 0x84c01440818102) (w 0x7ce0f980288427 0xa210bc2170051 0x8740144215842a 0xa610c8028843b))) (q (q (w 0x77a0ffc20103fd 0x80430341df8402 0x80610086048433 0x17bc53182e90601) (w 0x5fc2c54317894e 0xc7e14f821c8633 0xcee17482e70631 0xc5e18b835b06c2)) (q (w 0xd4e253816d14c5 0xd4a1abc1f50b55 0xb9c02e4317862e 0x1c1a1a9c3db00bb) (w 0x298c253836f85ee 0x129c1b8ca630ede 0x6840d1818886eb 0x143c18188e5068a)))) (q (q (q (w 0x1bcc0878877053e 0x88c253880d104a 0x17343b08a6310e2 0x20441748353074a) (w 0xd6c253842d062e 0x88c531887106be 0x6261808318821f 0x129c333835d0b4d)) (q (w 0xb8218bc82506c2 0x7b45b2431983ea 0x4441708379868a 0x129c189831686fb) (w 0xe0614f834c862f 0xdc21b7c76f06dd 0xdc625382e705ca 0x27fc5ff82ef0cbd))) (q (q (w 0x141c68c8777099e 0xe4e37683850dfa 0xa3c1c8817b0229 0x1c240dc8393104a) (w 0xa640cc84e10dca 0x15a41f4801506be 0x16c417b88211022 0xd4438384b91a36)) (q (w 0x6cc43783610446 0x12dc43882ad091e 0xdd200ac4a706e2 0x1c7c16d822d03fe) (w 0x1d741af83dd0dca 0xd8425382ad002a 0x298c0d982230e42 0x12bc42d401586e2)))))) (q (q (q (w 0x156200aca63002a 0x43c1a341b986e2 0x129c14f80150dfe 0x13fc1c8410f86e2) (w 0xc0c63f8a75104a 0xd4c174815f021e 0x129c0dc88e50326 0x88c1b882bd0dce)) (q (w 0x43e00a84ab10e2 0xc4c1b0835d06ad 0x156c42f415f894e 0x29bc20e82f308ee) (w 0x6e64f88c4f070a 0x2cf443883a711c9 0x1c4406681b91166 0x7a45678ca9076a))) (q (w 0x21f441f89f114de 0xf6c1a8887510e6 0x15a42e684a70446 0x57c43783851022) (w 0x216c00a835305d2 0x20441a98263021e 0x336087885b002a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354811420792),(1,1135043460908785784),(2,309520677413177285476096778271),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496888),(12,125906028175412),(17,37480722248663321169764398),(18,140203840512157),(20,8560081975006121230376),(21,515044718533180521813973803150),(33,1458215),(34,16979533911),(35,17114603739),(36,1022627332334852472087108960296),(37,65803925514002631188525785215066701853),(38,32039153918680209994088487),(39,5030631864259581138656470505128069),(41,16175112393),(43,1585335794821365789),(44,130302598029444),(45,126457260597391),(46,8121090120),(48,1148542163887702188),(54,136352931709024),(55,21104030033899525819792409015706091549),(59,79723788034088),(61,110510113611816),(62,79723788017704),(64,110510113595432),(65,110510650499112),(66,14093884494344469569567),(68,38388006895683748143300637),(69,7674638256168252801037),(70,14315015698960621871108),(71,1540282755446259743),(76,2056358),(77,140203706269862),(79,1117018615159128116),(80,107598678099293235598630948),(81,4624884625194828321224396563947652),(82,139103723774005),(89,131955824820276),(90,139098758193285),(91,139104395952180),(94,1153061707239014572),(95,140203907088436),(96,591788537418144567137638875270),(100,12685000756),(102,125354124558468),(103,12618104424505784590358),(106,16980090932),(107,15237582622516415488022),(108,15504023604),(109,118207835963539),(111,2072801),(112,7464813136390581461053062255345711),(113,12618144968447303016470),(116,14020088513050675093573),(117,465525886210949823445525536671426889138180),(119,10000425012),(120,140203907317935),(122,10537312308),(123,10000310324),(124,7727890247903465320234632484626505),(126,1787965338030366724),(128,127008022872199),(132,115465624213968196416708655),(134,21104030014092485154350856366438498357),(135,118207298977924),(139,1008928926440464542),(140,846825948168123464490605592598),(142,1148550410560331933),(143,1135024762164027444),(144,76170591781490887186694300),(147,1117016417008222294),(149,1360019),(151,314474553079777631738553622560),(152,38387896287281850947977286),(153,172884214037734629704050104026795040325661),(154,314473344264683517546634403869),(155,986374640124461203),(156,124826276911221665302241359),(158,125906698272808),(160,17047003262),(161,124825760307802113252712527),(162,1139536064412590180),(164,139104932773974),(165,240188780772595860250367836180),(167,1044931881580167208),(168,1134989028707237940),(171,140749971906705),(172,314473646569853338256736239648),(173,1117017512829026424),(174,9408979025202834170015),(176,990907379897000083),(177,66497856896837421320347781),(178,66497893664223128965972104),(179,5091471663012079732910647523049612),(182,16712081637),(183,347130056145588649779887341599690282631200),(184,2576168112700828914875934930763838),(185,3910993502291873857566),(186,1080981568313393204),(187,138555176222792),(191,125905154768936),(192,122607224676495),(193,1080973871396167761),(196,8892362092100639424552),(200,314473344043282056266748518429),(202,9408956492909435781240),(205,945894393560867997995703713862),(207,136352931709028),(210,1148541614803255455),(215,140204444467360),(216,1031445275376517253),(217,2040039),(218,1121528813399605344),(221,107598382910851808959569961),(222,16711024712),(225,131951932645510),(226,10773348923201055662084),(227,1843241),(228,95118829191208),(229,95118829854760),(230,125905692565544),(231,90718635196456),(232,141303955308640),(233,125905155432488),(234,140752589291679),(235,14020088505352818434077),(236,940940819941250617650820399181),(237,1044926384022028328),(238,1085478022256066600),(239,1026915284114505769),(240,138554573168781),(241,1026915284114505781),(243,115465033918169381509677135),(244,1022569908321504767206524207113),(245,1324083581899038726),(246,11745419304),(247,96218475716648),(248,9408979020254293426228),(249,11208286248),(250,15503515688),(251,1585336894333091871),(252,9408924972660920344783),(253,1044962122311327879),(254,9445872508950931800242),(255,1035923583015108649),(256,9150666052579048063017),(257,7727890247903576009709022910128169),(258,37783433390982035298287645),(259,9150431820312004722740),(260,11678351510),(261,136903559790678),(262,16710811720),(263,128104984272936),(264,128104984256552),(265,128104178720808),(266,792724804889280552),(267,1044931881714614312),(268,8855486620552901754921),(269,1117019159009239113),(270,1044931881714384936),(271,4685981958110806876191),(272,1532070),(274,138555176222816),(277,132506789158952),(279,140203706294494),(280,108205022599515166275854406),(281,12483674284),(283,140203907670238),(284,141303955308646),(285,16107044936),(286,266401423530833523479219857332663364526229285178392622),(287,504463087085592613),(288,292189213930665212027552923670),(289,87421308928086),(290,126035128889807458127020068),(292,1148557009912463534),(296,131955824976004),(297,1080932088410931287),(300,1085494519159013581),(303,108203214755541699262930991),(304,1080989263015518260),(305,1693419987123494985),(307,140754468831389),(308,29319919527919614054105110),(309,136355548889129),(311,17181155473),(313,131402243891334),(316,467979722856854997704817434656),(317,14093884498192559169583),(319,1359924),(321,4685981958111276752969),(322,11879702568),(323,7748791630851748451635522859499567),(324,1044961022799651021),(327,1228852),(328,11879686184),(329,9445818460806594502829),(330,519972560685220440430326427030716512968734),(331,38085258954455229361668140),(332,140753662902324),(333,72845197002109745213046920),(334,11879456808),(335,16174686248),(336,4686036011203483730014),(338,140754602909855),(342,1466420),(343,12550823988),(344,12013690932),(347,1122439),(348,140748227059862),(354,72544330867513709645332678),(356,1032480380771010924905849700397),(357,277332120254960645426268094510),(358,32039854985043498058162180),(359,8154253600435433701509),(360,103366039601204),(361,97867541938228),(362,31435650370187261385113608),(363,103365100077108),(364,999917328065257639),(367,8707908163813708087502),(369,7646782895130054720405976321114141),(373,314474553374939051565414858781),(378,440751388853116100960460701748),(382,9372081020809457844379),(383,136904835899432),(384,132506789388328),(386,128108608659496),(389,484618917385840316845448570179328858570756),(393,132506789404712),(394,128108608430120),(395,8523053361275547402280),(396,15503376424),(397,309521584181288440345229762577),(398,11007139892),(399,1085495064686297128),(400,13134644792563942072388),(401,12684861492),(402,1071953480082661511),(406,3481969),(407,9445818459157327061168),(408,13208364209366677250121),(409,4237311749177297981555786200275051154778791982),(410,9298010295745312423989),(413,1044961022799544441),(421,544759510679549845812714553484),(423,13208422760010325221414),(426,107598678076773038303551493),(427,1044962122311188520),(428,812186592599971412728172576772),(429,108311694327940),(432,124804368744580),(436,1459208065542299652),(437,1459221259950268420),(438,74961665948361610571128980),(439,16712081448),(440,80273342496821),(444,792725354376831016),(446,7932892673201126219816),(448,140753662902312),(449,108203214796074095909396553),(451,15503376429),(455,68629447691196030220593185699278733384),(456,140203907596340),(462,963883583378350214),(463,1035941177416278150),(464,126457260597399),(467,16175079583),(470,14093884496544566927454),(471,140203907219616),(472,124825649627337670324174870),(477,124826276857169123925016614),(479,35666890756857257301090326),(481,139104396026033),(485,11812470845),(486,15053020595190753755202),(490,10671595667),(495,12987016787982040137801),(496,15503556758),(500,1286196),(502,15385147571205036466236),(505,15237582613719651172374),(510,136354475982921),(511,139104328851662),(515,7895909093815544946774),(516,38388006967746293205286972),(518,8560320695475333529748),(519,9335137998563494568081),(521,9445872508401713119451),(524,140753663475900),(525,15237582624165011775561),(526,487305287043602413890328299680920874065986),(528,347129225195574389520460957147234571419768),(530,6653432572926306143540192479879238),(531,8449455543861774262324),(545,1153024871183392913),(550,103366039478324),(554,9408771810686338777233),(556,7464808182514804135206361469042733),(558,14020088505353087230043),(564,1459208065542299657),(565,1585336894332993567),(566,14093884496543895789647),(568,1080987069898621072),(577,108205022599515166208704582),(585,108203546837467422681391177),(586,272378244514564324466885181462),(588,1540282755446259734),(591,1540284404713701407),(595,131951194325124),(600,14020097521899533074524),(601,9445881516149850865823),(605,1144037465621373086),(615,37783285731457754636795936),(616,37783211944483109334384672),(617,12617556020),(626,34712080154090341327987238397894703216697601900590),(627,307041169708493860410606764060),(628,1117016417478754424),(629,12617809972),(633,139103053660256),(635,11007066164),(640,97868145918004),(652,2555846082063747991168796903096350),(654,124807187562548),(655,9408956494009484279928),(664,124805576818740),(667,1135011021691519029),(668,14093884498193632993367),(670,1117010913141358622),(672,16979755060),(678,53801884909772013967171657),(679,115457101795697490986917919),(682,8486484173537817460935),(685,1012738319093439253098075930628),(690,999917328870719647),(694,140204712886324),(703,1787969188669833225),(706,4353868501142683140127),(713,140748159852596),(714,17114833103),(716,1105972),(718,97867541930036),(720,140203907473567),(721,4686035998005518393373),(726,1711436585125765173),(733,1080990367828877417),(737,1008887688713732148),(746,1117018059497611305),(749,140204444467350),(753,77380144830927622167199917),(754,1693419988264558693),(757,1008887686834323484),(762,35666890761363059643039776),(768,12987079838376689066064),(775,106390158108042179981795401),(779,1585335794821480477),(780,874017103607259134218629300233),(785,124830114018639879542071318),(792,11678154804),(793,17114833069),(794,12617670708),(799,139104395952302),(802,2341928568337607267378997527106624151769555512739267821612),(812,115457101809206640601972815),(813,125906027847732),(815,314470321470415540720478142508),(816,131956228079773),(821,5030473384961714991453310915715153),(826,1153061708313092311),(828,5172628533689108663350128387793016),(829,1144046262788341966),(832,596758434119235748101247860910),(840,34155954870289455863037983),(842,3579060206902842753046),(844,141574580437472461531079393268395602673696),(845,14429765767),(850,10330415389651731922952),(861,12618144967897949855766),(863,465525886210949822538314573037903972319236),(866,314470925933311839435676106760),(867,14093884491595489370191),(868,1540282755446104086),(875,126035018231867610875183154),(896,307041169708493862060008423452),(904,12101532542244949114885),(918,3481959),(919,4612235510914549719069),(932,14093884489946221633567),(933,140203907596460),(940,15053034108739421585474),(948,1080995317645107374),(955,314474553190431071833931874336),(956,114852565098911131977089069),(957,1769950938648330244),(959,140750106255527),(960,1751958533056086060),(962,1842008532686258180),(964,14352044320389790793794),(966,3547445),(967,14020088513050473963612),(968,32038674249289998237229062),(969,3252489),(970,3350793),(971,1540287703718486023),(973,14020088509750731038780),(974,99136086636478846428848196),(975,14020097521898996146268),(976,124826276857169123925016663),(981,3547417),(986,3547421),(989,3252517),(990,3350821),(992,3252519),(993,32038674262801896899411984),(997,14794766178158820032578),(1002,140204511797470),(1003,14429765779),(1004,38387564200843729929895953),(1006,3416373),(1007,4685981958111478079561),(1012,131957302001805),(1015,3252549),(1023,12138466567739165966416),(1025,108505261742988124907249672),(1027,124826092304153396034289690),(1028,14610298737421724516418),(1029,126035128804232467466305562),(1033,9408771818932743168154),(1036,3449175),(1038,3514711),(1043,1134986279256662025),(1044,626473226597592412882832957588),(1051,3514721),(1052,13577312605488242360365),(1055,3416421),(1056,3449189),(1059,124825428261900238379884582),(1061,3449191),(1064,16980582632),(1065,623991300413729154540505931863),(1069,963850593599782998),(1075,279807698323500492044639010848),(1083,4686036011203080978492),(1085,138554371768461),(1119,96768701497501),(1123,1117012568181407864),(1130,14020088509751603200059),(1135,279805884528888644087987830792),(1145,88521222914078),(1152,8301971678658546483336),(1153,14020088513050473963580),(1154,14020097521897922011165),(1155,138003474841748),(1157,114861087508177387602190381),(1158,37783433336941040001228877),(1163,9298185900393027739715),(1164,1540295950055694355),(1166,12101573076290862874641),(1187,77077913376036608451936413),(1193,77380587633869427754893516),(1195,9150490359409638965264),(1202,2353026940507877404997256078737476),(1208,963868187396595861),(1212,1080990369707925609),(1242,13577312604388730724423),(1248,14093884494344268242975),(1254,14093884494344268259387),(1259,15237506058024617959431),(1266,12618036868861838114889),(1267,12618036870511105556559),(1269,14093884498194169839678),(1271,2353039321721917269672125079879748),(1272,3383639),(1273,60450460408816211336028227),(1275,3416445),(1276,3121505),(1277,309521886338974382107604516944),(1278,309521886338974382107604516896),(1279,37783433323428041827393568),(1284,1153061709319864540),(1285,3383679),(1287,8560320698771720708229),(1288,2576175539736601708340871393149008),(1289,119858781192347),(1290,1148557009912430812),(1293,141303955292256),(1294,108203214782563847118823494),(1299,1116981226327769118),(1300,141303955308668),(1301,12618126954048994861126),(1304,7464498730753579028238997021065296),(1305,1724931989905735712),(1307,141295700902008),(1312,1728678),(1314,2535603293493525574025291447631910),(1318,1855536379099480096),(1319,262470492037476332793191841836),(1324,1228947),(1326,139654620700759),(1327,9445872497403912134830),(1329,1116972980930379896),(1330,107602515179684354985713700),(1332,120959433859220),(1335,3383655),(1337,9335052421375286984858),(1339,1144045712428294318),(1342,8227819876156455968841),(1343,1148541610709139598),(1344,703187724824897537175839735820),(1346,140752589676720),(1347,4523492377869821477881241731743884),(1351,74960817064825511073480744),(1353,3449161),(1355,257520848017045989606123896840),(1356,257520848090832965900962103304),(1358,16980091054),(1360,76171182117838041390874820),(1362,108203214782563847118569495),(1365,309521886338924840862301519904),(1366,309521886338924839761984585760),(1367,11990861078954968186946),(1370,111225344864159682825822285),(1373,3121495),(1376,309520072655047512638869700640),(1378,12987016787981905764384),(1379,140204444090528),(1381,140204578291884),(1383,3514697),(1384,140749300818077),(1385,12987016787982039646225),(1386,14020088513050473570349),(1388,67101803230256677629698198),(1399,99136086609449551411879944),(1401,257520848017045989605989679112),(1403,279805582297442758076450619465),(1405,37783285731457754636484630),(1407,1117002668415320073),(1409,279807395833728110513388732462),(1411,309520072839514945129158246432),(1413,257515709381291294091685036040),(1416,14093884498193834369118),(1418,103365905473681),(1419,137451571470490),(1420,38386973855493775927328800),(1422,1117010915222388856),(1425,1044961022799282309),(1427,7674638256168252850185),(1428,29319919505397767626555414),(1429,314474553079800153585719427120),(1430,900806792731754519),(1431,8560329672984687091847),(1433,16779067539),(1434,37363895547520873333259524109595395623388837290013),(1436,9445818464106941358256),(1438,12618144960200697258015),(1442,99136086640974748803276808),(1446,1080990367828746281),(1449,117658348609669),(1453,13171538285660035973180),(1455,1261090910939283464),(1457,4686036011203080994878),(1458,12685000861),(1459,272378244514514778272773226518),(1460,1458199),(1469,15503605935),(1478,1035937873579024425),(1480,8855401035659521876039),(1486,77380661294707545067479190),(1488,2576175539736601708340870654853168),(1492,886400735498763035596462563366),(1497,140754603163759),(1498,16040476847),(1499,1153061709319389359),(1501,108203214782563847118823462),(1503,2251609936497299083896645445173292),(1504,140204511576175),(1505,999895335282401430),(1508,13208332683068834390054),(1513,140754603065510),(1517,1130533264211607716),(1518,1153061707238981804),(1520,14093884498192089202719),(1523,257520848090801439051752808456),(1524,140754468946077),(1525,126035128867289459990429732),(1531,12483698833),(1534,1153061708313141407),(1535,314474553264218049228617269280),(1536,14429864095),(1539,17114833053),(1542,500914421643819640010504582637496452988972),(1547,62871559003799854209179781),(1548,17114833118),(1554,76170738873498934113280067),(1555,14020097521898996146236),(1557,14020088509750529458235),(1558,14020088509750529450013),(1564,108203214755541699464142895),(1569,120960709066900),(1570,12101532530700077023273),(1573,108312969494662),(1574,12101532540045925842961),(1575,1540287703248609299),(1576,139651466641528),(1586,257520848090832965900827885576),(1590,1139547059999326328),(1592,62870636590030026458628232),(1593,17181311037),(1594,9150670547930928717944),(1599,314474553190431071832119705631),(1604,136354877857879),(1605,111225787599528250737033264),(1614,314473646569911886701293961248),(1615,314473646385412920766806851616),(1616,14093884498194169970782),(1620,107599010100150317097787465),(1621,6567504816533865685065),(1623,38387453493361538668937248),(1625,12986944721041146249247),(1627,1585329197751713809),(1629,108202919607636519910301769),(1634,37783433390988083753369629),(1637,1585320401457192977),(1638,1359895),(1640,77380661420845722727202990),(1641,999887088878043159),(1642,9445872513900143747292),(1643,16980517024),(1644,17114833056),(1652,17114833134),(1656,279807698175895011507852148768),(1662,304568916554973918433837842454),(1663,20771581045703950444968154482511970326),(1667,9335178527112722612397),(1672,1842020080779714564),(1674,309521885637935054162340839456),(1678,140204444623077),(1679,14093884498192559169598),(1681,140752589275293),(1682,13208670454141338443849),(1686,62870636553997930703454343),(1688,140754603008175),(1689,77380661380308926490812592),(1691,17114800360),(1692,12618144960200965808201),(1699,38387896287281850679427103),(1703,11141374087),(1706,309519165702428384634584989728),(1710,1261083214357905428),(1711,7261830582517546880699940540317702),(1715,126036604642849102045700197),(1717,12986944728737324982289),(1718,131957436235919),(1721,12618036865013211799574),(1723,812186592599971416576866459718),(1724,139104395690160),(1728,6493907013966452818001),(1732,1144031963700273247),(1735,309519165702428384634585186336),(1737,2576175539736601690325922993635408),(1738,15503605895),(1739,1080973868241920017),(1740,1859734),(1742,13577312602188096593959),(1743,314473646385412920766806753312),(1746,1540295949854367775),(1748,124809335308436),(1749,1585320401457225760),(1756,111225344864159682557190192),(1759,262474421489161483201370275844),(1761,1153060608667254963),(1765,262472305979671133941301526556),(1766,933445177517486532621052477519),(1770,1540300897388216351),(1772,279808000370424893023302664236),(1775,88521356574736),(1779,279805582297442755326731616278),(1781,309519165997544756919495245870),(1782,140204511797486),(1797,111225344864159681416372293),(1800,107598678058758090038738980),(1802,107599010140684363212816420),(1805,12101532537847171063878),(1807,2150170653798176453410861072367660),(1812,108203546837467422882717769),(1813,5192928280801130306443337251602566),(1814,107603142224867673034735652),(1817,1022588647557220072839063461958),(1823,1008893737839919200),(1825,16175079581),(1828,1116980128896811128),(1829,76775645027646455489609894),(1830,5111761501465224958596606862622853),(1831,279807698175895012607363776544),(1837,9150598490336890331256),(1841,7674638255618497036428),(1843,38387564205347329960124424),(1845,9445872502353861918877),(1846,103365905457297),(1847,34155954870289456265691158),(1857,140754603188319),(1859,309520979644560129890420490272),(1860,107600485893726007131431013),(1863,881448370804924729788666912789),(1864,8276094662233603991441753449431069),(1866,1585329197751697425),(1871,99135754459968184181366789),(1872,14093884491596093415511),(1875,1842008535035191302),(1881,140750106124445),(1885,140754468200593),(1887,16040452246),(1888,1080995317645164711),(1890,1076487318427615404),(1891,1359923),(1893,9150666049822886010953),(1898,1044962122512343215),(1904,9445881522748598829230),(1905,77380587633869427754893521),(1909,12987079847173117173777),(1919,8117414157133615865989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc406682e90311 0x54253835b06c2 0x1261c28048819b 0x43e01787d7021d) (w 0x332031c0ab00c5 0x36641708b3303e6 0x57e18086b28157 0x62644e884f0335)) (q (w 0x26244cd8385011d 0x88e0fa82da8373 0xaf631c83770b1d 0x16c42dd856b0675) (w 0x5fa179c4b506ee 0xaf412c8b8d05ce 0x16c425a83d305e6 0xa7c3b986b8857b))) (q (q (w 0xe7402f83e085e7 0x12ac1e7805f86ae 0x9644ec85d70c8e 0x161c25a898907a6) (w 0x12dc1bb85b10ad6 0x18e41794259857a 0x86c2e289d908be 0xaf44c48259138a)) (q (w 0x96625b84b50b62 0xa7c3b983010d71 0x32ec5d989e0857b 0x25c46cc42f38926) (w 0x23da0eac6e103aa 0x2784141851702b6 0x2d120adc9c50ec6 0x2b3c17bc8b715fe)))) (q (q (q (w 0xbcc0ea884f053a 0x159c6d481d302b6 0xf3c16f858f0db2 0x27141c2825907a6) (w 0x13c41bb84ab1336 0xaf44ec84b51312 0xb7e25b840307f2 0xbcc45b8aff1005)) (q (w 0x1b644c48385053a 0x9646d481d50ace 0x13c41bb84ab1336 0xfe415e89d9096a) (w 0xd320eac4b70806 0xd3219dc09d0352 0x73419d83518356 0x7542c6804f0422))) (q (q (w 0xaf425a8377138a 0xb7c25b840307f2 0x61423f816083ab 0xcd405382f9019a) (w 0xddc27880951202 0x334c362409587f2 0x27457f844902a6 0x7341a28095116e)) (q (w 0x163402782110426 0x158c2a9876d05be 0x2764141851711ee 0x271420183f9057a) (w 0x12ac4cd84b51312 0x7543b189e106ee 0xcc0ad404f896e 0x266c0ea804f1b52))))) (q (q (q (q (w 0x262427883770956 0xfe415e89d9096a 0x2622019c4b70806 0x29f40c2404f85ee) (w 0xd1204ac1a513c2 0x34404a80b90a6e 0x11fc24680ed01a6 0x18e432180cd13b2)) (q (w 0x31c202807d00ee 0x6ac14e84610196 0xddc255899b079e 0x12dc25a898909e2) (w 0x13fc328822e812b 0x2cf404783b113c2 0x23e4f883850206 0x399c69c81090665))) (q (q (w 0x6944f0870b0fb2 0x187c1fb864313be 0x29e4b789cf07c6 0x32243298aa50d89) (w 0xec2063c9c5070a 0x2ff45ce865101f6 0x15842a880c713c2 0x289c47b80a7080a)) (q (w 0x27141c2853b011e 0x282c53789f10892 0x1d4424989e0814f 0x2f6c2b085510ace) (w 0x191c0e684050b1a 0x1fec4fb8a6f014e 0x27141c2804f0ffa 0x29e57f88b71312)))) (q (q (q (w 0x34622f86390579 0x5405480771201 0xc8c0778285013a 0x14c400c865b0192) (w 0x5fc2c686e10a3a 0xddc27884050066 0x2f6c2b382f28067 0x1fec0bf8a6f0b1a)) (q (w 0x396c1fc804f014e 0x9641e980330ac2 0x12ac4cd89c5070a 0x12d44c484f106ee) (w 0xce25b80d113b2 0x23dc0d280c713c1 0x11243fd8a6f011e 0xe1445b8aff009e))) (q (q (w 0x1232047c989138a 0x1dc066847f01de 0xa7404a80cb00fa 0x190c0f0808f0356) (w 0x3444ec803307ee 0x12ac4cd8259096a 0x12dc4e284f106ee 0xbc016840c8067)) (q (w 0xce0e38032811f 0x20243fb84371aed 0x1ac033857f0f0a 0x2560f982da80d7) (w 0x85204ec2b50199 0x188a053c29d06f2 0x2a60fa82e101f6 0x312063c1f30d35)))))) (q (q (q (q (q (w 0x7cc17040d188c6 0x15ac0e98b2281a7 0x8841194153860a 0x7d410e8291050a) (w 0x7b4119415b862a 0x58616e82b305c2 0xb8415a81f30029 0x5fc27b418585ba)) (q (w 0x7d4189821c834b 0x328412f8e1e83ab 0x15a432f8745143a 0x15d20f0c70b0df2) (w 0x2d6c377862d037e 0x846377830d0c5a 0x9fa109c5070f2d 0xc7a110c0c903da))) (q (q (w 0x8be03d822b03e6 0x96633781ed17a5 0x582078c53701e1 0x97e60c86330942) (w 0x306004807d0181 0x8cc3a882911509 0x88c69886dd0566 0x4400680cc84ff)) (q (w 0x8841a3400d8026 0x9340a74011853e 0x7945d44013848e 0x106412c8b64848f) (w 0x36e45658bc0849b 0xd1413b8291050a 0x9de21c8cb284b3 0x39b215ec19311f1)))) (q (q (q (w 0xa1469142df853a 0x163a179c1a9069a 0x73431d814f0782 0xcbc00685250e96) (w 0x1d84115829f1a66 0xa942f1800c839b 0xbde3b08d330966 0x20c062887b0d71)) (q (w 0x73405c81ad08ce 0x8ac14f8d3305ee 0x18cc03041cd8ec2 0x88c6988a410dc2) (w 0x32030c75b03ea 0x199c3b0867503f2 0x1ec040831683f3 0xc4c59c81f885ef))) (q (q (w 0x7e614f87610cce 0xb6217ccebf0ea9 0xb8416e87550ed2 0x2c5a16cc6dd05f2) (w 0x2fdc0be8b650e3a 0x68463880c30516 0x5f61838c2a8187 0xa2e03b807d094d)) (q (w 0x2d9404dc1ed0135 0xb6616c82dc85f3 0xe7c0c5800f027d 0x6c2007c05b0742) (w 0x1f4062431581e6 0x159408e800e862f 0x1d4438d874b0452 0x1d843a9866d046e))))) (q (q (q (q (w 0x94452c8370801f 0x19840e18c42823b 0x8de25082e08453 0x293a128c1ed1539) (w 0x5ca197c65f0e92 0x1964527433584ca 0x13219dc50f010a 0x1b7439e43539b3a)) (q (w 0x19c4144800c86af 0xa2635c86b10db2 0x86c2d9819f1311 0xbfc383419f938a) (w 0x115c230800c86b7 0x74c5078028801b 0x7ec72580151daa 0xa60fa83050ad6))) (q (q (w 0xa2666a86370511 0x393c38983390045 0x64c6a38caf10ce 0x262011c50f0ca6) (w 0xcac735873b0efe 0xb84128873a8133 0x194c0b8435d8dba 0x1d9c04c41718df2)) (q (w 0x4440d082b88133 0xd7e02681888573 0x3b043a743618776 0xdc616e82e10dba) (w 0x70a1bac285068d 0x351c0b389c50202 0x365c73589d90fd2 0x12b41ba81fd11ee)))) (q (q (q (w 0xd2422181a1116e 0x2fa436e87090e32 0x59e19584d504ce 0x31c08e81c30361) (w 0xa40fa87d683fb 0x70c0d880cc8053 0x1dac26a81fc8363 0x20a20fec9ab02ce)) (q (w 0x31c60081c30dba 0x28a133c1a10656 0x319457f80b5034e 0x31c0e18c4306c6) (w 0x1114765850f0326 0x12b4133898911ee 0x59c3b589d903fa 0x28e4d584d50656))) (q (q (w 0x335418087170511 0x2d63b5863f053e 0x59e088835d1801 0x341a0fec02706d5) (w 0xacc0f68233153a 0x44460082e10dba 0x8a144c4d504cf 0x23dc01489c5033e)) (q (w 0x2d44ec84450512 0x13542b780011312 0x26ac26f87410e42 0x310a011c0a311b2) (w 0xd5c009802d0062 0x7b43018a9d0412 0x31c170811d03ea 0x2712009c1111802))))))) (q (q (q (q (q (q (w 0xb60f281f50776 0x624042845906a5 0x1be432985690776 0x28c205aca0b0a1e) (w 0x1b841ab84a30c3e 0xcb4144c2db05c2 0x8521a9c46b106a 0xf840db80fb1aba)) (q (w 0x2a7419482c7050a 0x2d44e283530606 0x20fc196802d1d8e 0x20d441b87ab0f1a) (w 0x11ac41d8831105e 0x111400988f70a1e 0x276425689891d96 0x26ac0cc89cf09aa))) (q (q (w 0x1bc405188d901ca 0x12bc17280231372 0xd405880c48047 0xc7c10a88c70d46) (w 0x370c539807d0c7a 0xb6c11b813b002a 0x7b40d680c70fae 0xa7c1168cd702ce)) (q (w 0x28c011876b0c7e 0x11ec25784d505ca 0x2784172825e8047 0x2a3a011c4af0046) (w 0x7d40ad87d70102 0x189412d8360805b 0x32bc41788370e26 0x15246cf88671c9e)))) (q (q (q (w 0x6c201ac5b30ca6 0x28e182856b03f6 0xdfc2b386510589 0x3b2c54c857510ce) (w 0x309c4c48aff057e 0x28c4dc802d0c42 0x20fc4fb81f50fae 0x3bac6cf8831138a)) (q (w 0x22dc28781930896 0x135415c826f11ee 0x1c2c27088d90dde 0x1dd417289df13b2) (w 0x12bc4d580230e82 0x2c60d0837c8147 0x138446c850f11ee 0x10d4519846c816b))) (q (q (w 0x24403e81648277 0xc7a0b2c1a11dfe 0x57a02ac1f300aa 0x7d41bb8a770aaa) (w 0xbf40f6857b026e 0xad43eb80db1886 0x11ec02a801501da 0x15618a8301053e)) (q (w 0x15ec215841f02bd 0x4dc62182fd118e 0x5407682b501b6 0x15425484bb018e) (w 0x11ec0008315163a 0x2f9a02ac29f0162 0x36e4c488b715fe 0x32c0f686ad063d))))) (q (q (q (q (w 0x3bfc048807d16ca 0x32e14f81a704de 0x16dc4e0821103c1 0x29bc38586f90ad2) (w 0xbc10b40ed9416 0x271418981f503aa 0x22dc665882f01da 0xa7c4b789cf0196)) (q (w 0x32c06380cc8197 0xa7c05888f71312 0x32e4d589b9095a 0x32c076c10b14b1) (w 0x2d44ef874100aa 0x135c26e84d5053e 0x26ac4ef84e111b2 0x12bc01180a305ca))) (q (q (w 0x3b2c3ff804e80ab 0x14644c484170822 0x123c0b584ad02ca 0xc544ec896f139e) (w 0x2d94060809a8147 0x69c14e8eff0122 0x20fc74781248137 0x2d643688630f56)) (q (w 0x241c1a080370695 0x1d543a982ed0e36 0x1a2c13e86511bb2 0x1bbc2b480b51916) (w 0x30631080f30016 0xd0c62580310429 0x7d436e87511886 0x25bc06089c50446)))) (q (q (q (w 0x26e407980090016 0x194417c4009862a 0x240a005c68b04b2 0x27dc36581250582) (w 0x21b443180b50f56 0x22dc57f80090016 0xc544dc86210dde 0x2764765809b074a)) (q (w 0x241c3aa4009862a 0x219c632865106c6 0x28c45b8aff033a 0x3cc4f0852d02ca) (w 0x262476589d9088a 0x22005c315095a 0x13fc286880901fa 0x111400b896f139e))) (q (q (w 0x64c4ec84ad1312 0x2ec06d400991ee 0x293c3e989b50502 0x322c12e890b0f02) (w 0x20fc4fb832d0b5a 0x219c2a48831106a 0x2c47b81930012 0x135c26e896f139e)) (q (w 0x26e4310805513c2 0x262476589d9088a 0x138446c8315095a 0x12bc4d5802313be) (w 0x31c08e400989aa 0x932004c0090017 0x2404dc1f90ec2 0x8c4ef84e111b2)))))) (q (q (q (q (q (w 0x12bc02a89e11356 0x1f4053400985ca 0x12ac004402383a6 0x15628780348013) (w 0x6dc16383030511 0x6b414e828b042a 0x111437887d701ca 0xcb441d878d1d96)) (q (w 0x26e40098ec7106a 0xb44c48ac503ea 0x23640cc80090052 0x28e4d5806113b2) (w 0x2d657f8ccd0249 0x8540db83cb058d 0x28c05a829d0516 0x20ec3d5878d1d8e))) (q (q (w 0xb43788989158a 0x2403080291372 0x3944d5819913b2 0x1860fa87d711b2) (w 0x26e40168d8f1311 0x2c00480a382a6 0x276403089df061e 0x18646c89ab0332)) (q (w 0x66a009c2670025 0x143c042834f009a 0x20e400988f71a8e 0x29bc505832d0212) (w 0x194c678882f106a 0x27842228ac50df2 0x12b40cf825f1312 0x6644ec89cf0012)))) (q (q (q (w 0x53a026c8d9138a 0x1344d540c18102 0x384527404d80c2 0x29bc19683831bb2) (w 0x1b2c386870f0c52 0x2b0441788350d86 0x11145628b07155a 0x32e4b789cf1312)) (q (w 0x664004819f095a 0x36e18786ef138a 0x18402689df13b2 0xd3a026c8d91356) (w 0x351c287808506be 0x62a030c6530df2 0x14ac2548a1300b6 0x18447b81111802))) (q (q (w 0x282c19681091072 0x20bc41a883714de 0x26242228ac519e2 0x194c46c8199139e) (w 0x97c4f084ad138a 0x11ec0cf84ed07fe 0x1344d589d90012 0xacc76285ae80b7)) (q (w 0x332030c2db0dc2 0x1840e58b1d00c6 0x2d414e828b042a 0x2624562883b0f56) (w 0xe640fa87d7005a 0x6644ec800907fe 0x23644d5805b01ca 0x28c005404d809a))))) (q (q (q (q (w 0x1344ef830f01b6 0x26ac00488d90332 0x36743c8404d93b2 0xeec04288390712) (w 0x67c37c86530312 0x143c22289cf138a 0x3b2c144405b9416 0xcb402d81f50052)) (q (w 0x7dc4178835106e 0x2624009844511ee 0x301c27d89e1095a 0xcac4ec89ab0012) (w 0xa4414282088027 0x132014c0b10222 0x117460640138026 0x1c2c2878c9e80b7))) (q (q (w 0x18e294822880c3 0xb6407d82c10249 0x2bfc626836300c6 0xb7c3d58a93116e) (w 0x2b14181883b1066 0x67c37789890196 0x271403089e1018e 0x276401488f70326)) (q (w 0x3552031c4ad0012 0xb44c48d8f057e 0x76a051c0091372 0x28c18281d3141e) (w 0x276400582230dc2 0x23dc03181f50326 0x13400989df0052 0x9441a3400b9356)))) (q (q (q (w 0x444026c2e10027 0x1dac14f804c80c7 0x31b439a840e8147 0x85401c803b1886) (w 0x1f414f8a9d03da 0xa7c1a380a3163a 0x1dac03181ad0ed6 0xc7a01cccd7053e)) (q (w 0xa7c11580830026 0x1e24046814c8027 0x142c3da843d088e 0x2244488aad0a06) (w 0xc3c37789050e16 0x2784296800e811b 0x273c0048989011a 0x8ac060400f92de))) (q (q (w 0x5c0e58235001e 0xacc0f680150466 0x300417086e3056a 0x3e14f8111018e) (w 0x5423180b9062d 0xad412781950a52 0x5616e81611c56 0x60423180930189)) (q (w 0x344463408d832a 0x1c6c127866d04e6 0x2343a8874b0ea6 0x6b400a8b1d00fa) (w 0x106406380f1039a 0x168c4f08761075e 0x66414f800f11ee 0x3944d5803913be)))))))) (q (q (q (q (q (q (q (w 0x18a007c00b11b2 0x56005829f0ed6 0x85c0d68077021d 0xa7c0fa81d519ae) (w 0x2c00780150626 0xb1c1538100802b 0x75410b81b7021e 0x2414448878d03ea)) (q (w 0x544ef86ef061e 0x3c0fc831313c2 0xa7c4d588d901ca 0xcac6bc400f8016) (w 0x3c0058015853e 0x25c0e582548073 0x7b415a8209019a 0x3ec06382e105ba))) (q (q (w 0x187c41d87ab024a 0x31fc4fd85490606 0x64c14f850f0e16 0x2bfc223802911ee) (w 0x262404d89e1116e 0x12fc63a86b280c7 0x11b464e832f0ca2 0xb44ff89c50df2)) (q (w 0xa7c4b789cf1372 0x187c63f830d060e 0x2438586ef13fa 0x18c029822b0a1e) (w 0xb7c0fb882f1416 0x26c4f08c7f0606 0xa447b81930dde 0x2463f82c10012)))) (q (q (q (w 0xa447b81930dde 0xe44ef809b13c2 0xb944d5800b001e 0x1dcc1a840098956) (w 0x3e10782e08017 0xa614e828b0429 0xb6377830f0409 0x2201cc75f06b5)) (q (w 0x32a402d4009895e 0xc3441f89f7065a 0x363c4188835060e 0x18842b48445158a) (w 0x16f42e489b080b7 0x1be407c8a1080c7 0x1de310879f0ca6 0x8ea03ec5b31b25))) (q (q (w 0x31cc63f408d874a 0x20bc65b40938326 0x236413780a9116e 0x2944ef877509c2) (w 0x14ec3ef8507138a 0x26244cd89e113b2 0x2a43d1409b8012 0xa0c07289c5024a)) (q (w 0x40c28b88d915fe 0x63451381a90356 0x26ac00489891336 0x91c71940b193c2) (w 0xe1432980b594de 0x7d472482e08173 0x7f474f40c182a6 0x46c0a340c5838a))))) (q (q (q (q (w 0xd6440e8021093a 0x15fc096884f0766 0x1b5415482ab0926 0x1eb406282c70da6) (w 0x39418787bb0fde 0x386c6e588090f96 0x1ec43ed87fb15aa 0x2e42608515110a)) (q (w 0x271410d83850506 0x273c4b788f70182 0x244c4899b14ba 0x37c4ef870b0dde) (w 0x862b789e11356 0x16a4113867700bd 0x15ac18281f51c96 0xa0c28b802080bf))) (q (q (w 0x26244cd805f138a 0x27644f0809b0012 0x16b4143823c8043 0x20f4430889b1206) (w 0x130428a872d110a 0xa0c71485690172 0x306310870b0dde 0xc40b4833f0429)) (q (w 0x70c246803b006e 0x492018c8d905e6 0xde45b8aff032e 0x1e3416381b70052) (w 0xc3c61388910f56 0xc437789d901ca 0xa9c15a80fb1c92 0x353c16d8a4105c2)))) (q (q (q (w 0x13a014c0df13be 0x194416f82c506fe 0xc2c40e889d1942 0x38542ba83670ace) (w 0xc0c18782bf11b2 0x22143fd883d1206 0x23dc08185170152 0x266c52e89cf0052)) (q (w 0x278438586ef0012 0x26e431089891d96 0x7d406f89df13b2 0x3b2c06089c50053) (w 0x277c05880211372 0x25bc04d89ab01be 0x29744f089d9139e 0x244c484d51336))) (q (q (w 0x27143ef89aa8043 0x244cd80a501be 0x8617280208063 0x1c041f783eb13dd) (w 0x20744f3403b89ce 0xe2c09881890d9a 0x2b454e404f8a0e 0x26ac0d1866b068a)) (q (w 0x7042bb409b81be 0x4941c6846900ea 0x26c47b8103092a 0x3943c987ef006a) (w 0x25bc01d88090332 0x13c2b486f1139e 0x218455a883d0f46 0x32dc45b829d0ca6)))))) (q (q (q (q (q (w 0x26ac28387a1105e 0x244cd89df01be 0x236419582de806b 0x22dc4ab803509b2) (w 0xe943d0882f196e 0x26ac28380011372 0x244cd89df01be 0x27140cf82e513c2)) (q (w 0x244cd89df014a 0x20bc65b8956806b 0x278428380a902b6 0x165a01dc0091336) (w 0x221453789d703d6 0x13e40487c10666 0x2b6411981631c91 0x2b65b283450522))) (q (q (w 0x27ba060c7210005 0x4c2065c3eb07ce 0x346385838b0a2a 0x36e040812b151d) (w 0x30e2078c1f502b6 0x13c59588991096 0x194c38585070a72 0x3442b485b30c42)) (q (w 0x273c4b7806d009f 0x32c004899b14ba 0x194c31085b30ad2 0x1b5a07cc6ef13c2) (w 0x3a8420488970576 0x15a407c85110986 0x266c52e80c11372 0x278438586ef0012)))) (q (q (q (w 0x271401d806c8183 0x276401080350182 0xfbc065402185ca 0x23dc14e809a806b) (w 0x7dc30088b712ae 0xb943d0882f1d2a 0xc44d589890a0e 0x27140cf802101be)) (q (w 0x244cd89df014a 0x1e72018c9e113b2 0x29bc56788611c16 0x28aa01dc43f109e) (w 0x26e0c48131103a 0x244dc81c700bd 0xaa052c9ab138a 0x157c27884f5015e))) (q (q (w 0xa41a2834d09d2 0x333401b402b853a 0x23dc46c802b01ca 0x2c4014851709ea) (w 0x15bc0e381f50152 0x1eac44289c5014a 0x20dc30789ab1122 0x1c2c3778729111e)) (q (w 0x276401089e10062 0xa6004899b1312 0x26e4015c2e500bd 0x2964e2800900bf) (w 0x282c20d832d0c89 0x18843c78885111a 0x273c4b780a50b92 0x2764010899b14ba))))) (q (q (q (q (w 0x244c489e10e16 0xc4014830d060e 0x2714004802a814b 0x24740dd87c28057) (w 0x3b2c1b28ba1050e 0x2104196802b1372 0x222c4468a0b1526 0x189c21f8725110a)) (q (w 0x266c52e89cf014a 0x1c2c4ec86ef0042 0xc1c004898913c2 0xa60188029061a) (w 0xa44e282e501e1 0x3ec1c381728053 0x369468f827b05e2 0x27c4505880701c6))) (q (q (w 0x144438589cf110a 0xae004899b08ee 0x369468f827b02e5 0x29628889f11416) (w 0x2974015879f00bd 0x271401889d90042 0x244cd802913c2 0x26e4015878e80bf)) (q (w 0x271438587210006 0x266c52e802900be 0x278401880210012 0x2d4442402993b2) (w 0x194c38586ef0e52 0x26241c285910436 0x5c2015c0091336 0x293c0b98deb087e)))) (q (q (q (w 0xb94056405f8e16 0x1f7c4d584ff09ea 0x266c141851711ee 0x236402f82570012) (w 0xac1878307061a 0x144428a8517144e 0x2624141821b0fbe 0x244cd89cf12de)) (q (w 0x9c166402b8b22 0x1f419080a1121a 0x67c4dc86210ad2 0x1c2c39089cf0006) (w 0x2c4428a83a50b22 0x22144458a0b1082 0x9e37780091336 0x17e3cf80031371))) (q (q (w 0xa40158721004e 0x266c52e80210062 0x9e4ec89e10012 0x3a8444b89f700bd) (w 0x2974014802b004e 0x1c8401080091336 0x864ec89e10062 0x9e004853b0979)) (q (w 0x26ac3b182e504fd 0xa64e28021004e 0x4fa015c0090979 0x289c53f8187020e) (w 0x1c74023853b11ee 0x2c9a018c7630ea2 0x4940d5800d17ee 0x63c1d887a3006e))))))) (q (q (q (q (q (q (w 0x236407280310206 0x2624004899b070a 0x19443a8871d008e 0x35b401287630ea6) (w 0x27642de85910ea6 0xa401587631312 0x7945e9400d8042 0x26e41988bc90ca2)) (q (w 0x6e440d872d0066 0x13fc291851f11ee 0x16440158763001a 0x262401480091336) (w 0x20c045400d8042 0xb9454081a3053a 0x10cc22587b5116e 0x6640eb8ac11122))) (q (q (w 0x9637780e5061e 0x88c15a82f702b5 0x3401082e50e82 0x33f44fd4029938a) (w 0x27f2015c44b033a 0x398c45b403199fa 0x14cc0cc88670896 0x35b4136861f0806)) (q (w 0x23644d584ff0ca2 0x67c20989531dc6 0x16547708a090002 0x301c06f8c1919d2) (w 0x27644ef8a370e2a 0x70c1b640338e82 0xb6c5208d4f0cf2 0x13fc17280ad03da)))) (q (q (q (w 0x138446c81a10a76 0xa42c884d50066 0x11e0048021001a 0x17e0b28e490309) (w 0x2da41b980f314d1 0xda203ec0fb030a 0x1fbc092832106aa 0x20243d5883f1d4e)) (q (w 0x20ec418838d079a 0x67465b8b291cde 0x17c03e88b70896 0x273c4b7804705ca) (w 0x18840cf86ef074a 0x266c39080031372 0x236426e84d713b2 0x164426a803309c2))) (q (q (w 0x24010800d0052 0x4942348320808f 0x20ec41887ab107e 0x29c19381e280fb) (w 0x69c14e82df182e 0x152445b89570866 0xb0c0504083996e 0x20c418807d107e)) (q (w 0x39bc40487ef05ca 0x23dc08181930a12 0x137427088d9008e 0x266c4e7896f09ae) (w 0x26e431086ef074a 0xcc4ec87210006 0x34014859109aa 0x3403680090042))))) (q (q (q (q (w 0xcc2ca8c6c8007 0x244061403393be 0x1084229845500fe 0xc0c56040478342) (w 0xa14225819d068a 0x68402f80ad116e 0x20c415f8bea80ff 0x112c0ce8e951582)) (q (w 0x1fc3308047116e 0x23dc01288d905ca 0x67c00184ff0a12 0x164401986210de2) (w 0x44dc80210052 0x2764004899b001a 0x5544098660808f 0x23dc1a2805f16ca))) (q (q (w 0x6640c9829d11b2 0xac01888b7031a 0x72c01e402b93b2 0xdcc0798081012e) (w 0x23dc012818511b2 0xac07d810302c2 0x266c37e804705ca 0xcc31086f10006)) (q (w 0x2401080290b22 0x3400089b913b2 0x2932000c00d00da 0x35ca001c1430872) (w 0x3623b879b1576 0x26aa010c38d00e9 0x68445f4025874e 0x401380248053)))) (q (q (q (w 0x7b4040831e804b 0x28c54e8e490057 0x41c54340318456 0xa4c201816117ba) (w 0xa9463a88c70d02 0x13843bb89e10b42 0xc0c01889df0a6e 0x244cd8381068e)) (q (w 0x26e4378829f0456 0x222018c8d900a6 0x1dac4f089df0a0e 0x23640cc80310ec2) (w 0x244cd80250002 0xa401580cc8063 0xa7c115803107aa 0xb940128001045e))) (q (q (w 0x7540408e488057 0xac172829f0632 0x940368001004a 0x335c00981ac804b) (w 0x4e4ef876b002a 0x36fc0e08c73058d 0x244cd89cf1b56 0xc3419740158dde)) (q (w 0x1d844f082c7010a 0xe2c377896f002a 0x14246d58dbf0382 0x39c004899b139e) (w 0x369448c8dab1b7e 0x282c41d849f0d92 0x1e8c3d587dd13e2 0x64c08189cf0f4a)))))) (q (q (q (q (q (w 0x271414f88f70a12 0x9c009899b1912 0x2400080250a76 0x1cbc46c40159372) (w 0x4c4cd88f70a12 0x9c00480250a76 0x92c14d402b8002 0x53c45b81e3034e)) (q (w 0x39c092806500d2 0xac4ff8dbf002e 0x369448c849b0d9a 0x64c08189cf093e) (w 0xa7c11588f70a12 0x4c4cd8c89138a 0x26e400480250a76 0x40138053002a))) (q (q (w 0x142430b88d8802b 0x9c009899b11ee 0x2400080250a76 0x197c18687788057) (w 0x1bbc3858539010a 0x1d844a384188063 0x2bec6d5803113c2 0x27dc417889d0056)) (q (w 0x5440b89f1103a 0x40c4b780531372 0x8ac47b85090326 0x266c64489c5053e) (w 0x9429d80270026 0x752009c0090002 0xa7c00981f501b6 0x4e17280270002)))) (q (q (q (w 0x1b74328848305b5 0x1b4427f87510ea6 0x2cf46b9811913c2 0xdc3d189f114de) (w 0x390c00588d901ca 0x40c4e28c89070a 0x244cd802511ee 0x262400989ab0ee6)) (q (w 0x2cba00ac001053e 0x85c017808700a2 0xc4c0fa81d50016 0x26ac000829f002a) (w 0x26ac25a82e50026 0x70435f40018026 0xcf452f400b837e 0xf7a009c343050a))) (q (q (w 0x56270890513f2 0x2b44759828516c9 0x9e7438cfe804b 0xd241a682851539) (w 0x2bdc1f688308057 0x202a017c4450a86 0x278a019c5130252 0x276c0bb89c70fbe)) (q (w 0x2ab201bc1b3133a 0xf6377830f09c2 0x235c46885071b3d 0xdc385803d1196) (w 0x40d980090306 0x23743ef88c8808f 0x22aa029c8d711a2 0x22c445d88af0fbe))))) (q (q (q (q (w 0x254a02fc8ad116a 0xb6c33d86dd079e 0x2a740bc81ed04ea 0x1a60098347009a) (w 0x1a92007c00f0099 0x194406b898d00e2 0x3ec1d081790862 0x20ec41787ab001e)) (q (w 0x1a426a83ff0a96 0x1c1c0c681b306b6 0x52402982e50ece 0x60c00081b30012) (w 0x16f427088de809b 0x267c46e8071070a 0x11c4e489dd131a 0x6cc004804d006e))) (q (q (w 0x8c2026c18d0002 0x3ec3fd82e114de 0x16f436286fb076a 0x1c42248653070a) (w 0x25f44d789a3131e 0x11c40d6804d1352 0x2400081b300be 0x1c1c172800e809b)) (q (w 0x2a62007c0010ece 0x267c03883850b7a 0x11c4e489dd131a 0x40d980090306) (w 0x268c141898e808f 0x11c4d4897d135e 0x13427f817b001e 0x6cc00481ad00be)))) (q (q (q (w 0x25ea007c18d0002 0x26644cf88cb002a 0x2c5818578802b 0x21419c89b10752) (w 0xfcc1ad81250d76 0x1eac41f89f11416 0x20ec418882f05ca 0x11ac1df8b290d2a)) (q (w 0x270c47784450206 0x1bec0d98961137e 0x357c4db400b81ca 0x12c1ad80670f82) (w 0x1cb441782e5024a 0x207c40d89f10f56 0x272c47a849f0206 0x2c3ef838512d6))) (q (q (w 0x82005c0e50df6 0x15a470884950036 0x1fc44bf84690de2 0xb943c4879506b6) (w 0x20f40928dab1d22 0xc1df87a3105e 0x261c59686530f42 0x2c4a889831302)) (q (w 0xe37d81b301ca 0x2e47d81031bcd 0xc4e489dd131a 0x1d9c6c487070b62) (w 0x2ec0c681b30346 0x14c00080090292 0x240a4800f0366 0x68c47540038002))))))))) (q (q (q (q (q (q (q (q (w 0x268c00dc2830a2e 0xc4d4897d135e 0x40d980090292 0xbc4c64003801e) (w 0x138404489c913ba 0x2400a8053061e 0x8637780010366 0x232c4bd84450079)) (q (w 0xbe283870b1332 0xdc01081a31b11 0x4007818d0012 0x6c4c740038006) (w 0x26a44be89af1346 0x6cc004800f0006 0xbc00a40038002 0x276a007c99f133a))) (q (q (w 0x6cc283802110a6 0x56004800f0002 0x43b382e50055 0x362400540038006) (w 0x232c0cc800e8017 0x237c3658618801f 0x16f41028ac50037 0xc3c2708385088a)) (q (w 0x25dc4ee898d0dde 0x14c00a80371392 0x6cc0048003001e 0x3c02981990002) (w 0xc00081b30012 0xb742bf8b5e801f 0x31416382a70556 0x20243de82e50fe2)))) (q (q (q (w 0x309c27187590f12 0x1fec394872715aa 0x2e444287a30fb6 0xe1437d85bd01ca) (w 0x1454288870b0dde 0x26944ac830f0506 0x2aa00ac1b31346 0x5c2c38e3f0db2)) (q (w 0xbfc1d9835906c6 0x1e2417281230fe2 0x309c271861f1342 0x22143fd87290e4e) (w 0x145447580150172 0xc3c38585170a22 0xa0c37d83850dde 0x263c46682250b7a))) (q (q (w 0x26bc4d18959134a 0xc00789a912fa 0xe00081b30012 0xffc32885b102dd) (w 0x165467484ff0e0e 0x3e38a87570ea2 0x560018001088a 0x2ca40d680511b01)) (q (w 0x5ec5a9811500b2 0x9b415a8a1501f6 0x2edc1ff83711ada 0x33a4741824919b2) (w 0x5240d987510b2a 0x2e44010c7150eae 0xc0d980151386 0x37b200ac0090002))))) (q (q (q (q (w 0x52015c24902ba 0xe1401040158332 0x240a481b311a2 0xac45e40218002) (w 0x400a80210326 0x34b200ac0030e2a 0x28545a9811500b2 0x35b41368ebb056a)) (q (w 0x9245db83ff06e2 0x165467484330306 0x6643ab81b3001e 0xc00a89871192) (w 0x254a007c0010012 0x5ec08b82e50072 0x165466c84f306e2 0x43ab81b30ea2))) (q (q (w 0xc00780090e2a 0x15c00d802c801f 0x16f41c284450332 0x3764070401589c2) (w 0x29bc19683831bd6 0x1b2c386870f0c52 0x2c1c41788350d86 0x13842a5803d1582)) (q (w 0x16f40cc86ef061e 0x25544c9899d088a 0x40d980091332 0xb9411c835a8037) (w 0xc3c2708d8f1362 0x2c2a010c1b3138e 0x23e407d81a3104e 0x13fc28485db035e)))) (q (q (q (w 0x25cc4dd85690d32 0x52015c039070a 0xe401586ef184a 0x5607285bd088a) (w 0x10ac24a80fb06e1 0x1b743a88ded0ca2 0xb9400a402b9956 0x560cc87410042)) (q (w 0x138454b861900ad 0x127c47a40218332 0xd3442781a3103a 0x10f421a829d083a) (w 0x26dc2b480210306 0x17d44b587410072 0x13840d989c30dfa 0x1c1c2d8875f0332))) (q (q (w 0x6cc4e18b910ebe 0x276c000800905ca 0x6c0008003002a 0x3745854015801e) (w 0x377c07d890700e2 0x6bc2ed8751117a 0x1a641b184ff0a12 0x18842b484d512ca)) (q (w 0x231401c88cf00b6 0x23442de8385088a 0xb943af86ef0366 0x6e00080091196) (w 0x14dc29782fb19a1 0x861a481af02ae 0x6743af88bd1142 0x6cc00d818d0326)))))) (q (q (q (q (q (w 0x5446d88d70002 0xf200ac00f0006 0x6bc38481a30306 0x13fc28488e70faa) (w 0x7c003401b8332 0x1ed43d682c7029a 0x414081812d0f1a 0x20ec367870f01fe)) (q (w 0x134439780270296 0x3940cc801b0c2e 0x244bd89510002 0x2324270830f0dde) (w 0x3c00180151316 0x11e401d806a800f 0x2d9c5228ba9024a 0xec40f287a30ff6))) (q (q (w 0x1c24328800d05b6 0x1d443a980fb0dba 0x1bf4072875f0bb6 0xc3c37785bd070a) (w 0x268c4d2895909fe 0x3c11289a90366 0x244be898f119a 0x3600380010006)) (q (w 0xe140d985690055 0xb9401c40158ebe 0x268c2de80151342 0x263c00689a90366) (w 0x4001800912fa 0x1d7c010400d800e 0x65c0c788af11d6 0x1c466800d031a)))) (q (q (q (w 0x40d98003001e 0xc25c80008007 0x1e25b80008007 0xe00084b70005) (w 0xd1a006c1491339 0x13ec3b383490026 0x3e0d989c70656 0xd24141851711e5)) (q (w 0x1f7c1128a1b0656 0x60c6cf4013801a 0x1cec0c681a70e12 0xcac27d87670692) (w 0x4c4be898b0a0e 0x6340054013801a 0x26341958349004a 0x4c4d789e31452))) (q (q (w 0x1a42005c00f001a 0x8944c588f9057a 0x2c3af8c07004a 0x40068003001e) (w 0xb9400084b90012 0x3e10c87068017 0x6340c181031651 0x941a4844311ea)) (q (w 0x3a009c7670656 0x277428380130132 0x1d9c5f48c070e32 0x276c1d2838509f6) (w 0x2c4e1823b1352 0x400680030366 0x743bd400b8012 0x27943df879d08f2))))) (q (q (q (q (w 0x20cc4f880491526 0x2a642a48041105e 0x3e22285bd070a 0x90a005c0070015) (w 0x187c6cc858f03a6 0x13e42438a111542 0x822009c72109aa 0x6845e180290522)) (q (w 0xdec0478e4c8037 0x216a00ec0f303a6 0x4c00e824301a6 0x264447482ff07aa) (w 0xc086870b1a8e 0x255400586ef0e42 0x6cc4c985bd132a 0x4e22280090002))) (q (q (w 0xb6c5b2820f068d 0x1d443a986dd176a 0x37b43848332803f 0x194432a865713ee) (w 0x13fc6b588671062 0x16c26e84d7003e 0x23a445686210326 0x9413787071322)) (q (w 0x4c4cf875f0072 0xc4bd85bd088a 0x6cc4c9899512aa 0x12e400080090016) (w 0x4e0008009131e 0x334010c1f31a9d 0x9ec19d402987aa 0x20bc4fb8a0b15aa)))) (q (q (q (w 0x142358afb1062 0x1bec37781030326 0x5f2015c5070e16 0x27ac0b980eb09ae) (w 0x282c56a80e904f6 0x20c441789f713e2 0x1c456982d518ca 0x1c2c37d86ef033a)) (q (w 0xb6222802b0a0e 0xa740b2828b059d 0x135434289fc805f 0x18c505801d1942) (w 0x2b4c016882f0b62 0x5c017805f033a 0xac47783d50052 0x268c4c08507088a))) (q (q (w 0x6cc0048961137e 0x1bbc39080030002 0x1c2c00986fb0e82 0x594014402b8016) (w 0xbfc032821c805b 0x3a9c4bf81e5024a 0x1b441e6804f0b2e 0x126c067819304ee)) (q (w 0x27cc37d8b2d11ce 0x27dc0ec82131096 0x20dc283870b112e 0x1eac44c8819113a) (w 0x260c3298539113e 0xa201ec6ef0fbe 0xb7a017c3d5005e 0x11ac34487270606))))))) (q (q (q (q (q (q (w 0xa7401788e7007a 0x27dc41b8cb71156 0x1f7c29c8897113a 0x194c38586ef0a0e) (w 0x10940748aae807b 0x194c385879d0d16 0x145428885bd070a 0x21843fd88850506)) (q (w 0xbc05c805f0892 0xa0c2de851711d6 0xf44ac89a512fa 0x40d980090056) (w 0x1bec3a086ef0006 0x425c800b0026 0x97448582968057 0x27dc19685ad0d26))) (q (q (w 0x1a544188835107e 0x64c222854910ce 0x260431081030a12 0x12e44d888ef0b62) (w 0x8e401c80250e0e 0xf60d989a31392 0x239c020c75f0049 0xbfc00e4047931a)) (q (w 0xb041618245137a 0xed458584d50ffa 0x3ec0ce8071152e 0xbc014801b00be) (w 0x6cc00481a1035e 0x400587210006 0x1d7c00f87068037 0xe142de801b1b12)))) (q (q (q (w 0xac01e8009008e 0x13fc00080030016 0x11a00dc0130a12 0x4284801b088a) (w 0x6e01580130006 0x17a007c00f1bcd 0x6cc012875f005e 0x228c3af826e803b)) (q (w 0x64c0ce801d11f6 0x6c4f98009001e 0x2c009802b007a 0x1f2007c0010006) (w 0x20241c68ea70fde 0x2ca47378afb079a 0x64c002897f0a92 0x260c02380390206))) (q (q (w 0x1bf4377800f131a 0xac01e801b13e6 0x4001800b0026 0x69c14e8ac6800b) (w 0x142228183131a 0x12e401580030002 0x13fc00f40058002 0x26842d8897d002a)) (q (w 0x74401c87070972 0xac01e8005135e 0x400580030026 0x23d402089dc800b) (w 0xb6a007c5090a0e 0x2d940f68325013a 0x19444db82df0046 0x227447a8ca10062))))) (q (q (q (q (w 0x69c14e802d13ee 0x12640c18817103a 0x1bf4267896b1652 0xa2009c4dd09aa) (w 0x40c68888f5002e 0x1c2c09d83cd0026 0x272c4c386fd099e 0x52009c4dd12d6)) (q (w 0xe438389b70b62 0x560d989c30ebe 0x40c183830d0669 0x9a45558159193a) (w 0x544ee870b0026 0x270c37e89cb0dde 0x3e00789870366 0x67447a802f1169))) (q (q (w 0xc5c8800f0326 0x40d989c30016 0x144d480091332 0x2a5a001c005011a) (w 0xa002c4dd087a 0x4ea001c00705ca 0xdbc00140078a16 0x6d2000c2e50002)) (q (w 0xb9c0004003896e 0x2606f899c8003 0x263a005c0451359 0x3e02280098012) (w 0x79a009c127131d 0x13aa00ac5150d8e 0x4174817f0442 0xf0c06a8346802f)))) (q (q (q (w 0xb6c0f981508037 0x7600082ad034a 0xab432d8b1d051d 0x6a00fc001002e) (w 0x277c3ef89d90ed6 0x7c4cd809f1312 0x26aa00dc001002e 0x5c4ef801b01be)) (q (w 0x8e00080d88037 0x42ca8c6d0ad9 0x8c4e2801b13c2 0xda00dc01713be) (w 0xab40b6865b0166 0x400d82250e82 0x211c3fd8aee8047 0x13fc0f28073070a))) (q (q (w 0x2f416d800d02ee 0x28dc15684af0032 0x34744ed801d0b7e 0x8944e3802313c6) (w 0x400d81b3002e 0x15042698174803b 0x12bc00080d502da 0xca00dc01b003a)) (q (w 0x167200ec47709b6 0x418e40238562 0x8e0008022804b 0x189c014c4e30961) (w 0x7cc15b81da8057 0x196c08980cc805b 0xab4465828f01da 0xcdc272402f8002)))))) (q (q (q (q (q (w 0x1c2c5f0801d0a9e 0x85200ec9f70056 0x5fc06482b7050a 0xae00081f3027a) (w 0x298a016c02d0199 0x196c0bf802b0046 0xae0008017055a 0x40c5558a0b0529)) (q (w 0x185c13486c1105e 0x2c6400384cf000a 0x6641c2870b0a0e 0x71c25e400589c2) (w 0x5c04f801f0056 0x5e25c80078002 0x196c0bf80230059 0x1c17f8001055a))) (q (q (w 0x16143848d14803f 0x26344738ded0a12 0x9c40978303020e 0x138421380cd03fe) (w 0x16640ba82db0332 0x1bf41f4828f1192 0x6cc00d89810476 0x123c00f82ad0cb6)) (q (w 0x8e0008007002e 0x1d7c05e81210919 0x184579899f06c6 0x334474807308fe) (w 0x664270820d088a 0x26642cc81750486 0x640178017169a 0x264c1f4816d051e)))) (q (q (q (w 0x71c0d9801b0e42 0x7c156865b095e 0x1a015c001000e 0x13f4483402d82da) (w 0x37b42c181170e36 0x34dc3af802f817a 0x9c44ee81070063 0x1406681ff09ee)) (q (w 0x235c2cc817505b6 0x1bf41f4828f0032 0x6c39089c312d6 0xab432d84af038e) (w 0x1c0d98017169a 0xac016802300e6 0x9a011c001003e 0x1bec0cc84e10482))) (q (q (w 0xc40a080531b12 0x13dc13881070606 0x3ec06681ff084e 0x642cc817505b6) (w 0x5c01183e9051e 0x6c390802b005a 0x196c25781c70366 0x4003801f055a)) (q (w 0x7440178d368047 0x9c4475821f135e 0x38fc4be81ff09ee 0x26a42cc817505b6) (w 0xc1478019002e 0x8c4d1898f07d2 0x7c32d81c7095e 0x1c8400381b3055a))))) (q (q (q (q (w 0xe000856f0036 0xb42003c00105a5 0x416b40178002 0x6e00080f48033) (w 0x3da00fc00101dd 0x415640238002 0xb600082ae8057 0x13aa017c00101a9)) (q (w 0x414740318002 0xe600084f68067 0xa6201ec0010191 0x428040418002) (w 0x1260008206808f 0x1502025c0010a79 0x41c8404d8002 0x146000856c809f))) (q (q (w 0x2fa02bc0010b31 0x422640598002 0x17e00085c280b7 0x18c2030c0010bd5) (w 0x431a40638002 0x19e00082f480cb 0x982034c001023d 0x405b406b8002)) (q (w 0x1c600081f080db 0xfa2037c00100dd 0x42c940758002 0x1fe000832280fb) (w 0x722040c001039d 0x400840838002 0x600082208023 0x277a00bc07f002d)))) (q (q (q (w 0x82c4cd4085844a 0xc0c0db8030810f 0x19402d80cc8113 0x7c01180cc8117) (w 0x8c0408006803f 0xbc14f8d78811b 0x660408018811f 0x7bc0ee4081819a)) (q (w 0x4045407b80f6 0x62048c02b018e 0x20200cc0cd0046 0x6c00b402380ca) (w 0x660328018802f 0x1792032c2e90121 0xc0c58a408185c6 0xbac43b88ad1b12))) (q (q (w 0x17414f85cd0636 0x264437987411332 0xc27082e9132a 0x26444aa86f30102) (w 0x2022040c003132a 0x110443984d9071e 0x1c0c09a81910872 0x23a42b4865300aa)) (q (w 0x353c4c989791332 0x640f98d95011e 0x664040899d005e 0x255437980751196) (w 0xba44c886e9132a 0x1944c780030056 0xb403d823280ab 0x1fc00b80230106)))))))) (q (q (q (w 0xca00bc01b004a 0x31fc181808b0226 0x64c03a88d909c2 0x277c376804b0056) (w 0x1544cd89ab1372 0x122403640238006 0xca025c04d005b 0xbc015805b163a)) (q (w 0x8e02a899b0046 0xdbc4cc4055895e 0x9202dc0910046 0x218c465883f1d12) (w 0x111403b868b09c2 0x16cc3298621041a 0x26444c786ed00b6 0x1bfc048800d010e))) (w 0x12c0030046 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1548328),(1,229),(2,172884213976852734642395806963914888159240),(3,11946721428),(4,117656066457686),(5,1008874494372872279),(6,136903559970902),(7,1139528361791397984),(8,17181843496),(9,1117010362849034326),(10,115465033918169383254548559),(11,132504641314856),(12,12617564200),(13,1286293),(14,38094646038153790692425816555573628343108451426333),(15,1220742),(16,10671415336),(17,136354475270230),(18,123153825841192),(19,2535588431865492539136796390588438),(20,114852638899400974946377757),(21,179),(22,16980517013),(23,2072765),(24,1540260),(25,150),(26,287236245327364463160044789837),(27,76776087826070365180756065),(28,1343636),(29,888875104420059277859792461897),(30,1548462),(32,17181843616),(33,1458215),(34,16979533911),(35,11946795156),(36,1116996071815430264),(37,2072817),(38,2072724),(39,17114734814),(40,17114833116),(41,628946083992553136999522557980),(42,123159731757142),(43,135),(44,17114734752),(46,8121090120),(47,123155235438688),(48,123155235209244),(49,1425556),(51,53802659772108899043024988),(52,138552827412601),(53,131956697145449),(55,2576175541247500710423878053675037),(56,1148557009308385428),(58,157),(59,2576175539736601690325922993635401),(62,17181171857),(66,138546787582048),(67,117655798071382),(68,499749),(69,12617924742),(70,11946467368),(73,633878497536213752885870821407),(74,11946483752),(77,2576158207669025284393076144136262),(80,107598678099293235598630948),(82,8376949640861404143670190441709612),(102,9798992004),(104,38388006967746293205229647),(153,172884214037734629704050104026795040325661),(156,124826276911221665302241359),(160,17047003262),(162,1139536064412590180),(217,2040039),(222,16711024712),(227,1843241),(236,940940819941250617650820399181),(239,1026915284114505769),(240,34897343597550057887119129673395410492580658888748),(244,1022569908321504767206524207113),(246,11745419304),(249,11208286248),(256,9150666052579048063017),(257,7727890247903576009709022910128169),(268,8855486620552901754921),(273,15503605800),(279,132504641134632),(285,16107044936),(287,504463087085592613),(297,1080932088410931287),(305,1693419987123494985),(308,29319919527919614054105110),(309,136355548889129),(316,467979722856854997704817434656),(321,4685981958111276752969),(330,519972560685220440430326427030716512968734),(336,4686036011203483730014),(356,1032480380771010924905849700397),(357,277332120254960645426268094510),(362,31435650370187261385113608),(369,7646782895130054720405976321114141),(410,4095654600562530680862),(439,16712081448),(470,14093884496544566927454),(479,35666890756857257301090326),(486,15053020595190753755202),(510,136354475982921),(515,7895909093815544946774),(516,38388006967746293205286972),(558,14020088505353087230043),(585,108203546837467422681391177),(678,53801884909772013967171657),(685,1012738319093439253098075930628),(746,1117018059497611305),(754,1693419988264558693),(779,1585335794821480477),(904,12101532542244949114885),(918,3481959),(955,314474553190431071833931874336),(962,1842008532686258180),(975,14020097521898996146268),(976,124826276857169123925016663),(1007,4685981958111478079561),(1038,3514711),(1051,3514721),(1055,3416421),(1064,16980582632),(1130,14020088509751603200059),(1163,9298185900393027739715),(1254,14093884494344268259387),(1272,3383639),(1275,3416445),(1279,37783433323428041827393568),(1285,3383679),(1293,141303955292256),(1319,262470492037476332793191841836),(1330,107602515179684354985713700),(1335,3383655),(1358,16980091054),(1366,309521886338924839761984585760),(1383,3514697),(1434,37363895547520873333259524109595395623388837290013),(1449,117658348609669),(1457,4686036011203080994878),(1460,1458199),(1469,15503605935),(1498,16040476847),(1501,108203214782563847118823462),(1503,2251609936497299083896645445173292),(1535,314474553264218049228617269280),(1555,14020097521898996146236),(1558,14020088509750529450013),(1570,12101532530700077023273),(1575,1540287703248609299),(1576,139651466641528),(1614,314473646569911886701293961248),(1621,6567504816533865685065),(1627,1585329197751713809),(1634,37783433390988083753369629),(1682,13208670454141338443849),(1691,17114800360),(1692,12618144960200965808201),(1715,126036604642849102045700197),(1738,15503605895),(1765,262472305979671133941301526556),(1766,933445177517486532621052477519),(1770,1540300897388216351),(1812,108203546837467422882717769),(1814,107603142224867673034735652),(1893,9150666049822886010953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x23a40d682a30125 0x1dbc02089910dda 0x1d446584e11332 0x8c02a800d131e) (w 0xc0c556405b8006 0x15c456808b088e 0x232c270805b00fa 0x1dbc0208075031a)) (q (w 0x1bb43858999037a 0x8c0158991001a 0x16e0018055131e 0x80c03a84070f3d) (w 0x1be402d86210ca6 0x21c4c8898f0dda 0x1bfc0128055001a 0xb82006c0030046))) (q (q (w 0x2a7400c402383da 0xac16d81ed03e6 0x32aa02ac9db004b 0x2dec4e2405b8056) (w 0x11e02381de80cb 0x2762034c06913bd 0x12c034406d84a6 0x1ee006848f00da)) (q (w 0x9a41778311177d 0x9c4ff8bff193a 0x1bec0cc84e1077e 0x9e376870b0a0e) (w 0x6203ec3a500b9 0x8bc0cc84e104f2 0x1f44dc88d90dda 0xc1d2823b002e)))) (q (q (q (w 0x1ec006848f097a 0xc4419a401785d2 0x32745ff810305de 0x66427080270eee) (w 0x26e4376807511b2 0x1c2c00b896f139e 0x3428386fb00f6 0xdbc02a40178006)) (q (w 0xc02589ba804f 0x141c65589c680ab 0x1540d9804b0056 0x276c10c88508097) (w 0xe940d980270096 0x3400b8003037a 0x26dc02d89c2804f 0x6f40d9850706de))) (q (q (w 0x14467404b8006 0x25744d885c500ea 0x15600180730df6 0x29202dc02b0a99) (w 0x99416583110612 0x2ffc64e8777105e 0x26fc46884e10c2e 0x27fc16a805b12c2)) (q (w 0x1dbc0208075031a 0x1cc38585070df6 0x12c02a86ed0ba2 0x235a02dc1b3037a) (w 0x25ac4e18075000a 0x1cc02a85d100b6 0x6f40d986fb0096 0x160068017004e))))) (q (q (q (q (w 0xc4dc81451375 0xb243688dd4802f 0x27340ec8a4f052a 0x9943098c2708ba) (w 0x27dc4f88a0b106e 0x21f46e68b630542 0x17942e3887510e6 0x1c8428386fb122e)) (q (w 0xc31086ed0e16 0x12e43ef897e804f 0x12e00181b31362 0x1562d986fb0135) (w 0x7a02dc025006d 0x12e410c407b80ae 0x123c012806880fb 0x123c3a0805b001a))) (q (q (w 0x16e0028683001a 0x10cc03c848b0791 0x20bc65b8549116e 0x1543d0820106fe) (w 0x175434185070b22 0xac6ca40558006 0x1f7c02a898880f3 0x23640cc8079138a)) (q (w 0xbc022804d0116 0x5c015807500d2 0x16c002800d091e 0x123c3a08036802f) (w 0x1f442840378d06 0x16c00b81b3006e 0xc0028683001a 0x1d403788ce802f)))) (q (q (q (w 0x25744d989b900d6 0x331446c40378006 0x1bb4310802700ea 0x1a0c0068507006e) (w 0x9e00b870b000a 0x331403a84b900a5 0x1d0402586ed0c42 0x6cc38586830a0e)) (q (w 0x140068017004e 0x26a4016805e800b 0x1e1200bc005135a 0x20741e68711189e) (w 0x213c01d803f159e 0xe1400c85150a22 0x25f410c82830926 0x286c01787070972))) (q (q (w 0x5c34186530b66 0x26ac0d989a30ad2 0x344d0800b135a 0xc00289a512b2) (w 0x365401e808a8017 0xff402e401796f6 0x14006848f1356 0x26845378d24804f)) (q (w 0xc015800d000a 0xbe0158b68805b 0x2ed40db8e2d0d69 0x3740318039051a) (w 0x3114219802f024a 0xb43d187fb107a 0x1041b7818d00e6 0x15a41c285b70056)))))) (q (q (q (q (q (w 0x6cc0de876f1346 0x1bb400689a9004e 0xc00289a10016 0x233400d8060804f) (w 0x1bec2e3870305c6 0x1bb44d28959001a 0x144d0800b004e 0x10c5dd401b8006)) (q (w 0x194c00686fb14de 0x26840d989a30b66 0x6c4d5802b004e 0x282006c003000a) (w 0x221441e8c270112 0x26ac0d989a3001a 0x1bb401386210036 0xc00289a10016))) (q (q (w 0x42005c4ab000b 0x3600281c70ee6 0x4a008c003136e 0x12dc002853b0016) (w 0x3c0344013800a 0x12007c48f0a76 0x18ac014401b896a 0x15a416481e0804f)) (q (w 0xc02380068053 0xfc00f8a64800f 0x156c3c2823f09aa 0xf3418488d5185a) (w 0x1c441d983b50052 0x7a409c8d39189e 0x17343768569070a 0x282c53789f1107e)))) (q (q (q (w 0x9c43e8acf10e6 0x4c131887513ee 0x5c4e140118022 0xac03a88d70022) (w 0x4c4ec806d0476 0x12dc00689cb12d6 0x12dc002400d800a 0x1d409988ca8023)) (q (w 0x265437986ed12aa 0x244c8800d0b8e 0xc002853b0016 0x2425b899a8013) (w 0x12004c0050016 0x2e37f8009001e 0x33401e81070045 0x7447680210032))) (q (q (w 0x21cc4f88a0b002a 0x254045400f90ea 0x3c38140138056 0x26cc0358075119e) (w 0x34341853b12ba 0x2c37380090df6 0x140e3802b011a 0xc0c009400f8006)) (q (w 0x1c0c43a89f7184e 0x1bec006800f0b8e 0x71c00586e70012 0x94042400b800a) (w 0x71c00580050a76 0x359c018400f800a 0x10241d68303112e 0x3c31086ed0e16))))) (q (q (q (q (w 0xc00589b9001a 0x600080188027 0xf346e58b35184d 0x14444fb88611136) (w 0x2124537872d006a 0x15a471480770026 0x1429d865301a2 0x25bc4e780090df6)) (q (w 0x3c31086ed0e16 0x343418ecb1372 0x2712004c0030016 0x6c4c480090446) (w 0x140e3800b0056 0x1ec01c40058022 0x142004c0050282 0xc4ef80710912))) (q (q (w 0x602b80008017 0x2634628800d85d2 0x12b45a9400f800a 0x16400f817b000e) (w 0x8ec0198057009e 0x3e00780010056 0x3c00681bd1311 0xcc250804e801f)) (q (w 0x2d4c00f80068023 0x4015803300ae 0x13c0bd8058800f 0x44003802b05ba) (w 0x34dc13540078012 0x22c01e8b7b0432 0x1c4ee802b00ae 0x4002800f074a)))) (q (q (w 0x2c4f040078006 0x14003868305d2 0x19c03240058002 0x12400f84e1007a) (w 0x1d4019805711b2 0xac00689ab1372 0x71c0018007000a 0x1f469b40058002)) (w 0x140d980070d06 0x480010006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 Z1940 101),Z2693⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,(R Z1203 u32 32),(R u121 Z2106 121),Z2858⟩,⟨⟨(R u12 Z517 12),Z3989,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1496 u95 95),Z2383,(R u28 Z3067 28)⟩,⟨⟨Z768,Z4107,Z768,Z768⟩,Z1770,Z2580,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1049 21),(R u101 Z1987 101),Z2764⟩,⟨⟨(R Z298 u69 69),Z3896,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1227,(R u108 Z2203 108),Z2895⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4022,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,(R u96 Z1537 96),Z2417,Z3158⟩,⟨⟨(R u96 Z806 96),Z4133,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1815,Z2630,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3778,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),Z2025,Z2795⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,(R u28 Z1300 28),(R u37 Z2278 37),(R u57 Z2917 57)⟩,⟨⟨(R Z670 u69 69),Z4042,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1648 96),Z2444,Z3211⟩,⟨⟨Z903,Z4149,Z903,Z903⟩,(R u108 Z1859 108),Z2655,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),Z2052,Z2829⟩,⟨⟨(R u12 Z462 12),Z3963,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2345,(R u121 Z2943 121)⟩,⟨⟨Z719,Z4089,Z719,Z719⟩,(R u101 (R u65 Z1704 65) 101),(R u108 Z2478 108),(R u96 Z3299 96)⟩,⟨⟨(R Z933 u81 81),Z4166,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u101 (R Z1904 u69 69) 101),Z2677,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,(R u37 Z1959 37),Z2697⟩,⟨⟨(R Z191 u76 76),Z3875,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1215,(R u108 (R u106 Z2156 106) 108),Z2871⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,Z1510,Z2389,Z3105⟩,⟨⟨(R Z775 u95 95),Z4111,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1775,(R Z2589 u122 122),Z3330⟩⟩,⟨⟨⟨Z61,Z3746,Z61,Z61⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z2768⟩,⟨⟨Z332,Z3905,Z332,Z332⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z2900⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,(R u96 Z1541 96),Z2425,(R Z3181 u64 64)⟩,⟨⟨(R u96 Z819 96),Z4137,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1822,(R Z2642 u123 123),Z3436⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3786,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),Z2030,Z2801⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,Z1319,(R u101 Z2304 101),(R u57 Z2922 57)⟩,⟨⟨Z693,Z4046,Z693,Z693⟩,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z2460 u44 44) u64 64),(R Z3235 u64 64)⟩,⟨⟨Z920,Z4153,Z920,Z920⟩,Z1867,Z2659,Z3517⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3830,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1156 85),Z2057,Z2838⟩,⟨⟨(R Z484 u42 42),Z3971,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u28 (R u12 Z1414 12) 28),(R u106 Z2356 106),(R u57 Z2948 57)⟩,⟨⟨Z723,Z4094,Z723,Z723⟩,(R Z1734 u42 42),(R u57 Z2490 57),Z3304⟩,⟨Z946,(R u37 Z1908 37),Z2681,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1028,(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,(R u96 Z1219 96),Z2181,(R Z2884 u64 64)⟩,⟨⟨(R u91 Z557 91),Z4006,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1520,Z2394,(R u57 Z3117 57)⟩,⟨⟨Z781,Z4125,Z781,Z781⟩,Z1788,Z2594,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),Z2009,Z2776⟩,⟨⟨Z336,Z3911,Z336,Z336⟩,(R u121 Z1271 121),(R u108 Z2255 108),Z2907⟩,⟨⟨Z647,Z4031,Z647,Z647⟩,Z1545,Z2429,Z3199⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4141,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1840 u44 44),Z2647,Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),Z2043,Z2806⟩,⟨⟨(R u65 Z434 65),Z3954,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2322 101),(R u57 Z2926 57)⟩,⟨⟨Z701,Z4079,Z701,Z701⟩,Z1659,(R u108 Z2466 108),(R (R Z3260 u95 95) u123 123)⟩,⟨⟨Z924,Z4157,Z924,Z924⟩,(R u101 Z1890 101),Z2663,Z3525⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3854,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1168 85),Z2062,Z2842⟩,⟨⟨Z502,Z3975,Z502,Z502⟩,(R u21 Z1461 21),(R u106 Z2366 106),(R u57 Z2955 57)⟩,⟨⟨Z747,Z4098,Z747,Z747⟩,(R u106 Z1752 106),Z2560,(R u96 Z3309 96)⟩,⟨Z969,(R u37 Z1915 37),Z2685,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u37 Z1974 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,(R u96 Z1223 96),(R Z2192 u44 44),Z2889⟩,⟨⟨(R u12 Z570 12),Z4015,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u96 Z1530 96),Z2408,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z790 12),Z4129,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1808,Z2618,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),Z2019,Z2791⟩,⟨⟨(R Z352 u69 69),Z3916,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,(R u108 (R u106 Z2263 106) 108),Z2911⟩,⟨⟨Z656,Z4037,Z656,Z656⟩,Z1573,Z2433,(R Z3206 u122 122)⟩,⟨⟨Z896,Z4145,Z896,Z896⟩,(R u108 Z1846 108),Z2651,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),Z2047,Z2814⟩,⟨⟨(R u65 Z447 65),Z3958,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1381 91),Z2333,(R u121 Z2939 121)⟩,⟨⟨Z710,Z4085,Z710,Z710⟩,(R u37 (R u1 Z1678 1) 37),(R u108 Z2472 108),Z3292⟩,⟨⟨Z928,Z4162,Z928,Z928⟩,(R u101 Z1895 101),Z2667,Z3551⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,Z1189,(R u57 Z2080 57),Z2852⟩,⟨⟨(R Z506 u76 76),Z3979,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1481 85),(R u106 Z2373 106),(R u57 Z3010 57)⟩,⟨⟨Z755,Z4102,Z755,Z755⟩,(R u106 Z1756 106),Z2567,Z3318⟩,⟨(R u91 Z979 91),(R u101 Z1935 101),Z2689,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,(R u101 Z1941 101),Z2694⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,(R Z1204 u32 32),(R u121 Z2109 121),Z2859⟩,⟨⟨(R u12 Z519 12),Z3990,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1500,Z2385,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R Z771 u95 95),Z4108,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1771,Z2583,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1053 21),(R u101 Z1988 101),Z2765⟩,⟨⟨(R Z323 u5 5),Z3897,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1228 96),(R u108 Z2205 108),Z2897⟩,⟨⟨(R u28 (R u12 Z582 12) 28),Z4024,(R u28 (R u12 Z582 12) 28),(R u28 (R u12 Z582 12) 28)⟩,(R u96 Z1538 96),Z2418,Z3178⟩,⟨⟨(R u96 Z811 96),Z4134,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1817,Z2636,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3780,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),Z2026,Z2796⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,(R u28 Z1302 28),(R u37 Z2281 37),(R u57 Z2919 57)⟩,⟨⟨Z671,Z4043,Z671,Z671⟩,(R u96 Z1652 96),(R (R Z2456 u44 44) u64 64),(R Z3232 u64 64)⟩,⟨⟨Z904,Z4150,Z904,Z904⟩,(R u108 Z1861 108),Z2656,Z3505⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,(R u21 Z1143 21),Z2053,Z2830⟩,⟨⟨(R u12 Z470 12),Z3964,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2349,(R u121 Z2944 121)⟩,⟨⟨Z720,Z4090,Z720,Z720⟩,Z1712,(R u108 Z2480 108),(R u96 Z3300 96)⟩,⟨⟨(R Z934 u81 81),Z4167,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1905,Z2678,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,(R u37 Z1960 37),Z2698⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,(R u96 Z1216 96),(R u108 (R u106 Z2158 106) 108),(R Z2880 u64 64)⟩,⟨⟨(R u91 Z554 91),Z4001,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1517,Z2390,(R u57 Z3106 57)⟩,⟨⟨(R Z776 u95 95),Z4112,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1782,(R Z2591 u122 122),Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z2770⟩,⟨⟨Z333,Z3906,Z333,Z333⟩,(R u57 Z1245 57),(R u108 (R u106 Z2250 106) 108),Z2901⟩,⟨⟨(R Z643 u5 5),Z4028,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 Z1542 96),Z2426,(R Z3182 u64 64)⟩,⟨⟨(R u96 Z823 96),Z4138,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1824,(R Z2644 u123 123),Z3439⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),Z2031,Z2802⟩,⟨⟨Z405,Z3951,Z405,Z405⟩,Z1320,(R u101 Z2310 101),(R u57 Z2923 57)⟩,⟨⟨Z694,Z4047,Z694,Z694⟩,(R u96 (R Z1656 u95 95) 96),(R (R Z2461 u44 44) u64 64),(R Z3236 u64 64)⟩,⟨⟨Z921,Z4154,Z921,Z921⟩,(R u37 Z1873 37),Z2660,Z3519⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3831,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1158 85),Z2058,Z2839⟩,⟨⟨Z491,Z3972,Z491,Z491⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2358,(R u57 Z2950 57)⟩,⟨⟨Z724,Z4095,Z724,Z724⟩,(R Z1737 u42 42),(R u121 Z2516 121),(R u96 Z3305 96)⟩,⟨(R Z957 u27 27),(R u37 Z1910 37),Z2682,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,Z1220,Z2183,(R Z2885 u64 64)⟩,⟨⟨(R u91 Z558 91),Z4009,(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1521 u32 32),Z2395,(R u57 Z3118 57)⟩,⟨⟨(R u12 Z784 12),Z4126,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1797,Z2600,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,Z2777⟩,⟨⟨Z344,Z3913,Z344,Z344⟩,(R u121 (R u91 Z1274 91) 121),(R u108 Z2257 108),Z2908⟩,⟨⟨Z648,Z4032,Z648,Z648⟩,Z1546,Z2430,Z3200⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4142,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1842 u44 44),Z2648,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),Z2044,Z2811⟩,⟨⟨(R u65 Z437 65),Z3955,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1338 u92 92) u122 122),Z2325,(R u57 Z2927 57)⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,(R u37 (R u1 Z1666 1) 37),(R u108 Z2467 108),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨Z925,Z4159,Z925,Z925⟩,(R u101 Z1891 101),Z2664,Z3545⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3858,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1171 85),Z2063,Z2849⟩,⟨⟨(R u106 Z503 106),Z3976,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1462 21),(R u106 Z2367 106),(R u57 Z3000 57)⟩,⟨⟨Z749,Z4099,Z749,Z749⟩,(R u106 Z1753 106),Z2562,(R u96 Z3310 96)⟩,⟨(R u91 Z970 91),(R u101 Z1932 101),Z2686,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),Z1983,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,Z1224,(R Z2193 u44 44),Z2891⟩,⟨⟨(R u28 (R u12 Z571 12) 28),Z4017,(R u28 (R u12 Z571 12) 28),(R u28 (R u12 Z571 12) 28)⟩,Z1532,Z2411,(R u121 Z3143 121)⟩,⟨⟨Z792,Z4130,Z792,Z792⟩,Z1811,Z2619,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),Z2020,Z2792⟩,⟨⟨Z353,Z3917,Z353,Z353⟩,(R u28 Z1289 28),(R u108 Z2266 108),(R u57 Z2914 57)⟩,⟨⟨(R Z665 u69 69),Z4038,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1574 u27 27) u32 32),Z2435,(R Z3207 u122 122)⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,Z1848,Z2652,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),Z2049,Z2815⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2339,(R u121 Z2940 121)⟩,⟨⟨Z713,Z4086,Z713,Z713⟩,(R u101 (R u65 Z1692 65) 101),(R u108 Z2473 108),(R u96 Z3294 96)⟩,⟨⟨Z929,Z4163,Z929,Z929⟩,(R u101 Z1896 101),Z2674,Z3563⟩⟩,⟨⟨⟨Z177,Z3862,Z177,Z177⟩,Z1192,(R u121 (R u106 Z2093 106) 121),Z2853⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,(R u85 Z1482 85),(R u106 Z2374 106),(R u57 Z3011 57)⟩,⟨⟨Z757,Z4104,Z757,Z757⟩,(R u106 Z1758 106),Z2573,Z3319⟩,⟨(R u91 Z980 91),(R u101 Z1937 101),Z2690,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u28 Z991 28),Z1957,Z2695⟩,⟨⟨(R Z188 u76 76),Z3873,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u96 Z1213 96),(R u108 (R u106 Z2144 106) 108),Z2860⟩,⟨⟨(R u12 Z521 12),Z3993,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1506,Z2387,(R u108 Z3095 108)⟩,⟨⟨(R Z773 u95 95),Z4109,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1773,Z2586,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2766⟩,⟨⟨(R Z326 u5 5),Z3900,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1231,Z2211,Z2898⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4025,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,(R u96 Z1539 96),Z2420,(R Z3179 u64 64)⟩,⟨⟨(R u96 Z813 96),Z4135,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1818,Z2639,Z3433⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3782,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),Z2028,Z2797⟩,⟨⟨Z402,Z3947,Z402,Z402⟩,(R u28 Z1304 28),(R u37 Z2296 37),(R u57 Z2920 57)⟩,⟨⟨Z674,Z4044,Z674,Z674⟩,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z2457 u44 44),(R Z3233 u64 64)⟩,⟨⟨Z906,Z4151,Z906,Z906⟩,(R u108 Z1862 108),Z2657,Z3506⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,(R u21 Z1144 21),Z2054,Z2832⟩,⟨⟨(R u12 Z471 12),Z3968,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u28 (R u12 Z1408 12) 28),(R Z2351 u42 42),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z721,Z4092,Z721,Z721⟩,Z1724,Z2485,Z3301⟩,⟨Z936,(R u37 Z1906 37),Z2679,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u37 Z1961 37),Z2699⟩,⟨⟨(R Z270 u5 5),Z3877,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1217 96),(R (R u106 Z2168 106) u122 122),(R Z2881 u64 64)⟩,⟨⟨(R u91 Z555 91),Z4003,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1518,Z2391,(R u57 Z3111 57)⟩,⟨⟨Z777,Z4113,Z777,Z777⟩,Z1785,(R Z2592 u122 122),Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u101 Z1999 101),Z2771⟩,⟨⟨Z334,Z3908,Z334,Z334⟩,(R u121 (R u91 Z1265 91) 121),(R u108 (R u106 Z2251 106) 108),Z2902⟩,⟨⟨(R Z644 u5 5),Z4029,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1543,Z2427,Z3183⟩,⟨⟨(R Z825 u76 76),Z4139,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1831,(R Z2645 u123 123),Z3446⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3789,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z2034,Z2803⟩,⟨⟨Z406,Z3952,Z406,Z406⟩,Z1331,(R u101 Z2311 101),(R u57 Z2924 57)⟩,⟨⟨Z697,Z4048,Z697,Z697⟩,(R u96 (R (R Z1657 u92 92) u95 95) 96),(R u108 Z2462 108),(R Z3258 u123 123)⟩,⟨⟨Z922,Z4155,Z922,Z922⟩,(R u37 (R Z1888 u5 5) 37),Z2661,Z3521⟩⟩,⟨⟨⟨Z157,Z3832,Z157,Z157⟩,(R u85 Z1159 85),Z2059,Z2840⟩,⟨⟨(R u106 Z492 106),Z3973,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1447,(R u106 Z2361 106),(R u57 Z2951 57)⟩,⟨⟨Z738,Z4096,Z738,Z738⟩,(R u106 Z1749 106),(R Z2537 u81 81),(R u96 Z3306 96)⟩,⟨(R u91 Z967 91),(R u37 Z1911 37),Z2683,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3716,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1036 u92 92),(R u37 Z1971 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,Z1221,Z2185,Z2887⟩,⟨⟨(R Z560 u76 76),Z4011,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u96 Z1527 96),Z2399,(R u121 Z3132 121)⟩,⟨⟨Z786,Z4127,Z786,Z786⟩,Z1798,Z2615,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2016,Z2778⟩,⟨⟨Z346,Z3914,Z346,Z346⟩,(R u121 (R u91 Z1277 91) 121),(R u108 (R u106 Z2260 106) 108),Z2909⟩,⟨⟨Z650,Z4033,Z650,Z650⟩,Z1551,Z2431,Z3204⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4143,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1843 u44 44),Z2649,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,Z2045,Z2812⟩,⟨⟨(R u65 Z441 65),Z3956,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1339 u122 122),Z2329,(R u57 Z2928 57)⟩,⟨⟨Z707,Z4083,Z707,Z707⟩,(R u37 (R u1 Z1672 1) 37),(R u108 Z2468 108),(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z926,Z4160,Z926,Z926⟩,(R u101 Z1892 101),Z2665,Z3546⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,(R Z1180 u95 95),Z2064,Z2850⟩,⟨⟨(R u106 Z504 106),Z3977,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1467 21),(R u106 Z2368 106),(R u57 Z3001 57)⟩,⟨⟨Z751,Z4100,Z751,Z751⟩,Z1754,Z2563,Z3311⟩,⟨(R u91 Z971 91),(R u101 Z1933 101),Z2687,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u101 Z1985 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z294 u69 69),Z3885,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1225 96),(R Z2194 u44 44),Z2892⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4020,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,Z1533,Z2414,(R u121 Z3144 121)⟩,⟨⟨(R u12 Z795 12),Z4131,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1813,Z2620,Z3399⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,(R u21 Z1081 21),Z2022,Z2793⟩,⟨⟨Z377,Z3940,Z377,Z377⟩,Z1293,(R u108 (R Z2274 u76 76) 108),(R u57 Z2915 57)⟩,⟨⟨(R Z666 u69 69),Z4040,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1646 96),Z2437,(R Z3209 u122 122)⟩,⟨⟨Z899,Z4147,Z899,Z899⟩,Z1854,Z2653,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z2050,Z2823⟩,⟨⟨Z459,Z3960,Z459,Z459⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2343,(R u121 Z2941 121)⟩,⟨⟨Z717,Z4087,Z717,Z717⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2474 108),Z3295⟩,⟨⟨(R Z930 u81 81),Z4164,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u101 Z1898 101),Z2675,Z3564⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,Z1198,(R u121 (R u106 Z2096 106) 121),Z2855⟩,⟨⟨(R u12 Z513 12),Z3981,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u85 Z1490 85),Z2379,(R u57 Z3013 57)⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,Z1761,Z2574,Z3321⟩,⟨(R u91 Z982 91),(R u101 Z1938 101),Z2691,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1012,Z1958,Z2696⟩,⟨⟨(R Z189 u76 76),Z3874,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1214,(R u108 (R u106 Z2154 106) 108),Z2862⟩,⟨⟨(R u91 Z550 91),Z3997,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1507,Z2388,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z774 u95 95),Z4110,(R Z774 u95 95),(R Z774 u95 95)⟩,Z1774,(R Z2588 u122 122),Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z2767⟩,⟨⟨Z331,Z3901,Z331,Z331⟩,Z1235,Z2214,Z2899⟩,⟨⟨Z618,Z4026,Z618,Z618⟩,(R u96 Z1540 96),Z2424,(R Z3180 u64 64)⟩,⟨⟨(R u96 Z817 96),Z4136,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1819,(R Z2641 u123 123),Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1106 85),Z2029,Z2798⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,Z1313,Z2299,(R u57 Z2921 57)⟩,⟨⟨Z692,Z4045,Z692,Z692⟩,(R u96 (R (R Z1654 u92 92) u95 95) 96),(R (R Z2458 u44 44) u64 64),(R Z3234 u64 64)⟩,⟨⟨Z908,Z4152,Z908,Z908⟩,(R u108 Z1864 108),Z2658,Z3508⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3829,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1145 21),Z2056,Z2837⟩,⟨⟨(R u12 Z473 12),Z3969,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u28 (R u12 Z1410 12) 28),(R Z2354 u42 42),(R u57 Z2947 57)⟩,⟨⟨Z722,Z4093,Z722,Z722⟩,Z1728,Z2488,(R u96 Z3303 96)⟩,⟨Z943,(R u37 Z1907 37),Z2680,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u37 Z1962 37),Z2700⟩,⟨⟨(R Z271 u5 5),Z3878,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1218,Z2170,(R Z2883 u64 64)⟩,⟨⟨Z556,Z4005,Z556,Z556⟩,Z1519,Z2392,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z778 12),Z4124,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1787,(R Z2593 u122 122),Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z2773⟩,⟨⟨Z335,Z3909,Z335,Z335⟩,(R u121 Z1268 121),(R u108 (R u106 Z2252 106) 108),Z2906⟩,⟨⟨Z645,Z4030,Z645,Z645⟩,Z1544,Z2428,(R Z3184 u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4140,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1839 u44 44),(R Z2646 u123 123),Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1110 85),Z2042,Z2804⟩,⟨⟨(R u1 Z408 1),Z3953,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),(R u57 Z2925 57)⟩,⟨⟨Z700,Z4049,Z700,Z700⟩,(R u96 (R Z1658 u92 92) 96),Z2465,(R (R Z3259 u95 95) u123 123)⟩,⟨⟨Z923,Z4156,Z923,Z923⟩,(R u101 Z1889 101),Z2662,Z3524⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3835,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1167 85),Z2061,Z2841⟩,⟨⟨(R u106 Z495 106),Z3974,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1449 21),(R u106 Z2362 106),(R u57 Z2953 57)⟩,⟨⟨Z746,Z4097,Z746,Z746⟩,Z1750,Z2541,(R u96 Z3308 96)⟩,⟨Z968,(R u37 Z1913 37),Z2684,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,(R Z1037 u92 92),(R u37 Z1972 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,(R u96 Z1222 96),(R Z2191 u44 44),Z2888⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4013,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,(R u96 Z1529 96),Z2401,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z788 12),Z4128,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1801,Z2616,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),Z2017,Z2790⟩,⟨⟨(R Z349 u69 69),Z3915,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1280 121),(R u108 (R u106 Z2261 106) 108),Z2910⟩,⟨⟨Z651,Z4036,Z651,Z651⟩,Z1569,Z2432,(R Z3205 u122 122)⟩,⟨⟨Z883,Z4144,Z883,Z883⟩,(R Z1844 u44 44),Z2650,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2046,Z2813⟩,⟨⟨(R u65 Z443 65),Z3957,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1340 u92 92) u122 122),Z2332,(R u57 Z2929 57)⟩,⟨⟨Z709,Z4084,Z709,Z709⟩,(R u37 (R u1 Z1677 1) 37),Z2471,Z3291⟩,⟨⟨Z927,Z4161,Z927,Z927⟩,(R u101 Z1894 101),Z2666,Z3547⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,Z1182,(R u57 Z2076 57),Z2851⟩,⟨⟨(R u106 Z505 106),Z3978,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1478 85),(R u106 Z2372 106),(R u57 Z3002 57)⟩,⟨⟨Z754,Z4101,Z754,Z754⟩,(R u106 Z1755 106),Z2565,Z3317⟩,⟨Z972,(R u101 Z1934 101),Z2688,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1041 u92 92),(R u101 Z1986 101),Z2753⟩,⟨⟨(R Z296 u69 69),Z3886,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1226 96),(R Z2195 u44 44),Z2893⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4021,(R u28 (R u12 Z577 12) 28),(R u28 (R u12 Z577 12) 28)⟩,Z1536,Z2416,Z3155⟩,⟨⟨Z805,Z4132,Z805,Z805⟩,Z1814,Z2627,Z3415⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,(R u21 Z1083 21),Z2023,Z2794⟩,⟨⟨Z378,Z3941,Z378,Z378⟩,(R u28 Z1299 28),Z2276,(R u57 Z2916 57)⟩,⟨⟨(R Z669 u69 69),Z4041,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1647 96),Z2439,(R Z3210 u122 122)⟩,⟨⟨Z901,Z4148,Z901,Z901⟩,(R u108 Z1858 108),Z2654,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),Z2051,Z2824⟩,⟨⟨(R u12 Z460 12),Z3961,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2344,(R u121 Z2942 121)⟩,⟨⟨Z718,Z4088,Z718,Z718⟩,(R u101 (R u65 Z1703 65) 101),Z2475,(R u96 Z3297 96)⟩,⟨⟨(R Z932 u81 81),Z4165,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u101 Z1901 101),Z2676,Z3570⟩⟩,⟨⟨⟨Z180,Z3864,Z180,Z180⟩,Z1201,(R u121 (R u106 Z2100 106) 121),Z2856⟩,⟨⟨(R u12 Z516 12),Z3983,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1493 85),Z2382,Z3052⟩,⟨⟨Z765,Z4106,Z765,Z765⟩,Z1765,Z2577,Z3322⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),Z2692,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
