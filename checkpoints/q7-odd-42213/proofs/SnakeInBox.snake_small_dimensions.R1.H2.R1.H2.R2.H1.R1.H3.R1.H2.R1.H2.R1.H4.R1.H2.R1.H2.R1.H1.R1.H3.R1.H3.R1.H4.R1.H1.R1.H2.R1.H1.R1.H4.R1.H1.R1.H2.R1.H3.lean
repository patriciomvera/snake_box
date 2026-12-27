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
private def s2724843 : Store4 := (node (node (node (node (node (lf 57349) (lf 93091568025196665124454420) (lf 62129454243941) (lf 13087506460)) (node (lf 113810124972175) (lf 1153027620096835744) (lf 13577312605488510795824) (lf 125356405981236)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3293455) (lf 138553498501216)) (node (lf 92919941079177) (lf 68725987057693) (lf 3318163) (lf 92919941079177))) (node (node (lf 2483134469) (lf 8254906427) (lf 62129453998121) (lf 13087522846)) (node (lf 84672462880915) (lf 125907571875973) (lf 811091) (lf 15772155968)) (node (lf 6509830175) (lf 1712209) (lf 3375401) (lf 16108052592)) (node (lf 7315234853) (lf 1826911) (lf 3457383) (lf 7315234853))) (node (node (lf 4765048839) (lf 106115557187765) (lf 68727060930637) (lf 1597475)) (node (lf 5838659603) (lf 12101532530700077023300) (lf 2072701) (lf 16107724912)) (node (lf 123705863938193) (lf 114912724066449) (lf 3350935) (lf 123705863938193)) (node (lf 3154436111) (lf 123160269275294) (lf 3408249) (lf 3154436111))) (node (node (lf 110512261111943) (lf 9298023808194401632412) (lf 69826572574823) (lf 11274993704)) (node (lf 102814874558611) (lf 1794255) (lf 141304224555201) (lf 13422805064)) (node (lf 99517413499013) (lf 1540282755446358038) (lf 3260747) (lf 99517413499013)) (node (lf 106114751783057) (lf 59930162274341) (lf 3473791) (lf 106114751783057)))) (node (node (node (lf 286727) (lf 12148048020) (lf 66528037642343) (lf 125354795368476)) (node (lf 927837191354310790) (lf 680003) (lf 132507057660081) (lf 131953475846196)) (node (lf 86441664369572614550798358) (lf 7449747535) (lf 3408153) (lf 15772450916)) (node (lf 1044928033423917192) (lf 15101305051) (lf 3473761) (lf 1044928033423917192))) (node (node (lf 4630814725) (lf 1548349) (lf 132506789159081) (lf 125354929586206)) (node (lf 3557007381) (lf 1630279) (lf 8389599349) (lf 12885934144)) (node (lf 6509830173) (lf 44535388905489) (lf 3309867) (lf 1032299)) (node (lf 12684992677) (lf 69825498701911) (lf 3211631) (lf 12684992677))) (node (node (lf 11208351879) (lf 139100906021045) (lf 68726792233005) (lf 15301640227)) (node (lf 10671546503) (lf 15638012103) (lf 14020088513050138345532) (lf 16913031292)) (node (lf 303139) (lf 132505178546321) (lf 3178821) (lf 303139)) (node (lf 11879702695) (lf 1585320401457250336) (lf 3506553) (lf 11879702695))) (node (node (lf 110512261177481) (lf 69823216607263) (lf 69826438291535) (lf 11275165736)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 141303352131776) (lf 876630)) (node (lf 1026919682631049348) (lf 1835208) (lf 3359055) (lf 1026919682631049348)) (node (lf 132503030833321) (lf 130307766132901) (lf 92368640737296) (lf 132503030833321)))) (node (node (node (lf 1597573) (lf 532533) (lf 66527500754985) (lf 131951865233436)) (node (lf 7674566190327676371080) (lf 1613893) (lf 9445818464106941382832) (lf 12885450816)) (node (lf 8191075032088930599054) (lf 7449731087) (lf 3375389) (lf 15301853284)) (node (lf 1433773) (lf 14832853149) (lf 3375461) (lf 1433773))) (node (node (lf 11074117765) (lf 35738221977629) (lf 909419) (lf 131951999451166)) (node (lf 10537312403) (lf 56630687948871) (lf 8389566517) (lf 1597526)) (node (lf 6509830161) (lf 53331750363153) (lf 3391797) (lf 16107159664)) (node (lf 15906349229) (lf 69825364451415) (lf 3408241) (lf 15906349229))) (node (node (lf 4899020807) (lf 139101174472885) (lf 139104396091597) (lf 16107044899)) (node (lf 1269787) (lf 8560226109437932765320) (lf 140754468700348) (lf 123158724870216)) (node (lf 1351717) (lf 8855446076609906966672) (lf 3162439) (lf 1351717)) (node (lf 1071953480082833550) (lf 17248821471) (lf 3375485) (lf 1071953480082833550))) (node (node (lf 42333143965709) (lf 11806208975238779502624) (lf 132507191861423) (lf 138549740404776)) (node (lf 85837127537679366701088780) (lf 6241755205) (lf 3252619) (lf 16912449622)) (node (lf 96218610196615) (lf 104576584825608357357961242) (lf 3424599) (lf 96218610196615)) (node (lf 106114751733905) (lf 129757741613220) (lf 9664380944) (lf 106114751733905)))) (node (node (node (lf 106662426886276) (lf 991297) (lf 62129454227497) (lf 92369580261406)) (node (lf 7674638256168252833928) (lf 11953940561512599404548) (lf 958547) (lf 123158187999296)) (node (lf 1318945) (lf 14027448463) (lf 3227941) (lf 983142)) (node (lf 1925307) (lf 123709890863261) (lf 3506533) (lf 1925307))) (node (node (lf 4764803079) (lf 68723570810925) (lf 1941613) (lf 11274616867)) (node (lf 12147990677) (lf 109964519030918) (lf 8389615707) (lf 15302418532)) (node (lf 106113677910161) (lf 132505178595529) (lf 3178813) (lf 106113677910161)) (node (lf 4228259887) (lf 123710025195679) (lf 3506545) (lf 4228259887))) (node (node (lf 4899086345) (lf 103915996946589) (lf 8855504637150434525356) (lf 98967321215016)) (node (lf 10404369013426501148690) (lf 1679555) (lf 1720444884831944766) (lf 15772221512)) (node (lf 125905692598437) (lf 1613973) (lf 3490121) (lf 125905692598437)) (node (lf 62126769446929) (lf 17248821457) (lf 3359103) (lf 62126769446929))) (node (node (lf 918828892453707908) (lf 106115489988768) (lf 62129856946257) (lf 13087703092)) (node (lf 6936696433977169445004) (lf 100344827939109294114897932) (lf 3350935) (lf 15033262176)) (node (lf 1384489) (lf 53332555816989) (lf 3391835) (lf 1384489)) (node (lf 3959857203) (lf 13208364209916567371814) (lf 10469269532) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 103915996881045) (lf 66527500755045) (lf 109961632350236)) (node (lf 113811198828687) (lf 1597507) (lf 13577312605488242360368) (lf 12080431156)) (node (lf 1302559) (lf 1695823) (lf 3522833) (lf 15033417824)) (node (lf 128104984289445) (lf 68725718491165) (lf 3375457) (lf 128104984289445))) (node (node (lf 4630618117) (lf 8254873627) (lf 132506789388489) (lf 109961766567966)) (node (lf 1220629) (lf 15369609413) (lf 811059) (lf 131954281152576)) (node (lf 53328528793617) (lf 62128917192783) (lf 3162411) (lf 983147)) (node (lf 7315365933) (lf 53332690034775) (lf 3506535) (lf 7315365933))) (node (node (lf 10134560903) (lf 106115557187741) (lf 68727060930605) (lf 13422362659)) (node (lf 5838725143) (lf 12101532526851584983048) (lf 14020088513050675347548) (lf 983107)) (node (lf 123708011454621) (lf 123709085556881) (lf 3375425) (lf 123708011454621)) (node (lf 7449468967) (lf 1843297) (lf 3424633) (lf 7449468967))) (node (node (lf 92918464454789) (lf 69823350956091) (lf 62129856897103) (lf 123156577386536)) (node (lf 102815008776339) (lf 1925327) (lf 141303419248833) (lf 15033172054)) (node (lf 125906229436549) (lf 1540278906820018198) (lf 3293515) (lf 125906229436549)) (node (lf 132504104607919) (lf 107598678076773038304280644) (lf 3506559) (lf 132504104607919)))) (node (node (node (lf 9518817198302440767492) (lf 103366241058964) (lf 62129454243913) (lf 10469818396)) (node (lf 1187857) (lf 811075) (lf 9445818464107210014896) (lf 12080578612)) (node (lf 86441664369572614550765582) (lf 6375989319) (lf 3424537) (lf 131956697071716)) (node (lf 1044931881915957384) (lf 139103322218715) (lf 3490145) (lf 1044931881915957384))) (node (node (lf 9463472261) (lf 33539064504349) (lf 131957033566376) (lf 10604036126)) (node (lf 3556941829) (lf 47834058006599) (lf 8121131109) (lf 13422362691)) (node (lf 53328528777233) (lf 62128917192781) (lf 3326251) (lf 1925246)) (node (lf 11611185293) (lf 53332690001951) (lf 3285391) (lf 11611185293))) (node (node (lf 13355901063) (lf 139100906021021) (lf 110016382146554406048989228) (lf 835619)) (node (lf 86871553228934) (lf 13490495625) (lf 14020088509751603462204) (lf 1032259)) (node (lf 319523) (lf 132506252353681) (lf 3227973) (lf 319523)) (node (lf 11879702671) (lf 1585320401323032608) (lf 3539321) (lf 11879702671))) (node (node (lf 756683911430455428) (lf 11732417495893935505438) (lf 69826438291503) (lf 15771959336)) (node (lf 1286173) (lf 5436448837) (lf 3162371) (lf 1925206)) (node (lf 1368103) (lf 6376104027) (lf 3178833) (lf 1368103)) (node (lf 106114751766673) (lf 129757943210180) (lf 98965710602256) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 434217) (lf 57731273269289) (lf 10469965852)) (node (lf 7674638247921714299016) (lf 55530505183301) (lf 9445818463007429755056) (lf 13087801408)) (node (lf 999887088878043286) (lf 100949364644900102929432590) (lf 3391773) (lf 876646)) (node (lf 1532077) (lf 15101305037) (lf 3391845) (lf 1532077))) (node (node (lf 11074183301) (lf 68723839311917) (lf 1007723) (lf 10604183582)) (node (lf 12147925139) (lf 56630687883271) (lf 7852564533) (lf 15033172035)) (node (lf 6510092321) (lf 62127843385361) (lf 3522869) (lf 16912449656)) (node (lf 15906218125) (lf 52232909938719) (lf 3441009) (lf 15906218125))) (node (node (lf 1140924421) (lf 106115557073053) (lf 139104396091565) (lf 983075)) (node (lf 17044376608787) (lf 647245) (lf 139104060407996) (lf 125357748158536)) (node (lf 55528894275589) (lf 6107619411) (lf 3227975) (lf 55528894275589)) (node (lf 1450033) (lf 141302345490593) (lf 3391869) (lf 1450033))) (node (node (lf 86321394720901) (lf 106115557105825) (lf 131957436268750) (lf 11275321384)) (node (lf 85837127663781805736280084) (lf 7315497029) (lf 3260675) (lf 1032278)) (node (lf 11342766215) (lf 122060556427418) (lf 3473751) (lf 11342766215)) (node (lf 132504104607913) (lf 1062977070777794724) (lf 15771762704) (lf 132504104607913)))) (node (node (node (lf 1089541) (lf 991273) (lf 66527500738633) (lf 98966650126366)) (node (lf 10134659219) (lf 125907840344261) (lf 1007715) (lf 125357211287616)) (node (lf 2214846493) (lf 13893165199) (lf 3227943) (lf 16912449638)) (node (lf 128655344124076) (lf 16980353229) (lf 3359079) (lf 128655344124076))) (node (node (lf 2617368583) (lf 68723570810909) (lf 68727060930661) (lf 12080021539)) (node (lf 12147925125) (lf 113263053914246) (lf 8389615675) (lf 1597542)) (node (lf 123705863954577) (lf 114912858284177) (lf 3211583) (lf 123705863954577)) (node (lf 3288719375) (lf 123710025097375) (lf 3391859) (lf 3288719375))) (node (node (lf 4899282953) (lf 139100905971885) (lf 9298240007368015970476) (lf 105564391079976)) (node (lf 87421711769747) (lf 1794253) (lf 1720444884026638398) (lf 131954818023496)) (node (lf 99517145063557) (lf 14765555860) (lf 3162443) (lf 99517145063557)) (node (lf 91882494649641645491191848) (lf 9445746397716005126304) (lf 3383707) (lf 91882494649641645491191848))) (node (node (lf 9961593105863934074886) (lf 140750441906352) (lf 62129722695761) (lf 109963242962996)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 3547567) (lf 15772418144)) (node (lf 2751782921) (lf 68725718605853) (lf 3440987) (lf 2751782921)) (node (lf 3557187603) (lf 13208337187768711561254) (lf 92369446043676) (lf 3557187603))))) (node (node (node (node (lf 286725) (lf 12617949348) (lf 57731273498697) (lf 10469687324)) (node (lf 927828394321764486) (lf 565315) (lf 141303419347153) (lf 12080472116)) (node (lf 34636696870927) (lf 5436465223) (lf 3227925) (lf 15301656676)) (node (lf 792726454291169416) (lf 12839366271999406604316) (lf 3408225) (lf 792726454291169416))) (node (node (lf 2483200005) (lf 12685107355) (lf 132506789388457) (lf 10603905054)) (node (lf 3556941843) (lf 15369543813) (lf 679987) (lf 12885884992)) (node (lf 2214830097) (lf 53331750412305) (lf 3195179) (lf 1925240)) (node (lf 11879686309) (lf 69825498701915) (lf 3178861) (lf 11879686309))) (node (node (lf 11208302727) (lf 139101174472891) (lf 68726792429645) (lf 704547)) (node (lf 5838659591) (lf 12101532530700077023240) (lf 14020088513050675347516) (lf 1597560)) (node (lf 123708011454609) (lf 132506252353737) (lf 3522881) (lf 123708011454609)) (node (lf 4228243471) (lf 1585320401457348688) (lf 3449251) (lf 4228243471))) (node (node (lf 110510650499205) (lf 69823350956063) (lf 69826572574799) (lf 125355600674856)) (node (lf 120407194820755) (lf 1794243) (lf 141304157569248) (lf 15301640278)) (node (lf 810742502202318980) (lf 1540282755446259734) (lf 3342667) (lf 810742502202318980)) (node (lf 132503030849681) (lf 107598678076773038304280612) (lf 3539327) (lf 132503030849681)))) (node (node (node (lf 1106053) (lf 1368215) (lf 62129454243881) (lf 10469859356)) (node (lf 82209907429036952849072140) (lf 1614019) (lf 8892402629997261095088) (lf 138550545711156)) (node (lf 88521357615255) (lf 7449731143) (lf 3522841) (lf 15301804132)) (node (lf 1044931881915941000) (lf 123709890977949) (lf 3514795) (lf 1044931881915941000))) (node (node (lf 10000343173) (lf 68723570860085) (lf 128108407095464) (lf 10604077086)) (node (lf 10182836931262867980292) (lf 56630151028807) (lf 8121131061) (lf 13423370312)) (node (lf 53330676293661) (lf 53331750395921) (lf 3211569) (lf 16107110512)) (node (lf 15906218149) (lf 69825498701903) (lf 3342703) (lf 15906218149))) (node (node (lf 13356032135) (lf 106115557138605) (lf 139104396091621) (lf 876579)) (node (lf 270359) (lf 14027399305) (lf 140754468831452) (lf 1597566)) (node (lf 417827) (lf 8265082710607389065360) (lf 3293509) (lf 417827)) (node (lf 16040468655) (lf 15101321437) (lf 3187075) (lf 16040468655))) (node (node (lf 900799099506311300) (lf 1581121) (lf 110620845065368920025317422) (lf 131952670539816)) (node (lf 33537319477275) (lf 6241787981) (lf 3187075) (lf 16107044950)) (node (lf 10846892702916925472774) (lf 6241869907) (lf 3359063) (lf 10846892702916925472774)) (node (lf 132504104607917) (lf 129757943210148) (lf 105562780467216) (lf 132504104607917)))) (node (node (node (lf 1597575) (lf 991285) (lf 66528037642341) (lf 10470015004)) (node (lf 7674638256168252850316) (lf 55530236715013) (lf 1007733) (lf 109964048269376)) (node (lf 999887088878043278) (lf 14966989007) (lf 3522845) (lf 1925222)) (node (lf 1532079) (lf 16980386013) (lf 3424613) (lf 1532079))) (node (node (lf 13221798021) (lf 68723839311901) (lf 1941739) (lf 138549069316126)) (node (lf 99516339626117) (lf 98530627489893313900199942) (lf 206716307144808) (lf 15033983072)) (node (lf 88521357631633) (lf 62128917192721) (lf 3211577) (lf 1032312)) (node (lf 1433647) (lf 69825364418639) (lf 3457393) (lf 1433647))) (node (node (lf 2751537157) (lf 139101174472877) (lf 139104127590605) (lf 16912449571)) (node (lf 32437673631771) (lf 12175328519692063703106) (lf 1720444884832075870) (lf 13422608456)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 3375433) (lf 88255274378863047984037892)) (node (lf 62126769446957) (lf 17248821469) (lf 3416479) (lf 62126769446957))) (node (node (lf 95118293082253) (lf 141300197728433) (lf 1974385) (lf 105565196386356)) (node (lf 103914654638235) (lf 7315628109) (lf 3293443) (lf 125359358771296)) (node (lf 11745419399) (lf 1810525) (lf 3490135) (lf 11745419399)) (node (lf 132503030800529) (lf 61029942616135) (lf 9664659472) (lf 132503030800529)))) (node (node (node (lf 2483101701) (lf 1405189058732654632) (lf 66528037642313) (lf 105563719991326)) (node (lf 10403094675) (lf 15369576645) (lf 1007699) (lf 12885737536)) (node (lf 53328528793629) (lf 16040714383) (lf 3309863) (lf 1032294)) (node (lf 4094042157) (lf 14832738461) (lf 3408231) (lf 4094042157))) (node (node (lf 2617434119) (lf 68723570745373) (lf 62129722662989) (lf 12885426211)) (node (lf 810733704834072708) (lf 1646665) (lf 8523833435) (lf 1925315)) (node (lf 123708011454623) (lf 123709085573265) (lf 3244351) (lf 123708011454623)) (node (lf 7449485359) (lf 123160269373646) (lf 3252619) (lf 7449485359))) (node (node (lf 79791760605864921497911300) (lf 139100905971869) (lf 9298226494919463764140) (lf 13087604776)) (node (lf 102815008792731) (lf 1925325) (lf 141304224686305) (lf 13422755912)) (node (lf 125906229469349) (lf 52232641470535) (lf 3195211) (lf 125906229469349)) (node (lf 106114751783081) (lf 6913040483) (lf 3408255) (lf 106114751783081))) (node (node (lf 87420906365063) (lf 140750441906336) (lf 13577312605488510992464) (lf 12080300084)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 3178761) (lf 131956428636256)) (node (lf 89464347790445215167578120) (lf 68725987057741) (lf 3178845) (lf 89464347790445215167578120)) (node (lf 1482805) (lf 13208364209916567142438) (lf 98966515908636) (lf 1482805))))) (node (node (node (node (lf 155655) (lf 12617949332) (lf 57731273498665) (lf 123155772080156)) (node (lf 927837190414786694) (lf 581699) (lf 141303419347121) (lf 15772057652)) (node (lf 86441664234464075638292494) (lf 6376005711) (lf 3375385) (lf 15301697636)) (node (lf 1044931881915957412) (lf 12839492372788972978204) (lf 3440993) (lf 1044931881915957412))) (node (node (lf 4630683653) (lf 12617998490) (lf 128108474212521) (lf 123155906297886)) (node (lf 1946329093) (lf 8412634141899923931268) (lf 13651140117477859147826) (lf 138551351017536)) (node (lf 4362346525) (lf 62127843418185) (lf 3244331) (lf 16913358972)) (node (lf 15906250925) (lf 53332690001999) (lf 3309933) (lf 15906250925))) (node (node (lf 10134610055) (lf 103916399665309) (lf 68726792429613) (lf 15033172003)) (node (lf 10671546515) (lf 12101532530700077006856) (lf 14020088513050675216444) (lf 16912449603)) (node (lf 1008894837821505680) (lf 123709085524113) (lf 3547567) (lf 1008894837821505680)) (node (lf 7449600047) (lf 1585320401457348640) (lf 3473785) (lf 7449600047))) (node (node (lf 110512261111941) (lf 69823216705567) (lf 69826572574767) (lf 11275124776)) (node (lf 837756402579759250) (lf 1925339) (lf 141304157438144) (lf 835670)) (node (lf 1026915284316102788) (lf 1843401) (lf 3391821) (lf 1026915284316102788)) (node (lf 106114751766697) (lf 107598678058756990325784612) (lf 9663963152) (lf 106114751766697)))) (node (node (node (lf 1204357) (lf 1360022) (lf 66527500755017) (lf 15771861020)) (node (lf 6493974569610265067656) (lf 1630403) (lf 9445818464107209818288) (lf 12080627764)) (node (lf 720663361889681550) (lf 5302181903) (lf 3277083) (lf 138553766936676)) (node (lf 10994736881380318609442) (lf 16980353243) (lf 3539297) (lf 10994736881380318609442))) (node (node (lf 11074084997) (lf 68723570860061) (lf 893035) (lf 15771877406)) (node (lf 99516339626131) (lf 56630687899719) (lf 8389566565) (lf 704579)) (node (lf 4362346513) (lf 62128917192777) (lf 3375413) (lf 138554572243056)) (node (lf 12684992653) (lf 69825498701855) (lf 3375473) (lf 12684992653))) (node (node (lf 1122313) (lf 106115557138589) (lf 132507057823917) (lf 1925155)) (node (lf 1261025489326342152) (lf 15638012041) (lf 140754468831420) (lf 13422477384)) (node (lf 811043) (lf 8855378520966094717072) (lf 3342661) (lf 811043)) (node (lf 11745419407) (lf 123710025212065) (lf 3219847) (lf 11745419407))) (node (node (lf 900812293645844612) (lf 4362592305) (lf 110621361578709332567638062) (lf 11275272232)) (node (lf 85835946946058649289785356) (lf 7315529805) (lf 3227907) (lf 983126)) (node (lf 11745435815) (lf 8255135771) (lf 3408215) (lf 11745435815)) (node (lf 132503030833297) (lf 127558718357668) (lf 13087408144) (lf 132503030833297)))) (node (node (node (lf 1597587) (lf 532521) (lf 62129454227529) (lf 10603487262)) (node (lf 7674638256168252850312) (lf 11953832472922519257092) (lf 958563) (lf 12885606464)) (node (lf 999887088878010510) (lf 16040730831) (lf 3522847) (lf 16107044966)) (node (lf 1925295) (lf 15101304989) (lf 3457381) (lf 1925295))) (node (node (lf 1105927) (lf 33538661785629) (lf 1958123) (lf 10604232734)) (node (lf 10537312389) (lf 98531217785703672605851654) (lf 8523849851) (lf 15301640259)) (node (lf 106113677910173) (lf 101553901283135817486237712) (lf 3326265) (lf 16912466044)) (node (lf 3288719399) (lf 69825364418591) (lf 3482023) (lf 3288719399))) (node (node (lf 4899020805) (lf 139101174472861) (lf 139104127590573) (lf 1032227)) (node (lf 50029859676187) (lf 1695949) (lf 1720444884832075838) (lf 13422649416)) (node (lf 99517413531813) (lf 1810581) (lf 3424585) (lf 99517413531813)) (node (lf 62125695639569) (lf 15101304993) (lf 3441021) (lf 62125695639569))) (node (node (lf 112710479126669) (lf 141300197728417) (lf 62129856946281) (lf 12080144436)) (node (lf 86322065875085) (lf 7315496973) (lf 3326211) (lf 15033221216)) (node (lf 95668787273862) (lf 68725987057755) (lf 3539287) (lf 95668787273862)) (node (lf 132504104607889) (lf 13208364209916567371846) (lf 86871887822876) (lf 132504104607889)))) (node (node (node (lf 4630585349) (lf 4228358203) (lf 66528037642281) (lf 10603749406)) (node (lf 10403111059) (lf 13490495621) (lf 1007667) (lf 12885778496)) (node (lf 4362346527) (lf 8781650092566125265038) (lf 3326247) (lf 16107044971)) (node (lf 4094009381) (lf 16980353181) (lf 3424615) (lf 4094009381))) (node (node (lf 4764917767) (lf 95507501207548606221221916) (lf 62129722662957) (lf 548899)) (node (lf 1237015) (lf 44535120453701) (lf 8523833403) (lf 16107044931)) (node (lf 106113677893777) (lf 132505178579145) (lf 3309887) (lf 106113677893777)) (node (lf 4228243495) (lf 123160269373598) (lf 3375481) (lf 4228243495))) (node (node (lf 110510650499207) (lf 139100905906333) (lf 1957999) (lf 109962437656616)) (node (lf 120407194837147) (lf 1695939) (lf 141304224686273) (lf 138551887888456)) (node (lf 125905424130181) (lf 1540282755446358086) (lf 3244363) (lf 125905424130181)) (node (lf 132503030849705) (lf 1876069) (lf 3441023) (lf 132503030849705))) (node (node (lf 96217938927759) (lf 140750441808032) (lf 13577312605488510992432) (lf 123157382692916)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 3227913) (lf 15033368672)) (node (lf 97318121824421) (lf 53332555702301) (lf 3277149) (lf 97318121824421)) (node (lf 4094074931) (lf 1908841) (lf 105563585773596) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a39cc2af06bd 0x161a39dc2b1074e 0x1362285c50b0b8a 0x127426c473d896e) (w 0x164e2ea85928e7f 0xeac1b247418b62 0x1d162ed856c8e87 0x104c16183650aaa)) (q (w 0x17542e94747855e 0x130c3a4c5850ba7 0x11141be874b878e 0x1d3e3a285068e9b) (w 0x17623a8c4a506c1 0x1d562e887538bb6 0x12dc1db84c709b2 0x130c2e985b08eaf))) (q (q (w 0x30c3a145b188fa 0x1d661ee83f68e87 0x144e2c285d50a25 0x1d6e2ec85db0b7d) (w 0x1bfc319813d0d49 0x1d7e2ed85828ebb 0x1d8e1e487618bb2 0x15ca3b2c4090905)) (q (w 0xfaa3b3c5a10b6e 0x1d7c2b64769884e 0x162e2c6858a8ebf 0x88e1b7822301b1) (w 0xd7c1b7c49d09a9 0x574384819a8ed7 0x176c2a1476d82ae 0x1dbe20186f48a87)))) (q (q (q (w 0x16ba3b8c1e70335 0x16042b147738bb6 0x1dd60c782d50a52 0x623bbc0b3040d) (w 0xc443b547798166 0x7cc13d430f861e 0x1dae12884d08623 0x14ae0c784f90a55)) (q (w 0x13423bdc173041d 0x1754298477d84ba 0x1dfe36280188a63 0x1e0605c825d040d) (w 0x17623c1c16f041d 0xf4c26845438a86 0x1e162e285c287a7 0x63a2cdc5db0b35))) (q (q (w 0x1dcc2ec45298a52 0x1dce0f9827e8bb3 0x1e1e22981e90925 0x6239fc73f06c1) (w 0x7cc0c546218c42 0x17142eb47898852 0x1de605d87788f17 0x15c23c6c29d07dd)) (q (w 0x1e3e2ef85718b8a 0x17142ab479186be 0x1e4e1e482c50b0e 0xfac1f781ad08b5) (w 0x69c0d6818c8f2b 0x96c0cd41a788b6 0x1d24263425b8492 0x5860b082088f2f))))) (q (q (q (q (w 0xd7a3ccc5bd0abd 0x97c0cd479b8752 0x1d8426c424b8496 0x13de27c84f684bf) (w 0x81a27cc58d0ae9 0x1e5c1e34575815e 0x1e763af83c68f2f 0x14322acc58d0ab1)) (q (w 0xcd41e4450d89f6 0x13c4277800a8b1b 0x124417d845c89df 0x374089445d8916) (w 0x1e7e21c848c89e3 0x3fa3d0c2f30985 0x13ec29940ff81ba 0x14ce0f8827889f7))) (q (q (w 0x130a293c527031d 0x157c16a47a3893a 0x1e96120819a8abf 0x91e12c82470335) (w 0x162412cc5b70b69 0x1e9e06f83728b6b 0x1ba3d4c033040d 0x6a4103406f805e)) (q (w 0x13b4275800a8353 0x13b609483c689d7 0x9e20bfc17f04f1 0x1e743cd47ab8272) (w 0xa941f747ad8752 0x1ec606d80fc8f5f 0x1ece1b2875f0791 0x45a3dac1ef0129)))) (q (q (q (w 0xea433947b7817e 0x36c05047b98cc2 0x14823dec0b10f77 0x10ec26147bf8bb6) (w 0x110c11c84c48f83 0x1f1624e835e8f87 0x11fa3e3c24d0f49 0x13623e4c4d50bb2)) (q (w 0x1e923e5c3b704ca 0xd920b0c20702c2 0xfda3d2c2af076e 0x1f1a3e6c3630942) (w 0x1f3e13f827d03c2 0x1d3e3d2874f019d 0xba407480830229 0xd6c1c98389079a))) (q (q (w 0x81c01a8195049e 0x4f43bc820902c2 0x1ea410240358032 0x31c064803481d3) (w 0xd63628725041e 0x1b720b0c46109a9 0x35c3ba47a986ce 0x176424147d181aa)) (q (w 0x1b7402d874e8fa7 0x184c08d873506ce 0x1c6410380a30172 0x1a2c01a86330186) (w 0xc7a3eac21b0426 0xba413f81cb039a 0xe241ea83cd07ae 0x28c190835b0726)))))) (q (q (q (q (q (w 0x141c2aa80cf058a 0x1d1c2b682910bb6 0x16c20982af0f4a 0x72e1db811b0186) (w 0x1ea20e6c7d309a9 0x1f1c30987350396 0xd431987d5049e 0x1c6435286c50e4a)) (q (w 0x1bbc10d82130d16 0x17142ef431f8436 0x3c00680ca8713 0xe4e3c58594801f) (w 0x1b721e6c21b0ddd 0x1c941b386330396 0x45a1eac6130d8a 0x4f413f83d187a2))) (q (q (w 0x73c103824f07aa 0x5e40bb87790392 0x9f21eac7190d8a 0x15b21e8c13d07a2) (w 0x104c3d2817d0f7e 0x30c1b386dd00b6 0x8140a883d10c66 0xf5402481750f8e)) (q (w 0x1cd438c872502d6 0x84c352868b041a 0xc7e1e6831f0436 0xf3612887270f8d) (w 0x94e12182530335 0x64e0c981670409 0x1a2a1e8c1430501 0x82a2b6c21b0426)))) (q (q (q (w 0x11ac3ba474782a2 0x12841fd446b88d2 0xae4026820e8ef3 0xae2026c28f06ce) (w 0xa3c026804b06ce 0x86c352404d863e 0x1ea62e285b2863f 0x9fc0f1825304f9)) (q (w 0x1f4e24d83f68f7f 0x167a2cac5c50b29 0x12dc0e643898712 0x16862db85a0839b) (w 0x18d23eac43b0989 0x1f5e3788737076e 0x155a2cbc5b70b2d 0x1e2c2e145578f52))) (q (q (w 0x12a425b84b5098e 0x170e3a285be8b6f 0x1e2e15784b506ca 0xd823adc75b0969) (w 0x89a2e1c4b50b86 0x1d6c39e47a981ba 0x1f6e04d82068fb3 0x3f23eec29107cd)) (q (w 0x113426740fd81ba 0xb1e19982c68fbf 0x2a180c30100f1 0x78c3e344f789ee) (w 0x1f8e15783fc8fc3 0x25a3f2c07f022d 0x9943ab47e780fa 0x1fa60b182088eaf))))) (q (q (q (q (w 0x1184138854309b5 0x120c2ab82c48a87 0xfe22abc33308c2 0x6a410447eb87ba) (w 0x1fb62e084b48353 0x150e1db82650a85 0x11fa3f7c16b041d 0x8a43a347f188c2)) (q (w 0x9c42a385448e8f 0x73c08b42718bca 0xf741fd4545841e 0xd823fac2af0fe7) (w 0x12dc1db87cb0f1e 0x72c02582b88fef 0x18cc38c83670dba 0x184c362820d006a))) (q (q (w 0x1bbc39287c7049e 0x1cb201ac31f0436 0x51427185f503ae 0x12e0e9827904f6) (w 0xc7c10d804d006a 0xf5201ac21b0e6a 0x5d437783670572 0x1b1439287c7041e)) (q (w 0xd418f87350096 0x9fa01ac21b009a 0x85c01a404b827a 0x1362e2859e806b) (w 0x72e12a82450335 0x186a0ebc4a90fb1 0x9c43e542b9876e 0x145a138c265096e)))) (q (q (q (w 0xd42b6431f8a8e 0xf5625b87ca806b 0x145e16a87990a95 0x167e13f87e104f9) (w 0x1cf22e2c25104f9 0x10dc23946c5876e 0xa3e14782ba88e7 0x1162153c28d054d)) (q (w 0x10d422d42bb886a 0x112e217844a88b3 0xa620b6c14b02d9 0xa1c15a4299850a) (w 0xade14382b6856b 0xa5a22dc43108dd 0x10c42364297850a 0x5560a4815488db))) (q (q (w 0x1fd2237c0c90ef5 0x30c3d24799880a 0x69e21a81a68f4b 0xc3a3a6c4af0e99) (w 0x10c4235430f876a 0x155e205855688d7 0x2a27ac4f50015 0x148c0c7400b89e6)) (q (w 0x63e292818e89e7 0xb52291c55b05a9 0x158416a45258aba 0x15762b182d48ab7) (w 0xbe216ac56505a9 0x15a418942f98ace 0x15862bc83708627 0x129a1b8c57b06e1))))))) (q (q (q (q (q (q (w 0x176c18944a78b76 0xbe62ea82f88627 0x129a2b0c5d50ac1 0x151c28a44a78baa) (w 0x140e2a385028a2b 0x13ca2a3c5cd0aa1 0x173429144f38b9a 0x63e2e7818e8a47)) (q (w 0x13fa292c5cf0a49 0x16f428244ff8b7a 0x14662de85188a0b 0x152a28dc5bd0a35) (w 0x16f42a9454b8b7a 0x2e2d5800a8aa3 0x14022a9c5ab0ab5 0x16042a645018b02))) (q (q (w 0x13d62c084f48a9b 0x147a2adc5810ab9 0x150429b451f8a82 0x150635e80188a6f) (w 0x6216fc2df0031 0x190400c428d851a 0xa0e14180188abb 0x6216cc2d90031)) (q (w 0x197400c42e585ca 0x159635c80188ac7 0x622b3c6ad0031 0x1b2400c45698d26) (w 0x15ee36680188af3 0x622c0c6c10031 0x1aec00c45ab8d62 0x16f635a80188b77)))) (q (q (q (w 0x622e6c6790031 0x180400c45cf8bde 0x5e00b82e88033 0xba2008c01105d1) (w 0x103c3c54015802a 0x6a4017816685d3 0x5c3bf45d58412 0x176e3928011002a)) (q (w 0x1f522f7c59307c9 0x5741044601895e 0x19ec15786828c83 0x1c419482f88cbb) (w 0x1c622283830526 0xbe634484610d05 0x1c5a194c15b0411 0x1c3a33cc403082a))) (q (q (w 0x1a02349c4a90956 0x9fa356c4ab095a 0x1ac613e81cb03c2 0xce0c980330409) (w 0x174c1f2849b0985 0xaea0c9c4af0b26 0x134410282fd035a 0xcc10342fd899e)) (q (w 0x7ac0f0819a8067 0xc8c19582d48d6b 0x1aee21e847c8d73 0x1af6217843108fd) (w 0x1c32360c761078d 0x9f220cc41f0832 0xe941e3441f8232 0x5c2b446c986f2))))) (q (q (q (q (w 0x262366c011002a 0x1f9a3c5c07300ca 0x11841fb47d580be 0xcec04c47d987ba) (w 0x1f8603980650022 0x19223f3c26709b1 0x1fd60a4814f07ca 0x1fe62f2831f0211)) (q (w 0x1b1c3fdc43b07c5 0xa2e142828b0d6e 0x8fa363c4b70c01 0x12ec26347fd8a72) (w 0x1f543bf47ff845e 0x6f426b478b8f16 0x6f426d47d58372 0x148c2b548018372))) (q (q (w 0x13dc2a74337866e 0x153e1428027052e 0x1faa01fc03f07f5 0x171a0dbc1bd036e) (w 0x94410341bd8b2e 0xf601e803e8ad7 0xf8a01fc2eb052d 0x944102459787ba)) (q (w 0x10cc21884d49007 0x1aa426f87308867 0x6ec08548058e6e 0xc2426a41bb8372) (w 0x1312403c3ad0792 0x59a0cec447033a 0x542b2480988a6 0x15e2405c011002e)))) (q (q (q (w 0x1a84366480d8176 0x203e2d085c68d9b 0x16aa408c5ad08d9 0x1bac00b8011002a) (w 0x1e2e09a878a9027 0xb0a40ac38909b5 0x2e41034817852a 0xe6c2ed4819849e)) (q (w 0x130c1c983e29037 0xe4e257844505d6 0x176a40ec22904f5 0x1cf219fc339067e) (w 0x12dc3cb46c18d82 0x157a410c3af103f 0x1f3a411c3ad074a 0x78c0cd47cf8272))) (q (q (w 0x2ec00c41ed83da 0x79404a40198172 0x209e25c84c2904b 0x135200cc0b30031) (w 0x13523b0c3c70ec2 0x1fc04a4829896e 0x91c10341e583ca 0x2024102482b8172)) (q (w 0xf8a404c4cf01d2 0x20b62578293088a 0x169a417c0410569 0xc141fb454d8a9a) (w 0x16a422d45a78612 0x25c01580949063 0x20d63c284b49067 0x1e5a41bc3c70b0e)))))) (q (q (q (q (q (w 0x162c2e448398756 0x20f614e81669077 0x20fe09483810e95 0x11343dc85fb0ce2) (w 0x196c1f588190872 0x197c3368219053a 0x100c20784090cca 0x126425a83ff093a)) (q (w 0xfe2420c7850cce 0xd8424b80bf0fde 0x15c40268841096a 0x125e33387b90f0a) (w 0x25404b802b00f1 0x210605f820e8057 0xfe41b0884382d6 0x118425b85b0908b))) (q (q (w 0x118425b87c88b63 0xf3e1e783d28f93 0x12d21e9c4dd0999 0x11342664847881e) (w 0x9140f6827e9093 0xabc2ab484b84fa 0x213624e83608aaf 0x1d7e1e3875f06c1)) (q (w 0x213e25a883b0791 0x12d2428c49d0f2d 0x137c4254853883a 0x1074197884e9097) (w 0x118c15683f690ab 0x118e23084da855b 0x1d7a404c80905f9 0x20f242bc797093a)))) (q (q (q (w 0x6a40b3483d853e 0xc6c04448598412 0x5ac3bc873890b7 0x16fc10787450b36) (w 0x12a417484b5017e 0x11b23bcc2af081e 0x20e2169c44b05a6 0x20e63af8499093a)) (q (w 0x217605d80b30ac5 0x196242fc2190cdd 0xe042fd82151032 0xf1c24b858690c3) (w 0x199c1ba840908c2 0x19cc20f84d10cc2 0x85432c885f0cb6 0x97e12f83c6883f))) (q (q (w 0x107c40487df0cd9 0x211220fc2150cb2 0x12d42df87450b36 0x135424a849b093a) (w 0x102423084970bbe 0x137c33686610cce 0x19cc42f865b083e 0x19b220fc2150cb2)) (q (w 0x11ec13c85e903ee 0xf1c1e281190262 0x1e142c584c3096a 0x17742ef85e30ba6) (w 0x19c443084a9096e 0x217c32d8673083e 0x17a40fb84e488f7 0x464098827d04f2))))) (q (q (q (q (w 0x196c337841f0786 0x100c236449790be 0x11dc19683250896 0xce1ef8032864b) (w 0x234051810501e1 0xcc22582f7040e 0x7dc0f685e9064a 0x71c10a86590cd6)) (q (w 0xb4a019c4770cda 0xd2432f841b081e 0xcc13c848d028e 0x40c075866d03b6) (w 0x9ac11f83ff08ee 0x16a429c85a5096a 0x140c3c2852d0a76 0x161c0c784f30a2a))) (q (q (w 0x10e40d1821f0b1e 0x125c3a58797078e 0x1cf426a81c708be 0x12dc254886108f6) (w 0x19a431c841f0ce2 0x85442f865b0786 0x1e5a019c66f0ce6 0x12a4430808d8252)) (q (w 0x93c33885fb096e 0x1964019822904a2 0x217c32d866f042a 0x119426a40338ce6) (w 0x76e1878312820b 0xd9411fc76707ed 0xf7425787fa85a7 0xc4e2ec847c861f)))) (q (q (q (w 0xca192c22904f1 0xd9c32f40338f72 0x107e02c8556865b 0x167c0e985e90cda) (w 0x186409e804b0f9e 0x12d42df87450f4a 0xcc331866b081e 0x198c19686670cc2)) (q (w 0x12e33984a90066 0x1862196c2510ce2 0x32433086670f4a 0xb1a0bac175041e) (w 0x1e404c85e900b2 0x1bc1ad82910546 0x217410487e907b2 0x1564300866502ea))) (q (q (w 0x16fc2e485d30e8a 0x16dc25a83750b82 0xcc331865f083a 0x198a037c4b70952) (w 0x19b4037803306ce 0xcb4271827504ee 0x93411480330cc6 0x1f1c1288671049e)) (q (w 0x1f32037c6730cd6 0x19ba03cc7450b36 0x7240bb406f80de 0x9362aa82c482eb) (w 0x134213bc3450925 0x19bc0258671072a 0x12e03780330cc6 0x3241078049022d)))))))) (q (q (q (q (q (q (q (w 0xe841db8619027a 0x12d42df875309aa 0x1984333840908c2 0x12a425b84e30cda) (w 0x217433984e10ce2 0x198c025866f040e 0x582019c06f0066 0x51435840498f1e)) (q (w 0x196410a866e8097 0x217c32d40338066 0x10041f240338066 0xd4c3af406f87ba) (w 0xcb61bb83a3058f 0xa2c1ecc1bd0969 0x1632145c6b7082a 0x4743af446d8246))) (q (q (w 0x6f41f344778756 0x11ee12b84d0837b 0x134a0dec1bd0969 0x1d0423e4497873e) (w 0xa741f5450387c6 0x14e6098858c8a5b 0x124a2abc121078d 0x13843b545a583e6)) (q (w 0x6c60d884588bb3 0xf1a2f4c76309b5 0x70c22d465b8756 0x19a61ba84d28ccb) (w 0x89a358c1ab02c9 0x574102474181c6 0x1dc60ee87708f1f 0x5b212ec25d0bfd)))) (q (q (q (w 0x1f361fb83fb0386 0x12ac21d83d907c5 0x1f3e25b876087b3 0x282156c40b0559) (w 0x107438b40a18166 0x48c1e447fb881e 0x1d9c1b248098662 0x1e5a3b3c2af0f32)) (q (w 0xfea422c381046a 0x21760a7814b055e 0xfe242fc0350c71 0x2186328864b08c2) (w 0xd6c431c3750b6d 0x18e4212886090cb 0xffc0a7814b0436 0xad2430c5bf0b36))) (q (q (w 0xfec234852306a6 0x15242a3864b07f2 0x1fd41f38445052e 0x164c253859b0c92) (w 0x52c2e085bf10c2 0x5240048005029a 0xffc326863f029e 0x12d415e84b70952)) (q (w 0x2632984a907fe 0x19120a6c0bb0651 0x16fc2cd864b10ba 0xffc0048643096a) (w 0x18f2004c6530952 0x2432b42b58432 0xc8c28b803e8013 0xf9c36483c9087a))))) (q (q (q (q (w 0x164c2c588550fea 0x185c2e085c9075e 0x1574094846f096a 0x143c080b30bf2) (w 0x193431f814f0292 0x944074856b07fe 0x195c0ae86490956 0x194c00486551006)) (q (w 0xfe26f827a800b 0x200c0c180050ca2 0x16004865504a2 0x18f40a4c2190ca5) (w 0x86c31c4005800a 0x1632980050a2f 0x1384128818304f5 0x195440180050c8e))) (q (q (w 0x14323885f0012 0x2640783f8800b 0x1632980050569 0xb60ad802d0311) (w 0x194423080090969 0x18f4255840303e6 0x62c0ae82190c92 0xb42ae80430312)) (q (w 0x53c0a5809b041a 0x194c3258657000a 0xea409883c88013 0xd241a285e70c8e) (w 0x19440f9848d0642 0x10e4321845f08c2 0x162c3fa885d07f2 0x16fc2e485930b36)))) (q (q (q (w 0x53c0a584b50b82 0xb632484030956 0x195c002865302ba 0x1f1a0a5c64b0c8a) (w 0x193c0a582050f06 0x2632982b50012 0x1914325802d0cad 0x2432081490c7a)) (q (w 0x194c28b80050ca6 0x261b78360800b 0xfe2016c3950999 0xea426a4149902a) (w 0x9043c7414b896e 0x60e14e835a829f 0x196a15ac2150ca5 0xbb41c3436f8242))) (q (q (w 0xc1424e879a8a2f 0xad431d4547900e 0xe240b04005800a 0x152620187f2856b) (w 0x6722aec4010fb1 0xbb41c9419d895e 0xa2e349828a8727 0xf62025c4e10095)) (q (w 0x12a441b43d9882a 0xefc17083c08bcf 0x19bc03485f4877f 0x19bc030877e8783) (w 0x185e0ab88028bf3 0xa5a31cc39f0ef9 0x124a31dc55f0a96 0xd8a229c45303de)))))) (q (q (q (q (q (w 0x124e15783550182 0xf7431ec2af07ed 0x190e384880a8c7f 0xf2a322c0c106c1) (w 0xd8a323c4b51076 0xcc43234649855e 0x193608e88548c97 0x193e1d783ab0de5)) (q (w 0x193c31283a90c6d 0x194621d85b08c9f 0x5400880170b9d 0x127408245cf8be6) (w 0x194e3b18160820b 0x195625e83b109a9 0x22088c13b0221 0xd8232bc0c3076e))) (q (q (w 0xf1a32dc0c30766 0x1f423b1c3c905da 0x14235477d800a 0x13ae00284ea88d7) (w 0x13da005c0050015 0x1427744f7800a 0x13d600284f489df 0x14aa294c0050a51)) (q (w 0x14293452b800a 0x13ce00284f28a4f 0x1dd20c7c005031d 0x142a74775800a) (w 0x153e0b9818a800b 0x1f463ba829307c5 0x145c2bfc5530afd 0x13d428e816c8a2f)))) (q (q (q (w 0x694246403b8076 0x10040a441ad835a 0x13f20a4c3dd08c2 0x5b2275c05d09d6) (w 0x136a27ec5270a36 0x542de45278752 0x1f6637d80170022 0xf423f9c4f705a9)) (q (w 0xbc0c343d184a6 0x15b4019402f8316 0x148c2be83848feb 0x1354183847c900f) (w 0x9642df875308ca 0x30c1b044658b8e 0x7cc335480b876e 0x10d4267480f8e42))) (q (q (w 0x157c2a882b6902b 0x1024208880e856f 0x20de10d866a901f 0x133a42ec4350a59) (w 0x12b4393868704a2 0x1dd242fc4350952 0x10d401644438886 0x1c9c1e68814805b)) (q (w 0x20dc3924815832e 0x2176213885c90c3 0xf34433c2150d0d 0x1c9c21a8197099e) (w 0x162c33483ca899f 0xcd409887650b72 0x74c13a84e10fb2 0xb8c0f885cf086a))))) (q (q (q (q (w 0x1c8423082dd05ce 0x133c395886103e6 0x1c2213ac7250e4e 0x9643f8843b10ba) (w 0x12a440784b50b8e 0x7cc390872b0e4a 0x133e13a81d310c2 0x1d942d9878510a5)) (q (w 0x12a426786d90666 0x7c42e781d30e4a 0x118416e82e705c6 0x21840f9872104ea) (w 0x12dc26142758e56 0x9d613a871485cf 0x1a82267c0350065 0xfb213ac2750432))) (q (q (w 0x6640cb87090eda 0x1f741ad45b3886a 0xf922e7c1510b73 0x1dd20cfc19f0346) (w 0x9d439243e5838e 0x19a610c872484eb 0x1baa3b2c4b70989 0x166c31e47dd8752)) (q (w 0xf2432985830936 0xea4230832f0816 0x1f3427a851c8fe3 0xa04127860e8a3b) (w 0x203e13a81190252 0xf1242ec3810c1d 0x10f43ba48698752 0x1e440b0443d887e)))) (q (q (q (w 0x1284026863c8f23 0x11840b087910bbe 0x854392486b855e 0x4fc127828090db) (w 0x203c32383810c1e 0xb8c16e86fb069a 0x1c94190885f04ea 0x10a441b42dd902a)) (q (w 0x10d421b848b05c7 0x1a1a1a6c72504ea 0xffc1a682dd10da 0x10d421b848f0916) (w 0xb7639086a104ea 0x156416282af0dd5 0xffc42f84b50b92 0x16439283210916))) (q (q (w 0xd1436c834b0be6 0x9d421a8437091e 0x1a8438a82dd0e42 0x4c43ee83c885bb) (w 0x20ec19083490be6 0xd3639284a9096a 0x104420185b30cd5 0x9d42468725069a)) (q (w 0x1c544338435086e 0xea43bc434d8e4a 0x1c9438a86eb086f 0x1cac1a686d90b67) (w 0x138c37d84df0e4e 0x16da1a6c7210d42 0x1c94114824f10ba 0x137c2d987268be7))))))) (q (q (q (q (q (q (w 0x1a8427186fb0e56 0x11a426a45b38e42 0xb8c36c44d5875a 0x1c9416e834d0b66) (w 0x31c3de42dd8e42 0x1c9410c82dc85c7 0x183c12b849685bb 0x10d409981290d42)) (q (w 0xf241bb86b8869b 0x31427b4497878e 0x8b426245b38182 0x102438a466b8976) (w 0x1a84270802c8db3 0xb639386fb0cd2 0x19a616e86d90e49 0x1cac36cc4b702c1))) (q (q (w 0x12d42df87530e2a 0xb7401684a90cd2 0xd341e3402d8e4a 0x12ac25a85c90b16) (w 0xf34269876d06ea 0x85435086871006 0x65c39386690432 0xb443084350332)) (q (w 0xe0427641978e4a 0x162c40c860f0333 0x1c9425484b50b92 0x86410a86a10d0e) (w 0x1c9401681970cd2 0x1cac3ee86fa805b 0x1a84343881509c2 0xb43928219042a)))) (q (q (q (w 0x2cc2a041978e4e 0x1804384814d0c82 0x4f42e982790452 0x12d431785c108de) (w 0x12a44308275076e 0x854343866905ba 0x864350872b096e 0x1bac0cb802d0e4a)) (q (w 0x13942f9827a805b 0x19a4395802d0df6 0x86410a86a10d0e 0xb7423a81970982) (w 0xfe2016c72504ea 0x65e23081610936 0x6fe0df81c707f1 0x16cc27b82b306c5))) (q (q (w 0xd7c186882884eb 0x1f414742dd876a 0xc6e16880970636 0x9721a6c4470989) (w 0x12ec262425d84a2 0x12ee06e810e886b 0x1f9a272c7ef032d 0x87c26c44ed897e)) (q (w 0x137c34c4541897e 0xc435845f389ba 0x1aa427087028063 0x1a64401867e8c1f) (w 0xb40cd462f8e02 0x1176016845c8337 0x91a125c02d0495 0xb43ca4247805a))))) (q (q (q (q (w 0x1a1e01687c68cd3 0x167a129c02d04a5 0xb40e5459f805a 0x96e016825a8397) (w 0x1ad2008c02d0021 0xb400a46a1805a 0x5e0168016802b 0x20aa358c02d0fc1)) (q (w 0xb40f646b5805a 0x1bae016884a83db 0x12a37dc02d0f7d 0xb43b8404b805a) (w 0xb601683d08e13 0xf46303824f040d 0x9e238ac4e30b3d 0x442e6472183a6))) (q (q (w 0x1c9e064820e8e4b 0x1cae0c987470995 0x1842279c4f30ff9 0x1caa3a3c6a3026e) (w 0x10ec25a85c10ba6 0x1db60b786868e57 0x1c9600b80150e49 0x10940ac844f07d9)) (q (w 0x113e212818687db 0x9f4122870904fd 0x1de60af81888ee3 0x9da01ec03d0f99) (w 0x10a40c542778852 0x1fc047479583ea 0x77c0f4819a811f 0x19fc32086f483d3)))) (q (q (q (w 0x158625c85608f7b 0xd161a284290921 0x66a248c0430309 0x1efe107822702de) (w 0x83c06480c70ad1 0xca4103825b02de 0x274113819a8f8f 0x11bc107856902de)) (q (w 0x1f1c10280e902ae 0x1f343c1825a8f9b 0x138409e87708f9b 0x109c384818c8fbb) (w 0x1e223f0c15d029e 0x10940b447e782e6 0x16f23f7c1850316 0x135a3fec0c70192))) (q (q (w 0x138c37d480f88ce 0x13c6278819a8df7 0x61a233c46708fd 0xb0240ac02f02d2) (w 0x31c3bf42c185da 0x16d4241482b8192 0x68e0d184f28907 0x30c3fb44f3838e)) (q (w 0x32e24880ca8fef 0x13e42d085e3032d 0x1a43ca44918ae6 0xcf41a185da8f2b) (w 0x212e1dd85da906f 0x17d2238c471091d 0x1143bf448f812e 0x217e26e884890bb)))))) (q (q (q (q (q (w 0x1e3a3e9c4610fa5 0x6240c681c904b6 0x219e09f827890c3 0x119a430c15d10c1) (w 0xac43d944678faa 0x1d7a3eac3a70646 0x1104221486d8242 0xe341cc80168887)) (q (w 0x21b61d5886c90df 0x21c62fe82570ce9 0x157215dc2d90575 0xac41694873855e) (w 0xa841f94875876a 0x1ba43bc42702be 0x3242bc487982a2 0x1e4126487b818e))) (q (q (w 0x8fa126c461055e 0x21ac15787390936 0x4c419a83ca847f 0x16842f184e490fb) (w 0x1fca2b9c57309f2 0xb0a43fc2b30562 0x20404b401d803a 0x13841d486fe9103)) (q (w 0x118a441c6a50e6a 0xea439a488584ca 0x22261db8734910f 0x8fa445c0690319) (w 0x16d41e4423f88c2 0x2fc272447d88fa 0x1d142cd875306c2 0x1c3420b872c89cb)))) (q (q (q (w 0xa840b183ee882f 0x16d60ee827a8543 0x65a446c7090315 0x1b20cbc59b0ea6) (w 0x542b3406d8086 0x18a22b3c0170022 0x2052447c6f50fba 0x1024382481582de)) (q (w 0x1ea40cd48918e16 0x1222bc4d308ae 0x12a4173400585e2 0x196e1a9865a85cf) (w 0x1f0a429c4a910a5 0x50c37d47c38962 0x1f0625787c08df7 0x1f1a15bc287056d))) (q (q (w 0x10bc22147c78ad6 0x10f6217843c8887 0xc4243fc28710fd 0x102c435489389be) (w 0x8fe205823e90d7 0x18fa395c4ab0e55 0x30c436463f880a 0x115e125845690db)) (q (w 0x1c5a395c4150e55 0x1342209c4210826 0xedc442424b8496 0x212e1dc884a8843) (w 0x1bda3f2c7e509e1 0x1c7244ac6630822 0x1c7244bc6730822 0x1a0a44cc7110806))))) (q (q (q (q (w 0x1bda44dc6810806 0xfd41af476f8ede 0x227e064857a913b 0x1b52450c25b09a1) (w 0x1c12451c41b0806 0x228e45186d3081e 0x1a0a33cc6791121 0xfba448c6890812)) (q (w 0x102436a48a582ba 0x120c1e448a78db6 0xf9618683e48907 0x40603980b70201) (w 0x2061dd8081022d 0x1a921ddc38f1035 0x85433a481b8422 0xdc2455c2191153))) (q (q (w 0xdc61d88353097a 0x8ae11582370a51 0x213211bc01f07cd 0x173225ec7cb076e) (w 0x2c43d845298162 0x1ee280807a8f63 0xa32280c0691101 0xa941518015002e)) (q (w 0xa9610a881a8547 0x1e6a3d3c39f0f4d 0x11fa143c2870512 0xaf41b4479b887a) (w 0x206e03e80908f97 0x1fd2408c52b1021 0x1a40c5484d83fa 0x16e2440c16f028e)))) (q (q (q (w 0x16436e45b98942 0x2f41ad48ad8bea 0x115415180170022 0x11ee1cf847a8547) (w 0x9140e581ed08e1 0x200c074816688e3 0x12642dc416784a2 0x22be0e584d08b73)) (q (w 0x10a4007806d0fdd 0x12c40a816f0f06 0x12e0c881f30fba 0x614027874f0d39) (w 0xa9c1ad80a30406 0x30c08d814d02de 0x11bc2b441918d2a 0xdcc072814d054f))) (q (q (w 0x13440c8861d0772 0x77c31c85ff05b6 0xf4a072c3951142 0x22a407286cd08a2) (w 0xd4c3f940e5872a 0x6463248493055a 0x229a156c2150d1d 0x1dac34743d38ff6)) (q (w 0x2f604d80bc88a3 0x104c36d840d0da9 0x197c20586668827 0x21e2209c4130cda) (w 0x86c33146678b26 0xade3b182b68cc7 0xae04a81af0055 0x9aa0d7c25d10e1))))))))) (q (q (q (q (q (q (q (q (w 0x88623181610442 0x13960b0849d09c9 0x8fe435849d047d 0xe1a366c58b0b19) (w 0x151c1e443878afe 0x162c2df87530e8a 0x10cc39445478b92 0x128401e83648aff)) (q (w 0xca3a7c739055e 0xde435c47ef8436 0x19523f9c3c9078e 0x9a426d47fb88c2) (w 0x146c26a855e89b7 0x1ce43a7849d06a6 0x1d4c219859b0e8a 0x169626f85a48e9f))) (q (q (w 0xe6c32384ad0e49 0xc5c4248375071e 0x7cc2d2848b0642 0xc5e226842509be) (w 0x1c4a1c7c5330bd5 0x20c21cdc4310c7e 0x18fc3cc85250386 0x1e1c40a41c38736)) (q (w 0x137c0f98429115e 0xa74168439b862e 0x109c430448b884e 0x169625584b48a67) (w 0xd76250835d07ed 0xdd43a7839b0cf5 0xf241e387630642 0x12d42df85c90b16)))) (q (q (q (w 0x1fbc0bc83170d5a 0x1d4c27243178cee 0x1e44154848a8737 0x125424c86ad00d2) (w 0x163425a83210bd6 0xe6c2c185bf0792 0xc5c34487f10cf6 0x1fbc10a868f0cea)) (q (w 0xc5c10a8682862f 0xea415643178432 0x9444494317862e 0x30c3e6861c89cb) (w 0x29c067458d817e 0xd940c5887f009e 0xd5428687450852 0x170c2e585bf0d2a))) (q (q (w 0x113a053c4b505d2 0x29c255869b02ba 0x92412d81e902de 0x134a0f4c4e50b1a) (w 0x5cc05384d1090e 0x2cc34d85690956 0x16340f482070f1e 0x139435485ff0d92)) (q (w 0x1fbc18b8781029a 0x29e1e383750ec6 0x134c2e084390bdd 0x1c2c25583dd096a) (w 0x944401878f02a2 0xf1c1ba80a70d46 0x1c2a053c3170fde 0x163412884e50f1e))))) (q (q (q (q (w 0x12d424c84ab06c2 0x160c2c387450f0a 0x29e18b87ef014e 0x1c4401c823709d5) (w 0x1d141cd80cf06ca 0x12841aa850d0b26 0x170c2e585c10b7e 0xe619a832f096a)) (q (w 0x12ac1b080490e21 0xe601c84950932 0x83c26981730575 0x2cc0a88039017e) (w 0x185c401878f0146 0x11d40bc82510ad6 0xf243f78317029a 0x1a6a01cc3c706ea))) (q (q (w 0x16fc29984b50956 0x1a542f6839b00d2 0xcbc19a80390d52 0xc5c3f780a70792) (w 0x12ac3c787108093 0x1e1435484b504a2 0x1242c185870736 0x12618b87ef014e)) (q (w 0x178c38f858b0071 0x12434f857f09ca 0xe610c83170fde 0x1f1c23780b30af5) (w 0x1e32024c64f029a 0x86402440a7884e 0xc5c01c80498752 0x31c44f40398fde)))) (q (q (q (w 0x1adc0ae880283d3 0x12d410c84ab0d22 0x1d1414386ca846f 0x1fbc01c82370b7e) (w 0x139438b4039862e 0xc5c3f780390d3a 0xd9432d82b6846f 0x151c06187450b16)) (q (w 0x215431585bf0b92 0x12ac01b846f096a 0x1e3c05987050b76 0x1a7438e82510ad6) (w 0xe411b814d0e26 0x12410c87ef062e 0x16fa01cc3170fde 0x8540d740498736))) (q (q (w 0x6bc10a838e835f 0x4cc08c87ef1156 0x6be01c81310252 0x81c2fb846f0031) (w 0x4840d7825d0f02 0x1fbc01c81330252 0x6be10a88908073 0x8de3a287530e7d)) (q (w 0x97634e84030d35 0x97427282151135 0x1952143c0390fde 0xda215bc353113a) (w 0xf0c143844d0a5a 0xa1e10c803907fe 0xf4c14e88a5035d 0xe41ff87ef0cf2)))))) (q (q (q (q (q (w 0x133c3318039850e 0xa1e10a867e835f 0xe40d7869909ca 0x22bc272804a8577) (w 0xaec1ca81af062f 0x7421c7c0390be6 0x1e94072861d0106 0x22a445081df0d52)) (q (w 0x18fc3cc845f02d6 0xe42f981af0d2a 0x166c3a282bb072a 0x12ac12e84b50b7e) (w 0xaec1b3838f0d36 0x166c2ae870281cb 0x12ac15784b50b7e 0xe437a86fd0da2))) (q (q (w 0x19ec439868884bb 0x13841ca84508577 0xe3c2ec82ba871f 0x12d42df859b042a) (w 0x97612e83950956 0x1c4411f83b7111d 0xe412e870b0da6 0x19fc12882fc84bb)) (q (w 0xaee0728039042a 0x83c3fe814d050d 0x1fac32b816b0c4e 0x1d4c15d860f08c2) (w 0x12d42df87450b36 0xe437a86fd0956 0xd9c0728679035e 0x39433c81af04ba)))) (q (q (q (w 0xa1e1b3869484bb 0x1a6435186a910e6 0x12d42df859b0072 0x19e412e869b0956) (w 0x15c40b40e581ca 0x314159836484bb 0xbf61aa86448577 0xf4e15784930a39)) (q (w 0x113e06282b300f1 0x217a072c21901c9 0x75423f4451872a 0x11fe42183fc83ab) (w 0x18ba024c0490969 0x130410a867f02ba 0x1aa2275c2190072 0x39410a84eb071e))) (q (q (w 0x1f7415c438f835e 0xae62ec8689047e 0xedc05982a70c39 0x19d411f8641029a) (w 0x11441ca82b90d46 0x19ea153c21509d6 0xa1c2ec82b986ce 0xe5410a838f054e)) (q (w 0x8640d780e509d6 0x8542ec868281cb 0x39401c86f7072a 0xe410c869c8073) (w 0x7c43d5403981ca 0x6be26f86a481cb 0x1c643968883047d 0xa1e0d787350dba))))) (q (q (q (q (w 0xf4a153c3a9047d 0x1a921c7c7450b36 0x114c0b384eb842e 0x1e4c19083310bea) (w 0x101c02d8129110e 0x1c34337842d0c26 0x18e415780390dfe 0x221c3c941678fea)) (q (w 0x184c197805b0252 0xe437f866f0e5a 0x59c2098639055e 0x85c33741678fea) (w 0xe40b38287065f 0x59c01c871882cf 0x59c01c86dc82cf 0x2ec3f44167899e))) (q (q (w 0xcc611d8796850f 0x112a203c1290702 0x12841af42f385e6 0x1dca216c5a7060e) (w 0x3d4073444b89c6 0x39e086809f044a 0x1e0a07ac0390d2d 0x138426881cb01ce)) (q (w 0x1bba073c4cf0716 0xf3c1b9410d842a 0x5a2073c0e70716 0xf3e0c5818507d2) (w 0x1e0c00784cd00da 0x95413981cb02de 0x13841c5876b01ce 0x1b62678145027a)))) (q (q (q (w 0x744239885f0095 0x3c1e78061010a 0x9cc0e5816f0f06 0xb8426884cd04aa) (w 0x4f4270838b0ed6 0x3e267806d028a 0x3c2708771099d 0x12e3db824c801f)) (q (w 0x1b627087710cdd 0x13843b8836702cd 0xc8418c804a810b 0xe8444483db0c66) (w 0x1cb439a823f00b6 0xd9c36e84130e32 0x1b442484cd0546 0x171401c839508f6))) (q (q (w 0x13843b8800f010a 0xe542708316801f 0x1cb411f87188097 0x1b740b3804b00db) (w 0x1b2025c0390e6a 0x1cd4025803908a2 0x1d7444483670dba 0x3c01c83c304da)) (q (w 0x3c33e810d001f 0x9442da88a0801f 0xe5426784e1001e 0x12e134880e801f) (w 0x1b626484950995 0x2161a481ef0131 0x1eba04cc2450e81 0x38c13040e782c6))))))) (q (q (q (q (q (q (w 0x59e19586ba821b 0x7461a983b10e71 0x81a0f7c13d0895 0xe433e424d8d0e) (w 0x98617882c084ab 0x1e2134c30b0ee9 0x20a203cc4611082 0x125441a42a38eb6)) (q (w 0xb061e387610b0e 0xb861fc882f07ed 0x158a185c377104d 0xafc1f143178436) (w 0xe2e10a877e857f 0x190a170c55105c1 0x11d41ff84150cd2 0xe0400c835a879f))) (q (q (w 0x8a410243e386ea 0x10ec0c9806d02a2 0x19a41f4c5650327 0xf8c2e085d308ea) (w 0xf3c25a83670fb2 0x12a4146838b0b9a 0x1dfc40980390af2 0xb6416f82e50ace)) (q (w 0xfdc21383e887ef 0x1f642e085d307c6 0x12a42b38367096a 0x1dfc01c83cf0af2) (w 0xb6416f8813051a 0xf3e1c585cd05ca 0xc5a0c9c5d30325 0xb7c17285db079e)))) (q (q (q (w 0x166c0c8431785b2 0x118431e41918e8a 0xd7423f8648879f 0x1074157846102c2) (w 0x16fc3a9859b0e8a 0x15e425b831710a6 0xb7c409877f0072 0x1dd218bc2e505b2)) (q (w 0xdec117823d08ce 0xc5c2dd435d8706 0xd0416843178af6 0x110c11e84c487d3) (w 0x119c29543f78a56 0x1802209c22f047a 0x12dc173846506ba 0x1d4c2e085d30876))) (q (q (w 0xd762e382590b7e 0xf4a225c05f1035 0x1b2c37982af04ba 0xf4e01b83dd02f2) (w 0xe3e02b8051071d 0x9e2228c37d0795 0x5743394453826e 0x11ce10a821b0d1e)) (q (w 0x15ea23dc21b0ce5 0x179a23fc77702e6 0xf5c38a44c98c9e 0x1cc4264870307af) (w 0x1cdc1ad83750e56 0x6f2264c6f30072 0x12a404d84c90522 0x7a437980390e6e))))) (q (q (q (q (w 0x1c4438e83dd1132 0x1e241e986e0837b 0x1cc43a2859b0ab2 0xf9c1ec85910b32) (w 0xc421e9c3dd0952 0x6442df43d989c6 0xa541ec873110a6 0x80c1b386e10526)) (q (w 0x1cdc365872906b6 0x64614883dd0072 0x12a439881930fd9 0x6441ba83d70e6e) (w 0xdba0c8c71d0072 0x1c0c1c084b51076 0xdc02183d30322 0x46c10681bd0af6))) (q (q (w 0x185431b871d1132 0x1a3c0ad881903d2 0x11cc10a86730e22 0x1cdc25481510436) (w 0x1cd405f86f30072 0x83c343847e8237 0xab423d815b0f06 0x1aa208dc7350236)) (q (w 0x46e39a811b0432 0x4ac25483810c95 0x64617582988257 0x207a0c9c1f3030d) (w 0x76420f41bd8752 0xa463b984ce83b3 0x44c0238319010d 0xe841db861b022a)))) (q (q (q (w 0x7c43848225039a 0x9fc13e81d303ba 0x218c1ed40478642 0x73419982b8810f) (w 0x8a42f580870742 0x9f402381d303e2 0x1a2417c889104fe 0x1a2c12a868d0522)) (q (w 0x22440244047899e 0x1a3425486830d12 0x1312043c3b704aa 0x20a42ee85d3103a) (w 0x9dc1a2843908be 0xba433d808703e6 0x4f430d83b70186 0x12dc34184cf008e))) (q (q (w 0x1a2c12a868d0952 0xff40b58078808f 0x16fc2cd83670cba 0xbe43448683096a) (w 0x95434684a91122 0x11e345804709c6 0x166c2ca82bf0eb1 0x21e1ee85d10bae)) (q (w 0x1f7a089c2290379 0x13ba08ac1e30396 0x1a2a028c05700a2 0x137c08a40578432) (w 0xebc08e82c0822b 0x4e403f802a839b 0x954345402b83c2 0x130c2798828844b)))))) (q (q (q (q (q (w 0x16fc10f85d30ea6 0x12d40eb85b70b82 0x94c13c4277896e 0x60c1f3868084fb) (w 0x2c400280250523 0x6c02985cd019e 0x5cc34182bb10fe 0x19ec1ba83650d0a)) (q (w 0x2b40138290800b 0x5442e680cf0162 0x61c017804f00c2 0x10a428280050f12) (w 0xc141ba867b0abe 0xf241e387631012 0x164c3a2858b06ca 0x172425083550a1a))) (q (q (w 0x170c2e585c10b7e 0x7cc3428677096a 0x1bec33f80eb0d16 0x195c34740058186) (w 0x186c3a1868307ea 0x1d4c33e88ab026e 0x1de2012c5830e8a 0x941b7402780ce)) (q (w 0xa74058835a804b 0x19f40128375015b 0x961ff80270b9a 0x9403087891121) (w 0x186c0a1867f1136 0x3841134025826e 0x57c0ac85cd0336 0x29c0b7825302e6)))) (q (q (q (w 0x1a22012c0251136 0x12d400285c90d9a 0x30c34684a9065a 0x9e33e82550756) (w 0x14a2058c3af0c99 0x4a413b40e1816e 0xa4e1d785568523 0x162c1e381330521)) (q (w 0xa4625484b50b92 0x15043ba823304d5 0x12dc26c8829038e 0xa42119c55b0a7e) (w 0x12a43b242958702 0x1a8412980fe855b 0x12c419840ff83c2 0x157215cc4b70702))) (q (q (w 0x10b215fc8850712 0xd0422542c1860a 0x4d425d86a085d7 0xbcc2a6819085f3) (w 0x68601481a107c2 0x12d2096c12d1089 0x12bc18542f38836 0x7e00f8296860b)) (q (w 0xd941af84a10079 0x160201ec59b0e8a 0xee40884297862e 0x86c396411181be) (w 0xc6610d84ea8617 0x2be05780b5052d 0xef20d1c21f0345 0x1d6216dc2d705b6))))) (q (q (q (q (w 0x20a2198c5490cca 0x382199c73d038e 0x4ec04040e18172 0xd06258866a8103) (w 0x16921a2c4df0fbd 0x102c1e74389882a 0x68e21781a2877b 0x21d21e7c4311021)) (q (w 0x4d43f243d388d2 0xf5e26f8470826b 0x3fa1ecc4df1091 0xbb428b40ff827e) (w 0xf86258840687b7 0xd72043c405010d 0x16c1c7435d882a 0x8ce219823280b7))) (q (q (w 0xe3e31584030c51 0xff638d84030e1d 0x101e39784090e35 0x140215bc3b1056d) (w 0x4414b41f583ea 0x36e06f80db0023 0x110c1fb838505cd 0x15f416a84b70952)) (q (w 0x12dc3e043858a46 0x11e418483ce87ef 0x20a41e2846b038e 0x1dc175440983ae) (w 0x107e1a5882485d7 0xc1e18483071051 0xc263c183ed0335 0x213a216c1f11115)))) (q (q (q (w 0x48e19a81230756 0x64616281910585 0xdce06f838d06e5 0x5740a78709030d) (w 0x1a4c0ae868c829f 0x10940a7442f895a 0x12b4349868d0867 0xdbc1ba85b88897)) (q (w 0x17042e485930b16 0x18d404d84b50b86 0x21ec2bc870f07fa 0x61c017814f02a2) (w 0x1b7c214878900c2 0x1c6c37883a905d2 0x83c05f844b03e6 0x1c041368475100a))) (q (q (w 0x854346402f89c6 0x1a9a017c02f0897 0x26c2bc44718432 0x614104804300c6) (w 0x9fc0a2836880c7 0x124397802f0f2a 0x56c1fe887b0fae 0x83c031842f02ba)) (q (w 0x1bc439b871b03e2 0x18e39984710896 0xfa21fec15f0319 0xbfc04a429b8536) (w 0xf361e6820485ff 0xe8c16a86b908a1 0xab21d3c497074e 0x174c2c98447033e)))))))) (q (q (q (q (q (q (q (w 0x16dc0768276855b 0x1e141bb8371078e 0x3b61d485c90b16 0x1a3a1b8c8910969) (w 0x1d43da43e98752 0xf1417784c280eb 0xc0c04442ef86fa 0xcdc04b817302de)) (q (w 0xc8404580690f2a 0x3840c1408988ea 0xc240b787890086 0x226c13c824304a6) (w 0x7cc04485eb000a 0x15c33a86770d0a 0x30c174867b0206 0x95434684a90d06))) (q (q (w 0x180434040058d16 0xaa413c848b0452 0x174c01e81f100d2 0x16fc28f85eb093a) (w 0xe9c09185c30b82 0x14344889106e2 0x15c33a86770d0a 0xcb43b187f50ada)) (q (w 0x4841e4832106ea 0x1a0c06182e90cf6 0xe042fe84a90756 0x1a2c12a868d06de) (w 0x17ac0128026800b 0x19ec2fe8005027e 0x30c1b782e90702 0x19d434187f50242)))) (q (q (q (w 0x1a3425483ab00ae 0x1a3a002c68b04aa 0x12d43a183f50296 0x161c3a287530f0a) (w 0x1a3425480050b06 0x19f4345868304aa 0x173423787f4800b 0xe042fe82e30036)) (q (w 0x1a3a012c2250d1a 0xb541af849d09aa 0xbf401284f710fe 0x1a0c33b86850576) (w 0xdf42df87530e8a 0x1a34002861b06ee 0x3b2012c3e9044a 0xbbc2638233056e))) (q (q (w 0x19dc3428307096e 0x174c00280570d06 0x16fc3a987450b82 0xf14112868d0952) (w 0x1a3c34585c90b16 0x9633e802507d2 0xdc425482550d19 0xff2013c68b08ea)) (q (w 0xe04046403d80ce 0x1efc11482530bfa 0x1e0c18483ed01c6 0xea401e85cd018e) (w 0x1a2425b81f30cfa 0xffc423867b004e 0x104432c846f1136 0x89434684a9096a))))) (q (q (q (q (w 0x186c3458683004a 0x1a3c02b8675000a 0x19d4023868e800b 0x1433f867d00ae) (w 0x960618364800b 0x12013c1b30601 0x94400240478d0e 0x22617887a080af)) (q (w 0x7740b780b30195 0x19043c1814d10f6 0x1a4c10c86a7079a 0x2032045c4a9085e) (w 0x236343824d0eee 0xbc13f8367028d 0x21ec031881903e6 0x122017c14d041e))) (q (q (w 0x1f5c017872f080e 0x53439b820f10f6 0x53a017c0390e36 0xe40178693084e) (w 0x12601c808a805f 0x2fc43d87d705d1 0xbc36f814d041e 0xbe01c871b0092)) (q (w 0xbc0b781730119 0x86c399402f8072 0x3fc04740498ce2 0x1f4c0b0406384a6) (w 0x2361dc83728117 0x19b2047c2950e5d 0x1db40a740cb8616 0x32c3c7842701c3)))) (q (q (q (w 0x1a1c139888081c7 0x85439640ff849e 0xeac0cc872e8247 0x206430886ed0072) (w 0x6ce25a872c829f 0x6cc2e4858b029d 0x38c38584ab0cf2 0x48c00286db0e5a)) (q (w 0x19e404740e38dfa 0x1bb43c780390752 0x85438f80050d0e 0x9b43a3872d0e62) (w 0xe4397408f8c62 0x6ce10a8004829f 0x812047c783011d 0x48c002868702fe))) (q (q (w 0x83c0658783011e 0x534065408f8dfa 0x31c14b872d0366 0x23e318808f0192) (w 0x18e032807300c5 0x1b6c1b380e3011d 0x114021820e80cb 0x32e1568774811f)) (q (w 0xc42071c1ef099d 0x1e0c10a80050d0e 0xe0c1bd80ca8247 0x32e1e982670b82) (w 0xf740eb84b50b6e 0xedc21986d31146 0x1a1c10681b50dc2 0x1b5c355827b0452)))))) (q (q (q (q (q (w 0x6cc0f986d50952 0x1b7c27184cf0246 0x180c31180c3001e 0x48e3678143027a) (w 0x6ca05bc0b701f9 0x19427181230b3e 0xd043ba40fd86ce 0x5fe40c80048247)) (q (w 0x85432f84e50009 0x137c3b541b38436 0xa443c788a283df 0x12a40de83a90452) (w 0x86c32f86cf000a 0x180c09483810dc2 0x1b7c10a80051032 0x19436b86d10366))) (q (q (w 0xd240a341b381fa 0x40c0f98279091a 0x14ec10d826b0066 0x71c148818f07fe) (w 0x8a411e822f0872 0x1d2c12f845f0862 0x12a413687610f2e 0x3ae09480eb096e)) (q (w 0xb82070c0e10f1d 0x11ac41181038b36 0xe4c11e822f0b7e 0x100c32385b7096a) (w 0x1abc37386e507ba 0xe941d484b70952 0x4a421480e1075a 0x1ee2112c3a90dd2)))) (q (q (q (w 0x3ac112824d8436 0x140d980fd00ca 0x9e4127860481d7 0x89409b8604844b) (w 0xea412681f30c9e 0x93c229422580ca 0x18242018290849b 0x68a128c60b0c1a)) (q (w 0x1d843a5825f038e 0x68e25b81211042 0x9341c7862d04ed 0x7cc21480e104a2) (w 0x9b425481a3000a 0xa44208862a84a3 0x7b212ac6190c5a 0x936127824d0f52))) (q (q (w 0x17ec208860d04ed 0x14136824d0c16 0x12a40d182550952 0x3ac112825104da) (w 0x3ae00281b300ca 0xb2c41e816f0f11 0x81c104868707c6 0x661c080190352)) (q (w 0x17ec0d1c0610fcd 0xe0440c80190436 0x140d9806501d6 0x1bc401780488033) (w 0x660028019005f 0x162c17382ef0811 0x172407685d30ea6 0x8f411785c10b7e))))) (q (q (q (q (w 0x12dc25485b7096a 0xc942db40498702 0x10c3c4866281d7 0x3a43ed85bd0087) (w 0xdd40c140ed841a 0x225442c85b7044b 0x12d406581d6849b 0x3fc3b783dd01d6)) (q (w 0x93421480e10f7a 0xedc02185bd0136 0x1be435987fd0c4e 0x7b437b80bf0952) (w 0x181c34381b50482 0x10e1148005049e 0xa7c05d889510c9 0x3b41148043029a))) (q (q (w 0x10e002820d0dc6 0x26e34387830cc5 0x1ddc2de81a30cc5 0x10c04d80e90136) (w 0x3f403280190e02 0x63a00cc0050366 0x116c2d485250892 0x12e41fc83fb061a)) (q (w 0x1b426387ff0936 0x17042df85d30b36 0x1c7425484b50702 0x1b2c44b87370c2a) (w 0x1a1c0da816f0e52 0x93c114870302d6 0x10a40ad81928087 0x214204dc1e908f6)))) (q (q (q (w 0x193c31b8477023a 0x83c05f86f30136 0x1cdc30a84a90702 0x1c0c114824f0086) (w 0x10c08d82048087 0x6403280fd0366 0xd5c0f74019800a 0x19400280190ad6)) (q (w 0x10e01c86e48033 0x26e0c7853b04d5 0xc5a065c79d06c9 0xf3a070c1010f62) (w 0x1f0c09140eb861a 0x3fe0cf87d081db 0x12050c0a10009 0x540084101840e))) (q (q (w 0xe64437838d0023 0x4600b8010823b 0x36c07d8073069d 0x1e04002400d801a) (w 0x2e605c8004802f 0x36e1d18379058d 0x3ee36c87550d8d 0xc3a091c24f0009)) (q (w 0xf8c002414d8802 0x3a60748004831f 0x120c9c45f0f3d 0x824002415782ae) (w 0x68e1058004833f 0x1205ac0b50009 0x2ec00240b38166 0x56e0ad80048177))))))) (q (q (q (q (q (q (w 0x120d9c2490009 0x58c002415d82ba 0x5960fe816482c7 0x120b4c1fd02d1) (w 0x81400241e98406 0x80e123800483db 0x120d4c1a90009 0x1fa4002420584b6)) (q (w 0x8261948004840f 0x12105c6410009 0x15ac002420d8baa 0x91e40180048483) (w 0x12124c6b50009 0x1f84002424d8c72 0x9462ba8004849f 0x1212ac78f0009))) (q (q (w 0xf44002425b8e2a 0x9ce150800484bf 0x1213bc8a10009 0x39c00242918a66) (w 0x2f60fe80bc81cf 0xc214fc7770009 0x2bc002403183fa 0x7f61438004815f)) (q (w 0x12017c02f0009 0x10cc00241ef83de 0xa1e20786e6800b 0x28c1ee85cf033d) (w 0x2fc00280cf0dca 0x16dc3c1816f06ea 0x14342c98229008e 0x1b9c2e585c10622)))) (q (q (q (w 0x86c33084b50de6 0x4640a285f100b2 0x12a4143821504b6 0x138c00780fd0de2) (w 0xe7400840058dda 0x73c04b40598722 0x25e10181410392 0x123a015c02b008d)) (q (w 0x18ca0a0c321066a 0x1d1405f882b097a 0x19435141c98ea6 0x96e25582f2839f) (w 0xa1e213815d07e5 0x19bc10b827b0d49 0x1fbc10a815c8543 0x1d840c9874a856f))) (q (q (w 0xadc1f74193896e 0x67a15bc423053a 0x108c1f742c78166 0x7a415042e1853a) (w 0x1b4114810083d3 0xdd41e585850ba6 0x122424281e90306 0x17d409883eb0872)) (q (w 0xd9c37f83210692 0x57414e8423056e 0x57419741e985c2 0xbce15b82e10543) (w 0x83c168829f10b9 0x1b405f82a90452 0x12642e9875f0f5a 0xea40cc874b0b0a))))) (q (q (q (q (w 0x1cd41c08129096e 0xbcc352817f0c26 0x108c14e83eb0872 0xb840b183670dfe) (w 0x1b60f482b70dde 0x1b4399844d07d5 0x1b615b8423053a 0xa920b1c3450549)) (q (w 0xeec19c816307ae 0x58e03682b7089a 0x5920f4c1bd0e69 0x18cc0fa81f70d62) (w 0x46409881210bea 0x21320b2c5db067e 0x12c40b2819303e6 0xea425b83e10c26))) (q (q (w 0x2542fa4165867e 0x64c18e81190262 0x5940d281ad0356 0xe441ce833f0bb6) (w 0x12dc1d483e10c26 0x108c25883750e6a 0x1b437783670dfe 0xb8415b81630e66)) (q (w 0x1b204ac06d054a 0xe040f44163854a 0x1dfc2fc854e82cb 0x696056819382f2) (w 0x12dc1d483e10c26 0x1bfc0af81f30e6a 0x1ccc03686ef06ce 0x108c04a816307b2)))) (q (q (q (w 0x1e34036884d056e 0xd9c37f406d8846 0x58e3528133012b 0x263a287530011) (w 0x4406f80c9021d 0x464036807d05d6 0x48431981310bea 0x37e04a81290c26)) (q (w 0x18e14b806301c1 0xcec3c580c905f1 0x1cb4031807d01be 0x17d40b1811900da) (w 0x184c09086330262 0x5fa031c0950252 0x3741f880f90062 0x1a840f884590486))) (q (q (w 0xe7c19d878b03d6 0x18c02c8357073a 0x58c08c806d053a 0x48431981310bea) (w 0xb8c04a81290c26 0x48431981290c26 0x21340bf4031812a 0xe7c14e8669084e)) (q (w 0x6c4080405980da 0xcbc036829d050e 0x1a94056839d073e 0x17e2031c2a50172) (w 0xb3c0318273042e 0x162031c2a50d4a 0x19c3bf80ad073a 0x18c0bf884d00c2)))))) (q (q (q (q (w 0xf04112887c80b3 0xbfa031c06d0e5a 0x11c01581e100fe 0x23c3bf402b8272) (w 0x19c42680e681bb 0x33c285806281bf 0x13c01880bf017a 0xb3c06f83670dfe)) (q (w 0x84c02c86130152 0x83c0c080a680c7 0x20e2031c84d00c6 0x1ccc31980c30756) (w 0x85c35282410056 0x60c337806b06ea 0xa7c05982290416 0x37c06e801300c6))) (q (q (w 0xb3c16686ef0dfe 0x4e018805906ce 0x8a439983811071 0xeac06181010482) (w 0x124417e84f68057 0x33c3f9817b00aa 0x118400485070b06 0x2cc3bf80370e6a)) (q (w 0x30c1d5802b0146 0x5fc30987230d86 0x5f2015c719081a 0x91c13c815103a6) (w 0x1ccc02a813900ae 0x6643f984f70bea 0x160c15d82fd0a72 0xea41cd85730a42)))) (q (q (q (w 0x20ac107873502d6 0x133c37f802b0c66 0x5fc30987230d86 0x19bc38c840d03fa) (w 0xc4036872d0dde 0xfba015c013049e 0x1a9414e82c90542 0x109c19740558056)) (q (w 0x69a02cc02b0d4a 0xa74143829105f6 0x13ac337406380da 0xa7402c82d100c6) (w 0xae02a802b0026 0x1561d484610f9d 0xa7442684270cd1 0x1bba02cc02b00da))) (q (q (w 0xdd439a871900aa 0x254018806d0e5a 0x213401540558e66 0xbec147848a80c7) (w 0x109c03681a705ae 0xa74237876900d7 0x21b2031c0630026 0x28e1be84410f46)) (q (w 0x33c23684ff00b9 0xdf428685830abe 0xbf43af85770e8a 0xc0038355014a) (w 0xe061832d0756 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11419241678047238257363361064031966135285243437075),(2,1013416027151532118),(4,15237582622516214161430),(5,1805979735667294212),(6,326707630253518710233325391745822972084357),(7,16980385985),(8,131956026753228),(9,125907571384440),(10,119860593524871),(11,16979828788),(12,869261256052768820),(14,99135754459968184181366789),(15,1459208065542299657),(18,1540282755446259743),(19,130302598029444),(21,125907571245108),(22,9445746381770133455005),(23,1135013217291935796),(24,125907571245089),(25,1376296),(26,1843241),(28,16979533911),(29,19948973304261589441044484),(30,8560320685028630929541),(31,1139543209829433520),(33,139103522725988),(35,106115557081140),(36,1416267481396878667904937543216394284772524061),(37,14093884496544566468639),(38,3449191),(40,1787969188669833225),(42,1135033015011451000),(43,139101174472756),(44,1135033013870600312),(45,1022569908321504767206524207113),(49,1135033013668929656),(50,131954348261448),(53,76171071423847403262902406),(54,16175112393),(55,107598678099293235598630948),(56,126035128835749417312296977),(58,72845455256526777952116878),(60,1022588647557220072839063461958),(61,14942214005765513011206),(64,1013423726283374737),(66,72845197002109745213046920),(67,943345372842998735326683996233),(68,14020088513050675093573),(69,945894393560867997995703713862),(70,123709756268701),(71,1122439),(74,13489864800),(75,557135888794662531743066685492),(76,1139516821147476115),(77,32038895686787773401235486),(80,84672462872628),(81,940872213068905551275705868319),(86,1031445274437066899),(87,1080950232232017972),(88,314473344264683517546634403869),(89,10000425012),(90,86321663090740),(91,66497856896837421320347781),(92,10537312308),(93,10000310324),(101,29319919527919614054105110),(109,3579078225696647258134),(113,132506252222623),(114,869298093518217361),(115,127558717841460),(116,12617556020),(117,33854018585800178959499308),(118,4237311749177297981555786200275051154778791982),(122,139101106806848),(125,38388006967746293205286972),(126,1013416027151532104),(127,266401423530833523479219857332663364526229285178392622),(128,12617678900),(129,8377618123948629903122762037837896),(130,14093884491595489370191),(134,623979815212817127169307402387),(136,68010157743385838343037070),(137,467979722856854997704817434656),(138,1139543212245393585),(141,1351806),(142,1080987620459790493),(145,106115556941876),(149,37783396443450691880722449),(150,37783433390982036237852701),(154,8191129075284660371601),(160,435803256100726314392596783185),(164,38387564200851427920691238),(165,14093884498193632993367),(166,13134644792563942072388),(167,1080932088410931287),(170,10773348923201055662084),(171,95119098552372),(173,92919806599220),(174,125905424130100),(176,14093884496544566927454),(178,309521281876015029697275756573),(179,111225344864159682825822285),(180,1026915284114505781),(182,1324083581899038726),(186,97318054715526),(191,12953296948),(193,125908846977172),(199,7231727227970198937652),(200,812186592599971412728172576772),(201,70125113921492576321437816),(203,124826276857169123925016614),(204,1585335794821480477),(205,12483674284),(206,14020088513049668231213),(207,11007066164),(208,504463087085592613),(209,103365100077108),(210,4706086071083516705170355632767096),(212,11611045940),(215,1157564208629350464),(217,139100906020916),(219,13208337187768912715823),(221,86441664311034065799340054),(222,314474553190431071833931874336),(223,13208337187768711503919),(225,487305287043602413890328299680920874065986),(228,124827162386465700428046401),(229,139101174472878),(230,314473344043282056266748518429),(231,131948912115776),(232,12618144960200965808201),(234,111225344864161882050142253),(235,4686036011203080994878),(236,38387564200843729930035217),(237,68629144009654251201440942259461283910),(242,72845455265533977341075596),(246,12617809972),(247,1139543211641413684),(254,15369019444),(257,103915527053364),(258,139100905914420),(259,125904014581812),(260,92918665748532),(262,1026913083950440500),(272,7748667836847487804650263450861598),(273,1270082716897075218),(277,14905446626656480772125),(281,63473212974262819592171896764212158494),(283,15237582613719651172374),(287,4685981958111276752969),(288,139101174136884),(291,139101174267956),(292,11678228532),(293,1153060607593136285),(294,140754468184116),(296,103364630306868),(297,106115557081245),(298,125906699231284),(300,3481969),(301,206716307021897),(302,12101532542244949114885),(303,8265010621120264962076),(304,12101532537847171063878),(308,2150170653798176453410861072367660),(312,314474552120375782775898505247),(314,1012738319093439253098075930628),(315,1153060607593136180),(318,869291496784003229),(321,80273342496835),(325,1135032458544029763),(326,108311694327940),(329,1585336894333091871),(330,2576175541247500710423878523322397),(331,131951194325124),(332,1459221259950268420),(333,70126147069782688925884552),(335,12617670708),(337,38388007003782237653893214),(338,1572917),(339,4685981958111478079561),(342,8458079279276121550873565743300653),(346,13245334269153927553118),(348,38388006895683748143300637),(349,1540287703718486023),(351,314470925933374897526839713823),(352,108211478896886720404004943),(355,11007057972),(361,272378244514564324466885181462),(362,15053020595190753755202),(364,112709740839044),(365,15034212557),(366,115465033918169381509677135),(367,113809252466820),(369,10671595667),(370,120406322233476),(371,14020097521899533074524),(372,36574286151890077655572502),(375,940940819941250617650820399181),(382,188022797295635),(386,14020088505353087230043),(387,1720444885033164879),(393,14130714927699797540944),(395,80273342496881),(396,1572905),(397,4706034071859284608583636526178440),(399,3547423),(406,4612122917624860639254),(408,60819442221795472521859221434713882694),(409,1720444885033271343),(416,1711436585125765173),(422,114852565098911131977089069),(430,7646782895130054720405976321114141),(450,34712080154090341327987238397894703216697601900590),(451,307041169708493860410606764060),(452,206716307120229),(453,80273342496821),(457,37783433336941040001228877),(461,124826276857169123925016663),(478,108203546837467422681391177),(479,15034212510),(480,905298849701363728),(489,38387232159456451411697686),(490,14093884498192089227295),(493,307041169708493862060008423452),(496,4612235510914549719069),(498,2251609936497299083896645445173292),(507,14020097521898996146268),(521,4561022405703231608063906567169634357429641245),(523,1080989262948409417),(524,125351909728297),(527,72846082454832482526281868),(528,115457101755155196991250463),(534,8560194579840548241553),(538,14020088509751603200059),(539,38388007003775089955758153),(542,279807395833728110513388732462),(545,309519165997544756919495245870),(551,15237506058024617959431),(555,9335083946569658261661),(558,633901471333153050184327233708),(561,14093884491596093440062),(562,113945944521174806136946767),(563,945897415875457571913424764975),(565,314470321470415540720478142508),(566,12987016787982039638033),(567,11342700679),(574,279807698323500492044639010848),(577,279807698175895012607363776544),(581,8449545644995675234440),(585,1540287703248609299),(595,15385134060406556999730),(621,14093884489946221633567),(630,1720444882952609823),(631,1787965337157812228),(632,67101803230256677629698198),(634,1823994134176776196),(635,1842008532686258180),(636,3514711),(637,3547445),(638,32038674249289998237229062),(639,3252489),(641,2353039321721917269672125079879748),(646,3547417),(649,2892061),(650,3547421),(652,3252517),(653,3252519),(655,3350823),(658,14499618272979467206722),(659,14093884489946423287870),(664,3416373),(667,3350841),(668,1585329197751713809),(672,1720444882952626235),(673,2576145825245690521095919175467039),(674,999895335282401430),(677,3252549),(681,14794766178158820032578),(684,3514697),(686,13208440776058035019846),(687,14610298737421724516418),(688,126035128804232467466305562),(690,1026900988382969956),(692,864771401797632064),(696,3449175),(700,1134987379439861884),(709,3514721),(713,3416421),(714,3449189),(715,107598678076773038438522948),(717,3383655),(720,3481959),(725,80273342496854),(728,2576175539736601708340871393149008),(729,1842020080779714564),(731,4686036011203080978492),(732,107602515179684354985713700),(733,80273342496870),(734,1008886589873487968),(745,3416445),(749,119860593524856),(756,38387453493361538668937248),(768,14020088513050473963580),(784,711649014467035166),(797,262470492037476336092465086468),(807,10603995231),(808,2576175539736601690325922993635408),(809,314473646385412920766806753312),(810,1720444884026613847),(811,14094852773213029195807),(813,188022595969055),(819,126036604642849102045700197),(828,131956697145449),(860,123314603042287727034376258),(862,1657386792460812336),(864,38388006895683750760792096),(866,14093884498192089202719),(867,14020097521898996146236),(868,12987079838376621506589),(876,14093884498193834369118),(885,139104395731104),(893,132506252222621),(900,106115355779241),(912,106115489857585),(915,11141374087),(925,12618036870511105556559),(926,1720444885033271358),(929,1540284404713701407),(930,3383639),(932,3121505),(934,37783433323428041827393568),(936,1540282755446104086),(937,3383679),(939,314474553190408551085539557407),(940,13208364209916567396422),(942,725145517147291678),(944,38387896273767753061204000),(945,1585320401457225760),(947,31133566520765789206003734),(954,262470492037476332793191841836),(957,11342626951),(958,2150128559605231334346751075393563),(959,80273342496888),(961,11745435798),(973,500914421684384458613345004665379018375214),(978,12618144960200697258015),(979,1139532766213562525),(981,869298093987979409),(985,29319919505397767626555414),(989,716158662482231443),(993,14020088513050473570349),(994,1540298698834763846),(996,314474553079800153585719427120),(997,1835081),(1002,34155954870289456265691158),(1009,108202919607636519171989542),(1017,8276094662233603991441753449431069),(1019,4686035992509906690079),(1020,115758115495227372037423126),(1021,14093884491596093415511),(1023,14020088509750529450013),(1024,1720444882952527919),(1027,262472305979671133941301526556),(1029,1540300897388216351),(1037,62870046294216368882516103),(1044,1720444885033402462),(1045,87421308928120),(1046,107599010100150317097787465),(1049,7674638256168252850309),(1051,1013429776952729720),(1055,37783433390988083753369629),(1061,1013432525396369528),(1062,1376309),(1067,2535588431865492539136796390588438),(1069,896311993962717318),(1071,1139543212245655772),(1075,869298093987963025),(1076,12987079838376689066064),(1081,108203546837467422882717769),(1083,1062975419631083653),(1086,1585329197751697425),(1087,262474421489161483201370275844),(1091,65977208004695),(1094,8560158547195238596744),(1110,109960827437065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724843,get4 s2724843 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724843 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xeac3b187490145 0x17d414d8058800f 0x33c3a180530552 0x163c2c1850d0e8a) (w 0x18cc06180130062 0x109c377809500c6 0x69202cc02b109a 0x6642fa861303e2)) (q (w 0x1ccc00d805908da 0x18cc1d5806d0e5a 0x154377809500c6 0xac4268427054a) (w 0x21dc056829680b3 0xdc1c0806b0c26 0x4c43f84ef0196 0x84c001884d0756))) (q (q (w 0x12c4003855f057a 0x1f5439186c30056 0x18cc061832d0e32 0x1b4396873300c6) (w 0xc402a86ef012a 0xc05580588007 0x7c40c940038056 0x1ecc15283350bea)) (q (w 0x194c39a40078036 0x160c3a28361093a 0xaa424583210792 0x2540098031000e) (w 0xac38c806d0e5a 0x109c001839f015a 0x1c05f877a800f 0xc1cf80ad0efe)))) (q (q (q (w 0x1e015884d0036 0x8a411880e50d49 0x72c0b7888c80ab 0x5640cd4059848a) (w 0x1c24446818d02de 0xf1c28980f280c7 0x127c24a820080d7 0x1d4c07781610042)) (q (w 0x163c2c184fb0a2a 0x24c0b9885a8043 0x39424580938316 0xf242fa832103e2) (w 0x1cd401380210a72 0x6c035837509a6 0x89c06881950156 0x2134213805900c6))) (q (q (w 0x25438c80070c26 0xc036872d0062 0x8601582a50026 0x7c424580270125) (w 0x17d419084d300aa 0xf1c29c83c906ea 0x1cb404a802b0062 0x65402c861300da)) (q (w 0xc009842700c6 0x11bc04c8296804f 0x14c03d822a80ab 0x4243ea80cf038a) (w 0x15431980c3020e 0x9c2c7850d063e 0x18c11380d10042 0x213421382a500b2))))) (q (q (q (q (w 0xc439180070c26 0x2ac000801b0026 0x1c64036872d012a 0x25444380030056) (w 0x57c0c940018dde 0x14e42fa842d03e2 0xea423080090b06 0x18c1138735013e)) (q (w 0xa94426842700b2 0x1b439680950026 0xc01586ef0e32 0xa940154007817e) (w 0x89c04e81828043 0x164031803d0326 0x17d4426842703e2 0xea41e3853906ea))) (q (q (w 0xac00980310e6a 0x1cb404a86ef0006 0x9e010858300da 0x45c008808308ad) (w 0x18cc22a87a7026e 0x1cd4230865709a6 0x1d14396839f04ae 0xbdc07840118ea6)) (q (w 0x9642af848106fe 0x1624400873b0a2a 0x1ae424e82230b1e 0x19540b087f30442) (w 0x143c39a83a908c2 0x13d400584ef0a7e 0x31406080c30b66 0x2e13687230d86)))) (q (q (q (w 0x1cd41d484610011 0x4430980a90016 0x1cb404a80010062 0xc015871900da) (w 0x1d4c3a280070dde 0x1e01582a5004e 0x19bc18a80e506a1 0x72c1ff840d05a2)) (q (w 0x9ac15481b5037e 0x126c24e84bf06be 0x118432b81610a4e 0xf0c39a82db077e) (w 0x1d141d0872d0dde 0x8413687530b36 0xaec17e84ef0a7a 0x4c361829d0e8a))) (q (q (w 0x1c6403680950002 0x1c1d086ef0006 0x109c0f8831a8003 0xa74152884d0272) (w 0x14e42fa802b0026 0x42c183c90642 0xe84018806d0e5a 0x2541e18007077e)) (q (w 0x1e1d480488003 0x13f2004c3af09d9 0x14377400b8082 0x4615a855c800b) (w 0x80c12880e90efd 0x822009c46f0f06 0x4e009882b016a 0x76a010c35d0969)))))) (q (q (q (q (q (w 0x1d141838469076a 0x95401940278ea6 0xf618984d68063 0xca020c7f909b1) (w 0x5740194049831a 0x138c0f1828080ab 0x18e000870c80b3 0x1c62035c1890065)) (q (w 0x206a03dc40b083a 0x43c00a80f70686 0x1f404680450102 0x86409986fe802b) (w 0xd1c08e800c8107 0x20cc20f833d0686 0x3603f80b500e6 0x81c039820d0121))) (q (q (w 0x20ac41b8013016a 0x1ce124807f011a 0x20c039811f0c65 0x17d2039c2190232) (w 0x8640398091825e 0x24610c809080e7 0x23c42580771035 0xd2c03e8075026a)) (q (w 0x79403b85da80eb 0x2040098177011a 0x1d603a834b041e 0x5d43dd800d0efd) (w 0x2bc107801302ee 0x25c080400d80ea 0x20dc107808f002a 0x18cc006807d0222)))) (q (q (q (w 0x20c0398091023e 0x184a006c1190432 0x360068219024e 0xb7c17280390bb5) (w 0x4e2d5857905b2 0xa8a00ac4290065 0x12ac15640738952 0x1de142863a80eb)) (q (w 0xcc203ec2150529 0xac401340818806 0x20e0f38032804f 0xca046c1570065) (w 0x7c4019409183ba 0x25e0f980328127 0xca04cc4250065 0x77c019409d884e))) (q (q (w 0x1a60348032813f 0xca030c0610065 0x5bc01940a382b6 0x29e0b88032814b) (w 0xca033c0670065 0x61c01940ad82e6 0x2d60c28032815f 0x10aa019c18b0065)) (q (w 0x1541f740bd82f2 0x30604b8032817f 0x86410a80190ad1 0x26405f40c5862e) (w 0xd4c13a85ac817f 0xabc2cd81c30102 0x1882040c7450926 0x10dc3d285bd01c6))))) (q (q (q (q (w 0xb1412e82c10102 0x166c02d8559105a 0x16fc2e485930e8a 0x4c18b82830b82) (w 0x8642b4841b052e 0x16ec157856507ba 0x96c2d5877f018a 0x4e3bf8565018a)) (q (w 0xe2c009821b017d 0x4e3bf8297051a 0x85410c802f0d4d 0x178c2d1808a8103) (w 0x1bbc15780248117 0x51413f40bf8dba 0x1cd42a18632818b 0x83c05a882b03a6))) (q (q (w 0x67a068c0ad011e 0x86437f40dd80aa 0x20a40df826881bf 0xf7423584d70eb2) (w 0x2b406040e1896e 0x122072c061002a 0x29c022819b011a 0x5ac3f14045815e)) (q (w 0x29e0498866811b 0x1dd2057c0a50395 0x26a078c46b09b6 0x18c36e40f3838e) (w 0x18e38c807b0802 0x22a01ec4610079 0x9ea07bc1970016 0xa414c40f98122)))) (q (q (q (w 0x10fc0dc80f6820f 0x17a42c1858b097e 0xf24329847d0906 0xebc07bc40108c2) (w 0x2be057827a821f 0x4460d78097041e 0x5403480af0181 0x138c0624069812e)) (q (w 0x118404385b0815f 0x1942043c43b07ee 0xa9c38c40c58802 0x1b7437787350e5a) (w 0x166c0468078822f 0x236157846100f3 0x760aa81070039 0x8c1b180cd01dd))) (q (q (w 0x168c161819109f2 0x7ec1de805101b2 0x80425184a503f2 0x14642a5850f003a) (w 0x157c2a980a90476 0x15543e18261100e 0xed42e885110a5e 0xabc11f808d06d6)) (q (w 0x1c8c361871900f6 0x12dc25886dd0dde 0x1cd437f800f0e66 0x1c6411f83b707be) (w 0x1cd408b86dd0dde 0x119c07f401d8e5a 0x16bc2f086010682 0xed42d085d10b22))))))) (q (q (q (q (q (q (w 0x21cc1ee808d06d6 0x10ec25b84b1047e 0x22b409280ce8047 0x8c38c40518bea) (w 0x1ccc00e870d082e 0x1b0c08b86ff001e 0x1bbc39a872d0e46 0x1bfa00ec6dd0d4a)) (q (w 0x1bbc0078719054e 0x76109801c8047 0xf6c17a82f10a05 0x13e439d40cd870e) (w 0xac4008808b093a 0x1fc0e540d98752 0x1bfc09c814104f2 0x54c1f3407f801e))) (q (q (w 0x33c159801f00ba 0x1fc31980c305a6 0x2a427f854b01ee 0x1b0c066855f0252) (w 0x3641ee84b30e46 0x16bc0b385910a0e 0x14e42fa809308c2 0x1bfc1d4839b0b06)) (q (w 0x7e3778733001e 0xde43098257014d 0x14e42fa83c1003e 0x1c3415e839b0b06) (w 0x3c37f83a90002 0x84c39a86ef0e66 0x6352871900c6 0x166c227816d07f1)))) (q (q (q (w 0x157c28d80ed0ba2 0x66c05b882a803f 0x94c13c808309e2 0x20e260800280bb) (w 0x29e17882ed0a05 0x12dc15883b50021 0x177c02681b6816f 0xea40a5801f0f92)) (q (w 0x100421d8461096e 0x1b0c04a80b707ba 0xf7405386ef0e46 0x1cd4230843b0802) (w 0x7fc253401f8962 0xdb43fd80fb0bba 0x1c341ee801f0762 0x12dc25886ef0106))) (q (q (w 0x7400087190e6a 0x29a000c2130e5a 0x844000401d85ea 0x18cc049807e8003) (w 0xa4c43485f50782 0x84c1cd858310fa 0x8c37f86dd0752 0x18c00086a5001e)) (q (w 0x1cb437787330e32 0x13e43e2401f8e6a 0x7a008c08b0022 0xccc04d401f8422) (w 0x1d143a9865b0e7a 0x1e42e840238762 0x118425b84b1098e 0x1bbc36e82af00f6))))) (q (q (q (q (w 0x110c193803c809b 0xf625b87750136 0xe841cb821300b9 0xedc31982a70dfe) (w 0xf40da86ef047e 0x8ec11682390c26 0xed41db875d009a 0x8fc03d82a70762)) (q (w 0x1bbc39186c30dba 0xa403b403d8d4a 0x3140a6806f0726 0x18c386843b07ba) (w 0x12dc26087230006 0x165436c83b5057a 0x1bbc2e885d70ea6 0xc38640298962))) (q (q (w 0x1304014800387ee 0x400f8719007a 0xa014c72d0e6a 0xa43fd85dd0ba6) (w 0x43778719007a 0x1cb439a801f0982 0xf0c1b440018422 0x7e07186fe8007)) (q (w 0x7a014c13704f9 0x7e35280010006 0xf605280670181 0x1a9408881cb1056) (w 0x594399404d802a 0x1bbc13d8229009a 0x1c3425986a5012e 0xae2026c61300da)))) (q (q (q (w 0x137c39a87330752 0x43098129009a 0x136377801f0d4a 0xb8c014803d0025) (w 0x39404b8015009a 0x84c00f86a50002 0x92a00fc01f012a 0x6bc12b839f01f2)) (q (w 0x1bac03481468053 0x1a9439981af0052 0x2411c80f08053 0x12c436187350402) (w 0x1d8c43f81530562 0x2ac37787230756 0x196c17e876310fe 0x1d4c2c787430ea2))) (q (q (w 0x141c28685310e8a 0x48406187230a12 0x1bbc38c86330756 0x7c1e180030052) (w 0x184a01ec70d0002 0x1bbc31983ab07c2 0xc00f83c30052 0x6ac042404d8002)) (q (w 0x1242fa8169027e 0x2ac067804f00a6 0x1343a6887f0036 0x196c17e8361093a) (w 0x48406187230e86 0x25c00a86330756 0xa435286ef0e32 0xf4386801f0786)))))) (q (q (q (q (q (w 0x6e000800300da 0x2423582390699 0x1cd425884b70296 0x160c2f1832d0ec6) (w 0x15bc3a284f90ba6 0x1b0c036870d0036 0x18cc1d581210186 0xc01486ef0e32)) (q (w 0x84c000801f0786 0x1d143d287348007 0x184c05480510a0e 0x30c38c86fb015e) (w 0x1bfc377801f0c66 0x1a9404b86dd0006 0x1bfc1b382130002 0x1582000c2110006))) (q (q (w 0x1a92001c3b301ae 0x1a62004c733001e 0x2b4393401b81be 0xa60648012803f) (w 0x1a5a000c2150001 0x1c0201ec6f1001e 0xf437140498072 0x1a5a026c039007b)) (q (w 0x1a52002c6e3000a 0x11142cb404f81fa 0x41416e40518112 0x2741f74053876a) (w 0x1760008055053a 0x19e08a805704f5 0x86c07a8055048d 0x1a600080810432)))) (q (q (q (w 0x2cc04f80450efd 0x2640fe82050366 0xa9c396803101ba 0x402a802b0dba) (w 0x8144158544808b 0x18cc018813b03fa 0x8fc2fa83a1076e 0xac36e871903b2)) (q (w 0x41ca885f0e5a 0x1a940d7806680db 0xa9c3968045042e 0x1bbc01586dd0e66) (w 0x1a92022c00100d2 0x1bfc01a800f00da 0x1a439986ef008a 0x11603487190e6a))) (q (q (w 0xe1a9837b0005 0xb9a033c001058d 0x1b622080698706 0x1ae056808f00d5) (w 0xc02582670709 0x174c03684b70d8a 0x23c04880b48097 0xc402a804700db)) (q (w 0x1aa203bc001015a 0x1a5434e86a3011a 0x12d42df80770d2e 0x4c035805d0132) (w 0x86402284a903fa 0x410d805500ce 0x39c0358012808b 0x154033804507fe))))) (q (q (q (q (w 0x1cb2022c0010436 0x1dfc035809901a2 0x15401880670452 0x1bbc0fe8217001a) (w 0xc600080450e32 0x15403b80670efd 0x11401886a503fa 0xd41b440318002)) (q (w 0x4022802b0062 0xc6000819e8057 0x68a022c0010201 0x405c40558002) (w 0x1ae00080b280bb 0x87203bc0010175 0x402b40798002 0x1ee00081ec80af))) (q (q (w 0x6a2023c001008d 0x4102407f8002 0x21600082408107 0x3a2044c0010491) (w 0x4050408b8002 0x23e000824c811b 0x9da048c00104bd 0x400b40938002)) (q (w 0x256000818e802f 0xba04cc001053d 0x400c402f8002 0x26e00081ee8033) (w 0x5fa003c001000d 0x4091409d8002 0x28e00080a28143 0x4a000c0010019)))) (q (q (q (w 0x4a006c0990116 0xc2035c06b00ee 0x32018c0770146 0x22e05280ad0106) (w 0x86437740a7841e 0xfa055c6970153 0x15201fc057012e 0x26400980770146)) (q (w 0x1de1ae838880ab 0x17c432782290f55 0x106c095807d0b6e 0x1b943768019012e) (w 0xac1c0821b0dd2 0x1ba437286af00ee 0x40c2af40778056 0xc8c19585bf06f2))) (q (q (w 0x43c25a80b1039a 0x1bb431283dd08c2 0xfc39386e70cf2 0x1bc402b8055015a) (w 0x274302812900ee 0x1b9425586e90d5e 0x2ac371802b0436 0x2141ab809a807f)) (q (w 0xfe01f86ee80ef 0x20204cc0a5041d 0x121c019409b8072 0x24c02a84d300c2) (w 0xd6a041c0150106 0xcc030806b0596 0xda400a8083013e 0x7242c183c706ea)))))))) (q (q (q (q (q (q (w 0x1a9409983a9014e 0x1ccc01f808b0062 0x20e01f809b0e5a 0x22403f809f08b9) (w 0x542ff845f00ba 0x100c34a807d00e6 0x1a6c26083a9086e 0xfc34e802b0d3e)) (q (w 0x130427382190d46 0xb2c04a407d8106 0x29400a803300c2 0x8a40de8369013e) (w 0xfc02e8089008a 0x12bc099812d0c26 0x1f4386872d0d4a 0xfc1d48083096e))) (q (q (w 0xe435340158056 0xc6400a40338d4a 0xbe0178732802b 0x1cb2030c0810e65) (w 0x1dc017407d829e 0x1de01f801500fa 0x32c10f823d07c9 0x215c3a686c10ec2)) (q (w 0xea4094838101b6 0x62040c4af096e 0x44c02a4083857a 0x12bc07281290702) (w 0x274041870d0c26 0xda401582bd00ca 0x86c03b803f002a 0x87c11e80f280cb)))) (q (q (q (w 0x6f43b086c10186 0x184c09483810102 0x1c8c38684af013a 0x1dc25b80650d86) (w 0xfc00a826d0752 0x10c38740158056 0xaea021c02b0e1a 0x118c0b685df0ae2)) (q (w 0x9bc3cd40658292 0x24c0da806504c6 0x1b241e3851f06ea 0x3642c185af0fe6) (w 0xea420084610736 0x1c8c30987190002 0x18401c808f0d86 0x10c00a847509d2))) (q (q (w 0xcc10b803f0066 0x86434d4061807e 0x202a032c02b0e1a 0x1dd411980750942) (w 0x1b1c182854105de 0x1d4c2c581c70862 0x75c03985d30e8a 0x17042df85c908ca)) (q (w 0xea41458389082a 0x10ec25784b70982 0x3ec38c40778056 0x184c02e80450452) (w 0x12bc03b86a5025a 0x5401f83a900ca 0x42030c061096e 0x14dc35c40118802))))) (q (q (q (q (w 0x1c6406d80f700f2 0x22c39386330186 0x1b0c39186130252 0x15c01c801700aa) (w 0xfc1d48043005e 0x196030826d002a 0xc8402f835905a1 0x160c29c83c90bea)) (q (w 0x441cd80bd0552 0xac20c84750752 0x4a438c82a70dba 0xe4042800d0c26) (w 0x10c04e802f00ae 0x1940308015007e 0x2740038608801b 0x1adc383870d0cf2))) (q (q (w 0x184a003c02b04da 0x10ec03b809d107e 0xfc1d48007095e 0x12dc030801508ea) (w 0x12437f4007801a 0x6a006c007007e 0x1f2c00c4011800e 0x5600880070dfe)) (q (w 0x181c02e80910021 0x1acc20a84b506ba 0x3400a84af0df2 0x1bfc01580070dea) (w 0xac3724007800e 0xb8c0148098801b 0x1c12008c0310112 0x18a41db80c305d2)))) (q (q (q (w 0x86434d80e301fa 0x10c38580070952 0xac386802b001a 0x100c2558050801b) (w 0x28402c802c802b 0x6604b84e30286 0xf0c37782190009 0xbc0194005800e)) (q (w 0x187a00dc3c3009a 0x18b2014c2891016 0x3aa016c4310cae 0x195c01284ed0666) (w 0x1d2017c005076e 0xbe405802f0942 0xe60038367009d 0x184a01fc82b014d))) (q (q (w 0x8a411a804500ba 0x1fc086808c8087 0xc402a806b0026 0x1361b380068093) (w 0x382028c44500d1 0x3202bc3dd00ea 0x8da017c005005e 0xea02cc265076e)) (q (w 0xc7c084810b01a6 0x2fc3b3825d0aee 0x1b743618405055e 0x1642aa87190186) (w 0x6d41db80c304ca 0xfc04986130c66 0x3426e8395011e 0x86401a80310002)))))) (q (q (q (q (q (w 0xee0028007009a 0x1114155877d100d 0x15c426281bb004a 0xd4c2e8819d063e) (w 0x9c402085e50bbe 0xf543fb80590eae 0xf0c1db80c304ca 0x12bc25b8005000e)) (q (w 0x7c0244025801a 0x9431980111056 0x1b7401d87330086 0x86439186c3009a) (w 0x9b400380350062 0x3c39940258002 0x11aa007c01b0066 0x174c03a8023002a))) (q (q (w 0x17042df82670b26 0x100c25a807303ae 0x3425784b707ba 0x141db869f0d22) (w 0x9415e8038802b 0x5600a802e8047 0xdd401b806b0b71 0x1ffc13a84f70342)) (q (w 0x15c16a822f086a 0x124c12e82c3058a 0xabc02d802703a2 0x164c20d84af07ba) (w 0x16fc3a9859b0e8a 0x174c02885c90ab2 0x34002825b0b82 0x442ff869d004f)))) (q (q (q (w 0x1a4434f80150c3a 0x1d142e0841b006a 0x13c12d85bf0ea6 0x3401280070046) (w 0x106c3d2802e8023 0x16fc3a987450b82 0x56006800504b6 0x5431580270bed)) (q (w 0x640718029005a 0x16fc3a287530022 0x34011804f04b6 0x940038035000a) (w 0xc03885248023 0x101405f83d30ade 0x30c2fa871907ba 0x18cc05786dd076e))) (q (q (w 0x25c02685350c26 0x1a9403c801901c6 0x3c00887230d86 0x1c01a8005001a) (w 0x8643964003804a 0x9c38b400d8006 0x1a8c0e7809d0c22 0x14396807d001a)) (q (w 0xe001871f0d7e 0x1a5c04e80210c09 0x105437484af0d5e 0xf0c01e86e50006) (w 0x1bbc01580070152 0x1c10c801a800b 0x4f4390400d800a 0x1c34f802d0d7a))))) (q (q (q (q (w 0x262007c0050006 0x1540098047018e 0x14c0258629003e 0x17042df87450ea6) (w 0x11402e860a8023 0x182400884b4802b 0x1c1c34d8679013a 0xc23a83c30d6e)) (q (w 0x86400684a9000a 0xac00380350062 0xd7403780148023 0x8a403d800f02a2) (w 0x1d143a982590d8e 0x16fc2e385930ba6 0x105414584b50b82 0x130400180110876))) (q (q (w 0xac10c800d0952 0x10f40ea800a801b 0x42c06b80d50382 0xac418f82590212) (w 0xafc0a485e50bc2 0x1c6403184610842 0x1c3436187230006 0xedc00b86130002)) (q (w 0x18cc061800904ca 0x1c3998031007e 0xd40158005001a 0x199c03d4001800e) (w 0x3ec0b082290bba 0x421d84af096e 0xac006870d0006 0x201c20986c68013)))) (q (q (w 0x174c2d785e105aa 0x166c2d0801d0762 0x21cc04380090b3a 0xf0c23080b707ba) (w 0x1b0c3918005000e 0x421d84af096e 0xc23a84170e1a 0x1b7438c802b001a)) (q (w 0x1cd2000c00d009a 0x1b2001c0010432 0x19c0098047015a 0x1aa408d803100f6) (w 0x1cd410d80010006 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  intro h12 h28 h64 h76 h81 h91 h95 h106 h108 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724843 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1313,Z2648,Z3948⟩,⟨Z335,(R Z1658 u92 92),(R Z2883 u64 64),Z4042⟩,⟨Z723,(R u101 Z1941 101),Z3388,Z4139⟩,⟨Z1018,Z2345,Z3756,Z1018⟩⟩,⟨⟨(R u1 Z41 1),(R u21 Z1462 21),Z2666,Z3968⟩,⟨(R (R Z455 u89 89) u105 105),Z1754,(R u57 Z2926 57),Z4074⟩,⟨(R u12 Z784 12),Z2011,Z3508,Z4155⟩,⟨(R u21 Z1083 21),Z2382,Z3789,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1527,Z2767,Z3990⟩,⟨(R u12 Z516 12),(R Z1839 u44 44),Z3158,Z4096⟩,⟨Z818,Z2050,Z3613,Z818⟩,⟨(R u21 Z1141 21),(R (R Z2433 u107 107) u127 127),Z3859,(R u21 Z1141 21)⟩⟩,⟨⟨Z177,Z1550,Z2811,(R Z4024 u107 107)⟩,⟨Z650,(R u101 Z1895 101),Z3306,(R Z4113 u127 127)⟩,⟨Z926,(R (R Z2193 u44 44) u59 59),Z3666,Z926⟩,⟨Z1216,Z2560,Z3884,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2652,Z3953⟩,⟨(R Z352 u69 69),(R u37 (R u1 Z1677 1) 37),Z2901,Z4046⟩,⟨Z747,(R u37 Z1961 37),Z3433,Z4143⟩,⟨(R Z1039 u92 92),(R u106 Z2356 106),Z3761,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z45 1),Z1500,Z2692,Z3973⟩,⟨(R u12 Z471 12),Z1765,(R u57 Z2947 57),(R Z4078 u127 127)⟩,⟨(R u12 Z790 12),Z2024,Z3524,(R Z4160 u127 127)⟩,⟨(R u85 Z1107 85),Z2388,Z3820,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1533,Z2773,Z4001⟩,⟨(R u91 Z555 91),(R u108 Z1852 108),(R Z3182 u64 64),Z4100⟩,⟨(R u21 (R u1 Z836 1) 21),Z2056,Z3632,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1156 85),(R (R Z2460 u44 44) u64 64),Z3863,(R u85 Z1156 85)⟩⟩,⟨⟨Z186,Z1573,Z2823,Z4028⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),(R (R Z3315 u124 124) u127 127),(R Z4127 u107 107)⟩,⟨(R Z934 u81 81),(R (R u108 (R (R Z2274 u76 76) u107 107) 108) u124 124),Z3680,(R Z934 u81 81)⟩,⟨Z1221,Z2580,Z3900,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u28 (R u12 Z1406 12) 28),Z2656,Z3957⟩,⟨Z401,Z1712,Z2910,Z4065⟩,⟨Z772,(R u37 Z1974 37),Z3451,(R Z4147 u127 127)⟩,⟨(R u85 Z1060 85),(R u106 Z2362 106),Z3775,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1512,(R u37 (R u21 Z2716 21) 37),Z3977⟩,⟨(R u106 Z492 106),Z1782,(R u57 Z2953 57),(R Z4084 u107 107)⟩,⟨(R u12 Z795 12),Z2029,Z3564,(R Z4164 u127 127)⟩,⟨(R u85 Z1111 85),Z2394,Z3827,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1539,Z2793,Z4009⟩,⟨Z618,Z1867,(R (R Z3207 u122 122) u125 125),Z4105⟩,⟨Z883,Z2061,Z3642,Z883⟩,⟨(R Z1180 u95 95),(R u108 Z2467 108),Z3873,(R Z1180 u95 95)⟩⟩,⟨⟨Z262,(R Z1630 u64 64),Z2842,Z4032⟩,⟨Z693,(R u37 Z1910 37),Z3322,(R Z4131 u107 107)⟩,⟨Z968,Z2299,Z3719,Z968⟩,⟨Z1225,(R (R Z2592 u113 113) u122 122),(R Z3908 u107 107),Z1225⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u28 (R u12 Z1413 12) 28),Z2660,Z3963⟩,⟨Z405,(R Z1737 u42 42),(R u57 Z2917 57),Z4070⟩,⟨Z777,(R u101 Z1988 101),Z3491,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u85 Z1073 85),Z2370,Z3782,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1518,Z2753,Z3981⟩,⟨(R u106 Z504 106),(R (R Z1815 u107 107) u115 115),(R u57 Z3111 57),Z4088⟩,⟨Z811,Z2043,Z3598,Z811⟩,⟨(R u21 Z1131 21),Z2412,Z3831,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z159 12),Z1543,Z2802,Z4017⟩,⟨(R Z644 u5 5),(R u101 Z1890 101),(R (R Z3234 u59 59) u64 64),Z4109⟩,⟨Z922,(R u108 (R u106 Z2158 106) 108),Z3658,Z922⟩,⟨Z1202,(R u108 Z2478 108),Z3880,Z1202⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1653 u92 92) u95 95),Z2862,Z4037⟩,⟨Z718,Z1931,Z3328,Z4135⟩,⟨Z989,Z2333,Z3735,Z989⟩,⟨(R u57 Z1242 57),(R Z2616 u59 59),Z3941,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1331,Z2649,Z3949⟩,⟨Z346,Z1659,(R Z2884 u64 64),(R Z4043 u115 115)⟩,⟨Z724,Z1958,Z3399,(R Z4140 u127 127)⟩,⟨Z1028,Z2349,Z3758,Z1028⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1467 21),Z2685,Z3969⟩,⟨Z459,(R u106 Z1755 106),(R u57 Z2927 57),Z4075⟩,⟨Z786,Z2019,Z3517,(R Z4156 u124 124)⟩,⟨(R u21 Z1085 21),Z2383,Z3791,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1529,Z2768,Z3993⟩,⟨(R u12 Z519 12),(R Z1842 u44 44),(R Z3179 u64 64),(R Z4097 u124 124)⟩,⟨Z819,Z2052,Z3614,Z819⟩,⟨(R u21 Z1142 21),Z2435,Z3860,(R u21 Z1142 21)⟩⟩,⟨⟨Z179,Z1557,Z2812,Z4025⟩,⟨Z656,(R u101 Z1896 101),Z3310,(R Z4124 u107 107)⟩,⟨Z929,(R (R Z2194 u44 44) u59 59),Z3668,Z929⟩,⟨Z1217,Z2562,Z3885,Z1217⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1340 u92 92) u122 122),Z2653,(R Z3954 u115 115)⟩,⟨Z353,(R u37 (R u1 Z1678 1) 37),Z2907,(R Z4047 u124 124)⟩,⟨Z749,(R u37 Z1969 37),Z3434,Z4144⟩,⟨(R Z1040 u92 92),Z2358,Z3762,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),Z1506,(R (R Z2695 u115 115) u124 124),(R Z3974 u115 115)⟩,⟨(R u12 Z473 12),Z1770,(R u57 Z2948 57),Z4079⟩,⟨Z792,Z2025,Z3525,(R Z4161 u127 127)⟩,⟨(R u85 Z1108 85),Z2389,Z3823,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1536,Z2776,(R Z4003 u115 115)⟩,⟨(R (R Z560 u76 76) u107 107),(R u108 Z1859 108),(R Z3184 u64 64),(R Z4101 u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2057,Z3635,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1158 85),(R (R Z2461 u44 44) u64 64),Z3864,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z188 u76 76),(R Z1574 u27 27),Z2824,Z4029⟩,⟨Z671,(R u37 Z1906 37),Z3317,(R Z4128 u107 107)⟩,⟨Z936,(R u37 Z2278 37),Z3689,Z936⟩,⟨Z1222,(R (R Z2588 u113 113) u122 122),Z3901,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 (R u12 Z1408 12) 28),Z2657,(R Z3958 u124 124)⟩,⟨Z402,Z1724,Z2911,Z4066⟩,⟨(R Z773 u95 95),Z1983,Z3452,(R Z4148 u115 115)⟩,⟨(R u85 Z1062 85),(R u106 Z2366 106),Z3776,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1515,(R u37 (R u21 Z2720 21) 37),(R Z3978 u124 124)⟩,⟨(R u106 Z495 106),Z1785,(R u57 Z2955 57),Z4085⟩,⟨(R u12 Z796 12),Z2030,Z3570,(R Z4165 u124 124)⟩,⟨(R u85 Z1112 85),Z2395,Z3828,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z152 12),Z1540,Z2794,(R Z4011 u124 124)⟩,⟨Z619,(R u37 Z1873 37),(R (R Z3209 u122 122) u125 125),Z4106⟩,⟨Z903,(R u57 Z2076 57),Z3645,Z903⟩,⟨Z1182,Z2471,Z3874,Z1182⟩⟩,⟨⟨Z284,Z1646,(R (R Z2853 u115 115) u127 127),(R Z4033 u127 127)⟩,⟨Z694,(R u37 Z1911 37),Z3323,(R (R Z4132 u107 107) u127 127)⟩,⟨(R u91 Z970 91),(R (R Z2325 u105 105) u125 125),Z3721,(R u91 Z970 91)⟩,⟨Z1226,(R Z2593 u122 122),Z3913,Z1226⟩⟩⟩,⟨⟨⟨Z35,(R u28 (R u12 Z1414 12) 28),Z2661,Z3964⟩,⟨(R u65 Z434 65),Z1750,(R u57 Z2923 57),Z4071⟩,⟨(R u12 Z778 12),(R u101 Z1997 101),Z3501,(R Z4152 u115 115)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u106 Z2372 106),Z3784,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u1 Z100 1),Z1519,Z2764,Z3983⟩,⟨(R u106 Z505 106),(R (R Z1817 u107 107) u115 115),(R u57 Z3112 57),(R Z4090 u115 115)⟩,⟨Z812,Z2044,Z3608,Z812⟩,⟨(R u21 Z1132 21),Z2417,Z3835,(R u21 Z1132 21)⟩⟩,⟨⟨(R u12 Z161 12),Z1544,Z2803,Z4019⟩,⟨Z645,(R u101 Z1891 101),(R (R Z3236 u59 59) u64 64),Z4110⟩,⟨Z923,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3661,Z923⟩,⟨Z1204,Z2485,Z3881,Z1204⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1654 u92 92) u95 95),Z2871,Z4038⟩,⟨Z719,(R u101 Z1934 101),Z3339,Z4136⟩,⟨(R u28 Z997 28),Z2339,Z3737,(R u28 Z997 28)⟩,⟨(R u57 Z1245 57),(R Z2618 u59 59),Z3943,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2650,(R Z3951 u107 107)⟩,⟨(R Z348 u69 69),(R u37 (R u1 Z1666 1) 37),Z2899,Z4044⟩,⟨Z738,(R u37 Z1959 37),Z3415,(R Z4141 u115 115)⟩,⟨(R Z1036 u92 92),(R Z2351 u42 42),Z3759,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1481 85),Z2686,(R Z3971 u107 107)⟩,⟨(R u12 Z462 12),(R u106 Z1758 106),(R u57 Z2928 57),(R Z4076 u124 124)⟩,⟨(R u12 Z788 12),Z2020,Z3519,(R Z4157 u124 124)⟩,⟨(R u85 Z1103 85),Z2385,Z3810,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1530,Z2770,(R Z3997 u107 107)⟩,⟨(R u12 Z521 12),(R Z1843 u44 44),(R Z3180 u64 64),(R Z4098 u124 124)⟩,⟨Z823,Z2054,Z3619,Z823⟩,⟨(R u21 Z1143 21),(R (R Z2456 u44 44) u64 64),Z3861,(R u21 Z1143 21)⟩⟩,⟨⟨Z180,Z1563,Z2814,Z4026⟩,⟨Z657,(R u101 Z1898 101),(R (R Z3311 u124 124) u127 127),(R Z4125 u107 107)⟩,⟨(R Z930 u81 81),(R (R Z2195 u44 44) u59 59),Z3670,(R Z930 u81 81)⟩,⟨Z1218,Z2563,Z3886,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u123 (R u91 Z1387 91) 123),Z2654,Z3955⟩,⟨Z377,(R u101 (R u65 Z1692 65) 101),Z2908,Z4048⟩,⟨Z751,(R u37 Z1970 37),Z3439,(R Z4145 u124 124)⟩,⟨(R Z1041 u92 92),Z2359,Z3763,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1507,(R (R Z2697 u115 115) u124 124),Z3975⟩,⟨(R Z484 u42 42),Z1771,(R u57 Z2950 57),Z4080⟩,⟨Z793,Z2026,Z3546,(R Z4162 u124 124)⟩,⟨(R u85 Z1109 85),Z2390,Z3825,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1537,Z2790,Z4005⟩,⟨(R u28 (R u12 Z571 12) 28),(R u108 Z1862 108),(R (R Z3205 u122 122) u125 125),(R Z4102 u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2059,Z3639,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1159 85),(R u108 Z2462 108),Z3866,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1606,Z2829,Z4030⟩,⟨Z674,(R u37 Z1907 37),Z3318,(R Z4129 u107 107)⟩,⟨(R Z957 u27 27),(R u37 Z2281 37),Z3716,(R Z957 u27 27)⟩,⟨Z1223,(R (R Z2589 u113 113) u122 122),Z3903,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u28 (R u12 Z1410 12) 28),Z2658,(R Z3960 u127 127)⟩,⟨Z403,Z1728,(R u57 Z2915 57),Z4067⟩,⟨(R Z774 u95 95),(R u101 Z1986 101),Z3458,(R Z4149 u115 115)⟩,⟨(R u85 Z1066 85),(R u106 Z2367 106),Z3778,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1516,(R u101 (R u85 Z2736 85) 101),Z3979⟩,⟨Z502,Z1787,(R (R (R Z3073 u44 44) u59 59) u64 64),Z4086⟩,⟨Z805,Z2031,Z3582,(R (R Z4166 u124 124) u127 127)⟩,⟨Z1129,Z2399,Z3829,Z1129⟩⟩,⟨⟨(R u12 Z155 12),Z1541,Z2796,Z4013⟩,⟨Z621,(R u37 (R Z1888 u5 5) 37),(R (R Z3232 u59 59) u64 64),(R Z4107 u115 115)⟩,⟨Z906,(R u57 Z2080 57),Z3652,Z906⟩,⟨Z1197,(R u108 Z2473 108),Z3875,Z1197⟩⟩,⟨⟨Z287,Z1647,Z2859,Z4035⟩,⟨Z700,(R u37 Z1913 37),Z3325,Z4133⟩,⟨(R u91 Z979 91),Z2329,Z3722,(R u91 Z979 91)⟩,⟨Z1227,Z2600,(R Z3915 u124 124),Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u28 (R Z1416 u27 27) 28),Z2664,Z3966⟩,⟨(R u65 Z437 65),(R u106 Z1752 106),(R u57 Z2924 57),(R Z4072 u115 115)⟩,⟨Z781,(R u101 Z2000 101),Z3505,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u21 Z1078 21),(R u106 Z2373 106),Z3786,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1520,Z2765,Z3987⟩,⟨(R Z506 u76 76),Z1818,(R u57 Z3117 57),Z4094⟩,⟨Z813,Z2046,Z3609,Z813⟩,⟨(R u21 Z1133 21),(R (R Z2429 u107 107) u127 127),Z3854,(R u21 Z1133 21)⟩⟩,⟨⟨Z164,Z1545,Z2804,Z4021⟩,⟨Z647,(R u101 Z1892 101),Z3304,(R Z4111 u124 124)⟩,⟨Z924,Z2181,Z3663,Z924⟩,⟨Z1213,(R u57 Z2490 57),Z3882,Z1213⟩⟩,⟨⟨Z331,(R (R Z1655 u92 92) u95 95),(R Z2880 u64 64),(R Z4040 u107 107)⟩,⟨Z720,(R u101 Z1939 101),Z3351,Z4137⟩,⟨Z1012,Z2343,Z3742,Z1012⟩,⟨Z1288,(R Z2619 u59 59),Z3944,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2651,Z3952⟩,⟨(R Z349 u69 69),(R u37 (R u1 Z1672 1) 37),Z2900,Z4045⟩,⟨Z746,(R u37 Z1960 37),Z3432,Z4142⟩,⟨(R Z1037 u92 92),(R Z2354 u42 42),Z3760,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2689,Z3972⟩,⟨(R u12 Z470 12),Z1761,(R (R u57 Z2929 57) u59 59),Z4077⟩,⟨(R u12 Z789 12),Z2023,Z3521,Z4159⟩,⟨(R u85 Z1106 85),Z2387,Z3816,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1532,Z2771,Z3999⟩,⟨(R u91 Z550 91),(R Z1844 u44 44),(R Z3181 u64 64),Z4099⟩,⟨(R Z825 u76 76),Z2055,Z3620,(R Z825 u76 76)⟩,⟨(R u21 Z1144 21),(R (R Z2458 u44 44) u64 64),Z3862,(R u21 Z1144 21)⟩⟩,⟨⟨Z183,Z1569,Z2815,(R Z4027 u115 115)⟩,⟨(R Z665 u69 69),(R u101 Z1901 101),(R (R Z3313 u124 124) u127 127),(R (R Z4126 u107 107) u115 115)⟩,⟨(R Z932 u81 81),(R u108 (R u106 Z2260 106) 108),Z3672,(R Z932 u81 81)⟩,⟨Z1219,Z2565,Z3898,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),Z2655,Z3956⟩,⟨Z400,(R u101 (R u65 Z1698 65) 101),Z2909,(R Z4049 u127 127)⟩,⟨(R Z771 u95 95),(R u37 Z1971 37),Z3446,Z4146⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2361 106),Z3764,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1510,(R u37 (R u21 Z2710 21) 37),Z3976⟩,⟨Z491,Z1773,(R u57 Z2951 57),(R Z4083 u107 107)⟩,⟨(R u12 Z794 12),Z2028,Z3563,Z4163⟩,⟨(R u85 Z1110 85),Z2392,Z3826,(R u85 Z1110 85)⟩⟩,⟨⟨Z141,Z1538,Z2792,Z4006⟩,⟨(R (R u12 Z587 12) u44 44),(R u108 Z1864 108),(R (R Z3206 u122 122) u125 125),(R Z4104 u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2060,Z3641,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1167 85),Z2465,Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z191 u76 76),(R u28 Z1611 28),Z2830,(R Z4031 u124 124)⟩,⟨Z692,(R u37 Z1908 37),Z3321,(R (R Z4130 u107 107) u124 124)⟩,⟨(R u91 Z967 91),(R u37 Z2296 37),Z3718,(R u91 Z967 91)⟩,⟨Z1224,(R (R Z2591 u113 113) u122 122),Z3905,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 (R u12 Z1411 12) 28),Z2659,Z3961⟩,⟨Z404,(R Z1734 u42 42),(R u57 Z2916 57),(R Z4069 u107 107)⟩,⟨(R Z775 u95 95),(R u101 Z1987 101),Z3467,(R Z4150 u115 115)⟩,⟨(R u85 Z1068 85),(R u106 Z2368 106),Z3780,(R u85 Z1068 85)⟩⟩,⟨⟨Z88,Z1517,(R u101 (R u85 Z2742 85) 101),(R Z3980 u127 127)⟩,⟨(R u106 Z503 106),Z1788,(R u57 Z3106 57),Z4087⟩,⟨Z806,Z2034,Z3587,(R Z4167 u127 127)⟩,⟨(R u21 Z1130 21),Z2401,Z3830,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1542,Z2797,(R Z4015 u127 127)⟩,⟨Z622,(R u101 Z1889 101),(R (R Z3233 u59 59) u64 64),Z4108⟩,⟨Z920,(R u108 (R u106 Z2156 106) 108),Z3654,Z920⟩,⟨Z1201,(R u108 Z2474 108),Z3876,Z1201⟩⟩,⟨⟨Z288,Z1648,Z2860,Z4036⟩,⟨Z702,(R u37 Z1915 37),Z3327,(R Z4134 u115 115)⟩,⟨(R (R Z985 u81 81) u115 115),Z2332,Z3724,(R (R Z985 u81 81) u115 115)⟩,⟨Z1228,(R Z2615 u59 59),Z3940,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1449 21),Z2665,Z3967⟩,⟨(R u65 Z443 65),(R u106 Z1753 106),(R u57 Z2925 57),Z4073⟩,⟨(R u12 Z783 12),Z2009,Z3506,Z4154⟩,⟨(R u21 Z1081 21),(R u106 Z2374 106),Z3787,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1521,Z2766,Z3989⟩,⟨Z512,Z1819,(R u57 Z3118 57),Z4095⟩,⟨Z817,Z2049,Z3611,Z817⟩,⟨(R u21 Z1140 21),(R (R Z2431 u107 107) u127 127),Z3858,(R u21 Z1140 21)⟩⟩,⟨⟨Z174,Z1546,Z2806,Z4022⟩,⟨Z648,(R u101 Z1894 101),Z3305,Z4112⟩,⟨Z925,(R (R Z2191 u44 44) u59 59),Z3665,Z925⟩,⟨Z1215,Z2541,Z3883,Z1215⟩⟩,⟨⟨Z334,(R (R Z1657 u92 92) u95 95),(R Z2881 u64 64),Z4041⟩,⟨Z721,(R u101 Z1940 101),Z3353,(R Z4138 u124 124)⟩,⟨Z1016,Z2344,Z3746,Z1016⟩,⟨(R u28 Z1289 28),Z2647,Z3946,(R u28 Z1289 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
