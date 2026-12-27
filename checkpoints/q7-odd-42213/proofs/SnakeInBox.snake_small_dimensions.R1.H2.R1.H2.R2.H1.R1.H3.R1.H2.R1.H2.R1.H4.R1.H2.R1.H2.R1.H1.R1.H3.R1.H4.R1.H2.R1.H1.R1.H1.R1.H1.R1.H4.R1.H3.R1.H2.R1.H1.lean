import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416622121) (lf 1761367) (lf 3375401)) (node (lf 113810124972175) (lf 106115288719541) (lf 123710025162959) (lf 3539301)) (node (lf 51131384602653) (lf 106115691372719) (lf 139104396091597) (lf 136349911810076)) (node (lf 10846928735012546469894) (lf 14631420108) (lf 8389615707) (lf 10846928735012546469894))) (node (node (lf 11074084997) (lf 106114751783057) (lf 189124053827670) (lf 3473717)) (node (lf 10403094675) (lf 16845889723) (lf 1153045214564942032) (lf 3457393)) (node (lf 8191210140627843104918) (lf 106115691389089) (lf 131407143362735) (lf 131953475846196)) (node (lf 1333091880732508196) (lf 1695823) (lf 1153060609606910172) (lf 1333091880732508196))) (node (node (lf 4764917767) (lf 12550840499) (lf 68725987057693) (lf 3547567)) (node (lf 810733704834072708) (lf 68723570745373) (lf 1892455) (lf 3416479)) (node (lf 123708011454623) (lf 1613893) (lf 958515) (lf 123159664394326)) (node (lf 7315234853) (lf 62128917192781) (lf 141303956119745) (lf 7315234853))) (node (node (lf 9731907717) (lf 846777897163456660) (lf 14832738461) (lf 3342673)) (node (lf 963870386419851410) (lf 9298010295745849426076) (lf 2040049) (lf 1474612)) (node (lf 99517413531813) (lf 15503777927) (lf 8389599349) (lf 138555109113976)) (node (lf 4228243495) (lf 132506252353681) (lf 3383707) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 62126769446959) (lf 52232641470535) (lf 3522857)) (node (lf 82208726765350394861289480) (lf 136902151184567) (lf 122609976598687) (lf 3457383)) (node (lf 103914654638229) (lf 105015642808479) (lf 139104127590573) (lf 105563719991326)) (node (lf 96218610196615) (lf 5436448781) (lf 8255135803) (lf 96218610196615))) (node (node (lf 13221601413) (lf 106114751766673) (lf 6376104027) (lf 3424567)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 1153045214564843680) (lf 3252619)) (node (lf 53328528793629) (lf 141300197744801) (lf 131407076245678) (lf 123157516910646)) (node (lf 11879653541) (lf 6375989319) (lf 1153060608667254972) (lf 11879653541))) (node (node (lf 13355786375) (lf 1482805) (lf 139103322218715) (lf 3342661)) (node (lf 47830836371463) (lf 103916399665309) (lf 1612349146650951718) (lf 3359103)) (node (lf 123708011454609) (lf 1613957) (lf 811091) (lf 131956428636256)) (node (lf 15906250925) (lf 15101206735) (lf 1157563658807279808) (lf 15906250925))) (node (node (lf 86321394720901) (lf 1396149973036711958) (lf 6510338139) (lf 3227993)) (node (lf 50029859676187) (lf 4362592311) (lf 1117024664420122792) (lf 1835104)) (node (lf 125906229436549) (lf 127008023044231) (lf 8389566517) (lf 125906229436549)) (node (lf 7449600047) (lf 6107586579) (lf 3522833) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 62125695672337) (lf 122609976533143) (lf 3260715)) (node (lf 7674638247921714299016) (lf 136902151184553) (lf 1008928926440472734) (lf 3162479)) (node (lf 34636831121431) (lf 11806208975238779502624) (lf 7584211047) (lf 136350046027806)) (node (lf 127005875364007) (lf 100344827939109294114897932) (lf 68726792364093) (lf 127005875364007))) (node (node (lf 7231862348606289805445) (lf 8855301943827363070096) (lf 14967070875) (lf 3277119)) (node (lf 1243008891726479364) (lf 35738221977645) (lf 1876069) (lf 3449251)) (node (lf 35736342732817) (lf 106115288670369) (lf 1657386792662171696) (lf 136351656640566)) (node (lf 1433773) (lf 14966989007) (lf 210014103650366) (lf 1433773))) (node (node (lf 13355901063) (lf 11363716796102272647188) (lf 139103053766813) (lf 3293511)) (node (lf 118208171532435) (lf 139101174472885) (lf 1974503) (lf 3473791)) (node (lf 29140078370853) (lf 56630687948871) (lf 2023635) (lf 131956697071716)) (node (lf 12684992653) (lf 123709085573265) (lf 3227907) (lf 12684992653))) (node (node (lf 112710479093893) (lf 101717107957911) (lf 6376087639) (lf 3211615)) (node (lf 120407194837147) (lf 4228341815) (lf 62129722662957) (lf 2031736)) (node (lf 1026919682631049348) (lf 1712325) (lf 16577781975) (lf 1026919682631049348)) (node (lf 12819243183) (lf 14698602707) (lf 3359007) (lf 12819243183)))) (node (node (node (lf 4630814725) (lf 62126769446929) (lf 1108007568553951382) (lf 3178801)) (node (lf 1543675923) (lf 4228358203) (lf 53332690051105) (lf 3342703)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 7449927759) (lf 126455112319016)) (node (lf 1035923583082487942) (lf 15906480325) (lf 114852565098911132447113276) (lf 1035923583082487942))) (node (node (lf 4764803079) (lf 3557187603) (lf 53332555816989) (lf 3440961)) (node (lf 99516339626117) (lf 68723839311901) (lf 13134604257418382180388) (lf 3187075)) (node (lf 106113677910173) (lf 9445602264933595545760) (lf 17248952497) (lf 125357211287616)) (node (lf 3288703013) (lf 14966972559) (lf 141304224686273) (lf 3288703013))) (node (node (lf 1188959098322862084) (lf 846777897163571364) (lf 139103322218701) (lf 3293515)) (node (lf 118209782210711) (lf 103915996946589) (lf 1974501) (lf 100065222246416)) (node (lf 55528894341157) (lf 14430101703) (lf 2056371) (lf 136354877866086)) (node (lf 1433647) (lf 123709085556881) (lf 3350935) (lf 1433647))) (node (node (lf 9961593105864873598982) (lf 9076653869361651925142) (lf 6375989279) (lf 3375461)) (node (lf 1286173) (lf 4228243487) (lf 68726792429613) (lf 105563585773596)) (node (lf 30239321546759) (lf 181425459019852) (lf 25233924212) (lf 30239321546759)) (node (lf 16040452263) (lf 14765670548) (lf 3227941) (lf 16040452263))))) (node (node (node (node (lf 141838207991812) (lf 26941189333009) (lf 6376054855) (lf 3408169)) (node (lf 96217938911367) (lf 101717107974313) (lf 123710025162911) (lf 3359079)) (node (lf 51131384569877) (lf 106115691372703) (lf 139104396091565) (lf 138548935098396)) (node (lf 10847144907794660253702) (lf 5436448837) (lf 8389615675) (lf 10847144907794660253702))) (node (node (lf 13221568645) (lf 132504104607919) (lf 23086432342) (lf 3522869)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 1013431976714698912) (lf 3482023)) (node (lf 8191210140627843072142) (lf 141300197744825) (lf 131957436235982) (lf 136351522422836)) (node (lf 1333088032240467976) (lf 5436465223) (lf 1153060609606910140) (lf 1333088032240467976))) (node (node (lf 4765048839) (lf 12148170899) (lf 68725718491165) (lf 3178821)) (node (lf 1237015) (lf 106115557187765) (lf 1612349146651181126) (lf 3441021)) (node (lf 106113677893777) (lf 178125984538628) (lf 1007715) (lf 138552827412566)) (node (lf 7315365933) (lf 53331750395921) (lf 141303419248833) (lf 7315365933))) (node (node (lf 11342520453) (lf 1499191) (lf 16980353181) (lf 3359063)) (node (lf 963870386419851398) (lf 1564735) (lf 16712081577) (lf 1490998)) (node (lf 99517145063557) (lf 127008023109831) (lf 8121131109) (lf 99517145063557)) (node (lf 3154436111) (lf 8855446076609906966672) (lf 3178761) (lf 3154436111)))) (node (node (node (lf 9798992004) (lf 26941055115281) (lf 52232641372183) (lf 3162411)) (node (lf 97316511015049) (lf 106115288703145) (lf 1008928926708973774) (lf 3539303)) (node (lf 8117414157133615939732) (lf 864796144299262110) (lf 1080994217999302828) (lf 125354929586206)) (node (lf 100616656707719) (lf 6241755205) (lf 16980599003) (lf 100616656707719))) (node (node (lf 11074183301) (lf 132504104607917) (lf 104576584825608357357961242) (lf 3473719)) (node (lf 1220629) (lf 33539064504349) (lf 1153045214430625952) (lf 3375481)) (node (lf 35736342749201) (lf 106115557171361) (lf 1974385) (lf 125356540198966)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 210014909087838) (lf 6789194545579406164104))) (node (node (lf 10134610055) (lf 11363464594523139899412) (lf 123709890977949) (lf 3162439)) (node (lf 47832447049751) (lf 139100906021045) (lf 9076870067985174806694) (lf 3383707)) (node (lf 864779649745649808) (lf 15369609413) (lf 811059) (lf 136354475212896)) (node (lf 12684992677) (lf 16174948559) (lf 3162371) (lf 12684992677))) (node (node (lf 95118293082253) (lf 1396146124410372118) (lf 6510338135) (lf 3440987)) (node (lf 10404369013426366930962) (lf 35738356146207) (lf 1941613) (lf 1867876)) (node (lf 810742502202318980) (lf 1035945575865442438) (lf 7852564533) (lf 810742502202318980)) (node (lf 7449468943) (lf 1761491) (lf 3490067) (lf 7449468943)))) (node (node (node (lf 4630618117) (lf 35737416572945) (lf 135804653068439) (lf 3309867)) (node (lf 7674638256168252850316) (lf 864792845495992488) (lf 1004422578034032798) (lf 3211631)) (node (lf 86441664369572614550798358) (lf 1441187619047702576) (lf 62129856897103) (lf 138549069316126)) (node (lf 127005338427527) (lf 14832771277) (lf 14020088513050675347548) (lf 127005338427527))) (node (node (lf 1105927) (lf 1466419) (lf 9224371956933029675162) (lf 3350935)) (node (lf 99516339626131) (lf 35738221977629) (lf 13134604257418382426180) (lf 3473785)) (node (lf 53330676293661) (lf 141300197695649) (lf 1657386792661942320) (lf 138550679928886)) (node (lf 1532077) (lf 14966972615) (lf 141304224751841) (lf 1532077))) (node (node (lf 13356032135) (lf 11363716799950764670996) (lf 15101305037) (lf 3162443)) (node (lf 118209782145171) (lf 106115557073053) (lf 2040039) (lf 3506559)) (node (lf 55528357437477) (lf 56630687883271) (lf 2023603) (lf 136354743648356)) (node (lf 15906349229) (lf 15101206733) (lf 3252619) (lf 15906349229))) (node (node (lf 918820095555379332) (lf 105015777091735) (lf 6376087583) (lf 3318163)) (node (lf 120407194820755) (lf 4228341791) (lf 68727060930637) (lf 2064508)) (node (lf 1368103) (lf 1613961) (lf 16577781943) (lf 1368103)) (node (lf 16040468655) (lf 14430134419) (lf 3522847) (lf 16040468655)))) (node (node (node (lf 78582687194285503361908741) (lf 91882494582086001678942224) (lf 1108003719927611542) (lf 3326257)) (node (lf 1812111379) (lf 12819341499) (lf 6510321745) (lf 3375473)) (node (lf 87421577519247) (lf 106115691421873) (lf 7449927727) (lf 105565196386356)) (node (lf 1384489) (lf 13758931085) (lf 139105067180253) (lf 1384489))) (node (node (lf 1543626759) (lf 3959873587) (lf 68725718605853) (lf 3473729)) (node (lf 10537312389) (lf 33538661785629) (lf 15906676933) (lf 3219847)) (node (lf 123705863954589) (lf 9445602264933595480224) (lf 9445818464107209818288) (lf 126456722931776)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 141304224555201) (lf 4094042157))) (node (node (lf 92918464454791) (lf 846777897163571348) (lf 123709890863261) (lf 3342667)) (node (lf 118209782145159) (lf 139100905971885) (lf 2040037) (lf 1277980)) (node (lf 55528894275589) (lf 13893165191) (lf 1859795) (lf 138553901154406)) (node (lf 3288719399) (lf 16175079633) (lf 3391749) (lf 3288719399))) (node (node (lf 87420906365063) (lf 9076626847213796245654) (lf 105784551419033653416149022) (lf 3391845)) (node (lf 51129237069845) (lf 96111964126363120197550110) (lf 13429734148748914294828) (lf 125354795368476)) (node (lf 56628540153895) (lf 1695949) (lf 140754200477880) (lf 56628540153895)) (node (lf 16040583343) (lf 14094467220) (lf 3211559) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 62125695688745) (lf 6376054807) (lf 3424553)) (node (lf 783713206245908614) (lf 136901614297269) (lf 123710025097375) (lf 3408231)) (node (lf 88521223397525) (lf 106115691307167) (lf 132507057627309) (lf 92369580261406)) (node (lf 10847144912193109417990) (lf 6241787981) (lf 1007707) (lf 10847144912193109417990))) (node (node (lf 10000375941) (lf 106114751766697) (lf 189124053827670) (lf 3359031)) (node (lf 14161191059) (lf 1548349) (lf 1153045214564941984) (lf 3424627)) (node (lf 1318945) (lf 106115691323553) (lf 131957436235950) (lf 105565330604086)) (node (lf 1333091880732508168) (lf 6376005711) (lf 1153060609606779068) (lf 1333091880732508168))) (node (node (lf 10134560903) (lf 12550856883) (lf 12839366271999406604316) (lf 3227973)) (node (lf 47830836371475) (lf 106115557187741) (lf 1612349146651181094) (lf 3473789)) (node (lf 123705863938193) (lf 1679557) (lf 1007699) (lf 125359358771296)) (node (lf 11879686309) (lf 62128917192721) (lf 1157563659344281824) (lf 11879686309))) (node (node (lf 756683911430455428) (lf 34638307680295) (lf 9298167940976811278492) (lf 3178841)) (node (lf 17044376608787) (lf 4362592315) (lf 1974441) (lf 1572928)) (node (lf 99517413499013) (lf 118211393151111) (lf 8121131061) (lf 99517413499013)) (node (lf 7449468967) (lf 6107619411) (lf 3244303) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 62125695672361) (lf 12617996332616565440534) (lf 3195179)) (node (lf 6493974569610265067656) (lf 136902151184565) (lf 1008928926708973726) (lf 3309933)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1135037413527748780) (lf 126454441230366)) (node (lf 127005875314855) (lf 7315497029) (lf 16980598971) (lf 127005875314855))) (node (node (lf 13221666949) (lf 132504104607913) (lf 14967087323) (lf 3522871)) (node (lf 29139004465171) (lf 68723570860085) (lf 6913040483) (lf 3408249)) (node (lf 53328528793617) (lf 106115557105825) (lf 62129856946225) (lf 126456051843126)) (node (lf 385069) (lf 7449862223) (lf 210014909087806) (lf 385069))) (node (node (lf 11208351879) (lf 11363716799950764785700) (lf 16980353243) (lf 3211591)) (node (lf 47832446984199) (lf 106115557138605) (lf 16711999717) (lf 3408255)) (node (lf 1008894837821505680) (lf 15369543813) (lf 13651140117477859147826) (lf 138553498501216)) (node (lf 11611185293) (lf 14027448465) (lf 3187075) (lf 11611185293))) (node (node (lf 112710479126669) (lf 1396149973036613654) (lf 6510338127) (lf 3178845)) (node (lf 87421711769747) (lf 4362592303) (lf 68727060930661) (lf 1884262)) (node (lf 1026915284316102788) (lf 1630405) (lf 16712130775) (lf 1026915284316102788)) (node (lf 91277957943850287122137102) (lf 1794259) (lf 3178773) (lf 91277957943850287122137102)))) (node (node (node (lf 2483200005) (lf 62126769446953) (lf 1108007568553951430) (lf 3326251)) (node (lf 7674638256168252850312) (lf 1116998273120780456) (lf 1843297) (lf 3244399)) (node (lf 86441664369572614550798350) (lf 1441187619047702560) (lf 7584211023) (lf 123156577386536)) (node (lf 127005875298439) (lf 15906513101) (lf 14020088513050675347516) (lf 127005875298439))) (node (node (lf 1543577607) (lf 3691421747) (lf 1810525) (lf 3375425)) (node (lf 10537312403) (lf 68723839311925) (lf 13134604257418382426148) (lf 3506553)) (node (lf 53330676293649) (lf 7121298999747529801888) (lf 1657386792527724592) (lf 117660629778496)) (node (lf 1532079) (lf 16040714439) (lf 141304224751809) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 103916265447573) (lf 16980386013) (lf 3195211)) (node (lf 100615985488007) (lf 139101174472877) (lf 16711999657) (lf 3539327)) (node (lf 29139809902597) (lf 1468220762757849094) (lf 2056419) (lf 138553766936676)) (node (lf 15906218125) (lf 16174948557) (lf 3293443) (lf 15906218125))) (node (node (lf 918828892453707908) (lf 7010591510958326464662) (lf 6376054863) (lf 3490145)) (node (lf 837756402579759250) (lf 4228309039) (lf 68727060930605) (lf 98966515908636)) (node (lf 30239724216359) (lf 114362498449544) (lf 16577650871) (lf 30239724216359)) (node (lf 12819226791) (lf 14832672917) (lf 3178789) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 91882494649641645491191824) (lf 1108007568553853078) (lf 3375413)) (node (lf 82814444134824463330082835) (lf 12685107379) (lf 12986944728738600452128) (lf 3408241)) (node (lf 105014032031895) (lf 106115691421857) (lf 13503521126143398363182) (lf 123157382692916)) (node (lf 26940786663461) (lf 15906611405) (lf 139105067049149) (lf 26940786663461))) (node (node (lf 4764852231) (lf 3691405331) (lf 68725987057741) (lf 3506497)) (node (lf 12147990677) (lf 68723570810925) (lf 15906676901) (lf 3375485)) (node (lf 106113677910161) (lf 9445602264933327044768) (lf 1007733) (lf 136352327729216)) (node (lf 7315267629) (lf 1712209) (lf 141303956250849) (lf 7315267629))) (node (node (lf 9731907719) (lf 828761849185206420) (lf 139103322218653) (lf 3490125)) (node (lf 819742003734659206) (lf 139100905971869) (lf 16711983273) (lf 1294366)) (node (lf 10773132750418941878276) (lf 15503909063) (lf 1728691) (lf 136355548954736)) (node (lf 4228259887) (lf 15101206673) (lf 3416479) (lf 4228259887))) (node (node (lf 113809185431687) (lf 9076653869361651826838) (lf 123710025195735) (lf 3424613)) (node (lf 51131384569883) (lf 106115691405495) (lf 13429788193594314162220) (lf 126454307012636)) (node (lf 56627600613383) (lf 1794253) (lf 2056315) (lf 56627600613383)) (node (lf 8781505959783715618958) (lf 120960373522580) (lf 3227943) (lf 8781505959783715618958))))) (node (node (node (node (lf 1204357) (lf 35737416622097) (lf 5839052823) (lf 3457321)) (node (lf 927828394321764486) (lf 106115288719529) (lf 122610245099679) (lf 3424615)) (node (lf 103914654638235) (lf 105015911309471) (lf 139104127590605) (lf 100066161770526)) (node (lf 100617059377319) (lf 7315529805) (lf 1007675) (lf 100617059377319))) (node (node (lf 11074117765) (lf 97318390276241) (lf 1794139) (lf 3408183)) (node (lf 10403111059) (lf 35738222026805) (lf 9445746397716005126304) (lf 3539315)) (node (lf 35736342749213) (lf 141300197744817) (lf 131957436039342) (lf 117659958689846)) (node (lf 1333091880732491784) (lf 7449747535) (lf 1139548160517701820) (lf 1333091880732491784))) (node (node (lf 11208302727) (lf 12282388627) (lf 15101305051) (lf 3293509)) (node (lf 47832446984211) (lf 139101174472891) (lf 1612345298024710182) (lf 3539325)) (node (lf 123708011454621) (lf 1876165) (lf 1007667) (lf 126458870415456)) (node (lf 11879686285) (lf 12396644407632502292496) (lf 1157563659344281792) (lf 11879686285))) (node (node (lf 42333143965709) (lf 1396149973036711974) (lf 1826911) (lf 3211609)) (node (lf 32437673631771) (lf 35738356211743) (lf 2039977) (lf 1753174)) (node (lf 125906229502117) (lf 127007486173319) (lf 8389566565) (lf 125906229502117)) (node (lf 4228243471) (lf 5839151123) (lf 3293455) (lf 4228243471)))) (node (node (node (lf 1409359877) (lf 62126769446957) (lf 122609976631447) (lf 3244331)) (node (lf 7674566190327676371080) (lf 136901614280873) (lf 1008928926708908190) (lf 3342701)) (node (lf 1302559) (lf 35738356260913) (lf 1957999) (lf 131951999451166)) (node (lf 100617059360903) (lf 7315628109) (lf 2072701) (lf 100617059360903))) (node (node (lf 13221798021) (lf 8855301943827497287824) (lf 16846151899) (lf 3211583)) (node (lf 29139004465157) (lf 68723570860061) (lf 15436906723) (lf 3424633)) (node (lf 53330676293663) (lf 141300197728417) (lf 1657386792662171728) (lf 131953610063926)) (node (lf 163831125229612) (lf 7449731087) (lf 210014908956734) (lf 163831125229612))) (node (node (lf 11208417415) (lf 11363716799950764785684) (lf 14832853149) (lf 3227975)) (node (lf 100615985488019) (lf 106115557138589) (lf 1892581) (lf 3441023)) (node (lf 1351717) (lf 1630279) (lf 2056439) (lf 126459138850916)) (node (lf 15906218149) (lf 132506252353743) (lf 3195139) (lf 15906218149))) (node (node (lf 95118293049477) (lf 105015777091763) (lf 6510338079) (lf 3293533)) (node (lf 102815008792731) (lf 4362592287) (lf 62129722662989) (lf 1966192)) (node (lf 1026919682362613892) (lf 1712327) (lf 16712130743) (lf 1026919682362613892)) (node (lf 11879702695) (lf 1728659) (lf 3162395) (lf 11879702695)))) (node (node (node (lf 4630683653) (lf 62125695639569) (lf 999917328870719638) (lf 3457327)) (node (lf 7674638256168252833928) (lf 1116998273120764072) (lf 53332690051153) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 1441187619047604256) (lf 7584210991) (lf 125355600674856)) (node (lf 1035927981531660455) (lf 14832738501) (lf 14020088513050675216444) (lf 1035927981531660455))) (node (node (lf 2617319431) (lf 3959857203) (lf 68725987057755) (lf 3408193)) (node (lf 12147925139) (lf 68723839311917) (lf 13134604253569890156580) (lf 3539321)) (node (lf 88521357631633) (lf 9445602264933595545776) (lf 16175194349) (lf 123158187999296)) (node (lf 12483674284) (lf 16040845519) (lf 141304224686305) (lf 12483674284))) (node (node (lf 1122313) (lf 103915996881045) (lf 15101304989) (lf 3244363)) (node (lf 118208171532423) (lf 139101174472861) (lf 1892521) (lf 1179664)) (node (lf 55528894308389) (lf 1468229558850871302) (lf 2056403) (lf 131956831289446)) (node (lf 8707709976289488437388) (lf 14027432081) (lf 3326211) (lf 8707709976289488437388))) (node (node (lf 9961593105863934074886) (lf 9076653869361651925158) (lf 6376054815) (lf 3514795)) (node (lf 981871590655615122) (lf 4228309023) (lf 68726792429645) (lf 100066027552796)) (node (lf 56628003282983) (lf 745551) (lf 2039929) (lf 56628003282983)) (node (lf 11745419407) (lf 14765670596) (lf 3195173) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 106114751783081) (lf 8120967255) (lf 3391797)) (node (lf 10134659219) (lf 12685107355) (lf 123710025212065) (lf 3441009)) (node (lf 7010483411371519295630) (lf 106115691389105) (lf 132507191861423) (lf 125356405981236)) (node (lf 26940786663433) (lf 15906480269) (lf 141304224522429) (lf 26940786663433))) (node (node (lf 2617434119) (lf 12282405043) (lf 53332555702301) (lf 3522881)) (node (lf 12147925125) (lf 68723570810909) (lf 1062975421309026468) (lf 3391869)) (node (lf 123705863954577) (lf 9445602263833815416992) (lf 958563) (lf 138551351017536)) (node (lf 4094009381) (lf 62128917192783) (lf 141303956250817) (lf 4094009381))) (node (node (lf 11342520455) (lf 846776247694688404) (lf 16980353229) (lf 3211601)) (node (lf 963857191810515078) (lf 9298023808194401632412) (lf 1876137) (lf 1376296)) (node (lf 10773348923201055662084) (lf 14430036103) (lf 1126035161941164210) (lf 138554572243056)) (node (lf 7449485359) (lf 16174948497) (lf 3547567) (lf 7449485359))) (node (node (lf 96217938927759) (lf 9076653868811560468630) (lf 123710025195679) (lf 3457381)) (node (lf 51129505521685) (lf 106115691405471) (lf 139104396091621) (lf 131951865233436)) (node (lf 56628540203047) (lf 1794255) (lf 1024123) (lf 56628540203047)) (node (lf 1450033) (lf 14765555860) (lf 3309863) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9d613a855304f9 0x16ba13ec23f04f1 0x1d9617b87638afe 0x19ea3b3c5450b5d) (w 0x1da634e867b8d82 0x1892331c6cb0cc5 0x11bc3b2476b8d96 0x1dbe36086be8edb)) (q (w 0x2423b8c5110b59 0x1f61c0807500fa 0x1dce08280a101e9 0x16bc3bac54704d1) (w 0x1de62ab83f88eef 0x8d4134477b8b42 0x1b223bfc0cb0efb 0x1e0e35e87818d96))) (q (q (w 0x10723c2c5970b5e 0xd6420bc4170aa2 0xd241fd441d8902 0x1a723c4c0bf0f0f) (w 0x14bc2c9878b8ede 0x178436485b08f1b 0x16d42d987368f1f 0x1d342e0873e8f23)) (q (w 0xc140db473f8f22 0x12b426142ff85fe 0x1b2436586aa860b 0xc443c786348e9b) (w 0x1c440a0873c8623 0x1b0431b474b8e96 0x1e4635d86548f1f 0x16ba3c9c3db0941)))) (q (q (q (w 0x1523cac5e10d92 0x1dac30e479786be 0x1bac26d86f08f33 0x19d633b86748f37) (w 0x106a3cec78f0c3d 0x15fc2d5479f86ba 0x1e8e00782508f43 0x1e9636f828b0dc9)) (q (w 0x105a3d3c34507ed 0xba42d747a986be 0x18d23d6c57f0f57 0x18d418b47af8d96) (w 0x1af23d8c6c90bc2 0x1dac31a47b38d96 0x1ede2a9825a8f6b 0x78e0f381e304cd))) (q (q (w 0x99a0f3c34507fd 0xf6c25547b98c4a 0x1ef611a82508f77 0x92a3dfc2e3062d) (w 0x1a6a125c2530a82 0x1f0634182538d96 0xde430986730cb1 0x15b42bd47c3835e)) (q (w 0x1f1e0c5827a8f8b 0x96a3e4c56f0af5 0x1f3605b87cb8486 0x2a116c22d066d) (w 0xb442d247cf86be 0x1f4e15285a48fa3 0x18560d785d90c29 0x1f5630f86c10d59))))) (q (q (q (q (w 0x9e23ebc3eb07f1 0x152c25b47d9848e 0x1f7628885b08fb7 0x187a3efc46307f1) (w 0xd7c20d47e18d82 0x1f9616e825a8fc7 0x1b223f3c18704e9 0x1ec42d847af8f5e)) (q (w 0x1fae3ce83188fd3 0x1aba3f6c4eb0b51 0x1fc631c87ef8d62 0x1fd618b87f38af2) (w 0x19e43fbc6cb0d05 0x1fee2c285ae8ff3 0x9ea3fec5470b5d 0x184c0d747ff8466))) (q (q (w 0x94e12986c88c27 0xed429448018b5a 0x20163d887709007 0x187c13485dd0c4d) (w 0x189e2b287bd046a 0x1f92403c57504f5 0x1ed418a47e5847e 0x202635886c28f6b)) (q (w 0x55c10a87eb0495 0x202e17483148fd7 0x79a406c4410b2d 0x15fc2cb480f88c2) (w 0x204e2bf85949023 0x205637082850dc5 0x99a3c2c57f0f09 0x1ed4133481785d2)))) (q (q (q (w 0x1e3c35f47b585d2 0xecc218848a8f1f 0x1b7208fc123023e 0x1e443494431825e) (w 0x1a4e28e848b86f2 0x18a240cc14f0341 0x99c314c6cf0d62 0x1aa42e8481b8b5e)) (q (w 0x6da40ec0030c1e 0x1ac4302481f85b6 0xb2e165881e8c0b 0x97240fc2350499) (w 0x17843dc4821847e 0x1ee62a582668bc3 0x175a411c23504cd 0x72c0db45d78bb2))) (q (q (w 0x9f412e825b060e 0x2cc3e545d9847e 0x20960ab81a08f97 0x164a413c245036d) (w 0xba441148298afe 0x20b617e83389057 0x20be39584ed0e5d 0x93c418c79d0629)) (q (w 0x1e3e3c785949067 0x165241ac4f50b29 0x174400148378a5a 0x7bc19b45d18ba6) (w 0x3bc09045d383ea 0x20ee30a86989073 0x9e241ec38d0b25 0x96241fc191104e)))))) (q (q (q (q (q (w 0xa842af4841847e 0x6440db883f048a 0x18262ef86088543 0x188a316c5df0c59) (w 0x20740d745df8bbe 0x20fe0b38840903b 0x6ba410c2851041 0x150c259460f8c1e)) (q (w 0x195e32b83789087 0x6da161c2c3036d 0x1a82164c2d90592 0x85441246a18d46) (w 0x211e015825a908b 0x1eaa424c1cb04b5 0xa1442047ab8a8e 0x2136142827c9097))) (q (q (w 0x172e2e685cb0005 0x20422e6c6a30c0d 0x18dc303c5dd0d7e 0x914151480b9016) (w 0x1474172883a909f 0x20ee2d585af03d2 0x165a428c23504d5 0x1afc12788538a8e)) (q (w 0x17ba2eec5dd0c3e 0x8cc13c45ef8d72 0xfbc123855e8c3f 0x2d407680a88d7f) (w 0x215e365860090ab 0x93242cc0f10215 0x13b42c948319062 0x21761f5841890b7)))) (q (q (q (w 0x217e27a82bd0b29 0x19c61bc87910ce1 0xb7a161c2cd0585 0x94c29847918396) (w 0xd041ff48618b56 0x21961f583fa90c7 0x1894433c6cb0cf1 0xbbc2d746258966)) (q (w 0x152c25a486988ee 0x19f4436c25110d7 0x1b0c32086b10c46 0x200429846238d8e) (w 0xce411082c29003 0x12f412c486f867a 0x15ec2a785530b46 0x21ce28885aa90e3))) (q (q (w 0x3a607380e90f85 0x12dc364c8670d91 0x21d6129853290cf 0xc2a43bc6b10d9d) (w 0x37a43cc1b10366 0x19f2003c007000a 0x120420a487b9012 0x8fc423884a90fb)) (q (w 0xfc423e8414908f 0x22061f9841a90ff 0x164a441c57501a6 0xb4c0db48858a86) (w 0x1ecc34142c5858a 0x12b427684c50b2a 0x5b412c42d38ace 0x9ea3d9c1b30482))))) (q (q (q (q (w 0x1f0a443c05100a6 0x1a7a444c5190a36 0x131434385310d62 0x1444169488b89da) (w 0x144444542d38afe 0x11dc3b2488b895a 0x223e3b48530911b 0xb12448c5110985)) (q (w 0x224e19e833f0602 0x88c0db82c51059 0x14c2416c8930456 0x150c26148938a22) (w 0x225e1e984aa912b 0x1ac433e445988b2 0x166443d84b48cfb 0x54e2b384f902a6))) (q (q (w 0x12fa2ccc8770d0d 0x8ac17f425784ae 0x1a2243bc339067e 0x120c25446898d46) (w 0x54e16081529133 0x226e1e784810951 0x227623e844b0949 0x1652341c8570d05)) (q (w 0x1a8c33f485789da 0x227e21a83fe8cff 0x97412d829b0f21 0xbfc0f7833c8f23) (w 0xbfa450c2cd0586 0x228e19c833f0452 0xbfc110807f03f9 0x228c16682c31142)))) (q (q (q (w 0xc0411581b69143 0x229619c833f05fa 0x1aba453c19104ed 0x100c26446af9012) (w 0x175c00148098b56 0x22a623e84168baf 0x22ae15282e30671 0x9ea456c2230585)) (q (w 0x1fc09148af832a 0x22ce03d80949163 0xb7a14dc29b0615 0x5a412e42df836a) (w 0xc2e1de84a882d3 0x9ea0fcc1f904ed 0x22d611f827d03ea 0x1312188c5110621))) (q (q (w 0x22d414d48b7895a 0x212412e429b84fa 0x22e610a83109093 0x22ee0b982e304e9) (w 0xa6a31fc6410c7d 0x8fc12d88b50bb2 0x1b5c10b86ee8537 0xfec1a3816c917b)) (q (w 0x13404648bf84ba 0x15f42af48c1808e 0x38c00480e09187 0x50417f833c81c3) (w 0xbfe027827681c7 0x1a1a462c5990b61 0x11541fc46878d62 0xb5416381b6918f))))))) (q (q (q (q (q (q (w 0x6c40da82e09193 0x233628784ca9197 0x16822f9c6410be5 0x15fc43448cf8976) (w 0x234e1a7837491a3 0x235639982b90ded 0x235e3ad82b90df9 0x1ec646882ef0f61)) (q (w 0x2366166822b067d 0x9e01381cd02d9 0x1ef2426c56f1099 0xa1442347bd8aca) (w 0x188e2b58622908f 0x2282451c13d1145 0x15cc15048a1827a 0x176645a85d88543))) (q (q (w 0xa2eac5d50005 0x176c00d40038b9e 0x2762f5809c8037 0x6ba2e7c60b035d) (w 0x18440d745db8c1a 0x7b630b81ec835f 0xde22f5c65306f1 0x19641bc460b8caa)) (q (w 0xde632d83788c1b 0x10aa1c8c65d0721 0x1a942a6442b8cd6 0x1536353854c8c23) (w 0x6a2f8c6cb0be1 0x1a8c0f6401b8d82 0x1846358861083db 0xe4204ec6770139)))) (q (q (q (w 0x19042f443918cee 0x185e35c864a8bd3 0x173a320c6b90d21 0x1ae42f545cf8d72) (w 0x17de35d85f68bd7 0x176a001c6bb0005 0x1aec30545db8d76 0x17e635485f88c17)) (q (w 0x19122fec6a90bf9 0x1aa432746458d52 0x193e35486688c97 0x179a0d7c697035d) (w 0x19cc32345e78ce6 0x194633986508c8f 0x1752329c6730cdd 0x19cc30645d58ce6))) (q (q (w 0x186e319861a8c1b 0x21b203ec00500f9 0x1fcc18c463382ae 0x19660ab84b88cab) (w 0x196e0ab87db0499 0x2a32ec2ef0fe9 0xfe41ff83ef0692 0xad4381466988aa)) (q (w 0x8dc40e466b8566 0x92c12781550472 0x2124010816c8cdf 0x19ec32d467384ba) (w 0x93232dc56b0fc2 0x1b0c2ef867d10d6 0x55c27685950d8e 0x32c13446778ad2))))) (q (q (q (q (w 0x159c42b42e785ce 0x142c0e985a48d23 0xffc1cc85570d2f 0x1a8e22a877b07f2) (w 0x44c34880fd0b25 0x1b5436685f30ede 0x15fc23b82f7111a 0xbdc3bf40fd89da)) (q (w 0x15e43ea824e8d4b 0x1fc418a46a7846a 0x58c12e46a98af2 0x1a5e34b85a08d63) (w 0x1ae62b085630ea9 0x1aee2b185650e3d 0x12d207ec56701f9 0x9342a186210cfe))) (q (q (w 0x13b40ab856b0cee 0x1b2e1a083fc8d83 0x19de33b85470d81 0x904360c02b04b1) (w 0x221425a471f8f66 0x1dfe2b3867b0ede 0xe743d9c1cf0a15 0x154c2d185a504b2)) (q (w 0x5f440e47d58a9e 0x73c0b647db82ee 0x156412c825b0056 0x96a0e7c5a90b4a) (w 0x6da38fc2410e3e 0x1312110c2290442 0x8a6256851102f6 0xde23f8c4690ff5)))) (q (q (q (w 0x169a1dfc3bf0782 0x13bc29747f38ab2 0x1fee2ab841a8feb 0xc6242bc17b116d) (w 0x344054486b842a 0x3b412180a987e6 0x8f4134486d8166 0x236e1408840910b)) (q (w 0x1d20e2c1c502d9 0x5ec263439b8736 0x237e1ad837491bb 0x118c470c0bd07f1) (w 0x239622f87a691c7 0xe02473c0bf07f1 0x2242474c489090e 0x151c1334891895a))) (q (q (w 0x5e60bc826a91d7 0x25e0348061012d 0xbea459c05d1165 0x1ac04648ed8b0e) (w 0xa0413c48ef80f6 0x23ce17985ae91e3 0x1ea247ac35d0df9 0x17cc08947a981ae)) (q (w 0x13b425945f38daa 0x23e62bf869091ef 0x23822e2c5c5067d 0x35c3f148fb87d6) (w 0x23f62c185968fc7 0x13b441448ff855e 0x77c2d649018ace 0x8fc14a490383ba)))))) (q (q (q (q (q (w 0x1052482c26104be 0x13f2483c57106ba 0x175c32444fd837a 0x242e00b89098686) (w 0x243611f828104b5 0x131a487c54b098d 0x76c45b40418082 0x19fc359491183be)) (q (w 0x10601f80409227 0x12ca48ac3830685 0xb444204917895a 0xe3c25c49198502) (w 0x1854347491b8716 0x13ac2d044fd89fa 0x13e40dd85948d1f 0x247e1728314923b))) (q (q (w 0x2a478c23f11e1 0x140c0b64921805e 0x249600a81a29247 0x23c23cfc3eb0f3d) (w 0x2fc00548f18aea 0x24a617185ae924f 0x105a495c0c3082d 0x30c496c34f08ce)) (q (w 0x1e603c8088925f 0xc5a044c46d0b5d 0x161c2d642eb85d6 0xfec1cb84649263) (w 0x24d634486b29267 0x13ee306868d09f5 0x247a346c6990a39 0x212445f46998552)))) (q (q (q (w 0x22fe3c48243016e 0x15d41af80db0835 0x24de31f8314923f 0x1dac3c087ab04d1) (w 0xb3c05e890c8f57 0x164c43d84b2921b 0x24e62b384f70706 0x12b442b83ab098d)) (q (w 0xfac483493b82f6 0x30c1a78416920f 0x105402880dc927b 0x1e3c18a493f8832) (w 0x11b4234860c8f1f 0x11b423486569283 0x17862f0860088d3 0x228443781fb0585))) (q (q (w 0x6da09ec13d1146 0xe02115c22b0446 0x1dac134486f86b2 0xe0c25948a18c6a) (w 0x250e1f587889147 0x10524a2c5810b25 0x249a4a3c3590912 0xba43d54927816e)) (q (w 0xbbc23787e88f57 0x252605b83fa8fd3 0x96a4a5c6051031 0x15fc40246c18d82) (w 0x22dc0ce8530900b 0x12724a6c6a1096a 0xc24453494f877a 0x2f4164825a914f))))) (q (q (q (q (w 0x1b04491825892a3 0x248e2a785530b46 0xbaa4a9c5b50af5 0x10c1aa4207840e) (w 0xe9c1d184c285d7 0x25400e80928747 0x24e15a8594803b 0x114c4aac4470701)) (q (w 0x12a24acc3f712af 0x21824adc4850792 0x15ea430c5110afe 0x32c07e495d8b66) (w 0x257e1d9836a81fb 0x2006276857f1001 0xffa4b0c5b70b41 0x15cc457496388aa))) (q (q (w 0x233646685b0915f 0x12ca4b2c3eb123d 0x63c13a496789d6 0x110415f878492d3) (w 0x25ae1e285348f0b 0x25b6177846f0fb9 0x232491c9230fa9 0x7e2046c07f03de)) (q (w 0x35400541f983f6 0xfac20d496f819e 0x15bc17f884c92e3 0x13c0cc42ff847e) (w 0x1444266871892e7 0x1c662da87c4899b 0x1f16256856711ed 0x21cc129c2530a5d)))) (q (q (q (w 0xfac1fb48f78a22 0x25de1a383f692eb 0x25e613a81ef0331 0x16b24bdc4550b51) (w 0xb6441f497d8b32 0x25fe06d8970907f 0x128a4c0c4ad0969 0x12041e484a10666)) (q (w 0x26163b586aa9307 0x9a24c3c34907ed 0xad433b498985d2 0x20de41b85ac9317) (w 0x263605d834907fd 0x263e2bc89130965 0x5160a283dd0945 0x128a4c8c2b91021))) (q (q (w 0x1ab24c9c4810792 0xfea303c5790c0e 0x15c420d4995868e 0x26663568578932f) (w 0x16924cdc2d70b51 0x11544c3499d85ae 0x177c340499f87d6 0x268e1ac841a9343)) (q (w 0xfea4d2c4630fad 0xfe24d3c3f9072e 0x228418a49339266 0xc2e092830a9143) (w 0x26a620a80510831 0x105a4d5c3990a15 0x26a21b2c0d706ca 0x14ba4d6c56d07d6)))))))) (q (q (q (q (q (q (q (w 0x12923b4c4b30ed2 0x119c25049af8276 0x12ec4b149b1877a 0x18b440b477b8ef6) (w 0x15a412749b38d16 0xd1c43249b5846a 0x26e623387aa936f 0x26a24ddc3eb11c9)) (q (w 0x15e24dec54f0aae 0x26fe17487710a7a 0xffa4e0c4830f51 0xfac4bb49c3868e) (w 0x271e3558578938b 0x26524e4c3ef07f1 0x121425149cb87de 0x273e2dd87d0939b))) (q (q (w 0x16824e8c2e90625 0xfac3d349d38aae 0xadc41a49d588a6 0x262611a8988906b) (w 0x9fa4ebc3b106e9 0xfc420c49d985c6 0x79e22981e693b7 0x123a4eec57504fd)) (q (w 0x11541fb49df885a 0x278e0c6827a93c3 0x128a4f2c37d091d 0xae432a49e788ce) (w 0x27ae141825a93d3 0xde2030c06106e9 0x1e7a1bcc38f0852 0xbd43e1479f8ae2)))) (q (q (q (w 0xb7437c49ed85e2 0x131c0f2818093df 0x150413449f18986 0xf241e9838093e7) (w 0x155c12b85a693eb 0xafc40642578ab6 0x114c3d3480d8afe 0x3340bc815e93ef)) (q (w 0x184c30785d50bf2 0x27ee2b6885c93f3 0x1f1a4fec0bf0d61 0x1acc2bc47c781b6) (w 0x8fc4fe49ff8b9a 0x1dac4e349fd8506 0x280e2ae825c9403 0x22fa462c8c50989))) (q (q (w 0xa943f648bf87de 0xe7c0ea850a8fdb 0xe7e055886283ab 0x12aa431c28912a5) (w 0xbbc18a4a058762 0x28262b28578940f 0xbfa2ccc59910e5 0x15cc45342ff850a)) (q (w 0x25fe2ba897e914f 0x19623e3c5750f8d 0x159c48e46598ad6 0x81e0958206923b) (w 0x24e2406c5691019 0x4bc3f44939870a 0x18ce2b586328fd3 0x8be11781b10461))))) (q (q (q (q (w 0x8c6246837f0921 0x1e12246c5650d4d 0x27c44044918ad2 0x55c2b584b68d4f) (w 0x10440e4785895a 0x9340ee82990132 0x208c13581a104a2 0x8d431686090bbe)) (q (w 0x6ec126481d82f6 0x18242ef881d0342 0x68240ec17b046a 0x5ec48881e90bc2) (w 0x2642ea45e190ae 0x12dc13580170082 0x1f8433d876b04a2 0x8d42b586030c02))) (q (q (w 0x22060bd8157095a 0x8d42ef87a31039 0x441c683428f47 0x1e8c34084b7096a) (w 0x184c32388810346 0x1784256817b0ad6 0x15322f0c157046a 0xd0a1f4c58907d2)) (q (w 0x15361c686570c8a 0x17842a683e91211 0x12dc25a838d037a 0x24ec2b587a30d02) (w 0x131c0d180390342 0x9421f4c4ad02f6 0xe642d4415b82b6 0x153614287c8898f)))) (q (q (q (w 0x12da2c4c3dd0955 0x191e2b582511342 0x7743dcc7b90989 0xb6c2d441dd83be) (w 0x51c25542db8a06 0x1f262e183db08ae 0x9aa40ec92707f1 0x129211ec0c7047a)) (q (w 0x19ec3194881940a 0x244611f89ea9213 0x1260228049082d 0x16c23a6c74d0af1) (w 0x13c43e1487590ea 0x27ae25b84b5071a 0x28162b8835d10fd 0x282e17b80cb04d9))) (q (q (w 0x16aa030c34900c1 0x1f0a506c58508e2 0xe02507c47108ea 0x2a1e8c3d907a2) (w 0x13743a843d9816a 0x13743a74a118eba 0x4bc41944d589aa 0x11bc2d7853d0ffa)) (q (w 0x15e437844dd85de 0x1fbc23785af0a7a 0x4bc17783150c72 0x106c1d989de9427) (w 0x108c32786568767 0x133438b464f8782 0xbbc2d8896d09aa 0x138c50844cd88de)))))) (q (q (q (q (q (w 0x13362bb84cd0dbe 0x26e04c809b0225 0x2c407585ef0bd9 0x5640a884cc81d7) (w 0x7ac2d785870b9e 0xbbc2d8812f022e 0x15dc21144cd88de 0x195c1e1807689ab)) (q (w 0x103401e85d10bca 0x1274266866509aa 0x7ac1d780eb01f6 0x543b38113022e) (w 0x17c4097809b0cc6 0x16bc2c385b10fe2 0x27c201ec2ef08de 0x1a54307851d02a2))) (q (q (w 0x44e0d2815e80ef 0x77c0f284b30bea 0xf0c02c8077035a 0x24541df8657070e) (w 0x1de32185e3074e 0x3ec32b83af0229 0x17fc03b849d087e 0x3242e885d50bae)) (q (w 0x16c43fe82e7080e 0x161c2a1853d0fe2 0x26c2f680b10b5e 0x54177846f025e) (w 0x1de2bb86650846 0x6b40ef84b30225 0x44c020851c8227 0xe0c21186670bee)))) (q (q (q (w 0xe9c32785eb070e 0x45407580fb093a 0x32401f80350076 0xf403b86410b96) (w 0x542bb85430a7a 0x1dac097809b0fee 0x161c2d887f10be2 0x19d4177846f0b5e)) (q (w 0x18e431e867b0c0a 0x4bc18a86350c6e 0x20c450984dd05de 0x16bc29e87fd025e) (w 0x1b5201ac2ef08de 0x4bc1778035126e 0x12b428888c4806b 0xf62e585e28077))) (q (q (w 0x10630785fd0301 0x106203bc93510ad 0x26e1f9857501a6 0x942075c397098d) (w 0x19b422240fb82ae 0x72419d41138bd6 0xe94297411583a6 0x1aac3c085150b56)) (q (w 0x147208bc6b30d42 0x15cc4f1412f83be 0x60600f837482bf 0x208a0d6c34907fe) (w 0x15fc3b841eb82f6 0x15e21c3c78105cf 0x144440043af8fde 0xfce4ff81a68787))))) (q (q (q (q (w 0x1782211c4f50f85 0x7ac12682f10386 0x1fdc3b587e1046a 0x180c33d84b50c02) (w 0x9e2263c4ad02ae 0x12aa266c27712e6 0x49c32e44d58292 0x1d8c2b0874c89bb)) (q (w 0xb4050800a89c7 0x1e043fe8266805b 0x99e35b86ab0c5a 0x9b227ac23f04ed) (w 0x70c25a440b8816 0x115c47d41bf837e 0x14763ce83128387 0x18b40bd890f102d))) (q (q (w 0x175e35587f70d6e 0x15e201ec03d00b1 0x17e430740598ac6 0x154c12c45e382ba) (w 0x150429e881a8bcb 0x102a2a0c2670af2 0x1adc2eb82670c5a 0x22da205c17b05d2)) (q (w 0x17822f5c8250d06 0xab40ab89810ff2 0x15a42768677057a 0x17be21b88888bc3) (w 0x26042f8c19d0989 0x25322fbc67b0d0e 0x1b0c36287f70cfa 0x19e22fcc4ad0d7a)))) (q (q (q (w 0xc3c3b845ff870e 0x1a6c36886910a62 0x1a143fb86890ede 0x18162bf851109da) (w 0x18f627884ef0f85 0x19060ab856b0499 0x193e17387af0625 0x9320b5c02b02d5)) (q (w 0x14642d5466d846e 0x33c42a446d88da 0x24c2341c3ef048e 0x1454299469585ca) (w 0x7840d24717874a 0x1e7610a83128ecf 0x16062c084290b25 0x21ca0ddc1bb0f85))) (q (q (w 0x83c18947f98afe 0x17ea40dc2b71003 0xe1429748558bb6 0x1ab43b784f30b26) (w 0x60a462c6b30d42 0xb94309418390aa 0x22543b8485585da 0x24562a184c4921f)) (q (w 0x131249ac51110e6 0x68a49bc1e103d2 0x1e8e0ab84ad0f46 0xd5c01c80430349) (w 0x69627c85948073 0x73a1abc2d113dd 0x16aa4a6c2d10b76 0x16524b6c5a70afa))))))) (q (q (q (q (q (q (w 0x15f443945838b06 0x277e17485ac92e7 0x278e0ab82b30495 0x160a0d2c2b70349) (w 0x5dc3e145838552 0x22ec3ee49ef86a2 0x24a413c48bb926a 0x6da494c54f0afa)) (q (w 0x9e44f8c2fd0602 0x2496007892493ff 0x92a101c2030c1d 0x23ca508c1510562) (w 0x145c2d848f38b0e 0x285603d80549427 0x68a101c20b0405 0x183c10181db007a))) (q (q (w 0xab4336403d8ba2 0x1f6c01e81a083b7 0x16dc2dc8736807b 0x54415d824a8407) (w 0x19b60bd84c88417 0x27607280c50139 0xc52063c0c71109 0x1b8a072c10301fe)) (q (w 0x50436e41038502 0x35413a47db8dd2 0x285e10a8534910b 0x286615382b10c25) (w 0x12e225bc4ad096d 0x5043834a1b89da 0xc2418381b6943b 0x2cc05c800a860f)))) (q (q (q (w 0x8fc0af40b38db6 0x287e27584b482bf 0x221250eca1d0e51 0x145c2d648858316) (w 0x288e18487e69443 0x4be2d6812f0625 0x6da416c5c31059 0xc4a41cc3071072)) (q (w 0x145c2984a259206 0x28a623f8380944f 0xa6a515c22b0675 0xa6e11f884913fe) (w 0x23ba3c5c78b0d21 0x144444a405b80b6 0x210e421885a912b 0x289a1c3c3870d79))) (q (q (w 0x6e429848ef9206 0x16e113805a8373 0x1c6a113c4f30845 0x27ca211c6f505ae) (w 0x11744d744f38c5a 0x1c6e1768a248deb 0x21ca104c209144d 0x25f445b49af8806)) (q (w 0x221e443800a93e7 0x14ca364c6c90ff1 0x1e0445d4a25878a 0xbbc3ee48bb8fee) (w 0x28b63fb83e8944f 0x28b2517c4db0e55 0x12d434086790c12 0x28b611a84ad02ae))))) (q (q (q (q (w 0x16d414682d11245 0x9dc2e984cc9247 0x82e105866e9463 0x18ca337c5df0495) (w 0x24d2519c24b0fda 0x1e0449a4a358daa 0x15c1ba4a378fee 0x114622885a49473)) (q (w 0x1ff251dc503036d 0xba43da83150f5e 0x16ac17288888f5f 0x1a742984a3d8b5e) (w 0x223e4478980947f 0xf24242c4850941 0x7ac31487dc9483 0x16841ca86968c53))) (q (q (w 0x1f4e2be87d2872b 0xe6a521c1510499 0xa0c0af40298052 0xe6e2b0882882bf) (w 0x15e227ec1bd09f9 0x15ac0ad48298ac2 0x217e2b4885e82b7 0x286a04ec3e70139)) (q (w 0x51c41643e78ace 0x24e2b48092905b 0x77242dc56710b5 0x156449441dd82fe) (w 0xfa60ab83e89253 0x118c12d855d07f1 0x142a16ec2dd017a 0x12ec2d281d309c2)))) (q (q (q (w 0x16842a883f70732 0x16cc2bd854f08aa 0x16e09b805a8733 0x28b2263c56b098d) (w 0x11242504a1b8ad6 0x163451d4a2d88fe 0x289a51dc5a50b52 0x11645144a4588ee)) (q (w 0x117409d86f51102 0x1fdc2e683e88deb 0x15bc144895c87d3 0x28a6288888e8b9b) (w 0x22c618388b11071 0x28e2523c1330db5 0x24543b84a39869e 0x112423f84a48ee3))) (q (q (w 0x27361e489cc9493 0x1f9636d80b30fc9 0x28ca525c5550b49 0x28ce0ab87e10cf6) (w 0x28fc484c7e11211 0xde01b8184947f 0x1bc20c2c58b0d2d 0xfb41c04a4d89a6)) (q (w 0x113422f8380949f 0x2d41f787de94a3 0x2956144857a94a7 0xffa4cdc4631335) (w 0x5242c44a578056 0x1c8431987508b13 0x93c171861e8e43 0x107c526461f862a)))))) (q (q (q (q (q (w 0x142410a872094b3 0xb8c15083170a06 0x1564275827904f6 0x292c2d285a90aae) (w 0x285c3904a5b8ae6 0x129c2818509077a 0x24a413d84670542 0x169427585570ab2)) (q (w 0x1adc2ef897b1496 0x1aac3c086ad0cf6 0x11542b986b30d42 0x9440b987fe8543) (w 0x177c3048157108a 0x28640aa85d4894f 0x1ffe1d880948e43 0x1afc4c380c107f1))) (q (q (w 0x15e2422c58b07da 0x1b842b286df0542 0xa862bb82970dca 0x55c494c4cf0dd5) (w 0x292e1528a198496 0x1b8c37086df0542 0x30c5268a590dd2 0x94428b87208543)) (q (w 0x11dc18985470b62 0x324062811110d2 0x31610a85650cba 0x1adc064c4a71251) (w 0xa842db86ef0af2 0x15cc37085650dbe 0x1b9452c86e90dc6 0x30c5268577052e)))) (q (q (q (w 0xa8650486e08223 0xa5c3728a5b0dbd 0x31436e44a78aee 0x1b6c2db813b0dde) (w 0x187c15282b3094e 0x1b7c0618111024a 0x1b8c2b986e10aca 0x1adc2ef863f08aa)) (q (w 0x1aac3c086ad0cf6 0x1b9452c86e90542 0x3165268577052e 0x1b7428488a7036d) (w 0x163431988690dd6 0x169427585590afa 0x44622a86df12f6 0xa8435b85df1431))) (q (q (w 0x129e36f86e1149a 0x15cc36f80c90dc1 0x14840c881fc8193 0x1bc1c0822f036e) (w 0x47408d806900e2 0x42c08680f101de 0x354067800b0176 0x1b9437484550192)) (q (w 0x194401c406f8dde 0x10341d585170c26 0xbbc23b85450b62 0x1ba01cc21510d2) (w 0x1bbc01c86dd0276 0xa9c08886db0b6e 0x31425382a50566 0x130437282971422))))) (q (q (q (q (w 0x159437186df0aee 0x1adc2ef86090dc2 0x1e0433186ad0cf6 0x296437482a10d56) (w 0x18cc4944039949a 0x1b7c370897b09d6 0xe452586e90b76 0x1adc35685df0cf6)) (q (w 0x296437086df0542 0x184a01cc4d7149a 0x2582037c2ab0576 0x1c628088e50aae) (w 0x93a062c24504fd 0x107c37440c9846e 0xfbc4ce80c081df 0x11544bb83ff0aae))) (q (q (w 0x3ea085c3470b76 0x1adc2ef80fb8ad6 0x1b7c26782a10dd6 0xe4378823509ae) (w 0x11641c040398dc2 0x1b743ed895b1492 0x16ec08dc4950223 0xe62698038823b)) (q (w 0xe020c8c55712ed 0x5444fc422f8696 0x2c20a8c23502ae 0x1efa058c5cb0bda) (w 0x128c10a8277024a 0x135c1db86df052e 0x1bbc1b081950996 0x233214bc6e509a2)))) (q (q (q (w 0xba4415840502e6 0x1e0414b86e31312 0x1adc355863f0c5a 0x1a8c2dd86e50af2) (w 0xd144fa838109a2 0x15442ae855b07da 0x231c4b183611386 0x107c374866908aa)) (q (w 0xe405586f10aca 0x23a01cc4d30dc2 0x3340bc429780f6 0x196c05586ca819b) (w 0xe7c12541799466 0x185434642a18cb6 0x2b405785d48697 0x1474320406f80de))) (q (q (w 0x2be057815a873f 0x56e12582391215 0x8e622683ed07ed 0xeae2a8855d04ed) (w 0x962202c0ab0fbd 0xe02206c28b02c2 0x249407d44598a0e 0x260434086090bbe)) (q (w 0x8d42b581571436 0x118c4ce44a782f6 0x141e22683808a03 0xa342bd88711245) (w 0xd0432c451d85a2 0x155c27583fd0a8b 0x152c50f89608b97 0x11540bc86410aae))))))))) (q (q (q (q (q (q (q (q (w 0x16920bcc1570cf6 0x5e4152897b0b96 0x19ec22a8a330156 0x9343cc86a482f3) (w 0x155c1fb45cb846a 0x1ab42ef81788bab 0x268412541798d6e 0x13ac05586590bdb)) (q (w 0x8e44b088c70682 0x55c22a858b07da 0x1a04055866e8c3f 0x13ac0c789810cd2) (w 0x147c1dc853b03fa 0x1344376861f0926 0x1eec3c986e3063a 0x55c08d85cb07b6))) (q (q (w 0x232415284550802 0x38c37582c70456 0x63e16382d50456 0x1b8c05580cb0c4d) (w 0x1bac0ab88c70236 0x8ac19b82e313e2 0x169428185570b1a 0x115435d818f12f6)) (q (w 0x5b20c7c6df0de2 0x8fc48c82810d82 0xc343d242c785a2 0x282c08e45cb929a) (w 0x189230fc6ed02f6 0x1344376861f095a 0x253408183f70682 0x158c27587d10aae)))) (q (q (q (w 0x1154168897b0b96 0x187e4648a3a8b97 0x14840c983670995 0xd9e1e484a08327) (w 0x25ea290c09f0181 0x1564168840d0a16 0x1282206c4550d2e 0x15bc52a43d387a6)) (q (w 0x18962ab89e08ab3 0x1212313c5290a75 0x11543bd4485879e 0x162c46782388c67) (w 0x169425d86248ca3 0x2782312c45512f6 0x1154117845913a6 0x18240bd87a288b3))) (q (q (w 0xbb410083168cb3 0xde01b81a08cbb 0xd5c2114663834e 0x1f74476887286af) (w 0x19be2be868e8847 0xe022eac5d50b49 0x5ec51b41938326 0x6be0d786308d03)) (q (w 0x1e04439866f1125 0x18c635986a10d56 0x55c320815b0cb5 0x144c1a8830482b7) (w 0x1f740f084228a27 0x2832211c781146e 0x1024261466f8a22 0xe437644098a92))))) (q (q (q (q (w 0x1bac0bc86e08a93 0x80c35d85790dbe 0x1b942e586ea8407 0x1d1432c871c8b97) (w 0x1a363a387150e52 0x16dc36f81790dd5 0x1a3e205857882f3 0x80e20f820301dd)) (q (w 0x1fdc34681790dc1 0x1aec2bc86b70d56 0x16dc2e54179883e 0x1eba2e5c0ef0406) (w 0x1b8c36f86ed02f6 0x49414a81cf054a 0x11543c984670f76 0x15dc2e58179061a))) (q (q (w 0x25820bcc0ef0b6e 0x13fc07784550322 0xb1c372417982f2 0x11540bc820305b6) (w 0x5e607785b709b2 0x21a2038c45500e1 0xe020c8ca070fa6 0x73e36e8485145a)) (q (w 0x1aac31f87810322 0x1bac2b185790d6e 0x1c40c8c5b708aa 0x1eec09284d902f2) (w 0x3bc22a85b707b6 0x161c10681ae82f3 0x21cc318842302ee 0x6be3558781146e)))) (q (q (q (w 0x130a101c69513dd 0x14443fb8781135e 0x18c2163c53f0a7a 0x46e22a811b08ee) (w 0x1b9408d85891179 0x115437585630af2 0x16ec372411b8dde 0x80a08dc11b05b7)) (q (w 0x22dc50684f109de 0x1a8428888931122 0x1aac35987f70f02 0x1b7c10a85630af2) (w 0x1b7c08d86ef0dd6 0x14ca08dc17901de 0x1acc35086311362 0x152c2f882038a22))) (q (q (w 0x177c3fb824b049e 0x15942bc86b70d56 0xb1c34d424b8a22 0x80e10188930af2) (w 0xf41c483830035 0x161c04e83a30f86 0x6740cf85470a86 0x24d443981af02fa)) (q (w 0xef425084670d02 0x1e043508a0d0a5e 0x1ad435986090fee 0x144435b86ad0d56) (w 0x6e1018205041a 0x6b437289cf0215 0x1b3c34384c3069e 0xef4250846710e6)))))) (q (q (q (q (q (w 0x14fc163869b0a5e 0xd5c00d85790a7a 0xa9427585110496 0x155c1a385d50b42) (w 0x11544e180ab12ee 0x5aa00dc2db0dde 0x13ac25f85a70396 0x15e435986a11126)) (q (w 0x8541a382490aca 0x1a7c16383ae807b 0x95c27588930d36 0x1bbc10a803d0dc2) (w 0x156c2ab83471386 0x6e00d845512ee 0x46a01ec0d504fd 0x5e436f80ef0036))) (q (q (w 0x5644f5401b8dda 0x23cc1a981e10082 0x224445b8a0d0fba 0x158c28884770d4a) (w 0x19ec35b862d095a 0x1aac3c087f70d5a 0x42e272801a813b 0x1aac04e87f70a25)) (q (w 0x1bac2b1819b0af2 0x175204ec11d0dde 0x1b8420682d1068a 0x42c37285bb013a) (w 0x27600d80ef08aa 0x1eaa08dc4f30da9 0x1f72065c4770196 0x73a0b5c8910806)))) (q (q (q (w 0x16dc03883db0196 0xba40b540cb88aa 0x1fdc3c080cb0dde 0x1bac2b185790d56) (w 0x224a065c0ef013a 0xd4c020863d041e 0x224428988b7141a 0x1acc3fb87810d42)) (q (w 0xbb417285110d56 0x158c377819b0af2 0x1fdc3c0816a82f3 0x1bbc2b18179138e) (w 0x6c065810b0dd6 0x137c00d409d813a 0x213a00dc6ed013a 0xe400d409d85fa))) (q (q (w 0x169c3d9825e8197 0x19a40c982ca8217 0xbdc3ca86aa82d7 0x15e42be810308ee) (w 0x158c4e7894d023a 0xa208ec6eb0dca 0x2540478375038e 0x42e0b5810a82f3)) (q (w 0x3bc06584550239 0x1c41ed8191023b 0x16dc22a87bb024a 0xd14085407181de) (w 0x155c2ae855b07da 0x115446389630aa2 0x1ec02e81788217 0x49409886d707ba))))) (q (q (q (q (w 0x65401e416b8db6 0x1b8c2b9823f007b 0x5ac18b82e305d2 0x1b6c1b084dd0dba) (w 0x2dc05f80bd0016 0x15e435b863f0216 0x1bac3778563042a 0x32c00d80710dbe)) (q (w 0x13d2038c11d01de 0x32e0c682830ae6 0x1c600d84d700e1 0x1c204cc0990161) (w 0x15e200dc01b099e 0x2fc0b440718d5e 0x42e1f5841481df 0x60208ec0d910b9))) (q (q (w 0x10ec058416b8762 0x128a058c5d10cae 0x14c20bcc47f088e 0x5fc4f9418189da) (w 0x22b4071418d85ea 0x3d2071c8d910ee 0x464053829f020e 0xf6c4bb8394814f)) (q (w 0x41e1f684490b16 0x46623e84490942 0x12f40b841918b76 0x139429141718356) (w 0x5c402f808703fa 0x23240c387e7000e 0x168416a831d065a 0x1f441bf85730b4a)))) (q (q (q (w 0x6442dd858b0892 0x2112043c1490282 0x1b9a0b8c977095e 0xfb40b841938322) (w 0x11243e881930072 0x1a5a01cc5bb0b16 0x6c3918977031e 0x21c37385bb0fa2)) (q (w 0xdf42e680390aa2 0xe60c8858b0892 0x112401c832b0b49 0x12aa01cc5bb0b16) (w 0xe42dd8449020e 0xe62dd858b0a02 0x1734043c01b0de1 0x5c61ac8414820f))) (q (q (w 0x247c43788830015 0xe41f5899f1376 0xd9a01cc1070dce 0x19ec48b41078902) (w 0x5c62408170831f 0x4641c08455020d 0x153c3fd41198b76 0x4664dd81188323)) (q (w 0x36c0c9c0d30015 0xadc1548a0e832b 0x1b342fb86ce833b 0x12b43fc851110c2) (w 0x290a0cfc4ed0ace 0x157420a41af857a 0xf043fa41c78aa6 0x73e15980348397))))))) (q (q (q (q (q (q (w 0x8aa01ac2b50069 0x133419e8203848a 0x92e2b78862848b 0x37a12bc2150c9d) (w 0x192c30740df813e 0x16b2163c35504ff 0xb2e2b0857f0e9a 0xb5628c867108f5)) (q (w 0x225a16dc3a90f85 0xb5c075431d88a6 0xbc449840eb8b6a 0xd5e28887e886ab) (w 0xbae26282eb0985 0xe6a1b0c4371289 0x18821b3c6ad0ede 0xdfe11a861d07d2))) (q (q (w 0x18a21c1c1411131 0x1204085438985ee 0x15fc3c58530872b 0x12921d1c4ed0a22) (w 0x20dc4e843a9888e 0xebe2b0857f05d2 0x22c21dec44712ed 0x144416543e981b2)) (q (w 0x8d415a88a08807 0x18b43448a34881b 0x2ac44f44238c56 0xd9e1b385788893) (w 0xabc16088ef0f85 0x26a223dc4430876 0x11f44d444858902 0x1c5c28a87a0897b)))) (q (q (q (w 0x170c1f084d489bb 0x45c23d869089ab 0x1dbc276857f0736 0x1a8435587810d5a) (w 0x17414b447b8d66 0x1dbc4298640852f 0x18cc35144f38fc2 0x10ec22187c289eb)) (q (w 0x256a27fc2af0582 0x5ec42845018282 0x14560178a568a27 0x20c2291c48713b5) (w 0xfea29fc569056a 0xfac017c02f0056 0x161e41389fe8ab7 0x1626230844f0701))) (q (q (w 0xd8e2b8836310f9 0x25222d0c4ad0c8d 0x115c4e145a587de 0xa60e680288b6f) (w 0x73615c81310631 0x276a2d0c1570b41 0x121c11745cb88fa 0x173622b84a2845f)) (q (w 0x17461f780b707f1 0x2c43d683ad0b59 0x54056803f0f02 0x20cc45084430c6a) (w 0x1ed440583150a7e 0x15a4174857f046a 0xec41f140ad8572 0xe8c45583c28163))))) (q (q (q (q (w 0xb8c1c38594862b 0x7fc19f833d054a 0x15fc2b384ed062a 0xcfe4be8856862b) (w 0x15fc3b2878310b5 0x42e2b6810a870f 0x21ca1d1c6051121 0x192c30584690b0a)) (q (w 0x23ac19f43e38c9a 0x215c345862d02f6 0x106e437841a867f 0xfac4dd885d090e) (w 0x14060446981b2 0x18b434387b88a7f 0x4762ba811c8b0b 0x1b3a101c203066d))) (q (q (w 0x16162d686d50b0a 0xbaa2f8c34110c9 0x1fdc3c083e387c6 0x15d417e80c48bef) (w 0x10be217855e818b 0x28e04f80a30832 0x243a302c2f70595 0x188628887f70f02)) (q (w 0x1f72303c5610c0d 0xd3c26146318e9a 0x18ce3ba89de8987 0xfa2325c37b13c9) (w 0x74403a43e9826e 0x74623b838680eb 0x9ea1b4c369132d 0x193e2ba824701a6)))) (q (q (q (w 0x14ba0c7c18f0d39 0x11bc27146578f82 0x27ec04f800a8ce3 0x2429f4687935a) (w 0xfdc01684328a7f 0x3ce07980a8805b 0x1f5a346c5611025 0x1a1e1f589870d0e)) (q (w 0x14c20fdc1fb0a4d 0x1e7a0c7c511031e 0x1a7e1a48527832a 0x15a441a8547035d) (w 0x1ab43b786b70bbe 0xa5e1eb82968d47 0xd0a1b0c56706c1 0x2e401846a58022))) (q (q (w 0x1abe13984188063 0xf20fdc3b703f5 0x59c46d403d8ae6 0x1a4a0b3c9f10586) (w 0x77c29683ad0852 0x18fc18985af0b5a 0xe3c35587810d6e 0xad4408857f0126)) (q (w 0x24e356876f0ac2 0x732296c4530701 0x261413641cd8426 0x1a4e2b082f70af2) (w 0x1654097838f0915 0x10a42bf85610c0e 0x1adc31f857f0b2e 0x1aac3c086ad0ede)))))) (q (q (q (q (q (w 0x138c1d685610af2 0x6f42ca412f8596 0x1e820dec2b70626 0x472245c76303d2) (w 0x114c1e9411d8906 0x16562d9862487a7 0x13d21f8c3f10979 0xc040b344bd8b66)) (q (w 0x13d62dc861e82cf 0x6ba30fc44d0ca1 0x170c07141af8ad2 0x13ce2b384f281c7) (w 0xeea0adc7e102b5 0x70440f43cf879e 0x177c2b082bd0d1a 0x1896356876f0d6e))) (q (q (w 0x9da16fc1b105bd 0xa5a328c28113e2 0x3c323406d80da 0x207c0d1837f0022) (w 0x12b411a817b098e 0x2d44e4400f82ae 0xe9c1d287a08023 0x7840f484c8852f)) (q (w 0xdfe23f83a883d3 0x1a2431686d10c65 0xcfa1d2c2e90d16 0x14442c2433f8a22) (w 0x115c4c643a782f6 0x8fc14186b08753 0x3c42258432898f 0xef61f683bc8897)))) (q (q (q (w 0x17aa1f6c2f70e25 0x232c2e9464782f6 0x1a2e11f88068ba7 0x263a358c2f70eed) (w 0x1a3235dc563095a 0x1dbc33d84f9037e 0x1b2e235848a837f 0xd862768361077d)) (q (w 0x253a0fcc1f90999 0x5043dd43bf8cea 0x283c51e47158b86 0x1c762dc8a2a8e2f) (w 0x5ec2eb893d04d9 0x9b635b862d05d2 0x1b82161c2c30dc1 0xe2c41e42d185a2))) (q (q (w 0xfc424283808baf 0x1c863558058890b 0x2a227c44f10b1 0x2254439472386d2) (w 0x1d964c3800a8e8b 0x1562163c2c711b9 0x2ec1ec47758b82 0x1dee05d87868eef)) (q (w 0x1bba311c6230b25 0x11fc225478b89c2 0x21742a980a88897 0x2a606880b501da) (w 0x1ea4054877b0015 0x7740f640a987d6 0xbd40f1851b02fe 0x16442a283fe81db))))) (q (q (q (q (w 0xf94215417f886a 0x78e14086e083bb 0x14e029804706e9 0x161a028c05106e9) (w 0x15d447882750ba6 0xa7426641ed93e2 0x28c214ec8cb05c2 0x1c434642038406)) (q (w 0x80c3c4829c80e3 0x13942ba840f09a2 0x170c41681ed13e2 0xe7428641ed8072) (w 0x7e411f829c85c3 0xe4196853b09a2 0xe520fcc3db0b86 0xeea14ec5291006))) (q (q (w 0x12821ddc3590902 0xeec1c0847d088e 0x21414e853b0a0a 0x52419289f10602) (w 0x15d400288a50406 0xf6c26885c30706 0xa7429d43e589ca 0xc0418d81d30857)) (q (w 0x15d41ed85c313e2 0x88c19682448637 0x7e40d8829c848b 0xcf42ba83db0a76) (w 0x7b43c941f98b86 0xe42e181d305c2 0xc6c12281f883a7 0x7b641685750b86)))) (q (q (q (w 0x80c0f684d903a5 0x170c27284d10aea 0x74c18d83e483a7 0xe7429d41d389a2) (w 0x172c25585290702 0xc0418f8321083a 0x13442ba85c304e6 0xeec4aa41ed87b6)) (q (w 0xe7408a8149010a 0xe0c002803905c2 0x45615f86da810b 0x7e62b282bf00e1) (w 0x6dc062840f130d 0x260c23e83810a0a 0x170c29b80850f26 0x140cc81d303da))) (q (q (w 0xf6c26884d909ca 0x13442ba85c30856 0x116c1c0408587b6 0x51c44e889b0956) (w 0xf4c4aa40c58b86 0xe020a3c5c3093e 0x51c3c9847d13aa 0xf6c06288cb0676)) (q (w 0x170c1408039010a 0xe52042c1d303da 0x11f429640c586b2 0x21419884a90956) (w 0x15d41ed80c503a6 0x1c5424940858b86 0xdf40a3c3d308a6 0x74e04285c306f6)))))))) (q (q (q (q (q (q (q (w 0x111c0d684d106d5 0x7b600283db0702 0x916192833112f1 0x13ac35c83670de5) (w 0x1c122853b09b2 0x12a43c98141086a 0xf6c2e1895f076a 0x13442728039000a)) (q (w 0x3a40ee400583da 0xbe427b87ef0f86 0x12b42bc815305e6 0x11dc2bf84e306ce) (w 0x1b6c37586dd0dda 0x1ae437986df0dce 0x136421a85010072 0xe842688005035a))) (q (q (w 0x170c1d484e503da 0x1bbc04281d307b6 0x11c0228274800b 0x11e26c86ea800f) (w 0x110c21d87c309f2 0xbcc356876f0b2e 0x1c4271857905f2 0x272042c57f0ac2)) (q (w 0x130411582030a9e 0x22fc1a5833701ee 0x1e0437087a10502 0x1aac15282c1057e) (w 0x21417182f90532 0x11dc2b084e30af2 0x5043ed86f30db6 0x1f242e18039092a)))) (q (q (q (w 0x45437040858742 0x165c15283390502 0x15e417186ad0ede 0x1bcc2bf856109c6) (w 0x1eec254843508ce 0xf6c2e18039010a 0x2161c084e50f92 0x13dc49c80670721)) (q (w 0x1e8444484430bae 0x1ad43b781bf0f02 0x15e417986ad0d56 0x1bb42bf84e3095a) (w 0x1bcc36d86eb0dae 0x1ae423384d10dba 0xef43c9871509aa 0xe40428427088e))) (q (q (w 0xb2a033c7c90b86 0x10d41b340858a1e 0x1bbc03386e6813b 0x220c2e5886e80cf) (w 0xe02074c57501a6 0x15d406d83f1083a 0x54c074800a82a7 0x189a002c00500ce)) (q (w 0x27c4180822b0a0a 0x51a033c37b05fa 0x141bd837d13aa 0x1b82002c6ef0b86) (w 0xa1c1164147921a 0xbcc17c87c282a7 0x174428a800a83a7 0x249c069829a83bb))))) (q (q (q (q (w 0xfac4a1891f0016 0xa0420f86e70aea 0x7b600286e90dc2 0x19e1ea84d100cd) (w 0xfea017c02f02dd 0x1b9a012c349004a 0x5be0cc800b0c9e 0x1b9a116c0db0dcd)) (q (w 0xedc0b7822d10ba 0x1cc1ef853b0a52 0x134401781d7004a 0x8ac4f880670602) (w 0x13642ab854f05fa 0x16a4231801b0b46 0x962dc89f10a06 0x94139841b0dcd))) (q (q (w 0x155c2a780670036 0x27c428185a30b16 0x1bbc0f682490b72 0xc0446486ef09ca) (w 0x1bac0ab8980804b 0x7c005402f8dbe 0x166c115853a80cf 0x10542af83b70b1a)) (q (w 0xf2c4d1835904e2 0x16e41f584f514a2 0x12bc2ba82030aea 0x16e4012815309b2) (w 0x6c37340738dde 0x11a2039c07302df 0x134403942038aea 0x244c02c40738dde)))) (q (q (q (w 0x159437586ed005e 0x141a115c1ed005f 0x14ec28f86e71376 0xf7c00d822b09d6) (w 0x940a9822309a2 0x532111c6ef0b72 0x88c0b7820308c6 0x1cc0da871d000a)) (q (w 0x1ce37784d9004a 0x1cc2d484eb005d 0x7b40a984d909a2 0x9601286ef0b72) (w 0x682017c4d1005d 0x8dc0ad84fd02fa 0x177c32d8641071a 0x16435b86ad0c12))) (q (q (w 0x1b7c37586ed02ae 0xa942c784d1005e 0x1bbc01288c903b2 0x139437784d903da) (w 0x10f42f740258dde 0x176c31782fa805f 0x2424055817e80e7 0x54e0ab867b0efe)) (q (w 0x56e4c680110015 0x18520b7c0d706d1 0x262c37c417f856e 0x1f8415041b58df6) (w 0x10d427941ed82ae 0x654391422383da 0xa9c172839e8457 0x1b1447c422d846e)))))) (q (q (q (q (q (w 0x19ec3b78842846f 0x2a122c4ed0ace 0x2ee4d28a530176 0x285a138c87b1201) (w 0x280a140c4ed06c2 0xa7647380bf0a2a 0x2402150c43b0f85 0xa9e2bf869109fe)) (q (w 0x1b820c1c183102d 0x1e0c47c428f851e 0x93a179c7f905c3 0x8d4056881101fe) (w 0x1a5a056c2b90ad2 0x3fe22a897711ca 0x1272127c2e90819 0xf042fb412d825a))) (q (q (w 0x13b442d878d0d7a 0xbe62bf84ad0a22 0x10f424b865707c5 0x12b43fc846d05f2) (w 0xbe628884ed0afe 0x83c2788159111d 0x113401683f882b3 0xb3c37042fb8b16)) (q (w 0xa3614686e0859f 0x256c1bf831d0701 0x15b4062431b8282 0x6161be8184818b) (w 0x159c17c87831201 0x616226818485f3 0x105a18ec6c10dc1 0x6e425a431f81a2)))) (q (q (q (w 0x1e0431941b989e2 0xba435b86ab0c5a 0x70e0e186e08643 0x177205ec0bd0dc1) (w 0x213437043258ad2 0x90e12186e0865b 0xcc63fc87831019 0x1b8219bc8470dc1)) (q (w 0x59437042d985b2 0x5860b086e082cb 0x1b8212cc2590dc1 0x9f4370425d84ba) (w 0x96e12d86e084fb 0x1b82142c2850dc1 0x97c37042cd859a 0x98613086e084bf))) (q (q (w 0x1b82060c2490181 0x2dc37040b98172 0x95612a86e0816f 0x1b8205fc0bf0dc1) (w 0x58c370428b8516 0xa0e14186e082c7 0x1b8211fc23f0dc1 0x92414942418482)) (q (w 0xce642086e08527 0x1b8219dc84b0dc1 0xb24370433d8bb2 0xd8641086e08593) (w 0x1b821b4c8490dc1 0x22d4370436b8f22 0x5a60b486e086f7 0x1b821bec8e30dc1))))) (q (q (q (q (w 0x1c7c370437f90da 0xe363ea86e08707 0x1b821c8c6730dc1 0x249c3704395920a) (w 0xea64a886e0873f 0x1b8209ec13d0dc1 0x23ec37042ff85fe 0xf2e41f86e0876b)) (q (w 0x1b821e9c7d10dc1 0x207437043d59286 0xf9648886e087c7 0x1b821f8c9fd0dc1) (w 0xa6c370440d8bca 0x40e08186e08537 0x1b82059c0b30dc1 0x1f2c370415f82be))) (q (q (w 0x10ae3db86e0881f 0x1b8216ec2dd0dc1 0x1f94370445b8a3a 0x32e06586e088d3) (w 0x1b8223fc2490a91 0x153437040e381c6 0x125e12485208927 0x1b8224ec5d10dc1)) (q (w 0x1f34370449f8b4a 0x59e0b386e08953 0x14fa018c0310dc1 0x3bc37042498492) (w 0x135632886e081df 0x1b82278c68b0dc1 0x131c37044f39406 0x7760ee86e0898f)))) (q (q (q (w 0x1b8214ec29d0dc1 0x144417544f591c2 0x11cc0e942eb895a 0x1e0426e41d388f2) (w 0x137635986a10d56 0x160414c89030375 0x1dbc03881170a62 0xb2c35986a10d5a)) (q (w 0x231435587810f42 0x6ee2bf85610af2 0xd9c36d84350021 0x1bac276856703f2) (w 0x2433486f31396 0x27424e40118dde 0x1bbc27685670022 0x19a437989cb0dd6))) (q (q (w 0x17e42c940118012 0x10d436f8511013b 0x134c1fc84e70dda 0xfbc2bf80110de2) (w 0x1bac37784ed0ace 0x2433486f31396 0x186030800a8023 0xaa40bf429980ba)) (q (w 0xf664c683d882ff 0x1d9227ec9c50dd5 0x3a227fc3eb123e 0x261a27fc4ff13aa) (w 0x1cea280c00b07d6 0x128c2e18125049e 0x1cb423e83db0f26 0x1c32127c4ff140a))))))) (q (q (q (q (q (q (w 0x7e417b88f50152 0x16435b862d0efa 0x1d6c127875709da 0x276c1f182fb0186) (w 0x1d3c1f5848510fe 0x11f43438759138a 0x93e27f8a050e5a 0x288425984790c79)) (q (w 0x151c2a5823b0ffa 0x18b433d878104d2 0x16435b86ad0d56 0xbdc3a785630eae) (w 0xa5406083828477 0x170c0828773014e 0xf6c27287930946 0x1c3420b80c30476))) (q (q (w 0xb405089c106be 0xfdc1fc84330682 0x1d64127854f130e 0x281423e872d0d0e) (w 0x13fc4e283eb084e 0x1cec08c875a8143 0x143c02c83210596 0x12c38683bb05ee)) (q (w 0xfe404f800b1382 0x30c0d6874f0e5a 0xf241b183590eb2 0x27141f580c5083a) (w 0x2841c040a789fe 0x2861f589f7014e 0x29e42e8987092d 0x125c20e802d0701)))) (q (q (q (w 0x27541f5854f130e 0x119c1f580a7005b 0x29e4e0839f1382 0x24403a802904b1) (w 0x139402582950a72 0xd7c0248553082e 0xa62e183db090a 0x128c2e1814b0016)) (q (w 0x13fc1ed84e10f26 0xf54053846713aa 0x1d624e83eb07ee 0xbac30b86650841) (w 0x1f12082c511074a 0x1cf408c87610bfe 0x1c4423c82f7020a 0x12543a987310eba))) (q (q (w 0xd7c20b80c30802 0xbaa082c4670016 0x1aac30587f70c9a 0x8ee35d857909de) (w 0x1aea127c47908e6 0x9a6127871309da 0x1c2c3aa85110c09 0x46437786b904d2)) (q (w 0x46c4df42698802 0x144417b83210af2 0x46e38587390ea2 0x11e4239823b0ddd) (w 0x144419042fb8ac6 0x16417d87090e1e 0x30c20082690236 0x119c005835f082e))))) (q (q (q (q (w 0x11cc2b1823a8237 0x1cac397870708f2 0x1d434381050236 0xf541fb849d0682) (w 0x13fc4e283eb0802 0x1d605384670142 0xb442e809f01b9 0x119c05380750492)) (q (w 0x172c20d407589fe 0xe02053c48501ba 0x3761af841d1152 0x128c2e180290295) (w 0x275427f83db0f26 0xa61f583f7130e 0x128425283dd0295 0x1b241f341058b8e))) (q (q (w 0x1cca08dc7530ec2 0x1d343fc85b107da 0x144408dc11b0d72 0x128c1998259029e) (w 0x41437783710942 0x6cc14f89ab0b4e 0x46a07ac34101ea 0x260c1978259029e)) (q (w 0x1f40a581190dde 0x143c29281b103e6 0x27d408389930776 0xa407a84330702) (w 0x37420980450096 0xfdc06083410016 0x153c2a9856d130e 0x13fc4e283eb014e)))) (q (q (q (w 0x1d44ea80a10982 0x11f401689da8053 0x127404f841d0702 0x1402016c9d50012) (w 0xa601680291382 0xbdc3be876b0e41 0x1bc437586e30dba 0x27044ea80dd0186)) (q (w 0x13fc01481c30ada 0x2d44c6800b138a 0x1214005402d8052 0xa44c680b5005a) (w 0xfac1fc89d507d6 0xe0406286f08053 0xb60148453088e 0x1b7203ac6070de5))) (q (q (w 0x1b7c379817b0d26 0xb406180d109ca 0x114c2238381083a 0x3a4371802908aa) (w 0xd8c376802908a6 0xa422984470702 0x13b41b3402d87d6 0x1d643a787570ace)) (q (w 0x9c43e2407d8eb6 0x286395872f0e66 0x107404f802d0021 0xa422984470702) (w 0xd540dc827e8023 0x1e0433e86a105d6 0x1af436186c50fee 0x12b44808567031a)))))) (q (q (q (q (q (w 0x192016c57f0a22 0x137c024801f0532 0x1961a3899506ea 0x1d743b0802d0ea6) (w 0xe841f584010e62 0xdd40248066805b 0x1961f580648093 0x1c2a024c3f50091)) (q (w 0x1bba033c7550c0a 0x18c204fc6bb09da 0x1c4c3af82f7049e 0x28435c8067013e) (w 0xd040328401005a 0x143c03e83eb07f6 0x2c4e0804b0776 0x19402483fb0692))) (q (q (w 0x12041b181710aea 0x27d443780c5083a 0x115421a83eb0702 0x440148453088e) (w 0xeec17b8084805b 0x2c4e0804b0e1a 0x1cb402483fb0692 0xa422a875b0eb2)) (q (w 0xb427083db0022 0xd642408363083a 0x1961f581710aea 0xbdc2bc80770e09) (w 0x1b8c37986b90596 0x115427286f10dd6 0xb426c84e10052 0x1941f581710aea)))) (q (q (q (w 0x1243c3800a80cb 0x2704024c35907d6 0xf6c008802900ca 0x122032c481005a) (w 0x19428783cf0096 0x10741ed80110052 0x255c01683590902 0x10ec16a40118052)) (q (w 0xa630382cb09c6 0xae401484430c0d 0x1d8c0de8a0e8053 0x642f1402d8afe) (w 0x1dbc3bf824511fe 0x6c379404989da 0x19e2a9825c80cb 0x1de23782f70075))) (q (q (w 0xb9a03ec2e9067d 0x26cc48a408585c2 0x27e17485850a8e 0x18ac2c286891229) (w 0xba441585110143 0x5ec1748584814f 0xf1410b8874818b 0x2840f540d18a22)) (q (w 0x50407140a182f6 0x38e1c9846481bb 0x17602e83cd11bd 0x3a60b381e304e9) (w 0x26dc1ea80b70015 0x5f40bb820a81eb 0x1a1436384c90bbe 0x14442bf83250b2e))))) (q (q (q (q (w 0x1732082c2bf0ad2 0x115c27a410787b6 0x9340e085308233 0x10208dc2b1041e) (w 0xbb450940418086 0x208c01f877c8087 0x150c4b385a6807f 0xbdc08841418afa)) (q (w 0x116c37685110142 0x134c27386df0f16 0x1254373801b0de2 0x2242050c0110b76) (w 0xc7400541118b32 0x8fc51182c9081e 0x131a0a5c283110a 0x52e0a5896f0172))) (q (q (w 0x283a0b8c7c70325 0x1fe4462869505da 0x1aac3c0851105ce 0x15fc356876f106a) (w 0xa0409d86e882fb 0xf9401386df021a 0x1b6c21a80bd04be 0x240410482a502fe)) (q (w 0x1bac27688f908f6 0x1b740be86ed099e 0x1dbc3c086a111a2 0x15e435686ab0d66) (w 0x9e2b0823f0dca 0xb418786a5034d 0x18fc2c8891b0972 0x1dbc33d86b70c12)))) (q (q (q (w 0x15e435587810d5a 0x5fc32482a90ac2 0xb418786628327 0x17f40c9839b09ee) (w 0xf94307814f0dbe 0x98c15282a904be 0x1adc304863f047e 0x1dbc0d286ab0f02)) (q (w 0x15fc2b085790d5a 0xddc20f84448327 0x215450786531076 0x1c409784f705ca) (w 0x3e405e81930c0e 0x1ab43b781a50982 0x1e042bf84cf0dd6 0x1b942b085790d56))) (q (q (w 0x79c0bc83808327 0x1b5c1f0813f02f3 0xe8436f839f039a 0x1ba430680cb007a) (w 0x10ec22182e310aa 0xae4303812f0882 0x1bbc11f81930db6 0x69435b863f0982)) (q (w 0x133c37586ad0ede 0x1e0446886dd0afe 0x1b942b085790d56 0x49408386da807b) (w 0x1ba423383170572 0x1b2c24589030e36 0x18fc3c0803d05da 0x1b942bc86b70d56)))))))))) (q (q (q (q (w 0xf6377857f0ac2 0x18fc100830f0059 0x1e04356876f0d6e 0x1922016c2a90d56) (w 0x684352817702fe 0x12dc2eb802d034e 0x97c1f2814f0dbe 0xa9415c86db017a)) (q (w 0x1adc304857f047e 0xb6356876f0cf6 0xf6c05e89cd02f1 0xbc21d86e90db6) (w 0xb9450787a1147a 0x1b7418c8313024a 0x15fc372871b11a2 0x22cc00540cb886a))) (q (q (w 0x25e3418137012e 0x1ba451e813f13cd 0x25c36d84410876 0x25e21a857f07be) (w 0x4c421d86990e2d 0xc2444241078afe 0x1b6c34183a90016 0x1b7c14183f1020e)) (q (w 0x7fc04b86d70426 0x1c438d84f70196 0x234436e802d00ea 0x1aac31f81bf0f02) (w 0x12b42bc86b70d5a 0x8fc37284d90dd6 0x1bb4379857f0ac2 0x9c379803d0dde)))) (q (q (w 0x5c2013c01b0de6 0x8fc141815f07e2 0xf61ea8526805b 0x2c226886f1105) (w 0x21940ee89a70692 0x1b9c1f5823f04be 0x65203ac39f004e 0x268c2578097869a)) (q (w 0x11342ce83810abe 0x15d443283f9134e 0x8fc1cf807507d6 0x259401386e7007a) (w 0x1ec0270dce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(2,1013416031312355440),(3,855785096552194183),(7,35062649252999981638787113),(8,1843415),(13,16979533911),(14,7674638256168252850309),(18,1139516820878729328),(19,864791741889962036),(20,2535600813079347882304091724169245),(22,1040449723704877108),(23,37783027504065619404734508),(24,59243416400315122732539956),(26,563003284097769503),(27,6004321182253595113821105285267465),(28,139103321989303),(29,4169428086951623770150),(30,1139516271122915380),(31,1396149973036736519),(32,21460573363691889757585447),(33,1720437186371264559),(35,1974372),(36,567611759564598815368666612692936170995741),(40,936856484767137927),(41,114362363994247),(44,25233924197),(45,6383334645262242160775),(46,113812608000135),(48,936857583943295110),(50,8322490455),(51,1112490274037334068),(54,7563885733583007129735),(55,2250741493063529701382),(56,563016481660305468),(57,19345137664825822487609374),(59,34155954888309350722748447),(60,370272078236985594391291418254612587675654),(62,4169428086949677555753),(66,4612194981816908103740),(67,16980574295),(68,1720442134375030846),(70,52896666541324006669254792),(73,113945870729688861471391797),(75,1031442525389774999),(76,126113435359428612),(77,122060220588179),(78,20771662175347201345296185539804495913),(79,495452588222111782),(80,139103321989175),(81,74357276821027540949966995),(83,4169428067157797150758),(84,122060220391581),(86,114859316620724867921518621),(87,11363649242107862032389),(88,8855446084306689687696),(89,81922609283100),(91,10000425012),(92,86321663090740),(93,139102650605702),(94,10537312308),(95,10000310324),(96,702643465285042229),(98,4501501006573352706089),(99,1396163717401862163),(100,11363716799951167463444),(102,11437373169107428777991),(104,34155954870293303415611409),(110,8892344059559383654452),(111,963857191810539654),(112,117659959279767),(113,9298167940976811319452),(114,11806335077677747380245),(116,8449478081103512387636),(117,9335174010317412245661),(118,128461577598983638876569647),(119,1031425481684066356),(121,8080642276071874658451),(122,125908510883892),(125,11363649242107862130708),(126,309519165702383328294594666525),(127,9445872513900076605650),(129,106115287662644),(130,2535581006038571670202911144779796),(133,136904097587398),(136,4501514517374651056198),(137,3542193746400837730332),(138,85770296074293),(139,1697924137312157775),(140,123709152272436),(141,7464689340271032738678527454756909),(142,123709488029855),(143,554661822473859659052858130574),(150,106389051217826614903824401),(151,37783396479482237142155324),(158,9445602261633114185780),(160,881489780646695517813375541316),(162,1013431976714281105),(163,106115154288692),(165,7010586999660842557492),(168,51509349549918677013035279974718914564),(169,126035128867287808038314025),(172,287236245327359959558202499117),(173,14765236358),(176,95119098552372),(177,92919806599220),(178,95118829854772),(179,1031430430359216180),(180,8449437545956878884916),(181,8228180210862131421317),(183,1040449725516734599),(190,113945870707176913198833729),(191,1842040971433844782),(192,13577366650333441073200),(193,51509653803394799106256667446553673734),(194,1153060608935755995),(198,4501501006575768625199),(199,35063018219430295808540720),(200,138003139313814),(202,118209782145156),(206,37782437136186119910039598),(207,4612194981816908365865),(210,114852565098911131977130029),(214,120960239321221),(215,11363757328498919055401),(218,564558692109422070631152033820),(221,563016481458995308),(222,940931148534693700615275003949),(225,123709487816756),(226,1026918033095172228),(227,122060220711091),(229,13577312605488041173069),(231,436884901539864605),(232,37783101282031965806452767),(233,427883750270271519),(234,131957302001805),(237,11363757363134139375652),(238,120957353115700),(243,15101173908),(244,1612345296145604655),(246,15385575404921151725609),(252,563016481122983965),(253,131957436178623),(257,139102650818719),(259,1441187618040832017),(272,106115355779217),(273,15385147562956551528489),(275,37783101318059662709833774),(276,13208377720165559099433),(277,8523364151434700537988),(278,3726535069304258691113),(279,8449613206687204286623),(280,123160269340830),(283,1909594969065955388),(284,16980336836),(286,1396163716931960851),(287,12282388532),(288,12550823988),(289,12013690932),(292,85771907293237),(293,139104932602039),(297,1724940787072729168),(298,103916265185332),(299,37783101291024319976538153),(300,846777896962129972),(301,846777896961998900),(302,828760198978109492),(303,846774597487591476),(304,846777896022474804),(307,1697908740726382630),(310,113949449821378075852988457),(318,9076653869361651695668),(321,101717107875892),(322,136901614297140),(325,106115288604724),(326,136902151184436),(327,136901614182452),(329,864792845495894069),(331,210015110176847),(333,9076626847211917049908),(334,120958628175924),(336,309513120224685489812387758109),(339,114852565058370487449927709),(353,106115557081140),(354,106115557081245),(355,487301465229118700892230413833396904337414),(356,103915527053364),(357,68727597809726),(358,106115557072948),(359,106115556941876),(360,139101174472756),(361,4612194981816908087334),(364,103915459944500),(365,28715308972093318854197292),(366,139100570230836),(367,1135012671898640540),(371,1720443784716410942),(373,108210888641608759284252750),(377,4612194981816908365884),(380,37783101291044113534910550),(383,1121500773101920308),(386,1612349146651205702),(387,105015642783903),(389,1153045214563803169),(392,279805582186631672750512930848),(394,633883637574033570398586331237),(397,140752589430943),(398,846777896961876020),(399,999917328065093779),(400,1697917537020731414),(406,1121500773102043188),(408,37783101291041914310008861),(411,1121499673590276148),(412,846777897297674292),(413,1121499673590530100),(414,74355727132364972410175540),(421,33854018585804027250196524),(426,210014103363639),(427,4169428084750654242847),(432,1121496923536261172),(433,1040455223410835663),(434,999917328669073543),(435,563016481660305500),(436,828760199582089268),(437,623979815286658157105034461236),(444,1837528577726980174),(445,9076626847213594787892),(446,139102315061300),(447,968361341596360756),(451,37783101282033065653624863),(452,34155954856761063452778527),(454,633901773785977887723682725940),(456,68915560921586090655162420),(458,74960485212600413229056052),(460,139104932864184),(463,10000318516),(465,4612194981816908169281),(467,4501514517372033490985),(468,828760199649271860),(469,950363987329343654),(471,7748821399743472791143216371433527),(473,609134207402548785087855706262),(474,120960708747316),(478,15369773275),(479,15828247720897538654240),(481,4612194981816908103728),(485,8449437548707335872564),(488,123709689569425),(489,9445872513898734166068),(490,14429495348),(492,120956816367750),(499,13134644792563807584292),(500,67103315912816914783772817),(504,100616656429108),(505,4464634509785517293576),(513,563016481458937918),(514,139102315061269),(516,13208364209366274596947),(517,13909308950171739414569),(518,1112492474402897972),(523,122060220711062),(529,1400681613432176678),(533,1112492474402766900),(535,9076816020391130185906),(536,86867928686625),(548,13154099221),(549,9224385467181551575197),(551,8080520668986331078804),(552,9445872513898667016349),(556,9445872502354197823694),(564,9334881264242776244252),(566,1720442134777831503),(573,13909408048058460839965),(575,139095066730549),(582,544968543952085012),(584,4612122919272450531357),(585,140754199961652),(587,702644564997996597),(591,13154541620),(595,3984960646211910934569),(596,103366442246196),(603,13134604254669603110948),(606,1139547611030364308),(609,1612398075388420194),(611,824251650474549300),(614,609136019573626447386241253544),(618,74356059173768746019110964),(622,1697925786579361840),(625,68727597678654),(632,7932928714642998607924),(633,950360687451996212),(634,120960373202996),(637,33853944789827131569438764),(638,14765711460),(649,11437445226701668032534),(657,1108005919286091926),(672,544987236119535654),(684,140754200043703),(685,14429757573),(704,14020088509751603486811),(705,14020088509751603241019),(708,14832746653),(714,1139547610292166844),(716,1616859344019447902),(720,31133566403653505653219348),(731,125909182161044),(738,5111781310923520682971924176175264),(743,213858904293420),(746,1153060607593316540),(747,14020088513050675093573),(749,216057927548972),(751,3547445),(752,37783101291044110716018729),(755,3318031),(756,3547409),(757,33249260523574189116170278),(758,1607818055877165076),(760,14429618245),(761,115758115495227372037423126),(764,943345372953688209717109497897),(766,3252519),(767,1607853794032148542),(772,3547433),(774,222657145061452),(775,217707194990636),(776,15532708012996233412658),(777,222105241501740),(778,224854020571180),(781,3350833),(783,140754468774107),(784,1860048775423770686),(785,2535603292888878156238792583053332),(786,13909408048054568132653),(788,34155954856764911877791785),(790,3547447),(792,4464634545523806421054),(798,34156176249234388490338350),(799,3547457),(802,3252549),(803,33249260523575288963399721),(805,123160269267102),(807,968375087236694163),(810,4464634519132641296416),(812,1072164277162103378765041541161),(814,1441187618040913952),(821,1134992872366907445),(822,13208364209364596613161),(823,1720437186975457367),(824,563016480384860191),(826,3514721),(827,4612194980714644938793),(829,3416421),(830,3449189),(831,3481957),(832,15237519568273140015145),(833,100615985537171),(835,136904097628375),(836,3481959),(838,1711436585998581820),(839,36574286151886227888332841),(842,210014103412795),(844,1441220604597854240),(847,127008023027895),(848,3481969),(849,113945870693639722681868329),(850,178125984538633),(851,1108003719121903763),(852,4464634519132775612448),(855,74357129229057802710229175),(856,14094708639879320035350),(863,1126035161940942995),(890,1153060607928557725),(908,1139547609352380600),(927,1157562001754161216),(930,14094924823110016024646),(933,9150310206077084893214),(945,210015110283326),(947,10920756244804012417032),(948,287236245327382477558554165316),(950,1720443783642275871),(951,3416445),(952,115465624150921100168511526),(954,136904298733751),(955,10537312390),(956,16846127252),(957,14094147717),(958,1396149973036736534),(960,3383679),(962,13134545706772720951337),(965,2039920),(967,309521886338974364513270726688),(971,7932847631706153353351),(973,983140),(974,11806425149670295044137),(975,15503909014),(976,210015110414430),(979,14765670605),(980,122060220391559),(982,1720443783441031223),(984,4612077867332318527519),(990,11363739315200122454036),(993,3320765255823988736044),(994,13134644792563942072388),(996,132506252222621),(999,118210855846020),(1003,14765711508),(1004,9076653869361651695763),(1006,1720437186975481918),(1007,139102315061396),(1008,3416373),(1009,1108003719927292039),(1013,279804976653788186213557207060),(1014,1153060607592603709),(1015,3449209),(1016,210013231210558),(1017,1139540462862303411),(1019,3383655),(1020,1720443784716410974),(1022,210013029646387),(1023,67405252188283597323616392),(1024,11806425149670295044141),(1026,37783101291024319976439840),(1028,115465624191453496815050790),(1030,1711436584387518493),(1031,13758603412),(1034,136901613240372),(1035,1396151622304153638),(1036,1333156202632519718),(1037,11806479219254303899693),(1039,11363716799950899028004),(1042,10920927384338698674214),(1044,25233956985),(1047,8855464076159572877366),(1052,549700692219197856098387468438),(1070,135254830145686),(1071,14020088513050473570349),(1072,4612194984565821653040),(1074,14430011540),(1075,14130728433550205943844),(1077,11806425149670160670752),(1079,119861197504711),(1081,1720442135448969310),(1082,4169459608299785142320),(1084,105565935476894),(1088,1153045214430617760),(1089,118210789040275),(1091,74356280539203979342659716),(1092,4095641104608263618604),(1093,4612194981816907989030),(1094,1720443782971187231),(1095,287236245327382478658266857508),(1105,107598678076771388835373133),(1111,8523224525002509566087),(1116,279805582186631672750512873504),(1117,124828380101270790168436830),(1118,131951059410985),(1120,6494006103054195196039),(1121,1108009767241400443),(1122,113945870734200160901775437),(1124,139101174472878),(1128,1720443782971269151),(1129,114362363740231),(1130,9297978754048064987190),(1131,9298194926832661831741),(1140,122609976574111),(1143,14094969864054763257903),(1147,4501514520123564343376),(1148,1711436585461653564),(1150,14020088509750529458235),(1151,14020088509750529450013),(1152,1711436585461653596),(1153,210014908588079),(1155,15503966423),(1162,1612356293946564646),(1165,13134604253569554685988),(1166,14020088513049668231213),(1167,118211594346631),(1168,108312969494662),(1172,1892452),(1173,122060220710935),(1174,118207567093831),(1175,118203875909655),(1177,9298167939327006572692),(1179,1612345298024652847),(1180,4612235513113841639501),(1181,13208332683068297371689),(1183,74357129229057802106028178),(1184,222657614962764),(1187,1108003719927685279),(1189,1896106156053831718),(1193,1139547611432755384),(1196,123709152673988),(1198,1139547611433017528),(1199,1035950524204638342),(1204,7010591510958125006983),(1205,13577312604388260708369),(1206,115461750888668854173417566),(1207,100615985488004),(1208,135254360244374),(1209,1720513053948960862),(1210,14765711556),(1213,1153060608667295932),(1215,118210789040263),(1216,13134604257418516668452),(1219,14765670533),(1220,1396151622304178198),(1221,4612194980714980483113),(1222,14765236357),(1224,14020088509750529499165),(1228,27918278772),(1229,1153060608667033757),(1233,1108003719927685270),(1236,1108007568553951367),(1237,1080994217999245484),(1242,11363757332347545362452),(1243,15369691284),(1244,1860109246013038614),(1245,16980304077),(1246,138003609215111),(1250,15369732311),(1254,1013430876330262687),(1259,1004416529646256264),(1260,9076622340864584368191),(1262,7932955736241568268438),(1263,1720442135247331383),(1264,139103322128580),(1265,93091014645392451370721300),(1268,37783396497476293545426973),(1270,3320765255824324354092),(1272,106115691372716),(1274,15101280465),(1280,20871848052),(1287,3505273228957730586668),(1290,59847953106111429574983815),(1291,13577312604387119996969),(1294,7121262956101197283358),(1296,1720442135448633391),(1298,13577312605487772336145),(1299,14093821435703147896863),(1300,35063018219430295808376868),(1303,136901412290614),(1305,1032519373351505834276999733268),(1308,114362363207689),(1311,279807698323486957053413761044),(1312,1153045214430617759),(1314,14093821435702678134815),(1315,85768417058849),(1319,14161658060),(1320,16980353230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14443fb87810ee1 0x6c4db86e680eb 0x32c12586f08197 0x6c4e286e68197) (w 0x266c2da86f108c6 0x1b9a083c9f10a12 0x1bc424b801b1346 0xe0425f824b0056)) (q (w 0x155c2c5845f07ea 0x168c2d4854f0aaa 0x5ac24b402b8a12 0x294443789a3082a) (w 0x26ec1a389c50472 0x6c373857507d6 0x41c01585b50de2 0x23244f881670196))) (q (q (w 0x7c432402b8602 0xec41a48375003f 0x21bc4d18415032a 0x15d422f844d14a2) (w 0x32e00d86e707d6 0x193c37681730075 0xfdc4c3800b0d3e 0x1b9c06583eb123e)) (q (w 0x1bbc065c46f0036 0xc8c2da85b90de2 0x1b7401c86e905c6 0x41e01586eb0606) (w 0xe437480cb0049 0x268c0c283808197 0xfac4dd82730a56 0x1b9c06580250aea)))) (q (q (q (w 0x41c12586f10036 0x1b74171802b0dd6 0x11dc271402b8606 0x1b7417180110dce) (w 0x32e01586f30606 0x32c083c6710dd1 0xc0c36e82e30de2 0x32e2ac802b0de6)) (q (w 0x1bc209fc41f0de1 0x1b7a0afc6f309c6 0x5c60cf816b89ce 0x134c2df86ed0dde) (w 0x1bac379847702be 0x1bbc237817082bf 0x17042df86ed0dd2 0x44083417989a6))) (q (q (w 0x57c0bc86f10dce 0xac37980cb05c6 0x32e37583030dba 0x41e26986710de1) (w 0xd8c42e809712b1 0x119c23b86e707d6 0x134c378857309c6 0x1bba04bc1070dd2)) (q (w 0x1dd437884d90806 0x1bcc06580970dda 0xb8c18186dd0056 0x50c26d85c4820f) (w 0xa2441486f08287 0x34436b82210286 0x1b6c37784df0dbe 0x1d8c36787ef0922))))) (q (q (q (q (w 0x1bb437986e908de 0x124436d82c509b2 0x25c08386e908de 0xc0417180cb02ce) (w 0x1bcc18186dd05fa 0x119c357402b8056 0x138c12d857507d6 0x8fc01380bd0dce)) (q (w 0xa9415c82b50db6 0x1b942b082e30b2e 0x1ba204bc57f0056 0x9c01786e70386) (w 0xae415a82a90db6 0x278c013402f8dca 0x4c407280290436 0x126430d8113024e))) (q (q (w 0xc4c1c7837909f6 0x10a401786a900e2 0x146c0de8519012e 0x18fc2ef876f0596) (w 0x138c2bc86b70d5a 0xac372856105c6 0x206436f40298afe 0x240c0f2802d072a)) (q (w 0x1b6c1a586e7017a 0xadc3048781004e 0x24c15282b90552 0x4bc1d686b70d56) (w 0x15dc27182cb0af2 0x1bb42bf86e50ac2 0xa601582e30052 0x70c3e1843d0dd1)))) (q (q (q (w 0x240436d85830b02 0x1b9c37582a709da 0x1dbc01384cf1036 0x1ab404986ed0c7e) (w 0xeb428885170d6e 0xa427182cb0af2 0xac372856105c6 0x1b5c45e8a248053)) (q (w 0xe4393402d8dde 0x94c2d6402f8142 0x2c06780de8127 0x16ba04bc2ff065a) (w 0xb3c13040cb8be6 0x37e168825a81a3 0x104432580b106e9 0x39633d84b68163))) (q (q (w 0x27b2083c7f70cb1 0x19dc36f411388ea 0x139436f413189ce 0xde01b83f28287) (w 0x5601f80150131 0x8fc18e82df0999 0x1b6c09386dc807f 0x49e21886e88133)) (q (w 0xa6a0afca470dd1 0x70c37341678ade 0xc340878127004e 0x3544b4410f8dba) (w 0xff403383091242 0x115c05e83a90d06 0x1b9a033c551047e 0x19c0874027804e)))))) (q (q (q (q (q (w 0xcf406a81dc80cf 0x8fc22b80bd04ba 0x1ba2033c067021e 0xdec1d44135826a) (w 0x49c11f857501b2 0xc34013406780ce 0x71419d406780ce 0xf2c035805b1182)) (q (w 0xc1c05c80b30592 0xcb40b3827b06f6 0x49411f86f10ade 0x1b5c093806701f2) (w 0x23413b405b826a 0x1a418382c90042 0x15bc1b4825b04ba 0x8fc37880b30016))) (q (q (w 0x16c06a80cf01f2 0x49409381350dae 0xf7400e402180ce 0x760f7896f00fe) (w 0x5a40348391011d 0x25bc1e8814b0172 0x9dc1d5854f0896 0x8fc184807f003a)) (q (w 0x16e11f83a8803b 0x16f42bd401d803a 0x1bcc15282570dde 0x8fc059846904b6) (w 0x134c376856f01f2 0x252034c6df05de 0xbfc02d83dd03e2 0x1bc4034804b008a)))) (q (q (q (w 0x19c010801d0dba 0x19c37884e7024a 0x5cc445878a803b 0x1bac36f82770426) (w 0x1bcc0b484c7060e 0x2cc234800b06d2 0x1bb436e80d5019e 0x1b5c269856f0256)) (q (w 0x19c07c823f0de2 0x2f40b3401d803a 0x7600e80670de2 0xc34010c11d004d) (w 0x16e00e809902be 0x1bb437782b904ad 0x1b7c2de86f30db6 0x9ec0c5857b0732))) (q (q (w 0xb8c02d86f10ade 0x35411f88af02be 0x1bc2033c01d0132 0x9f41968575004e) (w 0x26418680d500ce 0xe7c0b34067803a 0xe641b5803e80d3 0x15bc269823f073e)) (q (w 0x1a4067800b07e2 0x19c0af8099061a 0x7600e805b0de2 0xc340af80210de1) (w 0x97a010c01d050a 0x2c164883902ca 0x48c02681f70166 0x27741bf80f90906))))) (q (q (q (q (w 0xc201fc0d9047e 0xe741cb81d70116 0x2c1c0810d02ca 0x3c416c806b0166) (w 0x4841f4804d0102 0x27741bf80f90246 0xed2018c0d9047e 0x121c244838108c2)) (q (w 0xfc09a86d70062 0x1bc401381250052 0x84186801d050a 0x8401e86f28043) (w 0x74142830d0de2 0x1bc408780988043 0x7600e82850042 0x2762010c01b0e4d))) (q (q (w 0x12241b240278aea 0xf609b806c8063 0x69201fc56903b5 0x8fc26a404d8ace) (w 0x19e28d818c80b7 0x562034c0a50145 0x14f40a0406b8ad6 0x1fe48a880880db)) (q (w 0x88a040c15502a1 0x159c311408b82a6 0x23e11286de811b 0x1b7a04ac1610dbd) (w 0x137c36f4099843e 0x2ce26b86de8147 0x1b7a05cc2910dbd 0xa2c36f40f1850e)))) (q (q (q (w 0x43e0d486de821b 0x1b7a02fc05f0dbd 0xa0c36f411d82c6 0x48e0c386de8243) (w 0x1b7a093c1890dbd 0x62c36f406380c6 0x4d614786de8257 0x65a0a0c1ab0dbd)) (q (w 0x66c0cc414b8336 0x54e0cd816c82a3 0x13a20aac19b0529 0x66c14941598336) (w 0x2c6058823082bf 0x1142024c5670091 0x1bb20b0c58b05ae 0xad44da416389a6))) (q (q (w 0x1f7c48f83d882cb 0x3420b3c3eb08c6 0x13b404540d1817a 0x150c261841682d3) (w 0x18c42d680c308ce 0x1adc31682f70efa 0x15e435587810fee 0x20020b6c5110aca)) (q (w 0xe437141798562 0x91c217886e830f 0x10640058971095e 0xd241a281950d3e) (w 0x6261f5891f0aea 0x26620c5c5891319 0x6362b182b50446 0x5a60b486ad1051))))))) (q (q (q (q (q (q (w 0x1161af804512e1 0x18820c9c4ed03f1 0x65e3c087dd125a 0x5ec136846704cd) (w 0x221c4bf800a8333 0x2fc2ad83608337 0x30c500877c834b 0x44452788c28353)) (q (w 0x47c1a7835b04de 0x4dc01e807b142a 0x1e04152896c807b 0x1ee301860103da) (w 0x54200fc023003d 0x34c327827903ea 0xebc0974023848e 0x794412411f85d2))) (q (q (w 0x32209bc2050302 0x19fc11b40c9855a 0x29e0bd80a68303 0xc143d0893705b5) (w 0x15fc25688890b5a 0xb0c091805a8357 0x41c355405b859a 0x36c27841078d6e)) (q (w 0x1b8a091c1210256 0x61c379412b803a 0x7410a89e8830f 0x1b8c37986e50db6) (w 0xadc00e886a8367 0x6e635b863f0d46 0x2a0dfc2ad11f9 0x1bca0cac1950fb2)))) (q (q (q (w 0x9c3fe41c19376 0x77c1a540278466 0x7160b586f08387 0x1a61c084af00d1) (w 0x3044d189bb138a 0x261c0e6c3eb092e 0x134c2b683eb0fae 0x2d43f1800a83af)) (q (w 0xfac2b686f70e0e 0x55c2f68784816b 0x1b74244822e83b7 0x1bb40ed86eb006a) (w 0x25d43eb83410156 0x1bc426982b50d0e 0x1bc201ac1c5086a 0x2ac3eb41dd82c6))) (q (q (w 0x8d42d041df886a 0xd5c48f80b483c7 0x2d61f58215014e 0x247c3a881e30e5d) (w 0x1ddc1a080b5138a 0xfac4ba87d7130e 0x1d5205ac43501f2 0x25d409987eb068e)) (q (w 0x10d43af87030cd6 0x10d40eb41e3816a 0x7140ef80b503c6 0x13840ee86f1006a) (w 0x4437440358de2 0x8a01ac035016b 0x262b684d30012 0x268c4e2834500d1))))) (q (q (q (q (w 0x1f5c4c384970182 0x15b426983eb12ea 0x1a624d88f68047 0x1b8c45e85110c8d) (w 0x1e2c04886ed0dd6 0x26ac1d883b90392 0x58425d838103aa 0x16d44cd80eb0172)) (q (w 0x11437289530496 0x1a1c4ba81d70176 0x15b42698035086a 0x1fb4007403589c2) (w 0x24a007c56b094e 0x67c27e40458a22 0x134c37686f30dde 0x1a1c23384e1006a))) (q (q (w 0x73201ac16b086a 0x1f5c1fb89870d3e 0x1bc2048c57507d6 0xee43ff4035806a) (w 0x28401c87308127 0x3ae21a86868173 0x2a0b0c46f0711 0x1a0c48f89470316)) (q (w 0x3ea0c5c3eb0aea 0xc400541c9846a 0x98c050815e839b 0x75e17c86ea83ab) (w 0x251c05d8a510045 0x8e1f5856d0fc6 0x1bb437981610dba 0x71437786f109a6)))) (q (q (q (w 0x15ec0ea86e88177 0x15b405d86f30e7e 0x1baa05dc1c50de2 0x7562f0816189b6) (w 0x1bc426980bb0dda 0xf9a05dc6ef038a 0x23433e80ab0be2 0x55c48084ed0d86)) (q (w 0x1d6c26d857f0e9e 0x134c39d872d0496 0x1cac125873883bf 0x10b408541e38eaa) (w 0x1bea071c0e306de 0x13b40464105820a 0x234c082408d82ae 0x7c3bd834901c6))) (q (q (w 0xa24004800b130e 0x15fc2c7808d0e72 0x75a046c3eb123e 0x1b8c12586f309b6) (w 0x1bbc0ef84010dca 0x416008872881c7 0x4142ac80110e6d 0x1d1a082c0e30e7e)) (q (w 0x1caa085c4d30022 0x15a426d882f013a 0x6240558864813b 0x27426d8011011a) (w 0x15fc377810b0a22 0xd405d80e3020a 0x1bca01ac1c50de2 0x1bac36e898b0046)))))) (q (q (q (q (q (w 0x85426d816306ae 0xd437881c50dde 0x176c33384248047 0x8b403585eb02ee) (w 0x1bb428884db0dd6 0x71401a84d3042a 0xd601184010de2 0x8c01a80110e91)) (q (w 0x1da2011c6f109c2 0x44201ac38b070a 0x2362bf835108ea 0xd204ec0b30eb1) (w 0x2e439e4035871e 0x1bc12840b98ec2 0x8c373406f849a 0x134c23f875a8177))) (q (q (w 0x14f42cc40e38de2 0x204203806f0cda 0xbc413580cd047a 0x18a4211861d05ea) (w 0x5ec11a85110d02 0x2ec23580e3038a 0x1b92037c6ef0dc6 0x1bc4040c6f30496)) (q (w 0xf0408d87c2819b 0xb942a3853d06a2 0x19bc43987450a66 0x10c37683110a22) (w 0x1e043f086a108d6 0x18d431b863b0fee 0xacc269821510d6 0x1bc406686ef02d6)))) (q (q (q (w 0x10c09980808087 0x10e05d86f100de 0x1bbc0b1846b0661 0x1b6c02180bb0de2) (w 0x287418a40438dd2 0x2840c3406f88ee 0x85c51f40818de6 0x25ec36c851109d6)) (q (w 0xcac0a4872d145e 0x16cc269815f0142 0x1b3443940bb8732 0xe40f1873b1466) (w 0x3fc2be80bb04c6 0x257c0d680c1014a 0x12ac25084670492 0x136c0b5818513ea))) (q (q (w 0x1bbc22a84bd0156 0x1bcc2d9802309a6 0xe62052c0430de2 0x10c37981c502be) (w 0x2ee052830d0de2 0x3043c089730d7d 0x1fac0d686350e9e 0x494233895f10d6)) (q (w 0x9244fa84ab0942 0x115425e81850156 0x16cc26d84af0046 0x1bc42b7816b09a6) (w 0x1bcc05d80cd8086 0x30205dc0a50566 0x27844af83ef035a 0x27d41a084a10492))))) (q (q (q (q (w 0x5ac3a8818503b6 0x115425e80ab09b6 0x29415980bb0eae 0x134c01186f30b66) (w 0x1b8a052c0430de2 0x1bc40e2816303aa 0x1dd437240bb8dde 0x29402180bb0de2)) (q (w 0x1bc44c581608177 0x1bbc0e280a50176 0x28401c86f6814b 0x178426d86fa8073) (w 0x1bf43ba86f702d6 0x1bc401c870309a6 0x55c2758a288073 0xa9437d897b0ad6))) (q (q (w 0x8540af80cd09b6 0x1bcc2d9839902d6 0x1be437884d30dfa 0x29402186ff0072) (w 0xe426d81b48177 0x1bfc0e280bb0086 0xe0201cc6f1014a 0x1e6a021c23900ba)) (q (w 0x16d412586e3001e 0xe40ee86f308c6 0x3e37286f1038a 0xb202ec3cd0701) (w 0x19ec45d869d007a 0x1a9402b87850cf2 0x183c03d8645034e 0x5cc0bb84eb09de)))) (q (q (q (w 0x8b403585eb111e 0x15bc06a856b02ae 0x56c28886e30dd6 0x8c37484db095e) (w 0xe423180a7042a 0xd5c36e86f109a6 0x774374821508d6 0x8c373800f038a)) (q (w 0x1162007c6ef0de6 0x165430f81091102 0x1b7201ec5b308ba 0x28cc37a86cd148a) (w 0x1bbc372803d0dd6 0x12f40b580810156 0x16cc26986ed08ba 0x8c373800f0de6))) (q (q (w 0x2a007c0390de2 0x1e6a01cc06300be 0x1bc42358163033e 0x8c374800f0dce) (w 0x1b8a011c6ef038a 0x1bac2f086e50eea 0x3c0b1816b09b6 0x582011c0230de2)) (q (w 0x3c01182b50262 0x1bc427086ef0de2 0x1ca41cc86f2801f 0x10dc08b860c8047) (w 0x24042768613087a 0x1ab43b7857f055a 0x8143b38a20807b 0x32422481be80af)))))))) (q (q (q (q (q (q (q (w 0x1adc2ef800f0aca 0x1cd2035c6ad0ede 0x1a32017c743005e 0x1ee00782bd09f2) (w 0x207a010c0210e65 0x26240568165002a 0xad4007856505d2 0x7940f082ca802b)) (q (w 0x1adc3048903104a 0x15942bc86ab0f02 0x1d02052c57f001e 0x228c297402f805e) (w 0x19ec007856509de 0x29e35986a10d5a 0xba02ec3d700b9 0x24542d5402f8036))) (q (q (w 0xe02056c51b02ee 0x27343bc8a4f0896 0x3a05dc45703ce 0x74c43940c18326) (w 0x23143b7878110be 0x100c2bc86ad0d56 0x15fc00785650a22 0x2ee09d80ba8193)) (q (w 0x2943b1803f00e5 0x217437d846702ae 0x1adc2ef80d90316 0x3362ba86ab0f02) (w 0x13dc3f880890c19 0x22c01f80730c26 0x1c2c044c157014a 0x177c356857f019a)))) (q (q (q (w 0x33635587810d6e 0x15fc06680890e55 0x1e0435b85df0d5a 0x4dc01e40898d56) (w 0x1a8435b86090cee 0x1ab43b7885f0d66 0x151c42f403d8afe 0x50c37740cd835e)) (q (w 0x3fe05186ea81c7 0x2a060c0e30182 0x21bc2448031063e 0xfec2268a510692) (w 0x1232082c3eb0fae 0x80c37181050156 0x1b9c06086f30382 0x1b2084c6db001e))) (q (q (w 0xd0c1d0846d14a2 0x2bc25680a705d6 0x1ab433d86b70bbe 0x15e435587810fee) (w 0x3fc288800f0aca 0x173c2ed86430c9a 0x1fdc05986ed01da 0x1adc35586b30c5a)) (q (w 0x80c37182350af2 0x38c00786e70aca 0x1b9404086e90de6 0xafc15582b30576) (w 0x1b636d8109054a 0x1b6a053c0110dcd 0x17405840af8182 0x21bc4d18375082a))))) (q (q (q (q (w 0x113452880630692 0x3c4048891f032a 0x38c29585750056 0x1bcc1f581cf0dca) (w 0x29c37480af0382 0x1b9c36d806d0dba 0xbdc2b281a880c7 0x24636e800f0dc6)) (q (w 0x2443cf816d0dd9 0x1b7407180630dc6 0x18e00786e700da 0x121c2c487a70701) (w 0x1b61f580a90912 0x1b5a057c6e700c6 0x119c0208145040e 0x5e4513862100ea))) (q (q (w 0x18fc3c082ef0d2a 0x1adc355845d0dca 0x5b42bc86f30102 0x2cc37685110192) (w 0x38c00786e70aca 0x10605786dd00c6 0x1bcc17b81670dc5 0x2cc37680c90c62)) (q (w 0x159402086e908de 0x18c071800f0dce 0xbe2020c0af0dba 0x18e2bf84ed00d2) (w 0x14440dd84ed01fd 0x2cc37680650dde 0x10600780410286 0x19bc31288c50225)))) (q (q (q (w 0x100c2bf85110ff2 0x15e4355878100ca 0x19b2034c00f0aca 0x14443408513125e) (w 0x45411140758dda 0x15e437286ad0f92 0x1042b28047031a 0x3c05a86e700ca)) (q (w 0x5a449440818dd2 0x19402080810dde 0x2be00780b50dce 0x1cc02b8a3903d1) (w 0x15fc064840302fa 0x1e043fb86090aca 0x1ab43b780cd0d56 0xef44fa86b70bbe))) (q (q (w 0x5a4375834700d6 0x19404086ef1052 0x3c05a80410dce 0x1a405786ed0dd2) (w 0x20437780af0dda 0x87202bc0b50dce 0xd2c01b8297025a 0x186435a86750c12)) (q (w 0x2942ed85fb0b9e 0xfc356876f00f6 0x1e840ab86b70bbe 0x1aac3c0805708de) (w 0x3c02085650af2 0x5cc069802680d3 0x5c0d1800b01f6 0x1e141a186a5001a)))))) (q (q (q (q (q (w 0x13dc2c8846f00d2 0x88c045891f0112 0x19ec30483eb031a 0x15c40686ab0f02) (w 0xfc05286150c92 0x1ec0ab86b70bbe 0x1bac2bc86ad0ede 0x98c00780410aca)) (q (w 0x113c4a38380801b 0x15c409c83eb101e 0x2ac15286e50dba 0x207c00a876d0dda) (w 0x3437181070f7a 0x55c02b880d0db6 0x1dbc35b85df0c5a 0x15e435587810d5a))) (q (q (w 0x1b9c02085650dd6 0x1014128400d801e 0x11bc0e787fd0db6 0x80c37286dd05de) (w 0x3c02b8565004a 0x1344376401587d6 0x543718107002f 0x1adc2ef81570dde)) (q (w 0x15942bc86ab0f02 0x34379800f0082 0x1bbc26c86e70dd6 0x3602b800f083e) (w 0x32423380a90db9 0x15fc26786ed10e6 0xf437586ab0f02 0x1ab43b7880d0db6)))) (q (q (q (w 0x10400685650af2 0x275a00ac00f00ae 0x8ac11c848f003e 0x1a7c48382031106) (w 0x15c24a835d07d6 0x15dc0ac80150de6 0x104007800d0a56 0x1a9c02e8060803f)) (q (w 0xd1c11c804310de 0x144401689bb136e 0x1a8429584cf0dda 0x342b285790d66) (w 0x1bcc2ba801f0082 0x3c02b86e7002a 0x1e7c0828090803f 0x1b9c00a86f31376))) (q (q (w 0x177c0e480ab003e 0x3c2b285790d6e 0x24a400f86e30082 0x1fdc00f86e300ea) (w 0x15e435b86ab0c5a 0x3c00685650dce 0x107c02b400d8082 0x412006c00f001a)) (q (w 0x30c0cb400f9376 0x144417486ab0642 0xbdc2378874802b 0x1bb436e83c50a22) (w 0x133c01888bd0dae 0x1bbc3748a510086 0x444e2834701ea 0x1bcc25880470382))))) (q (q (q (q (w 0x3d2008c0a3001a 0x341f586e3123e 0x6c3738011003f 0x4626d86f10de6) (w 0x31200dc4b1008d 0x53c12f40258a22 0x5d440b81a10466 0xa9415481c30696)) (q (w 0x18243b7812f037a 0x1ab4205863f0c5a 0x15fc16585790d6e 0x9e006856105d2) (w 0x9aa018c4cf0dd9 0x119c1a7854b1256 0x1444340866d098a 0x1fdc35b862d02f6))) (q (q (w 0x1bbc01888290d56 0x6e00886e70036 0x1fdc0bd851100fd 0xc441486ab0f02) (w 0x1bc400d84d90dde 0x34200dc0110146 0x1b9a018c00d021a 0x285a00fc01b003e)) (q (w 0x6c371403d844e 0x3405e85b6807f 0x1c02880e88083 0x40c077800b00a6) (w 0x127c4fa80410366 0xa41a383bd0dde 0x12c420f86e9008e 0x28c00885610b1e)))) (q (q (q (w 0x6c01f800d047e 0x1e26d86f1003e 0x1b8c37680250ddd 0xdfc0e685888023) (w 0x6e00683eb09ea 0x66200fc00d0231 0x3412c402585d2 0xfe006825a8053)) (q (w 0x97a020c00d0519 0x341304047801a 0x14e00680bc80a3 0x95202bc00d016d) (w 0x3405f405d801a 0x1a6006824280c3 0x8fa035c00d02b9 0x341204073801a))) (q (q (w 0x1ee00682d080eb 0xcea03fc00d0671 0x341964081801a 0x22e00688148113) (w 0xcda048c00d06c1 0x3416140a3801a 0x2a60068368814b 0xe32055c00d06f9)) (q (w 0x3417f40af801a 0x2d6006831c8163 0xf5205bc00d07a5 0x341cf40bd801a) (w 0x306006840c817f 0x10aa062c00d0205 0x3424940c9801a 0x34600684a8819b))))))) (q (q (q (q (q (q (w 0x51a074c00d09e5 0x3427a40ed801a 0x3c600682dc81df 0x4f207ac00d0509) (w 0x3414e40fb801a 0x40e00682ce81ff 0x12206ec00d01b9 0x3409a4049801a)) (q (w 0x41e006810c820b 0x37a04bc00d012d 0x3408e40df801a 0x76006801c8213) (w 0x252085c00d0241 0x340914095801a 0x16e006805a821b 0x4aa088c00d0349))) (q (q (w 0x40c01f400d801a 0x45617484028227 0x46610682050c25 0x50a08dc2df02a1) (w 0x1bc43758059004a 0x9637280070dc6 0x5a08ec5671321 0x9637386ef004a)) (q (w 0x48605e87a90015 0x3c4dd805711d2 0x34c1d9809a801f 0x247c05f800b07f2) (w 0x15e1f58575017a 0x26e06880b50015 0x62c3f180bf1265 0x3642ba85230406)))) (q (q (q (w 0x9402bc05707d6 0x2f400540258dce 0x241c06189b8816b 0x1aac00a86ed0f3e) (w 0x1b8c00386eb00b2 0x1b9437386f1004a 0x38a00ac6e700ae 0x1b742338025870e)) (q (w 0x3bc00d89a9086a 0x2c07886f307d6 0x1b8c08480d10192 0x3b402980310206) (w 0x6e00386eb020e 0x2dc2d385b90a15 0x2942018c00700f6 0x25401883f513ae))) (q (q (w 0x105c0c880c90182 0x3443e7803912e2 0x15e05e810700f6 0x6dc1db809903f9) (w 0x162c2c689bd091e 0x2540a040598062 0x25aa047c107011e 0x1a8431e87c30422)) (q (w 0x39c1d081d90dae 0x123c0db80930da2 0xca419385af0196 0x162c2c689bd0b52) (w 0x10fc01880590afa 0x1ec37584350872 0x23c36e812908de 0x53419a4093800e))))) (q (q (q (q (w 0xfd40db80430132 0x71c4de80c90546 0x23c3e783eb127e 0x2f40058057009e) (w 0x34422680f70072 0x10e007810700f6 0x1d408781fd036d 0xdd41fa80df00a2)) (q (w 0x294402183b1076e 0x12c3e7800f00b2 0x2c02b804f011e 0x1ec0688039017a) (w 0xefc1ba4043820e 0x169c3ee83f50da6 0x24fc4de86ed0192 0x2c3e783eb120e))) (q (q (w 0x1b7423780d1017a 0x3943664059801e 0x132c2d7814f0dda 0xd042aa857d0052) (w 0x158c1fb80310fe6 0xa6003807b0dd6 0x12b43ee814f10cd 0xd041fa86ed00a2)) (q (w 0x29441d883750166 0x16420981fb0052 0x23c28580930086 0x13c02581430dde) (w 0xbdc09480570186 0x1f3c00586dd08de 0x70405e800f0072 0x1b6c375856307d6)))) (q (q (q (w 0x1bcc03d80d10036 0xa600386e3020e 0x2fc005810900a1 0x434014403181a2) (w 0x41c379807b0062 0x110423780248053 0x1bb403180e2804b 0xc4090816f08ce)) (q (w 0x3ca018c3eb01a2 0x2fc005893300d2 0x20c3cb403987d6 0xe402f80d7024e) (w 0x1bac0838031014a 0x2f4014858f0036 0x16c04d4031800e 0x41c0398575021a))) (q (q (w 0xc401286dc8087 0xa400d86db0dd6 0x5400380430dc6 0x9602981128037) (w 0x2aa00dc01b0dd1 0x1b436e402987d6 0x1b6c01486f30eda 0x158c2bc86ab0f02)) (q (w 0x1bb2014c0070dd6 0x1504061817b0f3e 0x18b423782f70d62 0x15e435587810d6e) (w 0xc400786dc8063 0x3e00386eb0ac6 0x24ec25680ad058d 0x1ea40b784670dda)))))) (q (q (q (q (q (w 0xfac05e80390066 0x15e435587810fee 0x164c47f84f90ac6 0x3c379857f0882) (w 0xa407c80310dba 0x158c2bc86ad0ede 0x2d2007c0070dd6 0xac13c80db01a6)) (q (w 0x1b8c06280730aea 0x1ba400d8015001e 0x5ac007c6f10dce 0x6e3c5800e802b) (w 0x15b403981110335 0xae43c81528053 0x1b94375807d0dd9 0x240144031800e))) (q (q (w 0x27a014c6e30013 0x134c018403382f6 0xe404580288073 0xa600780150036) (w 0x67c44589410231 0xd5407d85b50de6 0x1b4436e81cb005a 0x1fdc34480770d36)) (q (w 0x58c114851102f6 0x1c020852b0dd6 0x104004872a805b 0x3c00a8029005a) (w 0x1c6201cc0070036 0x3ac2c940438082 0x67c41784670bf2 0x14ac399857f0ace)))) (q (q (q (w 0xe400480070a22 0xa4021802d0082 0xe600780150036 0xb401c80090e59) (w 0x3c26980290082 0x26374801b002a 0x3e17185ff1301 0x1bca004c0090dcd)) (q (w 0x2200ac009010e 0x47436d401b827e 0x6a014c0070dd6 0x1c375402d82d6) (w 0x10e3c5801a8073 0xfc0a9859f01fd 0x3d403980910152 0xb2025c007019a))) (q (q (w 0x6c26980430062 0x20406a802a805b 0x22e40b982a504f6 0x2fc04b82e30076) (w 0x1cc2b7804b00c2 0x1b9437186ed001a 0x22c269846b0802 0x1bcc003816b0072)) (q (w 0x6c0218009005a 0x1cb44178860801b 0x1b940b580cd042a 0x1c269852b08d6) (w 0x342c785c9005a 0x6c021852b0012 0x16d40578952801b 0x10429586f300f6))))) (q (q (q (q (w 0x340218015000e 0x1bac0b88162801b 0x3400d800708d6 0x2637480430012) (w 0x22006c0530175 0x23440104015814e 0x5200dc4010e0e 0x11d4013402180ca)) (q (w 0x15e435587810f5a 0x9e00a80390ac6 0x110c21d81ab002d 0x2400686db0052) (w 0x1dbc2bf804d0fee 0x8446886dd0d5a 0x158c2bc86ab0f02 0x7434c80150072))) (q (q (w 0x14c01386e2802f 0x1a3c15c811e804f 0x18fc01386e30db6 0x1e04356876f0d6e) (w 0xe42b185790d56 0x1adc31f8017002a 0x158c0a185790042 0xbc37940178072)) (q (w 0x540048401092a 0x170c18d4027802e 0x374372402982aa 0x1b8c44686dd0052) (w 0x15e435587810012 0x5401c85630286 0x1b92013c017004e 0x5c0138009000a)))) (q (q (q (w 0x1637784e10de2 0x2c413b811b0135 0x15bc07a807309a6 0x142888032802f) (w 0x9e003872b0e9e 0xa62e785f500d5 0xa2015c55d003d 0x40c1402d8032)) (q (w 0x246c25980290a96 0x18b433d876f0bae 0x1adc3568517141e 0xb2c27182a9056e) (w 0x13b41b380710af2 0x4542b0857f002a 0xe41748021000a 0xaa4185803c8053))) (q (q (w 0x18fc350879d062e 0x137428b846708e2 0xb2c27186b70d66 0xba40148829042a) (w 0xc342e380150012 0x842c780050a56 0x2ec00d40298aee 0x1aac46a878100a6)) (q (w 0xa4417857900e2 0x14ac2b080150012 0x1c010858f000a 0x400980788037) (w 0x14d41e383430d4a 0x19842f38763061e 0x5fc309819d0c92 0x2424a83e71236))))))))) (q (q (q (q (q (w 0x234415b82a90ac2 0x84276857f11de 0x1fa000c005002a 0x1e043508001029e) (w 0x45c15285e90cf6 0x1adc35686ab0d66 0x13b41b3857900e2 0x15fc002810b0072)) (q (w 0x6c00e80210ac2 0x1b6c02980468003 0x183c2fe8037029e 0xae4154865d02fa) (w 0x195431f8609054a 0x20a410a86b70372 0x98c039801d0002 0x158400a80050036))) (q (q (w 0x3436d40018042 0x1b8c23d888d0dba 0x1401080150012 0xe42bc86ab0f02) (w 0x1b6a006c0210ac2 0x423d86e501da 0x1401c8579001a 0x92000c0210ac2)) (q (w 0x4040e8400d8056 0x4e00a800501fa 0x43a984d3004d 0x43a9816b000e) (w 0x414378401b800e 0x841cc86f08043 0xa010c0090002 0x1f1425a865f0032)))) (q (q (q (w 0x18b433d83c7018e 0x1b5436682191272 0xba44ef83c3008a 0x159c2bf8009092a) (w 0x12b4288808d09da 0x5400283a306a6 0x84379801b0dc6 0x6600086f08007)) (q (w 0xe00c800302c5 0x53c152818107cd 0x15740748341007e 0x115c029801f07fe) (w 0x22a00dc009000a 0x7e00284d30062 0xe64379857f0021 0x14ac00c84d3003e))) (q (q (w 0x140018009061a 0x52c07080548007 0xdcc0d883b91482 0x26ac250838106da) (w 0x25ec2ea89f5068a 0x16cc02e80bf030a 0x14ac0aa84d3097a 0x115400a8401000a)) (q (w 0xe62008c0070012 0x2437980b9020a 0xb4447401f8002 0x860028511031e) (w 0x1b3449c82a10091 0xcd417182e7008a 0xb043a5802103fe 0x12541528013055e))))) (q (q (q (q (w 0x159c39e81070012 0x12b400a808d09da 0x15fc002875300ce 0x43988003003e) (w 0x10243084013800e 0x1af436182650fee 0x23e404282f305a6 0x1428884ad0026)) (q (w 0x159c398857f002a 0xc00f80010ea6 0x34380809d000e 0x24001873d020e) (w 0xe62006c16b0002 0x1bcc05c80a10022 0x3400180010012 0x247401a8a0e8023))) (q (q (w 0x17e444582f11202 0x67c1d384ad00ce 0x159c276851102f6 0x3400a86eb02c6) (w 0x6400280110afe 0x1bc0cf4011800e 0x1042e0872d0046 0x1cc4392872b09a6)) (q (w 0x1254001800d0022 0x400a80050012 0x25743794001800e 0x642b780f50012) (w 0x5ac00c40038002 0x18e44a58090801b 0xa9416f886b0eee 0x1c2c067800b0146)))) (q (q (q (w 0x9dc0b981511116 0x201417180890162 0x15bc07a84d300e6 0x1ec4186858f0032) (w 0x540068005042a 0x1c000801d0006 0x235c171878e8017 0x163c07a801b002e)) (q (w 0x74186800d0afe 0x1d3c27685670002 0x1400c84d30016 0x22005c0070006) (w 0x2600080190eea 0xfc0a7800f012d 0x23e415280810146 0x5420085110bf2))) (q (w 0x400c80f500e6 0x1ce42768567001a 0xc002800b0012 0x2c004873b000e) (w 0x1909a6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h116 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1187,Z2170,Z3508⟩,⟨Z335,Z1421,Z2413,Z3783⟩,⟨Z687,Z1584,Z2793,Z3958⟩,⟨(R Z957 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3111 57),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z64 65),Z1216,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3568⟩,⟨(R u65 Z437 65),(R u85 Z1488 85),(R Z2482 u108 108),Z3829⟩,⟨Z773,Z1638,Z2851,Z4046⟩,⟨(R (R Z1011 u28 28) u52 52),Z1958,(R Z3205 u122 122),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2345,Z3620⟩,⟨(R Z506 u76 76),Z1520,Z2594,Z3875⟩,⟨Z813,Z1712,(R u57 Z2918 57),Z4124⟩,⟨(R u21 Z1083 21),Z2025,Z3309,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1340 u122 122),(R u106 Z2373 106),Z3696⟩,⟨(R Z561 u76 76),Z1551,(R u116 (R u100 Z2690 100) 116),(R (R Z3923 u12 12) u76 76)⟩,⟨Z920,(R u100 Z1801 100),(R u57 Z2947 57),Z4165⟩,⟨(R u21 Z1140 21),Z2057,Z3341,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1191,Z2181,Z3515⟩,⟨Z374,Z1427,Z2426,Z3789⟩,⟨Z709,Z1596,Z2797,Z3966⟩,⟨Z968,(R u37 Z1909 37),(R u57 Z3124 57),Z968⟩⟩,⟨⟨(R u65 Z68 65),Z1222,(R u37 Z2278 37),Z3575⟩,⟨Z455,Z1504,(R Z2486 u108 108),Z3854⟩,⟨Z781,Z1642,(R (R Z2858 u117 117) u127 127),Z4056⟩,⟨(R u116 Z1028 116),(R u37 Z1969 37),(R Z3210 u122 122),(R u116 Z1028 116)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2358,Z3641⟩,⟨Z530,Z1532,(R (R Z2619 u52 52) u59 59),Z3880⟩,⟨Z823,(R u106 (R u100 Z1753 100) 106),(R u57 Z2926 57),Z4137⟩,⟨(R u85 Z1106 85),(R u100 Z2042 100),(R Z3314 u127 127),(R u85 Z1106 85)⟩⟩,⟨⟨Z284,(R (R Z1364 u28 28) u59 59),(R u63 Z2385 63),Z3727⟩,⟨Z622,(R u63 Z1560 63),(R u116 Z2695 116),(R (R Z3931 u12 12) u76 76)⟩,⟨Z929,Z1811,(R u57 Z2953 57),Z929⟩,⟨(R u21 Z1144 21),(R u57 Z2083 57),Z3399,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1198,Z2214,Z3522⟩,⟨Z402,Z1438,(R Z2433 u127 127),Z3818⟩,⟨Z730,(R Z1627 u28 28),(R u63 Z2811 63),Z3978⟩,⟨Z980,Z1931,Z3178,Z980⟩⟩,⟨⟨Z87,Z1234,(R u101 Z2317 101),Z3610⟩,⟨(R (R Z481 u12 12) u42 42),Z1511,Z2541,Z3861⟩,⟨Z791,Z1649,(R (R Z2881 u52 52) u64 64),Z4062⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1312 u28 28),Z2365,Z3649⟩,⟨Z551,Z1539,(R u116 (R u100 Z2679 100) 116),Z3884⟩,⟨Z894,Z1782,(R u121 Z2937 121),Z4144⟩,⟨(R u85 Z1110 85),Z2046,Z3321,(R u85 Z1110 85)⟩⟩,⟨⟨Z291,Z1370,(R u63 Z2394 63),Z3752⟩,⟨Z648,(R u63 Z1566 63),Z2766,(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z934 u81 81),(R u116 (R u100 Z1856 100) 116),(R u121 Z3039 121),(R Z934 u81 81)⟩,⟨(R u85 Z1157 85),(R u121 Z2102 121),Z3460,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1202,(R Z2219 u108 108),Z3545⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2439,Z3825⟩,⟨Z751,(R (R Z1632 u28 28) u64 64),(R u63 Z2823 63),Z4027⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),Z3183,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2333,Z3616⟩,⟨Z502,Z1516,(R Z2567 u52 52),Z3866⟩,⟨Z806,Z1655,(R u116 Z2903 116),Z4071⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),Z3305,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1336 u122 122),Z2369,Z3668⟩,⟨Z557,Z1543,(R u116 (R u100 Z2685 100) 116),Z3902⟩,⟨Z901,(R u100 Z1796 100),(R u121 Z2941 121),Z4151⟩,⟨Z1129,Z2052,Z3328,Z1129⟩⟩,⟨⟨(R Z326 u5 5),Z1390,(R u63 Z2402 63),Z3775⟩,⟨Z671,(R u63 Z1573 63),Z2771,Z3946⟩,⟨Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z944⟩,⟨(R u85 Z1168 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3491,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1188,(R u44 Z2175 44),Z3509⟩,⟨Z343,Z1422,Z2415,Z3784⟩,⟨Z690,Z1585,Z2794,Z3959⟩,⟨(R Z959 u17 17),(R u37 Z1906 37),(R u57 Z3112 57),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),Z1217,(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3570⟩,⟨(R u65 Z440 65),Z1496,(R Z2483 u108 108),Z3830⟩,⟨Z775,Z1639,(R (R Z2853 u117 117) u127 127),Z4047⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1959 37),(R Z3206 u122 122),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2349,Z3632⟩,⟨Z512,Z1527,(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨Z817,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 Z2923 57),Z4131⟩,⟨(R u21 Z1085 21),Z2026,Z3310,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1341,(R u106 Z2374 106),Z3716⟩,⟨(R Z563 u76 76),Z1553,(R u116 Z2691 116),(R (R Z3924 u12 12) u76 76)⟩,⟨Z923,Z1808,(R u57 Z2948 57),Z923⟩,⟨(R u21 Z1141 21),Z2061,Z3351,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1194,Z2188,Z3517⟩,⟨Z385,Z1431,(R Z2429 u127 127),Z3792⟩,⟨Z720,(R Z1603 u127 127),(R Z2802 u117 117),Z3973⟩,⟨Z970,(R u37 Z1910 37),(R u121 Z3137 121),Z970⟩⟩,⟨⟨(R u65 Z69 65),Z1223,Z2299,Z3577⟩,⟨Z459,Z1506,(R Z2487 u108 108),Z3858⟩,⟨Z785,Z1644,Z2859,Z4057⟩,⟨Z1036,(R u37 Z1970 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1036⟩⟩,⟨⟨(R u65 Z125 65),(R Z1309 u28 28),Z2359,Z3642⟩,⟨Z531,Z1533,Z2646,Z3881⟩,⟨(R Z824 u76 76),(R u106 Z1755 106),(R u57 Z2927 57),Z4138⟩,⟨(R u85 Z1107 85),(R u100 Z2043 100),Z3317,(R u85 Z1107 85)⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u59 59),(R u63 Z2388 63),Z3737⟩,⟨(R Z643 u5 5),Z1561,Z2753,(R (R Z3932 u12 12) u76 76)⟩,⟨(R Z930 u81 81),(R Z1817 u97 97),(R u57 Z2955 57),(R Z930 u81 81)⟩,⟨(R u21 Z1145 21),(R u121 (R u106 Z2093 106) 121),Z3408,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1199,Z2215,Z3524⟩,⟨Z403,(R Z1441 u76 76),(R Z2434 u127 127),Z3820⟩,⟨Z747,(R (R Z1628 u28 28) u64 64),Z2812,Z3979⟩,⟨Z981,(R u101 Z1933 101),(R Z3179 u64 64),Z981⟩⟩,⟨⟨Z88,Z1235,Z2325,Z3613⟩,⟨Z491,Z1512,(R Z2562 u52 52),Z3862⟩,⟨Z793,Z1651,(R (R Z2884 u52 52) u64 64),Z4063⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z3302,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1314 u28 28),(R u106 Z2366 106),Z3661⟩,⟨Z554,Z1540,(R u116 (R u100 Z2681 100) 116),Z3885⟩,⟨Z896,Z1785,(R u121 Z2938 121),Z4145⟩,⟨(R u85 Z1111 85),(R u100 Z2048 100),Z3322,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z295 u69 69),Z1373,(R u63 Z2398 63),Z3756⟩,⟨Z657,(R u63 Z1569 63),Z2767,(R (R Z3938 u12 12) u76 76)⟩,⟨Z936,(R u116 (R u100 Z1860 100) 116),(R u121 Z3040 121),Z936⟩,⟨(R u85 Z1159 85),(R u121 Z2106 121),Z3467,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z61,Z1205,(R Z2220 u108 108),Z3551⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),(R u44 Z2446 44),Z3826⟩,⟨Z761,Z1634,(R u63 Z2824 63),Z4035⟩,⟨Z989,(R u101 Z1938 101),Z3192,Z989⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1248 57),Z2339,Z3617⟩,⟨(R u106 Z503 106),Z1517,(R u116 Z2579 116),Z3868⟩,⟨Z807,Z1656,Z2909,Z4072⟩,⟨(R u21 Z1078 21),Z2009,Z3306,(R u21 Z1078 21)⟩⟩,⟨⟨Z173,(R Z1337 u122 122),Z2370,Z3670⟩,⟨Z558,Z1544,(R u116 (R u100 Z2687 100) 116),(R (R Z3918 u12 12) u76 76)⟩,⟨Z903,(R u100 Z1798 100),(R u121 Z2942 121),Z4152⟩,⟨(R u21 Z1130 21),(R u100 Z2054 100),Z3330,(R u21 Z1130 21)⟩⟩,⟨⟨Z331,Z1391,Z2404,Z3776⟩,⟨Z678,Z1574,(R Z2776 u53 53),Z3953⟩,⟨Z945,(R u101 Z1889 101),(R (R Z3101 u108 108) u122 122),Z945⟩,⟨(R u85 Z1170 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3500,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1189,(R u44 Z2177 44),Z3510⟩,⟨(R Z347 u69 69),Z1424,Z2417,Z3786⟩,⟨Z698,Z1587,Z2795,Z3963⟩,⟨(R Z962 u17 17),(R u37 Z1907 37),(R u63 (R u57 Z3117 57) 63),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),Z1219,(R u44 (R (R Z2248 u12 12) u36 36) 44),Z3572⟩,⟨(R u65 Z441 65),Z1500,(R Z2484 u108 108),Z3837⟩,⟨Z777,Z1640,(R (R Z2854 u117 117) u127 127),Z4050⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1960 37),(R Z3207 u122 122),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1274 121),(R Z2351 u42 42),Z3635⟩,⟨Z525,Z1529,(R (R Z2616 u52 52) u59 59),Z3877⟩,⟨Z818,(R u106 (R u100 Z1749 100) 106),(R u57 Z2924 57),Z4133⟩,⟨(R u85 Z1103 85),Z2031,(R Z3311 u127 127),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1352,Z2379,Z3725⟩,⟨Z619,(R u63 Z1557 63),(R u116 (R u100 Z2692 100) 116),(R (R Z3925 u12 12) u76 76)⟩,⟨Z926,Z1809,(R u57 Z2950 57),Z926⟩,⟨(R u21 Z1142 21),(R u57 Z2076 57),Z3385,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,Z1195,(R Z2196 u59 59),Z3519⟩,⟨Z400,Z1433,(R Z2431 u127 127),Z3816⟩,⟨Z723,Z1606,(R Z2804 u117 117),Z3974⟩,⟨Z971,(R u37 Z1911 37),(R u121 Z3138 121),Z971⟩⟩,⟨⟨(R u65 Z70 65),Z1226,(R u101 Z2304 101),Z3579⟩,⟨Z465,Z1507,(R u57 Z2490 57),Z3859⟩,⟨Z786,Z1646,Z2863,Z4058⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1310 u28 28),(R u106 Z2361 106),Z3644⟩,⟨Z532,Z1537,(R u116 Z2675 116),Z3882⟩,⟨(R Z825 u76 76),(R u106 Z1758 106),(R (R u57 Z2929 57) u59 59),Z4139⟩,⟨(R u85 Z1108 85),(R u100 Z2044 100),Z3318,(R u85 Z1108 85)⟩⟩,⟨⟨Z288,(R (R Z1366 u28 28) u59 59),(R u63 Z2390 63),Z3742⟩,⟨Z645,(R u63 Z1562 63),Z2764,(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z932 u81 81),(R u116 (R u100 Z1847 100) 116),(R u121 Z3028 121),(R Z932 u81 81)⟩,⟨Z1154,(R u121 (R u106 Z2096 106) 121),Z3412,Z1154⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1200,(R Z2217 u108 108),Z3525⟩,⟨Z404,(R Z1445 u76 76),Z2435,Z3821⟩,⟨Z748,(R (R Z1629 u28 28) u64 64),(R u63 Z2814 63),Z4025⟩,⟨Z982,(R u101 Z1934 101),(R Z3180 u64 64),Z982⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2329,Z3614⟩,⟨(R u106 Z492 106),Z1513,(R Z2563 u52 52),Z3863⟩,⟨Z797,Z1653,(R (R Z2885 u52 52) u64 64),Z4069⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z3303,(R u85 Z1066 85)⟩⟩,⟨⟨Z139,Z1326,(R u106 Z2367 106),Z3663⟩,⟨Z555,Z1541,(R u116 Z2682 116),Z3886⟩,⟨Z897,(R (R Z1787 u33 33) u36 36),(R u121 Z2939 121),Z4146⟩,⟨(R u85 Z1112 85),(R u100 Z2049 100),Z3325,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1388,(R u63 Z2399 63),Z3762⟩,⟨(R Z665 u69 69),(R u63 Z1571 63),Z2768,Z3944⟩,⟨Z941,(R (R u100 Z1866 100) u108 108),(R u121 Z3041 121),Z941⟩,⟨(R u85 Z1166 85),(R u106 Z2161 106),Z3488,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1206,(R Z2221 u108 108),Z3563⟩,⟨Z429,(R u85 Z1478 85),(R Z2459 u64 64),Z3827⟩,⟨Z762,Z1635,(R Z2829 u53 53),Z4041⟩,⟨Z990,(R u101 Z1939 101),Z3194,Z990⟩⟩,⟨⟨(R u1 Z101 1),(R u57 Z1251 57),Z2343,Z3618⟩,⟨(R u106 Z504 106),Z1518,(R u116 Z2580 116),Z3873⟩,⟨Z811,Z1657,(R u57 Z2915 57),Z4076⟩,⟨(R u21 Z1080 21),Z2011,Z3307,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z174 100),(R Z1338 u122 122),Z2371,Z3677⟩,⟨(R Z559 u76 76),Z1545,(R u116 Z2688 116),(R (R Z3919 u12 12) u76 76)⟩,⟨(R Z904 u17 17),(R u100 Z1799 100),(R u121 Z2944 121),Z4162⟩,⟨(R u21 Z1131 21),(R u100 Z2055 100),Z3331,(R u21 Z1131 21)⟩⟩,⟨⟨Z333,Z1392,Z2409,Z3778⟩,⟨Z681,Z1580,(R Z2777 u53 53),Z3954⟩,⟨Z946,(R u101 Z1891 101),Z3105,Z946⟩,⟨Z1180,(R (R u106 Z2168 106) u122 122),Z3501,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1190,(R u44 Z2179 44),Z3512⟩,⟨(R Z348 u69 69),Z1425,Z2421,Z3787⟩,⟨Z700,Z1591,Z2796,Z3965⟩,⟨Z967,(R u37 Z1908 37),(R u63 (R u57 Z3118 57) 63),Z967⟩⟩,⟨⟨(R u65 Z67 65),Z1220,Z2276,Z3574⟩,⟨(R u65 Z443 65),Z1501,Z2485,Z3841⟩,⟨Z780,Z1641,(R (R Z2856 u117 117) u127 127),Z4055⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1961 37),(R Z3209 u122 122),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),(R u106 Z2356 106),Z3639⟩,⟨Z528,Z1530,(R (R Z2618 u52 52) u59 59),Z3879⟩,⟨Z819,(R u106 (R u100 Z1752 100) 106),(R u57 Z2925 57),Z4134⟩,⟨(R u85 Z1105 85),(R Z2033 u36 36),(R Z3312 u127 127),(R u85 Z1105 85)⟩⟩,⟨⟨Z262,(R (R Z1363 u28 28) u59 59),Z2382,Z3726⟩,⟨Z621,Z1559,(R u116 (R u100 Z2693 100) 116),(R (R Z3930 u12 12) u76 76)⟩,⟨Z927,Z1810,(R u57 Z2951 57),Z927⟩,⟨(R u21 Z1143 21),(R u57 Z2080 57),Z3388,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1197,Z2209,Z3521⟩,⟨Z401,Z1435,(R Z2432 u127 127),Z3817⟩,⟨Z724,Z1608,Z2806,Z3977⟩,⟨Z979,(R u37 Z1913 37),Z3158,Z979⟩⟩,⟨⟨(R u65 Z71 65),Z1233,(R u101 Z2316 101),Z3608⟩,⟨Z476,Z1510,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3860⟩,⟨Z787,Z1648,(R (R Z2880 u52 52) u64 64),Z4061⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1974 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1311 u28 28),(R u106 Z2362 106),Z3645⟩,⟨Z550,Z1538,(R u116 (R u100 Z2676 100) 116),Z3883⟩,⟨Z883,Z1765,(R u121 Z2935 121),Z4141⟩,⟨(R u85 Z1109 85),Z2045,Z3319,(R u85 Z1109 85)⟩⟩,⟨⟨Z290,Z1368,(R u63 Z2392 63),Z3747⟩,⟨Z647,(R u63 Z1563 63),Z2765,(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z933 u81 81),(R u116 (R u100 Z1850 100) 116),(R u121 Z3029 121),(R Z933 u81 81)⟩,⟨(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),Z3441,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1201,(R Z2218 u108 108),Z3540⟩,⟨Z405,(R Z1446 u76 76),Z2437,Z3823⟩,⟨Z749,(R (R Z1631 u28 28) u64 64),(R u63 Z2815 63),Z4026⟩,⟨(R Z984 u81 81),(R u101 Z1936 101),(R Z3181 u64 64),(R Z984 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2332,Z3615⟩,⟨(R u106 Z495 106),Z1515,(R Z2565 u52 52),Z3864⟩,⟨Z805,Z1654,(R u116 Z2886 116),Z4070⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),Z3304,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z141,Z1331,(R u106 Z2368 106),Z3665⟩,⟨Z556,Z1542,(R u116 (R u100 Z2683 100) 116),(R (R Z3895 u12 12) u76 76)⟩,⟨Z898,(R (R Z1788 u33 33) u36 36),(R u121 Z2940 121),Z4150⟩,⟨Z1128,(R u100 Z2050 100),Z3327,Z1128⟩⟩,⟨⟨(R Z323 u5 5),Z1389,(R u63 Z2401 63),Z3763⟩,⟨(R Z666 u69 69),(R u63 Z1572 63),Z2770,Z3945⟩,⟨Z943,(R u37 Z1879 37),Z3052,Z943⟩,⟨(R u85 Z1167 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3489,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1213,(R u44 Z2229 44),Z3564⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2465,Z3828⟩,⟨Z771,Z1637,Z2842,Z4042⟩,⟨Z995,(R u101 Z1941 101),Z3200,Z995⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),Z2344,Z3619⟩,⟨(R u106 Z505 106),Z1519,(R Z2592 u122 122),Z3874⟩,⟨Z812,Z1658,(R u57 Z2916 57),Z4077⟩,⟨(R u21 Z1081 21),Z2019,Z3308,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1339 u122 122),(R u106 Z2372 106),Z3690⟩,⟨(R Z560 u76 76),Z1550,(R u116 (R u100 Z2689 100) 116),(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z906 u17 17),(R u100 Z1800 100),(R (R u121 Z2945 121) u122 122),Z4163⟩,⟨(R u21 Z1133 21),(R u100 Z2056 100),Z3339,(R u21 Z1133 21)⟩⟩,⟨⟨Z334,Z1393,Z2412,Z3780⟩,⟨Z684,Z1582,Z2790,Z3957⟩,⟨Z954,(R u101 Z1895 101),(R u63 (R u57 Z3106 57) 63),Z954⟩,⟨Z1182,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3505,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
