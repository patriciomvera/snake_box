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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 131956831289446) (lf 55528894275589) (lf 55528894275589)) (lf 4228243487) (lf 1062975421309026468)) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (lf 3288703013) (lf 56630687883271) (lf 7449927759)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 1712209) (lf 8389615707)) (node (node (lf 846764701413179532) (lf 105565330604086) (lf 846764701413179532) (lf 846764701413179532)) (lf 1116998273120764072) (lf 14967070875) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 1441187619047702576) (lf 16711999657)) (node (node (lf 9961593105863934074886) (lf 3473791) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 1613961) (lf 1657386792661942320)) (node (node (lf 118209782145159) (lf 1597475) (lf 118209782145159) (lf 118209782145159)) (lf 12282388627) (lf 123709085556881) (lf 140754468946108)) (node (node (lf 8191210140627843072142) (lf 125357211287616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311931) (lf 6510338139) (lf 3408169))) (node (node (node (lf 2617319431) (lf 3375461) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 141300197728417) (lf 876643)) (node (node (lf 114908697043081) (lf 15771762704) (lf 114908697043081) (lf 114908697043081)) (lf 16040468655) (lf 1679437) (lf 679987)) (node (node (lf 17044376608787) (lf 16107462768) (lf 17044376608787) (lf 17044376608787)) (lf 846776247694688404) (lf 1720516) (lf 141303956250817)) (node (node (lf 4362346513) (lf 1925187) (lf 4362346513) (lf 4362346513)) (lf 106115557187741) (lf 122610245099679) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (lf 11879653541) (lf 1614019) (lf 139104396091621)) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 5436465223) (lf 8389566517)) (node (node (lf 51131384569883) (lf 131952670539816) (lf 51131384569883) (lf 51131384569883)) (lf 9076626847213796245654) (lf 1108007568553951382) (lf 3416479)) (node (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 1153045214564843680) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 16108052592) (lf 95119098552453) (lf 95119098552453)) (lf 106115691372719) (lf 1612349146651181094)) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 13893165191) (lf 131407143362735)) (node (node (lf 3691175943) (lf 131951999451166) (lf 3691175943) (lf 3691175943)) (lf 8855301943827497320592) (lf 62128917192721) (lf 8255135803)) (node (node (lf 86441664369572614550798358) (lf 123157516910646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341499) (lf 68725987057755) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3178845) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 106115691421873) (lf 16175112361)) (node (node (lf 96217938927759) (lf 86871082516496) (lf 96217938927759) (lf 96217938927759)) (lf 3288719375) (lf 745549) (lf 17248952497)) (node (node (lf 963870386419851398) (lf 14362632278) (lf 963870386419851398) (lf 963870386419851398)) (lf 33538661720085) (lf 132506252353681) (lf 210014909087838)) (node (node (lf 18144022470673) (lf 131954281152576) (lf 18144022470673) (lf 18144022470673)) (lf 35738221977645) (lf 6376087639) (lf 3522857))) (node (node (node (lf 2617434119) (lf 3539301) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 141300197630113) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 86871887822876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 6241755205) (lf 2023603)) (node (node (lf 87421711769747) (lf 16912769148) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 1605780) (lf 1157563659344150720)) (node (node (lf 106113677910173) (lf 16107724912) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 1843297) (lf 3522869))) (node (node (node (lf 2751537159) (lf 3539313) (lf 2751537159) (lf 2751537159)) (lf 10994736881380318609442) (lf 1613893) (lf 139104127590573)) (node (node (lf 3556941843) (lf 136349911810076) (lf 3556941843) (lf 3556941843)) (lf 91882494582086001678942224) (lf 6375989319) (lf 16712130743)) (node (node (lf 85837127663781805736280084) (lf 105565196386356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974313) (lf 8120967255) (lf 3383707)) (node (node (lf 811043) (lf 15772418144) (lf 811043) (lf 811043)) (lf 4362592315) (lf 8634112179769926238370) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 16913358972) (lf 125906229502117) (lf 125906229502117)) (lf 105015642808479) (lf 9076870067985174806694)) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 127008023109831) (lf 1974385)) (node (node (lf 47832447049751) (lf 11275624488) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 15101206735) (lf 2072701)) (node (node (lf 122608365609119) (lf 15772074038) (lf 122608365609119) (lf 122608365609119)) (lf 12819325083) (lf 68725987057693) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3211615) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 141300197744825) (lf 2040049)) (node (node (lf 113811198828687) (lf 100065222246416) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 1794253) (lf 958563)) (node (node (lf 270359) (lf 15302156388) (lf 270359) (lf 270359)) (lf 11363716796102272647188) (lf 6107586579) (lf 1720442135247568958)) (node (node (lf 6509830175) (lf 14362894422) (lf 6509830175) (lf 6509830175)) (lf 68723839311917) (lf 6376054815) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3457383) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 9445602264933595480224) (lf 62129722662989)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 14027432133) (lf 1859795)) (node (node (lf 102815008776339) (lf 11274838056) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973036613654) (lf 6376054855) (lf 3187075)) (node (node (lf 123708011454623) (lf 16913031292) (lf 123708011454623) (lf 123708011454623)) (lf 106115557073053) (lf 6510321745) (lf 3473719))) (node (node (node (lf 92918464454791) (lf 3473779) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 13758931077) (lf 8855504637150434525356)) (node (node (lf 99516339626131) (lf 92369580261406) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 7449731087) (lf 2039929)) (node (node (lf 86322065875085) (lf 123157382692916) (lf 86322065875085) (lf 86322065875085)) (lf 136901614297257) (lf 189124053827670) (lf 3457297)) (node (node (lf 1859747) (lf 126459138850916) (lf 1859747) (lf 1859747)) (lf 35738356146207) (lf 13134604257418382426148) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 1581121) (lf 16712081639)) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 8486466157489704943750) (lf 62129722499121)) (node (node (lf 118209782145171) (lf 12215148598) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 123709085573265) (lf 14020088513050675216444)) (node (node (lf 7010483411371519295630) (lf 12885450816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9224227824150620029082) (lf 12839492374438441861148) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 106115557171361) (lf 1117024664420122792)) (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (lf 91277957943850287122137102) (lf 1925327) (lf 1007699)) (node (node (lf 172041) (lf 1925155) (lf 172041) (lf 172041)) (lf 103915996881045) (lf 14698602707) (lf 141304224686305)) (node (node (lf 4362346525) (lf 15302418532) (lf 4362346525) (lf 4362346525)) (lf 68723570745373) (lf 123710025195679) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (lf 1333091880732491784) (lf 565315) (lf 68726792429645)) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (lf 26941055115281) (lf 13758931085) (lf 8389599349)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802505322663) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 123708011454609) (lf 14362173526) (lf 123708011454609) (lf 123708011454609)) (lf 139100905971885) (lf 140752589668560) (lf 3277117))) (node (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 15369543813) (lf 62129856897103)) (node (node (lf 10537312389) (lf 10603749406) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 14966972615) (lf 17249018041)) (node (node (lf 6936696433977169445004) (lf 15772057652) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184553) (lf 6241869851) (lf 3408153)) (node (node (lf 29139809902597) (lf 136354743648356) (lf 29139809902597) (lf 29139809902597)) (lf 4228341791) (lf 15906676933) (lf 3211591))))) (node (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 136354877866086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96111964126363120197550110) (lf 1892455)) (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 12027664488512300269574) (lf 7449927727)) (node (node (lf 3691175955) (lf 126454441230366) (lf 3691175955) (lf 3691175955)) (lf 132504104607889) (lf 62128917192783) (lf 8389615675)) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 14698569883) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3227993) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 1441187619047702560) (lf 1892521)) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 1712265) (lf 1657386792527724592)) (node (node (lf 819742003734659206) (lf 1335363) (lf 819742003734659206) (lf 819742003734659206)) (lf 1482805) (lf 16175079633) (lf 139105000063164)) (node (node (lf 8191210140077751713934) (lf 126456722931776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 33539064504349) (lf 6510338135) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 106115288670369) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 131951059927056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 5436448837) (lf 13651140117477859147826)) (node (node (lf 32437673631771) (lf 16643981347) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 1720468) (lf 141303956119745)) (node (node (lf 6509830161) (lf 1597547) (lf 6509830161) (lf 6509830161)) (lf 139101174472891) (lf 122609976598687) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 1630403) (lf 139104396091597)) (node (node (lf 7748434236364146507923) (lf 10469859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 6376005711) (lf 7852564533)) (node (node (lf 51131384602653) (lf 136350717116456) (lf 51131384602653) (lf 51131384602653)) (lf 9076653869361651826838) (lf 1108003719927611542) (lf 3449251)) (node (node (lf 303139) (lf 125359358771296) (lf 303139) (lf 303139)) (lf 1564735) (lf 140752589553824) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 16643981419) (lf 99517145063557) (lf 99517145063557)) (lf 106115691372703) (lf 1612345298024710182)) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (lf 7315365933) (lf 15503909063) (lf 1080995317913796814)) (node (node (lf 5838659591) (lf 136350046027806) (lf 5838659591) (lf 5838659591)) (lf 1466419) (lf 12396716473473078771788) (lf 16980599003)) (node (node (lf 86441664369572614550765582) (lf 125356540198966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12685107379) (lf 68725718605853) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3195229) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 106115691421857) (lf 2040037)) (node (node (lf 113810124972175) (lf 9663963152) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 745551) (lf 16174948529)) (node (node (lf 1543675913) (lf 15033172003) (lf 1543675913) (lf 1543675913)) (lf 11363464594523139899412) (lf 1728595) (lf 210014909087806)) (node (node (lf 35736342749213) (lf 136352327729216) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977629) (lf 52232909938719) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 7121298999747529801888) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 10469269532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 7315497029) (lf 2056419)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973036711974) (lf 1761367) (lf 1157563658807279808)) (node (node (lf 123705863954589) (lf 16643981379) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 6510338141) (lf 3359031))) (node (node (node (lf 1140924421) (lf 3359091) (lf 1140924421) (lf 1140924421)) (lf 1433773) (lf 1459208065340948484) (lf 130307497500845)) (node (node (lf 1946329093) (lf 138548935098396) (lf 1946329093) (lf 1946329093)) (lf 91882494649641645491191824) (lf 7449731143) (lf 16577781975)) (node (node (lf 85837127663781805736280076) (lf 12080144436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 794711) (lf 3244303)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (lf 35738356211759) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 136355548954736) (lf 125906229436549) (lf 125906229436549)) (lf 864796144299327662) (lf 16175128805)) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 118211393151111) (lf 62129856946257)) (node (node (lf 84023517546408279781031942) (lf 12080021539) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 16174948559) (lf 68726792364093)) (node (node (lf 122606218076311) (lf 131953610063926) (lf 122606218076311) (lf 122606218076311)) (lf 16845889723) (lf 68725718491165) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3244383) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 106115691323553) (lf 16712081577)) (node (node (lf 927828394321764486) (lf 105562780467216) (lf 927828394321764486) (lf 927828394321764486)) (lf 4228243471) (lf 1925325) (lf 958547)) (node (node (lf 188425) (lf 15435874339) (lf 188425) (lf 188425)) (lf 11363716799950764670996) (lf 1761491) (lf 141304224751857)) (node (node (lf 35736342749201) (lf 15033172035) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311901) (lf 6375989279) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3506535) (lf 11208302727) (lf 11208302727)) (lf 1333091880732508196) (lf 9445602264933327044768) (lf 62129722662957)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 35737416622097) (lf 15906513101) (lf 1859763)) (node (node (lf 120409073901723) (lf 13087604776) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 6376054807) (lf 3195139)) (node (node (lf 106113677893777) (lf 123159664394326) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472877) (lf 12986944728738600452128) (lf 3506487))) (node (node (node (lf 9731907719) (lf 3506547) (lf 9731907719) (lf 9731907719)) (lf 1433763) (lf 1876165) (lf 9298240007368015970476)) (node (node (lf 10537312403) (lf 98966650126366) (lf 10537312403) (lf 10537312403)) (lf 132503030849681) (lf 14027448519) (lf 25233924212)) (node (node (lf 103914386186381) (lf 125356405981236) (lf 103914386186381) (lf 103914386186381)) (lf 106115288703145) (lf 1794139) (lf 3522833)) (node (node (lf 1351717) (lf 15301697636) (lf 1351717) (lf 1351717)) (lf 4362592303) (lf 13134568224772871192612) (lf 3293509)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 35738356260913) (lf 1974503)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 1630405) (lf 1657386792662171728)) (node (node (lf 100615985488007) (lf 12885426211) (lf 100615985488007) (lf 100615985488007)) (lf 12550840499) (lf 15101206733) (lf 14020088509751603462204)) (node (node (lf 8191075032088930599054) (lf 13087801408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1548349) (lf 12839492372788972978204) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 141300197728441) (lf 1925227)) (node (node (lf 44533509398543) (lf 123154966773776) (lf 44533509398543) (lf 44533509398543)) (lf 11879702695) (lf 1794243) (lf 1007667)) (node (node (lf 270345) (lf 1335403) (lf 270345) (lf 270345)) (lf 846777897163571364) (lf 14430134419) (lf 141304224686273)) (node (node (lf 6509830173) (lf 15435874371) (lf 6509830173) (lf 6509830173)) (lf 95507501207548606221221916) (lf 123710025162959) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 11342766245) (lf 581699) (lf 68726792429613)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 15906480269) (lf 8121131109)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 7010591510958326464662) (lf 135804653068439) (lf 3318163)) (node (node (lf 864779649745649808) (lf 15772336214) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100905971869) (lf 123709957996704) (lf 3211583))) (node (node (node (lf 11342520453) (lf 3408249) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 1630279) (lf 62129856897071)) (node (node (lf 12147990677) (lf 13087522846) (lf 12147990677) (lf 12147990677)) (lf 132504104607917) (lf 16040845519) (lf 140754200477880)) (node (node (lf 720662262378037388) (lf 131953475846196) (lf 720662262378037388) (lf 720662262378037388)) (lf 864792845495992488) (lf 104576584825608357357961242) (lf 3424537)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 34638307647519) (lf 15906676901) (lf 3227975))))) (node (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 138553901154406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 61029808365607)) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 12027736546106338197510) (lf 110620845065368920025317422)) (node (node (lf 3691241495) (lf 10604077086) (lf 3691241495) (lf 3691241495)) (lf 8855301943827497320616) (lf 62128917192781) (lf 1007707)) (node (node (lf 52229017165847) (lf 13087719478) (lf 52229017165847) (lf 52229017165847)) (lf 4094124083) (lf 16846119067) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3293529) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 1441187619047604256) (lf 16712081637)) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 114362498449544) (lf 17248952559)) (node (node (lf 963857191810515078) (lf 1597603) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661834789) (lf 15101206673) (lf 140754468831420)) (node (node (lf 1318945) (lf 12885778496) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 6510338127) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3424613) (lf 2617368583) (lf 2617368583)) (lf 8486322024707362447522) (lf 141300197695665) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 6241787981) (lf 2056439)) (node (node (lf 50029859676187) (lf 16644333688) (lf 50029859676187) (lf 50029859676187)) (lf 1499191) (lf 14094467220) (lf 141303419248833)) (node (node (lf 6510092321) (lf 1925315) (lf 6510092321) (lf 6510092321)) (lf 103916399665309) (lf 1008928926708908190) (lf 3473717))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 1728707) (lf 139104396091565)) (node (node (lf 1220629) (lf 15771861020) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 7449747535) (lf 16712130791)) (node (node (lf 51129237020685) (lf 138549740404776) (lf 51129237020685) (lf 51129237020685)) (lf 9076653868811560468630) (lf 1108007568553853078) (lf 3514795)) (node (node (lf 319523) (lf 126458870415456) (lf 319523) (lf 319523)) (lf 35738356244535) (lf 1859683) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 16644923512) (lf 125906229469349) (lf 125906229469349)) (lf 106115691307167) (lf 1612349146650951718)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307602444) (lf 14430036103) (lf 1080995317913796782)) (node (node (lf 5838921751) (lf 138549069316126) (lf 5838921751) (lf 5838921751)) (lf 3691421747) (lf 12396644407632502292496) (lf 16980598971)) (node (node (lf 88521357615255) (lf 126456051843126) (lf 88521357615255) (lf 88521357615255)) (lf 12685107355) (lf 68725987057741) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 141300197744829) (lf 16711983273)) (node (node (lf 113810124955783) (lf 10939924496) (lf 113810124955783) (lf 113810124955783)) (lf 4228243495) (lf 12175328519692063703106) (lf 9445818464107209818288)) (node (node (lf 188437) (lf 15033720928) (lf 188437) (lf 188437)) (lf 11363716799950764785700) (lf 6107619411) (lf 210014908956734)) (node (node (lf 2214846481) (lf 138551351017536) (lf 2214846481) (lf 2214846481)) (lf 68723839311925) (lf 6376087583) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 9445602264933595545776) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 10940022812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 7315628109) (lf 2056403)) (node (node (lf 120407194837147) (lf 100066832859176) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036711958) (lf 6376054867) (lf 1157561459784024256)) (node (node (lf 106113677910161) (lf 16644595832) (lf 106113677910161) (lf 106113677910161)) (lf 106115557138589) (lf 53332690051153) (lf 3408183))) (node (node (node (lf 2751537157) (lf 3391859) (lf 2751537157) (lf 2751537157)) (lf 1417379) (lf 1679557) (lf 139104127393965)) (node (node (lf 3557007381) (lf 10603487262) (lf 3557007381) (lf 3557007381)) (lf 106114751783081) (lf 5302181903) (lf 16577781943)) (node (node (lf 88521223397525) (lf 13087703092) (lf 88521223397525) (lf 88521223397525)) (lf 106115288719529) (lf 991319) (lf 3293455)) (node (node (lf 1368227) (lf 136354475212896) (lf 1368227) (lf 1368227)) (lf 35738356211743) (lf 59930162274341) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 138554572243056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 864796144299262110) (lf 16711999717)) (node (node (lf 774704907479523460) (lf 3506557) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906250925) (lf 127007486173319) (lf 62129856946225)) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 14027448465) (lf 14020088513050675347548)) (node (node (lf 105014032031887) (lf 136351656640566) (lf 105014032031887) (lf 105014032031887)) (lf 12550824091) (lf 12839492374438441861196) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 141300197744817) (lf 1974441)) (node (node (lf 927837190414786694) (lf 9664225296) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 1695939) (lf 958515)) (node (node (lf 2214764553) (lf 15436374118) (lf 2214764553) (lf 2214764553)) (lf 103916265447573) (lf 1794259) (lf 141304224751841)) (node (node (lf 53330676293663) (lf 15033983072) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3539303) (lf 13355786375) (lf 13355786375)) (lf 1333088032240467976) (lf 9445602263833815416992) (lf 68727060930637)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 14027432077) (lf 1728691)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802102669463) (lf 5839052823) (lf 3227907)) (node (node (lf 123705863938193) (lf 125358687682646) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472861) (lf 141302345490641) (lf 3522871))) (node (node (node (lf 11342520455) (lf 3539315) (lf 11342520455) (lf 11342520455)) (lf 1532079) (lf 1613957) (lf 1957999)) (node (node (lf 12147925139) (lf 100066161770526) (lf 12147925139) (lf 12147925139)) (lf 106114751766697) (lf 14966989007) (lf 17249018103)) (node (node (lf 103914654638229) (lf 126455917625396) (lf 103914654638229) (lf 103914654638229)) (lf 136902151184565) (lf 6376104027) (lf 3293463)) (node (node (lf 29140078370853) (lf 15772450916) (lf 29140078370853) (lf 29140078370853)) (lf 4362592287) (lf 13134604253569890156580) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 35738356260897) (lf 16175128745)) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 13356277897) (lf 1657386792662171696)) (node (node (lf 118208171532423) (lf 12886237248) (lf 118208171532423) (lf 118208171532423)) (lf 12148170899) (lf 14027432081) (lf 140754468946156)) (node (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 12839492374438441746460) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 106115557105825) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 125353990062096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 1925339) (lf 811091)) (node (node (lf 1261025489326342152) (lf 1925283) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 846777897163571348) (lf 14698569875) (lf 141304224555201)) (node (node (lf 35736342732817) (lf 15436636262) (lf 35736342732817) (lf 35736342732817)) (lf 95509714830349899919622172) (lf 123710025162911) (lf 3227955))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 680003) (lf 110016824881924623630434348)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 1062963875027648652) (lf 8121131061)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 9076653869361651925158) (lf 1108007568553951430) (lf 3326211)) (node (node (lf 1008894837821505680) (lf 131955757547606) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905906333) (lf 140752589668512) (lf 3350935))) (node (node (node (lf 11342585993) (lf 3424633) (lf 11342585993) (lf 11342585993)) (lf 1053944579064430754) (lf 56630687948871) (lf 7584211023)) (node (node (lf 12147925125) (lf 117658348077086) (lf 12147925125) (lf 12147925125)) (lf 132503030833297) (lf 14966972559) (lf 2056315)) (node (node (lf 846764701413228692) (lf 136351522422836) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120780468) (lf 14967070931) (lf 3473689)) (node (node (lf 55528088969221) (lf 15435915366) (lf 55528088969221) (lf 55528088969221)) (lf 4228309039) (lf 15369543845) (lf 3293511))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260747) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 16107044971) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 1612349146651181126)) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (lf 4094009381) (lf 14430101703) (lf 132507191861423)) (node (node (lf 5838725143) (lf 15771877406) (lf 5838725143) (lf 5838725143)) (lf 8855234388183685070992) (lf 62127843418129) (lf 1007675)) (node (node (lf 86441664234464075638292494) (lf 117659958689846) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 8254873627) (lf 1126021967331868826) (lf 3293467))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (lf 56627600613383) (lf 1441187618913386528) (lf 1974501)) (node (node (lf 113809185431687) (lf 85771570872336) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 647245) (lf 16175177937)) (node (node (lf 963870386419851410) (lf 14362001443) (lf 963870386419851410) (lf 963870386419851410)) (lf 33538661834773) (lf 16174948497) (lf 7449862207)) (node (node (lf 2214846493) (lf 15772155968) (lf 2214846493) (lf 2214846493)) (lf 68723570860061) (lf 6510338079) (lf 3506473))) (node (node (node (lf 4764852231) (lf 3457381) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 141300197695649) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 7315529805) (lf 2023635)) (node (node (lf 10404369013426366930962) (lf 16912449571) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307680295) (lf 14094467220) (lf 1157563659344281792)) (node (node (lf 88521357631633) (lf 16107044931) (lf 88521357631633) (lf 88521357631633)) (lf 139100906021045) (lf 1004422578034032798) (lf 3506485))) (node (node (node (lf 1140924423) (lf 3482023) (lf 1140924423) (lf 1140924423)) (lf 385069) (lf 1859779) (lf 139104127590605)) (node (node (lf 1946329107) (lf 131951865233436) (lf 1946329107) (lf 1946329107)) (lf 62126769446929) (lf 5436465167) (lf 16712130775)) (node (node (lf 51131384569869) (lf 100067638165556) (lf 51131384569869) (lf 51131384569869)) (lf 106115288719541) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 417827) (lf 15033262176) (lf 417827) (lf 417827)) (lf 35738356244511) (lf 6913040483) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 16912449643) (lf 99517413499013) (lf 99517413499013)) (lf 105015911309471) (lf 13208364209366475784230)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 15503777927) (lf 1080995317913600174)) (node (node (lf 47832446984211) (lf 11274616867) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 12396716465226540220432) (lf 1135045110511911098)) (node (node (lf 122606352326807) (lf 12214689846) (lf 122606352326807) (lf 122606352326807)) (lf 16845873339) (lf 53332555702301) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 106115691389105) (lf 1876137)) (node (node (lf 113811198697607) (lf 92368640737296) (lf 113811198697607) (lf 113811198697607)) (lf 3154436111) (lf 1695949) (lf 1007733)) (node (node (lf 2214780937) (lf 15301640227) (lf 2214780937) (lf 2214780937)) (lf 11363716799950764785684) (lf 5839151123) (lf 210014103650366)) (node (node (lf 4362346527) (lf 14362001475) (lf 4362346527) (lf 4362346527)) (lf 35738221912093) (lf 6376054863) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3424615) (lf 9597689991) (lf 9597689991)) (lf 26940786663433) (lf 9445602264933595545760) (lf 68727060930661)) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 1396146124410372118) (lf 5839151175) (lf 3162371)) (node (node (lf 123705863954577) (lf 16912449603) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472885) (lf 6510338129) (lf 3424567))) (node (node (node (lf 2751602697) (lf 3424627) (lf 2751602697) (lf 2751602697)) (lf 1532077) (lf 15369609413) (lf 9298240007368016167084)) (node (node (lf 3556941829) (lf 10940039198) (lf 3556941829) (lf 3556941829)) (lf 106114751783057) (lf 7449862223) (lf 16577650871)) (node (node (lf 103914654638235) (lf 117659824472116) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184567) (lf 991329) (lf 3326223)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 4362592311) (lf 13134604257418382426180) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 138555109113976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 860289795624386718) (lf 1892581)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 127008023044231) (lf 62129856716849)) (node (node (lf 118208171532435) (lf 12214255651) (lf 118208171532435) (lf 118208171532435)) (lf 92484965266054652776169490) (lf 132506252353743) (lf 14020088513050675347516)) (node (node (lf 122606218043535) (lf 138550679928886) (lf 122606218043535) (lf 122606218043535)) (lf 16845856923) (lf 12839366271999406604316) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 106115557171377) (lf 2039977)) (node (node (lf 927837191354310790) (lf 13087408144) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449468943) (lf 1794255) (lf 1007715)) (node (node (lf 270357) (lf 876579) (lf 270357) (lf 270357)) (lf 101716973625493) (lf 1728659) (lf 141304224751809)) (node (node (lf 2214830097) (lf 15301640259) (lf 2214830097) (lf 2214830097)) (lf 68723570810909) (lf 123710025195735) (lf 3391789))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (lf 1333091880732508168) (lf 1597507) (lf 68727060930605)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 981871590655615122) (lf 123156577386536) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 52232641470535) (lf 3252619)) (node (node (lf 123708011454621) (lf 126458199326806) (lf 123708011454621) (lf 123708011454621)) (lf 103915996946589) (lf 123710025113761) (lf 3178813))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 15369609413) (lf 7584211047)) (node (node (lf 99516339626117) (lf 105563719991326) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 14027448463) (lf 141303956299961)) (node (node (lf 103914386137229) (lf 12080472116) (lf 103914386137229) (lf 103914386137229)) (lf 136901614280873) (lf 6241869907) (lf 3375385)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 4228341815) (lf 13134604257418382180388) (lf 3162439)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 11806208975238779502624) (lf 2040039)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 1712325) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 548899) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 132506252353741) (lf 1153060609606910140)) (node (node (lf 8191210140627843104910) (lf 123158187999296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738222026781) (lf 1826911) (lf 3375401))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 141300197728433) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 126453501706256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702671) (lf 1053962173398220994) (lf 811059)) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 14161584277) (lf 141303956250849)) (node (node (lf 53330676293661) (lf 876611) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 123710025097375) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 811075) (lf 110016824868412175078228012)) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 1695823) (lf 8389566565)) (node (node (lf 33537051025429) (lf 15771959336) (lf 33537051025429) (lf 33537051025429)) (lf 9076653869361651925142) (lf 999917328870719638) (lf 3350935)) (node (node (lf 1008911880453079196) (lf 136353804124246) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (lf 1417261) (lf 47834057990151) (lf 7584210991)) (node (node (lf 810733704834072708) (lf 123155906297886) (lf 810733704834072708) (lf 810733704834072708)) (lf 132504104607913) (lf 8781650092566125265038) (lf 1024123)) (node (node (lf 846764701413228684) (lf 138550545711156) (lf 846764701413228684) (lf 846764701413228684)) (lf 1116998273120780456) (lf 16846151899) (lf 3490073)) (node (node (lf 55528894341157) (lf 15772467302) (lf 55528894341157) (lf 55528894341157)) (lf 4228309023) (lf 130307497435301) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28660d583ed0845 0xd8a50dc39b0e45 0xd0a1adc35b0d92 0xd8e07b820f07ae) (w 0x1cb250ec31906bd 0x28861ff8a1f8dfe 0x13fa511c6b90e59 0x56c2df81a100be)) (q (w 0x289613a82bd0582 0x2184421c88f1085 0x28a626c8096944f 0x1f2a515c89b1029) (w 0x28be3bb8a2d9136 0x2232518c5a71441 0x87c1a54a33911e 0x1ebc102826907fa))) (q (q (w 0x1d543a887570f2a 0x1caa3a7c0070e9e 0x29c06347518cee 0x55251ac4bf0132) (w 0xd3251bc16d01ae 0x28ee3968a398d76 0x1d8c3b2889f0fa6 0x150a3b2c819103a)) (q (w 0x28fe38e8a3d8d9a 0x444520c30d0699 0x291644d88989487 0x1c643968a479116) (w 0x1592524c6ff0b62 0x121c2afc55f0d8e 0x11d42a245658b76 0x1b34526c0fd1497)))) (q (q (q (w 0x29465198860949f 0xcba529c69b0e2a 0x1acc1d58a5581da 0x226439746b38d82) (w 0x1cd44cf4a578ed2 0x1d0c4d64a598e6e 0x243252cca5913de 0x296e4f789ad03a2)) (q (w 0x101e203840d04f9 0x21e252ec5e70c0d 0x1f7a52fc8991136 0x26aa52bc41f14ae) (w 0x29864f6890b03a2 0x1e263e1887f0f11 0x200a531c88f0fc1 0x148c2ec4a659112))) (q (q (w 0x1da443586c294cf 0x268c30f89aa90d7 0x1da444c872c94d3 0x21fc3e14a6b8fbe) (w 0x29b624680628f87 0x1ca2537ca2d0f7d 0x20ea538c7691132 0x298c3e0483b907a)) (q (w 0x1d843e0833094e7 0x29de245856294eb 0xcc253cc6ff0e51 0x11b42a04a7b803e) (w 0x29fe3f0842694fb 0x1cb2540c48d0abd 0x2a1637f8a8387de 0x1092543c89b0fbd))))) (q (q (q (q (w 0x22643b48a898fbe 0x2a3644d888a9517 0xcf2547ca2d0fbd 0xbd413e4a918d92) (w 0xacc157834a9527 0x2a5623685488567 0xd2a54bc3ef0849 0x148c2f14a998f96)) (q (w 0x2a7618683309537 0xcae19986b50655 0x212c199c89b10bd 0x1caa550c6a1153f) (w 0x19843924aa38d76 0x1d6e3ad8774954b 0x21823bac6af0e59 0x20d44044aa7911e))) (q (q (w 0x2aa613484ad0f66 0x1bea555c6e70df5 0xc7419e4aad8dd2 0x6a558c0f5155f) (w 0xf3c3904ab3891a 0x9a43af87b4956b 0x1f04447887a8f6b 0x2ae62998542956f)) (q (w 0x1c8255dc6bf0be9 0x1c3413e4abd87b6 0x2b0633b872e957f 0x21f43b187e3152d) (w 0x2b0e147827c8ec7 0x6a562c88f0f81 0x1c924e6c945139a 0x20f43e34ac78cc6)))) (q (q (q (w 0x2b2e24685629593 0x11b4566c0f30a91 0x2b461ed833c959f 0x2262569c23306b5) (w 0x2a2c3974ad5950e 0x2b66539842695af 0x1bfc327867714a5 0x2ace2318ab295b7)) (q (w 0x21f256ec64d0e49 0x2b863f18adf90fe 0x2b962128ae38de6 0x157a573c5b71501) (w 0x226c4254ae98b7a 0x1cb2576c84115d7 0x1b541b04aef8e0a 0x1aec3964af18d8e))) (q (q (w 0x2bd6385858695e7 0x22623d9c7b304d1 0x2bde39583338666 0x2be639686bb0661) (w 0x1f3257dca8b0ea1 0xc343e0834d0ec2 0x6a57ec6dd153a 0xd8247dc8ef11f6)) (q (w 0x7bc48c8aff8dde 0xc645684b0183da 0x2c0e547842295a3 0xcbc3e1c7c31121) (w 0x3b42c883b70e32 0x21fc4484b058dc2 0xcac3e18718960f 0xb8c56c832a9613)))))) (q (q (q (q (q (w 0xfbc2114ad983f6 0x1f043b087e11617 0x1c62586c30d065e 0x1bfc38c4b0f8b22) (w 0x2c4e37f87169623 0x9dc13a857f0e1d 0x2c5e1f7834a962b 0x108a58cc7690f96)) (q (w 0x298c4464b1b8fbe 0x1e8258ec42314c7 0x1f8a58fc7c1111e 0x207a590c7a310fe) (w 0x2c8e3ea85590ece 0x2c6654b8b190fbd 0x21662568a6510b1 0x2062592c1f304a5))) (q (q (w 0xfd4212481990fe 0x21fc3e74b27836a 0xd2c594c89f0f9f 0x21dc3aa4b2b8e5a) (w 0x9f2596c0070f5e 0x21fc3d14b2f87b2 0x2cba598c8630f47 0x2cbe19e83c7878e)) (q (w 0x1c5a599c30d0659 0x1adc2f84b35911a 0x2ce618c833e966f 0x161a54cc7691531) (w 0x1afc1a54b3b829a 0x2cfe186834a967b 0xf261e483dd04f9 0x104a1eec1fb0be9)))) (q (q (q (w 0x2d060d0819b0722 0x38a3aec75f0eb9 0xa5c13e475f863a 0x287419f833d081e) (w 0x20f440e4b438632 0x2abe0788aae903b 0x94a5a2c6fd0e59 0xc7c13e4b4783f6)) (q (w 0x2d2e07b8ad09693 0x2cfa5a6c6ff0e29 0x1c2c36b4b4f87de 0x2d4e202844e96a3) (w 0x2d564c5864f1325 0x108a5abcb1d0e31 0x2d6e1978b5994e6 0x109c5aeca630e2d))) (q (q (w 0x1c5a5afc3ad0dc2 0x1d8459a4b618cae 0x2d8e34a8716966b 0x2d7a3c0c7670f01) (w 0x32a5b2c2e30c9e 0x1d5400340b7816e 0xaec22647558eae 0x52c0ce47578586)) (q (w 0x2da6265871496cf 0xd7a5b5c2cd0849 0x2d260f6823d1692 0x1ea25b6c3190675) (w 0x1d9c3ea47a98ece 0x1f225b8c34b16df 0x2cb413447678ece 0x2dce1088b6c965b))))) (q (q (q (q (w 0x9a259cc36b1671 0x1adc2f747af8f5e 0x201640284ac96eb 0x9f25bbc3bf04f9) (w 0x21921e2c3d7078a 0xb8c5a3486590ce 0x2dee01b833c96f3 0x2a0a5bec2970679)) (q (w 0xdac5b64b7f8d76 0x2e0e1b58a1c9703 0x23525c2c10506a1 0x2c5a5c3c1c50376) (w 0xffc5c24b8995e6 0x1e9643387a49717 0x2c425c6c06f1171 0x1f845c7c761111a))) (q (q (w 0x21fc3bd4b0b9616 0x2e461f683508ef7 0x2e4e4ce836f130d 0x20525cac10711e9) (w 0xc341a74815950e 0x90c18c8b2e950f 0x1f2c1a74b2f83da 0x5240be47698ed2)) (q (w 0x2e6604680c8972f 0x223419786bb0e31 0xcba3b0c7610f82 0x3223e0c77f1592) (w 0x11e42a442fd85fa 0x14dc19086d69593 0x2e760a480e29737 0x226c3cf4b9f81e6)))) (q (q (q (w 0x5f23e5c7cb1743 0x2d641964ba3829a 0x2e96327871496b3 0x1b5a5d3c5330ac1) (w 0x1c5a1cac397072a 0x20c21cbc657076a 0x2d2418c4ad14ca 0xb8421340b5858a)) (q (w 0x2dde1e58b7694cb 0x1a725d4c29707c1 0xb445d5c7290666 0x2a3c1a84bad8cfe) (w 0x16f42ed4a8f884a 0x2ec62348548975f 0x109a5d9c5330a89 0x21025dac3b30372))) (q (q (w 0xfd43964bb79136 0x1afc2f84bb98b62 0x21145dec3311777 0x22443f5887f0f92) (w 0x2bdc34e47c9912e 0x5c009812495ef 0x113c1778b76977f 0xa3c19d4bc188a6)) (q (w 0x2f0e14a871f0d9e 0x2aa25e2c6770e51 0x22625e3c143028a 0xccc3504899976e) (w 0x12942918638976f 0x2f2e43f889e9793 0xc125e6c7430df5 0x2f3e15e841504de))))))) (q (q (q (q (q (q (w 0x2f46135826f0829 0x2e00580090249 0xcf418e8319024d 0x2efc10c8217052e) (w 0x1d0c55542198016 0x2f4e5838844977f 0x16ec2ae4bd58e2e 0xc645bd8b8097af)) (q (w 0x14e42db855c96f7 0x2f6e29d856297b3 0x27325eec6ef0232 0x1adc38a4bdf8232) (w 0x2dda5f1c5ef17c3 0x9f25f2c3cf1422 0x212a1e0c3c107a2 0x182438b8a8d951a))) (q (q (w 0x1fba5f3c5e70c9e 0x1b7c5f347ef9112 0xc6c10b833a97cf 0x1841b04be984de) (w 0xdc4e64beb80be 0xc6419e8b6d01aa 0x1a043418aa897db 0x1a7443f886297df)) (q (w 0xb0c1234863909e 0x2fc636a8af106be 0xfdc1fe85a91551 0x1ca427184c70cae) (w 0x227c350869d0e56 0x213c44d887f10be 0x1bfc112860d1096 0x218c3044bf38cee)))) (q (q (q (w 0x2f9a5fac64f10c7 0x2fd25f3c6ff0cee 0x28825fac5e70cee 0x1b042ac4bf78b62) (w 0x2fe63e8881b06a6 0x1f4439886bb06a5 0x214443f8867113e 0x289c34e4bfb909e)) (q (w 0x2ffe33b860697fb 0x114c22a84090781 0x9f41e08b529803 0x2d4e60082fb05e2) (w 0x181a601c6770d39 0x16c45fc4c058d6e 0xd4a5fcc3ff0222 0x18243f586bf0faa))) (q (q (w 0x16c45fb8bfb114a 0x178a1a9c3ff0222 0x2fec30447d58a36 0x211643f884497f7) (w 0x213a603c6311411 0x167c2f04bcb9796 0xce619c86009813 0x113c22a82fb080d)) (q (w 0x214643388509817 0x1772606c5bd0bc1 0x2e844254c0f8b6e 0x27404f8b2c9097) (w 0x6240c581430282 0x193c38b409d8352 0x27842d8890c813f 0x211e43388468353))))) (q (q (q (q (w 0xcfc19e83891751 0x2ea615d84529743 0x30461e58b77080e 0x113c22a82f9080d) (w 0xbbc05482ca9827 0xf2c5bb8c11080e 0x4041af4c119826 0xbec13e4c1587c6)) (q (w 0x113c22a84050812 0x306611e835c982f 0x183243ecb0710f9 0x1c82583c7290aa2) (w 0x101413e4c1b8e7a 0xe660a58398983b 0x5f260fc4690be9 0x1741214c218296))) (q (q (w 0x28421abc2c306ae 0xaf45614c238e3e 0xcf41a1831b1587 0x29443514c2588aa) (w 0x1b4c19f4c278e2a 0x30ae37586109853 0x1a616c4d30bc5 0x894501475d8eba)) (q (w 0x30c62db855e985f 0x113a613c6ff184d 0x2dda619c39b07c6 0x2ea41ae4c3585e2) (w 0x10245bb4ba98812 0xd4a61bc45508a6 0x149406543538cee 0x30ee05481a09873)))) (q (q (q (w 0x105261ec0a30195 0xfd45244c3f8712 0x310613a83e09493 0x1782621c213067d) (w 0xb0c1b04c458a02 0x295a623c319143a 0x179c3044a578cee 0x312e3768c189893)) (q (w 0x30fa626c6ed1439 0xcfa61fca1d188e 0x20742ac4b7d96fa 0xb8c52b4c4f9146) (w 0x314e362872098a3 0xfd452b4c558df6 0xf8c1ad4c578b62 0x2a9c34e4c59843a))) (q (q (w 0xb84461488d911a 0x1fac3f44aa785c6 0x316e01981808fd3 0x1c8a62ec5e70c15) (w 0xc1262fc64d0dfa 0x2d0c61f4c61851e 0x318e18c833d188e 0xcfc2a28473042d)) (q (w 0x319e3a18aac98cb 0x31a646382e51429 0x31ae02980590185 0x49a636c0db0dad) (w 0x114a093c1290022 0xd72094c1d1080e 0x2f2c3974c6f80ba 0x213e43f884e98e3)))))) (q (q (q (q (q (w 0x31ce1e983c304f9 0x26a263ac67d178d 0x1fac3c94c7785ca 0x31e62fc871c8f27) (w 0x234a63dc6ff1771 0x238263ec9970766 0x109263fca050766 0xfd45454c818fd2)) (q (w 0x30d460b4a8b98f6 0xbec22a4c17986e 0x191438f4c358796 0x113c19e8c250d9e) (w 0x16c450f4c25879e 0xcc14c82169907 0x28a601a8a28990b 0xd5a05ac0590169))) (q (q (w 0x7ac642435783da 0x9160f68244990b 0x1a2a387c64b0e1d 0x118c24c468b8c8e) (w 0x1a36323868c8933 0x90a2f4c4670bd1 0x7b4123424383da 0x1a3e323868e848f)) (q (w 0x19ca338c6450ce1 0x191433746738c8a 0x85e0f582168cdf 0x86a10ac1eb0429) (w 0x1ba45c1421b83d6 0x2b0e0f58ac29707 0x197232fc63d0cbd 0x794116465d8c7a)))) (q (q (q (w 0x8c60f28230845b 0xc5a117c1e5045d 0x116c241431783ce 0x121622d84848907) (w 0x11aa101c1e30405 0x18fc342446b88b2 0x8160f182048d0b 0x2dea54ec6dd1539)) (q (w 0xdd46334b7b86d6 0x2f0e1ec8bc298cf 0x1f225a4c6ed1691 0x9e45f447c98dc6) (w 0x304e0e68c1297d3 0x2fba5f8c6c717e1 0x7346084bef8c7e 0x289615f8a249823))) (q (q (w 0x28d25a1cc471685 0x78c3a74a35802a 0x1d663ac80068e9f 0x9a2003c753000d) (w 0x1eb413447538f56 0x9a63d882688f57 0xae2146c7b70519 0x1ef418b42b98f72)) (q (w 0x1eb640084ac862f 0x12b23d8c8030959 0x202425647b7900e 0x12b640584ac8f73) (w 0x133a3dec80d099d 0x209c2bd44cf901e 0x200643686c28af7 0x1b0a401c86f0d85))))) (q (q (q (q (w 0x21cc361480790ea 0x1b0e43886c29013 0xa323c6c89b0f19 0x223c3de428d911e) (w 0x15ee447857a8f7b 0x1dc2400c88f1001 0x219c15c477190ce 0x200e43f88028573)) (q (w 0x1e423bfc83d0efd 0x20f42674791907a 0x1e2e3f5878a899f 0x1fda3b9c7eb0ee5) (w 0x221c3a947eb910e 0x1eb644387ac8ea7 0x1a3fbc8891055 0x22243d540079112))) (q (q (w 0x1ec644487b08f57 0x1e723cbc8770f2d 0x21dc3f8479d90ee 0x1fee43b87fa8fe3) (w 0xc5a405c8771045 0x216c134431790ee 0x1ede42d87b684d3 0x1e1a3b6c8350ed9)) (q (w 0x20d43f94787906a 0x1ff641a87fc8fe7 0x2092406c8351025 0x20d4417480f906a) (w 0x1d6641a87589027 0x1dba3dcc8350f71 0x271400d476f8fba 0x12d625a801a8fbb)))) (q (q (q (w 0x6a232c4650035 0x248400d446188c2 0x20964e1801a9047 0x6a22bc4570035) (w 0x119c00d446388c6 0x12ee25d801a88cf 0x6a413c9530035 0x266c00d482b9372)) (q (w 0x20d64e8801a905f 0x6a41ec9c90035 0x261400d485b9362 0x21b64de801a90cf) (w 0x6a437c9b50035 0x22dc00d487192da 0x6e46c801a90e7 0x12fa00cc019097d))) (q (q (w 0x3c25f4875924a 0x5600a84be801f 0x1f7225fc93d10e9 0x7c42f447dd927a) (w 0x208e0f088228bd3 0x115a412c93b1049 0x7c423344579246 0x209e488882688cf)) (q (w 0x20ba415c9311055 0x252441a482f923a 0x20f64a0883c906b 0x219a42dc92910b5) (w 0x24d443648679232 0x21be496886e90db 0x21ca438c91510e1 0x233400d4873915a)))))))) (q (q (q (q (q (q (q (w 0x21d65a4835a8037 0x28d243bc0111449 0x7ec5de487f8012 0x22263268600910f) (w 0x17da447cae3084d 0x2aec196489b83f6 0xfd457248ad83f6 0x14dc23a8464916f)) (q (w 0x23aa46cc5430a92 0x2cb2490c3ab075a 0x85a492c311061e 0x254e19f8b7d005a) (w 0x1b8c56288431159 0x5400c89cc915b 0x17c24b6ca0d001e 0x109c35b87e11086))) (q (q (w 0x1b8c0fd864f16ca 0x21145dd832c930b 0x1c5c44b88910ece 0x266e37081fb0c9e) (w 0xd3204fc6df013d 0x26d645289b196de 0x44418683ff17ee 0x19c414f87209373)) (q (w 0x152426b86cd137b 0x1c524e1ca3f0a86 0x28cc0c4809f02c2 0x2fdc452889d0f26) (w 0x193c37f85b107fe 0x27261ff8a42938b 0xc343798ab7065d 0x2896234854493a3)))) (q (q (q (w 0x223a51acae10845 0x28d43794ab78756 0x25d255dc3f5146b 0x2b92570c97b0cee) (w 0x2b8c50c4ae585ce 0x2d96105833e9693 0x2eee578823508c9 0x27ea4dec9bd0e39)) (q (w 0x25ca5dec6d90db6 0x26f25fbc6db0dba 0x2712643c54109ae 0x2cc435149c58dbe) (w 0x1bc28482591663 0x28c408289b49913 0x32244628c131216 0x115422782cd07c6))) (q (q (w 0x266c1cd83ad1356 0xc340fd8a0d0dfe 0xb9464449b58c9e 0x1f1442385f09913) (w 0x1b8c4cd832d0d6e 0x1c92645c64f03f6 0x2b141968c8d8736 0x322412c864d0f42)) (q (w 0x323e186806f05ca 0x13c405087550ed5 0x3a40778223043e 0xcc45a3818b0e5e) (w 0x2b143d28791113e 0x1f343e887d30f9e 0x6c408285a7069a 0x304c16683e31216))))) (q (q (q (q (w 0x28344a18455089e 0x323c462830d1396 0x1b8c0fd89b5142e 0x3246082890a8ed7) (w 0x28b41f1840d069a 0xcb417787bf08a6 0x28343b5839b18e6 0x285c64788c5061a)) (q (w 0x1dae37181fb136a 0xd34198812b04b1 0x1f8c5168ac50f46 0xfbc21287df0fc2) (w 0x1dac4d581c505c6 0x1dae18681fb0dc6 0x113c17782f91839 0xeb44d589b588aa))) (q (q (w 0x32244cd88c50736 0x7ec506864f0dfe 0xcb41858ba8983b 0x2b14392839b18e6) (w 0x322412c864d0f42 0x2ea6506806f05ca 0xbbc647c40908a5 0x2314649c9b518e6)) (q (w 0x109a5d4ca0d1752 0x19343d287e5191a 0x7140378c8904b2 0x14740664c9585c6) (w 0x2f443928671011e 0x1c825e7c183179e 0x47c1b08c978d9e 0x8740328bcf1216)))) (q (q (q (w 0x1f8c3d18b4704b2 0x71437783e3084a 0x7ec64a88c505c6 0xe6c4b18a1313f2) (w 0x2f3e4d583ab11d2 0x2d1c10e8c9706b9 0xfd421287e30f46 0xd7a64cc2e3038a)) (q (w 0x3264485811f192e 0x1bbc4fc839b179e 0x2f3e4b18a131356 0x22b464bc5331449) (w 0x2b6421380e50fc2 0x26ac0e282e3179e 0x1b8c60e8a171752 0x1dac4ca86ef03f6))) (q (q (w 0x1dae4b189f91426 0x261617183ad1309 0x266e4cd86bb1915 0xd823b5c76b12f9) (w 0x2ea6377812118d6 0x8742128b2104a5 0x2fb450e836107c6 0x85c4628bc31752)) (q (w 0x7cc6428037192a 0x1bbc18c8b6d067a 0x2ea64b182e3038a 0x1bf430886750e55) (w 0x122c3908bcf8d96 0x8741128a030dd6 0x1e8c3ef8a4504a6 0x7141f784250fc6)))))) (q (q (q (q (q (w 0x2a0a60eca1305c6 0x1a8c2e787af0e0e 0x87c081864d0eaa 0x2c641a6871f0446) (w 0x7f419d830b0d9e 0x219460e81f303ee 0x1f7c3f28a2d148a 0x2ea44ca83ef084a)) (q (w 0x27e44e58a0b1286 0x284c4b182e3038a 0x3214018833e9753 0xaf416389cd0186) (w 0x311c1ae81190242 0xd32018c6ef0632 0xafc0624c1d8616 0x26f426d851d019a))) (q (q (w 0x1bac2458bcf0e3a 0x26541f782251406 0x231410e80650062 0x291464a825304b2) (w 0x109c3f187a30fbe 0x27b40e28ba90736 0xc64b18a1305c6 0x2c6418983151659)) (q (w 0x273215fc24d00d2 0xcfc08c812101fa 0x322e3778319188e 0x4f464ac1010ac5) (w 0x18443688c2901ca 0x1c74326869d0cea 0x280c24586eb179e 0xafc12b821d044a)))) (q (q (q (w 0x7f4645899507de 0x219401881f303ee 0x1f94522877b0f46 0x109c15187df0fc6) (w 0x250c5d4839b078e 0x27e44e58a0d1416 0x284c4b182e3038a 0xdc19d403193da)) (q (w 0x2ea65f4831b057f 0x113c5e182bd04fa 0x26ac1e78c2508aa 0x11aa018ca0d0062) (w 0x2f0e3d681fd0fda 0x163428185f10bde 0x1c6c35186b70e02 0x210c5198865013e))) (q (q (w 0x1b7c21387e10fca 0x6025f4c2e30c9e 0x309607d8343190a 0x210c5198be10be1) (w 0x30944744be18dbe 0x2fa41cd83b3184b 0x258c4e58a0b038a 0x122c3084c2993f2)) (q (w 0x280c16482c30dd6 0x23142f285e71782 0x17965068c890be2 0x2f1c064808102d5) (w 0x2f04177890b058e 0x141433a88c51822 0x1a7428085090a06 0x283450589430d46))))) (q (q (q (q (w 0xd42040c2a31396 0x26541f1840d1922 0xb341258c3708a6 0x21942f281f70102) (w 0x224c5b7878b108a 0x164438d88971122 0xf345bb88e90376 0x193c36f8a0d0736)) (q (w 0x242c51889948103 0x19d44628c11136a 0x2194351869d0a12 0x28344458893148a) (w 0x30920b5c455059a 0x2040b58b4d0b22 0x1b7c3278c291356 0x27e44f68031142e))) (q (q (w 0x27b43b589631426 0xa6c338403193be 0x5ae0e28be88103 0x1c943908295157d) (w 0x8841138b2c858f 0xdc14d82168bcb 0x1c84367833b067a 0x2ea419e429b8e4a)) (q (w 0xbbc13e471b8636 0x40c3aa476b85f2 0x19dc11286088f17 0x1a3c30849b58bce) (w 0x2afe05480ab0916 0x12b25d4c5a115dd 0x1ca2608c5030a0a 0x1b3c3914c258e0a)))) (q (q (q (w 0x23c1a086711853 0x30de0c08c85011a 0x3092645c6cd0ac5 0x309634b8c110b42) (w 0x304439587070f69 0x3122648cba90d2e 0xb8c2134c99844a 0x18f431f869c9937)) (q (w 0x7940f18252993b 0x170429c8b3a993f 0x45c0714ca18e16 0x52418e8ca38a76) (w 0x1dac4624ca581e2 0x1daa653c945141a 0x2fb2654c4450e36 0xc641b3835f0242))) (q (q (w 0x1b4034875c97db 0xc4c081834c9957 0x88c10f87b50eba 0x96412b81fd03ee) (w 0x32be18a834c995b 0x32ac6564cb18206 0x102c1af4cab9962 0x1bbc18c8367023e)) (q (w 0x32ce4ca890b195b 0x1c8265ac36716d9 0xa845144cb78e1a 0x1c8c0c08547186e) (w 0x45c2334c3781f6 0x12942b18475023a 0x14cc36b85e90916 0x60464283409973))))))) (q (q (q (q (q (q (w 0x1b3c61b4cbb81f6 0xa3c10b4c379976 0x32f626c80989977 0x32fe37e859f0e59) (w 0x1cba660c2250c15 0x115a661c3ff0b4e 0x1292662c0f501fa 0x30dc4744cc78912)) (q (w 0x32aa664c1a50376 0x28ea655cb6f0f52 0x15742b1859f0202 0x333607d85429997) (w 0x25b2667c5c312d9 0x1584668c5c30b82 0x14cc53e86ef023e 0x3356073875899a7))) (q (q (w 0x88c1a487b3027a 0x96412b81fd03ee 0x280a1a4c7a90f02 0x87411280cb157e) (w 0x1b4c18d834f194e 0x7345068cb90616 0x228439441cd918a 0x26d41a788510d76)) (q (w 0x333a369c677044a 0x122c0e6855d0e16 0x4cc3698a030dd6 0xfdc4d5834900ca) (w 0x250c34883ef07fa 0x23a44fc89cb1416 0x2dbc2998a7d199a 0xd263758a02839b)))) (q (q (q (w 0x170c427855d136a 0x2ea44b6889f090e 0x7346558c110ae6 0x27e44e58a0b1286) (w 0x1424280853314fa 0x51460841cd8b9e 0x4141ff81891956 0x250c3c981cd1216)) (q (w 0x23a44fc89cb1416 0x7362e78533199a 0x1c1c3da81f70be1 0x19fc60886af0d6e) (w 0x330c5d4872d0d26 0x1574668890b07fe 0x26d450186eb0916 0x7344248855114a))) (q (q (w 0x272c50589430b9e 0x7362998a7d13f2 0x123408b8a4d08c5 0x33444a2855d0ac2) (w 0x26d2349c53314fa 0x31d2369c6771542 0x1a8c35086530ca2 0x62410f88a110ca)) (q (w 0x2dbc3c98b8b1996 0x15742cf85630202 0x317c3964aa187fe 0x2a8443488a50d46) (w 0x1574485859f07fe 0x280c375848b0d26 0x282c4a181cd0da6 0x1a4466489f91396))))) (q (q (q (q (w 0x14cc66688e90492 0xfd45f689aa839b 0xd82550c6ef07c6 0x94c4e6821d0242) (w 0xcf40f9803701ea 0x10944d5836716da 0xc6437787e90f52 0x2fb62f38bfe957f)) (q (w 0x317e23d848b1406 0x158c0908a4d1399 0x2afc42a8c5f17ba 0x1bbc669890b1542) (w 0x33244fc81cd132a 0x1a442b789df0a66 0x6441741cd8492 0x332a550c00f002a))) (q (q (w 0xd261f789b50692 0xc44e683351495 0x2f742b181df0242 0xd244ca86ef19a6) (w 0x2914299874d18be 0x109c3ef8a2d15d6 0x25144fc89df1356 0xf3c1ed8b870ade)) (q (w 0x9242e481cd0736 0x1aec1a540318d22 0x22403c80cc839b 0xd260398c3c83bf) (w 0x30a55fc3670895 0xd7a5c3c0a3011a 0x102c55f4c3d86ce 0x31d61fc872c957f)))) (q (q (q (w 0x78c0f485f1125d 0x1e2e084878a9957 0x1ed265cc48b11c1 0x30966128c9107ee) (w 0x158a648c1050699 0x3f44e6812117d6 0xc641b3833d01ea 0x333e29983cf0dde)) (q (w 0x2734540c11d1501 0x15042a1847501ea 0x74c61b4cd78a66 0x1bac31c4c37879e) (w 0x13c45e346938d26 0x227c0c581891986 0xffc3e987cf0f22 0x29143bb47cf8b4e))) (q (q (w 0x93c35d813d0e5a 0x3943e78b8b069a 0xffc082858f0a86 0x1e4c0c4458f8b4e) (w 0x2f1c66cc8a50f9f 0xffc2818505184a 0x291451d4cdb8b4e 0x20fe41f883716de)) (q (w 0x169c2c78cdb0ba6 0x1a4c485810507fe 0x282c4a182db05a2 0x26541e78cc91396) (w 0x14cc61b88e9199e 0x26ac17288c513be 0x924348803105c6 0x193c2f740318ade)))))) (q (q (q (q (q (w 0x117c4db89cf0d27 0x1bfc04f4c3788b2 0xeee3eb83ba9993 0x33323ebc6430e29) (w 0x333446a4ccf8a66 0x4745654cdb8a66 0xe9c38187189597 0x77c1a489cc99bb)) (q (w 0xd2666788e883bf 0x337e2b789df0376 0x20e641c8a331699 0x2d321a4c5910691) (w 0x27e4670c6df0c9e 0x280c375855c99c7 0x14cc65989b518be 0x28942f74c5f93be))) (q (q (w 0x280c4e685e701ea 0x14cc526848b091a 0x167c2d38c5e944b 0x1a5c5228a7898bf) (w 0x222c5758c5f0ba6 0xd244fc8cdf19c6 0xc450b82e31356 0xd2441c856f13be)) (q (w 0x27e436f864f13be 0x1a5e018856f142e 0x20e608b811d1399 0x26545efc12117bd) (w 0x158c41c890b1462 0x1a7433b8a030dd6 0x29144228865144a 0x338444588911126)))) (q (q (q (w 0x193c4ef8533149a 0x15bc50b89f90dbe 0x285c1a486970062 0xc6018856f13be) (w 0xd2615382ab0e55 0xd0c1a0831906fd 0x7140dd8cda8d2f 0x317e2498014944b)) (q (w 0xbae17587530f75 0x32ce375848b0ab9 0x1fd232ec2850cb9 0x9466dc46b0eba) (w 0xd9c19e4cdf88b2 0x1d743ff4ce38632 0x339e32085f099cb 0x1f5a674c6bf0c15))) (q (q (w 0x130c5f147d78c7a 0x12c3054be38cb2 0xaac1528c488097 0x33b6423888099d7) (w 0x12a677c3cf19c5 0x130c235404b8092 0x33ce263865c99e3 0x2db267ac5e70bdd)) (q (w 0x143a67bc367079e 0x17da67cc4ab0952 0x215a67dc4c9099a 0x197631e865d0f6a) (w 0x33f6321863f0e51 0xfa467fc7070e59 0xa9c154818a9a03 0x340e0a381888553))))) (q (q (q (q (w 0x1c5a673c63d19cd 0x108a682c65b0506 0x2dd438b4d0787d2 0x30f618c8c3c9a13) (w 0x108a685c03b08c1 0x952686c3a107ce 0x544154d0f8046 0x962688c00f0032)) (q (w 0x29da689c1fd00da 0x1bbc61e4d158a66 0x346607e88349a2f 0x1df63be87a504ad) (w 0x2f961e7894917c9 0x342a68dc3e30e59 0x47c1b24d0b83d6 0x2a864d38aa09a3b))) (q (q (w 0xd3a68fc7070e55 0x21444404d21820a 0x349610e83649a47 0x1a12693c01908c5) (w 0xe84683485d90ba 0xb3c16b87b29a0f 0x3c00a885a9a53 0x77a695c9db0032)) (q (w 0x2c8412b4d2d838e 0x2f7c2b04d2f884a 0x2df46324d318dde 0x3196526831d01ea) (w 0x1bbc24681210ac5 0x34d607a85429a67 0x14cc5268d33139a 0x34e623684a49a6f)))) (q (q (q (w 0x108a69dc7e90845 0x34fe1cf8d3d94d6 0x2aa26a0c8a50e59 0x1c343914d439a02) (w 0xb3c16b858e9a8b 0x351e6388c988b1f 0x352641c8cd10abd 0xd32617c61b185d)) (q (w 0x2dfe5168a4516fe 0x95a6a5c4250fbe 0x3ec6714d4d9096 0x2f4c2f74d4f879a) (w 0x1b7c32c84c30e2a 0x35461fb834c97a7 0x167c2d38cd71215 0x182a6a9c56f13be))) (q (q (w 0x8942f38c9909d6 0xc541fd8b2c9aab 0x41469083510626 0x94c14285f087f7) (w 0x34841fd86b503ee 0x21345b787a91086 0x34dc4ca43fb90aa 0x32ce2998cb29a6f)) (q (w 0x1ffc0c5876f0141 0x1a0c3e984830f22 0x2fec5c58d550c16 0x280c2f3822507f6) (w 0x335c4858cb307fe 0x272c50589430266 0x277c6a98d3713f2 0x1bc034806d0ade))))))))) (q (q (q (q (q (q (q (q (w 0x355e23d855e8edf 0x33942414d598202 0x6240fe804701a6 0x954305813d0316) (w 0x1e94428877f0f22 0x2fec3e887d30d02 0x280c2f382251716 0x242c65983ff020a)) (q (w 0x277c4e5894319ae 0x277c4fc8d370ede 0x28c2069cd530ade 0x335e5c5876f9652) (w 0x33962998a7d19a1 0x1fe44748141000d 0x1e442418ccd0312 0xfec3e98d550c16))) (q (q (w 0x339448583ff1716 0x186c50185e7044a 0x250c03680690266 0x277c29989cb1416) (w 0x50c0238b2c87f7 0x62c0fe81f701ce 0x954305813d0312 0x1e94428877f0f22)) (q (w 0x2fec3e887d30d06 0x242c1ff81051716 0x29f46668cd111d2 0x186c50185e7044a) (w 0x34c69b853307f6 0x272c50589431aa6 0x15bc50989df13f2 0x149c0ef40d38062)))) (q (q (q (w 0x242c4628ca50606 0x6c40e188e91356 0x34c0d281bb038a 0xc42b789df1426) (w 0x34e58e8b108063 0x2e2a073c70d0e3d 0x1fa45b78425049e 0x9e420a835c83bf)) (q (w 0x85a127c1ed04e6 0xfee1b58b6d16f6 0x149e5c18c3f17a2 0xd2c58ecb6f10a9) (w 0x16441d98b56987f 0x2d765ae842296af 0x32962d285a10f71 0x33962d285a11009))) (q (q (w 0x2e2254cca990f3d 0x32525c4ca2d148a 0x170c5504d3788f6 0x342c2a24aa18b82) (w 0xbec178827c9aa7 0x7bc0f5833a9ab7 0x3ec07e801a9abb 0x23341e68d5c9abf)) (q (w 0x358e1ba86fa9ac3 0x349e243848d1a4d 0x2d5a6b2c5c50ab9 0x2d5e36f86ff07de) (w 0x1eca6b3c2f30191 0x196c273850f101a 0x1c542e983130cb2 0x20ec1a6818b0fae))))) (q (q (q (q (w 0x228c5b787931466 0x79410f88a5113a 0x1b7c37f8cd71442 0x139e1ff81050b4e) (w 0x20f2287c6f90061 0x1f5e5048019002a 0x28b45228cb91995 0x109456b87df0cee)) (q (w 0x234c47383ed05c6 0x14cc2d38ccd11aa 0x28b41a64ccb8dce 0x16442734d698fbe) (w 0x6240af813c89cf 0xffc082879303be 0x350c26185ee82bf 0x330c54184e50d6e))) (q (q (w 0x33cc0af8849114a 0x1ed4406885719f2 0x139c2d3839f1a52 0x118a0efc2d7059e) (w 0x1abc0ef44e781ea 0x163c45285d31506 0x20dc50c842502be 0x169c5bf87df0eee)) (q (w 0x27dc4e38a07127e 0x29320afc3ed020a 0x298c21341df8a66 0x20de245855e8b1f) (w 0x286624385c30ab9 0x158c2c0846d1a4d 0x45c0718545174e 0x77c299831d01ea)))) (q (q (q (w 0x33cc565886699e7 0x24644c8853303be 0x33e607a8d5e9233 0x1ccc41a4d299572) (w 0x108c17183b3107a 0xfbc5bf87df084a 0x167c0808117105e 0x350e373855d0ac6)) (q (w 0x20bc4158b571069 0x2d5c07a8ab896af 0x14cc5658d2903be 0x2d4425f4b578dce) (w 0x2d46233846303de 0x2d5c53e8d5f9a6a 0x28645658d291a86 0x350e373853303be))) (q (q (w 0x351a5bfc3ef16fd 0x332c4644d6b8cee 0x35b632485e89997 0x268c6b7c22519ad) (w 0x24626b8c8f7135a 0x352a6a1c6e71a86 0x8945024d4b87de 0x1f7c5228b89143e)) (q (w 0x31da5c4c3ef084a 0x12d46b24c7785c2 0x93c63284bb08c6 0x77c29983191a66) (w 0xfd42d38ad6849f 0x23d417186771acb 0x93c4c08993131a 0x187c31882490b92)))))) (q (q (q (q (q (w 0x93e01886e70a1e 0x158c5808c6508c5 0x93c6a18acb023e 0x14cc28786e70492) (w 0x2422127c03103be 0xb8c6a5415f82be 0xffc6b5450f82be 0x268447b8a691352)) (q (w 0x167c080850f14d3 0x143e299855d0ac6 0x357a6b5c0f50a89 0x143c6afc487091a) (w 0x1d2c6668a7d1996 0x1b9c31886f10b92 0xd146a181df0a66 0x4046a58a688a1f))) (q (q (w 0x357c2ae85630b3e 0x143c63b874b14fa 0x77c12783451a86 0x18c437885c90a66) (w 0x2c92127c0310dce 0xafc19e450f8f46 0x126c6b58462857f 0x1d2e0ef8533091a)) (q (w 0x17bc38a84c908d5 0x1ea44218a331a26 0x1ecc43488610fe6 0xec41d0869d0442) (w 0x179c5aa86ff17ea 0x1b7c5f482e30cee 0x245c4c9898d132e 0x26044c58983131e)))) (q (q (q (w 0x28546b7890894d3 0x5c0914b259402 0x2e9c2ae805f0e96 0xb8c5c44be98a66) (w 0x2fa42cf8d71164a 0x187c53486e716ae 0x8945fa4a698c62 0x2bee37f8afa96af)) (q (w 0x29a2546ca8d0e29 0x1b9c12786fb06d6 0x246447a4a698062 0x263417186771aca) (w 0x1bec1b589811326 0x1b9c127861f0c62 0x2b2c41e4b898062 0xb840af8cf318ef))) (q (q (w 0x158c2cf81011a96 0x2504473874b0aba 0x57e0ef85331412 0x2b5c08286771205) (w 0x2fa42cf83ef1a96 0x2d42665c15f05c6 0x29f45d3855d022e 0x33ce2998acb1432)) (q (w 0x12fc6a5874b1929 0x2864679859f0b82 0x77c0af82e31996 0x57e2998a7d199a) (w 0x2a845b78b8b11ed 0x8944da855d10aa 0x24744d489a30e96 0x14cc53e815f1342))))) (q (q (q (q (w 0x2a8658e835082bf 0x187c534815f1711 0x93c37d836b0c62 0x20f20afc0310dce) (w 0x264c4a08d3318ca 0x1502127c1df0a66 0x12d2534c5330936 0x15fc2e2870f04f2)) (q (w 0x1b5c5348bdd0aba 0x14cc18c8cad1a66 0x92c34e44b583be 0x21945c4c5f11892) (w 0x2284421884f192b 0x1ca4656c89d113e 0x179c37f88f50b4e 0x246436f864f0cee))) (q (q (w 0x12d44c5898d132e 0x35b412485c9049e 0x12d629d8464849f 0x15fc5bb871b0e1d) (w 0x93a48cc64b162a 0x187c37d87370e82 0xc4373815f06ea 0x2c946328c76849f)) (q (w 0x77c29982491282 0x1b5c5b78c1c962b 0x28841ff8919114a 0x240c5028935020a) (w 0x243248cc59f1ada 0x21441ff88a114f2 0x2c9633b89b51a8e 0x2c944808cd713f5)))) (q (q (q (w 0x2fa42cf8919044a 0x246629983450492 0x1b7c32785911519 0x21b441a89b50dfe) (w 0x29a42b181171056 0x2c5448c8acb1a52 0x1cdc3a0853303be 0x1b9c1ba861f0df6)) (q (w 0x29a6612869a9233 0xc40af8919049d 0xf8c656872a82bf 0x1b7c3278ca90896) (w 0xf3433b85e70dfe 0x2424481890d1152 0x92448088c9120e 0x2b2c694424f9ac2))) (q (q (w 0x187c12786e70a66 0xdd437d87410e6e 0x6ec0d881c3144a 0xc4373815f034a) (w 0xbcc05480c882bf 0x24662088c18849f 0x289607d83c50679 0x86408d8d0b0a91)) (q (w 0x150c59c8c630a6e 0x1f8a10cc36b0dd2 0x10946248a8d909e 0x2e0c1b083e3043a) (w 0x2c561b583190dd2 0x359458a811b11f9 0x3f407a867710b6 0x27744eb82e30432))))))) (q (q (q (q (q (q (w 0x9244c386310c3e 0x275449489db0062 0x8660af899d038a 0x277258ac2e316ad) (w 0x2a342124b258c62 0x275c17183ef136a 0x864318861f13ba 0x2754018899d038a)) (q (w 0x18c4018421982be 0x2d5e08288fc951b 0x2fa62c88d4f11b5 0x275c2f386771711) (w 0x2bac42288650c3e 0x1c5444588911126 0x277432786df0dfe 0x8645f489d5151a))) (q (q (w 0x1bea5c4c03102be 0x2e244f08be98e6e 0xc410c83750dd2 0x22845344b8982be) (w 0x214416882db10be 0x19dc4da8bf515d6 0xc2534c64f044a 0x261c53489d70c3e)) (q (w 0x275454689dd1712 0x57c49389af13b2 0x2a361e78c5494d3 0xdd453489e10e6e) (w 0xc6018815f0432 0x57e299874b0ab9 0xd32534cceb0849 0x120a5c4c10507da)))) (q (q (q (w 0xfb40c54c19809a 0x8a41a54c1d820a 0x8ac1a74c2587d6 0x1ecc3d787590f16) (w 0x1394270860698ab 0x32c01480c898ef 0xb7616e84268053 0x1d22654c23306b9)) (q (w 0x4145c847498b92 0x32b61d687169723 0x85a665c0dd02b5 0x14442f04cf388e6) (w 0x294a6a1c5bf1a53 0x22726a3c6770dfe 0x1bfc5d54d4b9002 0x1cd437d4bab8cee))) (q (q (w 0x271608889c49abf 0x2bda6b0c4f90931 0x1c7257bc64f0dfe 0x21445f64d6f8e72) (w 0x35ce11d835a9ae3 0x2b026bac7330df5 0x33ca6bbc3f50b4e 0x2df410b4cf38076)) (q (w 0xaec0614d79867e 0x14cc2b14d7b8152 0x35fe67985489afb 0x360607e80f5104d) (w 0xc643748c6f1705 0x360e02e824698df 0xd7406a805d104d 0x1b7c3494d8586be))))) (q (q (q (q (w 0xccc34d46938bce 0x362633b8bc51b0f 0x15026c5c5330a81 0x74422a4d8d88e6) (w 0x364615d82469b1f 0x1caa6c9c1610311 0x7646494d959796 0x2dce1eb8b729927)) (q (w 0xd826cbc1211af9 0x17c26ccc21d0236 0x14cc6a94d9b8bce 0x111c2ed4d538232) (w 0x36762dd85110bb2 0xd326cfc4750a81 0xeb44cd4da187de 0x369637f88009b47))) (q (q (w 0x6226d3c7430bb9 0x169c452879307fe 0xfb42124da99462 0x16c43b285589b57) (w 0x150c06b84568ecb 0x1caa6d6c5831b3e 0x2274445842116c6 0xeb4400886b0fc2)) (q (w 0x1bfc22f845d061a 0x16c46274b6387de 0x117422d811118f6 0x36966d2887a989f) (w 0x36be07c84750a91 0x17ba6d8c56f1365 0x1ce45334db399da 0x1bca6dbc5811b6b)))) (q (q (q (w 0x116436d8db39b66 0x14942ed4db988be 0x26da6dec1d51b77 0x14a42ef4dbf9b1a) (w 0x193c6dc4dc18e72 0xfbc4358b1a9b87 0x11742ed81a50dfe 0x2c6e1d6830d08be)) (q (w 0x6825a4c3b31691 0x1f3c40f40b18162 0x36966d286f28f9f 0x176a6e2c59f143d) (w 0x1d926e3c5bb0a22 0x1d96088845d08b6 0x117422d87cf0ab1 0x3c22b47cf8b62))) (q (q (w 0x2e3c43d4dc98032 0x11cc2a24b8f8de6 0x373628c85e09b97 0x1bca6e7c6eb0ac5) (w 0x374e4218dd190f6 0x29da6eac3d50e49 0x116c6604a778dd6 0xf543904dd788be)) (q (w 0x2c62df80b09bb3 0x376e3a28dc3138d 0x377606b80f908ad 0x1caa070c0e10a85) (w 0x21e445086f30d5e 0x19dc3038aeb10a2 0x16f42b086eb1376 0x117c22d856d135e)))))) (q (q (q (q (q (w 0x26c64d8881e9bbf 0x3826f0c56d135d 0x14cc6cf40e181ae 0x115c2b689af1bc7) (w 0x28640ab4de581c2 0x151453e80f9001e 0x26bc23a86e70a66 0x379e22b89c10ad6)) (q (w 0xe340ac8ddd11b1 0x1cd46cf86cd0e42 0x26ca6f4c4571246 0x26ea6f3cde91bce) (w 0x11641ee4de98c3e 0x36b46f343dd88be 0x2af26d6cde51396 0x1d9c4244de78e6a))) (q (q (w 0x37b62b589ae9bd7 0x37326f7c4870ac5 0x1e240b44dcd8b7e 0xdd419e4169865e) (w 0x37c61868c908f13 0x5a2070c0e11b59 0xc3437083b701da 0x331455c8dec82d3)) (q (w 0x16440dd816912d6 0x4fc4e788d71366 0x115c6ee8a4a82d3 0x36b64c180e102d2) (w 0x26cc6d685331bd9 0x4140d88da89b5b 0x5a46d6814911f2 0x3844e7813f1306)))) (q (q (q (w 0x35a421141699366 0x36b617084249b53 0x167c37f8d4b1509 0x1b84186845f08ba) (w 0x37765e586069a97 0x117c22d86770ea2 0x26dc36f8c369be7 0x1bfc6f989bb0c2a)) (q (w 0x37745e24df5939e 0x1bfc22f845b0cee 0x1f3e1ff87ce9bef 0x140416686d3136d) (w 0x1784229862b12a2 0x23e43a181d10c6e 0xf8c1f783ff1332 0x181c42888a10e56))) (q (q (w 0x116c30f89bb0cee 0x1b4e4e786ff08be 0x375c61b86151375 0x2004435884d1082) (w 0x25444b5830d0dc2 0x117c22e837906ea 0x31126fcc9cf0dfe 0x14042ed4c45834a)) (q (w 0x218421286a3034a 0x30dc42488430fd2 0x273c4db86df0c9e 0xfbc6f98de89bf7) (w 0x271c3698df91332 0x273c37f81690c62 0x260c6f289cb01c2 0x37f608685588da7))))) (q (q (q (q (w 0x6bc47c85bd135e 0x20644a882e3084a 0x229444f83770fd2 0xfbc6a58a8512d6) (w 0x117422d8df91332 0x37d240cc59f139e 0xfbc542889d1086 0x2f344cc4d4b939e)) (q (w 0x26ec37288191a96 0x271c369859f1bee 0x5a46f289cb0c62 0x38607089cf1306) (w 0x5a622e845b1bf9 0x23e4369c3ff1be1 0x2dbc0b489af0b7a 0x1b844048807103a))) (q (q (w 0x1bfc22f845d061a 0x2bb46eb48098b3e 0x39455c4819986e 0x157402f8560986f) (w 0x17a41ca815a9a97 0x44315861f1596 0x14cc3738d4b0b02 0x19c21cac0e11382)) (q (w 0x14cc6a545e989ae 0x1e443e94de58dce 0x2e241f681891beb 0x1742b14df7820a) (w 0x17bc513869a9bf3 0x2d8e3708b62944f 0x15226fec1cb0bb9 0x171a51fca3f0bf2)))) (q (q (q (w 0x17742f1858109ea 0x380662789989bff 0x4fc6ff81a50f9d 0x26bc47c81111366) (w 0x1d0c70089ce8f9f 0x26bc47c87cf0e6a 0xfbc6f947cf9366 0x273c4e389990dfe)) (q (w 0x37fe39a873f0e86 0x2a32700c631138d 0x2dbc58b4a8d86ea 0x183c35d8e0390aa) (w 0x117c22d86771be6 0x369a307c3ef044a 0x350c3ea80150b02 0x183c4a84e0583a2))) (q (q (w 0x26643188637138e 0x37fc3e789c11c0a 0xe5430f89bb1366 0x20623e7c98301c2) (w 0x26dc4e389510dbe 0x273c31586310c6e 0x1f3c1ca8dec9033 0xc34370832e872b)) (q (w 0x37b61d5832e8f9f 0x29f26ffc4731765 0x16140ac4e058a66 0x1b343904e078e1a) (w 0x382e2c185429c13 0x38361ca856f1395 0x272a707c1d10bb9 0x317a708c3950ada)))))))) (q (q (q (q (q (q (q (w 0x4742ef856709a6 0x1c342c2815b0b7a 0x1c8400886c50d9a 0x27040eb83d50e4a) (w 0x16f40ab415b8e7a 0x1cf470745678b02 0x5541c687208b0b 0x159c703873d0b0a)) (q (w 0x26da0adc15b0022 0x193400a86671b72 0xe342af87230926 0x381c0ab8159023a) (w 0x16164e080110ace 0x1aec42a8b6f1711 0x26ec33b8df30c0e 0x352c6db86eb138e))) (q (q (w 0x116c0a988f907da 0x160c008856708be 0x54e0ad89990b0a 0x36dc1f78ddf138d) (w 0x56c4cc85850b06 0x440a98155023a 0x1bcc691860682a7 0x1b744dd86770b0b)) (q (w 0x33346a5896b0dd6 0x116c39c89c70a66 0x317e4d789b308be 0x348e36286cd1a95) (w 0x317c2ee816f0e41 0x38444d781531a46 0xe544e58e0d1366 0x2a0a0a9c98301c2)))) (q (q (q (w 0x37dc3c886bb1146 0x4140d783ed0312 0x54c2cf85bd11f2 0x38409f815b1332) (w 0x26bc70689b31306 0x37d41a6413f9c22 0x30b439241538312 0x1d4435786f282b7)) (q (w 0x3946e54c2d87de 0x36e60dc84229b6f 0x5b446b4ddf8766 0x2aec29183b30bb6) (w 0x26dc0d78dc3138e 0x382c5408d8d11f2 0x160c2c0856d135e 0x37d64e589cf0db2))) (q (q (w 0x25ac1d68b031be1 0x55c1f681af199e 0x16f45404b0391f2 0x26bc0088b031bef) (w 0x37d44e589cf0ada 0xe5470689b3027e 0xcba581c98301c2 0x16042ee4df5861a)) (q (w 0x381c6ed8dbe9c0f 0x49c0ab85331b7f 0x26cc58189990022 0x272c09f89cf1c1a) (w 0x3782703c0e1072a 0x272c70381931502 0x271a0c9c0e1072a 0x26dc6e18ddb14ce))))) (q (q (q (q (w 0x49c29985671b1a 0x2664008819303a2 0x26cc09f89cf1606 0xe544e580e11c1a) (w 0x2b9e5738de08327 0x15b44d785671501 0x440c98ae702ae 0xe544e58e0d1366)) (q (w 0x37dc6f0415781c2 0x2024667896a8327 0x15b44d7848d0abe 0x202428d85da8acf) (w 0x333c6e3896b002a 0x20264e781d71382 0x49c40485831b7d 0x26640ab856703ae))) (q (q (w 0x26cc09f89cf1606 0x260c1ca89cb1c1a 0x38344d9819301c2 0x38607083951396) (w 0xfb409fc1af0845 0x64e239854882af 0x26bc1cac5331b19 0x21e437945678ada)) (q (w 0x2e2a404caeb0b07 0x375c112885516de 0x186c31a89bb12a2 0x150c6628df711f2) (w 0x260c2b689af0a66 0x2c0e29b854295cf 0x39a6dfc0151b91 0x27046df40e78cc2)))) (q (q (q (w 0x19ce15086728cc3 0x176a6dfcd8b1bc1 0x14cc6f04dc98b7e 0x16dc57a4de18a86) (w 0x32cc5f689ba9c0f 0x2bac70380150b76 0x1bcc4d789cf10f2 0x11b429f856d1b86)) (q (w 0x116c6f08cc51b7e 0x26dc36d80e11382 0x14fe57389c70ace 0x1982573c73d1569) (w 0x1082662c5b70b76 0x2b141974dbf87de 0x16fc2dc86609bc3 0x38366a584629c0f))) (q (q (w 0x369622f845d1b49 0x273a708c5110cc1 0x3fc22b8da518be 0x15942a18d9f01aa) (w 0x17642b689af0a66 0x144436e830d0b92 0x2c8c4e4445792d6 0x16ec47c89af0222)) (q (w 0x116c22b859f0b7e 0x198222bc96b08ba 0x15b44d785b71c0a 0x27264c1853f08ae) (w 0x2c8e2a086cd0e39 0x2bd262fc4d109a6 0x317c57ac6610a6a 0x15b469189ae9c27)))))) (q (q (q (q (q (w 0xedc46b80f30976 0x21ac07287bf065e 0x161c37e85431b3e 0x117c22e89230a6a) (w 0x376c4cc445d8dba 0x271c28f8b1b0bb2 0x26da435c6dd1b86 0x1174330886b0ace)) (q (w 0x25ac18684571392 0x117607089830a7e 0x15b42b3ce05135d 0x272422e89cf15ea) (w 0x260c29f80e108ae 0x271c5b1899888af 0x1cd439f8743139e 0x271c6b887d088bb))) (q (q (w 0x18cc6f889bb136e 0x16f447c86210c5a 0x26c229fc3ef08b6 0x21ae1868169021a) (w 0x26bc555853f06f5 0xc8c20c83ef10d6 0x260c22b89cb08ba 0x375c4dd445d8b3e)) (q (w 0x214431b89510c3e 0x167c2b381691036 0x754047817e82d3 0xecc17388d7116a) (w 0x3840ab84250736 0x1cfc4e38735139e 0x26640d7898307de 0x14fe22b89cb0e86)))) (q (q (q (w 0x247c3d7880b0ae1 0xec45b04567937e 0xc4c158856710d7 0x2e245c8872b0d6a) (w 0x1f845168a451466 0x1724627853f0fbe 0x1bfc1f7873f138e 0x1d0c4cc8735139e)) (q (w 0x14fe4c184571396 0x26da2b3c1cb0bb5 0x1d4404f89bb0c2a 0x1f7c3f08a451466) (w 0x235c1d981b90846 0x1bfc29f88f90ace 0x273c4e3899907de 0x5a439a873f0e86))) (q (q (w 0x17644c184571396 0x115c4e5898302d2 0x14fe1868da082d3 0x183c4cc48b5821a) (w 0x25ac1bb837512a2 0x266422e85d89363 0x117622b89cb06f2 0x4340e88c0d135d)) (q (w 0x2cfc1a783ff11f2 0x254430782251332 0x21545b7830d08ba 0x260c22d86770c0e) (w 0x115c4e589b108be 0x381c2f0445d9306 0x26645fc88f903a2 0x183e22d860f044a))))) (q (q (q (q (w 0x26bc307863712a1 0x181c428845d1556 0x260c22f845b0cee 0x37a40b484571396) (w 0x272c70084571396 0x381c47c445d88ae 0x183e66289af189e 0x273c37f8df3138d)) (q (w 0x25441718dfa9363 0x273c30786150c42 0xfbc4d889bb138e 0x5a439f87431332) (w 0x272c22e87351306 0x20646f4416988ae 0x1c4422b89cb1306 0x384425b8e1288bb))) (q (q (w 0x273c39a816901c2 0x38622b89cb08ba 0x16e447c83ff0ec9 0x331427a89af0cc2) (w 0x146c0b4898301c2 0x1b8c1ee40e182d2 0xf762b5803082d3 0x5a44b580e11366)) (q (w 0x26dc6eb884d1086 0x187c31589511376 0x1bea0b4c9830c6e 0xb8c35044578dca) (w 0x272c0708db088bb 0x13d425240e182d2 0x183e1f1836482d3 0xd92330c5390ac1)))) (q (q (q (w 0x87430547658dde 0x23e636a835e9033 0x17124c1c3ab1575 0x116c5ff49998962) (w 0x1e74118445f88be 0x26ee14c82149363 0x53e29e814f01c5 0x108a29ec45f138d)) (q (w 0x1e425249bf875a 0x158424b84b49393 0x2a4a25ac6eb0abe 0x1bb41ae4a9385da) (w 0x2c6e3758d1495eb 0x2d861fb83fd1551 0x181c30582b10459 0xdac07d833e96c7))) (q (q (w 0x1ad41a64b918632 0x9f41e48d4497f3 0x14dc07a875e989f 0xe461c881588ebf) (w 0x3316288851b0029 0x1b4436683390e45 0x282400787d68673 0x2496492832e8faf)) (q (w 0x2c3e37f83b7161d 0x29f268ac66b0c01 0x1f2c64f4d458da2 0x36c649f82e3162e) (w 0x370e0f381e50c62 0x24ca6ebc6e7174d 0x2c8464f4ddb8c3e 0x174a590c2e3084a))))))) (q (q (q (q (q (q (w 0x291463d46998d32 0x1f7c5228bb89bd3 0x2f9c49f4df38d5e 0x357c39f89471bf7) (w 0x243c018892b1556 0x208c621820b125e 0x79449381210232 0xcf41cd86e91672)) (q (w 0x2fa2700c36b0632 0x208a703c36b0dd2 0x38465bd833d01aa 0x31bc1ae8233078e) (w 0xc6449c81e11706 0x24aa709c36b0dd2 0x31446ed4e159abe 0x18ac1fd4c518736))) (q (q (w 0x24fc0da85a718a2 0x1ba46af8d751256 0x23b431b890f06d6 0x9ac20484111236) (w 0x18dc38d43fb87c6 0x208c08d8419082a 0xdac18c833d01aa 0x24e41fd83c716f6)) (q (w 0x381c48d4c5183c2 0xe4c6364c5198a2 0x8dc13e88231ada 0x24e40f08207046a) (w 0x3852636c6e90632 0x243c1b586e907ba 0x1ba4628836118da 0xf1c19d8b7b067a)))) (q (q (q (w 0xc640f0893907f6 0x19dc4994c5186d6 0x24ac0d786151aca 0x103c47683931bce) (w 0x9f4202891b05c6 0xcec106890f0422 0x78449c83fb078e 0x3144312893f0632)) (q (w 0x6ac5904c6d86d6 0x23b448d8c6d1196 0x9f4487840f080a 0x1894108820d127e) (w 0xfec1e3833b18a2 0xc6449c81e107c6 0x3f441143fb86d6 0x31bc636c0d518a3))) (q (q (w 0x376e1b583fb1706 0x4547008c5711d9 0x208c17189330372 0xe6c48d823d1196) (w 0x33bc5978ad11886 0x31bc49c8ddb067a 0x384c487831906ba 0x2e0c3748625127e)) (q (w 0x24aa568c36b07f6 0x2b44487873507ba 0x1ba437d83fb1c26 0x3dc41143dd86d6) (w 0x6e447688cb0236 0x1f7a1fdc0d5035e 0xecc1fd84231bd2 0xf744a380fb1196))))) (q (q (q (q (w 0x31bc1f1811b11da 0x3144090892706d6 0x4846a943fb81aa 0x79439f8dfa95a3) (w 0x2cbc2b5892a965f 0x18ac30f892f1266 0x1ba437d8ad1124e 0x3146425860895a3)) (q (w 0x24bc487816b127d 0x247c31586370c62 0xe6c568416b926e 0xc641fd8b39067a) (w 0xfee1ee894706d6 0x251c1cd8ad11671 0x174636836b07ba 0xdac18c805d1c22))) (q (q (w 0x15ac633892a923f 0x3544118121124e 0x10245bb8b7b067a 0x24e40f0891f06ba) (w 0x246c1b586e90632 0x2cbc49743fb87f6 0x5ac31586fb1256 0x3f441182411266)) (q (w 0xf1448d8ba101ea 0x24e40f0839b16ee 0xd8462383dd128e 0x2e0c1b586e90632) (w 0x2c8449f416b87f6 0xa64635491f8c62 0x3c413e8ac31046 0x23b446588ab081e)))) (q (q (q (w 0x6940d781b90382 0x243a455c93903c2 0xf8c455825b123e 0xcf45bd833b06c2) (w 0x1ba4623831902d6 0x96e1fd8b8306d6 0x24cc2c8824119f1 0x29144498bc50e2a)) (q (w 0x169c6558841108e 0x1d0c49f892b0c9e 0x23b419e83610e82 0x24bc36f86ff0816) (w 0x246c202827d0422 0x311c0f08b8304b6 0xcec49c86e907f6 0x251c1b5831902d6))) (q (q (w 0x5ae1b58aad07ba 0x24fa12dc64f0be1 0x1d2c5ee43dd8c62 0xfec699882287f7) (w 0x1e9444086f287f7 0x14cc0ef83fa8e97 0x250c0f0856d124e 0x15b44a1416b82d6)) (q (w 0xfee0d5842283c3 0x24ba455c56f1255 0x79458b48cb8bea 0x28b42c1491f83ce) (w 0x1f444288608926f 0x182433b83dc95a3 0xcfa1eec1e903ca 0x167c6594b218daa)))))) (q (q (q (q (w 0x24cc5418927165f 0x1bcc61686af0ada 0x2dbc4528a2d10f2 0x246c0f281e7162e) (w 0x1ce439e8943127e 0x315e0b589170e6a 0x24bc2a086db183d 0x15b449383950a66)) (q (w 0x78c48f87cd1086 0x247e0b5891703d2 0x16fc5b78d2111d9 0x331400a88490bb2) (w 0x11a449788230be6 0x15046c68a7d01ea 0x1b343858a4f0a86 0x7943928ab50c9a))) (q (q (w 0x7a40f1893903ce 0xf3c0b5891718ae 0x246a2f9c91f1236 0x250c62b8a8d1b86) (w 0x208e0b589170be6 0x243a476c10d069d 0x250c411891f8c6e 0xf7449945f38be6)) (q (w 0xd3c3e888510c3e 0x245c0f381e5021a 0x2aac493482382d6 0x18ac10c49399046) (w 0x243c411893906ea 0x8662f9892b0c6e 0x250c411c5f31155 0x213c30442198432)))) (q (q (w 0x24e62b789429157 0x1cdc3998db11235 0x24e4527c1e703ca 0x17cc495816b122e) (w 0x31c4304416b8432 0x208c31b89428433 0x1caa0b5c16b121e 0x2bac1ee45f39652)) (w 0x1b7c32785f11082 0x18ac499893f125e 0x7a40f1861f0c62 0x208e0b5894707bb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(5,117658348609669),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,7674638256168252850309),(24,1026920227353051177),(37,1612345298024325127),(64,1080994217999302821),(78,3189150858733221330172583010611119795462086660),(79,14020088513050473963580),(88,68009715161149554038136982),(90,113260906021007),(91,4219251282054889275498432847478918),(105,37783211921949166332772384),(112,1491011),(115,9445872508951535780027),(147,117659959279767),(148,5192876282482411811793592086970527),(159,1441187619047702559),(167,8080475631340185878675),(169,232751467765222564116929134614),(171,1441187618913443871),(173,9445872500153832145056),(175,1108007568553713826),(180,1004416529646256264),(181,16980025379),(201,1876116),(212,1135024764445753439),(230,1396183508611162150),(239,14429888645),(240,16643711011),(257,10773132750418941878276),(258,10773348923201055662084),(266,810742502202318980),(267,1026915284316102788),(268,4058747620860099018790),(269,1026919682631049348),(278,10846928735012546469894),(279,10847144907794660253702),(280,10847144912193109417990),(289,819750800968704134),(290,1035927981531660455),(291,1035923583082487942),(295,72845455265533977341075596),(301,107599010154200109897498660),(308,14794766160564486242338),(326,126034501461787381667758092),(333,77380587534761645697310888),(340,86441664311034065799340054),(345,1396146124410445839),(348,128452426897000134244352014),(351,846777897163571333),(355,77380587561783242991714466),(366,11806208974138261110801),(373,2271892338242268744948661323317264),(382,72845455256526777146785932),(395,14646976032994075500562),(405,1387141674136010772),(409,3137905),(412,76473265985268412507922581),(420,210014908588079),(425,37783101291036414134501407),(427,105014636109975),(429,855785096552431766),(433,828761848849604741),(456,981889732597473426),(458,1876183),(459,114852565098911132782338093),(460,75564874335441879278280861),(477,117268165960611931365933084),(480,8633945525139679756445),(482,8633927506343123763357),(483,9335106447525834768546),(484,9335106447525364908189),(494,16711131171),(509,11806208975238779363357),(515,8633945526239057166495),(555,140754200355000),(558,13577312605486631624745),(559,196820165517379),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(565,178125984538628),(577,1468220762757849094),(578,1468229558850871302),(588,1035945575865442438),(598,15053020595190753755202),(602,8523395679379461947524),(605,986377388634980484),(607,119860593524899),(615,129661279064764051601522700),(627,7342619381939397771396),(647,1896106156053831718),(659,41377211406126697997756270703430320278),(670,196828688343107),(671,1396151622304178198),(687,122060220711062),(690,123709488226454),(691,1013431975908991133),(701,126035018123768025208995866),(705,27649843316),(706,4464634543874539012166),(711,1715907196182986784),(754,17614360195764927671581866039235985412),(756,1080994217999245484),(761,170982246301758),(775,9076622340864584368191),(814,2515296122367639808584604935618594),(815,13429788191944442740780),(816,1108007568822427798),(823,1135039063399366828),(824,1080994217999302828),(825,1135039063399170189),(834,13503521126143398363182),(837,131957436235982),(838,131957436235950),(839,131957436039342),(841,13134644792563942072388),(843,74960485212607560323203220),(844,871543943833138935718927015968),(857,1387154319325175837),(865,15643388477438490722354),(873,170427993727007),(903,138555311210682),(909,8412562077158187901096),(932,1157563659343888481),(933,19932323956),(935,3456759802112509794809503356636015011421011972),(936,1720442135448969278),(937,14352044302795457003554),(938,14647012050793696116740),(939,9445602263833815408807),(940,14942159955973048942596),(941,3318039),(942,15089733908562725355524),(943,99516138307731),(944,126035128903311657187844116),(945,1697892797337960480),(946,7932955736241568268438),(947,3547445),(948,1860016886029533206),(949,8633945523490613641361),(950,3318031),(951,1400688210098970655),(952,3481873),(953,3547409),(954,210014573412414),(957,3449113),(958,1265537886321950728),(959,3514649),(960,3547417),(963,3318043),(964,9187347846801680384148),(965,14647012062339642089476),(966,3383583),(968,3514655),(969,3547423),(971,3252517),(974,3252519),(977,3449129),(978,3481897),(980,3547433),(981,14499618255385133416482),(982,14352044320389790793794),(983,14610298719827390726178),(984,14499618272979467206722),(985,14905446625006743552034),(986,15089914065743839068194),(987,14794766178158820032578),(988,14942340130748496445506),(990,126034501605920164077404172),(992,10367592619970448998420),(993,3121461),(996,14056905428455328612372),(997,2548009),(999,11363757332347545362452),(1002,140752589529248),(1003,1080983771162443888),(1006,129202415255684),(1012,3547457),(1013,3187015),(1015,3219781),(1016,3252549),(1017,3318085),(1019,3219805),(1021,3252551),(1022,3318087),(1024,15385134060406556999730),(1025,15532708012996233412658),(1026,14610298737421724516418),(1027,15938536382617843548210),(1028,24093073524),(1029,3252569),(1030,3318097),(1031,3318105),(1033,3318109),(1034,2810177),(1036,1612380482732572742),(1038,3514711),(1041,16711589923),(1042,80273342496875),(1043,756685010740740136),(1045,1026900988382969956),(1047,864771401797632064),(1048,12950091770787864870978),(1050,1134987379439861884),(1051,127008492937366),(1052,9150553421901131186296),(1053,3514721),(1054,1080944183911415920),(1055,1589822349669490710),(1057,3416421),(1058,3449189),(1059,3481957),(1061,2941225),(1063,3449191),(1064,3481959),(1068,13540387581146570522690),(1069,963850593599782998),(1070,15053047628335000698926),(1073,34156213174254881468710950),(1074,3481969),(1075,819735405523927094),(1077,114852565098911132782436397),(1078,1035908187637710950),(1079,1008886589873487968),(1080,810728206269186100),(1081,657604719426961424),(1082,70730683699002957085638806),(1083,4564081965550534640428572447301767),(1086,3121529),(1087,38884340957047103400135936313234882695),(1091,881506399539432151563895119892),(1092,1031448572636463213),(1094,1715933587817988144),(1095,4464634519132641296416),(1100,3137893),(1101,107598678076771386821877801),(1109,1896075923175522342),(1110,15385039458423552778281),(1114,1396163717603188789),(1115,4464634519131835858975),(1125,107602810183471045512822819),(1132,10872848518),(1142,1396163716932059174),(1148,9076748448252428738710),(1149,711649014467035166),(1164,74357461130824696754200735),(1167,16710434851),(1168,1134992872366907445),(1170,3434472669205577010996348624683278762053255172),(1179,20871848052),(1193,68915560935102388437680265),(1206,1117012568181407864),(1217,36574285980730748135792669),(1218,37783101282017120117661728),(1228,1008928925903593630),(1229,4612194980714644938793),(1240,14647174191377277050886),(1242,13208377720165559099433),(1244,562997785868541983),(1245,810740302977540228),(1246,9445872513900076630220),(1247,11806479192865823432736),(1249,1153060608935755924),(1250,309519165702383328294594666525),(1252,936857587298738309),(1254,1116972980930379896),(1256,4464634516383526723604),(1292,1108003719927685279),(1293,139105000063037),(1294,9076653869361651949718),(1295,210015110283326),(1296,1720443783440949279),(1297,210013029818430),(1298,70728949664524332602507421),(1299,287236245327382477558554165316),(1300,108313439240333),(1301,3383639),(1302,3383607),(1303,2547993),(1304,1720443783642275871),(1305,3416445),(1306,4464634519132775612448),(1307,837758051981418645),(1308,1396183508611162134),(1309,14094708639879789994006),(1310,2056340),(1311,140754468774036),(1312,1396149973036736534),(1313,11437373172956055117855),(1314,3383679),(1315,3137917),(1316,37783211921961261162004511),(1317,14094073989),(1318,14094344325),(1319,9482766001485323247651),(1320,3121521),(1321,309521886338996907253506474064),(1322,11363716799950764785693),(1323,279805582186631672750512930848),(1324,1157562001754161216),(1325,9297884160865784561694),(1326,1612349146651205702),(1327,3137913),(1328,9150310206077084893214),(1329,3121473),(1330,11806208974137992675345),(1331,140753663434974),(1332,886461785994385625646570528800),(1333,176479804309566),(1334,7932847631706153353351),(1335,2548021),(1336,227057339318366),(1337,2629941),(1338,15385107004170954899476),(1339,127008023134358),(1340,210015110414430),(1341,93091567993669817525673989),(1342,1720525),(1343,1873533183140954144),(1344,122060220391559),(1345,1720442134173589559),(1346,1720443783441031223),(1347,1396146124611698710),(1348,1855518784765689888),(1349,4612077867332318527519),(1350,1153060609539449013),(1351,19647332212727234408218646),(1352,1112492474403037332),(1353,8633945523490613698722),(1354,1679508),(1355,1441187618577842208),(1356,1337603177880895526),(1357,140753663434912),(1358,11363739315200122454036),(1359,3023207),(1360,1616826354777767958),(1361,210014103388211),(1362,1153060609002873020),(1363,1080943079768596521),(1364,2150158270771006118241827568320546),(1365,140754200223928),(1366,140754199969975),(1367,846777897163399315),(1368,103366442524819),(1369,968383332164452484),(1370,1153060609606557877),(1371,36574285980730749209542685),(1372,1761428),(1373,4464634519132641165343),(1374,1153060609606459549),(1375,58337607596435821894566047),(1376,1720437186975481918),(1377,1053947328648847525),(1378,3416373),(1379,1153060609002676412),(1380,15369142405),(1381,1108003719927292039),(1382,13154623635),(1383,13758603411),(1384,1400679964164767782),(1385,7010591510958125162646),(1386,3137857),(1387,4058707070319363227680),(1388,279804976653788186213557207060),(1389,37783212016545651845988432),(1390,140754468438125),(1391,3449209),(1392,1080990366486618164),(1393,21542936692),(1394,36574286196910129332617233),(1395,1139548159779283125),(1396,1013428126947205270),(1397,3383655),(1398,2941285),(1399,210013029883966),(1400,950360688727212182),(1401,210013029646387),(1402,8523251547150365376678),(1403,4612194985665198800944),(1404,945879281582208854023389610004),(1405,37783101291024319976439840),(1406,36572293687334791498874900),(1407,7932928714643804045462),(1408,968375085894385718),(1409,1212563),(1410,4612235510911798231069),(1411,115465624191453496815050790),(1412,309521886338902304169849552916),(1413,37783211921949166198513696),(1414,35061247115800046077214740),(1415,14020088509750864945181),(1416,1711436585662906428),(1417,1711436585663037500),(1418,37783101291044111387123753),(1419,1396151622304153638),(1420,2398324455052759318560),(1421,15503909014),(1422,2941239),(1423,2531625),(1424,950360688592978068),(1425,140754468831428),(1426,136903559872598),(1427,1441205211434975263),(1428,3137847),(1429,4501428926438655279142),(1430,2150098843603384418178676142686212),(1431,15503908959),(1432,1337631218984419376),(1433,11363716799950899028004),(1434,15385147574505182167100),(1435,13134635787014290317348),(1436,1121496924677243028),(1437,9224371956382669463709),(1438,1396170314471628838),(1439,1396149973036736550),(1440,549703412597448901392638066830),(1441,4990052174054036508104200006320276),(1442,210023566000190),(1443,10920927384338698674214),(1444,37783396497476294015180829),(1445,9334881264245931221125),(1446,1711436585663037532),(1447,1396151622304178214),(1448,5132058759699407531524040141357188),(1449,5192893616363044901254203937390749),(1450,8855464076159572877366),(1451,963857187447693335),(1452,287221736446443471758726299680),(1453,287221736446443471758726266900),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,2150158270771006118244576951369762),(1457,886453927976544622506294968326),(1458,6789217068525546537093),(1459,67102393593621030745907350),(1460,114852565098911131373248581),(1461,1441249191900200992),(1462,846777897297813668),(1463,3547447),(1464,1950092727203282982),(1465,8449437548707872874653),(1466,13134635787014290317380),(1467,8633945525140149616802),(1468,89464680070542517336350758),(1469,1121499673590669445),(1470,828761849185280148),(1471,1860038327513047062),(1472,1121499673590669476),(1473,1121500773102297238),(1474,1396149973036613663),(1475,435807185773826451725500874887),(1476,1396151622304153631),(1477,170427993604127),(1478,963849490866184201),(1479,563016481660174396),(1480,1121496924677243037),(1481,9187442420738211446838),(1482,819741999438938135),(1483,6936696435076882399379),(1484,62870636653085369849487502),(1485,1126035161940942995),(1486,63475173286816934754680979),(1487,7748434239113395355795),(1488,623979815286658158755778363540),(1489,8080520668986331078804),(1490,114852565098911132782731356),(1491,135254830145686),(1492,210013231210558),(1493,4612194984565821653040),(1494,4501514520122959978537),(1495,1013428127618302111),(1496,1212485),(1497,14430011540),(1498,1441220604597764125),(1499,1724940787072499760),(1500,1720442133703827487),(1501,522466313918402277334697787524),(1502,138553766912117),(1503,1121520016703365304),(1504,5192876272810894574414864539975825),(1505,2150185509078721687470102641188901),(1506,1720442135448969310),(1507,17613853160286055090968586459025743899),(1508,614087781132905173920030982280),(1509,3137895),(1510,1121531562246545592),(1511,115461677146734603594416190),(1512,105565935476894),(1513,37783433323428591449022541),(1514,13171538285660035973180),(1515,9076811512392852299974),(1516,1108009218089869510),(1517,1108003719121911955),(1518,118210789040275),(1519,9150553435095270719608),(1520,15385147566807594008612),(1521,940942028867043202435558023245),(1522,869298644079460476),(1523,4612194981816908087334),(1524,1139547611432755384),(1525,9076694401758298259591),(1526,1612350795918647366),(1527,274853821881965740856030101538),(1528,569516195697485668369336287366),(1529,170159960956100153600281341321967506366498),(1530,4612194981816907989030),(1531,125356406153333),(1532,1396180210076278806),(1533,272377942098623948079652716566),(1534,1607847196761096240),(1535,1612350795918622790),(1536,5192876272810673208979631618916509),(1537,1657386792527913008),(1538,1612356293946564678),(1539,16712032368),(1540,1153045213624926303),(1541,5192893616363044919269152202686623),(1542,9445746393866908729503),(1543,1153045214363574432),(1544,123314603042287727034376258),(1545,633896029395852146902847185041),(1546,9076626847213795401751),(1547,5192893616363044901254205212475552),(1548,1468220762757849127),(1549,1139548159779283132),(1550,86441664383096057883779086),(1552,6936818032816711508116),(1553,9445858995404277252220),(1554,11437445232199360462895),(1555,37783212016548400020979760),(1556,139104060145843),(1557,8781690634858913120422),(1558,115466288269738199998799927),(1559,9150670494044522881063),(1560,1013430327111630998),(1561,9445602261633180622909),(1562,77380144655275690485457056),(1563,1761301),(1564,8301827554674377605256),(1565,67102393539577835217404049),(1566,9076667383459068944534),(1567,1616826354777866278),(1568,9298023808193663434908),(1569,8449437547608159715461),(1570,1153045214563803169),(1571,9076626847213997645974),(1572,1612349146651205670),(1573,8523251547150365376687),(1574,8523251547150365401238),(1575,76473266007766068068892829),(1576,1337629569381580838),(1577,140754468921532),(1578,3456759802610970293228846808983953707645419524),(1580,828762946816958503),(1581,6936718953624775065733),(1582,1612345298226036774),(1583,140754468610253),(1584,8855301943827497287845),(1585,4990052176471925049839250591367316),(1586,7748461272806525780115),(1587,1121520015226888373),(1588,9298239956233342033961),(1589,6494006103054195196039),(1591,9187334333803909259399),(1593,9335106449725394895010),(1594,1720442134173540383),(1595,1612345298024800335),(1596,1153060609606852805),(1597,1720443782971269151),(1598,9297978754048064987190),(1599,9298194926832661831741),(1600,1950094376940470304),(1601,1720443782971244575),(1602,125355601207437),(1603,77380587633869428358938834),(1604,4169450602747180384273),(1605,1130538760830238870),(1606,140754468831293),(1607,77378373727311667630825632),(1608,1396149973036711967),(1609,5192923326925168382534466739126417),(1610,578539513939231818018371331403833229983785),(1611,14429618245),(1612,13208364209366676987945),(1613,11806425149670160670752),(1614,202317723689008),(1615,162730942472227),(1616,1139531116677685405),(1617,7932901679850289528979),(1618,14942340134597927993410),(1619,9150454357554480742416),(1620,74355948497810652570968233),(1621,1603406819454976035),(1622,114852565098911132446892085),(1623,1396149973036482579),(1624,170428463505427),(1625,15503966423),(1626,869298094457921700),(1627,140754468438203),(1628,968383331761438748),(1629,1026918033095172228),(1630,887303695062114436),(1631,210023567056958),(1632,13208332681418425950249),(1633,1720435537305067551),(1634,1053966022494265479),(1635,936862535100989575),(1636,1711436585461653564),(1637,981886983952621719),(1638,14094344349),(1639,14429888669),(1640,9150589481488032718968),(1641,1117010917370093688),(1642,122406174359337265258348548),(1643,563003283426557983),(1644,115758115495227372037423126),(1645,22972136520616394549673988),(1646,14020088509750529450013),(1647,2804215866271247515654),(1648,1711436585461653596),(1649,869298094457921684),(1650,14610298741271156064322),(1651,1603345246199783460),(1652,1612345296145506342),(1653,1612345298225864751),(1654,3088741),(1656,178126320082948),(1657,108313439436965),(1658,13134604257418516668484),(1659,1139516820879220900),(1660,99515802632220),(1661,13134604253569554685988),(1662,25636462686),(1663,210013029646395),(1664,210013029670971),(1665,389329884951174371177438968872876080545810),(1666,114852565098911131976998957),(1667,1441220604597854240),(1668,940942028867043206284452593724),(1669,108312969494662),(1670,11806479192865621934111),(1671,10920657160112907026437),(1672,8634103167071704154212),(1673,1333121018260430853),(1674,8449626711987856973988),(1675,7932969250889076744342),(1676,9297974246605583335548),(1677,210019539697758),(1678,74356870862035935812698271),(1679,210014103388219),(1680,1396146124410372127),(1681,138003609215111),(1682,9076653868811560337447),(1683,70730204196258027511496836),(1684,1153045214564835488),(1685,981902380337037398),(1686,614081130122138649675026276472),(1687,19647332181198188725927944),(1688,74961592138865116760277112),(1689,118211594346631),(1690,14094344339),(1691,1108003719926571031),(1692,114362968227976),(1693,1950094376940568608),(1694,4501428928088392564768),(1695,36875705778900111823470621),(1696,237502699651134),(1697,1153045213557817503),(1698,1859789),(1699,37783212016548400759275600),(1700,74961333834901890245099640),(1701,1108007568553951367),(1702,1616818657256849416),(1703,106115154485405),(1704,1396148323769270294),(1706,13208332683068297371689),(1707,122060220317767),(1708,122060219670551),(1709,8892384591956164354210),(1710,103366442524835),(1711,1139547611433017528),(1712,1035950524204638342),(1713,1153058410314866869),(1714,4058720581117305683999),(1715,72845455265533976401526924),(1716,1445689568937787414),(1717,115461875736723),(1718,15436906723),(1719,1139548160853377249),(1720,1914091970952470598),(1721,7010591510958125006983),(1722,1139547611433148600),(1723,14093821435703349223455),(1724,68915560935102388437680260),(1725,52896666541324006669254792),(1726,135254360244374),(1727,94569275629716),(1728,815243901531111464),(1729,1035923583082487959),(1730,4989943235330579381132507864924200),(1731,1724940787072729168),(1732,4501514520123564343376),(1733,1761476),(1734,1876178),(1735,77379554359467531004412063),(1736,1035925232349929606),(1737,5801001907481576369783034735730710),(1738,197370525368382),(1739,1108003719122182279),(1740,74355727132375418374512679),(1741,13134604257418516668452),(1742,1013428127551463609),(1743,1720453),(1744,1396151622304153622),(1745,4612194980714980483113),(1746,563016481659969586),(1747,1121520017173127328),(1748,19647332235249081641074710),(1749,11806208971389683367967),(1750,11806208975237504303121),(1751,1286277),(1753,4464634542774893166660),(1754,139104395993310),(1755,15369650197),(1756,1441187619047702557),(1757,123709957603473),(1758,123709957578897),(1759,1441187618913443888),(1760,9335137992517187010705),(1762,210021687205950),(1763,123709488226464),(1764,1013424279260496031),(1765,15369650324),(1766,9445746389465640984721),(1767,1040449725517054102),(1768,27918278772),(1769,23958855796),(1770,1153060608667033757),(1771,136904097587350),(1772,1153060609606557853),(1774,1724939137335443526),(1775,1441220604597878813),(1776,15385107008019447037972),(1777,1761413),(1778,136904097587335),(1781,2924853),(1782,93091568047714663261249556),(1783,1108003719927685270),(1784,1396149973036736543),(1785,1445719807655157791),(1786,11363716799950899027988),(1787,123709487833223),(1788,9076766473646993891463),(1790,1153045214564442269),(1791,15369691284),(1793,1616828004045307942),(1794,1761485),(1796,140754468626620),(1797,14698111124),(1798,609133602644441524198700105860),(1799,1153045214564720799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b60f381e511d9 0x24e637f85a30e51 0x193c3798ced1955 0x5ac4a386d9125e) (w 0x24fc30b88231286 0x208c0f04c1f8c36 0x319629b8c6498af 0x31b6497864f1955)) (q (w 0x31c662b8395124d 0x120c3fc87ef08d5 0x1824305865909d6 0x210c5758cab0bea) (w 0x794379887b10f2 0x7a40f180030002 0x315c0b589470db2 0x307c4998c71125e))) (q (q (w 0x31b2000c8231286 0xe00089130dc2 0x250a0b5c4691195 0x2b721eec56d07ba) (w 0xa8433847ef8736 0x1b342a3482389b6 0x2b760728bb09197 0x1e8260fc76710a9)) (q (w 0x270c5bc80e514ea 0x78c0f381e5127e 0x4489892f0dc6 0x15ac49587350c62) (w 0x7961ee89470c56 0x24ae2f887ef0659 0x246c53ac36f17d1 0x251c31b890f03ca)))) (q (q (q (w 0x24aa0f2c6e907ba 0x23b43e68ac51086 0x7a40f181e70dc6 0x243c52780011226) (w 0x251c0f289170c6e 0x18ac49741e587ba 0x37420f2c1e507bb 0x13d42f148ed958a)) (q (w 0x24ae1fa8422921f 0x782527c4c50b35 0x3942a141e183ca 0x78461b892683cb) (w 0xcc437183dc98af 0x244c0f181e718ae 0x1a5464c43dd8002 0x24bc49986e31b36))) (q (q (w 0xdbc315861f122e 0x448981e317d2 0x246c0f089270dce 0x1a56318893f05c6) (w 0x1a544a3862b0005 0x2bac318893f193e 0x1f1442387a50f7e 0xd6a001c91f07ba)) (q (w 0xe540b543dd8812 0x1f1442385330a82 0x7a40f181e70662 0x250c36e81e1124e) (w 0x30dc00089130006 0xcb2000c1e1124e 0x1bca001c7670736 0x2f2c5e2416b8dba))))) (q (q (q (q (w 0x78e3b487be83c3 0x31ba0f3c4db0ce5 0x1bb448c41e986d6 0x1a563778d968ce7) (w 0x319244dc6e31135 0x1b7c6824913802e 0x24660d78c1c922f 0x21da48dc6e1161d)) (q (w 0xd9c60b4877896e 0x249e2628bd2923f 0x324a497c1b51ac9 0x1b7455b49338e7a) (w 0x221e3718886927f 0x34224a1c6c5179d 0x1b7c5f149478dbe 0x149e1b58526956f))) (q (q (w 0x36924e8c6dd13a1 0x131455b4b0f8db2 0x149e3748526956f 0x2f3e4b180751399) (w 0x2eea5e9c0d517b5 0x2f7437785631602 0x2eee1038cf69603 0x179c0fd86e30be9)) (q (w 0x40758cd497b7 0x3ec51e8abc81d7 0x1c94411818097c7 0x3440258b2c982f) (w 0xcc419682a70706 0x1d9c59f834f04a6 0x8941868b6f0f52 0xa0c1964b2d8002)))) (q (q (q (w 0x1ea43b38b2d04a6 0x94a596c225061a 0x89467582b51532 0x3443ac4a999932) (w 0x17d41a780250096 0x2b144218a2d0662 0xc3437187a10f3e 0x7ec2f3834501c2)) (q (w 0x2cb2012c001044a 0x384186876714f6 0x132c2354a7b868a 0x21242fa85f10042) (w 0x1fcc012825514f6 0x179c11286e30f66 0x18fc0fd830d1532 0x201a596c0011932))) (q (q (w 0x11aa298c7090a62 0x132c384c8050fe2 0x201c2988cda900f 0x17c42658285165a) (w 0x1b8c53d88490bea 0x18fc6aa834501c2 0x95402182531932 0x42f382250c16)) (q (w 0x89c03482548a63 0x29ee26b8724900f 0x178a556c36b1559 0x37ac2fa4c1d8a4a) (w 0xd2a62bc6e30662 0x1822632c383070a 0xaac1538b3d967a 0x31b64fa8d10854f)))))) (q (q (q (q (q (w 0x31be33283d90e49 0x1d1429181d70bc5 0x139e07e84e698e3 0x2cdc04f4c938a86) (w 0x243e48785dc966f 0x327e15282b10d41 0x1d9c655c843110d 0xb7266ac88510f6)) (q (w 0x35a421042dd8382 0x174a66dc3ef061a 0x1842af40bb8176 0x1542af4ceb80ba) (w 0x297c3794ced80a2 0x2ede5db872e99df 0x17c426586531551 0x2f62682c0010bea))) (q (q (w 0xd42684c6eb0916 0x2722088c3ff0222 0x16a439449c988ea 0x73c0cd4d118e0a) (w 0x1ffe3ff84849aa7 0x42d485af1551 0x225c3f484209acb 0x148428c800e9ad3)) (q (w 0x276000809c9b2f 0x2fca5e3c001178d 0x45f74bf38002 0x179600085e497df) (w 0x1d72003c001000d 0x43aa475d8002 0x1d6600087588eab 0x1ed23d9c0010f65)))) (q (q (q (w 0x43d747b58002 0x1d4e00087528f5f 0x9a23d5c0010f55 0x455442698002) (w 0xbae00082ea9553 0x197266fc00119bd 0x43c5465d8002 0x31560008c548f17)) (q (w 0x24925b0c00116c1 0xfd409f40018002 0x34cc06a8826827f 0x14cc55c8b1b1b3e) (w 0x1c8465f85dc924b 0x255265fc73503aa 0x256c4928da58ad6 0x32fc4ab49259aee))) (q (q (w 0xb9c45783f5124a 0x24940b58962924b 0x233c6f8894d10f6 0xe6c1d689650756) (w 0x6bc3f08425027e 0x5ae1fa87cd113a 0x367c492c0f3104d 0x255429985431a66)) (q (w 0x233c6f8894d0ada 0x1f343f0813f0756 0x1a9c2ec4cbf87ea 0x1c9437e872d0b3e) (w 0x1a9e39983f50e42 0x169c39686fd0e41 0x258c39986a712ae 0x25940b58961197e))))) (q (q (q (q (w 0x227409f839b075a 0x25520b5c3f50fc2 0x35da353c56b186e 0x25844ad8b6f114a) (w 0xdec6ba861f1be2 0x3cc4138d33129a 0x259446785431b3e 0xc8c20c83ad0756)) (q (w 0x258c373853307ea 0x32fe2b589550ade 0x29145798775065d 0x1a9c65f813f0fbe) (w 0x5ac56285a707ea 0x2bcc0da8b5a82d7 0xfd42d3872d0d5e 0x150c29989de8d4f))) (q (q (w 0x1edc41647758ad6 0x1dd2416ca4f0f6f 0x1a9c07287758ade 0x7d431b816a949f) (w 0x51c15b878504d2 0x3b409681890316 0x6d42d383f501d2 0x108c3ef878d0c7e)) (q (w 0x1c1c5d4872f036a 0x1a9c1fa85a70e5a 0x2bcc0da8b59149e 0xfd42d3872d0d5e) (w 0x27540fd895482d7 0x1a9e69d88a4856f 0x5ae0da83f502d6 0x6d62f386770431)))) (q (q (q (w 0x81610287590f31 0x1e663d7879d0459 0x21ba527c5af0e5d 0x27a400c800f002a) (w 0x32fe3ae84ac96b3 0x1a0c1fe85f3167d 0x4642b04d3b8452 0xcc26bac53b0dde)) (q (w 0x1b3c38e4d7783f6 0xa8414f81809b63 0x1eb441485968543 0xcbc01182049b87) (w 0x138c34d4205865a 0x291433e87291bb7 0x379e440886510f2 0xf7e135827507bd))) (q (q (w 0x176a342c2ab0d09 0xac2524de989a6 0x37ee23a85491be3 0x3806186810d0699) (w 0x381e21a842f08ad 0x3846322864b0e3d 0xd34709c1011635 0xc34379888516de)) (q (w 0x17146594e158dba 0x385e25e84b90816 0x34ac70b8e151321 0x381c50683e30ad2) (w 0x12f425984b916b2 0x29146e28cb28ad3 0x1b741f186f310f2 0x102c2e385dc9b8b))))))) (q (q (q (q (q (q (w 0x380270ac4bd0972 0x2644379888516de 0xf8c6e289db1c2a 0x283421985690dba) (w 0x10a47088a111c0e 0x9846794569886a 0xd0c19e86d50a8a 0x15b44ed4cf384e2)) (q (w 0x1841ab85631b8b 0x1b54247861104ba 0xd5e32486470d92 0x192c36b85331b89) (w 0x1bac6e24e158c92 0x381c50683571c2a 0x33cc07a80fd0fba 0x15a44bc842f0852))) (q (q (w 0x10be1128b3e86af 0x2e122b4cbef0e55 0x1bfc3a84b85844a 0x2d62703ca4519e7) (w 0x1aac2f08e158ade 0x33cc50f8a090b3e 0x12f421a843307c6 0xd5c4ff84b30972)) (q (w 0x385e56f86f28867 0x308c36c8cef0865 0x10a421a86450c96 0x308e33b8af68867) (w 0xd5c4ff83e3059a 0x287c2d68bee86af 0xd5c6034e198e56 0x10cc5068e111422)))) (q (q (q (w 0x27d21abc4350852 0x28341ab84298c56 0xf3c38f43578866 0x1b6436e8a1112f2) (w 0x962219c6450c96 0xd744c844358e96 0x33ca70dc21d044a 0x11cc3004e1d87fe)) (q (w 0x94c710c1f31c3f 0x388e4af86490c8a 0xc6470d86ef1b89 0x8944c88271042a) (w 0x3b41984e2592be 0x386c0bc830b11ca 0x371408f86ef1996 0x1b7437988850ece))) (q (q (w 0xdc109803312f2 0x9ec3158a0d1c4a 0x8944c8835b097a 0x11cc300821d12be) (w 0x257c3248645049a 0x5e4710825882f3 0x192432282cd1c46 0x10fc4af89f506ae)) (q (w 0x38520bcc449088a 0x1b6450884498e7a 0x12f425c84b30de6 0x332c3158a0c9997) (w 0x27d40bc87a51102 0x332e6ab860c82f3 0x1a8439485011811 0x19243228e1e9813))))) (q (q (q (q (w 0x1914325871c9aaf 0x1ca42e786a09c2b 0x21e44408a4510ca 0x30222e7c6ff0cee) (w 0x21e44408a4510ca 0x282421981d90de6 0x302650886ff141a 0x30245ac85cf0de5)) (q (w 0x10cc33b8e151422 0x12e425982cd141a 0x9dc1388307097a 0x5e44fa86271412) (w 0x10ce32b8aa882f3 0x5e64fa862b02f1 0x95a2e7c24706b9 0x3a466f4c09844a))) (q (q (w 0x230418186389c3f 0x17ac4af860300de 0xc6470d4e2182f2 0x30244c84e1b8dde) (w 0x95c0fd89791c36 0x1bc47104e2384b2 0x38843a58e229c43 0x34ac4af8357059a)) (q (w 0x1b6c25984b9097a 0xd9c4bc474b82f2 0x302412c899103f6 0x388437988850f52) (w 0x5e436d895f059a 0xe943d9474b8e96 0x17c40128a990516 0x2b144218aeb065a)))) (q (q (q (w 0x7ec12987a10f3e 0x8941868a110dc6 0xdd44c88e1112f2 0xb34222836f086e) (w 0x257c0bc85e70c76 0xfdc1458b2c804b 0x2b14186842f065a 0x17c43cf8aeb145a)) (q (w 0x179c0fd87a11086 0x2a6639b8e10886f 0x193c50487411555 0x2a661cd8a991422) (w 0x30261ae8d8306bd 0x264454c832d0616 0x2b1442185f1086e 0x180c1ab82770f42))) (q (q (w 0x12f469586e70bce 0x283401284b30972 0x5e44af81fb0e96 0x193c2d38baa9533) (w 0x1cdc3a18a1116b2 0x23041818aab1412 0xd6c08f890700de 0x94c10e82251322)) (q (w 0xb340fd8a9904b2 0x34ac4af817906ae 0x9425984b9097a 0x2642181c74b141a) (w 0x284254cc2251c36 0x1d0439b8a0917ea 0x34ac54c8aab1b07 0x386e25984b9097a)))))) (q (q (q (q (q (w 0x386c4bc86e30605 0x5e44af8357059a 0xc0e3a58a0d004a 0x1ba40f483190b9d) (w 0x28445f28e108b9f 0x2fd4603474b84ee 0x26441128d830e96 0x9dc1ab86030b9e)) (q (w 0xd5e0bc82cd12be 0x28343a5c56d0605 0x2eaa1abc35717cb 0x28245ac864f0b46) (w 0x12e425987410e86 0x1bec5088d83897a 0x1d2c50686e917d2 0xc0e0bc8303059a))) (q (q (w 0x8943a5c43704a5 0x1b8c0fd83031322 0x5e4166835712f2 0x945f2417992be) (w 0x12e4224402582f2 0x28420bcc4b3097a 0x5e650881791c2a 0x940bc86371419)) (q (w 0xc0e31789f482f3 0x219460183578c9e 0x1bbc36b44499102 0xc64324864b0a66) (w 0x1b6422486f297cb 0xbfc5048637141a 0x960bc82cd004a 0x37ec12181190fb9)))) (q (q (q (w 0x18442ea862300ba 0x2c6c24586eb1966 0x15b42b78d2b13d2 0x9dc323861f141a) (w 0x192425e84b90966 0x4644e487dc82f3 0x17418382430a4a 0x1bac30886230c36)) (q (w 0x34ac4f48b1b0916 0x191c138856d0ade 0x12f425c84b304ee 0x187c4ff42438c92) (w 0x90c50680250893 0x178a012c02513fe 0x1d743ff44b383b2 0x241c10e8b8a8973))) (q (q (w 0x191c37585bd0c22 0x14bc40045d58c92 0x287c36c8cee8a5f 0x90e1218a0c8fff) (w 0x18641824e1b8c42 0x9dc13882431c36 0x16c5a04243804a 0x71c0ac461980be)) (q (w 0x17c02d86190346 0x9ec20984bd0022 0x35c23144bd84ee 0x6bc45b46198072) (w 0x2914579834a9683 0xd2e442887916de 0x25e41d687231421 0xfd40d784249c37))))) (q (q (q (q (w 0x388e57885609c43 0xa2c63b8c251551 0x1aec35b8705098e 0x1d4460186a11a3e) (w 0xb344e0863b0cee 0x2bac516824313fe 0x944d383ef148a 0xc040e088c0984b)) (q (w 0x36fc2128c251412 0x944d382cd07de 0x220443288850fd2 0xa1c14585f098ef) (w 0x389e08f835a9c4b 0x38a61ce83a90f69 0x1d2a539ca730841 0x1d2e11281fb0dc6))) (q (q (w 0x38ae18783110bc9 0x2dbc1128ce9162d 0x33a643c8aeb110a 0x1092716c3190701) (w 0x1b6c3794e2f838a 0x80c3cb87ae9c63 0xc143488c068f2f 0x18dc012827704e2)) (q (w 0x241c71389909c67 0x389e1f183f507de 0x2b5c33b86351411 0xfbc12189ff059a) (w 0x27a40e28025134e 0x944d3859f0b7a 0x31de63b88789c6b 0x18a427384bd0611)))) (q (q (q (w 0x157c4bc89f5067e 0x31dc37986dd0db6 0x98471a8ba70d92 0xd1413b893d04e2) (w 0x9860128e33141a 0x1bcc31386db13e9 0x90c4ff847b19d2 0x257c4d38e33141a)) (q (w 0x9dc0128271060a 0x12f6364833a8613 0xc2613083090abd 0x1bcc35a86af1655) (w 0x894184859f0696 0x90c4ff826112be 0x269c7198a0d07de 0x378c3ee4261804a))) (q (q (w 0x9861308117023a 0x257c2cf82250695 0x1aa435583010bc2 0x6cc4f48a091182) (w 0x10945938c25034a 0x22043f488651b7e 0x27fc166888510f2 0x944d383ef0486)) (q (w 0x2824314895e8603 0x291458b8c2d044a 0x6ac21287df145a 0x27d42998ccd11ca) (w 0x1ad436e86db12f2 0x27fc16683010de6 0x38cc50683ef0486 0xdfa180c025134e)))))))) (q (q (q (q (q (q (q (w 0xc04483826104c6 0x9860128e33068a 0x1aa460681c513d1 0x9dc13883050d56) (w 0x269c1668425034a 0xc0644287e9004a 0x109418081af120d 0x22143f489a7059a)) (q (w 0x38b41b24301804a 0xfd47138907023e 0x269c719830107c6 0x9844c886ef004a) (w 0x192c18c8e1a8603 0xe6c01289a70c8a 0xd7408f84148613 0x389c210830906c2))) (q (q (w 0x22143f4830104c6 0x269c166827b04ee 0x9844c886ef004a 0x1b745f28978804b) (w 0x98c01286f284c7 0x38cc50682611322 0x9862b68a0c804b 0x9601289db1c66)) (q (w 0x92131c5e504a5 0x34cc122425d84ba 0x276c299825d048e 0x9412182770ada) (w 0x9140308694804b 0x1846fc4243848e 0x9ee33d8aa884bb 0x960128e331419)))) (q (q (q (w 0xc065a3884b1891 0x7ec6cd8aed1659 0x193c4cd83b5074a 0x34410243098dc2) (w 0xc34217832f069a 0x2d3c435809f0456 0x2dbc37f86e1075a 0x227451988a50ece)) (q (w 0x301a068c3ef19e6 0xcb43df8aeb136a 0xc3431b895f03f6 0x264431589f50dc6) (w 0x115c4ff8be90dd2 0x38441e7839b12f2 0x92c30442058e6e 0x8ae421884f1b36))) (q (q (w 0x18dc44e889f12be 0x179c36f8d831272 0x1d0450486770c9e 0x2bac4228c948697) (w 0x179c44588911126 0x17861f18cf2882b 0x23040e98a450896 0x366c64488e51082)) (q (w 0x27c0fd891b0736 0x257c018841512f2 0x193c33b834b0c6e 0x1bec3a08a090dfe) (w 0x17ac012861f13fe 0x74e1028a110dbe 0x17821a5c63712bd 0x381c42045e1948a))))) (q (q (q (q (w 0x74c5e689e88c53 0x213c64c834a83a7 0x301c33b8bc5113e 0x264437289ff0b46) (w 0x1bfc37389db0dd2 0x1aae1028a1103a6 0xd4c1cd8d8f120d 0xd2a3eec02517ce)) (q (w 0x27a460387dd044a 0x27fc4c889db0d56 0x1b9437a86e90dce 0x74e1028a1103a6) (w 0x8943068d37069d 0x74e0e98428840b 0x1ecc1f18ca51655 0x1aae1cd83a50896))) (q (q (w 0x27c34e841b0ea1 0x2144519885f1142 0x19dc327884d15d6 0x167c56b441b8dfe) (w 0x87408f8e271c46 0x241c3a583011322 0x714018892f12f2 0x25e23eec54b13ea)) (q (w 0x1f722e7c9910b9e 0x269c1a582e30cee 0x27fc3158c0703a6 0x15ac4ed86e70c3e) (w 0x194c3288aa88fbb 0x1f7c57589b49097 0xe6c37484271322 0xb8c39a8e111abe)))) (q (q (q (w 0x27a40e989a7180e 0x173a49cc34b0fba 0x308c4c289b507c6 0x27fc49c8a110836) (w 0x301c171824904ee 0x173e1a581d3134e 0x308c20a841d013d 0x10764ff85cf0cee)) (q (w 0x314c3f4839b0841 0x26d461188551422 0x1ba44ff899107de 0x301c17186e50dea) (w 0x27d41a581d3134e 0x1bfc30f841c8b9f 0x357c50886df0c9e 0x301c17189f50b9e))) (q (q (w 0x27a41a581d3134e 0x226a0e9c62b0fba 0x7ec327833115ba 0xd2e4218ac50dc2) (w 0xcb220ec36b1321 0x38422e7c1fb0dc6 0x26d450888550006 0x264418686f90612)) (q (w 0xde44af81fb06de 0x74c1ba89790dc6 0x33ca001cc070892 0xc21444499652) (w 0x74c37c8e148007 0x264406889788dcb 0x18841b8837713fe 0x269c60381d31382)))))) (q (q (q (q (q (w 0x18863728a110006 0x25e237acd69013d 0x106c6d189b5083a 0xc4d38c0703a6) (w 0x18844af86e51422 0x1082001c61f13fe 0x10a20e9ccf315aa 0x7ec12d40038006)) (q (w 0x241a12dc6e10bce 0x43408289db15d2 0x15bc4f4441d8202 0x18860018a0d0853) (w 0x852372c78b0f5d 0x8563008545006e 0x192432282710a66 0x1ab4291862084e3))) (q (q (w 0x9432286470c43 0xc3c19647dd9412 0x169434087289273 0x2616077846a927b) (w 0x269c3ee87450851 0x1f765048003141a 0xc38884190e91 0xeb471384228e93)) (q (w 0x90c5f289790702 0x2ba6001841904ee 0x14dc1908115173d 0x2c9e5d78906962f) (w 0x1072595c1a5035e 0xfbc674835108f6 0x2cac5748991044a 0x1fa45b7856d13b6)))) (q (q (q (w 0x186c37989ff110a 0x257c3a489e90a46 0x1b643ee8a090c6a 0x191c3108003141a) (w 0x107650480250c8a 0x283450487390851 0x188420e8a110006 0x282401286450c8e)) (q (w 0x10a61f48d1e883b 0x191432583db0e45 0x138c33e86a08c43 0x221c193834a89c7) (w 0x18844bc43279086 0x21ec0dc88ad11ca 0x1b6c17186f3111e 0x1cf44fa839b134e))) (q (q (w 0x38541ca872308d2 0x1074322864b1b16 0x389a1a5c003141a 0x90c1388cf3066e) (w 0x11cc6e589ff1aae 0x9de29982770c2e 0x25e41d98ccf11c9 0x9dc4fa8da3013e)) (q (w 0x291443d8a330dfe 0x257c36c86f310f2 0x94a13bc003141a 0x7cc19b83e31532) (w 0x27fc6ab827119e6 0x14cc30b84731b96 0x21e452288850f52 0x28344af86d90de6))))) (q (q (q (q (w 0x17544c842718006 0x25e42458cb317ca 0x27c601832713fe 0x1bfc13889f50c9e) (w 0x28cc442876716de 0x1bcc440886510f6 0x276c1a58a110db2 0x257c20e89e90ada)) (q (w 0x27fa138c003141a 0x178c2cf8179178a 0x23040ec85250bb6 0x9dc4d3827105ca) (w 0x1bcc37f8879148a 0x276c1a58a110db2 0x10744af89e90ada 0x1d520bcc003141a))) (q (q (w 0x5e2138c7af0446 0x5e60018a0d0ade 0x1c5213bc2e30841 0x1c5a193c7010aea) (w 0x27fa1a5c703074a 0xc13045d58c46 0x47c2de8ba684c3 0x264437783f5120e)) (q (w 0x1cf470a462187de 0x28443108647934e 0x1b6c57184208e93 0xe5439189f50736) (w 0xc50686450c96 0x9844ed87490c8e 0x2c9a3a4ca1113d2 0x1fa4211813f034a)))) (q (q (q (w 0xe6c36d86f3110a 0xe54292872313ea 0x192c17388c10c42 0xc506841d0c8a) (w 0x19161418aa88c43 0x9844ed86210c8d 0x98650889e90e92 0x1752310c6ff1789)) (q (w 0x1bcc43c8a45178a 0x98436c81790dfe 0x17560018a0d083a 0x4041a6830b0dad) (w 0x19243258533174e 0xc2b78a0c8c8f 0x28342b785d48c93 0x7144df45d58006))) (q (q (w 0x1d261b684528c97 0xc506856f04c1 0x1f763d5879a84c3 0x195438a84c50d35) (w 0x2204432887b1466 0xc6e28a0c9183 0x191c37589fe92bf 0x26441f7864799e6)) (q (w 0x10742ea859f17ca 0x27c18149bf84c2 0x241c0e8844b0736 0x107401283e307fe) (w 0x21ec51982610dfe 0x2644323817906e6 0x29144df89a717ca 0x1bcc442887916de))))))) (q (q (q (q (q (q (w 0x98436c85d50b3e 0x27a40018a0d083a 0x193c34d402592be 0x8be3ee822e8607) (w 0x27c1978db713e9 0x283420e82610db2 0x230455447dd8006 0x18ec393840107f2)) (q (w 0x283420e86d91382 0x16cc13086ff0006 0x27fa31dc5d50b5a 0x241c31d8cf31966) (w 0x167c3778ba7023e 0x2914130841d0baa 0xd5c34d463b90f2 0x9842ea81790e4e))) (q (q (w 0x176c3238501083a 0xedc4d388e503ae 0x264418687dd075a 0x219429983970c76) (w 0x2dbc3b38a33148a 0x221443d88791102 0x17542cf86ff0de6 0x283420e82610db2)) (q (w 0x25e44af89e90006 0xfa43d94003804a 0x102c3a4402587e6 0xe324800282f3) (w 0x3752130cc050ea1 0x3e456443578e7a 0x175601a8180883b 0x2f1431dc6b70c11)))) (q (q (q (w 0xad430446478cee 0xc2c69242b5855a 0x2cfc125832c8c93 0x1fa45b787670842) (w 0x1f761f7842e8e93 0x1eca472c3211739 0x2b92483c7b903ee 0x13ac53c495f8382)) (q (w 0x73c2f1497989d2 0x269e32d87169323 0x95412c82a50461 0x27060378258937f) (w 0xa6a4edc04d04a9 0x1ca24f4c3cf0e7a 0x1c5a4fac7230dfa 0x1bf45e247038e06))) (q (q (w 0x2826171825693ff 0xcaa506c3ef0e55 0x1f62508c1fb0756 0xcaa1dec3bd04d2) (w 0x269a3ecc3a903fe 0x92c62449a78762 0x2a6628d87d68497 0x2b2623e82211551)) (q (w 0x2b02571c9b10f5d 0xd7a574c64718b2 0x2c9e36286fd1a36 0x101420481ed04f9) (w 0x2cae001835f06c2 0x962596c01f1a1d 0x1a6a011c01f0046 0xcaa275c4e109d6))))) (q (q (q (q (w 0x31d25cec1f50752 0xa1412c4b9f8e0e 0x301e33f872e97cb 0x1d3a612c3f719fd) (w 0x1d3e0fd830d03ea 0x1eba63ac0a300c5 0x98a63bc2db05a2 0x24e2131c3a9073a)) (q (w 0xfc43d74939874a 0x1aec38a43e787ce 0x1ce439d899e992b 0x343e26586a299ff) (w 0x26ee30080331375 0x30466088d0f0959 0x343e0f781ed06b9 0x25ea68dc2250c19))) (q (q (w 0x962692c9710e72 0x43c6574d378512 0x9f6001827c821f 0x101a43fc00310fd) (w 0xc43a44078006 0x2d0e0018b4290eb 0xf121e4c0030791 0xc5bb43c58006)) (q (w 0xf0600183c096ef 0x302a600c0031801 0xc48f4c0b8006 0x2b0e0018ac2923f) (w 0x4a2609c0031825 0xc63941298006 0xf1e00183c698e7 0x2f02631c00318c5)))) (q (q (q (w 0xc0074bc18006 0xb1e00182c6801f 0x523b5c0030ed5 0xc00c40158006) (w 0x28960018a248033 0x2d4a657c0031ab5 0xc6934b538006 0x24ce00189329a4f)) (q (w 0x3312549c0031525 0xc6274cc58006 0xe0018d96989f 0x21c26abc745123d) (w 0x46c1ad4d5b801e 0x363e17186a29b07 0x20d21ddc7530775 0x33140078d978032))) (q (q (w 0x21b26dbc51b0a22 0x37160078019002a 0x356e00c80151ab5 0x2a4a6fcc8650d39) (w 0x644134e118786 0x10145494e15801e 0x323a70dc455089e 0x386c1e18c731526)) (q (w 0x3c00a8d96991f 0xe741d487b29b2f 0x38b61d988ce9c4f 0xcfa453c1c1114d) (w 0x17d2719c1ef03d6 0x193c2fb4e358bce 0x72c0eb88f69c6f 0x38ee0e888f49c73)))))) (q (q (q (q (q (w 0x9f271ecdbb115d 0x2d8a71fc411081e 0x38440bc4e418bce 0x6400a801a82f3) (w 0x1c042bd4e11801e 0x1c0616a84208af7 0x9f270ac0151c29 0x308413e4e43880a)) (q (w 0x672722c3c91843 0x38ec4c44e4780ae 0x7ac67b89489c77 0x392e11a8d829c93) (w 0x1cf40e881791c35 0x390e2048e4282f3 0x393608a811b10dd 0x2b4a727c67f0e55))) (q (q (w 0x16fc6ad4e518822 0x1a142104e538b72 0x1d145a946858e56 0x38fc5b3827c96a7) (w 0x39561a4842096cf 0xf0272bc67f0d39 0x300670d8c0105da 0x386e08d81151399)) (q (w 0x129272cc1150035 0x318a238c51b08e2 0x396e18c8b7d1656 0x2e8619e83c71741) (w 0x27a72ec7350e41 0x14844b64a5194a2 0x16fc4b64e5f8a32 0x398e34386ac9cc3)))) (q (q (q (w 0x30125c3c071170d 0x19a413e4c058cee 0x2dd65ba8ba49ccb 0x21a2733ce071115) (w 0xd2472b4e698fd2 0x15a65b085689cd7 0x182217bc2f7170d 0x10ca5c3c67b0452)) (q (w 0x196c6b244338caa 0x39be35b8d049cdb 0x39c635184e50d39 0x3002739cb6f17f1) (w 0xfcc72a4c0183ae 0x39d616a8e569cab 0x1e6273bc1491399 0x36546244e7987e6))) (q (q (w 0x39f60f98d9a9cf7 0x20d25f5cbeb08c5 0x188273fc1150236 0x145c4b648999132) (w 0x3a0e20883649d03 0x3002742c51f0bc5 0xf8c20f4c0186da 0x5ee0a6817a883f)) (q (w 0x32fe240847d197d 0x2b5a743c0ab0195 0xfd456042d385a6 0x295e1738a569d13) (w 0xef26c9c1631b25 0xb7c3cc4e8b850e 0x14c2746c3e907e6 0x7e43a74e8f95d6))))) (q (q (q (q (w 0x3a4615e82c68e9f 0x3a4e1978e8b0661 0x3a3a74ac62b1315 0x17c442488410f52) (w 0x3a3e18685e703f6 0x369a74bc7d50ce1 0x74439b87d51ca6 0xdd41b789669d33)) (q (w 0xcac3f788869d37 0x3a7e38587209d3b 0x322750c39904f9 0x18c44bd4ea38532) (w 0x19fc33e8e6e9d4b 0x39be5cf872f0e5a 0x191a753c2ed0899 0x29143234ea9914a))) (q (q (w 0x8f4750464795d6 0xd3a750c6ed06ca 0x2b4635a86b115a2 0x390a0bcc36d02f1) (w 0x39c6574eab9776 0x3a8671f8ea081cf 0x2bca756c66504f9 0x6e446e4eaf95aa)) (q (w 0x3ace430869c9d63 0x17625fecbfd1b35 0x3ade2888eb58b7e 0x87c75cc7591c4d) (w 0x2de43e58b3e9d77 0x39921f5c3eb043e 0x199c38e47cb8e1a 0x37e633b8df89ccb)))) (q (q (q (w 0x10bc75ecb291581 0x17743ea8e529d7f 0x134e26989bc9ca7 0xf2439087cb0e49) (w 0x134e269871c8f97 0x1802741c23d1d05 0xb547134297852e 0xfc44d883e69d83)) (q (w 0x9ee33c827a87cf 0x11bc28e808f09b9 0x1041f343f18cce 0x10945bc82590752) (w 0xb8c3f487a9084e 0x7d419643e783f6 0x98e194826288df 0x2d6a4d8c1b915b1))) (q (q (w 0x1bb47414eaf9d5e 0xd601a8cbc9d07 0x2eba5a6c6d91699 0x1b746fa4cbd8396) (w 0x1976142865c9beb 0x388a761c6d90de5 0x116c25c4e238dde 0xe5e37083968973)) (q (w 0x2d4a71bc6df1c6d 0x1b846564b5383ae 0x2e9636f8ba4995b 0x2d0a647c36d191d) (w 0xd145804b439c66 0x10ce31e84329603 0x32fa425c63d1095 0x18fc13d4cbf88b6))))))))) (q (q (q (q (q (q (q (q (w 0x318e7198c6284f7 0x2c9a153c229054d 0x38cc5d04b278d9e 0x14c60fd85309743) (w 0x304222dc45b1591 0x339c6824ac988b2 0x8e01182629823 0x150a131c3db155d)) (q (w 0xf6c07d833d0daa 0xa7c31886709a0b 0x150426b85f90e42 0xa7e362871d0d8e) (w 0xbda762c7350df6 0x1b8c21b42f7838e 0x3a3e3718e8e886f 0x2dc2564cc9d1591))) (q (q (w 0x2b0410c88a50d7e 0x146470a42198cee 0x1c943868eac96e3 0x16c47444c9d8e42) (w 0x2bac3d285309d5b 0x1ba41b78d5e9d8f 0xd442aa860a9d93 0xd92765c7cd109a)) (q (w 0x3982766c6c50d9e 0x19dc5fe4e618b72 0x3b46145869c9d9f 0x2d9e71f8c3b16cd) (w 0x30ee28d8511001d 0x2be23b4c7690eed 0xf9c3f088a5158a 0x7ec1fa82e3084a)))) (q (q (q (w 0x2be60fc833087cf 0x2fb2757ceaf0845 0x2dbc427853f0aaa 0x14fa2aac8a5113e) (w 0x15442a98607163a 0x179c33b85551582 0x2a844da455587de 0x19d464c4aa1844a)) (q (w 0x3b4e33f8ad6963b 0x177e0e58e610bbd 0x313a76ac63b0ea1 0x16e42ee4c4f8ce2) (w 0x37262888dc89daf 0x9f276cc48f08c5 0x119a65bc3c7196e 0x119e00a8019001e))) (q (q (w 0x197276dc6e313f1 0x210c74e465d873a 0x1eca74ec1fb158a 0xe741d480251da6) (w 0xcac10080009da7 0x3b4a000c6e30fb2 0x947574ed39d82 0x32ae5628caa9dbb)) (q (w 0x19b41824eb39d66 0x14dc26e86731a5a 0x11b453e808f0daa 0x176c48588e91cc2) (w 0x10640d281af0372 0x10411843058a4a 0x8c638589bc8083 0xc160e083051189))))) (q (q (q (q (w 0x152425280f91db1 0x1d6473080cf08da 0x167c1f38ed31216 0x231429281d50bb6) (w 0x194034806f00da 0x25144e58a0b0c06 0x2b641d588e90dc6 0x10941858c14819f)) (q (w 0x1dfc3f28331027a 0x1e843d387a5158a 0xb8c18280cf04b2 0x284c4f686e303f6) (w 0x1bb430f838113f2 0x33e2b5861b0832 0x33e067861f1329 0x25f2182c61f12c5))) (q (q (w 0xc1406783e78c3e 0xc1629a896c819f 0x33a339c5190bb5 0x3cc58140cf8c2e) (w 0x46c0398c748f4f 0x1bea581c241091e 0x3b244b84c1586de 0x152263ac96712d2)) (q (w 0x39842ee4037806e 0x1cf4530890b0faa 0x307276cc9ab13da 0x1bc4628edf83b2) (w 0x258c76c8107027a 0x3b864d589ed0e7a 0xb1a771ce9d13f1 0x3b8a163c45105de)))) (q (q (q (w 0x25f477087790c2e 0x26ac4f6873d12c6 0x6b429288c485df 0x27b439e8ed90bc6) (w 0xbbc228c1a51356 0x33e067861f0ad6 0xbbe0f781ed06c1 0x10924c8c5251321)) (q (w 0x3b0601284231d82 0x3b8e04480f90301 0x3b962df80ab0341 0x367c773c0ff0a85) (w 0x3ba638585351736 0x3a462278e9108a9 0x9f2067c56d019d 0x29f44b64eeb857a))) (q (q (w 0x2ee2776c6cd0e16 0x3aba777c7210dfa 0x37ce1fa813f1be6 0x33a778c5530279) (w 0x15ac4f640cf8c46 0x3bd616f80249de7 0x1b3c36a8c871b61 0xe7c1d787b2990f)) (q (w 0x108c77a8426873f 0x29f43668d6e875f 0x99c7134d6f8cc6 0x99e3ac8ec1075e) (w 0xcba1d7c3f51d5d 0x376407f4db1861e 0x36342a486cd0a6e 0x21c2760c4730e7a)))))) (q (q (q (q (q (w 0x3cc5cb4ef581e6 0x3bde07989cc972f 0xea41958281084d 0x35065b78d409df3) (w 0x25c2517ca2f1c01 0x1b8c6bb4e018ad6 0x2b1430b89f91aef 0xc34086853f0f9a)) (q (w 0x33c30f89ab12c6 0x28ba77dc6230ada 0x114476c8ee107fe 0x15b477984190b92) (w 0x187c77d80cf0c46 0x27b2067c56d07ce 0x3944e14a2f8ada 0x3bf63668d8c9df7))) (q (q (w 0x33c07281931df5 0x7546e04eff8c36 0x5400c84609b83 0x11de23c8477097e) (w 0x3bc09a806904cd 0x2f44627426781d2 0x25b457a811b0d12 0x1b4429a8af10c22)) (q (w 0x904247846d0daa 0x185c46c85490a86 0x26544a288e90dda 0x39431183810ada) (w 0x28ba23cc0cf01da 0x15ac77f84790e72 0x1c8477e8c1688f3 0x75c7484a2f83ae)))) (q (q (q (w 0x28a472182c6982f 0xa861ea81810542 0x28a61ea8a3d0e41 0x3bca627c56d11d2) (w 0x11e477f873d0ada 0x31660808c5888f3 0xd5c39082a11195 0xa861ea873d03ae)) (q (w 0x11e477ec56d12f9 0x3bfe29a8b3a88f3 0x88c75d4f018e16 0x1f7c194826704a2) (w 0x1f445168cdb0f4a 0x284c4b1853f05c6 0x188c2b68a0b1356 0x3bc1a280e1021a))) (q (q (w 0x3a042ef422381d2 0x1c84563890b0e16 0x7ec196839b1dde 0x258c30989f90dc6) (w 0x15ac4f687390c3a 0x1f345b78ac5114a 0x15b447489ab0a7e 0x43418680ed0446)) (q (w 0x88e23c80cf1dfa 0x3bcc1ea873d145d 0xf5439e8c1684a3 0x15b412888e884cf) (w 0x33c076822301ca 0x94439d8c4e84a3 0x88c06780e501da 0x2e52067c61f1dfa))))) (q (q (q (q (w 0x97c3084223821a 0x2cfa128c6c50d96 0x22ba12fc3fd043e 0x312194c2e305ce) (w 0x11842a044798146 0x22b456e832a8c27 0x21763da885c8c3b 0xcaa43ace4310e9)) (q (w 0x2d1a517c259163e 0x173a324c5cf0c92 0x19347474a7394e6 0xcac1888cde958f) (w 0x2e5629a854095bb 0x305e36386d506b9 0x1132627ce9d0ef1 0xcea66dc2ff06e6))) (q (q (w 0x105a66fc373040e 0x35da740c26b04de 0x3fc2a34ebb8f7e 0x64007801508ca) (w 0x3bbe3338477097e 0x1ea43b38b2d1aed 0x7ec7478d9b1092 0x2cb6112830d0dc6)) (q (w 0x3a3e39084391535 0x1502781c4691135 0x15b44b14f058d9a 0x3c266f5832a9e0f) (w 0x1dfc48581a71dc1 0xcac65787c70252 0x10641cd83d30786 0x2652785c0ed128a)))) (q (q (q (w 0xf8c7218a2d1486 0x32bc770844d0eee 0x199438681a514c2 0x3c2c39287211d22) (w 0x99c0fd88e901da 0x3c1c2b6894513f2 0x32bc7314a438832 0x31a1e1c3c318e6)) (q (w 0xbcc03980a5814a 0x32766398c9c9cc7 0xcea748c0ed1be9 0x7ac0f783cf06e6) (w 0x8fc24a86109e17 0x7442e3423f8d12 0x14442ec44958bb2 0x3c3606a80fe8d13))) (q (q (w 0xc166c686890609 0xf3c66f86710e49 0x1762367c9bd0d9e 0xd9c4f44cdf8a36) (w 0x30563748c149e1f 0x2e5275ac5171d69 0x3c1263cc70b18f2 0x3c4639287210bf2)) (q (w 0x2c8e23b8eef1645 0x54789c4bf08c9 0x1e9c20e86cd1cca 0x2c8e23b8b230a82) (w 0x178c4de849f1e09 0xffc5504f158faa 0x39f64218e7c9543 0x366a78bcc6f196d))))))) (q (q (q (q (q (q (w 0x2d62125c6db0496 0x39341b24f1988da 0x3c6e1f183ef1312 0x210c60186770495) (w 0x219443c8aeb10f6 0x34443dc424b9102 0x3c7e36386109e3b 0x1c8257ac24115e9)) (q (w 0x8943234f219e0a 0x3c966ae89149e47 0x22b22cdc7b70b35 0x173e0fd85cf15ba) (w 0x19e633c847d14b9 0x344256ec6d10c01 0x14547434f278cee 0x3ca61928d9a9d0f))) (q (q (w 0x155e35e85570c0d 0x336a795c2d50f31 0x336e1e78eab0e76 0x1192106c20d19ed) (w 0xa5c10a4f2d801e 0x3ae075839e842b 0x1b6c14bce9d1ba1 0x1f5c75b8908873f)) (q (w 0x3cc608d83649e5f 0x1b1c639842b1951 0x367c7908ca98daa 0x3c82799cc8f0072) (w 0x1cf436783cf08da 0xfee1d583fa9e6b 0x2b02739ce731149 0x2bac5228bed0aa2)))) (q (q (q (w 0x3ce616f869c9e6f 0x3a7279dc2e51381 0x2041a04efb9df6 0x90479840818e46) (w 0x1ccc39d89aa9e63 0xba43a987ba9e7b 0x2bbe5778e6e9e7f 0x202737c3ef1299)) (q (w 0x1b3436a872309ae 0x3ec1ed8ccd0a92 0x135e4568a7e8103 0x2d72456ca7b0ce1) (w 0x18ac0184a7f875a 0x21f643e86f29e83 0x20927a1c0fd1885 0x3d1600a800f0032))) (q (q (w 0x26927a3c5330ab9 0x15827a4c977195a 0x18dc4ae48f991f2 0xf8c2cf872e9e97) (w 0x2efa711c35b1c46 0x47c5d34f4d86de 0x369e0eb8da69e9f 0x14cc6a58de31049)) (q (w 0x263c4ec8d750dde 0x3d167028f449ea3 0x29fe0d783f514fd 0x3d442dd85b71e89) (w 0x47c1af4f4593b2 0x1cac2d383e3120a 0x1bbc31f864319fa 0x3d4e2b78a0a9ea3))))) (q (q (q (q (w 0x279c7a98f411e95 0x3d142b789e69e83 0x3d4436a8d9e9e97 0x18fc52e88511142) (w 0x27f423d862b13e6 0x2bb46734f518916 0x18fc37181fb14ba 0x3d4c31589f29ea7)) (q (w 0x11ec7a8837112ba 0x33f27a8c48b13fa 0x20946ba859f1bba 0x122c24689fd1ea2) (w 0x1906320863f08f6 0x2f746998d9f1049 0x3d2c50585330c82 0x3d144f38f4112ee))) (q (q (w 0x9c2320c98f13b2 0x16e42ed4271843e 0x19ce2df8672904b 0x39ea67ec64f0d39) (w 0xe626eec3fd0452 0x32ba1ccc6c50d92 0x30d46058129077e 0xe340b781548253)) (q (w 0x134a0b7c18d01ba 0x14d438585231b1a 0x1a7a269c5d9031b 0x9e40aa469f9cd2) (w 0x30d62b6899c9817 0x39ee0f781f10dad 0x3d060e081af1151 0xd92605c0171815)))) (q (q (q (w 0x16dc2694f4580c2 0x86a7a8c73d1e97 0x1a2a2fdc2650bf6 0x1d405982cb0c6a) (w 0x8cc569800b0bf6 0xf4c215843d18e6 0x12dc37687210e3a 0x3d4439e870b156a)) (q (w 0x492059c1d903a2 0x2c19085fb00ea 0x31cc1198ad306ba 0x1c741e9842b087a) (w 0x1f022fdcab50e42 0x4041ae813d0616 0x3ba211ec875047a 0x15f4345cd8d1ada))) (q (q (w 0x1b74037823d09a6 0x22e44ef895501da 0x69455a896f11b6 0x7442fd8ec903b2) (w 0x10ac1e9839b1ea2 0x1c2c39e872118e6 0x33c29a868a847b 0x1cf43858ab5047a)) (q (w 0x363452189bc847b 0x2ad42e4856d12fa 0x3c2467a45fb8e7a 0x363423489d5056e) (w 0x275c36e80ed0a82 0x17ec4b788db13be 0x1c8438e839b0c9a 0x8f436386ed0166)))))) (q (q (q (q (q (w 0x1c2c55a84b11d92 0x24a2059cf510e7a 0x17ee4a2823d8ada 0x2ce7a88ec90166) (w 0x1c2c05984390e41 0x6342f140b38e7a 0x1c2c6ec80b30e7a 0x31d477e40b38e7a)) (q (w 0x2a6c1e98e96831b 0x1a2e39e87210e3a 0xf3c1088e43089d 0x3bba227ccf706ce) (w 0x113c6ec871d121e 0x113e39e80b30d16 0x15b4764890f1dd9 0x2512227c73d089e))) (q (q (w 0x3c82345c56d1d92 0x33dc1e787250bfe 0x13e46fd45ff8e7a 0x21d676085110f83) (w 0x2c8c257873d060a 0x3b24059873d0bfe 0x87445543058ada 0x2c9c33b8361113e)) (q (w 0x35453e89bd0d8a 0x270c79980ff0a6e 0xdb431a8c871426 0x3b244fc85e70e7a) (w 0x258c6278ee08bff 0x63450180ed0bfe 0x23a41a2873d019e 0x16c418289f903ae)))) (q (q (q (w 0x6942e4841914c2 0x3b242b6868b089e 0x113e549844c831b 0x3c3c1e78eab0e1a) (w 0xc140c68ae706ce 0x306a0c6c68b0e7a 0xc1c3ab835d0d8a 0x844721844d01ce)) (q (w 0x33dc18c83cf0e7a 0x1c4472483671266 0x91a182c36713d2 0x2cac1b0826b1636) (w 0xc8400886ef0232 0x8741ee8c9c860f 0x3cec12a810113ba 0x3a743bc87a1027a))) (q (q (w 0x236c1eec0ed036e 0x275415b806f04ce 0xc1c4b789551172 0x24cc182818d0e7a) (w 0x17fe243855c860f 0x1a2e2998de31dcd 0x236c15b806f07b9 0x25bc4aa88b913aa)) (q (w 0x24cc18382670d16 0x99e182818d0e7a 0x75c53d890f097d 0x24a46c5868b07aa) (w 0x1182183c73d002e 0x38146998d2717ba 0x2cc2998d8b1bc6 0x3b415088da87bb))))) (q (q (q (q (w 0x277c371829701ca 0xf744b7895513aa 0xc1c133836f0e7a 0x99e059818d060a) (w 0x2aaa14bc5bb0d11 0x35d470642a186de 0x378c59185bb1e8e 0x1a221eec6ef0a66)) (q (w 0x8523abc73d10ea 0x1c7439286cb0d9a 0x1d5c23b8d2b0cce 0xc14183826707ba) (w 0x8560c680b30e7a 0x323c1b68ca91b19 0x390c22742678e7a 0x1c9439086690e1a))) (q (q (w 0x1cf4106830704ce 0x8541b6818d0166 0x167c3448d2a841b 0x390c522872d0cda) (w 0x1bcc226887907c6 0x1c8437e870d1526 0x1b6c1b680b30e4a 0x275410a89290e7a)) (q (w 0x3b240c689df041a 0x994250854084cf 0x8cc569800b0436 0x10ac21e8c731952) (w 0x5e41b6826707a6 0x854494873d191e 0x32da0bcc20d031a 0xf3c5dd8eab1d4e)))) (q (q (q (w 0x63439e892902f2 0x1b3a0bcc21506da 0x39241e78cdb14f6 0x6210dc73d0e22) (w 0xd7c2dd842b14f6 0x1a2c19081191aea 0x86c1838c01191e 0x8340bc86ef1b16)) (q (w 0xdb40c680b30e7a 0x210c67a40b3842a 0x63631d872a82f3 0x34a2106c5bb0bfd) (w 0x186c6e242158b76 0x1b44308421b8fae 0x362a133c6eb0aba 0x6425f830588c2))) (q (q (w 0xe2908003002a 0x29dc2ae85bd0245 0xa5c00a43078dd6 0xf4e39e8f4b0c26) (w 0x8542b281d10245 0xf4a1eec013097e 0x3d2c05983dd0a66 0x1b1464543d38e7a)) (q (w 0xf4e70283d287bb 0x1cf47a58019001e 0x113c39e8296889f 0x17fe35a8c94889f) (w 0x1846090811908c1 0x3592334c3b71d21 0x1c92336c3b10742 0x764065468b8e9a)))))))) (q (q (q (q (q (q (q (w 0x2274115889e8d9f 0x179c31086771756 0x11ba115c64f0dbe 0x5441f0446f876a) (w 0xc8408c80e282a3 0x11942ae453b8a76 0x167c3ff475788c6 0xfbc37f86f490eb)) (q (w 0x22ae36d8e168deb 0x224436d8dd3128d 0x2ae442d48ab9156 0x2fe437949338ada) (w 0x1f7c3f18a2d15be 0x27a62dc84d2928f 0x197e3da88570cbd 0x266a42bc3ab02d5))) (q (q (w 0xeb40b54a43876e 0x826104826482d7 0x1a6a555c6e914e9 0xb8c0e9427b84f6) (w 0x49606a812483a7 0x29923a0c7411829 0x15b44b74a658382 0x120c3fd87ae95a7)) (q (w 0x366c60184eb0502 0x7c40f68c2a89d7 0x2c9e677872a83e3 0x370a595c6d90dfe) (w 0x20c42da4bbb899a 0x7c624581f09063 0x3400b848716a1 0xb8c32e4c018026)))) (q (q (q (w 0x306e2748aa88cbb 0x30ae2e085c3097d 0x38723e1c7c31235 0xf3c7924c4f948a) (w 0x33e419f4c75922a 0x322e0f5801303de 0x23ba647ce070fbd 0xfbc1fa88671a3a)) (q (w 0x4c00681ef002e 0x29ea64ac3e303da 0xd0264ec73707aa 0x347a654c91519f2) (w 0x362c42d4cb787ee 0x4c00680170ad6 0x34762b789cc99ef 0x11ec67a8aed17d9))) (q (q (w 0x15fc659855d10da 0x4c00680170e1e 0x193c36f853304f2 0x1b9c4158e7b1292) (w 0x15ac42d84730a66 0x33dc234856f128a 0x2bb6009800d002e 0xb8c67bc677125d)) (q (w 0x187c417882710da 0x23ec0918a750c6e 0x30042b1855d1856 0x216c70285330dce) (w 0x4c00680170ad6 0x3400b8d1d15da 0x30643034a758026 0x1fd42354aed8c12))))) (q (q (q (q (w 0x21ec5198b4c8feb 0xc8c1ba8c749803 0x2c7e58f82549833 0xc343df8ec70f89) (w 0x3b46ea88cc9857 0x30ac68ec30d0662 0x2b1e56386e303f6 0x2b1c694c62b1261)) (q (w 0x187c4368637104e 0x5c60c873710e2 0x2c7a563c013001a 0x19345638d1d00da) (w 0xc2459682251292 0x7ec371861f10da 0xdd41b7887110ce 0x4c00688270e86))) (q (q (w 0x29d44968637002e 0x1ba42f08d0e958f 0x2cb412d88671082 0x25243278637104e) (w 0x2b1c30f886d1d8a 0x3400b8a75125a 0x8945f345e18026 0x319c19d88670736)) (q (w 0x187c43685e1122a 0x209c5638ec51292 0x340f780170c6e 0x29d449681eb0026) (w 0x2b1e2cf86208bc3 0x3400b85e11055 0x30322f0c62b0026 0xffc75f4b1f83a2)))) (q (q (q (w 0x29ec0ba85e2981b 0x34762dd8f469833 0x3c9419f80fb07c1 0x9e40f581ef04da) (w 0x2c544334279922a 0x9e41bb836b104e 0x1784417861f10da 0x2524009800d002e)) (q (w 0x294434e42798646 0xf8632786770dfe 0x1e6452283e31a3d 0x222c37483711a1e) (w 0x219c15282df009a 0x2f9c1f08a5d013e 0x106c33b86ff01a2 0x187c436893b1246))) (q (q (w 0x20bc6d18911075a 0x4c00680170bc2 0x5c4a4827910e2 0x32a2068c013001a) (w 0x7bc1cd83ad0766 0x34a213cc1eb0026 0x3cec43940d181a2 0x3bec0fd81d50f42)) (q (w 0x20ac4e1887101fe 0x5c009800d104e 0x1cd431586911e2a 0xdc653a892d01a2) (w 0x178639288ad1e41 0x178419a863706e1 0x9b4348862b1386 0x24b406887351d8a)))))) (q (q (q (q (q (w 0xe5449840d194ea 0x216c44786db06e3 0x4c00b800d0ada 0x362c23985e0915b) (w 0x1a44456839b0bc3 0x6e42b6885b04da 0x3406889cd0036 0x1782491c013002e)) (q (w 0x128413245e184da 0x7ac6c58933066a 0x7ae2b6885b03da 0x4c00b800d139a) (w 0xb3417189110bc2 0x15b442d86911246 0x5c00980d1139a 0xf4c48e45e1801a))) (q (q (w 0x216c53a892d0bc2 0x3406889cd0ada 0x216a2f0c013002e 0x3444e6856d072a) (w 0x24760098017001a 0x1d443968b2f1269 0x1c8c36286fd192a 0x1bcc43c8a450bd2)) (q (w 0x362c48e882b0db6 0x15b442d826d0d22 0x1cf441780d1139a 0x4c53a892d0bc2) (w 0x7aa136c00d002e 0x24440098017001a 0xe6c45682cd05c6 0x1cf441781b904da)))) (q (q (q (w 0x273453a892d0bc2 0x5c009801b01a2 0x27c1b841eb801a 0x21ec519839b0dfe) (w 0x7ac4a486d90de6 0x5c00680d1139a 0x15b44e6426d8026 0x4c00b800d01a2)) (q (w 0xc1e24583068bc3 0x21e457589b506e1 0x7ac4a486d90de6 0x209c299830710da) (w 0x35741b3886706e6 0x29d449680d1139a 0x342f0885b04da 0x22aa136c0170026))) (q (q (w 0x150441584690c9e 0x3406889cd072a 0xecc2998013002e 0x9b441781eb1292) (w 0x4c00d85e110b6 0x332200dc00d002e 0x70421341eb9466 0xffc648426d85ce)) (q (w 0x8f4667801a860f 0x5c00680d1139a 0x19dc181401b8026 0x32cc1ca886d1056) (w 0x19a44668cbd0a02 0x16f444088650ece 0x22145b786d311de 0x6c43886dd0de6))))) (q (q (q (q (w 0x29d449680d1139a 0x5c00685e110b6 0xf4c4a4423d8026 0x216c53a892d047a) (w 0x4c00b800d0bc2 0x47c2058364847b 0x13427543038dde 0x33cc5f68c490802)) (q (w 0x1a3c0f8886d0cee 0x210c49d82731b8e 0x219443c8a4515d6 0x7b418188fb1102) (w 0x75c327834b03de 0x20ac04f83b7119a 0x1bcc43d8a33123a 0x1bfc2f0885b0dba))) (q (q (w 0x21c434880d1139a 0x219c05989490036 0x5c009800d047a 0x2da0f6ca75125a) (w 0x149403e81d51b8e 0xb8c46688731222 0xfd41fd8ae5059a 0x9cc0c181af1682)) (q (w 0x22143f48a75125a 0x178442d882f0de6 0x7b400d88710dba 0x5c00680d1139a) (w 0x73c5d740b78026 0x257c43981838a4a 0x216c4178a75125a 0x6c43886dd0bc2)))) (q (q (q (w 0x3406889cd03da 0x2dc4778013002e 0x325437788668037 0x4c006801707de) (w 0x216c0f6882f0036 0x5c00680130bc2 0x2caa05bc3050037 0xeb46d440d18cee)) (q (w 0x195438a41ed861a 0x7c6232861283df 0xdd45df423d8036 0xc163fd8aec84e7) (w 0x1f445b788511d51 0xfee60086f286e3 0x9d613a83931811 0xe9c1dc8e6b1551))) (q (q (w 0x352a1c9c5930b16 0x16dc6a544eb8b76 0x184e0d98a8a8bc3 0x29e2334c1af1515) (w 0x1eca347c4e30cfa 0x1c5a455c025180e 0x22b63da84330772 0x12ce3a285290965)) (q (w 0xee416c8d370e2d 0x379c1c9809e923b 0x28cc32786ff169a 0x219443c8a4510f6) (w 0x3a400343939102 0x179c15a8a689247 0x24ee03984789267 0x2aa251fca3f1385))))))) (q (q (q (q (q (w 0xee42c58a518b26 0x8945434a69874e 0xda543c10d14eb 0x13dc06140378076) (w 0x170433040c3819a 0xcb435d809e89ef 0x212442387671126 0xcb6370864f1b36)) (q (w 0x1246375849117ad 0xcaa572c5e718ad 0x35aa58ac0ed076e 0xa6401a4baf8a6e) (w 0xecc0de8426806b 0x2b960fd8ae497af 0x34d2600c5b70cc1 0x1b142c34ca98a6e))) (q (q (w 0x2ae460085b701ae 0xa041954d298a66 0x3b45ad4d358506 0x36b269bc30d0372) (w 0x34a407f4d5d8366 0x14e42a18d9f1e1a 0x35ae2b5896e9a53 0x349e6938487001d)) (q (w 0x30ce1f08c331845 0xe6c1f18e670e2d 0x30cc166845508a6 0x114e37f86df0c9e) (w 0x3262619cb290221 0x291c5d24d959b2a 0x3d1a6e9c6ff1442 0xb843094e078dce)))) (q (q (q (w 0x383620d8bec8c27 0x4144b98aa112e9 0x3a6c315861f1296 0x25ec3738be906f2) (w 0x2f12550c97f0c62 0x1fec3d88ce50e0a 0xc143d74e178ff2 0x8940e68d94860b)) (q (w 0x73664c885516de 0x347c34e82211095 0x2bac52288651892 0x1f7c3f285ad0b66) (w 0x6bc1fa842515ae 0x241234d9585c6 0x63c07f83df06ca 0x337c29b8f210322))) (q (q (w 0x3ba46ad8a7d08da 0x28fc75b8c870396 0x1ba44bf87351ca6 0x47c6b5418f9ada) (w 0xf7e6b589708323 0x2e9c2e08d270ac5 0xf7c643c5331c0a 0x24540c789710322)) (q (w 0x63e315837b0dd2 0x25bc1efc11f190d 0x18c448a818f019e 0x63e4bf837b0dd2) (w 0x365470ec62b12e5 0x23cc30f897515c2 0x25ac318897b031e 0x2da0c7c9691296))))) (q (q (q (w 0x321c56581171b3e 0x18c4550897b11e6 0x2de48a86e70a66 0x25bc4bf8e991c01) (w 0x3a3a550c18f016e 0x1cb44b8897b0dfa 0x2dbc452856b1582 0x23cc1ff8b8b0b62)) (q (w 0x89405b896f1542 0x1cdc74d861f12ea 0x2de4a5897f031e 0x2fa20c7ca7d1379) (w 0x2dc4bf8737053e 0xfbc1128218853f 0x942818f1c8433 0x194432986a11142))) (q (q (w 0x3124431885f10a2 0x19dc2d18647036a 0x64447945038bce 0x6461f183f506b6) (w 0x2b0445287e91c5d 0x25cc281821d0322 0xb8c10c89670c56 0x25d44a5897712d6)) (w 0x168c14f89690c3e 0x25fc05b8ec512e2 0xf7c49788f28323 0x8664a582e3122a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(1,8302016736099592421521),(3,1769950938648330244),(5,117658348609669),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1335409),(17,402911936794586907784554544737503779397650),(18,1819512527936544812),(20,7674638256168252850309),(24,1026920227353051177),(26,108312969576589),(27,1351813),(32,10847144912193109417993),(37,1612345298024325127),(64,1139542662422372509),(78,389300641935207681905832873525591345864708),(79,14020088513050473963580),(82,62870636662084321626095751),(88,68009715161149554038136982),(89,139103321989303),(90,113260906021007),(91,9187311813605742051380),(93,871539107576435612249766371343),(97,7637744768020833730696),(103,139103724535895),(104,563016481458937918),(105,37783211921949166332772384),(112,1491011),(115,633901773564567400001813487778),(117,262463238002875734110222065670),(135,1396163717401862163),(136,1396163716931960863),(146,963857191810539654),(147,117659959279767),(148,5192893613642961807120188782674079),(159,175926223011871),(167,8080475631340185878675),(168,623979815212817127169307402387),(169,232751467765222564116929134614),(171,1441187618913443871),(173,9445872500153832145056),(175,1108007568553713826),(180,1004416529646256264),(181,563003284097769503),(183,103914654621847),(188,15385107034411081965636),(189,8080394567646874599564),(193,123709487833233),(198,14094924821460748320806),(199,9445872513900076630226),(200,75262273855550116267221044),(201,1876116),(212,1135024764445753439),(218,4169428086951623770150),(230,4058747622507218919465),(233,37783101291024319976538153),(239,14429888645),(240,1616859344019447902),(241,1391642524783001622),(242,1720341),(243,138554573168781),(244,1121500773102297223),(245,1878069771674361916),(246,37781330218940160975044630),(247,114852565098911132782657613),(248,89070240841860),(257,10773132750418941878276),(258,59489240967483604169616134709516320809),(260,55617081735402543207481477),(262,1108009217821393103),(266,1153045214095073440),(267,1026915284316102788),(268,40878122041591410439880030692540162100),(269,981897982155554918),(273,100066162040855),(277,4612194981816908365865),(278,10846928735012546469894),(279,262474118076930293647676858374),(280,9445872508401713111244),(286,80273342496881),(287,9076838540037728886919),(289,1035946123473518759),(290,1035927981531660455),(291,1035923583082487942),(293,113945723119710775861354537),(295,72845455265533977341075596),(296,9261337508720391168169),(301,107599010140683813456879657),(302,1108003719927357575),(303,1396146124611772457),(304,115465624150921100168577086),(305,1139511872942481555),(307,8781690632659889864870),(308,1806001728584532012),(310,1441214007528095761),(312,2150098843603716459575852614696964),(313,1121520016703365301),(314,621520257145511745897668952232),(315,11806425149670295044137),(316,89618586804285),(317,61146779985817524438604509915531132972),(318,102266259734690),(326,126034501461787381667758092),(331,140752589611215),(333,77380587534761645697310888),(335,9187347842402761015348),(336,1153058408234492087),(339,13209264929289064030255),(340,86441664311034065799340054),(345,1396146124410445839),(346,1612345298024652847),(347,8412679160296561352741),(348,128452426897000134244352014),(351,846777897163571333),(355,633901771793504325789705044113),(361,33248928320056223494045713),(366,1441187618913361937),(373,277330607695589446404865884176),(375,1107986675685154966),(379,6383334645262242160775),(382,72845455256526777146785932),(384,33249260523574189116170278),(385,7932969247040450379935),(386,59485184138905808780496886024922054700),(387,170427993702431),(388,37783101291044110716018729),(395,14646976032994075500562),(403,14020088509751603486811),(404,756683909819277361),(405,1387141674136010772),(406,37783101291044111051563044),(409,3137905),(412,76473265985268412507922581),(420,210014908588079),(421,14020088509751603191861),(425,37783101291036414134501407),(427,1139540463197888669),(429,855785096552431766),(433,828761848849604741),(440,1400681613432176678),(456,981889732597473426),(457,933444573017660715312148398109),(458,1876183),(459,14020088513050473570349),(460,9113547359708362563741),(463,77380587052828648020451348),(471,287230501269316142261292228628),(477,262462633392378466706752110620),(478,307041168638452088749129302044),(480,869298643609600157),(481,5192923329041194462796328870584482),(482,851279847053607069),(483,1139514621721690274),(484,1139514621251829917),(489,9335065929423644672132),(494,138003139313814),(495,1108003718115377311),(496,4612194981816908087344),(499,127005673586740),(501,34155880939180379420876841),(504,1139536613564719249),(509,563016481660305500),(515,869299742987010207),(522,943345372953688209717109497897),(525,13245325257006199382081),(526,15369216133),(527,11806776430441095626784),(532,210014103412795),(535,11437445230550093045801),(537,309519165997544756919495245870),(538,4464634509785517293576),(539,10957829906074121445417),(548,1400688211173105726),(551,1139534415212937409),(552,9335169459981761642529),(553,633883637574033570398586331237),(555,140754200355000),(557,17614360255194815450199064448174727207),(558,13577312605486631624745),(559,196820165517379),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124809201172684),(565,178125984538628),(567,93091900318791571029205033),(568,1013422629388877957),(571,125908712800453),(572,62870046294216368882516103),(577,1468220762757849094),(578,1468229558850871302),(584,1040455223410835663),(586,633893310235212324460085911713),(588,1035945575865442438),(598,15053020595190753755202),(601,132506252222609),(602,8523395679379461947524),(604,3763487110841554223108),(605,986377388634980484),(606,1112492474403037348),(607,119860593524899),(615,129661279064764051601522700),(617,1153060607929073883),(619,250084442072927238925756735520),(625,1657386791655301168),(627,896315842521899142),(629,9076811512392852299911),(635,1108005919286091926),(647,1896106156053831718),(659,616563055420211393316076634262),(663,126035018222850515277332499),(664,7261835529744121302002566739337220),(669,968374535534575763),(670,196828688343107),(671,1396151622304178198),(682,34155954888303853835837493),(683,13208364209366274596947),(687,122060220711062),(690,123709488226454),(691,1013431975908991133),(692,519971729532320152977977012202963535847468),(701,126035128804232467466305562),(705,27649843316),(706,4464634543874539012166),(711,1715907196182986784),(717,307041169708493860410606764060),(743,1032535083778702085162237501446),(746,7268863929742976516229),(751,633900261816902501809832304760),(752,9076811514592211124359),(754,2150190453584585897409895756611588),(756,1080994217999245484),(761,170982246301758),(765,16644751523),(767,1711436585126035507),(775,9076622340864584368191),(776,7932987261437885997188),(777,4612077867331848757265),(780,7342691439533838475398),(782,126041880344071047817273380),(784,1720443784716410974),(788,1607853794032148542),(797,1612356293946564646),(800,7181353014),(802,2150158270771006118243477641109550),(804,419277062472383463901305051500603171536937),(805,11806479210458210877493),(814,2515288684753360269625641346121769),(815,307042076882518952194490089516),(816,1108007568822427798),(820,562997786539589663),(822,2535563672459985595237813312790574),(823,1135039063399366828),(824,1080994217999302828),(825,1013423726350557329),(828,13208377720165559361615),(834,63478060952963170955203656505872597052),(836,140752589668559),(837,76473708756679523212722364),(838,131957436235950),(839,14094969865704030462000),(841,13134644792563942072388),(842,118210789040263),(843,74960485212607560323203220),(844,871543943833138935718927015968),(847,11843318662559812943920),(851,1724914395572043808),(853,79404835863499279131119564592390098556973740057733994017884307494),(857,1387154319325175837),(865,15643388477438490722354),(871,68009752068149049088393352),(873,170427993727007),(882,262463237744594295481530769412),(890,37783101282017120587538480),(896,11806425149670295044143),(897,14020088509751603200059),(900,32039854985043497856811012),(903,138555311210682),(909,8412562077158187901096),(928,136905372475575),(932,8782570580117619737042018246213673),(933,3800484172986658979881),(935,51509734935509093791522631834990166022),(936,1720442135448969278),(937,1751958533056086060),(938,1787965337157812228),(939,74357129229031411410845828),(940,1823994134176776196),(941,3318039),(942,1842008532686258180),(943,99516138307731),(944,126035128903311657187844116),(945,1697892797337960480),(946,7932955736241568268438),(947,3547445),(948,1265541735216627734),(949,869296994543485073),(950,3318031),(951,1400688210098970655),(952,3481873),(953,3547409),(954,16644210785),(957,3449113),(958,1265537886321950728),(959,3514649),(960,3547417),(963,3318043),(964,9187347846801680384148),(965,1787965339640979460),(966,3383583),(968,3514655),(969,3547423),(971,262460819671553603842240454660),(972,262460819745340580137078677510),(974,3252519),(977,3449129),(978,3481897),(979,1286291),(980,3547433),(981,1769972931565568044),(982,14352044320389790793794),(983,1783483730447679532),(984,14499618272979467206722),(985,1819512527466643500),(986,1842030525603495980),(987,12876304794493026664514),(988,14942340130748496445506),(990,126034501605920164077404172),(992,122609506836613),(993,1391681010844213277),(996,14056905428455328612372),(997,9445872502350774812829),(999,11363757332347545362452),(1002,140752589529248),(1003,1080983771162443888),(1004,11363649248705133256724),(1006,11437445232199360487465),(1012,3547457),(1013,3187015),(1015,140754467790909),(1016,3252549),(1017,3318085),(1018,224305472905220),(1019,3219805),(1021,3252551),(1022,3318087),(1023,68727597678654),(1024,15385134060406556999730),(1025,15532708012996233412658),(1026,14610298737421724516418),(1027,1333122117302255623),(1028,24093073524),(1029,3252569),(1030,3318097),(1031,3318105),(1033,3318109),(1034,2810177),(1036,1612380482732572742),(1038,3514711),(1041,131957302001805),(1042,1013430326641557663),(1043,756685010740740136),(1045,1026900988382969956),(1046,2515281262251981717995589676318748),(1047,864771401797632064),(1048,2150173131189928875084353894891550),(1050,1134987379439861884),(1051,127008492937366),(1052,9150553421901131186296),(1053,3514721),(1054,1080944183911415920),(1055,1589822349669490710),(1057,3416421),(1058,3449189),(1059,3481957),(1061,279807395833728110513388732462),(1063,3449191),(1064,3481959),(1067,436884901539864605),(1068,13540387581146570522690),(1069,963850593599782998),(1070,277332120402588641210264829996),(1073,34156213174254881468710950),(1074,3481969),(1075,819735405523927094),(1077,114852565098911132782436397),(1078,1035908187637710950),(1079,1008886589873487968),(1080,810728206269186100),(1081,657604719426961424),(1082,122603936096318),(1083,557135889458790364289495687303),(1086,25569468532),(1087,4422080338314117699579800034803847),(1091,107605761626495690282967060),(1092,1031448572636463213),(1094,1715933587817988144),(1095,4464634519132641296416),(1100,1607853794032148574),(1101,13134568224770857803817),(1107,702640711069343772),(1109,1000371008327802053104945807404),(1110,37363872916020383205422857533858124810202204454941),(1114,1396163717603188789),(1115,4464634519131835858975),(1120,113945870734200160901775437),(1125,16845930644),(1132,10872848518),(1138,63475357754257671850197139),(1142,20737630324),(1148,74357129229046807124172950),(1149,711649014467035166),(1155,17614319690372888063741565640026431525),(1159,140752589545632),(1161,101167217836179),(1163,14020088513049668231213),(1164,10551960984264655495182),(1165,1711436584387518493),(1166,63144333702548071196066948290088935432),(1167,77380144655275140729553056),(1168,1134992872366907445),(1169,14499438108649581494276),(1170,6198813155830516449320),(1171,4612235513113841639501),(1173,1441187618913255455),(1175,495449289687171103),(1177,108210667235642776568061984),(1179,20871848052),(1180,11363757363134139375652),(1181,7674566198024459092103),(1182,1720442134777831503),(1183,4464404828953770197021),(1185,14094443002827449352254),(1187,1445722005000609814),(1193,68915560935102388437680265),(1199,4464634545521256022033),(1206,1117012568181407864),(1212,210015110160455),(1217,36574285980730748135792669),(1218,1459208065340842005),(1224,140752589152401),(1228,1008928925903593630),(1229,4612194980714644938793),(1235,114852565098911131977130029),(1240,279804976653788186213557182484),(1242,13208377720165559099433),(1244,562997785868541983),(1245,71335072983970160288530573),(1246,9445872513900076630220),(1247,732949363068065805943653335046),(1248,1333091880732491793),(1249,1153060608935755924),(1250,309519165702383328294594666525),(1252,114362498031749),(1254,1116972980930379896),(1256,544968543952085012),(1261,10920792269752002215943),(1268,1153060607929049247),(1274,14094452012774811615326),(1279,1720513053948960862),(1284,10920981434130827100168),(1286,1720442135247331383),(1288,93091014645392451370721300),(1292,1108003719927685279),(1293,139105000063037),(1294,9076653869361651949718),(1295,210015110283326),(1296,1720443783440949279),(1297,210013029818430),(1298,6789217068525882196125),(1299,287236245327382477558554165316),(1300,1153060605781057684),(1301,3383639),(1302,3383607),(1303,18135842865286575351300104),(1304,1720443783642275871),(1305,3416445),(1306,4464634519132775612448),(1307,837758051981418645),(1308,1396183508611162134),(1309,14094708639879789994006),(1310,2056340),(1311,140754468864148),(1312,1396149973036736534),(1313,4612194980714175078429),(1314,3383679),(1315,3137917),(1316,37783211921961261162004511),(1317,14094073989),(1318,14094344325),(1319,1720435536634175550),(1320,20771337599841348607198328976205774877),(1321,309521886338996907253506474064),(1322,11363716799950764785693),(1323,279805582186631672750512799761),(1324,1157562001754161216),(1325,9297884160865784561694),(1326,1612349146651205702),(1327,3137913),(1328,9150310206077084893214),(1329,3121473),(1330,1441187618913329169),(1331,140753663434974),(1332,309517049787010571166800003101),(1333,176479804309566),(1334,7932847631706153353351),(1335,2548021),(1336,227057339318366),(1337,250083535267882063511752671273),(1338,11437445226701668032534),(1339,127008023134358),(1340,210015110414430),(1341,1153060606586691772),(1342,1720525),(1343,37783433390988081605550111),(1344,122060220391559),(1345,1720442134173589559),(1346,1720443783441031223),(1347,11437445244293988393001),(1348,1855518784765689888),(1349,4612077867332318527519),(1350,1153060609539449013),(1351,19647332212727234408218646),(1352,1112492474403037332),(1353,869296994543542434),(1354,1679508),(1355,1441187618577842208),(1356,8855450585157538005104),(1357,140753663434912),(1358,11363739315200122454036),(1359,3023207),(1361,210014103388211),(1362,1153060609002873020),(1363,1080943079768596521),(1364,262470492037476332793191841836),(1365,139104932602039),(1366,140754199961781),(1367,846777897163399315),(1368,103366442524819),(1369,968383332164452484),(1370,1153060609606557877),(1371,14021128846212858519629),(1372,1761428),(1373,4464634519132641165343),(1374,1153060609606459549),(1375,58337607596435821894566047),(1376,1720437186975481918),(1377,105015844151461),(1378,3416373),(1379,1720497661591560295),(1380,1010270297401675909507230244912),(1381,1108003719927292039),(1382,13154623635),(1383,13758603411),(1384,4317033565835585962006),(1385,117659824758836),(1386,3137857),(1387,4058707070319363227680),(1388,279804976653788186213557207060),(1389,37783212016545651845988432),(1390,1062975420302393508),(1391,3449209),(1392,1080990366486618164),(1393,262474118076966323544475885574),(1394,31133566403653505653219348),(1395,1139548159779283125),(1396,945894395664112099661947134046),(1397,3383655),(1398,108210888628097960200814670),(1399,520010609654045721441113770155148130418719),(1400,950360688727212182),(1401,210013029646387),(1402,8523251547150365376647),(1403,4612194985665198800944),(1404,93091567993669817861308421),(1405,37783101291024319976439840),(1406,36572293687334791498874900),(1407,7932928714643804045462),(1408,64987068543702455215636612),(1409,1040432129908023431),(1410,4612235510911798231069),(1411,115465624191453496815050790),(1412,309521886338902304169849552916),(1413,37783211921949166198513696),(1414,35061247115800046077214740),(1415,68727597457458),(1416,1711436585662906428),(1417,1711436585663037500),(1418,1387177408263913501),(1419,100615985537171),(1420,2398324455052759318560),(1421,15503909014),(1422,13208945173718607781929),(1423,9445746393866908999839),(1424,950360688592978068),(1425,9445872502353727963316),(1426,136903559872598),(1427,549505682778210366),(1428,3137847),(1429,68727597809726),(1430,3984960646211910934569),(1431,15503908959),(1432,1337631218984419376),(1433,11363716799950899028004),(1434,15385147574505182167100),(1435,7708197100478817968404084289929252),(1436,1121496924677243028),(1437,9224371956382669463709),(1438,108210298332287599078989862),(1439,1396149973036736550),(1440,544999330948710431),(1441,74355727132377067642077332),(1442,210023566000190),(1443,10920927384338698674214),(1444,37783396497476294015180829),(1445,9334881264245931221125),(1446,1711436585998581852),(1447,1396151622304178214),(1448,5132058759699407531524040141357188),(1449,72846082535910472508784797),(1450,8855464076159572877366),(1451,963857187447693335),(1452,1008926177124515936),(1453,287221736446443471758726266900),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,262470492037476332793527459884),(1457,886453927976544622506294968326),(1458,6789217068525546537093),(1459,4503148070054836992469201363058833),(1460,114852565098911131373248581),(1461,1441249191900200992),(1462,846777897297813668),(1463,3547447),(1464,68010121075103512023670824),(1465,8449437548707872874653),(1466,7708197100478817968404084290191428),(1467,869298644079460514),(1468,89464680070542517336350758),(1469,1121499673590669445),(1470,828761849185280148),(1471,1860038327513047062),(1472,1121499673590669476),(1473,1121500773102297238),(1474,11437445230550092947487),(1475,13208377720165357772847),(1476,1396151622304153631),(1477,170427993604127),(1478,963849490866184201),(1479,563016481660174396),(1480,1121496924677243037),(1481,9187442420738211446838),(1482,1794244),(1483,846764701547470995),(1484,62870636653085369849487502),(1485,1126035161940942995),(1486,11363487112520941248532),(1487,210013029621791),(1488,475426708082689692630238068884),(1489,8080520668986331078804),(1490,14020088513050473963612),(1491,135254830145686),(1492,210013231210558),(1493,4612194984565821653040),(1494,4501514520122959978537),(1495,13154820243),(1496,1212485),(1497,14430011540),(1498,1441220604597764125),(1499,4169459608299785142320),(1500,1720442133703827487),(1501,269902968640626434001976442908),(1502,138553766912117),(1503,1121520016703365304),(1504,633883637795502616463772221585),(1505,2150185509078721687470102641188901),(1506,1720442135448969310),(1507,2150128559605231334346751075393563),(1508,614087781132905173920030982280),(1509,3137895),(1510,1121531562246545592),(1511,9150242661430939549736),(1512,105565935476894),(1513,1108003719121903763),(1514,13171538285660035973180),(1515,11806479192864883712017),(1516,1108009218089869510),(1517,13134545706772720951337),(1518,118210789040275),(1519,9150553435095270719608),(1520,15385147566807594008612),(1521,140754468380829),(1522,10920963408737201324040),(1523,4612194981816908087334),(1524,1139547611432755384),(1525,609126650177158998776142250116),(1526,1612350795918647366),(1527,33551491928950896100589612),(1528,569516195697485668369336287366),(1529,20771479608898944531284343423091736617),(1530,4612194981816907989030),(1531,125356406153333),(1532,1396180210076278806),(1533,272377942098623948079652716566),(1534,287236245327382478658266857508),(1535,1612350795918622790),(1536,1108009218089869462),(1537,1657386792527913008),(1538,1612356294147891270),(1539,1720437186371239983),(1540,609136019573626447386241253544),(1541,89620802142363),(1542,34155954856761063452778527),(1543,1153045214363574432),(1544,484581366593517631974580296715522227421220),(1545,77378373745326614956466321),(1546,140754200043703),(1547,950363987329343654),(1548,633901772974177020648606638229),(1549,2150170653798176453410861072367660),(1550,140752589160593),(1551,2941237),(1552,465518049390865852198492020884),(1553,4612194981816908103728),(1554,210013029621815),(1555,37783212016548400020979760),(1556,139104060145843),(1557,93393320049403090404974596),(1558,115466288269738199998799927),(1559,9150670494044522881063),(1560,1013430327111630998),(1561,1724926489730007071),(1562,117660630065216),(1563,1761301),(1564,8301827554674377605256),(1565,123709689569413),(1566,9076667383459068944534),(1567,1616826354777866278),(1568,9298023808193663434908),(1569,8449437547608159715461),(1570,1153045214563803169),(1571,9076626847213997645974),(1572,1612349146651205670),(1573,8523251547150365376687),(1574,8523251547150365401238),(1575,15237573616966830579743),(1576,1337629569381580838),(1577,140754468921532),(1578,421967749342159459622661963987299036446724),(1579,30528992813381748808515604),(1580,828762940978290711),(1581,6936718953624775065733),(1582,1612345298226036774),(1583,140754468610253),(1584,8855301943827497287845),(1585,74356022284786947610296468),(1586,1396149423549374502),(1587,1121520015226888373),(1588,9298239956233342033961),(1589,6494006103054195196039),(1590,1026940575633997924),(1591,1153060609002479789),(1592,132506252222621),(1593,1139516821281816738),(1594,1139516820946182196),(1595,14610330271413866733609),(1596,140754468774107),(1597,1720443782971269151),(1598,9297978754048064987190),(1599,9298194926832661831741),(1600,1950094376940470304),(1601,1720443782971244575),(1602,125355601207437),(1604,4169450602747180384273),(1605,101167217795100),(1606,140754468831293),(1607,1445724207446810686),(1608,1396149973036711967),(1609,945865335302799494),(1610,1108003716772405311),(1611,14429618245),(1612,13208364209366676987945),(1613,11806425149670160670752),(1614,9335174010317412245661),(1615,1657386790648406055),(1616,1139531116677685405),(1617,7932901679850289528979),(1618,14942340134597927993410),(1619,9150454357554480742416),(1620,1482899),(1621,15385071001762416369684),(1622,14020088513050138124341),(1623,1085473625552068770),(1624,170428463505427),(1625,15503966423),(1626,869298094457921700),(1627,210014103363639),(1628,968383331761438748),(1629,1026918033095172228),(1630,1013428127618293917),(1631,262474421489161483201370275844),(1632,13208332681418425950249),(1633,1720435537305067551),(1634,123709689569415),(1635,936862535100989575),(1636,1711436585461653564),(1637,108207052178234428816678950),(1638,14094344349),(1639,14429888669),(1640,9150589481488032718968),(1641,1117010917370093688),(1642,13909331475865652240404),(1643,563003283426557983),(1644,115758115495227372037423126),(1645,76473450290564168848580770),(1646,14020088509750529450013),(1647,140752589668557),(1648,1711436585461653596),(1649,869298094457921684),(1650,14610298741271156064322),(1651,1603345246199783460),(1652,13909308940825890578473),(1653,122060220457095),(1654,122060220211335),(1655,25703686260),(1656,178126320082948),(1657,1720443784716410942),(1658,13134604257418516668484),(1659,4169428084750654242847),(1660,99515802632220),(1661,13134604253569554685988),(1662,13577366650333441073200),(1663,1157564208629153856),(1664,210013029670971),(1665,389329884951174371177438968872876080545810),(1666,139100570427549),(1667,1441220604597854240),(1668,127008694296791),(1669,108312969494662),(1670,11806479192865621934111),(1671,1107989974287311011),(1672,210014103625815),(1673,1333121018260430853),(1674,8449626711987856973988),(1675,7932969250889076744342),(1676,9297974246605583335548),(1677,13208364209364596613161),(1678,1108009217821368518),(1679,210014103388219),(1680,1396146124410372127),(1681,138003609215111),(1682,9482765963555997745204),(1683,981902929958592674),(1684,1013430327111483548),(1685,981902380337037398),(1686,614081130122138649675026276472),(1687,19647332181198188725927944),(1688,74961592138865116760277112),(1689,118211594346631),(1690,1387137825576951828),(1691,35061247124809994245414941),(1692,114362968227976),(1693,549495783079452719),(1694,4501428928088392564768),(1695,36875705778900111823470621),(1696,170982246170686),(1697,1153045213557817503),(1698,1859789),(1699,37783212016548400759275600),(1700,74961333834901890245099640),(1701,1108007568553951367),(1702,1616818657256849416),(1703,106115154485405),(1704,1396148323769270294),(1705,68010268423848631332905102),(1706,13208332683068297371689),(1707,72846082535909922618753184),(1708,122060219670551),(1709,981897982156111924),(1710,11806208975237504294929),(1711,1139547611433017528),(1712,1035950524204638342),(1713,1153058410314866869),(1714,262472003526792244406432153644),(1715,72845455265533976401526924),(1716,1715907196317302832),(1717,117659824562228),(1718,15436906723),(1719,139104395993293),(1720,1914091970952470598),(1721,7010591510958125006983),(1722,122060220588179),(1723,11363649242107862130708),(1724,68915560935102388437680260),(1725,52896666541324006669254792),(1726,135254360244374),(1727,94569275629716),(1728,815243901531111464),(1729,7010591510957521100935),(1730,4989943235330579381132507864924200),(1731,1724940787072729168),(1732,4501514520123564343376),(1733,1761476),(1734,1876178),(1735,13577312604387119996969),(1736,1035925232349929606),(1737,708130115659372115451963482134),(1738,279807698139019523464284676127),(1739,1135026966690889852),(1740,74355727132375418374512679),(1741,13134604257418516668452),(1742,1013428127551463609),(1743,1720453),(1744,1396151622304153622),(1745,4612194980714980483113),(1746,117659019255848),(1747,1121520017173127325),(1748,19647332235249081641074710),(1749,11806208971389683367967),(1750,11806208975237504303121),(1751,1286277),(1752,11363716799951167463444),(1753,4464634542774893166660),(1754,139104395993310),(1755,1135030815786934396),(1756,1441187619047702557),(1757,123709957603473),(1758,123709957578897),(1759,1441187618913443888),(1760,9335137992517186986129),(1761,262472305979671133941301526556),(1762,1035947774888738918),(1763,123709488226464),(1764,123708950970527),(1765,15369650324),(1766,9445746389465640984721),(1767,1040449725517054102),(1768,27918278772),(1769,37783101282033065653624863),(1770,1153060608667033757),(1771,136904097587350),(1772,1153060609606557853),(1773,13577312605488510918735),(1774,4501501006575768625199),(1775,1441220604597878813),(1776,15385107008019447037972),(1777,1761413),(1778,136904097587335),(1779,1697924137312157775),(1780,1067476821644779680),(1781,2924853),(1782,93091568047714663261249556),(1783,1108003719927685270),(1784,936857587298771077),(1785,232759023920575084564675026964),(1786,11363739317949035880468),(1787,123709487833223),(1788,1914091971288031280),(1789,13960265861),(1790,1153045214564442269),(1791,15369691284),(1793,1616828004045307942),(1794,1761485),(1795,136904097587398),(1796,140754468626620),(1797,14698111124),(1798,4612194981816908169281),(1799,1153045214564720799),(1800,981897982155915292),(1801,15503908887),(1802,981897982156013608),(1803,7748690115536696318428627797114946),(1804,63473172402018691619650015179443634207),(1805,9150409306713055330424),(1806,136901278072884),(1807,342311508388257798),(1808,175926222913567),(1809,115460348701911729183047790),(1810,13134604253569890099245),(1811,14905446628856040955950),(1812,15089914069593136472110),(1813,2150190453584401461496005454520324),(1814,6198808639032118452264),(1815,1441205211435089968),(1816,25233924197),(1817,101167217795220),(1818,13134604254669603110948),(1819,13134644792563807584292),(1820,1013398437381013534),(1821,7121262956101197283358),(1822,8302034724656288956432),(1823,860288145685758111),(1824,886453927976558133305177079814),(1825,869299743725289634),(1826,626450254497965287935378170004),(1827,67102393472023290715431047),(1829,7010591510957722427527),(1830,8264965591174996852832),(1831,1720442135448633391),(1832,6789226074075533926550),(1834,14094753691269427855407),(1835,1657386792527462447),(1836,55314223014629288371585052),(1837,74355727132377067843403924),(1838,1139548161390158012),(1839,9150598490336890331256),(1840,9150598493085333971064),(1841,8892267488467496304775),(1842,1153060609606852813),(1844,3023169),(1846,20771398479259925756917312190813782062),(1847,819747495520755752),(1848,1657386792527716400),(1849,1724942982874325014),(1850,1657386792527601711),(1851,74959267587872811111186552),(1852,2150096369234905888835677150568454),(1854,15385327715191205191781),(1855,9297983259302731743356),(1856,105015575683230),(1857,8523220018653901873302),(1858,1153054010859167904),(1859,7637744768021773295752),(1860,14093821435703147896863),(1861,307041168638452088749129244700),(1862,2292174748148336360236650099695622),(1865,419248481433552829839782970026420777222164),(1866,136901412290614),(1869,1121502422502916148),(1870,126039962567257065372590100),(1871,140754468692156),(1872,41543060570417834259477853543242899606),(1873,62870636653088118829883534),(1874,136901278171188),(1878,14093821435702678134815),(1879,287230501269325153310246961172),(1880,1008892084880941089),(1881,279807698323486957053413761044),(1882,1153054010859184287),(1883,140752589545631),(1884,2150098845719558045365482201071620),(1885,15200572009439448866836),(1886,1400681613432176702),(1887,34155954856764911877791785),(1889,25233956985),(1890,139104932864184),(1893,125732085710601214736392230),(1894,1130507972356915350),(1895,35063018219430295808376868),(1896,13577312605485356417069),(1897,1000289707808124493122297569312),(1898,115465624150921100168511526),(1899,1153045214363123871),(1900,9335169459981761642526),(1901,1117018059967471669),(1902,67128366809123975659019971189421637652),(1903,140752589430929),(1905,846764701413154949),(1906,68009715161141307633746065),(1908,76473634906643484990931100),(1909,860289795288826018),(1910,1139548711078707320),(1912,10330604571072852557832),(1913,136354475212887),(1914,6641535013599545688116),(1915,9150292207624044707960),(1916,96725429056282854917668884),(1918,136351522152500),(1919,1126021967331451037),(1920,1139532766213562525),(1921,13134969048988199067689),(1922,2056388),(1923,136350716846120),(1924,1607818055877165076),(1925,1139516820744904867),(1926,810733704968315012),(1928,140754468774076),(1929,65894242622850078675615876),(1931,9445872508948314439842),(1932,1008926177124458592),(1933,4990027413439234782682563431899199),(1935,8781690634858644684966),(1936,140754468503740),(1937,15237519568273140015145),(1939,1720437186975457367),(1940,881448370804920226186556514355),(1941,18777495536829660305784121529328787462),(1942,65894242622850079749456006),(1943,77380107905921424382885918),(1944,74357461157846294518292615),(1946,76473413554725098937032873),(1947,15237519568273610039358),(1948,13577312605488510672941),(1949,1333127614860394513),(1950,1157564208629350464),(1951,277330607474187983474303238160),(1952,86871082803233),(1953,1031425481885761669),(1954,74356280566225577106915463),(1955,135254830145734),(1956,114855037223830736656498795),(1957,1153060607929049303),(1958,1121520016703365303),(1959,1108007568553730207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8644b383ef0399 0x25bc373862b12e6 0x18c44bd8ae10322 0x25c44ba829f12d2) (w 0x252c05b8ec50c3e 0x1d5a05bc63712fe 0x64625a811d022e 0x2cf210cc00901fd)) (q (w 0x2e1214fcb6f109e 0x1e0409e44b587fe 0x29f41068d5a8a07 0x191e68486e70a66) (w 0x2a860d783f51901 0x1d0c5c282a112cd 0x2cf431b894a967b 0x2dc67988a516de))) (q (q (w 0x3d344b34b3d92ea 0x191e3238b3d07fe 0x191c59ece0f11e5 0x2dc3a1822b0b3e) (w 0x3a944a589751c3a 0x2cf2323cbbf06f2 0x25cc115859f0b62 0x25bc318897b0e86)) (q (w 0x252c05b89750c8e 0x92a323c6370c56 0x1bbc7a7424b8c9e 0x2efe14b8d5a967b) (w 0x194c60182811b35 0x8ac4a54c818db6 0x18c431b897512f6 0x18ac4b980b70c3e)))) (q (q (q (w 0x122c5f68974990f 0x10544a54e0188f6 0x187c4ba8ae10c6e 0x25cc4bd864f0dbe) (w 0x9c2707c0b70c56 0x39409e42718626 0xfdc1fe83ba9c93 0x394e1158e1c8777)) (q (w 0x187c4ba80b712f6 0x25f431883791296 0x335c56588f29ccf 0x17d2735c533044a) (w 0x324409e86bf049a 0x22745b787811086 0xffc0d88a31114a 0x47436f88f319ae))) (q (q (w 0x18542b189730202 0x21c47358975092e 0x367c07280f308d2 0x23442998ab90a82) (w 0x93637380b70b22 0x15ac4b78b2f1ccd 0x196463285688c2b 0x228438a87190cb6)) (q (w 0x21344288b6f1466 0x15a636f86ff10aa 0x25ac2b489b51d49 0x25d411280b712ee) (w 0x399c2d085a50c2a 0x252c2b5896f049a 0x15a64be8e9b06f2 0x1cac452829f113d))))) (q (q (q (q (w 0x2b440808dd6853f 0x219416d869c90e3 0x1c54282889316c2 0xff421988711a8e) (w 0x25ec570829f07ee 0x8942b489730c4a 0x16842d2861512ea 0x25bc1268e670b3e)) (q (w 0xde474d894b0ad6 0x2dc37f897712d6 0x383c38a456992fa 0x16842d288710866) (w 0xff41fb896b0b3e 0x25ec05b86ff053e 0x1afc29982048c2b 0xdc444f884f0c12))) (q (q (w 0x89405b861514f2 0x35ac12686e712f6 0x8164be863112fa 0x180c102863115c1) (w 0xf9c4ba420592fa 0x23e2102c205049b 0x169c479840b023e 0x321c4be43718b3e)) (q (w 0x259c4be86e906e2 0x25d21b8c569040a 0x187c2d180b71ca6 0xdc64be837112de) (w 0x259c1b8874112f5 0x2bb2102c97d040a 0x2bac52283719c2e 0x252c31b897c8ad3)))) (q (q (q (w 0x5340cf4205840a 0x25c430f86468c2b 0x39a102c97d040a 0x1b5a073c2f118e6) (w 0x3642b082f18afe 0xffc59540d981aa 0xeee1f783ba8c8f 0x19dc5758a4504c1)) (q (w 0x21c636c8b8e84c3 0x356a47cccef1581 0x3d2a568c5c10b86 0x25f456989711a4a) (w 0x39a597c711016e 0x11ec30340e78e76 0x25f41ca8ad2971f 0x25c26a3c711016e))) (q (q (w 0x1bbc7a34d6b8ade 0x1c4405b897d15a6 0x28e651c8a0c9c1f 0x2914707896707de) (w 0x2b4c2af8101145a 0x160c38880b712fa 0x2dc4be8d4717ee 0x3802707c59f0e22)) (q (w 0x25cc5698e0f1012 0x2dc4be8d4717ee 0x24541ef48098e22 0x1cbc1fa88f30dde) (w 0x2fdc3798879148a 0x25f456988091a8e 0x1cba700c711016e 0x259c1f786f314be)))))) (q (q (q (q (q (w 0x351c5fb88091c02 0x202638880b712fa 0x20245708e1316fd 0x1bcc43c896715a6) (w 0x25f46a38bf70d22 0x2b8252fc711016e 0x1a445698809106e 0x167c38880b712fa)) (q (w 0x874133483794be 0x167c41b810106a2 0x1bcc4428b6f14be 0x351c5fb896707de) (w 0x2024570848b0cea 0x2dc4be8ad30d22 0x8dc13348378e22 0x23cc5a082e31296))) (q (q (w 0x19d46a38bf7023e 0x1a444048ae10916 0x1c4405b897d15a6 0x167c2af859f106e) (w 0x1a444048ae10916 0x1c4405b897d15a6 0x202458d8ae0846f 0x2dc4be869115a6)) (q (w 0xb8c3cb42678e22 0x2d04577801d05be 0x484479823d07ea 0x3404133811f0232) (w 0x21e44218a45046e 0x19fc41b86f310f6 0x2b4c4bb896b1012 0x25f46a38bf712e6)))) (q (q (q (w 0x2b4a11bc711016e 0x1c4405b897d1c0a 0x25f4569844f04cf 0x8dc4b48711016e) (w 0x1c4405b897d1ad6 0x113e2578998846f 0x2dc404c56f12f9 0x2e7c5f748378e22)) (q (w 0x2cbc1338bbe9333 0x2b4c4b882371a4a 0x20dc38880b712fa 0x99e14e8098846f) (w 0x373a41bc5b11ba5 0x4641b04497892e 0x2b3252fc6ef0642 0x29f45684acd88e6))) (q (q (w 0x25f43ff83ff11e6 0x158c2af86e70b3e 0x259c246823712fe 0x252a568c5331a66) (w 0x2b8431a8b6f170a 0x1b643798b2b110a 0x1bac4be897507fe 0x259c11b897f0dce)) (q (w 0x47447985331a66 0x2ec050497d95a2 0x51c25585790ae2 0x1ecc3b68787101e) (w 0x6241d983b10552 0x10946838cb10316 0x1f7c5b787930846 0x2a145bf883f114a))))) (q (q (q (q (w 0x1ffc1028969035e 0x25fc2a5897707fe 0x34cc4b3803f046e 0x2b4408e88f30202) (w 0x14cc4be8d4b0b3e 0x2ee1ff87fe8143 0x2eca0bcc17910c1 0x2a7c34d42a988ea)) (q (w 0x8de11b897e8af3 0x2b844b9841b14b9 0x2dc30f862b12ea 0x25ec378820512d2) (w 0x1db63188e0708f6 0x1db63b6859f190d 0x118a3c3c0f91de9 0x381c6f28dd701aa))) (q (q (w 0x1db63b6880892cf 0x1e1a404c21d18b9 0x862050c8d10142 0x18642c342198022) (w 0xe46f846198a82 0x349c2b285111e1a 0x25c455c89151ab6 0xe60ae8e050eda)) (q (w 0x25c401c815d1a51 0xe655c80a10eda 0x2ae2050c6d91625 0x1db62998d9f12ce) (w 0x5e633b81790d39 0x1e1e23a86111635 0x24567448bcb17d9 0x16bc01284cd0f71)))) (q (q (q (w 0x29e439587170e32 0x1d9c52288971a22 0x248a4b3c6ff0f7e 0xa44775492381de) (w 0x147449d49738712 0xd9405a81988a3b 0x137205ac31f0296 0x3b446d493b9376)) (q (w 0x37242dc8d9692f7 0x26ee0ea8c1c92fb 0x16662ce84a90b31 0x167600d86271281) (w 0x250241ec23d1079 0x16e46a9401b8036 0xf641a04941829a 0x15b44f04a9f8422))) (q (q (w 0x2c4e3768f3095a3 0x28264aa8a0913b9 0x32d2597c2111a29 0x8467218b770422) (w 0x23225cfc5b115ad 0xf8c5954bbf835e 0x3dc41e4c1d8cea 0x135449d4c8781e2)) (q (w 0x2f5a26ac4db09b2 0x133442c44d985c2 0x1b6443887170d0a 0x1bfc38c85750dfe) (w 0x21ec51988850fd2 0x1b643798879148a 0x136e59587ff09de 0x2cf20a5c14b033d))))))) (q (q (q (q (q (q (w 0x73c77246858b7a 0x2cf639a8f1090b3 0xd2a5ebcf0b19b5 0x14e42f0434b8dc2) (w 0x178639a8a3e8a73 0xa108c4090421 0x18f432f40038a32 0x11be370846e8cbf)) (q (w 0x9d20c8c6eb0321 0x18fc42e4275863e 0x14c6186853090bb 0x2d9a66dce331cb5) (w 0x1cec1e14b67838e 0x4a63a281288787 0x29fa416c4c51059 0x2b142e74a7f8dc2))) (q (q (w 0x2bbe6738aee8b9f 0x176a673c63d1e91 0xc840a7497d92fa 0x145e28b84fe829f) (w 0x2cca680c00f1079 0x1b641da80a10512 0x21ec51988850ece 0x22b42cb8b4c8513)) (q (w 0x12b437f86d90866 0x31022cbc7ad1052 0x2f6c4f247ad84d6 0x30ec0c8482993c6) (w 0x6466848b1f0b7a 0x31ec456cad5027d 0x30ee14085f0969b 0x31062a0849f0bc5)))) (q (q (q (w 0xd72688c3db0301 0x295268ac3671c86 0xd3252ac6e1076e 0x14721c2c3850706) (w 0x7c62b451d811e 0x2ccc12a8c2b0042 0x179c1868225086e 0x1ce4392401f83f6)) (q (w 0x6f60de8dac9857 0xa692c5291acd 0xe0ea85e3181e 0x275c6c5846d1b89) (w 0x16dc6dd4c0f8ada 0x7542b689d7181e 0x34a6164868c981f 0x303c28c85bb0bb5))) (q (q (w 0x75400187351406 0x280c39a89ba8007 0xe00189d70ada 0xe6c0d980e51be5) (w 0x1c8448185431346 0x1c2c2dc857d1bb2 0x243c2ee8dc50b3e 0x2f8c4ba8003117e)) (q (w 0x275c2b68a030e6a 0x303e2888dc48afb 0x317c2be85d709a6 0x275c2b68a030e6a) (w 0x227474e895a8afb 0x1bf44f88bb90c6e 0x3940ba8e5d167a 0x75c4d18be312ea))))) (q (q (q (q (w 0x15f42f181cb1206 0x275c2b68a030e6a 0x15f431885e08afb 0x15f64eb856d1406) (w 0x16ec6e28c5f1831 0x24d46c5876d1572 0x30662be87351e96 0x362a62fc2e71681)) (q (w 0x24aa6a3c57d14f6 0x268c0d983f514d6 0x240c6a3839b07aa 0x1bf466f859f0b7a) (w 0x24ae2be8003117e 0xf544d181b31575 0x16f44818d470736 0x2fdc2be8003117e))) (q (q (w 0x2af460c8a031cca 0x317c5004a6b9256 0x75c28f89031346 0x29ac2ee85d91bfa) (w 0x24ac55e8e6517ee 0x30645018003117e 0x147c14b8dc48a3f 0x25d228fc57d1e96)) (q (w 0x280c2be86dd199e 0x2d04501492b9832 0x2804173892b1832 0x147c39e89a30e72) (w 0x176a535c003117e 0x240c0e58ca1181e 0x371255ec57d14d6 0x15f455e85bb0b6e)))) (q (q (q (w 0x16f45a08902957b 0x24ac60c8a030afa 0x268c39c8a0105ce 0xc45f851f0e7a) (w 0x159c2688d8a8007 0x2af40018a6b1206 0x13240f740038afa 0xf261e4872283df)) (q (w 0x2592268c3f5173d 0x228451c451f8c6e 0xfbc42a885116de 0x98613087de8afb) (w 0x24ae0e082e7152d 0x734535c62b13f5 0x187c50a8a050cee 0x2af61f7851f0c62))) (q (q (w 0x7325cfc6311429 0x3740cf4bf78cee 0x89433b829e81bb 0x1b44288530981f) (w 0x10dc1a782550fa2 0x27ec1868c1983f6 0x26b4139862b12fe 0x317e28f8225157a)) (q (w 0x2b146bb80ef0a61 0x1f4442887a50f9a 0x351e6b180b68a63 0x27ec0378d4d1369) (w 0x18ac4638a1518d2 0x2dc1ba8bc10252 0xf8c4868a5b061a 0x25241a88111069e)))))) (q (q (q (q (q (w 0x172455e8a59135a 0x317c4f0851f044a 0x28544da89fa8223 0x214428f86310c56) (w 0x2c7a088c1110fa2 0x24343738c011b6e 0x404086810513c2 0x2af452c89ad0222)) (q (w 0x187c50241118b92 0x296460a41118222 0xdac6314a5b935a 0x25f428e8834957b) (w 0x23ac1cd8b171dc6 0x147c0fd8a110656 0x1724088899714b6 0x39fa5e0c1cf0a4a))) (q (q (w 0x24841f183651b5e 0xb8c3748c9b084a 0x1724088899714b6 0x2432490c51f173e) (w 0x87409d89211c42 0x1f843d08b7904b2 0x265c52d82e303f6 0x147c5cf85c90222)) (q (w 0x265c1fa8a5a8277 0x2bba490c5c90222 0x24840d48e2115aa 0x147c17189cf121a) (w 0x1724088899714b6 0x2f1450241a9973e 0x24c3cf8ea1148a 0x231c26e859f1e76)))) (q (q (q (w 0x2f044be8e7f0bb6 0x36dc36681a90396 0x11a46d78b950a82 0x1afc475839b0bea) (w 0x2844195864d0d76 0x2b144218cab1aee 0x7ec5cf89490276 0x265c52d86e30a3e)) (q (w 0x25f2049c5c90222 0xb8c710890d039e 0x1724088899714b6 0x231c292851f173e) (w 0x2b143d287e11e76 0x1b541988a7d0f8a 0x7ec37180930616 0x24e5358b9f0a3e))) (q (q (w 0xf8c1298f370f3d 0x7cc1b08a1d043a 0x1ba45bd8b6d1cfe 0x3cda09dc31906d6) (w 0x109c60487df07c6 0x6e409d839b0f5a 0x319c4f0824911d6 0x365448682e30632)) (q (w 0x296c30f8a050cee 0x27ec5cf89cf0b92 0x2dc374836b0c56 0x147c08889970126) (w 0x3ec6bf8b908353 0xb8c124813b07ae 0x281433b8d95121a 0x273c2e48a5b0c3e))))) (q (q (q (q (w 0x265c31589fb173e 0x2dc0d4851f0222 0x2432049c9e10126 0x18ac4fd8d950d0a) (w 0x4444cb89cf0cee 0x2de049851f173e 0x2dc4d68a590541 0x281408889970b92)) (q (w 0x1292049c0930c3e 0xc6459c89530076 0x23aa01dc62b06d6 0x24c4bf80ed1b5e) (w 0x2dc01b8b38816f 0x24c0728111132e 0xc643158d78816f 0x2a84424413b86d6))) (q (q (w 0xb8c4fd846917b6 0x25fc52d81930a92 0x2dc73f890d0276 0x4444cb82490b92) (w 0x2e7c28f809301ca 0x192409a841e816f 0x1ea43b382590046 0x7ec5ed88490fd2)) (q (w 0x152417189fb08d2 0x25fc0748a5b0326 0x1ba42e489cf141e 0x24c0728111132e) (w 0x2af2011cb9f0a3e 0x1ba405b802318ce 0x24c0728111132e 0x2d92011c61f140a)))) (q (q (q (w 0x3632049c31906d2 0xffc48640b78a6a 0x4d61708d2e8223 0x28ea09dc31915fd) (w 0x8ec16541a987fe 0x1b6c2f38db2883f 0x390c54982088a3f 0xe44b74209880a)) (q (w 0x196c71280a0880b 0x1c0a324ca331086 0x1c0e1d083e91ad2 0x2b7c4ba86f307cd) (w 0x21ac1d8889107c2 0x178a1f3c6ff0dbe 0x1ffc1fa88f30396 0x2aa42c4832712e2))) (q (q (w 0x363c72b8501156e 0x28cc43288d119c2 0x22041c98de71086 0xf9c3818ec310f6) (w 0x25dc37887470dfe 0x1b7c388869112d6 0xb8c11b84190c9e 0xe4569424d849a)) (q (w 0xe61268969040a 0x8dc102824b1d85 0x1fcc67842058072 0x884304424b8f66) (w 0x7bc3dc424d8cf6 0x1054012832709d2 0x2fb45708c230456 0x25ac4bb86ff07ce)))))))) (q (q (q (q (q (q (q (w 0x180c32786df0d22 0x106c17182370072 0x8dc32786df02f2 0x8144b482e30072) (w 0xe841898da88073 0x2d411d827c83df 0x171c08d8e3f06ca 0x252c01c8e1c816b)) (q (w 0x269a01ccea50c6e 0x1b7c1d882d70b1e 0x1d140e88a9a840b 0xb5e04682fc846f) (w 0x32a01cc0391df9 0xe420242fd839e 0x33a46ac83508073 0x22145b783ef044a))) (q (q (w 0x101625f8d2687cf 0xf3c073871b195d 0x2a9414d40e785fe 0xbfe5bb80388537) (w 0x181a2c7c8cb1bb1 0x20c146467b89d2 0x196c71281f705b2 0xf3c01c40839086)) (q (w 0xb662648b68851b 0x52381c0f51a31 0x272275c53909d6 0x5cc12741fd83fa) (w 0x1fce05481c7033e 0x1f3456281370f9d 0xc341f7853f1b52 0xe2c071486b875a)))) (q (q (q (w 0x31b413e882b0a6a 0x66405580a90146 0xe3c13e40e39262 0x65c0548c6d1dfe) (w 0x23c04689310156 0x16e42df8c6c832f 0x47408b882a8717 0x278c2b588cb93aa)) (q (w 0x38c0cb819f0716 0x224047808d038e 0x31b2071c17302ee 0x27520bbc5c30b82) (w 0xe2c4f181770ad6 0x15ac6dd89e2832f 0x2a40cb819b1196 0x101c71f83890826))) (q (q (w 0x71c498817301c6 0x38e044808f011a 0x18c060c0c109fd 0x68424982c30592) (w 0x20ac0a6811d002a 0x2240e38b9702fa 0x23c0bb80a901c6 0x67e2b589e282ef)) (q (w 0x67c28c88770195 0x2e5c415801500a2 0x22407181c70152 0x3021c4c14d011e) (w 0x13cc06540c180aa 0xb2415e80c100c6 0x541c481a10586 0x2e5c0be882b029a))))) (q (q (q (q (w 0x38c044808f038e 0x3060bb89d50152 0x2754060838b033d 0x24c4610808f02ee) (w 0x3060e380e3011a 0x27542b58dbd13c5 0x5c40e3819b023a 0x304079882b0146)) (q (w 0x30604781970112 0x52a071c40d0781 0x52e3b582f9080e 0x9c20bbcc051789) (w 0x367c4174197862a 0x1964355419f9952 0x7c69d82cd050a 0xc343a58225165a))) (q (q (w 0x2772138c6e10dfe 0xd8412182bd8ad6 0x319c4f58319188e 0xdd4374861f0c6e) (w 0x48415e42438e82 0xb2607a80fd107a 0x14042e985a10e11 0x38d423d86590076)) (q (w 0x20ec305893d1b36 0x22545758a45108a 0x164438c888b1122 0x3454473821d0376) (w 0x7cc00e839b079a 0x2ce46bc8ce316fa 0x1b7c2f382430592 0x18dc37f89f71402)))) (q (q (q (w 0x271c4f5862b0c3e 0x319c50a801b140e 0x1ba41ba8aab0e82 0x39c22a403b8632) (w 0xc44b04243879e 0xb262a586370c56 0x1b1c6204315857a 0xc544f587430df6)) (q (w 0xe2601c83750c62 0xd3c298862b13ed 0xe2e086830d044a 0xe2c1e0c61f1401) (w 0xe2c60a89928717 0x18dc4b087430712 0x10363a18c148717 0x17742f185b71531))) (q (q (w 0xe2c4ee8413842a 0x1bc175438b8e86 0xa2c12a825f05d7 0x10dc3a5853118ca) (w 0xc341128b2d003e 0x281c20c82a11326 0xf044b081fb0dc6 0xaf431589f70c6e)) (q (w 0x2e5c41e428b93d6 0xa862998acb1b3e 0x25844c982250781 0x335c15089088783) (w 0xc3458288e70782 0x264c2b589dd0dfe 0x285421d836f0dee 0x3cc41e42a18e6e)))))) (q (q (q (q (q (w 0x34cc5d983c181f2 0x9c45ed899308d2 0x18ac2998a0113ee 0x239c2b589dd0c3e) (w 0x1d9c42388971236 0x28544e38a070f8a 0xa2c15089610e6e 0x10ee1c4838b13d6)) (q (w 0x1c3c6d787a70975 0x3e4154427584ea 0x34cc13a8b9b107a 0x2c544c988e704eb) (w 0x27dc6b681fb04e2 0x1b9c31585331402 0x6c2b589dd0c3e 0x258450a89c7140e))) (q (q (w 0x6c299827484e3 0x187c374862b1ada 0xaa607c8a4a84eb 0x27ac150843b04e1) (w 0xe241c5828b0e6e 0x89460c42718c6e 0x97c63282ea8517 0x7c12a863d050a)) (q (w 0x2cb43a584370a62 0xa86112830d03f6 0x10ba175c7c90e29 0x33921c4c30d0a62) (w 0x18c4138438b8f16 0x6b60d6813c84e3 0x1b4a217c76f0da5 0x10ee1868a5514de)))) (q (q (q (w 0x29343bf8e491af1 0xffc0378b850fa6 0x230c50086c70d92 0x18ac22b86fb1212) (w 0x27ac3a181d103b2 0x43431b8961062a 0xdd43188271034a 0x9cc16489ea84e3)) (q (w 0x9c6318827113ba 0x18c4138803b1325 0x15ac5e689ea8077 0x9c6374836f0c62) (w 0x9d447387c31629 0x25840fd8f4d13d6 0x18ac4fb8aab142a 0x9c44ee863706de))) (q (q (w 0x9c601d80390c62 0x2802139c30d0515 0x27dc371861f0542 0x264c31b89610c56) (w 0x18c401d803904e2 0x4ac12a403b8832 0x9d61db89d084e3 0x24245cb8df71079)) (q (w 0x239c36981d71b5e 0x22141cd83b716de 0x277436e86f313a2 0xa2e2b789eb0ada) (w 0x3d2c70282970fad 0x354462a42c98e7a 0x4b4442828916de 0xa2c37980e901de))))) (q (q (q (q (w 0xc3436e89c7140e 0xb2450a86ff1a76 0x15b44ee856f13d6 0x16e459d42899402) (w 0x2e9c3648ca28517 0xc5608b80f30292 0x2a0418a82a91079 0xa9c15c42a98a66)) (q (w 0xff415986830452 0x8540ad87d6854f 0xa24509415b9e96 0x75c2ee42158076) (w 0x33c16489dc8513 0x15b44ee42b38646 0x1b4c48481910573 0x64600d87bf145a))) (q (q (w 0x277476b89b91211 0x243c209851b0fae 0x295447381d70bc6 0xc341598a150322) (w 0x1b4c5948a208323 0x24242de82b88567 0x167c39e8a150566 0xc5465982b8862b)) (q (w 0xab474541918322 0xab61a7834d070a 0x8540c8856f13d5 0x15220c8c03b1426) (w 0x284a10ac7131e06 0x104e01d83158ada 0x56e1e7873d02b5 0x277465481df1079)))) (q (q (q (w 0x104e0c880390826 0x196449380870f79 0x2fbc3ac859305b2 0x18bc4fb86490f66) (w 0x181418989610b5a 0x2e14510872b0452 0x29145c58cb1069a 0x21ec43c8b6f1466)) (q (w 0x1b644e38a07110a 0x1bcc37f83ff020a 0x21e36c803f1402 0x21c53e86eb09d5) (w 0x242466788e70a66 0xe40ad8df7142a 0x284c0c884130572 0x14cc15c415b8076))) (q (q (w 0x21a22ac5430827 0x3d441e84eb0dd6 0x27741648a1508aa 0x104c5268a7d0ada) (w 0x24240eb88e70072 0x284c0c8815b03a2 0x15bc50940878076 0x21c0adc9eb0076)) (q (w 0x6461b38038810f 0x1292164c3110a5d 0x1292030c06100a6 0x2bac404441380be) (w 0xe5443c876513ee 0x28043ff86f307c6 0x2f7453b859f08f6 0x1b6419081191aea))))))) (q (q (q (q (q (q (w 0x2c5222ac533142a 0x1b644fb81fb11da 0x77c01c8a13142a 0x1f5a22bcdaf11ce) (w 0x20f422b80b714fa 0x14cc1068d3308aa 0x115637780b31426 0x115e09081191079)) (q (w 0x264c18a845513b9 0x167c1f187fe88ab 0x20f41908d7506be 0x1bbc22b8b01091a) (w 0xae41b680b3142a 0xdc132449392c2 0x8241ae831f1526 0x6c23d8c5d043a))) (q (q (w 0x2bac377807b06da 0x34743eb420990f2 0x1bbc03d8bd908e2 0x27dc5008e310412) (w 0x124c31182b90c5e 0x264c509845512c2 0x21e01d808702b6 0x13fa050c87d0141)) (q (w 0x2820adc4870b76 0x237a104c6dd076e 0x82437988cf19aa 0x381400742b98dba) (w 0xc7e3a28a670b6e 0xc7c1b6c4871a39 0x8dc2e3431f8dde 0x3584533445599be)))) (q (q (q (w 0x37ec30d80090e8a 0x11c6043831f0a46 0xd6a249c91f0071 0x133a25dc05300a2) (w 0xb6432c8927010a 0x275c2f38bef0b26 0x291448e8a790c36 0x21e444187a91466)) (q (w 0x1bcc1fc888510f6 0x22e44aa806f0ffe 0x18d437f859f11fa 0x299c11b84b313aa) (w 0x26bc3a28573016e 0x278436c8c7111b6 0x162c5e140858166 0xfec6cd8cf50b26))) (q (q (w 0x307435643fb8db2 0x96402882cd06b6 0x1224030806f094a 0x244c0ec885b1172) (w 0x2c5401c83671aae 0x148c3a284690bda 0x236c49480b313c2 0x133e326895518e2)) (q (w 0x10f434380af083d 0x2db442d842b16ee 0x7cc1b38d571226 0x24a45ed8e350072) (w 0x133c1fd40af92aa 0x1ea43b38843015e 0x27544eb888510f6 0x189c30d86f312aa))))) (q (q (q (q (w 0x26bc1a286410c6a 0x278436c8c7111b6 0x21469584df0166 0x21623880870ada) (w 0x4645ee8c011a4d 0x159400a40af8dde 0xfee37781210a72 0x118c5e48edf00fd)) (q (w 0x118431a86270c36 0x1fe1fd8745015e 0x83425f85b714cd 0x1bbc03f83fb8a66) (w 0x21c3a2803b010a 0x381422a407f88e2 0x1d1403f84af0962 0xd2c554407f810e))) (q (q (w 0x107e6a78038810b 0xd9c5eb83cf0535 0x1004554429b8e76 0x33e42a143cf87f2) (w 0x119222ac5331a66 0x118e2a18ca9006e 0x274c08c81df10dd 0xc6468a805d0ada)) (q (w 0x35419e4471925a 0x274a267c31906ce 0x21bc09084f38ada 0x11c41e584cf057e) (w 0x13ca1b3c31906ce 0xe41b384718dde 0x16c45d389d286cf 0x102c47f87ff0b3e)))) (q (q (q (w 0xd9c2388c3d07c6 0xe403f856f13de 0xa6e04380390536 0x24b21b3c56f13a5) (w 0x15b44eb44718ade 0x14be2b784f2899f 0x21ba1efc6ef07bd 0x367c6998d2717a6)) (q (w 0x1bbc2998ee91572 0x1fc2b7856d13a6 0x186c6b6829b0646 0x1cec39286630c4e) (w 0x34cc4374531810e 0x15bc2998d9f0f4e 0x174e2b789e28a73 0x1fc29885390a5d))) (q (q (w 0x2d6428983c28a5f 0x366c234864d172a 0x1f1470288471052 0x23740fd80ed0656) (w 0x15b44ab89e513a6 0xe6c36e85d30ade 0x27521e1c61b07aa 0x1fc1e145318ada)) (q (w 0x189c14d80870a5e 0x11c40438635010e 0x1a7c21343c380fe 0x11c637f8b5e884f) (w 0x2d7c3f086bb1bc1 0x14be37082e31936 0x27ba29cc6bb1959 0x1bfc53f45d38046)))))) (q (q (q (q (q (w 0xb945988f3a8bdb 0x32ac07282148c0b 0x8560fd884317c2 0x8f2331cbad1551) (w 0x178a343cdaf0f4e 0x149c01c469f8a42 0x14e629c832e8a4f 0x1aae46f8da311a9)) (q (w 0x18760fd8ac50c39 0xe2204c4091895 0xfa453940318062 0x332237bc30f073a) (w 0x28cc59b47419126 0x1d2e32786df1086 0x1d961d580ed1361 0xeba3b5c3ad1699))) (q (q (w 0x2b5450f43af835e 0x315a325c64b0edf 0x38da3c5c30d03f6 0x1ef60fd8d771bd6) (w 0x1b7c4218a3316e9 0xf940f747c38c9e 0x1e9c07c823c83df 0x1abc54143e59572)) (q (w 0xe5c04247c98b3e 0xfb61f68da8810b 0x4043978b290a7d 0xfbc2ae85630b3e) (w 0xd340cb83508faf 0x1d220cbc34501c2 0x14d42a14749861a 0x17c428289069013)))) (q (q (q (w 0x212c35786b70d46 0x21945d48a83184a 0x19fc33e8a451086 0x1f7c3f087e50c7e) (w 0xd14070842515ae 0x2d5a41dc3ef05c6 0x33147964877821a 0x3c4a43ec51b0a22)) (q (w 0x38b44b24883801e 0x232e1718bb4912b 0x293407e80371641 0x193c0dc8b5c91a3) (w 0x39bc4b088cf0dbe 0x253a476c94f12b2 0xecc46d4895912a 0x225447648f3933a))) (q (q (w 0x314149809891db 0x5468042938196 0x75434f49078032 0x244e38288308d3f) (w 0x2aa248dc1a71389 0x29a4670491d8b16 0x220a04fc6ff013e 0xeac69b4883802a)) (q (w 0x1b4c5378d76923f 0x22945b786d29243 0x161c06b84609293 0x27aa4a5c5411b3e) (w 0x146c48342bd857a 0x226c26186a28a37 0x181628086048987 0x33221bbc3770071))))) (q (q (q (q (w 0x25ae3108969948e 0x92a4b7ccc913e1 0x362467a834b0402 0x19dc3278d9b1bba) (w 0x1bfc1cb86e11086 0x806310889d1466 0x22d2125cd8d031d 0x134a1a5c3ef1d7a)) (q (w 0x323c09f44d38e6a 0xffc224497187ea 0xfbc0f644498da6 0x264c13688b083db) (w 0x229e0dc88a692eb 0x15a24bbc4811d19 0x2e94529888b0a0a 0x1bfc2f386770c9e))) (q (q (w 0x17342bc83708a0b 0x188449e85050b1a 0x19dc32786ff0bce 0x194c0ff8bfc86e3) (w 0x16dc70a450585be 0x1c2c30c85428ad3 0xf361e680388af3 0x1c3a1bac3750071)) (q (w 0x11dc2a0438f871e 0x194e4268bec88ef 0x3852387c62b12b1 0x7446a18ed70faa) (w 0x14cc2e3484d8e86 0x1d0c70a8a7d19be 0x2524560493d909a 0x27144b28a8d0072)))) (q (q (q (w 0x167c31583ff12b2 0x18c44b0861f12b6 0x253442688f10e86 0x75c46781a5081a) (w 0x25f628887430bb2 0x178a1b6c6e706d9 0x14441b6895512fa 0x12c4118497d8e86)) (q (w 0x33d462788408463 0x8c44b2864f0dbe 0x2e5405b846912b2 0x187c4ad897d127a) (w 0x23c43a1863112c2 0x2136206894d109a 0x362c4ac84690d25 0x24f630f895b072a))) (q (q (w 0x1b7c1b88a4719c1 0x2274421893c92fb 0x18ac4ac86df06e2 0x25744a8856b12aa) (w 0x21344ab861f12b6 0x330a1b8c63112c2 0x2864478493d9292 0x8c470a8677127a)) (q (w 0x187c4ad85331c0a 0x21344ab863112c2 0x2a3401c8aab129a 0xdc44b287370dce) (w 0x15ac4ab43718c56 0xdc61b88955109a 0x255215fc2bf0071 0xdc44b1884d8ada))))))))) (q (q (q (q (q (q (q (q (w 0x337c43a89649293 0x1fc4a683ff1ade 0x23c41b889630d22 0x25243a28523163e) (w 0x21d42b48a6690eb 0x1d1414b89490e8a 0x15bc4ab45699292 0xdc44b1856910eb)) (q (w 0x5ec1e880968ad3 0x25e25881c91746 0x5ee1b8856f12c5 0x2ba1e8c3711e0d) (w 0x233c6d78827159e 0xe544ac8e310726 0xf444aa85331a66 0x2584488895d12a2))) (q (q (w 0x255c1b889630ad2 0x1b4c47843d182f6 0x32a40eb8039172e 0xe4c1cd8b6f119e) (w 0x193c71880a1110a 0x25844ae895112b2 0x25261b889630db2 0x1e9c5d78f0d0ac9)) (q (w 0x2dc2398dff08ee 0x255c2b488271292 0x14cc1e8894d02f6 0x233c076827488ef) (w 0x11dc0ef8daf0072 0xf444a6837112c6 0x258c068895a88ef 0x34e24a4c96106e2)))) (q (q (q (w 0x2c6c6628e1500a2 0xffc4a48d090922 0x15a46fb848d11e2 0xf444a6817b12ae) (w 0x258c42684770a66 0x3d2c70a417b86e2 0x2554702873d052e 0x25941b889630ada)) (q (w 0xdc44b1887502f6 0xf4607c892482f7 0x21e223bc80916e1 0x25644a68e3116fe) (w 0x15046cf83950c22 0x15746be859f0202 0x5ec4a785331222 0x23c41cd81568ad3))) (q (q (w 0x209c3268a810e46 0x11a406a89590a3e 0x15042a18d9f072a 0x251c299817b129e) (w 0x253436281010ab6 0x256c33b8b2b12ca 0x15a43778e6f0dd6 0x2562413c17b129e)) (q (w 0x2b7c7188925872a 0x157c2cf8ac1113e 0x1bac737895b104e 0x5ec4a785690dde) (w 0x209e26f84828ad3 0x35f42998d9f08ad 0x15a44b186910dce 0x2b5c6c98698928f))))) (q (q (q (q (w 0x6e447889570bde 0x13ac2f38bf91b72 0x2dbc3c988cf1596 0x3604234846d12b2) (w 0x15041ca88a5199e 0x1f7c42080391572 0x20fc5bf87d71582 0x19dc4a3894d1cde)) (q (w 0x256c6be859f0202 0x258c30f86e71c0e 0x5ec4a7847b0ad2 0x291451c417b8a66) (w 0xfbc442887916de 0x1a6666780388ad3 0xeb407dc0fb0071 0x1f5e4a78711112a))) (q (q (w 0x1d1c33b861f12b5 0x1b843b0483f92c2 0x251e7028da48ec3 0x23c409f83f50edd) (w 0x37bc2cf8e150b82 0x1b9c1b8894f1bae 0x169c3b749498a66 0xe23b7c13f07ea)) (q (w 0x47c6c0894d03da 0x4043b788f1023a 0x1f5c4a781c51292 0x1dbe4a3896506e2) (w 0x6824a3cb830071 0x36920d1c1a302da 0x170c70a476f8ede 0x253631889609293)))) (q (q (q (w 0xe23b7c76f1571 0x1dbc6d2431d863a 0x2c842fe8d7892ff 0x150c36a854911a2) (w 0xeb43708b0a8bfb 0x26c65bd8038935b 0x15b44dcc63112c5 0xebc478868512aa)) (q (w 0x1cfc4a785d90b3e 0x3b477c49cf86e2 0xf5c01c4a0f8372 0x83e107803887af) (w 0xe2103c2070071 0xcfc01c433b8676 0xd8e1b18038867f 0xe250eca1d0071))) (q (q (w 0xdac01c433d867a 0xefe1df803886d7 0xe21e5c3cb0071 0xd0c01c43418682) (w 0x3fe19180fe8687 0xe207bc0f70071 0x3d401c40f181e2 0xcd619a803881eb)) (q (w 0xe207ec0fd0071 0xdcc01c4337866e 0x82e105803886e7 0xe21b4c3690071) (w 0xc6c01c43198632 0x84e10980388637 0xdea1c0c3230701 0xc8c1be437b8646)))))) (q (q (q (q (q (w 0xf6e1ed803886fb 0xe21ecc3d90071 0x2e0401c4a3996da 0x292e5a180389477) (w 0xe2526cb4b0071 0x2ce401c43c5878a 0x296e5be803894a7 0xe21e3c3c70071)) (q (w 0x311c01c4a6998c6 0x29be621803894d7 0xe253fcccd0071 0x254c01c471b8e36) (w 0x2a0e68b803892a7 0xe254cccb50071 0x2afc01c46978d2e 0x2a966c080389543))) (q (q (w 0xe2512ca250071 0x7a401c4ab799f2 0x57e0af803883d3 0xe255ecb730071) (w 0x2ad401c47898f12 0x2afe5738038956b 0xe219cc3390071 0x77c01c475f8ebe)) (q (w 0x2b3e637803883bf 0xe2569cc930071 0x139c01c4ad597c6 0x12f625e803889cf) (w 0xe2570ccdb0071 0x2e8401c4ae7989a 0x2abe557803895df 0xe2548ca910071)))) (q (q (q (w 0x98c01c4aff9a0a 0x2a36546803884c7 0x2c8a067c323019d 0x3c5c01c4b018646) (w 0x2c8e79a8038960b 0xe2094c1290071 0x322c01c4aad955a 0x2cc61918f0c9653)) (q (w 0xe2040c0810071 0x35e401c4b379952 0x2cee5d780389673 0xe2558cab10071) (w 0xc8c67342118422 0x135619184d49687 0x24ea597cb2f0071 0x2a7c01c493b8646))) (q (q (w 0x2d2e6438038953f 0xe210cc3230431 0x345401c43239e86 0x2d96688803896af) (w 0xe209dc13b0071 0x24c01c4b219642 0x90e12180388127 0xe20cfc19f0071)) (q (w 0x1c0c01c445588aa 0x118e23180388e07 0xe2073c0e70071 0x17f401c48d191a2) (w 0x179c33b8aec8073 0x16cc2d683ce8bfb 0x21e4522868e879f 0x216a347c88110ca))))) (q (q (q (q (w 0x27525b4c11b022a 0xc346bb8b6d8c56 0x10645c9897b16e3 0x2dce1bc895506ea) (w 0xc341a7825f0dc9 0x10645b88b928dcb 0x2dc61bc895506ea 0x2dd633b8c5104a9)) (q (w 0x3a2a5b8c97b16e1 0x1ac41978331196e 0x2dbc42888a50c12 0x89418689d90fa2) (w 0x1f2c151815d0e22 0x18944ee86771252 0x1c943268b2d13aa 0x2e4c1bc895506ea))) (q (q (w 0x187c4eb87370832 0x32244e94b7787aa 0x1d3c16380b11172 0x40408181090392) (w 0xd3c1f183f711fa 0x24a44ec8b3f1a42 0x1c94326830d135e 0x3942c742c787aa)) (q (w 0x277469582c716ee 0x275431287cb0cce 0x1c84326870b165a 0x8941ba89290e4a) (w 0xde44aa84191726 0xf5439b861f13ae 0x394514897a858f 0x1c922c7c73706ea)))) (q (q (q (w 0x1cdc1ea87cb8bf2 0x163c57289d516e6 0x10645c98375061a 0x275c234837912aa) (w 0x28a63e68ac50c3e 0x95416d806d0dc9 0x1f143d28b7384a6 0xe6c1fb874f0656)) (q (w 0x40c59f89af13b2 0x894514834f0212 0x2b944ea862513ba 0x2e4c1ba830d0b1e) (w 0x187c4eb84690832 0x1cdc3e5837912aa 0x11a42c78ae513aa 0xde44aa8375061a))) (q (q (w 0x10645c9861f13ae 0x1f2e1fb874e8b1f 0x2b14163c2c716e1 0x28a62c783750f9a) (w 0xb1e1ba858f058d 0x1f143d28b730075 0x40c084874f058e 0x28a459f834f07ee)) (q (w 0xdd418689af13b2 0x255420c8b93044a 0xb1e30f89d706f2 0xb4403683f718a9) (w 0xec129825505b6 0x1f143d289af13b2 0x28b41a78103167e 0x8941ba830d0f7e))))))) (q (q (q (q (q (q (w 0x187c4eb837912aa 0x4243e584191726 0x28b459f834f0206 0xc344d789d90f7e) (w 0x10645c9822506ea 0x187c4eb837912aa 0xcc40778c548b1f 0x2cfc12f87cb07ee)) (q (w 0x4240818225061a 0x1f2e5638da68e9f 0x1d3a514c0ef15f1 0x4ac12a879f145a) (w 0x11bc11289af13b2 0xde44aa861f13ae 0xb1c4f086e10662 0x2e4c1ba830d0b1e))) (q (q (w 0x9cc5b6412b8832 0xdd430f89d70256 0xde44aa84191726 0xb1e31582b68257) (w 0x4ae1ba83790256 0x1b92163c249058d 0x7e40fa8b3f07ee 0x304c5c68b748b1f)) (q (w 0xcc447e839b0d62 0x19dc4bd893d0656 0xc3449486c51bb2 0xec30f89d7044a) (w 0x4ac76289d30e6e 0x4ac39b86fb058e 0x1e9440387548257 0x1b9469d87d10f5e)))) (q (q (q (w 0x8944d789d90dfe 0xcc4074861f13ae 0x1b8423789391452 0xc34163812b13c2) (w 0xb1e4be8b6c8257 0x40c16d806d18a9 0xd3c65b825304aa 0x29143d282a70b1e)) (q (w 0x1efc3e28a2d15d6 0x26bc4ec82250256 0x275c01d8677061a 0x18dc4aa412b8c3e) (w 0xb5458c412b8256 0xd2432242298452 0x379c34e83270706 0x219443d8a330142))) (q (q (w 0x291453c8b2b1102 0x1b6437988c110f2 0x10042cb42538dfe 0x16b42d9883107f2) (w 0xe0e36e89828657 0x2732237c4150e29 0x258a2c7c0731392 0x1d843f045979936)) (q (w 0x37ac58a46459936 0x146e288851a8d63 0x75415d82c50195 0x79c56e46e5878a) (w 0x84c07e803d0a8a 0xcb201ecb3b139a 0x3bda0f3c3b503fe 0x28cc29c42139b5e))))) (q (q (q (q (w 0x2402196c6e1158a 0x21ac08288df197a 0x14e636c83ef123e 0x1764480859f0565) (w 0x14e44d08745163e 0x2cdc6ba898b0a73 0x1516498876d13f2 0x37dc1d98abb1201)) (q (w 0x77c34c882b11be 0x176c0d2898b0a72 0x24c43b689f9177a 0x27ec2a287451342) (w 0x148c1ca8a670e72 0x2b4c1d68aba8a73 0x1bbc69989011e8e 0x27ec4d085390d0a))) (q (q (w 0x1ce43a281a5177a 0x1db453385db13f2 0xe5449885230a66 0x16dc53e8c6c8a73) (w 0xe5429985390b76 0x188c33b88e08a73 0x193c07282b904a6 0x11d446b88df0a92)) (q (w 0xae603f823d1b5e 0x15164e68daf11d1 0x8f46d782b911d5 0xe5422a854500fe) (w 0xd1432085331a66 0xae6059840d0a96 0x16ee6fd8bd90a35 0x11ec2458bed1409)))) (q (q (q (w 0x1bcc43c8aeb0b76 0x27ec5de807f063e 0x1bbc1ca8a17106a 0x2cc20685331a66) (w 0x18841958cf2863f 0x24044f88a33148a 0x195443d8879136e 0x122c10486f30c9e)) (q (w 0x1a4411e85bb03be 0xe542e48bbd00fe 0x14cc69986ef0d0a 0x2cc2a583450c82) (w 0x273211ec31f0572 0x14cc699823d1b3e 0x3814057423d881a 0x8f611e80af802e))) (q (q (w 0x1d5a15cc3af1215 0x1ffc55d859f04f2 0xc7e0d786df07ea 0x1ce46c583fb08c1) (w 0x18c44e6831f106a 0x20ac47d882f107a 0x1bbc34283951bc6 0x2bc11e85331a66)) (q (w 0x1a4448340af9c0a 0x7b44d1421b8436 0x299c2ed8745034a 0x34244c685b70a46) (w 0xaa4481423d815e 0x290410483ff1972 0x193c718888516de 0x404502823d1402)))))) (q (q (q (q (q (w 0x2f643308ad30af2 0xe544f8853309d6 0x16dc49a876d1406 0x8260578d09131a) (w 0x393c2f785b31095 0x1aec35f831315e6 0x2dbc4218a45069a 0x38c4442887b10f2)) (q (w 0xffc4f886db1402 0xdfc07f871a847b 0x1d140b68a3702de 0x148c31a8a670bb6) (w 0x240c2af8101047a 0x252c06b8df7091a 0x15042a1858708d2 0x280c10486c51b3e))) (q (q (w 0x16dc4c689350eda 0xe5429985731a12 0x281206bc0af01c2 0x15a459589a307a6) (w 0x56c1ff86751c62 0x21b46fb80571206 0x27c44c6854301aa 0x121c50181011bf6)) (q (w 0xdb42b285110922 0x5be05783950a66 0x29f40b780d70435 0x367c59840d78a66) (w 0x62104cba702df 0x15942af80170c32 0x1b146cf8b3101fe 0x82410dce050a66)))) (q (q (q (w 0x8266fb859f0a66 0x1c0c1f783b31469 0x273439c819f0db6 0x6dc3188a67046e) (w 0x20ac439883d10ce 0x8240ef8b37156e 0xe542998df70306 0x1c0a104c59f015e)) (q (w 0x2adc47d819f1692 0xd419d423d966e 0xdfc35480c704ce 0x1b242af863500ae) (w 0x148c275848d19da 0x1b6c11e40358e8a 0x76c01a8867139a 0x299c2ed87450e72))) (q (q (w 0x2bc29185390c62 0x77c104859f1c0a 0x8f659b85330a82 0x17f43f588210ae1) (w 0x1a4a133c6770afa 0x26ac1e98a170c52 0x242c2d983ff04ce 0x17244fc89951426)) (q (w 0x12342af81010a96 0x17f2133c59f107a 0x21e43d88aeb0ff2 0x147c379863d0ca2) (w 0xdb62d985ad063f 0xdb4486864f0a3d 0x27ec33b864686db 0x21c5de836d1202))))) (q (q (q (q (w 0x30b21b6c54b07a6 0xffc2b486f31ce6 0x24044d089f70cee 0xecc3918a1487f7) (w 0x239c0d38a350736 0x16b41ff831f1352 0x147c32686db0b66 0x242433b85688917)) (q (w 0xfec718848b11ee 0x348c070854b06da 0x20f4246855f0202 0x1b6c18f436d8b3e) (w 0x264c47a85b30b5a 0x1db4133836d1316 0x2cdc234823d0036 0x14cc2a581df0a82))) (q (q (w 0x35c05780e1072a 0x48a11ec2090b3e 0x86410d8ba701aa 0x2bc2cf8209047a) (w 0x300420285628413 0x8f610684eb0246 0x302c25f85b70b0d 0x1b1409184610aca)) (q (w 0x30c400a4123847a 0x76a133c48d0aca 0x299c2ed8745006a 0x367c70280af0a46) (w 0x76a01ac5330a82 0x1d1c2ec85dd0a4a 0x285c44c8e36863f 0x4444cb436d93f2)))) (q (q (q (w 0x2ef467786210e5e 0x7cc33b811186da 0x17642ed84470676 0x1c8c18f8087093e) (w 0x554137838d0bd2 0x7cc088415588d2 0x21c6ce84410676 0xb0443f81db07a6)) (q (w 0x56c33a868d04d6 0x241c28d82971b8e 0x15c01a81550b0e 0x48c133855b00a2) (w 0x367c2a080ff08d2 0x8f436286c90dce 0x180c05783950a66 0xd61048e0501ae))) (q (q (w 0x642db821b0cc1 0x4459b80d50aca 0x1ffc38141119c0a 0x299c0cf873907de) (w 0x273441e8867046e 0x14cc373821b1b3e 0x16f46fb8209015e 0x28d2091c111006a)) (q (w 0x27340cf8c9504f2 0x18c411b81b70dbe 0x20ac41e88730e06 0x77c55b8ad316a2) (w 0x60c6fb8e05072a 0x16f47a38533041a 0x5546cf80fe82ab 0x14cc08880350246)))))))) (q (q (q (q (q (q (w 0x242434983bc806b 0xe1414389051202 0xa9c54e86d30a7e 0x2dbc440830d13a2) (w 0x21ec42188850ece 0x1b74379887915d6 0x26041cd89748223 0x19344cb83570e46)) (q (w 0x262c4c9851f0d26 0x21ec3f488430222 0x1b740ae86f3110a 0x1f7c49589aa8223) (w 0x1b4c50b8a2d07a6 0x284c48588c50892 0x36bc0728111132a 0x156c6de86c501e6))) (q (q (w 0x37dc70282670202 0x1b9c299854108d2 0x2bc06b80350d32 0x145c00a4111872a) (w 0x176c0b686a50b0e 0x15c088852314ce 0x14cc24682670ab6 0x44636280351c0a)) (q (w 0xc3457286351221 0x20ac41e886708c2 0x14cc2a084690222 0x39406b80af072a) (w 0xd407986991b5e 0x20f42918cbc81af 0x3cc06b84eb047a 0x2bc29980351b5e)))) (q (q (q (w 0xd629985431c0a 0x3862057c4831981 0x26a206bc3130dfe 0x52441e4087810e) (w 0x48e35f8cc08223 0x1e5a0aac2851875 0x2f843e18cdd004e 0x16620adc64f1466)) (q (w 0x1a144cb416d82c6 0x60e4f7890d13c2 0x2cc47b86851869 0x82601a8986833f) (w 0x24b41ef419f833e 0x67c4e988ff1312 0x10041fe856d0306 0x29140d4418387e6))) (q (q (w 0x67e442887916de 0x2f92106c6c9067d 0xeac6d441f583ea 0xfbc5fb421b861a) (w 0xeb439289e0847b 0x19dc4ee42678736 0xa164b48cf284f3 0xa7c35d8e030c75)) (q (w 0x214431d428787de 0x2d3c33b87d1053e 0xfbc14f429787de 0x3a1469542a7844a) (w 0xb060e88ed71a86 0xffc57e8627056d 0x25ec16088fd10ee 0x277c2b789d318e2))))) (q (q (q (q (w 0xb064c389dd0076 0x4a218fce3113a9 0xb945f9412983a2 0x280c4ca88c5142e) (w 0x285a1abca0b13be 0xdb64b18a130a5e 0x277a1c6c515198d 0x21dc4c343bd8ad6)) (q (w 0x14d444142238446 0x17c7a243d38a6e 0x241c1f8874680bf 0x242c05b89bb0ce6) (w 0x6bc4f688e9118a 0x26ac0e281b90382 0x171a1f8c1a50c4e 0x1cc1c680150a3a))) (q (q (w 0x7cc444869c87f7 0xfec4628f3b05ca 0x229445087a910ca 0x280c4b18677178a) (w 0x1b4430b862f0dfe 0x1e9c2cf89cd0a82 0x284c23985db1b5e 0x2dc28d8035034a)) (q (w 0x114450b862713da 0x2fca1fdc3f10832 0x12944ca82cd08f6 0x280c4b18b570d9e) (w 0x2cbc03080a300e6 0x3fc4e686170c5e 0x272c50984730b3a 0x277c05b851b1416)))) (q (q (q (w 0x1262200c627006a 0x10040048dfb0c2e 0x1b5436885371cc2 0x15242ed86730d8e) (w 0xd40d284730a82 0x189c4f680b70a36 0xfc420c8451142e 0x6dc46281a71216)) (q (w 0xe321fdc3fb11d2 0x163c252438d80e6 0x2ac696814b09f2 0x14741e9414b8a2a) (w 0x2b340a585410d0e 0x189c50984730b3a 0x70c46283f1034a 0x6ec47481b11216))) (q (q (w 0x2b3441e414b87f6 0x70e313807900e6 0xfc64f68dff0779 0x280a1fdc4491329) (w 0x1cf430b8a170c42 0x27b42ed890f0b3e 0x4f43bb8a450ad6 0x52c3138a1301ca)) (q (w 0xe544ef810700ca 0x128c48584730a92 0x13fc69481a28803 0x10162df8ef28347) (w 0x352430b89df0346 0x122405684af0c4e 0x128c07980f9139a 0x3cc07c89cd00a2)))))) (q (q (q (q (w 0x10144ef40ad8802 0x176c1f841a39bfe 0x128c05684010346 0x176c2cf8baa815b) (w 0x199c50b856b13da 0x128c501893b0c9a 0xe544ef84730c2e 0x284c17289cd00ea)) (q (w 0x3e45e781c3118a 0x64c07d8627159a 0x68c5ca89068347 0x2b631380ad08e6) (w 0x11cc05686d10a81 0x8943b4813c815b 0x2654501810d061a 0x2f3c1c083610c2e))) (q (q (w 0x394028807500a6 0x10744ef86c70daa 0xe542a085490d0e 0x189c5098473159a) (w 0x15220d1c0650296 0x68e23981a301f6 0x27b40e1c3950779 0x68c05681d707e3)) (q (w 0x8943be813c815b 0x6441ad41a3821a 0x37e43f244018422 0x18040de864d080b) (w 0x2bc41b2833707c6 0x26ac6c686c70da2 0x68c4ca83190802 0x14c50188c505ca)))) (q (q (q (w 0x20f430b807300a2 0x39401580ff179e 0x52c50984730b3a 0x189c05688e900ca) (w 0x70c4f6803513be 0x14dc2a040ad8326 0x2a0a056c473015a 0x2cc01e41a388ae)) (q (w 0x27b405b851b00c2 0x277c23984010ad6 0x84418c83230346 0x10762ce8627015a) (w 0x146c05984130079 0x2b43138473016e 0x68c4ef841d1de6 0x189c18c82110646))) (w 0x3d8b3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(1,1139537164662710374),(3,1769950938648330244),(5,117658348609669),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,35062649252999981638787113),(17,138555177050236),(18,1819512527936544812),(20,7674638256168252850309),(24,1026874047126208553),(26,1843415),(27,1351813),(28,101166345257012),(29,16711688304),(30,74961850294188663240589364),(32,10847144912193109417993),(37,1612345298024325127),(47,9076694405056833142919),(48,114362363994247),(63,1013416031312355440),(64,1139542662422175796),(65,8458074324795143364359369208864785),(66,4237311749177297981555786200275051154778791982),(67,16107044928),(73,824251650474549300),(75,66195809783272061550067844),(78,389300641935207681905832873525591345864708),(79,7707625168553521674932028627599389),(80,563016481660305468),(82,62870636662084321626095751),(86,136354810896504),(87,7261909806146367883979951108857862),(88,68009715161149554038136982),(89,139103321989303),(90,22473074503814053514437040385431025236094565351559),(91,1876187),(93,563016480183476255),(96,8412431456273702166628),(97,7637744768020833730696),(103,139103723774005),(104,563016481458937918),(105,37783211921949166332772384),(107,63473172354968809508570266264886673439),(108,74357276821027540949966995),(110,67102393472023290514137230),(112,1491011),(113,7121303503895436451997),(115,76473450290564718335901748),(117,262463238002875734110222065670),(120,86321663205428),(122,10000425012),(123,86321663090740),(125,10537312308),(126,10000310324),(127,702643465285042229),(135,1396163717401862163),(136,8855153314043402436740),(145,13208332666024256495657),(146,963857191810539654),(147,117659959279767),(148,72846082535910471099473972),(149,9187442425136257884213),(154,19647332149671341664116744),(157,7932928714642998607924),(159,175926223011871),(165,136354810757153),(167,8080498149338322731155),(168,623979815212817127169307402387),(169,232751467765222564116929134614),(170,13134604253569890000941),(171,1441187618913443871),(173,4649875534353193507882238842895017371739947037),(175,1108007568553558068),(180,1004416529646256264),(181,563003284097769503),(182,12839492374438441623585),(183,945841693789429813),(187,14094924823110016024646),(188,35063018219430295808540720),(189,968366286445273128),(193,558512880690389039),(198,14094924821460748320806),(199,9445872513900076630226),(200,106115288719412),(201,1876116),(203,767554863178799545422083964932),(207,1697908740256423958),(209,72543482146128639558713396),(212,14094708639879320035350),(214,10330316304961767612424),(218,4169428086951623770150),(222,11806208975237504278545),(225,136354810757217),(230,4058747622507218919465),(233,37783101291024319976538153),(239,14429495348),(240,1616859344019447902),(241,1391642524783001622),(242,1720341),(243,4612194981816908029997),(244,1121500773101920308),(245,1878069771674361916),(246,4611978782643293782038),(247,4611978784842451255318),(248,89070240841860),(250,10920963413135516311560),(254,26125523844275107789719531484160421034704033202193),(256,309519165886922851918656495669),(257,10773132750418941878276),(258,37783433323410446352719904),(259,95119098552372),(260,123707272642614),(261,92919806599220),(262,1112490274037334068),(263,95118829854772),(264,8449478085502699847732),(265,1116979029250982008),(266,126035128867287808038314025),(267,1026915284316102788),(268,85771907293237),(269,19647332212729982784610326),(273,117659959279639),(276,34155954726156674057756704),(277,4612194981816908365865),(278,10846928735012546469894),(279,262474118076930293647676858374),(280,1153060608935755995),(283,132506252222623),(286,4169428086949677555753),(287,9076838540037728886919),(289,633901773564405265465680855092),(290,1035927981531660455),(291,1035923583082487942),(293,1153060609606942930),(294,13208377720165357707305),(295,72845455265533977341075596),(296,9261337508720391168169),(297,37783396483990237702078530),(301,107599010140683813456879657),(302,1108003719927357575),(303,1396146124611772457),(304,1445717609705685054),(305,1139511871331786804),(307,77379960282356661709414453),(308,1806001728584532012),(310,1441214007528095761),(312,10920657160113913782293),(313,3800484172986658922518),(314,4612230984222426505236),(315,11806425149670295044137),(316,1080981565763018838),(317,61146779985817524438604509915531132972),(318,102266259734690),(322,4612194981816908103740),(323,495452588222111782),(324,1153045214564720797),(325,9224385467181551575197),(326,139101174472756),(329,515044717463179285298995593348),(331,4169428067157797150758),(333,869295341517537332),(335,4501501006573151379494),(336,287235942837641611328084156457),(339,4501501006573352706089),(340,1080985970789310621),(342,51510100117918976274520047852777078806),(345,563001634159239199),(346,1612345298024652847),(347,8412679160296561352741),(348,5030428807030083101743865427042324),(350,131956429471856),(351,846777896961876020),(352,633889984766727043359760367669),(355,41376562113979853888524569182500208706),(356,126035018222850515277357075),(361,33248928320056223494045713),(363,72845455256526777952116878),(364,14020088513050675093573),(366,1441187618913361937),(373,2535603292888878156238792583053332),(375,1107986675685154966),(376,9076816020391130185906),(379,6383334645262242160775),(382,68009751991578509574258824),(383,869298643609600052),(384,33249260523574189116170278),(385,7932969247040450379935),(386,59485184138905808780496886024922054700),(387,170427993702431),(388,37783101291044110716018729),(394,136355548889175),(395,14646976032994075500562),(396,12282388532),(397,12550823988),(398,12013690932),(399,1693478818579161174),(401,1031425481684066356),(403,14020088509751603486811),(404,756683909819277361),(405,4237311749011144477127889428974987133825048607),(406,126035128867268016761905172),(409,3137905),(410,103916265185332),(411,101715899752500),(412,76473265985268412507660340),(413,846777896962129972),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(417,846777896022474804),(420,210014908588079),(421,34155954856778656444244021),(425,37783101291036414134501407),(427,343045836589659405751277957828553858367529),(429,855785096552431766),(433,828757449729155124),(435,123159664599126),(436,101717107875892),(437,136901614297140),(438,343045836792369592564501789755558651494420),(440,136902151045160),(441,106115288604724),(442,136902151184436),(443,136901614182452),(445,864792845495894069),(446,1116998273120780341),(448,1116998273120665653),(449,4464404828952696447005),(450,1396149423549374486),(452,3800484176835083935785),(453,262472608284849956900170817540),(454,113812608000135),(455,138555311210685),(456,981889732597473426),(457,933444573017660715312148398109),(458,1876183),(459,14020088513050473570349),(460,9113547359708362563741),(463,77380587052828648020451348),(471,35062317049477068147122196),(477,32038858784290777862602780),(478,136353804124257),(479,106115557187636),(480,131951932645510),(481,1139516820878729328),(482,851275997957562420),(483,1139514621251829812),(484,9335178530957926088861),(485,106115557072948),(486,106115556941876),(487,32040039443471537736613919),(488,756691059061342248),(489,14161658060),(491,103915459944500),(492,139100905906228),(493,139100905775156),(494,138003139313814),(495,118209782235295),(496,4612194981816908087344),(498,118208037175409),(499,113949449821378075852988457),(501,34155880939180379420876841),(502,19647258425752038678978582),(504,136354811609208),(509,614073270222567594489406726175),(512,69218124440399974285623348),(514,1445717610041499696),(515,869299742987010207),(516,8523265057949247488175),(518,136904298733751),(522,943345372953688209717109497897),(525,13245325257006199382081),(527,106115154288692),(531,279807698323392388059114111008),(532,210014103412795),(535,563003283426680863),(537,309519165997544756919495245870),(538,4464634509785517293576),(539,10957829906074121445417),(541,562980193548099613),(548,4612194981813821022239),(551,123160269267102),(552,9335169459981761642529),(553,633883637574033570398586331237),(554,118209781334044),(555,1080982120351064196),(557,17614360255194815450199064448174727207),(558,13577312605486631624745),(559,196820165517379),(560,887298196832829572),(561,743183008891191348),(562,950348591616016516),(563,124809201172684),(565,178125984538628),(567,20771662175347201345296185539804495913),(568,4612172442924828983328),(571,68009789011172394563412008),(572,62870046294216368882516103),(577,1468220762757849094),(578,1468229558850871302),(585,77380144655275139454468148),(586,633893310235212324460085911713),(587,1040449725516660871),(588,1035945575865442438),(598,15053020595190753755202),(601,132506252222609),(602,1396172513025007647),(604,3763487110841554223108),(605,855785096552194183),(606,1112492474402897972),(609,7464808181607925262507409217552425),(615,126458199482470),(616,4058675545121031979039),(617,1139547610023706843),(618,8449626711985977663541),(619,250084442072927238925756735520),(620,11806479192864413949969),(621,2535600815799799983376625553621052),(625,1657386791655301168),(627,896305396288897076),(633,123159664599136),(635,1108005919286091926),(641,1950076232314028040),(642,287236245327359959558202499117),(647,1896106156053831718),(653,131956496613585),(654,7563885733583007129735),(655,544994935452770372),(659,616563055420211386168579899444),(664,125358687854692),(669,968374535534575763),(670,196828688343107),(671,1396151622304178198),(674,1116972980930281500),(682,34155954888303853835837493),(683,13208364209366274596947),(687,122060220711062),(691,1013431975908991133),(700,76472749431397802812129414),(701,126035128804232467466305562),(702,1616852743728062486),(705,27649843316),(706,4464634543874539012166),(715,792356584742105985792734625824),(717,307041169708493860410606764060),(718,1876131),(743,126034243279434541378641926),(745,138555176222816),(746,7268863929742976516229),(751,633900261816902501809832304760),(752,1139547611030364308),(754,2150190453584585897409895756611588),(756,1080994217999245484),(758,563009331411722271),(761,170982246301758),(765,16644751523),(767,1711436585126035507),(770,7711247988944865099793),(775,9076622340864584368191),(776,7932987261437885997188),(777,4612077867331848757265),(778,67103463518288104782012558),(782,1878056573977665577),(784,1720443784716410974),(788,1607853794032148542),(797,1612356293946564646),(800,7181353014),(802,2535581002713029497046704324870164),(804,126035128925842852216061997),(805,4612122919272651931701),(809,1873559574306136134),(814,2515288684753360269625641346121769),(815,37480722248663321169739820),(817,1360499282686944387093446715847649129130197033),(820,562997786539589663),(822,2535563672459985595237813312790574),(823,1135039063399366828),(824,1080994217999302828),(828,13208377720165559361615),(829,13208364209366475989071),(834,123709488029855),(835,10537189489),(836,140752589668559),(837,76473708756679523212722364),(839,1697925786579361840),(841,13134644792563942072388),(842,118210789040263),(843,74960485212600413229056052),(844,14429691956),(847,1153045213423575185),(851,1724914395572043808),(853,564558692109422070631152033820),(856,1607853790005067805),(857,1387154319325175837),(865,15643388477438490722354),(871,68009752068149049088393352),(873,170427993727007),(882,4564057201005875482563798098837556),(890,37783101282017120587538480),(891,3726535069304258691113),(896,11806425149670295044143),(900,32039854985043497856811012),(903,136900472766504),(928,1909594969065955388),(932,1072091135268264128056886992937),(933,15385147569556372815908),(936,1720442135448969278),(937,1751958533056086060),(938,1787965337157812228),(940,1823994134176776196),(941,3318039),(942,1842008532686258180),(943,84672462872628),(944,15385147558008749203476),(945,1697892797337960480),(946,4169419059958408093725),(947,3547445),(949,562997786539630623),(950,136904097587362),(951,9298280527665604337704),(952,3481873),(953,3547409),(954,16644210785),(957,3449113),(959,3514649),(960,3547417),(963,1040449724644516002),(964,9187347846801478811700),(965,30528992813382848521510932),(966,3383583),(968,3514655),(969,3547423),(972,262460819745340580137078677510),(974,3252519),(977,3449129),(978,3481897),(979,1286291),(980,3547433),(981,1769972931565568044),(982,1135012671898640540),(983,1783483730447679532),(984,14499618272979467206722),(985,1819512527466643500),(986,1842030525603495980),(987,12876304794493026664514),(988,14942340130748496445506),(990,309519165702297758803371040788),(992,122609506836613),(996,1720497661054296119),(997,945861453948205654906489413735),(999,11363757332347545362452),(1002,140752589529248),(1003,7084306410963871440936),(1004,11363649248705133256724),(1006,11437445232199360487465),(1012,3547457),(1015,140754467790909),(1016,3252549),(1017,4888610422728648514998616997470353),(1018,224305472905220),(1019,3219805),(1021,3252551),(1022,3318087),(1023,68727597678654),(1024,15385134060406556999730),(1025,15532708012996233412658),(1026,14610298737421724516418),(1027,1333122117302255623),(1028,1794196),(1029,3252569),(1030,3318097),(1031,3318105),(1033,3318109),(1034,2810177),(1036,1612380482732572742),(1038,3514711),(1041,131957302001805),(1042,1013430326641557663),(1043,1468287283748200454),(1044,881482829618542753614930550825),(1046,307041169708493862060008423452),(1051,37783101282031965806452767),(1052,9150553421901131186296),(1053,279804977834532935916308471840),(1054,131951194325124),(1055,77682782150222549049270312),(1057,3416421),(1058,3449189),(1059,3481957),(1061,279807395833728110513388732462),(1062,117659019452456),(1063,3449191),(1064,3481959),(1067,436884901539864605),(1068,8301967182756440096913),(1069,963850593599782998),(1070,33854018585804027250196524),(1073,34156213174254881468710950),(1074,3481969),(1077,562985691240636438),(1079,1008886589873487968),(1080,68727597662268),(1081,657604719426961424),(1082,123156577591336),(1086,8302016733900568805522),(1087,4422080338314117699579800034803847),(1091,107605761626495690282967060),(1094,1715933587817988144),(1095,4464634519132641296416),(1098,9298023796647515365416),(1101,13134568224770857803817),(1107,85771571175457),(1109,1000371008327802053104945807404),(1110,210560839286815),(1114,1396163717603188789),(1115,4464634519131835858975),(1120,113945870734200160901775437),(1125,11806479219254303727645),(1128,12349120564),(1132,10872848518),(1138,63475357754257671850197139),(1142,41875550210088419466218110631497646120),(1145,7896071240446439505981),(1148,4464634545523806421054),(1149,711649014467035166),(1155,131956026753228),(1159,140752589545632),(1161,2494998853555208902241349538431006),(1162,34155954888307702462160927),(1163,14020088513049668231213),(1164,10551960984264655495182),(1165,37783101282029214879703069),(1166,20771337599837721755952508793843449885),(1168,30527406325835765505056788),(1169,1769950940997263366),(1170,118208775094312),(1171,4612235513113841639501),(1173,1441214007528054801),(1175,495449289687171103),(1177,108210667235642776568061984),(1179,20871848052),(1181,584376917884737610024945516597),(1182,495449289016123423),(1183,4464404828953770197021),(1184,68010157743385838343037070),(1185,14094443002827449352254),(1187,1121500773102043188),(1188,67405658192317795200655400),(1190,136900472864808),(1193,68915560921586090655162420),(1199,4464634545521256022033),(1203,51343966925628170535061760270892761132),(1205,4612194981816908365884),(1206,1117012568181407864),(1207,114856439392553120092176444),(1208,4612194981814492168223),(1209,105016045478050),(1211,153825244208511947824550666482823995916327),(1212,210015110160455),(1213,963856087936049173),(1214,2535581006945672002919285763260482),(1215,1135044006570106920),(1218,1459208065340842005),(1224,140752589152401),(1228,7748155322416967704697188575969311),(1229,4612194980714644938793),(1235,114852565098911131977130029),(1238,4612100385330925314080),(1240,1121499673590276148),(1242,13208377720165559099433),(1244,132502426419240),(1245,140752589136017),(1246,9445872513900076630220),(1247,732949363068065805943653335046),(1248,1333091880732491793),(1249,1153060608935755924),(1250,309519165702383328294594666525),(1254,1116972980930379896),(1255,338961285010684929392715775600818492080148),(1256,544968543952085012),(1261,10920792269752002215943),(1268,1153060607929049247),(1274,14094452012774811615326),(1279,1720513053948960862),(1284,732933046702085116059212627976),(1286,1720442135247331383),(1287,11807303351597028188189),(1288,93091014645392451370721300),(1292,1108003719927685279),(1293,139105000063037),(1294,9076653869361651695668),(1295,210015110283326),(1296,1720443783440949279),(1297,210013029818430),(1298,6789203555527171481652),(1299,287236245327382477558554165316),(1300,11363716796102272688133),(1301,3383639),(1302,3383607),(1303,18135842865286575351300104),(1304,1720443783642275871),(1305,3416445),(1306,4464634519132775612448),(1308,846777897297674292),(1309,1121499673590530100),(1310,2056340),(1311,140754468864148),(1312,1396149973036736534),(1313,4612194980714175078429),(1314,3383679),(1315,3137917),(1316,37783211921961261162004511),(1317,74355727132364972410175540),(1318,9334881264244320411700),(1319,1720435536634175550),(1320,20771337599841348607198328976205774877),(1321,1121496923536261172),(1322,1387177408264028189),(1323,279805582186631672750512799761),(1324,1157562001754161216),(1325,828760199582089268),(1326,1612349146651205702),(1327,968375087236694163),(1328,9150310206077084893214),(1329,3121473),(1330,1441187618913329169),(1331,140753663434974),(1332,74356022284786945529905204),(1333,9076626847213594787892),(1334,7932847631706153353351),(1335,8449437545956878884916),(1336,227057339318366),(1337,250083535267882063511752671273),(1338,11437445226701668032534),(1339,127008023134358),(1340,210015110414430),(1341,1153060606586691772),(1342,1720525),(1343,14094147636),(1344,122060220391559),(1346,1720443783441031223),(1347,11437445244293988393001),(1348,1855518784765689888),(1349,4612077867332318527519),(1350,1153060609539448884),(1351,19647332212727234408218646),(1352,1112492474402766900),(1353,869296994543542434),(1354,1679508),(1355,1441187618577842208),(1356,869298094457782324),(1357,140753663434912),(1358,11363739315200122454036),(1359,9335083923479846879284),(1360,58337607596433072041746484),(1361,210014103388211),(1362,756686660007526440),(1363,1080943079768596521),(1364,262470492037476332793191841836),(1365,139104932602039),(1366,140754199961652),(1367,846777895552704564),(1368,103366442246196),(1369,968383332164452484),(1370,1153060609606557748),(1372,1761428),(1373,4464634519132641165343),(1374,8449437548707335872564),(1375,1139548159779282996),(1376,1720437186975481918),(1377,105015844151461),(1378,3416373),(1380,1010270297401675909507230244912),(1381,1108003719927292039),(1383,1153060609002414132),(1384,138552827412601),(1386,140754468184116),(1387,4058707070319363227680),(1388,279804976653788186213557207060),(1389,37783212016545651845988432),(1391,3449209),(1392,9076626847211917049908),(1393,262474118076966323544475885574),(1394,31133566403653505653219348),(1395,8523251547150365147188),(1396,945894395664112099661947134046),(1397,3383655),(1398,108210888628097960200814670),(1399,475426708082676179631124676660),(1400,950360688727212182),(1401,210013029646387),(1402,8523251547150365376647),(1403,4612194985665198800944),(1405,37783101291024319976439840),(1407,139100570230836),(1408,9445872502353727963189),(1409,1040432129908023431),(1410,9445872508947844579380),(1411,115465624191453496815050790),(1412,309521886338902304169849552916),(1413,37783211921949166198513696),(1414,35061247115800046077214740),(1415,68727597457458),(1416,1711436585662906428),(1417,8523251546600273862791),(1418,1387177408263913501),(1419,100615985537171),(1421,15503909014),(1422,13208945173718607781929),(1424,950360687451996212),(1425,76473413554725098936934452),(1426,136903559872598),(1427,549505682778210366),(1428,101166008926236),(1429,68727597809726),(1430,3984960646211910934569),(1432,702644564997996597),(1433,11363716799950899028004),(1434,15385147574505182167100),(1435,1204276),(1436,68915560921586090655121460),(1437,13154541620),(1438,1139547610292166844),(1439,1396149973036736550),(1440,544999330948710431),(1441,14020390255875379257397),(1442,210023566000190),(1443,10920927384338698674214),(1445,1080950232232017972),(1446,562997786539687967),(1449,72846082535910472508784797),(1450,8855464076159572877366),(1451,609124836751513567388557918260),(1452,1008926177124515936),(1453,287221736446443471758726266900),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,262470492037476332793527459884),(1457,886453927976544622506294968326),(1458,9334773163559008436276),(1459,549700692145365843257385468049),(1460,7896030709700805820502),(1461,1441249191900200992),(1462,136903559774294),(1463,3547447),(1471,1860038327513047062),(1474,11437445230550092947487),(1475,13208377720165357772847),(1476,1396151622304153631),(1477,170427993604127),(1479,1612398075388420194),(1482,1794244),(1483,846764701547470995),(1484,62870636653085369849487502),(1485,1126035161940942995),(1486,11363487112520941248532),(1489,8080520668986331078804),(1490,14020088513050473963612),(1491,135254830145686),(1494,4501514520122959978537),(1496,1212485),(1497,14430011540),(1498,1441220604597764125),(1499,4169459608299785142320),(1500,1720442133703827487),(1501,269902968640626434001976442908),(1503,711654507393851420),(1506,1720442135448969310),(1507,2150128559605231334346751075393563),(1509,3137895),(1512,105565935476894),(1514,13171538285660035973180),(1517,13134545706772720951337),(1518,118210789040275),(1519,9150553435095270719608),(1520,15385147566807594008612),(1523,4612194981816908087334),(1524,1139547611432755384),(1525,609126650177158998776142250116),(1526,1612350795918647366),(1527,33551491928950896100589612),(1528,569516195697485668369336287366),(1530,4612194981816907989030),(1532,1396180210076278806),(1533,272377942098623948079652716566),(1534,287236245327382478658266857508),(1535,1612350795918622790),(1537,1657386792527913008),(1539,1720437186371239983),(1540,609136019573626447386241253544),(1542,34155954856761063452778527),(1543,4501514517372033490985),(1544,484581366593517631974580296715522227421220),(1546,140754200043703),(1547,950363987329343654),(1549,2150170653798176453410861072367660),(1551,2941237),(1553,4612194981816908103728),(1555,37783212016548400020979760),(1556,139104060145843),(1557,1139543212715417788),(1558,115466288269738199998799927),(1559,9150670494044522881063),(1561,1724926489730007071),(1563,1761301),(1564,8301827554674377605256),(1567,1616826354777866278),(1570,1153045214563803169),(1572,1612349146651205670),(1577,140754468921532),(1580,828762940978290711),(1581,6936718953624775065733),(1582,1612345298226036774),(1584,8855301943827497287845),(1589,6494006103054195196039),(1592,132506252222621),(1593,1139516821281816738),(1594,1139516820946182196),(1595,14610330271413866733609),(1596,140754468774107),(1597,1720443782971269151),(1598,9297978754048064987190),(1599,9298194926832661831741),(1600,111234310031324049505558573),(1601,1720443782971244575),(1602,125355601207437),(1606,140754468831293),(1608,1396149973036711967),(1611,14429618245),(1612,13208364209366676987945),(1613,11806425149670160670752),(1614,9335174010317412245661),(1615,1657386790648406055),(1616,1139531116677685405),(1617,7932901679850289528979),(1618,14942340134597927993410),(1619,9150454357554480742416),(1621,15385071001762416369684),(1623,1085473625552068770),(1625,15503966423),(1629,1026918033095172228),(1631,262474421489161483201370275844),(1632,13208332681418425950249),(1636,1711436585461653564),(1637,108207052178234428816678950),(1640,9150589481488032718968),(1641,1117010917370093688),(1644,115758115495227372037423126),(1648,1711436585461653596),(1653,122060220457095),(1654,122060220211335),(1657,1720443784716410942),(1658,13134604257418516668484),(1659,4169428084750654242847),(1661,13134604253569554685988),(1662,13577366650333441073200),(1663,1157564208629153856),(1665,389329884951174371177438968872876080545810),(1667,1441220604597854240),(1669,108312969494662),(1670,11806479192865621934111),(1671,1107989974287311011),(1673,1333121018260430853),(1677,13208364209364596613161),(1679,210014103388219),(1681,138003609215111),(1682,72846082454832482526281868),(1683,981902929958592674),(1685,981902380337037398),(1687,19647332181198188725927944),(1688,74961592138865116760277112),(1689,118211594346631),(1690,1387137825576951828),(1693,549495783079452719),(1694,4501428928088392564768),(1695,36875705778900111823470621),(1696,170982246170686),(1698,1859789),(1699,9445854497299388923956),(1700,74961333834901890245099640),(1701,1108007568553951367),(1706,13208332683068297371689),(1710,11806208975237504294929),(1711,1139547611433017528),(1712,1035950524204638342),(1714,262472003526792244406432153644),(1718,15436906723),(1719,139104395993293),(1720,1914091970952470598),(1721,7010591510958125006983),(1722,122060220588179),(1723,11363649242107862130708),(1725,52896666541324006669254792),(1726,135254360244374),(1729,7010591510957521100935),(1730,4989943235330579381132507864924200),(1731,1724940787072729168),(1732,4501514520123564343376),(1733,1761476),(1734,1876178),(1735,13577312604387119996969),(1736,1035925232349929606),(1737,708130115659372115451963482134),(1738,279807698139019523464284676127),(1740,74355727132375418374512679),(1741,13134604257418516668452),(1743,1720453),(1744,1396151622304153622),(1745,4612194980714980483113),(1746,117659019255848),(1748,19647332235249081641074710),(1749,11806208971389683367967),(1751,1286277),(1752,11363716799951167463444),(1754,139104395993310),(1756,1441187619047702557),(1758,123709957578897),(1759,1441187618913443888),(1760,9335137992517186986129),(1761,262472305979671133941301526556),(1764,123708950970527),(1765,15369650324),(1766,9445746389465640984721),(1768,27918278772),(1770,1153060608667033757),(1771,136904097587350),(1772,1153060609606557853),(1773,13577312605488510918735),(1774,4501501006575768625199),(1775,1441220604597878813),(1777,1761413),(1778,136904097587335),(1780,1067476821644779680),(1782,93091568047714663261249556),(1783,1108003719927685270),(1786,11363739317949035880468),(1789,13960265861),(1791,15369691284),(1794,1761485),(1795,136904097587398),(1796,140754468626620),(1797,14698111124),(1798,4612194981816908169281),(1800,981897982155915292),(1802,981897982156013608),(1805,9150409306713055330424),(1807,342311508388257798),(1808,175926222913567),(1809,115460348701911729183047790),(1811,14905446628856040955950),(1812,15089914069593136472110),(1813,2150190453584401461496005454520324),(1815,1441205211435089968),(1816,25233924197),(1818,13134604254669603110948),(1819,13134644792563807584292),(1820,1013398437381013534),(1821,7121262956101197283358),(1822,8302034724656288956432),(1823,860288145685758111),(1824,886453927976558133305177079814),(1826,626450254497965287935378170004),(1827,67102393472023290715431047),(1829,7010591510957722427527),(1830,8264965591174996852832),(1831,1720442135448633391),(1832,6789226074075533926550),(1834,14094753691269427855407),(1836,55314223014629288371585052),(1838,1139548161390158012),(1839,9150598490336890331256),(1840,9150598493085333971064),(1841,8892267488467496304775),(1844,3023169),(1846,20771398479259925756917312190813782062),(1847,819747495520755752),(1848,1657386792527716400),(1850,1657386792527601711),(1851,74959267587872811111186552),(1852,2150096369234905888835677150568454),(1854,15385327715191205191781),(1856,105015575683230),(1857,8523220018653901873302),(1858,1153054010859167904),(1859,7637744768021773295752),(1865,419248481433552829839782970026420777222164),(1866,136901412290614),(1870,126039962567257065372590100),(1871,140754468692156),(1873,62870636653088118829883534),(1878,14093821435702678134815),(1879,287230501269325153310246961172),(1880,1008892084880941089),(1881,279807698323486957053413761044),(1882,1153054010859184287),(1883,140752589545631),(1884,2150098845719558045365482201071620),(1885,15200572009439448866836),(1887,34155954856764911877791785),(1889,25233956985),(1890,139104932864184),(1893,125732085710601214736392230),(1894,1130507972356915350),(1895,35063018219430295808376868),(1896,13577312605485356417069),(1897,1000289707808124493122297569312),(1898,115465624150921100168511526),(1899,1153045214363123871),(1900,9335169459981761642526),(1901,1117018059967471669),(1902,67128366809123975659019971189421637652),(1905,846764701413154949),(1910,1139548711078707320),(1912,10330604571072852557832),(1913,136354475212887),(1920,1139532766213562525),(1922,2056388),(1924,1607818055877165076),(1932,1008926177124458592),(1933,4990027413439234782682563431899199),(1935,8781690634858644684966),(1936,140754468503740),(1937,15237519568273140015145),(1939,1720437186975457367),(1940,881448370804920226186556514355),(1941,18777495536829660305784121529328787462),(1943,77380107905921424382885918),(1947,15237519568273610039358),(1948,13577312605488510672941),(1949,1333127614860394513),(1950,1157564208629350464),(1951,277330607474187983474303238160),(1952,86871082803233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37fc0ef80f51079 0x7641ab44138c4e 0x107601a89cb0bb6 0x2dbc4288123069d) (w 0x167c2ac881f1036 0x14ac55f841d0247 0x280c1128d8d0d9a 0x129430b810d08f6)) (q (w 0x2dc01a851b13be 0xf44ca81c313da 0x284c239862f12c6 0x2a3a01ec0ad0c4e) (w 0x2654086822507de 0x1b544b18beb05c6 0x23443178a030d8e 0x277c25286171b1a))) (q (q (w 0x2dc01a851b1676 0x189c50984730b3a 0xf44d580ad0296 0xf8c130403d87e2) (w 0x434112812284c3 0x280c0c88995083a 0x2ed4130805e8247 0x48c4d5837f05c6)) (q (w 0x258c1e98667142e 0x122450188e90c02 0xcdc317847b09ce 0x1b5429586d101f6) (w 0x64c25286170d8e 0x27b405b851b1b1a 0xf41ca89df0386 0x189c50984730b3a)))) (q (q (q (w 0xeb41b6403d815a 0x2d41ab4123942e 0x26ac0eb8de9018a 0x193410c805b0246) (w 0x1354333866b0932 0x272c50984af1276 0x16e072896308f6 0x2c5f883fb142d)) (q (w 0x744223873d14c2 0x2e50189ed0832 0xeac17184050b2d 0x1804326800b1356) (w 0x15142ed85d9006e 0xf4c24484f9107a 0x1b54368853700b6 0x16746c681930d8e))) (q (q (w 0xd401e814b1426 0x258c30b8a03094a 0x27b405b851b0c5e 0x70c23980ad0c4e) (w 0xde7428e148017 0x140402dc1cf0bb5 0xd442640ad915e 0xde76b8036816b)) (q (w 0x21d2091c5c11291 0x1b746f640b5816a 0x241c2bc855c8297 0x29f450c8acb0246) (w 0x1b9c29989110c62 0x233a091c0b512c6 0x253c1e88aa510ae 0x70e05a896306e2))))) (q (q (q (q (w 0x70c48a8dcb12b1 0x25844ab817b0b4e 0x187c4ad8631006a 0x258c2998371129e) (w 0x70e09188f1016a 0x25840bd89151249 0x253c30f895b0c62 0x167c09188f106e2)) (q (w 0x258c37381c31a96 0x255a091c533016a 0x258c091876f006a 0xa143874123816a) (w 0x256c1b8894f1cde 0x5ee05a89630c3e 0xf8c0dc86a70ea1 0x234407d8d85119e))) (q (q (w 0x253c30f895b0072 0x258c1b586e906e2 0xe637f8319016a 0x219413680ad0d35) (w 0x1c5c44b88930fd2 0x3c9c2d783f30866 0x25445e284290e56 0x48c4aa8371129e)) (q (w 0x187c4ad86770dfe 0xe437080b512c6 0x3324387403982f6 0x258c01c889d1466) (w 0x1cfc5334039816a 0x5ee05a8963015b 0xe44b080b51371 0x29fc43e85da8073)))) (q (q (q (w 0xeb440487a70396 0x244401c87d7112a 0x2d44b18371129e 0x146c2ec40398e22) (w 0x1cd4269817b0387 0x2d44b180390046 0x1cd426981c28073 0x25c20bdc0b512c6)) (q (w 0x187c4ad8dbd112a 0x70e4b28371129e 0x25940e183291515 0xdc44a7896102f6) (w 0x2d44b1812312aa 0x2b40d2803911e2 0x11da056c0b512c6 0x108c19487d70a42))) (q (q (w 0x22943f483f509a2 0x2594091895518f6 0x2d44b18371129e 0x5ec0d98e3c82f7) (w 0x1cd439f883f12c2 0x253c05685db0bba 0x23c405a896306e2 0xfd435340398072)) (q (w 0x3692056c1ab18f6 0x6ce4ab817b8246 0xe743cc40398072 0x258a0e1c2d5036a) (w 0x31a130c0b50c56 0x2b5c27e83290942 0x208c14a8e150cee 0x3c8453d8e6f0bd2)))))) (q (q (q (q (q (w 0x6941bd83350e4a 0x1784118851b0bc6 0x187c4ad8ec50e6a 0xe42cf8371129e) (w 0x98405a89630d22 0x37ec23241b38366 0x86453e8d610a6e 0x244475b81cb1c2a)) (q (w 0x178c01c81230c3e 0xcde05a89630e6a 0x13441d784810385 0x19dc282891507ea) (w 0x69419b88f10dc6 0x8c4072851b0bc6 0x3b1439a85e106d6 0x6cc1a2817b12ae))) (q (q (w 0x256c4ae826112b2 0x258c1b8894f0c3e 0x167c0918955016a 0x258c4a686910072) (w 0x26ec194417b816a 0x256c4b088ed1846 0x25644bf89570c3e 0x5ec4b286ff1cde)) (q (w 0x2d44b18371129e 0x6ce05a89630c62 0x72c46780ed139d 0x25842df80370bae) (w 0xeb45a6896b11e2 0x256436f81b3155a 0xdc44a7861f12b6 0xe42cf812312aa)))) (q (q (q (w 0x5ec4bf895712ca 0xde13080b512c6 0x25ac34987d71761 0x29e444e884312c2) (w 0xdc39f8371107e 0xe42cf897f12ae 0x187c4ad817b12ca 0x256201bc0b512c6)) (q (w 0x1e6201bc03704c2 0xe746d84039809a 0x2d61f98c06809b 0x48e04480f70301) (w 0x2bb20bdc2811665 0x1cac3d586b70ff2 0xa9431d41b39a3e 0x12452041c38692))) (q (q (w 0x7cc71a4049967e 0x1ce41ed872484c3 0x229403785028503 0xffc0ec872d118a) (w 0x1144086890f0b62 0x17244ef896d1db2 0x1c2c37e80350832 0x351c1468f2108da)) (q (w 0x150c07287110d8a 0xdc39e8ab50d9a 0x88c0d488fc8653 0x3adc5b78a450b3e) (w 0x34ac44288790d12 0xd14194856d063e 0x11b455a870b006a 0x1cf41468f2108e6))))) (q (q (q (q (w 0xc7c31a8b22863f 0x1cf41468f2108e6 0x14c428f84ce863f 0x36242838bc68653) (w 0x280c1ff81531a76 0x282c76c88e9118a 0x3a0422682510652 0x1c94326867104fe)) (q (w 0xc7c18685c901c2 0x13e42cf84df0c6e 0x243c0ec81d7034a 0xd41a28eb70446) (w 0x2a4c37e8419010e 0x1504234801b0e1a 0x13ec31a89bd0d9a 0x94639e84af0d12))) (q (q (w 0x2b146fa8edb065d 0xb2c10e834f0f9a 0x9441cd842b18e6 0x26f4072870d1526) (w 0x18dc18f830d1386 0x88c27e890f095e 0x6c01a83451d6e 0x1cf434484fb0c6a)) (q (w 0x2dc58042518c5e 0x146c24a85e28653 0x18d419bc73d0462 0xd439e82510652) (w 0x9cc5014251863e 0x88c2b680cf13f2 0x1a4411b803b0582 0xc7c01a873d068a)))) (q (q (q (w 0x22a2111c251006e 0x1f343d086d31e76 0x27c2160c1fb1d3a 0x240406783ff1d7e) (w 0x167c0ec82c113aa 0x1a244878eb701ca 0x88c04383371386 0xc7c01a873d0832)) (q (w 0x3fa111c251006e 0x21f43448dd90f82 0x64c19486cd0a6e 0x88c2ce8d8d016e) (w 0x1fd2111c73d063e 0x8432882518eba 0x2fb2010c5f50be2 0xafc4e641e183c2))) (q (q (w 0x251472883c5155e 0xc7e1b48e4b0632 0xc7c70d80f70125 0x33245238c7a8127) (w 0x2bac5228ed4863f 0xac5d943298cee 0xd5e31b8036866f 0x182430382d50071)) (q (w 0xc34076814a86db 0xf46194879e86e3 0x2a5c504812f0af9 0xa9c3ef879f0c76) (w 0x277417186770652 0x9241f7861f13ae 0xca65558986825f 0xfc611180b3130d))))))) (q (q (q (q (q (q (w 0xca439b812b1519 0x3a42358ae48257 0x2da4185801d0bca 0x2b5c1f1835b06ba) (w 0x1d4c3d987ed194a 0x23f410e82210ca2 0x1bdc282830117fa 0x26bc4ec8677125e)) (q (w 0xadc37181c505c6 0x187c4eb89d50062 0x18c44ee86e9006e 0xca6315812b133a) (w 0x3943268c8d15b1 0x1be43718a3f17fa 0x19dc31589d5056e 0xdc171861f13ae))) (q (q (w 0x26740e2863113ba 0xade194836b0256 0xe6c6018e691935 0xb8c30f89d7167a) (w 0x4ac4ce863113ba 0xca615b89d3006e 0xca44ea86771d65 0x2774171861f13ae)) (q (w 0x39401b812b133a 0xadc4e986310bc2 0x1b346c689d48653 0x1934133871d15b2) (w 0x27742f080e50652 0xdc095899d0c62 0x99e15b89d30e6a 0xadc4e987351559)))) (q (q (q (w 0x1a7c483426784ce 0x373431582310653 0x6bc45c88db11fa 0x99c0d281c10372) (w 0x267415b89d30e6a 0x4ba133c6310256 0x26741338987044a 0x187c4eb80370256)) (q (w 0x1caa095c6370c62 0x454092412f9b0e 0x4960f48947107a 0x28d2133ccd90e59) (w 0xfc44ce83ef0736 0x133a15bc9d50db6 0x1934234851f0c36 0x69415b8c2b1e42))) (q (q (w 0x261c39c89d51536 0x19d459342b78c4e 0x8440d143fb8d5a 0x84639d82428347) (w 0x2cd2121c21f151d 0x36a43f086b50d76 0x8941a944058846 0x18845e58d1a86a7)) (q (w 0x18d401b441d8cee 0x179c6aa80ae8857 0x11063e684b4815f 0x111e2e185c116b1) (w 0x14cc70285791a4d 0x28c73b4451891a 0x1c8223bc1a1033a 0x13bc42e448b9dda))))) (q (q (q (q (w 0x1aec5798a0d0923 0x12660c18e4e892b 0x10d2251c4c71225 0x1b740fd8b470082) (w 0x10d66a08a408083 0xf12257c61f13ad 0xc64687835d0466 0x1eb460444bf86d2)) (q (w 0x2efa269c319057e 0x6bc47f44d58372 0x71475844eb838a 0x13fe3748ae089f3) (w 0x140e34c856d11f9 0x46c6b94511835e 0x151c10684111a16 0x3ec5948a25162e))) (q (q (w 0x836363815d0632 0x540b8852108f1 0xd6402988590332 0x28c36386c50516) (w 0x836106851082e3 0x118a1acc05308f1 0x2ca419f8a4b0236 0x14440ae831901f6)) (q (w 0x71445d420d841a 0x28ec5618c6a88c7 0x3c41e2808d10de 0x29ac71f840f01ee) (w 0x1ba44a384ff06c2 0x71418c892d13da 0x118c275820d034a 0x35ec1ae45118382)))) (q (q (q (w 0x22471f83c5005a 0x3dc52d833d067e 0x24b44f68e4d0dd2 0x7042318511038a) (w 0x8340d2831909d6 0xa62928028805b 0x18c441e45118152 0xaec2888e1b0a2b)) (q (w 0x31228bc1150236 0x3dc537808912a6 0xa2c70d8e5f0126 0xd7460b86c50dd2) (w 0xc6420880a90a2e 0x145e18c8a24818b 0x6c295c6311289 0x23ba062c0c50a2e))) (q (q (w 0x6bc4854517835e 0xc6407d833c8a5f 0xa1431689008a73 0x187c48186331212) (w 0x74c31889088a8b 0x240c1f18545006e 0x18ac59c45458c3e 0xa418c88fb01aa)) (q (w 0xd7425f82bb058a 0xf6c011854503d2 0x6bc29c839b078a 0x14bc37485170632) (w 0x8340d2802d018a 0x230c39f86fa8053 0xe6c1ae821d17ce 0xafc45e80231c7e)))))) (q (q (q (q (q (w 0x3dc5378a4d06c6 0x1ba443988bf001a 0x231408d81150c3e 0xc6401481c11e82) (w 0x13fa014c02d041a 0x8340e088c501f6 0x318461c40c58052 0x20f40298059046a)) (q (w 0x3c407b81a50832 0xd6202cc3c51476 0x18941238527190a 0x28ec02c85290c66) (w 0xbbc1b08a6b078a 0xc6430f86e909fe 0xa401681a50832 0x23c23c4059818a))) (q (q (w 0x38fc5b384bb1cc2 0x14a44a280a305ae 0x93c047896c81ab 0x1b1436382470516) (w 0x2b9c1ad88590126 0xaee06a8529143a 0xf141b18aaf1399 0xaec162c4111c7e)) (q (w 0xb1206ac94501aa 0x14444e642bb928a 0x1b1c1238d9111ca 0x2874573835b0126) (w 0x24e06a8b4b0576 0x12ec0b886e51521 0xcea06aca1d06b6 0x2af417b8b991976)))) (q (q (q (w 0x3542088e3f078a 0x2405189411cbe 0x16448589450126 0xb401480c5035e) (w 0xa60d28319041a 0x28e2016c1b911d1 0x384404880c91586 0x441c8819b0b7e)) (q (w 0x103c0098e3f0236 0xa3c75140598146 0xa4c0298361097a 0x2418c80590962) (w 0x28c0098e3f0236 0xa4414e80c880b3 0x229c051852500b2 0x38fc27c81a50372))) (q (q (w 0x16601484d50026 0x6e4048c56d11b5 0x28744a386ef005a 0xa426a811b00b2) (w 0x6e4342809080b3 0x24e01484f909aa 0xac066852911cd 0x2bbc4b981d30116)) (q (w 0xe6c3d683e31c7e 0x106418c82bf09a6 0xae01b88e1119a 0xc641b08a6b048d) (w 0x187c01580228117 0x187c0458e590dd2 0x229c76286370dd2 0x164049802d0372))))) (q (q (q (q (w 0x69401484d509f2 0xae34284f88053 0x1b6432c82d90a3d 0x6e4015809080b3) (w 0xae014836b005a 0x202045c6650501 0xc6404580fb153e 0x199c391408b8056)) (q (w 0x2c411d89071d9a 0xf6c07d8ba31c8a 0x24e0408e3f0236 0x1a5c0be80330221) (w 0x24c1ed8b4b16ca 0xcc39c8ad48067 0xda40d284190116 0xce015802906d6))) (q (q (w 0x21cc49485bd1b81 0x4c00d89450ada 0xdac0198017001a 0xce0e0802b0052) (w 0x48a045c6990055 0x24e23b8b6707ae 0xf1409183591399 0x24c730808f049e)) (q (w 0x24e294831906ca 0x23416b819502fd 0x14a42088e3f078a 0x23c127827c8163) (w 0x24c73082d70732 0x273470d84770146 0x24e05885290246 0x2a4692808f1cc1)))) (q (q (q (w 0x31629483c50fe6 0x3560a480f102f9 0x231405880c50126 0x2c607d817c8127) (w 0x31608d88590029 0x31423084650a8d 0x53407d8181011e 0x2c606a81230162)) (q (w 0x38fc04680fb0301 0xd5436b40b18162 0xe3c0cc801908ca 0x5cc047801508ce) (w 0x349428885bf0b72 0x38fc17987f30152 0x14a418c83d7078a 0xa401580330162))) (q (q (w 0x15b445c40a9834a 0xdac0d280930152 0x22c0e0802b0052 0xa41b5808b0bf6) (w 0x280c11589f88117 0xca2049ca13142e 0xac0d28dcd1dae 0x1064019808b0e8e)) (q (w 0x2a52054c02906d6 0x17742dc890701f6 0x22fc30b88bc8163 0xac0d280b0818b) (w 0x22c20c80330e8e 0x312058c02906d6 0x11746c786770c9e 0x219405885bf188a)))))))) (q (q (q (q (q (q (q (w 0x231c36c86f31102 0x1d1c05488c51186 0xdac20c80330116 0x7040148369006e) (w 0x15b422a89d28067 0xdac4f6802b02ba 0xae0e280330052 0x14bc0d7850309a9)) (q (w 0xa6014836b0056 0xd5c2a5862b0061 0xd447f856f1216 0x3b142b588fe8057) (w 0x23f42b6890b06d6 0x1572015c90d0056 0x1712019c53308a2 0x15b44c3408b9d3e))) (q (q (w 0x15bc01a886e8153 0x2c641e8631139a 0x216a062c4c51b85 0x2c441e852b0ada) (w 0x148c28d40b183e2 0x3c608f8b6881ab 0x118a088c5bd088d 0x190c5a141238382)) (q (w 0x5ce0e3851c82e3 0x269a073cc7501cd 0xc645ab417d8dbe 0x6560d78daa82ff) (w 0x3620e3c6831bb9 0x1b6c32440d981b6 0x83622c870883e3 0xe0a127c6e30a09)))) (q (q (q (w 0xaac0e141ab8356 0xa061d6832c8387 0x20a148c6ff1ca9 0x18ec58340838dbe) (w 0xa7632884c28527 0x1872155c6771b29 0x1b7c1754215842a 0xb1617a80368577)) (q (w 0xda103c207006d 0x18bc01b42d785da 0xbb6311803685d7 0xda177c379006d) (w 0x1f401b42f586e6 0x1de03b803680fb 0xda038c071006d 0x82c01b407580ea))) (q (q (w 0xbde1b480368417 0xda119c233006d 0x1ec01b42398472 0x8d611a803680f7) (w 0xda194c377006d 0x924122403784ca 0x91e1248246848b 0xdfa10bc249042d)) (q (w 0x92431c42658492 0xd561248380865b 0x56a124c24906f5 0x14544e6415b8dbe) (w 0xd861a48f3e86b3 0xd4418982b10929 0xfbc506817d069a 0x167c5d343638dfe))))) (q (q (q (q (w 0xda6318808686cb 0x5da1b9c70b1bb1 0xae21bbc8a310a6 0x84a15cca17075a) (w 0xde629985431a66 0x2dbc369837b932a 0xdfe42b88e9114a 0x326066804f0191)) (q (w 0x3e41c0c0f30161 0xd9608083648707 0xcaa10ac64f0429 0x188446083ff0c82) (w 0x21ec519867701a2 0x1bfc3798879148a 0x1adc5c7855e8657 0x23e439581010b3e))) (q (q (w 0x22145b783ff1482 0x1bcc43c8a4515d6 0x15821c7c6770dba 0x2f144c4859f0dde) (w 0x14cc58d89e5071e 0x167c37780328733 0x6c1c78bc51312 0x15021e2c4f30d22)) (q (w 0x1cb41ff89890f0e 0xf144f28cb30b3e 0x13cc348801b0a66 0xe4c6d788dc8037) (w 0x115c30b89e30de6 0x32cc2cf8a211312 0xf164f389b30d22 0x27bc1e2832b13c9)))) (q (q (q (w 0x1b742a583990036 0x35da00dc4f31366 0x7d412a8e2b1c3e 0x11a426584a500ca) (w 0x210c40388291b36 0x221443d87a90ece 0x279436d89e71366 0x10ac37989e303f6)) (q (w 0x484058801d0c36 0x764f186db17ba 0x7d615083ef0711 0x22143b38c371539) (w 0x278c0fd86db0de6 0x35dc35d801a8733 0x2ae41ef80e511fe 0x22143b38989125a))) (q (q (w 0x27ac3798879148a 0x13ca00dc4f30db6 0x344c12843c59b16 0x34cc1c0854884a3) (w 0xc4419843818a66 0x8e44f243d781d2 0xdf428f8295006e 0x1a5403a864d0ce2)) (q (w 0x1504343868b08d2 0x1e9c7028daf1566 0xeac1d688dd13de 0x14cc49686f10832) (w 0xe6c2f5856d13a6 0x157a11cc56f13d6 0x1b4c08088ff0222 0x1bcc4428b6f055a)))))) (q (q (q (q (q (w 0x57434386951312 0x274c70289e70dba 0x23fa156c56f0ada 0x2cc42af86d30222) (w 0x38142998ab91b3e 0x1b74379888516de 0xdf62b7856d13a6 0x2f74207cd9f0161)) (q (w 0xab41be89891a66 0x27ac2b689d30a66 0x8e62b781f30472 0x21ec4f2821505d9) (w 0x1b7412986f30cee 0x15bc32789e71366 0xdf61ca89e2855b 0x15bc2b689d3055a))) (q (q (w 0x111e05d88fe855b 0x15bc2b68de313a5 0x11666c589d288ab 0x11860ef8b3b10dd) (w 0x35b419082f11a4d 0x1e1c2b0886f1afa 0x24b423a846d0c22 0xbc62998d330dde)) (q (w 0x1b6c1d6861d1ba1 0x85443d8ec288c7 0x119e31589e288cb 0x11d630f89e504e6) (w 0x11de24680511af9 0x23745fe82d1013d 0x274c07d81f30b5e 0xe6c3b687890676)))) (q (q (q (w 0x8ac20a859f1992 0xdd44f3892d1366 0x193c35a830b0cee 0x107204fc46706ae) (w 0x4742cf856308f6 0x47629986e71bca 0xd5c185c59f0455 0x20020afc6e702be)) (q (w 0x18840f0889d0a9e 0x10762f386df0dfe 0x15342a88d710d85 0x179c0af89d3083a) (w 0x1bfc49689e30dbe 0x314a04fc09f0c56 0x29645f4815f851a 0x267c1ba809f13de))) (q (q (w 0x21fa04fc99f0076 0x77474084b70a26 0xcc23b8acb0116 0x2ac422680b102be) (w 0xa3410880e71c0a 0x77c299892d15fe 0x2b2c2cf84468067 0x2cdc437408b9a96)) (q (w 0x27bc0ef85330116 0x11a4130833e8117 0x77c437846101ea 0x1ab458e842a81cf) (w 0x32bc3268541093e 0x1b6c1cd83bf0142 0x57e718887915d6 0x7cc71a84690a81))))) (q (q (q (q (w 0x210c045815f097a 0xcc4f78e3110f6 0x15b44e98533125a 0x278c36d829b1312) (w 0x111a019c9eb0c4e 0xda0afc59f0222 0x33b467588ff096a 0xcec21f815f1502)) (q (w 0x11a42368e3503e6 0x2dbc42180e7078a 0x22c442887b0d92 0xcc67f8e3113de) (w 0xa6c4c4856d13a6 0x189c4f186db133e 0xce04f89ed13d6 0x2a042af811710dd))) (q (q (w 0x44423684588117 0x330447f847b0116 0x21e45b78aeb1716 0x15b44e98e31110a) (w 0x89431389e30bce 0x1c0aa8d1281cf 0x50405787f90f56 0x62c0c480470286)) (q (w 0x1e9442887911982 0x1f443e988430d06 0x69c5c5844117f6 0x44447f83ff020a) (w 0x274c4f389b30b3e 0x11e11286db0bce 0x262401980e705e9 0x77c4cf89eb0536)))) (q (q (q (w 0x27c4f6856d13a6 0x29145518c908067 0xffc442887916de 0x1abc2f98bf8815f) (w 0xffc08280af0de6 0x328c7058f18815f 0x118424384e7063a 0x24b4540808b10de)) (q (w 0x381408840e783be 0x2bc47f80e702ab 0x39e33b856d13a6 0x68c0afc2f108c1) (w 0x1a4407389891a66 0x274c29981df0066 0x24b404f89ed0ada 0x1a4422b4033933e))) (q (q (w 0x67c718409f8536 0x11cc08889e311fe 0x187c4f68d8b08da 0x32cc2cf8b1b0202) (w 0x2c6c04f8989033f 0x27b42b689d303be 0x267c01989e50c3e 0x23fc4cc8a788067)) (q (w 0x4646ba84f70b3e 0x26cc2b9845510de 0x7c42998d330dde 0x16443c8a450bce) (w 0x2794718887b1466 0x16631389e30dfe 0x349c289801d1bdd 0x76377892d16b2))))))) (q (q (q (q (q (q (w 0x113c23d88190605 0x21bc6ba8bdd0642 0x2bac02c801d08aa 0xf0c4f78e3110f2) (w 0xec4f685331a66 0x278c4f285e70d22 0xe6421540598c4e 0x186c31380591312)) (q (w 0x267c348803b13da 0xab44f540598066 0x8e40888450813f 0x1d9c369833111fe) (w 0xc341cc89d116de 0xbc47188989110a 0x30dc5ca847313c6 0x24b436e809f13de))) (q (q (w 0x18ac11841a38962 0x31da0d3c9ef14b2 0x7ec4cd8bfd074a 0xdf40eec6e10c9e) (w 0x279433b81a706ae 0x27b42b8861f1016 0x152c01989e70346 0x119a0d3c05913d6)) (q (w 0xd5c33b880b03ba 0x187c37889e50ae2 0x27c4f6854b13ce 0x9cc4f1409f93d6) (w 0x37bc31589890202 0x1b9c555835713ca 0x7764f7899f0c3e 0xbc422b807b0949)))) (q (q (q (w 0x29140d489890036 0x1bcc442887916de 0xe5408086dd13c6 0x157447f859f09ea) (w 0x6e2998a191bde 0x89411c82eb13c5 0x3b41a789d10662 0xaa42af88dd0202)) (q (w 0x22140888b6f0ece 0xc341c786f311fe 0x1bac37789e51312 0x7744f686dd0036) (w 0x27c7028b591a4e 0x14cc02c89eb034e 0xd5a02cc033125a 0x27b204fc10d04e6))) (q (q (w 0x194a0d3c56d0c56 0x27bc11582150aa2 0x278c04f89891556 0xec4f28357034e) (w 0x274c2b689ed0c3e 0xce019899f00b2 0x388c2cf821d1995 0x19dc5758a4515d2)) (q (w 0x28cc52283628077 0x221443d887916de 0xec1f18a8880b3 0xdac014811f128e) (w 0x109479b87de8077 0x251c4688e4c813f 0xec4e9809f07c6 0x27ac15582e311fe))))) (q (q (q (q (w 0x18ac1ab863113c6 0xcc4d9802906d6 0x27aa01dc61f13ca 0x2794019823d0c62) (w 0xec4c484670c3e 0x11c1f3411f86ae 0xcc718856d13a6 0x27ac31389e30856)) (q (w 0x274c70288dd01ce 0x11e08f89ed0ada 0x14cc699841302bd 0x11c0cf89e481cf) (w 0x15b44e980e71312 0x14cc53f811f13da 0x47c4f6856d13a6 0x375c3e48b5a808f))) (q (q (w 0x1f7c080812d148a 0xcc1f784231b52 0x15c2073c047061a 0x27ac1148e27101e) (w 0x152c4f380e70c62 0x2794023830d0066 0xd5a073c9ed0c3e 0x27b4073813108ea)) (q (w 0x44404540e7808e 0x32847028daf1a4e 0x13ac27c886b13de 0x11c019892d0262) (w 0x40449b8a408117 0xfbc49684510abe 0x39c02386dd0066 0x4145bf8582823f)))) (q (q (q (w 0x47c2cf811111fe 0x11c36e80331c0a 0xeb451a411181ce 0x1b74045811113de) (w 0xcc02383ef01ce 0x741788b948117 0x27b42998e050c4e 0x22c4c480470c62)) (q (w 0x2d640b4855c803b 0x38141788b951a4e 0x2624377892d0a66 0x2d62073c62b0116) (w 0x68c7028d270036 0x24b400e80e713da 0x22c4c486ef008e 0x15b431889ec8037))) (q (q (w 0x27d200ec01b13a6 0x1e7c30e8a450736 0x4e4572408b8f42 0x344c12c8e2b08d6) (w 0x1d4c6b287ed0116 0x2ff4110864d0ca2 0x93c18086f713de 0x26cc3718da303f6)) (q (w 0xb8c33b804713ce 0xd5c00e89eb0066 0x15b44f6861f13ca 0x27b4233801b13a6) (w 0x6e00d89d30ada 0x2ae43d380f906b1 0x24b40aa876c803b 0x22e0178336808f)))))) (q (q (q (q (q (w 0x39e373849d1af9 0x1bc410d801d11b9 0x13ac08088ff07ea 0x39c08c89890066) (w 0x11dc43780471b16 0x3e600d808b0dce 0x1b5c2cf88a51689 0x2e146b68e0716de)) (q (w 0x3e41ab8413093a 0x39c08c80df1312 0x11c47f83f51b16 0x2794045847710de) (w 0x6c019861f0dce 0x128423040478a66 0x4b46d4408b8036 0x37e18683ef161a))) (q (q (w 0x37c1d587a711b9 0x21bc1cc807d0246 0xcc00d802f08e6 0x11c4f6808b0dba) (w 0x1502017c5330a82 0xbc4c4839505e2 0x48c09a402f8a66 0x1d403982251176)) (q (w 0x279434a898907de 0xbc028849700aa 0x6c03280330a66 0xd7c1618246805f) (w 0x11e190811914be 0x15617183d104ad 0x22e46e876508cd 0x274c2b689ed0066)))) (q (q (q (w 0x187423340df805e 0x27b40198a650fc2 0x39e01789d30ada 0x8840fd85070cbd) (w 0xa4c12c869d08ba 0x2bac52287a310ca 0xb8c3ef87e30fca 0x3acc4f140f98cee)) (q (w 0x150432680e508e6 0x3b3436a87230a86 0x3e421283e31e36 0x39c1cd83a9073a) (w 0x22ec09184d111fe 0xd64028805300e6 0x6c03280df0f4e 0x27ac33b803305c6))) (q (q (w 0x27944f786e90c62 0x274c2b689ed0c3e 0x36bc0454053805e 0xcc31889eb00a6) (w 0xbc4e9856d13da 0x278c31389ea80a7 0xfbc112838900aa 0x6c03280531312)) (q (w 0x27b430f89e50066 0x14e01789d30ada 0x36e409e848101d5 0x237427c8cc10d06) (w 0x278c56a85e7039a 0x1dfc3ef86270e66 0x1f4c51689eb10a2 0x8941a880550fa2))))) (q (q (q (q (w 0xec4c483ef021a 0x279c4d989ef00a6 0x2794019801b00ca 0x274c2b689ed0c3e) (w 0x154462e4053805e 0x22943138a8513c6 0x1f445b789eb10a2 0x434112835100aa)) (q (w 0xcc00d806507de 0x15b44f6861f13ca 0x156029802f13a6 0x2c5c78d84f90845) (w 0x1cc03c886f0642 0x299412a88bb043a 0x7ec30e87e10f42 0x23fc374801b00ca))) (q (q (w 0x262401d83ad169a 0x274c2b689ed00aa 0x119c0198053005e 0xbc4e9856d13da) (w 0x15b41ab89ec8037 0x6e00d802f13a6 0xb4467e82b1168d 0x14e1d28db08077)) (q (w 0x28ba02ac8470e81 0xa5a032c06d03f2 0xad460d408b844a 0x2fbc3958a5d14f2) (w 0x17c206fc6ff0bce 0x2f54370865b03fe 0x39e37083b50cb6 0xf2c17f823302fd)))) (q (q (q (w 0x25604a84dc81d7 0x6400a800f0161 0x5676b85bf001f 0x28e200cc1f7032d) (w 0x48409d40f9840e 0x3e2088c2f7046a 0x241a07cc2f707b2 0x324065808f014e)) (q (w 0x148428c8906814f 0x72c45440a7814e 0x1c4c13d40c983aa 0x143208fc5890b1a) (w 0x316c1a041219ce2 0xb8c0ca40f781ee 0x1c403b883c8247 0x3400980b080e3))) (q (q (w 0x15bc017400d802e 0x18fc50686408027 0x12475c40178c86 0x97c36e83ef0e92) (w 0x12c089402f96de 0x4042cf84348093 0x1bf41ee8d2307de 0x1e9c0c78ab3132a)) (q (w 0x2c6d7868706f2 0x1d340068a130a66 0xd5c2e484190856 0x33442288d488097) (w 0x242c03bce051b3e 0x3429988e910ae 0x4c66938d488227 0x362089c04b0225))))))))) (q (q (q (q (q (q (q (q (w 0x38141ca800f1ada 0x14cc59880ff1bde 0x14cc55c8d9f01b3 0x44c09ac61f0dce) (w 0x4141f6404b8096 0x192c077838a8227 0xeb41f78b0d03da 0xd6209dc1c50dc2)) (q (w 0x4ec4ca8d33162e 0x282c0b5890b1b5e 0x1644474858d1396 0xd5c0258a170a66) (w 0x3cc56580b08097 0x14cc37388d311ea 0x7ec7848bda81e7 0x5562e0800e8277))) (q (q (w 0x4041868b7f1d75 0x2c6c4fc80e5132a 0x167c0058ab906f2 0x32cc50188e90096) (w 0x11a43c5415f9406 0x3944ca85410bce 0x2c55c837913f2 0x14cc02588e902be)) (q (w 0x2ae40b78b1a82bf 0x5ae0ae81698a66 0x27e42a084690275 0x3b40b58a030016) (w 0x12c299815f0756 0x71441d898c82bf 0x14cc30f83e51a66 0xeac0df84d682d7)))) (q (q (q (w 0x11a44f8816b11c2 0x1db46c583950b3e 0x3430f8a0105c6 0x18c40af804b02d7) (w 0xc34572416f82be 0x33dc69980f282ff 0x3ce29982e30116 0x34cc4fb817f1325)) (q (w 0xf0423480f3072a 0x14cc6c58ab91b3e 0x12c61b813502ba 0x57c318816f02be) (w 0x3ce01a89e28097 0x6a001c00313c9 0x12e025815f806a 0x1bf460183331789))) (q (q (w 0x44023416f8c9a 0xd62023c6e70c3e 0x75406180a70112 0x23c007408980e2) (w 0x75472f8089019a 0x1b8415c407180e2 0x24f447b4089942e 0x19dc6998acb1302)) (q (w 0x187c4cf89a91346 0x3622047c5330dce 0xb044c640a78ba2 0xda406380a713e2) (w 0x13d427e801b052a 0x3c41185e90b86 0xdcc32686fd0bf2 0x37546ec8c9d05de))))) (q (q (q (q (w 0x23c5f48aab0e6e 0x742cf80e508ee 0x1db46c58ab9026a 0x18c4373861f0096) (w 0x1fbc00f408f801a 0x4ba00fc6e3165a 0x8ac4c540a78cee 0x34cc1e040c3932e)) (q (w 0x7d2066c5331572 0x28044fb89930dc2 0x474480412f942a 0xc3449e8ae513f6) (w 0x1ef2061c6770186 0x28144f8898d061a 0x3341ca812f0186 0x11a43b6859f0c3e))) (q (q (w 0x2ae41e080e51b16 0x18c4047800d026a 0x23e1ab804b0066 0x30e5758a4501bd) (w 0x195c1cb8d351119 0x367c3c380d8819b 0x10d206ccab90a82 0x14cc06c412f87fe)) (q (w 0x4ba06cc00d0dde 0x13f4536890b0202 0x11dc12e848b1596 0x1dd42e582131a46) (w 0xf542998379132a 0x26ac6ec86fd0d8a 0x17545d9412f8096 0x4c20bfc3c10162)))) (q (q (q (w 0x2e5c0bf80091c0a 0x341ea81c91942 0x2b143838e928263 0x24f43e684350cfe) (w 0xc34369810507fe 0x2ae41bc80e5132a 0x26ac098890b0b4e 0x284c0ae87111416)) (q (w 0x12c4f6812f1e7a 0x4be00589f90dc6 0x1de006853300ed 0x54c5628161065d) (w 0x1b4c08283ff0f9a 0x2652098c0ed061a 0x169c09880d981b2 0x23a40dd80771216))) (q (q (w 0x2c4fc86e3025e 0x672097c08f13da 0x38e0a48b9701c6 0x242c501883914ed) (w 0x4c6505842f0402 0x193c1768d891405 0x17442e5800b13f2 0x5265098a170dfe)) (q (w 0x340e4811701c5 0x26543c3838081c7 0x27e411581311406 0x5242e5800b1b5e) (w 0x14cc2c888e91426 0x23c4f6812f142e 0x2acc2af4117801a 0x38e0068daf01c6)))))) (q (q (q (q (q (w 0x2652098c14f1a4d 0x280c23682a10702 0x20e40718b1b19a2 0x4c2025c04b1356) (w 0x158c058821308da 0x1bbc699838117be 0x12c485842f132a 0x10ac0058daf13f2)) (q (w 0x23a437081170d22 0x4bc50b85330b22 0x12e006808f13da 0x23e11180b31329) (w 0x3032025c0350095 0x16044b640e38b4e 0x27e208bcdef0ac2 0x1dc485412f872a))) (q (q (w 0x280c5098677127a 0x5a44f680d90263 0x152c4be812e8293 0x280c4e58a0b0096) (w 0x52450b812f9426 0xc120a4c9ed02d2 0x4c44f6414f970e 0x4c60a4837b05da)) (q (w 0x4c450b82ed025d 0x1eba097c42b13da 0x34c2098c3a5076a 0x586299844f1b5e) (w 0x242c5018cd11965 0x28b457586d3136a 0x27e41868d770f7e 0x150c4ca80e50016)))) (q (q (q (w 0x14cc50983791c0a 0x280a0a4c12f0292 0x33444ca8cb30542 0x2c4fc86e319a6) (w 0x41406c41699c0a 0x280c13980d882ff 0x5a4485817f0c36 0x2c4fc8691025e)) (q (w 0x334c4ca40d98292 0xeac42b8b0d1216 0x3b44f681bb01b2 0x23a400589f90dc6) (w 0x34cc6d780b081b3 0x20e20b4c533162e 0xa845018b1b1b5e 0x27e43718169132a))) (q (q (w 0x186c501417f8016 0x3cf44ca801f031f 0x7e00589f906f2 0x36bc109853b06b1) (w 0x34cc0b086ef022e 0x36bc5ef41178a66 0x285c2178995022e 0x27b40bf890b003e)) (q (w 0x3640a48691025e 0x26b403b8a16803f 0x1de0258169132a 0xde457989211329) (w 0x242c1fa85a706fe 0x71400589f900ee 0x36409789ed003e 0x9f200fc53303ca))))) (q (q (q (q (w 0x342034077801a 0x45e00682fe81b3 0xf1a097c00d0925 0x3446c4149801a) (w 0x5a60068a2482c3 0x38fa0bfc00d195d 0x345a94195801a 0x6760068b04832f)) (q (w 0xf7a0cfc00d0791 0x3409441a3801a 0x69e00684008253 0x3aa0d4c00d1565) (w 0x1bc0d6400d801a 0x7e01a801e81d7 0x26d40d6cc1f1aed 0xd1411182488393))) (q (q (w 0x239c42b8908839b 0x3844be898a83bb 0xd5c00f41df8c82 0x4d61f2813483cb) (w 0x7b629986e71596 0xe1c382884b1955 0x19f433f87cd13e2 0xffc3158153086a)) (q (w 0x6c449e86d3020a 0xc3430f89030b4e 0x32620a9c34501c2 0x72448041ad835a) (w 0x54c31580e3061a 0x38e04381ed186e 0x29d20a9c30d0359 0x6b65168f2306ca)))) (q (q (q (w 0x38e0f280e3003d 0x10dc139827102a5 0x278c112867703f6 0x18ac37d81cd13ca) (w 0x187c07185d314b2 0x794043801f0dce 0x426084848282a7 0x47452a83c111b9)) (q (w 0x278c47f87bf1bfe 0x27941848449035a 0xc34373861f006a 0x7c0a980e3010e) (w 0x325c71b40e383ca 0x224415d884501ca 0x27c40fd8ce10c9e 0x2aac502862b0dfe))) (q (q (w 0x47630f89a3131a 0x27ec4c58aab1341 0x1aec538884082a7 0x362c2348ae517b6) (w 0x4d20d6c8f50b4e 0x19dc0f681ad1a66 0x103a09ac533010e 0x4d40a94047808e)) (q (w 0x21c08e8c370c56 0x7ec32782ba826b 0x26841b78046835b 0x14cc69986ff035a) (w 0x18ac0ef8c37008f 0x4d4043811d0a96 0x4d601a8988823b 0x4d460a8035133d))))))) (q (q (q (q (q (q (w 0x279209ac11d14b2 0x262a0d6c61f006a 0x1b843158b5508de 0xbc40728bb28363) (w 0x6c43158035008e 0x1bfc04381ad0cee 0x12c071811d026a 0x17da023c1e5003e)) (q (w 0x210c432884b1592 0x1f942d285a11c52 0x20ec37b8a730fc2 0x38bc0fd86e307d6) (w 0x22c4fe89f1038a 0xd14070830d05c6 0xe244fb404b87de 0xfbc02580e39402))) (q (q (w 0x357c6d180228097 0x187c04589e513e2 0x18ac1f7804b01c6 0x1b9c30f83450492) (w 0x7b447a404b8832 0x264c4c682e319ee 0x7b4480408b8c3e 0x7b41f288c881c7)) (q (w 0x38c3b285331a66 0x18ac0b582e319ee 0x772071c04b0116 0x14cc69981a3003a) (w 0x794025808b01c6 0x23fa00ec047003e 0x7b44f289b30556 0x18ac30f803501e6)))) (q (q (q (w 0x7c0f28047003a 0x11c01a89ea808f 0x1a14481401d803a 0x72023c9e5131a) (w 0x198a00ec01f0c62 0x1bfc2d185890b1a 0x13342648a26803f 0x3bca025c59b105a)) (q (w 0x744ef8a17011e 0x741de408b9356 0x14c0668aa881c7 0x1b8404288970ece) (w 0x2f9c15283e0819b 0x370c07683b7019a 0x33632786770dfe 0x3ce26484c5144d))) (q (q (w 0x3cc50589cb0199 0x1b8433b864f0bce 0x11f42d781e0819b 0x3ca4400411d8dfe) (w 0x3c9c4b5889d1086 0x47406685a90aee 0x2c4fc864f0bce 0x1bfc370801d13be)) (q (w 0x18547238212819b 0x25b46de8097029a 0x242c1f18dc91cc2 0x277c08682b3086a) (w 0x36bc0eb86ff003a 0x4d61768a02812f 0x284c04580e3019a 0x2ff41688084819b))))) (q (q (q (q (w 0x7ec2ba841501e6 0x24c32785e7023a 0x280c33b800b13f2 0x744ef8a0b1396) (w 0x1bfc50986e10e22 0x121403489da810b 0x954022818680d3 0x28a409c81370eb2)) (q (w 0x51c2ac86c11aee 0x100c3b3810707ae 0x130467d80971092 0x277c50589cb0f72) (w 0x7ec37089ab003a 0x42c4df404591d2 0x15dc2ac8133021a 0x167c50f8069008a))) (q (q (w 0x1e6c3ed87f90f0a 0x1eac13487b31b7a 0x227479d803b118a 0x1e3c3d0881710c2) (w 0x290c47481fb042a 0xe941da801f13da 0x744ef864f1336 0x226a00fc9cb1416)) (q (w 0x1fb44218cab130a 0x2eb453c8753113a 0x7c253867d0b5e 0x193c4cd83a5076a) (w 0x214301800b13f2 0x282c04586ff019a 0x7e00e89df1426 0x3ca022c7b70b29)))) (q (q (q (w 0x168c0224085899a 0x3b476e40938aea 0x1ee402281bf0756 0x11637180850096) (w 0x14340b687f71021 0x327c71784210382 0x1e641f982d51266 0x213c432830f1892)) (q (w 0x228424087e91002 0x784452889d113e 0x11438285771e4e 0x21412780930696) (w 0x12e33b86e30bce 0x22ac2b588130b29 0x78442887071142 0x12ac23e86790b5e))) (q (q (w 0xb240108258812f 0x227411387a91086 0x1c147938301114a 0x12c02282e303f6) (w 0x93c04280970126 0x2c4fc86e30bce 0x285c0678a030cee 0x744ef8a0b1396)) (q (w 0x15ac4c889ec8043 0x1fa413688c5008b 0x2c4fc8cc9112e 0x277c1d68b4d1216) (w 0x10643888747003a 0x7e509801f0042 0x27b4485852500b5 0x862cf85a30b62)))))) (q (q (q (q (q (w 0x72c2ed8f0101a9 0x168c2d889ed1216 0x141c213404b8b3e 0x16a049c1c105ce) (w 0x7ec73c405b9cc2 0xb9c5fe886315ae 0x93c2f386e30382 0x3cac0da40978cee)) (q (w 0x14bc1fa82ab09a2 0x2314292805b1216 0xb9c04f40cd812e 0x1ee4462802d004a) (w 0x272c2d780210096 0x8600589f91416 0xfa457586791551 0x9b452b87df07e6))) (q (q (w 0x12045f6409f8382 0xb8c16a884f045a 0x2b040da8bb7113e 0x1e7440880250a1a) (w 0x19dc40287b10f72 0x1564096832e8267 0x207435d86b90ece 0x19e41bb81e110aa)) (q (w 0x8404f813308fa 0x93c3718a0b1396 0x27e42aa856b0cee 0x277c0678a030016) (w 0x22b47564021803a 0x2314292805b1216 0x8426086510126 0x27e40678a030cee)))) (q (q (q (w 0x277c2b5801b0016 0x137c7764021803a 0x3b4c32687b91436 0x282c4e581c1012e) (w 0x12c1ce800b13f2 0x744ef83ab11d2 0x242c0b9805a8127 0x4cc292847d122a)) (q (w 0x282c4e58093118a 0x19dc00589f9049e 0x277c1d588e90096 0x332049c03f003a) (w 0xfc04984c10ca2 0xeac474804b0d0e 0x155400d8021073a 0x2c4fc824f0ad6))) (q (q (w 0x280c33b8a0b1396 0x744ef8a17019e 0x1c02010c08b1426 0x12e2e7879907e6) (w 0x19342348f051435 0x12c1928d9b1c6a 0x31244008481061e 0x1b8c2f3824f03c2)) (q (w 0x210c427800b13f2 0x229444e889f0fd2 0x16a42968f270696 0x22c01084a90e0a) (w 0x285c0678a030cee 0x744ef8a131416 0x12e4cd82ec8043 0x4c2045c00b13f2))))) (q (q (q (q (w 0xec077846b0fe2 0x22c17688871136 0x1ea43b3884510ca 0x2e9444b88911126) (w 0x282c00589f90c9e 0x84509801f0dfe 0x12c509408b9406 0x12e010800b13f2)) (q (w 0x15ac019859f1b79 0x1d54034810b0ab2 0x3bc35e88c50ff6 0x17c41eb8f3b18ee) (w 0xbb40fd829d110e 0x12c1db83a511d2 0x282c4e5800b13f2 0x129c501801d13be))) (q (q (w 0x28ac44b87670f52 0x219444888451116 0x22c32a87151126 0x8437f86e11426) (w 0x9c1064033803e 0x2b6c3498d9b124e 0x2c4fc864f0bce 0x18842d786ff1416)) (q (w 0x222c4488a45108a 0x12e370801d13be 0x2e670800b13f1 0x7c01080330096) (w 0x28cc005404b9426 0xcc0258f27113a 0x8400f801d13be 0x1144ef400b9426)))) (q (q (q (w 0x1fa413688c5003a 0x1d1c52488971216 0x2c20c83ad1622 0x7c01087110dc2) (w 0x2e509801d13be 0x7e3d088610075 0xb3417380711189 0x8dc4f640219426)) (q (w 0xce4d5800b01c6 0x231201dc42b0015 0x1f1c3bf80eb0966 0x3b401d81fb162a) (w 0x189c63889f911d2 0x38c4f6808f142e 0x26ac019890b020e 0xce005801d13be))) (q (q (w 0x2c441488a0f14a1 0x28cc1d685a90b5e 0x1dfc3f38777148a 0x2b1437080ed00a6) (w 0x2eec38b403b8ef2 0x832022c6ff1622 0x7ec09d8b090992 0x10ac4fc8a0300da)) (q (w 0xec77886270c36 0x36d450b86e10dfe 0x168c2d485af13da 0x744ef8a0b1396) (w 0xeac016859f0016 0xee47480ed0066 0x27b448585230acd 0x167c4ef85a30b62)))))))) (q (q (q (q (w 0xee00e800b0076 0x27e448586e3075d 0x36d46b786271cc2 0xcc1d5803b0016) (w 0x38c4f688e901da 0x2aa423f85588097 0x432c858b0216 0x28ac3f386b3141e)) (q (w 0x1dfc56282810ec2 0x3b41d587790eee 0x162c5f7818e80a7 0x29e4588817d0b26) (w 0x1efc3b38a45112e 0x2c31389f91396 0x1b8475783e90dfe 0xeac016804b142e))) (q (q (w 0xec47480ed0066 0x156440a8bb480d3 0x4f4033804305d2 0x43a9810b0f76) (w 0x1a435987d91422 0x3abc1f983e900a6 0xec3488a0b1396 0x3b401983ab005a)) (q (w 0x12c50b86e111d2 0x744ef862713f2 0x1a0c16940018016 0x1d543ac87af004a) (w 0xb2409e804380d6 0x2ee4452889d0f02 0xea41ce87210dfa 0xfc08383af0736)))) (q (q (q (w 0x2c44628f411216 0x36bc3d389bb0bbe 0x27b429187391ade 0x27e437185e701c6) (w 0x285c0678a030c4e 0x744ef8a0b1396 0x401d80330016 0x10ac1aa835a8097)) (q (w 0x2734730846d00c2 0x36bc58b85db1c36 0x2c34757899507c6 0x148c1d686e10832) (w 0xec04481cb0016 0x402587110066 0x2a52029c0e313da 0x231402d81730426))) (q (q (w 0xcc04480530382 0x12c38880010076 0x2c07189ed0a46 0x108c16e80248097) (w 0x10e033804280a7 0x1e3438287071a05 0x41c1fa87df1a7a 0x23141cd878300a6)) (q (w 0x1c843aa87591216 0x1ce401f8e611376 0x282c4e581611b6a 0x28f454a815d13be) (w 0xa7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136349911810101),(1,1139537160098857056),(3,1769950938648330244),(5,136355548954677),(6,9076667382909312073768),(7,14631420108),(9,15034146937),(10,9445746398264686805151),(11,210013902258241),(12,6287809450948010921296975135686660),(13,1835104),(14,14429388853),(15,125732897434902148344569897),(16,41210936204776178389445117869082157096),(17,138555177050236),(18,1819512527936544812),(20,100609676443681),(21,824245601549320222),(22,1116978477548445729),(23,71946919705883851475888571116633079812),(24,1026874047126208553),(25,136347495432245),(26,1843415),(27,6789194543930004275240),(28,262464748901864310168371920935),(29,136347495686197),(30,136354810757172),(32,49187399172077681730493227701281079337),(33,144296839291633569775961749340550531784713),(34,63140865388218089612342069223534067740),(35,8486470603907814309918),(36,7261790963902596487460364975530002),(37,136347495342100),(38,11363716802699946532884),(41,23112760260769110781355859472486622607032220532740),(42,1607853794032132156),(44,933444572685569779638280314902),(45,74961702787801061480603768),(47,9076694405056833142919),(48,114362363994247),(50,2213848006016427524101),(58,9195020328),(59,12483674284),(61,9195003944),(62,9731907624),(63,1013416031312355440),(64,1139542662422175796),(65,1032479775422553786822154231825),(66,35063018228436395350532173),(67,16107044928),(71,1139547060267655288),(72,117658214146076),(74,584370570249367320785822285956),(78,389300641935207681905832873525591345864708),(80,563016481660305468),(82,62870636662084321626095751),(83,4501514520123564228670),(84,117659958976566),(86,4612077867333123825693),(87,66527835906079),(88,9798992004),(89,139103321989303),(90,1720437186371264559),(91,1876187),(93,563016480183476255),(96,8412431456273702166628),(97,68623930846071160292465396514910847020),(98,262472305979671135590703185948),(100,1013398437380734992),(103,139103723774005),(104,563016481458937918),(105,37783211921949166332772384),(106,15101280465),(107,63473172354968809508570266264886673439),(108,106115691282591),(110,67102393472023290514137230),(111,520010942143569022035702651878717310582828),(112,1491011),(113,136347495702581),(115,4612235513113841410093),(117,10330361345905977884689),(120,824246153117728854),(121,287236245327382477558554271821),(122,10000425012),(123,6936777500419930759220),(124,1139511322648936488),(125,10537312308),(126,10000310324),(127,702643465285042229),(132,12027664488512300179479),(135,1396163717401862163),(136,968374534258720808),(137,2398346975799809409055),(139,106115557081140),(142,4612194981816908308559),(143,500916415587222887709215670744273933254700),(144,7464758664006353824780615682490384),(145,11806425149669825126431),(146,616566683009358502742448963636),(147,117659959279767),(148,8892344059559383654452),(149,139104932773974),(151,9445818439364641030196),(154,136347495743528),(157,31133566403657354145243156),(159,175926223011871),(164,139100905914420),(165,93091752515155400356765716),(167,487303127007551872439725255637095915380780),(168,623979815212817127169307402387),(169,9187505437598829510710),(170,1004420928229703839),(171,1441187618913443871),(173,567611759503734255397161606097245829398557),(175,1761376),(176,1212550),(180,828760199649271860),(183,9261332940243201671216),(184,1711473419906539573),(185,923325345322639495),(187,14094924823110016024646),(188,35063018219430295808540720),(189,93091568025197764837515309),(190,14020088513049668362285),(191,132504104681649),(193,558512880690389039),(198,14094924821460748320806),(200,106115288719412),(201,1876116),(202,105015642783903),(203,8892344059559383851165),(206,1153060609002422324),(207,1139548160517324957),(211,8449478081103512387636),(212,118210855846020),(213,544971292596756509),(217,63477898173746689206588640032519995436),(218,4169428086951623770150),(222,11806208975237504278545),(225,1720571877149515823),(227,549495786166476847),(230,9335065912921708470313),(233,37783101291024319976538153),(241,1391642524783001622),(243,4612194981816908029997),(244,1121500773101920308),(245,1878069771674361916),(247,4611978784842451255318),(248,15385147573954419638317),(254,26125523844275107789719531484160421034704033202193),(257,10773132750418941878276),(258,37783433323410446352719904),(259,95118829191208),(260,123707272642614),(261,90718635196456),(263,95118829854772),(266,15385147569556372758569),(267,1026915284114505769),(268,85771907293237),(273,139103321989175),(276,34155954726156674057756704),(277,4612194981816908365865),(279,262474118076930293647676858374),(280,1153060608935755995),(281,100617059360808),(282,100616522227752),(283,132506252222623),(286,4169428086949677555753),(287,9076838540037728886919),(289,160950945486661509220533534742),(290,1035927981531652137),(291,1035923583015108649),(292,864792845494951977),(293,1153060609606942930),(294,13208377720165357707305),(296,6003843329540966612928008678424582),(297,37783396483990237702078530),(301,107599010140683813456879657),(305,1139511871331786804),(306,1116998273120780329),(307,36875705765372818387845142),(310,1441214007528095761),(314,4612230984222426505236),(315,11806425149670295044137),(316,1080981565763018838),(322,4612194981816908103740),(323,495452588222111782),(324,1153045214564720797),(325,9224385467181551575197),(326,139101174472756),(335,4501501006573151379494),(339,4501501006573352706089),(340,1080985970789310621),(347,76473450434696399421382742),(350,131956429471856),(351,846777896961876020),(354,106114751766568),(355,41376562113979853888524569182500208706),(363,106114751782952),(364,14020088513050675093573),(373,1876008),(374,1892392),(378,106115287646248),(379,101717106917416),(382,68009751991578509574258824),(387,170427993702431),(388,37783101291044110716018729),(389,8227810868957201342505),(394,136355548889175),(395,14646976032994075500562),(396,12282388532),(397,12550823988),(399,37783101282029215551029279),(401,1031425481684066356),(403,14020088509751603486811),(404,136901613223976),(405,2535600817008984061928380373155871),(406,1117024664420122665),(410,103916265185332),(412,76473265985268412507660340),(413,846777896962129972),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(417,846777896022474804),(420,210014908588079),(425,37783101291036414134525983),(426,1116998273119723561),(427,2039848),(429,855785096552431766),(432,7748182559818357654923888069771280),(435,123159664599126),(437,136901614297140),(438,3991987216445864939026228519325764451024863272),(440,11363739320697814949917),(442,136902151184436),(449,10537312390),(450,1396149423549374486),(454,113812608000135),(456,981889732597473426),(457,933444573017660715312148398109),(459,14020088513050473570349),(463,77380587052828648020451348),(471,35062317049477068147122196),(477,32038858784290777862602780),(486,106115556941876),(487,32040039443471537736613919),(489,14161658060),(491,1387172460461588499),(493,139100905775156),(494,138003139313814),(496,4612194981816908087344),(504,1139534415145738326),(509,5192893616968061177321394935857214),(514,309517653216830649460676886550),(516,8523265057949247488175),(518,136904298733751),(522,943345372953688209717109497897),(525,13245325257006199382081),(527,106115154288692),(532,210014103412795),(533,1974312),(537,309519165997544756919495245870),(541,562980193548099613),(553,633883637574033570398586331237),(557,17614360255194815450199064448174727207),(559,196820165517379),(561,4612231009511999447081),(562,4612231016111485132841),(563,136904230862944),(568,4612172442924828983328),(572,62870046294216368882516103),(577,1468220762757849094),(584,33854018585813373099032620),(588,115456991115233048730009647),(593,20439091480312185631412341289232384030),(598,15053020595190753755202),(599,136903559790678),(604,3763487110841554223108),(606,1112492474402897972),(615,126458199482470),(616,4058675545121031979039),(620,11806479192864413949969),(621,2535600815799799983376625553621052),(625,1657386791655301168),(633,123159664599136),(647,1896106156053831718),(663,1116979577060073505),(664,125358687854692),(670,196828688343107),(671,1396151622304178198),(683,13208364209366274596947),(701,126035128804232467466305562),(702,1616852743728062486),(706,4464634543874539012166),(743,126034243279434541378641926),(745,138555176222816),(752,1139547611030364308),(756,1080994217999245484),(758,563009331411722271),(767,1711436585126035507),(770,7711247988944865099793),(775,9076622340864584368191),(777,4612077867331848757265),(782,1878056573977665577),(788,1607853794032148542),(797,1612356293946564646),(800,7181353014),(802,2535581002713029497046704324870164),(814,2515288684753360269625641346121769),(815,37480722248663321169739820),(820,562997786539589663),(822,2535563672459985595237813312790574),(823,1135039063399366828),(824,1080994217999302828),(829,13208364209366475989071),(835,10537189489),(839,1697925786579361840),(841,13134644792563942072388),(844,14429691956),(853,564558692109422070631152033820),(856,1607853790005067805),(871,68009752068149049088393352),(890,37783101282017120587538480),(933,15385147569556372815908),(936,1720442135448969278),(937,1751958533056086060),(940,1823994134176776196),(941,3318039),(943,84672462872628),(945,1697892797337960480),(947,3547445),(949,562997786539630623),(952,3481873),(953,3547409),(957,3449113),(960,3547417),(966,3383583),(968,3514655),(969,3547423),(974,3252519),(977,3449129),(979,1286291),(980,3547433),(981,1769972931565568044),(982,1135012671898640540),(983,1783483730447679532),(984,14499618272979467206722),(985,1819512527466643500),(986,1842030525603495980),(997,945861453948205654906489413735),(999,11363757332347545362452),(1002,140752589529248),(1004,11363649248705133256724),(1006,11437445232199360487465),(1012,3547457),(1021,3252551),(1022,3318087),(1023,68727597678654),(1025,15532708012996233412658),(1027,1333122117302255623),(1028,1794196),(1030,3318097),(1041,131957302001805),(1042,1013430326641557663),(1043,1468287283748200454),(1051,37783101282031965806452767),(1052,9150553421901131186296),(1057,3416421),(1059,3481957),(1061,279807395833728110513388732462),(1068,8301967182756440096913),(1070,33854018585804027250196524),(1074,3481969),(1080,68727597662268),(1087,4422080338314117699579800034803847),(1095,4464634519132641296416),(1114,1396163717603188789),(1115,4464634519131835858975),(1120,113945870734200160901775437),(1125,11806479219254303727645),(1128,12349120564),(1145,7896071240446439505981),(1155,131956026753228),(1159,140752589545632),(1162,34155954888307702462160927),(1163,14020088513049668231213),(1164,10551960984264655495182),(1165,37783101282029214879703069),(1166,20771337599837721755952508793843449885),(1169,1769950940997263366),(1171,4612235513113841639501),(1173,1441214007528054801),(1177,108210667235642776568061984),(1183,4464404828953770197021),(1185,14094443002827449352254),(1187,1121500773102043188),(1199,4464634545521256022033),(1203,51343966925628170535061760270892761132),(1205,4612194981816908365884),(1207,114856439392553120092176444),(1208,4612194981814492168223),(1211,153825244208511947824550666482823995916327),(1212,210015110160455),(1213,963856087936049173),(1214,2535581006945672002919285763260482),(1229,4612194980714644938793),(1240,1121499673590276148),(1242,13208377720165559099433),(1245,140752589136017),(1248,1333091880732491793),(1250,309519165702383328294594666525),(1268,1153060607929049247),(1279,1720513053948960862),(1286,1720442135247331383),(1287,11807303351597028188189),(1288,93091014645392451370721300),(1297,210013029818430),(1300,11363716796102272688133),(1301,3383639),(1302,3383607),(1304,1720443783642275871),(1305,3416445),(1306,4464634519132775612448),(1308,846777897297674292),(1309,1121499673590530100),(1310,2056340),(1314,3383679),(1319,1720435536634175550),(1321,1121496923536261172),(1322,1387177408264028189),(1325,828760199582089268),(1326,1612349146651205702),(1328,9150310206077084893214),(1329,3121473),(1330,1441187618913329169),(1331,140753663434974),(1332,74356022284786945529905204),(1341,1153060606586691772),(1342,1720525),(1343,14094147636),(1344,122060220391559),(1346,1720443783441031223),(1347,11437445244293988393001),(1349,4612077867332318527519),(1351,19647332212727234408218646),(1354,1679508),(1355,1441187618577842208),(1356,869298094457782324),(1357,140753663434912),(1360,58337607596433072041746484),(1363,1080943079768596521),(1364,262470492037476332793191841836),(1366,140754199961652),(1368,103366442246196),(1370,1153060609606557748),(1372,1761428),(1373,4464634519132641165343),(1376,1720437186975481918),(1378,3416373),(1383,1153060609002414132),(1384,138552827412601),(1386,140754468184116),(1387,4058707070319363227680),(1388,279804976653788186213557207060),(1391,3449209),(1393,262474118076966323544475885574),(1397,3383655),(1398,108210888628097960200814670),(1400,950360688727212182),(1402,8523251547150365376647),(1403,4612194985665198800944),(1405,37783101291024319976439840),(1407,139100570230836),(1408,9445872502353727963189),(1409,1040432129908023431),(1412,309521886338902304169849552916),(1413,37783211921949166198513696),(1414,35061247115800046077214740),(1415,68727597457458),(1417,8523251546600273862791),(1419,100615985537171),(1421,15503909014),(1424,950360687451996212),(1426,136903559872598),(1429,68727597809726),(1435,1204276),(1437,13154541620),(1438,1139547610292166844),(1440,544999330948710431),(1446,562997786539687967),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,262470492037476332793527459884),(1457,886453927976544622506294968326),(1461,1441249191900200992),(1462,136903559774294),(1463,3547447),(1471,1860038327513047062),(1474,11437445230550092947487),(1476,1396151622304153631),(1477,170427993604127),(1482,1794244),(1485,1126035161940942995),(1486,11363487112520941248532),(1490,14020088513050473963612),(1498,1441220604597764125),(1500,1720442133703827487),(1506,1720442135448969310),(1512,105565935476894),(1517,13134545706772720951337),(1520,15385147566807594008612),(1523,4612194981816908087334),(1527,33551491928950896100589612),(1530,4612194981816907989030),(1532,1396180210076278806),(1534,287236245327382478658266857508),(1535,1612350795918622790),(1537,1657386792527913008),(1543,4501514517372033490985),(1544,484581366593517631974580296715522227421220),(1547,950363987329343654),(1553,4612194981816908103728),(1555,37783212016548400020979760),(1556,139104060145843),(1558,115466288269738199998799927),(1559,9150670494044522881063),(1561,1724926489730007071),(1567,1616826354777866278),(1572,1612349146651205670),(1580,828762940978290711),(1592,132506252222621),(1596,140754468774107),(1598,9297978754048064987190),(1599,9298194926832661831741),(1600,111234310031324049505558573),(1601,1720443782971244575),(1613,11806425149670160670752),(1619,9150454357554480742416),(1631,262474421489161483201370275844),(1636,1711436585461653564),(1648,1711436585461653596),(1657,1720443784716410942),(1658,13134604257418516668484),(1667,1441220604597854240),(1670,11806479192865621934111),(1673,1333121018260430853),(1681,138003609215111),(1685,981902380337037398),(1687,19647332181198188725927944),(1694,4501428928088392564768),(1695,36875705778900111823470621),(1698,1859789),(1710,11806208975237504294929),(1711,1139547611433017528),(1712,1035950524204638342),(1714,262472003526792244406432153644),(1718,15436906723),(1719,139104395993293),(1726,135254360244374),(1729,7010591510957521100935),(1732,4501514520123564343376),(1734,1876178),(1735,13577312604387119996969),(1737,708130115659372115451963482134),(1740,74355727132375418374512679),(1741,13134604257418516668452),(1744,1396151622304153622),(1745,4612194980714980483113),(1751,1286277),(1754,139104395993310),(1756,1441187619047702557),(1758,123709957578897),(1759,1441187618913443888),(1761,262472305979671133941301526556),(1764,123708950970527),(1773,13577312605488510918735),(1775,1441220604597878813),(1777,1761413),(1789,13960265861),(1791,15369691284),(1794,1761485),(1796,140754468626620),(1798,4612194981816908169281),(1805,9150409306713055330424),(1808,175926222913567),(1816,25233924197),(1819,13134644792563807584292),(1820,1013398437381013534),(1821,7121262956101197283358),(1824,886453927976558133305177079814),(1831,1720442135448633391),(1838,1139548161390158012),(1840,9150598493085333971064),(1841,8892267488467496304775),(1846,20771398479259925756917312190813782062),(1850,1657386792527601711),(1854,15385327715191205191781),(1856,105015575683230),(1857,8523220018653901873302),(1859,7637744768021773295752),(1866,136901412290614),(1870,126039962567257065372590100),(1878,14093821435702678134815),(1881,279807698323486957053413761044),(1882,1153054010859184287),(1883,140752589545631),(1889,25233956985),(1890,139104932864184),(1893,125732085710601214736392230),(1895,35063018219430295808376868),(1896,13577312605485356417069),(1905,846764701413154949),(1910,1139548711078707320),(1912,10330604571072852557832),(1935,8781690634858644684966),(1936,140754468503740),(1939,1720437186975457367),(1943,77380107905921424382885918),(1947,15237519568273610039358),(1948,13577312605488510672941),(1949,1333127614860394513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c033ce610bb5 0x14c3b58a1680d3 0x2a54034890b0a5e 0x277c07189ed0a46) (w 0xec019800b003a 0x3a407780e50002 0xb1403b40018096 0x16ac0a2857a8017)) (q (w 0x1e9c40480208067 0x285c04789aa8043 0x26bc16389dc8077 0x164430f89d713b2) (w 0x400e812b13c2 0x14e1ab80008097 0x236a025c56b0095 0x6c025801d0ad6))) (q (q (w 0x1a620689868097 0x1ae2d88e3b08a5 0x2bac5228d6502ed 0x2d7c3ef86570caa) (w 0xfa437f82e31936 0x3aca036c1d307e6 0x22c433b864d05ca 0x7644c68e950e4a)) (q (w 0x187c12482230872 0x2f12038cec50e6a 0x54c4d18e9d113a 0x1bf403883450166) (w 0x37ec07f80db0496 0x17642cf82191ac2 0xd5c11880d50bc6 0x21c2f080e50c56)))) (q (q (q (w 0x174c39a801d0c3e 0x1c602580010b92 0x174c02982491d89 0x1064000804b0b92) (w 0x27fc5cd408980e2 0x1f7c4f880ff148a 0x358464d8ad91bf6 0x178c2ec81a50b3e)) (q (w 0x8c4072821901aa 0x18ac6b6801d0bc2 0x1ba41ab861f0e6a 0x224045c04b0002) (w 0x12c00085c90ba6 0x3fa044c0710756 0x15046b085371bf6 0x35423485d90432))) (q (q (w 0xd5c4fb82310276 0x28042f080e50c56 0x1cd403883ab0112 0x172430f801d0ba6) (w 0x2db2038c04b0002 0x744eb89870612 0x25ba044c0010c3e 0x1f3c3b388970c56)) (q (w 0x3b41db861f131a 0x1f3c08681e28127 0x96a04bc30d044a 0x3a5404fc1fb0d62) (w 0xedc0768093012e 0x21c00080530112 0x18ac04f89a08127 0x4206861f1346))))) (q (q (q (q (w 0x12c043809300a6 0x745b6409380e2 0x27c204bcda30002 0x27e6d1861f0c56) (w 0x1afc1888cbf17fd 0x2b145198a5502e2 0x1f842c5859315d6 0x2ed403286450fbe)) (q (w 0x10641db80ed0372 0x404b809f05c6 0x19602980710126 0x164c3f08d0717dd) (w 0x2c2430e89670b16 0x27dc0fd8a11040a 0xedc37086ff0c56 0x281c4e3861f1402))) (q (q (w 0x1944ee81b901da 0x74038809300a6 0x2cc46940658002 0x18ac46f40718446) (w 0x103446983570612 0x1c4475861f11c2 0x193476740718002 0x237c39286e303f6)) (q (w 0x924045862b0736 0x1cd4762835705c6 0x187c47085c90ba6 0x239c03888d50002) (w 0x1aaa045c0650096 0x22c02580710c56 0x403288e700a6 0x19609589e08097)))) (q (q (q (w 0x1c65ca838d001d 0x194045c56b0035 0x22ca049c01d0002 0x1e842f18f3b03ae) (w 0x8c40fd8e9d01aa 0x7344dd862b02a6 0x3b1439a804b06ae 0x24c01185e101ca)) (q (w 0x243c58040978002 0x1cd459e8c7902ea 0x39740b78724813f 0x17642f1859f02ea) (w 0xb8c04f823101aa 0x187c2e48003012e 0x8c1ab85e10e6a 0xe000804b0126))) (q (q (w 0x1e844618aa71381 0x27dc0fd8e9d1376 0x264c05989a9013e 0x3941ab81cd0006) (w 0x1cd40258ec50bc2 0xe04980010046 0x1ee03d80750161 0x47a049c11b0161)) (q (w 0x79c1d288610b9a 0x27544cd821512fa 0x27644d780030c56 0x74000861f13ae) (w 0x25c1158b6c812f 0x7430f89d70006 0x28a43ac40978002 0x201c3d983d70bfe)))))) (q (q (q (q (q (w 0x1e8400f87671126 0x79c4248847074a 0x7ec12d899b042a 0x25a00fc6e10c9e) (w 0x370a04bc0530ad6 0x179c327801f01e6 0x16a42d7862b13c6 0x26cc370815d0cee)) (q (w 0x7e30f89e513ce 0x187c4f2822b08cd 0x7404b89d3003e 0x14c00080030096) (w 0x263200fc01d057a 0x25e30f89a3081a 0x26ec2f18605117d 0x75c3a1864f03f6))) (q (q (w 0x18ac30f89a313e2 0x268445287ca813f 0x27c543830916de 0x18ac00183450112) (w 0x4025801f00a6 0x10341858e948113 0x36f204fc7430512 0x1ea479d88b30616)) (q (w 0x26840fd825b1092 0xc0448097013e 0x12c00f80530c56 0x291479340898002) (w 0x11c43ef847d0866 0xb8c0e0826d00da 0xeb40e983e907e6 0x1cc060847880db)))) (q (q (q (w 0x72c03688bd0a4a 0x27cc1d689711202 0x27544f88da3136e 0x14c31580891b46) (w 0x1a1c001861f003a 0x14e025801f0002 0x14940b98825001d 0x242446180c91b92)) (q (w 0x2c40438b4d14ca 0x18743f087a71b5e 0xeb41ab862b13ee 0x7c02989dd010e) (w 0xc0258001003a 0x3a000c0010c62 0x3b142e940039d6a 0xa0c768401d9312))) (q (q (w 0x12e1f8899c803f 0x429f8103005d 0xe4304402f96de 0x12c4f040538c0e) (w 0x2e16b800a8097 0x1aec35f849900a5 0x1b74026406d8cee 0x5ec6df404d8002)) (q (w 0x2261d480010dba 0x1a8a04bc5e701cd 0xcba04fc65f0242 0x436e830f0746) (w 0x30602589d28167 0x138c727856f0945 0x2d41f98b410d42 0x436e8e750cfe))))) (q (q (q (q (w 0xd406040b585aa 0x326000856f0036 0x2782066c035099d 0xbb406640db806a) (w 0x336000856f0036 0x4071c56f02bd 0x3a62b7800081cf 0x6a077c56d0001)) (q (w 0x28a401740db81b6 0xc3400086dd0ece 0x2752017c34501c2 0x221437940f38c2e) (w 0x44ec86dd005e 0x1e7402080f2805f 0x1345ce80b50f5e 0x1ea43b38a4510ca))) (q (q (w 0x1bcc44288791102 0x27644d786dd05c6 0xe7c4ea40418002 0x1044ee86270e72) (w 0x67a020c02f0002 0x2f4430d823f0bd2 0x2bc460b83d301e2 0x28f46d782410da2)) (q (w 0x5842a18a950a92 0x104072897b0326 0xd5401789870dda 0x15bc00d80c907e2) (w 0x133c06780cd0de2 0x39c568800101ce 0x15b4320402f8002 0x2d62b689d88083)))) (q (q (q (w 0x40af856d0181 0x8840c1818c8193 0x12409e40cd8d06 0x14c3ad87270086) (w 0x1b40e1802506c2 0x108c35d86bf0622 0x52c0d580b3127e 0xeac0dc8371141e)) (q (w 0x1d9c3c087e901da 0x291400b8aeb110a 0x436e86f310f2 0x1cbc35b867a8087) (w 0xfbc00b8a0d0366 0x2d8c3408482802f 0x1e6c3d987fd00a6 0x1fec41940498f56))) (q (q (w 0x181c2748aed0b6a 0x1cbc5a086b70e0a 0x1a0c0e183f30e56 0x1bcc43c8a4515d6) (w 0x122036c0010dba 0xadc13c40498fb2 0xd1445a8089002e 0x22143b38b6f0fd2)) (q (w 0x1bcc43c8a4515d6 0x12200bc0010dba 0x2bac4428767009a 0x436e86f310f2) (w 0x209c72040498bce 0x2a543cd87f907a6 0x12407289230a86 0x2c401f82eb13aa))))))) (q (q (q (q (q (q (w 0x10c46d87a71b5e 0x1b74379887915d6 0x42798017016a 0x5e000856d0192) (w 0x32400b856d00d9 0xbc07480e70002 0x10e31389dc802f 0xd44d740498ada)) (q (w 0x42b689b300db 0x1a84263809e8113 0x12417186771806 0x316421240498a62) (w 0x704170813d04ae 0x1ecc406804900de 0x1e043f48b9d009a 0x220443287670f52))) (q (q (w 0x2bac52280cd0082 0x1f740af80a910f2 0x1b74379888516de 0x64a020c0010192) (w 0x57c298804101ca 0x197412840418002 0xf5c6cd84cb0b9e 0x1040fd8bdb100e)) (q (w 0x1d9c3d480890192 0x33443d8843110a 0x1bcc43c8aeb148a 0x5c1aa80010dba) (w 0x22406484190de2 0x5e000802f01d2 0x562ee87d50029 0x27bc000803515a1)))) (q (q (q (w 0x238200bc01701d2 0x170c0aa402f85da 0x1260e880148083 0x2026cc711339) (w 0x16f4154408984ea 0x27e470890313ae 0x5c348808905da 0x275a059c0e90036)) (q (w 0x2cc023c2ed008e 0x13401740b381d2 0xbe074801b006a 0x38c4ce807f130d) (w 0x21c0178089009b 0x3a400b801b0166 0xbb44f2402f8002 0xf4c145800e8113))) (q (q (w 0x3e54a8dc9147a 0xd446d88fd1c72 0xbc07280ed0112 0xbac4ea402f81d2) (w 0x193c00d80350167 0x2bac33b845f04a6 0x436e86f310f2 0x3262158086816b)) (q (w 0xbc00b80e9016a 0x196467a402f81de 0xd44ec40b585b2 0xbc4f3856d019b) (w 0x275a017c0e90002 0x22401a80cf85da 0xf3c5e2408981d2 0x2bac52283970a7a))))) (q (q (q (q (w 0x21ec43c88c11466 0x1a4433b80d10de6 0x39e37f80010dba 0xbc00b80890192) (w 0xbc06689e6805f 0x3a017c0ef01d2 0x6bc55d400f8396 0x22600083ad0dba)) (q (w 0xd447e800f12f5 0x16cc02240c981ca 0x18f469e8a330b5a 0x4fc2f683f50fc2) (w 0x3b41d686dd035e 0x1b406486ff0002 0x5c074802f01de 0x112064c0e90036))) (q (q (w 0x16b42d98a3300da 0x17b41d787e10c7a 0xeb400086dd027e 0x542158746808b) (w 0xd446d88fd0396 0x11420c87110de2 0x6ac00040458002 0x6e45868046819b)) (q (w 0x3341d680010dba 0x32407780e9008a 0x30a023c017005e 0x162c2c9887907d2) (w 0x21c43798a35012e 0x1bfc00083ad0dba 0x1b401a80470166 0x1140dc8b0d0c82)))) (q (q (q (w 0x32400086dd01d2 0x3bc00b802f075a 0x52017c0e90036 0x22444788fd034a) (w 0x189c4ee874705c6 0x10641d6846313aa 0x438886dd0de2 0x185c4eb4045806a)) (q (w 0x176c2cf8bc5008f 0x21e405b8a4501aa 0x21c2328ec313aa 0x23f40e880150e8a) (w 0x1144ce86ff0002 0x22601a8017005e 0x1194073804713a9 0x421d804d008f))) (q (q (w 0xbc022803513b2 0x21a026c089002e 0x13446d8c71008e 0x2764022899d0112) (w 0x40178017006a 0xbe2b7801a802f 0x42b68001002e 0x5e3b980be8003)) (q (w 0x11600083db0e45 0x11e2b6856f01b5 0xf6c53f86d50681 0x112026c00101f6) (w 0x185c2674045947a 0x1f8c5228adf185a 0x10c1718a970fbe 0x99457f88db0372)))))) (q (q (q (q (q (w 0xfc437882eb068a 0x38c2b780c113a6 0x22600080470ada 0x25e00080fb0325) (w 0x12940de80510c1d 0x21a424488b90fd2 0x1846018d2b00e2 0x1b1c058864d0cce)) (q (w 0x35459d80fd0672 0x11cc05b81931b1a 0x418c804305c6 0x185c267809711b6) (w 0x274c06080890152 0x15b417580e30ade 0x18ac000803d008e 0x11e41c890a8087))) (q (q (w 0x11600080fb0089 0xca038c677054d 0x2772019c52d0b16 0x3ec6ff4089806a) (w 0xfbc51a83b311ce 0x10c36c862713ba 0x1a6447340a98002 0x2a40dc862713ba)) (q (w 0x1d8c76140a98002 0x2ce02180a905c6 0x1bfc038809f13c9 0x71430b80430d22) (w 0x1fa40918bb50166 0x2a476182e3110a 0x1c62b682eb0086 0x237204fc627010d)))) (q (q (q (w 0x46ff803501f6 0xd3c3fc81088153 0x195c4bc86bf0f56 0xff4129860d0c12) (w 0x894068867707ee 0xd1407089d913ae 0x2914575888516de 0x27c0718ec310f2)) (q (w 0xbac03886170086 0x1c6000803d0ada 0x15b40388209005d 0x27e05488da80e3) (w 0x3c40588061034d 0x23f41918b3b01aa 0xcac0c88473016e 0x232c01a89d7133a))) (q (q (w 0x1b6437988850fd2 0x1b418c86170086 0x189c04f80010112 0x25c175856f005e) (w 0x401e856d00e2 0x434c403d8c56 0x1b60008a7e8087 0xfd44a380f111f9)) (q (w 0x187c4eb8afb07c6 0x19a2038c0010052 0x1e4058409785c6 0x4107407980e6) (w 0x2a6000833a813f 0xcf2059c001067d 0x41ba40b78002 0x32600081908187))))) (q (q (q (q (w 0xd0a066c0010681 0x407d40d18002 0x38e00080f481b7 0x3f2073c0010669) (w 0x410140e98002 0x3be000831881db 0xa32078c0010635 0x451c40f38002)) (q (w 0x3ee0008a3a81eb 0x294a07ec001128d 0x44d840ff8002 0x42600081168207) (w 0x296a085c001025d 0x40a441178002 0x4860008316823f 0x2a82091c0011531))) (q (q (w 0x4018412b8002 0x4b600081688063 0xafa097c00103d1 0x455a41318002) (w 0x4de000875e8267 0x2b5209cc001159d 0x425e413b8002 0x5260008262828f)) (q (w 0x2ab20a5c0010339 0x4040414d8002 0x54e0008b368103 0x2ac20aac0010775) (w 0x4534415d8002 0x5a60008b2082bf 0x2bfa0b5c001083d 0x41b5416d8002)))) (q (q (q (w 0x5c600088d082df 0x4a20b9c0010799 0x40ad41298002 0x5d6000832882b7) (w 0x4920bbc00105e9 0x401541258002 0x5ee000820a8057 0xbda014c0010051)) (q (w 0x410341838002 0x3e600080f8830f 0x32088c0010221 0x407b400d8002) (w 0x3de6198c828003 0x2cac1d083b10921 0x2da0c6c4db0ffe 0x219400f418f82e6))) (q (q (w 0x44c11481b30fa2 0x2b0435d85b31712 0x15f40d783ef0ea2 0x285a00fc677020a) (w 0x30fc31d41138ba6 0x277a0c8c29f0d76 0xb8c7104193895e 0x67e37e83fa833b)) (q (w 0x160028121161d 0x284a090c7ad048d 0x4e00981a38856 0x4a0d2c56f1355) (w 0x277a009c03d0062 0x4e00d80130ade 0x1046f18a810161 0x10655c8e0501c6)))))))) (q (q (q (q (q (q (q (w 0x69e0ae81310161 0x6ae07180e90161 0x6b6074817b0165 0x8cc11a811f034d) (w 0x3bc07c819506b6 0xd9c4ef40f98306 0x38c08c815e8363 0x60c08881ad0162)) (q (w 0x53a071c6ef01de 0x1e4c1c2818b09da 0x24542be88a516de 0x280c33b85e71582) (w 0xf41f789f91416 0x2a5c16f803105da 0x2dfc3ef8157038a 0x242c4ca81050b4e))) (q (q (w 0x4c0178041007a 0x267a009c01b0362 0x38a009c013034a 0x4c00d803d0062) (w 0x1cec33840138362 0xf407981330e46 0xf740a3818701c7 0x3cc0ae81a91afa)) (q (w 0xb2a08ccde302ee 0x171403b84fb05ae 0x38c385870d1a46 0xb140c3803680ef) (w 0x10403b403782ee 0x46402e803700ae 0x57403d8de30162 0x34201bc17701e6)))) (q (q (q (w 0x340d3405d82f6 0x5dc07786ef0222 0x2c4074805c801b 0x1de06d818e80bb) (w 0x11a02ec15d00b9 0x280c5228b1b1462 0x16445d2897d1116 0x26540d1804311d2)) (q (w 0x27e450589cb001a 0x4c6f18a170dfe 0xf401789df13da 0xf401789ed0062) (w 0x1ee0798722808f 0x212c50185091b11 0x31c151823f118a 0x137c27a81450286))) (q (q (w 0x348c133800b082e 0x1b2c37e870d1dda 0x264509807b0d8a 0xf8c740842b0ce2) (w 0xdc02b80750202 0x5dc006805d0232 0x378c07989f91396 0x10c47481bb1c0a)) (q (w 0x27b4020890b0b4e 0x277c4f68031007a 0xf40098047005e 0x2e01e803106ae) (w 0x6a006c28f042d 0x894143400b8016 0x2fd416d81548027 0x332437f8225181e))))) (q (q (q (q (w 0x1b7c33b864f082a 0xf8c3148d9a8037 0x8cc208835a805f 0x8d46c140318306) (w 0x199410b40378306 0xf46d78045009a 0x10e3838d3e8083 0x85a005c08b0015)) (q (w 0x164c7364045822e 0x13601a800a808f 0x3a03dc03d13aa 0x24c018400f81b6) (w 0x3bc0d6812d162e 0x1ee2b6807a8117 0x27dc03d863113f1 0x1b6c05a407b807a))) (q (q (w 0x1ce40cf871e8127 0x24c55440b58016 0x13bc2d6818d018f 0x22dc59587ff0692) (w 0x21e4522884307ea 0x5f444287e91a0e 0x1b6c379887b1466 0x35a071c07b0dfe)) (q (w 0x61402c834d0126 0x210c4428b6f01c6 0x1bfc43d8a3302fa 0x21e45228a8507de) (w 0x16603d86db0de6 0x38c1a480050f5d 0x1fa40d78b411a1a 0x5f443c8a45110a)))) (q (q (q (w 0x1b6c379887b1466 0x2172002c07b0dfe 0x1afc18981f1018e 0x18fc2d985ad0562) (w 0x2bc05d8b8b060e 0x22145b7834501c2 0x1bcc43d8a331086 0x24e37f807b0db6)) (q (w 0x13400582b713c1 0x23cc6dc40af868a 0x23f43f4800f11b6 0x2c3798059110a) (w 0x27644d7807b0db6 0x134057899d07de 0x2be084805c80b3 0x1d14024809311f9))) (q (q (w 0x172402c84190182 0x58202cc04d0016 0x1ce409d40938356 0x15fc43f40bb8016) (w 0x1994533872100e6 0x22e405a8d6f0126 0x4fc6ae82cd0736 0x148c39c83f51682)) (q (w 0x2ec44287e90016 0x2d64f086db0de6 0x1ce44f48d6f0005 0x278421580b511fa) (w 0xe026807b0016 0x1447e800f0015 0x13402c800313b2 0x37c30d89d6800b)))))) (q (q (q (q (q (w 0x23cc43885930b16 0x341c0be800511b6 0x1fa45198aeb148a 0x1bcc442887b10f2) (w 0x27644d7807b0db6 0x1bfc02c89870052 0x1fc026899d0006 0x2c0268059130e)) (q (w 0xc044800a8007 0x1610b80a88007 0x3240cb40598262 0xc59289de80ff) (w 0xecc0564003809a 0x2d740238d3c8113 0xb41d981ef1616 0x272c505800311d2))) (q (q (w 0x1ec36f86ff07de 0x2b670d80f8808f 0xecc05b80db11d1 0x54409b40b58736) (w 0x1740d580b1022e 0xa6410b405d835a 0x36c0c08001019a 0x3240944001807a)) (q (w 0x3062b680028177 0x39840ed80991cc5 0x24c6da8a9b02e2 0x4e409d85231ade) (w 0x3da063c7390296 0x285c1f7890b185e 0x10642158265018e 0x3040058003132a)))) (q (q (q (w 0x11c167824281af 0x35c00783ef005a 0x106413280c7142e 0x2654086842b0016) (w 0x2023c0030182 0x1d1454d40c78daa 0x2c06080471356 0x366c013809c81af)) (q (w 0x210c041879119ea 0x8945c28ecb0fa6 0x186c3268a030bce 0x4344e58a0b0d5a) (w 0x3c402c409d8dbe 0xbec21e844300b3 0x3aa06fc03d02fe 0x14d43c0854301ca))) (q (q (w 0x13ec39885c7114a 0x299c06f809d0cea 0x1d14086854b00f6 0x16c40478a170dfe) (w 0x23a44ca83ff0006 0x2314291842b18e2 0x2c48580d703b2 0x8dc06080471356)) (q (w 0x2c06080471356 0x23140ea8000808f 0x285c5a686130736 0x292020c00b0082) (w 0x76c179809900f2 0x52c09c81530012 0x1ce46b780930bc6 0x22450b40998a46))))) (q (q (q (q (w 0x2c02088e90132 0x2ca020c9ab1216 0x7f2022c03d008a 0x19345018d9b03ee) (w 0x1cc433a86ad0c36 0x1ddc421878d148a 0x11407280eb0ef2 0x272c505817101be)) (q (w 0x1bfc06481070b62 0x1ec0478a170dbe 0x1d1408581d9118a 0x3bc020807f11d2) (w 0x30448580470856 0x26600580030a46 0x1964304845b14b9 0x11a41658cf50cea))) (q (q (w 0xcc575854100ae 0x305c1ad80831086 0x8ec2f387790eee 0x3940848a0301d6) (w 0x2c4022844d15ea 0x282c0a9817101be 0x42c064810701de 0x2641f183f90dbe)) (q (w 0x23140478a1700f6 0x23a43a2810b03b2 0x10ac077804100fe 0xc485800b008e) (w 0x39846da40338182 0x59409e40419ade 0x142c03782e1017e 0x1dc40e78811118a)))) (q (q (q (w 0x1f942ed87b10ef6 0x16a42a986590fc6 0x34c211859f0b5e 0x2c2e48d3d16ba) (w 0x1bfc00189cb1416 0x1161d9807b0dbe 0x1ca427284f10179 0x162c2c984ad1aca)) (q (w 0x291451987710e32 0x13643ef87e10fca 0xecc37f806f05c2 0x1b1c02f40578f6a) (w 0x11b453e84a50356 0x54c02d8079152a 0xfa402b88c501de 0x81402283e307e6))) (q (q (w 0x10450b86ff0dbe 0x1ec291800f11d2 0x272c505842b0006 0xcc05d89ab0052) (w 0x18c402380c10016 0xcc18a80028067 0x2dbc4528bb88083 0x4341f783511e5e)) (q (w 0x264c1128a7b0dfa 0x39c70487210a82 0x1784118814d02ea 0x280400187351d8a) (w 0xcc00580410c3e 0x377c4734045807a 0x2424516800f0fbe 0x280411280f706a2))))))) (q (q (q (q (q (q (w 0x2c02280230c3e 0xc019810d0082 0x11e020835707de 0x2da02bc3570081) (w 0xe6c473805b81b6 0x8c0018b4d0112 0x5bc077800b008a 0x10401980471326)) (q (w 0x182c6cc80b080bf 0x1544575817102a6 0x179c2118d3d0fbe 0x1ec37f861f1402) (w 0x1ba4014816f01de 0x242400788e70766 0x11c4c9800300be 0x2c02280230066))) (q (q (w 0x4840d340038082 0x3bc30f812f06ba 0xa011c6e902de 0x2424007802307c6) (w 0x2c022841900be 0xcc02389930082 0xe019808700ae 0x4e00186770025)) (q (w 0xce01e898b13e2 0xb8c0098c7f0de9 0x10a402940138006 0x19dc2f389331902) (w 0x2914575887b1086 0x38c4440886510f2 0xfc04940418006 0xb5416f8385045e)))) (q (q (q (w 0x22dc0828b8b003e 0x2dbc4ec81af1576 0x1bcc43c8a45110a 0x275403289df0db6) (w 0x7e01e8003009a 0x28c0dc8b6b0195 0x1494049800f0122 0x1fa400f88fd039e)) (q (w 0x1bcc45c888500fa 0x1944ef86db12be 0x1344ea80030016 0x177200fc03d07de) (w 0x167c45c88f303aa 0x1d1c3ff895f0142 0x1064348800b13be 0x193c36f871107de))) (q (q (w 0x1344ea8003003e 0x13840a74045807a 0xa1405382df0742 0x179c706841b1846) (w 0x11430f89d70cee 0xc00f86ff0c9e 0xfbc02689d913aa 0x30a4002401f807a)) (q (w 0x2c423c8823011a 0x52429280791dc6 0x2c0e780030d22 0x15d40624005807a) (w 0x1ffc3478ce11b1e 0x236c00289e10c9e 0x9dc54b839b0372 0x22043f48a3310ca))))) (q (q (q (q (w 0x22e447e888510f6 0x257c5a086f304ca 0x275c0c9861f0db6 0xfbc00f82e3047a) (w 0x106400585c9130e 0x27644ea89af0006 0x33a002c03d009a 0x1bcc44287e90082)) (q (w 0x275403289df0db6 0xa41a2804d13b2 0x23ca00fc03d000a 0x1064050839b00b6) (w 0x1b7c002818301de 0x2754001801f0c9e 0xdb2020c03d009a 0x2d7461183a10762))) (q (q (w 0x312410e835d07c6 0x1ba433b85e70836 0x193c02089df0326 0x60c00f86ff0dbe) (w 0x1344ec89d50006 0x1401480ef068a 0x1ff4576401f807a 0x1a8464084e1004a)) (q (w 0x276433b85e70b0a 0x21e4575887b1086 0x1fa4212888110ca 0x277c36d86f3110a) (w 0xb8c02689d500ca 0x140148003003e 0x2c4c0494025807a 0x2d0447e802513ae)))) (q (q (q (w 0x22143f4842507c6 0x277c01486db0de6 0x3bc00182e300ca 0x7c02689d5000a) (w 0x72c0004025807a 0x223c47e839b11e6 0x3bc20c800b1682 0x275436f80050052)) (q (w 0xc00f82e3009a 0x40a020c03d004a 0x64c03883e10736 0xb8c012804113be) (w 0x1344ea8005003e 0x12a002c03d0006 0x7e0058005006a 0x963a9879501d9))) (q (q (w 0x217c2c98ddb16c1 0xc9c5758ce1122e 0x26d400d841517ea 0x19dc60782250456) (w 0xc32786df0dfe 0xd636a806c8037 0x75c17680018002 0x19dc1c989d711b6)) (q (w 0x28412986f30736 0x26744ec89af0016 0x275432786df000a 0xf400f8003009a) (w 0xd5c00d80688083 0x267402089df0326 0x1344d789d513b2 0xf4002800b003e)))))) (q (q (q (q (q (w 0x7e0138024800b 0x14001867d149d 0x1062b68004804b 0x4c4054800d0255) (w 0x3601e80c901de 0x20da01ac03500ed 0x1400189c502c6 0x27e430f8032808b)) (q (w 0x27e41ab803d0082 0x2462019c03d0082 0x18c452809b0f26 0x242c09385b11d5a) (w 0x2654002854b0006 0x149417e40478082 0x24ac16688c50146 0x3cdc2a887df15ae))) (q (q (w 0xfbc02080050016 0x11ec02380030cee 0x6442be8607043a 0xfbc01986770bce) (w 0x1a44040802d021a 0x144ca80930006 0xbb4501803d0082 0x5d4023c09300ea)) (q (w 0x3b14023404b8082 0x11e020800b0096 0x17c44088027000d 0x210c286810f0d26) (w 0x2274173892716de 0x283461180a7114a 0x1bfc00585c907de 0x19dc08e864f0dbe)))) (q (q (q (w 0xc70684810bce 0x843344007800a 0x10400286910016 0x242a010c0db0006) (w 0x1040058021001e 0xb41d98b5c8043 0x26541f7802111d2 0x1b7c37f81750043)) (q (w 0x10402381130c9e 0xcc001800b0b92 0x1b7c37f8020804f 0x10402381130c9e) (w 0xcc001800b0b92 0xe6c02a8e368043 0x5a423480b703e6 0x36c03685490daa))) (q (q (w 0x6e4202404b8006 0x43400388e118fe 0x44c327800507de 0xc00585c90082) (w 0x38344bb8284800f 0x263c4c68be707c2 0x187c025800718fa 0x11c08980270042)) (q (w 0x14001800b0b92 0x1e01980e10082 0x3adc122812700c5 0x126c250826b09fa) (w 0x11b42f485d9120e 0x8c43928f2101aa 0x178439a80e70356 0xc34882650c3e))))) (q (q (q (q (w 0xf400580050a96 0xc4c00c8c108043 0x942d48d130d7e 0x210c3d18bf91b42) (w 0x87c5168a4516fe 0x2a3c3ef87e10fc6 0xb41f7810d152e 0x3b140b68a0b132a)) (q (w 0x38402080050042 0xb8c019800b0832 0x31a00cc003000e 0x240c036839b0396) (w 0xb8c11e80130dea 0x172402081130006 0x19b2009c00b0c3e 0xf8420a824d05b2))) (q (q (w 0x179c20d81790456 0x4c4c7898d0cee 0x1b7c37f80e10c3e 0x44c33480330c9e) (w 0xb8c2e480410032 0x2c00380050006 0x3e00788e88027 0x265448586f50766)) (q (w 0x6408986690026 0x1724019800705c6 0x10400280030016 0xec0ba8ec4800f) (w 0x10400585c90226 0x5e400f8bfc8027 0x56a00cc0030cee 0x29c44e8927123a)))) (q (q (q (w 0xb3422583e319e6 0xe9c1dc8a610032 0x2c2e4839b008a 0x26ac0bb8a0b01c2) (w 0x1408e864f0dbe 0xc4fc81c70bce 0x265400380130dfe 0x200a00cc03d0082)) (q (w 0x22441a38aeb0aae 0xa144b58be71116 0x19dc2f380191992 0x265437f80050006) (w 0x4c02089f90dbe 0x23a409a803d000e 0x1c4d58177006a 0xa009c3570082))) (q (q (w 0x3b1200cc0051236 0x44c01d82230042 0x1c020800b0b92 0x75c000401f8026) (w 0x1cc367400182e6 0x1e2010c5250146 0x3a1c42c80ab01ba 0x6ac54a8e61120e)) (q (w 0x1a4429288250042 0x9600580410006 0x309c4348167002d 0x19a00bc0030d46) (w 0x9e005804108da 0x3984137866f0129 0x1440cc81a102b2 0x209401384a5009e))))))))) (q (q (q (q (q (q (w 0x10400587110d22 0xf400480110006 0x5c0f588608013 0xc32786df0d46) (w 0x262478008802f 0xb60d58a9500cd 0xb9400b85010012 0x9446281b700de)) (q (w 0xc00a8431088a 0x447480191216 0xf402089f90016 0x57404f80b08067) (w 0x6ac21680d901a2 0x2314010c021004a 0x10400182cd05ca 0x29f2012c00b002a))) (q (q (w 0x66c7308d451e3e 0x2bdc02780510cea 0x9c1f184a500c2 0x4424780090722) (w 0x2094001804113f2 0x1404016803d0016 0x23140db806f002e 0x27e447480191216)) (q (w 0x2601e800b0082 0x4600580210029 0xbe4653843f00b1 0x9400480b90022) (w 0x298448580150066 0x172400088e90032 0x282c00d8a031356 0x3844fc800b0026)))) (q (q (q (w 0xf40208007003e 0x269400d89a28013 0x4c00380e11342 0xf4004861f003e) (w 0x27c41a989008023 0x5601e80050006 0x384471801b11c1 0x1d0c02480150002)) (q (w 0x2430f800b0022 0x240a000c013003e 0x400c89050036 0x4c0708049002a) (w 0x443a1861f003e 0x8aa000c00b0012 0x1d0c4c6801d00d6 0x26044c5861f0186))) (q (q (w 0x1c0098001132a 0x14001800b0b92 0xe2000c03d0082 0x50c157884b1e72) (w 0x21940c4818b028a 0x2294450847d0f26 0x19dc7568915036a 0x282c1a280031406)) (q (w 0x23a401489f91396 0xec1fa85b102da 0x6b4056890b020e 0x44c000818301de) (w 0x14020800b0b92 0xcb2003c2ed007a 0xf400180070d22 0x50425c85588013))))) (q (q (q (q (w 0x1e8c0c48a231a26 0x1f8c3c68a2b148a 0x13440ce867d0fbe 0x142d883f5020e) (w 0xc17180010052 0x2b8c77880428023 0x19340668e7501ca 0x250c79d872303e6)) (q (w 0x29143d1877b10ca 0x1f7c3f187e51a5e 0x47c212827f00de 0x3a0c1f18195118a) (w 0xac08d8b131606 0x180c120848f0022 0x24c474803f0012 0x3bc1a286910102))) (q (q (w 0x401489f91416 0xb8c00285c90226 0x1c00580410076 0xa12003c03d0006) (w 0x174501803707c6 0x242c0458e1b05da 0xc20c80b5063e 0x1c4402089f9000a)) (q (w 0x60c07781ad000e 0x3d2004c03d0002 0x2f141cd889d1cfa 0x1b7c37f800112d6) (w 0x27e400180070c9e 0x2ba008c03d0082 0x102c70d80370062 0x280c00885b11216)))) (q (q (q (w 0x1400489ab05da 0x60c07781ad0082 0x298400640098002 0x2146e183b31356) (w 0x3324670890b0736 0x179c20a85a90b62 0x172433b822b023a 0x282c00080050016)) (q (w 0x1c32786df1396 0xc004804113f2 0x25c0014011807a 0x4e0048007000a) (w 0x1e4c5f08d930e95 0xf8c64188a5113a 0x48c0d381f315ea 0x5ac20488e90212))) (q (q (w 0x41c00989ab0192 0x27e432780ef0b62 0x1400380010006 0xf402080111406) (w 0x232c5318cc88027 0x1c02089f90766 0x1e01e80090006 0x32420481090019)) (q (w 0x2c2e489ab14c2 0x280c004800101de 0x104009890b0022 0x24003800e8013) (w 0x2c02080131216 0x17246af8112800f 0x1ba40b780410016 0x1a004c001000e)))))) (q (q (q (w 0x143c07f400d86ae 0x1eb464d83830fc6 0x45405881030736 0x8741238bf51202) (w 0xf8c07e812f06ba 0x5bc30f80ef15f6 0x106438880070dd2 0x3400182e31516)) (q (w 0x40148009000a 0xf8c5ae400f807a 0x5bc025802318fe 0x106400686ff0e22) (w 0x193c36f80010052 0x1c30f800f13e2 0x3e01e80090006 0x4003840d0015))) (q (q (w 0x7cc01781248017 0xe6c07d8103016e 0x1a4433b84151992 0x5bc07780050a96) (w 0x1b7c0068001000e 0x3c00589a10c9e 0x268c01e80090006 0x1c30f800f0016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h110 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z4150,Z903,Z903⟩,(R u63 Z1573 63),(R Z2592 u122 122)⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,(R u21 Z1077 21),Z1785,(R u63 Z2823 63)⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1227,Z2011,(R u57 Z3111 57)⟩,⟨⟨(R Z723 u110 110),Z4050,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1446 u76 76),(R u101 Z2317 101),Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R (R Z1628 u28 28) u64 64),(R u116 Z2682 116)⟩,⟨⟨(R Z323 u5 5),Z3884,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),(R u116 (R u100 Z1860 100) 116),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z558,Z3990,Z558,Z558⟩,(R u121 Z1277 121),Z2052,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z775,Z4071,Z775,Z775⟩,Z1504,(R u63 Z2385 63),Z3509⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3775,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,Z1648,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z392,Z3913,Z392,Z392⟩,(R u85 Z1159 85),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z619,Z4010,Z619,Z619⟩,(R Z1339 u122 122),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3308⟩,⟨⟨(R u12 Z794 12),Z4092,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1529,Z2421,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u116 Z1028 116),(R u101 (R u65 Z1692 65) 101),Z2790⟩,⟨⟨(R u65 Z450 65),Z3954,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,(R u37 Z1959 37),(R u57 Z2953 57)⟩,⟨⟨Z681,Z4030,Z681,Z681⟩,Z1391,(R Z2219 u108 108),Z3331⟩,⟨⟨Z830,Z4131,Z830,Z830⟩,Z1550,(R Z2486 u108 108),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z4155,Z921,Z921⟩,Z1584,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,(R u21 Z1083 21),(R u100 Z1798 100),Z2851⟩,⟨⟨(R u12 Z520 12),Z3977,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1232,Z2031,(R u57 Z3124 57)⟩,⟨⟨Z747,Z4056,Z747,Z747⟩,(R u85 Z1475 85),Z2332,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R u65 Z62 65),(R u65 Z62 65)⟩,Z954,Z1634,(R u116 Z2686 116)⟩,⟨⟨Z334,Z3897,Z334,Z334⟩,(R u21 Z1132 21),(R u37 Z1875 37),(R u116 Z2903 116)⟩,⟨⟨(R Z563 u76 76),Z3998,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1305,Z2057,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z779,Z4075,Z779,Z779⟩,Z1511,(R u63 Z2394 63),Z3515⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3783,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,Z1652,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,Z3940,Z403,Z403⟩,(R u85 Z1170 85),(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨⟨Z645,Z4014,Z645,Z645⟩,Z1358,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R Z3313 u127 127)⟩,⟨⟨Z806,Z4096,Z806,Z806⟩,Z1536,Z2435,Z3570⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3832,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 (R Z1059 u5 5) 21),Z1712,Z2797⟩,⟨⟨(R u12 Z462 12),Z3958,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1205,(R u37 Z1969 37),(R u121 Z3029 121)⟩,⟨⟨Z694,Z4035,Z694,Z694⟩,Z1422,(R u44 Z2229 44),Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4136,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u63 Z1557 63),Z2537,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z4159,Z927,Z927⟩,Z1596,Z2646⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,(R u85 Z1104 85),Z1808,Z2859⟩,⟨⟨Z531,Z3982,Z531,Z531⟩,(R u57 Z1245 57),(R u100 Z2042 100),Z3158⟩,⟨⟨Z760,Z4060,Z760,Z760⟩,(R u85 Z1487 85),Z2345,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R u65 Z66 65),(R u65 Z66 65)⟩,Z962,Z1639,(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨Z346,Z3902,Z346,Z346⟩,(R u21 Z1142 21),(R u101 Z1891 101),(R u57 Z2916 57)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4002,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1312 u28 28),(R u57 Z2083 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 Z784 12),Z4084,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1515,(R u63 Z2401 63),Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3789,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),Z1656,Z2765⟩,⟨⟨(R u1 Z408 1),Z3944,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1189,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z656,Z4020,Z656,Z656⟩,(R (R Z1366 u28 28) u59 59),(R u44 Z2175 44),Z3318⟩,⟨⟨Z813,Z4100,Z813,Z813⟩,Z1540,(R u44 Z2446 44),Z3577⟩⟩,⟨⟨⟨Z173,Z3839,Z173,Z173⟩,(R u85 Z1064 85),(R u100 Z1751 100),Z2802⟩,⟨⟨Z491,Z3963,Z491,Z491⟩,Z1217,(R u37 Z1974 37),Z3052⟩,⟨⟨Z702,Z4041,Z702,Z702⟩,Z1429,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3395⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4141,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1561,(R Z2563 u52 52),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,Z1606,(R u116 Z2678 116)⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),Z1817,Z2875⟩,⟨⟨Z554,Z3986,Z554,Z554⟩,(R u121 Z1265 121),Z2046,(R Z3181 u64 64)⟩,⟨⟨Z771,Z4065,Z771,Z771⟩,Z1496,(R Z2352 u42 42),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1644,(R u116 Z2695 116)⟩,⟨⟨Z353,Z3908,Z353,Z353⟩,Z1154,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4006,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,Z1331,(R u121 Z2102 121),Z3304⟩,⟨⟨(R u12 Z789 12),Z4088,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1520,Z2412,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 (R u1 Z1666 1) 37),Z2770⟩,⟨⟨(R u65 Z440 65),Z3948,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1194,(R u101 Z1938 101),(R u57 Z2947 57)⟩,⟨⟨(R Z669 u69 69),Z4026,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1385,(R Z2196 u59 59),Z3325⟩,⟨⟨Z823,Z4127,Z823,Z823⟩,Z1544,(R (R Z2482 u108 108) u110 110),Z3602⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3858,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1069 85),(R u106 Z1758 106),Z2812⟩,⟨⟨(R u106 Z503 106),Z3967,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1222,(R u101 Z1995 101),(R u116 Z3096 116)⟩,⟨⟨Z718,Z4045,Z718,Z718⟩,Z1438,(R u37 Z2285 37),Z3433⟩,⟨⟨Z897,Z4145,Z897,Z897⟩,(R u63 Z1569 63),(R u116 Z2579 116),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z4151,Z904,Z904⟩,Z1574,Z2594⟩,⟨⟨Z261,Z3863,Z261,Z261⟩,(R u21 Z1078 21),(R Z1787 u36 36),(R u63 Z2824 63)⟩,⟨⟨(R u12 Z515 12),Z3974,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1228,Z2019,(R u57 Z3112 57)⟩,⟨⟨Z724,Z4051,Z724,Z724⟩,(R u21 Z1449 21),(R u101 Z2320 101),Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R (R Z1629 u28 28) u64 64),(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,Z1129,(R u116 (R u100 Z1863 100) 116),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z559 u76 76),Z3991,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1288,(R u100 Z2054 100),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z776,Z4072,Z776,Z776⟩,Z1506,(R u63 Z2388 63),Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,Z983,Z1649,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z3914,Z400,Z400⟩,(R u85 Z1166 85),(R u37 Z1906 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z621,Z4011,Z621,Z621⟩,(R Z1340 u122 122),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3309⟩,⟨⟨(R u12 Z795 12),Z4093,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1530,Z2426,Z3566⟩⟩,⟨⟨⟨Z139,Z3828,Z139,Z139⟩,(R u116 Z1033 116),(R u101 (R u65 Z1698 65) 101),Z2793⟩,⟨⟨Z455,Z3955,Z455,Z455⟩,Z1200,(R u37 Z1960 37),(R u57 Z2955 57)⟩,⟨⟨Z687,Z4031,Z687,Z687⟩,Z1392,(R Z2220 u108 108),Z3333⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4133,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1553,(R (R Z2487 u108 108) u110 110),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z4156,Z923,Z923⟩,Z1585,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,(R u21 Z1085 21),(R u100 Z1799 100),(R Z2853 u127 127)⟩,⟨⟨(R u12 Z521 12),Z3978,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1235,(R Z2032 u36 36),(R u121 Z3137 121)⟩,⟨⟨Z749,Z4057,Z749,Z749⟩,(R u85 Z1478 85),Z2339,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3743,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,Z1635,(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨Z335,Z3898,Z335,Z335⟩,(R u21 Z1133 21),(R u37 Z1879 37),(R u116 Z2904 116)⟩,⟨⟨(R u12 Z567 12),Z3999,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1309 u28 28),Z2064,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z780,Z4076,Z780,Z780⟩,Z1512,Z2395,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,Z1653,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z3941,Z404,Z404⟩,Z1180,(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨⟨Z647,Z4017,Z647,Z647⟩,(R (R Z1363 u28 28) u59 59),Z2170,(R Z3314 u127 127)⟩,⟨⟨Z807,Z4097,Z807,Z807⟩,Z1537,(R u44 Z2436 44),Z3572⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3833,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1060 85),(R (R Z1734 u36 36) u42 42),Z2798⟩,⟨⟨(R u12 Z470 12),Z3959,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1206,(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨⟨Z695,Z4036,Z695,Z695⟩,Z1424,(R u44 (R u12 Z2230 12) 44),Z3385⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4137,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1558,Z2541,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z4162,Z929,Z929⟩,(R Z1601 u127 127),(R u116 Z2674 116)⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,(R u85 Z1105 85),Z1809,Z2862⟩,⟨⟨Z538,Z3983,Z538,Z538⟩,(R u57 Z1248 57),(R u100 Z2043 100),Z3178⟩,⟨⟨Z763,Z4061,Z763,Z763⟩,(R u85 Z1488 85),Z2349,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,Z1640,(R u116 Z2691 116)⟩,⟨⟨(R Z348 u69 69),Z3903,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1892 101),(R u57 Z2917 57)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4003,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1314 u28 28),(R u121 (R u106 Z2093 106) 121),Z3301⟩,⟨⟨Z785,Z4085,Z785,Z785⟩,Z1516,(R u63 Z2402 63),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1011 u28 28) u52 52),Z1657,Z2766⟩,⟨⟨(R u1 Z411 1),Z3945,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1190,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z660,Z4021,Z660,Z660⟩,(R Z1367 u59 59),(R u44 Z2177 44),Z3319⟩,⟨⟨Z817,Z4124,Z817,Z817⟩,Z1541,(R Z2459 u64 64),Z3578⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3840,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1065 85),(R u106 (R u100 Z1752 100) 106),Z2803⟩,⟨⟨(R u106 Z492 106),Z3964,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1218,(R u101 Z1985 101),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨Z705,Z4042,Z705,Z705⟩,Z1431,Z2276,Z3399⟩,⟨⟨Z883,Z4142,Z883,Z883⟩,(R u63 Z1562 63),(R Z2564 u52 52),Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z934,Z1608,(R u116 (R u100 Z2679 100) 116)⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,(R u85 Z1109 85),(R u116 (R u100 Z1847 100) 116),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z555,Z3987,Z555,Z555⟩,(R u121 Z1268 121),(R u100 Z2048 100),(R Z3184 u64 64)⟩,⟨⟨Z772,Z4066,Z772,Z772⟩,Z1500,(R Z2354 u42 42),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,Z1645,Z2700⟩,⟨⟨Z363,Z3909,Z363,Z363⟩,(R u85 Z1156 85),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4007,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1336 u122 122),(R u121 Z2106 121),Z3305⟩,⟨⟨(R u12 Z790 12),Z4089,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1521,Z2413,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u116 Z1019 116),(R u37 (R u1 Z1672 1) 37),Z2771⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1195,(R u101 Z1941 101),(R u57 Z2948 57)⟩,⟨⟨(R Z670 u69 69),Z4027,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1388,Z2215,Z3326⟩,⟨⟨(R Z824 u76 76),Z4128,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1545,(R (R Z2483 u108 108) u110 110),Z3608⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3859,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1073 85),Z1765,Z2813⟩,⟨⟨(R u106 Z504 106),Z3968,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1223,(R u101 Z1998 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z719 u110 110),Z4046,(R Z719 u110 110),(R Z719 u110 110)⟩,(R Z1441 u76 76),Z2299,Z3434⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,Z1570,(R u116 Z2580 116),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z906,Z4152,Z906,Z906⟩,Z1580,Z2607⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,(R u21 Z1080 21),(R Z1788 u36 36),Z2829⟩,⟨⟨(R u12 Z518 12),Z3975,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1230,Z2025,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z731,Z4052,Z731,Z731⟩,(R u21 Z1452 21),(R u101 Z2322 101),Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,(R (R Z1631 u28 28) u64 64),(R u116 Z2684 116)⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,(R u21 Z1130 21),(R (R u100 Z1866 100) u108 108),(R u116 Z2890 116)⟩,⟨⟨(R Z560 u76 76),Z3992,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1293,(R u100 Z2055 100),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z777,Z4073,Z777,Z777⟩,Z1507,(R u63 Z2390 63),Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3778,(R u1 Z100 1),(R u1 Z100 1)⟩,Z984,Z1650,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z3915,Z401,Z401⟩,(R u85 Z1167 85),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨Z622,Z4012,Z622,Z622⟩,Z1341,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3310⟩,⟨⟨(R u12 Z796 12),Z4094,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1532,(R Z2432 u127 127),Z3568⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,Z1036,(R u101 (R u65 Z1703 65) 101),Z2794⟩,⟨⟨Z459,Z3956,Z459,Z459⟩,Z1201,(R u37 Z1961 37),(R u121 Z3027 121)⟩,⟨⟨Z689,Z4032,Z689,Z689⟩,Z1393,(R Z2221 u108 108),Z3337⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1554,Z2488,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4157,Z924,Z924⟩,Z1587,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,Z1102,(R u100 Z1800 100),(R Z2854 u127 127)⟩,⟨⟨(R u12 Z522 12),Z3979,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u57 Z1239 57),(R Z2033 u36 36),(R u121 Z3138 121)⟩,⟨⟨Z751,Z4058,Z751,Z751⟩,(R u85 Z1481 85),Z2343,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,Z957,Z1636,(R u116 Z2688 116)⟩,⟨⟨Z344,Z3899,Z344,Z344⟩,(R u21 Z1140 21),(R u37 (R Z1888 u5 5) 37),Z2909⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4000,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1310 u28 28),(R u57 Z2076 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z782 12),Z4077,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1513,(R u63 Z2398 63),Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1654,Z2753⟩,⟨⟨Z405,Z3942,Z405,Z405⟩,Z1182,(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z648,Z4018,Z648,Z648⟩,(R (R Z1364 u28 28) u59 59),(R u44 Z2171 44),(R Z3315 u127 127)⟩,⟨⟨Z811,Z4098,Z811,Z811⟩,Z1538,Z2437,Z3574⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3835,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1061 85),(R u106 (R u100 Z1749 100) 106),Z2799⟩,⟨⟨(R u12 Z471 12),Z3961,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1213,(R u37 Z1971 37),(R u121 Z3040 121)⟩,⟨⟨Z698,Z4037,Z698,Z698⟩,Z1425,(R u44 (R u12 Z2233 12) 44),Z3388⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4138,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1559,Z2560,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,Z4163,Z930,Z930⟩,(R Z1603 u127 127),(R u116 Z2675 116)⟩,⟨⟨(R Z294 u69 69),Z3878,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1106 85),Z1810,Z2863⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,(R u57 Z1251 57),(R u100 Z2044 100),(R Z3179 u64 64)⟩,⟨⟨Z764,Z4062,Z764,Z764⟩,(R u85 Z1490 85),(R Z2350 u42 42),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,Z1641,(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨(R Z349 u69 69),Z3904,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1894 101),(R u57 Z2918 57)⟩,⟨⟨(R u12 Z576 12),Z4004,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1326,(R u121 (R u106 Z2096 106) 121),Z3302⟩,⟨⟨Z787,Z4086,Z787,Z787⟩,Z1518,Z2404,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1013 u28 28) u52 52),Z1658,Z2767⟩,⟨⟨(R u65 Z434 65),Z3946,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨(R Z665 u69 69),Z4024,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1377,(R u44 Z2179 44),Z3321⟩,⟨⟨Z818,Z4125,Z818,Z818⟩,Z1542,Z2469,Z3579⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3841,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1066 85),(R u106 (R u100 Z1753 100) 106),Z2806⟩,⟨⟨(R u106 Z495 106),Z3965,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1219,(R u101 Z1986 101),(R u116 Z3083 116)⟩,⟨⟨Z709,Z4043,Z709,Z709⟩,Z1433,(R u37 Z2278 37),Z3428⟩,⟨⟨Z894,Z4143,Z894,Z894⟩,(R u63 Z1563 63),(R Z2565 u52 52),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,Z936,Z1609,(R u116 Z2680 116)⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,(R u85 Z1110 85),(R u100 Z1848 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z556,Z3988,Z556,Z556⟩,(R u121 Z1271 121),(R u100 Z2050 100),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z773,Z4069,Z773,Z773⟩,Z1501,(R Z2355 u42 42),Z3501⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,Z980,Z1646,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z3910,Z378,Z378⟩,(R u85 Z1157 85),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4008,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1337 u122 122),(R u121 Z2109 121),Z3306⟩,⟨⟨Z791,Z4090,Z791,Z791⟩,Z1524,Z2415,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u116 Z1022 116),(R u37 (R u1 Z1677 1) 37),Z2777⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R Z1957 u110 110),(R u57 Z2950 57)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,Z1389,(R Z2217 u108 108),Z3327⟩,⟨⟨(R Z825 u76 76),Z4129,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1546,(R (R Z2484 u108 108) u110 110),Z3613⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3860,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 (R Z1075 u69 69) 85),Z1782,(R u63 Z2814 63)⟩,⟨⟨(R u106 Z505 106),Z3971,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1224,(R u101 Z1999 101),Z3105⟩,⟨⟨(R Z720 u110 110),Z4047,(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1443 u76 76),(R u101 Z2313 101),Z3436⟩,⟨⟨Z899,Z4148,Z899,Z899⟩,(R u63 Z1571 63),(R u116 Z2583 116),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,Z4154,Z920,Z920⟩,Z1582,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,(R u21 Z1081 21),(R u100 Z1796 100),Z2842⟩,⟨⟨(R u12 Z519 12),Z3976,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1231,Z2027,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z746,Z4055,Z746,Z746⟩,(R u21 Z1467 21),(R Z2325 u110 110),Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,Z946,(R (R Z1632 u28 28) u64 64),(R u116 (R u100 Z2685 100) 116)⟩,⟨⟨Z333,Z3896,Z333,Z333⟩,(R u21 Z1131 21),(R u37 Z1873 37),(R u116 Z2897 116)⟩,⟨⟨(R Z561 u76 76),Z3997,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1294,(R u100 Z2056 100),(R u63 Z3231 63)⟩,⟨⟨(R u12 Z778 12),Z4074,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1510,(R u63 Z2392 63),Z3514⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3780,(R u1 Z101 1),(R u1 Z101 1)⟩,Z985,Z1651,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3916,Z402,Z402⟩,(R u85 Z1169 85),(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨⟨(R Z643 u5 5),Z4013,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1352,(R (R (R u106 Z2168 106) u110 110) u122 122),(R Z3312 u127 127)⟩,⟨⟨Z805,Z4095,Z805,Z805⟩,Z1533,(R Z2434 u127 127),Z3569⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3830,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1044 21),(R u101 (R u65 Z1704 65) 101),Z2796⟩,⟨⟨(R u12 Z460 12),Z3957,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1202,(R u37 Z1962 37),(R u121 Z3028 121)⟩,⟨⟨Z691,Z4034,Z691,Z691⟩,Z1421,Z2222,Z3339⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4135,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1556,(R u57 Z2490 57),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4158,Z926,Z926⟩,Z1591,(R Z2620 u59 59)⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,(R u85 Z1103 85),(R u100 Z1801 100),(R Z2856 u127 127)⟩,⟨⟨Z528,Z3981,Z528,Z528⟩,(R u57 Z1242 57),(R Z2034 u36 36),(R Z3155 u127 127)⟩,⟨⟨Z757,Z4059,Z757,Z757⟩,(R u85 Z1482 85),Z2344,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1637,(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨Z345,Z3900,Z345,Z345⟩,(R u21 Z1141 21),(R u101 Z1889 101),(R u57 Z2915 57)⟩,⟨⟨(R u12 Z570 12),Z4001,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1311 u28 28),(R u57 Z2080 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z783 12),Z4083,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1514,(R u63 Z2399 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3787,(R u65 Z115 65),(R u65 Z115 65)⟩,Z995,Z1655,Z2764⟩,⟨⟨Z406,Z3943,Z406,Z406⟩,Z1187,Z1931,(R u121 Z2941 121)⟩,⟨⟨Z651,Z4019,Z651,Z651⟩,(R (R Z1365 u28 28) u59 59),(R u44 Z2172 44),Z3317⟩,⟨⟨Z812,Z4099,Z812,Z812⟩,Z1539,(R u44 Z2440 44),Z3575⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3837,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1062 85),(R u100 Z1750 100),Z2801⟩,⟨⟨(R u12 Z473 12),Z3962,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1216,(R u37 Z1972 37),(R u121 Z3041 121)⟩,⟨⟨Z700,Z4040,Z700,Z700⟩,Z1427,(R u44 (R u12 Z2242 12) 44),Z3390⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4139,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u63 Z1560 63),(R Z2562 u52 52),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4165,Z932,Z932⟩,(R Z1605 u127 127),(R u116 (R u100 Z2676 100) 116)⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),Z1811,Z2869⟩,⟨⟨Z551,Z3985,Z551,Z551⟩,Z1256,Z2045,(R Z3180 u64 64)⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,(R u85 Z1493 85),(R Z2351 u42 42),Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,Z1643,(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R Z352 u69 69),Z3905,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1145 21),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4005,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1328,(R u121 (R u106 Z2100 106) 121),Z3303⟩,⟨⟨(R u12 Z788 12),Z4087,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1519,Z2409,Z3528⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1014 u28 28) u52 52),Z1659,Z2768⟩,⟨⟨(R u65 Z437 65),Z3947,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1193,(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z666 u69 69),Z4025,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1384,Z2181,Z3322⟩,⟨⟨Z819,Z4126,Z819,Z819⟩,Z1543,Z2470,Z3598⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,(R u85 Z1068 85),(R u106 Z1755 106),(R u63 Z2811 63)⟩,⟨⟨Z502,Z3966,Z502,Z502⟩,Z1220,(R u101 Z1988 101),Z3085⟩,⟨⟨Z714,Z4044,Z714,Z714⟩,Z1435,(R u37 Z2281 37),Z3432⟩,⟨⟨Z896,Z4144,Z896,Z896⟩,(R u63 Z1566 63),(R Z2567 u52 52),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,(R Z1627 u28 28),(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,(R u85 Z1111 85),(R u116 (R u100 Z1856 100) 116),(R Z2883 u64 64)⟩,⟨⟨Z557,Z3989,Z557,Z557⟩,(R u121 Z1274 121),Z2051,(R Z3206 u122 122)⟩,⟨⟨Z774,Z4070,Z774,Z774⟩,Z1503,Z2382,Z3508⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,Z981,Z1647,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z379,Z3911,Z379,Z379⟩,(R u85 Z1158 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,(R Z1338 u122 122),(R u106 Z2152 106),Z3307⟩,⟨⟨Z793,Z4091,Z793,Z793⟩,Z1527,Z2417,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u116 Z1024 116),(R u37 (R u1 Z1678 1) 37),Z2778⟩,⟨⟨(R u65 Z446 65),Z3953,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z1958,(R u57 Z2951 57)⟩,⟨⟨Z677,Z4029,Z677,Z677⟩,Z1390,(R Z2218 u108 108),Z3328⟩,⟨⟨(R Z826 u76 76),Z4130,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1547,(R Z2485 u110 110),Z3614⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3861,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1076,Z1783,(R u63 Z2815 63)⟩,⟨⟨(R Z506 u76 76),Z3972,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1226,Z2009,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z721 u110 110),Z4048,(R Z721 u110 110),(R Z721 u110 110)⟩,(R Z1445 u76 76),(R u101 Z2316 101),Z3437⟩,⟨⟨Z901,Z4149,Z901,Z901⟩,(R u63 Z1572 63),Z2586,Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
