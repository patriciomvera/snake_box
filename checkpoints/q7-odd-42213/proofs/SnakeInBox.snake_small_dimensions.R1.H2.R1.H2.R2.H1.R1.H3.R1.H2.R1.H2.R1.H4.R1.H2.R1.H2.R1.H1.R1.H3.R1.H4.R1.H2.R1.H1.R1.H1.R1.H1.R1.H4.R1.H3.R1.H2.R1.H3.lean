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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087408144) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 811075) (lf 131407143362735)) (node (node (lf 42333143965709) (lf 16107044899) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 7449731087) (lf 16980598971)) (node (node (lf 47832447049751) (lf 1925187) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711974) (lf 6376087635) (lf 3490079)) (node (lf 35736342732817) (lf 139101174472861) (lf 13134604257418382180388) (lf 3227993))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 15503843527) (lf 1007733)) (node (node (lf 113809185431687) (lf 15771959336) (lf 113809185431687) (lf 113809185431687)) (lf 91882494582086001678942224) (lf 12396716465226540220432) (lf 210014909087806)) (node (node (lf 270345) (lf 138552827412566) (lf 270345) (lf 270345)) (lf 106115288719541) (lf 2072801) (lf 3260715)) (node (lf 1008911880453079196) (lf 4228309039) (lf 2040039) (lf 3359079))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 114362498449544) (lf 2056403)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 1157563659344150720)) (node (node (lf 10478020867438799962124) (lf 131956831289446) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 8254906427) (lf 6376087583) (lf 3506487)) (node (lf 55528894341157) (lf 35738221944865) (lf 909419) (lf 3424627))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7315529805) (lf 16577781943)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 6376054807) (lf 3178761)) (node (lf 8191210140627843104918) (lf 68723839311925) (lf 6510338129) (lf 3211591)) (node (lf 30239321546759) (lf 141300197728441) (lf 139104396091621) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 1859779) (lf 1974385)) (node (node (lf 95117487743109) (lf 16912449571) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622121) (lf 16040714439) (lf 14020088513050675347516)) (node (node (lf 100615985488007) (lf 16107724912) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579116744491030) (lf 1827035) (lf 3309861)) (node (lf 6509830161) (lf 7084401006900703232156) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 15503777927) (lf 1007715)) (node (node (lf 113811198697607) (lf 100067638165556) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 132506252353743) (lf 141304224751857)) (node (node (lf 50029859676187) (lf 15772418144) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184567) (lf 16980385949) (lf 3457327)) (node (lf 417827) (lf 106115691405471) (lf 1974501) (lf 3539303))) (node (node (node (lf 4764917767) (lf 125354929586206) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1695949) (lf 1728691)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 1761491) (lf 3187075)) (node (node (lf 10805813397) (lf 16108052592) (lf 10805813397) (lf 10805813397)) (lf 12819325083) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 99517413531813) (lf 1441187619047604256) (lf 1958123) (lf 3375481))) (node (node (node (lf 2751602697) (lf 1597603) (lf 2751602697) (lf 2751602697)) (lf 7449468967) (lf 1679557) (lf 17249018103)) (node (node (lf 10537312389) (lf 15772155968) (lf 10537312389) (lf 10537312389)) (lf 11363716799950764670996) (lf 122609976533143) (lf 3326223)) (node (lf 1318945) (lf 33538661785629) (lf 15101321377) (lf 3195211)) (node (lf 56628540137479) (lf 141300197695665) (lf 9298240007368015970476) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 1333091880732491784) (lf 1876165) (lf 62129722499121)) (node (node (lf 918820095555379332) (lf 105564391079976) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416605737) (lf 8781650092566125265038) (lf 1711436585663037500)) (node (node (lf 819742003734659206) (lf 16913031292) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015642742935) (lf 14967070875) (lf 3408169)) (node (lf 106113677910161) (lf 35738356211759) (lf 1612345298024710182) (lf 3514795))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 127008023044231) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 16174948557) (lf 141304224686273)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 16980222109) (lf 3424565)) (node (lf 1466531) (lf 105015911309471) (lf 1876137) (lf 3375473))) (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 1695939) (lf 8121131061)) (node (node (lf 1220629) (lf 12214689846) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 14698569875) (lf 3293443)) (node (node (lf 86440483642843358226989070) (lf 16913358972) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738222026805) (lf 123710025162911) (lf 3522881)) (node (lf 125906229502117) (lf 141300197744829) (lf 68727060930661) (lf 3473785))) (node (node (node (lf 11342520455) (lf 15033720928) (lf 11342520455) (lf 11342520455)) (lf 91277957943850287122137102) (lf 1695823) (lf 2056315)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 1108003719927611542) (lf 3473689)) (node (lf 2214846481) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 100616656707719) (lf 9445602264933595545760) (lf 62129856897071) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879653541) (lf 56630687948871) (lf 1657386792527724592)) (node (node (lf 25840603766799) (lf 123156577386536) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 62127843434513) (lf 1153060609606910140)) (node (node (lf 2214780937) (lf 14362173526) (lf 2214780937) (lf 2214780937)) (lf 9076653869361651925142) (lf 2072795) (lf 3522857)) (node (lf 123705863938193) (lf 4362592287) (lf 1892581) (lf 3391845))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 1712327) (lf 2023651)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 16175079633) (lf 141303956119745)) (node (node (lf 981886983952621714) (lf 136354743648356) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116998273120764072) (lf 6510338135) (lf 3359031)) (node (lf 55528357437477) (lf 860289795624386718) (lf 2039977) (lf 3482023))) (node (node (node (lf 13355835527) (lf 12080021539) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 1925339) (lf 16712130791)) (node (node (lf 1946329093) (lf 138550679928886) (lf 1946329093) (lf 1946329093)) (lf 12282388627) (lf 1761367) (lf 3449251)) (node (lf 88521357582479) (lf 68723570860085) (lf 1008928926708973726) (lf 3227973)) (node (lf 8412526037914533249156) (lf 141300197744817) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 15436374118) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 5436465167) (lf 1007707)) (node (node (lf 3691175943) (lf 15301640259) (lf 3691175943) (lf 3691175943)) (lf 846777897163456660) (lf 991319) (lf 3391773)) (node (lf 53330676293663) (lf 106115557138605) (lf 13134604257418382426180) (lf 3277139)) (node (lf 127005338427527) (lf 1597507) (lf 7449927727) (lf 86871082516496))))) (node (node (node (node (node (lf 286727) (lf 117657408552976) (lf 286727) (lf 286727)) (lf 1384489) (lf 1614019) (lf 1080995317913796782)) (node (node (lf 42333143932933) (lf 16107462768) (lf 42333143932933) (lf 42333143932933)) (lf 16040452239) (lf 14966989007) (lf 1135045110511911098)) (node (node (lf 100615985488019) (lf 1597547) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036711958) (lf 6376087579) (lf 3522847)) (node (lf 53328528777233) (lf 103915996946589) (lf 15906676901) (lf 3293529))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 13893165191) (lf 958563)) (node (node (lf 96217938927759) (lf 131952670539816) (lf 96217938927759) (lf 96217938927759)) (lf 91882494649641645491191824) (lf 15101206735) (lf 210014908956734)) (node (node (lf 1261025489326342152) (lf 125359358771296) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 101717107974313) (lf 1843357) (lf 3309867)) (node (lf 1335331) (lf 4228309023) (lf 16711999657) (lf 3408231))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 745549) (lf 2056371)) (node (node (lf 5570207763) (lf 105565330604086) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320592) (lf 1728595) (lf 1157563658807279808)) (node (node (lf 10478020867438799912972) (lf 136354877866086) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 8254873627) (lf 6376054863) (lf 3522871)) (node (lf 55528894275589) (lf 11806208975238779502624) (lf 876643) (lf 3473779))) (node (node (node (lf 1140924423) (lf 12886237248) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 7315497029) (lf 16577650871)) (node (node (lf 10537312403) (lf 125357211287616) (lf 10537312403) (lf 10537312403)) (lf 11363716799950764785700) (lf 5839052823) (lf 3293453)) (node (lf 8191210140627843104910) (lf 35738221912093) (lf 1585320401457250336) (lf 3227975)) (node (lf 56628540153895) (lf 106115557105825) (lf 139104396091565) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 1333091880732508196) (lf 1613893) (lf 62129856946257)) (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 16040845519) (lf 1711436586065756220)) (node (node (lf 118208171532423) (lf 16643981379) (lf 118208171532423) (lf 118208171532423)) (lf 101717107957911) (lf 2056411) (lf 3211559)) (node (lf 6510092321) (lf 9298023808194401632412) (lf 56631493189671) (lf 3375457))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 127008023109831) (lf 1007699)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 123709085573265) (lf 141304224751841)) (node (node (lf 10404369013426366930962) (lf 131956428636256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614297257) (lf 2072781) (lf 3178801)) (node (lf 811043) (lf 106115691372719) (lf 16175112361) (lf 3342701))) (node (node (node (lf 4765048839) (lf 126454441230366) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 1679555) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 1728659) (lf 3195139)) (node (node (lf 10537312397) (lf 16643981419) (lf 10537312397) (lf 10537312397)) (lf 16845889723) (lf 123710025195735) (lf 3440961)) (node (lf 99517145063557) (lf 1441187618913386528) (lf 1925347) (lf 3408249))) (node (node (node (lf 9740061023700435124228) (lf 14362001443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243471) (lf 1941709) (lf 141303956299961)) (node (node (lf 12147990677) (lf 131954281152576) (lf 12147990677) (lf 12147990677)) (lf 103916265447573) (lf 1108007568553951430) (lf 3457297)) (node (lf 2214846493) (lf 68723570810925) (lf 1153045214564843680) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 141300197630113) (lf 9298226494919463764140) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 11342766245) (lf 1613957) (lf 1657386792662171728)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 1712209) (lf 17249050875)) (node (node (lf 963857191810515078) (lf 123159664394326) (lf 963857191810515078) (lf 963857191810515078)) (lf 135802505322663) (lf 1843419) (lf 3424553)) (node (lf 123705863954577) (lf 35738356211743) (lf 1612349146650951718) (lf 3539297))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 8486466157489704943750) (lf 679987)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 14027432081) (lf 141304224555201)) (node (node (lf 102815008776339) (lf 15301697636) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 1135030266031079580) (lf 3473717)) (node (lf 1859747) (lf 105015642808479) (lf 2040049) (lf 3408241))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1794255) (lf 8389566565)) (node (node (lf 1946329107) (lf 15772074038) (lf 1946329107) (lf 1946329107)) (lf 12550840499) (lf 1728661) (lf 3326211)) (node (node (lf 86441664234464075638292494) (lf 136355548954736) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738222026781) (lf 123710025097375) (lf 3547567)) (node (lf 125906229436549) (lf 106115691389105) (lf 62129722662989) (lf 3506553))) (node (node (node (lf 9731907717) (lf 15301640227) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 5436465223) (lf 1024123)) (node (node (lf 3691175955) (lf 14362894422) (lf 3691175955) (lf 3691175955)) (lf 846777897163571348) (lf 1108007568553853078) (lf 3490073)) (node (lf 4362346527) (lf 139101174472891) (lf 8634112179769926238370) (lf 3391821)) (node (lf 127005875314855) (lf 9445602264933595480224) (lf 7584211023) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 12416589993) (lf 56630687883271) (lf 17248952497)) (node (node (lf 9961593105863934074886) (lf 125355600674856) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446953) (lf 62128917192781) (lf 8255168575)) (node (node (lf 270359) (lf 15772336214) (lf 270359) (lf 270359)) (lf 9076626847213796245654) (lf 1794205) (lf 3162411)) (node (lf 123708011454621) (lf 4228341815) (lf 15504023721) (lf 3424613))) (node (node (node (lf 7231862348606289805445) (lf 98966650126366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 1630345) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 15101206673) (lf 141303419248833)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 6510338127) (lf 3408183)) (node (lf 29139809902597) (lf 1581121) (lf 1117024664420122792) (lf 3539313))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 16712130775)) (node (node (lf 3557007381) (lf 12885450816) (lf 3557007381) (lf 3557007381)) (lf 6863008549520194945170) (lf 6376054867) (lf 3514795)) (node (lf 122606352326807) (lf 68723570860061) (lf 1008928926708908190) (lf 3293509)) (node (lf 1368103) (lf 141300197744801) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 1155085) (lf 1925155) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 6375989319) (lf 1007675)) (node (node (lf 5838659591) (lf 15302418532) (lf 5838659591) (lf 5838659591)) (lf 1499191) (lf 991329) (lf 3490077)) (node (lf 2214830097) (lf 106115557138589) (lf 13134604257418382426148) (lf 3359063)) (node (lf 127005875298439) (lf 565315) (lf 110620845065368920025317422) (lf 9663963152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123154966773776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 1630403) (lf 1080995317913600174)) (node (node (lf 9887797121270329483268) (lf 16643981347) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715618958) (lf 14027448463) (lf 2072701)) (node (node (lf 118208171532435) (lf 1925315) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 6107586587) (lf 3178789)) (node (lf 53330676293661) (lf 139100905971885) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 15503909063) (lf 958547)) (node (node (lf 113810124972175) (lf 136350717116456) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 16174948559) (lf 210014103650366)) (node (node (lf 17044376608787) (lf 126458870415456) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297269) (lf 16980385997) (lf 3326251)) (node (lf 303139) (lf 4228243487) (lf 1892521) (lf 3424615))) (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (lf 90673421238059478307602444) (lf 745551) (lf 1859795)) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 6107586579) (lf 1157561459784024256)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 12819341499) (lf 6376054815) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 1441187619047702576) (lf 1007723) (lf 3539315))) (node (node (node (lf 2751537159) (lf 1597475) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 12249124497688531337228) (lf 2039929)) (node (node (lf 12147925139) (lf 126456722931776) (lf 12147925139) (lf 12147925139)) (lf 11363716799950764785684) (lf 52232641470535) (lf 3211535)) (node (lf 8191210140627843072142) (lf 68723839311917) (lf 15101321425) (lf 3293511)) (node (lf 56627600613383) (lf 141300197728433) (lf 132507057627309) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 131951059927056) (lf 1597573) (lf 1597573)) (lf 1333088032240467976) (lf 1459208065340948484) (lf 62129856946225)) (node (node (lf 112710479126669) (lf 98967321215016) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 14966972559) (lf 1711436586065690684)) (node (node (lf 118209782210711) (lf 16644595832) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 1794203) (lf 3227943)) (node (lf 53330676293649) (lf 1564735) (lf 1612349146651181126) (lf 3408225))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 118211393151111) (lf 1007667)) (node (node (lf 82209907429036952849072136) (lf 12080144436) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766697) (lf 132505178595473) (lf 141304224751809)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 1679517) (lf 3375413)) (node (lf 1351843) (lf 106115691372703) (lf 2040037) (lf 3285391))) (node (node (node (lf 9597689991) (lf 15771877406) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1794253) (lf 8389599349)) (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 14698602707) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 16644923512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3473729)) (node (lf 125906229469349) (lf 106115691421873) (lf 2056427) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 14362632278) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1679501) (lf 17249018041)) (node (node (lf 12147925125) (lf 136352327729216) (lf 12147925125) (lf 12147925125)) (lf 101716973625493) (lf 999917328870719638) (lf 3375385)) (node (lf 18144022470673) (lf 68723570810909) (lf 1859683) (lf 3260747)) (node (lf 88859811120685952352403462) (lf 7121298999747529801888) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 15369543813) (lf 1657386792662171696)) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (lf 62125695672361) (lf 62128917192783) (lf 16980599021)) (node (node (lf 1543675913) (lf 125358687682646) (lf 1543675913) (lf 1543675913)) (lf 7010591510958326464662) (lf 16980386011) (lf 3457321)) (node (lf 123708011454623) (lf 4362592311) (lf 9076870067985174806694) (lf 3342691))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 1630405) (lf 13651140117477859147826)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 132506252353741) (lf 141303956250849)) (node (node (lf 981871590655615122) (lf 15772450916) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495992488) (lf 1826911) (lf 3506485)) (node (lf 1351717) (lf 864796144299327662) (lf 16712081577) (lf 3441009))) (node (node (node (lf 10134610055) (lf 11274616867) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 1925327) (lf 8389566517)) (node (node (lf 3556941843) (lf 131953610063926) (lf 3556941843) (lf 3556941843)) (lf 12148170899) (lf 1613973) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 138554572243056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311931) (lf 122610245099679) (lf 3178821)) (node (lf 6641602578041397330052) (lf 141300197744825) (lf 62129722662957) (lf 3539321))) (node (node (node (lf 11342520453) (lf 15302156388) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 6376005711) (lf 8389615707)) (node (node (lf 3691241495) (lf 15033172035) (lf 3691241495) (lf 3691241495)) (lf 828761849185206420) (lf 8120967255) (lf 3522841)) (node (lf 6509830175) (lf 103916399665309) (lf 1876069) (lf 3211601)) (node (lf 100617059360903) (lf 9445602264933327044768) (lf 7584210991) (lf 3539327)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 12416524425) (lf 12027664488512300269574) (lf 16174948529)) (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695639569) (lf 62128917192721) (lf 7449862207)) (node (node (lf 188425) (lf 131955757547606) (lf 188425) (lf 188425)) (lf 9076653869361651826838) (lf 16980336797) (lf 3195179)) (node (lf 123708011454609) (lf 4228341791) (lf 16712081639) (lf 3457381))) (node (node (node (lf 1105927) (lf 100066161770526) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 1613961) (lf 2023603)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 16174948497) (lf 1157563659344281824)) (node (node (lf 33537051025429) (lf 15435915366) (lf 33537051025429) (lf 33537051025429)) (lf 4094124083) (lf 6510338079) (lf 3424567)) (node (lf 55528894308389) (lf 35738356260913) (lf 1925227) (lf 3359091))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 1679437) (lf 16712130743)) (node (node (lf 3556941829) (lf 13087801408) (lf 3556941829) (lf 3556941829)) (lf 1482805) (lf 5839151175) (lf 3547567)) (node (lf 7010483411371519295630) (lf 35738221977645) (lf 1008928926440472734) (lf 3342661)) (node (lf 30239724216359) (lf 106115557171377) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 15944059559941) (lf 1335403) (lf 15944059559941) (lf 15944059559941)) (lf 11745419407) (lf 7449731143) (lf 8255135803)) (node (node (lf 5838921751) (lf 15435874371) (lf 5838921751) (lf 5838921751)) (lf 34638307680295) (lf 189124053827670) (lf 3522845)) (node (lf 4362346525) (lf 139101174472885) (lf 13134604253569890156580) (lf 3473751)) (node (lf 6715398561535624495238) (lf 581699) (lf 132507192058063) (lf 10939924496))))) (node (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 1728707) (lf 1076488969238724782)) (node (node (lf 86321394720901) (lf 16644333688) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 14966972615) (lf 1711436586065756268)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 12765696389844703002650) (lf 3227941)) (node (lf 4362346513) (lf 139100905971869) (lf 1892455) (lf 3211615))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 14430036103) (lf 958515)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783057) (lf 14027448465) (lf 1720442135247568958)) (node (node (lf 32437673631771) (lf 15033262176) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 15101173917) (lf 3391789)) (node (lf 319523) (lf 106115691405495) (lf 16712081637) (lf 3457383))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 12175328519692063703106) (lf 1859763)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 12470404365078690807826) (lf 3162371)) (node (node (lf 86322065875085) (lf 16107044971) (lf 86322065875085) (lf 86322065875085)) (lf 16845873339) (lf 6375989279) (lf 3375425)) (node (lf 88255274378863047984037892) (lf 1441187619047702560) (lf 1941739) (lf 3252619))) (node (node (node (lf 2751537157) (lf 1335363) (lf 2751537157) (lf 2751537157)) (lf 3154436111) (lf 1712333) (lf 25233924212)) (node (node (lf 99516339626117) (lf 12885778496) (lf 99516339626117) (lf 99516339626117)) (lf 11363716796102272647188) (lf 12617996332616565440534) (lf 3244303)) (node (lf 8191210140077751713934) (lf 68723839311901) (lf 17248821471) (lf 3342663)) (node (lf 56628540203047) (lf 106115288670369) (lf 8855504637150434525356) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 1679557) (lf 62129856716849)) (node (node (lf 112711552868493) (lf 100066832859176) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446959) (lf 16040714383) (lf 14020088513050675347516)) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (lf 101717107859607) (lf 16846151899) (lf 3375401)) (node (lf 88521357631633) (lf 4362592315) (lf 1612349146651181094) (lf 3490145))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 127007486173319) (lf 811091)) (node (node (lf 82209907429036952849055752) (lf 13087703092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390276241) (lf 15101206733) (lf 141304224686305)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 2072733) (lf 3391797)) (node (lf 1368227) (lf 106115691307167) (lf 16711983273) (lf 3342703))) (node (node (node (lf 10134560903) (lf 131951999451166) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 1925325) (lf 8121131109)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 14430134419) (lf 3252619)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 123710025162959) (lf 3506497)) (node (lf 99517413499013) (lf 106115691421857) (lf 1941613) (lf 3449251))) (node (node (node (lf 9731907719) (lf 15033172003) (lf 9731907719) (lf 9731907719)) (lf 7449468943) (lf 15906480269) (lf 140754200477880)) (node (node (lf 810733704834072708) (lf 138551351017536) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996881045) (lf 1108007568553951382) (lf 3408153)) (node (lf 35736342749213) (lf 68723570745373) (lf 6913040483) (lf 3293515)) (node (lf 100617059377319) (lf 9445602264933595545776) (lf 7584211047) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 1630279) (lf 1657386792661942320)) (node (node (lf 17043571204103) (lf 117659019165736) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446957) (lf 53331750412305) (lf 17249050813)) (node (node (lf 188437) (lf 126458199326806) (lf 188437) (lf 188437)) (lf 9076653869361651925158) (lf 15101288605) (lf 3506473)) (node (lf 106113677893777) (lf 4362592303) (lf 16711999717) (lf 3375461))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 13356277897) (lf 2056439)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 123709085556881) (lf 141303956250817)) (node (node (lf 981886983818403986) (lf 131956697071716) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116998273120780456) (lf 6510338139) (lf 3522869)) (node (lf 29140078370853) (lf 864796144299262110) (lf 1974441) (lf 3457393))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 1794243) (lf 7852564533)) (node (node (lf 29139004465171) (lf 136351656640566) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 14094467220) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 138555109113976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 33539064504349) (lf 122609976598687) (lf 3195205)) (node (lf 8412490009117514285188) (lf 106115691323553) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 11342585993) (lf 15435874339) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 7449747535) (lf 8389615675)) (node (node (lf 5838725143) (lf 15033983072) (lf 5838725143) (lf 5838725143)) (lf 846776247694688404) (lf 794711) (lf 3277083)) (node (lf 35736342749201) (lf 139100906021045) (lf 59930162274341) (lf 3293521)) (node (lf 127005875364007) (lf 9445602263833815416992) (lf 7449927759) (lf 85771570872336)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 14430101703) (lf 9445818464107209818288)) (node (node (lf 87420906365063) (lf 11275165736) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 12396644407632502292496) (lf 210014909087838)) (node (node (lf 270357) (lf 136353804124246) (lf 270357) (lf 270357)) (lf 9076653868811560468630) (lf 1843405) (lf 3244331)) (node (lf 1008894837821505680) (lf 34638307647519) (lf 1974503) (lf 3539301))) (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (lf 4094009381) (lf 1712265) (lf 2056419)) (node (node (lf 1543675923) (lf 136351522422836) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320616) (lf 132506252353681) (lf 1157563659344281792)) (node (node (lf 10478020867438799962132) (lf 15772467302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228341787) (lf 6376087639) (lf 3473719)) (node (lf 55528088969221) (lf 35738356260897) (lf 893035) (lf 3391859))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 5436448837) (lf 16577781975)) (node (node (lf 29139004465157) (lf 117660629778496) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 6376054855) (lf 3383707)) (node (lf 8191075032088930599054) (lf 35738221977629) (lf 1843297) (lf 3162439)) (node (lf 56628003282983) (lf 106115557171361) (lf 110016824881924623630434348) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 1925283) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 5302181903) (lf 16980599003)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 1794139) (lf 3359007)) (node (lf 6509830173) (lf 139101174472877) (lf 107598678076771388835266596) (lf 3178841)) (node (lf 8486322024707362447522) (lf 680003) (lf 132507191861423) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25660b78393078d 0xc5618a863d0639 0x39c0e7838305f1 0x256e1688318863b) (w 0xe8c4aec6730d45 0x1e663ef879892bf 0x1fac39c49618f66 0x259629e895e92c7)) (q (w 0xc024b3c7df0fb9 0x71c11183a103ba 0x1b2436787050e3e 0x25a600286c70d9a) (w 0x2d24b5c5ef0d41 0x28622d80930142 0x1a8c4b6c62d0605 0x25c6163830292df))) (q (q (w 0x1f6c4b9c7eb0fd1 0x151434586a312eb 0x18ec27949778ce6 0x153c20f84ed89da) (w 0x25e620984d689e7 0x259c3d9497b81da 0x184c4bfc68712fb 0x260e06d82e49303)) (q (w 0x1896319862506be 0x261636f87e90d49 0x261e35686ab11c1 0x261c49786b911dd) (w 0x23bc0ca8852930f 0xebc11b4989925e 0x15bc2c643a98752 0x1be63ef86f89317)))) (q (q (q (w 0x26363f487eb0f91 0xf0e1e189850e8d 0x24b4428819511d9 0x263e3ef8748930b) (w 0x1b944c8c7d90ed1 0x18d204ec09d088e 0x23b23dec6df0f7a 0x1cc24c9c8e50b42)) (q (w 0x1f6438e47318f9e 0x265e4b1872c932b 0x266636f87e90d3d 0x1cba3c7c7910f1d) (w 0x198c18c499b931e 0x267e21284f0933b 0xb9a4d0c6730d3d 0x154427749a3803a))) (q (q (w 0x269e21384ec934b 0x19cc4d4c3950d45 0x26b63f587469357 0x1b7c4d7c7470791) (w 0x1fac3ed49b18fd2 0x26d64b187469367 0xc024dbc63d05e5 0xf22133c26b04ce)) (q (w 0x1ce4180426b872a 0x26ee16382e69373 0xb824dec62d0d3d 0x1ec2170c2e90c4e) (w 0x26fe3d082e98fd6 0x14d42b149c18c2e 0x271631686a09387 0x1a8a36dc6db0df5))))) (q (q (q (q (w 0x1e243b746fb8c42 0x271e11184470e46 0x19ba4e4c65b0cdd 0xb5417949cb8cba) (w 0xfba4e7c0e5139b 0x109c00c49d18572 0x88c36a872493a7 0x1cbc3ef87ca8e4b)) (q (w 0x275e318857c93ab 0x9aa4ecc5ef0d49 0x1b663e686d90e96 0x1cba4edc247046d) (w 0x243400c49dd8fbe 0x109c278490d910e 0x27861c382f293bf 0x1fa24f1c1ef0629))) (q (q (w 0x26c435249e5935a 0x27a64cd83ca93cf 0x19cc2e885ef1301 0x274e20289d293d7) (w 0x27b636f87e913b1 0x27be3a587cf0f99 0x1e824f8c55109d9 0x27d63cb89f38fd6)) (q (w 0xc6a4fbc6790d45 0x1a8a4fcc63b0c92 0x1c8c11149fb8c5a 0xba617487e88e47) (w 0x3ac17949fd8d42 0x28064d8896a93ff 0x210e41b88430031 0x217c501c6630635)))) (q (q (q (w 0x2782502c1af0362 0x8bc16d49e185a2 0x6bc199832f03fa 0x1cc639887e085b7) (w 0x36c1b6868b05ca 0x28263398a078caa 0x1f3c3f04a0b858e 0xb84398868a941b)) (q (w 0xa6c4f482e0941f 0xe541e349e9837a 0x1cbc36b87491423 0x192a509c2c705ca) (w 0x19cc3454a158a16 0x60e0c18562942f 0x1a0a50cc6730d11 0x286e118822f0a1e))) (q (q (w 0x1ce450ec3950601 0x263c3ee4a1f8dbe 0x1c42510c3c7131f 0x1d2a511c72f0fbe) (w 0x192a512c7130f9e 0x287c3a346938d26 0x6d41054a1f84d6 0x5e41cc83c8944f)) (q (w 0x1cf63e7873c9453 0x1a8c1808a2b8fde 0x1c7c3e386cc945b 0xe1411b4a2f800a) (w 0x1c4e3e787129463 0xddc5184a338f6a 0x1a2a518c2f306ef 0xb8a51ac6d70fba)))))) (q (q (q (q (q (w 0x1f743444a37858e 0x28ee16882f49473 0xc024dcc6df1371 0xb1c1804a3d8c62) (w 0x29060de857c947f 0x5940af83490769 0x1b4e36a86d29487 0x8da36ac2d5019d)) (q (w 0xbd417983b1049e 0x2732522c2d112b6 0x19c435149cd81c2 0x29260de820a948f) (w 0x1a1a525c0e713c1 0xe5451f4a4d8ce6 0x294633f864a949f 0x294e46685d111a9))) (q (q (w 0xf1a52aca210d15 0x29661728a579336 0xf2c52dc98f0d11 0x1a2252ec3610caa) (w 0x1b5c51c4a5f8bb2 0x1bd636e86f49473 0x297614d85d114b9 0x1b3636786cd0009)) (q (w 0x1b3e13d827307dd 0x1a1a0b0c12f02c1 0xb441784a6188c6 0x1c6636e871894c7) (w 0xc04532c6dd0e85 0x1b7636e873694cf 0x298a517ca2f0445 0xc9451d4a6983a2)))) (q (q (q (w 0x1c7e38f82229477 0x111a535c6290af1 0xdc411b476b8ed6 0xe0c1ba823694db) (w 0x29be4c7869086eb 0xb6a3dbc7b90f6d 0x292216dc64b0652 0x1e643884a718536)) (q (w 0x29d601a82f294e7 0x26a253bc24f05e5 0x1fa450e8a798c5a 0x298a3f4c6df0e72) (w 0xc944ad4a7b864a 0x29fe07a830694fb 0x2a060c5817f103d 0x12541c9fb1439))) (q (q (w 0x29fa363c6c90d8e 0x1ee438a46c98746 0x2a1603488028e2b 0x2a1e36b87dd142d) (w 0x2322508ca110e92 0x1dea544c8df0652 0xb1c182477b935a 0x7f41688a30935b)) (q (w 0x1ce41824a31835e 0x22c05b46df8dbe 0x2a36316868a9517 0x1cbc3ee8a8f85ca) (w 0xad405b46d78dae 0x132c16c864a8e5f 0x2a4609680ce8fbb 0x19cc3464a9381c6))))) (q (q (q (q (w 0x1f9439a8a8e8d1b 0x1fac3874a8f8caa 0x57a39cc739152b 0x295c17140c7818e) (w 0x2a662e88686952f 0x1e1a54dc4c909dd 0xf2a3c3c4471322 0xde453649918532)) (q (w 0x93e127838a94db 0x2a7634f82e90c29 0xf2a54fc4c909ad 0x1a8a550c36702fa) (w 0x15ea551c5450732 0x2a9e1738aa58c62 0x1d4c3e787370f36 0x185239bc7e70fc2))) (q (q (w 0xa9c53649fd93fa 0xbc2554c3f507e2 0x18dc31e86990b06 0x91c17845838cde) (w 0x93612686990c86 0x1a7a555c0a30171 0x4a44e34aad8bde 0xba430b4aaf824e)) (q (w 0x110425c85ba9563 0x2ac6558869e9567 0x1c2a55ac7cf0fdd 0x7b60f68223132a) (w 0xeda385c6b90cdd 0x44a4cac2250452 0x272255bc009000e 0x28343cd4ab98d72)))) (q (q (q (w 0x13aa55ec6891577 0x29d453d4abf8a9e 0x152c2754a7585a2 0x133c2784ac1899a) (w 0x2b1633181071587 0x1a1a563c1071219 0x25445364ac98c52 0x26cc3d04acb86fa)) (q (w 0x17442c786891367 0x1f643ab4acd8ade 0x2b363298acc8eaf 0x8a416981d705e1) (w 0x17402f831a959f 0x31401a890c95a3 0x2b4e16882f314c6 0x2b562fb85f9138d))) (q (q (w 0x1e9430a87cf0f69 0xc6413d820095af 0x271a56cc64913f2 0x17641cd83a10a7e) (w 0x1a8434f847508c2 0x1ec43f786170c2a 0x1e843d287eb0f9e 0x17bc33981e30b26)) (q (w 0x2b5e56b858e95b7 0x17bc5664add8ba2 0x17bc56e4acd8ce6 0x15144af4add8ade) (w 0x1a9c316830895bf 0x1f3c3dc87ef0e7e 0x1852570c7a50f4e 0x17bc2c6496192c2))))))) (q (q (q (q (q (q (w 0x2b962f7861495c7 0xc22573c6290b19 0x163c3a986310e86 0x151456f8ae10fea) (w 0x163a184c3a30202 0x1f3c3cd474395c2 0x1a3c55d857a8f37 0x2b8632985dd0372)) (q (w 0x1e92574c5b31291 0x14d42b54ab5956a 0x2ac63398ab095d7 0xfc41fb82b30751) (w 0x1e9e3dc87a695db 0x2b82577c5510ad5 0x153c2b54ae186de 0x2a543d04af18952))) (q (q (w 0x25c04c8a2e8f43 0x5540ab8127024a 0x1744344409982da 0x1e763dc879c82db) (w 0xbd41798345049d 0x2a5613983f4849f 0x2bce1bc8a6d0752 0xfc41fb82b10751)) (q (w 0xa9c051828495eb 0xde45368af30752 0xacc11b4af395ea 0xfc41fb83a70756) (w 0x2be60fb831695ef 0x8da3e6ca0d0f99 0xac17c4a0d874e 0x16c0fe4afb8052)))) (q (q (q (w 0x2542188c27b0622 0x17bc2c74afd8d32 0x276e13a89da95ff 0xfdc17982f905a6) (w 0x1a1c4be86189603 0x1b4e36980049607 0x2c0a582c1e31285 0xe341f84b038ce6)) (q (w 0xaa45364b07869e 0xeac54a83169613 0xfd41d58a6c952b 0x17bc1844b0b87ee) (w 0x2c3625d80b88613 0x2e2587c0a302c9 0xd141db4b11813e 0x25de1cc89769627))) (q (q (w 0xbd258ac22f0715 0x9ec18d4b1783a6 0xf0a58cc2d112b6 0x15bc2c743c38bde) (w 0x2be63308af89637 0x2c4a58ec66112b5 0xbd2589c95b1632 0xa6c1e14a7794ee)) (q (w 0x15141cc83c2963f 0x76c1c683148787 0x1d463a987509643 0xafa591c56f0b21) (w 0x29145894b25848e 0x291616882f31632 0x75a593c0a50921 0x2ca617a84d70822))))) (q (q (q (q (w 0x2552595c6b91395 0x2c2596c811053a 0x192a597c05100ae 0xea41fa40c98192) (w 0x16c18b4b31832a 0x2cd655a86a49667 0x8da3d2c7cf0f49 0x2aba1bfc37f06e6)) (q (w 0xa744754b378be6 0x1c0e3a987029673 0x1102551c6731545 0xd9c40e4b3b882e) (w 0xd9c4154b3d91b2 0xe644d84b3f928a 0x2c2457b49b19546 0xacc1fb4af79616))) (q (q (w 0x171c34c4b0986f2 0xfc41798b010c86 0x15144ae4b0186fa 0xc412881d69683) (w 0xc460d783109687 0x7fa5a1c1ad1685 0x173434141ff835e 0x181e2e486068d07)) (q (w 0x180a219c4050865 0x10242b946038b92 0x7f60d781fc8ae7 0x1812100c1af0401) (w 0x171c2f346058b92 0x17a62e385e88bcf 0x75a2f5c5c70bd5 0x6b40ea41d7835a)))) (q (q (q (w 0x7660d681d883ab 0x276a53ec65d14f9 0x16fc2ef49db835a 0x7ae0d381ea8bbf) (w 0x1072263c3ff098d 0x6940e2441d87fa 0x10361fd840c838b 0x15c22fdc5c10bf5)) (q (w 0x6940e345718b86 0x26ee32889ba838f 0x2caa53ac32514e9 0xe141264b2b865e) (w 0x1cde32b8736849b 0x2bd2567c233159d 0x18ec56c4af58322 0x2b562e08ad495b3))) (q (q (w 0x282579c19115e5 0x6944b440a18026 0x1b46368800492d3 0x88a002c6cb0009) (w 0x1c7411146cb8e36 0x88e39082228e37 0x9c2122c7270489 0x1da422342718e52)) (q (w 0x1c863b684468e3b 0x111a393c76f088d 0x1dcc23244478ee2 0x131e3bc84c688cb) (w 0x15c2283c7850a0d 0x1efc31a45718f2a 0x1da63e086348e53 0x18d23b6c7c50c69)))))) (q (q (q (q (q (w 0x1fac37f46358f86 0x9163ef82448dff 0x141a232c7df08c9 0x1f7c39445078fbe) (w 0x1bae3dc86ea8e53 0x1da2138c7b904e1 0x1e4437947698f9e 0x1c063c887008de7)) (q (w 0x1d7a37ec7530df9 0x1f5c36547538fae 0x163ec80048d97 0x1c7238dc7d90e35) (w 0x1f1c383471d8fb2 0x1c363e3870c8e0f 0x1d8a3acc7c70eb1 0x1f1c3c0475f8f8e))) (q (q (w 0x88e3d682228ec7 0x1b8a390c7ad0e41 0x1e243ad46e38f12 0x1d963c487648eb7) (w 0x1e0a3b7c7890eed 0x1e2436847718f12 0x1c9e3c487268da3 0x62374c7450dd1)) (q (w 0x114400c4745920a 0x101e203801888a3 0x62201c4030031 0x240c00c477390ca) (w 0xfe61fc80188eef 0x62202c4050031 0x112c00c44098812 0x115e22b80188897)))) (q (q (q (w 0x623bcc8950031 0x237400c478191f6 0x1e1648880188f07 0x623c4c9090031) (w 0x231c00c479191e6 0x1eb647f80188f2b 0x623dcc8f70031 0x200400c47bf915e)) (q (w 0x6641180188f83 0x116a00bc01708b5 0x3422d47c390d2 0x4e009845a801b) (w 0x1d1222dc87f0f85 0x6cc2b9474590fe 0x1dce0d187728ae7 0xfe23bbc87d0eed))) (q (q (w 0x6cc20443f990ce 0x15c60d585708813 0x1e023bcc8570ef1 0x218c3c1478190ea) (w 0x1e1644587848f07 0x1e423c4c8830f11 0x217c3ca479190da 0x1eb643c87ac8f2b)) (q (w 0x1efa3dcc8710f71 0x1ff43e047bf90b6 0x6640b80188f83 0x2a9a050c0070141) (w 0x275c17147c3837a 0xd8441947c5837a 0xb2451747c786be 0xb940dd87cf8596))))) (q (q (q (q (w 0xac0eb47d785c2 0x1f123ecc2f514ee 0x1f1632b89dd0f32 0x3400980171219) (w 0x1e642bd47df929a 0x29741e586290e92 0x1fae32b81bd0ba2 0x1b743cd8aa505c5)) (q (w 0x174434487e70fc2 0x5b23fec655037a 0x2994181416d8ca6 0x1a1a411c7f51003) (w 0x2b7c432c7ed12ce 0xb92434c5d10ce6 0x2256163866713aa 0xf1a457c40b09ad))) (q (q (w 0x22da463c66713de 0xbd246ec8bd0bde 0x193c49d48f38396 0x194c43448f78c9a) (w 0x844519861890d3 0x208a47dc069093a 0x2bd4428896501ea 0xa1c1c688fb101e)) (q (w 0xd8447683f707e2 0x253433987fd069e 0x208e2e882c7037a 0x15ea47dc29d11f5) (w 0xb8c31487330f3a 0x17440de86570ffa 0x240e297883091ff 0x2774173890581b6)))) (q (q (q (w 0x1a414e82110e22 0x1b343734909858e 0x7840ee84810136 0x55c35280d501ba) (w 0x1c043f782e71492 0x1d0439e89dd0e2a 0x14f4181873b0e7e 0xe34428817501ea)) (q (w 0xfdc1f88af5050e 0xb1c485894d110a 0x208c4ab8909101e 0x2142240c657037a) (w 0xebc18186e781ea 0x1cb41fa8963071a 0xd3c1bf82e3054e 0x203c163894d0902))) (q (q (w 0x6f441189571212 0x45410844818cae 0x2774389830305ce 0x1d1c3a4874b12c6) (w 0x62c14d83950792 0x6f432b848111da 0xac45064481858e 0x1cf61fb83f1054e)) (q (w 0x203c1a7836111da 0x174433988fb0ffa 0x158a411c1bd129a 0xfc41d688510a7a) (w 0xb8c1628a949213 0x1e3c484834f06fe 0x844388871713ba 0x1a40c4849d053a)))))))) (q (q (q (q (q (q (q (w 0xeac1fa4909929a 0x203c39e837f054e 0x158a484c94d1212 0x1ed41e486170d3a) (w 0x1c54389878f0e9a 0x1a424e82110e2e 0x240a34ec29b0316 0x27a23dac8ed06be)) (q (w 0x23b40c587b5120a 0x195c41189571212 0x120446b8663037a 0x1206452893912a6) (w 0x1ed614d83610fd5 0x1fae3fe862d11fd 0xc6a240c481117d 0x1ff6331810f165e))) (q (q (w 0x76c1e48a250415 0x2b4c4ad831b071a 0x75c407824d0ffa 0x6d45a180350d3a) (w 0x198c1688a6305e6 0x1ff6452829b0316 0x19c42ca85ed0d41 0x96405d48238c7e)) (q (w 0x18642f38493049a 0x208c34c85cf08d6 0x1844a1865f084a 0x84440781db03c6) (w 0x1d1c4b9869d0416 0x1d343db874b0e26 0xa6c0c583950792 0x19ec4d4482392a6)))) (q (q (q (w 0x1b3430c85610e3e 0x7840ee80f30b9e 0x190c50f83030d32 0x6e40df82f1058a) (w 0x25cc3db8823036a 0xf243a3874d12c6 0x22143fe88d7072a 0x62c49c890b1296)) (q (w 0x190e4a988a50536 0x2c45a1802f05e9 0x43c13a827f121a 0xb4458c8317020e) (w 0x142427547fd8cc6 0x119c2ca87df0c8a 0x2c405d8283090a 0x270c27542838cbe))) (q (q (w 0x165405986450926 0x24b4141827904ee 0xc0a13bc4250cbe 0x45417a8279858a) (w 0x1ec5a1814301a2 0x1be43a3896304ee 0xf2c3a7878f0e92 0x254c14d892d0316)) (q (w 0x1843fe88d7114a 0x235c1ca81e31286 0x203c0ed80610ffa 0x20c434e820b0422) (w 0xf2c3a58713070e 0x24b40c58643069e 0xa0e45289530536 0x287c16682cf145d))))) (q (q (q (q (w 0x135a34ec20700ca 0x34401982f50c92 0x1ec23681430126 0x31427840339062) (w 0x243416a84cf05ea 0x109413b807300de 0x76c0f189430cbe 0x252c442869d041e)) (q (w 0x97414d818b1216 0x9de4968953036a 0x41c08780ed1219 0x198c1688b1905ea) (w 0x1be401982768ffb 0x1d3c3c787130e92 0x1d2c0da87fd11ae 0x62c4a9829b0796))) (q (q (w 0x3c42784033925a 0x14dc29e809c84ef 0x158c05680810a76 0xcc407849d015e) (w 0x235c34e820f03c2 0x6d40dc81bf0ffa 0x1c4c375878f0506 0x9743a5874d0e9e)) (q (w 0xe141bb83cb1062 0x2214321834f070e 0x24e4485894d1296 0x254c452829b0316) (w 0xd41784033925a 0x2b656782d3013b 0xfc41268275046e 0x23b41be8b0107ee)))) (q (q (q (w 0xf2a019c94d0066 0x174432980af94de 0x15bc0f6424d8536 0x15ec1cb83950082) (w 0x1e6c1e4820b0422 0x1f9c3f087510e32 0x10632986730d0e 0x1e644b38ac90af5)) (q (w 0x221402041ed8ca6 0xd541b2829b0ba2 0x1064a5818b049a 0x1040da80eb05f1) (w 0x9341a783671062 0x10649c88a50316 0x9ec32f84250b29 0x15bc55489430502))) (q (q (w 0x23ec2bd880f0ada 0x1ec0a04283929a 0x214413f8aaf016e 0x203c5798aa9054e) (w 0x127424a849b0bda 0x221430c86150926 0x974485894d1296 0xebc373830680f7)) (q (w 0x2c2c1fa88d7071a 0x6e403d8287040a 0x1bf43cd87b70506 0x1f9c3f087e314ca) (w 0x29b4418817f0d22 0x194c4a6834f06f6 0x259446b407b8ba2 0x203c579873d10a2)))))) (q (q (q (q (q (w 0x186430a849d0bda 0x1f6c3f189730f6e 0x29341fb8287129a 0x174402088ed00f6) (w 0x24b401989570ca6 0x120445289531272 0x179a019c91f125a 0x62c126404184a6)) (q (w 0xbc4235804080f7 0x10631b863d0d32 0x5060ef81e5145d 0xbca13fc1db0415) (w 0x8da056c2d3015a 0x1b32141c2b1054e 0x78c2c742a781e6 0x16521c2c56f0bde))) (q (q (w 0x28c05284250c0a 0xfc629b89f6875f 0x120624a849b088d 0x184a2b6c6790d3d) (w 0x190427846058ba6 0x120429b856c8c87 0x19ec392456d8c1e 0xfc430784810d42)) (q (w 0x1a760f18b1a8d23 0xc040df82cd145d 0xa6c1e546e7841a 0x16fc2e086148dd7) (w 0x69c0d2820a8df3 0x1d3e37a87ba8e7b 0x1eee2678105019d 0x1ff6070812d05aa)))) (q (q (q (w 0x221c4a68283101d 0xfa405682829047 0xc640878ad291ff 0x1b4a482c2d10642) (w 0xc0a484c06700ca 0x1c9436982cd01e6 0x6fc0dc81e103ba 0xc0a488c211041e)) (q (w 0x275607989c3859e 0x24264ea89091221 0xc8408683ad0631 0x2144488c66305a2) (w 0xc8453149d791ae 0x11ae23585e693df 0x104c08581050811 0x15cc212844109e2))) (q (q (w 0x75a2f3c4c90c96 0x78c2c849f7848e 0x1a92519c56f141b 0xfe252ec3a30a7a) (w 0x1102537c0e501da 0x5fc4814a958846 0x299438c8908954b 0x14d4078896e9213)) (q (w 0x1f7a553c4eb09e2 0x155c3ef4ac988d2 0x155c2aa87de959f 0x198c08684ef15a7) (w 0x1b4256fc4c90a56 0x1c8c0918af381a6 0x6fc0dc81e105fe 0x1c6437a8211041e))))) (q (q (q (q (w 0x2e41d7894283c3 0xc1441181db03c6 0x179c162864705a6 0xbfe4078191129a) (w 0x1e9c31687f10d3d 0x17bc0f18385060a 0x13ac33f8ace875f 0x250c32f842505fe)) (q (w 0x784030811d075e 0xe541d0839b11da 0x242c4a588850c12 0x14ac29788311272) (w 0x250a0f0ca650992 0x13ac1c282ff8cbe 0x1fbc20f85570f4a 0x120427f83f10fbe))) (q (q (w 0x252c44281e11212 0x132429589391216 0x7862b0849d0926 0x55448481290901) (w 0x78442880f50746 0x242c4a588850e06 0x158429788311272 0x1c940dc857a83c3)) (q (w 0x120431086290cf6 0xfc4351860b0bea 0x2b4c42883a314ba 0x250c32f842509d6) (w 0x1e7c3d487f5070a 0x252c442856103c2 0x132429589391216 0x107c28c87de83c3)))) (q (q (q (w 0x13242958ad309d6 0x17bc4e08384875f 0x17542e98b368bcf 0x1fc43db86190c2e) (w 0x1b24553815503ba 0x13c40788a650e06 0x182e1d184eb0a6a 0x14d430587930ac5)) (q (w 0x10941d784eb10a2 0x7842f389430cbe 0x24e4485894b110a 0x13242978831154a) (w 0xe6448288ec83c3 0xc6a2f3c663071a 0x82c48681db021e 0xbcc0da803501ca))) (q (q (w 0xf24476832114c6 0xb4433187510e32 0x24162b78ae28c17 0x242620b84251286) (w 0x13c4087897b1219 0x182c3d48909158a 0x198c56f88510bce 0x2a9449c81e111ae)) (q (w 0x78627d891f0992 0x3400980170f05 0xe1417f8aa68bcf 0xbac4bc42ff872a) (w 0x6840878033121a 0x198c56f8ac509e2 0x1b1448482ff11ae 0x258c4f989730992))))))) (q (q (q (q (q (q (w 0x247c47683cb0e8e 0x2a0427d88871272 0x7841a7837d070e 0xce30482030abe) (w 0x2ea0f0c62d0601 0x2c42175c08700e6 0xc841f642ff80de 0x27c04580b08c17)) (q (w 0x2b3e19083189383 0x1a8a305c3ad0c15 0x15ec4394b01873a 0xa9a585c1a50356) (w 0x109441542a781f2 0x1a441cd87249623 0x3d4181456d8ada 0x43c56884f08d23))) (q (q (w 0xbcc07280ed121a 0xdf433182d10642 0x42c4d34b378992 0x2d1629e8850934f) (w 0xebe1d7865f0b75 0x2d1e3fa870302a9 0x125424d856d155e 0x25ba2b6c53d0746)) (q (w 0x1e4c3c58a6512e6 0xe8c29e856d0ac6 0xa341d7885101ea 0x242c4a58885052a) (w 0x20c459b88d7154a 0xa6c476891f0a5e 0x13ec10186090066 0xebe2e885788067)))) (q (q (q (w 0xfec20088f9121e 0x2a96339816c8adb 0x277a59bc5c50d0d 0x19dc34549df8216) (w 0xbfc4864b4986b6 0x146c3ef42ff85d6 0x1ff417f84a70966 0x5fc0ba883110a2)) (q (w 0x203c143891f02d2 0x29325a5c4fb053a 0x29325a6c78d12ce 0x24e45a7c6530ba2) (w 0x250c32f84ea96a3 0x13244eb83851212 0x22bc2bc4909923e 0x250c486856f01ca))) (q (q (w 0x13244bd8425084e 0x14d429e8908915f 0x183c4b989a09213 0x1f6c4f989090ac6) (w 0x23b449c8b4b16a2 0x13ec01989570536 0x24e432985d1169a 0x242601984fb12ae)) (q (w 0x275e082810b1219 0x235c563c10f158d 0x13c44eb885112ca 0x18542f789430cbe) (w 0x25cc3cd87b7115e 0x2d3c3ed87e10fc6 0x174448f84c912f6 0x13ec4ab89390ca6))))) (q (q (q (q (w 0x1a82019c9090066 0x187a457c26104c6 0xb4419b49098bda 0x13c25a5c2f905ee) (w 0x14bc5404b4d821a 0x97c0f088ae96a3 0x1b2c3954b5384c2 0x109427542a38546)) (q (w 0x8f42ef4b558cbe 0x1034369875c8bbf 0x2d5e1fd80230ebb 0x2d66168832105e5) (w 0x15ea369c6d30ecd 0x18c42c845c38b86 0x43c083878496b7 0x2cde2df8b3696bb))) (q (q (w 0x2d7e0d381a50419 0x2c6a024c0490b21 0x1f425b0c26304be 0xdf45ac4b638f3a) (w 0x11e023804896cb 0x177a024c45f0819 0x15bc2bc45df88c2 0xc841be8a6296cf)) (q (w 0x111422184a096d3 0x17142e0869e8887 0x2db633d86a296d7 0x16fc2e14b6f871e) (w 0x2b3e1688ace8b87 0x75a5b8c0390805 0x841064b738bc6 0x5c009878096eb)))) (q (q (q (w 0x19c1084b77801a 0x13244cf4b79837e 0x2df63318ace96f7 0x83a5bfc0ed0f09) (w 0x2b2a378c6f10e2a 0x2dc2565c37d1116 0x43418f4b71835a 0x2e0e29a84ec9703)) (q (w 0x2e0a2f3c8e90bcd 0x19ec3504b83882e 0x2e1e07a8304970b 0x2da5c4c7a70fa1) (w 0x10125c5c0a5095a 0x1ebc2fd4b8d802e 0x1ebe3af876a8bf7 0x2e3e14482910e45))) (q (q (w 0x5c00680130f21 0xeac1f74b919236 0xeb41f74b938642 0x63c17f4b958642) (w 0xf24512820e972f 0x198c56384ee9733 0x39453b8b289737 0x2d12594c97b05aa)) (q (w 0x243421384ed0216 0x14d45cd83371652 0x2d16264897b110e 0x198c213810f09e1) (w 0x144420f8ac8973b 0x3940678ac509ae 0x2e6c5ce890d020e 0x2e7e264897b05a2)))))) (q (q (q (q (q (w 0x250a5d0c40f0881 0x187c2f6859f0d3a 0x158c14385cf0926 0x1e943c783c90d0e) (w 0x1fbc3f9875112ce 0xe544d487f50fda 0x2e7c46b86c10ce6 0x157c3428653168a)) (q (w 0x254c48f89390406 0x2e8e27d88ed0066 0x1a8a5d2c751078d 0x2dbc4e34ba78fea) (w 0x2ea6086885096df 0x55a5d5cb350d39 0x2e43a080950e02 0x21440d080f50d92))) (q (q (w 0x13b20d0c8ed072a 0x2c125d6c9d715a6 0x12f403781a10b3e 0x23b41438299101e) (w 0x25cc53c83028343 0xf243a38a7992c6 0x214407a81a1160b 0x2ca44868427175a)) (q (w 0x14ac46b8337072a 0x2d145cf897b0a5e 0x23b45d189570992 0x247c44382030abe) (w 0x68601984fb12a6 0x8325a2c7a1041d 0x15bc0f1857d14e6 0x1a1c55d857894e7)))) (q (q (q (w 0x2e8e32985db08be 0x2b225d7c39b0e45 0x39406784d70a1a 0x18f420f8427121a) (w 0x25ec4eb8a9b09da 0xe6c1814ac98992 0x14f456488509763 0x2ece27d891f0a6a)) (q (w 0x15bc34e847d0b21 0xe7c5174bb583c6 0x2e1c18382cd059e 0x8f42bd42cf81ea) (w 0xb3c31381b90416 0x299438c8799170e 0x235a167c7a90f46 0x13245aa439f973e))) (q (q (w 0x55c374809a970f 0x1d0420e87010ece 0x1b245da85910bf2 0x15bc0f182cf0e86) (w 0x21445c383a31286 0x252c442811d1592 0x2ecc1cf89391216 0x19403384fb123e)) (q (w 0x105c27646e980d2 0x10725cfc0f10ecf 0x6fc02280c10da6 0x1644091815702aa) (w 0x1e9c3798701041a 0x1cfc3a085f70e2a 0x15bc0f186c90e86 0x2e1c1d180f51286))))) (q (q (q (q (w 0x242c4428ac910a2 0x24e41cf86e9123e 0x3065d984fb123e 0x1f7a369c5ed0d4d) (w 0x2592374c4a50962 0x2ede3648ac99456 0x2b4c0c8846d0175 0x20c409280048323)) (q (w 0x107429781550ec2 0x2ed42c889570e02 0x1b241678bb70e82 0x78c0c888510746) (w 0x12f42cf89430ade 0x1a408e880f057a 0x2214030806700ca 0x64648f890b1296))) (q (q (w 0x6fc37386d1175d 0x1c64107820d0516 0x2ed420e428b94ca 0x2d242fc87230eca) (w 0x1ea43f3869d0b22 0x15bc570865303c6 0x3cc09142cf8ce6 0x203c16786f50516)) (q (w 0xf4213844100de 0x394418890d15c2 0x103c26b852d01a2 0x21442aa8ad30dd2) (w 0x252c4428673176e 0x247c264897b1216 0x28ba145c1e30ade 0x6e40698127008a)))) (q (q (q (w 0x48c0aa8157037e 0x1bcc380820d0b22 0x1d042fc87150f4e 0x3d436487430e7e) (w 0x2b4c41888510746 0xa2c4ab852b0a5e 0x167c4a1856f03c6 0x2ecc060839f0322)) (q (w 0x242c4a588850342 0x13ec4a9891f1272 0x12f417f40c18066 0x214440787fd057a) (w 0x5d40c4883111da 0x3040b4817f0316 0xcc27d891f12a6 0x1a0c1a380ac8067))) (q (q (w 0x34e5108a168183 0x1b220c8c6810d31 0x1d4453283c90412 0x8cc1db83168343) (w 0x214a0dfc1af045a 0x29d40eb42098a7a 0x442116c32514c6 0xa2e27784eb00ba)) (q (w 0x29f458989950459 0xbfe53287a8859f 0xf1a1cfc36714a9 0x14dc39346e794b6) (w 0x14dc3b546e98a76 0x26e438749958a76 0x258c4b98a829373 0x295620b82769443))))))))) (q (q (q (q (q (q (q (q (w 0x296e2aa85570bcd 0x2a0e3a086f30245 0x8da589cb7109ad 0xbc25d7c2b30552) (w 0x1a7a5d9c1b1035a 0x3b400c4bb9932a 0x42c4094bbb81d6 0x2eca5dec0eb1776)) (q (w 0x19ba5dfc81706f6 0x109c5c64bc1865e 0x156c2754b8d883e 0x19cc1ca839e9787) (w 0x1ea5e3c653178b 0x1dbc3914bc986ce 0x176c2ee84790942 0x2cdc3438563059a))) (q (q (w 0x259c3c7830302ae 0x1fb43f98a650e06 0x257c0d381dd0fea 0x14f43298673176e) (w 0xca23cc3a301ea 0x4c3c444a18cda 0x2a9a3f9c949002e 0x17bc4b189731622)) (q (w 0xa6c1e489e70e8e 0x207c40e882f0726 0x132429e86c30a5e 0xc0a553c65b0abe) (w 0x48a588c74712c6 0x1c0c0d08155027a 0x15e209ec3a301ea 0x11dc3148b6f08be)))) (q (q (q (w 0x1e7c3fa8a5d1352 0x1eac22185df027a 0xd4c5c787250ede 0xa4414484790a7a) (w 0xa2607284048343 0x158c4d486210341 0x25641e4813d0fea 0x29e43a386ed0f16)) (q (w 0x241c4a388810a7a 0x4f61c980f5126e 0x2ba0d0c4c912f5 0x13aa057c3650bb2) (w 0x2e32148c41f0aae 0x2a6c2788511081e 0x39408280cf09ae 0x110e0d084c905aa))) (q (q (w 0x68422189df0f29 0x117e42f88d30992 0x135c207845b0805 0x13c42aa8105177a) (w 0xa440d0814f09d6 0x3945dd44798992 0x101428d845a8bbf 0x20b4221476f8032)) (q (w 0x1dba3d5c0150ffa 0x11e42ef84d7081e 0x1eac26482910342 0x1aa43c244798cb6) (w 0xf1c14d83670f12 0xe5453c87470792 0x14d407881050f06 0x1dbe32d84eb09e2))))) (q (q (q (q (w 0x1e0c3c08bc70f09 0x144422785328f57 0x41406784431536 0x1eac00a82d501ca) (w 0x11e409d81a10abe 0x33e32d84c913be 0x10140d88a5108b5 0x172c34945118812)) (q (w 0x144400a82d50886 0x11e43b780cf0a56 0x13240d0829113be 0xe5453c46938cb6) (w 0x1eae2f78baa8edf 0x15ca4accaa71025 0x78c5db45738b96 0x20fc47788e514a3))) (q (q (w 0x196c349845e94f3 0x2a9e1ca8b048d27 0x28844ae81e31289 0xe541e4874712e6) (w 0x2c1614c8b389443 0x115c20284511785 0xb445ce81bf1652 0x279a0dfc1a10992)) (q (w 0x17bc59cc3990a7a 0x2354467883d0536 0x80c2af81bf1186 0x196c25085a10b66) (w 0x2ca420241bf8066 0x277c08684f1140a 0x196c10181bf0d26 0xcc0d084c90942)))) (q (q (q (w 0x4f609e884e837f 0x128609e829b154d 0x264c47583a30f55 0x12843d5c8e3107e) (w 0x13ac278853501e2 0x39426b44a18992 0x109c21a85111327 0x25642508a05883e)) (q (w 0x157c361852f0a56 0x132432d85b30cca 0x128617d86930342 0x14d40788aa70f55) (w 0x14ac50284eb09e2 0x1a4c2508b050d86 0x13240d081bf05f6 0x196c2d986650abe))) (q (q (w 0x1c4c51341bf8066 0x27604e82f28943 0x109c21a89930809 0x110221ac1a10992) (w 0x25fc30a4693809e 0xa6c2f78a530ce6 0x235446788d90ca6 0x213a389c8c3119a)) (q (w 0x1eae4a0895514a2 0x17421a80150221 0x25662648a9b09d6 0x29e43d5829b1441) (w 0x196c06789590a6a 0x33e2d985a10e26 0x2802389c1e315b9 0x26cc343497f8ce6)))))) (q (q (q (q (q (w 0x19bc19280ce9367 0x33e019865b037e 0x17bc59c845f1079 0x230c46a88cf0536) (w 0x16842d9866f064a 0x2806019865b037e 0x110c502c9df0f11 0x3c45538299027a)) (q (w 0x10d427584f10a6a 0x13244a48883105e 0x17bc425413d8342 0xe5455389e701ea) (w 0x4f414d89590a6a 0x13ac08285108887 0x277c148852b1536 0x10d413b4a218992))) (q (q (w 0x14d42aa845b154e 0xa6c22182911442 0x14ac29781a1027a 0x1b2441f413d8992) (w 0x13ac3d48a5b14ca 0x239421a81e3070a 0x4f4471886311d6 0xc1a09ec4c90a56)) (q (w 0x4f450042ff85fe 0xc942d985a1019e 0xcc32d81bf0cde 0x2e745948788819f) (w 0x68426488d51106 0x6fe2858682827b 0x1142221c4350466 0x143c2ad86830466)))) (q (q (q (w 0x192c2218ac509d6 0x13241688911173a 0x81430a450b8342 0x1edc41fc57b1636) (w 0x1fc43cc87a51403 0x1a7c510c7ed0fde 0x15bc339883d0a7a 0x117c32985d10bde)) (q (w 0x142c46688cf11b2 0x15cc101855f027a 0x117e2678406827b 0x143c53680ad0d05) (w 0x4f2285c5cd1436 0x168433786ad0d6e 0xcc32d80cf065e 0x1eac5948a04827b))) (q (q (w 0x68426482031106 0x192c53282788f57 0x257c1d1850b0fea 0x212c4a2887901ea) (w 0x214a13cc5350ae6 0x1e9c1d187f11342 0x142e2f783851756 0x142c4248bb71275)) (q (w 0x256429a827903c6 0x9e626482fb0406 0x10d422181b10c95 0x17444d944438992) (w 0x1e141c286730ca6 0x13c408287810f5a 0x1eac13c89df0886 0x1ab435b84c90342))))) (q (q (q (q (w 0xcbc2d085730cde 0xcc067813d0cb6 0x16cc29786c2819f 0x9e63298a98827b) (w 0x259c5a78b5111dd 0xc9446183850f46 0x23ac472813d0cde 0x2a0447185b30b42)) (q (w 0x4f60c5865b0abe 0xfb41c68a210d41 0x19cc32985d111fe 0x1fe41bd85ef0ade) (w 0x2134427884b10a6 0x2efc10188491026 0x13244ef84788887 0x1ab42d084430cb6))) (q (q (w 0x4f4197866f0d6e 0x5a40bf81750312 0x33e019865b019e 0x4f615580a3016d) (w 0x110e075837505e5 0x19bc168869705e5 0x1d2a23cc3250cba 0xf2458d850b8f4a)) (q (w 0x29f418d838d03b6 0x1eae19282d10cba 0x934412834f13fd 0x2112126c18b1792) (w 0x1e4459c87ab0212 0x11e407680e50bde 0x245c14d824d1242 0xc942d985a1123a)))) (q (q (q (w 0x245401988c905a2 0x93606788df0316 0x247223cc29b0e25 0x135417b47138b66) (w 0xe1428583c88f57 0x247448b829b072a 0x62c12685b30b42 0x33c48a803311be)) (q (w 0x142e2d98032849b 0x1a6404e8b7305e1 0x20fa47fc6370c7a 0x168448b856f0bde) (w 0x1f8c4f9879b0f6e 0x19cc34387db0fc2 0x142c48e85d10ca6 0x20fe01980cf122a))) (q (q (w 0x19ba4acc6ad0cdd 0x2484356837d0082 0x934197850b107e 0x13aa019c033019e) (w 0x1072067c4c9086a 0x79c180450b8096 0x7a4182483f8722 0x1c8c38f86d1054e)) (q (w 0x11dc239858c93ff 0x2e401380b688e7 0x281612081c4804f 0x1012360c55f0d81) (w 0x147c28980c5001a 0x4e250dc05d09ae 0x10440eb41398196 0x289e251856a9443))))))) (q (q (q (q (q (q (w 0x1ca43f64a518aa6 0x17bc3398a9c94b7 0x2a06355866e94f3 0xbc236814b0125) (w 0x11b605980b90496 0x27f2219c4870865 0x1a2a4fec5d10ce6 0x1e9c4824a9d869e)) (q (w 0x2c16354866e954f 0x288247fc8ff0081 0x29dc0eb4a218072 0x9cc0584b5185ea) (w 0x4243bc4b6f8146 0x13242784b738206 0x3b40728778971f 0x19745998a7c9757))) (q (q (w 0x16c1004b3385a2 0x15bc32983ae9777 0xba61748612875f 0xfda5dec5ef155a) (w 0x9cc1004bbf832a 0x1a825e4c315178f 0xe0c5344bcb956a 0x29a60878b8e8707)) (q (w 0x43c2768551059d 0x2f3632e82d115a2 0x2c4a5e7c56f0af5 0x13ca589c1070992) (w 0x147c00984a30d26 0x1a4e213851309aa 0xc0a5e8c9630f91 0xd843f54bd3872a)))) (q (q (q (w 0x2f5e339872897ab 0xbe417982d516e1 0x2f6e1c983c897b3 0x23d25ebcbd70f95) (w 0x2d8c2bc4bdd89f6 0xfec3278bdf8cce 0x199a5f0c5d10802 0x14d44ae4bd797ae)) (q (w 0x5c00683f897c7 0x1f2a5f3c4a917cb 0x135a543c667150e 0x14844874be98822) (w 0x15aa5f6c64d17d7 0x2d8c2be4bef8956 0x2fce32f84f097e3 0x267a5fac7cb0ccd))) (q (q (w 0xff4506499f8cbe 0x12d45f34bf78802 0x2fa426488f0896b 0x13e44784be789f2) (w 0x2fee2d088fc97f3 0x290620083fb1481 0x13c25fec6dd0f3d 0xb1c3484bff883e)) (q (w 0x11a623484d69803 0x12d2588cb11078d 0x148c41044b59202 0x1e743f186869807) (w 0x301e1d18c00980b 0x15b62b689f517ed 0x3026275805d09dd 0x10b6085842d09d9))))) (q (q (q (q (w 0x302e32d84c91811 0x13c2606c7010e81 0x299450e4c0f80b6 0x194c2b64c118f52) (w 0x16e447c89071126 0x15b648785ad0b66 0x304e163865505c9 0x163260ac411153d)) (q (w 0x302260bc6671712 0xc0a60cc6370c82 0x199a606c155181a 0x306e1ca896b0c42) (w 0xf1a60ec0d117d1 0x30861b38c1f82fa 0xb92611c551134d 0x5cc1e34c25858e))) (q (q (w 0x12d21c9c393184f 0x1f2433344b58026 0x1b22615c9f31853 0x2fdc0f187a914ca) (w 0x2f960098be4985b 0x12d20c8c5e10321 0x12d623384a91202 0x23c4420810109cd)) (q (w 0xffc1fe8af10aa6 0x24045f245e18a6a 0x2f942f0856a97cb 0x167c47e44b5896a) (w 0x12d43be87a717ee 0x231428f84b58a26 0x30b447e45e18d76 0x210427c88f1170e)))) (q (q (q (w 0x23142f08569032a 0x1df65f68c2a8bc3 0x23f427c8b8711e1 0x224c2b4877d17ee) (w 0x1a2c1b38c028efb 0x243c3e5867312ce 0x1df425a86af0cce 0x2a1a25ac89317da)) (q (w 0x149c487882106ce 0x178446d84b50a4a 0x16dc5f688c51126 0x96612c85e8896b) (w 0x2fe2293c4cb17d1 0x2f9c4808a6f0d26 0x14845f0890e8bc3 0x12d42f088f9120e))) (q (q (w 0x17861ca83c4896b 0xb1c20083ff17ad 0x22b4290890f0ca2 0x297a1ffc8c5096a) (w 0xb1c5e944b586ca 0x17a612b85e88efb 0x242c462856d17f5 0xffe5f5868507fe)) (q (w 0xca2b6c6571481 0xffc47a882189ee 0x1e8c3cc856d115a 0x224c47e88f917ee) (w 0x23142dc85a10b5a 0x210632c866e8adb 0xb8a462c29b0c2d 0xffc5ee48db86c2)))))) (q (q (q (q (q (w 0x11021ffc56d1216 0x1334277456d8906 0x2906331831e91fb 0x156a52fc1db0b21) (w 0x11342ad4a6f8a12 0x10041fe8ae297a7 0x2b8e12881d487fb 0xf1a1fec3fd120d)) (q (w 0x1cc2204bd786c2 0x13bc218845e97bb 0xc5a22fc65f09da 0x197c5bd46618cc2) (w 0xe6c1d089c696f7 0x2c9e2538b2697c3 0x1b525f2c6270605 0x31a36ac4cb01ca))) (q (q (w 0xd2409b40c7818a 0x128c25780128693 0x252400687f297cf 0x2fae296851b0fe7) (w 0x1a2a3e7c7cf05c9 0x1a2a5f6c67306da 0x1ce439e4bf786d6 0x2fe6440829b143a)) (q (w 0x236e0d281a911b5 0x216432a836114ae 0x2fee32d8a9a94af 0x236a601c5a110ed) (w 0x289439e48db8caa 0x2a8a512c29b0792 0x2b344404c2b92e6 0x2a0435a8889185b)))) (q (q (q (w 0x2154019886f1392 0x1dcc58b81cb10e6 0x69c435810f020e 0xbcc1a7865d1476) (w 0x2562617c32505a2 0x1dca618c3250cba 0x30ce53a82f3018a 0x2ccc18b81ef06ee)) (q (w 0xb4443d81a314fa 0x21ba61ac3250cba 0x2c7c6014c379502 0x16b41164b1f869e) (w 0x22040bc853d163e 0x19745408b0510de 0x20d42dc8855064a 0x8941d583b310c2))) (q (q (w 0x16e4056422d871a 0x1dcc08483bb076e 0xc9416882f3018a 0x21ec116837714ea) (w 0x30c44304b1f8346 0xd2c0644b1f963e 0x7cc11b87730ae6 0x21ec0d181c903e2)) (q (w 0x30da064c65d05a2 0x2154192865d1042 0x197458f831b0192 0xddc1788a7505e6) (w 0xb440d1887b045a 0x17bc43b40c9864a 0x21bc0b985971672 0xa6c1d888350a52))))) (q (q (q (q (w 0x74411b83a710c2 0xddc17881cd10aa 0xb440d1887b045a 0xc9406485a71102) (w 0x20540b78a24963f 0xe9c41a8861163e 0x220411b88550762 0x3242d381d1039a)) (q (w 0xe34116837705e2 0xc94168887b0346 0x73607687728193 0x29f4599822d818a) (w 0x20d258fc3250192 0x5f40818c2f0786 0x20543b9829b10ee 0x2c5c1a7886103ee))) (q (q (w 0xbcc5b28a3113c2 0xc5c599887b163e 0x220461a885505a2 0x32453e865d0b4e) (w 0x208443743c3864a 0x30d41e188550d56 0xc9432e866f0192 0x42407387728193)) (q (w 0x5cc0be8835102a 0x30ac3a343c3818a 0x20541b383c3078e 0x20d4064888901d6) (w 0xc94599838d0212 0x3140e6810f10d6 0x20860878b128787 0x27860d386b51859)))) (q (q (q (w 0x21dc4f084f710dd 0x21ac2d685a110e6 0x208632e866f1042 0x2202518c7a10b1d) (w 0x16cc439885500f6 0x208203dc5ad0b72 0xf0c51d82f3069e 0x324444832505a2)) (q (w 0xd3c4108a3a8787 0x8b419280c91112 0xb4402d8c3300b6 0x2cac437422d864a) (w 0x1dcc087886b09ee 0x29b453a82f3018a 0x68c11683170756 0xc9432e82d110f6))) (q (q (w 0x21ca116c3c310c2 0x16b4337886f13c2 0x1dcc0fd887700f6 0x218412780e501da) (w 0x68c1a78a6d06ea 0x2c64064888910f6 0xc9432e82d10636 0x220203dc22d14fa)) (q (w 0x2cba1e1c5b3144a 0x8dc4ed877304a2 0x20543fd83b101c2 0x5cc0be8187106a) (w 0x208643d81a302d2 0x208410983c310a9 0x29d4178831b071a 0x2c64168807b05e6)))))))) (q (q (q (q (q (q (q (w 0x8b453e83250cba 0x17446028b0a8427 0x19cc35b88810787 0x8dc0e888730ca6) (w 0x29f41098861074e 0x19741168b190346 0xb4403d82f110f6 0x272c0648889064a)) (q (w 0x17442bd407b864a 0x84e2d988808193 0x2b12116c3c310e5 0x2e743b943c3886a) (w 0x1f4433343c38786 0x6841e144358e2a 0x68c27c886b0992 0x221203dc07b110a))) (q (q (w 0x13ec43741a389f2 0x20864b18c288787 0x278639f87a70b1d 0x69c2c785ef0425) (w 0x5c3b942138356 0x2152512c00d0026 0x84c43b4b138b72 0xc1439f87a70b42)) (q (w 0x21740d481a701fa 0x27244354b1f80f6 0x16b41264c03963e 0x215458f8c03065e) (w 0x936290886f0b72 0x22141e1c5210785 0x131a126c24d163f 0x13ec44244c78e42)))) (q (q (q (w 0x1aa45fc88608e43 0x1c840d481a70d5a 0x1484437807b10ba 0x2cd42c7407b849a) (w 0xf0c2dc8884849b 0x1a8203dc07b10aa 0x194c11646a99456 0x14d4556422d90e6)) (q (w 0x1e5c4f98212966b 0x21cc32985d10af6 0x16cc2d688771102 0x84e0d581a50b42) (w 0x2bfa5fcc07b1112 0x1a7a57fc1ab034e 0xc12601c6730a72 0x2d8c585427784ee))) (q (q (w 0x193443985d10cce 0x2fe4442807b1112 0x2d8e2cf88810b32 0x2ca20d1cbf90345) (w 0x17445854b298996 0x27cc57f4c0590e6 0x73257fc6670f92 0x1a4c43741cd81ca)) (q (w 0x21ac0e6887b09f6 0x30545fc88850346 0x10320e6c1a310d6 0x11f420e87610eae) (w 0x15f42c785910bb6 0x1f243cc89f31616 0x40d386670f96 0x19340d581a50006))))) (q (q (q (q (w 0x21cc0d1807b1112 0x22145b18877039a 0x236c42c400197f2 0x195460240038002) (w 0x289203dc00110b2 0x68e43d852d0a36 0x73627c82131109 0x21ba109c6dd0f51)) (q (w 0x73444484f70a42 0x1a4e1948958839b 0x2fd23abc5ad10e5 0xe641e348db93ba) (w 0x295e0008a569617 0x16b4116c6730459 0x36c40a852f1112 0x16cc440800110b2))) (q (q (w 0xb9c32b875696c7 0x21640d281a916c6 0x183434e47578002 0x21cc43b8657179e) (w 0xca42d685a110ba 0x442c81a512b2 0x21840e6886b0cb6 0x21ce2d988810536)) (q (w 0x21cc44485ad00f5 0x27cc2d988810e7a 0x1ccc3ce87150e5a 0x289239ecb130eae) (w 0x194457f475790f6 0x1cf4442800110b2 0x2c7a43dc87710e7 0xd3c1714a258e7a)))) (q (q (q (w 0x28944444aff8dba 0x21643288666944b 0x27743e58b138002 0x289439e88850006) (w 0x1c8639e8720963f 0x2bc428f85130ead 0x1c8443781cd10d6 0xdb446d82e28eaf)) (q (w 0x21bc3ab819b102a 0x289458f88610e42 0x1cf44428651034a 0x1d5e0d4800110b2) (w 0x1e641738c1d00f5 0x6a43ea87cb0dba 0x1cf44428651034a 0x2204512800110b2))) (q (q (w 0x73443584c90eae 0x1cf4589888480f7 0x2ad4556407b80f6 0x8b611688808eaf) (w 0x1acc390c72110dd 0x16dc35e4a2580f6 0x289439e807b0abe 0x1ec35d822c8d7b)) (q (w 0x8b42cd887a845b 0x1aec4408a251112 0x8b603d86bd10de 0x13bc27884870345) (w 0x258c50e885d0cc6 0x132443081a9034e 0x22220d1c1cd10d6 0x221439680030786)))))) (q (q (q (q (q (w 0x14bc44440038e7a 0x20d41cc817314ae 0x68c50e885d021a 0x36c40a800312c6) (w 0x73443581a9034e 0x442c822d10c2 0x194446d82e68007 0x442c81a9034a)) (q (w 0xe001873d110a 0xbaa0d1c6df0e59 0x20543b981990976 0x36c08781070ff6) (w 0x3c4182885d00d2 0x2d7c53281cd10d6 0xa1c0d486dd05ce 0x199c3ea87190416))) (q (q (w 0x1cf444281a70ca2 0xc42a800110b2 0x109443b4003834a 0x69c27884170b22) (w 0x27cc0e6886b0356 0x221432886670f92 0xc00088590e7a 0x218435d88808007)) (q (w 0x217443b8a1d10e6 0x299400186630cbe 0x6a40d386670faa 0x1ec32881cd10d6) (w 0x442c873d110a 0x1c840e6886b0992 0xe20085708003 0x2cca03dc46f04b1)))) (q (q (q (w 0x196c4d241a5864a 0x6a63318a68834f 0x2fb20d5c0151651 0xc8457b41cd8caa) (w 0x6160c2839e845b 0x1f0a12cc1791671 0xa5c05742eb8cae 0xb3e19282ce815f)) (q (w 0x15721cfcb2b1799 0x22521e1c55908a6 0x197416744018ca2 0xe7e192839e859f) (w 0x11be45280711219 0x2da22acc0c51585 0x195c2be455d8392 0x2bca2b8c56f037a))) (q (q (w 0x28ba06cc00101b2 0x98419d80bf008e 0xc1410582e705c6 0x299438c86dd147e) (w 0x166e00081e3058e 0x166c105823b05c5 0x78c16387190dba 0x9b44dc820a8b37)) (q (w 0x9b634e81e316c2 0x8c02380bf0da1 0x258c173857d060a 0x1c4438789dd0f32) (w 0xbec1ff82c70cae 0x40f181bd0ade 0x1b744d1859a808f 0x166e17d83ff058e))))) (q (q (q (q (w 0x15ec00f84630819 0x8342cd879f0afa 0x195c391875b008e 0xb1c136856f03c6) (w 0x434e85c1037a 0x19f4262876c8d7b 0x1dac3ac840c898b 0x1d7236fc4630cfb)) (q (w 0x8f435e86df098a 0x1e7c2be857b08c6 0xbec1ff86570b36 0x82c34e85c1176a) (w 0x78c2c8820d0086 0x1ef2262c0010ade 0x70c17340038006 0x794032820c8b37))) (q (q (w 0x1c862b9864a8dbf 0x15f239ec3251395 0x1d6e32b82e717fa 0x1d7619d833d0601) (w 0x9843b6ca3d0b1d 0x24d45bb426184c6 0xa26076828884c7 0x4c00680170f81)) (q (w 0x1e6417547739016 0x16c02f84ec85d7 0x13c02984ec8f87 0x20564c686668ff7) (w 0x15ec23185d5138d 0x2b0241ac0010afa 0xc1a42ac65f084a 0x2f72080c3a30202)))) (q (q (q (w 0x14fc34f48598826 0x64c0af485d8cf2 0x14fc2a189c690c3 0x1d441e2453f8002) (w 0x404c486b8fce 0x21be0008aae8133 0x2b52439c00115b5 0x43eb48778002)) (q (w 0x50600081408faf 0x12363c0010d8d 0x436640058002 0x1b4600086d08d9b) (w 0x1c92391c0010e45 0x438f47258002 0x1b2e00086ca8e3f 0x88a38dc0010e35))) (q (q (w 0x44e342238002 0xa8e00082a290f7 0xa9a440c00116ad 0x44ff42a78002) (w 0x22260008be0910b 0x309a000c0010f9d 0x13dc44b47cf8732 0x236e0718778912b)) (q (w 0x229c27d85211131 0x229c2978818931b 0x1f3c4d1c36106be 0xd8450b49a58e92) (w 0x226c2978657114e 0x34406d8be91032 0x225c26489a512ce 0x1bec17249b989ee))))))) (q (q (q (q (q (q (w 0x1f3c3a3897313f6 0x14f41cc89b91346 0x296237dc9a513ba 0x1a8c31089fb02f2) (w 0x255a4d1c3990a7a 0x257406d84fb1206 0x240e4d183990a7a 0x2696278848714dd)) (q (w 0x88c0db85b90df5 0x55c095826f0dee 0x35406d811702aa 0x17040bc853d0732) (w 0x88e36887228257 0xf1c3a386ff0255 0x19ec1f886a502f2 0x268c1cc853d0d46))) (q (q (w 0x27ec0bc8a971206 0xe6429e86a30c42 0x24540de88968257 0x1bee5d287f48def) (w 0x4ae0bc83990256 0x5e62b785ef0499 0x1ae03586c70dc1 0x71e0e386d10e11)) (q (w 0x7ae38f870d03d5 0x5c00680130f71 0x2e2434e46e19252 0xe843548a3e8e13) (w 0x13ba386c1e70bf2 0x240e2678663020e 0x11024d1c1bd05cd 0x103c234802908ce)))) (q (q (q (w 0x271e2ed887a9373 0xb8c1728021038d 0x1a7c23a8612838f 0x1edc3e489730be6) (w 0xa422049ff8fa2 0x28be01986e0944b 0x28f616380fd0605 0x295e1ec83d31081)) (q (w 0x29a62e385cd0d31 0x299418180f116f5 0x194416386670faa 0xeb42ad8b86952f) (w 0x234a557c45908aa 0x13d45c88aaf152e 0x1b8452b894d071a 0x13d622c844f08aa))) (q (q (w 0x1f244b98be3170d 0x2a5e328838d0cce 0x259c345836d1059 0x19cc5a087ed0a46) (w 0x246c1c683ad109a 0x1f545328a3c955f 0x246c55788d30cce 0x13d4328838d152e)) (q (w 0x29a44a88a57129a 0x288227ac3d9079a 0xbcc32484d70432 0x246a510c22b05f2) (w 0xc442788a3d89f2 0x10a42ca821500be 0x172c2e4863d0c92 0x192c2648a3c8623))))) (q (q (q (q (w 0x28f254bc5cb0b9a 0x25341888a970cbe 0x394076874514ae 0x22ec1e983cd1442) (w 0x1ce4107431189ea 0x13d60f18a3e87a7 0x25aa510c1e314fd 0x29fe4b98a578ce6)) (q (w 0x15ac54bc4fb0dc1 0x25744a485350c3a 0xf641eb838d14ae 0x24fc227845508b2) (w 0x2bf432688150622 0xf341ec85c70b9a 0x27f62f789fc955f 0xc4449f838d050e))) (q (q (w 0x2b062a088768623 0x2ba2561c6a112ba 0x253453489510622 0xc461ec83cd155e) (w 0xc441e6c5ad1269 0x1a62188caaf129a 0x19444a888bb06fa 0x2abe2e385cd0c9a)) (q (w 0x234a56ac4350421 0x2b6e0ed81e3062e 0x1612579c3a314ad 0x2c4e0da8af78822) (w 0x22842e585c70416 0x2b6c3318a3c963f 0x234c11581d505a2 0xb9a594c8a103c6)))) (q (q (q (w 0x534162882d01b6 0x434331813915b6 0x199c3ea86dd147a 0x74c01888bb0ca2) (w 0x16b44a68b29006a 0x234c18a8459046a 0x16140ed88a103c6 0x172c2e382070822)) (q (w 0x2c4c10841399142 0x171c1438b1f0272 0x228449a83110b96 0x4e61f583e907ca) (w 0x25440a6c6b3152d 0x115422786670c9a 0x16b44a6420788b2 0x4e438a87d1040e))) (q (q (w 0x1d9c2c94139926a 0x1a7c2498aea840f 0x171c57b43eb8c2e 0x1b345dc47678b96) (w 0x79406b862d0936 0x82c17082e30c2e 0x1c6436e89730f6e 0x199c3ea87c90fa2)) (q (w 0x754290801b0dc2 0xdf41a7882d1176 0x113c1158a690702 0x24042de845908aa) (w 0x17bc0da8aaf1142 0x1a7c2b0861681af 0x1f243e889730f6e 0xfaa2b0c6730bde)))))) (q (q (q (q (w 0x1f243e889730f6e 0x2524557819d0cce 0xfae4a88673129a 0xfac37085610ccd) (w 0x1d9c2f780d712a2 0x113c143894d155e 0x8ac160845908aa 0x24d42d489490462)) (q (w 0x176443d40d78272 0x24d42d680d68273 0xfae100831681af 0x22022b0c1e3041d) (w 0xaf42dd4aeb81aa 0x22842c380691016 0x2b6a2ddc0d70aea 0x234a56dc66305a2))) (q (q (w 0x6f445d8adb0ac2 0x16ea57bc211041e 0x10d457b45bb8cca 0x228418882870b76) (w 0x113c22a84591722 0x22ea21ac0d70c9e 0x84446981bd0642 0x199c3ea87190ac2)) (q (w 0x193c45082870b76 0x1c8a21ac43501ae 0x11c136824306b2 0x1e644f982e30af6) (w 0x82c388870f13ba 0xb1c4a88657037a 0x234c53488bb03c6 0xfa419483dd065e)))) (w 0x35c2b785bd050e 0x479142 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,419247152002633912475140212974032112369668),(1,1022661787384852826866206785586),(2,1769950938648330244),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,7674638256168252850309),(25,1026920227353051177),(32,633901773785977887723682726069),(35,75264303110021754402439271),(36,178126320082948),(53,19948751844240868136501252),(61,138554573168781),(76,389300641935207681905832873525591345864708),(78,846777897163571333),(80,38884340957047103400135936313234882695),(86,8412562077158187901096),(87,4612208498110932295712),(96,76171587928187214358814888),(99,8191075032088595030158),(100,107599010154200109897498660),(103,1108007568553713826),(105,4612208471722452025376),(107,8670839006689625956452),(108,1823994134915096582),(128,1396163716931960863),(149,436884902009806879),(156,20771479616327491572077834781940203566),(158,72845455265533977341075596),(160,2150190453584585897409895756611588),(166,77682818944639203664207993),(176,67102393593621030745907350),(182,14020088513050473963580),(188,4169428086951623770150),(193,12986944728737794727953),(194,37783433390982034291671069),(200,9445872508951535780027),(208,14429888645),(209,1391642524783001622),(210,1121500773102297223),(211,9187491976835109216406),(212,118210789040263),(213,101167217836179),(223,16913490106),(226,10773132750418941878276),(227,419247151880939454853230208444748456411142),(230,208915598319645),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(240,1396183508611162150),(245,262460819745340580137078677510),(246,1878069771338817572),(254,819750800968704134),(255,1035927981531660455),(256,1035923583082487942),(259,108207052178234428816678950),(260,1134993975838253151),(265,2941237),(273,262463237744553761983627837444),(278,633898146528692003997742284960),(290,126034501461787381667758092),(294,4058747620860099018790),(295,623979815286658158755778363540),(300,495449289687171103),(304,108210298300736012535848998),(305,1026940575633997924),(307,1396146124410445839),(309,1441187618577842208),(312,128452426897000134244352014),(315,767597181227887886603898994726),(316,1711436586065731685),(319,1333157302144147492),(321,8633945523490613641361),(324,896315842521899142),(325,74357129229057802106028178),(328,1108003719927685279),(337,277330607695589446404865884176),(339,1787965339640979460),(359,616563055420211393316076634262),(365,41543425797404741679896662700199133318),(368,1387141674136010772),(372,1724940787072729168),(373,126041880375618785197236244),(383,1616826354777767958),(388,37783101291036414134501407),(392,129205569839281),(394,855785096552431766),(398,828761848849604741),(420,981889732597473426),(442,8633927506343123763357),(443,9335106447525834768546),(447,9335106449725394895010),(449,8449437548707872874653),(450,13208377720165559099433),(457,1441187618913443871),(463,616563056637840618469367021703),(468,8633945526239057166495),(471,13134644792563942072388),(481,123160269340830),(486,16712032356),(489,1400645875143065608),(501,4990042272347147856988088349032582),(504,210013231210558),(508,80273342496835),(510,196828688343107),(511,1491011),(512,544968543952085012),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(518,178125984538628),(526,1468220762757849094),(534,999917328669073543),(537,1035950524204638342),(538,71031513142801417043238998),(545,70728949664524332602507421),(547,15053020595190753755202),(549,923326993851793540),(552,932334193106534532),(555,986377388634980484),(557,119860593524899),(559,8523395679379461947524),(562,15385070990219155111948),(564,14094540948),(565,131957302001836),(566,7674566192526900969608),(567,9150242661430939549736),(569,1612345298024800335),(572,37783101291044111387123753),(576,123314603042287727034376258),(592,1896106156053831718),(602,114852565098911132782436397),(610,59488956659663841706005026728650768388),(611,262470492332655769768214151186),(630,122060220711062),(633,123709488226454),(634,11437445230550093045801),(643,15385134048311459332122),(645,1468220762757849127),(648,5132058759699407531524040141357188),(659,15369142419),(671,262472003526792244406432153644),(684,1108003719121903763),(686,9334921796642577686697),(688,10920936392637465042952),(694,1004416529646256264),(696,13134545706772720951337),(697,15436906723),(705,77380587629359778128920757),(717,93091568209844249846513669),(737,1603345246199783460),(751,99515802632220),(752,1441187618913443888),(755,981897982156210240),(756,1135039063399170237),(757,1135037413527748780),(765,15053047628335000698926),(769,131957436235950),(770,13577312605488041033805),(771,131407076245678),(773,58337607596435821894566047),(786,1387154319325175837),(794,15643388477438490722354),(801,1130538760830238870),(816,8523251547150365376678),(830,32039854985043497856811012),(833,138555311210682),(838,208915598770236),(840,1396149973036711967),(841,1139547611432755383),(846,13208364209366676987945),(852,170982246301758),(862,886396201694690895436865437737),(864,1157563659343888481),(867,1751936540138848260),(868,170427993604127),(869,1751958533056086060),(870,1787965337157812228),(871,9445602263833815408807),(872,1823994134176776196),(873,1720506457483100222),(874,99516138307731),(875,15385147571202888736788),(876,1697892797337960480),(877,3514653),(878,3547445),(879,1333122117302255623),(880,1008926177124515936),(881,3318029),(883,309521886338974364513270726688),(884,14942340134597927993410),(885,11806425149670160670752),(888,1265537886321950728),(889,3514649),(890,3547417),(891,8412679160296561352741),(892,202317723689008),(893,1724914395572043808),(894,3547421),(895,3383583),(896,3514655),(897,3547423),(899,3252517),(900,13909340484167639949353),(901,1121531562246545592),(902,549495783079452719),(905,136903559872598),(906,3481897),(908,3547433),(909,1769972931565568044),(910,14499618272979467206722),(911,1783483730447679532),(912,9224480048822248685746),(913,1819512527466643500),(914,1842030525603495980),(915,14942340130748496445506),(916,15385134060406556999730),(919,72845455256526777146785932),(920,3121461),(923,14056905428455328612372),(924,2548009),(926,140754199961781),(929,272377942098623948079652716566),(930,129202415255684),(935,3023129),(936,3547457),(937,3187015),(939,1616859344019447902),(940,3252549),(941,30528992813381748808515604),(942,1396149423549374502),(943,3252551),(945,3252569),(946,3318087),(947,15772459172),(948,15532708012996233412658),(949,14610298737421724516418),(950,108210298332287599078989862),(951,1860038327513047062),(952,3318105),(953,981897982155816976),(955,80273342496875),(956,756685010740740136),(957,2810177),(958,1396151622304178198),(960,1026900988382969956),(961,864771401797632064),(962,1134987379439861884),(963,12950091770787864870978),(964,1080944183911415920),(967,3514721),(968,963850593599782998),(970,819735405523927094),(972,3416421),(973,3449189),(974,3481957),(976,2941225),(978,3449191),(979,3481959),(981,887312492833161380),(982,1035908187637710950),(983,12064648055249806393410),(986,37783101282017120117661728),(987,3481969),(988,1008886589873487968),(989,7932901679850289528979),(990,15237560107816880586802),(991,810728206269186100),(992,657604719426961424),(993,122060220457095),(994,15385039458423552778281),(995,1134992872366907445),(998,3121529),(999,175926223011871),(1003,419247152002633912475140212974033521770502),(1004,68915560935102388437680265),(1006,1126035161940942995),(1007,1117012568181407864),(1012,1860038327513047078),(1013,4612194980714644938793),(1017,1080983771162443888),(1021,122060220211335),(1022,968373436358566035),(1024,1950092727203282966),(1034,25703686260),(1040,20871848052),(1041,9150454357554480742416),(1050,3969690555134197860613838579173094094444806180),(1055,11437445232199360462895),(1056,140754200355000),(1057,711649014467035166),(1066,127008694296791),(1068,114362498031749),(1070,210014103625815),(1072,68010268423848631332905102),(1074,1724947384947867756),(1076,4612194980716456894495),(1077,1715907196317302832),(1079,2150128559605231334346751075393563),(1081,20771479608898944531284343423091736617),(1083,33551491928950896100589612),(1085,262470492037476332793191841836),(1088,342311506240749574),(1090,421967749342159459622661963987299036446724),(1092,262470492037476332793527459884),(1098,117659019255848),(1111,210014908588079),(1122,13577312605486631624745),(1123,4464634519132775612448),(1133,6198813155830516449320),(1134,1080990366486618164),(1145,6789217068525546537093),(1147,138553766912117),(1149,4169450602747180384273),(1150,1108007568822427798),(1151,633901773785923822537653264552),(1153,122060220588179),(1154,1612350795918647366),(1156,9445818463005818880111),(1158,1116972980930379896),(1160,968380035039142047),(1196,1139547611432755384),(1197,9076653869361651949718),(1198,210015110283326),(1199,1720443783440949279),(1200,1607847196761096240),(1201,3383607),(1202,1720443783642275871),(1203,3416445),(1204,3456759802112509794809503356636015011421011972),(1205,1720442135448969278),(1206,1396183508611162134),(1207,14094708639879789994006),(1208,1396149973036736534),(1209,3383679),(1210,3137917),(1211,4612208483817281257503),(1212,14094073989),(1213,14094344325),(1214,3121521),(1215,37783101291024319976439840),(1216,37783433390990833404969040),(1217,11363716799950764785693),(1218,9150310206077084893214),(1219,1157562001754161216),(1220,9297884160865784561694),(1221,1612349146651205702),(1222,92367299223592),(1223,3121473),(1224,11806208974137992675345),(1225,115461875736723),(1226,14610298741271156064322),(1227,2548021),(1228,227057339318366),(1229,2629941),(1230,7932955736791659724950),(1231,127008023134358),(1232,210015110414430),(1233,93091568209844249846685716),(1234,74357203052065644621316246),(1235,122060220391559),(1236,1720442134173589559),(1237,1720443783441031223),(1238,1396146124611698710),(1239,1855518784765689888),(1240,4612077867332318527519),(1241,1616860993890975852),(1242,2629943),(1243,1112492474403037332),(1244,115462479855749),(1245,11363739315200122454036),(1246,210014103650355),(1247,3023207),(1248,435807185773826451725500874887),(1249,1396149973036482579),(1250,210014103388211),(1251,20771398479259925572409333558976823340),(1252,140754200223928),(1253,140754199969975),(1254,846777897163399315),(1255,103366442524819),(1256,77380144655278989490192553),(1257,968383332164452484),(1258,170428463505427),(1259,9150553421901131186296),(1260,1720437186975481918),(1261,1053947328648847525),(1262,3416373),(1263,1108003719927292039),(1264,1400679964164767782),(1265,7010591510958125162646),(1266,3137857),(1267,4058707070319363227680),(1268,279804976653788186213557207060),(1269,4612208498113482891344),(1270,1860048775423967294),(1271,869298094457921700),(1272,1013428126947205270),(1273,3383655),(1274,2941285),(1275,1026918033095172228),(1276,950360688727212182),(1277,210013029646387),(1278,4612194981816908103728),(1279,1697924137312157775),(1280,578539513939231818018371331403833229983785),(1281,7932928714643804045462),(1282,10773389459995748507652),(1283,563017027187785757),(1284,68723033915421),(1285,68723168157725),(1286,13208332681418425950249),(1287,37783433390961692521037844),(1288,4612208471722317766688),(1289,35061247115800046077214740),(1290,1108009767845642418),(1291,208915598835772),(1292,1711436585663037500),(1293,579423948211471653439678988439),(1294,1396151622304153638),(1295,2398324455052759318560),(1296,11437445230550092947487),(1297,2531625),(1298,936857587298771077),(1299,1153045214564835488),(1300,1441205211434975263),(1301,3137847),(1302,4501428926438655279142),(1303,564568365803740094410720460841),(1304,1337629569381580838),(1305,13208332683067693391913),(1306,1878069772278464572),(1307,11363716799950899028004),(1308,15385147574505182167100),(1309,1121496924677243028),(1310,15772336249),(1311,1396149973036736550),(1312,7932955736241568268438),(1313,549703412597448901392638066830),(1314,4990052176471925049839250591367316),(1315,210023566000190),(1316,10920927384338698674214),(1317,9334881264245931221125),(1318,208915598835820),(1319,1396151622304178214),(1320,1153045213557817503),(1321,8855464076159572877366),(1322,1108003719926571031),(1323,1720443784716410942),(1324,287221736446443471758726266900),(1325,14130755463394307489842),(1326,1720435537305067551),(1327,1612380482732572742),(1328,14020088513050675093573),(1329,846777897297813668),(1330,3547447),(1331,1950092727203282982),(1332,140754468823228),(1333,13134635787014290317380),(1334,8633945525140149616802),(1335,123160269275294),(1336,89464680070542517336350758),(1337,287233222680611878381157646344),(1338,1121499673590669445),(1339,828761849185280148),(1340,4612194984565821653040),(1341,1121499673590669476),(1342,1121500773102297238),(1343,1860055373164896318),(1344,1139547611433017528),(1345,1400637077774827528),(1346,963849490866184201),(1347,68727597858876),(1348,9187442420738211446838),(1349,62870636653085369849487502),(1350,1711436585662644275),(1351,1927609364018274324),(1352,63475173286816934754680979),(1353,7748434239113395355795),(1354,936862535100989575),(1355,1008926177124515961),(1356,14020088513050675388517),(1357,135254830145686),(1358,1711471770639220852),(1359,14430011540),(1360,1441220604597764125),(1361,1720443782971269151),(1362,1711436585461653564),(1363,1914091970952470598),(1364,5192876272810894574414864539975825),(1365,62870636662092569238446216),(1366,1720442135448969310),(1367,1153050710176112757),(1368,4612194985664729186352),(1369,614087781132905173920030982280),(1370,3137895),(1371,117658348609669),(1372,1121520016703365304),(1373,3121509),(1374,13171538285660035973180),(1375,9076811512392852299974),(1376,274853822066433181593125617695),(1377,63473172402018691619650015179443634207),(1378,118210789040275),(1379,9150553435095270719608),(1380,1400688210098970655),(1381,869298644079460476),(1382,4612194981816908087334),(1383,9076667383459068944534),(1384,9076694401758298259591),(1385,9150589481488032718968),(1386,4464634509785517293576),(1387,34156213174254881468710950),(1388,569516195697485668369336287366),(1389,4766898628505800920918066112831527),(1390,4612194981816907989030),(1391,9335169512214403211384),(1392,37783433323428588294578205),(1393,810740302977540228),(1394,1657386792527913008),(1395,1612356293946564678),(1396,16712032368),(1397,342311508388257798),(1398,5192893616363044919269152202686623),(1399,9445746393866908729503),(1400,9445818456958974943392),(1401,14093875484396838379551),(1402,633896029395852146902847185041),(1404,8523251547150365376687),(1405,846777897163235461),(1406,9445858995404277252220),(1407,15975731611937276313636),(1408,1720442134173540383),(1409,4612208498113818263600),(1410,1139547611433148600),(1411,9445602261633180622909),(1412,77380144655275690485457056),(1413,1441187618913255455),(1414,8301827554674377605256),(1415,67102393539577835217404049),(1416,19647332235249081641074710),(1418,9298023808193663434908),(1419,8449437547608159715461),(1420,9076626847213997645974),(1421,1612349146651205670),(1422,8523251547150365401238),(1424,828762946816958503),(1425,1612345298226036774),(1426,8855301943827497287845),(1427,8781650092015765151889),(1429,1121520015226888373),(1430,9298239956233342033961),(1431,6494006103054195196039),(1432,5192876282482411811793592086970527),(1434,1720497661390233703),(1435,208915598835819),(1437,114362363740231),(1438,9297978754048064987190),(1439,9298194926832661831741),(1440,1720443782971244575),(1441,125355601207437),(1442,1616818657256849416),(1443,115758115495227372037423126),(1444,1711436585662636061),(1445,74960485212607560323203220),(1446,9076766473646994022559),(1447,208915598811237),(1448,68915560935102388437680260),(1449,1720545485649223727),(1450,127008492937426),(1452,869298094457921684),(1453,1612345296145506342),(1454,9298127387684947132540),(1458,1139516820879220884),(1459,13134604257418516668484),(1460,1139516820879220900),(1461,25636462686),(1462,210013029646395),(1463,52896666541324006669254792),(1464,108312969494662),(1465,6752265023136403062824),(1466,10920657160112907026437),(1468,1333121018260430853),(1469,15503909014),(1470,7932969250889076744342),(1471,9297974246605583335548),(1472,74356870862035935812698271),(1473,118207567093831),(1474,210014103388219),(1475,15503966423),(1477,72845418376549429549342860),(1478,70730204196258027511496836),(1479,135254360244374),(1480,981902380337037398),(1481,77378373745326066475860143),(1482,77378373745326066475860127),(1483,614081130122138649675026276472),(1484,19647332181198188725927944),(1485,74961592138865116760277112),(1486,118211594346631),(1487,122060219670551),(1488,114362968227976),(1489,4612235513113841639501),(1491,237502699651134),(1492,9150553435095270621214),(1493,815243901531111464),(1494,74961333834901890245099640),(1495,8892384591956164354210),(1496,1396148323769270294),(1497,103366442524835),(1498,13208332683068297371689),(1499,563003283426557983),(1501,1035923583082487959),(1502,4501514520123564343376),(1503,77379554359467531004412063),(1504,1153058410314866869),(1505,609134207218054320003948789918),(1506,4612208471721982033949),(1507,1035925232349929606),(1508,569509848836932696514374058118),(1509,197370525368382),(1511,13134604257418516668452),(1512,3088695),(1513,1008928925903593630),(1514,4612194980714980483113),(1515,11806479192865823432736),(1516,7268863942938726662278),(1517,11806208971389683367967),(1519,4464634542774893166660),(1522,1396180210076278806),(1523,1053966022494265479),(1524,15369650324),(1525,131955221045360),(1527,9445746397715132317841),(1528,13909367504665691324452),(1529,1040449725517054102),(1530,27918278772),(1531,14020088513050674896941),(1533,136904097587350),(1534,2924853),(1535,1108003719927685270),(1536,1396149973036736543),(1537,1720443784515035223),(1539,170427993727007),(1540,1108007568553951367),(1541,136904097587335),(1542,232751467765222564116929134614),(1543,9076766473646993891463),(1544,1616828004045307942),(1545,11363757332347545362452),(1546,15369691284),(1547,4464634543874539012166),(1548,138003609215111),(1549,115466288269738199998799927),(1551,1441187619047702557),(1552,1441220604597878813),(1553,123709487833223),(1554,11363716799950899027988),(1556,27649843316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8c1cd82430d79 0x258c4ee82c709ea 0x1e642bd870f13e6 0x9b62b781bd0e22) (w 0x27221eec6ad14d1 0x25442e889490d6e 0xc621eec34f07ba 0xb142ddc3171776)) (q (w 0x9b446983dd05c6 0x1c444ee87990af6 0x15bc2c383110462 0x115422c8b910cb6) (w 0x10d44a68047089e 0xf7606b88a1037a 0x1b842e8853d14f1 0x252435686b912a2))) (q (q (w 0x1a440582bd1392 0x234c18a810d109a 0x84410581db03c6 0xc4414381bd07ba) (w 0x11645c888a101ae 0x2534023844f08aa 0x2b6c46943dd886a 0x2b744a84adb83c6)) (q (w 0x2bde35b86ad1292 0x11645c88adb1392 0xf72589c44f08aa 0xa1c58988bb0cae) (w 0x11c06b88a10622 0xfaa1eec435129a 0xfae32e81a505a2 0x8c44a88acb14d1)))) (q (q (q (w 0x10d456e8ae8886b 0xfac46981e315ee 0x228411883110b0e 0xf72188c0d7050e) (w 0x2bde4a6843589f2 0x14e453c43118622 0x1ae44a486e10ba2 0x116422a844f0d6e)) (q (w 0x256433789511627 0xa1c21a894d0cba 0x82a1eec0d707ba 0x234c0f1843584da) (w 0x22ec32b81bd07ba 0x228406b82870622 0x35c0238af681af 0x25cc4de82e4808f))) (q (q (w 0x199c3ea87c90dba 0xe0445d882d01b6 0x2abc34c834f1596 0x25442e382310b9a) (w 0x113c22c8455029a 0xae44a489510bde 0x11540a640d7808e 0x1b320a6c44f08b2)) (q (w 0x163c2c6876b0096 0x20403e85030932 0x4fc30b86310596 0x27cc3db82e50286) (w 0x1f243e886dd0dfa 0x36c0bd86670faa 0x2b2c1c088bb105a 0x8c42e68699069e))))) (q (q (q (q (w 0x254448085c70b7a 0xa1c06b814d155e 0x116422a82b70ee6 0x25244a885ef089e) (w 0x253203ec0470572 0x1f6023807d0b72 0x1744040c5b11269 0x35e3e887b715ca)) (q (w 0x173426486630c95 0x199a0a6c2d10b96 0x16e44a6864d01ae 0xa1c02382b91292) (w 0x21643a2404780fa 0xb040fe84bb020e 0x16542d2859f00b6 0x24a45bd84250cbe))) (q (q (w 0x8ac27c84fb1722 0x115422782310b92 0x24fa03ec5cb08b2 0x253402380d78b42) (w 0x11e023893f00fa 0xb062908a4d12a1 0x165442681db0d91 0x172c2e4865f0aa2)) (q (w 0xf7607888008623 0x113e4ae864d1029 0x168c03ec07d1299 0x11542ce82be88ab) (w 0x11c118822b00fa 0x17402c8a4280fb 0x59c0c7813688ab 0x3c02e805908aa)))) (q (q (q (w 0x8c411a83b508b2 0x25cc4fd830080bb 0xc063ea87c914ca 0xd7c4a885291059) (w 0x13ba1dac8bb06c2 0x295c57e445593f2 0x202c15d89490d8a 0x171c2e68929031a)) (q (w 0x24fc332804711d2 0x20fc43d418d80fa 0x19e4230824308e6 0x185c5c2862d0c52) (w 0x16f42f7896b15ca 0x1f449f82871202 0xe544b989f312c6 0x202a22cc04711d2))) (q (q (w 0x11644a482bb030e 0xe5424cc5e10792 0x1d4402388e9050e 0x140e3e887b70faa) (w 0x8fe11f82430af5 0x1c92294c10d0629 0xf122cec35106ba 0x195c21a45bd9336)) (q (w 0x50221ac1e3037a 0x2872165c2c90596 0x1f5453281e316b6 0xce237ec7c913e6) (w 0x62c1e4474585a2 0x1dce32786668ed7 0x1c1e0e287070e3d 0x8ac15f860915d1)))))) (q (q (q (q (q (w 0x20062dc80470462 0xe54426852911a5 0x2522294c38d0732 0xa1c4f385ef0b6e) (w 0x23a41ca807d127e 0x1544494818b008e 0x20fe02388e90a6a 0xb0a281c5030f91)) (q (w 0xbd42d5828900ba 0x193c27688bb126a 0x18f428186670ca2 0x8ac10c883f1536) (w 0x253417d823110fe 0x24d202ec0471002 0x1bf433385a90c9e 0x253403e893f082e))) (q (q (w 0xafc45088e91002 0xb0e11880470456 0x13b2281c63d05e1 0x28b2161c05d0586) (w 0xc0433386270c42 0x22840f182c30a6a 0xe5403e893f00ba 0x11c4748801129a)) (q (w 0x158409083c880bb 0x1cfc4b187150e8e 0x2542161c1e3060e 0x19342b0c9290a42) (w 0x126241fc66709f6 0x1f243e887510f6e 0xb0c450883f0faa 0x24fc143805d01e2)))) (q (q (q (w 0x20044a6839500fa 0xc0202ec04711d2 0x15ac450853503c6 0x202c30d861d0576) (w 0x5a40bb89291292 0x17841e48a2908b2 0x1f243e887510f6e 0x1f449f82870faa)) (q (w 0x5de02388e9072a 0x78c4a485ab1141 0x258c4b98a1d1836 0x20b40b783c90e8e) (w 0x193c4a889350a5e 0x5dc33386270c9a 0xe5403e893f050e 0x11c4748801129a))) (q (q (w 0x17410d833682ef 0x200417d8177109a 0x62c494405d808e 0xafc30e861b15de) (w 0xf240b482310456 0x1d4402388e9050e 0x5cc42641778faa 0x23a414383c902ee)) (q (w 0x5de02387d50ea2 0x21340868745063d 0x5dc1c683990a52 0x198c02388e91002) (w 0x6320bbc05d11a6 0x20044a682d1076a 0x6361a7804711d2 0xc6c18b810d076d))))) (q (q (q (q (w 0x14a41e483c5031a 0x1d444b981770436 0x8d411887d50f92 0x198c02388e9050e) (w 0x22ea023c05d11a6 0x199a0bbc651029a 0x1744698177008e 0x2532023c801129a)) (q (w 0x11c48d880109f2 0x7fa02ec215008f 0x132402e8201173a 0x1f411884f91236) (w 0x17c0d44047808e 0x303a02ec20103fe 0x20044a6407d80be 0x1e8458d4047808e))) (q (q (w 0x27d435e41779492 0xdac1ac81bd179e 0x63632a85d10fd6 0xb9418180bf038d) (w 0x5b40f482c709ea 0x19541b08a4f096a 0x1fd436e8a650ce6 0xe5452b87ed12ce)) (q (w 0x27cc1c28ae8817f 0x22840de82e30e5a 0x24d432b82c70b72 0x256432e88d30b5a) (w 0xd3c45d8841127e 0x71e3568a6906fa 0x1e945e782050b1d 0x1fbc45081ff8f32)))) (q (q (q (w 0x2c4c60185b90fda 0x17bc2e8856f0ca6 0x2802102c6b71292 0x1f843f189f30f36) (w 0x295a10ac56f0fb6 0x25cc1f6821b871a 0x20b43cb880b032e 0x7341a78bcf11f6)) (q (w 0x85445d816d037a 0x8142dc88a10066 0x252433985d10bde 0x168449f866f0d6e) (w 0x25443298575008e 0x16e44504205838e 0x86e4b9821a8577 0x816102870b1251))) (q (q (w 0x1fbc3d2869d0575 0x14e457485ef155a 0x19744698659127e 0x814339865b1236) (w 0x213215fc1c712a2 0x2b34184834f177e 0x78c15d42c3808e 0xafc4948ae90586)) (q (w 0x196c49f88d31236 0x81432c86690cba 0xc120e3c1c712a2 0x8160f1859314aa) (w 0x28b20e3c1c70799 0xfb4391838d0dd2 0x25aa15fc34f06b2 0x1fc40b68615077a))))))) (q (q (q (q (q (q (w 0x27cc3d389670f62 0x19cc2f785d10f46 0x115429a89e68587 0x234c0ed810d0a52) (w 0x22ec426843502ee 0x24d40c5803304b2 0xfac45d430189b2 0x14bc1c443b591a6)) (q (w 0xa6c2f783008713 0x2ba40e388e90576 0x196c2d0893f0b5a 0x21ea180c4f71236) (w 0xe121dbc5d50ba6 0xf2c469874713e6 0x29a4540834f0cba 0x23a4574829b0d56))) (q (q (w 0xaec1808929038e 0xe141c683b4877b 0x254416189fd0f6a 0x80c118893f077a) (w 0x71c4748ae90536 0xefc0b643b58576 0xed42f789fd042a 0xd3c1e243b5927e)) (q (w 0x1ea44a880410ea2 0x10d41c289fd1176 0x197449f88d3072a 0xa6c30486590cd2) (w 0xaec0e388e915d2 0x16841da43bd926a 0x254432985d10ce6 0xa6c49a83bd1502)))) (q (q (q (w 0xaec0e388e915d2 0x71e2d683011252 0xaee0de85d103d9 0xb8a180c32511a5) (w 0x29a21dac1bd0cae 0xe144a887a915fe 0x234c163866d031a 0xccc45081bd0652)) (q (w 0x71c19788bb0cae 0x295a06bcae901ae 0x35c1e643bd9456 0x8ac198838881af) (w 0x19b453480d7046a 0x2bac3e24235838e 0x174c19288bb13d2 0x163c30a88d30096))) (q (q (w 0x15bc2f78385120a 0x27cc3db85a1127e 0xf2c3a387490e9a 0x19b4534834f0316) (w 0x8d4450829b038e 0x8d657480d711d2 0xf3411a85211251 0x234c05f88ba846b)) (q (w 0x168c1958331127e 0x23a457481c71202 0xe2611a895101ae 0x22ea1f5c86b02d9) (w 0xb0c5ea83850602 0x35c4748ae9038e 0xe24450823512a2 0xf1206bc5a1127e))))) (q (q (q (q (w 0xf320e3ca5713ca 0x6f406440d781ae 0x2132064c6550ade 0x3f407a891b13e2) (w 0x13ec494423581e2 0xe2606b894d0603 0x752153c2a70e3d 0x13242c284d7006a)) (q (w 0x7562e585c70456 0x8ae30f84b90711 0x252402385c70b92 0x15f450285788713) (w 0x116616482e2879b 0x126629d85f70d3d 0x23a41c486bb0601 0xe264a480d7129a))) (q (q (w 0x35c34283bb0d81 0xd8429483c6896b 0x1740a688bb0672 0xce606b83bb0462) (w 0x132c16c81031525 0x15e6291882c8aeb 0x105c11a45ab82fa 0x78c1ca86fd060e)) (q (w 0x246c2d5833911a6 0x1f543a88a6509f2 0x24a42cf8667127e 0x25242db88a1096a) (w 0x35c4a6864d0712 0x11c2e385c90456 0x1abc18042359292 0x254406b894d1292)))) (q (q (q (w 0x171c2e4822b046a 0x2e12115c949008e 0x17cc30b4235871e 0xbb4294430188ea) (w 0x1d9c02e81d514ae 0x16642088be9127e 0xb02118c4c90462 0x259c11889350ba2)) (q (w 0x199c3e489730f96 0x8c606b894d0c9a 0xbb41c68adb0415 0x1d9c0ea8a57036a) (w 0x16642088be9127e 0x25cc3ea87190992 0x228432686670f92 0x234a19cc0d7129a))) (q (q (w 0x10945c3814d0622 0x2b9415d893f1176 0x299419c89350ba2 0x1f443db87cb0faa) (w 0x14844a8864d0cce 0x8ac49484f91236 0xc4606b894d1142 0x75417682ef07d9)) (q (w 0x10445f4838d0ece 0x174430689350d42 0x67433984c9008e 0xb04450829d1016) (w 0x25cc11888e90622 0x199c3e587c912ce 0x246c29089510c9a 0x2534115892909f2)))))) (q (q (q (q (q (w 0x35c4a684fb01ae 0x8c633a868683ab 0x24fa160c1e3060d 0x8ec43d42ef8b4a) (w 0xc463398aac8477 0x1f244b98aad05dd 0x19340ea86730cce 0x35c4a6822b0ac2)) (q (w 0xce640a831085df 0x3c418182c50c95 0x172c2e684c91536 0x185c11e86128713) (w 0x35c27d894c88eb 0x253427d82ee896b 0x62c5eb42ef81ae 0x253427d85608a53))) (q (q (w 0x175c343456181ae 0x25322d5c7cb12ce 0x24fa2e3c0d7147a 0xe2652b83890cbe) (w 0x14d40a688d3072a 0x17262b0822b05de 0xfb41a7816d0101 0xe341d1884d032a)) (q (w 0x1584339822b008e 0x75419687cb12ce 0x23a40a688d30712 0x1f2453289730b92) (w 0xbbc29a86670faa 0x253411585610c9a 0x11e2e3892901ae 0x1584040c64d0d15)))) (q (q (q (w 0x15e20a6c0d7129a 0x1f2c4b3814d06da 0x158432686730cce 0x22ec49480d7129a) (w 0xe3c3914047808e 0x12d402340d7872e 0x536573896a808f 0x163a0eac1db0b25)) (q (w 0x17bc556822b8c52 0xe2616c8a9085df 0x12d639381b90e45 0x11f623d847d1341) (w 0x83a2b0c0690421 0xe5435045798536 0x6f41af82e08b8f 0xd740e082e08b93))) (q (q (w 0xbbc59089d88b97 0xeac0d782368b9b 0x11c18c831b074e 0x17de00e8b748bc3) (w 0x842306c67b1601 0xe6c5b64613847a 0xb1c0db89688c37 0xa3438f461d837a)) (q (w 0xd6422c4659852a 0x1abc35888e088b3 0x19b623186188cd3 0x111a018c03115c5) (w 0xc5a223c4810cda 0xb82240c1b1035e 0xa336c1b706d2 0xc1418181e30d36))))) (q (q (q (q (w 0x1abe0f185928007 0x8da07fc0ff1385 0x11c0504237808e 0xea602383a88143) (w 0x29b21bac04706e9 0x11c57646bd808e 0x8b6023822c8d83 0x2bd23a2c04713b5)) (q (w 0x11c5984767808e 0xdfe023837e8f43 0x29121bbc04706ed 0x11c55447b5808e) (w 0x36023800c8f8b 0x4a141c0470505 0x11c00b4013808e 0x110e0238442802f))) (q (q (w 0x286a400c047175d 0x11c5c6480b808e 0x11e0238be6905b 0x1efa41fc6bb0459) (w 0x42418a484d801a 0x3400b879490d7 0x228600b878490ff 0x12bc2518047001a)) (q (w 0x5c00987ac9177 0x4c42648d3801a 0x5c3bc484d802e 0x4c45048e9801a) (w 0xd7439148a1801a 0xd9c40c435d86a2 0x1fde0c387f691f7 0x24060d881ad05e9)))) (q (q (q (w 0x160248dc56f0af9 0x4bc11b49298ba2 0x24fe0ca883c926b 0x25261d983b1046d) (w 0x3400b80130031 0x141e33a8506929b 0x21fa474c01311d1 0xe9c11b487f8026)) (q (w 0x24fe49f88ca92a3 0x5924b4c1f110d5 0xeac4a8499b871a 0x40c08487b892a3) (w 0x276e1d989e29387 0x5864a48161046d 0x24324f1c8af0789 0x624f8c1090206))) (q (q (w 0x17843da49f98206 0x93a2f0c2d114ee 0x5b2127c2f306ee 0x12dc3ef437792fa) (w 0x154c3ef497d8956 0x28162ff861e9403 0x270250dc0b9101d 0x29ac54c406d80da)) (q (w 0x28a653f87da9383 0x2e12516c2390c29 0x19ee33d82cd14b6 0x163a036c2af00d9) (w 0x4e2157c5f103ce 0xe5c4f141398bae 0x28f65e58b1a93c7 0x1012521c1b5179d)))))))) (q (q (q (q (q (q (q (w 0x4243c24a4595a2 0x7a41114a558206 0x296e05280b88447 0x272a534c39913b1) (w 0xa5c0f549cb8656 0x1312535c38f072e 0x6ec30e4a6d93e6 0x2a462d688cc8c3b)) (q (w 0x1e7c3cb871914d9 0xb1c2b781bd0af6 0xcbc1be88fe94db 0x1b3c2dd4a938d5a) (w 0x19b43eb46cf862e 0xcbc19488a88faf 0x94612880b69533 0xbba554c5b31179))) (q (q (w 0x25cc1774aaf8fea 0x278418242ef93e6 0x25424f0c6270c46 0x644400455d8aba) (w 0xaae1558aaa8323 0x209a555c9e513f5 0x25845e74acb82fa 0x29c439c8a3e92c3)) (q (w 0x27621c8c39103ba 0xd7239cc4f51456 0x6dc1714a71851e 0x2b6e0be89e885c7) (w 0x2a02555caab14b1 0x19345264ae38cb6 0x2b9e3288c24949b 0x199a574c65517ed)))) (q (q (q (w 0x195c2cd4aed8c9a 0x115633184548b37 0x4e2494c6531251 0x16fc1db41398b7e) (w 0x1ed648087b4876f 0x93a130c1e704c1 0xe6c33d424f9202 0x13160de84c48cf7)) (q (w 0x20d2223c3fb088d 0x63c03648358b86 0x9b632b826c80db 0x111a536c65714d9) (w 0x18c453344478df2 0x17bc4ec824d0fea 0x9fe38c827e849b 0x299e4f987150989))) (q (q (w 0x1e8c18384e30b21 0x153450044e38e76 0x252458781609403 0x12bc251800c82c3) (w 0x2bde0dd82e695eb 0xe12555caab078d 0x25aa17fc1e305fe 0x5c421496b8456)) (q (w 0xb840e1800095fb 0xbaa57fc6570b96 0x148449642eb93ba 0x146429588e89603) (w 0x2c4e194866e961f 0xc6a58fc4f71601 0xf22590c1b1035e 0x29c606b83c714e2))))) (q (q (q (q (w 0x2ca62a980a502c9 0x1464598c52b0fbd 0x9d613a82369667 0x24b2598c67f1661) (w 0xa5c06b4b3989ee 0xe5c1df8afe96af 0xd4c1b1872296b7 0xf1c5ab83ca86a7)) (q (w 0xd8c110835c86c7 0x38c3df422194e2 0x29c65328ba686c7 0x21324d1c6571345) (w 0x28fa5abc5190a56 0x1ffa0eec3a103ba 0x2ca5afc29b053e 0x1c942fd4b61813e))) (q (q (w 0x16f62de83b48bf7 0xfba06fc0df0b35 0x16122cdc2b9065a 0x8a41dc47ab8f56) (w 0x17dc4d14229844a 0x2f3c3cf87190dba 0xb1c32b81bd14da 0x160c54945f783c6)) (q (w 0x29b61be832f0cde 0x2812549c4f91149 0xdce1b9837f1002 0x2d8e28c852b0dc1) (w 0xbc2573c0db15cd 0x6b40d8837d065a 0x7e4217859496db 0x31407741f98c02)))) (q (q (q (w 0x180632e8b12885f 0xbfa589c6070c3d 0x1e6452142ff8746 0x2dd62e78bce9487) (w 0xc7a5bbc40f0dc1 0xe341ca88cb1386 0x1c9e42e87269713 0xbba0fdc1fb0cc1)) (q (w 0x2ecc42d466183c6 0x12cc25388e8971b 0x2e9632285848967 0x296a5d3c5ef10b9) (w 0x13942c64a5b894e 0x1ac42cd44e58c5e 0xd4a2aec37d0aba 0x137c4ec435381b2))) (q (q (w 0x166e4f98973120a 0x2ebe25284b10019 0x58a2b0c29d0ac1 0xe342ca848f0916) (w 0xc14181813703b6 0xb1432382d505a6 0x129c22041378c7a 0x191e1ca888e891f)) (q (w 0x199a5dcc5ad0065 0x3b458b47cd8f9a 0x3400b87769777 0x13242754bbf8026) (w 0x2f5e2dc889e979b 0x1be64a386f90536 0x11541c685350d49 0x107c5e64455862a)))))) (q (q (q (q (q (w 0x2f7646889190cc6 0x202a5f0c10d1535 0x1ddc264887d0826 0x132454d8bcd1812) (w 0x234448c89030cc6 0x147c5df480b97ba 0x2464405854f0a96 0x2efe27d894a9017)) (q (w 0x249c5df8bb917ad 0x202c27d8926977f 0x17142df89b297af 0x25644a789b39316) (w 0x26ca5eec6630b82 0x1be24d9c6570b82 0x2c144a38905137e 0x2f7447389b3129e))) (q (q (w 0x198c2d689330cae 0x1be6212893d082e 0x6f44c589f50b85 0x24ca2e1c5c10cae) (w 0xcac44f85c30b5a 0x109449e84170df2 0x14d44328b6a8b87 0x170c2e285bf09d6)) (q (w 0x171626486550cc6 0x135c37cc4831449 0x14ac2098519001a 0x13245ce84eb0eee) (w 0x198c56285c5129e 0x22e45eb894b0b86 0x234448c880b177e 0x17162e886148b87)))) (q (q (q (w 0x202e1d081e71479 0x1b043d083711001 0x6cc32546c19612 0x5cc3fc47a18362) (w 0x107c2754865830e 0x24ce19489c891cf 0x239a4a7c79916cd 0x153c51348e78a9e)) (q (w 0x1fcc2cf88d29367 0x26fe2a78bee91a7 0x13ac4e4c5510221 0x190a4fac65f133e) (w 0x1c08846438c6e 0x43c0838402944f 0x2b9e1b68ae6947b 0x34c1e389b517c9))) (q (q (w 0xd5429f49b5872a 0x67405c435586ca 0x1fb40ff87ee86cb 0x15bc18885ef14f2) (w 0x26720ffc5d10ca6 0xdac171499d875a 0x1434291834885c7 0x4ce099838a94f3)) (q (w 0x2c1631e864909d5 0x2c26202840709d5 0xfae1ca867307d5 0x4aa302c49b0c09) (w 0xdb43f54b6b86be 0x4ae1b0812a977f 0x4e25ebc2d71001 0xf1233bc6770cea))))) (q (q (q (q (w 0x197434943c586c2 0x71e14d81c697bb 0x264235bc6b70c01 0x14d44d04991830e) (w 0x2f9e27c88b097c7 0x10745f6c75f0e3d 0x2fde1ca879497df 0x193433988150d41)) (q (w 0x15263c3854897f3 0x2c00a841f0a21 0x10ec27845118022 0x15542ab845a8f0f) (w 0x301639881cc9807 0x303e42d837d1719 0x20da53fca7f0e8d 0xe541cc87951702))) (q (q (w 0x4400581b1002a 0xbda0d7c38d035e 0x2e122efc85b0bbe 0x25c43df4c1b8736) (w 0x196c0df87a0983b 0x5427b87910992 0x309611980110016 0x3094613c4fb1219)) (q (w 0x3096008800b002a 0xa6c615c5ef04b1 0x16843c187790f5a 0x210c08886930b72) (w 0x144427884eb1806 0x1e4429584c90cb6 0x44005801509ee 0x2c00a8c27184a)))) (q (q (q (w 0x142c2c645118022 0x259c526450b8b1e 0xcbc60746938f96 0x288c1064c0385ba) (w 0x1cb453387329447 0x14bc40b4a67858e 0x309616382e701b6 0x30b632b81bd14ce)) (q (w 0x30b4617c5ad10e9 0x16843d685b90ef2 0x2c00a8c030f7e 0x19c5114c038022) (w 0x78c4458c03184a 0x195c2d087ad031a 0xca43df8795037a 0x440058779065e))) (q (q (w 0x1202511c5b9002a 0x1e543cb865d0436 0x16e43bc85f70192 0x1eb4290888b0ba2) (w 0x14444388a230b42 0x86e008800b002a 0x1e541a781e31599 0x86c42d8b2b05e2)) (q (w 0x148444585a10f5a 0x542dc87791446 0x6b4008800b0362 0x3ba10dc51110e2) (w 0x86c3c04a238a46 0x16b4008800b002a 0x2bbe0ca8aee8437 0x2f3239cc3a30e71))))))) (q (q (q (q (q (q (w 0x3ac1c54c038a9e 0x6c41138b8d05ea 0x89e42d8233035a 0xc943bc84790f29) (w 0x16843d682270662 0x2c00a821b0f06 0x89e16e888b0022 0x17bc33983770c29)) (q (w 0xe345c243318ba2 0xcac24081eb12e6 0xa5c02587db0cba 0x262c0b6879504be) (w 0x19cc05f8acd0662 0x21f443382c30bde 0x215c1b085a10f5a 0x5410d878317aa))) (q (q (w 0x89c3df80110016 0x4400580151116 0xd841b385de817f 0x6b400881b1069e) (w 0x148405f8c2e82db 0x21c205fc51110e2 0x24320f5c5110a42 0x5400580bf0102)) (q (w 0x259c1a786730022 0x222c32686670f96 0x2c05f890d03d6 0x2432040c011002a) (w 0x2c05f821b89f2 0x27d2113c011002a 0x173c526425f884a 0x6c41c288750f56)))) (q (q (q (w 0x1f2c4b381b3035a 0x193433387c913e6 0x97c3d681eb1116 0x1e5419687790992) (w 0x2fc4868bb30642 0x1e44040851110e2 0x54008800b044e 0x3c44da87948103)) (q (w 0x116c47384f30cc6 0x2c00a851f0a26 0x132428888710022 0x5f40f5888b06ce) (w 0x89c3c880810f06 0x2c00a80110032 0xa7c0c383ca8033 0x6b61d186908103))) (q (q (w 0x64288852310e1 0x147c289845a8033 0x2b9c29188168363 0x194433387d50dba) (w 0x2fc48680190f7e 0x54005851110e2 0x148444540198022 0x6628888710032)) (q (w 0x13243d085130d05 0xeb418f40bf8466 0x2fa0d9c663021a 0x144443885210cc6) (w 0x89c3c880190f2a 0x6600580150022 0x13aa05fc10d02c1 0x16543d641eb8cb6))))) (q (q (q (q (w 0x2fe2119c1db044f 0x197c3d6832b8bde 0x10140f5890d09d6 0x14843c28019080e) (w 0x15440b9884286ef 0x62c370437786ee 0x112c228845706ee 0x198c5fb43778032)) (q (w 0x1e545a688428717 0x101c20283950732 0xdde1bb838b0032 0xe2e27889cb0221) (w 0x116e16383611621 0x157c23cc55b1611 0x196c00c845108ae 0x17b42f782268a23))) (q (q (w 0xc3c3bc829b13ce 0x102457186ab0716 0x13c4421839906ee 0x101c0f585350cb6) (w 0x1eb20f5c019080a 0xa6c4bf82278b42 0xe2e2dc8778861f 0x1b840f58785061e)) (q (w 0x115c42183990a22 0xddc00c844b08a2 0x642038405169a 0x17b411941eb8cb6) (w 0x10244f387e913b2 0x1d1c4b98019080a 0x2c22119c3950792 0xa6c119830f8a6a)))) (q (q (q (w 0x1e5432d83770032 0x1b820f5c38b03d6 0x13ec27584f11392 0x114420284570467) (w 0x243400c84070896 0x1484370437783d6 0x144627d838b8f0a 0x197c3d685ef17f2)) (q (w 0x114422b83770bbf 0x7ac48680190896 0x113a1bbc39505f6 0x148442187850732) (w 0x13c43708535021a 0x1e5433184fb09d6 0x115c0f5890d06ee 0x101c2258451080a))) (q (q (w 0x16c43bc41eb8032 0x9e423d82630d5e 0x16ac4b389f30a92 0x193433387cb0f92) (w 0x13ec37085210f0a 0x114426c83f90eee 0x642f7844b08ae 0x1de4318800286ef)) (q (w 0x1c943b285b10a16 0x9e42ec82630e46 0x29944b389f30d0e 0x199c3ea87cb0f92) (w 0x1b8429087850c9a 0xddc22285010a6e 0x14d434d84ed01e2 0x114426c84050eee)))))) (q (q (q (q (q (w 0xe6c00c844b08ae 0x198c3ca83a10746 0x1eb42f7865b121a 0xc4428840038cbe) (w 0x1eb432d890d12e6 0x114422b80030cbe 0x1e12001c0190896 0x19341c543778a42)) (q (w 0x1f221c5c66709f6 0x115c228838b0006 0x196c48680190896 0x8ce119890c8007) (w 0x112c22b81f70b42 0x10142288003080e 0x168c11941f78032 0x112c22b840703fa))) (q (q (w 0x6420284510006 0x2d3c3c241f783ee 0x1efc01986e10a42 0x259c225845709b2) (w 0x7cc3bc86670f96 0x16643c0864f03ee 0x7f6486801908a2 0x43422085650ab5)) (q (w 0x8340308b7b170e 0x1f5438c81fd037a 0x115c486864f0cce 0x11442cc87810806) (w 0x1de40ed8019080a 0x7ce2d081f703e6 0x43430086b91785 0x179c2038329062a)))) (q (q (q (w 0xe34225845703d6 0x1144001840503e6 0xddc2ad41f78032 0x13c429a810d1342) (w 0x199c3e4897309d6 0x115c20381f7121a 0x195c0f985950bda 0x114400185990f02)) (q (w 0x7de2048019080a 0x112c22b84070465 0x6420284510006 0x28ba0fbc5a103ee) (w 0x168c19787791572 0x7dc3df8c2709b2 0x112c0f585e70b32 0x7f600c845708a2))) (q (q (w 0x97c1688321062d 0x7dc3df81fd0dc2 0x7ac2f3840703e6 0x64225845708a2) (w 0x2ae20f9c003071a 0x25cc5f141f7865e 0x14843e4878509d6 0x7dc48681fd8716)) (q (w 0x7ac2f38407080a 0x64225845708a2 0x7cc3d685ef0006 0x101c20281fc8467) (w 0x64225845708a2 0x179a0fec5ef0006 0x114400181eb1782 0x309c00c84570896))))) (q (q (q (q (w 0x112c22882330dc2 0x11e212fc01908ae 0xc0f585e71222 0x115c22584510466) (w 0x8cc54b43778032 0x6422b844b08a2 0x8642d680ac8717 0x13ac278815b07da)) (q (w 0xdc41788371065e 0x1f7c19786ad0d06 0x1014204864b0716 0xe340f585e7080e) (w 0x115c22584510006 0xe8c421825f0032 0x1de20adc3770f2a 0x29943d285b9040a))) (q (q (w 0x14d455687f50fde 0x64203840509d6 0x7cc3d685ef0006 0x179c35687850ce6) (w 0x115c225845103d6 0xddc3ca825f0032 0x1b84613815b058a 0x115c22584510466)) (q (w 0x1d7c285415b8032 0x7cc0fe87ac840b 0x112c2288457152e 0x16e43ef41fd8032) (w 0x112c22b845103fa 0x1e9c55742338032 0x9da12fc73f14ca 0x14d412f4277858e)))) (q (q (q (w 0x1de40f182771612 0x101c20287950466 0x1efc0f987ad0006 0x156a0adc01902b6) (w 0x101c2028b09169a 0x7ac2f383291572 0x6422b844b08a2 0x1f7c0ad800303e7)) (q (w 0x115c225845103fa 0x196c0f940038032 0x165416d895882b7 0x1eb42f687850ce2) (w 0x2764352895d0d46 0x6420384050812 0x7f61978c1c83e7 0x16bc3d682c10ef1))) (q (q (w 0x19cc13c82630b2e 0x259c0fe89590f0a 0x7cc3fa87ed14ca 0x101c20284f101e2) (w 0x196c00181eb0bce 0x112c228815b0f2a 0x196c187801908ae 0x11442ef415b8032)) (q (w 0xc00c844b08ae 0x14420f5c15b121a 0x115c2288535089e 0xc0ad890d0896) (w 0x10140f584eb0032 0x2e42001c019080e 0x115c225800309f2 0x199a0adc01908a2))))))))) (q (q (q (q (q (q (q (q (w 0x13dc37041eb8d26 0x11440018b9103e7 0x288c00c84570896 0xb74203840309ae) (w 0x16e410d41fd8032 0x114422b80031722 0x89a10dc0190896 0x9e43ed89f3070a)) (q (w 0x1e0410d87790ce6 0x115c0ad87df0b5a 0x89e00c844b08a2 0xc9416880c10c95) (w 0x16b411387950cba 0x101c204815b0fbe 0x64225845108ae 0x1a1410d81fd0f7e))) (q (q (w 0x1e1429081f28183 0x115c0018b910182 0xe00c844b08a2 0x306117834b0b75) (w 0x30220adc54f1811 0x5cc4d841f38a96 0xc042f989a083fb 0x89e06a80048437)) (q (w 0x1a34119c98f0dd5 0x9de1b3817d04c7 0x27744b38a8d0769 0xb6e0f189ac8583) (w 0x65c05d84850161 0x65e2aa88fc8163 0x135a180c29b0789 0x3201ac039006a)))) (q (q (q (w 0x2afa187c52d0a36 0x321a5c65f0856 0xdde28f83718a26 0x1d6a1c5c56f17e1) (w 0xdb417043b58ade 0x132c4c943c581b6 0xdbc2ec868c87f3 0xd9c0c083ca8813)) (q (w 0xed60de83b48303 0x14ca215c54b11f9 0x22c2222c44908a6 0x120c260447989ee) (w 0x20b420f800c88f7 0xcc458389fc890b 0xe3451486888983 0xa1c1fb83f5069e))) (q (q (w 0x19cc32985d10982 0x13065e5869c87eb 0x2f32265c39901a5 0xb0c48245118cb6) (w 0x22d417f88b68ab7 0x16b42d0888d01ea 0x196c4ac83331532 0xbfe46085b3117a)) (q (w 0x1c744ca86791559 0x1c7a2b2c7610ebe 0x7842604205840a 0x1a743d48a6503c6) (w 0x13060dc883483c3 0x2e1430a81df076d 0x27cc4b987b71636 0x1d1c3a685410a8e))))) (q (q (q (q (w 0x5cc1cc83c913ce 0x148446045958536 0x168e08684788b2f 0x13c223cc4791165) (w 0x2a6c2aa85df890a 0x11e4349c4c90a56 0x216c2cb88b30b46 0x11e619a865d1182)) (q (w 0x22d22cbc10d0d25 0x23742ca86938b5a 0x11e441d85a1116e 0x223445685b3117a) (w 0xa445ab44799156 0x196c26482ff1076 0x148445942ff9182 0x11e417f88b109ee))) (q (q (w 0x130444444799182 0x1fc4556885d0c42 0xe841cd84710c0a 0x2d5c3cb87b10f4e) (w 0x19842b7838502f2 0x23740f18539116a 0x22a445885ad117a 0x1ab430082ff0b66)) (q (w 0x22cc44688b9115a 0x168445b88c10a42 0xe540f1824c85ff 0x35c24a87268983) (w 0x174c2ea86170fe2 0x2c6c56b87b10f4e 0x17bc29c82ef02f2 0x168c41d41798ade)))) (q (q (q (w 0xbbe1c68399062a 0x27643fa87510ed5 0x22d40bc81db05de 0xa6c26088a90b5a) (w 0x22dc44688b9115a 0x14e417f88ab0b42 0x230423c85211166 0x165c12c883a82f3)) (q (w 0xbbe446829b10b6 0xbbc454839503c1 0x22c432d85ad116a 0x16cc45e88dd02f2) (w 0x22cc45b82ff1156 0x230444685210b42 0x41458441798b72 0x1db2177c45f0216))) (q (q (w 0x288217fca650f4a 0x85413c445f8746 0x19cc32985d108f3 0x182446e869302f2) (w 0x16e4554888d116e 0x168e3318be08983 0x2ab2349c9e11041 0xfba34dc78b12e6)) (q (w 0x34409146a597ae 0x1fd417f87ee8d57 0x102c54f42ff8d42 0x25cc2b2850a8e4b) (w 0x1684260456593e6 0x642393c8bf0983 0x192a0c8c2a906fe 0xe8c5fc42a98a1e)))))) (q (q (q (q (q (w 0x27cc4b9814c8a1f 0x1934543414d8bde 0x60e24e81828ebf 0x21323b6c81513b1) (w 0x1efa3bbc5550aae 0x1ac40c847a1820a 0x163620b858c8323 0x18be261862f09d6)) (q (w 0x14843d5c4fb1165 0x1efe3428179117e 0x11023f4c96d0b8d 0x11245e948158826) (w 0x20d627d88be905b 0x2fa433c60d10ed 0x30c26340bf831e 0x10c45f944c78a02))) (q (q (w 0xb64083831a8863 0x14b407745018cc6 0xe8c41d877708d2 0x196c29a88bf089e) (w 0x1efc46084f109da 0x22a42138007001e 0x22323bbc4c9173a 0x23742db8a651442)) (q (w 0x19343338bf90faa 0x197c45f88b70746 0x22a43df88c10cb6 0x42c41d84c9173a) (w 0x113c393487d8eee 0x22a43df88c10746 0x1ddc085883b173a 0x132443e8c090a6a)))) (q (q (q (w 0x1efe1d1844e8eef 0x2a7a43ec94f0f65 0x3a41b1488d8826 0x2fec062840486c7) (w 0x20d2455c5111816 0x42c3d048358982 0x13043d588be8f43 0x17e412189c69163)) (q (w 0x2d9c3458b490a82 0x1e644b3844f17f2 0x199c41d87cb0746 0x22a420584130f42) (w 0x13cc33188b509ae 0xd2c45b88e7182a 0x144c40d884d08e2 0x193445c88ad0a46))) (q (q (w 0x230433984c1117e 0x1e8626488b10a42 0x22fc3d0851f0f55 0x147c45844c18982) (w 0x206c3bb83628f43 0x10bc01b8a2486c7 0x213424284f30946 0x20d445984c110b6)) (q (w 0x22cc289813b0f42 0xde2608363106a 0x185209dc64d1431 0x2dea1b1c5ef10fa) (w 0x2412260c413147a 0x89a3bbca69156a 0x92413a422781ba 0x36c4124275868a))))) (q (q (q (q (w 0x105c0ea8b80868b 0x43427784ed0c92 0x13462688a1483ab 0x220a3d0c0e505ed) (w 0x1e223d5c0190b52 0x6444147898006 0x4c42a688608033 0x153627c89208263)) (q (w 0x15e644b85791239 0x254435e81d113dd 0x206e0b9881283a3 0x20d62f6838d17f1) (w 0x20ee07080e70f11 0x213644c88c51255 0x216e289851f11d1 0x26fa430c2990301))) (q (q (w 0x208450e487d833a 0xc1a441c62d0c42 0x19341d1866717a2 0x144c28f87de9153) (w 0x4be0978162915b 0x168a458c52116c5 0x64c59445a38aa2 0x15765b6855c9167)) (q (w 0x7ca45ac10d1339 0xeac0e841f3899a 0xb8e32a82e283a3 0x302177c65f05dd) (w 0x17042fd40c185ae 0x131616384c485af 0x5822f0c9010bc1 0x1ac41b94161831e)))) (q (q (q (w 0xdce35d86c0831f 0x4da160c6530581 0x12a4248413788a6 0x17ee00687888953) (w 0xdac09d8241146d 0x259c3ea86dd0c9a 0x4e452646c18f96 0x8961128b14916f)) (q (w 0x22e649185711249 0xbba45ec6750d15 0x2154577855115ea 0x2a8c4f287ce85df) (w 0x231611c857a917f 0x23761908951062d 0x23f632a836d1305 0xcf619e833b0605))) (q (q (w 0x299c00f801d0eb5 0x78c1368a37041a 0x760de856f058e 0xc4200fc2810c05) (w 0x16e4453428192e6 0x29943f887e88c07 0x24461ca87a90f4e 0x171c27883dd0fe9)) (q (w 0xe54319862b0986 0x130e2d6893a87bb 0x25544a285ef03c2 0xe5430185b30b42) (w 0x25b62d98954929f 0x58a4c1c5ef03c1 0x1e9c26240cb8196 0xc14106873f00ce))))))) (q (q (q (q (q (q (w 0xb1c4c9c1bd04da 0x7dc2d688c11276 0x180c0f1894f11de 0x268c06e84c4932b) (w 0x1e9c38a873b13ba 0x2d141c244c58e7e 0x2554596893b00d2 0x1f141b985ad1022)) (q (w 0x26241638179065e 0x404182838d10a6 0x261c477888b060e 0x180c0f1855f129e) (w 0x24ea3e2c9951242 0x16cc2d68955070a 0x1f1439f87a70c06 0x10ac45d8aee8f8b))) (q (q (w 0x3d449088530cb6 0x23bc3e280f101fa 0x1f162af894f130e 0x1f163e285a11289) (w 0x204647789870c01 0x204437585230f8d 0x25b42af87c511b2 0x1c4410881210c06)) (q (w 0x204414d81bd0e92 0x25b42af87c511b2 0x148c41947c78c06 0x1f1c4ee85c9129f) (w 0x1f1446c88110c06 0x1c3a3e3c4c30abe 0x76c1c6820b0b36 0x29540da831b12b6)))) (q (q (q (w 0xc9432e8a7514c6 0xe342cd499585a2 0x8941e585bb0e8e 0x20cc0be8995069e) (w 0xb4459589210406 0x17bc2ca88530536 0x157c40885a1128a 0x16b449d896d121e)) (q (w 0x1f1c0bc865d064a 0x148c30187c511b2 0x43456c81a682f3 0xe7c2f7859510a6) (w 0x16842d689451276 0x222c48783251022 0x236430182030abe 0x214a0d3c96d0f8a))) (q (q (w 0x16b449d85950b46 0x1f1446c890f0bde 0xe7e0bc860312da 0xe7c47789871265) (w 0x25143e288d90abe 0x11020bcc1790b42 0xb4451d87d90072 0x253a1cfc5ad064a)) (q (w 0x5e43e3c8c101b6 0x180c101839f1183 0x5e406887c511b2 0x243c2518376921f) (w 0xb442d68b50921f 0x243c3e3894f864a 0x3443e288d90406 0xc5a3e3c60302f2))))) (q (q (q (q (w 0x262c4a487a904fe 0x69c2f7893b0226 0x2b440da80090536 0x253c40887b50b5a) (w 0xc941688a3b14ee 0x1f1c20b88c11656 0x5e406885a1128a 0x1f1446c865d12da)) (q (w 0x157c44586030406 0x5e620a8a9e8227 0x69e168832311e5 0x30c4ea83410e51) (w 0x1c1436586c7059a 0x2d9c0108241079a 0x863cc856f1236 0x149a061c2991731))) (q (q (w 0x13dc497424181ca 0xa661688a0284ff 0xa121a0c3a312dd 0x15bc5ef41f583ea) (w 0x8fc09d43cd8c9e 0x10564b387990bba 0x2d3a0c0c29f0301 0x2bb4301c7cb12ce)) (q (w 0x1c9c01b8be68d8f 0x17c40ef858e806f 0x1c9e045872e8be3 0x78c37e8b9f060d) (w 0x1bf63ea8a65072a 0x2002397c287004d 0xae41be8191015a 0x6460c78698815b)))) (q (q (q (w 0x91215cc6bd006d 0x8fc0dc829300fe 0xda03fc7990bba 0x220c17f41b986fa) (w 0x110211fc39503c6 0x2dfa122c5131176 0x44c13f429381ca 0x2a7a3e3c4f912ae)) (q (w 0x2d7414982f50072 0xe649082d1021e 0xc6c2f0807d0525 0x248426486630072) (w 0x236419082d10f8e 0x1f64bd87848073 0x56e289815b0025 0x24ba011c0230cf9))) (q (q (w 0x26cc45047c789f6 0x2882408c5130a3e 0x3d40f185ef0d26 0x147c45046938746) (w 0x25141a58b870a96 0x255449084c90d26 0x13ec49786bb09f2 0x20443e3454b90a6)) (q (w 0x229c01c854b0a9a 0x1641498c148a97 0x57c1208a7880b3 0x1544276805902ca) (w 0x1e14149817880b3 0x16602c81050216 0x1324082810b00f9 0x5e63e4877280fb)))))) (q (q (q (q (q (w 0x25140f18b2313e6 0x2a6c276865f082e 0x154402c893b00fa 0x229c2a5854d0f8e) (w 0x117c4a240598072 0x1f65328569170e 0x262403e87d50ee5 0x13e44908033125e)) (q (w 0x91203ec3bb1276 0xa4c24285690ff6 0x305428984110a3e 0x16403e87c71116) (w 0x1662a688a70072 0x1644ab87c504fd 0x1f144978bb90072 0x229c01c805912ae))) (q (q (w 0x277408f8c128073 0xe543be8b110e76 0x4ba02cc361058e 0x1f614182b10752) (w 0xa1c11e85db057d 0x78c2fb801d0e1a 0x195433982c7086a 0x90627b891c825f)) (q (w 0xb4458c831b00ba 0x16842dc8b2b1256 0x91635b832f0cba 0x3b43c4810f0481) (w 0x14dc33e427f81ca 0x176c1cf84930ac6 0x12645e7891b082e 0x25cc3cd878f0b22)))) (q (q (q (w 0x1f6c3f087e513e6 0x20bc0ed817f0d16 0x6c1a7837b11ba 0x2d445ac8a77036a) (w 0x15bc122827f1476 0x19cc49b89410ca6 0x24ac2d685a10b72 0x255400c8947120e)) (q (w 0xcbc5ee86b71656 0xfda122c2d10cba 0x228a13fc37d015a 0x13642dc85ad0066) (w 0x2a0a149c2410507 0x213c030810102d6 0x15ac2438a510882 0x144c06880470fe6))) (q (q (w 0x2d44417878909aa 0x78c291897b0a3e 0x6ac31d863d01fa 0x19bc2d6891d1146) (w 0x24ac0fb85b90d72 0x23542d089410526 0xdc19782450b66 0x13142d689368203)) (q (w 0x3f416381e3060a 0xdee2d08940857f 0x180446a42bf857e 0x228c35c8101057e) (w 0x1ae430042bf8b72 0x144c28f87f2873f 0x247435c89b307ef 0x1a415142bf857e))))) (q (q (q (q (w 0x90c10681dd0547 0x9b421a84c50eba 0xb1c0f185f7003a 0x251c1dd893311aa) (w 0xdec45181bd0cae 0x9042d689370b72 0xa445f542419256 0x78c1bd42438992)) (q (w 0x213a1bdc8a311aa 0x20bc1bd8bb70486 0x247433982c7140e 0xca433588d509ee) (w 0x1e22121c6ad12aa 0x2a7c1bdc0e901c6 0x15c446a840b173a 0x13244a08937025e))) (q (q (w 0x13dc48e85a10b5a 0x1e743f381cd105e 0x241c4a387330dba 0x90c45186ad12aa) (w 0x40415f892b0482 0x30606081be8a97 0x1e240dfc0e91119 0x3065ce80c10fba)) (q (w 0x4bc1e288d5105e 0x250449b8573037a 0x168432d85ad0992 0x241c4a384f7123a) (w 0x302097c8a312aa 0x19742d685730992 0x3a44bc40c18b42 0x90c2a5812e8a9b)))) (q (q (q (w 0xafc12086ad1256 0x264a080c5b90202 0x1d74151412f83c6 0x8342df823d03ba) (w 0x10d413684c5003a 0x78c16381bd0bee 0x90639b8686803b 0x90e16384c509e9)) (q (w 0x2ba2080c5b30201 0x48a151c2e30e62 0x2b24603417182e2 0x23f44cb8c06857f) (w 0x1aac5a84435858e 0x28843a0897b0de6 0x18ec31e83a300d2 0x19bc427880d1282))) (q (q (w 0x6540ce85ad1082 0x228c149892b0d72 0x4040b480fd0b72 0x24aa080c32f0b66) (w 0x40448e81f70506 0x91446a41018b66 0x24aa080c5b30202 0xca42d984f70e16)) (q (w 0x30141e241f78cba 0x6f4060882f048b 0x24dc5ee89551146 0x24742dc83290b5a) (w 0x40401b85b303ee 0x4be163812e8183 0x195c2d0801d1281 0x16e445185ad126e)))))))) (q (q (q (q (q (q (w 0x40401b80c111aa 0x832060c3bb0b66 0xdb42004101822a 0xa0e291882e83ef) (w 0x13ec495840106da 0x29945d888848527 0x37408b87d50d82 0x251c149866701aa)) (q (w 0x1c341638651120e 0x24ac29089550ce6 0x1eea149c94109f6 0x38c0968a9b0c7a) (w 0x15343c4412d820a 0x4b626489a7025a 0x17e40f3826104e1 0x9c2130c3a104ce))) (q (q (w 0x99c2fc81e716a6 0x14943f942678742 0x254a138c5151366 0x2472149c0c10526) (w 0x213c17784c589f2 0x643968963180e 0xbbc47e828285df 0xbbe163852112aa)) (q (w 0x14566038a2b12bd 0x145442785510989 0x149629a86b312aa 0xbbc2928b870989) (w 0xbbc27d892a85df 0xa4e06089530526 0x25c418282650445 0x13e44a94223858e)))) (q (q (q (w 0x2b02177c0c104cb 0x25cc35086a31692 0x1f2c3e483a312ce 0x199c42785dd0bb6) (w 0x25040828673079a 0x23dc3f9834b09e6 0x20bc289840b126e 0xfe4293851f12aa)) (q (w 0x241c290852301ca 0x1acc13844cf899e 0x133c0d0878884e3 0xa4c01b82ef123a) (w 0x82177c0c112a6 0x1f2c0f381e314ca 0x102c33388a90faa 0x34460a8a9f126e))) (q (q (w 0x3d43268907128e 0x20c23240219282 0x1b4453085db1746 0x24dc20a872310ee) (w 0xb3445185410b62 0x257c35081e70b12 0x1b244ea83031442 0x1f24532896712e6)) (q (w 0x241c4a387d50f96 0x19cc1d180f50c9a 0xf4041c9410cce 0x197c0ad44658c9a) (w 0x20bc26484650a3e 0x308c4aa884f0a46 0x254c17784c504e2 0x7a4454415b8182))))) (q (q (q (q (w 0x15a45c389410042 0x8627c891d01ea 0x48c37987d30ccd 0x20a0f4c16900c6) (w 0x66c4178569170e 0x14844aa864d03d2 0x213c07a84f9123a 0x840ce880d032a)) (q (w 0x654427852112aa 0x3044a9829302b6 0x30427d89528043 0x8601080839256) (w 0x11020adc321006d 0xfda02fc05f00a2 0x7a633184c911ce 0x9c608781070f11))) (q (q (w 0x235413281e91239 0x8606080210106 0x4ea041c6a50d9d 0x153c248413b8f9a) (w 0xdb409d41e9883e 0x107c60142ef8ca2 0xdde331837707ef 0xf5e1eb83e71791)) (q (w 0x23dc27c81eb1241 0xf5c30f85a90b9e 0x12242b58195156e 0x1c25c86bb0866) (w 0xdc42cf85b70a42 0xdc1908afa86e3 0x2094543834f06da 0x148447b84f91242)))) (q (q (q (w 0x104c1b884410b52 0x15aa1b8c4b90a46 0x147c1b843d78a12 0xda1b8c02106ee) (w 0x13c18a4377845a 0x19340f5443380a2 0x12262f68bf888cb 0xa1c18a88350c3d)) (q (w 0x1a42208211009e 0x1e44401842300be 0xc8441f81ab033a 0x102c2bb83c5006e) (w 0x148449084b90d76 0x225c291882510da 0x2a40fa44c58b9e 0xf3c35e83e30bfe))) (q (q (w 0x20fc0d58a630f22 0x246c01b81b50642 0x2a644b886d0ae2 0x1e6405484c508c9) (w 0x1f543e587190dba 0x167c3338915122e 0x248432685b70b52 0x13e42898b910a42)) (q (w 0x1212054c3710042 0x198c0838ac50856 0x7cc279801283eb 0xb020f9c663021e) (w 0x1f2c1f98037069e 0xaf43b9838d045a 0x2acc03c844f033a 0x1e0420287790a6a)))))) (q (q (q (q (q (w 0x16a42cf8b090f0a 0x14840fa84030b6e 0x7ce0f986630d76 0x7cc26488e70361) (w 0x8406080a90cc6 0x179458940a986e2 0xe9c4a883ab1002 0xaf41b2422d8892)) (q (w 0x2a628f80a8857b 0x1ee2193c32713a1 0x13e448981070342 0x21c416888dd00b6) (w 0xc8406282f286e3 0x13e448943cf85a2 0x2743dc810f07e7 0xc841b88379079e))) (q (q (w 0x198c1f9437185a2 0xdc601b8371079f 0x14d42a28a9b1225 0xe341d68847089e) (w 0x24bc1b883cf159e 0xdc601b80a909f6 0x8b6258859f0459 0x167c03784510c0d)) (q (w 0x291425e861f0882 0x75c2f189cf033e 0x2e540a484d511fe 0x2b404e85a91726) (w 0xdf45b48b6504fe 0xdc460786b10aba 0x8401b832105a2 0xd40ec41498152)))) (q (q (q (w 0x104c01784d6806b 0x76627d8912805f 0xc8610084510a02 0x7621b8c10f03b1) (w 0x122c19083711536 0x24425e861f0c0e 0x167c01a825b005e 0x20044a8822d0756)) (q (w 0x16a43208637074e 0x178c29784f90d32 0x762017c6b112a2 0x13e4017830d0bbe) (w 0x19fc3208637045a 0x1ac44a885e30d32 0x840a482dd0152 0x21c2017c0210b6e))) (q (q (w 0xdfc017403589f6 0xbe05483ab006a 0x187a048c02908a1 0x122c34086951002) (w 0x107c18584eb0c96 0x132445884a517fe 0x20c27d86630d62 0xc9c2d485730cc6)) (q (w 0xbe01086b1005e 0x2a401784fb07e5 0x20e3318596805f 0xbe010859f005d) (w 0x63a116c4fb1245 0x173c28c86e1094a 0x1ccc295879d179e 0x209c0de80db05c2))))) (q (q (q (q (w 0x8b427d8899124a 0x167c1c0834f0ca2 0x524010802f0152 0x842db80210b52) (w 0x24ba017c0a9006a 0x6f40f640358226 0x8b63d985c4831f 0xda12dc10b0861)) (q (w 0x2f5440f42cf859e 0xeac57c430b9052 0xce01980368643 0xb241a8838f0b79) (w 0xd7c06d8ada864f 0xdc64f2895c86a3 0x1e8212bc2570bd5 0x259c4e0437d85aa))) (q (q (w 0xdfe2e886530f32 0xe0629a86211351 0x12d21d3cabb169d 0x18a430c857b0936) (w 0x26a430d83b70c42 0x25cc3cc87b707e2 0x1d342e085f50be6 0xf244f387470e92)) (q (w 0xe5414d82fb07fe 0xf3e29788248757 0x2a821f8c8fb114d 0xfc4448442b8536) (w 0x237c1b3882487e3 0x2cc125809288cb 0x4c2fd424b8172 0x147429884b5802e)))) (q (q (q (w 0x146429584b4898b 0x1fd45328c06899f 0x145628a88468a4b 0x304a257c4af0969) (w 0xdb432a86890e62 0x25d4552454b81b6 0x24c22b4c3110abb 0x8e406b4577954a)) (q (w 0x295c5e786150eca 0x25cc3cd87b70a16 0x1f6c3f087e308e6 0xb0c2b78b4f1302) (w 0x35e33985d10bde 0x8e61cc8a7f0f9d 0x11ce2a585d111c5 0xef660383a30779))) (q (w 0x22222a5c39508b5 0x11cc40f45898bae 0x1fda239c8c311d6 0x106c535459782fa) (w 0x41408587828bbf 0xbc7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,419247152002633912475140212974032112369668),(1,80273342496881),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1966243),(14,287235942837641611328084156457),(15,131957436235967),(16,16107708528),(17,32039854985043497856811029),(19,7674638256168252850309),(23,1139516820878729328),(24,98967322140813),(25,1026874047126208553),(26,138555176222816),(27,1474612),(28,1135013221117526140),(32,633901773785977887723682726069),(35,123709689569415),(36,178126320082948),(44,562985691240636438),(46,1035946123473518759),(47,114362363994247),(53,19948751844240868136501252),(54,6383334645262242160775),(61,138554573168781),(62,4503172830366779974592985813885070),(63,8458074324795143364359369208864785),(64,1441214007528095761),(65,1139528915506970783),(72,7637681711578803675270),(76,389300641935207681905832873525591345864708),(78,846777897163571333),(80,4422080338314117699579800034803847),(84,1013416031312355440),(86,76473450290564718604460194),(87,4612208498110932295712),(88,62569032400989367489888392),(95,549710363957796167558068674705),(96,16711688304),(97,19647332149671341664116744),(99,8191075032088595030158),(100,107599010140683813456879657),(101,67102393472023290514137230),(103,1108007568553713826),(105,4612208471722452025376),(107,309520072839555491821335003201),(108,1823994134915096582),(111,11363649242107862032389),(127,1396163717401862163),(128,10920657160113913782293),(137,138555177050236),(149,563003284097769503),(150,1080985970789310621),(151,3800484172986658922518),(152,68010157743385838343037070),(153,623979815212817127169307402387),(155,421988520639291051062365391593919444606998),(156,309519165997544756919495245870),(157,563016481660305468),(158,72845455265533977341075596),(160,2150190453584585897409895756611588),(164,869295341517537332),(166,1860048775423770686),(173,106115288719412),(176,549700692145365843257385468049),(182,89618586804285),(184,10330316304961767612424),(187,33249260523574189116170278),(188,27649843301),(192,11806479219254303629329),(193,12987016787982039621649),(194,37783433390982034291671069),(198,37783101291044110716018729),(199,15385147566807593689129),(200,5192923331761462150471321870934178),(203,1108005919286091926),(208,14429888645),(209,1391642524783001622),(210,1121500773102297223),(211,824258248953725061),(212,118210789040263),(213,101167217836179),(214,170427993702431),(215,1108003716772405311),(216,15101182115),(217,7932969247040450379935),(220,139101174472756),(223,14429692037),(226,10773132750418941878276),(227,37783101291024319976538153),(230,208915598319645),(232,8449478085502700003490),(234,7261711771709942363216525818445927),(235,1026915284316102788),(236,123159664599126),(238,1396146124611772457),(240,4058747622507218919465),(244,8781663607213365256334),(245,68727597858924),(246,1878069771338817572),(249,41210956487184877080956477596763193465),(250,8302003219251651166355),(251,4612230984222426505236),(252,9076838540037728886919),(253,8523251547150365376647),(254,562997786539589663),(255,4612194981816908365865),(256,1035923583082487942),(258,59485184138905808780496886024922054700),(259,108207052178234428816678950),(260,1134993975838253151),(265,2941237),(266,943345372953688209717109497897),(269,14094969865704030462000),(272,122113314206249757130006560),(273,421967749342159459622661977496996930535428),(274,1135012671898640540),(275,1769950940997263366),(276,105015575683230),(277,1612356293946564646),(278,15348254081409558028336),(280,1711436585663037531),(281,14056927926662725967904),(282,210014103412795),(283,102266259734690),(284,4612194981814492168223),(285,2150158270771006118243477641109550),(287,4464607518425933602857),(288,309521886338974384303875850260),(289,3800484176835083935785),(290,68723033800733),(293,515044717463179285298995593348),(294,4169428083101185531942),(295,475426708082689692630238068884),(296,62870636653088118829883534),(299,1135037413527748797),(300,495449289687171103),(301,1040449725516734599),(303,1400681613432176678),(304,128461577598983638876569647),(305,37783101313542317979017248),(306,136355548889175),(307,128462463042699176935047215),(309,1441187618577842208),(310,10957829906074121445417),(312,1080982120351064196),(314,105016045478050),(315,4612194984563271082013),(316,1711436586065731685),(319,633901773564405265466955940000),(320,1860055373164896350),(321,131956495745052),(324,896315842521899142),(325,74357129229057802106028178),(328,1108003719927685279),(329,1080970020957642805),(332,7932928714644005372054),(337,4612235486722341052457),(339,262463237744594295481530769412),(340,9076816020391130185906),(341,72845455265533977341075592),(343,13208377720165357772847),(348,869298643609600052),(349,15385147569556372758569),(350,72846082603469412171366536),(351,563003283426680863),(352,15385147562956551528489),(353,13245325257006199382081),(357,2150190453584401461496005454520324),(359,616563055420211386168579899444),(363,33854018585804027250196524),(365,11437445226701668032534),(368,1387141674136010772),(369,11363757328498919055401),(372,1724940787072729168),(373,15385071001762416369684),(375,563016481122983965),(383,4501501006573151379494),(384,96718677764131257546350633),(388,37783101291036414134501407),(389,564558692109422070631152033820),(391,13825712261),(392,1720443784716410974),(394,855785096552431766),(398,828761848849604741),(400,8523265057949247488175),(403,3726535069304258691113),(405,563016481458937918),(408,4612194981816908087344),(412,4612231017761558290526),(414,1396149423549374486),(416,14094708639879320035350),(418,963856087936049173),(420,981889732597473426),(421,1040455223410835663),(424,4169419059958408093725),(425,262463238002875734110222065670),(426,2535563672459985595237813312790574),(430,14905446628856040955950),(433,35063018219430295808540720),(434,68009752068149049088393352),(440,176480005636158),(441,596755108134178589692453453983),(442,851279847053607069),(443,77380144655275139454468148),(445,131951932645510),(446,103366241058963),(447,1878069771674361924),(448,1720497661054296119),(449,8449437548707872874653),(450,13208377720165559099433),(452,63475357754257671850197139),(453,13909367505765404278820),(456,34155880939180379420876841),(457,1441187618913443871),(463,136904298733751),(467,196271215091813),(468,869299742987010207),(469,279804977834532935916308471840),(471,13134644792563942072388),(474,31133566403653505653219348),(475,279807395833728110513388732462),(478,4612194981813821022239),(481,123160269340830),(482,1387177408263913501),(486,544994935452770372),(487,139102582915100),(489,1400645875143065608),(491,1153045214363517088),(494,74356870898024594281078839),(501,37783101282017120587538480),(504,9298023796647515365416),(505,123159664599136),(506,633883637574033570398586331237),(507,135255031472335),(508,13154820243),(510,196828688343107),(511,1491011),(512,544968543952085012),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,1711436585461194781),(518,178125984538628),(522,126035128925842852216061997),(526,1468220762757849094),(533,11806479219254303727645),(534,999917328669073543),(535,810733704968315012),(536,1040449725516660871),(537,855785096552194183),(538,562980193548099613),(545,6789217068525882196125),(546,138553499181212),(547,1010270297401675909507230244912),(549,923326993851793540),(551,68727597678654),(552,932334193106534532),(554,115460348701911729183047790),(555,986377388634980484),(556,11363757363134139375652),(557,37781330218940160975044630),(559,1396172513025007647),(562,7896071240446439505981),(564,14094540948),(565,131957302001836),(566,7674566192526900969608),(567,9150242661430939549736),(569,4868342863569469694127994506313781),(570,1657386792661942317),(572,2535603292889062664220725773901865),(573,8855446084306689687696),(574,210015110160455),(576,1107989974287311011),(578,981902929958592674),(580,131400029118526),(583,932353987671367816),(588,1720442134777831503),(592,1896106156053831718),(596,72846562295392469364818062),(599,1080987620258488526),(601,981899629007347752),(602,131956026753228),(608,1040449724644516002),(609,138555176222820),(610,139104328728733),(611,262472003489930288054682533909),(613,4612208471722317578271),(615,16980508878),(616,1108009767845380243),(625,125732085710601214736392230),(626,13208364209366274596947),(630,122060220711062),(633,123709488226454),(634,11437445230550093045801),(640,968375087236694163),(641,1112492474403037348),(643,15385147559110341443610),(645,108210888628097960200814670),(647,563016481257218079),(648,136904097587398),(650,67705675632549262289985589),(658,210560168140831),(659,15369142419),(660,11806479210458210877493),(671,262472003526792244406432153644),(676,2150173131189928875084353894891550),(677,4611978782643293782038),(678,14094147717),(684,1108003719121903763),(685,4612194981816908169281),(686,1724947384343765052),(688,1333127614860394513),(690,562165247730158334401667718816080211836994),(692,4612194981816908365884),(694,1004416529646256264),(696,13134545706772720951337),(697,15436906723),(698,100615985537171),(699,114856439392553120092176444),(700,732933046702085116059212627976),(705,77380587629359778128920757),(708,20771479616327491572077829284180713516),(710,1612398075388420194),(714,279807698139019523464284676127),(715,85771571175457),(717,15237519568273610039358),(718,15089914069593136472110),(721,123709488029855),(725,13909408048608418078797),(733,609136019573626447386241253544),(734,250083535267882063511752671273),(737,7181353014),(738,13577366650333441073200),(739,1720442135247331383),(740,93091014645392451370721300),(741,11363649248705133256724),(742,945894395664112099661947134046),(751,153825244208511947824550666482823995916327),(752,9076626847213997441172),(753,7932964730244871258176),(755,981897982156210240),(756,1135039063399170237),(760,13208377720165357707305),(768,140754200043703),(769,207266331369573),(770,13577312605488041173069),(773,58337607596435821894566047),(774,210013029621791),(777,10920963408737201324040),(782,51509734935509093791522631834990166022),(786,1387154319325175837),(791,108207937653510898394652755),(794,15643388477438490722354),(801,138003139313814),(803,819747495520755752),(812,14610330271413866733609),(816,15237519568273140015145),(820,1157564208629153856),(822,11363433064927097757716),(827,37783470270965980770877486),(829,4280140074941199900727),(830,32039854985043497856811012),(833,138555311210682),(838,208915598770236),(840,1396149973036711967),(845,1589837746255224926),(846,13208364209366676987945),(852,170982246301758),(855,13208364209364596613161),(867,68727597834341),(868,170427993604127),(869,1751958533056086060),(870,1787965337157812228),(873,1720506457483100222),(874,99516138307731),(875,15385147571202888736788),(876,1697892797337960480),(877,3514653),(878,3547445),(879,1333122117302255623),(880,1008926177124515936),(881,3318029),(883,309521886338974364513270726688),(884,14942340134597927993410),(885,11806425149670160670752),(888,1265537886321950728),(889,3514649),(890,3547417),(891,8412679160296561352741),(892,8228180210862131421317),(893,1724914395572043808),(894,113949449821378075852988457),(895,3383583),(896,3514655),(897,3547423),(899,262460819671553603842240454660),(900,13909340484167639949353),(902,549495783079452719),(905,136903559872598),(906,3481897),(908,3547433),(909,1769972931565568044),(910,14499618272979467206722),(911,1783483730447679532),(912,9224480048822248685746),(913,1819512527466643500),(914,14429618245),(915,72845455256526777952116878),(916,15385134060406556999730),(919,7674566190327676313649),(923,14056905428455328612372),(924,34155954856761063452778527),(926,140754199961781),(929,272377942098623948079652716566),(930,105015844151461),(935,3023129),(936,3547457),(937,3187015),(939,1616859344019447902),(940,3252549),(941,30528992813381748808515604),(943,8389599292),(945,3252569),(946,3318087),(947,77378373745326614956466321),(948,15532708012996233412658),(949,1441205211435089968),(950,4464634545523806421054),(951,1860038327513047062),(952,3318105),(953,25233924197),(955,34155954888307702462160927),(956,756685010740740136),(957,2810177),(960,1026900988382969956),(961,864771401797632064),(962,1134987379439861884),(963,1108003719927218313),(964,131951194325124),(967,3514721),(968,963850593599782998),(970,819735405523927094),(972,3416421),(973,3449189),(978,3449191),(979,3481959),(981,1876131),(982,1035908187637710950),(983,12064648055249806393410),(986,74356022284786947610296468),(987,3481969),(988,1008886589873487968),(989,7932901679850289528979),(990,15237560107816880586802),(991,563016480183476255),(992,657604719426961424),(993,122060220457095),(999,175926223011871),(1003,419247152002633912475140212972383449022470),(1004,68915560935102388437680265),(1007,1117012568181407864),(1012,115463853249954483406299158),(1013,4612194980714644938793),(1021,122060220211335),(1022,968373436358566035),(1024,1085473625552068770),(1029,4501501006575768625199),(1034,114362497958021),(1037,711654507393851420),(1040,20871848052),(1041,9150454357554480742416),(1046,123160269267102),(1053,1080963426908545158),(1057,711649014467035166),(1062,911196412728114770315097800769),(1066,127008694296791),(1068,114362498031749),(1069,123708883927080),(1070,210014103625815),(1072,11806479192864413949969),(1074,86871082803233),(1075,7748155322416967704697188575969311),(1076,4612194980716456894495),(1077,7010591510957521100935),(1079,2150128559605231334346751075393563),(1081,20771479608898944531284343423091736617),(1085,262470492037476332793191841836),(1086,9445746393866841890961),(1087,981897982156128310),(1088,342311506240749574),(1090,421967749342159459622661963987299036446724),(1092,262470492037476332793527459884),(1098,117659019255848),(1104,1135026966690889852),(1108,4612230984221419888662),(1109,9187478466033005797508),(1110,136354543026296),(1111,210014908588079),(1112,16980230240),(1113,8301967182756440096913),(1114,7932969247590541836447),(1115,7707625170971631519038723009757230),(1116,881482829618542753614930550825),(1118,1711436585662898236),(1119,562997786539687967),(1122,107598678076771388835110957),(1123,4464634519132775612448),(1129,981897982155554918),(1133,6198813155830516449320),(1134,609124836751527081486377599138),(1139,1108009217821393103),(1140,981897982156013608),(1147,138553766912117),(1150,1387177408264028189),(1152,101167217795220),(1153,122060220588179),(1154,1612350795918647366),(1156,9445818463005818880111),(1158,1116972980930379896),(1160,1616852743728062486),(1165,13134604254669603110948),(1172,13134644792563807584292),(1178,6420241645857945133211),(1183,7121262956101197283358),(1188,860288145685758111),(1190,981897982155915292),(1196,1139547611432755384),(1197,9076653869361651949718),(1198,210015110283326),(1200,287236245327382478658266857508),(1201,3383607),(1202,1720443783642275871),(1203,3416445),(1204,7010591510957722427527),(1205,115465624150921100168511526),(1208,1396149973036736534),(1209,3383679),(1210,3137917),(1211,4612208483817281257503),(1212,14094073989),(1214,9150598490336890331256),(1215,37783101291024319976439840),(1216,37783433390990833404969040),(1217,4169428086949476229161),(1218,9150310206077084893214),(1219,1157562001754161216),(1222,92367299223592),(1223,3121473),(1224,1441187618913329169),(1227,2548021),(1228,227057339318366),(1229,8191075032088662097983),(1231,127008023134358),(1232,210015110414430),(1233,11363649242107862130708),(1234,74357203052065644621316246),(1235,122060220391559),(1237,1720443783441031223),(1239,1855518784765689888),(1240,4612077867332318527519),(1242,4611978785392207069206),(1243,1112492474403037332),(1244,115462479855749),(1245,11363739315200122454036),(1246,210014103650355),(1249,8264965591174996852832),(1250,210014103388211),(1254,846777897163399315),(1255,103366442524819),(1257,968383332164452484),(1259,9150553421901131186296),(1260,1720437186975481918),(1261,6789226074075533926550),(1262,3416373),(1263,1108003719927292039),(1265,14094753691269427855407),(1267,4058707070319363227680),(1268,279804976653788186213557207060),(1269,4612208498113482891344),(1270,1860048775423967294),(1271,869298094457921700),(1272,9150409306713055330424),(1273,3383655),(1275,1026918033095172228),(1276,55314223014629288371585052),(1277,210013029646387),(1278,4612194981816908103728),(1279,1697924137312157775),(1280,9150598493085333971064),(1282,77380144848943670346776751),(1283,563017027187785757),(1284,68723033915421),(1285,68723168157725),(1286,13208332681418425950249),(1287,37783433390961692521037844),(1288,4612208471722317766688),(1289,35061247115800046077214740),(1291,208915598835772),(1293,614081130122143145027645145104),(1295,2398324455052759318560),(1296,11437445230550092947487),(1299,819742003734659205),(1302,13577312605488510509093),(1304,1337629569381580838),(1305,13208332683067693391913),(1306,1878069772278464572),(1308,15385147574505182167100),(1309,1121496924677243028),(1310,7932987261437885997188),(1311,1396149973036736550),(1312,7932955736241568268438),(1313,15385327715191205191781),(1315,210023566000190),(1316,10920927384338698674214),(1317,9334881264245931221125),(1319,1396151622304178214),(1320,1153045213557817503),(1321,8855464076159572877366),(1323,1720443784716410942),(1324,287221736446443471758726266900),(1325,7637744768021773295752),(1326,1720435537305067551),(1327,1612380482732572742),(1328,14020088513050675093573),(1329,846777897297813668),(1330,3547447),(1334,9445872513347166314664),(1335,123160269275294),(1336,170982246170686),(1337,287233222680611878381157646344),(1338,1121499673590669445),(1339,828761849185280148),(1341,1121499673590669476),(1342,1121500773102297238),(1344,1139547611433017528),(1345,1400637077774827528),(1346,963849490866184201),(1348,9187442420738211446838),(1349,62870636653085369849487502),(1351,1927609364018274324),(1352,136901412290614),(1353,136350716846120),(1354,936862535100989575),(1357,135254830145686),(1358,1711471770639220852),(1359,14430011540),(1360,1441220604597764125),(1361,1720443782971269151),(1362,1711436585461653564),(1363,1914091970952470598),(1365,287230501269325153310246961172),(1366,1720442135448969310),(1368,4612194985664729186352),(1370,3137895),(1374,13171538285660035973180),(1377,63473172402018691619650015179443634207),(1378,118210789040275),(1379,9150553435095270719608),(1381,1008892084880941089),(1382,4612194981816908087334),(1385,9150589481488032718968),(1386,4464634509785517293576),(1390,4612194981816907989030),(1391,9335169512214403211384),(1392,37783433323428588294578205),(1394,1657386792527913008),(1395,11363757365882650009629),(1397,342311508388257798),(1398,25233956985),(1399,9445746393866908999839),(1400,9445818456958974943392),(1401,14093875484396838379551),(1403,93091567993669817861308421),(1406,65894058146376852752597022),(1407,51177428023221085793878941840464576518),(1408,139104864895072),(1409,4612208498113818263600),(1410,122060220711091),(1413,1441187618913255455),(1414,8301827554674377605256),(1415,139102046715944),(1416,19647332235249081641074710),(1419,8449437547608159715461),(1420,9076626847213997645974),(1422,8523251547150365401238),(1423,139104864895063),(1424,1107986675685154966),(1425,1612345298226036774),(1426,8855301943827497287845),(1427,8781650092015765151889),(1431,6494006103054195196039),(1432,1139548711078707320),(1433,139104865599608),(1434,1720497661390233703),(1435,208915598835819),(1436,136354475212887),(1437,114362363740231),(1438,9297978754048064987190),(1439,9298194926832661831741),(1440,1720443782971244575),(1441,125355601207437),(1443,115758115495227372037423126),(1444,1711436585662636061),(1445,74960485212607560323203220),(1446,9076766473646994022559),(1447,208915598811237),(1448,68915560935102388437680260),(1450,127008492937426),(1452,869298094457921684),(1453,51177428023221085793892452638474272774),(1455,756683909819277361),(1456,62870046294216368882516103),(1459,13134604257418516668484),(1461,436884901539864605),(1463,52896666541324006669254792),(1464,108312969494662),(1465,6752265023136403062824),(1466,13135149197371475009572),(1467,1008926177124458592),(1468,1333121018260430853),(1469,15503909014),(1470,7932969250889076744342),(1473,118207567093831),(1475,15503966423),(1476,4990027413439234782682563431899199),(1477,72845418376549429549342860),(1479,135254360244374),(1483,614081130122138649675026276472),(1485,74961592138865116760277112),(1486,118211594346631),(1488,114362968227976),(1489,4612235513113841639501),(1490,1062975420302393508),(1491,1720437186975457367),(1492,9150553435095270621214),(1493,815243901531111464),(1494,74961333834901890245099640),(1495,132505782591621),(1498,13208332683068297371689),(1501,1031425481885761669),(1502,4501514520123564343376),(1503,4612194980714175078429),(1506,4612208471721982033949),(1507,1035925232349929606),(1511,13134604257418516668452),(1514,4612194980714980483113),(1516,7268863942938726662278),(1517,11806208971389683367967),(1518,139104932602039),(1522,1396180210076278806),(1524,15369650324),(1526,1472735356159115308),(1527,262469283111634195767028449286),(1530,27918278772),(1532,68727597809726),(1533,136904097587350),(1534,2924853),(1535,1108003719927685270),(1536,1396149973036736543),(1539,170427993727007),(1540,1108007568553951367),(1541,136904097587335),(1542,232751467765222564116929134614),(1543,1139516820946182196),(1544,1616828004045307942),(1545,11363757332347545362452),(1546,15369691284),(1547,4464634543874539012166),(1548,138003609215111),(1549,210014103363639),(1551,1441187619047702557),(1552,1441220604597878813),(1553,123709487833223),(1555,1116972980930379873),(1556,27649843316),(1557,4169428084750654242847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26043ed849b0ac9 0x15bc2f785d104f2 0x126633984990ce6 0xa5c2ea81c112c1) (w 0xcbe19780368937 0x24121a3c3470d05 0x16b444d45658f46 0x654528885a8bcb)) (q (w 0x21a42f245eb8d72 0x17ac41c85b31146 0x1484453839f111e 0xfde32d83f68bd7) (w 0x216c1fb85eb112d 0x12644ba8b4e8bd7 0x16b444d84998ca6 0x227444f889309ee))) (q (q (w 0x228c2f588990b42 0x149452e45f78b66 0x149414888388a4b 0x14ac28c88e90bde) (w 0x228c2d0889d0992 0x223c2f588990b66 0x196c536803717ba 0x17de2fb88a70d5a)) (q (w 0x22622fdc6051111 0x17dc44b85eb09ee 0x27604e80368bd7 0x22942fbc4f9112d) (w 0x2540a845ff8bd6 0x1f540f4886f0e06 0x17b42fc85db0bba 0x23dc5fc81eb0cce)))) (q (q (q (w 0x148444d889d114e 0x227c44985a9170e 0x12e457788390746 0x229430480a9111e) (w 0x5a42a784710bd6 0x66c40c84f301e2 0x17fc35d885b15e2 0x54627d8898812b)) (q (w 0x2562f588a5012a 0x66e2f584fb1149 0x216a2ffc5eb1525 0x225c264866311ce) (w 0x17fe0cd88990bfe 0x226c0f5c5d103d5 0x17ac452864d1146 0xfe421784f28c0f))) (q (q (w 0x104460a885b0a46 0x226404a87790c0e 0x36c0fb46078336 0x68429180371032) (w 0x22642f588a50c0e 0x181e2ff888f0336 0x1866600899715cd 0x17ac452832b1139)) (q (w 0x13c5d0461b9146 0xd2c5bd804711d2 0x20e41d1861b10aa 0x226404a8c23084e) (w 0x13242ff888f0336 0x17ac45285f70c0e 0x25429088a6812b 0x2562f588a502a2))))) (q (q (q (q (w 0x15ea0cdc10509d9 0x236a2eac5d5145a 0x15643bc45ff81d2 0x181e26484691372) (w 0x12ce42c85090965 0x226c3b9876f0f91 0x186e04a8891182a 0x110427d80471131)) (q (w 0x15b44744047809e 0x11c3bc86070052 0x13242758a9f0ab2 0x186c4474047971e) (w 0x11c2098a3d09aa 0x13ac29a88570a12 0x11e5c780f10992 0x22742f78bf91319))) (q (q (w 0x11c33186470cbe 0x1072023c0951122 0x1c6c587876108e2 0x227c5a785d5114e) (w 0x162c0f3867b0bca 0x29941838be50096 0x1f6c3cb87b10fea 0xe543b783dd13b2)) (q (w 0x144429a84d91122 0x25432d8b8f01e2 0x22942d0889d0bde 0x279a025c417008e) (w 0x12cc0b9839916be 0x224408682711072 0x144429a865b171e 0x22742f78609012a)))) (q (q (q (w 0x11e02388a50b42 0x105c023804b111d 0x29944b987e8808f 0x12e1ca87d50f92) (w 0xd84075c0eb006d 0xf76448868507e2 0x1bb430f89730da5 0x162e3f38a168967)) (q (w 0x17ac448865506c2 0x16a434187208c0f 0xb14520805d045e 0xe3430386dd05ca) (w 0x4345fd85351556 0x11342d08a13111e 0x20e432a83610cb6 0x17ac44888a70256))) (q (q (w 0x62c264846901a2 0x1de202ec5eb1122 0x103c0d089df07f2 0x8be01b865b0992) (w 0x1d443e7852d07e1 0xe6429e895d0fea 0x17ac44888a71072 0x26f202ec05d045e)) (q (w 0x19d43ed8a0712e6 0x1844307887b0d1a 0x14a41e5833f051e 0x125432a818b015e) (w 0x125632a86d6845f 0x22ac29a822f0ac5 0x1c8c37180850036 0x2041e5833f051e)))))) (q (q (q (q (q (w 0x4fc24a87490a52 0x206436d878f0286 0x19542968a8f015e 0x117442b889f1126) (w 0x132423483dd01a2 0x2162f588910316 0xf1c1c681a50c8d 0x1d1a057c5eb1122)) (q (w 0x22ac29a80af0502 0x21401b80ed1756 0x132423483dd0316 0x229c42b805d1146) (w 0x17ac44885a1113a 0xe641b8405d912a 0x23a42aa88390f9e 0x22445fd8bff0a6a))) (q (q (w 0x216264865b0bd6 0x1f3c1cc853d06e1 0x223c2a58036815f 0x20e4085810d1756) (w 0x62c04280f1015e 0x229c2f583dd1122 0x29f401b405d80ba 0x59c0a28164810b)) (q (w 0x17602e8894815f 0x194c06b85b31145 0x227c26c8c151136 0x22442d0889d114e) (w 0xda02ec05d0bd6 0x195450840d785aa 0x29d401b413f86c2 0x5162d988a48287)))) (q (q (q (w 0x253445083670bcd 0x73e0e7803682cf 0xda0e4c1c9006d 0xbd401b422f85e2) (w 0xb5618e80368503 0xda178c95b006d 0xc9401b42f385e6 0xc761bc803685eb)) (q (w 0xda17bc2f7006d 0xb7407742f985f2 0x39e073803681df 0xda070c0e1006d) (w 0x3b401b40e581ca 0xbb6176803681db 0xda192c32d006d 0xc8c01b41cb8396))) (q (q (w 0xb4616880368647 0xda169c2d3006d 0xb7419a41d383a6 0xcd61c38036865b) (w 0xda19fca63006d 0x292c01b437194f6 0xdd61ba803686f3 0xda1c3ca3b006d)) (q (w 0x29dc01b43cb8b06 0x11763da803687bb 0xda294cb19006d 0x1ff401b454b962e) (w 0x10602080368b07 0xda2f3c7d9006d 0x27bc01b460796fa 0x18465a580368c1f))))) (q (q (q (q (w 0xda30dcb59006d 0x182c01b41ab8356 0x19065d580368c17 0xda221c443006d) (w 0x33c01b41a5834a 0xe0e1c18036819f 0xda335cbd9006d 0x68401b46758daa)) (q (w 0xa2614480368343 0xda281c503006d 0x2c7401b45e18bc2 0x93e12780368cf7) (w 0xda33fc9cd006d 0x240401b4683936e 0x1a3653680368d13 0xda09bc137006d))) (q (q (w 0x1cf401b437386e6 0x10be16e842e8d27 0xda34acb51006d 0x273c01b43f987f2) (w 0xc616e80308d4b 0xda0e8c1d1006d 0x2eec01b42dd9076 0x1ace46e80368d57)) (q (w 0xda14cc299006d 0x9fc01b41a7834e 0xdf61be803684ff 0xda056c0ad006d) (w 0x17bc28540378072 0x25cc10d40398ade 0x86e3e887b70f92 0x142e08481030f21)))) (q (q (q (w 0x1ade28d852d0969 0x268c35ec5ad1229 0xeec5448345058e 0x1b061998897065e) (w 0xb1c18281dd054d 0x17bc518820c854f 0x1b0629786c08d9f 0x832368c73b13ba)) (q (w 0x1b043998715023a 0xcbc16386d1060a 0x225c1dd8a8903c6 0x4762d089170666) (w 0x47430ec39b0c39 0x28fc18280f301f2 0xb1c47889190da2 0xeec54481e3065e))) (q (q (w 0x168448b8333112e 0x19c1cd8884823b 0x82c1068295051a 0x1c5447889190182) (w 0xc140798a3f0e66 0xcbc163872d12c6 0x245c199889703c6 0x18741dd8a890b42)) (q (w 0x28fc18280f301f2 0x23c448c872d12c6 0x2a240f1832f058e 0x245c19988970776) (w 0x37444246c18b42 0x77430e839b05ce 0x3cc0f182c7147e 0x37457b41dd81f2))))))) (q (q (q (q (q (q (w 0x1c3c4b181dc8c3b 0x23c448c8115041a 0x168448b82e303c6 0x19541738333112e) (w 0xb1c360811d1242 0x4561dd8a89065e 0x245c08a812f0d79 0xeec544832f0b42)) (q (w 0x1bda08ac333112e 0xccc08a811d8b5a 0x80c08e4115865e 0x28fc1cd82a6823b) (w 0x1b3a0eec1bb036e 0xd3c3118767150a 0x149417082e7108a 0x21b429785ef068a))) (q (q (w 0x168448b81e3058e 0x148448986ad0182 0x1b3208ac11d022a 0x1cfc38f87150dbe) (w 0x246433982a70e1a 0x168448b81e311e2 0x116430e82e701aa 0x454490865505c6)) (q (w 0x1af208ac2c7023a 0x19c442411d8932 0x82c10680f3052a 0x9840ee83051836) (w 0x258c4f989730e2a 0x78c08a872d0e66 0x17bc16388f11232 0x19e2d089170182)))) (q (q (q (w 0x19e03385b9112d 0x3ce0f3828f143d 0x8c419d88af0475 0x259c09d89ff0c2a) (w 0x2fe43e887b70f96 0x199c2d587c912e6 0x22da08ac6730c9a 0x151c2a4839d074a)) (q (w 0x3457e413b8a82 0xd9c131420b8026 0x1bc42c890c8463 0x1bac24a87488477) (w 0x98e5fe83c484c3 0xbda147c4a3095d 0xa5634781b5069e 0x664139827d0171))) (q (q (w 0x112445640b986ea 0x16142e782768333 0x23b407582ed1062 0x18e431d815b09ae) (w 0x2294168831f062a 0x9de32a84110b62 0x3f40f183d30609 0x61c4bf42a78c4e)) (q (w 0x9dc1c681d111da 0x250c48f82a711ae 0x16c4452829d0b32 0x1f7a13bc8870caa) (w 0x203c13b819909e6 0x1104030823b009e 0x104402f865507f2 0x6662898609051e))))) (q (q (q (q (w 0x135c03dc07b1749 0x24340e980ed0076 0x127450d403b87f2 0x16dc45241d38926) (w 0x181409487ae854f 0x1e943db81550072 0x1fd43f787f10e06 0x16944a189d90bde)) (q (w 0xcc45282a712a6 0x24e40bf890b1296 0xb8e23880f50746 0xda401f809900d5) (w 0x37c172812302ae 0x277437987011346 0x303439d8741024a 0xb1c32b80db180e))) (q (q (w 0x29bc1d180f505c6 0x14d4485894b10a2 0x24e4418817f0abe 0x2b4a01fc91f182a) (w 0x247c264803f08d2 0x60c330878a807f 0x2dec2d4894312a6 0x8ec0278033101e)) (q (w 0x2434213844108de 0x255c50580e50342 0x14d448f852b08ce 0x258c510406b89aa) (w 0x2dec09189430dda 0x221c228846f009e 0x301a06fc06101ea 0xa406f80e51506)))) (q (q (q (w 0x11041d180f500c2 0x1f7c24288510906 0x34426a806b15a6 0x5fc284891f110e) (w 0xfe418803f00d7 0x37e28484670fbd 0x254a0c1c6bb10f9 0x21444a183610472)) (q (w 0x12d211cc95711da 0x231a171c8d30c12 0x1d8401c42ed86ce 0x174c3e4871d13e6) (w 0x15041e686670b7e 0x258c0bc43338a8e 0x16fc532822282f3 0x199c1e683590faa))) (q (q (w 0x7040e186510802 0x70e163856f0eb6 0x36c4098821180d 0x229a0e1c6510386) (w 0x70e0e1812f0b6e 0x20a449d83a30c31 0x1f2a0e1c1c31092 0x36c1b68667092a)) (q (w 0x70c40e88d90447 0x255a0e1c3ff0ca2 0x235c4188851086a 0x107450641c38386) (w 0x22943a980650677 0x48c27e85b70efe 0x1bcc39f87a70abe 0x9bc43740658e82)))))) (q (q (q (q (q (w 0x131c60681570d4e 0xe8c33985dd0bb6 0x194c14a857e84df 0x1ca214ac9670f32) (w 0x9be329867304de 0x9bc16686731585 0x299438087f500ca 0x3c423884d90e82)) (q (w 0x5ac2b7894b09e6 0x1962ed85dd0746 0x21bc43d85410a0d 0x1b2431982cd03ce) (w 0x17742ed80650606 0x2c1423883ff052a 0x3c426b840b0386 0x2f4242854f0992))) (q (q (w 0x15bc29188311296 0x19cc0628c151272 0x21441d1852112ae 0xfdc46b84f3020a) (w 0x147c0fa8513002e 0x28841534065802a 0x21441d180650e76 0xfdc46b84f3020a)) (q (w 0x147c0fa8513002e 0x1a45394065802a 0x6d445488490ff2 0x78c2b583df06fa) (w 0x25435d8183006e 0x70c2db81ab066e 0x3c408284d70816 0xfdc251854f0992)))) (q (q (q (w 0x148c05e801503ea 0x31460a806511ee 0x147c289801709e6 0xe2c33340378a42) (w 0x256205837d036a 0x15ac1ef85b70d29 0x1d4458541ab8d76 0x1a2c0d587e71186)) (q (w 0x19cc0b58095069e 0x233440e883d11b2 0x70c03288f7006e 0x2f400485230a42) (w 0x2c1425183f703ea 0x102c60a810501e2 0x54242854f09ae 0x144c00b84f3018a))) (q (q (w 0x239201bc4c90a3e 0x25141a789b50356 0x251459f8a1080cb 0x2fe41298908817b) (w 0x1aec19281d713ee 0x19ac1be80bd11ca 0x5ac1d1861900ca 0x24c4467884b0ca6)) (q (w 0xdc4a2882b1286 0x3c00485230a42 0xd2c25183f703ea 0x305408280f1160a) (w 0x54242854f09ae 0x144c00b84f3018a 0x250201bc4c90a3e 0x25144a189310d8e))))) (q (q (q (q (w 0x164149847280cb 0xd3c205809506fe 0x1f2c4b386730d16 0x2bcc49b40958cce) (w 0x1f244b980951092 0xccc4ec40958cce 0x24ec42989550746 0x25cc20583ff012a)) (q (w 0x25647b86670f92 0x236405ec3a7075d 0x2540e1c8cd11aa 0x2f44ab40958816) (w 0x19404a893912a6 0x305426b840b006e 0xd2c07880c5020a 0x7d400b83f709e6))) (q (q (w 0x148426484d9002a 0xde291851f0a26 0xe460d85d517d9 0x27cc4b9879b0f6e) (w 0x202c3ed87e10fc6 0x17bc2b78b4f0ca6 0x8ec03c40958ce6 0x11042d887fb0052)) (q (w 0x25449c841117d2 0x252c46b895312ae 0x25623884c909b2 0x24622087fb0121) (w 0x2f6264841117d2 0x2122048c4d50121 0x23aa0f3c93b0a1e 0x12c2e880218042)))) (q (q (q (w 0x1db2025c667079a 0x214c4aa83a30666 0x70c47b81e70096 0x2f41ff84d9012a) (w 0x132426b840b0032 0x1540f485ed00ca 0x135c20987891846 0x3c433180bd0122)) (q (w 0x13cc2a7834b11ce 0x12d4147848507ee 0x144c29084c90032 0x1222025c0370a3e) (w 0x15442581e90746 0x135c20987ad1846 0x250c46788790122 0x12e401b8521128a))) (q (q (w 0xd2c279804b0b66 0x239c331841f0a9e 0x1c2441c40658992 0x2565fc83a30cce) (w 0x229c05ec3a303c1 0x23dc0f3809510a6 0xe945f78c16812b 0x19cc5fc8ae1073a)) (q (w 0x20f446c888f0ade 0x2542e188cd103a 0x6ac19b409591ee 0x214405e88a48357) (w 0x16dc04a88d71272 0x148426c8111007a 0x11c42d980370a46 0x198c279804b0b52)))))))) (q (q (q (q (q (q (q (w 0x25603284c911ce 0x4bc34481ab05ed 0x2dc43bc84030f02 0x11042db841309aa) (w 0x60c43140bd8972 0x2c42b8079047e 0x2444bc845080f3 0x1e2048c41f0992)) (q (w 0x3c42d980bd0b6e 0x198c31e841f09e6 0x308c048806511ce 0xdc25c854f012a) (w 0x221c02585a90992 0x254611809110be 0x12c2d984b9006e 0x132447386630a9e))) (q (q (w 0xe540b683c680cb 0x1aec3ea85e30ea2 0x2944329866702f6 0x205c443888b0f82) (w 0x564005885f10ea 0x1540888091164e 0x148403285ed0952 0x16cc25c80370a46)) (q (w 0x16a420f854f09e6 0x132447386630096 0x78c364820a806f 0x7cc35d887f15de) (w 0x29944b3868b02ce 0x216c33387d50f96 0x228432685b70ce6 0x22b417181b1001a)))) (q (q (q (w 0x12c25c85b3006e 0x1484289851f0a46 0x12e11e88c4806f 0xdfc5a480250e0d) (w 0x1962e8896703da 0x20a03cc0371191 0x25cc1a0409190e2 0x2563ea87c914ca)) (q (w 0x2c4205ec1b70c25 0x2482088c2c706be 0x5661b0835f079e 0x27a20b3c3951305) (w 0x5660ac852f068a 0x8aa0b6c55d14ad 0xe5417f862d1822 0xbfc3d3822a8307))) (q (q (w 0x293c2f781ab8e7e 0xe5417f41b1872a 0x6ac27a41c383c6 0x6541b941ab83c6) (w 0x7a6233853283cf 0x6ec31885f10001 0x617082e5036e 0x2a520dbc36d0929)) (q (w 0x13dc48f41bb894e 0x7d61438aa083e7 0x24b4105c5231061 0x8f6476818b02fa) (w 0x1ea11fc5231259 0x2cc15b8be90062 0x1cc013803b08da 0x2c040b48411000e))))) (q (q (q (q (w 0x16a4289828f047a 0x203c49688ad014a 0x20c40b5885102f6 0x31c2934031847e) (w 0xc4125806f0f12 0x147c4568a01014a 0x5ac0bd8851101e 0x144c147823f1062)) (q (w 0xc60b485a9125a 0x6ea03dc0e30a4d 0x8ec22040c780de 0x2945cb807d090e) (w 0x1eac03d86b7094e 0x8f40b485a90822 0x5d44288189101e 0xc6018817f1062))) (q (q (w 0x148c4968c1503e5 0x2e741de88d680fb 0x166427b8943123e 0x134c07580e9121a) (w 0x24b44ab807b00fa 0x16a44a985230a5e 0x7c057417b90a2 0x154c59c401f8922)) (q (w 0x2eb42cc891f003e 0x108c05384490b52 0x10fc07180e9121a 0x38c074890d009e) (w 0x16a435b807d02f6 0x2ccc5048956803f 0xb1c03584ed083e 0x1fb4188406b923e)))) (q (q (q (w 0x14d45998957036e 0x235c3318b9b17fe 0x3144cf806b1286 0x16a44a9841107f2) (w 0x344264801f1062 0x13dc48f8c150052 0x1fec01f88d680d7 0xa40358789173a)) (q (w 0x13dc48f8c150992 0x48a035c01f0b52 0x1f607e81e30de2 0x2be09184e10621) (w 0x1c3c38b89730de6 0x7440ad831482f7 0x1d2433b8a348313 0x77c43083670462))) (q (q (w 0x11c413b817b041e 0x242c29088ad12ae 0x624476801f1062 0x254c14e807d11ae) (w 0xc403085991286 0xdc48f85a90f56 0x144407806b125a 0x11bc3c4806f009e)) (q (w 0x7c068802901de 0xdb4000417b8b52 0x74436e87a501b6 0x295c47687f50fde) (w 0x66418f838d12fe 0x242c01e804f00a2 0x36c0db40019296 0x17a457282f70f66)))))) (q (q (q (q (q (w 0x16220dbc5850b9e 0x10243438a5710ba 0x44b3897311ae 0x1e24388870f0332) (w 0x6dc0da802b0ac2 0x8ec2f7880f053a 0x16c421d8943114a 0x191423886730b32)) (q (w 0x12d44ab863b0c92 0x5ec28f852117d2 0x242c4a984110f56 0x7c41880311296) (w 0x247c2d48513051e 0x6035892d006e 0x125437987ed015d 0x1840188953151e))) (q (q (w 0x36c01b891f0b52 0x20c4290895706da 0x104400083f9003e 0x250a000c06b125a) (w 0x6000801f8b32 0x932035c2710c0d 0x1e22057c3a30a7a 0x16a460a81a101ca)) (q (w 0x22b4211803a82f7 0x144c14784410a42 0xee00084110b52 0x2bc42841999672) (w 0x235c01f81e3134e 0x13240bd8b9d01d6 0x250c0cc891f182a 0x24b42d888a50b32)))) (q (q (q (w 0xee2d489530076 0x1b740f281df0fad 0x1a2c3d187e70b26 0x19542f78673092a) (w 0x255c06d803f86da 0x229429185211062 0x16642d884171286 0x24b4289828f0882)) (q (w 0x242c2d489530822 0x2be01d80011296 0xa1c14e80b1101d 0x214429e8ab08163) (w 0x11040588bad0926 0x305420f814b01d2 0x250c2f784f7123e 0x254c20888a50b32))) (q (q (w 0x1adc4ab80af0002 0x4b2058c52d0b52 0x13dc11c891f15a6 0x14b42cc85b10162) (w 0x2c6057803b0b52 0x14f43318ba91535 0x13dc188891f0a6a 0x25cc60988d7003e)) (q (w 0x7343f387db0dba 0x2c441880db06da 0x2bc01d85a912a6 0x1d3c091401f92ae) (w 0x1a414e80f10c2e 0x229440784ed0bde 0x124c25384831286 0x107c22085990b62))))) (q (q (q (q (w 0x104460a80d11666 0x401885a912a6 0x2bc0f98001803e 0xbc43558b728063) (w 0x2c601b85f6815f 0x5420a5c53d0c19 0x146425a40b18162 0x16cc0a8c52b0522)) (q (w 0x2c4452865b0992 0x19045b588188333 0x22942f588910bfe 0x2fa444d41b78162) (w 0x11c29e81b70eee 0x16cc01b88a31132 0x17ac44885a1113a 0x20e405888a50992))) (q (q (w 0x31c58741b78332 0x96444d8b5f0822 0x226402385ef0eee 0x22742d980371146) (w 0x20e42f588910b42 0x6dc60485350332 0x132405888a50cb6 0x17401b8898808f)) (q (w 0x11e05888a5008e 0x2244323816d0bc9 0x22942d0889d0bd6 0x2bc44d405d8162) (w 0x259c1e38279071a 0x22443fa87ed0ea2 0x229417a865d0bd6 0x50a057c2d10162)))) (q (q (q (w 0xbc42dd8b73044a 0x5f405786a1071a 0xbd416885231032 0x19cc34285eb1122) (w 0x19742d0889d0bde 0x2dca057c0b1114a 0x12ac45986150e5e 0xe3409c8193014a)) (q (w 0x8d43508ba70ffe 0x25cc3db818113c6 0x1f9c3ed87e30ea2 0x148c34584711032) (w 0x17ac448889310b6 0x17bc3398047112e 0x2c445285a1113a 0x17602e80af0caa))) (q (q (w 0x17445180b10289 0x17429183f080bb 0x1a1405888a50bd6 0x2be290811280bb) (w 0x17605888a500ba 0x5bc55183990df5 0x229c40c83f10273 0x17441c85210a46)) (q (w 0x2c445285eb1122 0x225202ec047112e 0x11e02e8899008e 0x18ba02ec66303a9) (w 0x2c62f7862b166a 0x289a0a2c1b51235 0x1d5c48240098012 0x606235869882df))))))) (q (q (q (q (q (q (w 0xdd433f809d1219 0x25a4168888713b6 0x39c0d341998646 0x2a8a0ccc19913e2) (w 0x25aa0d3caa512ea 0x6de2f789f312e6 0x11040ddc029153d 0x11a0e6c4830826)) (q (w 0x6dc38741d58b72 0x15e408c89108463 0x1d1c387822b04d6 0xa6c2f781b70386) (w 0xe542d08917123a 0x2f7446441198406 0x1ab4033868c836f 0x10341da4067836e))) (q (q (w 0xb1400d814101aa 0xe3418a83170a16 0x1c8c3aa86e913ce 0x76c0ef85d30d96) (w 0x126c0bb8961108a 0x24642f78259064e 0x195c0c5829b11e2 0x245c48a80330dee)) (q (w 0x247432e80470b42 0x16b403388df0b66 0x16b40ac8914836f 0x62c2d9891d008e) (w 0x6dc17a806711be 0x564290891282b3 0x23240f1811882b3 0x11c03388df02b2)))) (q (q (q (w 0x16e42d985a1122e 0x46617486a080cf 0x1a8a0acc60510f5 0x2ebc22041b7968e) (w 0x8ae0dc82f283bf 0x9fa035c1d100d5 0x11ec22041d18d62 0x28e211cc4e9105a)) (q (w 0x2c443a486270c5a 0x78c184423b878e 0xc4455a86ae847b 0x7dc497424d8bde) (w 0x4a12cc0d103ef 0x11a137c52b0a32 0x18c44d142778b6e 0x209c20580db0afa))) (q (q (w 0x6f4264852f09ae 0x2ed419d427f8cae 0x1cec22f42938ade 0x155c2aa86e0852b) (w 0x14ac0bd89a7054f 0xfcc328864f1246 0x14ac28c8484856f 0xb8e538897085c3)) (q (w 0xdd2174c5a1122d 0xb44240831703de 0x8942dd42ff8646 0x206a181c2d1013a) (w 0x5cc423430982fa 0xcce086831f8316 0x178219bc18b1595 0x12dc5b0433b8cba))))) (q (q (q (q (w 0x22cc0ae8013028e 0x27c28b831300a2 0x5760288b60828f 0x110a189c18b1009) (w 0x198c0868b210a52 0xd16291831f05a2 0x148c1a2818b07e5 0xdc43a28b2e868b)) (q (w 0x3841ba808b0f72 0x14a44a483b101ce 0x1974042833b0636 0x62c1688871125a) (w 0xc4c18f834502d2 0x2dbc18b434b830e 0x21c4a483750056 0x39c1ee82f30502))) (q (q (w 0x21c449689c30cba 0x61c189834b0316 0xd140b482d1063e 0xd2e25d80268057) (w 0x16cc3c443738146 0x9cc1b989f106fb 0x2ca1c5c1030212 0x39c2a580870bce)) (q (w 0x145c4f8897d0332 0x28c1c583170cba 0x110a043c2d10766 0x16cc44340a385a2) (w 0x21c05180190167 0x28e0b98836810f 0xbca1c5c17310a1 0x21221cec2d101d6)))) (q (q (q (w 0x16d4427816d0b5e 0x213a1d3c5a11096 0xe9c02381c70b66 0xe9e2d0884b071a) (w 0x210c06285ad0d29 0x9cc13e834b05a2 0xe9c0d2831705fe 0xd3c1ba83350226)) (q (w 0x28c1688173073a 0xac043838b0cba 0x19ba043c34502d2 0x76c566880d0d6a) (w 0x44c4a4834f062e 0xde416a809d100e 0x202400580e70a96 0x40c2d0865d0f82))) (q (q (w 0x61c432880f0212 0xac1a282d1010e 0x203c075833a810f 0x28e0438345030e) (w 0x15c0f88b251619 0x5a41dd878900a2 0xdd41b880e101ce 0xb3c5a1815c80af)) (q (w 0x12fc2da85a70402 0x14a41ba837100ae 0x197419d8b210636 0x5a41dd82d10b42) (w 0x15e05180870056 0x10cc500808d16c1 0x27c393894902c2 0x1f7a070c4bf110e)))))) (q (q (q (q (q (w 0x80428b813d011a 0x19ec18a88b30332 0x2432046c0e1097e 0x25241ba82d50cfe) (w 0x38404680e78766 0x221c073408d910e 0xe241b9890c81c3 0x66431d8201178e)) (q (w 0x384178867b062a 0x1a0a046c08d05ba 0xc5421981470172 0x27dc11740b985e2) (w 0xdd41c1806d1516 0x25f405c83b31292 0x234003809f0262 0x5cc02b8851110e))) (q (q (w 0xd1401580870146 0x20c2015c16905a2 0x1d1419f405782fa 0x154c4a6808f016e) (w 0x424007834902be 0x27c1d880111292 0x140c123825080db 0x113412580510636)) (q (w 0x42400382d100da 0x1e04f80111292 0x1c1248255016d 0x5f42cb809f0976) (w 0x444a4833702d2 0x2092003c02b0612 0x15c0be805189f2 0x1c17880850cc6)))) (q (q (q (w 0x1e01583090212 0xc240be85a300a1 0x20ba036c02b066e 0x22401480bb097e) (w 0x25241278275038e 0xc0c1a78225071a 0x205c1dd82d1013a 0x802043c0471056)) (q (w 0x226168831b0a52 0x19742d080870225 0x19742d0808913f2 0x5f42cb85210b72) (w 0xcdc003806d00ae 0x1e0b4802b0612 0xf32015c5a3066d 0x1b632685db14c2))) (q (q (w 0x15c0be802b00a1 0x148c015c00705ea 0x58c186815e80a3 0x226297892e810f) (w 0x24942cc89230ba2 0x24ba046c92b0bde 0x23e5768667056e 0x1a8415380a51335)) (q (w 0x4343388531098a 0x24b419a83f30d32 0x22f429f85488147 0x268410d8397077e) (w 0x24bc32685d917f2 0x8d442684610146 0x53c0b485cf011a 0x23d40c383130056))))) (q (q (q (q (w 0xa6c1dd86c5124e 0x1f244b987cb12ce 0x24ac04787d10f6e 0x62c02882f5125a) (w 0x2360038323008e 0x166449186030111 0x1edc0468ae5124a 0x24ac14d808f0fa2)) (q (w 0x24b40158323008e 0x62c00382f500a2 0x113c1df875e811b 0x14400382f5125a) (w 0x20c1f9408f8316 0xbd4496808f125e 0x62c0288871000e 0x24bc04883f2811f))) (q (q (w 0x2e2c29886e08123 0x147405f808b056a 0x21c417a892d07e6 0x21c15589348117) (w 0x12b405280610e4e 0x146c0da86e115aa 0xd3c1e086110a5a 0x24bc326875f01d6)) (q (w 0xeec04785350116 0xac191804702d2 0x24b443881870626 0x62c00382f500a2) (w 0x148c18f4007811a 0x13aa003c0070612 0x1ee2015c4c905c2 0xdc3dc405189f6)))) (q (q (q (w 0x1e242d9890d09f6 0x22e27c8790810f 0x100c046c7890166 0x221a047c051006e) (w 0x23e201808f06fa 0x11a046c0870119 0x148402840a38066 0x3043ef40518f0a)) (q (w 0x112c228845700a2 0x22c2028c003011a 0x234228878509ee 0x135c29780ee8167) (w 0x169c2da80a3016f 0x1e240468407184e 0x1e1404785210f72 0x12e4147408d8166))) (q (q (w 0x28e2ab842c811f 0x37a059c10d0a15 0x154415340b98906 0x2fe0c383128177) (w 0x2b206fc4bf0579 0x195422c40ad981e 0x39e16886b281c3 0x202a077c17317b5)) (q (w 0x193c20a41318bf2 0x51e1fd867c827b 0x642011c3fb0045 0x194c03f415d8d62) (w 0x5862f7859480ff 0x11a0b1c6530481 0x7240234169855a 0x61e152804682e7))))))))) (q (q (q (q (q (q (q (q (w 0x11a0c8c5b1008d 0xc9402341998b4a 0x86610c80468393 0x11a03bc077008d) (w 0x72c023407180e2 0x86e19180468397 0x11a10ec21d008d 0x1d402341ef83de)) (q (w 0x85e10b804680eb 0x11a0f8c1f1008d 0x80c1004047843e 0x75e10181d68403) (w 0xf0a101c2030659 0x194c032421f8472 0x1e542028b4c80cb 0x132c50881af1086))) (q (q (w 0x62c1b0808d01a6 0x2434060865b0f06 0xc01b87b909f6 0xe264808d0caa) (w 0x22a046c37d1219 0x2a6a043c08d010e 0x2dd40ae408b8a6a 0x221c5bd86431286)) (q (w 0x142000c0011272 0x11040628029009e 0x42b8840b153e 0x255a000c1bd12ae) (w 0x23609580518a5e 0x38e07480e3010d 0x4ea045c0f10115 0xc442d583a30b86)))) (q (q (q (w 0x25cc3e589670656 0x3a633986670f92 0x14d4314858d09d9 0x25c43b686a101e2) (w 0x27cc3ea8a650746 0x194433387c912e6 0x198c277413b8bde 0x4ec55688cb0a6a)) (q (w 0x5762648b7b124a 0x232c29a86630055 0x182400c813b155a 0x1be445841af87e6) (w 0x232c260827109ae 0x2e1c29a86a30746 0x5740d78925084a 0xfcc30480190992))) (q (q (w 0x16640f589228033 0x574074892482bb 0x194426c8019125e 0x268a00cc3f311ea) (w 0x2f410682cb15d6 0x102c231844100c2 0x1e6436f88b9179e 0x1f543e587190dba)) (q (w 0x2494327892711ea 0x9dc3338923037a 0x43c043801b0b3e 0x2f6491864f158a) (w 0x167c492812f04ed 0x248c07880bd1196 0x741ca824282bb 0x7ae0ae8b8e835f))))) (q (q (q (q (w 0x2ec37084cd16a9 0x211c0f584b1094a 0x249432f8179180e 0x248c3278609035e) (w 0x18240d78925084a 0x24ba0bcc9230c9e 0x26ec06882bb04fe 0x1f543e586dd0f32)) (q (w 0x193c0bc892b0cce 0x620bcc923037a 0x34442389a30c5a 0xaec497827f0106) (w 0x1f5436e88cb10e2 0x1f244b987cb0f32 0xfcc327892b0cce 0x13ac241815d0033))) (q (q (w 0x1464458848517fe 0x248c438852b0992 0x57646583f30cc6 0xd840d7c089104d) (w 0x13ec04441eb86be 0x99c5f68038846b 0x211c05d8b87124a 0x25cc4588471180e)) (q (w 0x1f243e88a6513e6 0x249c32886670faa 0x13ec27c89130a56 0x1d42b688b08473) (w 0x2b1401580870826 0x8e44658663173a 0x24bc11a882706ae 0x13e448984c910e2)))) (q (q (q (w 0x8d627d892b0382 0x1f2c49282bb0331 0x194408a86670bde 0x13ec2e8892711ea) (w 0x211c09d89248473 0x6a405185991196 0x248c03d86b7010e 0x244c0df86090472)) (q (w 0x211a03dc4fb09f2 0x26e437041bf8f7e 0x96441342398992 0x198c2a684d71196) (w 0x8e428c850909d6 0x13e448984c90342 0x299422f423989f6 0x42c3ea884704ee))) (q (q (w 0x232c06280870cce 0x13ac492866309ae 0x244c2648b8709da 0x16a4491864f09f2) (w 0xf4149424189f6 0x1c8c4f980870eca 0xe8457087c907f2 0x19cc33381f70736)) (q (w 0x249c33188cb089e 0x15bc497864f1226 0x15640278086807b 0x209c13b803d171e) (w 0x1b84233852d0882 0x132426b850901a2 0x14d42d489231226 0x6841fc87b8807b)))))) (q (q (q (q (q (w 0xb64154848483ef 0x13bc3dc8b8f0ae6 0x104c2078a3d0982 0x13245ce866310e2) (w 0xd841608bf48493 0x16b4491424b8c9e 0x1684492812f049f 0x9560688c1484a3)) (q (w 0x966213804f171d 0x2d3a014c029085d 0x189c133c5ef042a 0x9ce12781d50ba2) (w 0x14d427884170499 0x132432d8c0b0216 0x75429a81fe8217 0x1ca2067c65b019e))) (q (q (w 0xc440b787ed09ba 0x9362b786530ce6 0x136c26f8aa70c69 0x15bc0678913049a) (w 0x19cc43889230ca6 0x102067c2730b5a 0x261c4ac81b90796 0xcbc30480cf125e)) (q (w 0x10647080c111c2 0x135406380a3033d 0x21c297868304de 0x33e0d081b90d4a) (w 0x8a422984a50141 0x9644ef8a6f033e 0xfbc04380cf0056 0x744056852b0d4a)))) (q (q (q (w 0x1324438852f0372 0x14d40df402b8342 0x192a050cc0913be 0x35c35284d1068e) (w 0x68426480a10f72 0x51414040a1925e 0x1ee40fb80e50816 0x2a7417940ad8342)) (q (w 0x19cc3278a9c819f 0x5163b987cb12ce 0x746222803d0481 0x140c0da891b0816) (w 0x109c06780eb028a 0x259c050863d015a 0x19cc3b987cb0f32 0x244c0d0802b125e))) (q (q (w 0x232c2c3857309f2 0x16a4491864f0292 0x6840e8402b9256 0x6fa0a2c4f91226) (w 0x11a0dfc5350176 0x1fec3e1884708be 0x8bc1f281bf134e 0x102c207891b036a)) (q (w 0x33c21380eb028a 0x29943cc8967015a 0x1f543e586730c7a 0x19a43b9892f0142) (w 0x15cc27c89130056 0x23840a488cb0b0e 0x24ac2d489230c9e 0x1ee2015c041125a))))) (q (q (q (q (w 0x2864d384ed020a 0x2ec2ab840f0079 0x283442384170142 0x1f2453289f30d92) (w 0x13e448987730faa 0x78c2d489230ade 0x140258b78807b 0x49414987610e36)) (q (w 0x55c0aa8045024e 0x1c543d38701141a 0x1cfc3a087990bf2 0x5ac36482950e86) (w 0x2ec42383a301ea 0x244c49388f50a6a 0x1160f1864f0ade 0x102c0fb87fb0881))) (q (q (w 0x173c3cc84a516ce 0x211c34c82951162 0xb8427580a10c6e 0x6e42958827008a) (w 0x72401e852f0cd2 0x232c491864f0056 0x21c449581490b52 0x244c0d084c911c2)) (q (w 0xae020892d09f2 0x29944b989c50d21 0xf61d187d50f92 0x199c31086a917c9) (w 0xf61d180f5007a 0x35c3dd850d16ed 0x1ee40fb841f0512 0x68443889a70142)))) (q (q (q (w 0x24bc32683388097 0x12c29a80bb0a56 0x13e4489803d108e 0x9240fb404b8bde) (w 0x232c5ce806b0143 0x68401586090096 0x24b427c89130992 0xae47088710082)) (q (w 0x1060a4860904e1 0x13c537848f043d 0x2dec26481f704b6 0x1dca035cb87084a) (w 0x2ec4918847012a 0x1824035840f0822 0x2dec07885a1125a 0x24aa035cb870a6a))) (q (q (w 0x232c035c06b0b3e 0x6845bd8041012b 0x168449684f91226 0xae470802b124a) (w 0x164413b82cb11f9 0x8e41878417104e 0x15bc49388f50036 0x1062d48923124a)) (q (w 0x14d442388671341 0x1ee40838903032e 0x23d422984ff0082 0x9242648b9d0cc6) (w 0x15bc09e87d50dba 0x1b43e4897313e6 0x24943b987cb12ce 0x1b62d489230ce6))))))) (q (q (q (q (q (q (w 0x121425280bd17fd 0x2b633188710dc2 0x20b420b8a5f0365 0x1ee44818ac505b2) (w 0x1b405684490082 0x1f2436e813d13e6 0x24bc3b987d50f96 0x13245ce802f0492)) (q (w 0x15bc30480c1125a 0xbe2d48923124a 0xbc465817904ed 0x304496859f0b52) (w 0xbe01588e10c12 0x4b436e8ae7104d 0x199c0df88470faa 0x194426c88f501d2))) (q (q (w 0x2ec28a40419256 0x1044928b870a6a 0x248c2e882ee8083 0x109403d8599104e) (w 0x4340cb406d9256 0x1b449280e9108e 0x23d402088cb0cc6 0x1944226892b09b2)) (q (w 0x1b628c892e8083 0xd6432c40418082 0x17440de87eb12c2 0x105c01f40bd8caa) (w 0x142435b8511104e 0x75405e892304aa 0x1d8c49285ef00da 0x10449684fd0b42)))) (q (q (q (w 0xac49388f508a6 0x1b6017892b09b2 0x17bc3b180bd049d 0x199449284fd03aa) (w 0x2f626c89270b42 0x1ee03d841f0d6d 0x195403d8223104d 0x2f4496407b9256)) (q (w 0x248a05ec92b00f6 0x16b446580f1025e 0x2f740ea892517fe 0x24bc47085a10cb6) (w 0x9c403a8440819f 0xd0446580190492 0x1f543e48a6512e6 0x3c432889230cce))) (q (q (w 0x14bc01484408033 0x120c00c8c150822 0x2ffc27588470a6a 0x248a00cc4c90522) (w 0xb9c0f182350322 0x3c406d83050802 0x1b7409684ed104e 0x211c3ea80bb14ca)) (q (w 0x232c163813b0cce 0x6432f8663124a 0x1214067892d0ca2 0x2f4497852b0dc2) (w 0x1324017892b00da 0x752014c02b10e2 0x24b2017c0fd025e 0x1592036c4f90b5a))))) (q (q (q (q (w 0x24bc0ff82bb09be 0x248c01788cb17ba 0x30449281d500da 0x244c27c892d0b42) (w 0xa601588e10052 0x27cc4b980b10f79 0x14d40ed82068057 0x27cc4b985cd08aa)) (q (w 0x2e0c0a6402f8bde 0x26ba036c97313b2 0x434042802f071a 0x1d1a017c2f5000e) (w 0x50a058c3c90b36 0xe3404289c30d2e 0x211c01789130162 0x248c49581610536))) (q (q (w 0x16b40ea85b30d86 0xeec47a80070d26 0xbe2d089250052 0x59c058c5b31255) (w 0x93c2d089250052 0x2f60ea802f1196 0x13e448980450df9 0x248c13b80290ee6)) (q (w 0x209c025892b0b52 0x11605e892d0a56 0x13245ce817b0141 0x11403589248143) (w 0x13e448980a11196 0xbb2022c0bd125a 0xcdc022892f0c9a 0x2844658395104e)))) (q (q (q (w 0x2f449684f91226 0x28404a40458052 0x2f449684f91226 0x24ac37e827680d7) (w 0x249402581bf0ee6 0x3054497892300d6 0x114075852d0a5e 0x13e448980a11196)) (q (w 0x11601480bd125a 0x25cc5fd838114b1 0x2c443a380f1022e 0xb1c0148395078e) (w 0x1dc427e404b808a 0x16cc49580f306ba 0xa426c89270096 0x16844928045058e))) (q (q (w 0x9440ea404b925a 0x114496804b0236 0xcdc02c80888097 0x16602280290236) (w 0x13b4078882112e1 0xa41ca887105c2 0x1ae02580450ca2 0x211c07a876f1851)) (q (w 0x14ac03585350176 0x12c02286510052 0x24bc1b088c680d7 0x12c328805900d6) (w 0x12e0148045072a 0x16a4491824b04ed 0x166014804500f6 0x1d240ea82bb1245)))))) (q (q (q (q (q (w 0x16cc49582210b5a 0x136449384fd0ee2 0x16449680450052 0x1464056406b925e) (w 0x24b4264852b0b52 0x12c46580450b66 0x1b842b684ea8113 0x14ac1248519090a)) (q (w 0x25633188710992 0x105c4d182131209 0x232a056c44103aa 0x16b4035804b012a) (w 0x121400c86e0812b 0x25449680410a56 0x114438806b0112 0x6602588cb0cc6))) (q (q (w 0x12c46580590121 0x1060148019063e 0x1c3c4ee8b5b00d9 0x6f40f282110e22) (w 0x93c14d85ef02ee 0x249c47a892b03aa 0xccc08f8121008a 0x12c46580290032)) (q (w 0x10449685a1124a 0x66020892d0b66 0x244c27c85b31259 0xd440d740418032) (w 0x24ac014804517aa 0x13e449681d50082 0x24b412780191226 0x6600c891309f2)))) (q (q (q (w 0x1e1c08681c31195 0x1b0c339866f043a 0x6401483bb125e 0x24942f786090cb6) (w 0x132430481510b42 0xb40dd40418cb6 0x10602080b0805b 0x2a7c45580c51349)) (q (w 0x2e3a022c65b0992 0x6ba025c65b086e 0x211c1cc811108b6 0x232c014831f01e2) (w 0x104022804b020e 0x196c12c87b910e2 0x291a02cc019005a 0x299432585350fea))) (q (q (w 0x10dc51085730a22 0x232c02c81d502f6 0x1140258107019a 0x1ee402088470732) (w 0x196c492802d04b2 0x6401488710b42 0x10f40fb40418992 0x45c588404b8032)) (q (w 0x16616383951426 0x1002035c1eb0051 0x19440358059023e 0xa4020892d0096) (w 0x92c0ae892e8097 0x232c05080291246 0x9c45ff84ce80b3 0x16a403d802d125e))))) (q (q (q (q (w 0x28433184c90032 0xc6410b8a4080db 0x41c16c88c7071a 0x1d403b87b9017e) (w 0x1944036805900d6 0x12c46586630142 0x10449680190052 0x201405f80c28083)) (q (w 0xe54038806f03c6 0x14c49281a91196 0x1324020804f0862 0x10600c80610052) (w 0x140418c827b0401 0x83a025c2d9020e 0x93a029c29b0462 0x24b4014882706a2))) (q (q (w 0x14bc020891309f2 0x24b449785b31256 0x166020891309f2 0x307c091841b06a5) (w 0x209c19b8a0d0bf2 0x248c297856f03c2 0x1e9c37987470b52 0x1cfc3a089631256)) (q (w 0x3f40f1830700a6 0x16401788cb072a 0x18449388f5125e 0x168449280290032) (w 0x10448984f9125a 0x248c26f8b2280b3 0x1e9c3fa85a91356 0x14c39f8a651256)))) (q (q (q (w 0xe5407e81e3060e 0x2494014801900c2 0x244c27c892d0b42 0xf1a029c0590082) (w 0xb642ba8b89066e 0x76c03780730f72 0x1c444c8820d100a 0x1840de82c10e92)) (q (w 0x22fc423865d0032 0x14c465802f06c2 0x10448984f9125a 0x24b4127802900b2) (w 0x66020891309f2 0x244c27c81d51259 0x292200cc0190082 0xbe14685c504d2))) (q (q (w 0x15ea029c1e30361 0x2af432a85dd0382 0x16632a836b0bba 0xc7415c81ef01cd) (w 0x4c006808680d7 0x144c2a9800d802e 0x15ac289808e8027 0x1b65328a20802f)) (q (w 0x86c0f8810f0531 0x1ee14d80ee80ef 0x21a044c5190019 0x2e00a800b0022) (w 0x32008c4fb0081 0x1554006401588e2 0x24601b89228083 0x12a04ac0370031)))))))) (q (q (q (q (q (w 0x12e32d85a1001e 0x1ce2050c5ef0231 0x11d40ac40b18a7a 0x25cc3db82af1836) (w 0x17bc396873313e6 0xabc10240bb8ade 0x1ec42fd8970817b 0x2f43d489f314ca)) (q (w 0x2ec172836906ae 0x195c2f782c701b6 0x1a6c2b140bb8ade 0x124c05d85370cf2) (w 0x1d420980f10882 0x12145d6893909da 0x149442885570062 0x242c4a584d90bde))) (q (q (w 0x11c44a9894302fe 0x1d440a40bb8016 0x2ffc2758ac70172 0x2ec46b8663090a) (w 0x132428c84cf0a56 0x664496800b1062 0xc424c89388173 0x252c26c89430177)) (q (w 0x2e44ab81991216 0x2e62978953125a 0x242c4a584d90175 0x255c0cc894312a6) (w 0x2e613b892d0172 0x2ee296851b0019 0x2fe1ac836b0e3d 0x1124416830f1735)))) (q (q (q (w 0x2b4c5c340c18992 0x301c1c288511286 0x268c396896313e6 0x30e0188939058e) (w 0x2ffc27581cd158d 0x198c28c84cf090a 0x255c29580c311ae 0x36c0188939177e)) (q (w 0x13244a980b91062 0x5d42b140c38016 0x14d4569804910a2 0x3745c389290a5a) (w 0x1f8439b89430f36 0x252c26c8b4f0932 0xc449c85d11216 0x1ecc01780bf0eb2))) (q (q (w 0xaec3f587110f1a 0x24e40de852f12ae 0x24b44a580c30062 0x250a017c9530172) (w 0x2b4c46b8b87003a 0xc449c865715be 0x107c00040498a56 0xe94599800185ae)) (q (w 0x27ec24984970d3e 0x268c2b1862d0592 0x1e644b987930cda 0x1bbc37686f513ba) (w 0xc449c86570c12 0x2cca061c53d0d0a 0x3d446b866317fe 0x2062c4c901e2))))) (q (q (q (w 0x1a7c1d28b3308ee 0x12f431682c913f6 0x203c33689a30ac6 0x27743cc89730f26) (w 0x1bbc37686f50186 0xc449c86570c12 0x2b1a000c53d0d0a 0x2ccc2428bff10b2)) (q (w 0x4bc46b86630a32 0x203c25e859f1286 0x314000812300d2 0x2e4476804910a2) (w 0x24b40bf84c90c12 0x14ac018893901b6 0x6005802f1062 0x284c4288adf11ad))) (w 0x5fc000835f16d6 0x24e432b80db125a 0xc8310062 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76473708684610379738710069),(1,968354193227153461),(2,1769950938648330244),(3,100609676443681),(4,100066162565253),(5,163),(6,14631420108),(8,15034146937),(9,123710025072799),(10,14631403599),(11,140752589668512),(12,1835104),(14,287235942837641611328084156457),(15,138555109974136),(16,16107044928),(17,3911115110478942609429),(19,7674638256168252850309),(20,15033172032),(21,8377244297791732624505454516256818),(22,14429528197),(23,9150666047630238220341),(24,16644874360),(25,1026874047126208553),(26,138555176222816),(27,1843415),(28,108210888641608759284252750),(29,136354810757172),(30,66527835906079),(31,20771479608898943904077023370692239380),(32,1004420928229703839),(34,616561847343000542426665476228),(35,6789194543930004275240),(37,9187446923794593243177),(40,136349978951800),(41,4169428067157797150761),(43,1116978477548445729),(44,4612235513113841410093),(46,886432171444276624987261878375),(47,114362363994247),(50,69288544861295685473106181585528750109),(51,139104932773974),(53,74356059200793091890380840),(54,15975344272682642645023),(56,9195020328),(58,9195003944),(59,968374534258720808),(60,123707272642614),(61,11806425149669825126431),(62,255041944258722998246069927944),(63,1032479775422553786822154231825),(64,1441214007528095761),(65,1139528915506970783),(66,1121500773102043188),(67,9798992004),(68,16980230348),(69,135254359400471),(70,74959193634231439591907359),(71,15101280465),(72,125358754791520),(74,1761376),(76,389300641935207681905832873525591345864708),(78,846777896961876020),(80,4501514520123564228670),(81,118211392823431),(84,1013416031312355440),(86,41376440595316669138743227880762130452),(87,16711950460),(88,34155954870271862334890015),(89,824246153117728854),(91,9334998364980719419445),(92,9150593985082022076456),(93,1687709),(94,487303127007551872439725255637095915380780),(95,14610384314609596538926),(96,614085967264470325818385735800),(99,113812608000135),(100,107599010140683813456879657),(101,67102393472023290514137230),(105,4612208471722452025376),(108,1823994134915096582),(111,8892344059556766269576),(112,1387177408666705956),(113,10537312390),(114,10000425012),(116,2535600817008984061928380373155871),(117,10537312308),(118,10000310324),(127,1396163717401862163),(128,10920657160113913782293),(133,5050852353585941162674566208086057),(137,138555177050236),(138,37783396483990237702078530),(142,5050849867429181382876534323986498),(149,563003284097769503),(150,1080985970789310621),(151,3800484172986658922518),(152,549495786166476847),(153,623979815212817127169307402387),(155,421988520639291050457201501006548221460502),(156,4612077867333123825693),(158,15385147573954419638317),(159,562985691240636448),(160,2150190453584585897409895756611588),(161,1121499673590276148),(163,3911115110478942609412),(165,210013230948383),(168,9335160518761191719071),(173,106115288719412),(176,34155954888292308963631135),(177,37783433354955435490443284),(180,106114751766568),(182,4612194981816908103740),(183,4501514517374651056198),(184,10330316304961767612424),(185,95118829191208),(192,77380587633869427754631340),(193,495452588222111782),(194,37783433390982034291671069),(195,106114751782952),(196,69218124440399974285623348),(198,37783101291044110716018729),(199,15385147566807593689129),(200,1876008),(204,1892392),(205,999917328065093779),(208,14429495348),(209,1391642524783001622),(210,1121500773101920308),(211,37783101282029215551029279),(213,4058747601066272399401),(214,170427993702431),(219,36875705765372818387845142),(220,139101174472756),(225,4501501006573352706089),(226,10773132750418941878276),(227,37783101291024319976538153),(228,106115287646248),(229,90718635196456),(231,95118829854772),(233,5030473384961714991453310915715153),(234,2039848),(235,1026915284114505769),(236,123159664599126),(238,767554863326373502959562833957),(239,8892312537111576248453),(243,72846082535910471099473972),(244,1135030266031120540),(246,1878069771338817572),(247,100617059360808),(248,100616522227752),(249,136353804124257),(250,1441249195926757405),(252,9076838540037728886919),(253,8523251547150365376647),(254,562997786539589663),(255,4612194981816908365865),(256,1035923583015108649),(257,864792845494951977),(260,1134993975838253151),(261,136354542321692),(265,2941237),(266,943345372953688209717109497897),(268,11879620648),(269,101717106917416),(271,594278926931011600458341023880),(273,563016481659854877),(274,1135012671898640540),(275,1769950940997263366),(276,105015575683230),(277,9334921797192131969076),(278,15348254081409558028336),(279,846777896962129972),(281,14056927926662725967904),(283,102266259734690),(285,309517653216830649460676886550),(286,37783101291036414134525983),(287,136349978919008),(289,3800484176835083935785),(290,68723033800733),(292,8412724222138808459360),(299,1135037413527748797),(303,1400681613432176678),(304,309519164374096156698660306964),(305,1607853790005067805),(306,136355548889175),(307,37783212016548400759349289),(309,1441187618577842208),(310,10957829906074121445417),(312,1080982120351064196),(315,1974312),(316,1711436586065731685),(320,828760198978109492),(321,131956495745052),(325,74357129229057802106028178),(328,1108003719927685279),(337,4612235486722341052457),(348,869298643609600052),(351,563003283426680863),(352,15385147562956551528489),(353,13245325257006199382081),(360,12282388532),(361,12550823988),(363,33854018585804027250196524),(365,11437445226701668032534),(369,4501428926438655303702),(372,136903559790678),(373,15385071001762416369684),(377,846777896961998900),(378,136901614297140),(379,846774597487591476),(380,846777896022474804),(384,96718677764131257546350633),(389,564558692109422070631152033820),(391,13825712261),(392,1720443784716410974),(394,855785096552431766),(400,8523265057949247488175),(403,3726535069304258691113),(405,563016481458937918),(407,136902151184436),(408,4612194981816908087344),(414,1396149423549374486),(415,846777897297674292),(420,981889732597473426),(424,4169419059958408093725),(426,2535563672459985595237813312790574),(433,35063018219430295808540720),(434,68009752068149049088393352),(443,77380144655275139454468148),(445,131951932645510),(447,1878069771674361924),(450,13208377720165559099433),(451,1121496923536261172),(456,34155880939180379420876841),(457,1441187618913443871),(463,136904298733751),(468,869299742987010207),(469,279804977834532935916308471840),(471,13134644792563942072388),(474,31133566403653505653219348),(475,279807395833728110513388732462),(478,4612194981813821022239),(482,1387177408263913501),(491,1153045214363517088),(494,828760199582089268),(501,37783101282017120587538480),(506,633883637574033570398586331237),(508,13154541620),(510,196828688343107),(511,1491011),(518,178125984538628),(526,1468220762757849094),(533,11806479219254303727645),(545,6789203555527171481652),(547,1010270297401675909507230244912),(552,932334193106534532),(558,74356022284786945529905204),(562,7896071240446439505981),(564,14094540948),(572,2535603292889062664220725773901865),(574,210015110160455),(578,981902929958592674),(586,1878069768117198868),(588,309519165886922851918858076226),(592,1896106156053831718),(601,5699990996772721935659612351742014),(602,131956026753228),(609,138555176222820),(615,16980508878),(616,1108009767845380243),(625,125732085710601214736392230),(626,13208364209366274596947),(630,122060220711062),(648,136904097587398),(658,495449289016123423),(678,14094147717),(685,4612194981816908169281),(688,1333127614860394513),(692,4612194981816908365884),(694,1004416529646256264),(696,13134545706772720951337),(697,15436906723),(698,100615985537171),(699,114856439392553120092176444),(705,968361341596360756),(709,237502901157948),(718,15089914069593136472110),(734,250083535267882063511752671273),(737,7181353014),(739,1720442135247331383),(740,93091014645392451370721300),(741,11363649248705133256724),(751,153825244208511947824550666482823995916327),(760,13208377720165357707305),(768,140754200043703),(773,58337607596433072041746484),(775,869298094457782324),(781,869298094457651252),(786,1387154319325175837),(816,15237519568273140015145),(826,84672462872628),(833,1112492474402766900),(846,13208364209366676987945),(850,103366442246196),(853,1031425481684066356),(859,16107815069),(862,136903559774294),(867,68727597834341),(868,170427993604127),(869,1751958533056086060),(876,1697892797337960480),(878,3547445),(879,1333122117302255623),(883,309521886338974364513270726688),(884,14942340134597927993410),(885,11806425149670160670752),(889,3514649),(890,3547417),(895,3383583),(896,3514655),(897,3547423),(902,549495783079452719),(905,136903559872598),(908,3547433),(909,1769972931565568044),(913,1819512527466643500),(914,14429618245),(916,15385134060406556999730),(929,272377942098623948079652716566),(936,3547457),(940,3252549),(943,8389599292),(948,15532708012996233412658),(949,1441205211435089968),(951,1860038327513047062),(955,34155954888307702462160927),(957,2810177),(964,131951194325124),(972,3416421),(973,3449189),(979,3481959),(987,3481969),(991,563016480183476255),(1007,1117012568181407864),(1013,4612194980714644938793),(1024,1085473625552068770),(1041,9150454357554480742416),(1068,114362498031749),(1072,11806479192864413949969),(1076,4612194980716456894495),(1077,7010591510957521100935),(1081,20771479608898944531284343423091736617),(1085,262470492037476332793191841836),(1088,342311506240749574),(1110,136354543026296),(1113,8301967182756440096913),(1114,7932969247590541836447),(1123,4464634519132775612448),(1150,1387177408264028189),(1154,1612350795918647366),(1160,1616852743728062486),(1172,13134644792563807584292),(1183,7121262956101197283358),(1200,287236245327382478658266857508),(1201,3383607),(1202,1720443783642275871),(1203,3416445),(1209,3383679),(1211,4612208483817281257503),(1215,37783101291024319976439840),(1218,9150310206077084893214),(1219,1157562001754161216),(1223,3121473),(1228,227057339318366),(1232,210015110414430),(1233,11363649242107862130708),(1234,74357203052065644621316246),(1235,122060220391559),(1240,4612077867332318527519),(1257,968383332164452484),(1259,9150553421901131186296),(1260,1720437186975481918),(1262,3416373),(1269,4612208498113482891344),(1270,1860048775423967294),(1272,9150409306713055330424),(1273,3383655),(1277,210013029646387),(1278,4612194981816908103728),(1280,9150598493085333971064),(1282,77380144848943670346776751),(1284,68723033915421),(1287,37783433390961692521037844),(1291,208915598835772),(1296,11437445230550092947487),(1305,13208332683067693391913),(1306,1878069772278464572),(1310,7932987261437885997188),(1313,15385327715191205191781),(1321,8855464076159572877366),(1323,1720443784716410942),(1325,7637744768021773295752),(1328,14020088513050675093573),(1330,3547447),(1344,1139547611433017528),(1352,136901412290614),(1357,135254830145686),(1359,14430011540),(1360,1441220604597764125),(1362,1711436585461653564),(1365,287230501269325153310246961172),(1366,1720442135448969310),(1379,9150553435095270719608),(1382,4612194981816908087334),(1390,4612194981816907989030),(1392,37783433323428588294578205),(1398,25233956985),(1407,51177428023221085793878941840464576518),(1408,139104864895072),(1409,4612208498113818263600),(1410,122060220711091),(1423,139104864895063),(1432,1139548711078707320),(1434,1720497661390233703),(1435,208915598835819),(1437,114362363740231),(1438,9297978754048064987190),(1439,9298194926832661831741),(1440,1720443782971244575),(1447,208915598811237),(1459,13134604257418516668484),(1461,436884901539864605),(1469,15503909014),(1479,135254360244374),(1486,118211594346631),(1489,4612235513113841639501),(1491,1720437186975457367),(1502,4501514520123564343376),(1506,4612208471721982033949),(1511,13134604257418516668452),(1514,4612194980714980483113),(1518,139104932602039),(1535,1108003719927685270),(1539,170427993727007),(1542,232751467765222564116929134614),(1545,11363757332347545362452),(1546,15369691284),(1548,138003609215111),(1551,1441187619047702557),(1552,1441220604597878813),(1557,4169428084750654242847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6f4000824512ad 0x2e441880311272 0xa4418780868003 0x13243318575173a) (w 0xa4418789d68093 0x744a1865f16f6 0x195c264804911ae 0x2b1a00ec0311272)) (q (w 0x1f7c2068bff0036 0xb5c27f87590ae2 0x125c4d0887b017e 0x27ec2b185db074a) (w 0x25cc3c989a30d0e 0x1bd44ee879912ce 0x242c4a586ef0dda 0xdac1ac853d0992))) (q (q (w 0x195c0de8673141e 0x269454d401b8cc6 0x48a05fc4c90cc6 0x2164030880f0036) (w 0x104c20f84a50882 0x2fc0788ac7061e 0x255c15f88d70182 0x7442881750a5e)) (q (w 0x2e449680311272 0x6e000802f0c12 0x12446b813f00a1 0x144046885080a3) (w 0x24b400d80518316 0x52c0a0401b8002 0x23638887ed041a 0x141438786ff02a5)))) (q (q (q (w 0x2204394820d012e 0xb7c2ed81410046 0xb040c780e10ae2 0x16404689dd0f32) (w 0x1844a1880f0ade 0x12940ef859f10b2 0x104c2298471083e 0x2fc0788ac7061e)) (q (w 0x5d429e82bf11ae 0x6f400e867310a2 0x14bc49c89570cae 0x24b4485894b0062) (w 0x14406a80dd0c12 0x2e449680010036 0x2c11b4001805e 0x7600583a88037))) (q (q (w 0xdda011c00b0571 0x2c228402f8016 0x14600584428063 0x121202cc00b1001) (w 0x2c51e408d8016 0x20e0058082812f 0x62205cc00b03cd 0x2c4e940bf8016)) (q (w 0x11600580448183 0x5c2005c00b00d5 0xdc000406b80d2 0x30e10989a28003) (w 0x263c18040c5870a 0x3361b08399142e 0x285a018c0a30061 0x19540c583610466))))) (q (q (q (q (w 0x20bc5b5884e819f 0x2d3c01587da81ab 0x2122015c6730ade 0x1954163802b057e) (w 0xffc24c88cc8057 0x75400040d78b86 0x132432d815081bb 0x19e41db82ea81c3)) (q (w 0x17d439d89310686 0x16b460682e30be6 0x149460380f50746 0x1684425853d02ea) (w 0x39e17d83ff058e 0x2122061c0c30d39 0x16b405882c7018a 0x2c440940c581ce))) (q (q (w 0x31406d852f1056 0x31601085a101c2 0xb6a061c2c70185 0x22e4b186610116) (w 0x25142f780c30985 0x1adc41940e78b42 0x132414880e701b6 0x251405888530cb6)) (q (w 0x401080c50b42 0x40406140b181ba 0x17bc0de826d025e 0x1484492892303c6) (w 0x168405880350b5a 0x2c606e80210002 0x212c061c2910d6d 0xb1c50482bf1056)))) (q (q (q (w 0x1ba412f40c58992 0xb9c39185d703ba 0x1cb41cd8b370d0e 0x6ac151870d0fb6) (w 0xb1c2f786730116 0x78c32a82fb07fe 0x39e32d85a1018a 0x82077c0f90839)) (q (w 0x30c01540e781ce 0x3054062818d1052 0x36c32d85a10992 0x8400080e701a2) (w 0x209a015c0b101ba 0x305408588fd06f6 0x22c49188470e5a 0xdc492818d077a))) (q (q (w 0x84163865b0b42 0x37400080b10056 0x34439289288057 0x17443f081630f36) (w 0x19cc49881bd169e 0x233c5ee89450b5a 0x238a045c5a111ca 0x2c649d88cd17ba)) (q (w 0x1162648045016d 0x15c431689990f2d 0x24022840b076a 0x14f428c800d17fe) (w 0x13242af865b107a 0x104c42c821e8013 0x14441388483005a 0x1464267808d17fe)))))) (q (q (q (q (q (w 0x196c29580e10012 0x132401085ef0abe 0x10e428485108013 0x8240b7404583d2) (w 0xb143168417116a 0x104c02280ad0882 0x12c001802d0a9a 0x23bc46c8329173a)) (q (w 0x13242af80210012 0x52004c5ad0162 0x1d8428880390a12 0x24141fe8227082e) (w 0x1e5c38c89f30dbe 0x11a420585710f3e 0x6f400480d1153e 0x136426485ad0162))) (q (q (w 0x26010808b0042 0x5647c803f1051 0xe60de85d102c5 0x104c0228b3b0029) (w 0x12c001802d0a9a 0x1a1401c88e30652 0xe2648b9d0ce6 0x2e3c16c84d10119)) (q (w 0x11a420980970f12 0x2e7400180d1153e 0x16842d6857301ae 0x157c26c85c30cb6) (w 0x2426480210116 0x5601b88ca8013 0x54300803711c1 0x249200ac009130e)))) (q (q (q (w 0x2332016c5a1006e 0x19542d68a5308f2 0x9240688a9e8073 0xe42d680370006) (w 0x170c010802d0bde 0x2400a867309b2 0xe06e80010056 0x1edc1db84470b01)) (q (w 0x14ec29b859d0f32 0xc9c2de87490e9a 0x6f432b83910756 0x24f4498818b0ed6) (w 0xffc163829b00a6 0x24da004c39505f6 0x2400ac9410486 0x2f540894009872a))) (q (q (w 0x2494498802b9502 0x2400a85a100a6 0xbec10185ad072a 0x261dd865b0b42) (w 0x236461580e11079 0x235446780cf0536 0x2cd402e40158b42 0xb62f789f312e6)) (q (w 0xd444a2852f1055 0xe62d08931019e 0xfe42480e11275 0x116070852f1025) (w 0x11442980491065 0x30ac067803f06a2 0x542d680390536 0x14bc06a40398012))))) (q (q (q (q (w 0x124417403f8106 0x25540958245109e 0x16b449b81bd007e 0x37400480150072) (w 0x233200ac0030002 0xeec10188cb0056 0x23d40b088468057 0xdc04880e1124a)) (q (w 0xc00a85ad0b42 0xb201cc00101ba 0x71c42487db071a 0x19cc0668931142e) (w 0xd432a8bd506c2 0x16842d6802b0072 0x406e80090cb6 0x24aa001c003002a))) (q (q (w 0x16cc00a8003006e 0x2c7c4ab40018002 0x7ca001c001123e 0x150c0b740098002) (w 0x250a00ac6730832 0x1fac0cc402b8332 0x1a1400f893912a6 0x148c014402d8006)) (q (w 0xb41b6883109ee 0xc4a18001123e 0x2e8c01281468053 0x15bc4f583af179e) (w 0x252c00f89390ba2 0xc442a186730d0a 0x1f6c3f089730f36 0xb632a8001123e)))) (q (q (q (w 0x7e5a7801f1271 0xc0148685005a 0x259c00f402d92a6 0xa40168ba70fda) (w 0xc3428001123e 0x280400b401f92a6 0x24b40c980298a3e 0x203c000891f09ee)) (q (w 0x1f9c42887510102 0xd8450b86bf12ee 0x1a1432a801f0776 0x254c000891f0006) (w 0x261435d80288007 0xc0a78009125a 0x9dc001401f91da 0x5c24688ac8053))) (q (q (w 0x18440780df033a 0x1cd4379812300d6 0x5ac01481bd078a 0x148c49c883101b6) (w 0x148435d89570b52 0x214407b8009125a 0x448f88ed003e 0x6f4507401f8006)) (q (w 0x16a413b89390053 0x14844ab86550ce6 0x448f8539125a 0x36c00f835f0006) (w 0x14e411f402d9062 0xb6000802d123e 0x1bba01cc0091601 0xfe06d835f092a))))))) (q (q (q (q (q (q (w 0x255c32a86dd0b15 0x20c400f835f0072 0x139c3bd8aa0808b 0x48c03180430542) (w 0x2bfc36580fb0e56 0x11431285cb0b92 0x2aac1cb838f007e 0xb4304894b1216)) (q (w 0x36c00f835f00ae 0xe44ab86551062 0x448f85a91272 0x2449685230006) (w 0x260b4801a8007 0x250a00fc52112ad 0x242c20b842110e6 0x47448e402d9296))) (q (q (w 0x168448b891911e2 0xc00080671242 0xfe0ea80028073 0xe600c84f70071) (w 0x10e2a2893f07e9 0xa022c5210069 0x1af2024c039015e 0x448b88c9031a)) (q (w 0x15da000c0030b42 0x304c36e87e70b5a 0x36c1b685a1119e 0x304c07e81a28097) (w 0x322029c2c703c6 0x2a4402ec1bd04c6 0xdb406d804b00a6 0x84001803f0002)))) (q (q (q (w 0x16b402e88e28003 0xc1cf85a111ca 0xe40108001007e 0x5f413040018092) (w 0x124000836d01b6 0xa449b4001807e 0xdb432a86730b5a 0x12401f800101b6)) (q (w 0x16b441440018006 0xe7c40e81d5031a 0x148441985a11056 0x16b418540298006) (w 0xfc02480390052 0x60018001105e 0xa628c80c70019 0x21a01fc4f70031))) (q (q (w 0x21a024c07500e2 0x148c01c404b8212 0x600185b30002 0x88a001c0451195) (w 0x248201cc0010ca2 0x61c00440458a42 0x14e29580888013 0xdc02ec0451225)) (q (w 0x252030c4fb0032 0x13ec000406389f6 0x25427c805c80cf 0x23c2033c0670002) (w 0x147c0094075806e 0x155c0204013802e 0x1060ca8012802f 0x212c48b85510259))))) (q (q (q (q (w 0x148c41240819056 0x29842ed8b668107 0x19c01c80828113 0x13ec00c4039806e) (w 0x13e4000803900cf 0x66c04340018002 0x104c04685570146 0x132426b851900a6)) (q (w 0x13e403040398a56 0x1862d680010076 0x70a041c9d710a1 0xdc48e408b8bde) (w 0x20bc0758c14811b 0x24741ca88c706ce 0x4030864d0b52 0x16a4141892a8123))) (q (q (w 0x246048818b02fa 0x24414d86d915d9 0x204492409580c2 0x18430486730116) (w 0x2a8404a818b0b32 0xa6c3ea875100f6 0x644030809115da 0x16a4010407b89f2)) (q (w 0xdc07588268103 0x3ba045c001182a 0x18c438d83050ec2 0x164c2c785d908fa) (w 0x17bc1cd83a1022a 0x246448b81e30656 0x1f5453282fb07fe 0x2bb43e4897313e6)))) (q (q (q (w 0x1664030808100c6 0xec27c819100f6 0x1e403340638002 0x19a031c4f900c6) (w 0x22c41240798a46 0x21c02f80be80f7 0x1aac1fc808f0166 0x56c2088513108a)) (q (w 0xdc48b88df01d2 0x199c3ea87510856 0xb442cc80610c9a 0x1ec000808d00ea) (w 0x64427d80670b52 0xec27c806300f2 0x2ea01dc5ad0002 0xc600085830062))) (q (q (w 0x21a02fc29b03f9 0x73a030c06f00e6 0x411740638002 0x1d6000828080e7) (w 0xcba03cc00105e5 0x40ad407b8002 0x22e00082f68103 0x3aa047c00105f1)) (q (w 0x407240918002 0x25e00080ec812b 0xb42051c0010389 0x416940ad8002) (w 0x2c600081b8815f 0x212059c001067d 0x41c340858002 0x2ee0008142816f)))))) (q (q (q (q (q (w 0xba011c0010045 0x41ee402f8002 0x30e000860e817f 0x182a062c0010c35) (w 0x401940c78002 0x14600080508067 0x272064c0010349 0x433a409d8002)) (q (w 0x33e00081a0819b 0x4da06ac0010d05 0x435240d78002 0x376000845c81b7) (w 0x2e206fc00105e9 0x403240b98002 0x38600081c880cb 0x72a072c0010455))) (q (q (w 0x400340e78002 0x3a6000821a800f 0x1da075c00102e5 0x400540778002) (w 0x2e0da808a8003 0x247a01ac03512ad 0x894100408b85d2 0x3be13b895281db)) (q (w 0x13ec47640118022 0xec019801081e7 0x4427d891e8023 0x269c04340118032) (w 0x33c01840f9819e 0x25400b80f88063 0x61200bc0390a56 0x20c44ab86730ca6)))) (q (q (q (w 0xec49c8031002e 0x36c04e80868063 0x25404b80868073 0x25c073807481f3) (w 0x4060ec891e81f7 0x21c04a810701b9 0x2b4074807701f6 0x11fc05e40958cc6)) (q (w 0x2994381833d02ae 0x27643bb89110fea 0x252c4a185ef0ade 0x66401d83951272) (w 0x62c13582970066 0x14f43b787470726 0xec42888d701ea 0x19c46b83950062))) (q (q (w 0x4600c81010022 0x4600880f311c1 0x6401d80330129 0x14a008c1010022) (w 0x13b406a84d50ada 0x36c0608049171e 0xc606780e10162 0x3840b480eb008d)) (q (w 0x61c0cf83ec808f 0xd3426a801b0052 0xa2c5828c1901aa 0x16c02380c10992) (w 0x12406780870062 0x2c406d8519026a 0x6a014c01701c2 0x23c0578219050a))))) (q (q (q (q (w 0x122c22084d501ca 0x30402980290906 0xc402d804700aa 0x36c02480cf010e) (w 0x23a00dc0e10162 0x401c402981ce 0x384056866300ee 0x21c04b80288003)) (q (w 0x2594041402981b6 0x1f6c4a1897316f6 0x235c07782790932 0x24e44a5890b0002) (w 0x4406789570ce6 0xec033891f125a 0xec033892d0066 0x250c4f6878a808f))) (q (q (w 0xf640e981990ac6 0xe34058818107b6 0x2ef2024c03b12a6 0x203c1db8943093a) (w 0x49c05a825d03f2 0xee423884830252 0x2cc460c81b70012 0x18dc31f86710d02)) (q (w 0x9dc04989530092 0x1c4078838d0452 0xa4018801b00aa 0x24e448580e10002) (w 0x5fc29580cf0162 0x214429e852f1062 0xcc01d892d002e 0x11c033891f125a)))) (q (q (q (w 0xcc0ea803b0022 0x91c0eb40018076 0x600080188013 0xc52008c1e30305) (w 0x5e07481ef0766 0x6607481f110d5 0xdc000c03f0001 0xc601d89150037)) (q (w 0x1442ba804b002d 0xc2019c0ad01f6 0x16cc49c403189f2 0xc601d89370062) (w 0xb5c43d864f0111 0x9a431882cd027a 0x6b42e085470a82 0xffc01e87bf0d92))) (q (q (w 0x1e643ea8a6505f6 0x193c33387cb12ce 0x201bc6730062 0x307a01ec01b008a) (w 0x1d44291882508ca 0x193c00086670faa 0xf446f83950062 0x8c014403f8036)) (q (w 0x10401b8844808b 0x157c01f805d0d76 0x201bc01b0002 0x148c000403f8a42) (w 0x11c232875e808f 0x2324054801b007a 0xde000801b006e 0xde01b808d0001)))))))) (q (q (q (q (q (q (q (w 0x12604e81d700e5 0x6c01b8713123d 0x12e1b38138806f 0x194c41880571789) (w 0x24441840518062 0x14e1a7836700f2 0x21c05f81330199 0xa607d802901f2)) (q (w 0x2e202ac6bb0081 0x13e401b405b8102 0x255c291805080bb 0x17446b80010a42) (w 0x364035809a80a3 0x49c38d87230dca 0x28cc0aa81570836 0x17e43d386f30e02))) (q (q (w 0x2b843a1873f0e82 0x11c42b781e31442 0xf5c2cf800d1286 0x242c4a580310a3e) (w 0x255c33986bb01fa 0xe8c01b85450a42 0x148c418816b11ae 0x17413b805111da)) (q (w 0x262006c0010972 0x1c045b38bcf004a 0x138c3a0879900fe 0x250c2b781e31442) (w 0x252c30f859f0b9e 0x19e32980fd1216 0x1e44a180d100f9 0xf8c1f3859f015e)))) (q (q (q (w 0x255c033828700b2 0x1fd202cc06902d6 0x17f4353894300da 0xc445680590bda) (w 0x14844ab86730d76 0x235c1d180370a8a 0x12e413b85231062 0x2144006819d101e)) (q (w 0x17402888ed0002 0x17402888ed00aa 0x12c4ab400d8002 0x402388310a42) (w 0x2812025c8ed10a2 0xec01183e304ae 0x94c259806a80a3 0x2740eb80d10566))) (q (q (w 0x22b402880c3018a 0x20407b85450a3e 0x203c29089570ce6 0x12c35d802f033a) (w 0x21440068277015a 0x401b84b900ba 0xacc0eb40558076 0x144061809d07de)) (q (w 0x1541c6851f115a 0xbc29080810972 0x9dc056804b0d76 0x17401b8001001a) (w 0x194c069402f8076 0x1461b3804b8062 0x19cc4308a350e91 0x7d4013405586ce))))) (q (q (q (q (w 0x22cc3f389f10ea2 0x64c4568a17014a 0x1441c68055101e 0x14844ab865306ce) (w 0xc425c85231062 0x16c476800704ee 0x3402e8001005e 0x99401b400d8b66)) (q (w 0x30844174027801a 0xc1c4b185230e8e 0x44c2d0894103c6 0x3f40138001007e) (w 0x7541ca8037001a 0x754013402f804e 0xd9c003804a8063 0xbc46a8523105e))) (q (q (w 0x401f8113001a 0x3b401c4037804e 0x2b42d080c9062e 0xda025c65d01be) (w 0xeec291804b071a 0x23540138001007e 0x84018800d005e 0x17bc008400d801a)) (q (w 0x23344988011801a 0x2cfc1f540218076 0x46006829b0022 0x3400d86c71229) (w 0x28a013c03b007a 0x99a017c6cb0e0a 0x34018c5d10ca6 0x247c04581d5006f)))) (q (q (q (w 0xf400d8915004e 0x94017401b8076 0xbe27c801a804f 0x2740398009018d) (w 0x2601d8081015a 0xf600d88690019 0xbc49c85a10041 0xbc49c81d50076)) (q (w 0x9400240218076 0x3fc1d7857b0eea 0x2e8c5328799093e 0x2843fa87ed053e) (w 0x157c1ca85c713fa 0x174432986730002 0x106c2b785ef002a 0x1600d800d0ab6))) (q (q (w 0x20c402b83670dcd 0x19cc46b8395008e 0xfc01a85d10ca6 0x34000855f005e) (w 0x5f411d40158042 0x3f4002882b167e 0xd42e8801b072a 0x34000855f005e)) (q (w 0x156c2ef816c800b 0x23444678acd0662 0x16840238005167a 0x157c01f8035002a) (w 0xbc00d800d0002 0x42002c02107fe 0x157c01780350a46 0xd52008c0010b42)))))) (q (q (q (q (q (w 0xcc410a85f114c2 0x15bc161836303fe 0x4446888cf0bde 0x194c33983ff0b42) (w 0xfc01a80210ba2 0x3414d855f005e 0x4600080050036 0x235c1f583670415)) (q (w 0xa6c01f80350022 0x42af8021000a 0xd2002c02f001a 0xbc000855f0a42) (w 0xd8c01389608023 0x1fb200ac00d0bde 0xfb41c68a5700ca 0xdbc4c28015050e))) (q (q (w 0x157c1a7803d06b6 0x23b4070894b0002 0x24e409885d10ca6 0x140088673001a) (w 0x5601d802f11ae 0xbf44f984e50ed1 0x15a456687db0fc2 0x15bc00a8aa502da)) (q (w 0x19cc00d800d0bde 0xbc49c865311ae 0x20c4015803b0022 0x75401780010a46) (w 0x27c0378364802b 0x32c03040218976 0x12d452d88b3014a 0x1824289851f1402)))) (q (q (q (w 0x96000802f001a 0x8b2013cb030019 0x29c248837f0bda 0x102c2078a01096a) (w 0x3401789390c12 0xae01d80010a26 0x134027856702c9 0x4009802b0882)) (q (w 0x34017880f053a 0x17443298026806b 0x10a401a4027801a 0x35c0058560806b) (w 0x2d3c3f38a650e32 0x3e428f84b5005a 0x9c2498513006a 0xf84012880f053a))) (q (q (w 0x182400983d507d2 0x214400d80fd001a 0x24e40008523007a 0x21a005c03b005e) (w 0x7404780db00c6 0x8401280f907a2 0xa1c14e880f003b 0x4009802f001a)) (q (w 0x57c28f8a008043 0xac220804d009e 0x3c21480350692 0x3e0008513005e) (w 0x35c2b081b500e9 0x2d3c3f38a650e32 0x3e428f84b5005a 0x9c2498513001e))))) (q (q (q (q (w 0x3f40068609101e 0x24e401e88510036 0x3e01d8001005e 0x76000801d0025) (w 0x208c1f280af0091 0x3c055801d0562 0x2144009800b0042 0x157c291803d130a)) (q (w 0x5401b894311da 0x1400889390002 0x2392005c03b005e 0x5400288e3006e) (w 0xec00585a10022 0x24c411e8848801f 0x4e01d801b001a 0x4c01e80371095))) (q (q (w 0x168400880150082 0x4005800f0d72 0xc02181fe8017 0x168403d86b9119e) (w 0x2c46b88c3119a 0x42af8005002a 0xec017801b001a 0xbc00f80008007)) (q (w 0x641c6816c800b 0x27c40cc80291286 0x14c0d388510066 0x24e400d800d0776) (w 0x3ec0028685005e 0xec00180e9015a 0x1fb452180b28017 0xc2b48aad069e)))) (q (q (q (w 0x142e886530ce6 0xec0178939001a 0x6400b8044801f 0x151442883ad13e2) (w 0x23b40cc8943001e 0x3ec017801b0016 0x2e00180e9015a 0xbc49c80310009)) (q (w 0x3e01d800d0016 0x1400d805f0019 0x7b43f640138016 0x6d40fd838d1682) (w 0xc8401180c30072 0x2b400988ed0102 0xc00689390ba2 0x3c4a1801b000a))) (q (q (w 0x2a92009c03b005e 0x24e41b3842b131e 0x2c0068005005e 0x8c00440058076) (w 0x23b44c280810642 0xc05680010abe 0x214400789430016 0x82a004c02f0026)) (q (w 0x40178009000a 0x2da004c1d5000b 0x1bac071874b0942 0x21c05d834f044a) (w 0x80456e88490206 0x214064831703b6 0x1684056897f071a 0x1a14002865d01be))))))) (q (q (w 0x3414d89b10776 0x1c008801b0012 0x1b9a005c03b0006 0x11c0258b3f071a) (w 0xeec00486730d0a 0x17443298003000e 0x142d0800b1262 0x1e01d8011001a)) (q (w 0xc002839f0001 0x194c13380088003 0x1c00088e30ba2 0x239401d8011001a) (w 0x142d080070002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,(R u37 (R u1 Z1678 1) 37),Z2851⟩,⟨⟨Z262,Z4009,Z262,Z262⟩,(R u85 Z1170 85),(R u37 Z1974 37),(R u121 Z3138 121)⟩,⟨⟨Z531,Z4092,Z531,Z531⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2287 37),Z3465⟩,⟨Z791,Z1542,(R Z2567 u52 52),Z3727⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u100 Z1797 100),(R u57 Z2915 57)⟩,⟨⟨Z333,Z4029,Z333,Z333⟩,Z1205,(R Z2034 u36 36),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4131,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1421,(R u110 (R u106 Z2367 106) 110),Z3522⟩,⟨(R Z826 u76 76),(R u63 Z1571 63),(R u116 (R u100 Z2681 100) 116),Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R (R u100 Z1866 100) u108 108),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1231,Z2061,(R Z3313 u127 127)⟩,⟨⟨(R Z695 u46 46),Z4150,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u21 Z1462 21),(R u63 Z2398 63),Z3578⟩,⟨Z901,Z1620,(R u37 (R u21 Z2716 21) 37),Z3837⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u121 Z3040 121)⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,(R Z1309 u28 28),(R u44 Z2177 44),Z3351⟩,⟨Z773,Z1513,(R u44 Z2440 44),Z3644⟩,⟨Z944,Z1645,Z2790,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u101 (R u65 Z1704 65) 101),Z2859⟩,⟨⟨Z285,Z4013,Z285,Z285⟩,Z1187,(R u101 Z1996 101),(R Z3180 u64 64)⟩,⟨⟨Z555,Z4096,Z555,Z555⟩,(R Z1367 u59 59),(R u110 (R u101 Z2304 101) 110),Z3495⟩,⟨(R u12 Z795 12),Z1547,Z2607,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u100 Z1801 100),(R u57 Z2923 57)⟩,⟨⟨Z345,Z4034,Z345,Z345⟩,Z1217,Z2045,Z3301⟩,⟨⟨Z622,Z4136,Z622,Z622⟩,Z1427,(R u110 Z2371 110),Z3540⟩,⟨(R u21 (R u1 Z847 1) 21),Z1582,(R u116 (R u100 Z2685 100) 116),Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1889 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4055,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u121 (R u106 Z2093 106) 121),Z3318⟩,⟨⟨(R u110 Z710 110),Z4155,(R u110 Z710 110),(R u110 Z710 110)⟩,(R u85 Z1487 85),Z2404,Z3615⟩,⟨Z920,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3858⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3992,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1142 21),(R u110 (R u101 Z1936 101) 110),(R u116 Z3083 116)⟩,⟨⟨(R u106 Z503 106),Z4074,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1314 u28 28),Z2214,Z3390⟩,⟨Z777,Z1517,(R u110 Z2465 110),Z3663⟩,⟨Z956,Z1650,Z2803,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1015 u28 28) u52 52),(R u106 (R u100 Z1752 100) 106),Z2875⟩,⟨⟨(R Z295 u69 69),Z4019,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1193,Z2009,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z559 u76 76),Z4100,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1384,(R u101 Z2317 101),Z3509⟩,⟨Z811,Z1558,(R (R Z2618 u52 52) u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z1811,(R u57 Z2927 57)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1222,(R u100 Z2049 100),Z3305⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,Z1435,(R u110 Z2375 110),Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),Z1591,(R u116 (R u100 Z2689 100) 116),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u101 Z1894 101),(R u57 Z2950 57)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3325⟩,⟨⟨Z745,Z4159,Z745,Z745⟩,Z1501,Z2415,Z3619⟩,⟨Z927,Z1636,Z2764,Z3862⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4000,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1154,Z1958,Z3105⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,(R Z1336 u122 122),(R Z2220 u108 108),Z3436⟩,⟨(R u12 Z782 12),Z1527,Z2511,Z3670⟩,⟨Z970,Z1655,Z2813,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u116 Z1028 116),Z1782,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z308,Z4025,Z308,Z308⟩,Z1199,Z2021,(R Z3206 u122 122)⟩,⟨⟨(R u12 Z570 12),Z4127,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1390,(R u110 (R u106 Z2361 106) 110),Z3515⟩,⟨Z818,(R u63 Z1563 63),(R u116 (R u100 Z2676 100) 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u116 (R u100 Z1850 100) 116),(R u121 Z2936 121)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,Z1226,(R u100 Z2054 100),Z3309⟩,⟨⟨(R Z670 u69 69),Z4145,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1446 u76 76),(R u63 Z2388 63),Z3572⟩,⟨Z896,(R Z1605 u127 127),(R u116 (R u100 Z2693 100) 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u101 Z1901 101),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z470 12),Z4063,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u121 Z1277 121),Z2170,Z3333⟩,⟨Z755,Z1507,(R Z2431 u127 127),Z3635⟩,⟨Z933,Z1641,Z2768,Z3868⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4004,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1159 85),(R u37 Z1962 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u12 Z520 12),Z4087,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1340 u122 122),(R u44 (R u12 Z2233 12) 44),Z3452⟩,⟨Z787,Z1537,(R Z2562 u52 52),Z3703⟩,⟨Z981,Z1659,(R u63 Z2824 63),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3908,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u101 (R u65 Z1692 65) 101),(R Z2854 u127 127)⟩,⟨⟨Z265,Z4010,Z265,Z265⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R Z3155 u127 127)⟩,⟨⟨Z550,Z4093,Z550,Z550⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),Z3467⟩,⟨Z792,Z1543,(R u116 Z2580 116),Z3730⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1798 100),(R u57 Z2916 57)⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,Z1206,(R u100 Z2042 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4133,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1422,(R u110 (R u106 Z2368 106) 110),Z3524⟩,⟨Z830,(R u63 Z1572 63),(R u116 Z2682 116),Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3968,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u37 Z1875 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z415 1),Z4050,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1232,Z2064,(R Z3314 u127 127)⟩,⟨⟨(R Z697 u46 46),Z4151,(R Z697 u46 46),(R Z697 u46 46)⟩,(R u21 Z1467 21),(R u63 Z2399 63),Z3579⟩,⟨Z903,(R Z1627 u28 28),(R u37 (R u21 Z2719 21) 37),Z3839⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3988,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R u121 Z3041 121)⟩,⟨⟨(R u106 Z492 106),Z4071,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1310 u28 28),(R u44 Z2179 44),Z3378⟩,⟨Z774,Z1514,(R (R Z2459 u46 46) u64 64),Z3645⟩,⟨Z945,Z1646,Z2794,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1011 u28 28) u52 52),Z1712,Z2862⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,Z1188,(R u101 Z1998 101),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z556,Z4097,Z556,Z556⟩,Z1370,(R u110 (R u101 Z2310 101) 110),Z3500⟩,⟨(R u12 Z796 12),Z1550,Z2610,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z1808,(R u57 Z2924 57)⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,Z1218,Z2046,Z3302⟩,⟨⟨(R Z643 u5 5),Z4137,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1429,(R u110 (R u106 Z2372 106) 110),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1584,(R u116 Z2686 116),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R u101 Z1890 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),Z3319⟩,⟨⟨(R u110 Z715 110),Z4156,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u85 Z1488 85),Z2409,Z3616⟩,⟨Z923,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3859⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3997,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1143 21),(R u110 (R u101 Z1939 101) 110),Z3085⟩,⟨⟨(R u106 Z504 106),Z4075,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1326,(R Z2217 u108 108),Z3395⟩,⟨(R u12 Z778 12),Z1518,(R Z2486 u108 108),Z3665⟩,⟨Z957,Z1652,Z2804,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u116 Z1019 116),(R u106 (R u100 Z1753 100) 106),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4020,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,Z2011,(R u110 Z3187 110)⟩,⟨⟨(R Z560 u76 76),Z4124,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1385,(R u110 (R u106 Z2356 106) 110),Z3510⟩,⟨Z812,Z1559,(R (R Z2619 u52 52) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),Z1817,(R u57 Z2928 57)⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,Z1223,(R u100 Z2050 100),Z3306⟩,⟨⟨Z656,Z4142,Z656,Z656⟩,Z1438,(R u110 Z2379 110),Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),Z1596,(R u116 (R u100 Z2690 100) 116),Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u57 Z2951 57)⟩,⟨⟨(R u12 Z460 12),Z4060,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u121 Z1268 121),(R u110 (R u106 Z2150 106) 110),Z3327⟩,⟨⟨Z746,Z4162,Z746,Z746⟩,Z1503,Z2417,Z3620⟩,⟨Z929,Z1637,Z2765,Z3863⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4001,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z515 12),Z4084,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1337 u122 122),(R Z2221 u108 108),Z3437⟩,⟨(R u12 Z783 12),Z1530,Z2537,Z3672⟩,⟨Z971,Z1656,(R u63 Z2814 63),Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R u116 Z1033 116),Z1785,(R u116 Z2903 116)⟩,⟨⟨(R Z323 u5 5),Z4026,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1200,Z2025,(R u63 Z3227 63)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4128,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1391,(R u110 (R u106 Z2362 106) 110),Z3517⟩,⟨Z819,(R u63 Z1566 63),(R u116 Z2677 116),Z3778⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,(R u21 Z1078 21),(R u116 (R u100 Z1854 100) 116),(R u121 Z2937 121)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,Z1227,(R u100 Z2055 100),Z3310⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,(R u21 Z1449 21),(R u63 Z2390 63),Z3574⟩,⟨Z897,Z1606,(R u116 Z2695 116),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z471 12),Z4065,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1282,(R u44 Z2171 44),Z3337⟩,⟨Z757,Z1510,(R Z2432 u127 127),Z3639⟩,⟨Z936,Z1642,Z2770,Z3873⟩⟩,⟨⟨⟨Z247,Z4006,Z247,Z247⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u12 Z521 12),Z4088,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1341,(R u44 (R u12 Z2242 12) 44),Z3456⟩,⟨(R u12 Z788 12),Z1538,(R Z2563 u52 52),Z3716⟩,⟨Z982,(R u37 (R u1 Z1666 1) 37),Z2829,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R u101 (R u65 Z1698 65) 101),(R Z2856 u127 127)⟩,⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1180,(R u101 Z1988 101),Z3158⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2294 37),Z3488⟩,⟨Z793,Z1544,(R Z2592 u122 122),Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u100 Z1799 100),(R u57 Z2917 57)⟩,⟨⟨Z335,Z4031,Z335,Z335⟩,Z1213,(R u100 Z2043 100),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z619,Z4134,Z619,Z619⟩,Z1424,(R u110 Z2369 110),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1573 63),(R u116 (R u100 Z2683 100) 116),Z3787⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3971,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1102,(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z434 65),Z4051,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u57 Z2083 57),(R Z3315 u127 127)⟩,⟨⟨Z698,Z4152,Z698,Z698⟩,(R u85 Z1475 85),(R u63 Z2401 63),Z3613⟩,⟨Z904,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3841⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3990,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1140 21),(R Z1931 u46 46),Z3052⟩,⟨⟨(R u106 Z495 106),Z4072,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1311 u28 28),Z2181,Z3384⟩,⟨Z775,Z1515,(R u110 Z2463 110),Z3649⟩,⟨Z946,Z1647,Z2795,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1013 u28 28) u52 52),(R (R Z1734 u36 36) u42 42),Z2863⟩,⟨⟨Z288,Z4017,Z288,Z288⟩,Z1189,(R u101 Z1999 101),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z557,Z4098,Z557,Z557⟩,Z1373,(R u110 (R u101 Z2311 101) 110),Z3501⟩,⟨Z797,Z1553,(R (R Z2615 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),Z1809,(R u57 Z2925 57)⟩,⟨⟨Z378,Z4036,Z378,Z378⟩,Z1219,Z2047,Z3303⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,Z1431,(R u110 (R u106 Z2373 106) 110),Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),Z1585,(R u116 (R u100 Z2687 100) 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u101 Z1891 101),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z446 65),Z4057,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3321⟩,⟨⟨Z718,Z4157,Z718,Z718⟩,Z1496,Z2412,Z3617⟩,⟨Z924,Z1634,(R u101 (R u85 Z2746 85) 101),Z3860⟩⟩,⟨⟨⟨Z173,Z3998,Z173,Z173⟩,(R u21 Z1144 21),(R u110 (R u101 Z1940 101) 110),(R u116 Z3096 116)⟩,⟨⟨(R u106 Z505 106),Z4076,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1328,(R Z2218 u108 108),Z3432⟩,⟨Z779,Z1519,Z2488,Z3666⟩,⟨Z962,Z1653,Z2806,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u116 Z1022 116),(R u106 Z1758 106),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z300,Z4021,Z300,Z300⟩,Z1195,Z2019,(R u110 Z3192 110)⟩,⟨⟨(R u12 Z567 12),Z4125,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1388,(R u110 Z2358 110),Z3512⟩,⟨Z813,(R u63 Z1560 63),Z2646,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u116 (R u100 Z1847 100) 116),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,Z1224,Z2051,Z3307⟩,⟨⟨(R Z666 u69 69),Z4143,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1441 u76 76),Z2382,Z3569⟩,⟨Z883,(R Z1601 u127 127),(R u116 Z2691 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R u57 Z2953 57)⟩,⟨⟨(R u12 Z462 12),Z4061,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u121 Z1271 121),(R u110 (R u106 Z2161 106) 110),Z3328⟩,⟨⟨Z747,Z4163,Z747,Z747⟩,Z1504,Z2421,Z3632⟩,⟨Z930,Z1639,Z2766,Z3864⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4002,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z518 12),Z4085,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1338 u122 122),(R u44 Z2229 44),Z3439⟩,⟨(R u12 Z784 12),Z1532,Z2541,Z3690⟩,⟨Z979,Z1657,(R u63 Z2815 63),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u116 Z1035 116),(R Z1787 u36 36),(R u116 Z2904 116)⟩,⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1201,Z2031,(R u63 Z3231 63)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4129,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1392,(R u110 Z2365 110),Z3519⟩,⟨Z823,(R u63 Z1569 63),(R u116 Z2678 116),Z3780⟩⟩,⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u21 Z1080 21),(R u116 (R u100 Z1860 100) 116),(R u121 Z2938 121)⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,Z1228,(R u100 Z2056 100),(R Z3311 u127 127)⟩,⟨⟨Z677,Z4148,Z677,Z677⟩,(R u21 Z1452 21),(R u63 Z2392 63),Z3575⟩,⟨Z898,Z1608,Z2700,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z1905,(R u121 Z3029 121)⟩,⟨⟨(R u12 Z473 12),Z4066,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1288,(R u44 Z2172 44),Z3339⟩,⟨Z771,Z1511,(R Z2433 u127 127),Z3641⟩,⟨Z941,Z1643,Z2771,Z3874⟩⟩,⟨⟨⟨Z258,Z4007,Z258,Z258⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z522 12),Z4089,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1352,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3458⟩,⟨(R u12 Z789 12),Z1539,(R Z2565 u52 52),Z3721⟩,⟨Z983,(R u37 (R u1 Z1672 1) 37),Z2838,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u101 (R u65 Z1703 65) 101),(R Z2858 u127 127)⟩,⟨⟨Z284,Z4012,Z284,Z284⟩,Z1182,(R u101 Z1995 101),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,(R (R Z1366 u28 28) u59 59),(R Z2299 u46 46),Z3491⟩,⟨(R u12 Z794 12),Z1545,Z2594,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u100 Z1800 100),(R u57 Z2918 57)⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,Z1216,(R u100 Z2044 100),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z621,Z4135,Z621,Z621⟩,Z1425,(R u110 Z2370 110),Z3528⟩,⟨(R u21 (R u1 Z842 1) 21),Z1580,(R u116 Z2684 116),Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z437 65),Z4052,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R Z2086 u42 42),Z3317⟩,⟨⟨Z702,Z4154,Z702,Z702⟩,(R u85 Z1482 85),(R u63 Z2402 63),Z3614⟩,⟨Z906,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3991,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1141 21),(R u110 (R u101 Z1933 101) 110),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨Z502,Z4073,Z502,Z502⟩,(R Z1312 u28 28),(R Z2196 u59 59),Z3385⟩,⟨Z776,Z1516,(R u110 Z2464 110),Z3651⟩,⟨Z954,Z1649,Z2802,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),(R u106 (R u100 Z1749 100) 106),Z2869⟩,⟨⟨Z289,Z4018,Z289,Z289⟩,Z1191,(R u101 Z2000 101),(R Z3183 u46 46)⟩,⟨⟨Z558,Z4099,Z558,Z558⟩,Z1375,(R u101 Z2316 101),Z3508⟩,⟨Z805,(R u63 Z1557 63),(R (R Z2616 u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3957,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z1810,(R u57 Z2926 57)⟩,⟨⟨Z379,Z4037,Z379,Z379⟩,Z1220,(R u100 Z2048 100),Z3304⟩,⟨⟨Z647,Z4139,Z647,Z647⟩,Z1433,(R u110 (R u106 Z2374 106) 110),Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),Z1587,(R u116 Z2688 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3977,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u101 Z1892 101),(R u57 Z2948 57)⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3322⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,Z1500,Z2413,Z3618⟩,⟨Z926,Z1635,Z2753,Z3861⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3999,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1145 21),(R u101 Z1941 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z506 u76 76),Z4077,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1331,(R Z2219 u108 108),Z3433⟩,⟨Z780,Z1520,(R u57 Z2490 57),Z3668⟩,⟨Z967,Z1654,(R u63 Z2811 63),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,Z1765,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z305,Z4024,Z305,Z305⟩,Z1197,Z2020,(R u110 Z3200 110)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4126,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1389,(R u110 Z2359 110),Z3514⟩,⟨Z817,(R u63 Z1562 63),(R u116 Z2675 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3962,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1848 100),(R u121 Z2935 121)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,Z1225,Z2052,Z3308⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1445 u76 76),(R u63 Z2385 63),Z3570⟩,⟨Z894,(R Z1603 u127 127),(R u116 (R u100 Z2692 100) 116),Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u101 Z1898 101),(R u57 Z2955 57)⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,(R u121 Z1274 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3331⟩,⟨⟨Z749,Z4165,Z749,Z749⟩,Z1506,Z2426,Z3633⟩,⟨Z932,Z1640,Z2767,Z3866⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4003,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨⟨(R u12 Z519 12),Z4086,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1339 u122 122),(R u44 (R u12 Z2230 12) 44),Z3446⟩,⟨Z785,Z1533,Z2560,Z3694⟩,⟨Z980,Z1658,(R u63 Z2823 63),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R u100 Z1796 100),Z2909⟩,⟨⟨Z331,Z4028,Z331,Z331⟩,Z1202,(R Z2033 u36 36),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4130,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1393,(R u110 (R u106 Z2366 106) 110),Z3521⟩,⟨(R Z825 u76 76),Z1570,(R u116 (R u100 Z2679 100) 116),Z3783⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3966,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1081 21),(R u116 (R u100 Z1863 100) 116),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z408 1),Z4047,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1230,Z2057,(R Z3312 u127 127)⟩,⟨⟨(R Z694 u46 46),Z4149,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u21 Z1461 21),(R u63 Z2394 63),Z3577⟩,⟨Z899,Z1609,(R u37 (R u21 Z2710 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u37 Z1906 37),(R u121 Z3039 121)⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,Z1294,(R u44 Z2175 44),Z3341⟩,⟨Z772,Z1512,Z2435,Z3642⟩,⟨Z943,Z1644,Z2777,Z3875⟩⟩,⟨⟨⟨Z261,Z4008,Z261,Z261⟩,(R u85 Z1169 85),(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,Z1358,Z2276,Z3460⟩,⟨(R u12 Z790 12),Z1541,Z2566,Z3725⟩,⟨Z984,(R u37 (R u1 Z1677 1) 37),Z2842,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
