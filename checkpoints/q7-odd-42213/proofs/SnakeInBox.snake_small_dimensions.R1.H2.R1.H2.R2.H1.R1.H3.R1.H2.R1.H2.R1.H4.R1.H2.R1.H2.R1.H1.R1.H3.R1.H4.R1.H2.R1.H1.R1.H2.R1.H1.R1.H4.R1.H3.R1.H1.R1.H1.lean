import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 1035941177349128326) (lf 131407143362735)) (node (node (lf 918820095555379332) (lf 12080930868) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 62127843418129) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 1597524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1098977826827436180) (lf 1135030266232520860) (lf 3522845)) (node (lf 8191075032088930599054) (lf 139100905971885) (lf 66527500755045) (lf 3514795))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 1794253) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849072140) (lf 1335403) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 1728595) (lf 210014909087806)) (node (node (lf 10805780631) (lf 16644595832) (lf 10805780631) (lf 10805780631)) (lf 991297) (lf 122609976598687) (lf 3522869)) (node (lf 53330676293661) (lf 105015844126878) (lf 7584161833) (lf 3309933))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 15906611405) (lf 2023651)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 52232641470535) (lf 3162371)) (node (node (lf 102815008776339) (lf 15772336214) (lf 102815008776339) (lf 102815008776339)) (lf 12819325083) (lf 9445746397716005126304) (lf 3424585)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 1958123) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 16040730831) (lf 25233924200)) (node (node (lf 86321931657363) (lf 131953475846196) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 136354475983000) (lf 3326221)) (node (node (lf 121506572230805) (lf 16912449636) (lf 121506572230805) (lf 121506572230805)) (lf 68723570810909) (lf 13208364209916567371846) (lf 3539285)) (node (lf 55528357437477) (lf 6778560517) (lf 139104396091565) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 783718705347707014) (lf 7047094343) (lf 1974385)) (node (node (lf 87420906365063) (lf 1335363) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 62128917192721) (lf 1711436586065690684)) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (lf 319511) (lf 6510338139) (lf 3178789)) (node (lf 8191210140077751713934) (lf 1564735) (lf 7584161895) (lf 3342691))) (node (node (node (lf 10000343173) (lf 10201366552) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 1925327) (lf 1007699)) (node (node (lf 97316511015049) (lf 16643981347) (lf 97316511015049) (lf 97316511015049)) (lf 62125695639569) (lf 6107619411) (lf 141304224751857)) (node (node (lf 10805780617) (lf 15033172052) (lf 10805780617) (lf 10805780617)) (lf 4362510361) (lf 193520556818512) (lf 3522871)) (node (lf 87045020344130017658339344) (lf 4362592289) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 1695823) (lf 2056371)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 1286173) (lf 15033204832) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 57731139264549) (lf 3162443)) (node (lf 123708011454617) (lf 1597507) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 117658348077086) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 13893165199) (lf 17249018089)) (node (node (lf 99516339658901) (lf 13087801408) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 1794139) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 128108608413863) (lf 3473751)) (node (lf 55528894275589) (lf 5839118407) (lf 1957999) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 1477224662940811272) (lf 13577312605488510992432)) (node (node (lf 96217938911367) (lf 14362632278) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 132506252353741) (lf 9445872513900345131228)) (node (node (lf 963857191810515078) (lf 15436636262) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228177943) (lf 6510338127) (lf 3408169)) (node (lf 53328528793629) (lf 516155) (lf 7047274537) (lf 3457381))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 1679437) (lf 679987)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 14698569875) (lf 141304224686273)) (node (node (lf 10404224882845128286226) (lf 1925204) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120705065) (lf 1585320401457250336) (lf 3408193)) (node (lf 123705863954589) (lf 106115691421873) (lf 136355080093864) (lf 3441009))) (node (node (node (lf 1140924423) (lf 15771861020) (lf 1140924423) (lf 1140924423)) (lf 1053944579064430754) (lf 6375989319) (lf 9224480056518695862450)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 122609976533143) (lf 3350935)) (node (node (lf 18143888187405) (lf 131956428636256) (lf 18143888187405) (lf 18143888187405)) (lf 33539064504349) (lf 13134568226422340206660) (lf 3293515)) (node (lf 319523) (lf 811075) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 1155085) (lf 10604077086) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 8781650092566125265038) (lf 8389615707)) (node (node (lf 1237015) (lf 12885721152) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3375385)) (node (node (lf 34636831121435) (lf 16643981419) (lf 34636831121435) (lf 34636831121435)) (lf 139100906021021) (lf 9076870068535266394310) (lf 3440987)) (node (lf 99517413499013) (lf 6912794631) (lf 7584211023) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 3288670217) (lf 647245) (lf 132507192074417)) (node (node (lf 927837191354310790) (lf 1335396) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 1080987069898670284) (lf 9335178535360133824700)) (node (node (lf 1677893641) (lf 1925315) (lf 1677893641) (lf 1677893641)) (lf 434201) (lf 6376054815) (lf 3326251)) (node (lf 18143888220177) (lf 106115691307167) (lf 66527500738601) (lf 3424615))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 1044931881915941000) (lf 5167947789) (lf 2007267)) (node (node (lf 1812111379) (lf 11274977320) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 1531270608053633044) (lf 141303956119745)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 15101305041) (lf 3211591)) (node (lf 106113677910161) (lf 141300197728433) (lf 909419) (lf 3359091))) (node (node (node (lf 1677860873) (lf 10603487262) (lf 1677860873) (lf 1677860873)) (lf 7315267629) (lf 7449731087) (lf 16712130791)) (node (node (lf 46731190509573) (lf 12080414772) (lf 46731190509573) (lf 46731190509573)) (lf 417811) (lf 16711868569) (lf 3547567)) (node (node (lf 10477894764999764770828) (lf 876644) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 35738221912093) (lf 13134568226422339960868) (lf 3391829)) (node (lf 1368227) (lf 5704884293) (lf 110016382146554406048989228) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 138549069316126) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 62128917192783) (lf 16980599003)) (node (node (lf 5838675991) (lf 131954281152576) (lf 5838675991) (lf 5838675991)) (lf 134702859460757) (lf 139103322218653) (lf 3277083)) (node (node (lf 122608365609119) (lf 136355548954736) (lf 122608365609119) (lf 122608365609119)) (lf 106115557073053) (lf 9076870068535266164902) (lf 3408225)) (node (lf 6912548903) (lf 118211393151111) (lf 110620845065368920025317422) (lf 98965710602256))))) (node (node (node (node (node (lf 548871) (lf 123154966773776) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 5436399685) (lf 1080995317913796782)) (node (node (lf 918828891648401540) (lf 12885426211) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 7584096337) (lf 208915598884972)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 1098981675319459988) (lf 1135030266232406172) (lf 3408159)) (node (lf 8191210140627843104918) (lf 139100905971869) (lf 7047274597) (lf 3539297))) (node (node (node (lf 2483200005) (lf 10201235480) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 1925325) (lf 9445818464106941382832)) (node (node (lf 82209907429036952849072136) (lf 1925283) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695672361) (lf 5839167571) (lf 210014908956734)) (node (node (lf 10268893321) (lf 16912449603) (lf 10268893321) (lf 10268893321)) (lf 335897) (lf 1008928926708973774) (lf 3359031)) (node (lf 53328528744465) (lf 1581121) (lf 8121032745) (lf 3342701))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 14832738445) (lf 2023635)) (node (node (lf 12013756563) (lf 11275165736) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 1540282755446358086) (lf 3187075)) (node (node (lf 120407194820755) (lf 131955757547606) (lf 120407194820755) (lf 120407194820755)) (lf 16845889723) (lf 1859683) (lf 3457353)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 1925347) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 10603749406) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 14027448463) (lf 17249018103)) (node (node (lf 99516071190675) (lf 136351522422836) (lf 99516071190675) (lf 99516071190675)) (lf 837768498751226002) (lf 16644751512) (lf 3408145)) (node (node (lf 121506572181645) (lf 15435915366) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 13208364209916567371814) (lf 3359063)) (node (lf 55528894308389) (lf 55531042086981) (lf 139104127393965) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 1035923583015338118) (lf 7047012361) (lf 62129856946257)) (node (node (lf 96216999387271) (lf 688163) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 132506252353743) (lf 208915598770236)) (node (node (lf 118207768879239) (lf 819267) (lf 118207768879239) (lf 118207768879239)) (lf 4228276263) (lf 53332690001999) (lf 3309861)) (node (lf 1318945) (lf 4362592315) (lf 62129454243881) (lf 3375461))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 128104984289445) (lf 1794243) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 5839151123) (lf 141304224751841)) (node (node (lf 720660063086346376) (lf 819284) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557105689) (lf 1585320401457250336) (lf 3391803)) (node (lf 88521357631641) (lf 4362575921) (lf 136905372803241) (lf 3342703))) (node (node (node (lf 13356032135) (lf 10469802012) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 5436465223) (lf 1859795)) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 14430134471) (lf 3252619)) (node (node (lf 18143888236565) (lf 126458870415456) (lf 18143888236565) (lf 18143888236565)) (lf 1548349) (lf 59930162520101) (lf 3195211)) (node (lf 123708011454609) (lf 565315) (lf 62129722662989) (lf 3473785))) (node (node (node (lf 92919001325701) (lf 123155906297886) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 16040845519) (lf 1153058410315284712)) (node (node (lf 99516071190661) (lf 12885590080) (lf 99516071190661) (lf 99516071190661)) (lf 4094074901) (lf 12765696389844703002650) (lf 3227925)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 131407143526599) (lf 3490135)) (node (lf 88253503491431971867082756) (lf 6912860231) (lf 7584211047) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 1477237857080344584) (lf 111225344864161882050265136)) (node (node (lf 113810124955783) (lf 15033172003) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 123709085556881) (lf 9445872513900345131196)) (node (node (lf 1253401) (lf 876611) (lf 1253401) (lf 1253401)) (lf 1396149972701069334) (lf 6510338079) (lf 3162411)) (node (lf 53328528793625) (lf 516143) (lf 66528037642341) (lf 3506533))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 5436448837) (lf 1666398938913718322)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 981902380672499858) (lf 141304224555201)) (node (node (lf 10404368998033204142098) (lf 16107044948) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705049) (lf 193520556703776) (lf 3522881)) (node (lf 88521357598865) (lf 141300197744829) (lf 136355549880488) (lf 3457393))) (node (node (node (lf 2751537159) (lf 131951865233436) (lf 2751537159) (lf 2751537159)) (lf 1417261) (lf 7449731143) (lf 16980582645)) (node (node (lf 46731190542357) (lf 12080283700) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 9076798001593970114710) (lf 3416479)) (node (node (lf 33537319477269) (lf 136354475212896) (lf 33537319477269) (lf 33537319477269)) (lf 68723570860085) (lf 13134568226422340206628) (lf 3342667)) (node (lf 417827) (lf 1630403) (lf 62129722466349) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 15771877406) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 1712209) (lf 8389615675)) (node (node (lf 1677910035) (lf 126456722931776) (lf 1677910035) (lf 1677910035)) (lf 103915996995733) (lf 139103322218715) (lf 3408153)) (node (node (lf 86441664369572614550798358) (lf 16644923512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 9076870068535266394278) (lf 3490139)) (node (lf 774711505958748292) (lf 56630687948871) (lf 7584210991) (lf 86871082516496)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 7046832169) (lf 12175328519692063703106) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 15435874339) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 1008921229322190992) (lf 9445872510601273245884)) (node (node (lf 2214797321) (lf 16107044931) (lf 2214797321) (lf 2214797321)) (lf 991285) (lf 123710025195679) (lf 3178801)) (node (lf 53328528777241) (lf 105565935583406) (lf 7047258153) (lf 3457383))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 14832771277) (lf 2007251)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 1531270608053633044) (lf 141303419248833)) (node (node (lf 120407194837147) (lf 14362116182) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 17248821469) (lf 3227975)) (node (lf 123708011454623) (lf 141300197728417) (lf 876643) (lf 3391859))) (node (node (node (lf 2751602697) (lf 10940039198) (lf 2751602697) (lf 2751602697)) (lf 4094009381) (lf 100949364644900102929432590) (lf 16712130775)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 16711950489) (lf 3383707)) (node (node (lf 10478020867438799962132) (lf 1925220) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723839311917) (lf 1892455) (lf 3424597)) (node (lf 1466531) (lf 6778626117) (lf 110016824881924623630434348) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 6510223437) (lf 16980598971)) (node (node (lf 5838659603) (lf 136352327729216) (lf 5838659603) (lf 5838659603)) (lf 846776247694688404) (lf 139103053652125) (lf 3293467)) (node (node (lf 105014032031895) (lf 138554572243056) (lf 105014032031895) (lf 105014032031895)) (lf 139101174472877) (lf 9076870067985174806694) (lf 3440993)) (node (lf 6912598055) (lf 127007486173319) (lf 132507192058063) (lf 105562780467216))))) (node (node (node (node (node (lf 548883) (lf 9664495632) (lf 548883) (lf 548883)) (lf 127004935774343) (lf 7047012421) (lf 1080995317913600174)) (node (node (lf 918828892453707908) (lf 12886237248) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468943) (lf 6510223377) (lf 1711436586065690684)) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (lf 417815) (lf 1826911) (lf 3522847)) (node (lf 8191210140627843104910) (lf 139100905906333) (lf 57731273498665) (lf 3228003))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 1695939) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849055752) (lf 16107044899) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 6107603027) (lf 210014103650366)) (node (node (lf 10805780629) (lf 16913031292) (lf 10805780629) (lf 10805780629)) (lf 991273) (lf 1843297) (lf 3408183)) (node (lf 53330676293657) (lf 35738356260913) (lf 136905372803303) (lf 3211631))) (node (node (node (lf 13355835527) (lf 10469670940) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 15906480269) (lf 2023603)) (node (node (lf 14161240211) (lf 15771959336) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 1540282755446358038) (lf 3195139)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 6913040483) (lf 3490121)) (node (lf 123708011454621) (lf 1153027620231053472) (lf 2056427) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 14966972615) (lf 17249018101)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 136354475983000) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 15772467302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95507501207548606221221916) (lf 13208337187768711561254) (lf 3408215)) (node (lf 55528088969221) (lf 55531042021381) (lf 1080994218401956012) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 7047094341) (lf 62129856913489)) (node (node (lf 96217938927759) (lf 1335380) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 123709085573265) (lf 141304224768189)) (node (node (lf 118208171532435) (lf 1597540) (lf 118208171532435) (lf 118208171532435)) (lf 4228276247) (lf 6510338135) (lf 3227943)) (node (lf 18144022470681) (lf 532543) (lf 8121032807) (lf 3391845))) (node (node (node (lf 10000375941) (lf 10201423896) (lf 10000375941) (lf 10000375941)) (lf 128104447385737) (lf 1925339) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91880723694654925561987088) (lf 14698602707) (lf 141304224751809)) (node (node (lf 1269787) (lf 15435874388) (lf 1269787) (lf 1269787)) (lf 8120606761) (lf 193520556818464) (lf 3178813)) (node (lf 88521357631633) (lf 4362575905) (lf 136355549880550) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 6376005711) (lf 1859763)) (node (node (lf 46731190509587) (lf 105565196386356) (lf 46731190509587) (lf 46731190509587)) (lf 7084346957107568115856) (lf 14967038151) (lf 3293443)) (node (node (lf 33537319477275) (lf 15033262176) (lf 33537319477275) (lf 33537319477275)) (lf 35738222026781) (lf 55531981545509) (lf 3244363)) (node (lf 1335331) (lf 581699) (lf 62129722662957) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 10604019742) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 14966972559) (lf 2056315)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 3557072917) (lf 14832853147) (lf 3211543)) (node (node (lf 8117414157133615890572) (lf 16107044971) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 127008828350631) (lf 3539287)) (node (lf 99517413531813) (lf 6912925767) (lf 62129856897103) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 2751782921) (lf 1477237857751449608) (lf 13577312605488242360368)) (node (node (lf 927837190414786694) (lf 15033720928) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 132505178579089) (lf 9445872513900345000124)) (node (node (lf 18143619768341) (lf 1925187) (lf 18143619768341) (lf 18143619768341)) (lf 532533) (lf 6376087639) (lf 3244331)) (node (lf 53328528793617) (lf 516127) (lf 7584161893) (lf 3359079))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 7315529805) (lf 2023669)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 186922681647172) (lf 141303956250849)) (node (node (lf 10404369013426501148690) (lf 16643981396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358203) (lf 15101321425) (lf 3547567)) (node (lf 106113677910169) (lf 106115691323553) (lf 1925227) (lf 3482023))) (node (node (node (lf 1140924421) (lf 136349911810076) (lf 1140924421) (lf 1140924421)) (lf 3288703013) (lf 5302181903) (lf 16712114357)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 434227) (lf 16711950551) (lf 3449251)) (node (node (lf 33537319477261) (lf 138553498501216) (lf 33537319477261) (lf 33537319477261)) (lf 68723570860061) (lf 13134550210374361710628) (lf 3359055)) (node (lf 811043) (lf 1728707) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 9887797121270329483268) (lf 131951999451166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 6510223439) (lf 1007707)) (node (node (lf 2080579607) (lf 12885778496) (lf 2080579607) (lf 2080579607)) (lf 99517816152213) (lf 139103053766813) (lf 3490073)) (node (node (lf 86441664369572614550765582) (lf 16912449643) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138589) (lf 8781695141208057757862) (lf 3318163)) (node (lf 810742502000967812) (lf 98531217821735768159698950) (lf 7449927759) (lf 10939924496)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 1695949) (lf 9445818464107210014896)) (node (node (lf 44531361882121) (lf 15436374118) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 1080987069898670224) (lf 7449862207)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 532521) (lf 123710025097375) (lf 3309873)) (node (lf 35736342732817) (lf 105565935583390) (lf 8121098345) (lf 3506535))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 15906513101) (lf 2007219)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 186922681532436) (lf 1157563659344281824)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 16845873339) (lf 15101304993) (lf 3375433)) (node (lf 88521223381137) (lf 869299194305052832) (lf 1007723) (lf 3424627))) (node (node (node (lf 2751668233) (lf 92369580261406) (lf 2751668233) (lf 2751668233)) (lf 7315234853) (lf 14027448519) (lf 16577781975)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 16644833494) (lf 3178761)) (node (node (lf 10478020867438799912972) (lf 16107044964) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 68723839311901) (lf 57731273482279) (lf 3473749)) (node (lf 1859747) (lf 6778691653) (lf 110016824868412175078228012) (lf 3506557))) (node (node (node (lf 112710479126669) (lf 11275624488) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 7583965261) (lf 16846119099)) (node (node (lf 5838725143) (lf 138551351017536) (lf 5838725143) (lf 5838725143)) (lf 1098981675319574692) (lf 1135030266232520908) (lf 3326235)) (node (node (lf 105014032031887) (lf 138555109113976) (lf 105014032031887) (lf 105014032031887)) (lf 139101174472861) (lf 1908841) (lf 3473761)) (node (lf 6912532487) (lf 127008023044231) (lf 132507192058031) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 4765294601) (lf 1076488969238724782)) (node (node (lf 1171471) (lf 548899) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 7583965201) (lf 208915598884924)) (node (node (lf 87421443301511) (lf 15033172035) (lf 87421443301511) (lf 87421443301511)) (lf 516119) (lf 53332690034775) (lf 3326241)) (node (lf 8191210140627843072142) (lf 9298023808194401632412) (lf 66528037642343) (lf 3309923))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 128104447402121) (lf 1794255) (lf 1007715)) (node (node (lf 114908697059469) (lf 16107462768) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446953) (lf 5704933395) (lf 1720442135247568958)) (node (node (lf 10268876937) (lf 14362001492) (lf 10268876937) (lf 10268876937)) (lf 991257) (lf 53332689952801) (lf 3506487)) (node (lf 53330676293649) (lf 35738356260897) (lf 132506789404841) (lf 3244399))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 8707854109071898083468) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 1540278906820018198) (lf 3219847)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 106993846205060452603936802) (lf 3539273)) (node (lf 106113677861009) (lf 1153027620096835744) (lf 1941613) (lf 3424633))) (node (node (node (lf 84122371432581) (lf 10603888670) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 16040714439) (lf 16712114409)) (node (node (lf 86321931657349) (lf 12885450816) (lf 86321931657349) (lf 86321931657349)) (lf 3557187605) (lf 16644833432) (lf 3522833)) (node (node (lf 8117288054694580748428) (lf 131956831289446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 13208364209916567142438) (lf 3424599)) (node (lf 55528894341157) (lf 1630279) (lf 1135037413930401964) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 1477237857751449668) (lf 13577312605488510992464)) (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 132505178595473) (lf 139104127525053)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 3422871575) (lf 53332690001951) (lf 3326247)) (node (lf 18144022470673) (lf 4362592287) (lf 66527500754985) (lf 3424613))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 128104984289417) (lf 1053962173398220994) (lf 811059)) (node (node (lf 7674638256168252850316) (lf 16912769148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494582086001678942224) (lf 14430134419) (lf 141304224686305)) (node (node (lf 50029725442067) (lf 876628) (lf 50029725442067) (lf 50029725442067)) (lf 8120606745) (lf 1585320401457250336) (lf 3350935)) (node (lf 106113677910173) (lf 11806208975238779502624) (lf 131957033582760) (lf 3408241))) (node (node (node (lf 1122313) (lf 10469859356) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 7449747535) (lf 1728691)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320616) (lf 14430036119) (lf 3326211)) (node (node (lf 33537051025429) (lf 15772418144) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311931) (lf 59930430971941) (lf 3260747)) (node (lf 303139) (lf 680003) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 126454441230366) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992653) (lf 16040714383) (lf 1024123)) (node (node (lf 702645114753925252) (lf 123158187999296) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661720085) (lf 14967070875) (lf 3227927)) (node (node (lf 1302559) (lf 16108052592) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 131407143297191) (lf 3391835)) (node (lf 99517145063557) (lf 5839052807) (lf 62129856897071) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 3288670245) (lf 1477237857751433224) (lf 13577312604388730732592)) (node (node (lf 927837191354318991) (lf 819235) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040583343) (lf 132506252353681) (lf 9445872513899808129212)) (node (node (lf 2214797333) (lf 1597547) (lf 2214797333) (lf 2214797333)) (lf 434217) (lf 6376054863) (lf 3309867)) (node (lf 53330676293663) (lf 106115691405471) (lf 8121032805) (lf 3408231))) (node (node (node (lf 4764803079) (lf 86871887822876) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957384) (lf 7315497029) (lf 2056437)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 186922681647124) (lf 141303956250817)) (node (node (lf 87421711769747) (lf 16912449620) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 17248821471) (lf 3162439)) (node (lf 123705863954585) (lf 141300197744817) (lf 893035) (lf 3506545))) (node (node (node (lf 2751537157) (lf 138548935098396) (lf 2751537157) (lf 2751537157)) (lf 4094042157) (lf 7449862223) (lf 16980549813)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 483379) (lf 15101255833) (lf 3482023)) (node (node (lf 33537050976269) (lf 15435874404) (lf 33537050976269) (lf 33537050976269)) (lf 68723839311925) (lf 13134568224772871192612) (lf 3375445)) (node (lf 1351843) (lf 1859779) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 136350046027806) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 7583965263) (lf 1007675)) (node (node (lf 1677910023) (lf 15772155968) (lf 1677910023) (lf 1677910023)) (lf 103915996881045) (lf 139103322218701) (lf 3522841)) (node (node (lf 105014166282391) (lf 16913358972) (lf 105014166282391) (lf 105014166282391)) (lf 139101174472885) (lf 9076843046387410583718) (lf 3375457)) (node (lf 1368103) (lf 127008023109831) (lf 7449927727) (lf 92368640737296)))) (node (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 1679555) (lf 8892402629997261095088)) (node (node (lf 82209907429028706310520840) (lf 1925155) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62125695688745) (lf 1080987069898653840) (lf 210014909087838)) (node (node (lf 10268893333) (lf 16643981379) (lf 10268893333) (lf 10268893333)) (lf 532505) (lf 122610245099679) (lf 3326257)) (node (lf 53328528777233) (lf 105565935485086) (lf 66528037642281) (lf 3178861))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 14027432077) (lf 2056439)) (node (node (lf 10403094675) (lf 11275108392) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 1761367) (lf 1157563658807279808)) (node (node (lf 120407060603027) (lf 14362173526) (lf 120407060603027) (lf 120407060603027)) (lf 12819325107) (lf 17248821457) (lf 3408201)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 1941739) (lf 3506547))) (node (node (node (lf 79790579942186610048679940) (lf 98966650126366) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 14966989007) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 15772057652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 15034138776) (lf 3178765)) (node (node (lf 86322065875085) (lf 16643981412) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810925) (lf 61029808365607) (lf 3490133)) (node (lf 1351717) (lf 5704818693) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 112711552966797) (lf 12080021539) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 62128917192781) (lf 1135045110511911098)) (node (node (lf 5838659591) (lf 688195) (lf 5838659591) (lf 5838659591)) (lf 1098981675319574676) (lf 1008927827197264028) (lf 3440925)) (node (lf 7010483411371519295630) (lf 103915996946589) (lf 62129454243941) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 963883583311200390) (lf 132507191861423) (lf 9664364560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a4bfc3ed0985 0xc0a1f9c3f30a16 0xdfc17dc2fb0c7a 0xbea285c0ed03e2) (w 0x1a8a4c0c0ed03de 0x26161ca89838cde 0x12d24c3c4a30989 0x1d744c4c6830c52)) (q (w 0x1e4436a86d70fb2 0xf742ca85590f1e 0x18a4351498b8b92 0x263e3eb878c931b) (w 0x18dc34b49918f5e 0xdd417f46978d36 0x264e3f187628d37 0x144c4c249958e7a))) (q (q (w 0x26663eb87d4932f 0x2676341899b8ef2 0x88c1de499f8a5a 0x191432685729343) (w 0x26962f586a09347 0x6a4d3c4a3096d 0x1f824d4c0e301d6 0x26b63e989ab8fc6)) (q (w 0x19bc28c86870d46 0x4dc0728164935f 0x40c083801a9363 0x128c07e84c69367) (w 0x26de31a82fe936b 0x1a0c4dcc9990f5d 0x189c35349bb8c1e 0x195432b897c937b)))) (q (q (q (w 0x1ab435588ee937f 0x255435c88fc9383 0xe6412849c39382 0x15142b049c5872e) (w 0x1f843f187c2938f 0x272e3f187569393 0x6ec47d49cd8ec6 0x15824e7c95310ee)) (q (w 0x1f443a549bd937a 0x7240da886a93a3 0x27563f1877693a7 0x276629889d78fc2) (w 0x18ca4edc9cd0971 0x18523dcc6db0f72 0x1ed43b449dd8b0e 0x18b42aa49df8f36))) (q (q (w 0x278e3eb875893c3 0x27543b149e58ef2 0x130a4f3c52b13ab 0x1e043bf49e993aa) (w 0x27b6337869e93d7 0x1a7a4f7c7c90eb5 0x27ce26189f18c52 0x1d6436987790a65)) (q (w 0x27de4f2852a93eb 0x1a824fcc3070d45 0x256c12849fb8cde 0x1a8a4fec1d703da) (w 0x81402649ff871a 0x280e0df88369403 0x402502c7e30fa5 0xaec1284a078dda))))) (q (q (q (q (w 0x282e16383c69413 0x1eb2506c1ab0301 0x194c4724a0f8fc6 0x194c49a4a118caa) (w 0x2856163861c9427 0x1d4250bc7770a61 0x8f420d87170eea 0x286e16f82fe9433)) (q (w 0x115622a845913e5 0xbea22cc2c7077d 0xddc34a49f383da 0x12f250fc657143b) (w 0x1bfc510c6d50eb6 0x1b4438c415982b2 0x195c34a46ff847a 0x19ec12847198706))) (q (q (w 0x14bc4eb89849447 0x1bbe3e086ee944b 0x289e42280e911a5 0x6a514c26104a1) (w 0x1a5a515c8ab1242 0x1ed43ae4a2d8bbe 0x155425c8a2f8f22 0x28ce1c182fe9463)) (q (w 0x1d7a51ac9f50979 0x7244664a378f02 0x7244754a3991ae 0x7244764a3b9252) (w 0xb1c11c4a3d9272 0x7040d5886a947f 0x75c0ec82349483 0x29163e487c69487)))) (q (q (q (w 0x942523c9e30f89 0x29261cc839704ce 0x1e2c525c7e30f29 0x293e33a86a2949b) (w 0x10ba528c1b50255 0x1c5c11e4a5389ea 0x283e50787e08e2f 0x81411b4a558d42)) (q (w 0x296636b87ca94af 0x13c252dc4f90e31 0x158209fc4b1027e 0x15142f586db0f2a) (w 0xaec0f682388963 0x297e16383c494bb 0x29862f082bf0c49 0x1f84531c98d0989))) (q (q (w 0x14c43bb86db0ec6 0x216c432801a94cb 0x424085810510cb 0x24144d9886894cf) (w 0x219a533ca671122 0x29a6480888d1366 0xf1a532c50d14c9 0x1f62535c1bf06fa)) (q (w 0x19bc3434a6d8f92 0x29c60cf852e94df 0x1a12539c3171175 0x179c30f4a758cde) (w 0xa3c14383bc94ef 0x39c070801a94f3 0x29f62e4882894f7 0x119453fc4ef0a45)))))) (q (q (q (q (q (w 0x130a540c18702fe 0x27443d24a838a1a 0x1d9a4e8c5f90836 0x2a1e3f38a858f92) (w 0x1f243a04a898986 0x1052546c77b1517 0x1dec02d86d50e82 0x16c3f74a8f8fde)) (q (w 0x2a4e3e086c89523 0x194254ac26d0471 0xe041284a978cfe 0xc7440c4a9986de) (w 0x1c549874c9537 0x27ac2984a938836 0x31c1a3867e953b 0x14a254fc2df0ca2))) (q (q (w 0x1f54343499d933a 0x266c3434aa18da6 0x2a0a552c5331547 0x1d5c553c6db0ec6) (w 0x2aae1ee88289553 0x2ab63ac87d70e7d 0x1494557c4bf09bd 0x1b543bd85329563)) (q (w 0x2ad620a8ab38e82 0x2ade09d84f509e1 0x12d255cc67b0ca1 0x2aee39f86d30eb2) (w 0xf9c4148595081e 0x2aac35488310906 0xe141284abd9046 0x13ec529437186e2)))) (q (q (q (w 0x178c0198446870b 0x2fc21782510036 0x5b40b5813b0272 0x4fa019c38506e2) (w 0x1dc217801b0cf2 0x4fe1c2803300fa 0x1e3440c81e30aa9 0x9d440d86d3057a)) (q (w 0x103c01880ed0e7e 0x2fc2ca82510036 0x5b40b588290cf6 0x10f421f8aab0d32) (w 0x20c41f3849d0932 0x20bc1b883d3070a 0xe164eb86a286e3 0x65c223c5130a62))) (q (q (w 0x20bc1c6813f1026 0x111e1c78446827f 0x1b1c1c68a070625 0x15402880070d8a) (w 0x1b5c39186e5014a 0x7dc3bb877d0db6 0xe6a2f1c81f102a 0xe6e0c381810682)) (q (w 0xcc03885e30a65 0xaac0d384471026 0x7641b8813f0fde 0x18a44188483103a) (w 0xfdc25386310c5a 0x1494025882f104a 0x80c54d403387a6 0x1b3a019c81d0066))))) (q (q (q (q (w 0x1ddc29940718da2 0xdc616f80c6827f 0x260400d813701ca 0xc7407883831032) (w 0xf4c18a83131036 0xe3402581f703b2 0x204c09f86db0e46 0x2ac4019818b088e)) (q (w 0x120c356881d0ca6 0x18a425086a91062 0xce4118abd0c62 0x2aac20785951051) (w 0x14cc3bd86d50e82 0x120c01988110342 0x1ab4354881d1062 0x2072019c82307ce))) (q (q (w 0x111e35b813f862a 0x3243f781a71469 0x19f42178a9f092a 0x87c0f6861f04a2) (w 0xb7c328882f03b2 0x194419e82fc8bc7 0x8e415f825105ba 0x1f640648a20867b)) (q (w 0x171c33e8683153e 0x94416f85e30ca2 0xcf40f781ed0036 0x206c33784cb099e) (w 0x20c435b8447103a 0x7641e988290b2a 0x208c41a882f0096 0xc0c223881a8bc7)))) (q (q (q (w 0x1a1c53e834b1062 0x12f431480c90d06 0x1b4c3ac87d5096a 0x13c11084110e7e) (w 0x208c41a83e70bc6 0x111c2ca88308bc7 0x19f632a881b1052 0x208c33e8aab0bc5)) (q (w 0x19f653e86828bc7 0x1d643ea84b50c52 0x2aac207873f0da6 0x208c41a83e71062) (w 0x1a1c1d685328d9f 0x1b4c36a87d50ef6 0x2aac207873f0e82 0x1b3c35b881d0cde))) (q (q (w 0x1b3e411883507ce 0x12d4368c62d0aa1 0x1b5e36987590f1a 0xeba2f1c5e30d9d) (w 0x413e80df06ba 0x1bb43d281010bf2 0x1d2c36186c70dd2 0x129c20d83130e92)) (q (w 0x12f428485270c62 0x265c4c186a1096a 0x1c8c3f087310eb6 0x1f6436d86d30daa) (w 0x171c34187d30faa 0x187c1c6866f1556 0x1adc22382c9103a 0x120c24288310fde))))))) (q (q (q (q (q (q (w 0x178c239847b08ea 0x7dc32c855b0406 0x20b42b6856f0ad2 0x20d441283f7103e) (w 0x76410440019046 0x1adc18e881c888f 0x2ac401980011032 0x18c61d186be8bc7)) (q (w 0x133c0c346c78a4a 0x1fac4f585288d9f 0x1bb64cb85130dcb 0x62c0dc8a8f0a65) (w 0x207437688130d9e 0xf9c148828f0d8e 0x16842418835104a 0x440c85e31062))) (q (q (w 0x7641048ab10066 0x2ac401980010096 0x1a0c305869e8003 0x1ddc3e987e70a52) (w 0x1d8c3b386db0daa 0x1e043b540338986 0x286a391c7270bc7 0x260400d8a0781ca)) (q (w 0x1a1c1d389829437 0x1ddc3e987e70a5a 0x1d8c3b386db0daa 0xe9e33784a30986) (w 0xffa510c66f0d05 0x119402583d3099a 0x36c25b40018002 0x29f632c866a94a7)))) (q (q (q (w 0x2a6e0008a8f8ad2 0x1b3a54fc6550cd5 0x266c29946cf835e 0x155255ec6831557) (w 0x285255fc1e30b36 0x262c2ab88310b8e 0x2afc40c82ed07ba 0x1e3c25e84b50c5a)) (q (w 0x15a43ec86d50eb6 0xc5440e80010ade 0x195440d882907ba 0x208c54d8653106a) (w 0xa1c16382089583 0x171c2e488310c3a 0x12c56081d90d06 0x19bc000856f0ad2))) (q (q (w 0x206c4148315103a 0x2a6c32988350caa 0x27a64f4852c8003 0x1fea54dc3dd11e1) (w 0x128c2614ac18162 0x2b1624185329587 0x186a563caa30a59 0x186c2f3862304ce)) (q (w 0x2b2e3c087449593 0x271237bc6d90ded 0x6bc1e383c506f2 0x27141b483c0959b) (w 0x2b34567c2bb04a2 0x12242984ad1835e 0x2b5618c88d295a7 0x15a432c866b0caa))))) (q (q (q (q (w 0x28544704ad78002 0x12f250ac5c70b92 0x6bc5674ad987ba 0x34c568883e959f) (w 0x1d6c4cb885f15b2 0x1f6436d86d50fc2 0x233450a86830fa6 0x237c46c831f0cde)) (q (w 0x196433586550632 0x80c2b7856903b2 0x2b461ee84b4942b 0x14ca56dc0d3107d) (w 0x27bc3ec4add88e6 0x1a0c570c4bd15bf 0x1b2c364800695c7 0x12f455684108d93))) (q (q (w 0x2b960f1893a8d97 0x2b9e2518aa9096d 0x2ba61478287077d 0x224dc49b0c35) (w 0x11cc30d4aeb8656 0x153c463840f15db 0x1f6434185c70b92 0x1d6c36986d50e7e)) (q (w 0x22fc1ee84bd0eb2 0x1fdc0d185328a9f 0x187430d82cb08e6 0x1a0c1ab85c71166) (w 0x1b543bc87d90d0e 0x231c3ac875b0da6 0x35c1ee898b097a 0x19bc575854f117e)))) (q (q (q (w 0x15bc2b483e701ae 0xd5e0008ad7142a 0x166c56c8aad0825 0x22c446c805d07ba) (w 0x179a2a7c3e70caa 0x2bae30e8623087a 0x15a432c854f0cd5 0xd5c0008ad7142a)) (q (w 0x2bbe2cd84128a9f 0x2b72578c4730c45 0x1724470861b022e 0x1f543bd86830b8e) (w 0x1cfc3a086d30daa 0x166c33783dd0826 0x195445888d900ba 0x19641f3854f0cd6))) (q (q (w 0x2b5c50a856f0ad2 0x1a1a1abc3570002 0x144c434454f8696 0x1745774a158a1a) (w 0x2bbe1ee88d895af 0x187a579c6ff0f55 0x14cc34184730b8e 0x1b4c36a87790fb2)) (q (w 0x1a0a57ac7590eb6 0x11cc30f4af7886e 0x2bee1ee88be95f3 0x1fe257ec0c90979) (w 0xd0c3284aff890a 0x2c0e36c87289603 0x76410f82230679 0x2c1616f801a867b)))))) (q (q (q (q (q (w 0x942583c2ff1302 0xc7c0004b098406 0x172435b88e09617 0x231a586c8d9119a) (w 0x22cc45f86b70b92 0x2c461c486a0961f 0x2c4e24185a10829 0x103a36cc6d90e41)) (q (w 0x165424186d30e7e 0x1adc34188e10faa 0x23644668b0d15de 0x433783e70632) (w 0x103a390cb0b06ae 0x1c5411e4b158906 0x1a0c56f84b68e2b 0x2c663138550962f))) (q (q (w 0x29c4c089b10035 0x68c1cd88410ff6 0x187c57a818b0336 0x133c2658861067a) (w 0xf4c1018997099a 0x15a402581d90cb2 0x23dc32a856d0ade 0x171c3ab86db0fc2)) (q (w 0x1d6c36a87d90d06 0x2b5c45940a78cde 0x1f64343834b014e 0x1d6c36986d50e7e) (w 0x23c454d84bd0eb2 0x29e33783e70d6e 0x2c4c209859b12b9 0xf744ae433d80ba)))) (q (q (q (w 0x2c3c02e833d1626 0x1b5439f87d90d06 0xcf63ac875b0da6 0x2bea3a6c74d0835) (w 0x19bc19e84bd0646 0x26c61ba8a1a867b 0x6241de81b90129 0x27f410f80bf072e)) (q (w 0x2bd616f82fd05fe 0xb740148a5d04a1 0x6c0f782fd05f6 0x1f54343834b15ea) (w 0x66c29987790da6 0x120c376886d1096 0x19bc1ee895b12ba 0x149434086bf1362))) (q (q (w 0x94257ac1d90caa 0x1e45824b1b86ce 0x27140f6827505fa 0x202c16281b9077a) (w 0x21d40cd8a35090a 0x1e64d8896f10a6 0x172451a819b1095 0xd2c2e380790906)) (q (w 0x1f644cb86870d06 0x1d6c36d86d50fc2 0x26c457a84bd0eae 0x1334267833d0406) (w 0x1c8432a80a70d7e 0xf9c1e9866f1616 0x15a402581d90a4a 0xd5c34083f70002))))) (q (q (q (q (w 0x1a0c4cc873e80f3 0x120c2e483dd081e 0x29e42588530b2a 0x21b219ec323118d) (w 0xcf44c584830dda 0x824148828f0d9e 0xdd44d8830303be 0xf4c35f84cd014e)) (q (w 0x12c0ec852507ce 0x29e32a866f0d02 0x155419ec1df05f5 0x1a1c316834b0d9f) (w 0x1d643c687d5096a 0x174209873f0da6 0x3241f388b30b36 0x1b5635b8a9b11e2))) (q (q (w 0xdb61bf836d04a1 0x1b54101837f960e 0x29c35b88f71082 0x19bc58587210caa) (w 0xd5c02581d907a6 0x403c80d30192 0xbfc0f78b0480f3 0x18a434340a78606)) (q (w 0x1b4c3ac87d5096a 0x1b6e3da87b28dab 0x14cc30b87218efa 0x14cc546840e95eb) (w 0x120c1ee8595160b 0xf742ca840e960f 0x2c7e4c7873e963b 0x22ca547c653151d)))) (q (q (q (w 0x4590c323063e 0x2c9654786ad1647 0x942593c31f11f1 0x2ae60f682df1572) (w 0x2ca618f83191199 0xb7c55c85c50ca1 0x19641e9801b1652 0x194c2b6804b03b2)) (q (w 0x7bc5944ab98406 0x1ab42658b251572 0x255cc001151e 0x1aa43354b259652) (w 0x2cb6356866a9657 0x1aa45934b2f8ca6 0x2cbc0008b25153e 0x1942592c6590ad2))) (q (q (w 0x23c2346c2fd0d1a 0x2c9e18f83e7160e 0x23dc420850b04a1 0x6c59381a50336) (w 0xf4c34682df05ba 0x1d0a285c04b03b2 0x35c56d468d8f6a 0x30e06182e295b7)) (q (w 0x15b4265850b1651 0x15a459782030ca6 0x45928ab90cb2 0x194c2b486590cd6) (w 0x15a432c8b2d1646 0x66c420450b8ca6 0x278c3794ab9834a 0x1b0c36080068de7)))))))) (q (q (q (q (q (q (q (w 0x1b0e18c8a108d83 0xc7c47e86b70cd6 0x2c8e2b4865912f6 0x215c4b0819b160d) (w 0x239450888cb1362 0xc7c18c832311fa 0x12c0ec83e707a6 0x403c850b1646)) (q (w 0x142e53c820880f3 0x1dda4d8c4a31505 0x14341d34aa7954e 0x7641bf8208874f) (w 0x2c8e3ea8a6e86ff 0xef2592c7310da6 0x149426f4b278372 0xc8c459407980f2))) (q (q (w 0x2cc628689e8965b 0x2bca599c9b11285 0x1a8c14185f90716 0x11741ff4b358d3e) (w 0x23aa59bc3d30c46 0x2a3c3568b39863e 0x219a547c00100f2 0x120c4a14b3b8a26)) (q (w 0x80c54c80a6967b 0x23da59fc65303b2 0xe544d74b41863e 0x29de53b86be9687) (w 0x286a5a2c6550cd6 0x19540ec820306da 0x80c19188b89437 0x2af25a3c0790002)))) (q (q (q (w 0x24ac42285c90336 0x120c49b89311436 0x1b4c3ea86829693 0x8225a5c5c90da7) (w 0x12c0ec83d31692 0x1adc499866f0002 0x24dc1ab8b0b11d6 0x2b545a38079151e)) (q (w 0x2cf2000c00100f2 0x279c264407987ee 0x22ea547c50d06af 0x1fac59a4ad58a1a) (w 0x1dfc563878106b6 0x1dfe286866f0a5a 0x2b02585c137018d 0x14c4027805b0316))) (q (q (w 0x1f8c39e87771626 0x26c428684830ec6 0x1ddc2944ac191f2 0x26c459ac7630fc6) (w 0x120c49b850d167b 0x3c4101839a968f 0x7dc18e83131162 0x3142594b49919a)) (q (w 0x1a8c3158b48818b 0x62c0cb83a910be 0x1ddc3f387270a62 0x1dac3f187c90f02) (w 0x14344d887630ece 0x1ab447088cd0906 0x234c47288d50d52 0x11a4232866b07ce))))) (q (q (q (q (w 0x19641e984d907fe 0x12c0008a110ad2 0x2d3618e885c9693 0x14940c581971502) (w 0x231c2418356969f 0x2cc21abc31d01fa 0x2d3c18e88b90946 0xea41894b4f87ce)) (q (w 0xe0c17f82d30a5a 0x7dc0c28103028a 0x65c1ab4b5181e2 0x1ddc3938b51169a) (w 0x1d8c3b587e30f02 0x2d3c07881210992 0x119421383e70a1a 0x111c147824908d2))) (q (q (w 0xf4c0ec89a907fe 0x2b0445943578096 0x11741f3835711d6 0xa1c35686a908d2) (w 0xf4c26c83ff088e 0xc7447643578096 0xd5c5a6c8bb1583 0x10a433586ad167e)) (q (w 0x15a432c84d907fe 0x7645a489a91422 0xd5e1e980010096 0x215c59fc1a11661) (w 0xf9c18e88cb1436 0x12c1e983ff0852 0x251c49b84a31692 0x286e00084d906ae)))) (q (q (q (w 0x23f45a386b712f5 0x251c33583e71436 0x15a432c84d906ae 0x15621abc0011422) (w 0x2b9a50dc7810f26 0x62c5984b4781b6 0x2d3e078812a9693 0x2363c6090d8d)) (q (w 0x1b40584b5189b2 0x2d5618a835696a7 0x23ac28684831679 0x1aa435688ed11f2) (w 0xf9c32c8b550cd6 0x258259ecb510ad2 0x1d8c3f1873d163a 0x13644a389b10906))) (q (q (w 0xf9c35b897b126e 0x2d5e18a88fc96ab 0x2cf41ab800116aa 0xd5e2b486590cd6) (w 0x1d8c3f187570969 0x2d561ee89b1167b 0x251c251896107ce 0x13641ab8653126e)) (q (w 0x1adc5ab43578002 0x6445634b5992f6 0x1a0a5aec36116b7 0x3143284b5f8b92) (w 0x6041a080c30cfe 0x23b2061c3d31502 0x30c0da80c5862a 0x25041ff842708d2)))))) (q (q (q (q (q (w 0x12c1e981d909b2 0x2d8617286810a4a 0x14345b084d910d1 0x42b686590a0a) (w 0xffa5b1c3570cca 0x21a45b08b6588ca 0x2d8602583d309b2 0x18cc2fc81d515e5)) (q (w 0xd4c174844f0506 0x260c2db825f0c16 0x1a0c34385290d3e 0x1f4c3bb87e70f7e) (w 0x1dac3f187c90f02 0x26c457387630ece 0x2d84579c66f0946 0xf9c32c855b16c6))) (q (q (w 0xd5c33280010ada 0x2d8e18a88ea96c3 0x109c23480c3036a 0x24c443384d907fe) (w 0x149402583d303b2 0x13641ff40c385ca 0x30c232804b07a6 0x1a04000856d0cb2)) (q (w 0x30e5b083570cca 0x14a2171c2e3152d 0x1adc4998a978906 0x1ddc3f389ff11d6) (w 0x1d8c3b387e30f92 0x424493850d0992 0x3c433783e710ce 0xd1c1a2865096c3)))) (q (q (q (w 0x61419f8b00868b 0x40c25982e3068a 0xcfe2868af285c7 0x11a419f82e310d1) (w 0x136409083ff084e 0x19642ad81d916c2 0x15b402583d307ce 0xb941ab86810002)) (q (w 0x2d92090c0c30cca 0xb8e02583d309a2 0x10a4439810907fd 0xf4c06182e30242) (w 0x1bb2061c0010096 0x3f447686b700f2 0xc5439a87290626 0xb544c283950fda))) (q (q (w 0x12c1e981f707fe 0x30e061851306ae 0x4862e8835f0d09 0x30e00084d90185) (w 0x3c4171c04f0255 0x269c2648b130192 0x1f243ac87630e82 0x1ddc3bd87d70fc6)) (q (w 0xd1e24185290ef2 0x13461898723098d 0x61c0c281030289 0x1c8e3ee8b5e8ccb) (w 0x234c1ab83e7074d 0x1ca60618b5111aa 0x2384337850d0065 0x128c39488cd0d6e))))) (q (q (q (q (w 0xd5c1f388d511a6 0x822019cb510186 0x76414783b3014e 0xdfa061c04b07a6) (w 0xd140a2837514f2 0x142c54d43458966 0x1a1c25a834b014e 0x62c3f187d30eae)) (q (w 0x19bc5418b310ec6 0x7644d483e70946 0xdfe32a83d30096 0x6140c381030689) (w 0x1bb443481b50186 0xf4c02581d91352 0xdcc58d40c38caa 0x1adc03c80c2868b))) (q (q (w 0x10a42b6837f11da 0xffc2348465084e 0xf4c00086590066 0x30e1ab804b16a2) (w 0x6d454780fd10cd 0x29c1048a790316 0x12c0ec89a907ce 0x1994433437f87a6)) (q (w 0xd9c1dd83b30dda 0x24cc241837f06ea 0x30c49388eb0d6e 0x1194213865506ae) (w 0x401983ff08d2 0x30e0258b5107a6 0xdfe101831d1171 0x30c1ab86810d8d)))) (q (q (q (w 0xdb442281a10efe 0xd5c2ad81d906fe 0xf4c1ff84490852 0x2d4449380c30096) (w 0xdfe019888b125e 0x8240f882871689 0xbec17f82df0036 0x29e32a81d9014e)) (q (w 0x29da1ddc31d1175 0x24ea259c3a30d02 0x12ca285c9431316 0x1174061823f050e) (w 0x2d441ff8429083a 0x12c2b4856f0a4a 0x2d4a259c35707a6 0x6cc104856d8592))) (q (q (w 0x144c24288691002 0x6843bc852d0a66 0x76459188470fae 0x12cc1b686bf074e) (w 0xe8c053834b06fe 0x107422e84690186 0xcc4d483ff0852 0xf9c32c81d916a2)) (q (w 0x15bc2b4804b07a6 0xd5c34080010a4a 0xe9c18a88d48067 0xcfc47640a787ce) (w 0x29e1f380a7119a 0x29e0538b6311a5 0x2d740c5818510cd 0x2114286866f158e))))))) (q (q (q (q (q (q (w 0x24ea061c8d3124e 0x2ccc4d88079163a 0x1f543eb873f0eca 0x1e61f3866f0d0e) (w 0xda419c833b0186 0x30e1a5846908ca 0xdfe337819f158d 0x249c42287ff0a1a)) (q (w 0x98c11c806d00f2 0x30c128837904d2 0xe82061c4290696 0xf1c1e08341159e) (w 0x119653d81bf02d2 0x12ce2e4866f1339 0x24cc332c50d0906 0x1ca649386c79256))) (q (q (w 0x128c57381531661 0x211a3bfc36111aa 0x1e43bf883f067e 0x29c06184650e52) (w 0x109c22e84fd1592 0x13641ff8429083a 0x156c0ec8209153e 0x12c1e983e70cb2)) (q (w 0x4292856f0ad2 0x1e601983570d02 0x2384458818b068d 0x128c286833f1662) (w 0x142c57288ba814f 0xf9c2ad80a711aa 0x283c30840a789b2 0x143425940c38d3e)))) (q (q (q (w 0x12fc59b86c6867f 0x136449343478096 0x19540534347868e 0xffc22e86230cd6) (w 0xd1c1e9865909b2 0x1e414382030096 0x15a42b780010066 0x2b7c25a400186ae)) (q (w 0x1e2a019c3dd0d16 0x2b7c34340798fc6 0xd8406d89a7014f 0xe5407e84d0868f) (w 0x119613081f286af 0xf1c1df81bb0741 0x7cc130823f0486 0x1842285c2ff0062))) (q (q (w 0x18b42b0456994aa 0xadc1a2456f898e 0x269a3bfc3c50782 0x98417e4a5581a6) (w 0x29de13386930c92 0x12da285c50b05f9 0x29ee33780a7814e 0x1f82547c5eb0d3d)) (q (w 0x283c30a4ac980f2 0x1bce379811c959f 0x1a9a572c7c90fcd 0x19aa579c987150e) (w 0x19642d28b018d6a 0x2ab655684169627 0x1bcc25c4b1b8972 0x1e3a379c18d01a6))))) (q (q (q (q (w 0x278425c4b2394da 0x189c3414b3387ba 0x1f243f38982968b 0x34c53d47678ece) (w 0x2d4e4e684b696a3 0xd125b0c519130d 0x1e725b1c37712ee 0x2b6c5a94b658f02)) (q (w 0x2d4e46984a3130e 0x2d9e1b4837904a1 0x12e25b4c6f70239 0x28143ca4b6b9536) (w 0x15142e485630d0a 0x2d965b28744940b 0x90c16e81f305f9 0x2dbe0e283c696db))) (q (q (w 0x257a5b8c7d70f2d 0x119c3024b739316 0x2dde58f841296eb 0x2de62fa85f71431) (w 0x104a5bdc62d0ac9 0x1f243d84b7d932a 0x2e063cc861116ff 0xe441c985151431)) (q (w 0x1a7c22684350ba2 0x1f9c30a86110d42 0x1e643f187c90f5a 0x19bc0fc85670f2a) (w 0x2e042b147958bd6 0x17ac5024b818b92 0x27342634a058cde 0x2e0e25183ed134e)))) (q (q (q (w 0x2e062a285eb1701 0x20725c2c5191309 0x2e261918b8789b6 0x18425c5ca4d0aa5) (w 0x1e5441a4b8d9322 0x8342858377171f 0x2054416881f102e 0x271415c83c49723)) (q (w 0x6ec2858373068a 0x1e043ce85649727 0xd5c5cac76b0c5e 0x20c45c98813136a) (w 0x7e418b881b1722 0x1ae410686350c8a 0xfb42c8882f102e 0x135441288230946))) (q (q (w 0x8542b24b9189b6 0x1f5c39f87970826 0x15141ee8abf0f1a 0x19ac32a88291036) (w 0x208c2c883ed1722 0x1ae426d84d5104a 0x2afe2f58560842b 0x19545c8c3171035)) (q (w 0xae43ca88309727 0xf041bb8345106a 0x3f440981bb078a 0x20bc416881f102e) (w 0x15144144b97902a 0x1dac3c0879d0aca 0x15f435c8b97098e 0x7e441184a307da)))))) (q (q (q (q (q (w 0x131c5ca84d08ed7 0x20c43498b8e972b 0xf1c32482c304ce 0x6ec4e283730a16) (w 0xe245ca80fd1026 0x7e418b881b0ed6 0x209441183ed0946 0x1ae41068b9309aa)) (q (w 0x207c40b82150afa 0x85640a882f105a 0x142e4e283730a15 0x12ec3b5cadf0d11) (w 0x1e3e3e4878e971f 0x7843448b230aa5 0x1e043c946898bae 0x2e5e51785509727))) (q (q (w 0x1e625ccc5c70d25 0x272c3f04ae595ca 0xf1c16189c48fc3 0x1ed43cd49cb8782) (w 0x2dc65b887588f37 0x2e6e2518aef0971 0x2e2419184db0429 0x1a261b18688842b)) (q (w 0x20aa5c4c5c90d09 0xc8c10a8b9d89b6 0x2e7e1f3857a842b 0x172450dca1b0ebd) (w 0x2e8e302857a9743 0xbea3c8c7b50f21 0x2dfc3a04ba581d2 0x121c20b86170e83)))) (q (q (q (w 0x77c1814ba780b6 0x12e42ac834b0192 0x1d743c68ba98d0a 0x1ebc3da87d70fb6) (w 0x1f545d44bab8f66 0xf123c6c7590f1a 0xd144e28ba9850e 0xb044e24bad86e6)) (q (w 0xa6a5d7c3c1078e 0x2eb44e282b7011a 0x2ec65d78373068a 0x1f945d88b851025) (w 0x18442f4878d0fae 0x20bc40b866f1756 0x1fbc0e585c90946 0x1e362e483dd174e))) (q (q (w 0x15625d5c64905fd 0xbfc0ef86491732 0x99c1e34b998606 0x1a54220853d0bca) (w 0x14f41e34bb38d26 0x7cc2e382610d2e 0xbf40ef80310ab2 0x1e4c5cc8bb30c92)) (q (w 0xddc25a875f0f02 0x20a41ee878d106a 0x15f441888230946 0x13543358b13104a) (w 0x205c32c820d0caa 0x20745c886b9105e 0x856191821509b6 0x19843438a6d0f8d))))) (q (q (q (q (w 0x1f0a3c6c66f0ebf 0x19842648a6d9326 0x27243304b9187da 0x198453684c49393) (w 0x4e41a44bb58946 0x2a1e5438986976f 0xbea4e4c9c91305 0x15c2014c0290056)) (q (w 0x32419e4bb98bd2 0x2e9e2e48ba69777 0x85419183251065 0x198452384b6977b) (w 0x2e143f084b6948f 0x24d44a288770946 0xc943f0c0c912fa 0x4ac26b8537030e))) (q (q (w 0x8240238043007a 0x83453c83c10d66 0x61c3f04bbf8392 0x28ac02184d70a6e) (w 0x3ac1bb81c9064a 0xc944b94bc181c6 0xf1414383451787 0x28aa5e0c1c91782)) (q (w 0x38c5e08047064a 0xc4a5e0cbbf01d6 0x77c34e830105a6 0x1ebc10e89870c2a) (w 0x1f5c39287110eca 0x29bc02d84870faa 0x25142d080b1101a 0x135c091853f126a)))) (q (q (q (w 0xd2c0fb81c901e2 0xa44143837712fa 0x1aec4bc8973068a 0x61c5a18876843b) (w 0x87426b8537128a 0xa441bb897d0696 0x25cc1a28287078a 0x2efc5e083250392)) (q (w 0x4ac01e8208843b 0x108404082748523 0x60458b81450b8e 0x25f43f080b10cde) (w 0x1acc1db853f0a6e 0x251425180c90392 0x257a040c93509ae 0x1f5c39f841707ba))) (q (q (w 0x121c4d387590a7f 0x25e440685a100b6 0x2041e382c30582 0xd1416e82f504a2) (w 0x38c07580c912e6 0x135c4a280e9126a 0x1d5c4d340818392 0x1a764c387630fc6)) (q (w 0x1c9607e87118a32 0xf1c13089c510ee 0x2dcc4bc4bbf92e6 0x2f0635986bb12fa) (w 0x20417e81df177e 0x24d40648973068a 0xf40e484d7128a 0x83414889a90086))))))))) (q (q (q (q (q (q (q (q (w 0xa4614789210392 0x11e14780470411 0x82649985eb1259 0x158a5dfc3ed1285) (w 0xc941484bc58bd6 0x11e106821d008e 0x135c10ec3251289 0x128c19289348523)) (q (w 0x1e43b142918522 0xfb41ee84c70aaa 0x26bc4be40798a8a 0xe244e2832510ee) (w 0x28a61448a28935f 0x3f428c8a871709 0x2f1e06484b6950f 0x20404980451745))) (q (q (w 0x248408f81271352 0x20632686450732 0x4ac5d1c03f0aed 0x7c44d9801b0b66) (w 0x193416f80810606 0x24840e4820d0c8a 0x77c5b94081938a 0x2a1c43b808105fa)) (q (w 0x1aec1d9897d12f2 0x2f1a5b9c9350d66 0x261c3b187e30eae 0x142c43b80fd0a32) (w 0xb0c0404763926a 0xf1c14482510742 0x8343b182dd05e6 0xc0a040cb730392)))) (q (q (q (w 0x1d8e1b983c704c2 0xbfc18182dd1451 0xddc4d74bc9878e 0x2043b18bc90696) (w 0x2f0c0e4832516e6 0x1a1c29f87d48103 0x25e42d084870cde 0xd1415c805b12fa)) (q (w 0xf14406834b06ee 0x24d40e4877f0782 0xa342d989a28a7f 0xc0c16e826104a2) (w 0x27a181c3b905fe 0x16c24380a302a2 0x546043808d101a 0x3c430a8403098d))) (q (q (w 0x54414d81870bd2 0x1d943d7875b096a 0x1f643eb87c90dc6 0x215453d8a6f0faa) (w 0xef41a58375068a 0x168454388770606 0x1aec29b897d12f2 0x724106853f0d66)) (q (w 0x61a0a8c9350522 0xd1429b87e10122 0x7241de83c506ee 0x24844d4811f09ae) (w 0x21dc28281868607 0x1ed43b489b51586 0xf9c2d084150e86 0x1344bc805b090e))))) (q (q (q (q (w 0xadc14582b9101a 0x28c0aa809e8517 0x1f5c02d84870dc6 0x21c0448759101a) (w 0x25e40c38bc714f6 0x1aec29b87e112fa 0xa2c1a283c10d66 0x49c4d488550606)) (q (w 0x54406480e9023e 0x135c0e48921126a 0x11c14880811786 0x1f343304047864a) (w 0x257a040c7450f02 0x1e043ce85650a8a 0x16c24384150e8a 0xadc15c880d12f2))) (q (q (w 0x27e4b48591068a 0x28e4be879512f1 0x247c4b886b30d76 0x27c1e241519152) (w 0x29dc051409f8782 0x27141b983c71396 0xe245ca80fd10ee 0x16440fc8151013e)) (q (w 0x247c454896907da 0x2f0c023832512e2 0x135c10e82910392 0x27e1d18215008f) (w 0x28e34189b90c2d 0x1a0a0a8c7e50d41 0x87625a815595be 0xa462e4828b87ba)))) (q (q (q (w 0x24d44a284a312be 0x19bc35d897909ae 0x2ed2181c3a3042a 0xc94181453f8a32) (w 0x18e432682fc8607 0xf1430c85b28dc7 0x2eb44e285770af6 0x7c44e245b386e6)) (q (w 0x1d0e1e082fb0c33 0x1d643eb876516c1 0x1d6e2518745896a 0x21da232c46505f5) (w 0xf7449089b30eb6 0x25e23dac0f112be 0xae43eac80d174e 0xd144e283c50efe))) (q (q (w 0x24088874306e6 0x72408f87b50016 0xf742cd84d7128a 0x105a088c93512be) (w 0x3f45b04743890e 0x2ebc4e587d48f6b 0x1f5c3b287b510ee 0x4ac17c8bc70eb2)) (q (w 0x257c2cd83dd0222 0x11c49a89450946 0xc0c5e181c909ae 0xc02088c3a3042a) (w 0x119217cc6390c9a 0x1a232c3c70052 0x19bc051407180e2 0x21dc07e875a8147)))))) (q (q (q (q (q (w 0xf9c4af83dd0b66 0x104a2d9c3ed12d2 0xf7425185b31576 0x257c2cd846512be) (w 0x24d44a286350c72 0x13c26b8047024e 0x2f0c0e4820d0222 0x11e18183a3042a)) (q (w 0xf02088c05b082d 0x11a10ac34b0712 0xc944df4047864a 0x21da023c047013e) (w 0xdcc4d7409f950e 0xf1c1e2834b06ee 0x224058430392e6 0x25145e0830288cb))) (q (q (w 0x72426d84d7126a 0xc940238217053a 0xf7459e84c4808f 0x1d0420a42178946) (w 0xc0e24385eb0c2a 0x291a2d9c5450ac5 0x296433047598946 0x2dfc3e3475b8f66)) (q (w 0x1f1e33086150f67 0x23ea19ec34b0679 0x1cca3eac31d064a 0x121c30b47338e6a) (w 0xfb42a285648fc3 0x171c33686929243 0x11c26d87d49353 0x26be1a5878c808f)))) (q (q (q (w 0x26ce3f782a91061 0x296601e80430155 0x34c55dc4a314f5 0x1bd45c98554967b) (w 0x634379811d0c5a 0x1bd6590881c8de7 0xf125b0c3231065 0x208a5b9c1bb138a)) (q (w 0x204c1bb8835150e 0xa74417837316e6 0x2dfe35c84d5104a 0x208c1f684a31729) (w 0x26cc07e8b131056 0xe240dd81cb1026 0x20945bf83bf078e 0x195435c84d5053a))) (q (q (w 0xc9437a8b610646 0x8345de821b0426 0x240774047808e 0x2b9435242138022) (w 0x2d865d084b88437 0x11a3ccc7c90f31 0x136c4554047863a 0x205a5bfc047064a)) (q (w 0x11e0238b7f0646 0x2dfe1bd836b04a1 0x1c125c9c3e71771 0xc9447147058e6a) (w 0x286c25a4b95862e 0x11c26d8b949437 0x2e9e191881a9743 0x11e18b80471742))))) (q (q (q (q (w 0xf1a5d0c0fd10f1 0x1a4a5d6c3730586 0xbfc5e486490b7e 0x21ba5dcc3770782) (w 0xf744b04bbd81fa 0xbc13581f29783 0x171433f426b83ae 0x181e2e086068cff)) (q (w 0x1002301c5c10c05 0xf4c1ff440187a6 0x82e0ec820a87ff 0x1792302c5c10c09) (w 0x16fc2f345e58b7e 0x7ce0eb81f28bcf 0x28a20fac1d703e9 0x17045ba4a2983ae))) (q (q (w 0x1a6e074869a96eb 0x176a2eec5b70bb9 0x16dc2ec45db8b6e 0x26de32289b68bb3) (w 0xfd20ffc1d103fd 0x73c0f543f5879a 0x17e62dc85f883d7 0x24822a3c5bb0a8d)) (q (w 0xe0453b49218b06 0x2db61268b6c94ef 0x2e025d7c1b9175d 0x15fc5024b818afe) (w 0x115628b8454940b 0x2ec25bcc5b916f1 0x19545a94bb18372 0xc0e2c4830296a7)))) (q (q (q (w 0x1bca5d9c6b31765 0x195c5cc46f381a6 0x1e562c587949733 0x1a366c6cd000d) (w 0x1c4c11e40078d8a 0xcde3958336847b 0x106a362c7490835 0x1d3c20d47138e96)) (q (w 0x1d263a8841a8e57 0x116a20dc7530835 0x1dbc275445b8eaa 0x1d3e3b984ea8e97) (w 0x151a275c77109d5 0x1e242a347518f0a 0x151e3c385468ea7 0x18ca3aac7bb0c65))) (q (q (w 0x1efc319476f8f7a 0x116e3f1845a8c67 0x1d2a19bc7d7066d 0x1f5c3aa474b8fae) (w 0x1dbe3e4876e8eab 0x1c023a7c7810e9d 0x1cd437347018e6a 0x1cd63e787368dcf)) (q (w 0x1b1211ec7cf0479 0x1f4400346c58f9e 0x1c4e3e88712800f 0x1c32375c7c10dd5) (w 0x1f0439d470d8f82 0x1cee3e087508e6f 0x1bea395c7a90e55 0x1dd436646fb8eea))))))) (q (q (q (q (q (q (w 0x1d263ba87488d9b 0x1c3a37ec72f0df9 0x1cbc370470f8e5e 0x1c1e39787068dc3) (w 0x6a38fc72f0e3d 0x109400d472f9232 0xf561ea801a884b 0x6a3a8c9170035)) (q (w 0xf4c00d43c98792 0xf5e1eb801a87a7 0x6a20fc41f0035 0x22dc00d442b8856) (w 0x1dce486801a8ee3 0x6a3bac9010035 0x249400d478191d2 0x1e1e48e801a8f0b))) (q (q (w 0x6a3c4c9050035 0x208400d47a99222 0x1ef6484801a8f77 0x6a3dfc8d10035) (w 0x210c00d47c18ffa 0x6600c842e8037 0x10ba007c00f085d 0x228c3974015802a)) (q (w 0x1cbe4508750885f 0xf5a1e4c8890791 0x7543a943d783ba 0x151e0ea85468ea3) (w 0x1dc239dc1d50e75 0x22643b9475390fa 0x1dce44687748ee3 0x1e123bac8850f01)))) (q (q (q (w 0x229c3c34781915e 0x1e1e44887888f0b 0x1eea3c4c89d0f51 0x22543de47a9902e) (w 0x1ef644087be8f77 0x6a3dfc7f50f81 0x195c53b401b9076 0x1f262c68b908f83)) (q (w 0x28aa03cc58300f1 0x25cc00780150032 0x2e1436987e48f9f 0x7d2369c5c90cde) (w 0x1f823e8c23504c2 0x236a3ebc2ab0b92 0x165c43647e187da 0x1fd62cb892a8fc7))) (q (q (w 0x25823fec59711b1 0x1ecc30b48218b2e 0x1ece2ce84870cc2 0x15ec421c5e90d41) (w 0x2aa451c6470cda 0xbf245bc289052a 0x2db416e88d18062 0x1f04144825111d3)) (q (w 0x24065dc83c70782 0x241617d826b02d9 0x263c4cc8b450aa5 0x129c2528a929213) (w 0x244606984bc921b 0x28d248bc483082d 0x2acc20b491981a6 0x24960ef8554923b))))) (q (q (q (q (w 0x12d4064862d0d9d 0x9b42f246cf897a 0x278c4c786ce94ef 0x29de2208a769527) (w 0x1914349869505fa 0x99c5114ab38c7e 0x2402511c6970d2a 0x7ca480c3770cae)) (q (w 0xbf417f803104da 0x2db634b86950c92 0x23a616e88e905fd 0x2e4616082b704a1) (w 0xef2079c0f30d91 0x7e42b14bc98712 0x293a5e5c5450bd6 0x11fc20d4a4f8a12))) (q (q (w 0x2ec099447988f2 0x4ce2e5860e8177 0x18425e6c1f90b65 0x2ada5e7c5b70b72) (w 0x12b633c851f095a 0x2ade257810d018d 0x2f46072813705be 0x17763a487a10bb9)) (q (w 0x293c5e9c9d70a59 0x14242964bd58a12 0x26ac4c684b697af 0x14b43bc877713c6) (w 0x2f6e33d869497b3 0x2f761ca85130d49 0x1f3a3a0c741082d 0x2afa28fc5210a3e)))) (q (q (q (w 0x643ba4bdf8a8a 0x105a5f0c00f002a 0x2f9602e8be387ba 0x2f9e044807b0155) (w 0x73c0ea8553112d 0x3ce07b80f297d3 0x248c5f5c5c90aa1 0x2fb61e583d11216)) (q (w 0x16dc2de868512e9 0x2fc63378b8897df 0x24221b2c72d06c9 0x32c364472d8b92) (w 0x2fd62de868297e7 0xd54339c6730d0d 0x2fe62e48a2097ef 0x1a825fdc48315e9))) (q (q (w 0x12d213dc27b04fa 0x176a5fec3cf0796 0x2ffe2db86c50f3e 0x7642e082931531) (w 0x2fd62db8bf49803 0x215a01dc03b0ac9 0xea601c37706ea 0x15142a8403b8072)) (q (w 0x16f42dc869e980b 0x302633b86a2980f 0x1a1201dc5450075 0x121420b4b199632) (w 0x30362f081f29817 0x1dc2607c5130a59 0x30460078019002a 0x2d8e1bb88af16c5)))))) (q (q (q (q (q (w 0x1b5a5f0c8f717c1 0x1542609c433086a 0x1a8260ac5b70b76 0x1e6c3e54c178cee) (w 0x2c462f48b109833 0x10ce21984351311 0x306e3a487a10bb1 0x1e34341843304be)) (q (w 0x10ce3378bd70a66 0x1e1a60ec7ab0bf1 0x250400c800f002a 0x2a365468416983f) (w 0x129425a4c218a62 0x13ec27a87ce9847 0x309e5918550984b 0x1a7a614c3930e2d))) (q (q (w 0x2f4c4c14c2b8bd2 0x30b6289887897a7 0x133c617c5fd0af1 0x1a4a618c65b0b4a) (w 0x30ce1288a990bc2 0x144c61ac66f158d 0x14442848748986f 0x1444284874c9873)) (q (w 0x30f64c78c149877 0x2ec43bf82970689 0x9425d8c1b9175e 0x3082161c2c30572) (w 0x75c17e4c3f890a 0x12143ff4c4183b6 0x311616183be9887 0xfd2623c1c3078d)))) (q (q (q (w 0x192c2bb4c498e72 0x29dc3494c4b89a6 0x1de42954a778c92 0x2a365468528989b) (w 0x313e549834b0da9 0xbea628c5c90dad 0x263c2a84c5386ea 0x219c5d887fe98ab)) (q (w 0xf1a62bc88d1262 0x2ec44054c598596 0x19c43414c5b92de 0x317e4f284bc98bb) (w 0x14b4630c9e5096d 0x234646882fe98c7 0x1a7a632c4af07a9 0x30ea633c52d13ae))) (q (q (w 0x3d44344c698d92 0x31b64748c4498d7 0x1a4c4688c0d05f9 0x302a606c63f0c8a) (w 0x17542a84c0b80b2 0x2ff447f4c6f87b6 0x1c5438681fe98e3 0x1e4c51b84b48e1b)) (q (w 0x17541f1898898e7 0x1dd263ac99913c6 0x2c4059808900ee 0xf341e5840e98ef) (w 0x2c401380ae98f3 0x31f612e81ea98f7 0x19823afc6290ebd 0x32063bd8c7f948a))))) (q (q (q (q (w 0x108628184210a01 0x1322280c9eb0f99 0x1214298450387da 0x32160748a329907) (w 0x14b2643c6450c6a 0x3a417f4c898342 0x17ac33789ba9917 0x252647c5c9191b)) (q (w 0x146c0c18181052a 0xc544594c91884e 0x32563aa87e49927 0x30e2f5866f0185) (w 0x325e3f289991711 0xe761ce8249073d 0xb422181630109 0x2b605680b104ca))) (q (q (w 0x58e2e4866f0ad1 0x1acc1cfc6571771 0x2ee62c686608ad3 0x1acc43e88c51201) (w 0x326e26d88c89933 0x326664c88b10636 0x326a64ec7eb0d49 0x32864598c9f8642)) (q (w 0x7246504c999932 0x198264ccc991943 0xc844644ca38f8a 0x329e2e488be994b) (w 0x1d0624387410fad 0x2e3e313862d171d 0x328a5a2cb450aa1 0x31fc3ec8b45131e)))) (q (q (q (w 0x17241ee84db1192 0x326446588c7117e 0x167464d4b459172 0x2dca5a2c8c7168a) (w 0x2eb44e583450572 0xc6c54388b110ba 0x22ec35d887d118a 0x136c26b88b91192)) (q (w 0x328464c88cb168a 0xc0a5a2cc9f1166 0xf45d1430387da 0x31fe01e857a9747) (w 0x326e0ef86d905e1 0x22f264fc4850fed 0x328625f8b4515aa 0x275629689d50989))) (q (q (w 0x32a633085010a61 0x2d76289866f16b9 0x19bc550caa10fc9 0x32b61b08cab9306) (w 0x32a2657c59d0cc1 0x1d4a654c59d0906 0x27e42624cb180c2 0x12da4fcc9931356)) (q (w 0x1f4c3ab868705d6 0xbae251866f13f2 0xdf41e08a490d25 0x122457a4a49959a) (w 0x17ac3524cb38556 0x18543908532996b 0x32e6640852c996f 0x232a65dc0fd130d)))))))) (q (q (q (q (q (q (q (w 0x32f61a5837714de 0x1a2a606cc0d1565 0x2bec25a4cbf9556 0x14a43bc8cc193c6) (w 0x25fa662c4a31987 0x2f8c45f4b7b96f6 0x31a25f1c12b009e 0x12f425383d907be)) (q (w 0x3ac3a98035096e 0x22d443d80c901c6 0x278c5658be31186 0x2f8e33087c50f9a) (w 0x21740da84830b3a 0x6d45f14c698a26 0x22fa5f1c51310ba 0xf743674cc78b2e))) (q (q (w 0x263c4cc89eb0866 0x1f143e6852713c6 0x232c663866117c6 0x22d446289cb0d62) (w 0x6d4288887d1186 0x21740848c69118e 0x22e426c88c90a26 0x232c663878c8867)) (q (w 0x22c4219834b06ee 0x2b5426c88c90636 0x2322219cb45117a 0x2ba293c4d9198e) (w 0x107422f800b010a 0x5fc2778523028a 0xadc4e2808d030e 0x2c5ad885c8017)))) (q (q (q (w 0x19bc293837f0fee 0x20f4219887d118a 0x32f2057cb45117a 0x22e425189f90fa6) (w 0x19bc21984d91176 0x2c21bfc3771196 0x1fdc294808d08e6 0x67c15c89eb10ba)) (q (w 0x2b1c46387dd0322 0xdfc464859d197a 0x10cc057866f0246 0x23141a283730696) (w 0xddc465836710fa 0x2d1445e8375107a 0xdfc3c688c8815f 0x2bc1bb88cb0696))) (q (q (w 0x1fdc2428a70815f 0x3f43bc885d0016 0x294c34e89e301e2 0xdac1be883d01b6) (w 0xbac465837b16fe 0x136445d88b90946 0x2bc458831b1192 0x2d1445e887d118a)) (q (w 0x36c34e400b8866 0x22ec45c80fd015f 0x10cc18d88c909b2 0x6d442e81bf107a) (w 0xddc37688ca86ff 0x6d442e837f1162 0x2c0e387f7090a 0x1982005cb45117a))))) (q (q (q (q (w 0x172405144ef998e 0x15f4465829d090a 0x24041e387f7118e 0x6d45d889cb0cd6) (w 0x3f4460885d0cb2 0x1d5c4c9898712fe 0x21f446283dd096a 0x3162051c4a30caa)) (q (w 0x120c3fb88c7038e 0x264c4c34523890a 0x22e405188be8a4f 0x2c21984d91176) (w 0x13ba051cb45117a 0x2324294877b148a 0x2d1445e85230146 0x14a2051c00b0866))) (q (q (w 0x120c2ce84ef9902 0x1ab446388c913f3 0x10cc5a288bd0d62 0x176420c85f896b7) (w 0x163437f87a30f56 0x97c1c883930b2e 0x1a1c4c1869f0cc2 0x1dec4cc89ab148a)) (q (w 0x14a44ce87790eee 0x331c4e444198cde 0x1fdc16583bd0712 0x1af43048419090a) (w 0x22f4461887b1192 0x120c6624be39196 0x1adc45d88b9118e 0x327c20c4c6989b2)))) (q (q (q (w 0x1af45f18609038e 0x2d6c4658c691192 0x22f4461887b0146 0x28e0058433168a) (w 0x136445d843305d5 0x22c418d88c91172 0x1b9435144198146 0x94413386930cda)) (q (w 0x2314356887d0ca6 0x3f459a84c496b7 0xa245ad839710ba 0x148c1e083c70712) (w 0x128c20c88cb0d5a 0x232426c88bb1172 0x28c458831b06fe 0x2d1445e84330016))) (q (q (w 0x28e06482e28017 0x120c25c82e3882e 0x169445f88c707ba 0x261c4bf80f11182) (w 0x1f9c4f18a851516 0x19ac2be86a30fca 0x128c329863f0cda 0x22fc1ee86d686ff)) (q (w 0x230432c866b0afa 0x1de43bb899312fe 0x169433544198946 0x25fc46084338cb2) (w 0xf7425a87571326 0x14a424188c7117e 0x194c34985c70832 0xe341bf44198946)))))) (q (q (q (q (q (w 0x136445d88b90832 0x2c4598b45117a 0xdfe00588b3194a 0x171c45f83dd1435) (w 0x77c33586930afa 0xbfc17d86450c92 0x22e425183151162 0x232426c86531176)) (q (w 0x22cc1bf81250642 0x136456a437f8016 0x22f41bf8ca50833 0xdfe00588b3168a) (w 0x148e0058ca51165 0x69c09580670fed 0xbb42aa4a1b8316 0x42b942ed8972))) (q (q (w 0x32c409540018ae2 0x20f43fb80e91436 0x286e0c581a1034e 0x2b0c3528b931181) (w 0x1ddc4c989ab12fe 0x193416f8a1b0a62 0x2f6259ac38d0946 0xbfc06480e31436)) (q (w 0xe345a288bd166a 0x2c45983151162 0x17ac2b988c09437 0xc4c35281f70bd2) (w 0xb4c3268b030fd6 0x131417f876d0bc6 0x22c450d80f1023e 0x2c4598315071a)))) (q (q (q (w 0x2d1445e84830946 0x17ac2f18c9c823f 0xea450b4a1b92fe 0x120c4bf8a1b1326) (w 0x278c4c782ec942f 0x2b5408f88c685db 0x198c35488bb1172 0x148c26c86530cd2)) (q (w 0x47e5a288bd06fe 0x2b521bfc00b1925 0x1de42944b35897e 0x22f42418cc296b7) (w 0x2d1445e8b35168a 0x25fc4e68ad0966b 0x169446088bf1727 0x23041f68b3097c7))) (q (q (w 0x6845f1866b0cb2 0xdfc4588383107a 0x2cd446386a91942 0x2d1445e84dd0ca6) (w 0x12fc08f800b1166 0x128c45c411f9172 0x1364652411f823e 0x2c459811f1176)) (q (w 0x39c033812a823f 0x22f420c852286ff 0xea44c14419968a 0x33043bc87e50a5a) (w 0x136445d88b90946 0x22cc08f88cb0a46 0x10645a288bd0016 0x20641d18b208017))))) (q (q (q (q (w 0xf74488411f8016 0x2c19388188753 0xda45c88acc8833 0x2cd61c2852c8a47) (w 0x20645a2c3271191 0x31144634be38016 0x22fc2e488e9161e 0x21f446289830712)) (q (w 0x1ddc4d5811f1166 0x2b1c4cf834b0a5a 0x2f8c45886550cde 0x267e00588190632) (w 0x22ec46080f90a05 0x2c40c865b0cb2 0x31b44584c459326 0x12f41be838901ae))) (q (q (w 0x2b441ee883d131a 0x156c45c85af0752 0x2c40c887d118a 0x2f8c45f86530d5a) (w 0x2a322d7c11f1166 0x22e41ee84bd0232 0x23042d288c70906 0x3114335857d0b5e)) (q (w 0x232c3568653117e 0x1ddc4f189ab133e 0x2c40c852d0ef2 0x16be5f1811f1166) (w 0x22c24cfc5f10d3d 0x9745ff4a8d8632 0xfa422a845a988b 0x11564d589930be2)))) (q (q (q (w 0x132422dc9df0ac1 0x31b6329866a98d3 0x183a5f5c54517d5 0x17ac5478a0f941e) (w 0x2c3c241899c9927 0x232c33786b7118e 0x2f8c08f88b30d5a 0x26742918bae933b)) (q (w 0x68c3fb819b107a 0x20642d7819310ba 0x22cc462887d0016 0xf74518411f823e) (w 0x2c59088188a47 0x1adc5d887f68b5f 0x2c1c48c88c7090a 0x134c0cd83e707ba))) (q (q (w 0x2f407280c1107a 0xdcc4688753117e 0x16bc282887d118a 0x217456a865b0caa) (w 0x206445c811f0a26 0x2bec365499d8016 0xf9c3fb848500b2 0x3040c184d30372)) (q (w 0x32432d80bd017e 0x8ec03a40bd9172 0x1be408e8135013a 0x1b1439580f70dbe) (w 0x14cc21c84a7121a 0x5740ad84bd096e 0x1bdc38089ef13d6 0x1a1c3ef87d90fba))))))) (q (q (q (q (q (w 0x20f4465819b0cde 0x2344076834b06ee 0x271405e8753003a 0x22d443d88c5133a) (w 0x1954282887d1186 0x144c42e85110a12 0x3242d7811f15aa 0x27600588191172)) (q (w 0x30ec07980590239 0x6e45c883bc817b 0x12246538abc817f 0x1adc46588c70cde) (w 0x1bdc05e40f38d5a 0x1e0c48e843701ef 0x2b14242805917f6 0x15f414e82b9118e))) (q (q (w 0x1fdc079866b077e 0x23144e28251017e 0x21f446188b510f6 0x144c42e865b0b5e) (w 0x4d60058819023e 0x24743c183d901ed 0x15f424280590a66 0x22d443d80f30cd6)) (q (w 0x196c2d7811f1186 0x3a07bc00b1032 0x23c21e842109e2 0x2cc356827502fa) (w 0x2ec416080bf0156 0x4d407b87f70372 0x3b4016883d0336 0xbd43a98029003a)))) (q (q (q (w 0x193c16e82df05e6 0x32445c809d0c92 0x2c40c887d118a 0x217432a85050a4a) (w 0x16bc08f8ad50a26 0x1c04096815a805b 0x2343ef80d3030a 0xd141d98cbd107a)) (q (w 0x21f4462834b06ea 0x186405f409d8372 0x27445c40f785f6 0x3dc1ba883d0336) (w 0x206416e82df0ea6 0x2ec401685050016 0x144c42e88c510fa 0x2aa04ec5af023e))) (q (q (w 0x4343a9802b005e 0xecc1dc808d030e 0x27417f8301068a 0x21f446281b91762) (w 0x2b5432a85af0a0a 0xb408f851310ba 0x2765878abc805b 0x3cc2d740f78912)) (q (w 0x206401687f70346 0x2bec48e40f38016 0x15f445c848500b2 0x1fdc0d180f30cd6) (w 0x206456a865b005a 0xb632a811f0016 0x3ce48e81191469 0x2f2086c5c91375))))) (q (q (w 0xf6437b8c3b17e6 0x14cc48e878307be 0x1fdc0d1848500b2 0x2f63358bb10afa) (w 0x22d443d88c50d5a 0xd432a887d1186 0x206456a865b005a 0x47c289885d0016)) (w 0x1198b5e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,75264709141079201391853665),(3,14499438098204019703812),(5,11275542568),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,103366240837765),(22,9187293792607880880168),(25,4612172462718186045500),(29,13208337187768912502791),(35,1843241),(56,15089733908562725355524),(60,31133566489239492906745878),(64,22079807592),(78,42706500100567368316163541338637533216),(79,9150296698028592652373),(81,720660063085305865),(83,4612235504316674703380),(86,66800826099900788803485832),(87,3468379745757778124822),(93,10404368998033204142103),(94,7068227488664336994398707938575087095633998581054470533559008153988964358),(95,579414276066963901515499298961),(97,37783101313563761341874224),(98,117660629778485),(121,31435650361180611550642201),(123,349851648823847881246602103017671043055633),(134,37783433377478384852705360),(136,12101532530699741241361),(140,76473745384417900697919528),(143,92365487063080),(144,14020088513050473570349),(153,111225344864159682825683021),(159,105563317248024),(168,228706606759998),(170,187475122143340),(172,25692182568136027200978956),(177,37783101322570960462135344),(245,10773132750418941878276),(249,94569275629700),(250,98967590576260),(255,10847144907794660253702),(260,131956831281236),(261,126455515504774),(265,85772108734599),(266,1153027618216861757),(267,454915245250093078),(269,197369719930942),(270,4612235516961259929668),(286,14352044302795457003554),(309,11275640973),(317,210014908588079),(325,4612235516962333696082),(328,4612235519711112765522),(353,8892384591956164354210),(369,812137028449373329180016017429),(373,563001636306985013),(374,1032473428562000832011971362869),(380,124806717800596),(381,103366241058964),(385,4169428079251954999304),(411,126035017979635242799349786),(414,99515734925349),(415,4612194980717128245328),(418,8633945525140149616802),(419,4612235505416387600413),(427,3210102802481169088543),(434,117268165960611931365933084),(438,8633927506343123763357),(440,7748447747163028619411),(447,5903665252851260727429),(450,194071990353982),(461,67102467322050530428240014),(462,12886466718),(463,77380587377131808972079252),(467,4612122915425703477313),(468,1531279404347662361),(477,117659019165761),(484,80273342496835),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(505,12618036870511105556559),(506,12027736550504854511622),(511,117661570228358),(512,126457663250566),(524,11275280424),(525,15053020595190753755202),(527,923326993851793540),(530,932334193106534532),(533,986377388634980484),(535,129202415255684),(537,1153058410181042407),(547,95668787273862),(554,15237519563324868132943),(556,9445818439365111021737),(557,12654961887705280823366),(562,62870636594538024132477063),(572,123314603042287727034376258),(589,5192893617573557357054497188839568),(598,1139531116677685405),(600,15237519568823500185670),(601,4612194980717128302672),(616,26297162157932335048474646),(629,15495814512753716641818),(631,544992736026804304),(640,3088737),(641,1540287703718486038),(645,348489689927553405130506732344245698707615),(655,9150589481488032718968),(657,31435797993682746101497876),(659,1860038328989687830),(671,4464580488033418338326),(675,1819510331262394434),(679,208919893876858),(692,76472859994752709356159124),(694,72845455238512379174199438),(695,886468435344661454830246084630),(727,12886278184),(729,13208364209916567396390),(748,13429734148748914294828),(749,13429788193594314162220),(750,2515288693821595319438654726225964),(753,3514711),(754,131957301805228),(755,138554371571884),(764,13503521126143398363182),(769,131957436235950),(770,131957436039342),(771,131407076245678),(792,1157563658807279681),(793,1927607717301207090),(818,563012082607071319),(825,208915598377019),(830,14020210111890284486680),(831,138555311210682),(836,309521885896220999687650746397),(838,3481929),(843,1153060608667254972),(845,9002880402216092672153),(846,423386199433068564),(864,14351864145614343290884),(865,136905640345625),(867,1080932636555927636),(868,14647012050793696116740),(870,14942159955973048942596),(871,881516073602648979636755275844),(872,13134568226422340083780),(873,563012082606989343),(874,1878069769795043388),(875,15385071003414905397316),(876,3547445),(877,3481969),(880,3350797),(881,124807187701924),(882,210562987049040),(883,3547409),(885,3252501),(886,68725986951199),(887,3252503),(889,17282012679044234912215606724978196488),(890,105564391800896),(891,3547417),(893,3318043),(894,3350811),(895,15089914065743839068194),(898,3547423),(899,3350817),(902,2150187975286212965561768824029190),(903,3350823),(904,391859898905968660),(905,14499618272979467206722),(906,14610298719827390726178),(907,14905446625006743552034),(908,9445872513898734067869),(911,3350833),(912,3023201),(913,1927609368179515493),(914,47834460315668),(916,1080981566702493780),(918,15385147569556574478372),(919,80273342496875),(921,3547457),(922,3187015),(923,3252551),(925,1787985133870800962),(928,309519165813126850280675221512),(929,12101573076290526912520),(930,3210116319878328868886),(932,14942340130748496445506),(933,15385134048311459332122),(934,14610298737421724516418),(935,15827855906080488570906),(936,1837524729771876418),(937,756685010740740136),(938,1878068121400131634),(940,544992735355641876),(941,24764162152),(943,563016480854794300),(945,77380255335738482938347668),(947,188574633541694),(949,1535796200598241340),(951,1896082519909613618),(952,80273342496868),(953,80273342496852),(954,864771401797632064),(959,633896029395861152452834492561),(960,1134987379439861884),(962,1080944183911415920),(963,963850593599782998),(964,1035908187637710950),(966,68727597760572),(967,3449189),(968,3481957),(970,20771479608898944531284343422621917218),(972,3449191),(973,3481959),(980,684627416702812184),(985,544997684566949905),(986,188022327517215),(988,1860053722890649650),(989,1008886589873487968),(990,810728206269186100),(991,657604719426961424),(992,1153060604975915181),(995,4464621033075723862064),(996,544992186069606422),(999,1117012568181407864),(1000,70124339162745081489850500),(1002,16644571177),(1003,111225787599528250736910353),(1008,1035926876180766772),(1009,86869539627038),(1018,8121032788),(1022,98964167532596),(1040,138546787590249),(1057,210022760923198),(1074,711649014467035166),(1105,115461677146734603594416190),(1115,7047444454062500708488),(1128,1098981675319574661),(1140,1098981675722252456),(1152,633901773306150846784882360480),(1154,66497856869820221669744788),(1156,15385147566807795408932),(1158,2150145892881844370974053398265860),(1160,1531270607113789465),(1163,12101573076292473487368),(1164,29319587432472643843104793),(1166,3837359660480470450184),(1168,1612345298226176038),(1170,13134824931601100324932),(1215,1540287703718486098),(1216,846776247090651269),(1217,210015110283326),(1218,210015110283295),(1219,1540282755446382614),(1220,14021056788619290386500),(1221,563012082606972964),(1222,210013029818430),(1223,3416421),(1224,3023205),(1225,3383639),(1226,2810185),(1227,210015110307871),(1228,3416445),(1229,3121505),(1231,1720442135448895567),(1232,58337681405923517195878537),(1233,1071984270166614182),(1234,1720442135448969278),(1235,186922815889428),(1236,9445872510598051225709),(1237,3383679),(1238,3137917),(1239,103912238424168),(1240,1540284404713824326),(1241,8855121781692070961176),(1242,1540278907021344799),(1243,135802303979668),(1244,3121521),(1245,37783433377478385121165392),(1246,945894392933638166542572634174),(1247,134702322122872),(1248,1157564209166024768),(1249,1157562001754161216),(1250,8633945526239057166495),(1251,13208364209916567396422),(1252,563016480854884414),(1253,633898146528692006745246269599),(1254,2810197),(1255,9150310206077084893214),(1256,2271904730338006202848682145497134),(1257,869283249036984350),(1258,3579091736498884837398),(1259,3137889),(1260,1724931989905735712),(1261,1544781406935744532),(1262,111225640025578959729721392),(1263,2941271),(1264,13134550210373355077668),(1265,3416405),(1266,2892117),(1267,1544788004810915872),(1268,3579091736498885148704),(1269,3514721),(1270,210015110414430),(1271,3449173),(1272,210014103650387),(1273,846776247359185044),(1274,187473242751008),(1275,1535780805556174880),(1276,66528037576798),(1277,210015110414398),(1278,6863004042621361627236),(1279,210014908956737),(1280,69822771754588833749991559),(1281,7121168378863580069916),(1282,4612194981816908087334),(1283,1098981675319402643),(1284,70729281728435107755532450),(1285,9445818439364976648352),(1286,67101249760377172994998414),(1287,14130714927699797540944),(1288,136905640345652),(1289,139104663568468),(1290,117658348167263),(1291,34155954870293305093668929),(1292,2150158270771006118241827568320546),(1293,4169428083102863474750),(1294,77380587633871626241056949),(1295,9445872513898734166197),(1296,25502392428),(1297,5192923329947815094563755007525026),(1298,4612122919273658318879),(1299,689132662241525788),(1300,1053947328648847525),(1301,1116972980930379896),(1302,9445872508950931939516),(1303,2924885),(1304,257522057164249056065618214932),(1305,9335151479123860496532),(1306,3579051200253008281620),(1307,3514709),(1308,6641553030194527731764),(1309,725163659089313856),(1310,7895931627206777421888),(1311,8892375584755768656008),(1312,725165861937872926),(1313,127554691555464),(1314,3449209),(1315,544992735221399572),(1316,42540427933790804557171224708098810013),(1317,3383655),(1318,2941285),(1319,210013231210558),(1320,7121159368915345899656),(1321,1531270608053510173),(1322,1531271707766267929),(1323,8560329678483520290951),(1324,6494006103054195196039),(1325,9445872513899069612189),(1326,8560158544446727987336),(1327,9445818439365110866080),(1328,77380587593332631719485609),(1329,14094852755069543628822),(1330,3579060207451860369430),(1331,689133764974657566),(1332,689133764974641182),(1333,9445872482559699689625),(1334,3088727),(1335,25502392380),(1336,12986944728737794727953),(1337,117659019165749),(1338,208915598770236),(1339,633901773675297419433134678181),(1340,869298093920936096),(1341,562996688168910868),(1342,1153058410180968679),(1343,1008928926440472731),(1344,554661822473859659052858130574),(1345,1540284404713799750),(1346,3449175),(1347,68725315903519),(1348,1724930340168548422),(1349,3449161),(1350,98967321116697),(1351,1720442135448969310),(1352,684626310949175305),(1353,126037453485805520191922244),(1354,8744801622820511883400),(1355,193521630584926),(1356,9335106447525834768546),(1357,105558821085248),(1358,1932097572764778528),(1359,1153058410315186357),(1360,210564866326588),(1361,194072191909948),(1362,4612235510913610252320),(1363,1589824000614875206),(1364,1535780805086429254),(1365,209463475306528),(1366,1535784652907249672),(1367,15033630807),(1368,10201342039),(1369,77380587620360828701081781),(1370,3837359660480604667912),(1371,7932901679850289528979),(1372,864776896871931929),(1373,562997787881865236),(1375,13208377720715449483334),(1376,117660629778473),(1377,1540282755446382662),(1379,4612235510914549776416),(1380,3137893),(1381,3514697),(1382,77379886400854259230040221),(1383,14130714927699528908848),(1384,186923755413586),(1385,12987016787982039646225),(1386,963862685744357416),(1387,12101519014403300991001),(1388,186923755413524),(1389,810733700538114069),(1390,193528073035808),(1391,3121493),(1392,209462669901844),(1393,4612235516961259814932),(1394,3137895),(1395,436896998315573268),(1396,1153027620096827559),(1397,633901471333153051284107296940),(1398,9445818464107210014801),(1399,98961751318580),(1400,9445818464106941120593),(1401,36876296205328605363290134),(1402,34156139369260888378179616),(1403,1711436586065436741),(1404,8892402629997260832849),(1406,186926976639044),(1407,810727104274112564),(1408,9187586568372283572449),(1409,3547447),(1410,3837359660480604962848),(1411,4169419077552741859360),(1412,70730683680981960566825122),(1413,63475173286816934754680979),(1414,77682671199505291550392372),(1415,77682671145462096021946408),(1416,210022761488506),(1417,1121530463808970977),(1418,12101573076292473503812),(1419,4612235516961259929620),(1420,940942028867007175288410374204),(1421,31435207625812043639193608),(1422,12101573074642400837702),(1423,2924873),(1424,12886278169),(1425,3121509),(1426,21542969404),(1427,7121298999746992791697),(1428,12886376473),(1429,9335174032860555124968),(1430,105564391079961),(1431,1139547611433074881),(1432,436896998114246688),(1433,107606942200102011332231188),(1434,549492487161888800),(1435,633898146676441614016524451974),(1436,12885590041),(1437,86867928932436),(1438,4612077878328240087065),(1439,3579060208551909138461),(1440,15772155929),(1441,68725315698719),(1442,136350716461081),(1443,3579060210201176481821),(1444,725132872159739974),(1445,1878069772278440037),(1446,117660630450262),(1447,720660062952030231),(1448,4612068869479717904409),(1449,616568192026378310131313221654),(1450,3726679199887645098054),(1451,138551351017525),(1452,9482761497890326970421),(1453,228704928907344),(1454,563003283292282909),(1455,1711436586065731685),(1456,2535581006341135234069834351542292),(1457,869298644079460476),(1458,2941257),(1459,8633945525139679756445),(1460,15975024496765919461384),(1461,12544650707985697865748),(1462,77380587606836832189718696),(1463,9445746381770938777757),(1464,2941269),(1465,633896030576466281221019943071),(1466,131957435981998),(1467,1607842246274088968),(1468,274853821881965740856030101538),(1469,886468435123296017398301769766),(1470,1544791851490902024),(1471,9335106449725394895010),(1472,4612194981816907989030),(1473,463918596079403028),(1474,210015110225951),(1475,1121520015158804504),(1476,14020088513050473963580),(1477,13245248690864597516324),(1478,13171484235866900856880),(1479,37782916805580179890470932),(1480,8633945523490613641361),(1481,3800484194429417726034),(1482,16644472873),(1483,12581165904211053658180),(1484,7221171720671603667255883295662148),(1485,12544596665889882275860),(1486,1121522766152777752),(1487,9076870067985174544455),(1488,1134993975838171159),(1489,9076843046387410083975),(1490,846776246755106969),(1491,98966247473193),(1492,9445602264932722991264),(1493,1130537659506532500),(1494,9445818439364506919072),(1495,77379886400860856299806865),(1496,77379886400857008009109649),(1497,626473226745220433961167626428),(1498,4464580491881843695638),(1499,75564874335441879278280861),(1500,25233924199),(1501,103366240018453),(1502,1035914782559625239),(1503,1080981565830127687),(1504,138546787295301),(1505,16644923433),(1506,13208377720715449483302),(1507,186926976639058),(1508,869298093987987519),(1509,13208377720715449507881),(1510,13208364209916567396393),(1511,1657386792460812336),(1512,968373436358566035),(1513,563003286044000288),(1514,53332421361696),(1515,193520556793888),(1516,3579091735398031032340),(1517,9445872510600199241915),(1518,210014103674911),(1519,13208377720715449507910),(1520,981897982156210240),(1522,99135754586077220890288153),(1523,435807185773826451725500874887),(1524,195720318353443),(1525,107599010140684363347304516),(1526,1603420013393150019),(1527,208924121587772),(1528,1711436585461653564),(1530,25502392427),(1531,208915598368797),(1532,208915598811237),(1534,22817710147),(1535,307042983687519092713074475052),(1536,1139542110049312935),(1537,869298644079050780),(1538,13134568226422474448964),(1539,25636462686),(1540,210013029646395),(1541,12101532540045589946385),(1542,77380587620360825211363496),(1543,193520556310559),(1544,1053962173398220900),(1545,15385052987366054699085),(1546,1603340298196131908),(1547,210014103388219),(1548,3088743),(1549,2271899778577775274351287710793772),(1550,15053047628335000698926),(1551,981902380337037398),(1552,31435650401713008196976648),(1553,186923084324932),(1554,9335169515514481582200),(1555,14056905430107817787460),(1556,14905446627756327927842),(1557,210022760923230),(1558,1134993975838253151),(1559,74357830281905342680260774),(1560,75264524642103917297320087),(1561,42540427933790804815610302520303665314),(1562,563003286043983904),(1563,563003283762053151),(1564,14942340134597927993410),(1565,14610298741271156064322),(1566,1878059875465732164),(1567,31435650401706408711168008),(1568,134153036538019),(1569,79171347447889),(1570,307042983687519092713074475045),(1571,9445602263833278390417),(1572,14462706768234515324934),(1573,609136625549340423124380074134),(1574,1873550777608962080),(1575,126037194979186909125451844),(1576,126035128889807458127224900),(1577,869294244891959444),(1578,15385071003414905503812),(1579,9445602259978812637200),(1580,9445818439364976574609),(1581,633897842784550031554388033552),(1582,208915598770267),(1583,194069507112980),(1584,194069507227668),(1585,3579091735399373209620),(1586,968389929234120836),(1587,549499634189058080),(1588,272378244514564324466885181462),(1589,963857187447447575),(1590,1153060609539883240),(1591,13134644787616005505101),(1592,2785347),(1593,196268530483268),(1594,1878069770868924493),(1595,34563822548854970544230584226231156800),(1596,180326886932547),(1597,7674638256168252850309),(1598,10773389459995748507652),(1599,74357719596934552016199815),(1600,23690420328),(1601,1585320401456857105),(1602,9335151479123860496537),(1603,1139546507558756505),(1604,1585320401457127453),(1605,9002857884217955819673),(1606,4612194984565888835664),(1607,4612194982366798454864),(1608,557139212270719285252192338054),(1609,36876406948852789460844624),(1610,1724945734069534770),(1611,14130768977492731273276),(1612,1139534412058402856),(1613,15975623494759893843988),(1617,27918278760),(1620,544997683829129248),(1621,68725785477180),(1622,563001634629001245),(1623,25233924209),(1625,34156139369260887371415569),(1626,1720437186975481918),(1627,34156213156237183216386080),(1628,544992736026804256),(1629,1540282755446382623),(1631,4612172460518827065376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d443d88c50179 0xd432a887d1186 0x206456a865b005a 0x47c289885d0016) (w 0x68c07b40bd8b5e 0x19bc00588190746 0x1adc46381191196 0x27207bc5af017a)) (q (w 0x464465866f0746 0x2c5a04ec5af017a 0xfc26984a1161e 0x45c41e807b0156) (w 0x206432d83a30336 0x464465866f0016 0x61c4e280bd076e 0x22456a810f0372))) (q (q (w 0x141401680f70fee 0x144c42e88c50b5e 0x272016c87d023e 0x1adc463802d0906) (w 0x2a3445c85af017a 0x20645a2800b1032 0x19545a2402d8016 0x1d0a04ec00b1032)) (q (w 0x292c2b740bd80b2 0x2cf440c40f79326 0x22f426a88bb0016 0x106446488b9005a) (w 0xdd41bb883d1196 0x6ec1e341178696 0x8fc12187c10742 0x164069811c8233)))) (q (q (q (w 0x72c0e287f7107a 0x22f400588190316 0x1bdc480811f805a 0x217428c89870eda) (w 0x21f44628119138a 0x135445d80f9022e 0x206401688bd0d72 0x146429341198016)) (q (w 0x6ec08f885d0de2 0x2c6a08fc02d117a 0x121c2be88bf07ba 0x231c02c80c90cd6) (w 0x272c3fb87630c8a 0x21745d889c50a16 0xf0408c88cb150e 0x21f446280f9023e))) (q (q (w 0x128c08b800b1032 0x27435c84d51176 0x20645a2802d117a 0x1052016c8b90016) (w 0x1a8204ec0f70e7a 0x2e5c25c411795ca 0x20640168a8c8233 0x1b4425c402d8016)) (q (w 0x20640168b20823f 0x15fc2a9400b8016 0x3e4263402d8a8a 0xf041a08a28826b) (w 0xe540b9415b878e 0x265c28987ed0e0a 0x5ce26c881e82bb 0x66c299417d8646))))) (q (q (q (q (w 0xbce18f88e68477 0xf3447f8aa917f9 0x242a17ac903079e 0x322220cc68d163a) (w 0x1ab450e44218a1a 0x10e65418902886f 0x1982278c19515a5 0x6444ea450b8b2e)) (q (w 0x240a293c0fd0a1e 0x125c2a0456f826a 0xc8447345af8d5e 0x1b1610f85728c33) (w 0x1ee2365c23f0109 0xdd40a246d18cde 0x278c638433b8676 0xbea378c7c50dbf))) (q (q (w 0x1aac52d415b82b6 0x1c0656485508df3 0x4aa382c319103d 0xbfa395c1b300da) (w 0x19bc4ff47638caa 0xf3426a856e8fbf 0x1b7c3b2456f879e 0xc8c40f456f8ade)) (q (w 0xf2c1e68b148dbf 0x20f608784d28fef 0x35c0ef82f9119d 0x263c25c85550192) (w 0x207c3fb873f13c6 0xf2c1e784d911fe 0x183a42ec90b07a2 0x2fb2463c5511322)))) (q (q (q (w 0x242c2ca840f163e 0x2afa4c8c3cb079a 0x14343ef499d8b12 0x2a36032823694b7) (w 0x1372554c9c50779 0x64c2964abd8a4a 0x2b1616a8754957f 0x282a564ccaf1235)) (q (w 0xc6c64c88cf06ee 0x2b2435981c9064a 0x2eb44e24ac98de2 0x2a1c18d8863119e) (w 0x22d435d82c7078a 0x22242ce85a31236 0x248c33081c9122a 0x135c48186f11592))) (q (q (w 0xc9c40f861911fe 0xb7c25780c68c33 0xf12431c10501c6 0x1c32564c233051e) (w 0x244c44382a5054e 0x15fc5ef42a78006 0xaac24386148e1b 0x12c6258873c95a7)) (q (w 0x247c26d856f103d 0x2674487456f8c32 0x18661e883cd0cb2 0x15f42b787f7120d) (w 0x5f421c47f78d1a 0x1fdc3b483cf079a 0x31e20bec56f120e 0x120c2be83cd0962)))))) (q (q (q (q (q (w 0x243c485856f120e 0x5f60be88b50b52 0x5f452586190cd5 0x162453e890e8873) (w 0x120c21c873d18f2 0x5f60be856f120e 0xf3c06b866f162d 0x172432a88cf02e6)) (q (w 0x23fc32989231216 0x15bc48382f502fa 0x1da4241841882e7 0xf3c1e684c311fe) (w 0x5f62b789070a1a 0x106630486810c61 0x241c24186811321 0x2d942b044398ade))) (q (q (w 0xf342f5858918f2 0x1bbc08044b187a2 0xa9c38a831f0626 0x185431582a50542) (w 0x221c3508c1717ba 0x241c00280031226 0x2001c38d0ade 0x240c32d85a910ba)) (q (w 0x2b2c3db80030bd2 0x1d1c581873d1356 0x5f435688e718f2 0x248c24184b1121e) (w 0x15bc48381730872 0xc18e88b48007 0x10e449186ad11ce 0x2764352400382e6)))) (q (q (q (w 0xc2ca890a800b 0x241c26c82f48007 0x15bc55741018ade 0x1f405941738202) (w 0x40436f417d892a 0xbd60808704854f 0x233c54f86b705e5 0xa9c45a85ab05ea)) (q (w 0x207c0b989030cb6 0xe001891b0202 0x242a080cc550ec9 0x3a40b441738b2e) (w 0x5cc48f42a7837e 0x81411a41738006 0x247c378866085e7 0x2caa001c1730006))) (q (q (w 0xbd62d281738ca6 0xd2221cc1c10255 0x643b941418282 0x12564988015001e) (w 0x15be07180eb0ee5 0x18661fe80891401 0x2822315c28d0c09 0xad411b46318562)) (q (w 0x84420946df8406 0x2862108c92107da 0x2102377c3910726 0x19bc63346f18706) (w 0x33c06e80708e0b 0x5400c87a88e8f 0x5123fbc82f001e 0x16744b3481f8682))))) (q (q (q (q (w 0xce4128485d8b1a 0xbc0138230910f 0x207e40f8180804f 0x1a1a45ac6ad073d) (w 0x1a1a47fc66f06c2 0x654298435f86be 0x11b42694907890a 0x4aa236c09507ee)) (q (w 0xc5444149138366 0x1e625180789247 0xfb449089df0991 0x26761ae8ac69323) (w 0x1592500c5131321 0x15960ea81d107da 0x1554504c3dd1115 0x2b560ea81cf131e))) (q (q (w 0x2fa457dcb230d05 0x1552587c8970b92 0x7540e78b1587ba 0x2cae60c85629637) (w 0x198259ec63b018d 0x8e2595c5eb1656 0x292c5e24b45809e 0x27c64f884c496cb)) (q (w 0x225a5e2c5c717d1 0xc844414bdf8b2e 0x13dc2f2869297c7 0x2f8e3598be297d3) (w 0xf0450583431765 0xddc0e483c70c62 0xc9443d83211106 0x22a432b889f039a)))) (q (q (q (w 0x136c4548be309b6 0x1aac19388a89767 0x20525f1cbb3102a 0x2fce5d98bed864e) (w 0x128c1c483ed09a1 0x14f407c888b0782 0x196450e888f1136 0xddc54f863f0cb6)) (q (w 0x205432b81d303a2 0x2fcc4548be31766 0x134418f888289a3 0x2052268cbb3102a) (w 0x2f8e5d98a1d8646 0x4d45fdc4a31115 0x24841f6879d0bc6 0x135444b889b111e))) (q (q (w 0x13445f1887b0b52 0x2ecc40a8bf31152 0x44c55744d183a2 0x1e2a5f1c4d11767) (w 0x226c4528b1b16ca 0x222c2d485ab112e 0x2f8c447865b0cd6 0x2d9632b81d503a2)) (q (w 0x2a7c32d8be3111d 0x222a5b2cb650afa 0x120c3ce8acb163a 0x226c452892107da) (w 0x7442d485ab112e 0x136444784d11126 0x225a5f1cb65102a 0x2b0c3b4879b1242))))))) (q (q (q (q (q (q (w 0x226c445850d07da 0x223c5f18a9f0cb2 0x7445b2881509b2 0x21ea5b2c4d11126) (w 0x2fce5b28be38646 0x27125fec1b50781 0x6d41e383c10f82 0x30661bb889f039a)) (q (w 0x220c60c839510b1 0x20545b2887b063a 0x261c4454c7197e6 0x31c418987270bc6) (w 0x306442c80fd0a1e 0x2fcc40a831d1106 0x134444981d303a2 0x2872393cb6510f6))) (q (q (w 0x223c5b2887b09b2 0x2f7c33047278e4e 0x1a4a50ec7271152 0xe54351866d178a) (w 0xddc60c88590a26 0x263c26888930cae 0x2fb43e189ab0f8a 0x22a4190888317be)) (q (w 0x1862393ca1d0e4e 0x15ac269461980c6 0x2cac454456b8ca2 0x74435886ad114a) (w 0x13644474a1d83aa 0x1fa43528b2b8a1a 0x22942f585630f36 0xc7c45488150d52)))) (q (q (q (w 0x2874441838d0642 0x205250ec1d503a2 0x1fa418f86a51656 0x2c6c44b4b2b871a) (w 0x2cac3c88b659116 0x1ab444184d11126 0x321441c4b2b8e4e 0x1364326888f0842)) (q (w 0x205443d85a90002 0x1e4c4f5831f063a 0x220c59585e916ca 0x224c32b86ad0cb2) (w 0x2d92595c72709a2 0x22a433087c5131e 0x224c50e889b1656 0xbea268c72709a2))) (q (q (w 0x165444b4a1d81d6 0x22a439386a9114a 0x22a2595c4d10642 0x1ac435688a50b3a) (w 0x2cac44147278e4e 0x158a268c4d10e4e 0x136440a421b8436 0x225a595c31f0e4f)) (q (w 0x16ac5b2c8a51316 0x13444568be3039e 0x19ac35b8b64978b 0x136440a888b178a) (w 0x220c32d8655039e 0x2cae26888ad1656 0x7540e98bfb0f71 0x15f453e889a96cb))))) (q (q (q (q (w 0x2d943c58553005a 0x19bc0ea81cf0b92 0x195426888ad112e 0x2d9635c8b2b111e) (w 0x2f163aa87650269 0x2054445866f0946 0x22b40ea81d309b6 0x2c4c44d83ed09a2)) (q (w 0x223c32a8b65114a 0xc7c40a4b659656 0x2d965b2888309b6 0x7540e984a30ea9) (w 0x159456a879697bf 0x223c2d2889b112e 0x105a56ac57d1656 0x1ebc30b82191412))) (q (q (w 0x154c3c9898f1596 0x15f40ea81cf0b92 0x229424184d1115a 0x225c5b2889315aa) (w 0x17245c585648433 0x16a445288971136 0x15f410c887b0b56 0x134445681d5039e)) (q (w 0x222a10ccb2b111e 0x134445681cf1316 0x19bc2868a8e839f 0x19bc286869e8acb) (w 0x73e0e7889690f7 0x222c5ef87651585 0x226c337850d07da 0x22b435b866b0cb2)))) (q (q (q (w 0x229410c865509a2 0x223c5b28893039e 0x1f944ff41cf9656 0x223c337850d17be) (w 0x224c0e788831656 0x222c26888ad16ca 0x165c6278ca2839f 0x222c44b821987ba)) (q (w 0x73c45484d1115a 0x13462428532839f 0x2f7a504c203185d 0x6d45544ad58cde) (w 0x2cae18d88a89553 0x119e2b9846707fd 0x8da5b2c0650255 0x21fa5c5c2c70b4e))) (q (q (w 0x20e25efc1cf0636 0x6fc449885916ba 0x73c43f81c9036a 0x2f8e35b892296bb) (w 0x2fb60e7831910fd 0x18345874bf3902a 0x19bc286887b0a52 0x136c44987e50ef2)) (q (w 0x73c18a887e8c1b 0x222c56a860c961f 0x73c5f1887e8c1b 0x1a1c1a589ca95ab) (w 0x220c42c87d316ba 0x19bc18a8a870f72 0x75444f81cd03a6 0x222c25181cf10fe)))))) (q (q (q (q (q (w 0x2cac30688a515aa 0x7565f981cf10fe 0x9ce22282730bc9 0x14a2306cbdf1151) (w 0x28dc56848a58a1a 0x225c58d88a98f26 0x292244bc4a30afa 0x2d1c42c8839036a)) (q (w 0x136c44983ed06ae 0x19ac31f86591136 0x7340e981d1112e 0x128c0e7887f113e) (w 0x754456860d0ca6 0x220a0e6cbed102a 0x248a0e6c1cd161e 0x73c43f81cd0d5a))) (q (q (w 0x7360ea88ad0c1a 0x222a0e7c4f90d29 0x19d43aa41cd839a 0x74e13385e483a3) (w 0x7344478bed0e4d 0x18942308606839b 0x124431241d58c3a 0x17a457c44618bbe)) (q (w 0x7360e6860c8923 0x1cea2a3c3d10a8d 0xf443a8460787a2 0x18362c085b287a3) (w 0x10da000c6590001 0x43c30c44378caa 0x1b7e2d386de8c33 0x2822153c375054d)))) (q (q (q (w 0x162c5e547278b4e 0x1d462ca87d68e77 0x2f923ebc6351565 0x16dc2ee48158b36) (w 0x20e631a8c0c8bbb 0x2db242cc8a718b5 0x1434175487f8cae 0x220e1588ac885d7)) (q (w 0x2462236c65d08d9 0x18fc451488b8336 0x224e32b8c32911f 0x31da3a0c5950e81) (w 0x145c22a4897835a 0x15ae32e856a88ab 0x127624f841d0939 0x127e2ba86410af1))) (q (q (w 0x286a2bac5851799 0x11dc22a45798a1a 0x11de2868a1688ab 0x5b202ec05d1521) (w 0x181a139c69704e6 0xa0c19a871516f2 0x1a0c4c1869f04be 0x1d543a587eb17ea)) (q (w 0x261c3b285e31332 0xc16c80fb0172 0x1c5205cc1cd0946 0x1a7c12f8283066a) (w 0x1fac5fa86831306 0x131c3b285e31332 0x1bac36083ef01fe 0x181e0e680030dd2))))) (q (q (q (q (w 0x260c12f83351851 0x26643f58bf50d06 0x19060e687650bc6 0x301c341825f0e29) (w 0x1d543dc87e50fa6 0x73418683350726 0x37c0a7874e8dd7 0x1d545fa82e90836)) (q (w 0x1a8c3f287eb1332 0xfa41f683d10dd6 0x1b3403886410986 0xc07f80f90d92) (w 0x4c2174c1cd0c0e 0x17c43a484eb029e 0xe4c11e879f0bb2 0x260c34f825f066a))) (q (q (w 0x1fac37d8bf50d06 0x178c54286411332 0x2e417489870eca 0xf7454384a30006) (w 0x2e60e683d907be 0xc3403883d10f71 0x260c1f783ed01f6 0x264c4d584c3098a)) (q (w 0x12da098c1cd0006 0x1f4c3ab86870172 0x128c1ee83df0262 0xf442e485f88173) (w 0x97c31986ff0f56 0xfb418683350726 0x301c341868707d2 0x130c26289830d3e)))) (q (q (q (w 0x28dc4c989ab0fba 0x128c05c84b50eae 0x2ab425a40b9839a 0x53e25183dd0263) (w 0x189c316854d0439 0x207407c869c843b 0xc3631f866a85d3 0x5ca2a6c6491465)) (q (w 0x18fc43f85d98b56 0x181e1c186a90e32 0x248447684d90de9 0x1e5c47888b303f2) (w 0x23cc4788a9b1526 0xe0c2be85ab0b4a 0x3a428682e88c83 0x196c4db88ed0192))) (q (q (w 0x1aa432986410cd6 0x13e447788eb0706 0x2dc449042e98c0e 0x109c02384fe8c0f) (w 0x16ac45982e9083a 0x84610885548c83 0x1d74525868d0f22 0x15142518ad10eae)) (q (w 0x302c03a81588dd7 0x13dc09788ef1572 0x1e8c5f086c10dc2 0x2ffc2ed84e90f3e) (w 0x112c1f881e503c2 0x2b5c2aa8551086a 0x1d743468791102a 0x136440e83a901a6)))))))) (q (q (q (q (q (q (q (w 0x239c32086eb11da 0xba442086090d02 0x15142d588b30afa 0x23ac54d85a511e6) (w 0x18ca03ac1cd11e2 0x1b0413b823d05b6 0x1a5c3cf866d1532 0x171c2ed890d0d22)) (q (w 0x112c1f881e503c2 0x2b5c2aa8551086a 0x28dc3468791102a 0x136440e83a90eba) (w 0x23dc44286eb11da 0x194c34088e711ea 0x2a6c03a81cd0a8a 0x2104354860911d6))) (q (q (w 0x16ac459857d05d2 0x1d647885a511e6 0x2daa097c5e915e1 0x128c09a876513c6) (w 0x196c47988ed07da 0x1aa403a8a9f0cb2 0xba442088eb01a6 0x2b444784159903a)) (q (w 0x2a0c3b281e193c6 0x23bc47583ed0946 0x23b432c84db11e6 0x1d40ac84d90cd6) (w 0x2e0a03ac6a90ca6 0x172465f415981f2 0xfb42b042db8906 0x3042225c54505d3)))) (q (q (q (w 0xe0434b44e992b6 0x18b452346338bc2 0x198428085328c83 0x1b861f684c68a03) (w 0x18b41ed85cb0aa1 0x6240d581448deb 0x2bdc25a4189830e 0x37a37dc99913c6)) (q (w 0x37e0e686c10dd2 0x2572374c4850a01 0x1bb238cc59d0b2e 0x1214405474f890a) (w 0x67c406479f8906 0x1eae2e487b28f47 0x3f428c839514c5 0x1f0c4c989ab0f67))) (q (q (w 0x14641ca89c8902b 0x227e10082309137 0x20da451c2210255 0x1fc2456c7f3033e) (w 0x1fc64568191032a 0x5400780190f7d 0x3fc06f48ad9012 0x243206fc0f901f6)) (q (w 0x173c25b84bd07be 0x18a44cf48b3839a 0x185412c85dc9233 0x276454745dd8c1e) (w 0xa5413788869247 0x60c506816702d2 0x9be56786a482cf 0x73428a85171431))))) (q (q (q (q (w 0x1e560e68794910f 0x1b024cfc1cd16f1 0x73400346c1839a 0x24360e6890c800f) (w 0x1b22038c1cd00e1 0x73436646c9839a 0x1c5e0e687168d9b 0x1c5237fc1cd0dfd)) (q (w 0x73411e4715839a 0x28260e68a18847b 0x1d1a377c1cd0ddd 0x11cc31241cd839a) (w 0x285e2d489568e8f 0x286649384d91045 0x286e07080e71455 0x16ac2d48bbf12cd))) (q (q (w 0x291e242880e9467 0x15142f5857f0435 0x1b0636086dc8437 0x1e5a524c4830c29) (w 0x151422583dd05da 0x298e28686a485db 0x1eea291c5450a45 0x253c00c800f002a)) (q (w 0x2ab6038841a9523 0x2ace27d84f50fed 0x2b2623a83e9081d 0x2e3a567cb6716dd) (w 0x1b643dc82f10a96 0x12ee25d87610eae 0xae11b802b0465 0x34606b80d11089)))) (q (q (q (w 0x127c56ac1d91611 0x2bc65bb855095af 0x99e13882670785 0xfb41f781cd07a1) (w 0x8141fe8576839b 0x11d448643c38cba 0xf641ef8501096e 0x2be613e85f895ef)) (q (w 0x262a584c3d91559 0xf7457141e383c6 0x1fda571c0c91262 0x2b8c17d4b0f8646) (w 0x108c21684e90b92 0x1a4c4bb866f0852 0x16fc2e283b10caa 0xedc54f85a512de))) (q (q (w 0x262c4984ae38cb2 0x108c21684e903be 0x13645874b1b8852 0x2c3e21684290846) (w 0x25dc4b78b1b15c5 0x195454f86930b4a 0xec41db85bf0b8a 0xc643fb4ae38cb2)) (q (w 0x10a421184db1637 0x78c4bb4b2b885a 0x199c4b788c50d26 0x427485a50b52) (w 0x10a421185c10b8a 0x78e2e185bf085a 0x24c40f18b2b129d 0x2b8c46f83b1076e)))))) (q (q (q (q (q (w 0x199e18d897283c7 0xcb44624ae383c6 0x2d76223857a9657 0x2dae4b782c71189) (w 0x2daa5b6c5930b32 0x25ba5b7c5a30b3a 0xffa5b8c8090596 0x2f0c4624b79807e)) (q (w 0x2efe19387f6971f 0x170c2e0822b0d89 0x15cc02585708d8b 0x2e3a5e5c5c30b82) (w 0x3243ac4bcd844a 0x2504271812b17bf 0x15ec1fe803f0092 0x17045e5857d179a))) (q (q (w 0x2f3649889730b86 0x195c274821912ed 0x17141ff84cb0ca2 0x170c21684290846) (w 0x1944060842e97c7 0x170c2e288d105fe 0x22b43d5896e8183 0x108c14e82c5058e)) (q (w 0x15ea5f2c42d0852 0x2f8e2e185c117c6 0x92c5f18be5088d 0x13a432b89771262) (w 0xec41da8bcd0182 0x108c2168ae311be 0x3060f189730852 0x25040648b6f0eb1)))) (q (q (q (w 0x30431a865d05fe 0x237c0f189730762 0x7ca060c93115c6 0xbea5e6c2450d8a) (w 0x15f40048bcd17be 0xff441e4bcd9796 0xe842828bcd183e 0x108c127824b1392)) (q (w 0x15f41c4842d0852 0x24c40f189731796 0x25dc57188df0c9e 0x17141d8863d0d26) (w 0x30432285bf076e 0x1b142678b5c907b 0x170407582fb0256 0x2efc01485c30496))) (q (q (w 0x191421684290846 0xb7c41e842f0762 0x25cc57188df0182 0x15ea267c3b503c6) (w 0xbec362844707fe 0x133c193882f01d6 0x191416f883d085e 0x25cc57188df0182)) (q (w 0x10a412585c103c6 0x24c2060c3b10b86 0x108c21684e900f2 0x3ac17d81df0852) (w 0x133e08483a083c7 0x4ac07881e3183e 0x93c125802901d6 0x78e21684290846))))) (q (q (q (q (w 0x25cc362c21912b5 0x171432b8692907b 0x20f44984ae38b7e 0xec4571897709b2) (w 0x148c4ad483d876e 0x250449884a303be 0x2d742c184e896bb 0x191417f82fd0192)) (q (w 0x2d7621684290846 0x19ac4b9858112b5 0x2f7c4984bcd8afa 0x2f9619288c497c7) (w 0x19bc3dc854513fa 0x19843e1824f0496 0xbfc16982fb0946 0x25945ae8bcd17c6))) (q (q (w 0x25dc41e89410182 0x24c41d883b715c6 0x143405c4b5d92e6 0x1d9c4d84bcd8cde) (w 0x24c454883ed0a1a 0x10a42118b5d09b6 0x2b8c4bb8389085a 0x20f44a083b70762)) (q (w 0x2d3a3b3c0c112ca 0x77c0f980790452 0x25cc2c08be305f6 0x1d9c32a893109d2) (w 0x108c122883d1282 0x25940f1842d0852 0x78e1d883b50182 0x23120f9c31b11bd)))) (q (q (q (w 0xcb44b943b5862e 0x1d9e3298692865b 0x15e21dac3b511bd 0x24c454889410946) (w 0x10a421184db09b2 0x1f1a41ec389085a 0x20f44b984870bd6 0xb1c456896f0f8f)) (q (w 0x108c14e83b5058a 0x3044b2842d0852 0xb2c24d43b583c6 0x16fc21484230b82) (w 0xedc26d883d12de 0x2daa5a7c0c112ca 0xed42c7c5870b1e 0x3044b28b4f12e6))) (q (q (w 0x13a4242814e876b 0x24c4548894100b6 0x2cac4b984db09b2 0xb2c16388ad118a) (w 0x10b4214842312de 0xed42be81e311be 0xb143e388ac969f 0x2d3c41e89731656)) (q (w 0x78c46f83b50afa 0x10b42148423053a 0x26920f1c0c112ca 0x1f1e4d583b58cde) (w 0x10a421681e3177d 0x17ac0b14b2b8846 0x25941c4829d02c7 0x17143b34b4f8182))))))) (q (q (q (q (q (q (w 0xc8c46247678b7e 0x2d3c4b782c716bb 0x10a421681e30fee 0x25cc3b389770846) (w 0x78e1db83b11656 0x78c2bf858516d5 0x237a060c0c112ca 0x3044ad41e38632)) (q (w 0x2cae06b88de8183 0x1d9a5a7c5d11411 0x2c3c4b94b6b8d5a 0x10a42118c1f17ca) (w 0x25fa587c8c5085a 0x24c4251892113be 0x108c0238a910a1a 0x23140fc842d0852))) (q (q (w 0x25dc5b18766977f 0x2efc4ad4be58496 0xdf427f4b0f961e 0x2fb632b81f2977f) (w 0x2fb43498b6303e5 0x25dc2df824b0b8a 0x12243ad89dc97db 0x163c5f686b31522)) (q (w 0x10a416288ad053a 0x25bc2f58423085a 0x163e4bb8b0f058e 0x10b421184db09fd) (w 0x17142df869113bb 0x194c3568b6b06fa 0x2c6c4bb858f12e6 0x25cc3568be511be)))) (q (q (q (w 0x10b421489770b1e 0xfb4207458f8846 0x26645fc84e89637 0x162424386150f5e) (w 0x17ac21684290846 0x10a416288ad053a 0x25bc2c78423085a 0x2d722c7cb0f058e)) (q (w 0x22b62c789650b52 0x41ff84d5129d 0x170445685711796 0x259432c85c30852) (w 0x12145b848ad8b1e 0xc9c4b94b0f8906 0x108c3fb88ad16bb 0x2a42456c42d0852))) (q (q (w 0x19825b8c4db0002 0x194c3484b6d96da 0x12d25f6c5bf0b8a 0x24c41ee8bf38946) (w 0x2db65b6895a97eb 0x108c21684b309d1 0x2efc5f644b38852 0x12cc4bb86ad16d6)) (q (w 0x11c5488b0f0a1a 0x16942d4896f118a 0x17045b6897316e2 0x170c21684290846) (w 0x12ce456858f12ca 0x10b460f84d91159 0x25ca5b5c4230852 0x12ce2598b6b16da))))) (q (q (q (q (w 0x25dc1258b6315c5 0x170c5b8866695c7 0x17042118429085a 0x2db62c78965115a) (w 0x108c5b58bf509d1 0x1f144f1842d0852 0x39c0954bed8966 0x23145f6832c97f7)) (q (w 0x301e07d84c4865b 0x2db419685a90ccd 0x10ba196c58f12ca 0x6225b6c0e301d6) (w 0x1260088049008a 0x5120c4c0470015 0x2a409580e901c6 0x92c0c18187012a))) (q (q (w 0x3042168429049e 0x42426688ad036a 0x25621483ff115a 0x25604a832d11bd) (w 0x21cc4a088150965 0x22b426b8095812a 0x13361ee895a8153 0x2a44a78b0f081e)) (q (w 0x12cc3e68acb07ce 0x12fc5b5897316de 0x21ca04ac931012a 0x2b0c4da85050092) (w 0x93c25987c31326 0xf9c45680c1085a 0x259404a83fd1282 0x2f0a024c9310b1e)))) (q (q (q (w 0x15c411288c517da 0x29bc5b140958af6 0x2f1c17f40a98696 0x19744a084a30152) (w 0x30612586350c8a 0x1f144f18999012a 0x170419684b311be 0x1242c789650b86)) (q (w 0xc8447b40499262 0x186a196c049012b 0x44a786b5092e 0x12ce2e185bf0b82) (w 0x12cc2c7c32112e5 0x92c12282cd059e 0x163a166c04911ee 0x91416782cd0b4a))) (q (q (w 0xb3602488f70496 0x1704167c0010b1d 0x12ce02488f70b86 0x15ec56583e71639) (w 0x2504330865d0f9a 0x120c2e185c10a1a 0x8944b9895b12de 0x12cc2be85a90b4e)) (q (w 0x8964a782cd1262 0x25cc4b7848309dd 0xb342be85a90b4e 0x17041678225129e) (w 0x12447b85c3129e 0x15c426a83fe844b 0x25cc32c85a91796 0x170c21485c1065a)))))) (q (q (q (q (q (w 0x4aa112c225059a 0x5cc4bb42cd8212 0xfb423b83a712de 0x136449889410946) (w 0x12447b822512ca 0x12ce18f882e859f 0x25cc02488f7059e 0xb2424d42cf865a)) (q (w 0x24c4251847712de 0xb3c32d86631282 0x10a421185c10a4a 0x259402488f70b7e) (w 0xb3e1968973044a 0xb3c4a784db0965 0xcb44b9804911ee 0x58e2bf8162859f))) (q (q (w 0xbf418080e9070d 0xe1e18e88f6865b 0xb3c23bc049118a 0x126e1f68b7a859f) (w 0x13be3cb89e317e9 0x256c2a2857d05d2 0x11dc2d5896f0bd6 0x8961128965059e)) (q (w 0x250418f84d9105d 0x89602488f7044a 0xb3e31a864505f9 0x12447b82250b1d) (w 0x264c525849a8093 0xfb45a483c4844b 0x24c44a0883d0946 0x136c26c8965129e)))) (q (q (q (w 0x10b4214842316e2 0x12430e896f0b86 0x140a23bc5bf0b82 0x3e443d87e7150a) (w 0x196c4a085eb0a1a 0x3dc3c585508937 0x17ac2e4854507ba 0x25944ad858907da)) (q (w 0x12430e896f14fa 0x13544a085bf0b82 0x15e44b245039262 0x24c44a080010946) (w 0x170c26d84d9129e 0x1704024861d12de 0x2f940f1458f8b7e 0x3e4281894e83c7))) (q (q (w 0x196c4b289410936 0x237c54f86550cb2 0x12430e896f0632 0x20bc0f185bf0b82) (w 0x163c417447788ee 0x11dc47b838d063e 0x1624086895a88ef 0x25942f5866f0906)) (q (w 0x25bc2e185c10002 0x25dc35c894f0d6e 0x2c72086c4770d5a 0xfb44bf895b132a) (w 0x259449884a30906 0x25bc2e185c10002 0x13644a0850d0d52 0x126e23b86ab129e))))) (q (q (q (q (w 0x1ddc3138a4b05d1 0x120c2c485311246 0x12ca281c50d0bd6 0x126e08688f70936) (w 0x14a43bb89ab0fbd 0x187c239897711ee 0x11dc292849b0d7e 0x16fc2e08049021a)) (q (w 0x11de26c89410a1a 0x11de23b84db129d 0x2d0224dc1df0471 0x43623b882f021a) (w 0xf74568821d172d 0x250449884a31316 0x25bc2e4857d09b2 0x2d5210ec10d0b4a))) (q (q (w 0x250449883ed0946 0xdd4428447789b2 0x17242418c8c8967 0x186e1f6870c8b1f) (w 0x1e644bf862d05d1 0x143443d87e7150a 0x144c0c989228cc7 0x2774195882e902b)) (q (w 0x1d9c348837d11be 0x17144bb8be50ca6 0x4342d488c50b7e 0xcac10e895a8657) (w 0xcae191882e843b 0x4342d488c5043a 0x259210ec10d0cd2 0x253c4ad821d08ee)))) (q (q (q (w 0x25bc08685ab0312 0x25bc2d588c50656 0x2efc348432b821a 0x17144bb86530ece) (w 0x14942df842d0846 0x8744b2857d0b1e 0x11de086895b0656 0x24c42f584a305d9)) (q (w 0x2f9446f84d91282 0xcac10e89650afa 0x1a82176c10d12b6 0x163e2f5866f192e) (w 0xf1c1c4834b05da 0x259402481c9078a 0x253c4ad832b043a 0x78c41742ed88ee))) (q (q (w 0x2bec2a841e385da 0x1724337893107ba 0x15f44ad854503c6 0xcac10e8965021a) (w 0x78c334810c83c7 0x87624188a483c7 0xbb62f584ef0895 0x120c0d28b2b1469)) (q (w 0x253c41783dd0706 0x135426c893109fe 0x1d9c34882ed1282 0x10b421185c50ca6) (w 0x78c47b857d0b7e 0x25bc4ad85a912ca 0x2692176c10d0b56 0x1fa45c48611074a))))))))) (q (q (q (q (q (q (q (q (w 0x292c3cd89990f5a 0x19bc2f585c90f2e 0xed41ee87008657 0x25dc2e4838d1262) (w 0x78c47b857d05da 0x256c2a285ab12de 0xbb608685a912ca 0xe962a88b1f081d)) (q (w 0x434462866905d9 0x4340f18386821b 0x78e2e58a08821b 0x2b7c56842ed8b9a) (w 0x11de1f68794870f 0xba2277ca89151d 0x13bc3f3862d0f32 0x13be1f685eb151e))) (q (q (w 0x12e22dfc0450801 0x4345ae45c587ba 0x1c0628988728d23 0x126a348c691105d) (w 0x1d9e20b8555009e 0x1e562aa8c7d0aa1 0x20be28885f50d3d 0xf960f283e50aa9)) (q (w 0x1b221c5c38b182d 0x17cc38a483d8956 0x23163378a8e915b 0x2b8a47bc3db081d) (w 0x1bea491c9770d66 0x153c1de46fb8946 0x72433780490712 0x3042bd454f8d22)))) (q (q (q (w 0x170422383ff1262 0x111e2e184290496 0x304095803f18fd 0x170c2e0893117be) (w 0x1a440e4810d12e6 0x4345f18972807f 0x15ec113857092df 0xfc060844707fe)) (q (w 0x12fc2e184290b82 0x7244b789310256 0xf7c038403f8d22 0x1b8420980ff01f6) (w 0x106c01f896507da 0x13c49884a30df6 0x278c48a85b50256 0x25bc34881c91332))) (q (q (w 0x43404a8972807f 0x30605482fa812b 0x40c083842f03de 0x1a8422b8515007e) (w 0x2e142a788731306 0x26644c989ab1596 0x19843e287c30f9a 0x25cc348824b12de)) (q (w 0xfe491866f021a 0x25401f84d71281 0x25cc0f981890d22 0x256a01fc94f021a) (w 0x89e08689730b2e 0x434333403f807e 0x1214404442991be 0x111e3138562885f))))) (q (q (q (q (w 0x2af22a7c5eb151e 0xfc08685c1897e 0x199e0358bfa8b87 0x62c0cf84b30779) (w 0xfc296803f0092 0x237e0868b8e8967 0x71c1de86c516c5 0x1f344f584b31012)) (q (w 0x12412589310cc2 0x1a4404a810d12e6 0x8c456c89fc8967 0x93c12580c9024e) (w 0x14b2362c6910092 0x105a491c03f0316 0x1b44048485099a 0x133601f8691009e))) (q (q (w 0x14b452c819f1011 0x2db43628851010a 0x133409580eb01d2 0x248c0248423048a) (w 0x133c348803f1262 0x1f344f18acb13d6 0x12cc46f86610f8a 0x4344b9824f0496)) (q (w 0x7cc2e189410d22 0x8c2259c10d12e6 0x2a4a267c1f703be 0xf744f0480987ba) (w 0x71c217850090a3 0x1a4408689730316 0x6d41de442f807e 0x92c28980a910e6)))) (q (q (q (w 0x1a44259803f0092 0x12cc380803e8153 0x4ac04084cc8e03 0x6fc086897301d2) (w 0x7cc34888df012a 0x1fc20f9c10d12e6 0x2bdc0218a590302 0x12448a85b50d8a)) (q (w 0x12f446f84b30a0a 0x19843e289e30192 0xd401f810d12e6 0x108c075808516da) (w 0x1a440718145048a 0xfe0f9842d049e 0x92c01f81b50741 0x26640548691049e))) (q (q (w 0x4344b986610f8a 0x1334095403f812a 0x1f34565803f085e 0x25408689730cc2) (w 0x24c421488df0d22 0xfc0848700807f 0xfe34885c31282 0xfa021c0dd0d91)) (q (w 0x3fc038403f844e 0x1abc1c181ce8093 0x2a61f184b4812b 0x145c261845313d9) (w 0x4362eb868481bb 0x1ee20a2c3770de1 0x183c4b641f38cea 0x9161c686a0844f)))))) (q (q (q (q (q (w 0x106a125c13902fd 0x145428b866f0df6 0x4361ad810c849f 0x2412107c20f0b65) (w 0x2ab2211c0e906ea 0xf1a214c3df07d2 0x108a216c3770d66 0x16ec3dc4423837e)) (q (w 0xf6420d442f8b7a 0x13360e4842c8967 0x16d62db8a2112e9 0xf6421481cd03e5) (w 0x73606784a307ba 0x1320f9c3911811 0xcd435145c38112 0x1d242a346918cee))) (q (q (w 0x1c522a3c3e907da 0x12d2362c2a3053e 0xfbc21444b38966 0x6dc41b442987b2) (w 0x1c060fc85668de3 0x2712128c03f04a1 0xfc5664715807e 0x237e01f8aea90e7)) (q (w 0xd121b6c03f06d9 0xfc5b34345807e 0x245601f89ca920b 0x2eba491c03f1451) (w 0xfc5b94931807e 0x253e01f8b7e9283 0x1dfa4adc03f1531 0xfc007477f807e)))) (q (q (q (w 0x240601f8900801f 0x2e424b2c03f1445 0xfc00a496f807e 0x6601f8018802b) (w 0x2ec2449c03f1125 0xfc1614973807e 0x2fe01f80be8587 0x18c20adc03f02b5)) (q (w 0xfc0b34631807e 0x25de01f8aa882cf 0x2b5a4cac03f159d 0xfc56a49c5807e) (w 0x272e4e9812a807f 0x274c41381bb1025 0x278614e83bc93bb 0xcf6484833d0d15))) (q (q (w 0xf021b2c23d06c9 0x3104480468b86ea 0xcf64cc833c9213 0x1f124fec1f70b65) (w 0xcf62e48661067a 0x103a511c9e315a1 0x2502226c451089a 0x114635d82c7175a)) (q (w 0x82a4e6c9cd0dc1 0x18c41de4a2980ca 0x18c41e24a598e2a 0x280e0da8a029513) (w 0x18c44b2867b17d1 0x10b450582b10f82 0x61a54cc65706ee 0x207e0838093103e))))) (q (q (q (q (w 0x2aa641380d711ad 0xc02566c3ef098d 0x1552567c1db03ae 0x36c40d4ad58a8a) (w 0x179256bcadb1022 0x5b434c807b00fa 0x2b3607f8acc80fb 0x1bc652086f11091)) (q (w 0x2182571c5c90ab1 0x942501ca030356 0x11140414aeb8272 0x7b404a807d0d32) (w 0x322c0b682fb0c92 0x195c1c180e91302 0x25625f84dc80fb 0x2bee2928af78cbe))) (q (q (w 0x13227ac4f517c1 0x1f12048c2010122 0x59a0f0c4a303c2 0x19c43a54167826e) (w 0x2c3e03688048e97 0x2a58fcad110d9 0x14942704b2b864a 0x20c2270c65f097e)) (q (w 0x204c4ee84510cfa 0x26643378827102e 0xc9c33ec6610f8a 0x2d0628c84e11656) (w 0x2d045a4c3271039 0x61402081829683 0x4e609c8a588083 0x10609c87150081)))) (q (q (q (w 0x206a0c1c13902d1 0x2d065a08a59864e 0x2d561de82bb0305 0xef422182c50105) (w 0x4e438a818302ca 0x60e19389dc8273 0x20d454cc6b31531 0xc9c5aec827102e)) (q (w 0x138428c8b410306 0x60e52c8b491656 0x264c1938cbb0cf9 0x14fa33ec6610f86) (w 0x2d744ee853f81fa 0x60c270867d064e 0x2eac50f41839656 0x942270c65706ee))) (q (q (w 0x60c5a443498692 0x1eac3df418394b2 0x40c08387710f0a 0xa7416282291396) (w 0x7bc0f6845112ee 0x137458f89d305f6 0x278c32f84a3097e 0x14644d786610f8a)) (q (w 0x91c060467d8a1a 0x1f144cc867d03ae 0x2a4c3e240c18cc2 0x2a645e089610cc2) (w 0x12fc17d81d709ba 0x143428c89d30cbe 0x1c4259467d8182 0x278c4c98acd0967))))))) (q (q (q (q (q (q (w 0x33433087c50f86 0x30433e8c0301b2 0x145400184a30192 0x60c59587590a2e) (w 0x194083812a8183 0x59e08181668cfb 0x1dd20f0c1e10cc1 0xbec17f81ef05be)) (q (w 0x36406684b28eb3 0x30606081e08967 0xb643aa8ad10a8d 0x131c3de801d00e2) (w 0x19f400180f10206 0x762518acd13c6 0x2d436483df0969 0x74095806b0f7a))) (q (q (w 0x19f400184a3159a 0x1bec4c9874d13c6 0x19843e287c3049e 0x145c28a80030cde) (w 0x28e4595851910be 0x76060850d0306 0xf1c05ac2bb0e29 0x18c44a0424f97fa)) (q (w 0x93c1bd836b05b3 0x2f7c00e45478d66 0x233442f854711ca 0x30444088d71472) (w 0x60c595850d0a32 0x2bec29f89d2803b 0x8a41de40c18306 0x4ac4d7822985f6)))) (q (q (q (w 0x27245da838901e2 0x2cac0c1801d0182 0x4ac38a82288a7f 0x7b40eb80f11742) (w 0x2bdc54c8bb505f6 0x1d0a114c2fb03ae 0x13c4bd880f1782 0x2b2c09584510e56)) (q (w 0x2ed43e680f11742 0xddc4aa88af0cc2 0x30457d853f0452 0x3065958183003a) (w 0x8a632b8c411531 0x14fe10080650461 0x3060f08bdf0181 0x127a0f0cafb1471))) (q (q (w 0x17a41de89a1045e 0x8be4e489ed0712 0x23942a380fd10bd 0x8be440822f0f57) (w 0x8bc1a5878d0f55 0x4ac26183e70fc2 0x1f0c07889931356 0x22042518661176a)) (q (w 0x740f08af7119a 0x2f7c0608b2b0306 0x30614081fe803b 0x1c20c1c3df1611) (w 0x1a82065c0cb01aa 0x189c4d240d58be6 0x7461e881d083c3 0x720ffc9e30151))))) (q (q (q (q (w 0x1bc4095401d8642 0x1502117c0c901b6 0x130a140c6af0916 0x7421e8c3ed16fa) (w 0xf7c1ee818300e2 0x7618d801c80e3 0x25b41a589e1179d 0x6ec54c845117de)) (q (w 0xe241c6894d11ea 0x1a7c35088710a1a 0x264c4d586db0f66 0x1f143e187cb1332) (w 0x16e42de88a10cc2 0x2374192801d1186 0xf742a841d1803a 0x16f456287c487bf))) (q (q (w 0x19840e885bb0946 0xac4482401d803a 0x294c1b0876a83a3 0x1b844ef89208a83) (w 0x16a423385768de3 0x1dae5ba857288cf 0x1eae42a80d31065 0x1f844e389df0dc1)) (q (w 0x404370487191b6 0x1852080c5c90a8a 0x2f042aa47218e42 0x97c1b248c392c2) (w 0xcd44d7c2831343 0x260c4f686870d06 0x318421049cb8cde 0xd7405349df8946)))) (q (q (q (w 0x2b942b340a78cde 0xaa4f0c5eb076a 0x73a51cc5ab056a 0x181c5cd41cf8d56) (w 0x2c4430e460791b2 0xd2c16385ab077e 0x2c342e4868711c2 0x2c5c4d587dd0b8e)) (q (w 0x12dc3378757146e 0x2b964668a1111b2 0x2e2257bc5a914f9 0x25e43a88afb9372) (w 0x1d4615982b5101a 0x7dc10186f112d1 0xd2c1b687510462 0x28ac0f7898100d6))) (q (q (w 0x3c44558103020e 0x2c2618f88328ea3 0xe1c53747518ea2 0x2152588c35d161b) (w 0x19bc2518b110ea2 0x1d4600e8a8710ee 0x2c7e08181071455 0x1a1c3ef81531395)) (q (w 0x1d942f189990fd6 0x143434e898713aa 0x4e20a9c66f0946 0x4e61ba898113e6) (w 0x272e33784a30521 0x23ec4e7845112f2 0x3c40a989530ea2 0x7454388771156)))))) (q (q (q (q (q (w 0x1d462fe857282a7 0x15141f68b770aa9 0x8b4110875112d2 0xbfc180836d03be) (w 0x31c321863b0c96 0x28ac4bc82df026e 0x2034027806b0e82 0x3a433e872b0256)) (q (w 0x6c41ee8b091156 0x137400e8a8710ee 0x21520a9c153097e 0x7425181531622) (w 0x138e25f84e282a7 0x6ec228829112f1 0x2f344a942919156 0x54c47d829108a3))) (q (q (w 0x128c3378a8710ee 0x13c2094153803a 0x13460d384d08523 0xbfa31dc2b50471) (w 0xb7c0728137167a 0xad410082368e83 0x2cf6293887693e7 0x2343e7895b1459)) (q (w 0x125c2b6851d0a36 0x16be45585af0d5e 0x2ac01384930109 0x23415982030162) (w 0xfa013c95b0702 0x19ec44782fd03da 0x14743e743818c92 0x1e426786f0911f)))) (q (q (q (w 0xad425186df12d2 0x17f459b89c4899f 0x77c116807912d2 0x28ac16f80e30602) (w 0xad4267806b00ca 0x22ac25f895b06de 0xa0628e8280899f 0x1a5c33c85df0f9e)) (q (w 0x1abc31984cf0d2a 0x126c03c4633836e 0x22ac01389690b5a 0xbec0f78b1e8937) (w 0x16b411c4a2d8e56 0x256c01382f70566 0x259429b839a966f 0x1b2c1cd4b418566))) (q (q (w 0x2c405585350926 0x28ac0448b371682 0x16bc39580e301d6 0x6dc03e88ab00da) (w 0xbdc44f8a2a8737 0x124e09580e301d6 0x11820a1c1431921 0x50c18087cf045a)) (q (w 0x19451582df01c6 0x256c15a849300d6 0x1abc0db89bf1156 0x177c3e7414392fa) (w 0x50c34a86970cf2 0x25f44df86af0502 0x87c17e4143836e 0x188c24f84cf05ba))))) (q (q (q (q (w 0x169c2fd8a61138a 0x131c37083e712d2 0x122c56887571326 0x18cc27984f70f9e) (w 0x126a140c4a30d5e 0x3ac516895b0566 0x22ac036839b163e 0x78a230c1b700fa)) (q (w 0xd641a685150be6 0xebc4c38ad30c2e 0x1ccc4c984550db6 0x121c3b087570eba) (w 0xaac0ce84a315a2 0x215440681e3871a 0xe8c001807d08c2 0x741408979036e))) (q (q (w 0x23c0568a2c869b 0x20340368027091a 0x13dc42a87cf03c6 0x25a41a684f909e6) (w 0xc14089790dc2 0x1d5c4c981b71156 0x9e251801d15a2 0x50a056c4f900f9)) (q (w 0x50e0db897d0b5e 0x1a3c15a85ff0c41 0x207c51541e392b6 0x2e641a6c0e301d6) (w 0x1f3c28e848b03c6 0x1abc0a184f309ee 0x25f40db80ad1156 0x25a41c0869886b3)))) (q (q (q (w 0x17ac1a585c707ce 0x2b4c1d78617081e 0xe340ce82ab090e 0x21541d1839b101a) (w 0x6764bc81b7015a 0x4ac406804f0e85 0x1f3c28e834d0e56 0x25e40ce84f309ee)) (q (w 0x9c07880ad06b2 0x26ac34687910db6 0x1d843ab875d0e66 0x128c0db83dd15a2) (w 0x744a9897d137e 0x27d2013c01d1612 0x28aa056cad10906 0x1704013419d80ca))) (q (q (w 0xd6628c8216804f 0x2734568438181fa 0xe0443b439b8946 0x1c92013c027003a) (w 0x7144e781c90f56 0x23ec45589531532 0x9c4be83818b82 0x28aa013c01d02a6)) (q (w 0x54e33e812b00d6 0x2f9a230c0e90271 0xc7c47d448d80c6 0x126e1c18ba48927) (w 0x9e00e802712bd 0x60a263c1c91531 0xe1c34344cf81f6 0x1c345118796870f)))))))) (q (q (q (q (q (q (w 0x9a29ac3ed0a3b 0x16ac31d45af89b6 0xd2c25183868bbf 0x17fe33780e905f6) (w 0x1d04319c34b070d 0x21ac33e87bb0206 0x7bc07484a31482 0x17fc543866f179a)) (q (w 0x2d7c4a845ff8b5e 0x274c12787dd0d6e 0xe1c4778a370696 0x21244358b1115a2) (w 0x19bc2518bcd112a 0x17fc013863b950e 0x1943c045ff8b5e 0x16a44b5467980d6))) (q (q (w 0x1afc4bd8a9f0af2 0x23f41c686790bbe 0xdd41b6864505be 0x22bc32a82fb0602) (w 0x228a347c0e912aa 0x3c45d085770356 0x2a0c4c3854307ce 0x1f9c4c78a850aaa)) (q (w 0x1adc47e89ff0fca 0x1434251865914fa 0x37a34ac5ab03be 0x1e429183d1003e) (w 0x228c24f46cb8946 0xf9c07885e90356 0x2a0c4c386a510f2 0x1e2c4c989ab0f66)))) (q (q (q (w 0x189c47e88c3071a 0x16ac53e86950d6e 0x77c2868bc10946 0x18c433c82368d2b) (w 0x1a6c16e82df007e 0x1a542d48a7d0d7e 0x77c0f686cb12d6 0xc251850d0d1e)) (q (w 0x25545e088af0caa 0x322a347c0e90292 0x1a561b6825105ba 0x23f44b586b714f9) (w 0x10844bf8a3312f6 0x12fc2868a83043a 0x278c4c987790946 0x1a3c42b8ad10eae))) (q (q (w 0x128c2d785ff12aa 0x25222d7c0270caa 0x19f443645ff979a 0x9c26d85fe8d1f) (w 0x1f1c3e945ff8b5e 0x3a41b682fa8d97 0x16bc2ff89608e4b 0x17fe543886e8b5f)) (q (w 0x128c4a5853512a1 0x1cce0d080ac8a6b 0x1f1e4b3884d11e6 0x1544564870d1889) (w 0x1a343cd8c230aaa 0x1da44f1898f03fe 0x15141f6897f0eca 0x143425183dd0f8e))))) (q (q (q (q (w 0x16a40ffc0030a6a 0xddc24d86810b56 0x119a29ac4db05f6 0x227e101823500ca) (w 0x136c29a817303fe 0xc044ad83770c8a 0x12fc56782fb05f2 0x14d624d86810caa)) (q (w 0x49416e8631078d 0xddc3568c4105fa 0x18ac2b848a38caa 0x8141e9842507ae) (w 0x49c5218239046a 0x176445181ff0b52 0x3ac071849b0d02 0x290c2ef895a9187))) (q (q (w 0xddc0ff85ab024e 0x1a044618659059e 0x1f1c4a541ff8936 0x14d426d81fe8bbf) (w 0x103c28384ce83ff 0xfb44bf83f30dc2 0x255a1f9c4a3159a 0x2a2c1f98a17113e)) (q (w 0x14cc3bb877b1326 0x25244ae81a10906 0x191447884db0bb2 0xbe4180837712b6) (w 0x226432a84bf05f6 0x255a267c49b1096 0xfca179ca1705e6 0x1ddc3bd89931516)))) (q (q (q (w 0x23c424181a10a66 0x25242ec88a312ba 0xbcc24d884b09b6 0x38c075877100ca) (w 0x2cc40d088f087e7 0xfb41f982cf06ee 0x19426d894905e6 0x133c07180eb0ee2)) (q (w 0x128c24d81ff1096 0xa3454641ff8006 0x19342b9846707e7 0xe0c34a8c8b0406) (w 0x141e6398b98899f 0xacc40381a70159 0x1942518669046e 0xb7c3c485070402))) (q (q (w 0x177c1c186951916 0x128c4a5896711e6 0x7bc0f681d70caa 0x22a42aa40ad87ba) (w 0xf7425185450a6b 0xddc35685068bbf 0x128c1ee85df015a 0x136c0ef85af004e)) (q (w 0x9c2d781ff0bb2 0x75c32a84ce815b 0x15ca267c5a903da 0x26ac2b9c6a10bd2) (w 0x14d43ab86270a86 0x128c1b7803f15a2 0xe341ee81ed03be 0x16a433586ad11de)))))) (q (q (q (q (q (w 0x268a29ac4db0caa 0x94401f87bb07e6 0x14d417f82dd05be 0x7bc0f681d70caa) (w 0x2b421f9c5a909b6 0x1086210853593ca 0x1a56251885311f2 0x2b443e3c9e50439)) (q (w 0xfcc2518695113f 0x16a433586ad0bb2 0x2b425f84cf0caa 0x2b601385af03fe) (w 0x213426d84211295 0x77c25185df11e6 0xe0c1bb80270cb2 0x7fc05685af136e))) (q (q (w 0x259a056c0270b5e 0x15ca1f9c94b043a 0x23bc3dd838d040a 0x42868c2a8ae7) (w 0x16a433586ad0ae6 0x278c4d5877907e6 0x12e431385430eae 0x128c1ee85231462)) (q (w 0xfce32a84db0bb2 0x21bc356838917f9 0x26ac29388f30d46 0x189c3ab89df0a1a) (w 0x28c425c884d1296 0x196425183dd0a46 0x38c17b84db07e6 0x77c05680c901d2)))) (q (q (q (w 0x9c2d781ff03de 0xe540c5868e815b 0x255c3b885790a06 0xe0c64584cf05be) (w 0x25240f78655097e 0xfce2ec895d09b6 0x2574281caa70439 0x60c25984bc8a47)) (q (w 0x1de45ea80fb13c6 0x8741c681a113aa 0x19ac35688f10a1a 0xfa41f683ef142e) (w 0x257432a84a30a46 0x3a41f944b38bb2 0x136c4a484b31096 0x2cfc4a443f38946))) (q (q (w 0xe0c478884b09b6 0xfb425189b706ee 0x25ca259c65912ae 0x257447888050d52) (w 0x140c0d0819f10da 0x252428689e90a4e 0x12cc074884b09b6 0xfcc32c895707da)) (q (w 0x128c0ff81d7015a 0x2b62d780270006 0x23cc0ffc31f1055 0x20c43378bc48967) (w 0x4d441a452392f6 0x1e743aa85e30cde 0x1514291870d0f2e 0x12cc2b9c3ed0a47))))) (q (q (q (w 0x20c22d7c30105a6 0x264c52581350e1a 0xf741f684b90eae 0x12ce259868f8946) (w 0x1ad435c85af0192 0x25aa402c6550946 0x25042b985ff8bfe 0xb742d783730c62)) (q (w 0x2b3c17d830105a6 0x1a343a145738946 0x12e4403875d00b2 0x20ac2ff83dd12e6) (w 0x1a3c251889d12ce 0x16ac2b980c90966 0x9c32a8805153e 0xe341da44b3815a))) (q (q (w 0x1ad435c895d11e2 0xe3434588f08ae7 0x16ac4ae83b50712 0x212c0d88573153e) (w 0x178c4f187eb14aa 0x2a1c09a886d0eca 0x25844ab882907da 0x2b401384a30966)) (q (w 0x80c15982328967 0x23e418f88308ae7 0x17fe2518b0c8b5f 0x20d4345c31f1385) (w 0xbec1a585ff100b 0x1147 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187550532977523703905),(1,67),(2,4058720597062372016160),(3,1769950938648330244),(5,1376296),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,66527433515093),(19,614072969614363113974894600244),(20,103366240837765),(21,1044931881915957381),(22,13134590746619634556964),(25,4612172462718186045500),(29,13208337187768912502791),(31,1040433780048076967),(32,36889991853602365062748048183925121159),(33,119989023840511190087385094),(35,1843241),(36,15089828501747421822980),(46,83572547723273),(56,567608602364085761357231023489148872966150),(58,9335174030108285902912),(60,3800484190580992409622),(62,626465670073138378874262102169),(64,22079807592),(72,59848285192545700758487175),(74,16644833367),(78,272378244514514777173261467656),(79,9150296698028592652373),(81,720660063085305865),(83,4612068869480053448724),(84,1531279404348096589),(86,448185376982367502892182183988),(87,3468379745757778124822),(90,7121303497298836471967),(92,563017029939552341),(93,10404368998033204142103),(94,12101573076290526978065),(95,58337681405932862709162129),(96,10847185470977632165894),(97,37783101313563761341874224),(98,117660629778485),(101,15089819494548301324294),(104,85765463941141),(106,1720442135448633391),(110,14094852772111974023247),(111,26296571781038489540403204),(121,31435650361180611550642201),(123,124825649627337670324174870),(128,2535581006341209093106472946532374),(134,14020088513049668362285),(136,12101532530699741241361),(139,197370525368382),(140,267426484283635822124312592404),(143,881516070650823149021578166292),(144,14020088513050473570349),(151,9445818460804647608401),(152,3837305618385259233288),(153,111225344864159682825683021),(154,1540278906820018201),(156,477899565293223516106281689236),(159,105563317248024),(160,75564874335441879278280851),(161,337600155543030885495379303684439607836792),(162,1139514621720789020),(167,3837377678728411873288),(168,228706606759998),(169,5030456053801792262005657141657720),(170,187475122143340),(172,463918596079427604),(173,77378373745324965554774164),(174,4612122885185509474326),(177,4612194981816908103728),(179,4503239674595355770091976715829395),(185,1139547611433148648),(190,72845344589573134576918664),(193,262470492295739758674184388614),(196,1843368),(206,74959636504734939191738488),(230,562164084189114598562163914559529102254086),(231,76473782584192612810850461),(232,7121294490099581730973),(233,131957301805233),(234,77380144848956866029813934),(240,1720437186975522878),(241,42540427911500931567403969048862859426),(245,10773132750418941878276),(249,25636356155),(250,98967590576260),(255,126454038577217),(260,131956831281236),(261,126455515504774),(263,886398317425758372751909134373),(264,59490174161313986950119928489811935273),(265,85772108734599),(266,1153027618216861757),(267,454915245250093078),(268,815220260151795797),(269,4169428086951623770150),(270,193521630584919),(274,15237479035876493942822),(275,111230030337156604477898832),(276,76472859994756558921998496),(279,378854991757508693059210297365),(285,1585320400517308441),(286,1751958533056086060),(290,210014909087809),(293,57430876234641815261855886),(295,633883637721648075729028767897),(296,102266259734690),(307,9445800424966601416864),(309,11275640973),(311,34156213156235533949059120),(313,633901773527633376707089768596),(317,210014908588079),(320,189339732089693453218321399612593464804316363176452118),(325,4612235516962333696082),(328,1477256001303920708),(339,8117436686676624883865),(353,1085473625552068770),(358,7932820615056929751176),(359,135802303979684),(364,633893309312749000191349375135),(365,4612194980717128024096),(369,812137028449373329180016017429),(372,13208364209916567371863),(373,563003285574426677),(374,2292182188181463838263381710028846),(377,75261868009172694693888100),(378,1139547611433148647),(380,124806717800596),(381,103366241058964),(385,4169428079251954999304),(390,1153059510028239080),(405,108505704505395335228334145),(406,5111771392894694557955879068795033),(411,126035017979635242799349786),(413,8043649714781443809426),(414,54709354136824269641678949),(415,4612194980717128245328),(418,869298644079460514),(419,4612235505416387600413),(420,619027450555899340452879679642),(422,337596998484531842653266002896216002830456),(427,3210102802481169088543),(428,454911396824735766),(431,1711436586065240109),(434,262462633392378466706752110620),(438,851279847053607069),(440,7748447747163028619411),(447,5903665252851260727429),(448,626472619957701055104208773184),(450,194071990353982),(451,4612235513112969232444),(453,210014103412795),(461,463926292795531286),(462,12886466718),(463,77380587377131808972079252),(466,32644834507279763107266628),(467,4612122915425703477313),(468,1531279404347662361),(474,1720443784716410942),(477,117659019165761),(481,8560329705974398263431),(484,80273342496835),(488,31435871762645741942112264),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(495,13134568226422340206677),(498,107598235323386772274356229),(505,2821383229729009487111909040436580794153738306),(506,12027736550504854511622),(511,117661570228358),(512,126457663250566),(524,1157548257926062145),(525,15053020595190753755202),(527,923326993851793540),(528,30528956005479588643217437),(529,8117436686677363105945),(530,932334193106534532),(532,262470492369558261266127536146),(533,986377388634980484),(534,9335065917328211706016),(535,227056332455986),(537,1153058410181042407),(539,9335178538107838931125),(540,8301741982433502462088),(547,13208422760010325221414),(549,13208364209916567396439),(550,1477237858758156356),(552,9150593935603999105109),(554,227056735150159),(556,9445818439365111021737),(557,12654961887705280823366),(560,477899565293223516106281689241),(562,62870636594538024132477063),(563,616568497025439369822693802118),(566,571993285661066193087746924678),(571,309519165886922844220195995689),(572,123314603042287727034376258),(582,435807186105872349752217182343),(584,8892393620595224207441),(585,136352327729177),(586,119860593524820),(589,1139510222534189209),(590,131956429430928),(591,1071984270166769830),(598,1139531116677685405),(600,62129319837763),(601,2810228771083777588444078822993120038065184820),(605,20771662138200536652799639133056548884),(611,76472859994752709825937561),(614,9335065917328211706009),(615,42041886295825596437030009232193462425),(616,193520556580881),(624,9445872497404247711892),(625,16644243543),(628,119860593524836),(629,15495814512753716641818),(631,4501514517924541087831),(632,12987016787982039638033),(634,76472712479359561232523328),(640,544992736026689568),(641,508960090045956166),(643,42540427780267195930884305626088489028),(645,25233924197),(654,4169428086951019954246),(655,9150589481488032718968),(657,5111761477282059558913148333899826),(659,436896998113927197),(666,194070580994130),(671,6494042136800291659911),(672,37783433354946641343717405),(675,626465669076960151850127188121),(678,9335183038956069691540),(679,115465624150917801633890342),(690,14093875484396838723671),(692,76472859994752709356159124),(693,5071206587893929989214439466221718),(694,72845455238512379174199438),(695,815235655193903188),(697,8560329677933764706449),(698,1612349146651205673),(700,4169428084752130916414),(711,4612194981816908103740),(727,131954281480304),(729,13208364209916567396390),(730,25503432811),(735,126457663250575),(736,16643792983),(737,59847953106111429574983815),(738,1531279404348096532),(748,1139547611433148585),(749,13429788193594314162220),(750,500916249433740747871160036878566971506754),(751,3837386693624382267428),(753,3514711),(754,131957301805228),(755,138554371571884),(764,13503521126143398363182),(767,563005484597682236),(769,131957436235950),(770,131957436039342),(771,54405462303797397344796692),(774,13208413752811003355174),(780,8523364128893101547655),(781,1612350795918647383),(789,131957436039345),(792,869296994543542434),(793,6973432276892619808850),(797,5050874639529737737914569632440405),(800,544992736160948244),(817,4612181471567916310615),(818,563012082607071319),(819,6235720159176139391109),(825,208915598377019),(828,9297920205609078169724),(830,6235720160275651002503),(831,138555311210682),(836,309521885896220999687650746397),(837,1157562001754161177),(838,3481929),(839,72541157451002450981593108),(840,210013029638203),(842,594269253052212643839458598997),(843,1153060608667254972),(845,9002880402216092672153),(846,423386199433068564),(864,1193490186344906756),(865,136905640345625),(866,14610330271413866733609),(867,1080932636555927636),(868,1787965337157812228),(869,1715940185089040446),(870,1823994134176776196),(871,881516073602648979636755275844),(872,1860055372158091314),(873,563012082606989343),(874,1878069769795043388),(875,15385071003414905397316),(876,3547445),(877,3481969),(879,1085494515534733448),(880,1540287703248683030),(881,124807187701924),(882,210562987049040),(883,3547409),(884,544992736026296337),(885,31435871794170939535032361),(886,68725986951199),(887,32039854985043497655459884),(888,3800484190580791099414),(889,17282012679044234912215606724978196488),(890,13134590744420476936269),(891,3547417),(892,9335178538108174377117),(893,15385147574503235821645),(894,3350811),(895,1842030525603495980),(896,13208364209916567142441),(898,563010433071169568),(899,3350817),(902,1612350795918647366),(903,3350823),(904,391859898905968660),(905,14499618272979467206722),(906,869299742987010207),(907,1819512527466643500),(908,16107118697),(911,3350833),(912,13023910283276955811888),(913,1927609368179515493),(914,6678505071188846551193),(915,9076883578782177681577),(916,1080981566702493780),(917,6235715653377287422097),(918,15385147569556574478372),(919,80273342496875),(921,34155881083312062117453853),(922,3187015),(923,3252551),(925,1612350795918647337),(928,6936791010669057196179),(929,12101573076290526912520),(930,3210116319878328868886),(931,9445818463007429492817),(932,14942340130748496445506),(933,15385147559110341443610),(934,14610298737421724516418),(935,68725986549777),(936,74357830281905344559308966),(937,756685010740740136),(938,1878068121400131634),(940,604172774547398092517169741888),(941,24764162152),(943,563016480854794300),(945,1121499673456427156),(947,59157299017236131292065886924767363140),(949,609139043437913678974176051366),(951,1896082519909613618),(952,80273342496868),(953,80273342496852),(954,864771401797632064),(959,77378373754332164943773841),(960,1134987379439861884),(962,1080944183911415920),(963,963850593599782998),(964,1035908187637710950),(966,68727597760572),(967,3449189),(968,3481957),(970,7221260807318735326679160785797124),(972,3449191),(973,3481959),(975,131951059804241),(977,9150233644883486449693),(980,684627416702812184),(981,9150287705672744869909),(985,210029672849439),(986,188022327517215),(988,1860053722890649650),(989,1008886589873487968),(990,810728206269186100),(991,657604719426961424),(992,1153060604975915181),(995,187474316632151),(996,544992186069606422),(999,1117012568181407864),(1000,70124339162745081489850500),(1002,16644571177),(1003,9445872512250808860853),(1007,210015110283329),(1008,1035926876180766772),(1009,86869539627038),(1016,711654512695975969),(1018,8121032788),(1019,981897982155882520),(1022,98964167532596),(1026,9482761497892206116960),(1028,15385431333716494164053),(1034,36876406926330941489274905),(1039,4503234736435614099234905578946695),(1040,138546787590249),(1047,1720442134777831503),(1052,9445872512247319142568),(1054,14647106653327127003140),(1057,210022760923198),(1064,13134550210373489418276),(1068,77380107761785892322017296),(1070,131956831363177),(1073,968373436022988947),(1074,711649014467035166),(1080,4665399900503324351487861995241494),(1081,9445602257235269116061),(1085,1720443784515035223),(1087,9445872497403912167592),(1089,77379812613877415105822880),(1091,262472003526792244406432153644),(1093,3579051200253008257049),(1095,74961702855362755492569208),(1097,633901773896662832675353378978),(1099,4219216619733235869011128433573952),(1101,563016480854827039),(1103,4169419077552876200018),(1105,349852148927360140465399890571116103262293),(1106,193520556761168),(1110,14610330274165867102252),(1113,56494725401866777075387826720672481286),(1114,76473745438468247414636692),(1115,7047444454062500708488),(1122,1720443784716410974),(1123,279807698323500494243930701892),(1128,1098981675319574661),(1135,77380550699847784445903020),(1140,1098981675722252456),(1147,12101532542245418934342),(1151,208915598319645),(1152,77380587377131809374748832),(1154,869298643609600157),(1155,1585320401456848913),(1156,633901773675085732108236554400),(1158,262468981064678267941168398340),(1160,1531270607113789465),(1161,5866753748655930482824),(1162,77380144655277888233537695),(1163,12101573076292473487368),(1164,1720437186371412047),(1166,3837359660480470450184),(1168,1612345298226176038),(1169,105015844151461),(1170,13134824931601100324932),(1176,9445602263832338882705),(1184,77379554359460933129224351),(1191,1139516821281816738),(1197,1139514621721690274),(1202,633901773675207329297907171490),(1207,869296994543485073),(1209,9445602259984048185489),(1211,58337607564905675761115289),(1215,1540287703718486098),(1216,846776247090651269),(1217,210015110283326),(1218,210015110283295),(1219,1540282755446382614),(1220,14021056788619290386500),(1221,563012082606972964),(1222,210013029818430),(1223,3416421),(1224,3800484194429417340950),(1225,3383639),(1226,77379554359460933263442077),(1227,210015110307871),(1228,3416445),(1229,3121505),(1230,37783433305411992103944221),(1231,33551491928950896100589612),(1232,269902967459890680502558244892),(1234,1720442135448969278),(1235,186922815889428),(1236,9445872510598051225709),(1237,3383679),(1238,3137917),(1239,2251617368972795316747496375877660),(1240,1540284404713824326),(1241,8855121781692070961176),(1242,1540278907021344799),(1243,135802303979668),(1244,3121521),(1245,37783433377478385121165392),(1246,945894392933638166542572634174),(1247,134702322122872),(1248,1157564209166024768),(1249,1157562001754161216),(1250,71939646596761015184359593),(1251,13208364209916567396422),(1252,563016480854884414),(1253,563012082606989397),(1256,2271904730338006202848682145497134),(1257,869283249036984350),(1258,3579091736498884837398),(1259,3137889),(1260,1724931989905735712),(1261,1544781406935744532),(1262,869283245211238424),(1263,3579060210200840740884),(1264,37783101295548810861723686),(1265,3416405),(1267,1544788004810915872),(1268,3579091736498885148704),(1269,3514721),(1270,210015110414430),(1271,3449173),(1272,14094852763866106617878),(1273,8892375574860163776647),(1275,1535780805556174880),(1276,66528037576798),(1277,210015110414398),(1278,13208620918393929523301),(1280,31133566534276585739247638),(1281,5940558740992907526172),(1282,4612194981816908087334),(1283,1098981675319402643),(1284,262470492037476332793191841836),(1285,9445818439364976648352),(1286,67101249760377172994998414),(1287,14130714927699797540944),(1288,136905640345652),(1289,139104663568468),(1290,117658348167263),(1291,1121524411662123108),(1292,136894969708568),(1293,9150292209824074612856),(1294,846776246755074181),(1295,9445872513898734166197),(1296,25502392428),(1297,229254953082962),(1298,4612122919273658318879),(1299,689132662241525788),(1300,8486285993161497190537),(1301,1116972980930379896),(1303,2924885),(1304,257522057164249056065618214932),(1306,3579051200253008281620),(1307,3514709),(1308,9187564012436163182725),(1309,725163659089313856),(1310,7895931627206777421888),(1311,8892375584755768656008),(1313,127554691555464),(1314,3449209),(1315,1134986279256858705),(1316,13577312605488242499632),(1317,3383655),(1318,2941285),(1319,210013231210558),(1320,7121159368915345899656),(1321,1531270608053510173),(1322,1531271707766267929),(1323,8560329678483520290951),(1324,98966248038452),(1325,1720443783642538049),(1326,8560158544446727987336),(1327,9445818439365110866080),(1329,1720435537305329726),(1330,3579060207451860369430),(1331,689133764974657566),(1332,689133764974641182),(1333,9445872482559699689625),(1334,3088727),(1335,25502392380),(1336,12986944728737794727953),(1337,117659019165749),(1338,208915598770236),(1339,633901773675297419433134678181),(1340,869298093920936096),(1341,562996688168910868),(1342,1153058410180968679),(1343,1008928926440472731),(1344,554661822473859659052858130574),(1345,1540284404713799750),(1346,3449175),(1347,68725315903519),(1348,77378373754334914192621728),(1349,3449161),(1350,8560081976655523029127),(1351,1720442135448969310),(1352,1008926177124515936),(1353,126037453485805520191922244),(1354,8744801622820511883400),(1355,193521630584926),(1356,76472859994752709825937568),(1357,105558821085248),(1358,1932097572764778528),(1359,1153058410315186357),(1360,210564866326588),(1361,194072191909948),(1362,4612235510913610252320),(1364,8264952076524132671509),(1365,209463475306528),(1366,262470492037476332790507159556),(1367,15033630807),(1368,10201342039),(1369,9335047910074916995096),(1370,3837359660480604667912),(1371,7932901679850289528979),(1372,864776896871931929),(1373,562997787881865236),(1374,16644751457),(1375,1585320401456848921),(1376,117660629778473),(1377,1540282755446382662),(1378,1878068121400131637),(1379,4612235510914549776416),(1381,3514697),(1382,188022327492615),(1383,134152566628500),(1384,186923755413586),(1386,13134550211474074664996),(1387,810733705034899477),(1388,186923755413524),(1389,810733700538114069),(1390,193528073035808),(1391,3121493),(1392,209462669901844),(1393,107599010140684363212816420),(1394,5050926636336413036903845429936148),(1395,436896998315573268),(1396,1153027620096827559),(1397,6420241645857945133211),(1398,9445818464107210014801),(1399,98961751318580),(1400,32644834507279762436161544),(1401,36876296205328605363290134),(1402,34156139369260888378179616),(1403,1153058410180960425),(1404,13503521126143398363185),(1405,13614260143428863828028),(1406,186926976639044),(1407,810727104274112564),(1408,9187586568372283572449),(1409,3547447),(1410,3837359660480604962848),(1411,4169419077552741859360),(1412,136349643374657),(1413,63475173286816934754680979),(1415,761192458859872272),(1417,1121530463808970977),(1418,13134550210374361849892),(1419,4612235516961259929620),(1420,940942028867007175288410374204),(1421,12101532543345400348740),(1422,12101573074642400837702),(1423,9150301217023463555192),(1424,12886278169),(1425,3121509),(1426,21542969404),(1427,7121298999746992791697),(1428,12886376473),(1429,1376377),(1430,105564391079961),(1431,1139547611433074881),(1432,436896998114246688),(1433,107606942200102011332231188),(1434,549492487161888800),(1436,12885590041),(1437,86867928932436),(1438,74959230527719588487643165),(1439,3579060208551909138461),(1441,68725315698719),(1442,1044931881915940873),(1443,3579060210201176481821),(1445,1878069772278440037),(1446,117660630450262),(1447,20771479616327491572077834781940203566),(1448,4612068869479717904409),(1449,616568192026378310131313221654),(1450,36557684859612731954942076035150356628),(1451,138551351017525),(1452,9482761497890326970421),(1453,228704928907344),(1455,1711436586065731685),(1456,2535581006341135234069834351542292),(1458,6235720156976914792583),(1460,15975024496765919461384),(1468,117661570228361),(1470,1544791851490902024),(1472,4612194981816907989030),(1473,463918596079403028),(1474,210015110225951),(1475,1121520015158804504),(1477,8892371081156141301896),(1478,13171484235866900856880),(1481,3800484194429417726034),(1482,16644472873),(1483,12581165904211053658180),(1486,1121522766152777752),(1487,9076870067985174544455),(1488,1134993975838171159),(1489,9076843046387410083975),(1491,98966247473193),(1492,9445602264932722991264),(1494,9445818439364506919072),(1497,15033098265),(1499,75564874335441879278280861),(1500,25233924199),(1501,103366240018453),(1502,1035914782559625239),(1504,138546787295301),(1507,186926976639058),(1508,869298093987987519),(1510,68725987008597),(1512,968373436358566035),(1513,563003286044000288),(1514,53332421361696),(1515,193520556793888),(1516,3579091735398031032340),(1517,9445872510600199241915),(1518,210014103674911),(1520,981897982156210240),(1525,107599010140684363347304516),(1528,1711436585461653564),(1529,186922815889476),(1531,208915598368797),(1532,208915598811237),(1535,307042983687519092713074475052),(1536,1139542110049312935),(1537,869298644079050780),(1538,13134568226422474448964),(1539,1540282755446358035),(1541,12101532540045589946385),(1543,193520556310559),(1545,15385052987366054699085),(1546,1603340298196131908),(1547,210014103388219),(1549,2271899778577775274351287710793772),(1550,15053047628335000698926),(1551,981902380337037398),(1552,31435650401713008196976648),(1553,186923084324932),(1554,9335169515514481582200),(1555,14056905430107817787460),(1558,1134993975838253151),(1560,75264524642103917297320087),(1562,563003286043983904),(1563,563003283762053151),(1564,14942340134597927993410),(1565,14610298741271156064322),(1566,1878059875465732164),(1567,31435650401706408711168008),(1568,134153036538019),(1569,79171347447889),(1571,9445602263833278390417),(1572,14462706768234515324934),(1573,609136625549340423124380074134),(1574,1873550777608962080),(1575,126037194979186909125451844),(1576,126035128889807458127224900),(1577,869294244891959444),(1578,15385071003414905503812),(1579,9445602259978812637200),(1580,9445818439364976574609),(1582,208915598770267),(1583,194069507112980),(1585,3579091735399373209620),(1586,968389929234120836),(1587,549499634189058080),(1588,272378244514564324466885181462),(1589,963857187447447575),(1590,1153060609539883240),(1591,13134644787616005505101),(1594,1878069770868924493),(1597,7674638256168252850309),(1600,23690420328),(1601,1585320401456857105),(1603,1139546507558756505),(1604,1585320401457127453),(1606,4612194984565888835664),(1607,4612194982366798454864),(1609,36876406948852789460844624),(1610,1724945734069534770),(1613,15975623494759893843988),(1617,27918278760),(1620,544997683829129248),(1621,68725785477180),(1622,563001634629001245),(1623,25233924209),(1625,34156139369260887371415569),(1626,1720437186975481918),(1627,34156213156237183216386080),(1628,544992736026804256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2012454c1f70469 0x28dc3ee85af17f2 0x2b425183dd0972 0x9c32a85a914fa) (w 0x149405688a30192 0x16a453e86b91626 0x201601384b30caa 0x20a4451c31f11e1)) (q (w 0x16a453e86b9100a 0x2b401386550966 0x20162d58b008967 0x2b425f84b309bd) (w 0x103c2f48aec8967 0x17fa461c3ed0896 0xfb409a45ff8696 0x264c2ff883512d6))) (q (q (w 0x128c1ee84b90eae 0xc0406482cf0cb2 0x12cc05686550c8a 0x5644ab45ff804e) (w 0x17fc06488291347 0x12cc32286590602 0x12ce05680270caa 0x259a2ffc5df1055)) (q (w 0x17fc07c80791316 0x1ae44c585ae939b 0x27342d7c5a914fa 0x273605680270caa) (w 0x25ac2d4868b14f9 0x20d407c80790d17 0x2b40138655139a 0x273629284b303be)))) (q (q (q (w 0x212c0d881391145 0x2a1c43680c901a6 0x29f435c88a2939f 0x273c0ac8a1712ae) (w 0x5664b088290caa 0x9c32a8805139a 0x201625981d7015a 0xdd44e6c31f11e5)) (q (w 0x32406989b7109a 0x1a840608312939f 0x175420d86ef0e1e 0x15641f485150bae) (w 0x1e445668135130e 0x18bc58189931356 0x28c43b087570eba 0x1e433789cf0972))) (q (q (w 0xc25185ff01f2 0x3061ee865903be 0x20d44b580f900f1 0x83432c81df0182) (w 0x9c40284b3015a 0x75c056802702b2 0x2b425f84df0966 0xddc0dd82288183)) (q (w 0x1ecc437831f11e6 0x141c1c1884c82b3 0x562259c0c901a6 0x12e43ab89ab1326) (w 0xf74251882b0966 0x56632a86ab15ee 0x20c41f684a30a39 0x32418086450bb2))))) (q (q (q (q (w 0x176a259c1590caa 0x10d430586cd0f42 0x104c20780fb0042 0x1a3456686e10896) (w 0x1d7412e89931496 0x12cc25c81190eae 0x1a0425185df03be 0x5641f6854507ba)) (q (w 0x12ce0018027015a 0x12cc28ec0f90735 0x137c056802702b2 0x56606080ad097e) (w 0x34c425854d0df1 0x268a259c6550192 0x12cc32a86ab15ee 0x3040ac882909be))) (q (q (w 0x9e0568027097e 0x19dc16b8c95182d 0x30041468232815b 0xbe417d800112b6) (w 0xb740f682508183 0xdb40acc2ff05f6 0x123615e848c86db 0x1954356830d086d)) (q (w 0x17bc0fd8562861b 0x176e2e78b4e8a9b 0x235a2efc31f11dd 0x2f3400e88e309b6) (w 0x236a2ffc0271036 0x16ac2d488e10202 0xda45a8883e8203 0x18c438a83c10696)))) (q (q (q (w 0x233435c81bb0576 0x22042518239063e 0xf1a317ca8710be 0x1c3e0dd894104d2) (w 0x984233800903e9 0x233435c870f043e 0x77c03c88db063e 0x236444084bf0c5e)) (q (w 0x217c31c863501f2 0x2df43704261950e 0x2b923d0c8db0fc2 0x88c439480595b6) (w 0x1e844028ba308ce 0x13c18f88cd0d72 0x12fc543885f04c2 0x17fc07c81011102))) (q (q (w 0x7447188d915de 0x18e431a84a3004e 0x1bc40ef88a88447 0x235a130c4a300f2) (w 0x16ba111c0270446 0x9840ef88db1626 0x3e408081130c5e 0x128c00e88e311ca)) (q (w 0x1ae45944101804e 0x40402787a115ee 0x17fc07c88d70446 0x238c47288d915de) (w 0x2f342518027003a 0x12d2080c02711ca 0x1f4411b4223972e 0x28dc31387228b5f)))))) (q (q (q (q (q (w 0x17fe2e484b50446 0x182c11a85ab11c1 0x15440ef81f7009e 0x21c437887a1081e) (w 0x2364577854500f2 0x236c00e88e30946 0x1da44c7868d0fc2 0x206c07c81350eca)) (q (w 0x1aac57b87e109b6 0x238c08086530946 0x2e4a317c01d004e 0x227c47046f18946) (w 0x1bc446d86590bb2 0x238c08084a30a1a 0x236431788d7003a 0x1ddc10e4101804e))) (q (q (w 0xdf4466462f9326 0x122c0f14723907e 0x1e86163897883c7 0x151446185c70445) (w 0x1a343ab8a4b07ba 0x1f462518ad10eba 0x128c140874510ed 0x1d1615a86228503)) (q (w 0x25845e0829104c1 0x1b843b4868d07da 0xf7411142618946 0x6ec1ac886e8523) (w 0x23cc44e80f91532 0x26da1acc82b12ae 0x1d41bb8a0b024a 0x2e4c4ae48058bb2)))) (q (q (q (w 0x2bdc251880512ce 0xa3c3a848058caa 0xfc3a84871878a 0xc5408048a984a2) (w 0x172425180329347 0x273e06481188067 0x59a4f2c3191061 0x22ac0a9853b0a6e)) (q (w 0xfbc55641538362 0x35c0a9883282cf 0x1d543cb41b18192 0x27d639f8b1c8eab) (w 0x16ca4ffc1a71965 0x276c4bf4117822e 0x82a4edc4a307ba 0xd1c4244a17850e))) (q (q (w 0x48437786a0945b 0x14543e986fb0fd6 0x3dc3b285e30a2e 0x17ac37084ef07da) (w 0x5a207bc66f0946 0x257a090cb5502f6 0x14ec090834b0066 0x4041a3885501ce)) (q (w 0x1aec4bc81c91156 0x2a1c43b8b1f0cde 0xce00e8953003a 0x26ac2b383110d41) (w 0x60c25c87571496 0x3dc28b851501f6 0x128c2f584ef07da 0xee402040e78cde))))) (q (q (q (q (w 0xf745b040418576 0x10411881df12be 0x14dc0738969040a 0x384515803500ca) (w 0x215433381b102a6 0x2a1c43b8033068e 0x1aec0e489790cde 0x128c455895311f6)) (q (w 0xce001801d0202 0x252425183dd0bfd 0x136c47786b712a2 0x272019c9a30066) (w 0x20ca020c5eb07da 0x74080809d8632 0xb9459440e18066 0x2ca440e40e7903a))) (q (q (w 0x40417280e10d72 0x209a070c0331346 0x40407080f78632 0x270c4be40338066) (w 0xce4d1801d0066 0xca070c34b1791 0xbac08041218b82 0x54e01989a311fa)) (q (w 0x19bc43d860b162d 0x26ac3bc85290946 0x6c625b875713c6 0xc4608082eb0065) (w 0x116a0d8c4a30361 0x13bc1f6897f0c4e 0x12e62f5850d08b7 0x1de44f180710969)))) (q (q (q (w 0x2b3407d83e90a52 0x12e431789870986 0x143400184a30906 0xc444bd80fb85aa) (w 0x54c35b80330202 0x14340d840338242 0x68c24485328243 0x744d188fa82a7)) (q (w 0x29bc4d68a5a8363 0x2154439809e8623 0x14de33788ab068e 0x2034529848513ed) (w 0x62c0df81c710aa 0x21541b4824e8a77 0x14dc1a388770c62 0x724455866f150e))) (q (q (w 0xcc4be81b11066 0x25f4228801d0202 0x6c60808319003a 0x4021a3c31511f5) (w 0x6c426d8b29027e 0x8ba09fc10105ca 0x8be08c8af1009e 0x23ba228c5ab1185)) (q (w 0x4fe09f89a3179a 0x4fe09f8b570201 0x93c29bc1d110e5 0x18be5ce894a8bff) (w 0x2b5c40883610975 0xda45db44bb85ca 0x21cc15d86310e2a 0x19bc25d8a871026))))))) (q (q (q (q (q (q (w 0x18f431b83dd0946 0x2bdc26d82d5102e 0x12ee14b88de86d3 0x18ec43589d30bfd) (w 0xda44138895150e 0x128c29143698c5e 0x16ac3e8452387da 0x136c16a85230bff)) (q (w 0xf74117452386d2 0x17242ff8950845f 0x148c41380fd045e 0x128c1f6839b01e2) (w 0xcc08083690a8a 0xf1a117c1b1027e 0x8ba1b4c1bf120a 0x1d1c3b3422f979a))) (q (q (w 0x12ee11f84ba8a47 0x17fe0eb81d90465 0x8be0808319045d 0x20a2233c65908cd) (w 0x199e4a4863b89b6 0x8bc0d8810105d6 0xbae18c8100845f 0x8be0808319045d)) (q (w 0x13c0788a511741 0x276c1e882610192 0x148a130c3dd0946 0x1c5435382710c4e) (w 0x6d412783c50712 0x26ac34687911742 0x294c3ab875d0d3a 0x17f41b4885701b6)))) (q (q (q (w 0x2bdc31c80010bd2 0x16ac163826112d6 0x255428688af0946 0x25ec4b083dd09b6) (w 0x20d426d895501f6 0x6c409f80330202 0xce0808319045e 0xcc08086b3068d)) (q (w 0x12fc55e801d12a6 0x86010841281f7 0x94209fc4890c29 0x21da0d8c2bd0566) (w 0x23ec0e485470a32 0x268c117c8331156 0x143400e803312a6 0xdf4163827284c3))) (q (q (w 0x36c42a8a6b09f2 0x278c2e281c90192 0x268c47d89870eca 0x3ec01981010946) (w 0x744a982611066 0x151c07e887684e7 0x9cc4d188fb0392 0x20cc455803312a6)) (q (w 0x13c443b4273803a 0xb1c127880d12f2 0x6fc535837d058a 0x278c3bb8a5310aa) (w 0x128c4c387651326 0x4044d188fb1156 0x7441980fb0066 0x2a22130c27304c2))))) (q (q (q (q (w 0xdec1b582738e2a 0x21dc159c1b5049e 0x9844d188fb01fa 0x20cc07d88ab0066) (w 0x3ee00e895f003a 0x3ea130c1010652 0x270a07dc1010632 0x3ec3408101062a)) (q (w 0xca628682bd8066 0x1ddc354821d11f1 0x261c18a82bd1326 0xcc35681010652) (w 0x7343bb432981f6 0x13c10e85030262 0x1fec50184890256 0x32406d872b1082))) (q (q (w 0xb5400182bd0946 0x207407f80f10202 0x268c43086a911f2 0xcc356832901fa) (w 0x1f1c25b41cd81f6 0x268c47c81cd0946 0xcc07d86a90d5a 0xce0808319057a)) (q (w 0x73657b84db1295 0x114215ec5eb08b5 0xca639f87970b8e 0xb1c1ca857912b9) (w 0x212c1598a6b10da 0x13d21a3c89911e2 0x288c1a343d189f6 0x128c5a38a830eca)))) (q (q (q (w 0x11461f681010066 0xb1c40384f112cd 0x294c4268a6b058a 0x1d944c989e30eee) (w 0x2ef4437850f098a 0x1144479889d0566 0xcc57b81010946 0x149425f84df0ca6)) (q (w 0x1a3c194811888a3 0x128c2a283dd1446 0x116e07e8b828653 0xb9456b83291051) (w 0xcc57b882b0202 0x19ec31843298ca6 0xdf40e281cf078e 0x209c19481cf8ca6))) (q (q (w 0xcc2288817103a 0x36c22d886a8653 0x136c44a88490566 0x23ba22dc1010066) (w 0xca422d84f189b6 0x1b6c309445b88a2 0x17ac34987690b8e 0x254433d89b5090e)) (q (w 0x73c318886b1006 0xdf41f686530566 0x29ac16382c5053a 0x13d626d8894839f) (w 0x114422d84f1039e 0xcc0e683290066 0x73e19484510ca6 0x21cc05ac0b50781)))))) (q (q (q (q (q (w 0x2d41e34329835e 0xc640e740b58376 0xc5c00541cf8202 0x259222dc1cf08a3) (w 0x14d429444f18512 0x148e02d87428a07 0x255a088c4850221 0x14f426f45358b4a)) (q (w 0x206c1cf84e10a8f 0x128c44f4613902e 0x235c46c88e10d1f 0xbec53b87628d3b) (w 0x1a76329869d09c2 0x236c283c3dd0a0d 0x84229ac5a50a6a 0x1da44c7868d0f36))) (q (q (w 0x2bbc54185450eca 0x128c45888d711b2 0x7e445f421187da 0x6d4283886d06ae) (w 0x2b3c3b1890105a6 0x1a7429a83ed0422 0x136c329866b0946 0x236c2d288e085a7)) (q (w 0x235c46c82110d1e 0xb4c34ec3770a6b 0xb4e329866b09b6 0x236c46c8aef0dd5) (w 0x19644db86fb9162 0x136c108474385a6 0x19643a1837711b6 0x84625f861305a6)))) (q (q (q (w 0xddc480853d10fd 0xf043e0871485a7 0xb4c26f442d885a 0xb4e40d8817097e) (w 0x19ac32989090a69 0x136c092869d0ca6 0x1bea29ac6530cd6 0x184e29a86591072)) (q (w 0x22c446d81f90c0d 0x14d432c861306ee 0x73c10880c905a6 0x1a3c478421188b6) (w 0x23bc03a82d391f2 0x84440e88cd09b6 0x1aa4169421188b6 0x84610889c10d5a))) (q (q (w 0x73c169c3230015 0xf2c0c141cf8422 0x4661ee81188307 0x256428383dd139d) (w 0x8462dd85b70946 0x3054173842f0f15 0x128c4ac83dd0232 0x4660e785bb0b6e)) (q (w 0x23741bb86ad0421 0x4660e788f50232 0x73e08c857d165d 0x84608c857d18d9) (w 0x23e408c859511e1 0x162447942e78d52 0x73c1738210885f 0x8460898ab0839f))))) (q (q (q (q (w 0x23041598bbd042d 0x20ac44e850d0b36 0x1c5210bc6ad0cb2 0xb9e34983bf0bc2) (w 0x73c08c8583042d 0x85c2c1862e842f 0x85e0e786590232 0x236222dc65912ad)) (q (w 0xfb42868805168e 0x2ac425183470b12 0x46422d8591117e 0x199c10b86ad039e) (w 0xc6446d4217842e 0x252c2cd88c106b2 0x73c32c81190422 0x282a108c2170226))) (q (q (w 0xddc18687d70a8e 0x4642c18210868f 0xd6618c82168423 0x2c356834711b1) (w 0x44c08c857d097e 0x85c108832306b2 0x160c4784211839e 0x84432c88f30232)) (q (w 0x1d44664119839e 0x3ec18b88c880eb 0x254a0e7c119003a 0x3a41cf4211808e) (w 0x1c5459e4217837e 0x22ac1e083c70f82 0x6d443b434786ee 0x85c42a83470a4e)))) (q (q (q (w 0x128c0e788e31156 0x73e00e81191066 0x3f424289e7130d 0x6d40e38877101a) (w 0x143425183470316 0x85e455821710aa 0x3ec46481cf0421 0x13720e7c119003a)) (q (w 0x12fc0e782118d66 0x6244a941cf8232 0x278c2448c4c868f 0x166c4af43598a1e) (w 0x1db222dc8c9073f 0x261c06d88831936 0x3f442a834b129e 0xb1c43b8a6b078e))) (q (q (w 0xb5422d82b3045e 0x20cc0e488ab0afa 0x16544af422f8232 0x8bc283c97908b7) (w 0x84408c85c112a6 0x8460e78119097e 0x2324263821712a5 0x25e435888ab073e)) (q (w 0x20cc10888e308b6 0x8da108c1cf0232 0x12d210bca430c62 0x2dc4f18bd50852) (w 0x14b45988c630ef2 0xe24251850d13aa 0x282c1df89490316 0x17fc46c8829098e)))))))) (q (q (q (q (q (q (q (w 0xc6c38c8003058e 0x168c2cb88bf0afa 0x20a454683fe816f 0x17f431189c508ba) (w 0xfc16385ff129e 0x2382117c36b06f6 0xddc25f822f0636 0x8bc18d88da845f)) (q (w 0x165c45f80b706ee 0x73c2be85a30b3a 0x1ac438c40b78422 0x2de0e78211016e) (w 0x25c400e859712b1 0x14ea05bc119016e 0x128c0e489530a1a 0xf1c2c487a0839f))) (q (q (w 0x73c18b88c901f6 0x4644198971016e 0x16441ee86ea839f 0x257a117c95f0423) (w 0x2324080839f8b06 0x25c405b81cf045e 0x2d1c1a341cf8232 0x8be471820d07da)) (q (w 0x8bc464839f01f5 0x73c1be837710aa 0x73e08c8971016e 0x25e44a985890971) (w 0x128c0e786b10d66 0x720e7c0b70232 0x2dc0e7822f8b1a 0x73e3b58576816f)))) (q (q (q (w 0x2da1a3c319016d 0x179434c439f8646 0x10a616385fe87ff 0xc9c08c834711c5) (w 0xe7c4648381016e 0x2de05b83270232 0x741a3c59711e1 0x2dc08c88fb0703)) (q (w 0x187208cc31d016f 0x2a1cfc293050e 0x2e3401641198232 0x116e13b8a08805b) (w 0x243225cc5950de9 0x15fc1954527879e 0x14d632e8c4a8657 0xdb203ec1c100f9))) (q (q (w 0x75c38741c1959e 0x148e2d0852286db 0x207a0accc4102b1 0x6d412740118022) (w 0x14ee2db85da849f 0x2e2176c5b705d9 0x162427740b98cde 0xaf62c482bc89df)) (q (w 0x78a056c3910159 0x15fc01641e38d5e 0xd36213834c805b 0x281a038c3cb00e1) (w 0x112a1e5c6570706 0xddc114444b8b06 0x1f627c807c8453 0x42246c1ad0919))))) (q (q (q (q (w 0x6bc09c4011884e 0x11860df84608273 0x3021a6c0e90699 0x164c19e40c18b52) (w 0x151e2db88b2867b 0x212a17ac65905e9 0x176e2518949167e 0x17864ae869512a1)) (q (w 0x17962d0859112cd 0x268a303c315016d 0x16544d14613982a 0x236c17a88e08c5f) (w 0x160c2ca83150d1f 0x1d743c88613016e 0x2dc25183dd0b8a 0x2dc18a88d88d2b))) (q (q (w 0xbcc3b846958d2a 0x1a5634a811885e7 0x143454184090a51 0x1d5c4c989e30ef2) (w 0x254234ec4a30b8a 0x165434e894b05ea 0x1d743c886130b06 0x2dc25183dd0b8a)) (q (w 0x38c09382f28d3b 0x19641f980c101d6 0x242c44c895912ae 0x257464385d885e7) (w 0xbcc1f685890bb6 0x25244ac89a309be 0xfce05b84bf0d3a 0x184c05b858303fd)))) (q (q (q (w 0xf742e2875d0f22 0x20a22edc0b70946 0x2bdc2ed8613863e 0x1a541f986ab09b6) (w 0xfce32980b70232 0x74e34981d3078d 0x223a2edca4b0e01 0x181c471451b8a36)) (q (w 0x28aa34ec3f30d2b 0x2604503815913e6 0xfcc04a46eb8706 0xd343a281588deb) (w 0x1f3c24581e30bf6 0x50c27b84f30a36 0x3f44b48877036e 0xf742c1828101e2))) (q (q (w 0x22ac34086af12be 0x2dc130857d0cae 0x984283814392e2 0x1bd418f81891066) (w 0x1a7405b83f312e2 0x6840d28810836f 0x98618e800a83c7 0xa0640b80d31075)) (q (w 0xfb43bc8a2312ad 0xd3625189e90a5a 0xdbe32b836f11d1 0x206a1f9c4b31051) (w 0x160c46c44b3863e 0x13de304868f09e7 0x238428dc59511b1 0x181c46e810109ee)))))) (q (q (q (q (q (w 0x6841a644f78232 0x17ee2c18100869b 0xd34427884d1096 0x17ec4a4434d8a1a) (w 0x321c1a6894d039a 0x194c35482f502e6 0x321c267417385ca 0xe8c2f089670936)) (q (w 0x73605b84bf02e6 0x213c32c84cf0181 0x1654399802712c6 0xb9425182f3039a) (w 0x6dc0648653159e 0x13dc05b8aaf097e 0x17ec4ae40278232 0x128c013857912da))) (q (q (w 0x2abc0b9838d05ca 0x9e08c84f7016e 0x25444a485950201 0xb940b98027129a) (w 0x2abc05b811909ee 0xfb41ee83a4804f 0x25b44b189590906 0x268c2db85bb129a)) (q (w 0x9c2be85a90b56 0x2132013c0b70232 0x20b2060c82b01a6 0x160c03c89a301f2) (w 0xc040ef80c107e6 0x2a7c31f86450df2 0x2dc0db80c909b6 0x13dc01386ab15ee)))) (q (q (q (w 0x1e5a060c6530232 0x256422583dd187a 0x15f44d185b912c6 0x9c3558af70182) (w 0x9e08c8653016e 0x9c58440c18d2a 0x73632b86ea82e7 0xbce15282a10dfd)) (q (w 0x7341e589810339 0x108442a419d8706 0x128c0b9895f033a 0x15f405b81b70192) (w 0x254c4b8811901f6 0x141c013860711c6 0x9c4b8811901f6 0x46403e8b0882e7))) (q (q (w 0x3040b980b7004e 0x4640a1817280fb 0x3040db807d0f56 0x46407d8507004e) (w 0x2da013c02712e2 0x189203ec0270642 0x3a40e040b795ba 0x256c5ed82508183)) (q (w 0x16344ab40fb8cae 0x2de44e241198b2e 0x50e12485fd0dbe 0x5ce45385931131) (w 0x2c20cec7210a61 0x6de047818708be 0x7361e084f1078d 0x8cc015826d03e9))))) (q (q (q (q (w 0xfce1448250869b 0x13aa210c6ad15ed 0x133e28a84a90cea 0x2ca2275c0690f51) (w 0x284c18c88e30842 0x22c2278c07d064e 0x13c627883190646 0x13c6278807d1045)) (q (w 0x105c20a83db02cd 0x1acc0e281cc82cf 0x6643fc41cd86fa 0x18542e988ac87b7) (w 0x1d34362847d0c2e 0x11f62558c06882b 0xfec2bd846f0099 0x12ae37f8c1c87f7))) (q (q (w 0x24d227bc31511dd 0x136c03e88d30636 0x15e6278807d1252 0xf141e3828f129d) (w 0x174e07e84c88b77 0x23da112c1f90449 0x29fc0c345e188f6 0x5fe04681b702fe)) (q (w 0x19240dbc1ed05f9 0xb1c22c82e70e2a 0x16440642e786ee 0x8fc12183a08bf7) (w 0x3f407c88128c0f 0x1a3e0fc89208c2f 0x166c0f283e10aa9 0x10be21788f883cb)))) (q (q (q (w 0x253a34ac2c9046d 0x66c415469d8572 0x11ec29946ab909a 0x14b41c483848d5f) (w 0xf3c26146c5877e 0x51439143cd879a 0x13bc31482bc828b 0xf3e6208880857b)) (q (w 0x245a261c0610255 0x12202bc05707c2 0x25fa024c3cd08fa 0x2342b643cd931a) (w 0x26ac1e644ef8366 0x112c4b143cd9326 0x16e4113456d8b72 0x1ac417342278b6e))) (q (q (w 0x18b4260856085cf 0x13c6278882a8983 0x1586479858111e1 0x212a2c0c31b0ff9) (w 0x285435146eb8b2e 0x1206240860e8deb 0x292c4d581e105d1 0xc8440e41e18bd6)) (q (w 0x1be61628b2685d3 0x1bee35486b111f5 0x143447982bd11f1 0x1c3e28682bc8e03) (w 0x2c19184511035 0x1c8e11e871a8e43 0x31423a1c70f1061 0x13f23a2c59507ba))))))) (q (q (q (q (q (q (w 0x59421d853909da 0x301221dc0b302da 0x14e61ee85c5145e 0x45a3a3c361158d) (w 0xb0a08bc39303f6 0x24544a081fb86ce 0x27c4be4767975a 0xa3c5d4409f804e)) (q (w 0x1db618d8a588ed7 0x23523d0c31f11d9 0x284a3e3c8d300fa 0x1ffa013c945004e) (w 0xf7460247d180b2 0x201603e888c8faf 0x1f424a48079122 0xc6c3de4495983e))) (q (q (w 0x20e61588230903f 0x213e26b83270f51 0x21fe28885f10d49 0x221a447c5891635) (w 0x2c244fc35b069e 0x83c2a948ad8396 0x1f943f3898f0f32 0x151446285eb0186)) (q (w 0xdec38a420f8b92 0x19ec1b5814086f7 0x90c12482d086d7 0xdcc1b382d88493) (w 0x23b2168c189016a 0x11fc09948b3803a 0x186e195861a8267 0x2fdc34386710a75)))) (q (q (q (w 0x71448283c08ce3 0x12a428a897e917f 0x230e03e89289183 0x16b2464c5ab147d) (w 0x23de1188235058e 0x201a480c5e70c3d 0x704440480789aa 0x91c064828101ae)) (q (w 0x195419642478226 0x9340eb81db0482 0x90403e856e8483 0x4c0ed86550602) (w 0x90626c889103ae 0x9043de83150ee9 0x5c00680131156 0xc843ba4241902e))) (q (q (w 0x5c009800d049b 0xfac20742418482 0x10e06780428503 0x22aa067c3dd0ee1) (w 0x1e1c40b831b09b2 0xcb60068013002e 0x10a444a870f114d 0x15be120881709b6)) (q (w 0xf741d2848309e9 0x1dc445385450b92 0xfb42b7857d0b56 0x205c009800d002e) (w 0xcb4228807d115e 0x223411788ab111a 0xb6c3b8432d865a 0x83e2c2820e874b))))) (q (q (q (q (w 0x223444082191131 0xf3a27ac32d115e 0x15be44083770cae 0x223426c8abb1121) (w 0x76c18080c9115e 0x19541e7834b03ae 0x22042b784f51156 0x76e40b8241065a)) (q (w 0xcb61d1831f0481 0x223427ac74516b5 0x4c00680170ee2 0x201640288af0906) (w 0x2262391c7230559 0x1de44cc8a750b92 0xf3c457834b0a52 0x120c44086550ade))) (q (q (w 0x27e4455832d110a 0x136440b43cf8632 0x1e1c4fc88ab079e 0x4c00b800d100a) (w 0x13d624184f4879f 0xab2402cc5f0a51 0xc9c515471f8e3e 0x24261c88c169133)) (q (w 0xb143df81a31469 0xc8c43e8247078e 0x222c41d81af06fa 0x194c35684d90f52) (w 0x22343b883dd110a 0x4c00b800d0f0e 0x17a45cf889c848f 0x1cfc4dd8c8d163a)))) (q (q (q (w 0x22bc3a285c90cde 0x216c3c3865b048e 0x7740ec85130a1a 0x16541e7832d0906) (w 0x4c00680170ee2 0x7c5564247911a 0x2b4456c84a70972 0x308c4c788a11112)) (q (w 0xf3c22687c513c6 0x2b2c20b8b1d006e 0x91c51586610f9a 0x5c3b883dd0b2a) (w 0x120c4468013001a 0xcb636d85dc848f 0x1d4a1e7c3930a75 0x15bc442444d8646))) (q (q (w 0xcbe199832f0973 0x2252199c2e50add 0x1e222eec247008e 0x40423380d70a72) (w 0x7740ec84bf0946 0x5c009800d1142 0x35c26a878681af 0x201c45785c90b2a)) (q (w 0x341238895111a 0x205a06bc0170026 0x177443e80d709b6 0x5c3b88247112a) (w 0x184206bc013001a 0x15fc2f5866f15f6 0xcbc51541dd8b92 0x4c1d1824101ae)))))) (q (q (q (q (q (w 0xb9425c800d002e 0x27bc3af8ad0848f 0x5cc2e48a750fb2 0x22bc304888d0ee2) (w 0x3406b8a2b048e 0x91e1a58013002e 0x223406480cf0979 0x19843e289e305f6)) (q (w 0x91c304817303ae 0x5c00680d71456 0x3a462940cf8026 0x5ce0eb88170482) (w 0x35c51580cf103d 0x33e0098017001a 0x196c06bc3211455 0x35e26a80d6848f))) (q (q (w 0x1364197c9f91455 0xf541e984d30a0a 0x10ac20f84251522 0x1fdc5338247019e) (w 0x35c54881a5032e 0x33c20f84250856 0x100c2a840d7897e 0x1e242d48570848f)) (q (w 0xf5c3528cb50bd2 0x28aa29cc0cf07a6 0x135c26c8a911952 0x107c18f87f701ae) (w 0x35e067842b084a 0x144c54845dd8a0a 0x10ac2698a6709ae 0xf5420f842507a6)))) (q (q (q (w 0x196c3e7475f897e 0x177406b875f0642 0x109420f831f0fee 0x2a4206bc0cf0856) (w 0x109426b84d9065e 0x1414067841f0856 0x12fc1ca8a66865f 0xf6417184bc8bbb)) (q (w 0x96438b8a971872 0x1b6c0da8a490c1e 0x21944f18acb13d6 0x17ac3e287cd0f96) (w 0x120c1c883950726 0x1dcc42e87890cc2 0x136432e8a911456 0x177419784d309ae))) (q (q (w 0xf4c1e4872f0c12 0x109406b8be107aa 0xb8e067841f0856 0x2262197c0590559) (w 0x177617187a90cb6 0x1812397c73507e9 0x1cd62bb85710526 0xb8c403c3190f51)) (q (w 0x22642d4844c9077 0x18241eb83d30e6a 0x109417187a90bba 0x135444c485b819e) (w 0x247243ec2e30f52 0x1dc43b9805907ba 0xc9c3e7866b0afa 0x25cc3df81a30912))))) (q (q (q (q (w 0x35c5f0839510ca 0x2a442ee82e30f52 0x10ac20f842510fa 0x262c3b845dd819e) (w 0x2f8435687810ee6 0x107c215842501ae 0x16246474885819e 0x1dc4450c4831113)) (q (w 0x35c5f086ad0f02 0x21f4548885b0f12 0x33c215841f084a 0xb8c3d488990bba) (w 0x19bc5a587c485c7 0x1dc442e86610bbb 0x195432b8a2b0f02 0xb8e42d860905c6))) (q (q (w 0xb8e171883b0f79 0x1ddc4d585390899 0x1ea432d82e30a52 0x1354548848309b2) (w 0x33c215841f084a 0xddc1b3867e889b 0xd0c44283c08a73 0x109406b8be10cfe)) (q (w 0xd0e067841f0856 0x19fe1e08923078d 0x6bc1a186ad0cf6 0x1d8c17e80ef03be) (w 0xf541eb86510a72 0x35c5f086550cb6 0x33c20f842b084a 0x13fc0d781d28687)))) (q (q (q (w 0x195430486ad086e 0x5ec132816a83a7 0x6bc43983c10e2a 0x1e24444877082d7) (w 0xf4c1eb86090e6a 0x5ee3c080cf084a 0x1640698b690f05 0x1efc00d81a302a6)) (q (w 0x5ec334897302d6 0x1dcc07881d309fa 0x107c2128a910906 0xe920a9c0cf0856) (w 0xdd43c0801b0336 0x19240a9834b06ee 0x1ea418c87bd0686 0x144c269875f10ca))) (q (q (w 0x1354548844d0a0a 0x2f841ea83d30cb6 0x107c215842501ae 0x15f43c64153819e) (w 0x1e2432e873502d7 0x1a1c3e989ab076a 0x10941e983d70c12 0x28ac33782e3019e)) (q (w 0xd2c1bb878102a6 0x10ac21280d717c2 0x13a20bdc0cf083e 0x2d7c27441d38b26) (w 0x33c20f84250856 0x74c33087c51332 0x10ac21287810cde 0x54c51580cf083e))))))))) (q (q (q (q (q (q (q (q (w 0x54c4278a2a83a7 0x1dc417683de84cb 0x19843e2898f0ee6 0x17cc32e85710afa) (w 0x189c33b87890bd2 0xf5c3518cb50d4a 0x293c43f83d30792 0x2a440a98a2b05c6)) (q (w 0x10ac20f842504ca 0x6dc1ff42e3819e 0x118431f864509fe 0xc943fb87530ebe) (w 0x14142898865064e 0x35c5f0860905c6 0x195c0bd81531456 0x10941328a9103a6))) (q (q (w 0x5ee067842b083e 0x19743c485870cc1 0x1f9c52281531456 0x1cd43c441d382f6) (w 0xf5c304857d0b0e 0x1984067842507a6 0x29140a98a2b03a6 0x28ac40f817b0fce)) (q (w 0x46c299415382a6 0x1d1439f8779122e 0x46e1ee85950906 0x1094215859509d1) (w 0x13a20bdc0cf083e 0x128c14541d38b92 0x12543c081d30ee2 0x10940a98c1f0ee6)))) (q (q (q (w 0x996067842b083e 0xf7413286270445 0x128c0bd81d30ee2 0x54c24a8781183e) (w 0x33c212841f0856 0x1d144fa41538ee6 0x189c148417b8906 0x88e34181d38c52)) (q (w 0x99607180eb0f0d 0x1e1a148c0e90871 0x149a171c06700c2 0x214425a434387e2) (w 0x2aa1d2c9e3131e 0x1c521e4c0b308c6 0x24c416283c504d2 0x74419443d38372))) (q (q (w 0x2a743c941d190e6 0x51e276814687ab 0x170a1efc19f0dd1 0x224540817f050e) (w 0xa1e61c871682ff 0x58a1ffc50d1869 0x1a120eec1dd042a 0xf141a583890d96)) (q (w 0x17240ee829d078e 0xa6404c41dd8cde 0x74e0e9828a8133 0x1c3210ac10111a5) (w 0x189c62a432b8656 0x172430789bb0f5e 0x109618e88cc883f 0x1f5a215c29704a1))))) (q (q (q (q (w 0xf562bf848307aa 0x10de47284bf0f8d 0x235418f84d91035 0xf6425a4439886e) (w 0x269460b86291412 0x1de43bb89e31356 0x32dc29982a50542 0x142888bd50b12)) (q (w 0xf52150c4830bd6 0x144c0c988151352 0x20fc0a2832910be 0x2bbc47084831116) (w 0x13642ec881b11b2 0x234c21c88cd0d5a 0x196c50888e51102 0x2332152c43711aa))) (q (q (w 0x23942108329863e 0xa9446d84d91036 0xa96508843711aa 0x10dc46a84d9174d) (w 0x3162152c2a51162 0x135446b43d58386 0xa9647287c7054a 0x237446984f30201)) (q (w 0x62426a88d511b6 0x188c138842a886f 0x104a138c3390c4a 0x85446a442b87e2) (w 0x271a10ac8dd09aa 0x1f64525878f048e 0x2652123c5450fa6 0xf6a21cc1c510e2)))) (q (q (q (w 0x102c138811d092e 0x6ec05a8135078a 0x1d5c42f86f71326 0x2d4c52a85190ec2) (w 0x3e421c883f15b6 0x10dc58986590c72 0x146c25188e1058e 0x85446a88d30afa)) (q (w 0x136c35c881b09aa 0x54205ac8810312 0xf141a583890daa 0x5463378135878e) (w 0x278c2e38779016d 0xf7433784b50516 0x6e457f888a816f 0x144c26c885f1036))) (q (q (w 0x2dc2518c6711aa 0xf742f481510316 0x18e446c800111a6 0x16ac163866f15ee) (w 0x1f5a05bc2a50d6e 0x11cc3c886250b8e 0x24440cd80f30eba 0x40446a84d91036)) (q (w 0x2364469858307ba 0x234a10ac5ab11ba 0x85446d43db979a 0xb1c05a88d7016e) (w 0x1f842e940b78d6e 0x196c3f388d5150a 0xa9457b866b132e 0x4bc38242158a26)))))) (q (q (q (q (q (w 0x136440d819301e6 0x144c2c186f111aa 0x1c12079c2a507ba 0x42f481510316) (w 0x234c1ee80f311b6 0x144c10a863911b2 0x2dc41f887310be 0x220435b85ab058e)) (q (w 0x2de15280b511ae 0x206c250810909a5 0x5ec08d828b07ce 0x19bc46988d90b92) (w 0x141405b88e1054a 0x235432d851310be 0x238c05a88d70a1a 0xa9427a88d881e7))) (q (q (w 0x2dc47080f311a6 0x2de47180b511ae 0x2352079c3db0549 0x235c39080f309b2) (w 0x18e400040b5816a 0x3ce32c85a50cd6 0x2d647180b70169 0xd9205bcaa30a51)) (q (w 0x237a08dc3910726 0x24141bc812f8bfa 0x245415c890482a3 0x8563168c2682f7) (w 0x262063c2e1018d 0x144c512409988de 0x46e1c6811a86f3 0x17a194c0b50651)))) (q (q (q (w 0x1224538440b8d82 0x10e60c88c0e886f 0x113628981930a61 0x118628884750a51) (w 0x1a0430488cf17fe 0x1c2c19281ea88c7 0x103c01180370d9a 0x304c25384bd082e)) (q (w 0x154412e84630152 0x2b2c4c788cf162a 0x278c61187cd13d6 0x238c2cb86610f8a) (w 0x103a054c681054a 0x144423a869f08a6 0x2a43168ad088a7 0x19843e289e315de))) (q (q (w 0xa9447188d90b2e 0xdc1fa40a98d02 0x27b2207c40f082e 0x26644d58683135e) (w 0x1e343e287c3066a 0x118e33786611392 0x2b62237c5131391 0x20f43a6449593c6)) (q (w 0x13a628685f512fe 0x602276c513157d 0x224246809115d6 0x1d1a048c1ad021e) (w 0x266458c448d8cde 0x172408f44f3931e 0x47e4c789e307ba 0x98e19c826307e5))))) (q (q (q (q (w 0x6b44b783970495 0xfce0d0899c8497 0x50c20e845d1201 0x13a222ec2b50e4e) (w 0x13241f084a90076 0x1e64637855512fe 0x1f943f3898f150a 0x198c1f685450a1a)) (q (w 0xf84010403b8b06 0x31bc01c84a909d2 0x24844bf844b0992 0x14341f6803b0b06) (w 0x2a2c54287e5131e 0x15b42a287e70f32 0x1f9c3cc80030ab6 0xe603686948043))) (q (q (w 0x119c00480650b5d 0x196453e8a9f0c72 0x1e1201dc5a909b2 0x33c453415382a6) (w 0x3940768152819f 0x208c03e88248897 0x22e403e88ba88cf 0x24d403e894489d3)) (q (w 0x146e252874a89fb 0x10b219ac3351341 0x10b60dd83770d66 0x19f453487410ee5) (w 0x5bc0d580e91302 0x130e08384c28a73 0x15b64c1828313d9 0x1082013c653004d)))) (q (q (q (w 0x10a406744218ca6 0x15c619988b48853 0x6da199c333098d 0x6d433e41b786e6) (w 0xdae1cb836a898f 0x16ea01cc5ab0071 0x13e40e6439783b2 0xf4e0eb83d2839b)) (q (w 0xcd2138c26304e1 0x16e425543358b6e 0x7862c481e08957 0x1d9a02bc59b00ad) (w 0xf741d244f98d76 0x1062c48040874b 0x91a0a1c23f0285 0x168420a42478b06))) (q (q (w 0x742cb8828882b 0xc841c045af864e 0x50c1a285808703 0xf141e382710916) (w 0x46438c86bb058e 0x6242be84290392 0x7425f85af0702 0xe0635b8a9e8287)) (q (w 0xe54002448b8b56 0x1f449545818a26 0x2a1426245af9276 0x2a3c63387e7022a) (w 0x37a08ac50d0bd6 0x278c25a8025062a 0x14b463189d50ef2 0x11ec45240258946))))))) (q (q (q (q (q (q (w 0x27ac2fc87a50e26 0x26ac2b6887b0fba 0x37e254850d0fa6 0x23b212ac2550aa5) (w 0x12a647d88eb0286 0xa0c305844f0955 0x27244f68529133e 0x1f45438954889f)) (q (w 0x12ae08989dd0392 0x180a262c8430c3d 0xfe40c38471052e 0xa0c2b343f9821e) (w 0x50c4a3427f84fe 0x1712141c4d7126e 0x136c41a44718946 0x165401945538d86))) (q (q (w 0x15b618c88348acf 0xbaa2dcc31f11f9 0x149434589750b12 0x136c41a85531196) (w 0x25822ddc947126e 0x25ac17585c38b06 0x20d42dd897b1626 0x232c4ba893709b6)) (q (w 0xbae26a89470aa6 0xbaa2a9cbc1082d 0x263c59942eb808e 0x292c4fe45bb93c6) (w 0x174e0d1880e8b8b 0x25f2301c32111f9 0x72305c2eb0286 0x232a311c97d1042)))) (q (q (q (w 0x10244524625864a 0x19f618e88fc8ca3 0x2452342c45111c9 0x14344aa468b8d6e) (w 0x17a453146958c16 0x26ac56183e7093e 0x169430589551326 0x19f234ac6950c46)) (q (w 0x26fc46584330d6e 0x25ac311865f0d0a 0x19f624185028867 0x2584219897b0946) (w 0x10ce30589550a1a 0x232c219821112c1 0x3a44ef88568423 0x10ce30589550192))) (q (q (w 0x21e4407835914a5 0x6fc0da81c710ae 0x182c4aa84a30316 0x1a16387896a86b3) (w 0x2554241850d0339 0x18e400085e90c16 0x25d401985a915ee 0x182c4aa82110c46)) (q (w 0x182c38789548d3f 0x9a45a281308d47 0xf141e38339007e 0x1a7c01d8bc1053a) (w 0x120c351896b0b52 0xcc4d188fd06b2 0x182c4aa84a312ea 0xd663118211106a))))) (q (q (q (q (w 0x12d234fc59512c1 0x278c4c98ac3080a 0x143429887790eee 0xd6430589550946) (w 0xd6630589550906 0x1c2352c62316b2 0x2b344bf847d07d2 0x278c4c984b51362)) (q (w 0x11cc29587790eee 0xb1c52f83c704e2 0x22bc4ba89a311fa 0x188c10885ab0946) (w 0x1c630589550a1a 0x1de44d884090a55 0x14343ab89e31326 0x10344f389b087d3))) (q (q (w 0x128c1f484b5080a 0xb5403883e98a1a 0x25ec352860b12aa 0x2e84057407186b2) (w 0x23f40df81b510ae 0x84441a89751346 0x182c4aa850d00e2 0x182c1f4895480e3)) (q (w 0x120c447407180e2 0x16a44bd896b1782 0x188c30589550b56 0x8744bd40af8422) (w 0x2bc11c83d30d6e 0x1a343bc806d058a 0x1d744f18879101e 0x294c0c8819f11fa)))) (q (q (q (w 0x20d403884a30342 0x182c4aa86230422 0xd6634f8032815f 0xda21e9c21112ea) (w 0xb1411b83d30ed6 0x93a1e9c211115e 0x25d41ac84058a6e 0xd664bd8211115e)) (q (w 0x654407806d07a5 0x8440c5835910f2 0xd664bd860b12aa 0xd6447e869f1345) (w 0x84441a897512f6 0x65401c880e86b3 0x10141b488790ed6 0xc5447e86b7058e))) (q (q (w 0x182c4aa88af06b2 0x62c3118211106a 0x1c6057885700e2 0x16a44bd86a312d5) (w 0x84431180710b56 0x170c4b540718632 0xa942458659015f 0x84403881010c46)) (q (w 0x1a7c4bd435992ea 0x844038810106b2 0x1a7c080435992ea 0x25ec4ba821100e2) (w 0x1ddc34a896a87a7 0x69c29882210b06 0x203c523830112c2 0x19e403680e305be)))))) (q (q (q (q (q (w 0x40418f838d106a 0x14341ac88fd12ea 0x284410882a507a6 0x182c4aa862300e2) (w 0xc7c21988348443 0x23f43118071054a 0x1b7c057440986b2 0x215c0d083e8815f)) (q (w 0x88420480af0382 0x4041ac88fd07a6 0x84403882a51422 0x25d430589550c46) (w 0x42c082878080e3 0x8860d984c2815f 0x13c0368a470aa5 0x14b21acc9371042))) (q (q (w 0x30b43018c030322 0xd64095810910f2 0x19843e68acb13d6 0x208449b8071128e) (w 0x6d4616852c87a7 0xbec1e986030316 0x251c26b89551902 0xf4e49b882100e2)) (q (w 0x62c0e38a470a01 0xd621f4c8210c06 0x20841f4812b0102 0x24dc0388947015e) (w 0x2552040c3d303de 0x3132040c0810506 0x13644be40af874a 0x1c44a380810507)))) (q (q (q (w 0x129c0c14081926e 0x12f42308183894a 0x1f344f189eb178e 0x25f441086610f8a) (w 0xd426b84d912aa 0x32407580e30f02 0x1c44a389750102 0x60c25b4081926e)) (q (w 0x2043124183897a 0x24dc03889470506 0x31bc1f285268103 0x118a141c59b0c5a) (w 0x133c296878d029a 0x14343e689eb148a 0x197c05a8424829b 0x317423c4359972a))) (q (q (w 0x175414543d38b92 0x206c32f832887cb 0x233426d84b28653 0x2cd205ac65f016a) (w 0xe3e1c781970a26 0xfa61118b230fad 0x22c2204c5d5133d 0xd7416d435986b2)) (q (w 0x2f3415242db8342 0x235446980b511ae 0x1de435740b589b2 0x2d605a8328854b) (w 0x2c12152cc750549 0x1a1a194c47507d6 0xcd63378a21066a 0x8ea1f5c5f30a75))))) (q (q (q (q (w 0x11d4298423b8906 0x109656c88d8881b 0x1b82219c63d0d31 0x1a0a231cbb914da) (w 0x241a21ac529086a 0x71c42f87f90a26 0x28c48b4479836a 0x217c0848aef097a)) (q (w 0x238424185290a26 0x2b2c3e289e311a6 0x19843e689eb08f2 0x238c19088cd0eda) (w 0x2392051c8d7016a 0x105a054c8d70152 0x13c3fc848515de 0x1094064812b0e56))) (q (q (w 0x2a44cb885f0212 0x2b2c4f584790146 0x1f0c3e689e31356 0x235c1ac86610f8a) (w 0xc84466876d11a6 0x238c3fe80b511c6 0xf6c47240a3816a 0x235c05188d50f8e)) (q (w 0x2a624185008147 0x135c469814311a9 0x28e05180b511c6 0x1db201ec03d0415) (w 0x28e05a88e30146 0x183c30a82590e45 0xd6623485be816b 0xf6e42980d31061)))) (q (q (q (w 0x1f041c487150de9 0x10961bb83c70782 0x42234c65f09b9 0x2ac21f849908be) (w 0x117e04480610162 0x11e616f80e30ec5 0x1e1c09580e908bd 0xedc1d9847905c6)) (q (w 0x22444b986b7036a 0x23a21d9c16f14ce 0x5fc1a280bf0df2 0x1954376886914ce) (w 0x250c24186ad0102 0x71c448877f0d6e 0x5fe03080091272 0x12ce05f82dd0ec5))) (q (q (w 0xcec21f84270931 0x48c0818c7b0156 0x14140c2818714ce 0xd141dc80b7011a) (w 0x1bb443484b30696 0x1adc4a184830cde 0x22443bf86ad0102 0x5fc1328939038e)) (q (w 0x2c421f80848157 0x98c14a8085916e 0x2120bfc34506e6 0x2f62042c23f056e) (w 0x249c1c480c9142a 0x3ac1d988690322 0x61607488471272 0x1ae41e382c50311)))))))) (q (q (q (q (q (q (w 0x3a4448817f030a 0x38c17181c701d6 0x1dfc35c80aa82ff 0x2ae44881c702fe) (w 0x5fe1bb86ad0781 0x1adc1e081fb0789 0x7ee47482c2830b 0x195c1bb84cd0452)) (q (w 0x195c0fd42638392 0x24ea0fdc2c706ee 0x26ac4c684b507ba 0x14b43bc877713c6) (w 0x6d450a818b0712 0xefc1318939078e 0x2244358837703f6 0x28545e94263924e))) (q (q (w 0x28f40c5838905c7 0x93c13180810746 0xcee44884591416 0xa5c10b81290789) (w 0xb1c2d588df0526 0x24ec10c8926842f 0xd141b98217128a 0x204448833b06ce)) (q (w 0xe5459a421784c6 0x8644a242938322 0x98c04089270d6e 0x2b4210bc93b042e) (w 0xd14051433b8a4e 0xece1bb80a2868b 0x19dc16b8391066d 0xcde18c882885af)))) (q (q (q (w 0x115c50480d51835 0x60a06ac9830d42 0xe64482443f88c2 0x263448c86ee8733) (w 0x294c3148aa488b3 0x14cc3bc89e306c2 0x5ee0bd88728967 0x12d64a38071126d)) (q (w 0x13361bb81fb078d 0x24ca267c5110ddd 0xc9c418453780fa 0x110622085e68aa7) (w 0x16fe42381431089 0x23fa2e1c2cb1159 0x5c428d460395be 0x1a442968435089e))) (q (q (w 0x26ac33785131392 0x97c3e689eb0f86 0x19843e289991442 0x97e44980a282e3) (w 0x113a28dc0811069 0x26ac4f58a21086a 0x1f0c3e6814d1332 0x19841b183550f8a)) (q (w 0x28720a6c66f0f1a 0x3843c641f183e2 0x230c49c40e19392 0x182e1758954889f) (w 0x23e4476856711e1 0x2b7c111456791ea 0x17242ca81d28c1f 0xe0c4c080d683a7))))) (q (q (q (q (w 0x183c1d440d78796 0x1f4423460f8b92 0x30dc28d4623908a 0x852312c34b06ee) (w 0x172411181d307ba 0xe945ad463d9052 0x105c02982828cef 0xf742cd868d0f22)) (q (w 0x19642d283808507 0x19e61018750882f 0x4be2d2823f025d 0x3fe07f83ef0991) (w 0x2a7a1f7c1e30a65 0x196405184db0832 0x17f422e44198b52 0x289c42281c1047e))) (q (q (w 0x24cc337850d07e6 0x12fc32a86810832 0x208c26d89291432 0x16a432c83150146) (w 0x101c1f081668833 0x16541768a830aa2 0x11f452781f3131a 0x26ac545892b0a86)) (q (w 0x1dec000898f1326 0x17cc2f887790eee 0xc00285310bd2 0x14341c68483125e) (w 0xf861c1853882cf 0xf84203c3150145 0x65c0d088670c46 0x24cc4948a1902ce)))) (q (q (q (w 0x24dc17a84db09b2 0x59e2d484191046 0x223420286b70d8d 0x208c26d8929124e) (w 0x59c4758421126e 0x1084332893687c3 0x101647584db1252 0x101449986b70075)) (q (w 0x2c0c18981f71256 0x261407e83950fda 0x249c28683e110ce 0x136c4948421126e) (w 0xb54411816711d6 0x2a343b943138146 0x281c4c082030562 0x195407483750382))) (q (q (w 0x208c2d484d90626 0x1ca2189c16711d6 0x108449b86590916 0x37a1f0c4db1252) (w 0x150c202876f08c2 0x21ec2f480011256 0x1f643ee89ab13d6 0x28c16a88ff0fa6)) (q (w 0x156c493866f07c2 0xc4c422892f0006 0x136c4948421126e 0x208c2d4816711d6) (w 0x209206fc82309b2 0x37c21084b5179a 0xc4e5e680de82cf 0x17245fc85950429)))))) (q (q (q (q (q (w 0x24ec1f0c1d307ba 0x12d41898421096a 0x23fa202c0df0842 0x211c1ee80db15c2) (w 0x28c09783691276 0x250c1c086b7058e 0x19640b38405179a 0x10a406f8421096a)) (q (w 0x136c49c412f8b52 0xbc2202c82502cf 0x1b643dc814f0a92 0x8e43b08757009e) (w 0x212413480db14a6 0xd2c0a8847304a2 0xb5410182710672 0xec52f83c70cce))) (q (q (w 0xe0435b82c70146 0x196426d84ab12a2 0x128c2d484290842 0xbc201dc0df0cde) (w 0x1d5c36c87b90a96 0x11c41b085410ec2 0x28c2518ad71022 0x7140a883c684d3)) (q (w 0x28c33382d504d2 0x20c435c8381058e 0x37c32c803b104e 0x19bc2d484290842) (w 0x37c4e586668077 0x101421084b50076 0xc545c3403b825e 0x136c5898830825f)))) (q (q (q (w 0x4bc05141518caa 0x302097c03b02a2 0xd7444f884904ee 0x25241f280b9070e) (w 0x19bc18a80a30caa 0x209c49c88ef0946 0x37c001812f129a 0x18bc4a4412f8076)) (q (w 0x24e4477894d01be 0x20a20a8c12f0076 0x136c41688250c5e 0x2e1c0a8812f01be) (w 0x119a097c03b02a2 0x4bc305807d02ce 0x314051412f81be 0x8e416e81b0818b))) (q (q (w 0x40c0a981ef0602 0x1b40d9872b0986 0x59e189812e82a3 0x211c40085730e49) (w 0x262c16d89ff03be 0x250c49d85c90b2a 0x299c39541b18b52 0x81411c826503de)) (q (w 0x16a403680390592 0x116c0ac426590d2 0xd6c1a780c90a22 0x28d45ea8b350696) (w 0x69c2428aa5054a 0xe3c1ee82651002 0x6c449d866f071a 0x24fc47680c50caa))))) (q (q (q (w 0x90406f800302ce 0x2022062c12f0076 0x278c19d41678b2a 0x172c2f88055006e) (w 0x2bd465b891d0ef2 0x165424184d1160e 0x15615581a707ba 0x6c603e893b127e)) (q (w 0x77c0a88a150ced 0x1654241849b01d2 0x54603e89431276 0x129c00f80370815) (w 0x1ccc583891d146a 0x20040a886230342 0x24ec2ca83dd0362 0x1f44a18483041a))) (w 0x1f417a88ed080e 0xc06284b50ca6 0xec12080df0b52 0xc5825e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187550532977523703905),(1,67),(2,4058720597062372016160),(3,1769950938648330244),(5,1376296),(7,119860593524869),(8,67103020661321796974485639),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,66527433515093),(16,14130768967046565470295),(18,240188780588241028198070222876),(19,139104664338552),(20,103366240837765),(21,1044931881915957381),(22,34156213174254881670037540),(25,9482387620504831451221),(28,9187564009137426866321),(29,9187518997881976856600),(30,126455515504777),(31,1040433780048076967),(32,4169428079254102523912),(33,14647097636781151133702),(35,1843241),(36,15090976935049859096580),(42,34156065568773794993545233),(43,12101573074643205824517),(46,83572547723273),(56,138546787311701),(58,9335174030108284944436),(60,3800484190580992409622),(62,16979255381),(64,138550613057660),(66,3914977999496187675971710406951044),(72,36890438091371539232572340068531896455),(74,16644833367),(76,131402243891334),(78,136349643374645),(79,1116979577060253781),(81,1474612),(83,4612068869480053448724),(84,544997684298915872),(85,616558824216727207667691561046),(86,60479716868155),(87,257522057127396101964918194208),(90,500914421684389411279827512961182669799440),(91,4612235510914549940284),(92,68725785682005),(93,10404368998033204142103),(94,12101573076290526978065),(95,58337681405932862709162129),(96,9002826355171669549209),(97,37783101313563761341874224),(98,9187518997880366112792),(99,7748474768760792842387),(101,15089819494548301324294),(103,1966243),(104,85765463941141),(106,4259612494375747470105333765986047986839797804),(107,626462646319689254757636907073),(110,14094852772111974023247),(111,1121523312150347800),(112,58337164770964471418781790),(115,105563317338165),(121,9445854494553630629985),(123,123155503644725),(125,77380587498728999716487330),(127,188022797295623),(128,6235476935654773530676),(134,14020088513049668362285),(136,12101532540045590077457),(138,302091525540503076531853271061),(139,4501501007125659033647),(140,15436030057),(141,3910993503941543952412),(143,126035128889807458127224852),(144,4612194978517433884692),(151,9187518997880365645848),(152,3837305618385259233288),(153,111225344864159682825822285),(154,5192774756588631369480909148037188),(156,58337349278957948676317332),(159,111225344864159682556985361),(160,75564874335441879278280851),(161,123703179010133),(162,1139514613868953628),(163,995397782834733202),(166,170161290184098417419432903223329142767645),(167,3837377678728411873288),(169,131951194325124),(170,187475122143340),(172,9002857884217687482516),(173,77378373745324965554774164),(174,4612122885185509474326),(177,4612194981816908103728),(179,15385431333717098143829),(181,128101494235196),(184,309521583664748074486431457311),(185,99516742344728),(189,77380144655263594448150685),(190,72845344589573134576918664),(191,9335174003719872618656),(193,12544263398417475207174),(194,75264524470953387964514464),(196,1843368),(206,279807698175895012607363776544),(219,9002880402216092803241),(224,9002826355171669549204),(230,9335151503314122981533),(231,74357793388417197140197542),(232,9445602253386978418845),(233,563012082606973010),(234,77380144848956866029813934),(237,10939588632),(238,77378373619193386508279909),(240,1860048775423909950),(241,702645111263600673),(242,1603336999258103813),(245,10773132750418941878276),(248,846776247359053957),(249,25636356155),(250,98967590576260),(253,9335137974922249642146),(255,126454038577217),(260,131956831281236),(261,126455515504774),(263,4612194981816908365865),(264,1134999473396310101),(265,85772108734599),(266,14056905430107817664580),(267,72845676707539200691609686),(268,815220260151795797),(269,4169428086951623770150),(270,193521630584919),(272,716156463324733575),(273,14020088505353288589397),(274,15237479035876493942825),(275,1657456611449176144),(276,9335065917328211648672),(279,66527366406229),(285,1585329197751181337),(286,1751958533056086060),(288,12886237208),(290,210014909087809),(291,14056914439506230026321),(292,1080966726785761424),(293,477898356109135971996419629198),(294,864771401797632121),(295,77378373745318368619258009),(296,102266259734690),(298,107598382910851810972803117),(303,633901773896662832674883518516),(304,1376321),(305,76473450385145258581368918),(307,9445800424966601416864),(309,11275640973),(311,34156213156235533949059120),(313,633883637647874614081497596063),(317,210014908588079),(319,13208337187766832455727),(320,12101532543344930578500),(321,8620333598602042120188472465145897),(323,262472608284849956900372332588),(325,4612235516962333696082),(328,8301850071023783952520),(329,549492487161634845),(336,2292174759634386164793575484145696),(338,4612140935321771155488),(339,8117436686676624883865),(345,77380587377125211902304409),(350,62129319952471),(353,1085473625552068770),(358,7932820615056929751176),(359,135802303979684),(360,9445746381770468901023),(361,1376281),(363,229252201406490),(364,633893309312749000191349375135),(369,7895918101014799433760),(371,626471413245598849251845357727),(372,105563317805080),(373,138555177050236),(374,279807395833728110513388732462),(377,15089945617330784911409),(378,139104932995303),(380,124806717800596),(381,103366241058964),(385,4169428079251954999304),(390,9335174025162362724533),(392,563003285574262844),(404,3837386691424822001696),(405,4612194981816908169281),(406,578500629091714717540809447373010123718722),(407,752686888506613150203798298633),(409,9335065917328211648665),(410,114852564837673213243015196),(411,10201366581),(414,6678387956155306352741),(415,4612194980717128245328),(417,262474421304676029165612883972),(418,869298643609600052),(419,105561237299264),(420,619027450555899340452879679642),(422,8744801625019736465574),(427,3210102802481169088543),(428,15436669071),(431,1711436586065240109),(434,262462633392378466706752110620),(436,77378373691277921869865113),(437,9334921798841399500947),(438,9445746381770133381279),(439,139100771754152),(440,7748447747163028619411),(444,563003285104230431),(445,9334921801041160978591),(447,5903665252851260727429),(448,9187586566722411831477),(450,194071990353982),(451,4612235513112969232444),(453,210014103412795),(455,67076719386655),(459,9445872482559699771552),(460,7121303503895436451997),(461,463926292795531286),(462,12886466718),(463,9445818463007429484711),(466,1878058225996832804),(467,4612122915425703477313),(468,1531279404347662361),(473,139101174472756),(474,1720443784716410942),(477,117659019165761),(481,8560329705974398263431),(484,7637744768020833730696),(485,139100368904339),(486,1860043277261791294),(487,309519165997544756919495286842),(488,9335047910077265846336),(489,8276163990502839726534314276036674),(490,9445818439364976550033),(491,124804368744580),(493,8855139800492855173141),(495,544992736026271761),(496,68727060865109),(500,4612172464368661602389),(501,309519166071417308205128630330),(503,12987210473002788061249),(505,4612235510914549817373),(506,12027736550504854511622),(508,39881505377466680951602715807198593159),(509,609136323133350497794323972231),(511,563003285574221856),(512,126457663250566),(515,1474625),(516,2535576056092209226105308012036140),(518,1585320401457242144),(519,812187197062890234389511913540),(522,8032745361071041046989189721571369),(523,1121528813870129333),(525,15053020595190753755202),(527,37783101322570960462282820),(528,1139547610426122409),(529,8117436686677363105945),(530,63475829722050612289795572440140562529),(532,127556302217379),(533,12101532543344124690439),(534,9335065917328211591327),(535,1080990367291875392),(537,9335178530961013309619),(538,114860939934234693262360653),(539,12987016787982039621649),(540,193520556302365),(541,5111632738773631978111855227928712),(543,106398016389492382388879366),(544,138554371711148),(547,13208422760010325221414),(549,1080963426908545158),(550,1585320400517324825),(551,139103255052384),(552,1376309),(553,115464517386805775304351812),(554,227056735150159),(556,7748160275083819210933109015461932),(559,4868332955212640489415878787604615),(560,23623114831),(561,544992185599803414),(562,62870636594538024132477063),(563,139102583455768),(564,15034138745),(566,571993285661066193087746924678),(567,4612231011163414446111),(571,309519165886922844220195995689),(572,1121499673456222355),(574,188022797295635),(576,111225344864161882050240529),(581,9187586566719794487465),(582,4612122919271846379549),(584,8892393620595224207441),(585,136352327729177),(586,229254953082900),(589,1139510222534189209),(590,131956429430928),(591,1071984270166769830),(596,1117016417008877632),(597,7121168376110976262229),(598,1139531116677685405),(600,62129319837763),(601,37782510914157413711216669),(602,16913186940),(604,139099160182836),(605,77380550699844483159556271),(608,108202919607636519708975187),(609,5903674260050381250695),(610,945859036502570463696186720318),(611,7121204408210355814535),(614,77380587593311189430714528),(615,262472608284913012793250668588),(616,193520556580881),(624,9445872497404247711892),(625,16644243543),(628,139102583586856),(629,51082724346521759719145496),(630,193520556302361),(631,72845455265538925143466129),(632,9334863232799689334808),(633,126035128867289459990233148),(634,4612194980717128302677),(635,123158187999285),(636,72846082535908821832040607),(638,139104865665144),(640,544992736026689568),(641,3726679203735935795280),(643,136355548954729),(645,25233924197),(653,138550612819992),(654,463926292795531289),(655,9150589481488032718968),(657,1477242804748230673),(659,32039670540121858879045636),(666,70126220933327874010955926),(667,139104327958615),(669,309519165997544756919495245870),(671,6494042136800291659911),(672,37783433354946641343717405),(675,6896328784407565466380986795327494),(678,13208377720715449483311),(679,115465624150917801633890342),(681,131951596871792),(688,1035933475532513344),(690,14093875484396838723671),(691,77682339311271189775294528),(692,76472859994752709356159124),(693,5071206587893929989214439466221718),(694,138548666662965),(695,139101174259764),(696,9335174003719268466836),(697,8560329677933764706449),(698,1612349146651205673),(700,1139537711398125655),(704,495449290693672991),(711,4612194981816908103740),(727,16980295780),(729,13208364209916567396390),(730,25503432811),(732,138551351017497),(733,15385052987366054330388),(735,1013427574372507676),(736,16643792983),(737,72846082603469412171366536),(738,15237762766501980201061),(745,9297807599672186118169),(748,1139547611433148585),(749,15237506058024617820201),(750,207266331369573),(751,123158187999257),(752,12101532542246559785030),(753,3514711),(754,131956831232041),(755,138554371571884),(764,13503521126143398363182),(765,1116971880478351369),(767,127555161366691),(769,187475121578013),(770,131957436039342),(771,12819210398),(773,138555176222816),(774,13208413752811003355174),(775,37783101295547712356458521),(777,10201366593),(779,86871619854359),(780,8523364128893101547655),(781,4612194981816908308545),(785,139102583488540),(786,58337644480870580905828376),(789,131957436039345),(792,869296994543542434),(793,6973432276892619808850),(797,136904297971736),(798,5608373210490511990808),(800,544992736160948244),(808,1585324799705145415),(817,4612181471567916310615),(824,7707625168553632251807081982967837),(825,208915598377019),(827,31435797989184094478139428),(828,74357830281905344559308969),(830,4169419077553345962066),(831,9445602263833949544608),(834,9298194909241214246999),(836,309521885896220999687650746397),(837,75264524470952287177801887),(838,3481929),(839,1612345298226176041),(843,1153060608667254972),(845,9002880402216092672153),(846,9335137974922786513058),(853,8486204919017993150497),(855,193520556679200),(866,633883637721679578931959414816),(868,1787965337157812228),(870,1823994134176776196),(871,881516073602648979636755275844),(872,1860055372158091314),(873,563012082606989343),(874,1878069769795043388),(875,15385071003414905397316),(876,3547445),(877,3481969),(879,1085494515534733448),(880,1540287703248683030),(881,124807187701924),(882,210562987049040),(883,3547409),(885,85770027999260),(886,68725986951199),(887,32039854985043497655459884),(889,17282012679044234912215606724978196488),(891,3547417),(892,7121298999746523029649),(893,1157564208629350464),(894,3350811),(895,1842030525603495980),(896,8855473088854506528832),(898,563010433071169568),(899,3350817),(903,62129319977047),(904,391859898905968660),(905,14499618272979467206722),(906,869299742987010207),(907,1819512527466643500),(908,16107118697),(911,123615026459538941398024208),(912,12080971928),(914,6678505071188846551193),(915,9076883578782177681577),(917,6235715653377287422097),(918,15385147569556574478372),(919,14352026303792258015238),(921,34155881083312062117453853),(923,3252551),(925,1612350795918647337),(928,6936791010669057196179),(929,8855121759155304194072),(930,1878069771674361941),(932,14942340130748496445506),(935,68725986549777),(936,74357830281905344559308966),(938,1616859343012642866),(940,604172774547398092517169741888),(941,24764162152),(945,1121499673456427156),(951,1896082519909613618),(952,80273342496868),(953,80273342496852),(954,864771401797632064),(959,77378373754332164943773841),(963,963850593599782998),(964,1035908187637710950),(966,68727597760572),(967,3449189),(968,3481957),(970,7221260807318735326679160785797124),(973,3481959),(975,131951059804241),(976,117660629778457),(977,9150233644883486449693),(980,684627416702812184),(981,9150287705672744869909),(985,210029672849439),(986,188022327517215),(988,1860053722890649650),(989,1008886589873487968),(991,657604719426961424),(992,1153060604975915181),(996,544992186069606422),(999,1117012568181407864),(1000,79170474549257),(1002,16644571177),(1003,13134568226422474448981),(1007,210015110283329),(1009,86869539627038),(1016,711654512695975969),(1018,8121032788),(1026,3579091735399239286804),(1027,684627416702812213),(1047,1720442134777831503),(1052,7121231435306550722696),(1068,77380107761785892322017296),(1073,968373436022988947),(1074,711649014467035166),(1081,9445602257235269116061),(1089,77379812613877415105822880),(1091,262472003526792244406432153644),(1093,3579051200253008257049),(1099,4219216619733235869011128433573952),(1101,563016480854827039),(1104,563012082741321825),(1105,12885721113),(1108,4990069519723467428909853051265186),(1113,7896071221203576725568),(1115,7047444454062500708488),(1119,77379554359468629844836509),(1120,188023401308247),(1122,1720443784716410974),(1123,279807698323500494243930701892),(1124,9187564022331767816328),(1128,1098981675319574661),(1135,77380550699847784445903020),(1147,74961887187668563181994120),(1151,208915598319645),(1154,869298643609600157),(1155,1585320401456848913),(1156,25636487227),(1160,1531270607113789465),(1161,5866753748655930482824),(1162,77380144655277888233537695),(1163,12101573076292473487368),(1166,3837359660480470450184),(1168,1612345298226176038),(1169,105015844151461),(1170,13134824931601100324932),(1176,9445602263832338882705),(1184,77379554359460933129224351),(1191,1139516821281816738),(1197,1139514621721690274),(1209,9445602259984048185489),(1211,58337607564905675761115289),(1215,1540287703718486098),(1216,846776247090651269),(1217,210015110283326),(1218,210015110283295),(1219,1540282755446382614),(1220,14021056788619290386500),(1221,563012082606972964),(1222,210013029818430),(1223,3416421),(1224,3800484194429417340950),(1225,3383639),(1226,77379554359460933263442077),(1227,210015110307871),(1228,3416445),(1229,3121505),(1231,33551491928950896100589612),(1234,1720442135448969278),(1235,186922815889428),(1237,3383679),(1238,3137917),(1241,8855121781692070961176),(1243,135802303979668),(1244,3121521),(1246,945894392933638166542572634174),(1247,134702322122872),(1249,1157562001754161216),(1252,563016480854884414),(1254,126456722931737),(1256,2271904730338006202848682145497134),(1257,869283249036984350),(1259,3137889),(1260,1724931989905735712),(1262,869283245211238424),(1264,37783101295548810861723686),(1265,3416405),(1266,131951596798005),(1269,3514721),(1271,3449173),(1272,14094852763866106617878),(1275,1535780805556174880),(1277,210015110414398),(1280,31133566534276585739247638),(1282,4612194981816908087334),(1283,1098981675319402643),(1284,262470492037476332793191841836),(1286,67101249760377172994998414),(1287,14130714927699797540944),(1290,117658348167263),(1291,126455716831366),(1292,136894969708568),(1293,9150292209824074612856),(1294,846776246755074181),(1295,9445872513898734166197),(1296,25502392428),(1297,229254953082962),(1299,689132662241525788),(1300,8486285993161497190537),(1301,1116972980930379896),(1302,554644290319050844056945598517),(1303,2924885),(1306,3579051200253008281620),(1307,3514709),(1308,9187564012436163182725),(1309,725163659089313856),(1311,8892375584755768656008),(1314,3449209),(1316,13577312605488242499632),(1317,3383655),(1318,2941285),(1319,210013231210558),(1321,1531270608053510173),(1322,1531271707766267929),(1323,8560329678483520290951),(1325,1720443783642538049),(1326,8560158544446727987336),(1327,9445818439365110866080),(1330,3579060207451860369430),(1331,689133764974657566),(1333,9445872482559699689625),(1335,25502392380),(1337,117659019165749),(1340,869298093920936096),(1341,562996688168910868),(1345,1540284404713799750),(1346,3449175),(1347,68725315903519),(1349,3449161),(1350,8560081976655523029127),(1351,1720442135448969310),(1353,126037453485805520191922244),(1354,8744801622820511883400),(1355,193521630584926),(1357,105558821085248),(1359,1153058410315186357),(1360,210564866326588),(1361,194072191909948),(1362,4612235510913610252320),(1364,8264952076524132671509),(1365,209463475306528),(1367,15033630807),(1369,9335047910074916995096),(1370,3837359660480604667912),(1371,7932901679850289528979),(1372,864776896871931929),(1373,562997787881865236),(1374,16644751457),(1376,117660629778473),(1378,1878068121400131637),(1381,3514697),(1384,186923755413586),(1386,13134550211474074664996),(1387,810733705034899477),(1388,186923755413524),(1390,193528073035808),(1393,107599010140684363212816420),(1395,436896998315573268),(1396,1153027620096827559),(1401,36876296205328605363290134),(1402,34156139369260888378179616),(1403,1153058410180960425),(1404,13503521126143398363185),(1406,186926976639044),(1411,4169419077552741859360),(1413,63475173286816934754680979),(1415,761192458859872272),(1417,1121530463808970977),(1418,13134550210374361849892),(1419,4612235516961259929620),(1422,12101573074642400837702),(1423,9150301217023463555192),(1424,12886278169),(1426,21542969404),(1429,1376377),(1430,105564391079961),(1431,1139547611433074881),(1434,549492487161888800),(1436,12885590041),(1437,86867928932436),(1441,68725315698719),(1446,117660630450262),(1458,6235720156976914792583),(1468,117661570228361),(1472,4612194981816907989030),(1474,210015110225951),(1475,1121520015158804504),(1477,8892371081156141301896),(1494,9445818439364506919072),(1497,15033098265),(1499,75564874335441879278280861),(1500,25233924199),(1501,103366240018453),(1504,138546787295301),(1507,186926976639058),(1510,68725987008597),(1512,968373436358566035),(1513,563003286044000288),(1514,53332421361696),(1515,193520556793888),(1518,210014103674911),(1525,107599010140684363347304516),(1528,1711436585461653564),(1529,186922815889476),(1531,208915598368797),(1532,208915598811237),(1541,12101532540045589946385),(1547,210014103388219),(1552,31435650401713008196976648),(1554,9335169515514481582200),(1560,75264524642103917297320087),(1564,14942340134597927993410),(1565,14610298741271156064322),(1567,31435650401706408711168008),(1569,79171347447889),(1571,9445602263833278390417),(1572,14462706768234515324934),(1575,126037194979186909125451844),(1579,9445602259978812637200),(1585,3579091735399373209620),(1586,968389929234120836),(1587,549499634189058080),(1588,272378244514564324466885181462),(1589,963857187447447575),(1591,13134644787616005505101),(1601,1585320401456857105),(1603,1139546507558756505),(1604,1585320401457127453),(1606,4612194984565888835664),(1607,4612194982366798454864),(1609,36876406948852789460844624),(1617,27918278760),(1621,68725785477180),(1622,563001634629001245),(1623,25233924209),(1626,1720437186975481918),(1627,34156213156237183216386080),(1628,544992736026804256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143418883ad0049 0x20740a480258006 0x119c41a88250076 0x54609780df018a) (w 0x544408835d0621 0x20742338825106a 0xee01d812f018a 0xb2429985c70921)) (q (w 0x1fbc1d6828b048a 0x1f742688a6f0cde 0x278c51b89ab0ef2 0x74c56888310eae) (w 0x135441380df1052 0x31601d85a909b2 0xff408782050a69 0x2f444c085050f52))) (q (q (w 0xd741d68811166a 0x4be1c788130696 0x9dc23981c107dd 0x274406482c90c3e) (w 0x91456c87ef0bd2 0x1f944f7846109a2 0x29bc36a87d90ef2 0x1754418838d025e)) (q (w 0xc2ad85c70b92 0x20a41ee882d0caa 0x16a426c84d5104e 0x31425286290076) (w 0x13ac11c412f81be 0xbe416482df0786 0x77c3f788310602 0x155c26880c90b2a)))) (q (q (q (w 0x1e3c4f58ad90aa2 0x1a0c3ec87dd13de 0x314314862d025e 0x37c41483dd0caa) (w 0x16a426c84d5104e 0x165431e40c58076 0xdc0038c48825f 0x28d42538511003e)) (q (w 0x1ccc5838b35123a 0x186406b881103c6 0xc2ad838f1026 0x165424183dd097e) (w 0x20c402a87ef071a 0x20a4062883505ea 0x37c26a8827105a 0x242003c03b09b2))) (q (q (w 0x13c06b881307fa 0x4c440885050a26 0x1c31487330cfa 0xe8c12080550fde) (w 0x209c24183dd105a 0xbd4418859509aa 0x37c41480c5106a 0x1e203803b09b2)) (q (w 0x20d406f812f1051 0x20c4003881d0842 0x1fbc24284b2803f 0x204c43981b91022) (w 0x205c0c587050a26 0x17a41ee866f026a 0xb1c05180f31052 0x209c00f83810d6e))))) (q (q (q (q (w 0x207421084d5106a 0xec06f85a90cb2 0x1e01d84d9000e 0x209a00fc4510145) (w 0x7a01dc4d909aa 0x24632c85a50702 0x1c04881d312a1 0x252401d89390946)) (q (w 0x62201dc0070312 0xee01d8929000e 0x31626d84d9089d 0x31441384d508cd) (w 0x219a01dc03b0c16 0xf7427940d780fa 0xc7447740df8b92 0x1c45e803b01e7))) (q (q (w 0x84201dc0070312 0x23b4475807d179a 0x4be01d800709b2 0x4c608883a50e7d) (w 0x4d64ae84830dd9 0xa4a0a8c6cf0145 0x19d421241b18a26 0x35c36481b5082a)) (q (w 0x3fc23e81f300ae 0x115454586db0f66 0x1dec3be89931356 0xc286821d0eee) (w 0x7c35684d90076 0x22e417a89331256 0x286449b888d125e 0x285202bc12f000e)))) (q (q (q (w 0x148c29488011262 0x22440b3873f0ef2 0x28c1bb83dd0906 0x13a449d894308a2) (w 0x12d4356807d05ea 0x136401d800700ae 0xa0c3ed4057825e 0x74c20f822308ae)) (q (w 0x16842e483dd09ea 0x250c49d80ff8906 0x24fc00388bb082e 0x7c01d84d9124e) (w 0x1c048401f800e 0xec5e689328123 0xea048c091003e 0xcfc495420d979a))) (q (q (w 0x244241801f041a 0x7e01d812f00ae 0x208a02bc3810e41 0x2f3441a4091803e) (w 0x7c01d809100fa 0x20c407f8a188123 0xec41680071032 0x204a048c01f0122)) (q (w 0x245c289805d12e6 0x205c39f87790a52 0x59a02ec5a10906 0x1144051805d06ee) (w 0x20d4356882307ba 0x1c40c803b0122 0x20a400f8831103a 0x169402b403b803e)))))) (q (q (q (q (q (w 0x207400386590076 0x1d8c051401f803e 0x15e337838e8077 0x28d202ec4d90b5d) (w 0x98400f40918342 0x34c58b4007800e 0x3fe07c8c6a803f 0x64c55c813710c1)) (q (w 0xc8c45e412f834a 0x8461fe849e841b 0x906476835d108d 0x74a130cb21000d) (w 0x74e2e48bf9042a 0x23b210ac2d3000d 0x2492132c8eb00fa 0x8141e182350a86))) (q (q (w 0x1c26a85de84d3 0xa0e18f800684e3 0x15ca145c5df000d 0x112c0a981c103de) (w 0x159a149cbd10c32 0x19642d48a9f1626 0xa0c59680a30caa 0xd2c5dd4283800e)) (q (w 0x263c06f811f15c6 0xa2a06fc59507ba 0x1c59c82710506 0x23bc26a88ec823f) (w 0x1c2d4820c84e3 0xa0e5d98006841b 0x196454f81d31385 0x165449483dd0746)))) (q (q (q (w 0x47c051841712a2 0x165430741d3841a 0x74e0e98948841b 0x1ae432a8af70311) (w 0x47e0e980a3023e 0x74e43a83e110f1 0x219c42282930ffd 0xa2e0c9819b0346)) (q (w 0x120c1458aab17f1 0xa2e499892b126e 0x17a40f686e30001 0x1bbc37c86a10e2a) (w 0x1a0c34385d70696 0x26ac3bc87dd17ae 0x1d5c4f18a371016 0xa94242847503a6))) (q (q (w 0x66c44581b10752 0x19bc1f0896d10a6 0x33c08f80070006 0x28c21085a9082e) (w 0x120c445429387ba 0xf74149897b10ae 0x108420b811f000e 0x133c22c42938146)) (q (w 0x12dc34184a501aa 0xd544f189991356 0xf643bc877706c6 0x34c4458533154a) (w 0x212c241866f0336 0xa4c4ac895d12c2 0x44c26f828b0006 0x105c2d484210a4a))))) (q (q (q (q (w 0x1c0518655023e 0xef45db86308527 0x21b2155c1af0e2a 0x25ea09ac961026a) (w 0x144c2c087050906 0xaac09a81d30326 0x193424f81b70bd2 0x8141e183fd0c8e)) (q (w 0xdd4503898102a6 0x44c26f828b0526 0x33c08f8525000e 0x195421085a9082e) (w 0xa0a09ac2150146 0x9820e9c11f0a4a 0x46c3504215826a 0x1a0c34385e90bae))) (q (q (w 0xff44d587dd093e 0x1dd43ab8a37040a 0x32407680e5097a 0x19bc47a81490146) (w 0x4bc07a815c8237 0x2341b88861025a 0xff414d806f07ae 0x1b7c51c8c310996)) (q (w 0x1c9c33c82b50bfa 0x23c408d81c10406 0x23b447e88eb1536 0x4d432a80070226) (w 0x28c32c85d903a6 0x4b608f82150b52 0x41eb82050421 0xc7c096412f8b52)))) (q (q (q (w 0xf0c26f412d800e 0xe0c35f415d8896 0x149405182fb0423 0xf2c0a94261823e) (w 0x8dc5bc86bf07fa 0xa34300802b0aee 0xa0e0ae81c10406 0x137a108c21105fd)) (q (w 0x44c07680e5025e 0x47c29280a3000e 0xbfc32683c281cb 0x262c47e83830eb2) (w 0x2a7c32a826103be 0x8542d486590146 0x23b4475812d11f2 0xd22076c13503a6))) (q (q (w 0xf440b081ed0c02 0x23f41c1869905fa 0x17a446385c70b92 0x2a6c323864d0a86) (w 0x3b4475815d01ca 0x23e447884830b2a 0x16a409680cf063e 0x19540038113042a)) (q (w 0x4d408f85250146 0x11ac087856a81db 0x844302844b073a 0x192c3268647052e) (w 0x5144c588fc825b 0x39413082ff03be 0x149432a864d025a 0x2a7c0768149023e))))))) (q (q (q (q (q (q (w 0x23c447585a90cb2 0x23e40e988ed0146 0xa0c00040e5826a 0x1954003811301ca) (w 0x2a7c09a811f0a4a 0x62d486590146 0x80c14b8a39025d 0x23f45e8811b0382)) (q (w 0x23c400085d9073a 0x195447688eb1536 0x74c0768135023e 0xc7c2d486590146) (w 0x4d40038b21000e 0x34c54d8a348003 0x47c55c848311d6 0x1c000831f1082))) (q (q (w 0x1bbc26240e5826a 0x1a0c16483630b8e 0x1f743fd8bd70d0e 0x121423a89ab0ef2) (w 0x1d5c4f18a3708e6 0x2a6c15283a9146a 0x23c447a800301a6 0x176447e88eb0cde)) (q (w 0x21042d480e511f2 0x455c831f1642 0x47c0038659026a 0x1a0c1e786a08003) (w 0x19bc00187dd0fd6 0x1d5c4d58a371212 0x1c18c800081cb 0x6bc35b817a8003)))) (q (q (q (w 0x3b61628c46800f 0x46e46289ad17e1 0x48208fc3191049 0x45633784a3022a) (w 0x2312096c3750145 0x15fc5f5412f8dca 0x5162f58580826b 0x28a0a4c62918cd)) (q (w 0x5c43c6415d91a2 0xf1434e83c082c3 0x3a607480a282e3 0x18520bdc2df0145) (w 0x219a0e0c5f304f6 0x22343d98579085a 0x197c55e84bf089e 0x26ac4c9801d097e))) (q (q (w 0x28a0e9c6610f86 0x1a6c05141ed83da 0x85617e80a28423 0x28a130c3010145) (w 0xd9c051428385fe 0xa361b980a28517 0x28a149c2fb0145 0x38c051429b9302)) (q (w 0x3ae07580a281c7 0x28a155c6550145 0x7bc05142d38cae 0xb6e16e80a283df) (w 0x28a0fac2e503e9 0xe0c05142dd85ee 0xbd64df80a285bf 0x28a17bca5d0145))))) (q (q (q (q (w 0xa405142f9975a 0xbee3e080a28053 0x28a17ec95b0145 0x1b8c05142ff8efe) (w 0xc465e880a28603 0x28a189ca930145 0x25cc051433998ae 0xcfe42c80a28677)) (q (w 0x28a0adc15b0145 0x218c0514349943e 0xd9e2b880a286b7 0x28a153c2a70145) (w 0x8640514371936e 0xb3e16780a28433 0x28a1b9c4230145 0xb94554433d867a))) (q (q (w 0xdde1728ad686eb 0x28a1c1c7410145 0x15a405142298452 0xe7627080a2871f) (w 0x28a09cc1390145 0xc3405143338666 0xeb639280a2861b 0x28a1e1c49b0145)) (q (w 0x56405143cf940e 0xf4664380a282b3 0x28a1e5c3cb0145 0x3ec051436f86de) (w 0x6de0db80a281f7 0x13c21a6c2e50699 0xb9c05142e585ca 0xb4616880a285cf)))) (q (q (q (w 0x28a1ebc4f90145 0x5cc05142918522 0xf9621680a282e7 0x28a1f7c48b0145) (w 0x20405144058896 0x101e50e80a28103 0x28a205c51b0145 0xe040514415899a)) (q (w 0x6160c280a28703 0x28a131c2630145 0x85c05140ab8156 0x30606080a2842f) (w 0x28a0bfc17f0145 0x7ec05141f183e2 0x105e23c80a283f7 0x28a20cc6250145))) (q (q (w 0x313c051416782ce 0x28e06f80a2883f 0x37e49a80011259 0x8a2210c09f1289) (w 0x119a211c1890636 0x109621181c9064e 0x24ea216c3271049 0x250c65787c50146)) (q (w 0xc9c18d8825042e 0x109425a89270312 0x250c18d82168147 0xea2212c8bb085a) (w 0x171c3eb842d945e 0x2424143444b8d26 0x21a222ac5eb118a 0x24f222bc86700fa)))))) (q (q (q (q (q (w 0x1a1a22cc0df00fa 0xc84478445b86ba 0x11ae19382e888bb 0x37c238c3271045) (w 0x11e451d842288f3 0x108e1d180df0a4a 0x187212ac25904a9 0x31a40fb85e9069a)) (q (w 0xd3607e8a0084b3 0x23ea038c07d00e1 0x19141304479864e 0xe5410d447d8c6a) (w 0x324130421b8a26 0x12462df88548917 0x8ca24dca8700e1 0x5c2253c2391452))) (q (q (w 0x71c1de44b38d62 0x168c3c642b7856e 0x5c41bd8914898b 0x136c4a2437b8d62) (w 0x4ac51b8afc8997 0x7bc58a8a670f26 0xb240d9823903be 0x1de4268880100da)) (q (w 0x160c1ee8869083e 0x24e4493831500ae 0x24f42a285ab0996 0xeba266c9450002) (w 0x3040d38241164a 0xa7416482b51002 0x133449d40c191da 0x23b434084cb0d7e)))) (q (q (q (w 0x187454a88de8483 0x1a8440085e900da 0x3043bc87e509a2 0xf744a1841f0b56) (w 0x249c49d83e10b06 0x19bc12083150556 0x2514000893d071a 0x132c49c88ed0d02)) (q (w 0x16242e483e88183 0x2b6451787d68483 0xdc434980c90b8e 0x28521f4c5830c7e) (w 0x14b4400847309de 0x11f2266c4d10a66 0xe9425e81df0192 0xbf4266877913c6))) (q (q (w 0xf4442381a107d2 0x24ec2c183dd062a 0x24f444885d90d52 0x251426589390002) (w 0xe341504027804e 0x240c49f81a10543 0x130a1e8c001127a 0xa844008a150316)) (q (w 0x77c49d80550cee 0xb7c074829b0f0e 0xf4442383cb0786 0x240c49f84830b12) (w 0x250c4a28001127a 0xc542658939004e 0x2864060894711da 0x2b52013c9450226))))) (q (q (q (q (w 0x77c46440558f22 0x1e4409a85551286 0xf742c18ad90eba 0x306000893d0a8a) (w 0x6fc1b484bb14bd 0x220c253429b858e 0xa840ef8b148543 0x3043ae81290f22)) (q (w 0xa6c42380db097a 0x85c16386b70b56 0xf742c188a11286 0x24e408988911432) (w 0x151434080270996 0x2514000893d1276 0x14a44eb8bdc8183 0x211c0c8852e86d3))) (q (q (w 0x1fac14e89eb14d6 0x17ac2418cb504de 0x2854000893d0b12 0x21a41ca84cb1272) (w 0x224401386ad0566 0xac0fa43c3928a 0x16ac30383970542 0x250c10b8171058e)) (q (w 0x224435682b30786 0xae4a280270002 0xae01580c1128d 0xde410b84891285) (w 0x2ba060c395195a 0x8e449d81df0b06 0x16ac2428a190252 0x251c1e18943058e)))) (q (q (q (w 0x20044348a150182 0x6fc0e381b5108e 0x44c013802b0316 0x24e44a28001127a) (w 0xc5c13140278996 0x9ba015c0271176 0x162c2f584890552 0x250c0158ac0815f)) (q (w 0x22ec2658939015e 0x2514000893d004e 0x20040e38b4c8057 0x144c01383950056) (w 0xae4a384cb1272 0xfc405281570a8d 0x1b9c4f189990ce2 0x1de42f785ed156a))) (q (q (w 0x32dc57a805b0f06 0xaa4244858b0a66 0x71c6418800814b 0x27ac0b78a150316) (w 0x24e401589970fd6 0xae0138b4d0996 0x23b4057c0270775 0xae0158869036a)) (q (w 0x2b6458a81df0915 0xb7c07482828183 0xa24124825082af 0xecc05583c705f6) (w 0xd9c356817f04c6 0x23b401580271122 0x250a0b8c945015e 0x449e8903014a)))))))) (q (q (q (q (q (q (q (w 0x5c44a380271176 0x2ac400819f124e 0x23b44a284cb1272 0x1d3c43440a5815e) (w 0x24e444880a50d16 0x5c44a3802b0996 0x23b44a280ab1002 0x228449d40a5815e)) (q (w 0x132c49c8001127a 0x251435b89430157 0x5c44a380af11da 0xec14982db0cfe) (w 0x2bc476802b014a 0x2a844cb40a5928a 0x224438a88690cde 0x18520fac34b128e))) (q (q (w 0x19bc2f586871372 0xa74400858b0912 0x6141e282ff1286 0x24e4000893d03ea) (w 0xac01388bb0996 0xd2c0b88947128a 0x23b4052828d1122 0xa8c22a41f5815e)) (q (w 0x14ec646861108fe 0x231441785091212 0x1f4c3ed89ab0db6 0x24e4481893f0d0e) (w 0x5c44a3866f0996 0x9c45d858b0bd6 0x250c4a28001127a 0xd1413b81f50d6e)))) (q (q (q (w 0x251444880a50696 0x29ca052c0af11da 0x29605281f5804e 0x4b416d82c3078d) (w 0x114435b82ab0422 0xac01388911286 0x211c4a280af11da 0x251c4a280ab014a)) (q (w 0xc84013c1f502e2 0x9c05184688057 0xae01580a591da 0x20d2055c1bb07ad) (w 0x17ac4f840af8ba6 0x5c64c989ab0a1a 0x31920fac50d0299 0xf9c1fa84d3006a))) (q (q (w 0x85e32e855b097e 0x926030810b0255 0x98e13d8279088d 0x60a137c0350305) (w 0x9403840438086 0x9e60ef8ad4804b 0x9ee0d084831469 0xefa051c07d0145)) (q (w 0x135441942a18c0e 0x13f21b3c31b08ce 0xc6c1b384d7018a 0x257a1b3c3190a4a) (w 0x135c04e437989aa 0x3441bb88228777 0xd9c199818881a3 0x10624380408667))))) (q (q (q (q (w 0x13f42d5853d0619 0x1f440208933064e 0x2c11481cb0ffe 0x249c21180f90646) (w 0x106199882306ce 0x10426a83271269 0x2512020c3331046 0xecc141430d884a)) (q (w 0xf0e0bd837785a6 0x12f21e8c1ef0525 0xf742ac8793146e 0x1bca1ebc3271052) (w 0x17ec4af80f507ba 0xf5c419885510ee 0x77c57482370afa 0x85431880fb00de))) (q (q (w 0x19ec2e381b702ba 0x1a5c06482130c92 0x6ec29e839d0692 0x12e411481c50396) (w 0xb4c1d986b30746 0xccc020836709aa 0x164379406f8312 0x8540e581df1002)) (q (w 0x112c00586490452 0x16bc19183dd0b06 0x73422b80ff0c46 0x13f4000893d07ca) (w 0x1bc23380a31122 0xb4c199804100fa 0x1be35983670766 0x28e037831f04c9)))) (q (q (q (w 0x28e05184db08cd 0x3ee132832109f9 0x3fe47683211289 0x28e03780a301f5) (w 0x209207dc4931065 0x8a647681cd863e 0xf742c180550eb9 0x2f34038405595b2)) (q (w 0xe762c187d686cf 0x20c43f789b3027d 0xf5e0cf8532827f 0x26644c443e58912) (w 0x9c0e643e993c6 0x1bc3d041cd8cbe 0xfd632f8027104a 0x107620e842709fd))) (q (q (w 0x197c01383f509bd 0x5260a48c6287eb 0x137a211c1cd11d9 0x1a82212c0270146) (w 0x9c1144427941e 0x47e013811e8453 0x254a223c32512a5 0x8e400544559656)) (q (w 0xecc1e88b2a88af 0x8644a4446781d6 0x119c23ec08108d3 0xac49484d912a6) (w 0x1dc2233c02b09ae 0x165c4a4447f8b2e 0x124e09682928917 0xddc04084691251)))))) (q (q (q (q (q (w 0x135c3dd80e302f6 0x254a233c02b08ce 0xac26b846709b2 0x11a61028b2a88cf) (w 0x2b544c787c51771 0xa4c0ef858d07ba 0x1e3404044a79292 0x129c25cc34b0766)) (q (w 0x13644a9894b0b1a 0x18e43268282894f 0x15ec14c80968977 0x12ec234804d07f6) (w 0x122c0e381b50972 0x4a4253865d07fa 0x13644a9810b024a 0x13601584671252))) (q (q (w 0xd2c1d984c50101 0x2caa04bc00b12a6 0x254c095829980ca 0x11f6169847c88d3) (w 0xf7410a822b04d1 0x1154318894905b6 0x1f144c7829908fa 0x4c24583bd0cc2)) (q (w 0x9a649484d912a6 0x81c04b80651071 0x11a4134834505ba 0x25e08584d90026) (w 0xb1c4a881671291 0x19843e283250016 0x252c2c684b9077a 0x24a426c8953012e)))) (q (q (q (w 0x8541ee8278812f 0x2542103c2db1292 0x260c2a7808106f6 0x12c26985050c0e) (w 0xb3c47b864f03ee 0x81c12881ed036e 0x1f0c4c78a4b1356 0x194330847d0f8a)) (q (w 0x254c1c4810b0026 0x254c595855b09b2 0x1364223420789b2 0x15ec1fd862a84d3) (w 0x8145c583010462 0x77c2dd8ca284f3 0x4ac4a480c904f2 0xff4134800b00ca))) (q (q (w 0x42c103894b0cba 0x13644a9848b012e 0x16ec4a442079252 0x77c14c812b0192) (w 0x9a429f8b2a84d3 0x81c14486610f8a 0x254c24580970216 0x119c026892909b2)) (q (w 0x2a3400542078056 0xa3c3c684c50afa 0xecc1a283b10102 0x13404b82070696) (w 0x4c01584d912a6 0xae41e3404d88ce 0x135c02640978d76 0x265c433404d8056))))) (q (q (q (q (w 0x9a60ed889c840f 0x124a144c9970fe5 0x5ec130429981d2 0xa340f842cf81c6) (w 0x71c621850083e3 0x64405442dd8316 0x2a6425886d12ba 0x21b2166c1b50599)) (q (w 0x1052180c84b0872 0x6c443a43258d62 0x10e443a43b190a6 0xf0a1fec48310a6) (w 0x22c04243c381c6 0x24030845f0742 0x1c643304061838e 0x1e7c299877b148a))) (q (q (w 0x28fc1a5816a8117 0x5ae07581ef07a2 0x158c5fb8363133d 0x212c4ab84a507b2) (w 0x86425b84bd0c82 0x292c3e2899913c6 0x3821d0c6610f86 0x18342ea85f7050e)) (q (w 0xb745108bf706c6 0xe84422892b125a 0x16d43e18a4b0006 0x1a0433087c51332) (w 0x1e341a582930192 0x28fc11885a703ee 0x3860268b2b058e 0x25dc10382190601)))) (q (q (q (w 0x26ac4f5878d0696 0x81e33087c30f9a 0xb1c07081d703da 0x1baa070c04d1656) (w 0xa2c4bb87e30362 0x8dc08c803f0cde 0x3842be85ff05ee 0xfe0268b2b058e)) (q (w 0x42c3b882190ee5 0x3a40df812b020a 0xac595816b007e 0x12141d287fe807f) (w 0x165c28585010f8a 0x15f452b811881c3 0x1dc443685131972 0xb9c16383c301c2))) (q (q (w 0xc940e3818b05a6 0x7bc0ef80810ade 0x192416d825e81c3 0x3841188215051e) (w 0xecc2b786b1077e 0x13401f808105a6 0x1b1201fcb2b058e 0x1fca070c4190a26)) (q (w 0x3843f1883707be 0x22a408c416b8cde 0x7b41168341040e 0xdc414984bb077a) (w 0x38c1ad8017058e 0x81c20c87e284bf 0xb1c089825f051a 0x582143c0170252))))))) (q (q (q (q (q (q (w 0xa3e3b9886508fe 0x11042f3844502d9 0x46428084730c3e 0x8b412888a9052e) (w 0x18d431c83bd03da 0x8440968299027a 0x38c0bd835b050e 0xb1c001828f002e)) (q (w 0xfc094806b00ca 0x204026802b1656 0x5cc074813882db 0x121458741398226) (w 0x81c3378aa50b2e 0xb1c12f834b051a 0x5ce09c80810252 0x6c3df847f07bd))) (q (q (w 0x6c00b81728037 0xac026816d0272 0xfc036806b00ca 0x67c587416d9656) (w 0x81c3fa82191096 0x6c00b825f051a 0x1ac03282c70272 0x21b200dc12900da)) (q (w 0x5ce1d28289032a 0x26ac0b9846f10cd 0x46433087c50f86 0x7b411688a90712) (w 0xdc425d83bd03be 0xd6c0968299027a 0xa3c3f8801701c6 0xc040816d0036)))) (q (q (q (w 0x1b40358065058e 0x134595803f0252 0x15bc192401b8056 0xfc094801b0233) (w 0x54c0858b648037 0xfe1e183b307a2 0xbdc11882050b59 0x194067897703da)) (q (w 0x62c0e3808a8253 0x3a43f8808a82db 0x14a41d28b3a8117 0x1f344f583fd0152) (w 0x85433081df0f8a 0xef403082db0e32 0xecc169808b058a 0x3ac0a980e90a4a))) (q (q (w 0xb1422f408b8786 0x4a61d981288153 0x5ce49982091491 0x1814022849f087e) (w 0x89c2828011030e 0x278c4f586db0a52 0x8ac3e287cd0f96 0x1c6410a8661043e)) (q (w 0xedc31882b105b6 0x2a43cf8129053a 0xd4085808b049e 0x32407580e902a6) (w 0xecc1e1816d007e 0x197c067852505a6 0x8640b0886c8023 0x8ac0e7404582e6))))) (q (q (q (q (w 0x3a414c84bb043e 0xb1432e85010fe2 0x18c4145824f0562 0x197c29280110d7a) (w 0x1d6c022408b819e 0x1e7c12787190116 0xa7431882c50516 0x197c35e80cf0006)) (q (w 0x11629280110102 0x62c0df81c702d5 0x1e341a5824f078e 0x11406781130e32) (w 0x20432f85250d7a 0xac595801b0022 0xf844af4011809a 0x1364022c9350037))) (q (q (w 0x25e2045c02b0022 0x44015808b09b2 0x215405487a28117 0x21dc07580e902a6) (w 0x14a40c58513007e 0x257c0b387790a66 0xf0c49a89790906 0x22c04083b309b2)) (q (w 0xac02680110a4a 0x22e32d83ee807f 0x1b412480990161 0x12142be880d0c3e) (w 0x1bb420f85c708e6 0x265c1ee87e507d2 0xc9443b895f0102 0xb1c07481bf0272)))) (q (q (q (w 0x26604589351156 0x293c1ce8bf70811 0x1e443ee89690b66 0x15f40fb8a4b1356) (w 0x1d7451b804b04f2 0x28ac17b82310eae 0x324071812715b2 0x94c0f681f10526)) (q (w 0xc1de89770712 0x19bc0d888771156 0x12141eb404b926a 0x2b64064872b101a) (w 0x1a1c3bc87d913de 0xf74025834b0daa 0x24d433781b110ee 0x6c443b8109036a))) (q (q (w 0x1214281404b8cde 0x38440685130c52 0xb9c0c581c710ee 0x20417a86fb064a) (w 0x257c45583a30226 0x302054c935058e 0x1a1c3ec89ef0f1e 0x25dc2a285830696)) (q (w 0x197443b81b712d2 0x12c0d886350c8a 0x21544af80a90cde 0x22c49a88ab0132) (w 0x44015803f058e 0x6c443b403f809a 0xf0416d89228097 0x1214552408b878e)))))) (q (q (q (q (q (w 0xb34033880d033e 0x444af404b8096 0x4b4025885480cf 0x12e33780eb0696) (w 0x107c04cc7e5132d 0x21dc054c59b07ba 0x12c0148935059a 0x3ac008804d0056)) (q (w 0x71c45b82b68097 0x65402d8c3e8183 0x166c1ee80c1101a 0x9ac16688770a26) (w 0x101c0148251126a 0x12c04083b306de 0x13401580eb03e2 0x12e00888ab0016))) (q (q (w 0x16e1ee84851469 0xa4c42a80c9033e 0x4449a804d0532 0x4140858a2a8183) (w 0x166c1ee813081c3 0x24d400580c103be 0x2034026803f00ce 0xf7408840c18022)) (q (w 0x1a1c3ec8a8b0b36 0xd2c1d980810cde 0x24d4005880d0182 0x134008803f00ce) (w 0x282428281f28183 0x114c3448c6f030e 0x12943c78715011a 0x21dc39f87e50c5a)))) (q (q (q (w 0x2a436a83870fb2 0x215413b866f0d0e 0x4b414683450102 0x25c4001834b0766) (w 0xf742cd81c71156 0xb2c1b786bc811b 0xcec38a8977017e 0x27bc3c78150820b)) (q (w 0x38c0448a2a8217 0x104c02782cd0162 0x25a4207821708e6 0xac0e380e11156) (w 0x6a456e41298022 0x267c2d88bf70c3e 0x1c1c39c81290ab6 0x171c2ea841b0e26))) (q (q (w 0x1a8428285e90446 0x20435e866f1306 0x25c41d181130006 0x1de4230873f0136) (w 0x94c19d810b0fb2 0x2fc1c48a4f0582 0x22ac29281050486 0x23418987e502de)) (q (w 0xf74005859b01c2 0x12c49a804d0182 0x44015803f00ce 0x18407482488253) (w 0x4a41e183251456 0x41412182c1017e 0x71c04688ab0a4a 0x12c49a80e10182))))) (q (q (q (q (w 0x4401f800b00ce 0x25e2030c02b009a 0x14a40408483064a 0x18443b85130152) (w 0xf7404683130ef2 0x38406081c70b36 0x22ac033804b126a 0x2c008804d0056)) (q (w 0x4601584d9007e 0x27bc541840317e5 0x2dc3e987d91326 0x19bc28684a30d0e) (w 0x25f41a58011126a 0x254008402b8766 0x1dcc2cc801c807f 0x1704008404b8ee2))) (q (q (w 0x18dc3248282809b 0x24ac19e893280c3 0x19c38c801c80cf 0x5940a3837280cf) (w 0x24a42878866811b 0x6442418a648153 0x14dc422839501fa 0x4425f844f01ae)) (q (w 0x3063878928817f 0x1c405f410581be 0xec205fc0810022 0x21da094c9510cde) (w 0x2e144374131930a 0x872098c1310002 0x1c3c09887eb13d6 0x252a098c0110a1a)))) (q (q (q (w 0x21ac0008519057a 0x4a4008813112a6 0x4405f8067017e 0x110c076808280cf) (w 0xa9c0b2802f04d6 0xa4c33f815b0486 0x19a45464083837e 0x564318815314f2)) (q (w 0x6fc14981d707a2 0xb6c20b82ab0106 0x9ac04640bf8076 0xb6c05f81bf0526) (w 0x20c35e803b082e 0x1ab426e408d80ce 0x12fc0338083011a 0x226c43340678022))) (q (q (w 0x50c046c7f50107 0x2fc2108934817f 0x136c05fc011097e 0xa4c0eb838f0102) (w 0x2fa033c0670392 0x75c1c780810076 0x50205fc1c90526 0x25dc0a9863102f6)) (q (w 0x7b41e884c70e2a 0x19c14981d700c2 0xec0c4803e81db 0x3b40c4413181da) (w 0x5061b389488273 0x1cb40a3c36712a1 0x5464c387650282 0x24ca0acc70f01bd))))))))) (q (q (q (q (q (q (q (q (w 0x252a082c65f020a 0x5040a8850d00f2 0x77c014812b01e2 0xb6c33f86ad0102) (w 0x3b400580010bca 0xfc0da8131020a 0x44149813900ce 0x200c15483028053)) (q (w 0x50203cc9511296 0x13c03c879f029e 0x54c08382210256 0x42f281050052) (w 0x4c40bd8139007e 0x19c0da80ed0016 0x1adc04540298022 0x4425f84dd0076))) (q (q (w 0xd32033c0290526 0x31422c80d703f2 0x197c00084bf00ba 0x12ac51d405d8016) (w 0xe2402e808105c6 0x1adc16d82c3077e 0x6d401f803b07de 0x12fc1d180670316)) (q (w 0xa4c0eb83710022 0x2a1c494403b8052 0x2fa01fc01110d6 0x1aec055867f05b6) (w 0x75c014803b0392 0x50c21040298526 0x16743c6403b897e 0x40202ec9351266)))) (q (q (q (w 0x1740a189710a0e 0xd2c00886bb0d72 0x62401483b30102 0xec45582d880bb) (w 0x440a1828b051a 0x18c44a0808c80cf 0x44033888d126a 0xecc040828b051a)) (q (w 0x62402e84db0052 0x21240c7880280bb 0x10da033c7f110d6 0x1ffc337850d1546) (w 0x4b41a58011108a 0x1e649483b30102 0x252a045c59f0039 0x22c4a9800108ee))) (q (q (w 0xf1414e86310016 0x2d0c43589dd0e2a 0x440898003129a 0x33c145828d0696) (w 0x20402e80790c12 0x1e45e680290766 0x1741d980810022 0x285465540798052)) (q (w 0x2d0c435408b897e 0x644171408d8116 0x23205fc8450672 0x71c19d82ff0712) (w 0x4430480cf00f2 0xa41d980810696 0xe426e407980ba 0x2fa01cc011097e))))) (q (q (q (q (w 0xbfc4948389097e 0x4b4008888d0676 0x17401483b30102 0x21aa05fc1c70136) (w 0xf141c4808b150e 0x4b41a581290596 0x17401483b30102 0x4405f81c700f2)) (q (w 0x2c02588aa8117 0x76c44e80390002 0xcfc00b800d03b2 0x71c045833b0986) (w 0x17400881130136 0xac4a9403980f2 0x12e2d1801c8057 0x9a438a8185028d))) (q (q (w 0x10a4139408b8002 0x74025857d0016 0x44089808b0056 0x174014828b051a) (w 0x24ca025c1b500f2 0xd1438a83c50572 0xa340da804b111a 0xffa025c0790052)) (q (w 0x441d980810696 0x19c1d98081007e 0x4b402e80390096 0xd2c04640398052) (w 0x21ac1ca83b30102 0xfe02e80290022 0x2114433866f0361 0xecc040812d179a)))) (q (q (q (w 0xfe008803f0052 0x4432f805d0129 0x82433180de8097 0x400885e5179a) (w 0x20400580390d6e 0x174025802b0766 0x7bc11c40798052 0x22e081812302a6)) (q (w 0x22c395879f016d 0x1adc03c84c70cd2 0x19bc286804b0056 0xecc040834b0022) (w 0xa401c83b900ba 0x176c3e9402b807e 0x24a408086870016 0x17ac337858907da))) (q (q (w 0x435b894b12a2 0xecc040834b0022 0xa4015894d0072 0x12fc02e84dd00ba) (w 0xc1c23140298022 0x26ac54783b50982 0x17ac2c3866f1496 0xac3e186608057)) (q (w 0x4419980810b0e 0x3f428c87c88057 0xac49980ab10ce 0x440a1811303b6) (w 0xe6055803a8057 0x4426d893512f2 0xfe015811303b6 0x2f1c28a851701c9)))))) (q (q (q (q (q (w 0x24d425185eb057a 0xa401584fd0102 0x136c01f8011097e 0x241c1e687768057) (w 0xefc43387ff0712 0xc940fd81b5038e 0x53404083b30d62 0x1634387850d1266)) (q (w 0x76c00183a3126a 0x24a44978a270226 0xfe008802b0052 0x44c0ed81250649) (w 0xe245e9404b8052 0xce40da819f030a 0x20433781b110ce 0x143449986b70096))) (q (q (w 0x289c08981db0e1e 0xfc008802b1252 0x9fc06a403f8052 0x173c4438a4b1356) (w 0xd8c1aa87570a2a 0xaf42c48241162e 0x212453d89a707da 0x128c3378121129a)) (q (w 0x3a4064800300e2 0x4401f802b0052 0x61417c87148097 0x25fc28c886b13a6) (w 0x25444d387571326 0x76c01480c915ce 0xac01f84a30226 0x176008804b07da)))) (q (q (q (w 0x17435b8ae712a1 0xa4064804b07da 0x12e008803f0056 0xa406483ed15cd) (w 0x254a02ec011007e 0xfc025805d045e 0x255a015c0110056 0xac1638237040a)) (q (w 0x11fc005871900ca 0x38c07585970b46 0x2a01fc57d0052 0xe4008404b80ca) (w 0xe601f85071156 0xe44a9865115cd 0xfc4d389e30ef2 0xe600880290192))) (q (q (w 0x2e428a83eb01c9 0x128c5fb80dd162e 0x1f743ab89ab1326 0x1c433789a7146e) (w 0x1084055897900bb 0x22ac06484bf0006 0x254c01480e910aa 0x4401c801d009a)) (q (w 0x32bc2ee892a803b 0x37c2ce81d30102 0x74015892d0022 0x223405580828073) (w 0x74c04080391266 0x24b406f8011007e 0x12fc26e802b003a 0x1744b3401d8022))))) (q (q (q (q (w 0xc3da886f0156 0x1d5c4c9811304d2 0x213449680c9134e 0xa4074801d0002) (w 0x24b2014c0110056 0x12fc22c8081179a 0xa44a580110cbe 0x4600e80010056)) (q (w 0x1fac2af855d1379 0x1da42f18ac50f36 0x14641ca83570eca 0xfb416a84a30f6a) (w 0xcc2c48950803b 0x44a581d1000e 0x744358a2d129a 0x413484db1296))) (q (q (w 0x19bc1b380110226 0x9a003c01108a2 0x197c003801d89b2 0x1c038801c800f) (w 0x136425a40078cbe 0x13643878026803b 0x104494865f01be 0xd32014c007003a)) (q (w 0x219c05480fd04b2 0x114415985ab058e 0xfb449585450b06 0x10449480291266) (w 0x9c00e86ad01be 0x9a432f801109b2 0x7600381130002 0x237c1c4818b04cd)))) (q (q (q (w 0x17a44c1848d0c3a 0x198c01088450a1a 0xb1c50c829b1252 0x9a400885ab09b6) (w 0x7434081130002 0x24ac2c189330d6e 0x114432f800701be 0x136c060401d8022)) (q (w 0x1c06f84d9004e 0x2a003c01d0cbe 0xd421f401d846a 0x21544f189eb1436) (w 0x265c65687e50fd6 0x144c0038971072a 0x2a92014c0110192 0x173c646402b8336))) (q (q (w 0xe6000893c8067 0x24e404084a3014d 0x1dd201fc929089e 0x17640054041863e) (w 0x176170836a809b 0xdfa032c3a700e1 0x125c2e14079837a 0x20e2b781fa8103)) (q (w 0x45a045c2d302ad 0x1644112408d8bee 0x21614a8084812b 0xfe204dc27d04c5) (w 0x16ac00540a78126 0x2e615d800a8153 0x2a05fc2bf0015 0xac400540c183da))))))) (q (q (q (q (q (q (w 0x33e162800a818b 0x2a06ac2c70015 0xb2400540d78b4e 0x3b615a800a81bb) (w 0x2a036c06d0015 0x1a4005406b80d6 0x18e031800a80d3 0x2a078c1ef0015)) (q (w 0x80c00541018402 0x416102800a8207 0x2a083c2330015 0x8dc00541178462) (w 0x4962c1844a8017 0x4a618d80110499 0x15144908a4d1629 0x1b541778ad88263))) (q (q (w 0x4e61ee89e3074a 0x13643c383ed00c9 0x1e2426d87bb0ee6 0x28ac00080070eea) (w 0x4a640380658252 0x1943d4851d0ee1 0x41a0a0c0010f12 0x7dc30e88df04da)) (q (w 0x5043b941478bd2 0xe0402041419456 0x1943d481530152 0x5043c3865b0252) (w 0x1943d483231456 0x1943d483270083 0x20ac00388f280cb 0x12c03241418002)))) (q (q (q (w 0x31e09e80c6829b 0xa4a09ec0dd08ad 0x13da0a7c0eb01e2 0xfc4244151800e) (w 0x7201fc0c901d2 0x115a0abc457142e 0x4d20adc0a9017e 0x25241ee8921149a)) (q (w 0x82c025815b12a2 0x1c4000894b03ee 0x41a09ac23f1252 0x212205fc0a9017e) (w 0x7841d687d308b6 0xe3405f8951062a 0x44a58895026a 0x19bc11f800711de))) (q (q (w 0x278205fc92900e2 0x40402041358b12 0x98416d817b04a2 0x23bc32f8895007e) (w 0x12fc18a82ab000e 0xfe05f800711de 0x2a44a8832b1291 0xb3c020804b003a)) (q (w 0x1c477865f0556 0x1c4000894b07da 0xfe0a8803f1252 0x4c43c5830f0da1) (w 0x15142c1839b162a 0x128c000894b1292 0x1060ef892900e2 0x186c038403f807e))))) (q (q (q (q (w 0x55c05489511292 0xfc004806b0082 0x23bc000894b1252 0x1c0794009800e) (w 0x4447740098012 0x244a983210636 0xfe18f88268013 0x29aa020c0690279)) (q (w 0x40c3a840bf81aa 0x6403240f381ae 0x23aa007c00f002a 0x7241e3401580de) (w 0x12c03581288033 0x4a645988ea8203 0x106a098c0091271 0x23c007413d85e6))) (q (q (w 0x340098064811f 0x31445f400d802e 0x1262009c1c5078a 0x2cc1e48275087a) (w 0x4c4413401780f6 0x3b4081800a80f7 0x4441440ed81ae 0x4c61a986728207)) (q (w 0x54a081c10311e1 0x103a0a8c06300d2 0x1ac405f41538e6e 0x5f404780b0817f) (w 0x6d41bd408f835a 0x123c0074157801a 0x3e06e817d011e 0xb340b481370201)))) (q (q (q (w 0x56e258890e811f 0x132007c1ad001d 0x17d400241618cb6 0x10ca002c51108ea) (w 0x162441541698c92 0x88403c806482d7 0x5b6031806480f3 0x109a0b7c9ab13f5)) (q (w 0x276441741738bd6 0x34128417b88ea 0x616006871482fb 0xd120c3c00d10e5) (w 0x344824189801a 0x6460068940831f 0xbf20cac00d129d 0x3417f419f801a))) (q (q (w 0x6d600689948353 0x92a0dbc00d05a1 0x341cc41bd801a 0x73e00684b28393) (w 0x2aa0e8c00d0675 0x3400940ab801a 0x1b742ad872e801b 0x7a422b805f0b5a)) (q (w 0x4e01b804f03be 0x189c1a881c105d9 0x4c58a82f10ab2 0x1184284880d019e) (w 0x247c25f852907ca 0x1b6416a809d0226 0x1e443ab89ab0ec2 0x2c744f187790db6)))))) (q (q (q (q (q (w 0x1d7434689170906 0xf7428380db15b2 0x215449a897912be 0x4e18b895311f6) (w 0x24d44be801b12f1 0xeec18a80128037 0x65401880848027 0x73c1e3812b022e)) (q (w 0x3540e3806d072e 0x65401788b68063 0x73c1e380e1022e 0x71c0368031072e) (w 0x2b644af403181aa 0x257c24a8778806f 0x121449a80db0a56 0x21dc40680670a26))) (q (q (w 0x215437d81570062 0x23ec009809d12a6 0x24d406d80368027 0x25f447f87d913de) (w 0x135c18b88550026 0xa02009c315013a 0xd64506403188ea 0x424257813709a6)) (q (w 0x6f40af83c8806f 0x29c049849d0302 0x404166805f9436 0x4c0df8521006e) (w 0x402033c09d0212 0x190c08482cd1616 0x49c02f40858c8a 0x6fc2908067010a)))) (q (q (q (w 0x17e04e81090026 0x77c3ab85c50039 0x324093805515b2 0x3094047895f0b5a) (w 0x25e42f5858900be 0x27449a81bf12d2 0xda200ec01306fa 0x6141e0405f8a26)) (q (w 0x31405c818f00cf 0x74049c6bd030e 0x254c241805f10ee 0x6fc4b489790bd6) (w 0xc5c47d809d0026 0x9bc50d401d862a 0x257a053c9710192 0x1a0c1af899f0baa))) (q (q (w 0x1f744fd8a4f0262 0x247c3ab8a371356 0x275c23041178cde 0x1b944c14131905e) (w 0xdc4068505090a 0xb34042810100da 0x4c449a8117014e 0x4c05f897d0cde)) (q (w 0x2da08bc969013a 0xdc4068505090a 0xb34042810100da 0x1a1c3ec89ef014e) (w 0x45c1c483bd0696 0x4c449a80d5037e 0x4c05f897d0cde 0x38201bc969013a))))) (q (q (q (q (w 0x1b4059812b00ee 0x1bb42398485101a 0x24d401b88770052 0x2fc4be80d5037e) (w 0xc5c47d809d0026 0x135c4a9801d062a 0x4141fd401d813a 0x12bc08082cd1436)) (q (w 0x1f3c1fb84d30c96 0x7432e80130a3e 0x54a014c09d11f6 0x1d742888c3b0d1a) (w 0x23c0648ad9100a 0xf74014843109f6 0xdf4256895f0a0e 0x156c4b8891f097e))) (q (q (w 0x6fc4bc8483003a 0x27449a801311f6 0x23ec0df89530126 0x257a014c09d0026) (w 0x1ddc4d5898d0cfa 0x21dc2898529072a 0x25e42418029006f 0xda014c953126a)) (q (w 0x25e424180290212 0xc5404e893512a6 0x286c082800a8053 0x1fc28f400b824e) (w 0x5f423681650302 0x2adc32680f3031e 0x12143768877026e 0x1b425780c7101a)))) (q (q (q (w 0x197409581010096 0x2c05f897d037e 0x7406b88fb01aa 0x203201bc09d0026) (w 0x63c01784850876 0x21dc07684570dda 0xdc08480e10246 0x35405f897d0016)) (q (w 0x35c00988fb037e 0x254c18a801d013a 0x27426b83170052 0x153448487168017) (w 0x172c52589ab0e92 0x231c3ab85110a12 0xf7456c81e7100a 0x17ac2a280550906))) (q (q (w 0x20c450c88271052 0x418c882d1056 0x135425f800301a2 0x196c356866b0afa) (w 0x142419640138ca6 0xf741ec877d0a22 0x222c299801d8292 0x21042418ab90bd6)) (q (w 0x23ac21788f311f2 0x4c4738271103a 0x1a0400084bf01a2 0x6bc05c80668027) (w 0x17ac02f4029830e 0x120c18c882b1026 0xdf4356802913ca 0x242405a402f8002)))))))) (q (q (q (q (q (q (w 0x4c01780e6806f 0x311a009c4d501ee 0xc54009402f819e 0xc6441140138016) (w 0xfc40fe81348097 0x174407286ef0086 0x323409885091876 0x17ac337812f0066)) (q (w 0x20b4415816b106a 0x12c241815b0632 0x4c00589e50002 0x4e00584d501ee) (w 0x120c299801d1469 0x4e18b8012803b 0x16f447a838d02e5 0x16544ab40438b6e))) (q (q (w 0xdd456c404b8b12 0x91c64640679252 0x1de2e48bf90bd6 0x1fe4ab83e11259) (w 0x4e00584d90025 0x15b2042c3190281 0x180c56c408f82c2 0x34418c8a191022)) (q (w 0x39c06a86b7030e 0x4c0478337097e 0x4e404c40938016 0x160c18c8a191026) (w 0x21404783370126 0x2160058013097e 0x171c083839f03a9 0x1e4456a839d03be)))) (q (q (q (w 0x19c2c183dd0eba 0x13544a4894b1252 0x2a400080d50d6e 0x4c25f808504e2) (w 0xf422b40138016 0xc5c009403d820e 0x2e00584d9062a 0x3601481c90019)) (q (w 0x20342fd81990239 0x19e03480648027 0x21647f899b152d 0x61c01480c5031d) (w 0x23e05c817c8053 0x2c4a283671269 0x23ec037801a8127 0x257a00dc09312a6))) (q (q (w 0x1b643dc82f10a96 0x150452987610eae 0x19bc49a84a301b6 0x25f416a800b128a) (w 0x6403788550696 0x27400d86bb01aa 0x6647d809312a6 0x64014803b1269)) (q (w 0x251447d801b0d76 0xc5404989530016 0x660498953008e 0x6e4be806f11f5) (w 0x213201dc3611549 0x1ea049c8530e1e 0x21442340998632 0x123404940859286))))) (q (q (q (q (w 0x64000800b010a 0x211c241803a810b 0xee4a3866f1286 0x1434042868512f5) (w 0x2c01d80190002 0x1c3c18c82e4810b 0x279400c800b07ea 0x2740058098813b)) (q (w 0x20940cd803a813b 0x274042403b908e 0x66c3a186aa810b 0x2c01d8093010a) (w 0x26404e80190002 0xc54380403b8016 0x9c00c80070002 0xec01380090016))) (q (q (w 0x2c08f40098016 0x20b400388f48077 0x208c00388ea810b 0x1c18a88408127) (w 0x26618c80191022 0x182c1fa807d0029 0x1f600c85250016 0x2aea04ec0271049)) (q (w 0x64003882301a2 0x1f41b0800b013a 0x6203ec0090632 0x1f40048319170e) (w 0x23e400388308013 0x26418a800880fb 0x2661fa89468013 0x502049c3190125)))) (q (q (q (w 0x27400c83150e1e 0x29e005831900f6 0x29c00c831500f9 0x1c409407d8632) (w 0x24c00c400790c2 0x2e1c35c800c8127 0x24c01d849b000e 0xc6400c800900fa)) (q (w 0x24023807c8013 0x14440bd4009862a 0x64411f803c801b 0x1adc47e403b86da) (w 0x1a40b6403d8d52 0x1f618a809280d3 0x272049c4db1045 0x1f4005831906ce))) (q (q (w 0xe6c01d8616814f 0x27440e80d51052 0x20ac05486b500fa 0x2c053807b09b6) (w 0xc6400c80010012 0x29c03d8047062a 0x1c72004c00b0632 0x22005c2ad1872)) (q (w 0x1bc47640098636 0x5600a89368033 0x23a00cc019128d 0x1bc41a403b818a) (w 0x30e4206874880fb 0x1202047c6af17ae 0x24e2053ca0905da 0x5449440198032)))))) (q (q (q (w 0x2ce18688ec802b 0xc8405ac36711d5 0x14e029842a816f 0xaf205cc2e91065) (w 0x29441240bf8a32 0x940d08bd2814b 0x96038850d071a 0x32c0c140c5926a)) (q (w 0x3460c98144818f 0xbec02f8185000d 0xecc0bf85eb078e 0x20740a0840b0d5a) (w 0x1c404c40078012 0x61c17d818480bf 0x240d786ad02fe 0x36e190893481af))) (w 0xa32070c0090429 0x2414940e78012 0x38e00480e281db 0x75c00901d5)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,67),(2,463924093235216416),(3,5050716178065593704097111473651736),(4,53),(5,144295842390943899795947287872938826858512),(6,549495785898237984),(7,72845824128356207287140392),(8,12953264180),(9,693321380713831802080573177876),(10,68176164061248),(11,39881383598817348051967330852317307016),(12,963838496421363776),(13,1117016410968490048),(14,2515298598550983027577117781262356),(15,37783433354946641343520793),(16,14130768967046565470295),(18,53332153114689),(19,117658012811350),(20,1153027618150522920),(21,37783433305404295186980889),(22,34156213174254881670037540),(23,9445602263832003223592),(24,12101532543346071429188),(25,4612194982366798282829),(27,520012603435184742363843019725194291118096),(28,136903559790678),(29,106115355779112),(30,1157562009606127680),(31,123155503644737),(32,8892375568811239186472),(33,7084058689893212938320),(34,136347831435377),(35,1843241),(36,15090976935049859096580),(37,15435964521),(38,1139547611433148456),(41,12101532543344124960775),(42,463926292660912148),(43,68725986828319),(45,3726679198784576192529),(46,1139516821147476115),(47,136903559970901),(48,138001326964788),(49,79723788034088),(50,9798992004),(51,657605269384118312),(52,80274080735272),(53,84121834528808),(54,84122371432488),(55,16980385985),(56,8322211925),(58,9335174030108284944436),(59,563012082808447077),(60,48060594296453870786855057),(61,123159664394264),(62,1013416029232005144),(63,126452226728038),(64,8892344059556766269576),(65,1139543209829343284),(66,136896378830872),(69,1139508572796952628),(70,549496336056885295),(71,14943448025054197596192),(72,29319587432472646057697300),(73,136904297840664),(74,1860043277261791273),(75,8892344059559652221088),(76,136903559970902),(77,14094924818162213330991),(78,117655797940248),(79,1116979577060253781),(81,16980386006),(82,117653516058648),(83,33615797800456339924670011851176018378201472794641),(84,136905372803112),(85,1085491218207727668),(86,60479716868155),(87,9297843639466133823521),(89,9150548892458617929768),(90,105559626539072),(91,105561237233751),(92,136352327991320),(93,10404368998033204142103),(94,12101573076290526978065),(95,62129319895071),(96,95118829191208),(97,37783101313563761341874224),(98,1116958684795822145),(99,1012737714741200900827467948038),(101,15089819494548301324294),(103,106114751537192),(104,4169428084751660736537),(106,132504104607784),(107,1139547607875707037),(109,16643686465),(110,132503030603816),(111,8053899348),(112,134153036513444),(113,10268876947),(114,12581242470353125195854),(115,12953559213),(116,86321931657268),(117,10268876933),(118,12617810068),(120,90718635196456),(125,136352327991416),(127,136353804714070),(129,54979876782104),(133,127246378958641327717777460),(134,14020088513049668362285),(136,12101532540045590077457),(138,37783101291041913840508953),(140,1139543209829204020),(141,4612194981816908365884),(144,4612194978517433884692),(146,42540427933790802859665412420217839641),(148,963875881494577216),(150,106115556941876),(151,4612194981816639930448),(152,67077122302031),(153,111225344864159682825822285),(158,2292174755704676234238833057022001),(159,7464520991307166001646817167876120),(160,136896043286552),(161,123703179010133),(162,4169428084751660744735),(163,633901471333125997792384581671),(166,689131016531509288),(167,846760851511083048),(168,1080944184649654312),(170,187475122143340),(172,540494084201701460),(173,126451421151299),(174,1098981675117879348),(177,4612194981816908103728),(179,15385431296332897361972),(180,1139540462862303411),(183,227057540644926),(184,15237519568273341603862),(185,36876406948852789460729918),(194,106115691282591),(196,106115557081140),(206,279807698175895012607363776544),(207,139100905914420),(212,9445602264931716177972),(216,67076719108125),(218,9445746381770133455005),(219,1153045212618285108),(230,136903559659585),(232,1153027618150424628),(238,77378373619193386508279909),(241,702645111263600673),(242,1603336999258103813),(245,10773132750418941878276),(250,20771641868176076345114081326856044573),(255,126454038577217),(262,4612194980716322463769),(263,4612194981816908365865),(265,85772108734599),(268,563016480653484084),(269,4169428086951824900127),(276,117660630057046),(285,1585329197751181337),(286,1751958533056086060),(290,210014909087809),(298,13134550210374361554989),(306,139102583783488),(317,34155733455306929922613268),(328,8301741982433502363700),(336,9445602263833278521502),(338,4612140935321771155488),(341,16712114228),(361,16980549684),(363,229252201406490),(365,12550823988),(367,139100905775156),(372,105563317805080),(373,138555177050236),(380,9445818439363969941556),(392,968361341596360756),(393,126037453139026698543071284),(404,3837386691424822001696),(407,752686888506613150203798298633),(410,114852564837673213243015196),(414,5460799262299486199860),(417,262474421304676029165612883972),(419,105561237299264),(420,9445872513898734166068),(434,262462633392378466706752110620),(435,6510272597),(443,1139516820543406132),(444,123709487513700),(448,9187586566722411831348),(449,6936691930377273630772),(450,194071990353982),(451,4612235513112969232444),(453,210014103412795),(461,463926292795531286),(462,1603340847884836949),(466,1878058225996832804),(468,1531279404347662361),(473,139101174472756),(485,139098758209588),(486,1860043277261791294),(487,1098981673708707892),(489,8276163990502839726534314276036674),(490,9445818439364976550033),(493,8855139800492855173141),(496,68727060865109),(505,4612235510914549817373),(506,139104932773974),(512,126457663250566),(514,1080950232232017972),(517,138546787024920),(525,15053020595190753755202),(526,123160135065756),(527,126035128849273411139567668),(529,136903560527958),(530,139102583193686),(534,1607840598012960793),(535,1080990367291875392),(538,114860939934234693262360653),(550,1585320400517324825),(558,12885893220),(562,62870636594538024132477063),(565,12886147193),(568,10201538644),(572,136352327270425),(584,1117016417008582684),(589,5839167519),(596,1117016417008877632),(602,16913186940),(608,108202919607636519708975187),(616,193520556580881),(625,16644243543),(630,193520556302361),(659,32039670540121858879045636),(678,13208377720715449483311),(681,131951596871792),(688,1035933475532513344),(690,14093875484396838723671),(698,1612349146651205673),(711,4612194981816908103740),(727,16980295780),(732,138551351017497),(733,15385052987366054330388),(752,12101532542246559785030),(753,3514711),(764,13503521126143398363182),(773,138555176222816),(777,10201366593),(785,139102583488540),(793,6973432276892619808850),(797,136904297971736),(817,4612181471567916310615),(839,1612345298226176041),(868,1787965337157812228),(870,1823994134176776196),(873,563012082606989343),(874,1878069769795043388),(875,15385071003414905397316),(880,1540287703248683030),(883,3547409),(887,32039854985043497655459884),(891,3547417),(894,3350811),(895,1842030525603495980),(904,391859898905968660),(907,1819512527466643500),(911,123615026459538941398024208),(921,34155881083312062117453853),(925,1612350795918647337),(930,1878069771674361941),(938,1616859343012642866),(951,1896082519909613618),(967,3449189),(970,7221260807318735326679160785797124),(973,3481959),(981,9150287705672744869909),(1002,16644571177),(1007,210015110283329),(1093,3579051200253008257049),(1099,4219216619733235869011128433573952),(1104,563012082741321825),(1105,12885721113),(1120,188023401308247),(1123,279807698323500494243930701892),(1135,77380550699847784445903020),(1156,25636487227),(1160,1531270607113789465),(1161,5866753748655930482824),(1166,3837359660480470450184),(1168,1612345298226176038),(1223,3416421),(1224,3800484194429417340950),(1228,3416445),(1231,33551491928950896100589612),(1234,1720442135448969278),(1237,3383679),(1252,563016480854884414),(1254,126456722931737),(1262,869283245211238424),(1265,3416405),(1269,3514721),(1275,1535780805556174880),(1282,4612194981816908087334),(1292,136894969708568),(1297,229254953082962),(1307,3514709),(1316,13577312605488242499632),(1317,3383655),(1319,210013231210558),(1322,1531271707766267929),(1325,1720443783642538049),(1335,25502392380),(1346,3449175),(1349,3449161),(1355,193521630584926),(1357,105558821085248),(1367,15033630807),(1369,9335047910074916995096),(1372,864776896871931929),(1381,3514697),(1384,186923755413586),(1388,186923755413524),(1401,36876296205328605363290134),(1404,13503521126143398363185),(1411,4169419077552741859360),(1418,13134550210374361849892),(1423,9150301217023463555192),(1431,1139547611433074881),(1434,549492487161888800),(1436,12885590041),(1472,4612194981816907989030),(1475,1121520015158804504),(1504,138546787295301),(1513,563003286044000288),(1514,53332421361696),(1515,193520556793888),(1528,1711436585461653564),(1532,208915598811237),(1541,12101532540045589946385),(1547,210014103388219),(1552,31435650401713008196976648),(1564,14942340134597927993410),(1588,272378244514564324466885181462),(1604,1585320401457127453),(1606,4612194984565888835664),(1607,4612194982366798454864),(1609,36876406948852789460844624),(1617,27918278760),(1627,34156213156237183216386080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xaaa079c00903d5 0x2416940f78012 0x41600482da8203 0xb7a083c0090765) (w 0x240c441178012 0x48e00482f8823f 0x6a2093c009033d 0x2418841358012)) (q (w 0x4e60048312826f 0xd220a4c00902b9 0x2403a41538012 0x55e004821880eb) (w 0xe0a0aec0090679 0x241b2415f8012 0x59600483ce82c3 0x6da0b5c0090795))) (q (q (w 0x24148416d8012 0x5f6004879482f7 0x102a0bfc0090669 0x2408c41838012) (w 0x61e00483808233 0x7d2041c0090105 0x240b341898012 0x63e004841e82cf)) (q (w 0x3a20c8c00903a1 0x2409640e98012 0x6560048404825b 0x22a055c0090155) (w 0x24008408b8012 0x42e004810a8023 0x1820ccc00906ed 0x2407840618012)))) (q (q (q (w 0x30600480c081e3 0x40a0a7c009029d 0xc8447c40098012 0x23cc00084a88207) (w 0x6a6193807a833f 0x1c5a0dbc4d71065 0x24d20dec2a3053e 0xe44a241bf89aa)) (q (w 0x23ac00888228073 0x71e190809c8383 0x11e20e4c0db11d5 0x4ec00741cf863e) (w 0x43c04480630302 0x45c09c400f835a 0x226385817c80c7 0x14b43bc86291445))) (q (q (w 0x4dc03c410f966a 0x69c43b880d0212 0x53203cc0e9032e 0x4dc0d5812b00d6) (w 0x43c28988770212 0x257c0e480e900f2 0xc844198953071a 0x152c044406b8faa)) (q (w 0x263c1d286d70d9a 0x1de406c80cd00a2 0x1214268805b123a 0x119203cc3dd0342) (w 0x3ac048806508e6 0x6cc09580c901c6 0x282036c0dd00da 0x1cc2fc8af9050a))))) (q (q (q (q (w 0x14436485270f4e 0x91426983e70822 0x2b4432e86290942 0x278c4d58a8b12d2) (w 0x36406685830dce 0x1e0c3bc87770ef6 0x1214268805b00f2 0x25c44bc806d101a)) (q (w 0x4244af83dd0342 0x13c489880c80a3 0x9ec48e80790192 0x42402884830b2a) (w 0x1414289851110ee 0x21540d083dd021e 0xc41987d500d6 0x254c0e4895f071a))) (q (q (w 0x60a028c31f0642 0x19840ab87c500c6 0x23ec47883471536 0xb5a02dc0510392) (w 0x1c2c11e808f0296 0x49c07982770e12 0x2b64011825d0696 0xe9436b813913d6)) (q (w 0x1f143e6818313c6 0xd1c54d866102ae 0x23bc42088f511e2 0x23ec001805b0faa) (w 0x14423c81c900a2 0x6141de402381fe 0x3b2028c12d035e 0x16e0ca806501e2)))) (q (q (q (w 0x1740cc814901dd 0x41c0808011020a 0x18e19380a480bb 0x1ae1b183550dfd) (w 0xf8c2ea81551221 0x8c00884e680db 0x18a44fb8ad08047 0x194078804080e7)) (q (w 0x1fbc2828041801e 0x1de43f284d10fbe 0xf74409818f026e 0x20ac0c180570b06) (w 0x450c881d1052 0x2ce202bc0a909b2 0x228c0c98395021e 0x19418f886080cb))) (q (q (w 0x6941c68bd280cb 0x43c044c8f112c2 0x14b40c78778811f 0xe3447988fd0b06) (w 0x459c83dd011e 0x225a047c0890046 0x1de4294847300d2 0x1fec2c180dd031e)) (q (w 0x23cc47e88eb1536 0x22404781a50346 0x15c0008065026e 0xc7c01e40658046) (w 0x3c0338896807b 0x21843fd813701ba 0x302c2998473063e 0xf40c7873f0ef2)))))) (q (q (q (q (q (w 0x15c59c88a307ba 0x2a407b865b0cd6 0x3c2c189cc801f 0x19428988a30a0a) (w 0x3e011800100ae 0x21843fd81370081 0x144c00781a50346 0x2a402b80650a0a)) (q (w 0x734011400f8046 0x60a007c00f11da 0x954157403d807a 0x1c743ec83af0f1e) (w 0x1e461c8a6f0e62 0xa941ae86d5011a 0x20442a283dd0b06 0x286441688291056))) (q (q (w 0x2f4c33780030002 0x10618f81e3071a 0x106c3ee806b0d0d 0x142451b808d00af) (w 0xea42c182a5001a 0x20744208ab9011e 0x23c447a88f311d6 0xc01e866f0082)) (q (w 0x3c26c86090002 0x3dc054865b0cd6 0xd741c3400d8046 0x197c0068228801f) (w 0x16e40c1400d8046 0x20ac4508830807b 0x23e2020c0011052 0xc7c47888f31142)))) (q (q (q (w 0x1364000803d0082 0x36011800d0846 0x24e401ec4d9007d 0x3401fc8ef0046) (w 0x23c426c8612801b 0x77c2dd87e480cb 0x18407089a50192 0x165434c81690cda)) (q (w 0xe2c527813c80c3 0x11243d887e71492 0x172c0308ab30216 0x17ac1c688c70b8e) (w 0x20c42ca83dd0906 0xc08b8823105a 0x19426c831f0a8a 0x341fa865b009a))) (q (q (w 0x40ff802301ee 0x8c00683f509b2 0x106c065801c80c3 0x17ac340800517aa) (w 0x6741978c20800b 0x8f438b871b1872 0x172c00283910726 0x120c2f588c70b9a)) (q (w 0x153401b40058a8a 0x59c3cb87af0fca 0x120c2f580050346 0x10bc54d88f90a8a) (w 0x23d447988eb103a 0x16c01a84d900c2 0x40b581170006 0xfd4032865b009a))))) (q (q (q (q (w 0x20c2002c023001a 0x172c1a1401d89b2 0x231c583832901b2 0x20441ee873304f6) (w 0x10c26c81e31046 0x742bf85eb0906 0x19432d804d0a8a 0x14011800d07ea)) (q (w 0x7426c882a803b 0x8c00683f50002 0x136440e401d863e 0x210447c84831116) (w 0x1400e88eb1536 0x341fa865b009a 0xf447740058046 0x8c00683f5000a))) (q (q (w 0x360548186800b 0x1440a880c1002d 0x6e4067812d026e 0x2f5c51b8056802f) (w 0x214c0cd891100da 0x202c43a808d002e 0x1cfc3bc8c0b09da 0x24cc1ee8131031e)) (q (w 0x25744b3866f0b06 0x20c448d895112da 0x34008800112f6 0x323c495401d8cb6) (w 0x60a01bc93701be 0x394063403d8082 0x4bc09885090836 0x25644b0866f0066)))) (q (q (q (w 0x29a020c5eb0906 0x1edc377854d182e 0x14242888a4b1356 0x2f4610873d1596) (w 0x1734057880f00b2 0x21e446380170b96 0x15141f083dd12ea 0x4424180d10082)) (q (w 0x25aa00bc0030bd6 0xf400b895707c2 0xd40258483006e 0x4096816500b6) (w 0x3400880f70cbe 0x8c002801d0cb6 0xd6008803c802f 0x24dc5e0888b10ad))) (q (q (w 0x292c4d5809a806f 0xac3bb8cb700d6 0x106c425823b0336 0x1dc01985090b6e) (w 0x17ac0978c8d0262 0xdc03f866f0906 0x12c241815b006a 0x196c0068001002e)) (q (w 0x5e0118005003a 0x252c305858300ed 0x400e80171292 0x2c200bc023000a) (w 0x11cc06781c302a2 0x302c29580871016 0x1c0c39f877902ea 0x144c07a83950272))))))) (q (q (q (q (q (q (w 0x35c0b588750326 0xf740088831020e 0x77c070401d92ba 0xf6c09280550c92) (w 0x259c499801d10a6 0x4418895112ba 0x1ab4083801101ee 0x1c0c58144803b)) (q (w 0x34443640079026 0xce06888668057 0x2a5c524809b0015 0x16dc2e585cd017a) (w 0x1de43cb87af0fca 0xf740b388c70e7e 0x1c01585450066 0x1a0400883a30bd6))) (q (q (w 0x1e2418003020e 0xe5422680730709 0x24b443781930a26 0x4003814112ae) (w 0x1002003c4830746 0x84c0a984d3083a 0x38407686490c9e 0x6140bb81790182)) (q (w 0x17401d83bf078e 0x4407b80010052 0x2e35681070cb6 0x1cfc05e802f1005) (w 0x44413810702ce 0x2c52015c94907ba 0x192407081df085a 0x15140158849024a)))) (q (q (q (w 0x25244a588271252 0x15f400e800b000e 0x5c08386ad165e 0x3dc000865b001a) (w 0x1e00280110046 0x1c002801109bd 0x1e26c8022800b 0x2072005c31d0009)) (q (w 0x14003800b0646 0x44409c873e800f 0xf542c283dd0fde 0x20c4414882b0d6e) (w 0x4b400880011046 0x6443f7400d8646 0x6c439f88130222 0x20a41ee866f031e))) (q (q (w 0x36429340178022 0x1e4c51b8ad115b2 0x11ec31085c7073a 0x204c289852b08e6) (w 0x15d43f785e90322 0x1e5c018811100a6 0x4e40c5877b0e7e 0x41c08c80830216)) (q (w 0x161441680170306 0x1adc008882907ba 0x208c418882b1022 0x1c00680110002) (w 0x141918023000a 0x1200bc03f001b 0x5c00888270646 0xc8c413400d801a))))) (q (q (q (q (w 0x30e40de40178022 0x1ab40c1820f1702 0x4cc09f89090322 0x86c3d687e91026) (w 0x17ac0fc8a4b0f36 0x50404285850e76 0x182419180030012 0x8c00380110746)) (q (w 0x23ba003c00d000a 0x14003800b002e 0x9c1918824800f 0x8c32f8005000e) (w 0x1e22e895e800b 0x12fc49a832104c9 0x140c18071000a 0x140108a5a8017))) (q (q (w 0x1f144cc817e801b 0x19844e48189011a 0x143447a88fb0ac2 0x19bc2ad8003000a) (w 0x73c003800b001a 0x2e05b8004800f 0x2c47d802501bd 0x188a003c007000a)) (q (w 0xf3404587771912 0xc7c1c686451046 0x37c4758933009a 0x17c32f850d096a) (w 0x2e00284bf000e 0xb5c07e86fd0175 0x267c264841b069e 0xfb4460810d0bea)))) (q (q (q (w 0x24ac49785830cc6 0x27ac21a836701be 0x1f9c3f58999150a 0x14343ef83f30fca) (w 0x2d4001866f0cbe 0x2e0058007000a 0x3600283310189 0x23c447d85990251)) (q (w 0x2c00284bf001a 0x5e18e800a801b 0x5c47c807511f9 0x12420d401d801a) (w 0x178c2f081e51182 0x1e7439e878b1322 0x1434347809503f2 0x17d41f685850a8a))) (q (q (w 0x161447a88e70cc6 0x5c478800111e6 0x340058005003a 0x4425f84e48017) (w 0x5e0a38c68801b 0x2c0028011155d 0x160c00b89908017 0x258200bc3ed0a8a)) (q (w 0xd9c0ac401d8b5e 0x2c003865f000a 0x36002800d000f 0x12241e982570e3d) (w 0x5c464980c30fa6 0x8608d857f011a 0x564008807108e1 0x1c005800500e2)))))) (q (q (q (q (q (w 0x20cc2b281408047 0x3243e9815d1356 0x24411812117f2 0x255a012c0110746) (w 0x82013c92b022a 0xd9c497892d041e 0x19bc28680f90006 0x3400080270b92)) (q (w 0x1c1d18023004a 0x6a2001c0050016 0x1e0018005097e 0x254c000839b1295) (w 0x12fc03d80f9000e 0x1400189291292 0xc037845c8007 0x16001893b06f2))) (q (q (w 0x2582003c32112bd 0x12fc00e4005800a 0x13640034005800a 0xc9c49d80091052) (w 0x1e49d800306f2 0x2e19383210011 0x17a40e2812311bd 0xe5452a86a71096)) (q (w 0x21b44f187eb0a32 0x2ac06a87650bc6 0x3e425188f10dc2 0x2a4414892b063e) (w 0x1ad44ab804709b6 0x1c005895f0002 0x257400286810cde 0x39c15040058006)))) (q (q (q (w 0x4426c88fa800f 0x4b404b81b48017 0x3606a86bb038a 0x7626b82e9036d) (w 0xc023800d063e 0x11c006801d08f2 0xc840db401d8006 0x135c40e40218006)) (q (w 0x8e001818300de 0x8c26b81571045 0x2c41940238006 0x2e00280210046) (w 0xf1c0408295023d 0x4740e58135009e 0xea43b086f70026 0x1aec06a81bf0f56))) (q (q (w 0x11c18f80f511f6 0x21540c681130006 0x2c1938877003a 0x135c235400b800a) (w 0x3ec00180ab0027 0xc00584d70156 0x251419080b28017 0x2e00180470016)) (q (w 0x12f42f4816f0ead 0x1c069839511be 0x2ac06a884710d2 0xc7c1ee88ed001a) (w 0x2742128099124e 0x197c35a84d50152 0xc02380050016 0x2c00881028017))))) (q (q (q (q (w 0x250a00ec00b0aa6 0x744bc800309aa 0x57c0a6400b8016 0x18cc0a78b1f02f6) (w 0x12fc05182ea803b 0x23ac06a80168047 0xe6c437401781be 0x1c406d402590ce)) (q (w 0xc143aa8920804f 0x128c2a2839b0612 0x7400784908057 0x19bc49a84a3013e) (w 0xc7c05c80270642 0x11c00584bf000a 0x208a007c3a30006 0xc7c00ec82b0056))) (q (q (w 0x426d80230cde 0xc0058005001e 0x23ec0088832804f 0xc60a181c0805f) (w 0x1c42019c003005e 0xc9c49a88770f56 0x12a400680ab01f2 0x2c25f80330226)) (q (w 0x360138003008e 0x12fc0cf802b11d5 0x17a457980168067 0x9446f8519072a) (w 0x2ac06a80f9000e 0x1a04337801d0066 0x1ad426d80a90046 0x9c00680010cbe)))) (q (q (q (w 0x2c0028003008e 0x23e40088552800f 0x360038979001e 0x34000802b12cd) (w 0x24cc038866f000a 0x71a002c00b000e 0x135400140078042 0x58c1d5858e8017)) (q (w 0x36415838d000a 0xc7c0e3800b000d 0x121c1ca8172800f 0x3e00980028017) (w 0xc008832700f9 0x135400d400f801e 0x3e0018007001e 0x328a008c3270011))) (q (q (w 0x3c19381c10e8a 0x1400380110b26 0xde41f081be8023 0xc002800f0022) (w 0x460038063001f 0x21a40e5800b1001 0x1ae42bf816d03ba 0x19bc00889450072)) (q (w 0x24ec00c88ed0b92 0xc2928007001e 0xc40014007800a 0x1b4c002400b800e) (w 0xc9c005400f800e 0x24c49a400b8642 0x2c003800300e2 0x2c02280048023)))))))) (q (q (q (w 0x18ec00140138022 0x3426d8002802f 0x4c0008011002e 0x1c400a400d863e) (w 0x4600380030a4a 0xc2c52584c10edd 0x46c50287d30fb2 0x1a009cbf10b1e)) (q (w 0x2c017811309c6 0x4c003400b801a 0x142bf85eb0cde 0x5b443640138a8a) (w 0x1c0028003017e 0x5e5c38002802b 0x1ae40ee849b13b9 0x240e08141002e))) (q (q (w 0x1c00280030a4a 0x96c01640098022 0x2b400f816104ae 0x4c25185eb011a) (w 0x67c2e4857f0a8a 0xc47888f511d6 0x143378007097e 0x6ec00780248027)) (q (w 0x14001801503ba 0x21ba007c00701f2 0x83424d884d0052 0x1ae40078957125a) (w 0x1c00180090026 0x2c00080050022 0x18047001a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h28 h36 h46 h58 h63 h64 h91 h106 h108 h114
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,(R Z1814 u100 100),Z2851⟩,⟨⟨(R Z295 u69 69),Z3984,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1142 21),Z2027,Z3158⟩,⟨⟨Z534,(R Z4082 u106 106),Z534,Z534⟩,(R Z1338 u92 92),(R Z2378 u106 106),Z3458⟩,⟨Z772,Z1544,Z2649,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u101 Z1891 101),Z2909⟩,⟨⟨Z377,Z4007,Z377,Z377⟩,Z1191,Z2064,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u108 Z598 108),Z4098,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u28 (R u27 Z1401 27) 28),Z2426,Z3570⟩,⟨Z793,(R (R Z1605 u91 91) u127 127),(R u36 Z2666 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,Z2181,Z3317⟩,⟨⟨Z656,Z4128,Z656,Z656⟩,(R u85 Z1487 85),Z2485,Z3654⟩,⟨Z816,(R Z1655 u92 92),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z486,Z4046,Z486,Z486⟩,(R u121 Z1280 121),(R u108 (R Z2272 u106 106) 108),Z3380⟩,⟨⟨Z704,(R Z4146 u114 114),Z704,Z704⟩,Z1519,(R Z2615 u59 59),Z3715⟩,⟨Z896,(R u36 Z1728 36),Z2794,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u91 91),(R u36 Z1824 36),Z2859⟩,⟨⟨Z331,Z3991,Z331,Z331⟩,(R u85 Z1157 85),Z2031,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R u28 (R u27 Z1349 27) 28),(R u63 Z2385 63),Z3488⟩,⟨Z776,Z1553,(R u36 Z2653 36),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3932 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1027,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z385,Z4011,Z385,Z385⟩,Z1201,(R u57 Z2076 57),Z3301⟩,⟨⟨(R u108 Z609 108),(R Z4115 u106 106),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u28 Z1406 28),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3579⟩,⟨Z798,(R u28 Z1612 28),Z2682,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z1958,(R u121 Z2941 121)⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,Z1227,(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨Z671,(R Z4133 u114 114),Z671,Z671⟩,Z1496,Z2545,Z3661⟩,⟨Z822,Z1659,Z2764,Z3861⟩⟩,⟨⟨⟨Z179,Z3971,Z179,Z179⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R u108 Z3095 108)⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,Z1294,Z2276,Z3412⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,Z1529,Z2630,Z3721⟩,⟨Z903,(R u36 Z1770 36),Z2806,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R (R u36 Z1840 36) u44 44),(R Z2881 u64 64)⟩,⟨⟨Z343,Z3998,Z343,Z343⟩,(R u85 Z1167 85),Z2051,Z3205⟩,⟨⟨(R Z564 u91 91),Z4090,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u27 Z1358 27),(R u63 Z2390 63),Z3509⟩,⟨Z781,(R u63 (R u27 Z1566 27) 63),(R u36 Z2657 36),Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3936,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,Z1213,(R u121 Z2109 121),Z3305⟩,⟨⟨(R Z639 u5 5),(R Z4119 u106 106),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u28 Z1412 28),(R (R Z2460 u44 44) u64 64),Z3615⟩,⟨Z807,Z1634,(R (R Z2697 u100 100) u114 114),Z3828⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3956,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u121 Z2945 121)⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,Z1231,Z2214,Z3328⟩,⟨⟨Z682,Z4137,Z682,Z682⟩,Z1506,(R Z2562 u58 58),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2768,Z3868⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,(R u85 Z1111 85),Z2009,(R u57 Z3111 57)⟩,⟨⟨Z512,(R Z4071 u114 114),Z512,Z512⟩,(R Z1313 u58 58),Z2325,Z3432⟩,⟨⟨Z727,Z4156,Z727,Z727⟩,Z1536,Z2641,Z3737⟩,⟨Z926,(R u36 Z1775 36),(R u63 Z2814 63),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1006 28),(R u37 Z1873 37),Z2892⟩,⟨⟨(R Z352 u69 69),(R Z4002 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),(R Z2058 u100 100),Z3209⟩,⟨⟨(R u28 Z579 28),Z4094,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u28 (R u27 Z1397 27) 28),(R u63 Z2401 63),Z3525⟩,⟨Z788,Z1587,Z2662,Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u92 92),(R u37 Z1912 37),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z411 1),(R Z4023 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R (R Z2141 u44 44) u58 58),Z3309⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,(R u85 Z1475 85),(R u108 Z2472 108),Z3644⟩,⟨Z811,Z1647,(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3961,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1080 21),(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨⟨Z477,(R Z4042 u114 114),Z477,Z477⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2259 108),Z3339⟩,⟨⟨(R Z693 u46 46),(R Z4142 u114 114),(R Z693 u46 46),(R Z693 u46 46)⟩,Z1514,(R Z2567 u58 58),Z3708⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1723 36),Z2776,Z3876⟩⟩,⟨⟨⟨Z285,Z3979,Z285,Z285⟩,(R u21 Z1130 21),Z2019,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z522 27),Z4075,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1333,Z2371,Z3446⟩,⟨⟨Z760,Z4162,Z760,Z760⟩,Z1540,Z2645,Z3759⟩,⟨(R u27 Z945 27),Z1809,Z2829,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3909,(R u1 Z11 1),(R u1 Z11 1)⟩,Z969,(R u36 Z1819 36),(R Z2854 u127 127)⟩,⟨⟨(R Z296 u69 69),Z3987,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u36 Z2028 36),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,(R Z1340 u92 92),(R Z2381 u106 106),Z3462⟩,⟨Z773,Z1545,(R u36 Z2650 36),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3929 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u101 Z1892 101),Z2910⟩,⟨⟨Z378,Z4008,Z378,Z378⟩,Z1195,(R u57 Z2067 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u108 Z600 108),Z4099,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u28 (R u27 Z1402 27) 28),(R Z2429 u127 127),Z3572⟩,⟨Z795,Z1606,(R u36 Z2667 36),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1223,(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨⟨Z657,Z4129,Z657,Z657⟩,(R u85 Z1488 85),Z2488,Z3656⟩,⟨Z817,Z1656,(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨Z173,Z3967,Z173,Z173⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u108 Z3084 108)⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,(R Z1282 u91 91),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3393⟩,⟨⟨Z715,Z4148,Z715,Z715⟩,Z1520,(R Z2616 u59 59),Z3716⟩,⟨Z898,Z1729,Z2799,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z988 u91 91),(R u36 Z1828 36),Z2862⟩,⟨⟨Z332,(R Z3995 u106 106),Z332,Z332⟩,(R u85 Z1158 85),Z2045,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z547,(R Z4087 u114 114),Z547,Z547⟩,(R u27 Z1352 27),Z2387,Z3495⟩,⟨Z777,(R u63 Z1557 63),Z2654,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,Z1202,(R u57 Z2080 57),Z3302⟩,⟨⟨(R Z612 u92 92),(R (R Z4116 u106 106) u114 114),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 Z1408 28),(R (R Z2457 u44 44) u46 46),Z3591⟩,⟨Z804,(R u28 Z1617 28),Z2691,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3953 u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z463,Z4032,Z463,Z463⟩,Z1228,(R u108 Z2198 108),Z3322⟩,⟨⟨Z672,Z4134,Z672,Z672⟩,Z1500,Z2548,Z3663⟩,⟨Z823,(R u37 (R u1 Z1666 1) 37),Z2765,Z3862⟩⟩,⟨⟨⟨Z181,Z3972,Z181,Z181⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R Z3100 u92 92)⟩,⟨⟨Z499,(R Z4068 u106 106),Z499,Z499⟩,(R u28 Z1300 28),(R Z2299 u46 46),Z3415⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1530,Z2632,Z3722⟩,⟨Z904,(R u36 Z1771 36),(R u63 Z2811 63),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z994 28),(R (R u36 Z1842 36) u44 44),Z2882⟩,⟨⟨Z344,Z3999,Z344,Z344⟩,(R u85 Z1168 85),Z2052,Z3206⟩,⟨⟨Z565,Z4091,Z565,Z565⟩,(R (R u27 Z1367 27) u59 59),(R u63 Z2392 63),Z3517⟩,⟨Z784,(R u63 (R u27 Z1571 27) 63),Z2658,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3937,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,Z1214,(R Z2112 u106 106),Z3306⟩,⟨⟨(R Z640 u5 5),(R Z4120 u106 106),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u28 Z1413 28),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3619⟩,⟨Z808,Z1636,(R (R Z2699 u100 100) u114 114),Z3829⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3957,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1076,(R u37 Z1970 37),(R u121 Z2973 121)⟩,⟨⟨Z472,(R Z4039 u106 106),Z472,Z472⟩,Z1235,Z2222,Z3331⟩,⟨⟨Z683,Z4138,Z683,Z683⟩,Z1507,(R Z2563 u58 58),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2769,Z3873⟩⟩,⟨⟨⟨Z262,Z3976,Z262,Z262⟩,(R u85 Z1112 85),Z2011,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z515 27),Z4072,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1320,Z2358,Z3433⟩,⟨⟨Z747,Z4157,Z747,Z747⟩,Z1537,Z2642,Z3739⟩,⟨(R Z932 u114 114),Z1782,(R u63 Z2815 63),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z1007 28),(R u37 (R Z1888 u5 5) 37),Z2906⟩,⟨⟨Z353,Z4003,Z353,Z353⟩,Z1180,(R Z2059 u100 100),Z3210⟩,⟨⟨(R u28 Z582 28),Z4095,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u28 (R u27 Z1398 27) 28),Z2412,Z3545⟩,⟨Z790,(R (R Z1601 u91 91) u127 127),(R u36 Z2663 36),Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1933 101),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1219,(R (R Z2142 u46 46) u58 58),Z3310⟩,⟨⟨Z648,(R Z4125 u114 114),Z648,Z648⟩,(R u85 Z1481 85),(R u108 Z2473 108),Z3645⟩,⟨Z813,Z1648,(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3962,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1081 21),Z1983,(R u121 Z3028 121)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u57 Z1254 57),(R u108 Z2268 108),Z3341⟩,⟨⟨(R Z694 u46 46),(R Z4143 u114 114),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1515,Z2594,Z3710⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),Z2777,Z3877⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,(R u21 Z1131 21),(R u36 Z2022 36),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z528 27),Z4076,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1335 u92 92),Z2375,Z3447⟩,⟨⟨Z762,Z4163,Z762,Z762⟩,Z1541,Z2646,Z3760⟩,⟨(R u27 Z954 27),Z1810,Z2838,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3910 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,Z972,(R u36 Z1821 36),(R Z2856 u127 127)⟩,⟨⟨(R Z298 u69 69),Z3988,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1145 21),(R u36 Z2029 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z542,Z4084,Z542,Z542⟩,(R u28 (R u27 Z1344 27) 28),Z2382,Z3467⟩,⟨Z774,Z1546,Z2651,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3930,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1894 101),Z2911⟩,⟨⟨Z379,Z4009,Z379,Z379⟩,Z1197,(R u57 Z2070 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u108 Z604 108),Z4100,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u28 (R u27 Z1403 27) 28),Z2435,Z3574⟩,⟨Z796,Z1608,Z2678,Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3950 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),Z4029,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨⟨(R Z669 u69 69),Z4130,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),(R u57 Z2490 57),Z3658⟩,⟨Z819,(R Z1657 u92 92),(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨Z175,Z3968,Z175,Z175⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R u108 Z3090 108)⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,Z1288,(R u108 (R Z2274 u100 100) 108),Z3395⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,Z1521,(R Z2618 u59 59),Z3718⟩,⟨Z899,Z1732,(R Z2802 u114 114),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u36 Z1830 36),Z2865⟩,⟨⟨Z334,(R Z3996 u106 106),Z334,Z334⟩,(R u85 Z1159 85),Z2046,Z3188⟩,⟨⟨Z551,(R Z4088 u114 114),Z551,Z551⟩,(R u27 Z1353 27),(R u63 Z2388 63),Z3501⟩,⟨Z778,(R u63 (R u27 Z1560 27) 63),(R u36 Z2655 36),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3934,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1031,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1203,(R u121 Z2102 121),Z3303⟩,⟨⟨Z618,(R Z4117 u106 106),Z618,Z618⟩,(R u28 Z1409 28),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3598⟩,⟨Z805,(R u28 Z1618 28),(R (R Z2694 u100 100) u114 114),Z3826⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨Z466,Z4035,Z466,Z466⟩,Z1229,(R u108 Z2201 108),Z3325⟩,⟨⟨Z674,Z4135,Z674,Z674⟩,Z1503,Z2551,Z3665⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),Z2766,Z3863⟩⟩,⟨⟨⟨Z184,(R Z3973 u114 114),Z184,Z184⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z3105⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,(R u28 Z1302 28),(R u101 Z2311 101),Z3424⟩,⟨⟨Z723,Z4154,Z723,Z723⟩,Z1532,Z2636,Z3724⟩,⟨Z920,(R u36 Z1773 36),Z2812,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z997 28),(R (R u36 Z1843 36) u44 44),(R Z2884 u64 64)⟩,⟨⟨(R Z349 u69 69),Z4000,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2053,Z3207⟩,⟨⟨Z566,Z4092,Z566,Z566⟩,(R u28 (R u27 Z1395 27) 28),(R u63 Z2394 63),Z3521⟩,⟨Z786,(R u63 (R u27 Z1572 27) 63),(R u36 Z2659 36),Z3784⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R u121 Z2930 121)⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1215,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3307⟩,⟨⟨(R Z644 u5 5),(R Z4121 u106 106),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1449 21),(R u108 Z2466 108),Z3620⟩,⟨Z809,Z1640,Z2700,Z3830⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3958,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R u121 Z2976 121)⟩,⟨⟨Z474,Z4040,Z474,Z474⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2255 108),Z3333⟩,⟨⟨Z685,Z4139,Z685,Z685⟩,Z1510,(R Z2565 u58 58),Z3680⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2770,Z3874⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3977,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R u36 Z2016 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u27 Z518 27),Z4073,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1322,Z2365,Z3437⟩,⟨⟨Z749,Z4158,Z749,Z749⟩,Z1538,Z2643,Z3756⟩,⟨(R Z934 u114 114),Z1791,(R u63 Z2823 63),Z3899⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z1012,(R u101 Z1889 101),Z2907⟩,⟨⟨Z366,Z4004,Z366,Z366⟩,Z1182,(R Z2062 u100 100),(R u63 Z3231 63)⟩,⟨⟨(R Z587 u44 44),Z4096,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u28 (R u27 Z1399 27) 28),Z2417,Z3550⟩,⟨Z791,(R (R Z1602 u91 91) u127 127),(R u36 Z2664 36),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3311 u127 127)⟩,⟨⟨Z650,Z4126,Z650,Z650⟩,(R u85 Z1482 85),(R u108 Z2474 108),Z3652⟩,⟨Z814,(R Z1653 u92 92),(R u37 (R u21 Z2720 21) 37),Z3837⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3963,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R u121 Z1268 121),(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3351⟩,⟨⟨(R Z697 u46 46),(R Z4144 u114 114),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1516,Z2598,Z3712⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1726 36),Z2778,Z3878⟩⟩,⟨⟨⟨Z288,Z3982,Z288,Z288⟩,(R u21 Z1133 21),(R u36 Z2023 36),(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),Z4077,(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1336 u92 92),(R Z2376 u106 106),Z3449⟩,⟨⟨Z764,Z4165,Z764,Z764⟩,Z1542,Z2647,Z3761⟩,⟨(R u27 Z956 27),Z1811,Z2839,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u36 Z1822 36),(R Z2858 u127 127)⟩,⟨⟨Z300,Z3989,Z300,Z300⟩,(R u85 Z1156 85),(R u36 Z2030 36),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z543,Z4085,Z543,Z543⟩,(R u28 (R u27 Z1347 27) 28),Z2383,Z3475⟩,⟨Z775,Z1550,Z2652,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1025,(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z383,Z4010,Z383,Z383⟩,Z1200,(R u57 Z2074 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u108 Z606 108),(R Z4114 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u28 (R u27 Z1404 27) 28),Z2444,Z3578⟩,⟨Z797,Z1609,Z2680,Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),Z1957,(R u121 Z2939 121)⟩,⟨⟨Z455,Z4030,Z455,Z455⟩,Z1226,(R (R Z2194 u44 44) u59 59),Z3320⟩,⟨⟨(R Z670 u69 69),Z4131,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),Z2511,Z3660⟩,⟨Z820,(R Z1658 u92 92),Z2753,Z3860⟩⟩,⟨⟨⟨Z178,(R Z3970 u106 106),Z178,Z178⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u108 Z3092 108)⟩,⟨⟨Z496,Z4065,Z496,Z496⟩,(R u28 Z1291 28),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3399⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,Z1527,(R Z2619 u59 59),Z3719⟩,⟨Z901,Z1765,(R Z2804 u114 114),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R (R u36 Z1839 36) u44 44),(R Z2880 u64 64)⟩,⟨⟨Z335,Z3997,Z335,Z335⟩,(R u85 Z1166 85),Z2047,Z3204⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,(R u27 Z1355 27),Z2389,Z3506⟩,⟨Z779,(R u63 Z1563 63),Z2656,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1034,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z403,Z4014,Z403,Z403⟩,Z1205,(R u121 Z2106 121),Z3304⟩,⟨⟨Z625,(R Z4118 u106 106),Z625,Z625⟩,(R u28 Z1410 28),(R (R Z2459 u46 46) u64 64),Z3613⟩,⟨Z806,(R Z1630 u64 64),(R (R Z2696 u100 100) u114 114),Z3827⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,Z1230,(R u108 Z2205 108),Z3327⟩,⟨⟨Z677,Z4136,Z677,Z677⟩,Z1504,Z2554,Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),Z2767,Z3866⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3974,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z507 u106 106),Z4070,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1305,(R u101 Z2317 101),Z3425⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,Z1533,Z2639,Z3735⟩,⟨Z923,(R u36 Z1774 36),Z2813,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1000 28),(R (R u36 Z1844 36) u44 44),(R Z2885 u64 64)⟩,⟨⟨(R Z350 u69 69),(R Z4001 u114 114),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1170 85),Z2057,Z3208⟩,⟨⟨(R u28 Z577 28),Z4093,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u28 (R u27 Z1396 27) 28),(R u63 Z2399 63),Z3524⟩,⟨Z787,Z1582,(R u36 Z2661 36),Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3940,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1040 u92 92),(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3308⟩,⟨⟨Z645,(R Z4122 u106 106),Z645,Z645⟩,Z1470,(R u108 Z2467 108),Z3642⟩,⟨Z810,Z1641,(R u37 (R u21 Z2710 21) 37),Z3831⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3959,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R u121 Z2979 121)⟩,⟨⟨Z475,Z4041,Z475,Z475⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2256 108),Z3335⟩,⟨⟨Z688,(R Z4141 u114 114),Z688,Z688⟩,Z1513,(R Z2566 u58 58),Z3707⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2771,Z3875⟩⟩,⟨⟨⟨Z284,Z3978,Z284,Z284⟩,Z1129,(R u36 Z2017 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u27 Z520 27),Z4074,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1331,Z2369,Z3439⟩,⟨⟨Z756,Z4159,Z756,Z756⟩,Z1539,Z2644,Z3758⟩,⟨Z936,Z1808,(R u63 Z2824 63),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,(R u101 Z1890 101),Z2908⟩,⟨⟨Z376,Z4006,Z376,Z376⟩,Z1189,(R Z2063 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u108 Z595 108),Z4097,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u28 (R u27 Z1400 27) 28),Z2421,Z3551⟩,⟨Z792,(R (R Z1604 u91 91) u127 127),Z2665,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),(R Z4026 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1221,Z2170,(R Z3314 u127 127)⟩,⟨⟨Z651,Z4127,Z651,Z651⟩,(R u85 Z1484 85),(R u108 Z2478 108),Z3653⟩,⟨Z815,(R Z1654 u92 92),(R u101 (R u85 Z2736 85) 101),Z3840⟩⟩,⟨⟨⟨Z162,Z3964,Z162,Z162⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z3052⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R u121 Z1271 121),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3372⟩,⟨⟨Z702,(R Z4145 u114 114),Z702,Z702⟩,Z1518,Z2607,Z3713⟩,⟨Z883,(R u36 Z1727 36),Z2793,Z3879⟩⟩,⟨⟨⟨Z293,Z3983,Z293,Z293⟩,(R u21 Z1140 21),Z2025,(R Z3155 u127 127)⟩,⟨⟨(R u27 Z532 27),(R Z4081 u106 106),(R u27 Z532 27),(R u27 Z532 27)⟩,(R Z1337 u92 92),(R Z2377 u106 106),Z3454⟩,⟨Z771,Z1543,Z2648,Z3762⟩,⟨Z959,(R Z1813 u100 100),Z2842,(R Z3907 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
