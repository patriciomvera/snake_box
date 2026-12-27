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
private def s2590623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (lf 6912548903) (lf 1477237857751449668) (lf 13577312604388730732592)) (node (node (lf 918820095555379332) (lf 14362632278) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702671) (lf 132506252353741) (lf 141304224768189)) (node (node (lf 5838675991) (lf 16643981379) (lf 5838675991) (lf 5838675991)) (lf 4228276247) (lf 1135030266232406172) (lf 3506473)) (node (lf 7010483411371519295630) (lf 1564735) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 4630683653) (lf 15771828248) (lf 4630683653) (lf 4630683653)) (lf 92919941079177) (lf 1053962173398220994) (lf 2023669)) (node (node (lf 927837191354310790) (lf 11274838056) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446929) (lf 981902380672499858) (lf 1720442135247568958)) (node (node (lf 2214797321) (lf 131955757547606) (lf 2214797321) (lf 2214797321)) (lf 8120606745) (lf 1008928926708908190) (lf 3522871)) (node (lf 53328528777241) (lf 4362575905) (lf 16712016041) (lf 3342703))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 7449747535) (lf 2040053)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 16577716439) (lf 3195139)) (node (node (lf 120407194837147) (lf 16643981419) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 1859683) (lf 3457353)) (node (lf 106113677910161) (lf 581699) (lf 13429788191944845393964) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 131951999451166) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 16040714383) (lf 1024123)) (node (node (lf 46732801187861) (lf 136352327729216) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 14967087323) (lf 3178773)) (node (lf 10478020867438799912972) (lf 139101174472891) (lf 13208364209916567371846) (lf 3359063)) (node (lf 1368227) (lf 5839052807) (lf 7449927727) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 10200834072) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1477237857751433224) (lf 9445818464107210014928)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 1080987069898670284) (lf 9445872513900345131228)) (node (node (lf 84023517438318590189256710) (lf 14362001492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 434217) (lf 53332690001951) (lf 3244331)) (node (lf 8191210140627843072142) (lf 4362592287) (lf 8121098345) (lf 3309923))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 5167947789) (lf 2007219)) (node (node (lf 82209907429028706310520840) (lf 123156577386536) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132503030849705) (lf 186922681532436) (lf 141304224686305)) (node (node (lf 10268893321) (lf 15033262176) (lf 10268893321) (lf 10268893321)) (lf 1531963) (lf 1585320401457250336) (lf 3309885)) (node (lf 35736342700049) (lf 106115691323553) (lf 893035) (lf 3457393))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 7449862223) (lf 2007221)) (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497287824) (lf 16711950551) (lf 3293443)) (node (node (lf 981886983952629915) (lf 136355548954736) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 15906660517) (lf 3195211)) (node (lf 123705863938201) (lf 1630403) (lf 16980484301) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 11275624488) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 7583965263) (lf 1007675)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 14698569883) (lf 3375385)) (node (lf 121506572181645) (lf 106115557138605) (lf 128108608413863) (lf 3490135)) (node (lf 10773096719422698307588) (lf 127008023109831) (lf 132507191861423) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 1035923583082487970) (lf 1679555) (lf 9445818463007429755056)) (node (node (lf 113809185431687) (lf 16107044899) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1728595) (lf 9335178535360133824700)) (node (node (lf 118208171548823) (lf 1925204) (lf 118208171548823) (lf 118208171548823)) (lf 532505) (lf 6376054863) (lf 3211569)) (node (lf 18144022470673) (lf 106115691405471) (lf 16175145191) (lf 3424615))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 14027432077) (lf 2023603)) (node (node (lf 6493974569610265067656) (lf 131952670539816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 1540282755446358086) (lf 141303956250817)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819341499) (lf 193520556703776) (lf 3408193)) (node (lf 87046200935750735069642768) (lf 141300197728417) (lf 1941739) (lf 3391859))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 14966989007) (lf 2039929)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 16644833494) (lf 3449251)) (node (lf 33537319477275) (lf 68723839311901) (lf 1062977070576468132) (lf 3342667)) (node (lf 123708011454617) (lf 5704884293) (lf 9298240007368015970476) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 62128917192781) (lf 1135045110511911098)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 1098977826827436180) (lf 123709890977949) (lf 3293467)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 9076870068535266394278) (lf 3490139)) (node (lf 99517145063557) (lf 1035945575865442498) (lf 1076488969238724782) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 3288670217) (lf 1794255) (lf 811091)) (node (node (lf 113810124955783) (lf 16912449571) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 6107619411) (lf 210014909087838)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 991257) (lf 123710025195679) (lf 3522869)) (node (lf 35736342749201) (lf 1581121) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957384) (lf 14832738445) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 14967038163) (lf 1157563658807279808)) (node (node (lf 10404224882845128286226) (lf 136354877866086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819325083) (lf 17248821469) (lf 3342663)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 1941613) (lf 3408249))) (node (node (node (lf 2751602697) (lf 123155906297886) (lf 2751602697) (lf 2751602697)) (lf 3020201997) (lf 16040714439) (lf 17249018101)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 837768498751226002) (lf 16644833432) (lf 3178765)) (node (lf 33537319477261) (lf 68723570745373) (lf 1892455) (lf 3424597)) (node (lf 319523) (lf 1630279) (lf 62129856897071) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 1597603) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 62128917192721) (lf 208915598884924)) (node (node (lf 810733704834072708) (lf 1597547) (lf 810733704834072708) (lf 810733704834072708)) (lf 417831) (lf 139103053652125) (lf 3227941)) (node (lf 86441664369572614550798350) (lf 139100905971869) (lf 9076870067985174806694) (lf 3408225)) (node (lf 12148121765) (lf 7047012421) (lf 13577312605488510992464) (lf 123154966773776))))) (node (node (node (node (node (lf 548871) (lf 138548129792016) (lf 548871) (lf 548871)) (lf 6912532487) (lf 1477224662940811272) (lf 132507192107185)) (node (node (lf 918828891648401540) (lf 15033172003) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 123709085556881) (lf 141304224653501)) (node (node (lf 5838659603) (lf 16644595832) (lf 5838659603) (lf 5838659603)) (lf 4228177943) (lf 1826911) (lf 3522857)) (node (lf 8191075032088930599054) (lf 4362592315) (lf 8121032807) (lf 3539297))) (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 1679437) (lf 2056437)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 186922681647172) (lf 141304224751857)) (node (node (lf 10330320810210796666888) (lf 136353804124246) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8120705049) (lf 1843297) (lf 3227961)) (node (lf 35736342732817) (lf 11806208975238779502624) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 6375989319) (lf 16712114357)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 14430036119) (lf 3219847)) (node (node (lf 102814874558611) (lf 16644923512) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 13060772241828601151522) (lf 3490121)) (node (lf 123708011454623) (lf 680003) (lf 16980517101) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 136350046027806) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 8781650092566125265038) (lf 8389615707)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995749) (lf 14832853147) (lf 3227925)) (node (lf 88521223397525) (lf 103916399665309) (lf 13208364209916567371814) (lf 3408215)) (node (lf 1466531) (lf 6912794631) (lf 110620845065368920025317422) (lf 83572547584016)))) (node (node (node (node (lf 1204357) (lf 10939990040) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 647245) (lf 9445818464107210014896)) (node (node (lf 9961593105864873598982) (lf 1925155) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226767) (lf 1008921229322190992) (lf 9445872513900345131196)) (node (node (lf 87421443301523) (lf 15033172052) (lf 87421443301523) (lf 87421443301523)) (lf 434201) (lf 6510338127) (lf 3309867)) (node (lf 8191210140077751713934) (lf 516155) (lf 66528037642281) (lf 3342691))) (node (node (node (lf 10000375941) (lf 10469269532) (lf 10000375941) (lf 10000375941)) (lf 128104984289445) (lf 14027432133) (lf 2056439)) (node (node (lf 82209907429036952849072136) (lf 126455112319016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783057) (lf 1761367) (lf 141304224686273)) (node (node (lf 10805780629) (lf 15772418144) (lf 10805780629) (lf 10805780629)) (lf 4228358203) (lf 193520556818464) (lf 3326269)) (node (lf 53328528744465) (lf 141300197744817) (lf 909419) (lf 3482023))) (node (node (node (lf 13355901063) (lf 92369580261406) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 7449731087) (lf 16712130791)) (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 15101255833) (lf 3326211)) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 15906709669) (lf 3244363)) (node (lf 123705863938193) (lf 1728707) (lf 16980484269) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 12080021539) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 62128917192783) (lf 16980599003)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 16846119067) (lf 3408153)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 127008828350631) (lf 3539287)) (node (lf 99517413531813) (lf 118211393151111) (lf 131407143362735) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 1035923583015338118) (lf 1794253) (lf 1007715)) (node (node (lf 96217938927759) (lf 16107462768) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 5839167571) (lf 9445872510601273245884)) (node (node (lf 118207768879239) (lf 16107044948) (lf 118207768879239) (lf 118207768879239)) (lf 991297) (lf 6376054815) (lf 3375413)) (node (lf 53328528793629) (lf 106115691307167) (lf 16712016103) (lf 3457383))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 14832738501) (lf 2056419)) (node (node (lf 7674566190327676371080) (lf 136350717116456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833321) (lf 1540282755446358038) (lf 141303956119745)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 15101321437) (lf 3522881)) (node (lf 88521357631641) (lf 869299194305052832) (lf 1958123) (lf 3506547))) (node (node (node (lf 2751537159) (lf 13087522846) (lf 2751537159) (lf 2751537159)) (lf 1053944579064430754) (lf 16040730831) (lf 25233924200)) (node (node (lf 46731190509587) (lf 12885590080) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 15034138776) (lf 3514795)) (node (lf 33537051025429) (lf 33538661785629) (lf 1099005867595432100) (lf 3359055)) (node (lf 123708011454609) (lf 5704818693) (lf 1957999) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 548899) (lf 42333143965709) (lf 42333143965709)) (lf 4228259887) (lf 7584096337) (lf 2072701)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 139103053766813) (lf 3522845)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 8781695141208057757862) (lf 3211615)) (node (lf 12148088997) (lf 963883583311200390) (lf 1974385) (lf 13087408144)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 7046832169) (lf 1925327) (lf 811059)) (node (node (lf 113811198828687) (lf 16912769148) (lf 113811198828687) (lf 113811198828687)) (lf 35737416572945) (lf 5839151123) (lf 210014909087806)) (node (node (lf 18143619751945) (lf 126458199326806) (lf 18143619751945) (lf 18143619751945)) (lf 4362510361) (lf 122610245099679) (lf 3359031)) (node (lf 53328528793617) (lf 4362592317) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 1044931881915941000) (lf 15906480269) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 14430134471) (lf 1157561459784024256)) (node (node (lf 10404369013426501148690) (lf 138553901154406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845889723) (lf 15101304993) (lf 3375433)) (node (lf 88521357598865) (lf 1153027620096835744) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 2751668233) (lf 126454441230366) (lf 2751668233) (lf 2751668233)) (lf 7315365933) (lf 13893165199) (lf 17249018089)) (node (node (lf 46730922074117) (lf 12885778496) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 1794139) (lf 3326223)) (node (lf 33537050976269) (lf 95507501207548606221221916) (lf 57731273482279) (lf 3473749)) (node (lf 417827) (lf 5839118407) (lf 7584211023) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 688163) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 132506252353743) (lf 1711436586065690684)) (node (node (lf 1237015) (lf 1925315) (lf 1237015) (lf 1237015)) (lf 516135) (lf 1135030266232520908) (lf 3211559)) (node (lf 86441664369572614550765582) (lf 139100905906333) (lf 1908841) (lf 3440993)) (node (lf 12148056197) (lf 7047094343) (lf 13577312605488510992432) (lf 126453501706256))))) (node (node (node (node (node (lf 548883) (lf 85772107743256) (lf 548883) (lf 548883)) (lf 88859811084653856798556166) (lf 1477237857080344584) (lf 141303419363505)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 132505178579089) (lf 141304224522429)) (node (node (lf 5838725143) (lf 16912449603) (lf 5838725143) (lf 5838725143)) (lf 1396149972701069334) (lf 6510338139) (lf 3162411)) (node (lf 8191210140627843104918) (lf 4362592287) (lf 66527500754985) (lf 3195235))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 7315529805) (lf 2007267)) (node (node (lf 44531361882121) (lf 11274977320) (lf 44531361882121) (lf 44531361882121)) (lf 106114751783081) (lf 186922681647124) (lf 141304224751841)) (node (node (lf 10268893333) (lf 138552827412566) (lf 10268893333) (lf 10268893333)) (lf 8120508441) (lf 53332689952801) (lf 3359035)) (node (lf 53328528777233) (lf 106115691421873) (lf 1117024664621465768) (lf 3408241))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 7449731143) (lf 2072821)) (node (node (lf 14161191059) (lf 12080472116) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 122609976533143) (lf 3227907)) (node (node (lf 102815008776339) (lf 16912449643) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 1892579) (lf 3539273)) (node (lf 88521223381137) (lf 811075) (lf 16175177933) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 138549069316126) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 1712209) (lf 8389615675)) (node (node (lf 83417800140907063963435012) (lf 688195) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996995733) (lf 16846151899) (lf 3211543)) (node (lf 86322065875085) (lf 139100906021045) (lf 13208337187768711561254) (lf 3424599)) (node (lf 1859747) (lf 56630687948871) (lf 132507192058063) (lf 85771570872336)))) (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (lf 127005338427527) (lf 12175328519692063703106) (lf 8892402629997261095088)) (node (node (lf 87420906365063) (lf 1335403) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 1080987069898670224) (lf 9445872513900345000124)) (node (node (lf 118207768879251) (lf 15435874388) (lf 118207768879251) (lf 118207768879251)) (lf 991285) (lf 6510338079) (lf 3326251)) (node (lf 1318945) (lf 516143) (lf 7584161833) (lf 3359079))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (lf 128104447385737) (lf 14832771277) (lf 2023651)) (node (node (lf 82209907429036952849055752) (lf 11275165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607919) (lf 52232641470535) (lf 141304224555201)) (node (node (lf 10268876937) (lf 131956428636256) (lf 10268876937) (lf 10268876937)) (lf 4094124083) (lf 1585320401457250336) (lf 3350935)) (node (lf 53330676293657) (lf 141300197744801) (lf 876643) (lf 3506545))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 100949364644900102929432590) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 434227) (lf 16711868569) (lf 3350935)) (node (node (lf 981886983952621714) (lf 138555109113976) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 1099008067021586628) (lf 3260747)) (node (lf 123708011454621) (lf 1859779) (lf 15906480301) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 12080930868) (lf 756683911430455428) (lf 756683911430455428)) (lf 8707709976289488437388) (lf 6510223437) (lf 16980598971)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 3522841)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 131407143297191) (lf 3391835)) (node (lf 95119098552453) (lf 127007486173319) (lf 1080995317913796782) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 1925325) (lf 1007699)) (node (node (lf 113810124972175) (lf 16643981347) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446959) (lf 6107603027) (lf 8255299679)) (node (node (lf 118208171532435) (lf 16643981396) (lf 118208171532435) (lf 118208171532435)) (lf 335897) (lf 6375989279) (lf 3424565)) (node (lf 35736342749209) (lf 105565935583406) (lf 15638257833) (lf 3506535))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 15906480325) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 1540278906820018198) (lf 141303419248833)) (node (node (lf 32437673631771) (lf 15772467302) (lf 32437673631771) (lf 32437673631771)) (lf 16845873339) (lf 17248821471) (lf 3547567)) (node (lf 88521357631633) (lf 1153027620231151792) (lf 1925347) (lf 3252619))) (node (node (node (lf 2751537157) (lf 10603888670) (lf 2751537157) (lf 2751537157)) (lf 1417261) (lf 14027448463) (lf 17249018103)) (node (node (lf 46732801122323) (lf 117660629778496) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 136354475983000) (lf 3547567)) (node (lf 18143888187405) (lf 68723570810925) (lf 1099008066618687652) (lf 3375445)) (node (lf 1335331) (lf 13758931077) (lf 7584211047) (lf 3359103))) (node (node (node (lf 9887797121270329483268) (lf 1597475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 6510223377) (lf 208915598884972)) (node (node (lf 702645114753925252) (lf 876611) (lf 702645114753925252) (lf 702645114753925252)) (lf 1098981675319459988) (lf 139103322218701) (lf 3522847)) (node (lf 1302559) (lf 103915996946589) (lf 9076843046387410583718) (lf 3318163)) (node (lf 11342749829) (lf 1035941177349128326) (lf 62129856946281) (lf 9664364560)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 1794243) (lf 679987)) (node (node (lf 927837190414786694) (lf 98967321215016) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446953) (lf 14698602707) (lf 210014908956734)) (node (node (lf 2214797333) (lf 14362173526) (lf 2214797333) (lf 2214797333)) (lf 3557105689) (lf 122609976598687) (lf 3408183)) (node (lf 53330676293663) (lf 35738356260897) (lf 16712081641) (lf 3211631))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 1695823) (lf 9224480056518695862450)) (node (node (lf 1204243) (lf 12080283700) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 14430134423) (lf 3162371)) (node (node (lf 87421711769747) (lf 16107044971) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 17248821457) (lf 3408201)) (node (lf 106113677910169) (lf 1597507) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 10604077086) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 16040845519) (lf 1153058410315284712)) (node (node (lf 46732801155093) (lf 15772155968) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834773) (lf 6376087635) (lf 3408145)) (node (lf 10478020867438799962132) (lf 106115557187765) (lf 61029942616103) (lf 3490133)) (node (lf 811043) (lf 6912860231) (lf 7584210991) (lf 3473791))) (node (node (node (lf 112710479093893) (lf 1335380) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 123709085573265) (lf 1711436586065690684)) (node (node (lf 1677910035) (lf 16107044931) (lf 1677910035) (lf 1677910035)) (lf 516119) (lf 1008927827197264028) (lf 3227943)) (node (lf 105014032031895) (lf 9298023808194401632412) (lf 66528037642343) (lf 3473761)) (node (lf 6641602578041397330052) (lf 7047012361) (lf 111225344864161882050265136) (lf 15771762704))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 86871619387416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 1477237857751449608) (lf 141303419347121)) (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 132506252353681) (lf 139104127525053)) (node (node (lf 5838659591) (lf 16913031292) (lf 5838659591) (lf 5838659591)) (lf 532533) (lf 6510338135) (lf 3195179)) (node (lf 8191210140627843104910) (lf 532543) (lf 7047274537) (lf 3228003))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 128104447402121) (lf 7315497029) (lf 2007251)) (node (node (lf 26940249612297) (lf 117659019165736) (lf 26940249612297) (lf 26940249612297)) (lf 97318524493969) (lf 1531270608053633044) (lf 141304224751809)) (node (node (lf 10805780631) (lf 126458870415456) (lf 10805780631) (lf 10805780631)) (lf 11511308769137906745368) (lf 193520556818512) (lf 3178813)) (node (lf 53330676293661) (lf 141300197744829) (lf 1925227) (lf 3441009))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 5302181903) (lf 16980549813)) (node (node (lf 14161207443) (lf 15772057652) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320592) (lf 9076798001593970114710) (lf 3252619)) (node (node (lf 120407194820755) (lf 16913358972) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504349) (lf 15638225061) (lf 3162443)) (node (lf 106113677893785) (lf 1614019) (lf 16175177901) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 6510223439) (lf 1007707)) (node (node (lf 86321931657363) (lf 1597524) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 14967070875) (lf 3227927)) (node (lf 103914386186389) (lf 139100906021021) (lf 13208364209916567142438) (lf 3473751)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 132507192058031) (lf 86871082516496)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 1695949) (lf 9445818464106941382832)) (node (node (lf 96216999387271) (lf 1925283) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 1080987069898653840) (lf 9445872513899808129212)) (node (node (lf 87421443301511) (lf 876628) (lf 87421443301511) (lf 87421443301511)) (lf 532521) (lf 6376087639) (lf 3178801)) (node (lf 18144022470681) (lf 516127) (lf 8121032745) (lf 3408231))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (lf 128104984289417) (lf 15906513101) (lf 2023635)) (node (node (lf 97316511015049) (lf 15771959336) (lf 97316511015049) (lf 97316511015049)) (lf 106114751766697) (lf 52232641372183) (lf 141303956250849)) (node (node (lf 10805780617) (lf 136354475212896) (lf 10805780617) (lf 10805780617)) (lf 94905178124558541550665754) (lf 1585320401457250336) (lf 3375425)) (node (lf 53330676293649) (lf 141300197728433) (lf 1007723) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 14027448519) (lf 16577781975)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 483379) (lf 16711950489) (lf 3416479)) (node (lf 1286173) (lf 68723839311917) (lf 1099008067021586596) (lf 3293515)) (node (lf 106113677861009) (lf 1613893) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 756688309476966532) (lf 12885426211) (lf 756688309476966532) (lf 756688309476966532)) (lf 1433647) (lf 7583965261) (lf 16846119099)) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319574676) (lf 139103322218715) (lf 3277083)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 9076870068535266394310) (lf 3440987)) (node (lf 11611218085) (lf 127008023044231) (lf 1080995317913600174) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 10201235480) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 1695939) (lf 1007667)) (node (node (lf 96217938911367) (lf 16644333688) (lf 96217938911367) (lf 96217938911367)) (lf 62125695672361) (lf 5704933395) (lf 7449862207)) (node (node (lf 118208171532423) (lf 16912449620) (lf 118208171532423) (lf 118208171532423)) (lf 991273) (lf 105784551419033653416149022) (lf 3506485)) (node (lf 53328528793625) (lf 105015844126878) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 1105927) (lf 10469670940) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 13758931085) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 105565196386356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 1540282755446259734) (lf 1157563659344281824)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 12819325107) (lf 15101305041) (lf 3211591)) (node (lf 106113677910173) (lf 1153027620231151776) (lf 2056427) (lf 3375481))) (node (node (node (lf 1677860873) (lf 117658348077086) (lf 1677860873) (lf 1677860873)) (lf 7315267629) (lf 14966972615) (lf 16712130793)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 16644751512) (lf 3383707)) (node (lf 33537319477269) (lf 68723570810909) (lf 1099008067021340836) (lf 3391829)) (node (lf 303139) (lf 112163408068740) (lf 62129856897103) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 1335363) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 7583965201) (lf 1711436586065690684)) (node (node (lf 810731505810817156) (lf 1925187) (lf 810731505810817156) (lf 810731505810817156)) (lf 516147) (lf 139103322218653) (lf 3326241)) (node (lf 34636831121435) (lf 139100905971885) (lf 9076870068535266164902) (lf 3375457)) (node (lf 99517413499013) (lf 5436399685) (lf 62129856946257) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 10201423896) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 1925339) (lf 1666398938913718322)) (node (node (lf 927837191354318991) (lf 105564391079976) (lf 927837191354318991) (lf 927837191354318991)) (lf 62125695639569) (lf 14430134419) (lf 210014103650366)) (node (node (lf 1677893641) (lf 15772336214) (lf 1677893641) (lf 1677893641)) (lf 8120606761) (lf 1008928926708973774) (lf 3506487)) (node (lf 18143888220177) (lf 4362592289) (lf 16175145129) (lf 3285391))) (node (node (node (lf 11208302727) (lf 15771861020) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 6376005711) (lf 16980582645)) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 14967038151) (lf 3187075)) (node (node (lf 102815008792731) (lf 16108052592) (lf 102815008792731) (lf 102815008792731)) (lf 16845856923) (lf 15101206689) (lf 3424585)) (node (lf 123705863954585) (lf 565315) (lf 13429734148749316948012) (lf 3473785))) (node (node (node (lf 92918464454791) (lf 15771877406) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 14966972559) (lf 2056315)) (node (node (lf 46731190509573) (lf 131954281152576) (lf 46731190509573) (lf 46731190509573)) (lf 4094074901) (lf 12765696389844703002650) (lf 3522833)) (node (lf 10478020867438799962124) (lf 106115557187741) (lf 61029808365607) (lf 3539285)) (node (lf 1351843) (lf 6912925767) (lf 7449927759) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 132505178595473) (lf 208915598770236)) (node (node (lf 1677910023) (lf 16107724912) (lf 1677910023) (lf 1677910023)) (lf 319511) (lf 1135030266232520860) (lf 3408169)) (node (lf 105014032031887) (lf 9298010295745849426076) (lf 7584161895) (lf 3490145)) (node (lf 1368103) (lf 7047094341) (lf 13577312605488242360368) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd24a7c3df0961 0x7c4175c2eb0c52 0x198434e495181e6 0x12ca4aac38f12a7) (w 0x185425149578926 0x185434e49598cea 0x1a4c311868e92b7 0x1a4e1b582ee8d1f)) (q (w 0x1cec4aec7d70ec1 0x2586286895492bf 0x1de44b1c7cb0f91 0x14ac4b3c67512cb) (w 0x1544312855692d3 0x88e11183b28aa3 0x15c22abc28f0139 0x1a6a4b5c6310c72))) (q (q (w 0x124c252496d8baa 0x3a4078801a92df 0x25ce3eb87d492e3 0x19e434e89758f8e) (w 0x6a4bbc6610a26 0x12d24bcc10b021e 0xbba4bdc493020a 0x258c3d2497d8c42)) (q (w 0x26062fc867512ff 0x23324c1c6130d41 0x25324c2c8c90b86 0x235a4c3c6430c8e) (w 0x238a4c4c6a70d4a 0x262e4c489310d66 0x94a4c6c62b0d11 0x1eda4c7c3910726)))) (q (q (q (w 0x1d524c8c7d50fae 0x26563b089938fae 0x24bc43181c311c1 0x260e4c18560932f) (w 0x21624ccc7c50e91 0x1dda4cdc1d1037a 0x267e3ea899d8fae 0x1ebc30f49a18a5e)) (q (w 0x15f42ff49a38dae 0x1e4c3d58766934b 0x26a63e58756934f 0x26743b049ab8ef2) (w 0x12c24d6c529133b 0x1e043bf49af933a 0x26ce33086989363 0x1a624dac7bd0eb1))) (q (q (w 0x154a4dbc4b10c2a 0x1de429849b983e6 0x26f63ab86cf1377 0x1a724dfc9ab0a51) (w 0x198434d49c185fa 0x27161c3869c9387 0x6024e3c1c71051 0xabc12949c98366)) (q (w 0x273615d83ba9397 0x1e8a4e7c1b30305 0x18fc46649d18fae 0x170c34749d38c86) (w 0x275e31a868a93ab 0xbb24ecc63f1229 0x7cc11d49db83e6 0x277e3bb852e93bb))))) (q (q (q (q (w 0x103438587750e9d 0x18fc46549e1847e 0xb5417749e38c8e 0x111c22589b693cb) (w 0x112e0f582ea888f 0x191c4dbc36d0d19 0x27a606180f893cf 0x1c3611f86cd0e19)) (q (w 0x25524f5c66d04a5 0x1b9a4f6c52d133e 0x3bc45e46e78f6a 0x97412949ef906e) (w 0x225c481801a93e3 0x27d61bc82ee93e7 0x1d724dec9bd0951 0x74445b49f78f02))) (q (q (w 0x74446949f99182 0xaec11d49fb9216 0x7240e388d693fb 0x7240d9885893ff) (w 0x77c0f082368393 0x280e3de87ba9403 0x94a502c9a90f71 0x281e1c9839104c6)) (q (w 0x1a72504c7d70f19 0x170c3054a0b8cce 0x1c2e385823e941b 0x26944e8c9d10fa9) (w 0x8e2507c5d50d3e 0x1ad43074a118416 0x285650286529427 0x285e15781eb0475)))) (q (q (q (w 0x12ca50cc2bb0771 0x1d843ea8a1b92b6 0x287629787770dae 0x6a50fc2a50471) (w 0x434424c84910a6 0x215a429c1110226 0x214c44088eb12f2 0x21f44bc88549443)) (q (w 0x141c50e4a2391ce 0x71c1b983ba943b 0x289e3de87cc944b 0x1b4433087cd0cf1) (w 0x28ae33086789453 0x229a516c1a50a59 0x198433b4a2f8612 0x92c27286709463))) (q (q (w 0x9f41d944e5849a 0x39c00d4a33850a 0x16e42a74a3581da 0x28e621a85d0946f) (w 0x115c51dc4e70a3d 0x18f251ec1890302 0x141c258466f8cde 0x29060ce8806947f)) (q (w 0x1d92521c3cf0801 0x291e3ed8a458f7a 0x1ef439f4a498962 0x1b4439f84069497) (w 0x29363f1877b00b2 0x1742527c7b50d89 0x29462a6855304ce 0x174413182670475)))))) (q (q (q (q (q (w 0x2956338863c94a7 0x295e1b2837704a5 0x1d2a52cc30f1019 0x293e2068007149e) (w 0x19e24b3c9670a4d 0x19e252dc6cf0f92 0x297e2988a5d92ca 0x298636b8761147d)) (q (w 0x1f2c39e4a638eaa 0x12ac2694a658eae 0x153a534c52314cf 0xb24163821f04c6) (w 0xc1c40742c984fa 0xac412982d314d7 0x1a9c408882103c2 0x192c31f866b0c7a))) (q (q (w 0xac613e856b093a 0x78413e82c9041e 0x1a8c3538569009a 0x15ac53488190c7e) (w 0x29be032823a94db 0xb4c00d825303da 0x824183880f05aa 0x7841e4830f101a)) (q (w 0x29c64108569009a 0xddc11d802505d5 0xb4c00d825303da 0x2084183880f05aa) (w 0x29d60f0820914e7 0x1cfc368877b0a61 0x16453cc40714ef 0x1f8c0d78a75101a)))) (q (q (q (w 0x1341ec8a6d14e2 0x11cc35388110ad2 0x19ac31e86a31046 0x108424e864b0c7e) (w 0x20641e4882107d2 0x13b2536c56b14d2 0xb22538c14109e6 0x20341048a730562)) (q (w 0x19ac31e8a6d0b1a 0x192c1e48421093a 0x15ac2b4804d03c2 0x29a440c83e91042) (w 0x208c35388110c7e 0xb4c12942b18d46 0x29b62e4854e8593 0xb5c539c66d0c79))) (q (q (w 0xf540f7801b04a6 0xf562e4854d0a9e 0x1cf436787570945 0xf2410483d494eb) (w 0x208402681e10c96 0x29642b4856b0c7e 0x29a440c82b10976 0x94a158c6a71022)) (q (w 0x153a1bdc36706f6 0x10bc2a643d583e6 0x1a7252cc4890856 0xce41ca4a7b933e) (w 0x1b2a1cac1890306 0xb5406646cb8d9a 0x26e61e789b88d9b 0x154c13186071471))))) (q (q (q (q (w 0x28e60f9854f0476 0x1ac453ec3071021 0x33c0c689bc94ff 0xcd435c80cd0766) (w 0xb5c31e833b067e 0x2a0600d84bb0986 0x94c2a9821f03ea 0xf2452985cd086a)) (q (w 0x173602681e10a46 0x7bc0fa8a8104a5 0x29fc2e6854f043e 0x148c1e48a39101e) (w 0x205c410804d03c2 0x185451b86748b9b 0x1b3c3ab87c90946 0x14411084030e7a))) (q (q (w 0x205c41383d90b9a 0x1b3c0c689ba8b9b 0x19d435c87c90766 0x18f432f833b066a) (w 0x94c00d84bb05ae 0x87c0f781f50b72 0x203c2a9854d14fe 0x19042e683cf1372)) (q (w 0x1340f085230792 0xe8a19ac8271042 0x413a80e506a2 0x1b943ce81090bc6) (w 0x1d2435f86c30dc2 0x125c20683050e8e 0x12a428285250c3a 0x25844a9869b0946)))) (q (q (q (w 0x1c6c3ea87310eb2 0x1f3436b86cf0da2 0x16e433a87c70f92 0xe1c33086431372) (w 0xaf4408880f0c1a 0x208c3f186b114fe 0x11b4233847308ea 0x1564104833508ca)) (q (w 0x15b42b481ff0c96 0x2064409881f0ad6 0x83a000c817104e 0x1736026833583c2) (w 0x2034358830f1021 0x1b0e53482b10002 0x1b9629183990d71 0x149a38dc4c30311))) (q (q (w 0x26e63ef87499362 0x14c24ddc9610a1a 0x1c6c0c681c1149a 0x1b9440889bb100e) (w 0x20641ec8287050a 0x208c2c68473104e 0xac4000880d0d86 0xf3c2a646c394d2)) (q (w 0x1b0c1074a378946 0xac4000804d03c2 0x17dc34c400194d2 0x1f1c3ed85270cea) (w 0x1d9436b86d10eee 0x1da2158c4b10ec2 0x293638f86c38f02 0x6c4f2c0eb13c9))))))) (q (q (q (q (q (q (w 0xe744a94a7f92a2 0x1f1c3ed852b0cf2 0x1d9436b86d10eee 0x198424984b10ec2) (w 0x2a063308674873b 0x1341e484bf07e5 0x18f2000c00108ae 0x3842524a838cd6)) (q (w 0x2a1e325865c950b 0x60008a898ad2 0x1c6a545c6430cb9 0x25942984a8d836e) (w 0x19040004a8f8cea 0x26be4d7852a8003 0x12c2548c0b90fe1 0x11cc2984a938926))) (q (q (w 0x2a5e52e852a952b 0x1bb254cc7810e85 0xdbc4c746ed8daa 0x2a6e0db83bb0772) (w 0x22f254ec4790a5d 0x190432e4a9f8616 0x2a8e2b4864b1543 0x1f32552c0d91061)) (q (w 0x19d42548aa7936a 0x153c2a985b9079e 0x19e430a84a49553 0x1b4c3e6875d1557) (w 0x1b4e38a87170da2 0x1b1636386c5000d 0x100a363c6410a99 0x62238ac4a914ca)))) (q (q (q (w 0x298c2524717836e 0x9f41da475d8926 0x122c3044aad850a 0x2ac61a18678955f) (w 0x2ace283850d10ad 0x1e82337c49d0cdd 0x109c33a4ab58e1a 0x2ae606784a8956f)) (q (w 0x1c0a55dc33b0c79 0x1b5439047038daa 0x2afe16a801a957b 0x94a560c2ef12a2) (w 0xc440004ac38412 0xecc1c0869a958b 0x11cc2c68406958f 0x94a565c05b1593))) (q (q (w 0x6144188287027e 0x7840c681a10312 0x1ae4464898f152a 0x22da566c1e10a46) (w 0xc2c4268acd0d62 0x1b3c3ea877912c2 0x19d43e387c90dae 0x154c2d885b904ce)) (q (w 0x190433086730d8e 0x10d403283d6959f 0xabc0f7854f0476 0x9040d5820f0fde) (w 0x231c0f08acd0a62 0x100a566c8c908e6 0x1d5c39f84a9023e 0x1de43bd86cf0da2))))) (q (q (q (q (w 0x11cc4dd884d159a 0xf2445b86b11192 0x1904339804d07b2 0x1c62368cacf079e) (w 0xc2c36846d58daa 0x15ac2b484bf0986 0x1b465628aa30002 0x1f2436385b90ce9)) (q (w 0x1de438a86cf079e 0x1fb429880d900ae 0x2a340e0818d105e 0x11cc4dd884b0e36) (w 0x19841ec83151162 0xa1414384bf0d62 0x1c5602681e1041e 0x154c014843507ad))) (q (q (w 0x190c0f98a390a9e 0x19c4125820e8e33 0x127c16a84130c7a 0x153c01a801b07ae) (w 0x1340f083c90d8e 0x9f405a471b8c82 0x1c5410787f1050e 0x119423a8029005e)) (q (w 0xf3c21a840307ae 0x1340f083d90792 0x1b3c39e805b042a 0x19842dc86750f92) (w 0x213c08a818a8e2b 0x13ac52886b112c2 0xa1427286710826 0x784107824b050e)))) (q (q (q (w 0xb5431e86410ce6 0x154c0fd801b093e 0x139632081e10c96 0x17443588715113d) (w 0x139421a820f0482 0x19d43e386d70faa 0xf242d885b90e32 0x15ac2b4804d03c2)) (q (w 0x198455186730002 0x1c6a272c6d1158a 0xd40f983d7082a 0x1b4427286c70a9e) (w 0x15ac2b4864b0792 0x1002272c6410ce6 0x1c2411f44eb88e6 0x19d455384a48da3))) (q (q (w 0x1c263a5840c8daf 0x94a38ac35d04a5 0x2b0438dc37506c6 0xbbc0f88abe8e97) (w 0x185433c4a8d85ea 0x1b3c3ab87c90946 0x1ea63d587a88d9f 0x14c43008ac18efa)) (q (w 0x2a2631f8a88958b 0x2b3618a8311113d 0x2a243538acf8002 0xb54539825295a3) (w 0xc2c45b4a7383d6 0x16dc31e4ad38622 0x6c56982d514e6 0x1340f0864b0792)))))) (q (q (q (q (q (w 0x29ce104863f0ad6 0x2b4453981f115a5 0x454486a70976 0x2b46351865c94e7) (w 0x18fc56ac6a70cb9 0xbb4340863c95af 0x2a34019855295b3 0xf2446e825306ee)) (q (w 0x6c02681e10622 0xf2456c82d505a6 0x1d0256cc04d03c2 0x3745524adb8f56) (w 0x32606482d8954b 0x15ac25d8ad915a5 0x15a456b82090c7e 0x19740008a730c96))) (q (q (w 0x2b3c31f85690c96 0x18fc2b4864b15aa 0x2b3e2e5854e94e7 0x2b560d681a11065) (w 0x1a375c9a90dd5 0x274a35ec6bf0d7a 0x1c6432e46bf8616 0xc5446689d3116a)) (q (w 0x15a432583c90616 0x139453989470ad6 0x257438944e58002 0x29ce2498a3e8e27) (w 0x1dda56cc3151169 0x141c1ce4a6194c2 0x1bae37584a4873b 0x83a56ec21f0765)))) (q (q (q (w 0x28aa3a5c1e10e96 0xf3c2514adf8f92 0x2b8e0e083b295c3 0x1396272852309a5) (w 0x2ad2572c507135d 0x1a7413d85e30706 0xc4446943838d32 0x139454486a715cf)) (q (w 0x11cc4904a898002 0x82452b8a8c95d3 0x25da575c63f03c2 0x7ec00d4aed871e) (w 0xbbc17582d515df 0x1c6c53f4af18c86 0x29fe32181e10412 0x410483151149))) (q (q (w 0x244438c4af389ca 0x1340f083c9041e 0x2a2455185690ad6 0x139454f8af309ca) (w 0xfa457440018002 0x1c664d684b689cb 0x141c4534a898a0e 0xd3c3ef8382953f)) (q (w 0x14ac3bf8a970f02 0x3321a7c5070cc2 0x6345484383827a 0x2b24297805100b2) (w 0x1d843eb873b0eee 0x237c539850708e6 0x1f5c3bb85268eff 0x2ba65398a918ec2))))) (q (q (q (q (w 0x2bce23989170a0e 0x227407d82090729 0x22dc0ff830f060a 0x2bde06584a095eb) (w 0x213434e861715e9 0x14bc0c6819d073e 0x1e043bb87db0e3e 0x1d943b487d70f7a)) (q (w 0x11cc2838a730ec2 0x1a8c35388c9116e 0xf6445e88cd117e 0xfcc22d84570cba) (w 0x15a432583c9099a 0x2bd6026800113a6 0x28f457cc30f1095 0x2bee291818d033a))) (q (q (w 0x22c438cc4730e31 0x2b9257ec30f020a 0x2bec18788a50926 0xe7c1824afb87b2) (w 0xde417782cb0a56 0x7fc0c3810b0296 0x67457e4aff81f6 0x1ddc38f8aff15f2)) (q (w 0x1d843b487d70f02 0x2bec07d8127096e 0x115c20c83d90a0e 0xcd4142824b08b6) (w 0xf240f0897107e6 0x1dfc44f4af9809a 0x113c1ec8af911a6 0x9f435386a308b6)))) (q (q (q (w 0xf2426683f3066a 0xc3c46a477f809a 0x1dfc57dc8a715f3 0x106c32e86a715d6) (w 0x15a432584cd07e6 0x78457a897113a6 0x1dfe1e48001009a 0x29fc42281a715c9)) (q (w 0x106c1ec830f116a 0x2bd402683c907e6 0x1dfc49289170926 0x252a53fc001099a) (w 0x29fc4718af30d62 0x1dfc492865d07b2 0x274c2b4864b099a 0x18c059477f8002))) (q (q (w 0x2bae070875c94ff 0x1222372c5f30dc9 0x2bce05c80b10862 0x2e257ac4cd0001) (w 0xc1c3bf4afd80d2 0x141c2398ae895ff 0x1a9c46a88df11a6 0x192c57f865d0d46)) (q (w 0x2ba657a856907b2 0x153c0b9826b0ba1 0x28d41eb8035005e 0x14bc422818d14a2) (w 0x1f5c3aa8777150a 0x29cc23984fb0ec2 0x103c20c85070926 0x245c26683f3124a)))))))) (q (q (q (q (q (q (q (w 0xf241ec86b11296 0x238a51ac9470a46 0x78451a8aff860e 0x42b58569009a) (w 0x192c32e8ae90efe 0x2bfa3bfc6410ad2 0x101a51ac94b0d62 0x64c54b4ae980a2)) (q (w 0x18f2581c3571603 0xce4064867115ee 0x2bde1e48a3d0306 0x6f4582c30711a9) (w 0xfcc20c845b15ee 0xf240f084cd123e 0xb6c3398523009a 0x2c1c2668856960f))) (q (q (w 0x15ac32585030a0e 0x2c263bf86590002 0x2c1c585c45707e5 0x1341e484cd10ae) (w 0x178c0ee8ab4960f 0xb74220827b0c3e 0x16a412d85f70692 0x19e4293869912a6)) (q (w 0x1ddc3ed87b30cea 0x1f5c3de87810f8e 0x1d743b087650ed2 0xd26330849314e6) (w 0x192c2ac8b09160e 0x1964000856b07b2 0xc1c4694ab58efe 0x106422d8af7037a)))) (q (q (q (w 0x244442a84cd07e6 0x148c02683c903c2 0x13341f94af785b6 0x2bdc22b804d0792) (w 0x19cc000856b0c96 0x2ad655a877f0cb2 0x149a52ac2d914a9 0x1ac44898af788e6)) (q (w 0x1ddc3ed89c511a6 0x1d843b287d70f7a 0x4444848507096e 0x3ec33083d910aa) (w 0xcfc19e863c960f 0x61c19b8aba9613 0x42c2508a551612 0xd26283834894ab))) (q (q (w 0x116c1a48a5510ad 0x133409383f30832 0x192c2ac81e1160e 0x15ac02683c907b2) (w 0xb6c3bf86730002 0x2c2a093cab50cb2 0xd2602683c9098a 0x106c42f811107e5)) (q (w 0xf2455a8349024e 0x26ea093c001009a 0x41446a86b109ca 0xc1c39a8721060a) (w 0xb344aa838f0fc2 0x1341e481ff07e6 0x49e093850d0efe 0xd262de83550ced))))) (q (q (q (q (w 0x49e00084cd024d 0x1dca1aac0510261 0x29fa262c40d1332 0xa1c04e472180ee) (w 0x266615083a28ee7 0x29361828a4d0969 0x6240c3810b0295 0x1dfc1ec839c94ab)) (q (w 0x49c57a88bf117a 0x198428382b094ff 0x29fc45b86b11192 0xf6445f88bd0926) (w 0x49e57a81270efe 0xa141d38a8d041d 0xac602683c903c2 0x52c1b58a330e95))) (q (q (w 0x1b1a3a5c4a11612 0x19d425185b9079e 0x1d843eb87c70eaa 0xf642498661147e) (w 0x624085874a94ff 0x215c0de82b1030e 0x1340f089711376 0x1c52158c6430792)) (q (w 0x1394158471586d2 0x15ac53f88d50d62 0x116c22b84190836 0x192c2b4812707e6) (w 0x13457a83c90002 0x41442a42b18efe 0x28cc0c681bd1512 0x25c41ec8a8d041e)))) (q (q (q (w 0x13961e4804d03c2 0xe9c4dd8a5510a9 0x13941b5835d0762 0x234c358891308e6) (w 0x190c3bf82b11212 0xfcc22d84570832 0x2bd41e48001024e 0xc3c45242b1809a)) (q (w 0x19cc37244e58412 0x69c1a782b10efe 0x784272871b106e 0x10f420d877f0ab2) (w 0xac402683c907e6 0x21ec4878af51212 0x784578434f824e 0x1b9618788a689cb))) (q (q (w 0x1ef43ac84a30926 0x19fc2a987cd079e 0xb8c35c860d0b72 0x1d2e1a183990ce6) (w 0x190c4b88aef05e1 0xe744b0885694ab 0x31c3e5818b0fb2 0x19fc31e87c90196)) (q (w 0xf5c36385b90ce2 0x8243a58a550016 0xf64125827d050a 0x116c20c86430ad6) (w 0xac4272834f0686 0x106c2078457089e 0x7844b88af507e6 0x148c33981270002)))))) (q (q (q (q (q (w 0xf2402685690ada 0x2bf2063c77f0c96 0x6ec1078569857a 0x143423a88570fee) (w 0x69c3bc852b0a62 0x78456f88390f96 0x31c38d86b9073a 0xe642728343069e)) (q (w 0x106c227845b0562 0x2bd4093897107e6 0x1341e483d903c2 0x1dfc33980010a46) (w 0x19840d28a968003 0x60008aa2818f 0x49e2a984350a9d 0x19e2158caa70945))) (q (q (w 0x3844b7834f954e 0x414526444f86ae 0xfa426944e5871e 0x12d430c85608ad7) (w 0x1dfe2ea85fe8e97 0xee41db82ab0e29 0x29fe06c896e94ab 0x2a26345854b05d9)) (q (w 0x1a2c31a825d05d9 0x7e44c74a8d84c6 0x2ad617683b71547 0x129255dc477080d) (w 0x2b7e330834f869e 0x1a62577c0930171 0x27442ff4af18baa 0x2bf63de87da95eb)))) (q (q (q (w 0x2c1e4ab8a470d41 0x165c585c6af0cb9 0x15142ba4b0d8c96 0x1022587c64b0b26) (w 0x1c0c10e4a6594ca 0x1ef43ed89528e07 0x36456f47658eca 0x2c4e4ca84a49623)) (q (w 0x1c5258ac51312ad 0x1e5258bc36d128e 0x2a945894b198f02 0x2c4e45e849312ae) (w 0x2c6e1af836f04a5 0x155258ec6ed0245 0x1bac0914b1f879e 0x2c862ea85668dd7))) (q (q (w 0x2c8e2b389a70969 0xeea58ccb190e85 0x11642f74b25839a 0x177c2f089e0964f) (w 0x2ca630c85648bc3 0x15c24afc95f0809 0x1ef43d34b2b8a8a 0xe3428789e0965b)) (q (w 0x10fc21285bd0716 0x17fc2fd869b0d32 0x1f5c3de87a30fb6 0x8042b3878d0f22) (w 0x12d23c6c5d50cc2 0x124c1ef896f132a 0x2cbe2898954932b 0xc54598c4cf1021))))) (q (q (q (q (w 0x2cd63c688269667 0x201c0e18ab506da 0x202c2ea8b23020a 0x2024410881f1026) (w 0xab41dc4b378402 0x2ad41b48715131e 0x1e542b24b398386 0x186e3b4861b0f02)) (q (w 0x2ce4403897b09ca 0xc244078b371046 0x1acc31086310402 0xf7c2c388211016) (w 0x132440c88170926 0x1da63598aa1099e 0x203a59bc5d50ac1 0x2cee3218b398612))) (q (q (w 0x140c38a82810311 0x70c54983b9076e 0x4143d588070ece 0x159c591879301f6) (w 0x2cf624988211016 0x2cf42ce85d51045 0x205c1ef857b0d66 0x186c5264b3d8402)) (q (w 0x1a2c59a461b896a 0x18d415b82631046 0x263c1b48ab50776 0x186c08288070386) (w 0xc244078b3d0702 0x205c1ef84930402 0x1acc59d84c91032 0x204c40587690af6)))) (q (q (q (w 0x1da64048821103e 0x70c4c783691569 0x19f6553867c956b 0x1f52553cafd0f21) (w 0xadc4c747d59326 0x1e4a4c9c3b70776 0x133c3b447938f56 0x15923b4cb33062a)) (q (w 0x1c4c1704afd8402 0x2cce267881c8e27 0x15e23b4c3150ed2 0x3bc1754b358bde) (w 0x1cfe596873e9677 0x263c59ec27d0771 0x263a59fc3690e2a 0x2d061db83bb056a))) (q (q (w 0x263c15580930521 0x2d041b48715167e 0x2d0e31a82ee967f 0x190c5a2c5930cb9) (w 0x2ce43598b478c96 0xc543b484cf1022 0x19e451387ba8ed3 0x2ce63308a278ca6)) (q (w 0x12dc5a4c95d0f6d 0x194a5a5c3df0ca6 0x2d242594b4d9322 0x3d25a7c4930ca6) (w 0x44356868d09ee 0x4fc1a04b518012 0x2d56523895696a7 0xbaa5abcb4d12a5))))))) (q (q (q (q (q (q (w 0x15ba5acc025004e 0xc5c4124b5b8ba6 0x12925aec769062a 0x1292502c653140a) (w 0x218c2498b2f0faa 0x33c4a689151246 0x14d40c483170fab 0x11401f81310996)) (q (w 0xedc356820f0092 0x28ce0e882151466 0x132c29a81890fa9 0x74418b89f3008a) (w 0x2d7e07480f106da 0x1c545b0c3171285 0x7445af83b904fa 0x12418b89f296bf))) (q (q (w 0x28cc07880e916be 0xbc4165830496bf 0x255c2ff81e70d2e 0x1bfc3b187a5043a) (w 0x11dc3e487cb0e3a 0x2e44008a2b00b2 0x14f448a89230b1a 0x74407d84cb0252)) (q (w 0xdb44a6834303fe 0x250c38a828704fa 0x218a38ec6b51292 0x14d4491818915da) (w 0x25341a1871d0996 0x9f41dc828706da 0xc5c0e889430e2a 0x83a38eca3316be)))) (q (q (q (w 0x9b2519c131007e 0x52c2dc84130102 0x2e433081830dae 0x14f429a894d0faa) (w 0x33c0e886ad0756 0x245426589230926 0x1cf458f84088103 0x11dc4b787570f96)) (q (w 0x2524400858d00b2 0xeec13182b7056a 0xb4c17382530102 0x33c4a187150c72) (w 0x3bc48a80e901e2 0x2060e884cb1246 0x1d843eb875512dd 0x4142898b5f92ae))) (q (q (w 0x9744c7886316c7 0x1f525b2c9430776 0xbb45b286ad1546 0x33c4a187150102) (w 0x7442658923122a 0x28cc4b88045007e 0xa1448181d1042a 0xa14024820e9467)) (q (w 0x2d962e1868a841f 0x2d9e48985d51219 0x28ca5b4c5d50ac5 0x85438e820f062e) (w 0x1c7618b8922841f 0xc5c48a4a338996 0x2532519ca330926 0x263c18b886312ee))))) (q (q (q (q (w 0x33c17549778702 0x27c613f89f096d7 0x4142898b55165d 0x2db606784a496ab) (w 0x20404c80471669 0x240c092812d12e2 0x20631c86310726 0xbd259ac0410ae9)) (q (w 0x2064c7808103f2 0x2045b7c1f905d9 0x25345aa8863131e 0x245435686b5074e) (w 0x1f5c3aa8b6c96e3 0x41428989570ec2 0x1d8648a8ab510c6 0x94c1cb82b70101))) (q (q (w 0xb4c17283bb04fe 0x2065b881d10ec2 0xda41dd825d05e9 0xbd416989f08ec3) (w 0x25da5b9c3bb05de 0x1d845b9834306da 0x74418b8b710102 0xbe430f408196c2)) (q (w 0x79c3c4821d0a86 0x151436485550eea 0xf3c1f085b9000e 0x1ebc20484070c02) (w 0x1f5c37f873d0f4a 0x37c3e487c70f96 0x198456f867901a6 0x210c4a4858d08ee)))) (q (q (q (w 0x1c541568059129a 0x20041a1836d06d6 0x74452a83b70772 0x24044a085591466) (w 0x25e217cc915112a 0x94c140818903f6 0xbbc17a82d304ba 0x55405442f5875e)) (q (w 0x200402c84770156 0x12d20aac0870126 0x174c07d85ff07ee 0x128c0aa82910312) (w 0x1b743b187a50eb2 0x1f243e687cb0f7a 0x1c544218adf1456 0xbd41d9834306d6))) (q (q (w 0x25242c68b5510c6 0x1ab435a8535129a 0x240c51981d105f2 0x25c0c44155922a) (w 0x1c5429a87d50523 0x7441d983b906da 0x240c4b881250996 0x218c281818885eb)) (q (w 0x1eac3b3897b1526 0xf642c684070e82 0x13c4a4805908ee 0xaac14082ad1002) (w 0x2ac0ac80a88503 0x1f2c02c84770dba 0x21c04687571002 0x25240c48b6d15be)))))) (q (q (q (q (q (w 0x1ad429a87d5129a 0xa0438a83b70d5a 0x4b44b8884305ea 0x55406780ef024a) (w 0x132c0e88903122a 0x83c519808116c2 0xf3c2a94081862e 0x159425181e70a82)) (q (w 0x1c043ca875b043a 0x1d0c3a087810f56 0x252402c8477080e 0xaac15688010b4a) (w 0x24e42c382150e2a 0x25343c689488153 0x250435686b502ab 0xee20acc8951202))) (q (q (w 0x552054c3b70152 0xda41dd8993151a 0x186c0828863131e 0x8040ac80a90702) (w 0x245449c83df0b0e 0xc5c4a08901112a 0x28cc0e88b610102 0x1802040c4cb0e3a)) (q (w 0x2afa054c67512fe 0x2bba0aac2ef16b2 0x2020acc715075e 0x2061cc87690c92) (w 0xbb2107c513169d 0x153c10ec6250c72 0x7de0fb898e8503 0x2c5217ac4770811)))) (q (q (q (w 0x18e417842f9820a 0x193c2bc46dd8c4a 0x1b2e36580068dff 0x15142c8864f0ae9) (w 0x1c7613185548e03 0x21823a0c3df0c35 0xf7c2b34743820a 0x1d865aa88628eaf)) (q (w 0xd0c1b6836912ed 0x1da64a183bb0772 0x5643d5c1fb05d5 0x6220acc12912f2) (w 0x5541d387150126 0x19240ac813100ba 0x25c404680b882ab 0x218c4008155025a))) (q (q (w 0x25344a48b55053e 0x1ab435a853d0a6a 0x240c48a89230ed2 0x74426784cb1286) (w 0x20618b80810526 0xbc20aac24b06f9 0x101a0acc64903f6 0x11dc2ea85ff0e7e)) (q (w 0x1cfe2498a048a7b 0x194c2ff8b2d0f75 0x1ebe18b88e08ed3 0xf7c46c47bb861e) (w 0x1cce39a87328f93 0x28a23eaca470965 0x2db4421875906a2 0x133c3dd475981de))))) (q (q (q (q (w 0xd0c59c40818102 0x1f8c14f88229207 0x17541ef8b2292e3 0xfc02280b092ef) (w 0x28a62498ade92f3 0x2b344084a3381b2 0x2afe18a8824948f 0x2bbe0e1898f0771)) (q (w 0xdb44138b55102d 0x20841b48aef100e 0x1acc26488190526 0xf7c249861a962b) (w 0x414586881d102e 0x70c0e9880712e2 0x2c541da83bb0702 0x1acc26482931032))) (q (q (w 0x291c55f83150c86 0x2d7410d8217062e 0x1e42040c081042a 0x11dc3f142178f7a) (w 0x20618780808437 0x20418b84cf112d 0x1e4418a880a8f23 0xd8412940818102)) (q (w 0xf645ad479186e2 0x291e2a2856e8f7b 0x1bd255fc29f11bd 0xc5c46546f58e6a) (w 0x2042678b158612 0x2cb618a880e9647 0x20618480811646 0xeea591c10510c9)))) (q (q (q (w 0x15525adc369056e 0x16c43454b5d8c66 0xedc1778b730c6a 0x41442d4b7186da) (w 0x2a344f5868c96e7 0x155e230855696eb 0x8423b9c0450ee5 0x78c16c421183c2)) (q (w 0x19c62db867085b3 0x17b22f8c5b30be1 0xf241f845ed8b66 0xfd61e483f487e3) (w 0x12821f9c3c907e5 0xf1c1eb44a18796 0x84e0f0821287af 0x17422f7c5b30bdd))) (q (q (w 0x77c0fe45d18b62 0x32619e80c883fb 0x2c9a19ec1df13e1 0x3bc34949f18b66) (w 0x17062d485c08d27 0x25f22dfc5a90b7d 0x764102497d8c62 0xf9e1e083e6840b)) (q (w 0x150a2f1c5ab0bc5 0x75c0f445438b5a 0x7a63228a6c83af 0x1c82536c645159d) (w 0xddc5464721838a 0x294e2d88a52951b 0x111a567c1c11681 0x15fc4bb44478a22))))))))) (q (q (q (q (q (q (q (q (w 0x17862d585e092ef 0x28e2593c1c1167d 0x190c5894a398c86 0x14f62bf853c9627) (w 0x1a3c6c5810f19 0x1b0400346c98d92 0x1b06382823e800f 0xcba11fc707047d)) (q (w 0x1d1c206432f8e4a 0x1c1e3a6840c8e0b 0x1032392c74f0819 0x1d4c226440d8ea2) (w 0x1d1e3b684de889b 0x137a3a6c77109bd 0x1e1c2a144df8ede 0x1d463c585428e9f))) (q (q (w 0x150a3a9c7850a85 0x1ec430f45438f12 0x187e3d9861e8edb 0x1132197c7d7065d) (w 0x1f2c3a3444d8fae 0x1db63e5876c8e8f 0x1bca3a6c7810e99 0x1cd436f46f38e6a)) (q (w 0x1b063e186c08dbf 0x1a382c7c30e09 0x1f1411f40078f8a 0x1cd63e28752847f) (w 0x1be2371c7b50dc5 0x1ed437e46f98f6a 0x1c8e3da87228dfb 0x1c1a3a7c7b50e9d)))) (q (q (q (w 0x1dd437847078f3e 0x1b263ba86c88de3 0x1b6a392c7750e49 0x1cb439546db8e5a) (w 0x1bde39686f68e57 0x6a396c8fb0035 0xf2c00d4417882e 0xf1e1e3801a8797)) (q (w 0x6a3a9c8750035 0xef400d476f91f2 0xf261e4801a877b 0x6a1e6c3cd0035) (w 0x107400d44118822 0x1dc6451801a883b 0x6a3bac8e70035 0x241c00d478191a2))) (q (q (w 0x1e1e47f801a8f0b 0x6a3c4c8eb0035 0x205400d478b91e6 0x1ec6477801a8f3f) (w 0x6a3d9c8bb0035 0x20d400d47b58fe6 0x6600c84208037 0x10823e1c8790841)) (q (w 0x54210400f801e 0x108644787c2802b 0x322396c88f0e59 0x7543a940c983c6) (w 0x1dbe446876e8ea7 0xf321dec8770779 0x7743a843cd83ca 0x150e0ee85428ea3))))) (q (q (q (q (w 0x1d3a39ac1dd0e69 0x21a43b8474f83ba 0x1dd643e87748ee3 0x1e123c0c8710f01) (w 0x224c3c347859136 0x1e2644087888f0f 0x1e7a3c5c8890f15 0x22143d8479f9016)) (q (w 0x1ece43687b28f63 0x6a3dac7eb0f69 0x191c546401b905a 0x1f162c18b4a8f87) (w 0x27ca3e5c5a11471 0x250c00780150032 0xb4c2e3837c8faf 0x1b7417582f10a9e))) (q (q (w 0x1fae2cf81f30c92 0x1fce0f982d505e1 0x230a40ac3df1185 0x22a41ac8c90baa) (w 0xa2c058408b8db6 0xc417646db84fe 0x125c24a8a4e90eb 0x228e06c84a890f3)) (q (w 0x26f245dc4730811 0x29dc20448d181b2 0x1a3413189ea91cf 0xaac12948eb8d1e) (w 0x3f436248ef856a 0x23ce2828a0a81fb 0x11ae23584710819 0x17ea47cc03301e9)))) (q (q (q (w 0x29c247dc5a90b56 0x23fe335851b093a 0x241e24f81150199 0x27ae075813d05aa) (w 0x225c4a188ef1001 0x1c943cc85c09417 0x293e21384a89473 0x23cc538c99f0a55)) (q (w 0x14142954a778a0a 0x25cc4ad84a4951b 0x14ac3bc87771352 0x2d0621b8084967f) (w 0x2d2e1c7850d0d3d 0x2dde28e851b0fad 0x3c00a80190f01 0x2dee03c80b096f3))) (q (q (w 0x251207ec0ff01f9 0x19de2d485af0cee 0x1b12393c72706b5 0x16bc33a4b7d81a2) (w 0x1c2c195869a96ff 0x199433c4b818e4a 0x2b125c2c34b1707 0x9d434d4b8788e6)) (q (w 0xefc251427384e6 0xa2452b42758786 0x2dfa5c4c1e10b66 0xd145c14b7f8b52) (w 0xdb41b58844868b 0x16bc2d586989707 0x2e36334869c9717 0x14aa5c7c035078d)))))) (q (q (q (q (q (w 0x226c58b4b918a1a 0x77c5c74b1786da 0x2de646e8b78971f 0x1efa5c9c6690d35) (w 0x11fc05b4b958f26 0x1e642df447f812a 0x1e842f147998e4a 0x3c00a8788972f)) (q (w 0x28aa5ccc91f0032 0x12542514b9b8686 0x13e427987d6973b 0x2e863368690973f) (w 0x1a2a5d1c38d0e15 0x29c44a94ba58cda 0x2e9e286886494e3 0x14345d4c661152d))) (q (q (w 0x142c28287249757 0x142c2828708975b 0x29541468714975f 0x2c9e0e08acf164e) (w 0x2ec615b82ad04a5 0x2ece0f181df05d9 0xf9a5dac63505e1 0xdac17547378e6e)) (q (w 0x215459387f4976f 0xeea5dcc87d1222 0x2c9c3ff4bbb857e 0x543c34bbd927e) (w 0x19d25dfc93f0032 0x2a0c2104bc18cc6 0x2f0e1e683c903c6 0x15d42b782890669)))) (q (q (q (w 0xa6e14d8abe978b 0x14ac55fc9ab0949 0x21d643a82ee978f 0x1a625e4c9730d35) (w 0x2f362958bcb933e 0x2c25e7c093016d 0x1b145d74bd1811a 0x2f564cf895297a7)) (q (w 0x8125ebc27511c9 0x100237ec6d10dfa 0xefc2004bd987b2 0x8c05b4bdb8782) (w 0x16e433f4bdd8172 0x289e30a8a2697bf 0x2f863bd8a030ca5 0x13fe280841309fd))) (q (q (w 0x2272280c9b10f81 0xf7c25b4be3861a 0x2f9e23a852e97cb 0x18c431080ef13e9) (w 0x2fa60d3852a93eb 0x2fae2ea86611301 0x22725f6c307113d 0x5a40424bef860e)) (q (w 0x2e4130802b0872 0xcec34541698166 0x1f0c16282530b86 0x22bc1b683bb04fe) (w 0x2dc25f8c64510d2 0x2fd63568bf38c8e 0x1a225fbc5830ca5 0x11f40b44bf98b86))))) (q (q (q (q (w 0x2fc400a805d0122 0x3a407883b70ee2 0x21a44578bf506da 0x2fee27a84ef0d5a) (w 0x22ca5fec59d1161 0x22741868bff899e 0x9fc5ba4bfb97f6 0x191c1b683b70776)) (q (w 0x133c459830d113a 0x1ab443488af17f6 0x30063ef869e97f7 0x227c601c31317fd) (w 0x30125fdcbfb180b 0x2fee5fd8c0583a2 0x1552603c3131165 0x1cfc4534c098b72))) (q (q (w 0xbaa605c0cf0996 0x43c3b881fb1206 0x22745aa884b0216 0x4c426588a7061a) (w 0x229426788b31816 0x302e6028bfb116a 0x22c4605858917fd 0x1c541568aee97ff)) (q (w 0x22744258b5b1326 0x21a4457830d16aa 0x22cc605c8a70d6a 0x2ffc26784cb114a) (w 0x227c6028bfb116a 0xbac5f14bff9806 0xedc1dd8391067a 0x1b2606c8af1206)))) (q (q (q (w 0xeac0c4803d015e 0x303c55183b2981f 0x21a44578b5905d6 0x303429a890317c6) (w 0x133c09681291166 0x2ffc601889f180a 0x14f2551cbfb116a 0x11dc5fe453d87be)) (q (w 0x12d43b38adb080e 0x2d544254be387be 0x2a8e5fd88b51546 0x2a8e55184cb114d) (w 0x302a59ac03f1669 0x22cc2c488b10996 0x227c6028aa3099e 0x2a8e5fd88b51806))) (q (q (w 0xb825fec03f0af1 0x22925ffc1e70daa 0x11d43f64aa39546 0x14ac4ce84b29807) (w 0x30163c8868a933b 0x302e32985010a5d 0x2c0e28686611605 0x198452dca5b0fb1)) (q (w 0x30461ab8c0d92a6 0x302a609c5890ca5 0x1dc2605c58908e6 0x27042594c1580ba) (w 0x12924e0c95d12e6 0x1f1c3aa867905be 0x305e24986611382 0xdcc1db8a070d15))))))) (q (q (q (q (q (q (w 0x11e43004a079536 0x1fb423a85269833 0xa8423c8ac49837 0x2a7c249899c983b) (w 0xf742b04c1f914e 0x175434f4c218bae 0x17fc56085309847 0x153c1a18bde984b)) (q (w 0x5640fd863905d6 0x160c45541598c92 0x566078815897bf 0xd0c1b68a2b1169) (w 0x30a636e8552984f 0x15142a685b91501 0xf3c45586410b26 0x258c4ae84a3129e))) (q (q (w 0x149c3bc87771352 0x2ca44a74c2b8926 0x16f42dd89e09653 0x1ee44b18b850cfe) (w 0x22d4417826f0ca6 0xd0c1b6836b0e2a 0x22b44508867115e 0x7e41754c2d90d2)) (q (w 0xf441e98bd2985f 0xdc25284a9092e 0x33c07480f10ee2 0x2f4e45688a110ce) (w 0xedc607cc0f0765 0x4c46178027131e 0x1ee44d48bd305d6 0x22bc2c48653185a)))) (q (q (q (w 0x142c282850310d2 0x30b6286884b037a 0x30bc013898f181d 0x26a45e982eb0262) (w 0x264c28186530f72 0x6f44578c2d1162 0x2f4e434850d1096 0x181458484bb0add)) (q (w 0x264c1d981851762 0x7e42a74c0f8c9e 0x303c4c78c318b8e 0x160c45586490a8a) (w 0x2f4c43488af0af6 0x30b445881bd0a06 0x22cc286884b0222 0x2caa5e9c8a5099a))) (q (q (w 0xa1c14788ab0c9e 0x2ce40c4857b0b06 0xda438a88b5131e 0x22745e9834306da) (w 0x22cc0de8111061a 0x2a7c28684cd1096 0x22a443488af0a06 0x12fc0c44b2b9546)) (q (w 0x1fb42b7898f0126 0x193c2a285e71096 0x22c44558193034a 0x22cc2c48583152e) (w 0x15ec43488af099a 0x21405b4bd38cc2 0x52c20784510016 0x6240c084e70a3e))))) (q (q (q (q (w 0x303e155898f0126 0x1fb46078b011095 0x22bc3308bd3018e 0x22a44178b2b10d2) (w 0x162445840c79546 0x27043e38c269603 0x133445388a50926 0xdb445a86611656)) (q (w 0x24c23280b897a7 0x26c442587ed0a4e 0x1f440c981a5055a 0x16246138a971162) (w 0x19840948bd31166 0xda41a18b2b018e 0xd7443488af0e2a 0xdac417836d116a))) (q (q (w 0x22ca063caa31152 0x22d41a18bd31672 0x2d7a063c0c706da 0x11d45164bd3820a) (w 0x1de44258c0f0fda 0x2d7c4d480fb020a 0xdcc41780e1150a 0x22d41b8879106c2)) (q (w 0x229c4528493182e 0x227418688b3099a 0x22a443488af018e 0x2d7a063cb2b1546) (w 0x22940828c0f81c2 0xc3445984cd114e 0x212c0e3882f1656 0x26ec45a4c2d837a)))) (q (q (q (w 0x212c616889d06da 0x73c3f68475037a 0x31e55188a9018e 0x302c619c5c31161) (w 0x1ddc5938c1a986b 0x19845aa89c11096 0x2a8c4548869115e 0x229c45284931656)) (q (w 0x73c5dd49c1899a 0x11d423987ed1162 0x20bc0c98c1e9777 0x2dc442580ef020a) (w 0x21a445781cf159e 0x2fc41db4b71914e 0x306e4ae895697e3 0x14a44258777020a))) (q (q (w 0x2dc45f8818d037a 0x229c45289c1116a 0x2eec59584cd0c86 0x270655188a9018e) (w 0x197c3238c350d15 0xe3c4dd869d116a 0x25cc0c681bd1096 0x194a5b8c5270eee)) (q (w 0x22d45f882bf1602 0xedc1dd838112a6 0x1dec4b98a0316e2 0x270445985270eee) (w 0x2cac55188a91776 0x2f8429349c1818e 0x22cc5b8c4730b12 0x22a435586a71162)))))) (q (q (q (q (q (w 0x178a60fcb2b1546 0x1e6c3d085bf0816 0xe2c1c685830e1a 0x254c34c865304b6) (w 0x258c4b98a030cf2 0x259c3bc87770ef6 0xd6a3d0c6610a4e 0x1cac194884b0326)) (q (w 0x179c3cd8253131e 0x153c30685bf03f2 0x19242a285b904b6 0x22ac33a86790a56) (w 0x15ec2c189631362 0x254c5ab87d90fbe 0x1fb415f83b30702 0x1e84232847508da))) (q (q (w 0x22bc45986b70be6 0x22a443488ad10ce 0x22d433082db0732 0x22c42398c2a8653) (w 0x133435888a7114a 0x73c60187a08e57 0x22cc35b83290be6 0x270460f88b50e56)) (q (w 0x2a8c45488ad10ce 0x305a194c0c71656 0x229426688a71656 0xca444e830d1166) (w 0x197c4dc869c8e57 0x18fc12982630d16 0x1e8645786a710d2 0x212c0828a910965)))) (q (q (q (w 0xe0413f87a10722 0x1a9c5dd83b70776 0x2294249872b116a 0x30b445984cd114e) (w 0x31c194889d061a 0x31e55188a91656 0x1024194c0cf06a9 0x1cae2c988aa86ab)) (q (w 0x1a743ed8a45129e 0x18fc315865f0cba 0x192c5a247a18926 0x253c4e0c8ab12cf) (w 0x2a46249877712ba 0x2cae32585970cb9 0x2a4429384731865 0x1e82548c63f0d16))) (q (q (w 0x229c4528a91070e 0x227c55188a9099a 0x31c44f8c07018e 0x2a462668a9e8f43) (w 0x2a8c45487a1180e 0x227a3d0c0c7113e 0x1fb25a2c0c7180e 0x6340d7813100c6)) (q (w 0x15bc00085709777 0x2eec60a81309807 0x6bc41787ed01de 0x22aa5ddc18d034e) (w 0x253c549869f0f7a 0x14bc3bb895d12e6 0x124c31c82d51776 0x2eec59f47bd870e))))) (q (q (q (q (w 0x1ef417780cf01d2 0x22741c38aa31152 0x1ef6063889f060e 0x174c2ea85711155) (w 0x1f7c182869f03fe 0x1b0c1658639157a 0x49425982ef0ed6 0xe1c44e87bd01f6)) (q (w 0x124c063889f060e 0x1ef655188a908e6 0x253c2ea86c31801 0x25741cf89de9777) (w 0x277e239894f1776 0x229454f87bd1161 0x196c32a86a3114e 0x1e845a284cd0c7e))) (q (q (w 0x2fb23d0caa31152 0x2a7c4a747bd818e 0x1ddc4ae85451156 0xde441781a70a62) (w 0x12ac3d087bd113a 0x22a423980c7113e 0x12ac54f4bed9546 0x30561ec8a729803)) (q (w 0x164c60182890aea 0x30044a788ab0c96 0x14c452b877712ba 0x22bc54281a7113a) (w 0xde45f74c1f90d2 0x13443d08c1f105e 0x11cc063889f0956 0x26a45f68aa31152)))) (q (q (q (w 0x2fb43bc852697db 0x300455188a908e6 0x2b925f6caa31152 0x197432588ab07be) (w 0xde441781a70b3a 0x22c435187bd113a 0x22a4268863f17da 0x1e84063889f1546)) (q (w 0x22923d0c8a50956 0x301a3d0c7a10926 0x227c3d088a7099a 0x15142a747a1818e) (w 0x22ac1ef839c8f7b 0x2fb62ce865c95cb 0x13344538ae51149 0x227c3d088b5168a))) (q (q (w 0x2b9655188a9018e 0x2a8c4548a911689 0x164c2a286c69523 0x30061e785b917df) (w 0x19fe4b186cf0cfe 0x22d41cd83a114e1 0x22a4063889f0f42 0x254a1cdca911546)) (q (w 0x1de43ec852b073e 0x2d14452839b0cfe 0x31c44f87a1116a 0x2a445728aa31152) (w 0xe6e3518bec818f 0x31c40683991599 0x31c18c880c873f 0xd7c4778a9a8cff)))))))) (q (q (q (q (q (q (q (w 0x29ee53d852a8f43 0x2034548c3191165 0x2f944534aa3818e 0x1974205864d0bc6) (w 0x17cc358859d0b7e 0x102e295877712ba 0x192c2c985451805 0x2b962ea88ab0bc7)) (q (w 0xbf42e9840b1162 0x8fc360879d0f2e 0x219c5e6895304f6 0x25cc1cf889f115a) (w 0x25a412d852b0eee 0x22743218661152e 0x25cc4a9832b1546 0x198454b852b0eee))) (q (q (w 0x102e063880d0616 0x182c31582ad1809 0x22c42e1859d0736 0x21a445785d30baa) (w 0x12ca3cec63f0d4e 0x2d1632688a70202 0x19742bd82fb0ac5 0x1a643098615168a)) (q (w 0x31c406879d0d3e 0x1a9c4e0863f0d4e 0x25cc20588b50c7e 0x14ac3bb895d1412) (w 0x102e551839f113e 0x22723cec5db0d31 0x111c22649c18616 0x25cc4ae85db07b6)))) (q (q (q (w 0x11364d38560888f 0x2b924d3c63f0cb9 0x26341cd4ae58ba6 0x17e24c6c6410b86) (w 0x2f2c57b49d193a2 0x22d44588ae50cc2 0xe7c44f86a70d62 0x1e845674aa39546)) (q (w 0x6844178aa30f43 0x65c42581ab0fda 0x21a4063880d0816 0xe7e1cf889f115e) (w 0x102e0638acd1019 0x190c205836916dd 0x155c2f183f49547 0x62c26381c108b6))) (q (q (w 0x30406180c5030a 0x8f403a40c18c9a 0x1bbc091813b014a 0x1c1438380ff0db2) (w 0x14c4214849710f2 0x5840ae84a9094a 0x1bb437989b51362 0x19e43e987cd0fa2)) (q (w 0x20bc45a81a10cc2 0x21d4079834306da 0x263c0608771003a 0x228443388af1546) (w 0x190c2818869115a 0x1434425850b0a0a 0x33c205839f153e 0x1d6063880d114a))))) (q (q (q (q (w 0x2ebc07e80570245 0x70447783b2814b 0x11e46048a8e8183 0x1ac445a88b10cc2) (w 0x1bb405240fd8d4e 0x1e0c473842701ff 0x2a5423a8057170e 0x15ec14982ad1162)) (q (w 0x1fb407e865d076a 0x22bc4c782530182 0x21a445688a110ce 0x1434425864d0816) (w 0x4ee063880d073e 0x239c3c183d101fd 0x15ec23a80570a62 0x228443380fd0cba))) (q (q (w 0x1934205839f115a 0x3a07ec0c7101a 0x25421784ff09da 0x2ec353826d02fe) (w 0x2c9c15a80c10162 0x4ec07e87ed0382 0xcc015882f0342 0x1dc45ac801d01e6)) (q (w 0xb4c16a82e505ce 0x1d431a86390c76 0x21a445780cf114a 0x140c29180c7101a) (w 0x2a7c286884b0c86 0x57203ac40b073e 0x3640c386f30266 0x309c41780930fa6)))) (q (q (q (w 0xd0c1b58715074e 0x3f60e08869115e 0x3fe17581f70181 0x20bc0d080fd1149) (w 0xb543b880ff06d6 0x140c063880d05a6 0x22bc4348b2700ea 0x102c1cf850d1096)) (q (w 0x9c01680b081fb 0x24c0c481150ee2 0xbc438a83a7075e 0x70459380fd05de) (w 0x102c2818869115e 0x14344258a9f0c86 0x1a6a07ec075073e 0x16ec57289e10716))) (q (q (w 0x258c4b9867b0b7a 0x9bc29887790eee 0x219c45783430e2a 0x141443488ad1142) (w 0x1984205839f0a16 0xb540fd877081ff 0x11e407f82ef05d6 0x1a9c35888b51162)) (q (w 0x6ac03a86430816 0x31c40680fd0fda 0x22ac1f186c480eb 0x2ebc052859301a2) (w 0x1e0c1e983d10dda 0x15c2988a7911ce 0x19742bd88a508ea 0x3f43f681ab00ea)))))) (q (q (q (q (q (w 0x22844338a9f0c9a 0xe7c063880d115a 0x2df405240758c86 0xf4c1e886ed175e) (w 0x15c29888e70f06 0x15ec3f681ab08ea 0x1a9c052c65d164e 0x22b44508867115e)) (q (w 0x1d401b864310d2 0x31c4068a9f0c9a 0x102c1cf850d1096 0x219c45780a481fb) (w 0x190c43488ad1142 0x2a7c3268075006e 0x143442580c7101a 0x2e02052c40b073e))) (q (q (w 0x2b9433c869b071a 0x16f42dd896312e6 0x14c454787790eee 0x228443381ab08f2) (w 0x20342858505115a 0x22d4330839f018e 0x29435888b101fa 0x2b9434d40ff8816)) (q (w 0x1984298877712e6 0x1ac445880fd116a 0x7040c48381014a 0x23454f81170816) (w 0x143442580ff0fda 0x3f61cf850300ea 0x104263863b16dd 0x68441780790162)))) (q (q (q (w 0x31c406864d0c86 0x263c05283ab074e 0x2a7c08b81c10312 0x1d407f87ed011a) (w 0x212c457840b0a06 0x1d6434839f0a1a 0x22c403a847301f9 0x229420580a50d62)) (q (w 0x2a44063880d1382 0x2a4203ac0c7101a 0x1e6063880d0c86 0x1d2a052c0570a79) (w 0x1a6a07ec95d1412 0x28cc40640ff85f6 0x22a426488a7018e 0x19fc45988a500ea))) (q (q (w 0xdac1b6882f116a 0x70c1dd413b8686 0x90412287c3072e 0x15c06c812282ff) (w 0x74c0e687ed105e 0x22a4063880d031a 0x21c0bd41f780ea 0x20bc03780b3031e)) (q (w 0x13dc5a88875010a 0xcec19b84f50a6e 0x2fc413f88ef16ea 0x1bd40fb8bf50776) (w 0x144c4ab876b0dda 0xe040bf898f1096 0x40409d8869115e 0x1e435984c9114e))))) (q (q (q (q (w 0x31c40680751152 0x1ba42898c1a80df 0x22a40e181f71096 0x2f8c395408780ea) (w 0x18c402b865d0af6 0x212c5938ab50fda 0xedc03788b516aa 0x21a44578101010e)) (q (w 0x124c09d80c7101a 0x1e435984c9114e 0x203454880751152 0x101a037c8a5018e) (w 0x270203ac0fd0e76 0x1be063880d00de 0x2b3203cc49312ed 0x1be063880d00de))) (q (q (w 0x12d2043c4dd0949 0xce419e40c78202 0x204a09dc3bb076e 0x233a0bdc315099a) (w 0xb545c7417f8622 0x129a0fbc2eb05de 0x298c13a411f823e 0x23a41e183c111ca)) (q (w 0xb962e985e2847b 0x2eec3ef88f10d3e 0xcde18388b885cf 0xac61a882b11455) (w 0x26da1cfc50717d1 0x28fc474440b8d4e 0x10be0cd8a9c884f 0x267226ec30d1171)))) (q (q (q (w 0x14f608285090326 0x24022abc0c711d1 0xc4c467467b8632 0x1b660f982ea8cff) (w 0x1fca10fc21f0ae1 0xdac0a546e98c92 0xc5c45046ef8666 0x1c1e4d48bd68e0b)) (q (w 0xf0457e472b8f72 0x4ec175474b878a 0x1fb62e486908277 0x4c2417c30b1025) (w 0x228a425c1bb00d2 0x161c3a548a39352 0x239e32182ee8e97 0x155a4e0c6611389))) (q (q (w 0x155e1e183c10992 0xf141e182cd0c3d 0x1c1c3b14a338cc2 0xc5440945578aae) (w 0xefc1e084ea8e0f 0xb2c1a189da89d7 0x28cc4d186791172 0x1f441e283c30cc2)) (q (w 0x28243a588a113ee 0x28ca3a5c2750eaa 0xf0c06e84a713ee 0x11742f74a33877e) (w 0x298e2ba856f041a 0x153a547c117098d 0xf5c2a94a918b86 0x15fc59b4a9f83d2))))))) (q (q (q (q (w 0x2ad628389c09547 0xe1c48286a7119d 0x1754578869f0cc2 0x18411c4ae58a0e) (w 0x2cde4c783b295fb 0x22e403082bb13b9 0xc5c186857b1142 0x148c2684b458ca6)) (q (w 0x2dbe3228bf896a3 0x18425bac2cd0ed9 0x304c47e4b7d8576 0x22e41b689cc9703) (w 0x74418b830d17f6 0x2e063958b810d5a 0x214445c8b5b131d 0xaec1dc8b55061a))) (q (q (w 0x163c47e88a10d6a 0x74447b88770b12 0x1cac5c089050ca6 0x19fc47284cb11d2) (w 0x332428c3191026 0x43407482d5093e 0x8cc14283b89703 0x2e962e18ba4970f)) (q (w 0x26da5e5c5450aa5 0x19145b24bd78d5a 0xa6414e86fc96cb 0x1bf600188f510e6) (w 0x2f8e15084770bfd 0x204a5f2c26b0ba1 0x214448084cf0aae 0x192c55188f08aaf)))) (q (q (q (w 0x23b2428c3c50782 0x2b6c2bd855709d6 0xf040bd842689d7 0x23b427587670786) (w 0x1684450417b8aae 0x214432e417b82f6 0x23c2213c17b1412 0x1cec5ed857f150e)) (q (w 0x155c4768473084e 0xa742ff417b82f6 0x5ee320817a884f 0x2b9434c82e511e1) (w 0xf0425886c30fbe 0x155c47685070786 0x5ec35389050cc2 0x12c436182e689d7))) (w 0xe1c28383c30782 0x13ac467855711da 0x5cf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121523314164293729),(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(55,1376296),(58,272378244514514777173261467656),(60,4169428079254438199318),(64,1843241),(67,1531276106215890964),(69,15089787958356128948230),(82,4169428079251955064849),(84,37783433377477285340905520),(96,579414276066963901515499298961),(99,1540278906820018201),(100,12081062043),(126,124825649627337670324174870),(127,210014909087783),(143,12544168821175361937417),(147,1099005867595505828),(157,633896029395852145253445492884),(170,9298023808193663434908),(172,14020570430648880242813),(180,66800826099900788803485832),(189,140754199388227),(191,12885450777),(228,725165861937872926),(235,1315075283132653572),(244,1139538264241840292),(251,9002898420463094104198),(254,810742502202318980),(258,10847144907794660253702),(263,4464580488033418338326),(264,126455515512999),(265,126455515504774),(267,3449191),(269,684626315781480472),(270,124807187701924),(271,609138438975003871658112262309),(273,58337681405923517195878537),(286,14362091587),(287,14499618255385133416482),(313,210014908588079),(314,22817710147),(320,9003074085038287397028),(328,67102393539577835217404039),(333,1080969466973855761),(344,4612068869480255070237),(356,8633891476446593253538),(364,102266662445202),(370,136904700715105),(371,136896781672515),(373,103366241058964),(378,12101573076290526912520),(380,188022327517215),(404,720660063085305865),(407,124826092160020613624643610),(410,95668787273862),(411,12080144449),(414,1053947328648847525),(418,208915598417979),(420,14020088513050473570349),(423,4612235504316674703380),(426,812137028449373329180016017429),(445,9335106447525364908189),(449,63475173286816934754680979),(458,67102467322050530428240014),(461,1139547611433173233),(462,4612122915425703477313),(463,1585320400987365405),(478,80273342496835),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,9003074085040837533865),(491,13691822212),(499,12027736550504854511622),(504,126458200178887),(505,117661570228358),(506,126457663250566),(517,76473782584192612475347125),(518,15053020595190753755202),(520,923326993851793540),(523,932334193106534532),(526,986377388634980484),(528,119860593524899),(531,111225344864159681416273961),(535,12987016787982039638033),(547,15237519563324868132943),(549,846776247359185044),(550,12654961887705280823366),(551,4612235505416387600413),(565,123314603042287727034376258),(575,72845418376549429549342860),(592,119861130453138),(610,12950091770787864870978),(622,12080586819),(623,15495814512753716641818),(626,3210102802481169088543),(639,138553499295900),(640,3088737),(670,436896998113927197),(673,222108194725954),(680,129757942939812),(683,1843267),(692,72845455238512379174199438),(693,1040454673118060696),(735,1639371844329504812),(736,1639378441399271468),(742,109413085282471),(744,1135039063399170220),(752,274853821881965740856030101538),(753,136905171460193),(758,131957436235950),(759,131957436039342),(760,131407076245678),(781,257522661221316976362240917526),(783,1927607717301207090),(823,74357940935341591244529842),(824,138555311210682),(827,208924121587772),(829,16643547161),(830,1535796200598241340),(831,12885893187),(839,1153060608667254972),(841,9002880402216092672153),(862,14351864145614343290884),(863,136905640345625),(864,14352044302795457003554),(865,3514711),(866,14647012050793696116740),(867,1121526065158439108),(868,14942159955973048942596),(869,15089733908562725355524),(870,7748447747163028619411),(871,1878069769795043388),(872,14610298719827390726178),(873,1391681010038964244),(874,3547445),(875,4612235516961259929620),(876,103366241099924),(877,7047444454062500708488),(878,124806717800596),(879,3547409),(881,3252501),(882,117659019165761),(883,3252503),(884,99517144924307),(885,25692699076967891776733192),(886,3547417),(887,8043649714781443809426),(888,3318043),(889,3547421),(890,3547423),(891,3350817),(892,3252517),(894,279805278959052586913141997607),(895,8781690634858913120422),(896,1085494518219325606),(897,130870057112246264401264648),(898,11275280451),(899,10201096233),(900,14610298737421724516418),(901,14905446625006743552034),(902,15089914065743839068194),(905,12654736679682808512532),(906,8633945525140149616802),(907,67102504287595721995239566),(908,34155733495849772264980502),(909,8633927506343123763357),(910,9003029029250066129060),(912,7674552683927042113669),(913,3252537),(914,14942340130748496445506),(915,117268165960611931365933084),(917,3088451),(918,129202415255684),(921,3547457),(922,216060880773186),(923,14462706768234515324934),(927,544992735355641876),(928,31435871731117794429026326),(929,1080950779504418839),(931,15385134048311459332122),(932,235851754487888),(933,1098947035468046403),(934,15827855906080488570906),(935,218259904028738),(936,224307217981506),(937,80273342496803),(939,13208364209916567281702),(940,5030485762246745865807893004697665),(942,436896998315573268),(944,9150296698028592652373),(946,188574633541694),(948,4464621033075723862064),(950,1878068121400131634),(951,80273342496875),(952,756685010740740136),(953,113260906021007),(954,80273342496852),(959,13577312602189640368176),(960,864771401797632064),(962,1134987379439861884),(963,1080944183911415920),(964,963850593599782998),(965,1035908187637710950),(966,20771479608898944531284343422621917218),(968,9335106449725394895010),(969,3481959),(972,277331515939624790701357154348),(974,1720442135448895567),(975,684627416702812184),(976,77379886400846562447302801),(980,3481969),(981,103366240927877),(983,136352327270441),(984,1008886589873487968),(985,810728206269186100),(986,657604719426961424),(989,16644571177),(990,1099008067021627556),(993,1153060604975915181),(994,544992186069606422),(996,1035933473250533440),(997,636377351706853698213279768712),(1002,1724930340168548374),(1003,1117012568181407864),(1013,76171218831155811610493076),(1014,9335178535359059959996),(1017,1098977826223325331),(1034,1035926876180766772),(1047,10201096245),(1050,1080990366486618164),(1060,711649014467035166),(1061,6235715653377287422097),(1065,968358042658701342),(1082,1098981675319574661),(1084,2150145892881844370974053398265860),(1105,1878047778421317657),(1117,12101573076292473487368),(1128,29319587432472643843104793),(1139,1121499673456427156),(1141,5192923329947815094563755007525026),(1143,8633945523490613641361),(1145,210013231210558),(1148,887294898700722322),(1149,1657386792460812336),(1151,1139531116677685405),(1153,103912238424168),(1155,7932901679850289528979),(1191,1540287703718486098),(1192,846776247090651269),(1193,210015110283326),(1194,210015110283295),(1195,1540282755446382614),(1196,14021056788619290386500),(1197,210013029818430),(1198,3383639),(1199,1544791851490902024),(1200,210015110307871),(1201,3416445),(1202,3121505),(1203,140754200461543),(1204,4612235516962065334304),(1205,1071984270166614182),(1206,1720442135448969278),(1207,186922815889428),(1208,8855121781692070961176),(1209,3383679),(1210,3137917),(1211,4169428079254236872726),(1212,6494006103054195196039),(1213,1540278907021344799),(1214,135802303979668),(1215,3121521),(1216,37783433377478385121165392),(1217,945894392933638166542572634174),(1218,1067452076055724084),(1219,134702322122872),(1220,1157564209166024768),(1221,1157562001754161216),(1222,1153060609539842268),(1223,8633945526239057166495),(1224,3137913),(1225,633898146528692006745246269599),(1226,463918596079403028),(1227,9150310206077084893214),(1228,96718234826099057001496593),(1229,869283249036984350),(1230,3579091736498884837398),(1231,3137889),(1232,1724931989905735712),(1233,1860053722890649650),(1234,111225640025578959729721392),(1235,1153060609539883240),(1236,3416405),(1237,2892117),(1238,1544788004810915872),(1239,3579091736498885148704),(1240,3514721),(1241,210015110414430),(1242,3449173),(1243,77380587633871626241056949),(1244,210562987049040),(1245,68725986951199),(1246,3579051200253008281620),(1247,1535780805556174880),(1248,210015110283329),(1249,210015110414398),(1250,210014908956737),(1251,7121168378863580069916),(1252,57429843203460139597349006),(1253,70729281728435107755532450),(1254,9445818439364976648352),(1255,67101249760377172994998414),(1256,14130714927699797540944),(1257,136905640345652),(1258,1153060609002799292),(1259,9445872510601272983731),(1260,139104663568468),(1261,1098981675319574697),(1262,1044934631164813448),(1263,34155954870293305093668929),(1264,2150158270771006118241827568320546),(1265,139104663568436),(1266,1098981675319402643),(1267,9445872513898734166197),(1268,810733705236750468),(1269,968373436358566035),(1270,4612122919273658318879),(1271,689132662241525788),(1272,131957435981998),(1273,1116972980930379896),(1274,1139546507558756505),(1275,3514709),(1276,6641553030194527731764),(1277,725163659089313856),(1278,8892375584755768656008),(1279,725165861937872960),(1280,127554691555464),(1281,3449209),(1282,544992735221399572),(1283,42540427933790804557171224708098810013),(1284,3383655),(1285,9150454357554480742416),(1286,9445872508952140120240),(1287,36574175471425634928410672),(1288,8560329678483520290951),(1289,72846562326919316090921136),(1290,22885113960),(1291,8560158544446727987336),(1292,9445818439365110866080),(1293,14094852755069543628822),(1294,3579060207451860369430),(1295,8560158541147924643976),(1296,689133764974657566),(1297,689133764974641182),(1298,9445872482559699689625),(1299,563016480854794300),(1300,562997787881865236),(1301,25502392380),(1302,12986944728737794727953),(1303,117659019165749),(1304,208915598770236),(1305,562996687162220569),(1306,9482761497890326970421),(1307,102767697741328520686772306),(1308,307042076882473917298936135724),(1309,1008928926440472731),(1310,554661822473859659052858130574),(1311,1540284404713799750),(1312,5829855727766254919704),(1313,1477288986652835910),(1314,3449175),(1315,1108016365787996358),(1316,1724930340168548422),(1317,3449161),(1318,26297162157932335048474646),(1319,1531283802394566676),(1320,623995533130319276180722254020),(1321,76171182140357687318487176),(1322,633896029395861152452834492561),(1323,9335106447525834768546),(1324,73753330478607133639844046),(1325,210564866326588),(1326,194072191909948),(1327,4612235510913610252320),(1328,1589824000614875206),(1329,609139043437913678975786860679),(1330,1535784652907249672),(1331,15033630807),(1332,10201342039),(1333,98966247579672),(1334,1139538264241578148),(1335,8560081976655388745861),(1336,563003286044000288),(1337,1540284404713824326),(1338,180875367694404),(1339,53332421361696),(1340,3837359660480604667912),(1341,549492487161888800),(1342,105563317248024),(1343,1531271707766267929),(1344,25502392428),(1345,76473634987712128990462130),(1346,1531270608053510173),(1347,1153058410180968679),(1348,633901773896676369313228562610),(1349,1153058410315186357),(1350,193520556793888),(1351,74357129229057803179778183),(1352,9335151512112833773732),(1353,1540282755446382662),(1354,193521630584864),(1355,4612235510914549776416),(1356,3514697),(1357,77379886400854259230040221),(1358,12987016787982039646225),(1359,9335151507164628287620),(1360,140754200477928),(1362,810733700538114069),(1363,3137895),(1364,604184865207470203026176385044),(1365,14021056788617746677780),(1366,1153027620096827559),(1367,5192893617573557357054497188839568),(1368,208919893876858),(1369,117658348167263),(1370,1720443783642538049),(1371,1711436586065436741),(1372,186926976639044),(1373,12101573076290661130248),(1374,3547447),(1375,194069507227668),(1376,3023201),(1377,70730683680981960566825122),(1378,34156139369260888378179616),(1379,115459537063183035778678894),(1380,12101573072442370629640),(1381,12101573072442370629657),(1382,12886278169),(1383,77379886400860856299806865),(1384,9335174032860555124968),(1385,12886376473),(1386,864776896871931929),(1387,1139547611433074881),(1388,138549740404761),(1389,3481929),(1390,58337681405923517195919520),(1391,562996688168910868),(1392,186930197864530),(1393,7121298999746992791697),(1395,12885590041),(1396,1477256001304002630),(1397,3579060210201176481821),(1398,68725315698719),(1399,633896030576466281221019943071),(1400,1720442135448969310),(1401,594278926303732231058777817224),(1402,14130714927699528908848),(1403,193521630584926),(1404,117660629778473),(1405,117660630450262),(1406,8560081976655523029127),(1407,138551351017525),(1408,1080956277666684968),(1409,563003283292282909),(1410,117660629778485),(1411,36876296205328605363290134),(1412,9076897086833086128283),(1413,9187586568372283572449),(1414,1121530463808970977),(1415,136904701427878),(1416,4612068869479717904409),(1417,616568192026378310131313221654),(1418,16644472873),(1419,869298644079460476),(1420,2941257),(1421,8633945525139679756445),(1422,15975024496765919461384),(1423,1099008066618425413),(1424,13208377720715449253926),(1425,1134993975838171159),(1426,9445746381770938777757),(1427,77379886400857008009109649),(1428,886468435123296017398301769766),(1429,1153058410181042407),(1430,98966247473193),(1431,210015110225951),(1432,1121520015158804504),(1433,1121522766152777752),(1434,9076843046387410083975),(1435,579414275993122874328551260319),(1436,68727597760572),(1437,846776246755106969),(1438,9445602264932722991264),(1439,3579091735398031032340),(1440,887303695062114436),(1441,1130537659506532500),(1442,113647919243697520208977987),(1443,140754200354997),(1444,3088727),(1445,210014103674911),(1446,25703686248),(1447,4464580491881843695638),(1448,16644751457),(1449,75564874335441879278280861),(1450,68725315903519),(1451,563016480854884414),(1452,103366240837765),(1453,9445818439364506919072),(1454,1130537662727880868),(1455,423386199433068564),(1456,16644923433),(1457,47834460315668),(1458,1153060609606951100),(1459,131956831281236),(1460,13208377720715449483302),(1461,103366241058837),(1462,186926976639058),(1463,1153060609606951132),(1464,66528037576798),(1465,1035914782559625239),(1466,1878068121400131637),(1467,9150589481488032718968),(1468,981897982156210240),(1469,53199119357155448965939336),(1470,77380144848956864553558185),(1471,25502392427),(1472,968373436022988947),(1473,869298644079050780),(1474,208915598368797),(1475,633895424932888291445398864032),(1476,1139542110049312935),(1477,25636462686),(1478,210013029646395),(1479,108312969494662),(1480,193520556310559),(1481,210014103388219),(1482,3088743),(1483,15053047628335000698926),(1484,981902380337037398),(1485,25502916733),(1486,186923084324932),(1487,9335169515514481582200),(1488,9335151509363249086651),(1489,14905446627756327927842),(1490,9445872510601608528059),(1491,1134993975838253151),(1492,563003286043983904),(1493,563003283762053151),(1494,14942340134597927993410),(1495,14610298741271156064322),(1496,8892384591956164354210),(1497,134153036538019),(1498,1130537659036631188),(1499,869294244891959444),(1500,9445602259978812637200),(1501,4169428083102863474750),(1502,633897842784550031554388033552),(1503,8855419053362740494448),(1504,208915598770267),(1505,42041825443638678169279933591151755396),(1506,74357498236005667501834374),(1507,3579091735399373209620),(1508,227057339318334),(1509,1099005867930976420),(1510,549499634189058080),(1511,62870636662092569238446220),(1512,53198639737299335484866695),(1513,423386199433142292),(1514,194072191680574),(1515,76473782561664168978030773),(1516,1477290086164463684),(1517,180326886932547),(1518,7674638256168252850309),(1519,1035920281392980008),(1520,23690420328),(1521,13577312605488242237457),(1522,1135039063399170237),(1523,1585320401456857105),(1525,4612194984565888835664),(1527,136905037242564),(1529,77380587377131808972079252),(1530,76472859994752709356159124),(1531,25233924199),(1534,74357719596934552016199815),(1535,15975623494759893843988),(1536,136904700698693),(1537,75264709141079201391853665),(1541,544997683829129248),(1542,68725785477180),(1543,3468379745757778124822),(1544,563001634629001245),(1545,25233924209),(1546,1540340480477945941),(1547,563001636306985013),(1548,111225344855152483302244369),(1550,34156139369260887371415569),(1552,13208377720715449483343),(1553,1720437186975481918),(1554,34156213156237183216386080),(1556,9003056050848098713748),(1559,103366241132692),(1560,9003096603038974386349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2590623,get4 s2590623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2590623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151402887cb1141 0x23c445c84031596 0x1d6c3a58a3315b6 0x239426682751026) (w 0xefc47b83c10c82 0x23a40bd855711da 0x23b4239867305ce 0x2c642b042758aae)) (q (w 0xf042ea857f17b6 0x1b9c08443c1878a 0x1bf43688311060a 0x17fc30b8299052a) (w 0x21cc34d8b931696 0x23b4002800311ea 0x1eb417283870aae 0x2af439d89731532))) (q (q (w 0x1a9c4678bdb0e8a 0x11cc1e088f105ce 0x23b40bd8275120a 0xcc17540038aae) (w 0x153c0f483d70d06 0x1631f81f30aa6 0xcda084c9a10d3d 0x16344508545000a)) (q (w 0xf0447880030af6 0x241435388cf08e6 0x5ec2ab88ed04ea 0x23b4266823c8007) (w 0x155c533417b8aae 0x5ec383423d82f6 0xb9e0bd882e84eb 0x22e454586b102fd)))) (q (q (q (w 0x9d445085a305ce 0x204c11e88e90c9a 0xe00188fd02f6 0x5ee30884530c15) (w 0x182a0bfc0030cf5 0x19c1de423d8bd2 0x3bc0b7427580c2 0x82c11b42e7838e)) (q (w 0x23f42be81f311e2 0x128c4d487b9168a 0x3c44728275077a 0x24041df83c301d2) (w 0x5fc409857b0006 0x9d2275c6d9066f 0x7cc324823b0fe6 0x13ac38a82a5066e))) (q (q (w 0x204c2bd88f710ee 0xc480867f02fe 0x5fe00189010e0a 0xc480872b0ca5) (w 0xc48084dd02fe 0x5fe320839a8007 0x9d632480e90fe5 0x148219bc63f15a1)) (q (w 0x165c19b439b8826 0x13ae32482f089bb 0x1dd2290c1450681 0x17ba2abc0e901e2) (w 0xb4c176467b8506 0xa944e5467f83e6 0x82415482388dcf 0xe2c1c689e08dfb))))) (q (q (q (q (w 0x1c1e01a81fc8e0b 0x2f32395c3791065 0x15fc61047458cc2 0x204e0d68a408e97) (w 0x20be129837b1741 0x214606a80e30d95 0x3c00a80190f3d 0xce40a548739042)) (q (w 0x160c2c489368673 0x239619882529143 0x23b649f800f177d 0x8e01680230461) (w 0x23d601880250461 0x2fca19cc3390305 0xd5c33c48fd8d4e 0x66c29749058cc2))) (q (q (w 0x117c26349cb88ea 0x21ba519c09d07d2 0x1a44334a41860e 0xa76150829d0fd2) (w 0x18403387f30ea5 0x2a8e1a88a968fe7 0x1592565c3d9096d 0x2b460ee81d907be)) (q (w 0x158a572c08110cd 0x189c0664b19972a 0x3a40788752968b 0x175458c8652972b) (w 0x19842e188989633 0x7cc2e187bc9743 0x15ec3238583110e 0x2f6e31d82f0977f)))) (q (q (q (w 0x21ba5f4c31710cd 0x22425f6c6ad0626 0x1b9a5dfc589177e 0xdb40e883bb0cfe) (w 0xc5c433831310de 0x2254323888b03aa 0x133c44a8bed099e 0x1a9418c889497db)) (q (w 0x219a5f8cbed1012 0x20225dfcbbf0b1e 0x2fee5f68bf98632 0x124c1c083df1499) (w 0x14ec080887b076e 0x192c4db887f110e 0xdb4545862b0c9a 0x202432381db03b2))) (q (q (w 0x2fec44a8bf117da 0x26dc188886e936f 0x20224dbcbed1012 0x2fb65f68bf1862a) (w 0x2fb4602c5a110cd 0x26de5fd8895136e 0x299e4db811914cd 0x21fc32685a10cb9)) (q (w 0x2242533c64714ce 0x2b442bf81f31522 0xf7c54987670f26 0x192c443887b0a0e) (w 0x21fc2d08a8b0c5a 0x191c5338809099a 0x219a533c9b71106 0x2fee5338bed862a)))))) (q (q (q (q (q (w 0x263a603c1bd076d 0x6f41dd83b70f86 0x30261b6888b03aa 0x21bc604838f108d) (w 0x20245338867061e 0x255c43d4c1b97f6 0x306c182871f0d86 0x302442381050a12)) (q (w 0x2fec404830f10de 0x26dc44181db03b2 0x2fc238fca6710ce 0x21fc5338867099a) (w 0x2efc329471f8e3e 0x1a2a533c71f112a 0xe3c34e865f1742 0xdb460488470a1a))) (q (q (w 0x25cc4db88830c8e 0xc4c4378bf90f6e 0x299e533871f112a 0x2e8638f8bbf1129) (w 0x3024423850d15ed 0x224432987c11362 0x2e844db888314ce 0xc4c43783191012)) (q (w 0xb2238fc71f112a 0x75417582ef03d6 0x2c6444a42c99116 0x76435586a71122) (w 0x133443f4a6783ba 0x1f7434f8b198a0e 0x22442ea85630f26 0xc4444a88090d46)))) (q (q (q (w 0x299c43783870626 0x2022533c1dd03b2 0x1f74188869f1632 0xa744ee4b19870e) (w 0x166c23985ff0526 0xc44187880910ce 0x1a9c43789b71106 0x1ea438f86a31122)) (q (w 0x21bc4db88831632 0x220c172871f0d4e 0x2e54164429d936e 0x21fa164c2090416) (w 0x2e5443d83ef14e6 0x25ac2bb82ef07b2 0x25ae4db88830c8e 0x15cc43f8c1510f5))) (q (q (w 0x16544b5862d0c9e 0xc5c40488670592 0x26dc44186470632 0xdb43db895d0ba6) (w 0x2254329831310de 0x220c5338887053a 0x1fa24b5c71f136e 0xa4c15c85ff08f2)) (q (w 0x7ac11947e997d2 0x202443382c90b2a 0x7544c78319062e 0x2d2c423836d1116) (w 0x25ac3f487b712e6 0xc4c43786ab1122 0x225432987bf0f52 0x191c5338887053a))))) (q (q (q (q (w 0xb264db88830e3e 0xb241d981bd17f1 0x25ac5a588470fd2 0x21bc1b686ab1122) (w 0x1efc4b987a90626 0xa7444a86530f6e 0x26dc4418a67110e 0x3c4175429d8e3e)) (q (w 0x154c0f4868307ae 0x191c2a281f30a9e 0x221a164c71f0af6 0x1a8c44882c90afe) (w 0xc3c44a880910ce 0xa7438f83130622 0x22442c488948593 0x1c7e38f86ab0d4e))) (q (q (w 0xa7438f82c910dd 0xb2618b8894853b 0xa438fc43507ad 0x25ae26688088fd3) (w 0x28242b149b78622 0x299e2d08bec93bb 0x19d41a185b90501 0x33c55442818cf2)) (q (w 0xdac36c821d1633 0x26c454a81a11056 0x219c0f982810fa2 0x19743588891062a) (w 0x1334404887b14ce 0x26dc437864d0c86 0xa0614e88990cc2 0xa0614084c91105)))) (q (q (q (w 0x404443807910f5 0x133c32e88090c96 0x2b924dbc6b303b2 0xa0443f89b70b42) (w 0x1d8c06349b78c86 0x21ec33084930eda 0x7740ed84cf1012 0x221c1ef829d1132)) (q (w 0x190c4db8891161a 0xee24dbc28110fe 0xc444044a6783a2 0x26de4db886f099e) (w 0x7740ed84930ed9 0x1e5454c8ac895cb 0x1dfa5d0cad107be 0x2e8450482190f46))) (q (q (w 0x11cc2c9888715a2 0xa0443f859d1122 0x30142bd89b71106 0x2bc417288868433) (w 0x7645b4477f8d32 0x2b9443d4ad183ba 0xa7444c87d90cc2 0x1a625b4c28110fe)) (q (w 0x2da45d0c6610a0e 0xa0443f89b71106 0x17545b4c29d1132 0x2efc2f18886977f) (w 0x26dc4418b690ba6 0x2b943b18a9296d3 0x198428383df10f6 0x1ac432e864b110e))))))) (q (q (q (q (q (q (w 0x864321829d1132 0x26dc4418b691122 0x271210cc28110fe 0x19842838ae50fb2) (w 0x864437828110fe 0xa7444c89b71106 0xc4c44a421990f6 0x82438a42818432)) (q (w 0x1b640f987f3046e 0x222c0ea86490b2a 0xfbc5ca828110de 0xb2610c82c8936f) (w 0x86444a89b717d1 0x22442e283d6936f 0x564239854f0aa6 0x19242ca854503e6))) (q (q (w 0x258c14e88990a4e 0x140c3e089b10f72 0x5624e2c2c910ce 0x44c08687530b2a) (w 0xa7444c89c5098e 0x193c4db82c910ce 0x132c44187b912c6 0x56610c88950ca6)) (q (w 0x82c3a9cb950fe5 0x1c0432481f30476 0x15ec2c488910576 0x2254164886702b2) (w 0x26dc140886f0432 0xb240f9886682b3 0x26a425280cf05e2 0x86444a86530f72)))) (q (q (q (w 0xbc41058b948593 0x219c15d81f30466 0x15ec2c4858f1122 0x18ec248887b0592) (w 0x86444a81590c4e 0x94a0acc28110de 0x171c164c7150cfe 0x7cc119854f0412)) (q (w 0x219c15d86490a8a 0x15ec2c4858f1122 0x86444a888b03aa 0xb22380c28110de) (w 0xaec2e382330412 0xa04437888b03aa 0x151432481f30a9e 0x11d429842c98b2a))) (q (q (w 0x22540ac8bf8936f 0x25bc43d41598432 0x198457249c5819e 0x2da621a8a5295cb) (w 0x1fce2a785530fe6 0x2da62a78b690aa5 0x15142ca81f30fe5 0xc64404829d0c92)) (q (w 0x86444a831710ce 0x194c3dc89a9138a 0x86444a815910fe 0xc5c43382c90e02) (w 0x2cda0acc219112a 0xd7433f429d837a 0x282456842c98c92 0x86444a857d0f6e))))) (q (q (q (q (w 0x15f43298159110e 0x5644438219112a 0x1924030875282b3 0x22442cf823b17f2) (w 0x7cc16486e702b2 0x86444a888b03aa 0x22545f4828110de 0xc2443341598432)) (q (w 0xa0618688948433 0x15c4380c45907e5 0x1fce03081308ea7 0x219e15d85990471) (w 0x27160ac830d10d5 0x20aa568c20b07e5 0x71c44188471606 0x56443581d1037a))) (q (q (w 0x2cde3588a409607 0x2e560ac830b10d5 0x141c3bf4bbf9012 0x133c44187d90cc2) (w 0x564183886a8eff 0x21ec572877e97d3 0x56459b886a8eff 0x19e41a1899295cb)) (q (w 0x21bc42387c71606 0x19841838b551346 0x77444581d503b6 0x21ec249815910d6) (w 0xa043bf889115ca 0x7765df815910d6 0x149a140c9c51129 0x168410c477f8a0e)))) (q (q (q (w 0x866140815910d6 0x211c41581bd140d 0x220c1ef84e515d6 0x18ac3258887099e) (w 0x76c0ec82190cba 0x564435888b03aa 0x2264140863f0926 0x7565ca880903ba)) (q (w 0x7560ea8be910dd 0x21ac0ea86a71481 0x77444c828102b2 0x75627b868c82b3) (w 0x1db20acc15910f5 0x2e544b541d98cce 0xf5a0acc15910fe 0xdcc5b241db806a))) (q (q (w 0x504338863c83bb 0xa02064cb090192 0xf142a1415982b2 0xa061e2874e8433) (w 0x1cd22a1c3c50ea1 0x192c60143c5878a 0x1d3e3228ba48e6b 0x102a3a8c6a31319)) (q (w 0x191c5eb440b8c86 0x1bf62cc86fc9013 0x19fa173c36b05cd 0x16a451c467f8c92) (w 0x211e4498bbc9057 0x2e1a435c507182d 0x193c519486f854a 0x21fe0d088d090f7)))))) (q (q (q (q (q (w 0x12223c511088d 0x103c24640058b42 0x18b42bb448d891e 0x141c5dd448f8ae6) (w 0x111e23484468ae7 0x2f7a2bbc50713bd 0x178414048838b1e 0x96c13d832b0da2)) (q (w 0x2dfc33a89530d32 0x258c3b687470fbe 0x2fc4ab87630d86 0x124c00182d10206) (w 0xcac36840bf82b2 0x254c34c825b04f6 0x258c3ef8b7f0cea 0x41c25a87630d86))) (q (q (w 0x1b8437186bd07c2 0x2e8a371c1590006 0x19d44a9825b0656 0x1b0c4b187df16fe) (w 0x1b42443c1590ec6 0x1f1c5c5867504b6 0xe343b689a30fb2 0x1b460ac83010656)) (q (w 0x103407281530e99 0x258c3b68b7f05ba 0x1b4434e87d90fbe 0x12c41ed83df0a86) (w 0x1b1436486cb110e 0x1b8c00181070202 0x54c09c42dd82b2 0x16fc2ed872509be)))) (q (q (q (w 0xcac1c686c10f2e 0x19d44a9869904b6 0x258c3ef86f116fe 0x1d8c3618a45110e) (w 0xc05f82dd12ae 0xf441e98b550926 0x150c4d140bf82b2 0xf7c08183010d96)) (q (w 0x12c4259895307c2 0x564001895d12e6 0x19e405f84a48273 0xf4c09c87c70eaa) (w 0x1c342a140bf8926 0xcac1c6825b0c3e 0x19d433c83df0602 0x12c425989531716))) (q (q (w 0x27dc4ae89730fa2 0x124c05f84a30eaa 0x299425140bf82b2 0xb76315865c82a7) (w 0x1a3a180c5a3066d 0x10cc0ed45bf886a 0x1d442a6854f0c3f 0x197431686c98b86)) (q (w 0x1b46351863f0b3a 0x2652371c5a10465 0xf7c2b046f18202 0x1e5e30c8a048e9b) (w 0x140632985010a61 0x52a443c3df0969 0x222e0c4818b0366 0x258c4d48ab70945))))) (q (q (q (q (w 0x1af437080e49123 0x11d428040e582b2 0x1b8623a89ba8d7b 0x225623984750ffd) (w 0x414289838f1435 0x1edc4ae89731133 0x144c1c78b5691a3 0x1f9c0d2882892d7)) (q (w 0x64c0cd87e4931b 0x643da498d931a 0x27163fe8015001e 0x404081810701c9) (w 0x12a41e9887881cb 0x277e0ac85bb094a 0x9c613882790bfd 0x20aa13cc6150f39))) (q (q (w 0x1e762fc85ff04ae 0x2392415c9a115e1 0x5b40b7828b04d2 0x1a7a134c185139e) (w 0x143c34c48e595ea 0x14444f049a18cce 0x1e32502c1590a1e 0x5642f0478d82b2)) (q (w 0x1e0ac80068bc3 0x1b2a43cc15910f1 0x56436246cb82b2 0x1c2e0ac870a8d8b) (w 0x1b02386c1590e19 0x56411f46c182b2 0x27860ac89e0847f 0x2142382c1590e09)))) (q (q (q (w 0x133440b415982b2 0x27ca503c90910a3 0x200a50dc0e701da 0x17c43064a3388ea) (w 0x167c23989488be3 0x290623988e49473 0x1ec2532c4730bfd 0x24ac00c800f002a)) (q (w 0x2b96365840c956f 0xbb45ac82d50f3d 0x2c0e58d8b2495eb 0x13f22dfc4330b7d) (w 0x19ae345868f0cd6 0x2c9611c80270465 0x20da10dc21b1045 0x2b0a06bc0dd01ae))) (q (q (w 0x2cde2478ac383c2 0xf7c1f081590a85 0x82c1f7857496ff 0x119c43c4b878c9e) (w 0xf441e98501094a 0x2e8e1e88ae4972b 0xd0631986390681 0x1054266831510e5)) (q (w 0x2d1a5d2c41f0836 0xc2c4394b478756 0x107c20d8415099e 0x2ef62d985e29777) (w 0x231c5de8bbb1255 0x2044954b47968e 0x2ef618689429777 0xc7c4574bbf968e)))))))) (q (q (q (q (q (q (q (w 0x2f7e19a857897af 0x2fa649f82bb115d 0x1a2a5f6c08302d5 0x2fc62d885b70c8a) (w 0x10542a681db0a9d 0x2fa20edc5b50b62 0x24fa5fcc58f0b12 0xfca5fdc7fd057e)) (q (w 0xf3c5ec4c038082 0x30165b088ae97b3 0x153a604c31910e5 0x8ac10f4c158b2a) (w 0x15ba10fc5b50b66 0x16d42d98571009a 0x305e1128c048457 0x4c460dc0cf0e7d))) (q (q (w 0x104025891f09ae 0x15ec60b857907de 0x250c2da85b30456 0x31439644d79222) (w 0x16dc43a82ef0c7a 0xea426b86490b6a 0x2d1c5df88c7074a 0x33c5fc873e818b)) (q (w 0x188432782ef123e 0x2d1c4a183a5018a 0x3164888bbf118e 0x224426bc2810e11) (w 0x169c249850f0eda 0x11243dc855911ee 0x194c3db89730d36 0x8ac2bd8b570cc2)))) (q (q (q (w 0x2e641f78a8e90eb 0x2d5c1cb850310ea 0x106c20a8251049a 0x8ac2bd8381083e) (w 0xb2c4888b471286 0x18a434589470c76 0x16c41d585b7074a 0x2f7a43ac0c50c62)) (q (w 0xbac098821f0986 0x16d412685b301e2 0x106c20a8c0916b2 0x1cb41d28631083e) (w 0x231c06282d510ea 0xea45a38943177e 0x2a3e1f985788753 0x3c4175821f066a))) (q (q (w 0x1cb41d483191042 0x31431882d510ea 0x2d1c4a18bbf118e 0x16d420d824d0b66) (w 0x3c43d540c5874a 0xea60888396843f 0x19242aa81f31809 0x1a2a3d5c5b50b62)) (q (w 0x21d62d885b70c8e 0x105426683d70f55 0x13423d5c3a5043e 0x153445786570102) (w 0x16c420a83d703e6 0x7cc4574b478b6a 0x2d1c1764b598b0a 0x2d642a74b478c62))))) (q (q (q (q (w 0x16c42bd865d1286 0x306c4884b598b6a 0x7cc18b88ae977f 0x2d1c5ac8bbf05d6) (w 0x247c0628935043e 0x250c1d283ab0f56 0x198428380be843f 0x141c3b28a72968f)) (q (w 0x133c4888ab707be 0x107c20d8415043e 0xe9443a89470702 0x24d43d5891f0756) (w 0x231a10fc649018a 0xc244574765861a 0x2d6618f89428f57 0x231a5efc63f0d15))) (q (q (w 0x124c2b947ab8f56 0x13344888ab7123e 0x107c20d8415099e 0x17543b44c178702) (w 0x1da660b894308ee 0xae415d89c5127e 0x106c20a82930f56 0x87c0628935083e)) (q (w 0x16cc15f8aae8f57 0x24fc2d8841b082a 0x24d41d584cf182e 0x16145f44c1f818a) (w 0x307c4a187ab0afa 0x250a2c2c0c5126a 0x24fc15d8bd70b3a 0x1eae2c2821f118e)))) (q (q (q (w 0x2f5c15c87691389 0x15ec3d58c171286 0xa4c10f88c70b0a 0x24d420f841b082a) (w 0x19844b640c5818a 0x107c0628c08843f 0x2f7a2c2c4150836 0x22ba3b4c5b10b6e)) (q (w 0xc2c46347ab862a 0x16c42d0854f03e6 0x107c06288730b6a 0x250c32084150836) (w 0x31443987ab0b0a 0x31620f841b082a 0x1616320859d03b5 0x1c1c2a74bd7980a))) (q (q (w 0x2fa632081da97bf 0x2fa2604c5bb0e09 0x22bc5b08c178cb6 0x258c55883b6983f) (w 0x2e843a287d9031a 0x2e9448f86610a0e 0x16f44f04745818a 0x307c3a288ae974b)) (q (w 0x2f5c49f85d5180a 0x1eb23a2c8af1776 0x141c53284730e92 0x107c20d8415156e) (w 0x1d262ea85810102 0x1d245cc84c909f9 0x251c5f883730d12 0x10542db82930e8a)))))) (q (q (q (q (q (w 0x22bc2d8841f0836 0x190460f8bd7127e 0x2c5c3b44745980a 0x13f23a4c24d128e) (w 0x1eb620f8415099e 0x304a5ddc5a117d1 0x11dc4d287a71406 0x27141498bbb1286)) (q (w 0x105420f841b0572 0x1d1415d893f0baa 0x24d42cd87aa8e8b 0x132449547a78e8a) (w 0x15bc115873507e6 0x16d420d85b30f4e 0x1e9e3a289350c96 0x1eae239847517f5))) (q (q (w 0x250a4d2c03307ad 0x21cc3d389c58632 0x1e9e20f841b082a 0x2f5e2678735156d) (w 0x1d925f8c4930945 0x19243b24bfb83e6 0x16d42d88bfb0a9e 0x1944329857b180a)) (q (w 0x250c2c98bd697f7 0x106c20a85b317f6 0x1d1449a85b5083e 0x13343d34bfb8f4e) (w 0x105420d841f1732 0x93458b88749827 0x1c1c2a64875928e 0x2f5c5de4c1f8a9e)))) (q (q (q (w 0x105420d841f0b6a 0x1d1449a87a70b66 0x1d142c9893497af 0x309e07681309843) (w 0x2f5c4578c2116b1 0x30ae08184b296b3 0x2f5c5ac859b1779 0x1cb25acc745126a)) (q (w 0x222a5ebc0e901e2 0x30b6008804b008e 0x52a619c08100dd 0x2bc09880ef01d2) (w 0x9340c28189013a 0x31420f841b04a2 0x44425f87a7037a 0x2be20d83f30f4e))) (q (q (w 0x2be0578b59118d 0x217c48f88d117f5 0x1e9c26580af815e 0x434074813091a3) (w 0x7ec16283c9039e 0x76c2c885550b2a 0x100402883cf0c92 0x234449587ab080e)) (q (w 0x16c4126888f048e 0x2d6446383d90b6a 0x2fec3e08a990f4e 0x12ac609894317f2) (w 0x2be3a28935015e 0x25ec2818c2d10bd 0x2fec3db895d1526 0x1e9c062841f04a2))))) (q (q (q (q (w 0x2bc1f7891f07b2 0x2be4888745126a 0x8944578c2116c1 0x2c5a062c5790ade) (w 0xbba0edc3431456 0x247c24981db16da 0x93431086310c9e 0x26a44b180c5044b)) (q (w 0x2d645fd88c70f72 0x1d1449a85b50b66 0x2372057c911015e 0x1d1605780c58626) (w 0x24ac35784870c11 0x16d42d885b30e6a 0x1eae18989428f4f 0x91c16082c30f4e))) (q (q (w 0xb0605788dd049a 0x30e01980c30791 0xb0c16085970f55 0x2bc46e824d048e) (w 0x16cc39a87aa8583 0x165405788dd0b6a 0xf52161c92b0582 0xfca1eac5b50b62)) (q (w 0x166c115856f0992 0x16cc3a289430c96 0xb0c16085b50836 0xb0632483d48457) (w 0x251a161c1110261 0x15dc1ce893f066e 0x244448f849307be 0x23741158935099a)))) (q (q (q (w 0xc444104337815e 0x2bc46e833707ab 0x2aba19bc7451286 0x124c2bb893f057a) (w 0x193432a891f1222 0x10542d98523066e 0x2bc46e85b10836 0x1d144a1822b126a)) (q (w 0x24ac26783d48457 0x250c05788dd0456 0x3bc1be422b8e8a 0x237219bc2ed05e2) (w 0x2bc45783d5861e 0x2ca2115c22b0aef 0x42c425474587be 0x16842bb47a781ce))) (q (q (w 0x18c4176422b8456 0x8ac3d545778c42 0x1d12057c0af11ba 0x20fa115c95d1412) (w 0x18643a6474586d6 0x1f6c5228217129e 0x20823d5c5071742 0xdcc46387ad063a)) (q (w 0x1d2431f87690d12 0x22bc2d885b7128e 0x1d262c98be88b6f 0x24fa3b4c3151041) (w 0xbec10f45858b0a 0x16de5dd85b68f5b 0x175426687ab123d 0x1d2449a8be90af6))))))) (q (q (q (q (q (q (w 0x2eec619892b0b0a 0x2eec45787690b6e 0x11cc3bf4585982e 0x1d265dd88ae8b6f) (w 0xf563a4858507a9 0x2bc22c2c3df0f19 0x85c3a647499492 0x2bc43a487db0c32)) (q (w 0xfd23b4c3df0baa 0xf544e243f5808e 0x223e286885e8f1b 0x2082468c59f1865) (w 0xb04457478d8f1a 0x142c2ef86988583 0x10fc2ed85fe9043 0x22be3308af0887f))) (q (q (w 0x23760f986490aa9 0x24fe2ff82570bf1 0x21d246ec3cf11b9 0x224243ac9470d5a) (w 0x2ac41d948918926 0x74433080af0702 0x8942bc49478f1a 0x16cc19a83f31222)) (q (w 0xcd62da841b049a 0x894098804117f9 0x16d42d989111836 0x1e340e883d51286) (w 0xf545df8942938b 0x15e4113856e9493 0x2714112833507e6 0x12ac2da841b0b66)))) (q (q (q (w 0x74452489110262 0xf4c36542258f1a 0x221c20281070206 0x1034112893507be) (w 0x14448884931122 0x26a447b85a70262 0x29243c681d112c6 0x81637d8204844b)) (q (w 0x3161ea80c51285 0x1cb40f881db05d5 0x143c112810b021e 0x217c4a9869b0892) (w 0x25cc54c8b2f128e 0x1edc3e0896312ba 0x93452486530f72 0x19841ea89430f1a))) (q (q (w 0x132c48f422590ea 0x30cc3c680c5044a 0x24ac1ea89430eca 0x250c2c782c0844b) (w 0x894113c57b07aa 0x231c1ea8bbc844b 0x1ff2112c2250583 0x184c2b1433588ea)) (q (w 0x16ce2ea8af10837 0xf5437dc4ab16a1 0x19c6134875844a 0x24ae01483d6918f) (w 0x6340d287450765 0x8942958225015e 0x24d61ea8c048e8b 0xecc58b88dd0d9d))))) (q (q (q (q (w 0x26c43a287fd039e 0x244432987b90f82 0x16d42d8824d126a 0x3141ea8943015e) (w 0x7cc11845b18f1a 0x16d63c680af025a 0x1d16112818d0a55 0x19c03082750e59)) (q (w 0x6943fe48dd8f1a 0x20fc042852b12f2 0x3c40778bd70b6a 0x105412388dd0262) (w 0x1e341128745015e 0x1f044d883a90e8b 0x9342d889350ca6 0x1e341ea894304a2))) (q (q (w 0x250c3b28875123e 0x26c43a243a987aa 0x250c32989350f82 0x7c449a45b187aa) (w 0x4345eb872d05d6 0x247c3c685b10226 0x1d941d4834310ea 0x14021d4c3d51286)) (q (w 0x250c0c681cf066a 0xcd6112878d07aa 0x217c2d8c1bd0765 0x2bc126850d03b6) (w 0x76e3c683a9044a 0x1cb61d4888f0449 0x3bc3a2c8dd0261 0x1e3449a80c5038e)))) (q (q (q (w 0x1d961ea89430eca 0x1144bc81831319 0x23dc2d385b5172a 0x24d41d48503015e) (w 0x1ee44d480cf0952 0x8941ea89430ca6 0x3c40428bd7006e 0x3a40a58247082a)) (q (w 0x1d9420f82510f1a 0x2bc0de8396815f 0x76c3c68251049a 0x250c32987b912c6) (w 0x1d12057c0c507aa 0x1e3406280af066a 0x2be48882c1126a 0x247c05781110e59))) (q (q (w 0x1b12057c78d10ea 0x89c05740c581c6 0x11144d940af8582 0x1caa071c5110962) (w 0x199c4d141db86da 0x89e192806e844b 0x602123c3870d35 0x2244206424d827e)) (q (w 0x94628785110cc2 0xb061e983db15c9 0xcd61b686ad0775 0xcd21d4c3d10819) (w 0x2dfc11243d583a2 0x35424983d10582 0xb061c58b8c844b 0x1a7220ac08d009d)))))) (q (q (q (q (q (w 0x135a20fc6690656 0x268a222c3db07be 0xea425142198432 0x20c40ee88c88753) (w 0x169e0df882889af 0x8622dac2010acd 0x153210cc6950baa 0x172c0fe46698b22)) (q (w 0x19a62a286688d2b 0x230c4c288c90c8a 0x94e05782528d3b 0x2a6a395c0af131d) (w 0x2bc3e5472d815e 0xdee057837a8e8b 0x294238dc0af0e35 0x2bc38a4765815e))) (q (q (w 0x1e360578b1a8e2b 0xcf23e5c0af1325 0x2bc567433d815e 0x20fe0578aee8ffb) (w 0x295a3c8c0af0f21 0x2bc52a485f815e 0x3e057800e90eb 0x23ba447c0af11d5)) (q (w 0x2bc00a48dd815e 0x660578018802b 0x2ec2475c0af164d 0x2bc06048ef815e) (w 0x4ee057813a8183 0x1b9a3d0c0af0f41 0x2bc41746e7815e 0x9a60578268905f)))) (q (q (q (w 0x2c0a14ec0af0539 0x2bc59b48f7815e 0x2be0578ac29223 0x1e1248fc2cf1345) (w 0x199448f49358216 0x206c0e188068ccb 0x74441d491f9336 0x3ec4434943838e)) (q (w 0xa4c1d949478262 0x263e00787b292f3 0x1c9a4c9c6490d25 0x175421347278d82) (w 0x6400a878a884f 0x2d6c41f49c5801e 0x30a2524c6b50576 0x29460f9859f0c92))) (q (q (w 0x263e00c8015131d 0x167c0f785c70a9d 0x78c0ef84ea94ab 0x27e4070894289d7) (w 0x2a6e030821294af 0x167c0f785c70aa1 0x7cc4378714955f 0xf5c033823a9563)) (q (w 0x1cac37383b29587 0x2bbe37383b8959f 0x1b9a4e3c1bd138d 0x2c5e19a8b038592) (w 0x43c04c83390311 0x2c6e2ca8bca8673 0xbc21f0c3e10969 0x2ba2593c1e303be))))) (q (q (q (q (w 0x3844074ae988ca 0xf82594caa5100a 0x169c41d43e1820e 0x6ec3f245a78392) (w 0x7143f34b378366 0x2c6a0e2cb371052 0xf3c3f3c64903e6 0x39c07687b0966f)) (q (w 0xaa4159825296b3 0x271c0d9884e96c3 0x2dfe09f8252938f 0x13425a9c62916a5) (w 0x2e563288b8d8956 0x13cc5bc4bb18a46 0x81c04b804e9777 0x6400a801a977b))) (q (q (w 0x9943474bbf801e 0x12c459b87c88d1f 0x1edc4d4895d0946 0x9a23e4c4930f72) (w 0x3cc3cf4269827a 0x1d1a5ebc80501d6 0x9d43da47478cc6 0x2fa6030806900ce)) (q (w 0x1b7449d85950aa5 0xf3c32481f307be 0x2fee18b806e97f3 0x1944255852309a9) (w 0x240c06786d889ab 0x301618c881097fb 0x10e0c380430309 0x10a567c13f159d)))) (q (q (q (w 0x5ba021cacf0e56 0xc644074c13959e 0xecc1578c12982f 0x10e415c80829843) (w 0x1cac609816b0766 0x2c5c4134c13959e 0x83a613c81b1016 0x309c48f820f820a)) (q (w 0x2fec26a8bfd0632 0xdb45a189e689ab 0x135439f4b438c8e 0x1b6226acc17180a) (w 0x1b2c1d44bfd9206 0x26a44ae83e10753 0x34c32987b90f6e 0x2ff436c8b8301be))) (q (q (w 0x143c0018493019e 0x1cfe5fd873f0a22 0x3016030810f0261 0x2ff2134c10b04d1) (w 0xb543c04bfd9836 0x309e17582ef03e2 0xea606f80d30751 0x23643c08067128d)) (q (w 0xea42538b3704ea 0x1edc4d4895d07c2 0x194c00184930f72 0x143c6028c2703b6) (w 0x144c42781bf0a22 0x238c323850711ae 0x2fec39f8c1b17fa 0x11143b6473f89aa))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc00e86cb05a2 0xc07d810b096a 0x111624983e1180a 0x2f436283d30945) (w 0x111409880670f66 0x3014001849307c2 0x22444ae87091352 0x194c3dc87b704a2)) (q (w 0x144428780030cc2 0x27e45fd8513109a 0x2f639f850709aa 0xeec222c2af0e55) (w 0x1b9c41f46c5980e 0x2cde1b88361128f 0x2f25fec6ad0d8a 0x21345fe88cd1836))) (q (q (w 0x21b446089f9116e 0x2fec28385130e7e 0x83c4cd40bd89aa 0xeca107c4d51762) (w 0x240c114c2eb0452 0x2d3c1c080fb0262 0x135405e820f16ae 0x1cac114473f97f6)) (q (w 0x77c07d8b230262 0x2c5c5a782eb03d6 0x8a617581df172a 0x252c4018bf905e9) (w 0x292442584b100a2 0x2c8c4ae8a990262 0x2d3c3db87c101f6 0x24c444d84930ca6)))) (q (q (q (w 0x2ec439f822906da 0x2fec26a80bd041e 0x191c5d98b16841f 0x81c03082308453) (w 0x83e60d820e8e7f 0x2fec05e87c90ca5 0x2ec44fc420f841e 0x88c117848e8f93)) (q (w 0x26cc1c085d30766 0x414426422396ae 0x123e4668bfd045f 0x123a111c86d0446) (w 0x205411183431672 0x25cc09884b107b2 0x2d3c3db80fb12ba 0x22dc43684930ca6))) (q (q (w 0x135405e87c9172a 0x8e205ec20f17f6 0x167c305420f8b3e 0x2f2111c8c9130a) (w 0xf4c5d140bd9836 0x34406d86ca891f 0x36e2ee869a81a3 0x25b226ac01704d1)) (q (w 0x9fc11847c98c26 0x165411b4b4f90be 0x150c0ec4b958416 0x150e0f98bca83b3) (w 0x4c205ec3130179 0x169e06780e10b4e 0x2e8e35a82bb0e59 0xf4c24786cb03b1))))) (q (q (q (q (w 0x2f618680bc83b3 0x24f41a1897911f5 0x70c58b8a490cee 0xe041c3892911b6) (w 0x1a6434d885d0a0e 0x25744b987a91132 0x1ee43db87bf12c6 0x16ac2d7888d0ca6)) (q (w 0x231418b80bd115a 0x2dd43dc4677817a 0x19dc2d684930b5e 0x1e3205ec0bd0ca6) (w 0xd5c33e4677854a 0x1d4c2ba467d950a 0x27c42b846cb8b36 0x210c06c88248ea7))) (q (q (w 0x23ee56085fe9133 0x9ec393c25b0e4d 0x19e433a832b1493 0x2b0633089531366) (w 0x2afe2498abf073d 0xd3a5a7c2e9169d 0x159a5d8c66106a2 0x2f2e2ea821f154e)) (q (w 0x2a1a0eac6a503a9 0xb944614bf98b36 0x29b2603caf10d32 0xc444124c1b83de) (w 0x42c08789f2984f 0x27040ab8ac09853 0x1b0c4b187df0cf2 0x2d7c4ab899d0ec6)))) (q (q (q (w 0x270633084930a0e 0xdac4a8844b1825 0x2b062f385708897 0x1f5a609cb47125d) (w 0x1012616c47d0906 0x26da61acadb00a2 0xaa411d49b7835e 0x4f45a282ee986f)) (q (w 0x218a5a2c2d501d6 0x120c0424c398a7a 0x82405c80b10046 0x217c1bb8093054e) (w 0x3c419c89f28047 0x1844f9437781d2 0x74444c8b629877 0x24bc58b81cd132e))) (q (q (w 0x2c5e37d88e1112e 0x153c21a82a91585 0xbac36e8a510e36 0x167c0f9864901de) (w 0x2fa4153823094a3 0x26625b1c1f31002 0xc140ff8b630332 0x1dac3998abd070a)) (q (w 0x12d41ef89388333 0x1d54030895d172a 0xe160788b6d13e6 0x225c2498a510fd6) (w 0x12d613a867303e6 0xf8444383c50409 0x2af44ae89a3060a 0xe1c51587d30f8e)))))) (q (q (q (q (q (w 0xbc413782cb0cc2 0x85424980ef0e36 0xd0c0f98649112e 0xf1628783a8840b) (w 0x111c09c89b507c2 0x37c3e387cd12ba 0x124c3308bb11456 0xc1a182051086)) (q (w 0x37e1cc84b51292 0x1845ca89951271 0x1b6406780f113e6 0x309c0f9827501be) (w 0x19c4f940df817a 0x1d6409ccc050262 0x218c41281bf04ea 0x37c07d81050202))) (q (q (w 0x2d4405e8493125e 0x3bc22540df8956 0x26d41f083a8840b 0x2b7c3e387cd12ba) (w 0x124c36c83431456 0x24e410e8c148753 0x1b5c4ca83430b72 0x143c1d480cf15be)) (q (w 0x81442180bf0a22 0x7443308b5510c6 0x7cc32488970926 0x8144e0892e840b) (w 0x1bc42ca8938840b 0x87433080cf1552 0x7cc324836b05d6 0xb5447c43a9817a)))) (q (q (q (w 0xbac10e82ed0aaa 0x1b5c33c85b90686 0x27dc3e886610c92 0x124c1d48899094a) (w 0x81405e882503e6 0x2f406f88e10006 0xf7c5908948840b 0x8ec49c81ff0b3e)) (q (w 0x1845ca8a090462 0x3c45b689f30eaa 0x20940de82750272 0x3ec082810110c6) (w 0x238416486e7040a 0x7cc44b849301be 0xc4447040df817a 0x18d44128809040b))) (q (q (w 0xde417582ed01de 0x24e21d4c64909ee 0x2d8c01181ff00f2 0x6fc44b885f1002) (w 0x170c2cf854e8047 0xf841e284a4896b 0x257422389a912ae 0xa841d1872f0e62)) (q (w 0x30a403380230346 0x210c24981bf0272 0xd0c1c382750752 0x1b7425a894905d6) (w 0x255a011c64903e6 0x8c43185130332 0x217c16584b51292 0xbac17886dd0686))))) (q (q (q (q (w 0xe140f98649112e 0x9d44a681f30926 0xf52011c003017a 0x23840ccc2c90dce) (w 0x2f44a688970046 0x23d414282528047 0xb5434580f50b96 0xbac17683b50c6a)) (q (w 0xdb416486ad0dce 0xea40118c2711c2 0x25340f98649112e 0xde459d4023817a) (w 0x8c37d892e8347 0x115c0c44023817a 0x25c5de8b4f07e2 0x622165c85f040e))) (q (q (w 0x81c04b823104fe 0x1a342e5853504a6 0xddc3eb43858d22 0xe1427784f50a66) (w 0xb2c33f82ed0c6a 0x3c44f98061172a 0x192444b81bf0272 0x6fe0f981a304ea)) (q (w 0x1de42aa89a915c1 0x11e460e85310b72 0x212c25a88011292 0x210c0d386490dba) (w 0x94a165c1f30346 0x150433f837794da 0x7fc103856510be 0x24e42578a39046e)))) (q (q (q (w 0x1de45ca852b0a62 0x1d544d480611412 0x33c07884a513e6 0x225c24981a70596) (w 0x3ec0df892f04ea 0x7cc0d188430956 0x10cc1eb41bf817a 0x172c34885550597)) (q (w 0xbb414e80f10c6a 0xb2437382eb043a 0x20940df88e106da 0x8c082810110c6) (w 0x19240f980df129a 0xdda011c0bd112e 0x9f442f867f043a 0x30da06fc2370476))) (q (q (w 0x1843c241bf8b46 0x1d1432e437780ce 0xbc43d8863100ce 0x7cc13a8c050dba) (w 0x190c0e488590b42 0x7265aa8b4701de 0xe162a784350ba1 0x72601184cf0391)) (q (w 0x19741be86b10ba1 0x18c4169826b086a 0x1b7417885530a9e 0x7cc2d086430db2) (w 0xf1638f854e8753 0x8744cd83af1561 0x18455488d70476 0x221441d87b11762))))))) (q (q (q (q (q (q (w 0x124c5aa8b470cc2 0x3a407884cf0b42 0x72432183a9019e 0xbaa0e4c1f30046) (w 0x24c21f8c0ef0e36 0x24ec1ef84cf0eba 0x33c0788785172a 0x8dc13e83f10752)) (q (w 0x7cc13a83770476 0x8c0e4889b0b42 0x8dc03086ca8393 0x26ac2db43a98412) (w 0x115e53085b6888f 0xbac36e86830a9d 0x7cc50080de895f 0x7a60f483d681bf))) (q (q (w 0x19c03083cd153d 0x16840f9827501be 0x7260e480230c86 0x2c2a299c3111315) (w 0x14cc543467f8b46 0x2362299c93b0b36 0x1fa42a7468d8622 0x15142a18bf90e8a)) (q (w 0x150e0f985a10c86 0x9ac21a867f0ba1 0xbac2a9854f0c62 0x168432186dd05e2) (w 0xcc38f46f183e6 0x87a38fc5530a9e 0x1d341c387930fba 0x207441185d51022)))) (q (q (q (w 0x87c46f4731904e 0x159418882fb11c6 0x1d9c36187930fbe 0x1cc434683df018e) (w 0x19fc54586b30926 0x1bc438f862d0a82 0x150c0f985a10c86 0x18c438f82f08a87)) (q (w 0x1a942a1467f8c5a 0x7cc33f8a8b09a6 0x8c32184ab0b42 0xa0c11940238392) (w 0xbac39a885f1712 0x7ac12941c98dba 0x1c6c17782eb05a6 0x1a9c16e840a8507))) (q (q (w 0x16ec5d242dd8c86 0x1a3618888d68a87 0x2302378c10b0f65 0x9941dd4731899e) (w 0x221a399c1c3107e 0x1d66461881512be 0x133c3f4cb471181 0x8c46588cd101e)) (q (w 0x17bc2b74809817a 0x192c36583f30412 0x23d618888088d97 0x23243f782930149) (w 0x20c45d187a10e5a 0x221c3b189a914fe 0x22dc3598bf91186 0x124c5aa884d11ea))))) (q (q (q (q (w 0x232c32088cd10da 0x8c4048101017a 0x29601188cd0fd2 0x26a4080811f0eb1) (w 0x205440780c70ec6 0x184c07f411f8926 0x261403c85d50e9a 0x2f446583cf0d8e)) (q (w 0x1974316811f0202 0x1b0c3c987df0b42 0x133c40780c70ece 0x1a945fc88c3102a) (w 0x29431f86730926 0x3fe05e80231196 0x12d436381f50595 0x26143a8817f0c5a))) (q (q (w 0x168431f86731192 0x25743bb85b6823f 0x6ec15087ee8597 0x11841c383951482) (w 0x1a9c2f788b708ba 0x2fe442682090ba6 0x3ec0828b0f0bc6 0x29cc4ab83d9102a)) (q (w 0x232c08f85f30c7e 0x47c1658507017a 0x29440780bd1196 0x1d6601180ff1182) (w 0x1fa64188373116d 0x17cc26b81a11339 0x34423544d78d4e 0x2684101852716be)))) (q (q (q (w 0x135c46488350b66 0x1ddc3ef88c30c56 0x1b0c5fc865d0f26 0x255c353876712ba) (w 0x4042d0850715a6 0x18fc07f88c10eb2 0x232c0018493014a 0x1d92011c023017a)) (q (w 0x7d41eb40a587ae 0x11ae56d840681ff 0x1b0c3c987df1305 0x14442ef84b10ece) (w 0x19fc54544d787ca 0x25223acc5a103e6 0x2b442b848098576 0x19c03083cc91eb))) (q (q (w 0x9d42cf80df096a 0x151425a48f983e6 0x1b6410e871e92bf 0x1d6632187589333) (w 0x2b024d0c1f30aed 0x183a4d1c3b9050a 0x2bc56049ab95d2 0x172c39549c184a6)) (q (w 0x2cdc51cc68b076e 0xc1c0114a418386 0x2986185882294a3 0x9a249ac10f1269) (w 0x225c09c85390a6a 0x37441281398372 0x9f410941b9819e 0x2a7e11d823704d3)))))) (q (q (q (q (q (w 0x1a6a568c44f1075 0x22443ef83490e0a 0x1b0c288850f0f8e 0x1da41ef80fd0ec6) (w 0x198424985d5110e 0x30840be816e81fb 0x8240fa82308693 0x24e41a483af0f1a)) (q (w 0x210c076853901fa 0x225c0018023089e 0x198435a894903a2 0x218c614806701f6) (w 0x2f449780bd16aa 0x159c181869a8693 0x129c3aa8a0912e6 0x14442878103091e))) (q (q (w 0x17543b483df01fa 0x10a253c6610926 0x2bf2448c2af075e 0x24e410588910b2a) (w 0x27cc01b8535094e 0x231c0dc813901ce 0x218c1a4844f1086 0x7444a4866116aa)) (q (w 0x225c49788e10d6a 0x4e600180bd0046 0x196c0fa854516d1 0xc07e89270cb2) (w 0x19c358892d01f6 0x2164087810b0f62 0x4e426788d716aa 0x1d6a0dcc02314a2)))) (q (q (q (w 0x129c25185a7186a 0x143c0818107091e 0x1da41ef80fd0a22 0x2d5433080030926) (w 0x124c53a82f48693 0x1d9420786ca85eb 0x1fe417a83cf0a8a 0x4c44258c0500a2)) (q (w 0x249c5aa88590956 0xbd6011892d0692 0xd044e4804714c5 0xebc1d58891159e) (w 0x82c11c82af0dce 0x196c17a8b59025a 0x216444286590caa 0x113c41d8b551336))) (q (q (w 0x24b41a489270cc2 0x6e426788d70d62 0x4e60118a510272 0x1d62ea83df00e9) (w 0x8c0dcc30b1049 0x2b4a17ac139017a 0x20421a0c81105b6 0xb6c17a86b315a6)) (q (w 0xbd609c8a510046 0xbd42d3c30b1035 0x253209cc1390046 0x294405e81391316) (w 0xeca17ac6fb0273 0x8a365c343031a 0x2944471889190d6 0x17dc36b48c78272))))) (q (q (q (q (w 0x149c24986611742 0x1d544d489730ef2 0x21ac09c4a63894a 0x124c5314acf8046) (w 0x2b8660085f894c7 0xf7c4a786130899 0x1754283844d8ed2 0x26a40ec84a28c27)) (q (w 0x40c1ed85270ef2 0xb2c4ab84b107c2 0xc24984730c26 0x252c574c2cd0a0e) (w 0x1ac409c8023159e 0x298a09cc2f5118e 0x11e429842f58a0e 0x294447048c78356))) (q (q (w 0x25d455a4a63817a 0x1cb43b049759456 0x198444b844f1086 0x2a1423a89be956b) (w 0x71c0e788431002 0xd7c36249bf831a 0x113c43186e71086 0x225c3308b55156a)) (q (w 0x2534531882503a2 0x304c05e80230272 0x8c18580bd129a 0x298e18388e086bf) (w 0x133c5698a7d0045 0x29f601182db06be 0x2fe255ac5a11541 0x2d1c46b4acf8c82)))) (q (q (q (w 0x8a53eca7d14a2 0x1cb253eca7d15fe 0x2ccc4934aff8cee 0x71c3c683ba9617) (w 0x77c0f082329643 0x144232846a9667 0x25ec11c860f0ece 0x201c142828d08d7)) (q (w 0x7345d188f70772 0xb8259bc2bb1666 0x16e436a854f03ce 0x2a141ab867d0ebe) (w 0x2cdc59488050cfb 0x133c40e82cd07be 0x18b45fc82db0926 0x2cde2d186410cba))) (q (q (w 0xa34142846b10b1 0x20ec1dc8b210e5a 0xe6416d80e114ae 0x25ea235c2bb1666) (w 0x21641a181e70e26 0x2c8439683bb10de 0xb34599839913fe 0x1c4c33e883a8e27)) (q (w 0x249c16683df08d6 0xaec2498b371036 0x190432e862d17f2 0x8c43586610b46) (w 0x11ae1af8a7d0272 0x249c07e80fb0691 0x17fa1a4c4cf125a 0xa4c10d82510f4a)))))))) (q (q (q (q (q (q (w 0x1cb43d084a702b2 0x113c07e8805020e 0x2d542ea88070ed2 0xd24405881d1046) (w 0x11ac001864117f2 0x8c09c835f14fa 0x8a07ec8910cc2 0xc2c07e41598616)) (q (w 0x26ac11c40fd8046 0x2c841dc8285051a 0x1d9c4228adb038e 0x24ec1ef894f15d6) (w 0x168c15d864117f2 0x24c42838ae91296 0x8c2498827099e 0x226c1af8a7d0272))) (q (q (w 0x3f6011830b01fa 0x3f401186ad14c5 0x12ac5a880bd125e 0x2ff428988628273) (w 0x209444b88e103a2 0x2524217886284a3 0xae415d86c51002 0x210c0e38a2506e6)) (q (w 0x25744d48777150a 0x225c24989570ec6 0xd7e3958aee8693 0x6f4362837106c2) (w 0xdcc152888e889f 0x303c421446b944a 0x8c322846b094f 0x2ff44318139020a)))) (q (q (q (w 0x238444b882503a2 0x3f44978a5104a2 0x13dc253467d817a 0x2ff443181050cfa) (w 0x2944470825103a2 0x225c07e8023125e 0x8f233ec0bd104a 0x8f61b3837b16c2)) (q (w 0x8f43a78b6102f5 0xd220bdc59f0b86 0x1b142838863020a 0x8f644b81c706e6) (w 0x113c431850917a5 0x238411e884301c2 0x8c412867d14a2 0x4e405e889701fa))) (q (q (w 0x8f6011831b0273 0x4e6011830b0271 0x262a18dc667091d 0x4e43398023060e) (w 0xd9e283834981fa 0x237a1bdc1af1539 0x25743bb86a30b6e 0xd9c4ab83070692)) (q (w 0x4e407e86a70046 0x42c087878086cf 0x1c4e4f885e28cfb 0x115c0a982250eed) (w 0x11e409880510b6e 0x212c41987f1138e 0xd2424980cf01c2 0x3ec01182cd0006))))) (q (q (q (q (w 0x1a8c46f8811020e 0xd9c0828a51109e 0x54e09c80fd0d4e 0x89624984470949) (w 0x1a9c52888df02a6 0xd2407e81390d46 0x249a07ec0230616 0x11320a9cbf9099e)) (q (w 0xc6c25143498baa 0x260c26b855f0eda 0xb34272838f0406 0x1e4c3b189a90a0e) (w 0x28fc36187df0ece 0xd9e06a83df0926 0x77642781dd10c1 0x1d440bd84f91775))) (q (q (w 0x224a0bdc44f11be 0x2d7a223c1df096a 0x5ec0ee810506ce 0x111c31585070006) (w 0x8c55a862d0c26 0x5ee31f849301fa 0xd0c0f3836705c1 0x113c5b284b51052)) (q (w 0x111c0bd88331082 0x2ad4315862d0c26 0x2bac51f876b0daa 0xc07e863f0926) (w 0x5ee1ef8023059a 0xaec3fd842f126d 0x2a1441e8a250572 0x1d8c4ae89a90eee)))) (q (q (q (w 0x2dcc42d85090966 0x5ec46c8889089e 0x3f45fc80230926 0x148c25584d30c7e) (w 0x4143ea8b4a82f7 0x1cac1db41dd8a0e 0x10be082899486cf 0x2ad43158a41100e)) (q (w 0x202c01182db1652 0x18fc07e8bf9103a 0xeec33686e6889b 0x18fc1b981cd03aa) (w 0x204440d844d03ab 0x113607e817b1016 0x113c070842f10b1 0x3f426788851076))) (q (q (w 0x133c46b442f8046 0x5ec226842f08af 0x16e43d485fc885f 0x11dc2ea868b0ece) (w 0x1fe4496866d12f6 0x113c0ea86e710b2 0xa4c1b983df0c7e 0x75651282bb0572)) (q (w 0x115c0ea84cf1109 0x113407e817b085e 0x5ec31f80fd02a6 0x11141db4153889a) (w 0x7560db872d02f7 0x5ee0e1817b0775 0x54e011830b02a5 0x54c217c30900dd)))))) (q (q (q (q (q (w 0x113613f888e888b 0xe5226bc967124d 0xe562f5845d08c2 0xa341478a3d161d) (w 0x206a284c5ef0512 0x14ec26945fd8102 0x202c4078bf31686 0x239c2a589d68ea3)) (q (w 0x23222a5c63f05d6 0x1db646188c10c26 0x124c0bf85930a96 0x152e267863f0cba) (w 0x164c46486131185 0x1e961b688c102fe 0x124c32e84cf0a96 0x184c398454b8c7e))) (q (q (w 0x1a2c46189850e63 0x18fc339849312fa 0x1f562a5864b0c56 0x184c4c28bdf0d8d) (w 0x23223fdc4cf1182 0x230c3fd859d0e62 0x192c3ea837106da 0x12ac3a8854b0c5a)) (q (w 0x152e31f86730926 0xcd41db87c30e55 0xdb44058807123e 0x1e4c2da43358a46) (w 0xcd428984b10ece 0x208c40e85d507be 0x1974269817f0b26 0x12c6406863f0956)))) (q (q (q (w 0x134c4bb81050669 0x20745b282011046 0xdb4258862b0c96 0xcd6255880d101e) (w 0x94c33682d31511 0x164c3b68bb30f86 0xedc1dd827f02fe 0x1e9431f865d0926)) (q (w 0x124c32e84cf0256 0x28e411744b18c7e 0x1db410081d112ee 0x227443688c3130a) (w 0x8be5b2868b0ce6 0x135c41e853d10b5 0x1d0c100861a89af 0x4144bb461b9162))) (q (q (w 0x184c45488590402 0xe0426b83df0c36 0x133c0958a39076e 0x2d941178bb301de) (w 0x192c315863f0926 0x195c3fd422f8962 0x8bc1b8836d1186 0xcd4258862d0c96)) (q (w 0x18fc33984930a96 0x2362117c44502a6 0x237c24986130b26 0x235c31f865d0da2) (w 0x184c22b4335899e 0x237c19a864b11b2 0x124c11788110da2 0xcd61ca8508845f))))) (q (q (q (w 0x227a1cac7011789 0xa2458744458612 0x89222bc5ef07e6 0x111445b422581c2) (w 0x11160a9822f0d4e 0x1df414d87a914c9 0x7ec257429b8fe2 0x213c19a81250cfa)) (q (w 0x1a8c31f84ab03ba 0x174c2c986a70d4a 0xa6a258c9890bc6 0x634427852f0376) (w 0x178c2e984b103ba 0x1a8c46f849308e6 0x262428386a7113e 0xa6c30988d88537))) (q (w 0x1a8c46f8493088a 0x26240a986a71022 0xc74037422f845e 0x111618a806e8537) (w 0xa9c22f02a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121523314164293729),(1,67),(2,9482766001496800010409),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,6235476935654773530676),(33,36889991853602365062748048183925121159),(55,1376296),(58,34155991790799201516044296),(60,4169428079254438199318),(64,1843241),(67,1531276106215890964),(69,15089787958356128948230),(82,76171329727821077353693316),(84,37783433377477285340905520),(87,1040433780048076967),(94,66527433515093),(95,563017029939552341),(96,58337681405932862709162129),(97,7342691439533838475398),(98,119989023840511190087385094),(99,1540278906820018201),(100,5111776360372363224598542533501083),(104,15089819494548301324294),(107,85765463941141),(109,1720442135448633391),(111,1139538261221646472),(113,14094852772111974023247),(114,26296571781038489540403204),(126,9482387620504831451221),(127,112163407863973),(132,4058720597062372016160),(143,9335173996571637186612),(147,1099005867595505828),(156,9150346227178059522133),(157,77378373745324965554774164),(169,76473745046612743601954880),(170,9298023808193663434908),(172,6235476935654773530649),(180,66800826099900788803485832),(189,77379554359467529997664415),(191,139104933036273),(204,76472859994752709825937561),(209,1139510222534189209),(220,136349643374645),(223,9187564012436163166344),(226,725163654659670032),(228,42041886261163274119500206725678661729),(234,77378373745318368619258013),(235,1315075283132653572),(236,567608602364085761357231023489148872966150),(237,1139514621720789020),(238,495449291163844639),(244,9335097460668618801284),(251,9002898420463094104198),(254,810742502202318980),(258,136352327729177),(263,1085464278562291848),(264,126455515512999),(265,126455515504774),(267,3449191),(268,124836496353389806770339890),(269,1080947483116970008),(270,124807187701924),(271,1720443784716410942),(273,633897237842002364171157372980),(274,4169401057656674099229),(275,11275280409),(276,76472859994756558921998496),(277,15237479035876493942822),(286,74959636293042663605313601),(287,1769972931565568044),(291,210014909087809),(294,57430876234641815261855886),(296,5132063715991671059178997372420120),(297,102266259734690),(308,126455716831366),(312,13577312602188096593959),(313,210014908588079),(314,99517144965267),(316,1720437186371412047),(320,26643054691),(321,73751153501566317282697364),(328,67102393539577835217404039),(333,11274723353),(334,58337607564905675761115289),(344,4612068869480255070237),(352,25636356155),(353,7932820615056929751176),(356,106115422920873),(357,188573828259927),(364,102266662445202),(366,9335174025162362724533),(370,136904700715105),(371,8117436686676624883865),(373,103366241058964),(378,4612194978517433884692),(380,188022327517215),(384,1139547611433148585),(397,304565289334721146537453436934),(404,720660063085305865),(407,124826092160020613624643610),(410,41377089738915545454632479234146427030),(411,5111771392894694557955879068795033),(412,4503234736435614099234905578946695),(414,105015844151461),(416,105563317338165),(418,208915598417979),(420,4169432591650762973266),(423,4612235504316674703380),(426,812137028449373329180016017429),(431,633883637647874614081497596063),(435,77378373745320017886707871),(443,9297920205609078169724),(445,12987016787982039916561),(449,63475173286816934754680979),(450,623995533130310265680986210468),(458,609138741206458775317888958598),(461,1008928925903593630),(462,4612122915425703477313),(463,1585320400987365405),(468,41377211416042006888446666018659795097),(478,80273342496835),(480,62129319837763),(482,9003056067341846872196),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,9335065917328211706009),(491,13691822212),(496,188022327492615),(499,12027736550504854511622),(504,6678505071188846551193),(505,117661570228358),(506,126457663250575),(517,9335178538107838931125),(518,15053020595190753755202),(520,923326993851793540),(522,59847953106111429574983815),(523,932334193106534532),(525,13208422760010325221414),(526,986377388634980484),(527,210013029638203),(528,119860593524899),(531,111225344837137533896237097),(535,1376309),(543,13577312602189103489072),(546,1376281),(547,9335151503862268190832),(549,477899565293223516106281689236),(550,633901773675207330947912835234),(551,77380587377125211902304409),(555,75264487784653365607776390),(565,5192923329947298464122054833840281),(575,72845418376549429549342860),(582,131956429430928),(583,262470492295739758674184388614),(592,119861130453138),(595,614065412020155550777504866326),(599,77682819061747086083260564),(602,9335151512112430653604),(610,12950091770787864870978),(618,549711874266461908909560070291),(622,1139547611433148647),(623,15495814512753716641818),(626,3210102802481169088543),(629,12148039828),(639,138553499295900),(640,544992736026689568),(656,75564874335441879278280851),(665,623997044434874953699137683481),(670,436896998113927197),(673,2535581007852476998544656895000622),(680,129757942939812),(683,815235655193903188),(692,72845455238512379174199438),(693,1040454673118060696),(697,4169428084752130916414),(699,135802303979684),(706,309519165886922844220195995689),(723,123155503644725),(728,7121298999746992791705),(729,115465624150917801633890342),(730,13208364209916567142441),(731,193521630584919),(735,1153060606586691772),(736,1639378441399271468),(742,109413085282471),(744,1135039063399170220),(752,33551491928950896100589612),(753,136905171460193),(758,131957436235950),(759,131957436039342),(760,596758434119235748101247860910),(766,83569326497816),(777,4169432591650964299858),(783,14832672933),(818,1860055372158091323),(820,1099010816069132484),(821,633901773675279406684966453404),(823,74357940935341591244529842),(824,138555311210682),(827,7121294490099581730973),(829,131957436039345),(830,7084265880767993774144),(831,1112523263949840548),(838,123158187999257),(839,9445872506202152607909),(841,9002880402216092672153),(842,9335119953376042066052),(846,76471790025018299609038900),(862,544992736026296337),(863,136905640345625),(864,1751958533056086060),(865,3514711),(866,633883637721648075729028767897),(867,1121526065158439108),(868,9335174031760842096866),(869,869299193498804257),(870,7748447747163028619411),(871,1878069769795043388),(872,16980582641),(873,1391681010038964244),(874,3547445),(875,4612235516961259929620),(876,103366241099924),(877,7047444454062500708488),(878,124806717800596),(879,3547409),(880,68725986549777),(881,1121493075581255844),(882,117659019165761),(883,869296994543542434),(884,99517144924307),(885,25692699076967891776733192),(886,3547417),(887,8043649714781443809426),(888,54407528636407517608443956),(889,3547421),(890,3547423),(891,3350817),(892,3252517),(893,16643792983),(894,1085494515534733448),(895,8781690634858913120422),(897,130870057112246264401264648),(898,32039854985043497655459884),(899,887308094182588581),(900,14610298737421724516418),(901,1819512527466643500),(902,1842030525603495980),(905,9187559539624874721377),(906,869298644079460514),(907,67102504287595721995239566),(908,34155733495849772264980502),(909,851279847053607069),(910,9003029029250066129060),(911,1099005867595169941),(912,7674552683927042113669),(913,3252537),(914,14942340130748496445506),(915,269902967459890680502558244892),(917,869299742987010207),(918,9445602257235269116061),(921,77379554359460932659462303),(922,9187550532977523703905),(923,14462706768234515324934),(927,6494042136800291659911),(928,31435871731117794429026326),(930,77682782190773638266167432),(931,15385147559110341443610),(932,36876406926329292692013126),(933,1612350795918622799),(934,13208364209916567371863),(935,1153060609002537147),(937,609139043437913678974176051366),(939,13208364209916567281702),(940,140754199945385),(942,436896998315573268),(944,9150296698028592652373),(946,76171329727821077353693380),(948,4501514517924541087831),(951,80273342496875),(952,756685010740740136),(953,113260906021007),(954,80273342496852),(959,193520556761168),(960,864771401797632064),(962,1134987379439861884),(963,1080944183911415920),(964,963850593599782998),(965,1035908187637710950),(966,869298643609600157),(968,1139516821281816738),(969,3481959),(971,544992736160948244),(972,277331515939624790701357154348),(974,61147003104704681136571173945312116802),(975,684627416702812184),(976,9445602249538486378641),(979,6235715655576511996049),(980,3481969),(981,4612181471567916310615),(982,1720443784716410919),(983,136352327270441),(984,1008886589873487968),(985,810728206269186100),(986,657604719426961424),(989,16644571177),(990,1099008067021627556),(993,1153060604975915181),(994,544992186069606422),(996,1720437186975522878),(997,77380144655277888233537695),(1003,1117012568181407864),(1011,127006747828393),(1012,9334903780586948034588),(1013,76171218831155811610493076),(1014,9335178535359059959996),(1017,6235720156976914792583),(1022,9445602263832338882705),(1028,9150454352606141546608),(1033,711652310518341665),(1034,1035926876180766772),(1040,1720442134777831503),(1045,36876406926330942429200416),(1047,626471413061253001856599474333),(1050,1080990366486618164),(1055,77379554359460933129224351),(1059,77380107761785892322017296),(1060,711649014467035166),(1061,6235715653377287422097),(1064,136903626752024),(1065,968358042658701342),(1071,1139514621721690274),(1075,8892371081156141301896),(1079,77379812613877415105822880),(1081,981897982155882520),(1082,77378373754332164943773841),(1084,262468981064678267941168398340),(1085,571993285661066193087746924678),(1087,3579051200253008257049),(1089,126455112474729),(1091,1540287703248683030),(1093,4503234731298638596562915014361230),(1098,131951059804241),(1100,9150287705672744869909),(1104,131956831363177),(1105,1878047778421317657),(1111,1720443784716410974),(1117,12101573076292473487368),(1123,1585329197751148561),(1128,16175145185),(1134,869296994543485073),(1138,34156213156235533949059120),(1139,1121499673456427156),(1141,9445602259984048185489),(1142,1080983771162443888),(1143,1085473625552068770),(1145,210013231210558),(1146,4990062092083231716643599101255849),(1147,77379554359460933263442077),(1148,9335151512109410754713),(1149,13023910283276955811888),(1150,76473745438468247414636692),(1151,1139531116677685405),(1153,103912238424168),(1154,208915598319645),(1155,7932901679850289528979),(1160,71939646596761015184359593),(1167,869283245211238424),(1173,13691822217),(1178,9297875169613139968124),(1183,13577312605488242360365),(1185,869283249036984348),(1187,633893309312749000191349375135),(1191,1540287703718486098),(1192,846776247090651269),(1193,210015110283326),(1194,210015110283295),(1195,1540282755446382614),(1196,14021056788619290386500),(1197,210013029818430),(1198,3383639),(1199,9335151512112766197924),(1200,210015110307871),(1201,3416445),(1202,3121505),(1203,140754200461543),(1204,4612235516962065334304),(1205,563016480854827039),(1206,1720442135448969278),(1207,186922815889428),(1208,8855121781692070961176),(1209,3383679),(1210,563003285574262844),(1211,4169428079254236872726),(1212,869299194304921649),(1214,135802303979668),(1215,3121521),(1216,37783433377478385121165392),(1217,945894392933638166542572634174),(1218,1067452076055724084),(1219,134702322122872),(1220,1157564209166024768),(1222,711654512695975969),(1223,981897982156111924),(1224,3137913),(1225,869294245831483545),(1227,9150310206077084893214),(1228,9003056046450052243620),(1229,869283249036984350),(1230,3579091736498884837398),(1231,3137889),(1232,135802303979689),(1233,42540285934637031400350739630581473440),(1234,13691822229),(1235,1153060609539883240),(1236,3416405),(1238,1544788004810915872),(1239,3579091736498885148704),(1240,3514721),(1241,210015110414430),(1242,3449173),(1243,193520556580881),(1244,210562987049040),(1245,68725986951199),(1246,3579051200253008281620),(1247,41209982773048835322558027308538150965),(1248,4990069519723467428909853051265186),(1249,210015110414398),(1250,1035947774888738918),(1251,5940558740992907526172),(1252,57429843203460139597349006),(1253,1585320401456848913),(1254,9445818439364976648352),(1255,67101249760377172994998414),(1256,14130714927699797540944),(1257,136905640345652),(1258,1153060609002799292),(1260,139104663568468),(1261,1098981675319574697),(1262,15237506058024618049574),(1263,56494725401866777075387826720672481286),(1264,262470492037476332793191841836),(1265,139104663568436),(1266,1098981675319402643),(1267,9445872513898734166197),(1268,810733705236750468),(1269,968373436358566035),(1270,4612122919273658318879),(1271,689132662241525788),(1272,131957435981998),(1273,1116972980930379896),(1274,1139546507558756505),(1275,3514709),(1276,6641553030194527731764),(1277,725163659089313856),(1278,8892375584755768656008),(1279,725165861937872960),(1280,127554691555464),(1281,3449209),(1282,262472003526792244406432153644),(1283,136894969708568),(1284,3383655),(1285,9150454357554480742416),(1286,9445872508952140120240),(1287,36574175471425634928410672),(1288,8560329678483520290951),(1289,72846562326919316090921136),(1290,22885113960),(1291,8560158544446727987336),(1292,9445818439365110866080),(1293,9150292209824074612856),(1294,3579060207451860369430),(1295,8560158541147924643976),(1296,689133764974657566),(1297,689133764974641182),(1298,9445872482559699689625),(1299,563016480854794300),(1300,562997787881865236),(1301,25502392380),(1302,12986944728737794727953),(1303,117659019165749),(1304,208915598770236),(1305,1134986279256858705),(1306,9482761497890326970421),(1307,102767697741328520686772306),(1308,5192923331761572637269982014865567),(1309,1008928926440472731),(1310,554661822473859659052858130574),(1311,1540284404713799750),(1313,1477288986652835910),(1314,3449175),(1315,1108016365787996358),(1316,2251617368972795316747496375877660),(1317,3449161),(1318,26297162157932335048474646),(1319,1531283802394566676),(1320,6235476935654773530689),(1321,76171182140357687318487176),(1322,1099010815397568681),(1324,73753330478607133639844046),(1325,210564866326588),(1326,194072191909948),(1327,4612235510913610252320),(1328,131951596798005),(1330,13577312605488242499632),(1331,9445746381771072995481),(1332,10201342039),(1333,98966247579672),(1334,1139538264241578148),(1335,8560081976655388745861),(1336,563003286044000288),(1337,1540284404713824326),(1338,180875367694404),(1339,53332421361696),(1340,3837359660480604667912),(1341,549492487161888800),(1343,1531271707766267929),(1344,25502392428),(1345,76473634987712128990462130),(1346,1531270608053510173),(1347,1153058410180968679),(1349,1153058410315186357),(1350,193520556793888),(1351,609138438938087858917432672390),(1352,9335151512112833773732),(1353,1540282755446382662),(1354,193521630584864),(1355,4612235510914549776416),(1356,3514697),(1357,8486285993161497190537),(1359,8560325171035266678918),(1360,140754200477928),(1361,37783433305411992103944221),(1362,810733700538114069),(1363,3137895),(1364,604184865207470203026176385044),(1365,14021056788617746677780),(1366,1153027620096827559),(1367,132504305901737),(1368,633895424932946841539089547424),(1369,117658348167263),(1370,140754200477865),(1371,1008926177124515936),(1372,186926976639044),(1373,12101573076290661130248),(1374,3547447),(1375,3579060210200840740884),(1376,74357830281905344559308966),(1377,70125224696536460587991193),(1378,34156139369260888378179616),(1379,115459537063183035778678894),(1380,12101573072442370629640),(1381,1540340480276619286),(1382,12886278169),(1383,140754200354985),(1384,554644290319050844056945598517),(1385,12886376473),(1386,864776896871931929),(1387,1139547611433074881),(1388,138549740404761),(1389,3481929),(1390,58337681405923517195919520),(1391,562996688168910868),(1392,911199133069215622283706105925),(1393,7121298999746992791697),(1394,262470492037476332790507159556),(1395,12885590041),(1397,3579060210201176481821),(1398,68725315698719),(1400,1720442135448969310),(1401,594278926303732231058777817224),(1402,604171565363247490315808981016),(1403,193521630584926),(1404,117660629778473),(1405,117660630450262),(1406,8560081976655523029127),(1407,77378373749821968246628509),(1408,1080956277666684968),(1409,869294245764472994),(1410,117660629778485),(1411,36876296205328605363290134),(1412,9076897086833086128283),(1413,1121522757898338328),(1414,1121530463808970977),(1415,136904701427878),(1416,4612068869479717904409),(1417,616568192026378310131313221654),(1418,16644472873),(1419,626472619957701055104208773184),(1420,604184865207470216220517548117),(1421,1099005315826131108),(1422,15975024496765919461384),(1423,1099008066618425413),(1424,77378373691277921869865113),(1425,1134993975838171159),(1426,1044931881915957381),(1427,134152566628500),(1428,810733705034899477),(1429,1153058410181042407),(1430,98966247473193),(1431,210015110225951),(1432,1121520015158804504),(1433,127555161366691),(1434,9076843046387410083975),(1436,68727597760572),(1438,9445602264932722991264),(1439,3579091735398031032340),(1440,887303695062114436),(1442,6936791010669057196179),(1443,68725987008597),(1444,3088727),(1445,210014103674911),(1446,25703686248),(1449,75566903486297736943493277),(1450,68725315903519),(1451,563016480854884414),(1453,9445818439364506919072),(1454,1130537662727880868),(1456,1085469776657326242),(1458,1153060609606951100),(1459,131956831281236),(1461,103366241058837),(1462,186926976639058),(1463,1153060609606951132),(1464,66528037576798),(1465,1035914782559625239),(1466,1878068121400131637),(1467,9150589481488032718968),(1468,981897982156210240),(1469,53199119357155448965939336),(1470,77380144848956864553558185),(1471,6420241645857945133211),(1472,968373436022988947),(1473,869298644079050780),(1474,208915598368797),(1475,8560329705974398263431),(1476,1139542110049312935),(1477,25636462686),(1478,16644833367),(1479,108312969494662),(1480,193520556310559),(1481,210014103388219),(1483,15053047628335000698926),(1484,981902380337037398),(1485,25502916733),(1486,186923084324932),(1487,9335169515514481582200),(1488,1720443784515035223),(1489,72846082535902224762265757),(1491,1134993975838253151),(1492,563003286043983904),(1493,563003283762053151),(1494,14942340134597927993410),(1495,14610298741271156064322),(1496,4612068869480053448724),(1497,134153036538019),(1498,1130537659036631188),(1499,869294244891959444),(1500,9445602259978812637200),(1503,981897982155915292),(1504,208915598770267),(1505,42041825443638678169279933591151755396),(1506,74357498236005667501834374),(1507,3579091735399373209620),(1508,227057339318334),(1509,37783101295548810861723686),(1510,549499634189058080),(1511,62870636662092569238446220),(1512,53198639737299335484866695),(1514,194072191680574),(1515,6678405983748827086872),(1516,1477290092405784656),(1517,1098994319703179412),(1518,7674638256168252850309),(1520,23690420328),(1521,13577312605488242237457),(1522,1135039063399170237),(1523,1585320401456857105),(1525,4612194984565888835664),(1526,4138077076589425978151056727736452),(1527,136905037242564),(1528,186922815889476),(1529,77380587377131808972079252),(1530,76472859994752709356159124),(1531,25233924199),(1532,1153058410180960425),(1533,1376377),(1535,15975623494759893843988),(1537,117661570228361),(1538,6235720160275651002503),(1539,945861452287678908507951448116),(1540,2535581007852476998544656895041580),(1541,544997683829129248),(1542,68725785477180),(1543,3468379745757778124822),(1544,563001634629001245),(1547,98966248038452),(1548,111225344855152483302244369),(1549,1139538264241578153),(1551,73753182904654541010337960),(1553,1720437186975481918),(1554,34156213156237183216386080),(1556,9150301217023463555192),(1557,1540282755446358035),(1558,9150598490336890331256),(1559,103366241132692),(1560,9003096603038974386349),(1561,1843368),(1564,74959230527719588487643165),(1565,74959636504734939191738488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2590623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f2117c3bf091d 0x164c0bf89330c26 0x1a9c31f865d0926 0x30ca0bfc15311b6) (w 0x1a9c0bf8929156a 0x1a820bfc15311b6 0x1f6425985630606 0x25f2181c7630f1e)) (q (w 0x2dd4462836d16da 0x124c28383031352 0x24cc2d685ab0b5e 0x1e3c3a643038c96) (w 0x16ac2d7849316ea 0x70c1b3448f8b5a 0x144c1c78b0686cf 0x207c080836710ba))) (q (q (w 0x15dc3458267099e 0x24a424788c506da 0x18ac32589330606 0x16ac46d86a702fe) (w 0x18fc0a9888d0b5e 0x54c2bd8ad682a7 0x54c2bd89a682ff 0x54c2c6889e8607)) (q (w 0xb1a1b3c6a311be 0xea422984610e42 0x43c0fa84570476 0x271c19a81290cfa) (w 0x148c25581dd109e 0x178c2e985451066 0xd9c11285451836 0x237c0a9857b0926)))) (q (q (q (w 0x15fc46c42258d46 0x1a8c46f8225058f 0x5fc40881530606 0x151438f81c8844b) (w 0x15fc44f88d903e6 0x18fc36888df0b1a 0x22da0e4c8710af6 0x5fc0a981c9044a)) (q (w 0x5fc08c8a6882ff 0x5fc4c4865c82ff 0x5fe0a9857b0c7e 0x255a0e4c63f0d91) (w 0x22ac2278b730596 0x141c0e489370b1a 0x18b42bd881d1112 0x22c2112c6a70c96))) (q (q (w 0xb2e2bd857f0392 0x10f45ba80d50635 0x80c2ad875d0946 0x13e427984e511da) (w 0x210443089a908d6 0xb34575844f0ec6 0xf7c08f8447147e 0x29a43ac81c90afe)) (q (w 0x124c11285870596 0x18b40a9857b0c7e 0x47e353817f0006 0x72441184cf1259) (w 0x15ec08f8b0b0afe 0x5fc325862d02a6 0x7cc18a88aa823f 0xc2c461836d05da))))) (q (q (q (q (w 0x89632586310c7e 0x47a14dc2150535 0x15fc46442cb8616 0xc0c1b689da8607) (w 0x15ec31f806f0392 0xb2c318862d02a6 0x5fc08f8225062a 0x7242bf88de823f)) (q (w 0x236431681530af6 0x47e0bf811f0c96 0x24cc2bf81c91279 0x18fc32e8a870c5a) (w 0x47c46d86a70af6 0x25c129411f82a6 0xf5c1b885be82a7 0x15342a780350e0e))) (q (q (w 0x151432285c30b22 0x4e418488b2806b 0x24ba0bfc11f017a 0x3bc5f941c98102) (w 0x1cac61c4225838e 0x225c1db83bb0f86 0x6f443142cb86da 0x89442182cb0a7a)) (q (w 0x124c0bf88cb112e 0x5fe05e811f104a 0x41423a89ad12ad 0x6f40e788631002) (w 0x141c24982cb031a 0x89644b82251086 0x4e4459817f0391 0x13420bfc11f017a)))) (q (q (q (w 0x12ac0bf81c98d5a 0x1a542a9417f823e 0x24ba165c6450a9a 0x2ffc3b543039866) (w 0x1e444ab80e110de 0xeec08288430686 0x94415d8863144a 0x15ec1668035089e)) (q (w 0x20940e882db112e 0x13dc235431b823e 0x19144318105094e 0x1634459844f04a2) (w 0x1bec497831b1292 0x72408f8897104a 0x24e40bf811f0956 0x16fc1eb41c9823e))) (q (q (w 0x153418dc1fb04a3 0x25242a285c30a9e 0x24ba1b3c57b0b1a 0x22cc0cc8225844a) (w 0xd9e1b6889706ce 0x151436c81f30e3d 0xea62bd858d1166 0xea44a486ab06cd)) (q (w 0x7244f188cb06da 0x5fc08f88251272 0xd9e3228a908393 0xea650086e70471) (w 0x8ca21ec1f312bd 0x7cc60d86e7015e 0xc6a223c5450592 0xd42a7854d06da)))))) (q (q (q (q (q (w 0x22c432285450b86 0x153201ac57b1106 0x12d42e181f504a2 0x111a128c6450a8a) (w 0xc3412888c91126 0x114c245431b8af6 0x182c0e881cf085a 0x170c4ea83bb0c22)) (q (w 0xc6c450881d0576 0x163c2c480350af6 0x1e442f38a0c8637 0x2322229c2bb1666) (w 0xdb42298457861a 0x114c18688c288a7 0x162401a831b06da 0x7240bf857b0b1e))) (q (q (w 0x224c2238456806b 0x162445088b10d56 0x72401a86ab0b1e 0x94201ac17f0af6) (w 0x22b449e86ab08a6 0x2f42bd858f0b12 0x47c01a89411266 0x24bc28389be806b)) (q (w 0x20220bfc49303a2 0x22cc09c83bb0afe 0x250401a817f0612 0x8920e4c11f104a) (w 0x225c3a788ef07aa 0x25243098302844b 0x161c10a8493044a 0x15fc47c8948844b)))) (q (q (q (w 0x232c11288b30046 0x250401a81c913c6 0xc0a0e4c11f104a 0x232c10a83df15d6) (w 0x25241468a0c844b 0x1b9c2bd857f0772 0x5fc11288b30272 0xdb43c888431196)) (q (w 0xd40e4836106e6 0x47c44b88251282 0x5fe2bf86128273 0x1aac3568949125e) (w 0xd408f84930272 0x7262c180bc8273 0x15d201ac0350272 0xc2c01a41398ea6))) (q (q (w 0x94618a8034844b 0x232a181c2bb1665 0x1e42112c11f044a 0x89218dc60b0bce) (w 0x23ba112c0350632 0x7cc4cc44538e9e 0x22cc58b822488af 0xd418c811f04a2)) (q (w 0x89618688b6806b 0x94608f803511c2 0x11ae08f80350f5d 0x2f42c1843d11b1) (w 0x944323811f11c2 0x94601a846b113e 0x2f4128858911bd 0xd608f803511c2))))) (q (q (q (q (w 0x17a4304411f861e 0x47e08f806e84a3 0x307a21ec5910f79 0x178a235c6890c66) (w 0xf5c1654335866a 0x29b2245c0090597 0x532247c5cb0d1e 0x13a425044a789ce)) (q (w 0xa3c54740cb8196 0x2d0204dc09b012e 0x191425a44a1805e 0x12ce1e188788963) (w 0xa0a25ac6730d39 0x77c3994283964e 0xce6008833889af 0x19fa273c1bd0d89))) (q (q (w 0x16a42a144e98c42 0x111e2ca844689e7 0x26a22bc64908ad 0x198405f409b850e) (w 0xa1e2bf8768817f 0x10a1a4c57f0691 0x191451c40438026 0x7661df81d889ef)) (q (w 0x23e2114c36d0451 0x106419c43bf8c8a 0x39e07384d48673 0x10a225c1b70895) (w 0x16a44ef4043836e 0x137632584dc89ab 0x156237805515c9 0x11be2c68587126d)))) (q (q (q (w 0xd2284c3110069 0x1a94269453d860e 0x1b4418388c88a87 0x71419a454b806a) (w 0x255c1bd839f01f6 0x1f6c3ef8a451362 0x174c0ee869f109a 0x141c18388c30bc6)) (q (w 0xe1c1cc84930956 0xc1c46041c58be6 0x134c2a5857f038a 0x2e2a0e2c0350956) (w 0x24a45ba85070fb2 0x29442d785ad118a 0x47c01a8493038a 0x133c5358034838b))) (q (q (w 0x150a0e2c509038a 0x7cc3ac84af025a 0x16840e2863f01be 0x16d208fc4ab023e) (w 0x14f446541c59412 0x47c5c64335823e 0x100402a840486f7 0x19c0f440558b1a)) (q (w 0x7cc06f85450fce 0xefc4a4857f1272 0x30cc412823d0af6 0x47c4a0837b0622) (w 0x61208fc335006a 0x59c4e441e98282 0x69c0d6880482cf 0xcd6187806e847b))))))) (q (q (q (q (q (q (w 0xdee10085870e81 0x2c021cfc311101d 0x10ac1eb43bf8b1e 0x47c1898034880b) (w 0x1bf46018910806b 0x230a257c24b0bce 0x1bc2284c8c90afa 0x23ec297453d821e)) (q (w 0x62422880b88a87 0x11341dd4095812a 0x9fc129444d876e 0x158e3538bf88a97) (w 0x143c24c866709bd 0x232c2b18ad28933 0xd418c89d90616 0xc2c18a889c89bf))) (q (q (w 0x123c23544df89be 0x137c01a881688d7 0x137e2c485f8891f 0x30aa0cfc19f0fdd) (w 0x1184027449b8936 0x30ea1f6c3ed0af2 0x1c345cb45ad80ce 0x16d618388d68b5f)) (q (w 0x10f22f4c5b9163d 0xa143c846098c8a 0x622305c3b90776 0x24c04a81811476) (w 0x186e0f582ec8c27 0xe5a315c0571001 0x201a32bc241048a 0x2d92333c1050202)))) (q (q (q (w 0xdb4176467d8c66 0x268233fc1df03c6 0x18d4176468986da 0x1a3e1b689e703e6) (w 0x8e2163c2c711bd 0xab43c84695857a 0x20f40d0881c8d3b 0x11b623685308d8b)) (q (w 0x1fa2364c3330301 0x18541a441db83b6 0x2ecc4364287850e 0x15442a285a48693) (w 0x256c4a745a58aaa 0x1c063558b7c8de3 0x1bc64ae89730de1 0x12b630c84ad0ac1))) (q (q (w 0x2362247c48f1039 0x160c46147078b06 0x1cc62c1881c8e43 0x1d3233fc67f10d9) (w 0x175450489730f92 0x1d0618988108e67 0x23823a1c2b915c5 0x237a351c6a30d56)) (q (w 0x1d3628388d9050e 0x203a3a8c507050d 0x1d4e0378315085e 0x208a360c6c10e1d) (w 0x6bc3f2470f8ea2 0x138c27d4769834e 0x5ac216853709c7 0x291a29bc0bb02e6))))) (q (q (q (q (w 0xd5c54b45e58bca 0x24c4357894a8ed7 0x1e963118b528edb 0x17362b885cd0add) (w 0x20fc3d7c35d11dd 0x25323decb5b0f96 0x2cf208fc11f0ec2 0xc3460b4761850a)) (q (w 0x1f5618888d48f93 0x22fa3f2c0590fe9 0x1fd23f4c8bd006a 0x1ac11c47fb80ae) (w 0xac0414809964a 0x21f2015c17102de 0x1eca041c881006a 0xa941184829861a))) (q (q (w 0x142c2ed869e90bb 0x22fc01189ee90d7 0xdc43954879918a 0x91412582c49107) (w 0x1c343cd85c0911f 0x1c3603681308b83 0x2e1433c866309e5 0x7343c683b68f37)) (q (w 0x227e0148a529123 0x17c6207842b0be1 0x8c2455c0351215 0x7942ba48ad9606) (w 0x132404148b183c2 0x23b62ce8aa08107 0x1bfa47cc5d50f15 0xcda37fc1e503c2)))) (q (q (q (w 0x77c0f182430c86 0x1c4c587424f849e 0x155a19bc24903c2 0x190c178824f006a) (w 0x22040ef801303c6 0xc1c3c0424f899a 0x225c12787b30e27 0x93e00b800d0026)) (q (w 0x202a38cc3df0e31 0x170c304424f849e 0x23ee18987808c13 0x244600b8013001a) (w 0x93a262c4c50a2d 0x1274210424f9222 0x31606a80c48843 0x35610183e30acd))) (q (q (w 0x202c18684cd112d 0x3400980170f12 0x22143a888928a2f 0x93c40584cf0606) (w 0x225c28b842f0b42 0x145e28b887d0392 0x2ce41a186490691 0x289a488c58310da)) (q (w 0xd2406784a50686 0x21b40ef81e305e2 0x145c488889a9267 0xdb432383489223) (w 0x28a4440493d90da 0x33c44d887d099a 0xd0c0ef81e305e2 0x244444b86430692)))))) (q (q (q (q (q (w 0x93c28b886d127a 0x2d344d945179016 0x7940ef81269223 0xe64188824e824f) (w 0x153c09385d092bf 0xfa42108bc292f7 0x4c00680170af2 0x22c2210c1e503c2)) (q (w 0x9240f2873513e2 0xae437142498c96 0x6ac18a87b510d2 0xcdc3c585170e32) (w 0x4c00680170be6 0x257c43881e103be 0x77c121897a8dc7 0x2f43ba424383ca))) (q (q (w 0x1b8c4f987198b12 0x1b8e0098017001a 0x40428b83371111 0x1c62371c5f30dc6) (w 0x22c60098017001a 0x27ca4bdc9931051 0x3400b86e31162 0x290c2aa46e38026)) (q (w 0xa8a458c5c907b2 0x16c28b46c18d82 0xf3c3c587711176 0x15542bd85930b42) (w 0x292c51885b90486 0x149c3bc877b12c6 0x24f41a4889b0686 0x5c2f9886d0c86)))) (q (q (q (w 0x7940ef8013001a 0x225c4af887108e6 0x2ad4434434996e2 0xd2618583489313) (w 0x22224c5c4cd1015 0x17cc2bd857f0492 0x225c1a4898a8493 0x34371878916e2)) (q (w 0x16fa1a4c013002e 0x145a2dfc6a706e6 0x27ca371c771062a 0xe2c5c949958632) (w 0x26863d4879c9333 0x1a9c326805b1311 0x22c421049899316 0x7940f081df0af2))) (q (q (w 0x1e742e988f90c8a 0x343c4847310ee 0x108644d8013002e 0x7c00385170e6d) (w 0x12a401c84970236 0x10841e884010946 0x11cc28080bd10ee 0x1f0454c87b91352)) (q (w 0x162432987bf0f52 0xd24282850b10fa 0x17e4527879c800f 0x145c28585d50236) (w 0x1414003864f0f16 0x11cc280834910ee 0x5c00680bd0f12 0x1ea43dc89a90026))))) (q (q (q (q (w 0x21f42c486530f7e 0x7e1c684f2800f 0x14142858a810716 0x5c327878b043e) (w 0xe643b8013001a 0x125c029822f0801 0x15e4332877107b2 0x174c27985710b2a)) (q (w 0x1a6c06d88890502 0x16ec3848705043e 0x5c54086610b7a 0x7940f08013001a) (w 0x1ee44b1888d10ee 0x1f0454c87b712e6 0x20b2029c5890ca6 0x65c0c9880b12f6))) (q (q (w 0x4c00681e3002e 0x16ec4ac411b8a02 0x288426c428187a2 0x142c1a44421898e) (w 0x199428280528ccb 0x258c4b980070072 0x194c3c487b90f6e 0x5c4f98589017a)) (q (w 0xd242398013001a 0x1684434400790fa 0x26244c5824300b6 0x16c3b840538c82) (w 0x1e2c12185170b42 0x14c4408337006a 0x5c2f980070c82 0x257c4388013001a)))) (q (q (q (w 0x1684371400790fa 0x190419b82430f16 0x14e009800d002e 0x14c4f985890179) (w 0x3400b85f3006a 0x1082029c87d0026 0x2a042dc85550c4e 0x7940ef80390236)) (q (w 0x140c4af88710a46 0x1ee44b180530f12 0x10241e787b712e6 0x1f0454c840707b2) (w 0x27cc2c480070ca6 0x11cc0098017001a 0xc2c33f40398692 0x174c37f878b0a2e))) (q (q (w 0x226c32285050f3a 0xf441ec84430072 0x2a643d48409080e 0x162432987c10f7e) (w 0x21c4239887713e6 0x1c43e834912be 0x5c00680530f12 0xc543b840398026)) (q (w 0x154c08dc5a100b7 0x262c32081e503be 0x3402987890072 0x6a0f2c013002e) (w 0x22ec2df873d1146 0x1c43e83cf07ae 0x9244af88711316 0x3402987890072)))))))) (q (q (q (q (q (q (q (w 0x1e0f28013002e 0x262c003811b0485 0x14c3c480390c82 0x4c00680170be6) (w 0xe649e8870800f 0x21b2029c3230642 0xb6c49e411b89d6 0x1c041888483cb)) (q (w 0x9262d08c328107 0x1c44280830486 0x27ca003c5f30c82 0x93c003805380a6) (w 0x3400b80130732 0x90a01cc2db0072 0x285449940838af6 0x27cc16d85f30106))) (q (q (w 0x5c009887d000e 0x192401c889b001a 0x93c0778bb68073 0x20a2041c1df1016) (w 0x3400389f30072 0x27ca003c013002e 0x90e32680398626 0x27ca01cc4c90071)) (q (w 0x140c266832196e2 0x2adc1e583c9098e 0x1c20e8411082e 0x6744398a210486) (w 0x107401c8ab7035a 0x12ac0038411082e 0x1e2c2cd856e8073 0xf3434f8c230ba6)))) (q (q (q (w 0x27ca121c0070792 0x132c2668ab71816 0x104418888730072 0xe6003841d082e) (w 0x143455b43378a06 0x10742638a210996 0xf2c20884170792 0x19343eb43498956)) (q (w 0xcdc01c83490626 0x105c208831110e6 0x2ada01cc007083a 0x105c26584cd0642) (w 0x140c0038411083a 0x12ac1c78a208643 0xf441aa84a8866f 0x95c3858af7175a))) (q (q (w 0x1ea40de8a650bf2 0x21244d48a991362 0x17543dc87c10f7e 0x11cc1c5838f071a) (w 0x1dd4450878b0ca6 0x13343278ab713e6 0xcdc19084c70996 0xf241de876f0be6)) (q (w 0x105c01c8b790796 0xc860038411083a 0xc843cf864d1329 0x15bc14485ee866f) (w 0xc2c3cf43558aea 0x1f5a221c3210843 0xc843cf8319156a 0x10742088417066e))))) (q (q (q (q (w 0xc543cf4337800e 0xcdc3b8832109d7 0x17cc32d8764866f 0x2de435383c7079a) (w 0x104420e84170072 0x265419b8575800e 0xc8632483210f3e 0xc8619084430f65)) (q (w 0x1ddc4b9824300b5 0x1e7c32683210a4e 0x132455b8473099a 0x1c20e8411082e) (w 0xdb41ae867080b7 0xcec2ba83b68487 0x105c01c8b790ce2 0xcde0038411083a))) (q (q (w 0xcee1db833d0775 0x6dc19b86a70cda 0x90c47382ed01ea 0x19341e583cd0c7a) (w 0x105c01c8b790c86 0x3d60038411083a 0x102c27e81b709ed 0x5c2121c0070d4e)) (q (w 0xedc395817d04c2 0x1d920b8c1b70e5a 0x10441e383cd0be6 0x2c743c1417d800e) (w 0x6ac463805701b2 0x23ac0b887b50036 0x90c27d817d0cb6 0x105c55b877501f6)))) (q (q (q (w 0x190c003841d0822 0x5f62e8855482e3 0x5c41b6836905c6 0x1ecc32180f50c6a) (w 0xd24424879f0616 0x16c281850d098e 0x17cc32684c9156e 0xf2c1e483c7079a)) (q (w 0x107420b803916f2 0x1d9202dc0070822 0x30ca07ac5f30af6 0x16e4324855503e6) (w 0x192407a41718cea 0x212447587b481eb 0x2adc35b850d118e 0x26c401c8b790be6))) (q (q (w 0x193c1a4879f0f82 0x1edc4b9821f0f16 0x3d45ab85030ca6 0x10741e384170822) (w 0x1e1402d89f3079a 0x5c2121c0070642 0x90c00383c7079a 0x3d432987b912c6)) (q (w 0xf1c1e687850cc2 0x16c4f980070822 0x5c63f3877081eb 0xf1c611878b062e) (w 0x1c02d89f30642 0x1dc434483488487 0x140c18c831710e6 0x27cc01c8b790486)))))) (q (q (q (q (q (w 0x104420b80f500b6 0x194a01cc007083a 0x27cc327878b0afa 0xe43ed8a0300b6) (w 0x15f41aa878a81eb 0xf241e685f30af6 0x3d43298007082e 0x1f6c501805b13e6)) (q (w 0x16c4f988290072 0x3d609085308073 0x1e2a090c31f13e5 0xf1c2bf858d02e2) (w 0x8c3ba4171800e 0x2e640b882db0ede 0x107420884170072 0x164c5e24171800e))) (q (q (w 0x5c41e483cd0c96 0x29d402a4243800e 0x124c0838103045e 0xa1c03c85110a1e) (w 0x90c3c583df0402 0x1dbc0b887710eea 0x105c01c8b99077a 0x156003841d0822)) (q (w 0x2e6408084cf10e5 0x104420b8ab70072 0x5f2081c007083a 0x124c0bf410783fa) (w 0x104420b80391732 0x40e0818007083a 0x1e2c32085930ec9 0xf1c1e685f30206)))) (q (q (q (w 0x105c01c8b99006a 0x40e003841d0822 0x2ada0b8c25d0e39 0xecc35983810ae6) (w 0xe45cc81c71642 0x1c20e8411082e 0x21cc389824106de 0x2a145df8171063a)) (q (w 0x41c44387631352 0x164c2d0878b0ee2 0xf342f986410eca 0x1543d98493078e) (w 0x105c01c8b99006a 0x40c003841d0822 0x1c645cc40558eea 0x107420884170072))) (q (q (w 0xe602a89f3000e 0x1e2202ac58d1291 0x1e22081c0e901e2 0x1e22083c06300ba) (w 0xd3a0b8c06100ce 0x1b4c17086170c3a 0x18d434082ee82fb 0x17c508417f8c8e)) (q (w 0x90e1f485e483fb 0x97605d84550161 0x1caa130c6b111d9 0x1ff415c83b904ca) (w 0x19dc0ea42e38382 0x1e343a141d58e5a 0x7b4058872b0126 0x9e15c8027005a))))) (q (q (q (q (w 0x1af2073c1b301cd 0x3fc33441ed834a 0x8ca07fc6450c12 0x9f420a431d8576) (w 0xc7e0468a3d0c26 0x1542190cab108ad 0xcde04284a10876 0x18421a4cbad0e15)) (q (w 0x2ea21a7c5c50b3e 0x300c50f436f8a0e 0xd5435c85ef0002 0x22f2000c45d0c96) (w 0xc3c45b43bd8046 0x102e14682528793 0x104646684ab0fd1 0x22fc18884cd101d))) (q (q (w 0xf4425144178822 0x2e4c30a89e1083b 0x1ddc4d4897312da 0x14c414c82950ef2) (w 0x142c53b857f184a 0xa6623985d50212 0x105c45b86a71569 0x104445f864d119a)) (q (w 0x110e18888b6882f 0x2cb222ec6f9175d 0x227420888bf099a 0x12044c74411882e) (w 0xdc117441788f6 0x100c03584db05a2 0x1194243841709ca 0x183c028855d0bbe)))) (q (q (q (w 0xa340fa820f0d42 0x21bc3b0838f0a26 0x73447b884d0772 0xaec53f88311746) (w 0x23244d48adb0fbe 0x15fc3b187670d86 0x22f42498023018e 0x230c462886d102a)) (q (w 0x203c20886610d66 0x92426488bf099e 0x9ac205406b9866 0x92619886110c1e) (w 0x131c3138637146d 0x13241de88be85a3 0x2b3c46143bd918a 0x268c47b44038afe))) (q (q (w 0x121c0cf440b839a 0xee41fe82490246 0x25740e1817b018e 0x1d7c3aa884d0dda) (w 0x2a945898a7f0a26 0x1894080840b1062 0xaec0358b0d0c96 0x15ec20184931192)) (q (w 0x13241de88bf117a 0x30cc26786b3101e 0x2d1c45e406b90da 0x197432688bf018f) (w 0x104403588c10c82 0x29ba0bdc6b10b46 0xec182419f8572 0x1a6a01dc61d0966))))))) (q (q (q (q (q (q (w 0xd6c01d832d0432 0x1c942de87290e0a 0xa0433a867901b2 0x26a44b189730246) (w 0x1de43bb8abd0dda 0x15c46381ab0f06 0x740fa819f0fde 0x3ec08a81170072)) (q (w 0x19841cc88c51172 0x141c45f850b0a0a 0x227a00ec50d109a 0x7d42a78553086a) (w 0x1c145e487548077 0x16e42dd85bd05a2 0x230c41a857f17d6 0xec02d8123970e))) (q (q (w 0x131c2488637093e 0x231445c83d9003a 0x232423986610ce6 0x104428585050a06) (w 0x19342d084cd101e 0xf2a00ec507117e 0x127c25e84bb0246 0x231445c84910c6e)) (q (w 0x16e464866110da 0x6140b6811501ed 0x10dc41881b70192 0xf5c395887f0866) (w 0x153c36381ef079e 0x1334407867310da 0x22f42d0864100b6 0x22fc286884d0c9a)))) (q (q (q (w 0x140c282850b0a0e 0x23040bd88c908e6 0x3de465841100d6 0x3242ba81150309) (w 0x99c259872b006e 0x2aa425283d107a6 0x68408e88310952 0x26d44d88531031a)) (q (w 0x16e433a87cd0fa2 0x19cc43688c501ee 0x16c266880f156a 0x22f433085a10c82) (w 0x22fc286884d0c9a 0x140c282850b0a0e 0x23040bd88c908e6 0x16e465841100d6))) (q (q (w 0x2a644d880f5080d 0x20d42bf85610f2a 0x11cc2a085451186 0xec02d40f59192) (w 0x1334407801d01ea 0x104433988bd0b42 0x141c45f817b0c82 0x76465806b1182)) (q (w 0x149c3bb8973180d 0x7423984110cc2 0x1ac460817b1192 0x31c208401d9196) (w 0x16c26688be80b7 0x7403588c10ea6 0x2974293401d9196 0x9042dc8c1e80b7))))) (q (q (q (q (w 0xab43c6406b9302 0xa5c30040f58f96 0x103c1aa40f78b1a 0x4763208966822b) (w 0x114a064c0cb0191 0x332065c2ad0f22 0x193c12140cd85ae 0x5b648188cc8247)) (q (w 0x22f20bdc5891191 0x67e26588bf017a 0x163c2e180ff1139 0x14344f640ff8e42) (w 0x90e1ee822e8433 0x28b2168c01d0885 0x14744c742d788f2 0x1aac065432d8a36))) (q (q (w 0xd6e0c98b908197 0xcba1dec9910d3d 0x103c1cd42cf859e 0x48e2c88122865f) (w 0xe6e28584670a4d 0x25cc33a8a491365 0x1ee43db832b12c6 0x19843298b571672)) (q (w 0x2304390819e8797 0x283a1ecc20b003a 0x23243f7850d08f2 0xaec15c884d0702) (w 0x2c8427383b70526 0xff600e886d0f1a 0x24008814f01f1 0x100e02480610262)))) (q (q (q (w 0x159424b84950485 0x26a43cb84a50952 0x194c3db8a090f72 0x4c406789ef0e42) (w 0xdc4628831038e 0x230c02481ff00c2 0x302a024c01d0416 0x1c840f642438a1a)) (q (w 0x100c0e787ef003a 0x1261ec820b0092 0x2134466850d16ad 0x1cb4512857b0702) (w 0x92c15283a90772 0x18400e886d07fa 0x1ada1ecc1c70092 0x7429186510ce6))) (q (q (w 0x20d428683bc87fb 0xecc1c083bd8ca6 0xe641fe88cd03b6 0x76e00e8831038e) (w 0xe4c04b81670539 0x76c426853d180a 0xa941d4820f0af6 0x2443682410496)) (q (w 0xf640e3804900c2 0x20ba0b3c8311186 0xcb435b85c909f2 0x301402187a510f2) (w 0xabc15d801d0ca2 0x1e340e383b30dce 0x72021c86d1062 0x10c426819b0486)))))) (q (q (q (q (q (w 0xaec15c88c90fde 0xf6429181c70766 0x21b40b3878d1186 0x10e00e87211062) (w 0x7bc39583bd1099 0xeac11c82310b3e 0x12403080430702 0x20c443688c307b2)) (q (w 0x2e1a021c01d0e42 0x22fc0b3c5450b2a 0x23142c4802303b7 0x10c43388c9003a) (w 0x10e45e80610092 0x67c024886702f5 0x7403080431182 0x83c15d8508841f))) (q (q (w 0x23040cf857b0472 0x124030801d0086 0x8e415d817a8087 0x124030801d0af6) (w 0x167c2db88c8841f 0x7b43f782b90472 0x26c4021804900c2 0x22fc10786530f82)) (q (w 0x3e40984243803a 0x3e600480110226 0x3e4121819f1181 0x53c030801d041e) (w 0x7b400e40f98086 0x2f342fa88c8833f 0x8e433082bb12d2 0x67c3f4857b119a)))) (q (q (q (w 0x1af400e419f8956 0x14240cf81da841f 0x15ec11c82bb0a1a 0x6f43f7884d041e) (w 0x3e40c689f9039e 0xe6403080490086 0x8bc2514043803a 0x87c435879c8093)) (q (w 0x22e4464883508e6 0x1daa07cc8f31186 0xa342f7419f8cc2 0x15142ca8c1a83b7) (w 0xbc21b83d6841f 0xcc412f854a805f 0x23741c8824c8487 0x69c55141b5836a))) (q (q (w 0xe460348694849b 0x77c00386091125 0x30c21dec89b0753 0xe43c343d98c92) (w 0x1e003889287fb 0xff2201c49d1505 0x1552075c0eb01e6 0xd440c440b805e)) (q (w 0x1544594417902e 0xd44914055877e 0x10dc5f743bf922a 0x12543a344378876) (w 0xcae19587268877 0x110e20784130a3d 0x170c334861f0c11 0x15c4104871a88a7))))) (q (q (q (q (w 0x1c7c27486d90fd6 0x16642a2864903e6 0x288c5a28774890f 0x6cc0778951180a) (w 0xb5401c449182ea 0xbac32481fb05de 0x127609f81868073 0x1a250c63f0ac5)) (q (w 0x79447e43038606 0x6660f281988967 0x186a0f2c3a9088d 0x6f460243a986d2) (w 0xe462d18390888f 0x182a25dc6470d1d 0x16a42e041e183c2 0xb8e0ef82e2897b))) (q (q (w 0xcaa124c2430491 0x16ac2d7432b8b52 0x13e62bf873289ef 0x17c227dc6b50f79) (w 0x15fc03a44fd886a 0x12be12084ae80eb 0x24ea235c64508d5 0xa0c3f545098b06)) (q (w 0x1514243871f0bce 0xda405787308a3f 0xfc57a453d8592 0x1b9c119823b0a7a) (w 0x2044164864903e6 0x30cc05e857b1016 0x14f63e483190626 0x237a112c3130449)))) (q (q (q (w 0x160c2c488d90a3e 0x7cc32488710af6 0x30cc01a80bd044a 0x2b0c55742258626) (w 0xc34390451f83de 0x120428f8253095e 0xeec124833108f6 0x74435a82bb0772)) (q (w 0x12be619857b0606 0x12be257830d02f5 0x1ad411982091141 0x115c19086e70e2a) (w 0x74425781f30592 0xc86619857b0606 0x2f4255853d044a 0xb24057831c844b))) (q (q (w 0xc762a283d903e6 0x18342b8827d0b99 0x12be2c4894a84fb 0xf1229ec00f07f9) (w 0x151432487e703e6 0xa4301823a878b 0x7cc1e284870a9e 0xc742a286490fce)) (q (w 0x5561208154890f 0x168c2a5c6b11515 0x14341c781088aab 0x8418380e48abb) (w 0x26743bc89a90946 0x86249852b178e 0x2384469822511a9 0x158635a89cc81cb))))))))) (q (q (q (q (q (q (q (q (w 0x9ec2fb844109ed 0x2d5c4d985270bc2 0xd45aa89308883 0x158e08c891f03a2) (w 0x1aac2e18b5d16c9 0x101413e45738c8a 0x151432781fb03e6 0x19242c88669087a)) (q (w 0x118c14685ec84fb 0xfae08b83eb0312 0x9de13b827b0acd 0x24920f4c1b303d1) (w 0x9ee2658917044a 0x101635f84cf104d 0x14cc4a2857f02b1 0x209c20288b50a46))) (q (q (w 0x5664928917099e 0x209c3ac830b1199 0x148c26781590eda 0x56604084c9116a) (w 0x5060a084f109d9 0x8ca202c38f10c9 0x118e0f982c90dce 0xc4c47144ed8b3e)) (q (w 0x564112894c89e3 0x253425780bc8a67 0x15d6189894c8acf 0x16a64a685090179) (w 0xc5c466831d1169 0x2f42bd85a9061a 0x159c2ba88e3129a 0x15d618b88b48acf)))) (q (q (q (w 0x238a2d4c3fb0efd 0x10bc46645ab861e 0x16fe18a88268b5f 0x1ac408e85871275) (w 0x159c4a5830f11c6 0x170645a858d116a 0xa341f9804b1479 0x12e4f884590136)) (q (w 0x2f1420780090149 0x1f2a04dc54506aa 0x1ac42d545df8d62 0x16bc4c388b51656) (w 0x16ae49d85670ca2 0x12a2f2c30f1169 0x26c43285ed837a 0x12ac2f288e303ba))) (q (q (w 0x19442d789870926 0x15142c985ab0c96 0x24ec2b385e30ba6 0x22d42df85331262) (w 0x3bc55f88448b57 0x16fe2998931019e 0x252c51986b111d5 0x4c40288ac9080e)) (q (w 0xc3c47185e5837a 0x8ac39d875516da 0x226c07d8b2307be 0x170429989310926) (w 0x209c45a85ab0402 0x8ae2d7856715b2 0x1016202889b0bc9 0x98449a81fb09d1))))) (q (q (q (q (w 0x13944a588650b3a 0xdec17b84050ea2 0x8042e0849307be 0x159c56c8827116a) (w 0x255c3b38adb0b5e 0x14cc49885ab0456 0x26a42498b6d11c6 0xc3c11589570ec6)) (q (w 0x14cc4988507116a 0xbde3a8893a8457 0xdee29987511261 0xdec202c11d1275) (w 0x159c115894501fa 0x10162bf84048b57 0x257454983f90945 0x14bc3bc87771352))) (q (q (w 0x14cc49884930a0e 0x14cc49884730b56 0x16be2b38a350b57 0x253c24d83db03b1) (w 0x25742518a7307c2 0x14a43bc87771352 0x28641dd824908ca 0x251452888e30576)) (q (w 0x8ac2d184931136 0x14cc49885070ace 0x29cc1fd852883b3 0x1d544d4895d0ef2) (w 0x26b453943db8a0e 0xf6c25183f907fe 0x7641edc5070926 0x16bc2998931059a)))) (q (q (q (w 0x303a0ecc5ab1296 0x71c0de88451646 0x209c4a28a5111c6 0x24c428381d90456) (w 0xf6c49841d98a66 0x159a0ecc1d90a66 0x252a1f0c22b0b42 0x8ec17186b10b6e)) (q (w 0x1de403482b907c2 0x238c4d488651006 0x69c5428193034a 0x8ac41381d90926) (w 0xb8e29989310ace 0x1e142bf81fd1275 0x1e843d3802701fa 0x8ac15c889b128a))) (q (q (w 0x24ec17281dc804f 0x124c4a280fd0afe 0x8ac2b385331262 0x7743b08b2083bb) (w 0x8e411d802710ca 0x9e115889b0572 0x60a0eecaff09cd 0xd54064893508c2)) (q (w 0x190401d80010096 0x24ec32585e30a8a 0x25140ee80fd0afe 0x14cc49884ab1136) (w 0x64a5822b0ace 0x66c4018069004d 0x8ac0c6800110ca 0x64a585331262)))))) (q (q (q (q (q (w 0x238c52886b90809 0x209c4a2894b0002 0x629985670456 0x1d840cd83911005) (w 0xaec0ee8b2110ca 0x418388e30d62 0xb6c29989311136 0x6342b3822b104e)) (q (w 0x6171884503b2 0x166c4a5837b1275 0x8ac2b380010b46 0x1ac43ac40018616) (w 0x8ac00085670822 0x151401d83c4804f 0x252c2bd857f1276 0x159c20889d3004e))) (q (q (w 0x251411580010046 0x8c2028566804f 0x252c4a2822b0002 0x32629980270d72) (w 0x209c0cdc27506ed 0x104401388e30622 0x7662b380010456 0x104418885bf104d)) (q (w 0x9c47185670002 0x6fe0f981be83fb 0xa0c42281a707b5 0x3240ec81fd037e) (w 0x274c011802711c6 0x159c11580010822 0x64a285331262 0x1e12013c4430311)))) (q (q (q (w 0x1422064c113021a 0x226c2bd84af090e 0x7663118bb4837f 0x14aa0fec62717b5) (w 0x2e9c2788b830326 0x66c098811110ca 0x249432987c11362 0xb8e0df89170002)) (q (w 0x6340de8ba70a55 0x2f8417582e309e2 0x449284cb1262 0x1402171c917037e) (w 0x13c40c681cf1466 0x66c0984377837e 0x449280c906ee 0x32617181f1122e))) (q (q (w 0x326064827b1261 0x3240cdc4cd1299 0x32648b8001124a 0x9ee24a8497045d) (w 0x26c45b684a90736 0x194c3dc87c11352 0x1334498894d037e 0x3a43c280370996)) (q (w 0x251406480cf01e2 0x32648b8001124a 0x6fe254827b0949 0x24940cd80c90ae9) (w 0x194a064c9170002 0x6fc4d487b90642 0x2ce40a883ca8337 0x26c450184990a56))))) (q (q (q (q (w 0xf220a8c5070f82 0x9ee58a8651003a 0xb46407865105a1 0x7445b84cf073d) (w 0x143453d401d8ca2 0x5aa171c389033a 0x9ec44e43218872 0x23045a3841084f7)) (q (w 0x133445f88bd003a 0xcac33c401d85a2 0x13ca168c6611502 0x119c297432b8bba) (w 0xdee1e78aae86ef 0x2d2444343898952 0x109433a439197ee 0x14344e5439f8a4e))) (q (q (w 0x6f40e7884d0fde 0x12a419488ba8793 0x3de2de80f68653 0x15142b78bd90a99) (w 0xf2e2e988350c9e 0x1e7434d86150839 0x22f445c86450796 0x232423988cd11e6)) (q (w 0x22ec05382a28797 0x12f411f83d10e22 0x1a5c53284df04ae 0x29e23985310a4e) (w 0x147c19981e906fd 0x140c2118185131e 0x13dc38589b3175a 0xecc46088b9118a)))) (q (q (q (w 0x286435588cd0576 0x22dc13d87c9037a 0x7a600e88cb0626 0x12142e985c50c19) (w 0x274281832d1366 0x92c1998181030a 0xe6c0f482551382 0x1f1c3e889731362)) (q (w 0xd0c46686610cf2 0x48c2a283b30d56 0x160c15d8a190c9e 0x15ec0bd85890e42) (w 0x9ec02188c110da 0x4441c6838b0702 0x22dc1c7884d037a 0x7446587c90626))) (q (q (w 0xecc355816c83d3 0x7446582bb1432 0x1414279416d84f6 0x11cc05385271502) (w 0x1ea41cd816d1192 0x1efc4b18a991362 0x7a432987b90f82 0xe3c1c6884d037a)) (q (w 0x22e446283810716 0x22f4460827b042a 0x232c18988b70f92 0xd0c27340a7803a) (w 0x7a63398b390d6e 0x2c6c3958add0ae1 0x191410785d30d06 0x23343ce83cb089e))))))) (q (q (q (q (q (q (w 0x193c2a2859503d2 0xca41e783d101f2 0x149c286884d0222 0x22e443688c908e6) (w 0x1ee44d488bd04f6 0x23cc3df87a91532 0xe6c05387b712e6 0x194c3e089b10792)) (q (w 0x232c18988b70f92 0x88a07cc8c1003a 0x1aac1dd8791051a 0xaec2f9886d119a) (w 0x744658313116e 0xdec20441e984f6 0x212c02887ef08ea 0x1cac1c480cf0262))) (q (q (w 0x7a44b0884d0222 0x26c41e480f902da 0x1f044d489731532 0x21b432987b90f6e) (w 0x1f2445e88c104f6 0x744658313116e 0x9b41d3834e81f3 0x2abc28f802f0856)) (q (w 0x5b615d85c703de 0x11d43f7818d0ad1 0x26ec050846514f6 0x2704426824b0a1a) (w 0x2304436816d0e56 0x19842a2827b0086 0xffc36586ce8087 0x14344dd87d914f6)))) (q (q (q (w 0x27a2050c66112c2 0x212c3c6823b0062 0x15c43b9820900d2 0x140c2e98189030a) (w 0x1f1c4b989530d36 0x6f41d983430cf2 0x10c050884d0222 0x22f4460886d0cc2)) (q (w 0xaec2bd80a70f92 0x193c13d8313116e 0x1c842a2817b0246 0x10e00e88cb01f2) (w 0x3fc25a842b0e01 0x160c02188cd130a 0x3e42bd817b0b12 0x744658313116e))) (q (q (w 0x31c466404384f6 0x230402188bf0fd2 0x22f411288be8087 0x10c00e88cb0996) (w 0x28601f82128087 0x29e4f0870501b5 0x7446580430f91 0x17fc12b86c0803b)) (q (w 0x116c1fa40438bf2 0x210406c8822818f 0x3fe32884d081f3 0x10c424484510671) (w 0x23402e80b90162 0xb5407488e682db 0x4c4077816c82f7 0xe9c0bd81070f12))))) (q (q (q (q (w 0x23ac35881bd0756 0x7a60ba8a211102 0x10543a1809b0421 0x196c32a8a3d0e2a) (w 0x215c510808d063e 0x1a9c06486431376 0x21d4358892108e6 0x2448c81cf1102)) (q (w 0xb4c473420f80ba 0x106424440c18182 0x2f7405886ef0862 0x62451081290216) (w 0x16c0498503030e 0x3041a18715075e 0x11cc33089bb10ae 0x1a9c06486b11242))) (q (q (w 0x24640e7888110ea 0x212058c20f0206 0x30636d80b90862 0x1c541b482430516) (w 0x90415580c08207 0x33c5598b3e8183 0x215c0c989090702 0x20e448c80f103d2)) (q (w 0xae4619418781de 0x40c0c386b30776 0x73c07880ef1102 0x2c2081c0e9020e) (w 0x73c08188750d66 0x1a9c1db40b19102 0x1ebc1dc410386da 0x66a0c3c6b1076e)))) (q (q (q (w 0xdc484891d0bb6 0x1a6421f819a83d3 0xdc067891d03d2 0x198407480f10f12) (w 0x1ea43db89730526 0x83e48486530f7e 0x215c4aa85150335 0x33c48e888109f6)) (q (w 0x3c43c480371212 0x24820cdc1d101d2 0x1edc4b9819b041e 0xd0c563420f8ca6) (w 0x1ee44b1867903d2 0x83c329866103a2 0x3a40788789019e 0x246c105846283d3))) (q (q (w 0x15ec2c5857d114e 0x2d340f442119102 0x3a407887890422 0x24408380b283d3) (w 0x2e6404282c508fa 0x1f0c27a84ef04fe 0xf542268229076e 0x324323836d0d5a)) (q (w 0x3bc44085f303d2 0x74407480f10f12 0x41e06583d48167 0x1584107858f114d) (w 0x258c33c83430776 0x324330819b0fb2 0x2cc49086b5020e 0x2d92059c1d11102)))))) (q (q (q (q (q (w 0x2cfc06782ef0c6a 0x2acc0c683810c8e 0x41c48c83bb037a 0x1aac1b680cb076a) (w 0x29c2083c9091102 0xe3c53d419b9566 0x5c411d41e98326 0xaec13a81f30b3e)) (q (w 0x84638a801c841f 0x7210ac2c90039 0x1c54617422386da 0xf6211fc3930e56) (w 0x1e6212ac5450b22 0x1a6c22489e101b6 0xa543cc40db92a6 0xe6c0df427b93c2))) (q (q (w 0xa561c9878c851b 0x9e64ad82790e09 0x237415a872b0939 0x2a1430a8a5e8547) (w 0x14c43bc89a906ae 0x3d607a872c8557 0xad64928001122d 0xb161b680cb0775)) (q (w 0x502164c2850425 0xd448941418a32 0x61422f8180863f 0x20e411288368653) (w 0x11040bb843a865b 0x2d5c20f852b073e 0x1edc4b986610a1a 0x2a0412d87c11362)))) (q (q (q (w 0x5de32987b912c6 0x110212dc0c9104d 0x25cc4d88a81073e 0x1edc3e0815112c6) (w 0x194c1ac834b0f72 0x24620a8c6611672 0x1ac42f743399156 0xdb63538a8a869f)) (q (w 0x307a1bdc2d90805 0x17441eb854f03f6 0x8341f9840f0eca 0x17342b8856f0482) (w 0x164c1e243898a8a 0x163457088ba8717 0x151439a85d308e6 0x1f7452587a90b26))) (q (q (w 0x564498439f8fb6 0x20dc01a883882b3 0x1f6c52284b6874f 0xf2e545801c8793) (w 0xf5632585970a95 0xdea1ecc4e302d5 0x103c245400b8016 0x15144f885ef178a)) (q (w 0x14014874486f7 0x192c54583c50fce 0xe2a002c5930a8a 0x19642cd85450076) (w 0xe6412784870717 0x166c3258a8b0ce6 0x4221edc307003a 0x141c1c3847305ca))))) (q (q (q (q (w 0xf861bc84908213 0xf841f9c3070039 0x6740d38855074e 0x244c4858a070212) (w 0x245c26e84cf099a 0x292084c3db102e 0x178c01d804b022a 0x166c32586410a8a)) (q (w 0x21f40ee86b1022b 0x205c267890b038e 0x67608488d30942 0xc140ff8acb161d) (w 0x1f843ed8abd148a 0x21544aa8105071e 0x245c4848507033a 0x234c267890b0942))) (q (q (w 0x7416688170212 0xa9457e8774833b 0xa0c4f289510412 0x67432180ef06d6) (w 0x234c40b859b099a 0x15541c5419d8212 0x166c250864b1516 0x25cc1728ba083bb)) (q (w 0x77400e89050f8e 0x245c0ce88371212 0x234c267890b0942 0x205c26688170212) (w 0xad45a388188213 0x4220cec1090942 0x6f408a4283968e 0x148c23989bb10ae)))) (q (q (q (w 0xa0c2f984a1056a 0x4560ce84a1056a 0x4545a382611241 0x42425082b50c96) (w 0x6762678918822b 0x98449642e59032 0x208a1d3c64b099e 0xe9e32583a704c2)) (q (w 0x192c40d86b31569 0xd5402588f487b7 0x2d542b1840f10b2 0x19042a2803b014a) (w 0xe9c2f983db099e 0x42425082b50c96 0x4562cd811505ca 0x208a172c3071661))) (q (q (w 0xe9e32184cf161a 0x4541d382e50039 0xc1c243801c85cb 0x166c172892d11ae) (w 0xb963398115049e 0x45433986b90239 0x2a2a1d3c2e50be6 0x166c32583f30716)) (q (w 0x2cc417285f30ce6 0x105a172c115074e 0xb940ac8035033a 0x2c1400e419d8212) (w 0xa0e141819c85cb 0x192c54586730715 0xa0c17284870b36 0x454127859b0ce6)))))))) (q (q (q (q (q (q (w 0x37c13a81708507 0xd446a83f3006a 0x4242cd8283056a 0xe8401040df822a) (w 0x86001850712ea 0x206408a8811029e 0x42406f8417104e 0xd444ba4109833a)) (q (w 0x20644138109100a 0x67406f8811082e 0x141f940df822a 0x20240e081888213) (w 0x130c25f856d051e 0xd3c33d81db100e 0x29420789bb06aa 0x59c55a85e30076))) (q (q (w 0x208c23986410a8a 0x132440d859b0c96 0x42440884a1104e 0x192c408826101be) (w 0x37e06f84cd0212 0x206a084c42f0039 0x216208ac4cd0992 0x26c2b18b550096)) (q (w 0x15142c982610712 0x19cc06f864b0c82 0x30cc40d81151232 0x37c619404b81be) (w 0xce2025c04b1216 0x105a08ac4cf099a 0x56408a881b0992 0xd442a404b8096)))) (q (q (q (w 0x59e18788d6829f 0x30cc06f88a90096 0x2c007404b81be 0x2d1c115400b8596) (w 0x133446a88d3006a 0x7a20cec04b01be 0x1a9c08e41e98a1a 0x67426682b5023b)) (q (w 0x26ec2f688568457 0x15142c985e30136 0x190c1ea892108e6 0x37c33985230c96) (w 0x37c084804b099a 0x296405a87e48213 0x2294489839f0cf6 0x2e8422c8047086e))) (q (q (w 0x2cd404d80a5168e 0x9842e983950012 0x19042a285930bc6 0x148c06f864b0212) (w 0x19cc0ce84cd0096 0x152c3a940478456 0x4260238816816b 0x42401a8b47104d)) (q (w 0xdea084c0470096 0x6762c9864b0bd6 0x476023811d1021 0x8ae025852309fd) (w 0x201c0ed828f0e2d 0x15ac26184bf13e2 0x37c325809b1376 0x190441184730a46))))) (q (q (q (q (w 0x209c02585e30b26 0x2064408811d0456 0x27c208ec0470212 0x209c04d866100d6) (w 0x1ae41185d30a8a 0x6742e4824b0015 0x1ac353846b06f6 0x11cc40c88110c96)) (q (w 0x190406f880d0b1a 0x12c2f185930a8a 0x4240238823023a 0xec406181f68017) (w 0x62c2dc818917de 0x260440381db051e 0xfbc4f884c3097e 0x26c33089bb07d2))) (q (q (w 0x2c54582dd104e 0x164c2f185d3023a 0x208c239858d0c82 0x37c406804b0c96) (w 0x42440c88111016 0x165c05a400b808e 0x204406f864b0016 0x239c00e400b808e)) (q (w 0x12e33082e2808f 0x2a035c1a71379 0x14f2005c0df066a 0x2b34005409b802a) (w 0x26e00c809a816b 0x2352061c4450015 0x7206fc8d70992 0x2d605a80c303ba)))) (q (q (q (w 0x1605a80050039 0x1f7c33a801f0d35 0x266433080030fa2 0x7e3aa897313ee) (w 0x16005830b0009 0x2e0db86b101e9 0x29205ac30b1031 0x11e410c403b8076)) (q (w 0x3d61b5801c8187 0x22ba084c5e10d41 0x17542ae411d9372 0x76e30a8bcc833b) (w 0x2ce20eecb6b0039 0x1a741db417782ee 0x3bc00e41f78772 0x62c0b1818881df))) (q (q (w 0x8ae16a801c82c7 0x92e2ee82730bfd 0x72139c59508ad 0x7ac00e428386ea) (w 0xb2e16d82d883d7 0x7216ac6930039 0xbc400e42d985da 0xb96177801c85c7)) (q (w 0x72176c35d0039 0xbcc00e42ef86d2 0xbae175801c85e3 0x72079c0f30039) (w 0x3c400e40e981d2 0xbce321801c81e3 0x7219ac6470039 0x7c400e434f8c92)))))) (q (q (q (q (q (w 0xd5616d837e83e3 0x72169c2d30039 0xd9400e435d86c6 0x7ce0f9801c86c7) (w 0x720fcc1f90039 0xba400e41fb83f6 0xd961bc801c85d3 0x721b4ca170039)) (q (w 0x1c6c00e436b8e8a 0xde65ad801c86eb 0x721bdc7c30039 0x21d400e437f90be) (w 0x87610e801c8713 0x721c5c6dd0039 0x2fcc00e439593d6 0xe86374801c873f))) (q (q (w 0x721d3cb830039 0x2ee400e43d59712 0xf86475801c87b7 0x721f4c8470039) (w 0x4ec00e43f38db2 0xfd65c0801c8277 0x721fcc4b30039 0xb9c00e43fb8aae)) (q (w 0x100e366801c85cf 0x7213ac2750039 0x2bd400e440592fa 0x103e2bb801c8813) (w 0x2ca2208c9930039 0x2f5c00e441585b6 0x8a6114801c8833 0x7220ecbf50039)))) (q (q (q (w 0x66400e441f8896 0xb7616e801c8333 0x721f8c3f10039 0x68c00e442589d2) (w 0x10ae4f2801c8347 0x72218c7590039 0x115c00e41e583ca 0x10e64fa801c886f)) (q (w 0x7221dc4bb0039 0xb6c24743a98752 0x10fe456801c85b7 0x72220c4fb0039) (w 0x5fc00e40838106 0xc7618e801c82ff 0x72222c5550039 0x3ac00e43c5878a))) (q (q (w 0xe601c801c81d7 0x7213ec27d0039 0x32400e444988c6 0x7660ec801c8193) (w 0x720fec1fd0039 0x96c00e40b38166 0xb16162801c84b7 0x72225c54b0039)) (q (w 0x41c00e4187830e 0x2c6058801c820f 0x72107c20f0039 0x40c00e423f847e) (w 0x5ee0bd801c8207 0x7212ac2550039 0xdb400e445189da 0x76139801c86db))))) (q (q (q (q (w 0x9ce48a80051219 0x8a208fc11f1245 0x105a22bcc33061a 0x116622b81d10632) (w 0x2cc2c4890307e5 0xc3440c820f1242 0x116415a8c330632 0x21e04384c48167)) (q (w 0x175445789990691 0x9cc01a891a8693 0xb4c1ae82f088b3 0x117e1c5855288b7) (w 0xab40de847f0e19 0x94c042837d0fae 0x100c199813d028e 0x2164f988971852))) (q (q (w 0xcce270842d0fad 0x9321bec3510cf1 0xc6440b424d8c2a 0x27ec22b440384e6) (w 0xe6413985230806 0x115e18a88508807 0x12ac222830b140d 0x115c45244618c9a)) (q (w 0x2694178445788c2 0x2d942b984330c6a 0xd3c11186ab13aa 0x601a800088c3) (w 0x2196c32d1085 0x282c5bd446396aa 0x8ca233c2451002 0x7da235c23b1536)))) (q (q (w 0x163c59c447f8d56 0x7dc44187ca890f 0x5c41b541f78d56 0x248a1b5c30704ea) (w 0xdac4914489899e 0x114364436b8ce6 0x90c5b0812b024a 0xb8c16c8a9f046e)) (q (w 0x9d40f981710476 0x12c42b83071102 0x14320836b0c72 0x248c2d184891232) (w 0x235433984890d72 0x2e3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(1,67),(2,2040039),(3,1966243),(5,9187564022331298013341),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,127006210859060),(15,12581242470353125195854),(16,4612122915425703436316),(17,6235476935654773530676),(19,554661822695220587937372749966),(21,544755279439118145865691381904),(23,1613965),(26,16979255381),(28,846758102799622196),(29,76171329727821077353693353),(33,500914421684389411279827512961182669799440),(35,1121499673254854708),(36,841831266569075158925791346694),(37,68725986828319),(41,76473708409852867841654809),(42,136355549347945),(45,4612235510914549940284),(53,29319587432472646057697300),(55,1376296),(58,4169428079254102523912),(60,4169428079254438199318),(64,1843241),(65,89620734181400),(66,1544941102840927966198544463202347248392966700278377021492),(67,462801633230767016998571444031535125348372),(69,15089787958356128948230),(74,512564606734553706001419346056),(77,131956026753228),(80,126455515504777),(82,76171329727821077353693316),(83,63473111532507867168429494317900841004),(84,37783433377477285340905520),(87,1040433780048076967),(88,616558824216601104678833012788),(89,1013427576855535702),(90,117657945423925),(94,66527433515093),(95,68725785682005),(96,3914977999496187675971710406951044),(97,4612194978513742454801),(98,14647097636781151133702),(99,15436669071),(100,138548733771828),(101,1139543209829343394),(102,7748474768760792842387),(104,15089819494548301324294),(106,1612349146718330887),(107,85765463941141),(109,519972228317351986096473502793351947567148),(111,1121501866774675520),(113,14094852772111974023247),(114,1117016417008877632),(115,8191345248066774179987),(116,84122639949876),(117,1080950232232017972),(119,86321931657268),(120,84122639835188),(121,86321663090740),(122,106115556941876),(123,13577366650331427348521),(124,8855139800492855173141),(126,9482387620504831451221),(127,15034138745),(129,9335174003719872446516),(131,76473450385145256701771828),(132,63473111507745439605254032235312922668),(138,139104932274272),(141,10939957300),(142,4612194981816639930448),(143,1117010365936238677),(144,9150242659781671559209),(145,132506655056079),(147,134155989524643),(156,74357793388417197140197542),(157,77378373745313420347080756),(160,9224385467181551575197),(167,139098824826910),(168,170161290184098417419432903223329142767645),(169,6862963503626974257287),(170,1135012671898640540),(172,138555176222816),(177,67102393467518591308046478),(179,123158187999273),(180,66800826099900788803485832),(182,4868332955212640489415878787604615),(184,636365864808345760721519181910),(187,37783396443450692686331935),(189,1121499671577124916),(190,4612068857384620294164),(191,1157564209300668468),(195,75264524470953386689429556),(204,9335065917327406211124),(205,7895918101014799433760),(206,4169428084751660744735),(207,4612122919271846379549),(209,1139500876215558196),(218,477898356109135971996419629198),(220,136349643374645),(223,12544263398417475207174),(226,15237506058024617820201),(228,66527366406229),(234,9445602253386978418845),(235,1315075283132653572),(236,137999716352052),(237,495449291633614880),(238,103365099290645),(240,9445872482559699771552),(242,1139537712271138868),(244,67076719108125),(245,95119098552372),(246,544992736026271761),(248,92919806599220),(249,11342749748),(251,9335137974920974434463),(252,11611185204),(253,11074052148),(254,116009483796532),(258,136352327729177),(263,72845676707532602547552308),(264,869298643609600052),(265,126455515504774),(266,106115422822452),(267,3449191),(268,563003285104230431),(269,1080947483116970008),(270,124807187562548),(271,1720443784716410942),(273,139101174472756),(274,123703179010133),(275,11275280409),(276,9335065917327406268468),(277,12013690932),(279,32039855016569794759639046),(286,702645111263600673),(287,7121303489051828060212),(291,210014909087809),(292,77380144830929270763659426),(293,115465993126336620340576303),(294,4612122919273859915805),(295,12886237208),(296,77380144848956864553672879),(297,102266259734690),(298,132506654711860),(301,138546787024920),(302,7637744768020833730696),(304,136905708413121),(308,126455716831366),(312,13577312602188096593959),(313,8053899348),(314,92919001407540),(315,13208337187766832455727),(316,7748160275083819210933109015461932),(317,18112881600840249774432616872984059948),(318,8892402629997194043444),(320,14021056788619625930829),(321,103915459944500),(323,62129319952471),(326,106398016389492382388879366),(328,67102393539577835217404039),(330,7121303503895436451997),(332,2292174759634386164793575484145696),(333,3557105689),(334,58337607564905675761115289),(337,4503172830366779974592985813885070),(341,37782510914157413711216669),(344,4612068869480255070237),(346,16913186940),(352,25636356155),(353,7932820615056929751176),(354,77380587593311188155629620),(355,1080990367291875392),(356,126456656355462),(357,102266595065909),(359,15237560078127516311578),(360,114852564837673213243015196),(361,12550823988),(362,9002880400565415911476),(363,12987016787982039621649),(364,1098981675118133300),(365,9334737104521325355032),(366,9335174025162362724404),(369,1098976176620339252),(370,1098981675118002228),(371,8117436673482284015668),(372,103914923008052),(373,103365100077108),(374,106115557187636),(375,106115557072948),(376,9002857882567748780084),(377,16712114228),(378,4612194978517433884692),(379,9298194909241214246999),(380,188022327517215),(384,1139547611433148585),(385,127556302217379),(397,42540427911505465924779328036943560866),(398,8892375605648100237364),(399,139104327958615),(400,66800715545543184231907476),(404,7637807818416556556438),(405,309519166071417308205128630330),(406,1117016417008582684),(407,123160269267102),(409,9150589484786903531640),(410,16980549684),(411,8560063959507563290756),(412,139103255052384),(413,9445602263833949544608),(414,105015844151461),(416,105563317338165),(418,208915598417979),(420,63473172379736678603141680469022982188),(423,2007092),(426,9298010295745312423989),(429,193520556302365),(430,103916399468596),(431,633883637647874614081497596063),(433,139100906020916),(434,139100905775156),(435,1139543212446990500),(436,8560158540048412770356),(438,9335174032859749425204),(439,563003285574221856),(442,851275997957562420),(443,1585320401457242144),(444,9445818439363969941556),(445,1153060604707446836),(446,1711436586065338397),(447,1139514621251829812),(449,63475173286816934754680979),(450,623995533130310265680986210468),(452,77378373754321719448969268),(453,124805576818740),(456,544992185599803414),(458,968361341596360756),(461,23623114831),(462,4612122915425703477313),(463,77380587377121363477299252),(464,92918665863220),(467,869298640253255708),(468,9002880400566489784372),(478,15503483004),(479,139104865665144),(480,62129319837763),(482,1044962118485442612),(483,887298196832829572),(484,1724930340168450070),(485,1153058410315186228),(486,124804368744580),(490,1139542110049198132),(491,13691822212),(492,5111721884058499449252898944483468),(493,9445602206650351206416),(496,9445602249538486280244),(499,12027736550504854511622),(500,77380107761773794539503632),(501,39881505377466680951602715807198593159),(502,609136323133350497794323972231),(504,6420205617060791918644),(505,103365435621428),(506,968358592548855860),(508,9335174003717859082292),(509,689132665597231156),(510,131951194325124),(513,1139534413735706708),(514,135802303709236),(516,604171564736004140367616573464),(517,1099008066618425485),(518,15053020595190753755202),(519,135802303840308),(520,869292595154722868),(522,702645110458195989),(523,139102583455768),(524,5608481308422950846488),(525,13208422760010325221414),(526,76472859994742263861379124),(527,58336906525573332853751860),(528,684627416702812213),(530,135805256630324),(531,111225344837137533896237097),(533,1098981673708707892),(535,1376309),(536,140754199846964),(539,127555966672948),(540,1139546505948110900),(541,9445872497404247613492),(542,1099010816069132452),(543,58336906543590480477749300),(544,72846082535898376337350708),(545,123160269340877),(546,9187586566719794389044),(547,7121204408210355814535),(548,8560158537849188401204),(549,9187586566722411831348),(550,633901773675207332047424340128),(551,77380587377125211902304409),(552,8892199931175960330292),(553,1139544862318452957),(555,1121528812796387412),(556,1139537163924209766),(557,9002853371271070253108),(558,10810269462086988431426),(559,9003056050846957731892),(560,1139543209829236788),(561,5839167519),(563,5030515478852723785504544193970192),(565,70126183832651601798267033),(566,193520556679200),(567,131956831232041),(575,9335137974922853499040),(579,68727597400105),(580,1013427574171172950),(582,131956429430928),(595,1004404982089474194),(598,108202919607636519708975187),(600,1139543212043870372),(606,4575283464424686731308),(618,6896328784407565466380986795327494),(619,9445746381770133381279),(626,3210102802481169088543),(627,77378373745318368619258009),(629,684627416702812201),(633,309519165997544756919495245870),(636,1860048775423909950),(638,72846340956972236466946222),(639,138553499295900),(640,544992736026689568),(651,10939588632),(656,75564874335441879278280851),(667,5111632738773631978111855227928712),(673,279807698175895012607363776544),(680,129757942939812),(686,495449290693672991),(706,309519165886922844220195995689),(722,74962403908208645188681892),(723,123155503644725),(724,1585324799705145415),(726,9150346253019401756792),(728,7121298999746992791705),(729,115465624150917801633890342),(730,123158187999285),(731,193521630584919),(751,75264524470952287177801887),(756,1099002564899086405),(766,83569326497816),(772,139104396042404),(789,1116971880478351369),(811,12819210398),(819,86871619854359),(821,633901773675279406684966453404),(823,74357940935341591244529842),(824,138555311210682),(830,1153060609002856636),(838,123158187999257),(849,1157564208629350464),(865,3514711),(866,8486204919017993150497),(867,1121526065158439108),(871,1878069769795043388),(872,16980582641),(874,3547445),(875,4612235516961259929620),(877,7047444454062500708488),(879,3547409),(880,68725986549777),(882,117659019165761),(883,869296994543542434),(885,25692699076967891776733192),(888,1860043277261791294),(889,3547421),(890,3547423),(891,3350817),(893,16643792983),(894,1085494515534733448),(897,130870057112246264401264648),(898,32039854985043497655459884),(899,1035933475532513344),(900,14610298737421724516418),(901,1819512527466643500),(903,8855121759155304194072),(911,1099005867595169941),(913,3252537),(914,14942340130748496445506),(917,869299742987010207),(918,9445602257235269116061),(920,1035911485299957784),(927,6494042136800291659911),(928,105563317805080),(932,36876406926329292692013126),(933,1612350795918622799),(934,8855473088854506528832),(935,1153060609002537147),(936,62129319977047),(939,13208364209916567281702),(942,436896998315573268),(944,1153027619224346784),(948,702640713217089569),(953,113260906021007),(954,80273342496852),(960,864771401797632064),(962,1134987379439861884),(964,963850593599782998),(965,1035908187637710950),(966,869298643609600157),(968,1139516821281816738),(969,3481959),(973,7707625168553632251807081982967837),(975,684627416702812184),(980,3481969),(981,4612181471567916310615),(982,1720443784716410919),(984,1008886589873487968),(986,657604719426961424),(989,16644571177),(994,544992186069606422),(997,77380144655277888233537695),(1002,117660629778457),(1003,1117012568181407864),(1014,9335178535359059959996),(1017,6235720156976914792583),(1021,79170474549257),(1022,9445602263832338882705),(1033,711652310518341665),(1040,1720442134777831503),(1045,36876406926330942429200416),(1047,626471413061253001856599474333),(1055,77379554359460933129224351),(1060,711649014467035166),(1061,6235715653377287422097),(1065,968358042658701342),(1070,7121231435306550722696),(1079,77379812613877415105822880),(1085,571993285661066193087746924678),(1087,3579051200253008257049),(1091,1540287703248683030),(1093,4503234731298638596562915014361230),(1095,1080966726785761424),(1096,77379554359468629844836509),(1098,131951059804241),(1100,9150287705672744869909),(1104,131956831363177),(1105,1878047778421317657),(1111,1720443784716410974),(1128,16175145185),(1134,869296994543485073),(1138,34156213156235533949059120),(1143,1085473625552068770),(1149,864771401797632121),(1151,1139531116677685405),(1153,103912238424168),(1154,208915598319645),(1155,7932901679850289528979),(1160,563016481257619550),(1167,869283245211238424),(1173,13691822217),(1182,139101174259764),(1183,13577312605488242360365),(1185,869283249036984348),(1187,633893309312749000191349375135),(1191,1540287703718486098),(1193,210015110283326),(1194,210015110283295),(1196,14021056788619290386500),(1197,210013029818430),(1198,3383639),(1200,210015110307871),(1201,3416445),(1202,3121505),(1205,563016480854827039),(1206,1720442135448969278),(1207,186922815889428),(1208,8855121781692070961176),(1209,3383679),(1211,4169428079254236872726),(1212,869299194304921649),(1215,3121521),(1216,37783433377478385121165392),(1217,945894392933638166542572634174),(1222,711654512695975969),(1227,9150310206077084893214),(1228,25636487227),(1229,869283249036984350),(1231,3137889),(1232,70617752574672206731010799249809571906),(1236,3416405),(1239,3579091736498885148704),(1240,3514721),(1241,210015110414430),(1242,3449173),(1243,193520556580881),(1244,210562987049040),(1245,68725986951199),(1246,3579051200253008281620),(1249,210015110414398),(1250,1035947774888738918),(1252,57429843203460139597349006),(1253,1585320401456848913),(1255,67101249760377172994998414),(1256,14130714927699797540944),(1258,1153060609002799292),(1262,15237506058024618049574),(1264,262470492037476332793191841836),(1271,689132662241525788),(1273,1116972980930379896),(1275,3514709),(1278,8892375584755768656008),(1279,725165861937872960),(1281,3449209),(1282,262472003526792244406432153644),(1283,136894969708568),(1284,3383655),(1289,72846562326919316090921136),(1292,9445818439365110866080),(1293,9150292209824074612856),(1294,3579060207451860369430),(1296,689133764974657566),(1298,9445872482559699689625),(1300,562997787881865236),(1301,25502392380),(1303,117659019165749),(1311,1540284404713799750),(1314,3449175),(1317,3449161),(1318,26297162157932335048474646),(1322,1099010815397568681),(1325,210564866326588),(1326,194072191909948),(1327,4612235510913610252320),(1328,131951596798005),(1330,13577312605488242499632),(1331,9445746381771072995481),(1336,563003286044000288),(1339,53332421361696),(1340,3837359660480604667912),(1343,1531271707766267929),(1344,25502392428),(1346,1531270608053510173),(1350,193520556793888),(1354,193521630584864),(1355,4612235510914549776416),(1356,3514697),(1363,3137895),(1364,604184865207470203026176385044),(1365,14021056788617746677780),(1366,1153027620096827559),(1369,117658348167263),(1372,186926976639044),(1373,12101573076290661130248),(1374,3547447),(1376,74357830281905344559308966),(1378,34156139369260888378179616),(1384,554644290319050844056945598517),(1386,864776896871931929),(1391,562996688168910868),(1395,12885590041),(1398,68725315698719),(1400,1720442135448969310),(1401,594278926303732231058777817224),(1403,193521630584926),(1404,117660629778473),(1405,117660630450262),(1406,8560081976655523029127),(1412,9076897086833086128283),(1416,4612068869479717904409),(1420,604184865207470216220517548117),(1431,210015110225951),(1432,1121520015158804504),(1436,68727597760572),(1439,3579091735398031032340),(1443,68725987008597),(1445,210014103674911),(1450,68725315903519),(1458,1153060609606951100),(1459,131956831281236),(1462,186926976639058),(1463,1153060609606951132),(1466,1878068121400131637),(1467,9150589481488032718968),(1471,6420241645857945133211),(1474,208915598368797),(1478,16644833367),(1479,108312969494662),(1485,25502916733),(1486,186923084324932),(1487,9335169515514481582200),(1493,563003283762053151),(1494,14942340134597927993410),(1495,14610298741271156064322),(1496,4612068869480053448724),(1504,208915598770267),(1507,3579091735399373209620),(1509,37783101295548810861723686),(1511,62870636662092569238446220),(1512,53198639737299335484866695),(1514,194072191680574),(1521,13577312605488242237457),(1522,1135039063399170237),(1523,1585320401456857105),(1525,4612194984565888835664),(1526,4138077076589425978151056727736452),(1528,186922815889476),(1533,1376377),(1540,2535581007852476998544656895041580),(1542,68725785477180),(1544,563001634629001245),(1548,111225344855152483302244369),(1553,1720437186975481918),(1554,34156213156237183216386080),(1556,9150301217023463555192),(1558,9150598490336890331256),(1561,1843368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2590623 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c0b883070861 0x1b44491417191aa 0x69c1c382988487 0x1448d88e9123a) (w 0x20e40f981a28533 0x90c49089230532 0x235418384891232 0x4645038171124a)) (q (w 0x2a9c06a41719246 0x7c38281bf043e 0x16f42dd85050a16 0x15fc2ea8beb023a) (w 0x281c130892108e6 0x464474891d019e 0x122448c80051236 0xfca121c1711246))) (q (q (w 0x3541a181bf05be 0x1f6c4b182170cf2 0x7c382821f0fb2 0x16f42dd85050a16) (w 0x19842ea8beb023a 0x248450384730afe 0x464474891d04c2 0x246c0b884891232)) (q (w 0x90e1218923000a 0x2d2a14cc86f08d5 0x175416fc527133e 0x248423988571566) (w 0x24943538301089e 0x1448d88810486 0x5c449184891232 0x20e40c9852c8487)))) (q (q (q (w 0x1f7c14989b1144a 0x17542398c2311ca 0x2acc002891b0afe 0x215c1c784891232) (w 0x22040b886a7089e 0x1b4449043019246 0xdae49183018602 0x119439589bb10ad)) (q (w 0xeec14c824903de 0xaec35885a31432 0x122448c80051102 0xdac492892302e2) (w 0xd0c36787d88493 0x1c1427383cf043e 0x215c282850b0d8e 0x26ec08e85b90b7a))) (q (q (w 0x281c01d84231302 0x24742bf84730b42 0x5c408c88e91102 0x2494330862d0c42) (w 0x1754244891906d6 0x1448d82491242 0x90c32a89230486 0x11e4490403b9246)) (q (w 0xe3c6088219041e 0x83c1808924841f 0x20e43fb88571566 0x6340e381cf037a) (w 0x246449181710076 0xc24083403b8912 0x23920b8c03b114e 0x16042ea8479053e))))) (q (q (q (q (w 0x24840b88af8841f 0x229c2448919041e 0x248c002891b0076 0x1fdc0e78afa82e3) (w 0x143401d838f02e2 0x5c649284891232 0xf8c056815b09a9 0x1b7c4d489630f36)) (q (w 0x1de42ec85d714f2 0x309456280590f06 0xa7c23c85810a62 0x73c5f387f682b7) (w 0x26c40ba8ab3031a 0x24640b889610fbe 0x5c601d8afb0912 0x2354107c03b0dc9))) (q (q (w 0x5c60b88857037a 0x90e1b280ef05c9 0xdec13f888f04a5 0x41c11180b10776) (w 0x22041fc86a70206 0x83c46a81710076 0x56c49041079246 0x229c002891b11d2)) (q (w 0x242408389250076 0x246405887f7034a 0x83c46a89230912 0x177c370885682b7) (w 0x122448c888102b6 0x1fdc083892502e2 0x83c46a89230162 0x8fc04b888a8163)))) (q (q (q (w 0x215c51084130886 0x94c32d81e9014a 0x220401c81fb03f2 0xbac0bd84891232) (w 0x11c169863905e6 0x198435889210162 0x249410788d51246 0xbac169833b020e)) (q (w 0x23540b880b1008e 0x2582058c923041e 0x1cac42b866114b6 0x56e1a189251102) (w 0x175433c897f0bfd 0x1fdc2c084790cc2 0xee41c489210526 0x1448d815b030e))) (q (q (w 0xec45384891232 0x41c492892302e2 0x2c417788810686 0xd220adc20f11aa) (w 0x2fac2fd8471052e 0x2084282899909e6 0x1f3c4b987a9115e 0x23a448e86790f8e)) (q (w 0x249433084891232 0x229c2c085d5020e 0x248c002891b0076 0x9bc0ad86b11242) (w 0x220405883430422 0x2c610788d51246 0x2c40adc03b145d 0xb4c47783ba8163)))))) (q (q (q (q (q (w 0x1ac417982d501ea 0xec4408921085e 0x248c10788d502e2 0xa4201dc0b11072) (w 0x215c5108503047e 0x94c23989bb023a 0x220401c81fb03f2 0x122448c80051236)) (q (w 0xb54169803b02e2 0x3bc175892305e6 0x2354058883901ea 0x56c0838925041e) (w 0x2c611582e48077 0x3fa083c3130075 0x41c46a803b0166 0x3fe18c89228167))) (q (q (w 0xdfa0adc1c30881 0xbaa0b8c68504a2 0x11a42fc41c397ca 0x1740898130841f) (w 0x92c138841a8493 0x1edc4b98a090baa 0x6fa128c7bf0f52 0x10cc1ec4271806e)) (q (w 0x6fa148c4ff005e 0x8400040c5818a 0xa5e55c82f08043 0x209214cc0cf05e1) (w 0xb5618684170992 0xb542658115077d 0x4561858523061a 0xb563eb80051389)))) (q (q (q (w 0x205a178c4cb0371 0x30ca06bc0d7082a 0x1d20ccc1150332 0x14ec16e407588ee) (w 0x244c18c83bf0b46 0x74c3fa87fb00ea 0x40418a806f0452 0x205c08a89090806)) (q (w 0x15ec21b40758332 0xb762c7806f03a7 0x1d426483191229 0xb9203ac199102e) (w 0x8ac180c3350446 0xdae0f882ea8693 0x1ab4114853b0875 0x248a08acc33022a))) (q (q (w 0x8a608a88d50626 0xd408a831311a5 0x6ee0dd816c87b3 0x25b21f9cb470001) (w 0x175450489730836 0x100e331867887f3 0x165410a80af0891 0xda62ca8369015f)) (q (w 0x5ca20ac1a50555 0x258c4ac42918522 0x1dcc4e444179352 0x1f520d9c1b30652) (w 0x194401d8819022a 0xca6328803b09a6 0x70646e81c10771 0x1a6a0edc1db178d))))) (q (q (q (q (w 0xec05a441b93a2 0x14540448178816b 0x5e619482288113 0x1ba114cbfb125d) (w 0xdac5fd44318476 0xbaa219c0f10446 0x8ea21bc0f103f6 0x15ec0fd8067054a)) (q (w 0x8442438b3900de 0x10cc06484370686 0x3405984cd125e 0x1ba219c0b30996) (w 0x160c2c7878b063a 0x1ba18ec3fd0af6 0xe7a1d0c58f0742 0x240c172443b8d56))) (q (q (w 0x3d41754441869e 0x10ec22080c88887 0x3a41d0822b110a 0x3a411583010d6e) (w 0x3a41fa813b0ca2 0x2cc21984cb0f62 0xc0406483a11206 0x132c3d880e90456)) (q (w 0x278209dc0b30866 0x57c0398071059e 0x1f1c37a86f30112 0x19841c786790fa6) (w 0x8440a4826f09b6 0x24a4442834305da 0xb92039c18d0266 0x73c3fc8073069e)))) (q (q (q (w 0x27fc0de899b1286 0xc04064813b0732 0x3a4115800307ea 0x2cc21984cb0f62) (w 0x1cc266892e80e7 0x2fea039c0b30996 0x7403740898416 0x4ce2c1858f124e)) (q (w 0xbac09dc1f317f5 0x88c59c80c88293 0x160c0a4815f8686 0xb3e266892f124e) (w 0xc06312863905c9 0xfb42bc828f013d 0x57c1808089009e 0x842027c1cf037a))) (q (q (w 0x4cc496806f0dfa 0xfbc02785890b1e 0x4ac09782cf0c9e 0x133449781130026) (w 0x322027c0b300e6 0x24bc1a18223090e 0x1845fd408980de 0x8a204fc92f0262)) (q (w 0x217200ec4cd003a 0xba4106808900c2 0x4c04f801d0422 0x1b9a044c113099a) (w 0xc5c037809f842a 0x249c2c1815f0766 0x133449780130112 0x3240fb892c8113))))))) (q (q (q (q (q (q (w 0x140c32b89530b66 0x18ec0ff804d098e 0x7ac1d4840f087e 0x28244b9821504a6) (w 0x184329834f0f6e 0x24bc1c081130026 0x13344978bfb099a 0x57c00e892682bf)) (q (w 0x133449781330112 0x4ce0f9806e803b 0x9fc09d873f17f5 0x13344978089003a) (w 0x760598073009e 0x121c2bd8afd00dd 0xe9406482851672 0x741a182230422))) (q (q (w 0x1334497804f0112 0x132c03980130166 0x145c444401d8166 0x1ce0778442809f) (w 0x226074822b05c5 0x2340b683ab0311 0x57e0de82c28277 0x2182106c6ab0589)) (q (w 0xe2114c84103d2 0x73c09d427f8492 0xa1607483488277 0x2c2416c85490d21) (w 0x12e426082d3067e 0x4ec1d588dd0302 0x44c19a816d011a 0xa14111843707fa)))) (q (q (q (w 0xa3e49e81cf041a 0x5b41cb808f0181 0x23e0e7800900ba 0x1dec50181d30ca5) (w 0x22820b6c8950a62 0x5b41778501015e 0x27f20b6c895000e 0x2fec0f98bfb0b3e)) (q (w 0x212418e817683a7 0x18400182750eea 0x745fd81d300ce 0x3bc20f41778192) (w 0x7b2041c1190106 0x9d400d87b5063a 0x18400e81770106 0x2fec0e9806900ce))) (q (q (w 0x20c49e820c8107 0x1fca041c1d3025e 0x88c1b583fd0226 0x73c0b6412f850a) (w 0x26340b64177831a 0x854047416d81de 0x88c0b682b90766 0x3c41fe80ef0a46)) (q (w 0x102c136408f850a 0x7ac2e5816d843a 0x88c19a8007053a 0x244c5b38a6483a7) (w 0x23c04f81d28587 0x23e0038177025e 0xeea04fc007013d 0x228459c412f82ee))))) (q (q (q (q (w 0x4bc1a182ef015e 0x148c35b8007013e 0x20c04780c90ca2 0x20e00e80b317f6) (w 0x6f427387610421 0x198421f81e910c6 0x133435b85ad1086 0x19cc13a81f300e6)) (q (w 0x7404180070a46 0x64c0ce408f8166 0x1cc42181d310c6 0x8540f989390dce) (w 0x2524239800703ca 0x20c04780c9099a 0x1112047c0b3003a 0x16b411d409f8c9a))) (q (q (w 0x27c13a81f30b3e 0x20c059808f0576 0x27e0f48862811f 0x6f432f812f9086) (w 0x32c1068b65144a 0x5de44b83990d46 0x2cfc4d480d30091 0x29dc30a87790bb6)) (q (w 0x64c0f4835b0aba 0xe3c239850d1282 0xcbc2538bec8093 0x18ec1698041098e) (w 0x90c13f813103f2 0x210c07780730872 0xdc1a785230092 0x10dc14289f30226)))) (q (q (q (w 0x218c48a81771292 0x71c02488428083 0x27cc01b88630082 0x5dc4a48437050a) (w 0x1c425e4041922a 0x30642a180ad0bba 0x11cc14f81a500b2 0x23419981688093)) (q (w 0x92402e83e1051e 0x1ea416080491002 0x1ddc3be86df12e6 0x2ddc29384230f06) (w 0x225c29185030a3a 0x210c23981bd0ce6 0x17609d83e08093 0xf9c055808b0e71))) (q (q (w 0x176c2ea85dd0dbe 0x14c46128a790f06 0x200414f81a500b2 0x148c421804900ba) (w 0x5d40898037112e 0x20c059894908e6 0x2e7c3f64049803a 0xf40c4851d16ee)) (q (w 0x8fc0af839f02fe 0x6f402a804901de 0x27cc08981770082 0x23c037801d050a) (w 0x2cc21b834f112e 0xb4c19e40418106 0x1cc20883bb076e 0xf3c2d24049838e)))))) (q (q (q (q (q (w 0x33c0fc81a5137a 0xf8411f872b1002 0x7a405488630b72 0xedc02a829308e6) (w 0x24541a788970776 0x12442189490cc2 0x218c061880080bb 0x1740c681bd039e)) (q (w 0x32429189490d6e 0x19840de809e80bb 0x1cc3e5809e80e7 0x198444b80491086) (w 0x22e07480b080e7 0x8fc40086e110c5 0x5b2054c8970492 0x218c39581f90b8e))) (q (q (w 0x2a4077884303d2 0x225c03983ad0756 0xd3c04589f30cc2 0x1c0c3c14073886e) (w 0x14c40f385870402 0x11d40d282d91272 0x2004169827d00b2 0xafc47786050c0e)) (q (w 0x225c1a783b30526 0x3bc421812b076e 0x71c097405980e6 0xb4c47783b30b62) (w 0x174039805905ca 0x2cc02080c90cc2 0x225c047806f003a 0x862020c083069e)))) (q (q (q (w 0x73c431880108ea 0x183202cc18d037a 0x26cc31e85d30a8e 0x140c26084850b8a) (w 0x237435b8189010a 0x19c403683e10126 0xfd40a382e30262 0x27cc074822b093e)) (q (w 0x32410882ed069e 0xbbc44b872b0446 0x60428d814a80bb 0x17400880970312) (w 0x214c3e3872b12e6 0x148c0f4867910c6 0x198410882ed05de 0x32407a884300b2))) (q (q (w 0x16644b83430446 0x20040d2847514bd 0x198404f815f00c6 0x324421805901e2) (w 0x1041a1822301ea 0x20c047801d0166 0x43408989f2803b 0x2cc266801c8083)) (q (w 0x1661fc87a2803b 0x26d451f83f717e1 0x16c3e387cd12ba 0x198428384930cf2) (w 0x25341a1801d122a 0x2e3400e405d8446 0x1b637d801c80c7 0x1ce311863505c9))))) (q (q (q (q (w 0x4140c984731439 0x53c18f8837071e 0x20e00e84ab0672 0x20a042c7511215) (w 0x20e064801d0002 0x22e49686610451 0x216a047c95510c5 0x23e0478005165e)) (q (w 0x23c3ef89b10b6d 0x23e00e85070ea2 0x142898287124d 0x74047892f10b2) (w 0x20e0a480830116 0x104c0a6832105cd 0xb4c21b865b014a 0x1adc179804702f6))) (q (q (w 0x20c02481c70602 0x23c35384d0811f 0x7425580830092 0xb744b588548093) (w 0x47c48a4083844a 0x742558083011f 0x107406484cf0107 0x1240e882eb03be)) (q (w 0x32402380828093 0x74417581df083a 0x1b9c11585208107 0x111c395829d07fa) (w 0x77c03981eb06d6 0x18a039c04905d6 0x11e03980471866 0x24b2039c0731865)))) (q (q (q (w 0x9c052409f87e6 0x43c098803d047e 0x1a9c32d843707fa 0x8ac19d807300c6) (w 0x6f4023862905a6 0xc0400e84ab0092 0x18a013c2eb03be 0x11e013840504c2)) (q (w 0x7442c8b551215 0xcec16980828093 0x11c0e886b502b6 0x9e17581df004e) (w 0x11e2558225023d 0x2154489858912d5 0x2ce2031c047122a 0x1ce48a89130b12))) (q (q (w 0x8c2bf80af1271 0x1cc11289411292 0x7435a86b3000e 0x88c06482ef0686) (w 0x251a039cc33004e 0xbb41778047112e 0x18a041c01d044a 0x1b9c41f876108a2)) (q (w 0x74041887d0422 0x88c06482ed05de 0x1cc26781d1004e 0x6443fc40639866) (w 0x1ce4c688591076 0x19842838a5d05ad 0xd0c00e88370fea 0x242c11180c901ea)))))))) (q (q (q (q (q (q (q (w 0x2a62c580bc8107 0x24bc0028585124d 0xa4c373806f0152 0x216448f872b0772) (w 0x464001892915da 0xbb41778343003a 0x18c04185f3000e 0x2d1c01382230192)) (q (w 0x88c064801d0106 0x3032041c02700c6 0x2162054c4ab1566 0x66a055c0a915da) (w 0x2b641b83db0326 0xf841c483810155 0x17cc0038083039e 0x88c0648343003a))) (q (q (w 0x2b2003c063004e 0xe2448583810956 0x3d400e887d07c2 0x18c01382230192) (w 0x2162041c1cf0146 0xee41c080a916aa 0x3d41a1808b057e 0x18c01382230192)) (q (w 0x7404181cf000e 0x20c08d83e08107 0x17602e892e8107 0x27a045c58f0179) (w 0x14027872b030e 0x1bc181835e813f 0x17405e808b0af6 0xbbc00e8119013e)))) (q (q (q (w 0x1c031802705da 0xab4489408b837a 0x21f4108872b0772 0x9c17781bd0116) (w 0xd0c1b74007800e 0x12400e82230192 0x1c03982230192 0x9c07a80630106)) (q (w 0x3241a180aa800f 0x7442c838f0446 0x7a2024c063004e 0x2d1c41b88550cc2) (w 0x9c11180c901ea 0x2e32024c01d0092 0x1ce00e865100c6 0x2d1c5b387ab04e5))) (q (q (w 0x1ac4002801d08de 0x88c064806f000e 0x9c031807300ba 0xff40f8823a8107) (w 0x16a045c10b0252 0x196c045884b112a 0x1743588083088e 0x74330850700e6)) (q (w 0x18c11180c90686 0x1240138007075e 0x1bc0e287c68093 0xf7c48580230cf2) (w 0x24b42ea86610afe 0x7400286b1124e 0x1c11180c90686 0x18c01380491252))))) (q (q (q (q (w 0x74255806309a2 0x12b417e8390800f 0x28244b98af1043e 0x8e2ea857d0cc2) (w 0x8e01187b70ca5 0x740cc80c90afa 0x41428987c4804f 0x9c489815b10aa)) (q (w 0x7411281190a2e 0x1260ad8046804f 0x7426789151292 0x17601381190a2e) (w 0x2db42878511003d 0x245424985d5050e 0x1c01383bf0192 0x133c02e801d0956))) (q (q (w 0x272c3788776804f 0xed442a87f50702 0x83406581bd039e 0x54406482230d56) (w 0x160c3a885071226 0x145c0018399122a 0x242c48789ef0232 0x17600e8027000e)) (q (w 0x46428b812b0419 0xe045384063800e 0xf6c0de81a5030e 0x32433081e910aa) (w 0x141c48986b100c6 0x27bc08c85170ea2 0x17400e80271216 0x9dc06d405d800e)))) (q (q (q (w 0x16ec5028a0912e6 0xd641a587550a1e 0xf7c143857f0dae 0x24a441d8adf12de) (w 0x4249866105ea 0x1c07780cf0006 0x18e00e805d004e 0x266c0c383790e55)) (q (w 0x25744a7851310b2 0x1d74496896f0eaa 0x46428b8007019e 0xf7c013805d0926) (w 0x24b2039c01d00c6 0xf7c03986b10eba 0x9c00380cf00c6 0x1d72031c01d00ba))) (q (q (w 0x17400380cf07be 0x7244974073803a 0x9c02e806300e6 0x7cc4fe4027803a) (w 0xf14450405d80c2 0x163c18e806f00ba 0x15ec00380e901e2 0x18e030806e80bb)) (q (w 0x1562bd83c500a9 0x15444b80490039 0x3c402e80271272 0x16a43ae4049800e) (w 0x26a43bc8049125e 0x1c067805d12de 0xcac00f4049803a 0x38c36b80bf0a1e)))))) (q (q (q (q (q (w 0x25cc4ae8493170a 0x25bc4fb87d10eaa 0x252402ac0010cc2 0x12ac001811f02b6) (w 0x3bc4218897019e 0x2f4036892f000e 0xda2024c01d0092 0x21f45c68c3300c2)) (q (w 0xfec013890d003a 0x24da024c0070092 0xbe442d815b00aa 0x257408c804f0006) (w 0x2434067896f0eaa 0x3bc0248005107a 0x1e00e8027000e 0x11640648b471219))) (q (q (w 0x249c00e86510956 0x1240028027000e 0x157c2ad8982800f 0x1b0c5ba87930fbe) (w 0x139400ec7630ece 0x124c17c8513071e 0x24b2013c3df059a 0x75400580fd0afe)) (q (w 0x2b444948005124e 0x133c493802710b2 0x1c08c8005009e 0x1c217866107e6) (w 0x9e266803a8017 0x9a005c6510016 0x2e328800b0002 0xea013c4cd0569)))) (q (q (q (w 0x194413984cd0ea2 0x9c03a890b0093 0x1b4448940558016 0x9e005802700aa) (w 0x2c32884570075 0x6f439583b880ab 0x17608c8005009e 0x215408283c9165d)) (q (w 0x1bc52a82bb00ba 0x133c48585070612 0xf7c13086410c5a 0x1c48986b100aa) (w 0x2c3288273004e 0xec2678084804f 0x19440058273099a 0x8dc037400b804e))) (q (q (w 0x1a2c33688ee804f 0xadc13640558c22 0x286c01b828c80bb 0x1f7c42189a91362) (w 0xe3c4b08c110fb2 0x33c286800b1282 0x68452f4061800e 0x1ce2dd8bea80db)) (q (w 0x1d62bf85891271 0x204c42c81951035 0x2162498bb08107 0x242c19c89190192) (w 0x1f8c0d687f88117 0x6a40d7881a813f 0xc8c18187808147 0x27cc1e380a9844e))))) (q (q (q (q (w 0x132c40540ab8992 0xff446883c70156 0x1bc192804e8157 0x190409383d6815b) (w 0x89444b83fd0b3a 0xf1c05587890eea 0x93c2cc83028157 0x48403740af809e)) (q (w 0x2f618888708163 0x163c03780a9015d 0x2a62bd83c707fa 0x161c03783030179) (w 0x225c002804f0f16 0x2a62bd83c70152 0x2aa406780dd05c5 0x78c0028641009e))) (q (q (w 0x1e143ba8661078e 0xff41e68b8f06ce 0xa6205fc3fd0b3a 0x26a436784a90686) (w 0x37421e804e8187 0x105c06184a90b72 0x78c32987b91352 0xef425880ac809f)) (q (w 0x2e3c1e683fd1136 0x2b605f89f3078e 0x202c0e3802f0521 0x33c06e87810036) (w 0x12a41a1834d06ae 0xd3c3dc89a90d9e 0x2b4339804f0ca6 0x2e3c1e783fd0eea)))) (q (q (q (w 0x2fc4f980a90156 0x2f4127401b878e 0x14c2d18302809f 0x2c05780b080a7) (w 0x2a61fe8119000e 0x1ba055c29b1279 0x2a43cf80ab00a6 0x5c3c2804f07fa)) (q (w 0x14e051809e809f 0x114a04fc39d0001 0xd3c22f40a38c8a 0x2ae0db82a28153) (w 0x2452056c28b0181 0x1a1c0b840af96da 0x2f604c83ea8163 0x9e205fc25704f5))) (q (q (w 0x168c03740c18786 0x326157806e8187 0x1ba069c2b300dd 0xa9403740db83d6) (w 0x38e15c806e81bb 0x1ba07ec2bb00dd 0x167c03741058b42 0x4362ca806e8217)) (q (w 0x1ba087c59900dd 0xaa4037411b857a 0x486153806e823f 0x1ba034c06900dd) (w 0x194037406780ce 0x17e02f806e80cb 0x1ba093c1f100dd 0x824037412b840e))))))) (q (q (q (q (q (q (w 0x4ee105806e825f 0x1ba0a3c1ef00dd 0x8b4037414983ea 0x536110806e8297) (w 0x1ba0a7c23300dd 0x8e403741518462 0x1be11a806e82d3 0x154a0b6c00711f5)) (q (w 0x5b20b8c34f0266 0x42c0b8416d861a 0x1e241ef809e82eb 0x133c3d88775099a) (w 0x1400587810f16 0x108404fc16d13e6 0x5d404f84ea82db 0x5b41e6801b07fa))) (q (q (w 0x27e085860c8037 0x1440e800b11b1 0x34c08f825282ef 0x5fe35189d482f7) (w 0x3f435a810b0c21 0x20043158aba8303 0x64623b8800830f 0x60624085c50301)) (q (w 0x2f3a0cac5d7041d 0xf405b41998242 0x50c066403d8176 0x33608d8430816f) (w 0xbaa0a1c319125d 0x16d2078c0f1024e 0x22c41d41278016 0x9a045c0cf01de)))) (q (q (q (w 0x10c20cdc43104d2 0x2920d4c0c301a6 0x4142a78171086a 0x91431486390596) (w 0x4603181a90022 0x10c412f830705b1 0x18c00881050c82 0x2c46b80050426)) (q (w 0x4612084ab0672 0x29606180d3029d 0xfc43e3837d1075 0x294496830709f2) (w 0x249c4428011070e 0x90400588d7000a 0x4648580010cc2 0x6a052c57f1795))) (q (q (w 0xb4c11582530256 0x235c442808b05c6 0x12ac18382f30016 0x46008800b11ae) (w 0x6c0318105004d 0x49c00882f30112 0x4fc0a9801a8023 0x22e0c28189027a)) (q (w 0x44093c1270265 0x49c082819a8023 0x14008800900ce 0x4400581668023) (w 0xc3400388d68023 0x44093c92f0626 0x52c044801a8023 0x206a0a5c06300ce))))) (q (q (q (q (w 0x2f420a9c0110622 0x194066417180be 0x62607e8a24830b 0x13e0068013009d) (w 0xfc12980db0861 0x28c4ea40db8256 0x32c2c885c30636 0x43c0978ac08147)) (q (w 0x5400c801a8197 0x13d4277800f801e 0x6608a88d2802b 0x4cc058867d06cd) (w 0x13e339804f0216 0x2c608581330aa1 0xeea0d4c14702a1 0x36c0a741ad83a2))) (q (q (w 0x172c0a3854e81b7 0x19c0b641af8c8a 0x99c218416d80c6 0x17c0a841c584c6) (w 0x74e00889188393 0x36c21880670035 0x3bc1f8845b023e 0x4cc1a780890216)) (q (w 0x1ec048809a81df 0x26a01ec03d0172 0xf601e848308fa 0x153c1e78639052d) (w 0x2462dc834f0aa2 0x5c00680130035 0x26a44b18aaa801b 0x5e08f84308027)))) (q (q (q (w 0x136013804d0335 0x2242048c3430121 0x26e0e683b901ba 0x70a05cc1d31035) (w 0x153c2a9871f086a 0x15140868133069e 0x94c16982e28387 0x4cc1a780cb0e3e)) (q (w 0x43c006854504aa 0x75616982d8839b 0x43c08f812f02d1 0x2e742f48bc083bf) (w 0x1c7a0f1c9631352 0x3ac01c41e5843a 0x3ae169866e8073 0xff201cc0f50071))) (q (q (w 0x1ba032c05f00ca 0x622037c1330216 0x6f40fb41898d56 0x173c13641bd801a) (w 0x341b9829d00fe 0x5bc09e816c83d3 0x25e42ff416f82be 0x15420f5c3810d2e)) (q (w 0x171c0a3805d005e 0x94c09f81b2805f 0x1cac07180dd0272 0x15141b981af053a) (w 0x71c1d9405d801a 0x4fe23984268273 0x20720d7c3c111e1 0x170c04f41b38afe)))))) (q (q (q (q (q (w 0x1904082865c813f 0xf403b801a83df 0xf603281cb04ba 0xf405d807b001d) (w 0xf603281cb185a 0x10a03dc5d50835 0x17202bc40700ae 0x176086864f0222)) (q (w 0x7a406483ab0115 0x4440e380bd001e 0x20ba007c00d11fe 0x17240f480c901ba) (w 0x5c20e5c00d0c8a 0x12344e780ab02ca 0x2ddc3eb800f08aa 0xdcc322844d0396))) (q (q (w 0x3b447f8111038e 0xaa007c00d1436 0x9b2015c00d16fe 0x3412940ab828e) (w 0x72e006872a82e3 0xdd20f4c00d0e59 0x3410841f1801a 0x7d6006878c83e7)) (q (w 0x20fa0fbc00d0ff9 0x343c84207801a 0x82e006837e8413 0xa72106c00d105d) (w 0x341f8420f801a 0x6d600681b48423 0x11fa109c00d0529 0x340ad4215801a)))) (q (q (q (w 0x70600681c082b7 0x22a02ac00d00a9 0x34077408b801a 0x26e006809a81df) (w 0x36a0bdc00d02f5 0x3405140db801a 0x15444958430801b 0x30422e81d68147)) (q (w 0xb34170816104b2 0x30428580a683af 0x12540eb8353068e 0x26a44b984a50c2a) (w 0x1de43bb86d50de6 0x14c41e983d10f06 0x29e0708473137a 0x10c4060c10d0591))) (q (q (w 0xecc107814702a2 0x24c04a8af283af 0x6ec0eb82090726 0x218c03480e30222) (w 0x6340d281931002 0x6e44808941014e 0x245449789491086 0xee2049c30911c2)) (q (w 0xaac0c686b70182 0x5f40f381510862 0x6e403480e106ae 0x11cc20a880101c6) (w 0x6ec497894d1292 0x20040c980e310c6 0x6e448a84150556 0x2534421847311c2))))) (q (q (q (q (w 0xc244a4892f0126 0x422049c2f1060e 0x4d421480710c2a 0x5842548a85026e) (w 0x1bcc4d4897302ba 0x14a43c187790eee 0x14340c980e108ea 0x82401880ac80e3)) (q (w 0x8541dd813102a2 0x3f40e7806903c2 0x19ac21680548063 0x191408585c302fe) (w 0x15635188e10686 0x544104802d0db5 0x78410a83bb0082 0x3f40e780690062))) (q (q (w 0x200402a80708063 0x6f4431838f0062 0x238404989010d46 0xc60dc892f1086) (w 0xffc03484151001 0xf8c08585650862 0x2a140df86190406 0x79c4da839b0952)) (q (w 0x5f43e687790f1e 0x25341ab89050026 0x6e44a080fd0062 0x210c07088e10126) (w 0x24e448a8309125e 0x24c351800c8027 0x2ddc0c5400d91c2 0x2740b881450396)))) (q (q (q (w 0x1a40b685c70b8a 0x48c2a88037025e 0xf3c117814f0862 0xe6c0f38497092a) (w 0x3840be84a50952 0x25844318111122a 0x1f444b989b51362 0xd5c48287c70f9a)) (q (w 0x3f4087800d129a 0x24c42181b91282 0x4c184892f11c2 0x3618381b90996) (w 0x4f426380c7139d 0x972009c111093e 0x12340c181b502ca 0xc650d80bd0132))) (q (q (w 0x1474009816d02be 0x6e4088800d038e 0x83406e820e80ab 0x5bc00785c9028e) (w 0x6e40e38b9f0fae 0x191400688ff06e6 0x57c1c1816c801f 0x1c6318862f0222)) (q (w 0x154038812d0061 0x44400681c70a3a 0xb7a007c00f0372 0x72c1db40318a1a) (w 0x37406481f500ab 0x3c049c6b703d2 0x24bc239803110c6 0x71c49c89490baa))))))))) (q (q (q (q (q (q (q (q (w 0xc2447081b9001a 0x9c450d400f860e 0xba04ac941019e 0x19e41a1820f0216) (w 0x198407e89f70fa2 0x20844cf839a805f 0x11d44dc89528133 0x1a400988010a06)) (q (w 0x2540af807102da 0x198404c8915005e 0x6e40068189129a 0x11d402d402f9272) (w 0x1a400988010a06 0x2540af807102da 0xd0c33c87cd136a 0x71c01783810766))) (q (q (w 0x198404c891501fa 0x6e40068189129a 0x1dc02040139272 0x200403480bb0262) (w 0x1844dd846508ea 0x71c48a801310c6 0x340c4894d01fa 0xc1c18488e10372)) (q (w 0x6e4265892f001e 0x34470805d001f 0x23840e380930372 0x15c2009c1b9001a) (w 0x15140868553029a 0x4c42518645079e 0x26a44b9809512b6 0x1ddc2e985db129a)))) (q (q (q (w 0xe3c01889bb0ef2 0x4c431850d0a4e 0x2524239800f0c9e 0x245400688e1038e) (w 0x15e2009c92f0372 0x2af418281ff0a8a 0xc429385d30f06 0x218c28682cd071e)) (q (w 0x4c07d81110986 0x2524239800f0c9e 0x4e2009c1b9125e 0x4a017c08b0192) (w 0x4ec0b44013860e 0x2dda02dc12d1436 0x21ec0b5818300fe 0x18e406581f502e2))) (q (q (w 0x26ec431813d120e 0x127c05b880108ea 0x4c40b6806300d2 0x6244a681c70c9e) (w 0x43c47080fd00b6 0x1760dc800d001e 0xb423a85371001 0x77c21889bb03ea)) (q (w 0x444020812910c6 0x6244a6805b00ba 0x3447081c701fa 0xc1c00781b9021e) (w 0x2bda006c013125e 0xc24006400f97aa 0x7ba006c1b90996 0x2682009c64d0d4e))))) (q (q (q (q (w 0xf443be850b0a0a 0x21fc298802d83b6 0x20cc2398ad50baa 0x234c16388d911be) (w 0x4c46780df1022 0x19cc00284ab01ae 0x6dc06480548027 0x1754018404183d2)) (q (w 0x11cc185881d100e 0xdcc353804114c2 0x169c0098341000a 0x4e00683070992) (w 0x29202ac30b102d 0x1c1406283e30406 0x14145d785bd003e 0x4740398beb0132))) (q (q (w 0x6cc41385d50cc2 0x6bc185881f103a 0x2984002805508e6 0x13242d38013001a) (w 0xb44de4013801a 0x4a016c4730a62 0x4e00684cd0612 0x10c42a884fd1255)) (q (w 0x90406985c7028e 0x1934130834080ab 0x10c2009c00d0026 0x4a02dc14f0142) (w 0x3600684cd060e 0x4e02082130135 0x1761f285110e91 0xa4c150803d1001)))) (q (q (q (w 0x259457b403d9292 0x3740fa4061920a 0x2452020c1e90082 0x1a6006892307e6) (w 0x26ba038c1cb0115 0x2b7a03bc1a7049a 0x34491849306ae 0x238408a894d01c2)) (q (w 0x210c48a8069125e 0xeac0b280aa80ff 0x58c0c182130396 0x72c1d581a88117) (w 0x11404b81f5005e 0x43403d8938805f 0x119c0e284770af6 0x22c1c081cb0b72))) (q (q (w 0x286c092802f02c6 0x25dc49c402f81da 0x10c40a8810d03fe 0x1f4064802a808b) (w 0x38c06e83af02e6 0x3ec6148149008a 0x39c0b6802f0262 0x3449185350a72)) (q (w 0x6e4330801303a2 0x24bc4708115129a 0x2454249894900d2 0x23c03f800d1246) (w 0x42c051402b801a 0xd54132826b0302 0x6b408a8a670662 0x6e401586b501fa)))))) (q (q (q (q (q (w 0xbe4708069125e 0xbc02080471229 0x248c470802b0d6a 0xc1c034892f001a) (w 0xbe04681b48057 0x1a449780810055 0x1061ab8a5e8057 0x11642087511079)) (q (w 0x20e2023c30b0171 0x112030c92100c2 0x140068061033e 0x11cc02040618056) (w 0x249433089211072 0x18417b894a8083 0x10401580050a0e 0xc2c16d4061801a))) (q (q (w 0xac00683290ea2 0x34023406994c2 0x684020406980d2 0x182020c8391032) (w 0x1c3c362406180d2 0x10402280610342 0x1a40158005001a 0x1d32020c00d008e)) (q (w 0xac0058005060e 0xec008800d0076 0x2d2008c00d0082 0x2c46d4041801a) (w 0x2c4694045903e 0xc1c4194047902e 0xc2c01588050016 0x1a608a88de80c3)))) (q (q (q (w 0x56419480350031 0x660158523001a 0x28a201ac03b1031 0xac005881701ae) (w 0x641ab800d006a 0x1d5a00cc0110616 0x175450489730f5a 0xc2c598802a8077)) (q (w 0x208a008c0190022 0x4200cc8df0016 0x2492008c061060e 0xc2c02340618652) (w 0xc1c3a8817680f7 0xc2c05c80350056 0xc1c00c407d801a 0x66185807d0056))) (q (q (w 0x2e427800b100d 0x4a03dc07b0055 0x118c0058b310d66 0x4400c807b0082) (w 0x62008c30b0056 0x4618380110102 0x135c103824100b5 0x2dbc31983668027)) (q (w 0x106183807a8033 0xd203dc4cf102d 0x34185807d87e6 0x74526407f8082) (w 0xb34289838f05f2 0x81c33088070cce 0x104249800100aa 0x20741ef80c30d5e))))) (q (q (q (q (w 0x204407e8035000a 0x3403f80b9099e 0x46008830b0056 0x42009c0130ccd) (w 0x1fc05c8081060e 0x36186800d0616 0x462ed850b0d31 0xd841b881cb0381)) (q (w 0x45446a401d83ee 0xddc392402b924a 0x1062368a8d175a 0x284a015c02b1231) (w 0x41c015405581fa 0xc4c1f988d28057 0x1060d2804080ff 0x4fc1c3820100b1))) (q (q (w 0x22e00680ea80b3 0x24fc38580410085 0x25cc2ea82511332 0x1ea43e089b10f6e) (w 0x1ba020c4730f7e 0x3408f812b00be 0x1aa408580188087 0x1d3a00cc00d0266)) (q (w 0x81202fc00d06c6 0x103c1b6406f822a 0x2062046c00d0446 0x141460440938166) (w 0x20ac410821f0bf2 0x25600186610baa 0x25e1d782ed01b5 0x25a04dc11f01b5)))) (q (q (q (w 0x2445404097801a 0x1064232806a8123 0xf54074809f102e 0x47c06d814f0036) (w 0x82c1b180cf0066 0x2c410e838b079e 0x42c09985c306ce 0x140c54b4033801a)) (q (w 0xd0c38f8637098e 0x1da416982d905c6 0x10c4026811b02f6 0x7341a780630226) (w 0x3bc0858133084a 0x66a026c00d0cc2 0x134035c01b00ce 0xd3c0448425039a))) (q (q (w 0x136006810b0266 0x13404ec3131049 0x34049803304b6 0x82c0ea81708067) (w 0x10c4013837b0256 0x82a026c00d00c6 0x19c0788027025e 0x224026801b00d6)) (q (w 0x7fc1fc404d801a 0x14c4149877702a2 0xe1c23981a7184a 0x24e44a488430baa) (w 0x15ec086814b0626 0xd3c12d81a3009a 0xe6401986bb0266 0x28aa033c00d0a46))))))) (q (q (q (q (q (q (w 0x1ea4161800d0122 0x1ee43df89a912c6 0x297a048c8a10ca6 0x19842398351034e) (w 0x84404889491086 0x10c401382930256 0xd3c044806b00c6 0x3433981c30266)) (q (w 0xd1405f8a64804f 0x1f7428289630f52 0x17544b6800f0fb2 0x11cc5f585bb0132) (w 0x252449c83870cc2 0x9c2bd83131282 0xc03386730386 0x1eec04e800d0066))) (q (q (w 0x3343f8400f8732 0x20cc03581ed00c6 0x1c07780890e0e 0x4cc21281cd069e) (w 0x1022013c00d0216 0x10c40a78343007e 0x204439880fd1672 0x7341a7825b004e)) (q (w 0x340858133084a 0xd8c04d806a804f 0x204410e80890416 0x734013846106ce) (w 0x42c099834f084a 0x87a013c317001a 0x2364125804105a2 0x236c12d81c30cc2)))) (q (q (q (w 0x25cc3dc896308e6 0x194c3df87a90f6e 0xce00688df0b12 0x434419804111b1) (w 0x194c019804d0346 0xc1a781330b12 0x3400388df11b6 0x148c00386bb062e)) (q (w 0x9e006800f004e 0x9e013852309b1 0xce412800711c1 0x3e006800f004e) (w 0x87403180170415 0x42c304836700d6 0x34099834f0112 0x840d38a70802f))) (q (q (w 0x24540008507070e 0x1fa010c00f0626 0x205a013c00d000e 0xcc007802707e6) (w 0x2c62007c00d0042 0xbaa010c2eb043a 0xd3c07a802783ca 0xce006810b0266)) (q (w 0x86006834f0041 0x136201fc0d1037d 0x3e291800f0232 0x244c26680010165) (w 0x3412d86d11046 0x20da026c00f0083 0xf7c28380ef00ee 0x19441398047061e))))) (q (q (q (q (w 0xfcc00684cd0166 0x3c26680b3009a 0x10c1ca801a808f 0x46c0c2805b02aa) (w 0x1f444d889b70fc6 0x4cc01083431456 0x204402588070cc2 0xfcc01a864d0896)) (q (w 0x142ce8651102e 0xc3c0068673001e 0xd4326844b1022 0x3c2ce865107e6) (w 0x340268047102e 0xfcc26680348087 0x10c4118913008f 0x245a021c00f0ca2))) (q (q (w 0xd740ea404b8da2 0xa4054404d801a 0x36c218801b01e6 0xd3c1ca804d02f6) (w 0x238a014c00d0266 0x193422583110da2 0x1674025800100c2 0x12e0078043001a)) (q (w 0x34225864d09a5 0x11d408d87f0809b 0x2b540aa8a5f00b6 0x25cc4b0884f0052) (w 0x841a186790f8e 0x1409984d30cc2 0x167402688d30ce6 0x34291800f0232)))) (q (q (q (w 0x10c0258311062a 0x1a9c18a81ee8053 0x19344a5831111be 0x12e489800100c2) (w 0xe2c05482830709 0xd3c06780f905d6 0x10a030c00d1226 0xcdc0cc40678622)) (q (w 0x944308465112a 0xe2c5d58a5f0336 0xbbc0f980970762 0x84554834301ea) (w 0x10941e580610cc2 0x141a78133020a 0x10c02586730232 0xa403388df1226))) (q (q (w 0x10c18a800d001e 0xecc08b802e804b 0x7e40fd81cb0036 0x3407a834f0856) (w 0x6c32d80208037 0xfa41f986611242 0x1ffc420886101ea 0x6340d581a1032e)) (q (w 0x12c03388df004a 0x3c02180291226 0x12440b401b801a 0x9a010c00f0036) (w 0x26f2012c00d069e 0x15441c583cf019e 0x11cc01286830a9e 0xd3c099810503de)))))) (q (q (q (q (q (w 0x401a864d04b6 0x6c187800d0ca2 0x7ba013c00f0042 0xfcc01a864d061e) (w 0x17cc32885230d72 0x8401386730732 0x92013c00f0036 0x960068133020a)) (q (w 0x840078651008d 0xe5403284308053 0x940f884d30242 0x1640068133020a) (w 0x6cc041823d00a6 0x148c0138029103a 0x6c2f9800f000a 0x744b88c24804f))) (q (q (w 0x17540ce81ef0016 0x6cc2f9825b0d4e 0x5dc4088473000a 0x9200ec00d0c9a) (w 0x3dc04a402f9736 0x1ddc4b9877d0f52 0x5dc00281b30a62 0x258c0178473008a)) (q (w 0x11cc00e85310ef2 0xc40e5800a803b 0x40c2ea83bb06f6 0x5dc12d86a70446) (w 0x270a018c00d1022 0x208428285bd0e0a 0x4740398beb12e6 0xbc3e386610baa)))) (q (q (q (w 0x6fa017c0050366 0x1c400f81f903ba 0x47404c85030a0a 0x3d423986610baa) (w 0x17cc01c80370012 0x26ec0058117001a 0xc402285f30072 0x5dc4088473031a)) (q (w 0x55c33c400b801a 0x1f641f18963037e 0x1c1400f89c3014a 0x2fac04c85050b7a) (w 0x19842ea811d00e6 0xbc100800b100a 0x11400e818d0062 0x5dc23980050366))) (q (q (w 0x84013802900fa 0x6c00786510006 0x1de200ec3110017 0x154454a83cf1146) (w 0x3d40368836803f 0x198401284730686 0x4cc082808d122e 0x864698315001a)) (q (w 0x3407a83650d71 0x1ae4341801e804f 0x17cc0138ad51066 0x15fc016401f8a46) (w 0x17541d380d90342 0x26c454a4029801a 0xb633086790fa2 0xb4292857f17d5))))) (q (q (q (q (w 0x2664008850509e6 0x19e43e38973115e 0x7cc13780290cc2 0xd0c01085d5003e) (w 0x4cc21281ef004a 0x1b2008c00d020a 0x11cc49d883d0cc2 0x4446c808d01ea)) (q (w 0x4cc08280250686 0x3c00d801d000a 0xc54006800b0006 0xc4c48a400b8016) (w 0x242c00388d300f6 0x3e006800b102e 0x6400a847b009d 0x2c00b881b0d52))) (q (q (w 0x341934011801a 0x5e00682e2802b 0xd3a00cc00d05d5 0x34169401b801a) (w 0x7e0068222803b 0x1092010c00d0439 0x3413e4029801a 0xbe00681d8805b)) (q (w 0x96a018c00d03f9 0x342254037801a 0x11600682548087 0x56a023c00d01e9) (w 0x340994049801a 0x1e00680068097 0x3ba027c00d0111 0x340ba4053801a)))) (q (q (q (w 0x18600681c280b3 0xe2032c00d0399 0xc4c034400d801a 0x104008892d1292) (w 0x1eea008c0370016 0x2c003802b099a 0x17f4008800f0002 0x24ba008c0110016)) (q (w 0xae46b84cd0626 0x39201cc0070172 0x132c049832d010a 0x5c0678039099e) (w 0x18c218817b003a 0x1c029804f00d6 0x12c2ac800b0036 0x132404e40178216))) (q (q (w 0x4400b800b1036 0x1cc459c401d801e 0x53c02d8aad0686 0x7440886b501fa) (w 0x12c2ac84c9104a 0x4400b881b0216 0x7ba00ec00b001e 0x209401cc6af0052)) (q (w 0x206c00e8819044a 0x2c025810b002e 0x59a008c011001e 0x20400380110016) (w 0x2c00885fd0022 0x133c18989488023 0x1c46f800b125a 0x49a008c0111046)))))))) (q (q (q (q (q (w 0x2c493881b000a 0x179c0b840178022 0x236200ec045005a 0x132400e89390626) (w 0x454354817900be 0x601b80010b86 0x76327808100c9 0x1c008831311b2)) (q (w 0x5c1128093002e 0x7449c402d801e 0xf3c15840418992 0x124c0298059065a) (w 0xd404084cf0a8a 0x24e400780010082 0xb400b84cf0022 0x1c01684cf11c2))) (q (q (w 0x7440c4001802e 0x20740028825044a 0x5c008800f0002 0x252418988de8003) (w 0x24dc4118005000e 0xc64000c0110002 0x1934021868c801f 0x3c497800b0b3a)) (q (w 0x46000800b125a 0x235a00bc00b02a5 0x4448c8017009a 0x24b4007892f0b3a) (w 0x4600081190016 0xb5200bc3110001 0x10f40b885c50116 0x114091864f0196)))) (q (q (q (w 0x12c00d89390a8a 0x42c0258038803b 0x16c144814e805b 0x1d8201ac0fd00aa) (w 0x53c02d80350a7e 0x7435a80fd0ab2 0x12c085800f11c2 0xc5400884c9002e)) (q (w 0xc54016400f8002 0x63c375401d81ca 0x2264249886300a2 0x1240098431065a) (w 0x3f40198923122a 0x464025810b005a 0x7418a80138d6a 0x5c00783190ab2))) (q (q (w 0x39200ec0010022 0x192016c8d9000a 0x12c08580130052 0xc6400e802d062a) (w 0x40088017001e 0x132418c8948801f 0x4e00780110002 0x7bc02581050051)) (q (w 0x252446f86b3062a 0x24841888913044a 0x4008800f0026 0x2c003802a8003) (w 0xc44003c00b1036 0x7c0128142801f 0x1c005800f11ae 0x1c0058931062a))))) (q (q (q (q (w 0x4618c8006801f 0x18640ff89dd0f8d 0xebc588814f0cf2 0x1ae42ea857f1076) (w 0x19744938343004e 0x143268025020a 0x6c0258011125e 0x242c33980070be6)) (q (w 0x400786610016 0x134a003c007062a 0x1e003800b03a6 0xdc08a84cb0e81) (w 0x132c412400f800e 0x1c00784c90023 0x4e2658006801f 0xecc0f580e30435))) (q (q (w 0xe3c48f8b390686 0x25cc3d4821f0702 0x244440887b70f7e 0x20742ea83130ca6) (w 0x17cc00588a10026 0x13240088001001e 0x3c3398061000e 0xc64007c0010be6)) (q (w 0x4e037894c8023 0x100c0f183430041 0x3a00bc9630036 0x1c26480110026) (w 0x10042a085e88027 0x11a41ee874b032a 0x1f6c10b8a4b0036 0x1c200ec7dd0f52)))) (q (q (q (w 0xecc00481170192 0x262f98047001a 0xecc0f580e30321 0x1ea43e886790686) (w 0xe04330875b13ee 0x2a643d18056803f 0xf743a587951412 0x18641e8808708d2)) (q (w 0x226400f84a50952 0x140c43189970012 0x22bc1c0838f071a 0x2c00189990d36) (w 0x19842ea89410956 0x1d4009831111c2 0x24e408c89150002 0x4400384c9001e))) (q (w 0x35401f840c8013 0x258c00b82170502 0x1f643ed801d1352 0x175403a80130012) (w 0x4448a89411272 0x132402580010006 0x4c00f000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,112),(1,67),(2,2040039),(3,224),(4,15436800040),(5,97),(6,1080970023978188913),(9,14429421608),(10,1405189058732556312),(12,12617810068),(13,245),(17,4612231016111686869079),(20,16577790116),(23,16845668500),(24,14161313940),(29,15237573616966898081879),(30,41210936204776178389445117869082157096),(37,1351720),(39,134151425695891),(46,4501514517373711433807),(48,138554573119528),(58,136354877808745),(60,4169428079254438199318),(64,1843241),(71,136353804435576),(73,14362001432),(82,4612194981814827728934),(87,1531360222748016722),(113,106114751537192),(114,1117016417008877632),(127,136353803845657),(130,16712015912),(160,9224385467181551575197),(195,812163624485228354655679463449),(228,6494001601653591040040),(247,140754200477736),(271,1720443784716410942),(274,123703179010133),(291,210014909087809),(320,14021056788619625930829),(323,62129319952471),(346,16913186940),(406,1117016417008582684),(446,1711436586065338397),(479,139104865665144),(492,139103321399383),(518,15053020595190753755202),(561,5839167519),(865,3514711),(891,3350817),(900,14610298737421724516418),(913,3252537),(1002,117660629778457),(1091,1540287703248683030),(1314,3449175),(1343,1531271707766267929),(1395,12885590041),(1521,13577312605488242237457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2590623 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x24009867300c1 0x1c04080010be6 0x3e07f80928013 0x2432008c3d9077d) (w 0x4e03a89150046 0x5041a1803d0745 0xbc00c832d0362 0xe1c1be8be30062)) (q (w 0x209400a804f015e 0x118c025800b0036 0x1e8c39785d5011e 0x103437b87090e46) (w 0xec3e387550502 0xc143850f00ea 0x24e4330849300ba 0x18400982251282))) (q (q (w 0x400882b50be6 0x1c0048081001e 0x340ff81c88007 0x39403c80e3065a) (w 0xc44080818714fe 0xec39d87550006 0x4c112893907be 0x4415a806100ea)) (q (w 0x2400085f3001e 0xe00380810096 0x24a005cae7102d 0x2914443400d8faa) (w 0x91c05287db05fe 0x20442ea83df070e 0x87a007c661103a 0x221c17d86c30fbe)))) (q (q (w 0xc4408088d900f2 0x2c0068493001e 0x7bc35286b3056a 0x140828029099e) (w 0x24040804b0006 0x1000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2590623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z945 27),(R (R u36 Z1839 36) u44 44),(R Z2885 u64 64)⟩,⟨⟨(R Z295 u69 69),Z3998,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1158 85),Z2051,Z3188⟩,⟨⟨(R u27 Z522 27),Z4097,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1353 27),(R Z2381 u106 106),Z3514⟩,⟨Z771,Z1553,Z2654,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121)⟩,⟨⟨(R Z352 u69 69),Z4020,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1202,(R Z2112 u106 106),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u28 Z582 28),Z4129,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u28 Z1410 28),(R Z2432 u127 127),Z3579⟩,⟨Z790,(R u28 Z1618 28),(R u114 Z2688 114),Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,(R u108 Z2202 108),Z3319⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,Z1496,Z2488,Z3656⟩,⟨Z811,(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50),Z3863⟩⟩,⟨⟨⟨Z175,Z3977,Z175,Z175⟩,(R u85 Z1105 85),(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,(R Z1313 u58 58),(R u101 Z2304 101),Z3412⟩,⟨(R Z697 u46 46),Z1530,(R Z2615 u59 59),Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),(R u63 Z2824 63),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R (R u36 Z1844 36) u44 44),Z2906⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,(R u85 Z1168 85),(R Z2058 u100 100),Z3205⟩,⟨⟨Z534,(R Z4114 u106 106),Z534,Z534⟩,(R u28 (R u27 Z1396 27) 28),Z2389,Z3521⟩,⟨Z775,(R u63 Z1563 63),(R u36 Z2664 36),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u37 Z1912 37),(R u121 Z2934 121)⟩,⟨⟨Z376,Z4025,Z376,Z376⟩,Z1215,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3304⟩,⟨⟨(R u108 Z600 108),Z4135,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1447,(R (R Z2457 u44 44) u46 46),Z3603⟩,⟨Z794,Z1640,(R u37 (R u21 Z2710 21) 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1233,(R u108 Z2255 108),Z3325⟩,⟨⟨(R Z668 u69 69),Z4162,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1507,(R u114 Z2574 114),Z3663⟩,⟨Z816,(R u101 (R u65 Z1698 65) 101),(R u114 Z2796 114),Z3874⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,(R u85 Z1110 85),(R u36 Z2017 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,Z1331,(R u101 Z2320 101),Z3432⟩,⟨Z715,Z1537,Z2630,Z3722⟩,⟨(R Z906 u50 50),Z1808,Z2842,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z984 u91 91),(R u101 Z1890 101),Z2911⟩,⟨⟨Z333,Z4009,Z333,Z333⟩,Z1180,Z2064,Z3209⟩,⟨⟨Z545,(R Z4119 u106 106),Z545,Z545⟩,(R u28 (R u27 Z1400 27) 28),(R u63 Z2399 63),Z3546⟩,⟨Z779,Z1582,(R u114 Z2674 114),Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),(R u101 Z1935 101),(R u121 Z2938 121)⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,Z1220,(R (R Z2191 u44 44) u59 59),Z3308⟩,⟨⟨(R Z612 u92 92),Z4139,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1475 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3615⟩,⟨Z799,Z1648,(R u101 (R u85 Z2736 85) 101),Z3835⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z3052⟩,⟨⟨Z463,Z4066,Z463,Z463⟩,(R u57 (R u27 Z1251 27) 57),(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3333⟩,⟨Z674,Z1516,(R u114 Z2590 114),Z3670⟩,⟨Z822,(R u36 Z1723 36),Z2803,Z3878⟩⟩,⟨⟨⟨Z261,Z3988,Z261,Z261⟩,(R u21 Z1130 21),Z2025,(R Z3155 u127 127)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R Z1338 u92 92),Z2359,Z3447⟩,⟨Z721,Z1541,Z2642,Z3739⟩,⟨Z923,(R Z1812 u100 100),(R Z2858 u127 127),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1006 28),(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,Z1197,(R u57 Z2076 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,(R u28 (R u27 Z1404 27) 28),Z2412,Z3570⟩,⟨Z785,Z1606,Z2680,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1040 u92 92),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,Z1225,(R u108 Z2197 108),(R Z3314 u127 127)⟩,⟨⟨(R Z639 u5 5),Z4151,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1487 85),(R u108 Z2473 108),Z3651⟩,⟨Z807,(R Z1657 u92 92),Z2753,Z3859⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3972,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1082 21),(R u101 Z1996 101),(R u108 Z3090 108)⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,(R Z1282 u91 91),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3372⟩,⟨Z685,Z1520,Z2594,Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2813,Z3882⟩⟩,⟨⟨⟨Z287,Z3992,Z287,Z287⟩,(R u21 Z1142 21),Z2031,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z510 u106 106),Z4093,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u28 (R u27 Z1343 27) 28),Z2375,Z3491⟩,⟨Z748,Z1545,Z2646,Z3759⟩,⟨(R u114 Z927 114),(R u36 Z1821 36),(R Z2880 u64 64),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z956 27),(R (R u36 Z1840 36) u44 44),Z2889⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),Z2052,Z3199⟩,⟨⟨(R u27 Z528 27),Z4098,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u27 Z1358 27),Z2382,Z3515⟩,⟨Z772,(R u63 Z1557 63),(R u36 Z2655 36),Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3936,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,Z1905,(R u121 Z2931 121)⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,Z1203,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3301⟩,⟨⟨(R Z587 u44 44),Z4130,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u28 Z1413 28),Z2435,Z3583⟩,⟨Z791,(R Z1630 u64 64),Z2691,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),(R u37 Z1969 37),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z437 65),Z4043,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,(R u108 Z2205 108),Z3320⟩,⟨⟨Z650,Z4157,Z650,Z650⟩,Z1500,(R Z2511 u50 50),Z3658⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),(R u114 Z2790 114),Z3866⟩⟩,⟨⟨⟨Z178,Z3978,Z178,Z178⟩,(R u85 Z1106 85),Z2009,(R u57 Z3111 57)⟩,⟨⟨Z479,Z4077,Z479,Z479⟩,Z1319,(R u101 Z2311 101),Z3415⟩,⟨Z698,Z1532,(R Z2616 u59 59),Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),Z2829,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u37 Z1873 37),Z2907⟩,⟨⟨(R Z326 u5 5),Z4006,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1169 85),(R Z2059 u100 100),Z3206⟩,⟨⟨Z539,(R Z4115 u106 106),Z539,Z539⟩,(R u28 (R u27 Z1397 27) 28),(R u63 Z2390 63),Z3524⟩,⟨Z776,(R u63 (R u27 Z1566 27) 63),Z2665,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3941,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨Z378,Z4027,Z378,Z378⟩,Z1216,Z2170,Z3305⟩,⟨⟨(R u108 Z604 108),Z4136,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3604⟩,⟨Z795,Z1641,(R u37 (R u21 Z2716 21) 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z450 65),Z4047,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R u108 Z2256 108),Z3327⟩,⟨⟨(R Z669 u69 69),Z4163,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1510,(R u114 Z2580 114),Z3665⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),(R u114 Z2797 114),Z3875⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3983,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1111 85),Z2019,(R u121 Z3137 121)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,(R Z1335 u92 92),(R u101 Z2322 101),Z3433⟩,⟨Z718,Z1538,Z2636,Z3724⟩,⟨Z920,Z1809,Z2851,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z988 u91 91),(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,Z1182,(R u57 Z2067 57),Z3210⟩,⟨⟨Z547,(R Z4120 u106 106),Z547,Z547⟩,(R u28 (R u27 Z1401 27) 28),(R u63 Z2401 63),Z3563⟩,⟨Z781,Z1587,(R u114 Z2675 114),Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,Z1221,(R (R Z2193 u44 44) u59 59),Z3309⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R u85 Z1481 85),(R u108 Z2462 108),Z3619⟩,⟨Z804,(R Z1653 u92 92),(R u101 (R u85 Z2742 85) 101),Z3840⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3968,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z466,(R Z4068 u106 106),Z466,Z466⟩,(R u121 Z1268 121),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3337⟩,⟨Z677,Z1517,(R u114 Z2591 114),Z3680⟩,⟨Z823,(R u36 Z1727 36),Z2806,Z3879⟩⟩,⟨⟨⟨Z262,Z3989,Z262,Z262⟩,(R u21 Z1131 21),(R u36 Z2028 36),Z3158⟩,⟨⟨Z502,Z4090,Z502,Z502⟩,Z1339,Z2365,Z3458⟩,⟨Z723,Z1542,Z2643,Z3752⟩,⟨(R u114 Z924 114),(R Z1813 u100 100),Z2859,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z1007 28),(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z346,Z4014,Z346,Z346⟩,Z1199,(R u57 Z2080 57),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z576,Z4126,Z576,Z576⟩,(R u28 Z1406 28),Z2421,Z3572⟩,⟨Z786,(R u28 Z1607 28),Z2682,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u92 92),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,Z1226,(R u108 Z2198 108),(R Z3315 u127 127)⟩,⟨⟨(R Z644 u5 5),Z4152,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1488 85),(R u108 Z2474 108),Z3652⟩,⟨Z808,(R Z1658 u92 92),Z2767,Z3860⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3974,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u108 Z3095 108)⟩,⟨⟨Z474,Z4073,Z474,Z474⟩,Z1288,Z2276,Z3390⟩,⟨Z688,Z1521,Z2598,Z3712⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R u63 Z2814 63),Z3883⟩⟩,⟨⟨⟨Z288,(R Z3995 u106 106),Z288,Z288⟩,(R u21 Z1144 21),Z2045,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,(R u28 (R u27 Z1346 27) 28),(R Z2376 u106 106),Z3500⟩,⟨Z749,Z1546,Z2647,Z3760⟩,⟨(R u114 Z929 114),(R u36 Z1824 36),(R Z2881 u64 64),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3918,(R u1 Z16 1),(R u1 Z16 1)⟩,Z959,(R (R u36 Z1842 36) u44 44),Z2894⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2053,Z3200⟩,⟨⟨(R u27 Z531 27),Z4099,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R u27 Z1367 27) u59 59),(R u63 Z2385 63),Z3517⟩,⟨Z773,(R u27 Z1559 27),Z2656,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u37 Z1908 37),(R u121 Z2932 121)⟩,⟨⟨Z366,(R Z4023 u106 106),Z366,Z366⟩,Z1213,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3302⟩,⟨⟨(R u108 Z595 108),Z4131,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u28 Z1414 28),Z2444,Z3589⟩,⟨Z792,Z1634,(R Z2698 u100 100),Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1231,Z2214,Z3321⟩,⟨⟨Z656,Z4158,Z656,Z656⟩,Z1504,(R u121 (R u114 Z2516 114) 121),Z3660⟩,⟨Z814,(R u37 (R u1 Z1678 1) 37),(R u114 Z2791 114),Z3868⟩⟩,⟨⟨⟨Z179,Z3979,Z179,Z179⟩,(R u85 Z1107 85),Z2011,(R u57 Z3112 57)⟩,⟨⟨Z480,(R Z4081 u106 106),Z480,Z480⟩,Z1320,(R u101 Z2316 101),Z3424⟩,⟨Z702,Z1533,(R Z2618 u59 59),Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,Z2838,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,(R u37 (R Z1888 u5 5) 37),Z2908⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,(R u85 Z1170 85),(R Z2062 u100 100),Z3207⟩,⟨⟨Z542,(R Z4117 u106 106),Z542,Z542⟩,(R u28 (R u27 Z1398 27) 28),(R u63 Z2392 63),Z3525⟩,⟨Z777,(R u63 (R u27 Z1571 27) 63),(R u36 Z2666 36),Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1031,(R u101 Z1933 101),(R u121 Z2936 121)⟩,⟨⟨Z379,Z4028,Z379,Z379⟩,Z1217,Z2181,Z3306⟩,⟨⟨(R u108 Z606 108),Z4137,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u21 Z1452 21),(R (R Z2459 u46 46) u64 64),Z3613⟩,⟨Z796,Z1642,(R u37 (R u21 Z2719 21) 37),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z1983,(R u121 Z3028 121)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2259 108),Z3328⟩,⟨⟨(R Z670 u69 69),Z4165,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,(R u114 Z2588 114),Z3666⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),(R u114 Z2798 114),Z3876⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3984,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1128,(R u36 Z2022 36),(R u121 Z3138 121)⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,(R Z1336 u92 92),Z2325,Z3439⟩,⟨Z719,Z1539,Z2639,Z3735⟩,⟨Z921,Z1810,(R Z2854 u127 127),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨⟨Z335,Z4011,Z335,Z335⟩,Z1191,(R u57 Z2070 57),(R u63 Z3225 63)⟩,⟨⟨Z551,(R Z4121 u106 106),Z551,Z551⟩,(R u28 (R u27 Z1402 27) 28),(R u63 Z2402 63),Z3566⟩,⟨Z783,(R (R Z1601 u91 91) u127 127),(R u114 Z2677 114),Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,Z1222,(R (R Z2194 u44 44) u59 59),Z3310⟩,⟨⟨Z621,Z4149,Z621,Z621⟩,(R u85 Z1482 85),(R u108 Z2467 108),Z3620⟩,⟨Z805,(R Z1654 u92 92),(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z3970 u106 106),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1076,(R u101 Z1988 101),(R u108 Z3084 108)⟩,⟨⟨Z469,Z4069,Z469,Z469⟩,(R u121 Z1271 121),(R u108 (R Z2272 u106 106) 108),Z3339⟩,⟨Z682,Z1518,(R u114 Z2592 114),Z3707⟩,⟨Z830,(R u114 Z1757 114),(R u63 Z2811 63),Z3880⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3990,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R u36 Z2029 36),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z507 u106 106),Z4091,(R Z507 u106 106),(R Z507 u106 106)⟩,(R Z1340 u92 92),Z2369,Z3467⟩,⟨Z724,Z1543,Z2644,Z3756⟩,⟨(R u114 Z925 114),(R Z1814 u100 100),Z2860,(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z1012,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4017,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1200,(R u121 Z2102 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u28 Z577 28),Z4127,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u28 Z1408 28),Z2426,Z3574⟩,⟨Z787,Z1609,(R u114 Z2684 114),Z3820⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),Z1958,(R u121 Z2945 121)⟩,⟨⟨Z406,(R Z4039 u106 106),Z406,Z406⟩,Z1227,(R u108 Z2200 108),Z3317⟩,⟨⟨Z645,Z4154,Z645,Z645⟩,(R u85 Z1490 85),(R u108 Z2478 108),Z3653⟩,⟨Z809,Z1659,Z2768,Z3861⟩⟩,⟨⟨⟨Z172,Z3975,Z172,Z172⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R Z3100 u92 92)⟩,⟨⟨Z475,Z4074,Z475,Z475⟩,Z1294,(R u37 Z2287 37),Z3393⟩,⟨(R Z694 u46 46),Z1527,Z2601,Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),(R u63 Z2815 63),Z3884⟩⟩,⟨⟨⟨Z291,(R Z3996 u106 106),Z291,Z291⟩,(R u85 Z1156 85),Z2046,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u27 Z515 27),Z4095,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u28 (R u27 Z1347 27) 28),(R Z2377 u106 106),Z3501⟩,⟨Z762,Z1550,Z2652,Z3761⟩,⟨Z930,(R u36 Z1828 36),Z2882,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R (R u36 Z1843 36) u44 44),Z2900⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R u85 Z1167 85),Z2057,Z3204⟩,⟨⟨(R u27 Z532 27),Z4100,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u28 (R u27 Z1395 27) 28),(R u63 Z2388 63),Z3519⟩,⟨Z774,(R u63 (R u27 Z1560 27) 63),(R u36 Z2657 36),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,(R u37 Z1911 37),(R u121 Z2933 121)⟩,⟨⟨Z370,Z4024,Z370,Z370⟩,Z1214,(R (R Z2141 u44 44) u58 58),Z3303⟩,⟨⟨(R u108 Z598 108),Z4134,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u28 Z1420 28),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3598⟩,⟨Z793,Z1636,Z2700,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1232,Z2222,Z3322⟩,⟨⟨Z657,Z4159,Z657,Z657⟩,Z1506,(R u114 Z2571 114),Z3661⟩,⟨Z815,(R u101 (R u65 Z1692 65) 101),(R u114 Z2792 114),Z3873⟩⟩,⟨⟨⟨Z181,Z3981,Z181,Z181⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z486,(R Z4082 u106 106),Z486,Z486⟩,Z1322,(R u101 Z2317 101),Z3425⟩,⟨Z703,Z1536,(R Z2619 u59 59),Z3721⟩,⟨Z883,Z1791,Z2839,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z983 u91 91),(R u101 Z1889 101),Z2910⟩,⟨⟨Z332,Z4008,Z332,Z332⟩,(R u85 Z1171 85),(R Z2063 u100 100),Z3208⟩,⟨⟨Z543,(R Z4118 u106 106),Z543,Z543⟩,(R u28 (R u27 Z1399 27) 28),(R u63 Z2394 63),Z3545⟩,⟨Z778,(R u63 (R u27 Z1572 27) 63),(R u36 Z2667 36),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3943,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1034,(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨Z385,Z4029,Z385,Z385⟩,Z1219,Z2188,Z3307⟩,⟨⟨(R u108 Z609 108),Z4138,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1470,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z797,Z1647,(R u37 (R u21 Z2720 21) 37),Z3833⟩⟩,⟨⟨⟨Z139,Z3966,Z139,Z139⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2268 108),Z3331⟩,⟨Z671,Z1515,(R u114 Z2589 114),Z3668⟩,⟨Z820,Z1712,Z2799,Z3877⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3987,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1129,(R u36 Z2023 36),(R u121 Z3150 121)⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,(R Z1337 u92 92),Z2358,Z3446⟩,⟨Z720,Z1540,Z2641,Z3737⟩,⟨(R u114 Z922 114),Z1811,(R Z2856 u127 127),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3929 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z994 28),(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨Z343,Z4012,Z343,Z343⟩,Z1195,(R u57 Z2074 57),(R u63 Z3231 63)⟩,⟨⟨Z556,(R Z4122 u106 106),Z556,Z556⟩,(R u28 (R u27 Z1403 27) 28),Z2404,Z3569⟩,⟨Z784,(R (R Z1605 u91 91) u127 127),Z2678,Z3810⟩⟩,⟨⟨⟨Z88,(R Z3950 u106 106),Z88,Z88⟩,(R Z1039 u92 92),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z403,Z4035,Z403,Z403⟩,Z1223,(R (R Z2195 u44 44) u59 59),(R Z3311 u127 127)⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,(R u85 Z1484 85),(R u108 Z2472 108),Z3644⟩,⟨Z806,(R Z1655 u92 92),(R u101 (R u85 Z2746 85) 101),Z3858⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3971,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u108 Z3086 108)⟩,⟨⟨Z471,Z4070,Z471,Z471⟩,(R u121 Z1280 121),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3341⟩,⟨Z683,Z1519,(R u114 Z2593 114),Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1760 u100 100) u106 106),Z2812,Z3881⟩⟩,⟨⟨⟨Z284,Z3991,Z284,Z284⟩,(R u21 Z1140 21),(R u36 Z2030 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z509 u106 106),Z4092,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u28 (R u27 Z1342 27) 28),Z2371,Z3475⟩,⟨Z727,Z1544,Z2645,Z3758⟩,⟨Z926,(R u36 Z1819 36),Z2862,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3934,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z350 u69 69),Z4019,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1201,(R u121 Z2106 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u28 Z579 28),Z4128,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u28 Z1409 28),(R Z2429 u127 127),Z3578⟩,⟨Z788,(R u28 Z1612 28),(R u114 Z2686 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u121 Z2973 121)⟩,⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,(R u108 Z2201 108),Z3318⟩,⟨⟨Z647,Z4155,Z647,Z647⟩,(R u85 Z1493 85),(R u108 Z2479 108),Z3654⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),(R Z2776 u50 50),Z3862⟩⟩,⟨⟨⟨Z173,Z3976,Z173,Z173⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z3105⟩,⟨⟨Z477,Z4075,Z477,Z477⟩,(R u28 Z1300 28),(R Z2299 u46 46),Z3399⟩,⟨(R Z695 u46 46),Z1529,Z2607,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),(R u63 Z2823 63),Z3885⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,(R u85 Z1157 85),Z2047,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u27 Z520 27),Z4096,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u28 (R u27 Z1349 27) 28),(R Z2378 u106 106),Z3509⟩,⟨Z764,Z1551,(R u36 Z2653 36),Z3762⟩,⟨Z936,(R u36 Z1830 36),(R Z2884 u64 64),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
