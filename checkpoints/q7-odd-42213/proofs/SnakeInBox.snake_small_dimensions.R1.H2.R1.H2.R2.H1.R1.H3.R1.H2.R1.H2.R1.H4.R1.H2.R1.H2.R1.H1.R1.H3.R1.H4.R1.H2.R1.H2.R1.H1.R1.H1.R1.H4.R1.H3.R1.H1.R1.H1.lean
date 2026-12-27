import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2652165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561118134336) (lf 57349) (lf 57349)) (lf 4228243471) (lf 14698602707) (lf 794689)) (node (lf 43433863667727) (lf 855784546461073558) (lf 105181121531399715726917660) (lf 3359031)) (node (lf 10404369013426366930962) (lf 46734143692805) (lf 57731273498665) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 1859763) (lf 12080021539))) (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 106114751783081) (lf 990909030104334484) (lf 3383707)) (node (lf 5570256915) (lf 106115557187741) (lf 6510338079) (lf 3408201)) (node (lf 86441664369572064459407374) (lf 8412670172895966150788) (lf 1941613) (lf 3416479)) (node (lf 22542605918217) (lf 14027432133) (lf 974951) (lf 15435874339))) (node (node (node (lf 4764852231) (lf 126458065109076) (lf 4764852231) (lf 4764852231)) (lf 3691405331) (lf 136903762043093) (lf 3391773)) (node (lf 1237015) (lf 4362592311) (lf 15504023779) (lf 3473749)) (node (lf 1859747) (lf 127007083520135) (lf 16040911055) (lf 117657408552976)) (node (lf 483373) (lf 14027448519) (lf 16712122584) (lf 126455112319016))) (node (node (node (lf 4899020805) (lf 16912449632) (lf 4899020805) (lf 4899020805)) (lf 99517816152213) (lf 16846151899) (lf 3162411)) (node (lf 118208171532435) (lf 4362592305) (lf 1062975421309026468) (lf 3342691)) (node (lf 125905424130181) (lf 12101532530700077006856) (lf 974899) (lf 136349911810076)) (node (lf 7315234853) (lf 14027448521) (lf 139105000063164) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 1531274456545771588) (lf 3195139)) (node (lf 96217938927759) (lf 1107989974220062870) (lf 139103053717709) (lf 3506487)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3391859)) (node (lf 96218610196615) (lf 1794255) (lf 8121131093) (lf 12886237248))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 11879686313) (lf 12618104422856248672326) (lf 3293455)) (node (lf 14161191059) (lf 106115557138605) (lf 6376054815) (lf 3195211)) (node (lf 10671595665) (lf 56630687899719) (lf 15906676909) (lf 3441023)) (node (lf 57727649128457) (lf 15906480325) (lf 7986798647) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 14362083414) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 136354006221012) (lf 3359007)) (node (lf 2080563207) (lf 4228309039) (lf 57731139264549) (lf 3408215)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 16040960209) (lf 136349106503696)) (node (lf 1433773) (lf 16040714439) (lf 2056315) (lf 138549740404776))) (node (node (node (lf 4899282953) (lf 136354743648356) (lf 4899282953) (lf 4899282953)) (lf 99517749035156) (lf 1810525) (lf 3326251)) (node (lf 118209782210711) (lf 106115624304816) (lf 57731273252903) (lf 3539301)) (node (lf 6641602578041397330052) (lf 119311039013001) (lf 811091) (lf 98966650126366)) (node (lf 12684992677) (lf 14027399313) (lf 1007711) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 12819226767) (lf 1531287651155091524) (lf 3293443)) (node (lf 927837191354310790) (lf 12819341499) (lf 995415378645057692) (lf 3227973)) (node (lf 1279072875734867980) (lf 125908377215173) (lf 893035) (lf 3375481)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 7852564565) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 125357748158536) (lf 11074183301) (lf 11074183301)) (lf 12953460905) (lf 12618104422856248573974) (lf 3408153)) (node (lf 117108525670547) (lf 139101174472877) (lf 122610177917086) (lf 3342667)) (node (lf 10604478608) (lf 98530627489893313900199942) (lf 139104127590605) (lf 86871082516496)) (node (lf 10920940892388331929608) (lf 5436465223) (lf 16712130743) (lf 105564391079976))) (node (node (node (lf 11208417415) (lf 15772336214) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 8255152219) (lf 3309861)) (node (lf 5838659591) (lf 106115691405471) (lf 107598678076773038304280612) (lf 3178845)) (node (lf 55528894275589) (lf 40136939708425) (lf 130857723101360) (lf 100066027552796)) (node (lf 1433763) (lf 8781650092566125265038) (lf 8255135803) (lf 116560312827956))) (node (node (node (lf 110512261111941) (lf 136354877866086) (lf 110512261111941) (lf 110512261111941)) (lf 34638307680295) (lf 51133398294557) (lf 3277107)) (node (lf 18790662152) (lf 811075) (lf 1108016365720846534) (lf 3457383)) (node (lf 1368103) (lf 972888033719779464) (lf 2056439) (lf 117658348077086)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 8255168575) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 121510330671253) (lf 3457285)) (node (lf 14026940553) (lf 35738221977629) (lf 53332690001999) (lf 3211591)) (node (lf 1302559) (lf 125908377182341) (lf 1941739) (lf 3506553)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 991351) (lf 786467))) (node (node (node (lf 1543577607) (lf 138551887888456) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 9076770979996205891734) (lf 3522841)) (node (lf 117110136348821) (lf 139100905906333) (lf 1585320401457348688) (lf 3277139)) (node (lf 811043) (lf 127007486189767) (lf 7449927759) (lf 100065222246416)) (node (lf 792726454291169416) (lf 6375989319) (lf 2039929) (lf 116559507521576))) (node (node (node (lf 2751537159) (lf 15435874400) (lf 2751537159) (lf 2751537159)) (lf 1387172460461703204) (lf 8255135771) (lf 3408169)) (node (lf 47830836371463) (lf 105015911309471) (lf 130307497435301) (lf 3408225)) (node (lf 95119098552453) (lf 57729259970569) (lf 974965) (lf 116558702215196)) (node (lf 1053944579064430754) (lf 53331750395977) (lf 2072701) (lf 126455917625396))) (node (node (node (lf 24740957921293) (lf 16912449643) (lf 24740957921293) (lf 24740957921293)) (lf 11437512780695877238806) (lf 53332555702301) (lf 3424565)) (node (lf 2293768) (lf 1859779) (lf 1108016365720617126) (lf 3244397)) (node (lf 56628540153895) (lf 745549) (lf 2056419) (lf 136350046027806)) (node (lf 7449485359) (lf 102157552558725185994768402) (lf 1024097) (lf 138550679928886))))) (node (node (node (node (node (lf 155655) (lf 117660629778496) (lf 155655) (lf 155655)) (lf 7449600047) (lf 14430134419) (lf 8389599329)) (node (lf 9961593105863934074886) (lf 1107989974220161190) (lf 139103053766869) (lf 3408183)) (node (lf 10404369013426501148690) (lf 55530236715013) (lf 66527500755017) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 1126035161941164210) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 11879702697) (lf 990910679573102740) (lf 3178765)) (node (lf 10134659219) (lf 139101174472891) (lf 6376087639) (lf 3457353)) (node (lf 10671579287) (lf 1630279) (lf 13429788191944845393964) (lf 3359103)) (node (lf 57727112241189) (lf 14832771277) (lf 974935) (lf 15436374118))) (node (node (node (lf 2617434119) (lf 15772319828) (lf 2617434119) (lf 2617434119)) (lf 92484965266054652776169490) (lf 136903762043081) (lf 3440925)) (node (lf 2080563219) (lf 4362592303) (lf 8634112179769926238370) (lf 3490133)) (node (lf 1351717) (lf 127008023109831) (lf 16040911023) (lf 9664462864)) (node (lf 483375) (lf 14966989007) (lf 2040054) (lf 11275165736))) (node (node (node (lf 2751602697) (lf 126459138850916) (lf 2751602697) (lf 2751602697)) (lf 103915996881045) (lf 14967070875) (lf 3195179)) (node (lf 118209782145171) (lf 12953575613) (lf 129757741613220) (lf 3391845)) (node (lf 125906229502117) (lf 114912455614601) (lf 1007715) (lf 138548935098396)) (node (lf 7315365933) (lf 14027448465) (lf 139104999932092) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 12885778496) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 1531287651155091538) (lf 3227907)) (node (lf 113811198697607) (lf 9076653868811560468630) (lf 121510330736797) (lf 3522871)) (node (lf 51131384569883) (lf 97926681079912863791333380) (lf 66527500738601) (lf 3506547)) (node (lf 127005338443943) (lf 1925327) (lf 8121131061) (lf 1597603))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 12953460909) (lf 12617996332616565440534) (lf 3457297)) (node (lf 10403111059) (lf 106115557138589) (lf 122610245099679) (lf 3244363)) (node (lf 12953313437) (lf 47833655336967) (lf 16980484301) (lf 3506559)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 7986667575) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 12550856883) (lf 136354006221000) (lf 3490079)) (node (lf 3691241495) (lf 4228309023) (lf 55531981545509) (lf 3473751)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 16040960177) (lf 86871887822876)) (node (lf 1417379) (lf 16040845519) (lf 1024123) (lf 100067638165556))) (node (node (node (lf 92918464454791) (lf 138553766936676) (lf 92918464454791) (lf 92918464454791)) (lf 846776247694688404) (lf 53332555817045) (lf 3408175)) (node (lf 118209782145159) (lf 565315) (lf 108203214782563847118798918) (lf 3359079)) (node (lf 8412490009117514285188) (lf 972891882211819716) (lf 811059) (lf 100066161770526)) (node (lf 11611185293) (lf 941365585509941392) (lf 909407) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 121510599237829) (lf 3326211)) (node (lf 44531361882121) (lf 9224227824150620029082) (lf 1135028616763637916) (lf 3260741)) (node (lf 14832345243) (lf 117111478853765) (lf 909419) (lf 3408249)) (node (lf 127005875364007) (lf 5436448837) (lf 7852564533) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (lf 11879653521) (lf 9076798002144061571270) (lf 3424537)) (node (lf 117110136283283) (lf 139101174472861) (lf 122609909481630) (lf 3178833)) (node (lf 303139) (lf 98531217785703672605851654) (lf 139104127590573) (lf 10939924496)) (node (lf 10920940892388331913224) (lf 6376005711) (lf 16577781975) (lf 11274838056))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 1387141674136125476) (lf 6241869851) (lf 3211559)) (node (lf 5838921751) (lf 106115691372719) (lf 107598678058756990325784612) (lf 3277149)) (node (lf 88255274378863047984037892) (lf 44535120453641) (lf 130857723101360) (lf 105563585773596)) (node (lf 1532079) (lf 1712209) (lf 16980599003) (lf 117659824472116))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 11437260579116744491030) (lf 53332555767885) (lf 3309875)) (node (lf 2293782) (lf 1614019) (lf 1108016365720846502) (lf 3506535)) (node (lf 30239724216359) (lf 972891882211819656) (lf 2023651) (lf 10603986974)) (node (lf 1433647) (lf 6107619411) (lf 7449862207) (lf 12214689846)))) (node (node (node (node (lf 1089541) (lf 786499) (lf 1089541) (lf 1089541)) (lf 35737416605737) (lf 990910679573217476) (lf 3482023)) (node (lf 7674638247921714299016) (lf 33538661785629) (lf 6510338135) (lf 3227975)) (node (lf 34636696870935) (lf 7822338331541218279556) (lf 1958123) (lf 3539321)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 8121147495) (lf 1335392))) (node (node (node (lf 2617319431) (lf 117661971955796) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 9076798002144061472918) (lf 3244315)) (node (lf 117110136283269) (lf 7084401006900703232156) (lf 1859683) (lf 3375445)) (node (lf 1351843) (lf 113812943986823) (lf 7449927727) (lf 105562780467216)) (node (lf 92919873962120) (lf 7449731143) (lf 8121147497) (lf 117659019165736))) (node (node (node (lf 4899020807) (lf 876640) (lf 4899020807) (lf 4899020807)) (lf 11363716799950764785700) (lf 14967087323) (lf 3457321)) (node (lf 47832447049751) (lf 105015642808479) (lf 129757741859012) (lf 3440993)) (node (lf 125905692598437) (lf 12101532530700077023300) (lf 958547) (lf 117658213859356)) (node (lf 4094042157) (lf 53331750395921) (lf 139105067180253) (lf 12080472116))) (node (node (node (lf 9887797121270329483268) (lf 16913358972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11437512784544503480342) (lf 68725987057693) (lf 3473717)) (node (lf 17044376608787) (lf 1613893) (lf 9076870067985174806694) (lf 3342701)) (node (lf 56627600613383) (lf 745551) (lf 2056403) (lf 138549069316126)) (node (lf 4228243495) (lf 14430150867) (lf 1024065) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885688384) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468943) (lf 1744981) (lf 3162371)) (node (lf 9961593105864873598982) (lf 1107989974220161174) (lf 121510733455517) (lf 3424567)) (node (lf 120409073885339) (lf 55531042086981) (lf 66527500754985) (lf 3482023)) (node (lf 88859811120685952352403462) (lf 1925325) (lf 8389599349) (lf 12214255651))) (node (node (node (lf 9592613182895642705925) (lf 16643981379) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 12953460911) (lf 1761367) (lf 3244301)) (node (lf 10403094675) (lf 139100906021045) (lf 52232909938719) (lf 3490121)) (node (lf 10671546511) (lf 47834058006599) (lf 16980484325) (lf 3383707)) (node (lf 57727112241161) (lf 15906513101) (lf 974903) (lf 1925283))) (node (node (node (lf 4764917767) (lf 136353669906516) (lf 4764917767) (lf 4764917767)) (lf 12282405043) (lf 136903762026697) (lf 3490077)) (node (lf 3691175955) (lf 4228341815) (lf 1876069) (lf 3539285)) (node (lf 29140078370853) (lf 118211393151111) (lf 16040714415) (lf 126453501706256)) (node (lf 876603) (lf 16040730831) (lf 16712122584) (lf 15771959336))) (node (node (node (lf 4899086345) (lf 15301697636) (lf 4899086345) (lf 4899086345)) (lf 103366241173668) (lf 14698569883) (lf 3244331)) (node (lf 100615985488007) (lf 12953575601) (lf 1892455) (lf 3457381)) (node (lf 125905692565637) (lf 119311039013061) (lf 1007699) (lf 10940039198)) (node (lf 11879686309) (lf 14027432137) (lf 1139548160517701820) (lf 12214362166)))) (node (node (node (node (lf 1597573) (lf 15772155968) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 1531287650685304900) (lf 3252619)) (node (lf 113811198828687) (lf 4228341811) (lf 139103053717661) (lf 3547567)) (node (lf 1279072873654468620) (lf 117111747322053) (lf 57731139051561) (lf 3539315)) (node (lf 100616656707719) (lf 1794243) (lf 8389566549) (lf 13422362659))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 12618104422856248672278) (lf 3277079)) (node (lf 7748434236364146507923) (lf 139101174472885) (lf 122609976598687) (lf 3260747)) (node (lf 12953313425) (lf 56630687948871) (lf 16980484269) (lf 3539327)) (node (lf 10920940892388331929636) (lf 15906480269) (lf 16712130791) (lf 98967321215016))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 12282388627) (lf 136354006204616) (lf 3522847)) (node (lf 5838725143) (lf 4228243487) (lf 57731139018789) (lf 3490135)) (node (lf 55528088969221) (lf 1646665) (lf 15973843152) (lf 10940022812)) (node (lf 1532077) (lf 14966972559) (lf 8389615707) (lf 105565196386356))) (node (node (node (lf 110512261111943) (lf 15435915366) (lf 110512261111943) (lf 110512261111943)) (lf 103366241058964) (lf 53332555816989) (lf 3457327)) (node (lf 819742003734659206) (lf 581699) (lf 108203214782563847118798886) (lf 3408231)) (node (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 679987) (lf 105563719991326)) (node (lf 15906218149) (lf 5839167571) (lf 909375) (lf 12214599734)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 121510599237781) (lf 3350935)) (node (lf 10035244958226898321416) (lf 1548349) (lf 1826911) (lf 3293509)) (node (lf 14832345237) (lf 125907571875973) (lf 876643) (lf 3449251)) (node (lf 127005875298439) (lf 7315529805) (lf 7852433461) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 15772221512) (lf 13221798021) (lf 13221798021)) (lf 12953460881) (lf 8191327264458147414166) (lf 3473689)) (node (lf 99516339626117) (lf 139100905971885) (lf 6510338129) (lf 3244369)) (node (lf 319523) (lf 98531217821735768159698950) (lf 9298226494919463764140) (lf 92368640737296)) (node (lf 792726454291169416) (lf 7449747535) (lf 16577781943) (lf 13087604776))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 11363716799950764785700) (lf 6376087635) (lf 3309863)) (node (lf 47830836371475) (lf 106115691372703) (lf 107598678076771388835266596) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 57729259986953) (lf 15973613744) (lf 13087506460)) (node (lf 1925295) (lf 53331750412361) (lf 16980598971) (lf 12080382004))) (node (node (node (lf 15944059559941) (lf 16643981419) (lf 15944059559941) (lf 15944059559941)) (lf 11437512784544503578662) (lf 68725987057749) (lf 3375413)) (node (lf 18790662152) (lf 1630403) (lf 1071983720075411622) (lf 3539303)) (node (lf 56628003282983) (lf 972891882211803272) (lf 2023635) (lf 125354929586206)) (node (lf 3288719399) (lf 5839151123) (lf 14093861976347205419070) (lf 15772074038)))) (node (node (node (node (lf 872488965) (lf 1597536) (lf 872488965) (lf 872488965)) (lf 26941055115281) (lf 990910679573217428) (lf 3514795)) (node (lf 1812127763) (lf 68723570810909) (lf 53332690001951) (lf 3342663)) (node (lf 10551960982613777399830) (lf 8412634141899923931268) (lf 1925347) (lf 3187075)) (node (lf 1384489) (lf 5167947789) (lf 8121147479) (lf 15301640227))) (node (node (node (lf 4764803079) (lf 14227865684) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 9076798001593970114710) (lf 3277083)) (node (lf 810733704834072708) (lf 9298023808194401632412) (lf 6913040483) (lf 3391829)) (node (lf 1368227) (lf 127008023060679) (lf 7449731119) (lf 13087408144)) (node (lf 96768366002312) (lf 5302181903) (lf 8121131113) (lf 11275075624))) (node (node (node (lf 1140924421) (lf 1925216) (lf 1140924421) (lf 1140924421)) (lf 1387172460931489828) (lf 16846135515) (lf 3506473)) (node (lf 84023517546408279781031942) (lf 860289795624386718) (lf 129757741858980) (lf 3514795)) (node (lf 99517145063557) (lf 12101532526851584983048) (lf 958515) (lf 10469769244)) (node (lf 7315267629) (lf 53331750363153) (lf 139104127525053) (lf 15772057652))) (node (node (node (lf 95117487743109) (lf 138555109113976) (lf 95117487743109) (lf 95117487743109)) (lf 93696104730988573316399126) (lf 51132995575837) (lf 3506485)) (node (lf 32437673631771) (lf 55530505183301) (lf 66527500755045) (lf 3211631)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 2056371) (lf 11274616867)) (node (lf 3154436111) (lf 14698586323) (lf 991329) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 125357211287616) (lf 1106053) (lf 1106053)) (lf 91277957943850287122137102) (lf 12544308438262509879364) (lf 3187075)) (node (lf 113809185431687) (lf 1107986125593821334) (lf 139103053766813) (lf 3473719)) (node (lf 102815008776339) (lf 55531042021381) (lf 57731273269289) (lf 3359091)) (node (lf 100617059377319) (lf 1695939) (lf 8121131109) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 106114751766697) (lf 52232641372183) (lf 3211535)) (node (lf 12013707411) (lf 139100906021021) (lf 6376054863) (lf 3162443)) (node (lf 8191210140077751713934) (lf 56630151028807) (lf 15906676941) (lf 3408255)) (node (lf 26940786647049) (lf 14832738501) (lf 7986798679) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (lf 12550840499) (lf 119311374647496) (lf 3522845)) (node (lf 5838659603) (lf 34638307647519) (lf 57731139264581) (lf 3359063)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 1076488969238724782) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 2040024) (lf 136350717116456))) (node (node (node (lf 40134926016521) (lf 15772450916) (lf 40134926016521) (lf 40134926016521)) (lf 103366241173652) (lf 9224371956933029675162) (lf 3309867)) (node (lf 118208171532423) (lf 12953559217) (lf 57731273482279) (lf 3506533)) (node (lf 125906229436549) (lf 119310502109321) (lf 1007667) (lf 92369580261406)) (node (lf 15906250925) (lf 14027432081) (lf 139104060407996) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 12544308438262509879364) (lf 3260675)) (node (lf 927828394321764486) (lf 8254873627) (lf 139103053652125) (lf 3178821)) (node (lf 1279072875734867994) (lf 125907840344261) (lf 66527500509225) (lf 3252619)) (node (lf 127005875314855) (lf 1925339) (lf 8389566517) (lf 13423108168))) (node (node (node (lf 13221601413) (lf 13422559304) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 12618104419007622332438) (lf 3375385)) (node (lf 99516339626131) (lf 106115557073053) (lf 122610177982622) (lf 3293515)) (node (lf 12953297041) (lf 56630687883271) (lf 15906480301) (lf 85771570872336)) (node (lf 10920940888539839889416) (lf 1695823) (lf 16712130775) (lf 100066832859176))) (node (node (node (lf 10134610055) (lf 14362173526) (lf 10134610055) (lf 10134610055)) (lf 12550824083) (lf 6376104027) (lf 3178789)) (node (lf 3691175943) (lf 106115691405495) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 55528894341157) (lf 57729259987013) (lf 15973843120) (lf 92369446043676)) (node (lf 1925293) (lf 16040714383) (lf 8389615675) (lf 109963242962996))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 1499191) (lf 68725718605909) (lf 3178801)) (node (lf 963857191810515078) (lf 680003) (lf 108203214755541699262988326) (lf 3424615)) (node (lf 8412526040113556504708) (lf 936859236700815496) (lf 111830139851395718072385586) (lf 109961766567966)) (node (lf 15906218125) (lf 6107603027) (lf 778303) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 119311307415701) (lf 3416479)) (node (lf 10035389073414974177288) (lf 33539064504349) (lf 6510338139) (lf 3342661)) (node (lf 14832345229) (lf 125908377247941) (lf 1007723) (lf 3473785)) (node (lf 6715398561535624495238) (lf 5436448781) (lf 2023543) (lf 14362632278))) (node (node (node (lf 1006706695) (lf 136352864600136) (lf 1006706695) (lf 1006706695)) (lf 1466419) (lf 9076798002144061571222) (lf 3490073)) (node (lf 117108525670533) (lf 139100905971869) (lf 6510321745) (lf 3342673)) (node (lf 417827) (lf 118211393167559) (lf 1957999) (lf 98965710602256)) (node (lf 96768366002340) (lf 5436465167) (lf 16577650871) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 15301640288) (lf 1122313) (lf 1122313)) (lf 1387172460931489842) (lf 6376087579) (lf 3375401)) (node (lf 47832446984211) (lf 106115691307167) (lf 107598678076773038304034852) (lf 3375457)) (node (lf 99517413531813) (lf 44535120437257) (lf 15839396016) (lf 109961632350236)) (node (lf 1532067) (lf 53331750412305) (lf 16846119099) (lf 125356405981236))) (node (node (node (lf 24740152582149) (lf 16644923512) (lf 24740152582149) (lf 24740152582149)) (lf 11437512784544503578646) (lf 53332555767837) (lf 3391797)) (node (lf 18790662152) (lf 1728707) (lf 1108012517094375590) (lf 3178861)) (node (lf 30239321546759) (lf 647245) (lf 2023603) (lf 126454441230366)) (node (lf 4228259887) (lf 6107586579) (lf 1024121) (lf 136351656640566)))) (node (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681342992) (lf 972894631594852500) (lf 3547567)) (node (lf 5570224147) (lf 106115557187765) (lf 6510338127) (lf 3375433)) (node (lf 10551960982613777367054) (lf 8412670170696942895236) (lf 2056427) (lf 3219847)) (node (lf 26940786663461) (lf 7315628109) (lf 8121147447) (lf 15302156388))) (node (node (node (lf 2617368583) (lf 125358553464916) (lf 2617368583) (lf 2617368583)) (lf 3959873587) (lf 119311441764553) (lf 3375389)) (node (lf 954848892909928580) (lf 1564735) (lf 106993846205060452603936802) (lf 3424597)) (node (lf 1466531) (lf 118210990497927) (lf 13503516619794991923246) (lf 109960827043856)) (node (lf 96768365985928) (lf 7449862223) (lf 1693419988264583272) (lf 125355600674856))) (node (node (node (lf 2751537157) (lf 16643981408) (lf 2751537157) (lf 2751537157)) (lf 103915996995749) (lf 14832853147) (lf 3522857)) (node (lf 100615985488019) (lf 1581121) (lf 125909249589412) (lf 3539297)) (node (lf 125906229469349) (lf 12101532530700077023240) (lf 974931) (lf 126454307012636)) (node (lf 4094009381) (lf 12396576851988690042896) (lf 139105000063196) (lf 136351522422836))) (node (node (lf 918828892453707908) (lf 105015642742935) (lf 68725718556701) (lf 3522869)) (node (lf 50029859676187) (lf 55531042054213) (lf 57731273498697) (lf 3244399)) (node (lf 56628540137479) (lf 1695949) (lf 1859795) (lf 11275624488)) (node (lf 7449468967) (lf 14295916691) (lf 991297) (lf 109964048269376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2243fc3290851 0xa12140c2810aee 0x5741364289848a 0xfb42164881816a) (w 0x221639086e29107 0x10ae218855f0855 0x10c631786210d8e 0x222624e888781ee)) (q (w 0x222e11c859504ad 0x9e2446c7250d8d 0x1bc434484ef0ad6 0x1b2c366861b0c3a) (w 0xca428381790856 0x1c94340461b8b56 0x9dc448c62f111f 0x9d2449c23901e6))) (q (q (w 0x54c0e382c902e6 0x181c306864f0cca 0x169400286050c16 0x15dc2c084f2912b) (w 0x226606980f2912f 0xe4403f80870135 0x1494019831c810f 0x174c2ef841b083a)) (q (w 0x2234317489b87fa 0x10b244fc42d113b 0x9da450c5610ada 0x229606d88a38472) (w 0x1c8a453c3ed0815 0x15d421d47238e4a 0xc4c20f4435886a 0xa6412b443b8176)))) (q (q (q (w 0x158e2b185f49153 0x1f5a455c5650be9 0x177a456c7e10a4a 0xb5c0ec48af8ae2) (w 0x111440048b185a2 0x1902459c80f0ffe 0x1c9435d46418e42 0x158c27546c78d8e)) (q (w 0x19e438a86428ac7 0xa6c1298111116b 0x10a4363840c916f 0x15ba45cc3ed0b12) (w 0x19e2383c6210e0e 0x1c1436546798e2a 0x19d245ec6f11177 0x1c8435e48bf911e))) (q (q (w 0x230e29284da9183 0x96e08888b504b5 0xa3e22c828f0205 0x1afa22cc33d0871) (w 0x103c32186bf8e2a 0xc3420d440f8222 0x231e19f8434918b 0x215a45cc59d1171)) (q (w 0x114c25c48c989fa 0x15dc13348cb88ae 0x233e11381d8919b 0x7f610081fd04e9) (w 0x9d2468c30d0845 0x8e412c48d38d02 0x9742ae825291ab 0x97629285e684a7))))) (q (q (q (q (w 0x191246bc57d0bc1 0x1b54357461d8c3a 0x19160e3837d0cce 0x20b42e2c5af0b89) (w 0x17e443e48d9906e 0x2376124826691b7 0x8c417448df8166 0x238e15685e291c3)) (q (w 0x1026204855b0821 0x11a4208c2950bc5 0x71c30a866891cb 0x19dc39087128cd3) (w 0xb540c6828091cf 0x23ae2b584d291d3 0x1072476c2b70bc5 0x1c8433b48ef891a))) (q (q (w 0x1ea4413801891e3 0x23ce29585e6904f 0x1b7433e48f5891e 0x96447cc6c311ef) (w 0x1c1436048fb881a 0x134c20688fd8dca 0x240615b826691ff 0x1b0a481c1870501)) (q (w 0x8c40df46c38dba 0x4ec09e81ba920b 0x242629085e6920f 0x1baa485c8c10e25) (w 0x14942a6490d8e4a 0x24462b6840c921f 0x2012333c667038d 0x55c0df49138bfe)))) (q (q (q (w 0x8a42ab4915844e 0x185c34149178a5a 0x235411c867704ee 0xa1a48cc59f0b16) (w 0x914480491b8b6e 0x247611881bc9203 0x234248fc5ad0b81 0xc4426f48d18916)) (q (w 0x248e10c81aa9243 0x95a492c49b0851 0x11142e049278ada 0x1a1638a86849253) (w 0x1994495c70f0c15 0xad40ec492d800a 0x24ac35542a5854a 0x170a495c37d000a))) (q (q (w 0x8e412a492f8b5a 0x24ce38786aa9263 0x1372492c5a31249 0x8e413a45318a62) (w 0xa9c15c81d8926b 0xae630a8612854f 0xdf4311871d0d4d 0x101c2b484ce8c27)) (q (w 0x185630b86bd0dc6 0x1a2430bc6dd0d99 0x1b3605788dc8d7b 0x2402371c24b03b1) (w 0x11dc20548dd816a 0xbfc3ff49018b2a 0x11042e04937900e 0x24ee35e842a9273)))))) (q (q (q (q (q (w 0x9e2452c5ab1149 0x8e4215893d8d7a 0x334444493f81a6 0x1a9636e86a49113) (w 0x3e431cc61f0c71 0x183430580049283 0x183631088d28c17 0xba2469c63101f1)) (q (w 0x15324a1c20d0412 0x15b4205494587d6 0x14d24a4c259128f 0x252e2a78555074a) (w 0x15524a6c50d06b9 0x18c07b494f87a6 0x126c250877092a3 0x2536034894c92a7))) (q (q (w 0x4f40c986e30509 0x255612282648dc7 0x1a2a32fc61f0cbd 0x62c0ec468b8c3e) (w 0x187e30f867e92af 0x255233fc92d038d 0x19940e3492d82c6 0x25662b582748ccb)) (q (w 0xdf24adc06906b9 0xa7c0ec46ab8d56 0x257e02b80f892bb 0x19de33b87210c61) (w 0x165412c496181f2 0x2596165889292c7 0x1f324b3c5a50196 0x1c1435149698c02)))) (q (q (q (w 0x25ae07c86350d47 0x25b603480650e69 0x9ea299c53309b9 0x1ec24b7c5a50196) (w 0x230431849718c02 0x181c302800492e7 0x181e165896e8c0b 0x18d432dc7050cb5)) (q (w 0x226444e842e92eb 0x25de1f685ab01a6 0x10ba492c3ed1249 0x18044084979927a) (w 0x25f630f896292f7 0x25fe205897301e5 0x18ca4c0c9730815 0x92c14946338e2a))) (q (q (w 0x9ec2b082729307 0x9ee066876a84e7 0x20024c2c67704b1 0x16ac49f49878c02) (w 0x262618c84de927f 0x262e0a5850d035d 0x1886310868104f1 0x23de31b88f704ad)) (q (w 0xc64211498d8ab2 0x2646034898a931f 0x195a4c9c49b0f75 0x1a0634089958e4a) (w 0x102a4bcc5ab12f1 0x257247ec4d111fa 0x18c3a1495d8552 0x26661fd841e932f))))) (q (q (q (q (w 0x266e12c856b09a1 0x26762aa83a50a9d 0x3ba4cfc97501f1 0x10aa4d0c0150022) (w 0x13aa4d1c3290952 0x2fa4d2c42f0ad2 0x79413249a78146 0x79e0f385e10afa)) (q (w 0x268c4d4c89d01e1 0x26b623f840a9357 0x16dc07184030871 0x26c60718826935f) (w 0x1b1e44186c70815 0x26ce03480630e7d 0x26d6156887b12b9 0xa8615082af03b1))) (q (q (w 0x1032157c98101e1 0x24de40389370b22 0x734123816b04c9 0x14c02a82869303) (w 0x28c018882680a7 0x156122826712aa 0x9f24dbc56909dd 0x1ca434385f50ace)) (q (w 0x1bbc37887150e0a 0x1b74373427d89da 0x1c5638286f08ddf 0xa1a375c9950dd5) (w 0x1b924cac1710182 0x22410b46e58e0a 0x26ee2be82669373 0x1c424dec1930505)))) (q (q (q (w 0x242c20549bf911a 0x143c28288329217 0x270e29285e09383 0x9924e2c5e110f5) (w 0x160413249c791ae 0x272e2c082689393 0x121d6c3ad00fd 0x19c1b042b98572)) (q (w 0x273e1078282939b 0x914144820d050d 0x274e25e84ec93a3 0xa224dec5b51379) (w 0x149427049d58b6a 0x276625e84ee93af 0x179a4edc5a70652 0x22ec44149dd83da))) (q (q (w 0x1bbc31b46f18de2 0x22ee07580548ddf 0x7624efc0510505 0x13c24f0c2b10546) (w 0xfb436349e38982 0x279616a82808d8f 0x1a42326c68d0c99 0x24ce185837d1266)) (q (w 0x177c4f3c57909c1 0xb40f5816a93d3 0x146c2a3402d8276 0xd2e17a834a83d7) (w 0x130a1a4c2f50691 0xbd41a344c385f2 0xc861798320868f 0xc7218dc2f30635))))))) (q (q (q (q (q (q (w 0xbcc18f431d85e6 0x65e09e8196863f 0x6620cdc13d0335 0x146429a4199827a) (w 0x5ae09d816a8a6b 0x5b20b4c13b02d1 0x4ec0b7416d8276 0x151e2d8828882df)) (q (w 0x170a49cc5af1271 0x144429149eb8b62 0x60609a81808a47 0x60a0c2c1350309) (w 0x4dc1214183826a 0xfe617783f88487 0xcc2185c2eb0615 0xbb419a433185da))) (q (q (w 0xcce1768332866b 0x14fa184c2eb0611 0x145425f453f8a26 0x54e0998152897f) (w 0x23a20aac13302a9 0x165446a48e981ca 0x276e27f89da91ab 0x171243fc5a710fd)) (q (w 0x3344d145c58886 0x26b62c689ac9347 0x1b8a0f3c2b503cd 0x75c4c046e38b6a) (w 0x226e1c6889a9303 0x9f22b1c5a10ac5 0x4c043427d8b52 0x22560998894810f)))) (q (q (q (w 0x12308c6110009 0x183c00246098c12 0x9630c8024800b 0x71a307c661038d) (w 0x19b410341c78cc6 0x81e33582068c33 0x90a330c6710485 0x1a9c1be42438ce6)) (q (w 0x19ae354837c8cc7 0xdf2336c6ad06f9 0x1ac41be46718d5e 0xfe635c83f886fb) (w 0x15ba25fc6e1097d 0x1c342b746738e12 0x15be385856e8d4f 0x19ca324c7250c91))) (q (q (w 0x1c1431546738e42 0x9638280248c57 0x18da30cc7050c31 0x1b7432546378dba) (w 0x191e34686468c97 0x198a307c71d0c1d 0x1c7c30446638e3a 0x71e38f81c68c13)) (q (w 0x1a42335c71f0cd5 0x1c3c34d468d8e1e 0x1a4e38086928d23 0x19b2002c7010009) (w 0x1b54314466d8e02 0x1a5636a86948c53 0x19c2308c6d50c21 0xe1c00c46718daa))))) (q (q (q (q (w 0xbde17b8018870f 0x62179c2f30031 0xbe400c42f585ea 0xe061c0801885f3) (w 0x621c6c38d0031 0x207c00c469b8f6a 0x1ab640980188d53 0x62357c8150031)) (q (w 0x20a400c46b18ffa 0x1b5640c80188d73 0x6236ec8230031 0x1cf400c46e1903a) (w 0x663aa80188e03 0xe4200bc0170721 0x341c847058f16 0x4e0098390801b))) (q (q (w 0x130a1c8c7a50e09 0x50417c44c38282 0x12fe09c84be85f3 0x1aa234dc77f0d35) (w 0x1e3c35646a98f3e 0x1abe3c986ae8d5b 0x1ae2358c7890d61 0x1e5c36a46b98f56)) (q (w 0x1b763d186dc8dab 0x1c02370c79b0dc1 0x1d3400c47018e66 0x1b8e37182808033) (w 0x21a1c1c3831135 0x52c4cd4087800e 0x8f411d867e8e0b 0x94c12b81490e13)))) (q (q (q (w 0x4c00b88268e17 0x13da386c877001a 0x1c760c7870f8b6a 0x9a238fc8e704ad) (w 0x1912390c15f0492 0x134c28881dd0736 0xca43ec472589a2 0xcac30547338f9e)) (q (w 0x1cf6216842b07ea 0x9143aac15d04d1 0x1e962ce88828f17 0x1ed62c3858b0fad) (w 0x1ff63e785090fad 0x204e33d86e509a1 0x99240ac43f083d 0x260412388198062))) (q (q (w 0x207e3478308903b 0x208e1f883ef1255 0x3e4414c9730811 0x1022473c4771137) (w 0x244412b49819182 0x5aa4cdc8f11182 0x994133803103da 0x27b62f385e30afa)) (q (w 0x2076123881d04cd 0x1c924f7c0c50c15 0x274a4f8c56b047e 0x8fc33f49f382f2) (w 0x27d60d78275029a 0x27de20180e10159 0x37606e80050c59 0xae2316c0c501e5)))))) (q (q (q (q (q (w 0x3e44fcc05f00b2 0x31413b462d8c5a 0x5cc33482b9047e 0x6c40a6814702ee) (w 0x90413b49fb8366 0x27ea4ffc0c513fb 0xa124fcc9ff13f2 0x16dc12280e905aa)) (q (w 0x28063fb877913f7 0x3ca501c65b0e2d 0x3ca4cac1ad132a 0x157c13b4a058186) (w 0x2304447840b0ada 0x32c07986310c5e 0x28262ea85e2940f 0x9144aa81431329))) (q (q (w 0x4a43a949958b6e 0xe9c38641298e76 0x123405c841c9417 0x231624488c4941b) (w 0x1c32507c0bb0839 0x283a508c4ad0956 0x38438682f50906 0x10cc21b833f066e)) (q (w 0xfec4628a110f52 0x4c00b86b0941f 0x67c4f84a13801a 0x17c1838024942b) (w 0x32407b4025829a 0x33c4f74a1780b2 0x286603480f693df 0x1cc6097812b0e61)))) (q (q (q (w 0x231a50dc0cb04ed 0x10fc50748c781ce 0x287621f841c941f 0x39c4134a1f8172) (w 0x3ac4d84a2181c2 0xbbc17584069363 0x198c37b85229447 0x14440ee8395144b)) (q (w 0x28962888a24944f 0x87e10f860f0cdd 0x19be1ef86630d65 0x28a62d9833d0865) (w 0x99a515c1dd0a45 0x10fc21b4a2d848a 0xb6c4dc4a2f87f6 0x28c628a84d09373))) (q (q (w 0x4f428d820f0549 0x7dc0fa82729467 0x11602284ee946b 0x28de0fc81f513a5) (w 0x1c5a51cc05f01f1 0x12f42df84d10dca 0x208a51dc5870b36 0x288c2058409060a)) (q (w 0xefe1df84ea9447 0x1d8e15682ab0ec5 0x11251ec2ad1459 0x18e438d40438086) (w 0x28fe25e84ce808b 0xf7a520c2ad12a9 0x2872521c37b06f2 0xcd41af4a1d87f6))))) (q (q (q (q (w 0x19a437d43358612 0xcd2522c5111456 0x1aac34b869d08d6 0x133a19ac60b0572) (w 0xcf4278439f873e 0x166c25e80428d2f 0x291e1fd84208087 0x2762524c3e906dd)) (q (w 0x1a41af49d98b36 0x28c62888a309497 0xbca50fc3fb143d 0x1a407c4a4d806a) (w 0x29461ee8360949f 0x102a529c52d02d5 0x10fc22c409f813e 0x166c4e94a5587f6))) (q (q (w 0x295e2db82888b37 0x6ca52cc0bb0d71 0x1c6252dc0f912ea 0x1eac4da4a5d8d4a) (w 0x27740b549b5855a 0x277651e8a410062 0x284a526c13b1499 0xe5430a4a13901a)) (q (w 0x32c13c46158726 0x298640e81d894bf 0x13ca531c01705e9 0x1b52532c5430326) (w 0x214400b800d0026 0x299e16982e890a3 0x1d82534c2d505d1 0x11d423d8845143e)))) (q (q (q (w 0x26c421b447b88d2 0x3ac21c4a1f8b6e 0x282a535c5b7067e 0x107420f8463066e) (w 0x38c05980ad135e 0x91450f8a6b104e 0x2982231c3fb0876 0x289c26b49af854a)) (q (w 0x118a0d3c1a9034e 0x121c3864463887e 0x189c041448f891e 0x2884508843489af) (w 0x17f4300880e9417 0x289e2d489f2943f 0xd72530c34309f5 0x10f430583230606))) (q (q (w 0xd7606080c5019e 0x87413c823f0c89 0x196c35181b106ba 0x3e43178635111e) (w 0x1d843a484790d56 0x85c095812d02e2 0x7cc112808d0a8a 0x174c45881d90e1a)) (q (w 0x14b42b8857b0baa 0x11a42f385e30a56 0x21dc43a87a70f52 0xd76034850d104a) (w 0x24aa536ca4f106d 0x1a8c1b0830305fa 0x3140678a6d0c6a 0x143441288750f4e)))))))) (q (q (q (q (q (q (q (w 0x29b641b806910d2 0x28d40cf855d13e1 0x2214447827304ee 0x29b407b86310c5e) (w 0x143441287a70bde 0x128450085a500d2 0x287c41b849f092e 0x67e2fe886910a6)) (q (w 0xf744f8c12d0e91 0x287c41b819f146b 0x67e2fe84a10ef2 0x27e41b082fd06f9) (w 0x18d4447865b0d46 0x17bc53680f70c5e 0x143441288750f4e 0x127c41b806910d2))) (q (q (w 0x67c25a85a5092e 0x287c42984a11402 0x22ec143419f8bfa 0x18d432d81af02e2) (w 0x914520814301f2 0xcd225ac2ad0b6e 0x1040bc83990606 0x181c4ff836106be)) (q (w 0x192444786a3023e 0x32c07b862f0c6a 0x1694034850d0596 0xcd609587608083) (w 0xebc508835d08da 0x179c2e9852b0e1a 0x1021aec4690bc6 0xebc1ae8779096e)))) (q (q (q (w 0x178c29585d30e1a 0x21d43d384690bce 0x1062d28853104a 0x1b7a1aec179035d) (w 0x12de03484b91282 0x17d431487030a7d 0x5e40b985670106 0x47c3038277007e)) (q (w 0x18bc324888f0e46 0x169416580cb01ee 0x20e0968778807f 0xf741ea8749007e) (w 0x12d43fb8041096e 0x17e443e82ad033e 0x21a441b850d00d2 0xfe50f85fd10a6))) (q (q (w 0x27c2020c4a11401 0xc1c44d419f80c6 0x33c517860b108a 0x20943d380c1018a) (w 0xcdc1f083d0896f 0x7643868545011a 0x14ac29685d50ba6 0x21dc3d485e70bc6)) (q (w 0x9dc0b98a148c93 0x223c32d827313f2 0x18c43178635110a 0x1aac1be84b70c5a) (w 0x164441288750f4e 0x1c0c182889a8e07 0x127c2f78a0f108a 0x11a402085a5092e))))) (q (q (q (q (w 0x12843bc82ad0c92 0x250437a4703892a 0x21c42d285eb13e6 0x17e443e87030b66) (w 0x1922381c8530082 0x11a423d887d055a 0x19cc03b882288f7 0x13dc04284bb012a)) (q (w 0x6ac0b8817704e2 0xb24333821d028e 0x16442d282c50be2 0x199c03b8024812b) (w 0x5cc0bb860b047e 0x25413989ff04ee 0x223c32d862b0b4a 0x18b4318862f0c6a))) (q (q (w 0xdf433884b70c4e 0x21d43d386ab0cd6 0xcf42d98495104a 0xc144738334804b) (w 0x21140968749004a 0x11ec2fc887d141e 0x1c0c28088710b66 0x125c2508779033e)) (q (w 0x21a424a8041093e 0xfc50f85fd10a6 0x27cc1dd84ee804b 0x5e42d484bd0a02) (w 0x904163867e8083 0x32c52f8273047e 0x6b40ee84d080ef 0x297c03b855d028e)))) (q (q (q (w 0x1bb4345865f110a 0xd413640778dea 0x150c190895d0066 0xdbc2ab85550752) (w 0x21dc3d48095867a 0x10f419f8198833f 0x9142db89d1050e 0x13ac1d884b88357)) (q (w 0x18bc319890d0db6 0x154c2978012843b 0x7ac0cc840103b2 0x274414381ab059e) (w 0x87407980c10512 0x9142db83af0a72 0x6ae2d083e9046a 0xb8c4ca8305034d))) (q (q (w 0x1acc14483df1486 0x12e430280c10bf2 0x1b9436c8a0501e6 0x1b0446086390cbe) (w 0x11dc0d58a230d8a 0x21c425e812f0ec2 0x1e9c3d4819d033e 0xd34412887710ea)) (q (w 0x21142c885b71402 0x15c43487f708c6 0xfa411a805900be 0x21c20cfc0630e92) (w 0xfa40cf8501012a 0x15c0318749046a 0x118c43488770f52 0x12d443e40958fee)))))) (q (q (q (q (q (w 0x11a425c419f8bf2 0x155c2f386db07a6 0x3e4115852d0c66 0x28f4520803102d6) (w 0x2542fc887d055a 0x28a204ac19d0fee 0x209a0d3c43f07f6 0x14b405985d3010e)) (q (w 0x21dc2f3841d0bc6 0x294c13541ab941a 0x15c42bb84190bc2 0x1c3419b843306da) (w 0xab446281ab0906 0x10fc21d85f910fa 0x8d402b819d07f6 0x876031874907d2))) (q (q (w 0x91c019803504d5 0x14b429581d90642 0x15542ab836f0a86 0x4bc3b0423f867a) (w 0x1a74198427188ee 0x2434316804109de 0x12f436f86d70c72 0x1bb427742c782f2)) (q (w 0x164433783310c2a 0x1adc521869d097a 0x10403b80828663 0x12f441288750f4e) (w 0x2304511407782f2 0x1dc198862d0c62 0x5e413882c70972 0x21f4156823f10e2)))) (q (q (q (w 0x1de42285910bf2 0x21d43d387a9043a 0xd34434882510ee 0x214c01280950b4a) (w 0x8d402c805f00ae 0x18c3a483e9143e 0x26a041c03f0bfa 0xbc21e80ed024a)) (q (w 0xc842008009000e 0x155c2a083a90e1a 0xcf40d3836f0aaa 0x20c28088710b66) (w 0x18c3a4823507d2 0x254137886900ae 0x214c50f803f004a 0xcdc38640098bfa))) (q (q (w 0xbe2b885d30866 0x20e07b88910c0d 0x10d450580c10ef2 0x178c241870d066e) (w 0x21f415688c5005e 0x69c43881790bf2 0xbe1fd843f0876 0x13dc278820f03b1)) (q (w 0x178c29685790baa 0x150438640ed8bce 0x22c45038778843b 0x117c1238293057e) (w 0x15042a1870d03b2 0x1554296852b0bb6 0xab443b87a90aae 0x152c2f0427188d2))))) (q (q (q (q (w 0x7640b885d509f2 0x86411582250362 0x9c41e984b8858f 0x18cc32d82c70db6) (w 0x3b423480f90c6a 0x21dc3d485b3067a 0x32c04142c7855a 0x9cc06789f48107)) (q (w 0x14ec2f6814713fe 0x243432d89f3035e 0x3e43178635111e 0x169441288750f4e) (w 0xb1c438833182f2 0x21142c885f910fa 0x26ba017c853005e 0xf4c138822b044a))) (q (q (w 0x3e431986db0972 0x21f415680ed08d2 0x69c42285910bf2 0x140443885b3067a) (w 0x67404a8009005e 0x214c43488770f52 0x9401f8a1f0bfa 0xf3400780908013)) (q (w 0xb4018809b017e 0xab451e8a4114ce 0x8d409785f910fa 0x15c031874907d2) (w 0x1fdc23189fb033a 0x12441bf84b0805b 0x28f4076845b022a 0xcf42fc887d055a)))) (q (q (q (w 0xb40cf850110e2 0x1fdc2db89fb08c6 0xb643488770f52 0x1fa017c33d06e5) (w 0xf342a9809b0a5a 0x284424184b10796 0xab44628a0d0356 0x10fc21d85f910fa)) (q (w 0xfa411a885307f6 0x21d43d387a900ee 0xd34434882510ee 0x94004802d0b4a) (w 0x16402f805710a6 0x1d241f48a1f046a 0x1de01f85fd00c6 0x17e443e82ad047d))) (q (q (w 0x1404438802f087e 0x1d2411a83e900ee 0x21dc3d4805700c6 0x214c50f803f10d2) (w 0x14dc2fa402f8bfa 0x5c413b84f90ace 0xb2c041888f0e46 0x288407b87790c5e)) (q (w 0x10fc21d84390182 0xcf42d985a507f6 0xf841f2870c80ef 0x1de40b8808280ff) (w 0x14ac2a58a1109f2 0x8940ec85d50bc2 0x116c03f82710456 0x17e443e82ad01da))))))) (q (q (q (q (q (q (w 0xcf403b88450b22 0x1de43b87a90b66 0x1dc43885010661 0x240168869005e) (w 0x214c50f803f004a 0x17542f040098bfa 0x196c17081b0804b 0x25d40d7402d8c6a)) (q (w 0xa9429685e0805f 0x28e4305403f83b2 0x293203bca17140a 0x18043f140958026) (w 0x6ae24488f2833f 0x9ca11fc68b0de9 0x1aaa138c0f71122 0x195a163c49f092e))) (q (q (w 0x8940ec42e18c1a 0x4ec13243318456 0x16bc2e14335827e 0x2fa1efc009079b) (w 0x8d43a34463822a 0xcdc19f8a6288f7 0x125e05982f4892b 0x130a25ac3fb0875)) (q (w 0xac1b544b78a3a 0xc841b544c386e6 0x181e059841e8acf 0x274a306c81904cd) (w 0x180440146158a6e 0x11142e3462787be 0x18ce20c826a8c5b 0x992324c0cb0ee1)))) (q (q (q (w 0x15dc2f0860d14a6 0x1a040d7466f8ae2 0xab433785c28cff 0x6742fc88550d03) (w 0x26004862707be 0xc721efc06514a1 0x5fc13c46278752 0x199c332861113de)) (q (w 0xed41d884ea8d67 0x1ac03786b08763 0x1b5e18384088d6f 0x19ba359c5a90d65) (w 0x304140466f9386 0x14942ef46db82e2 0x1bd629385568ddb 0x1ea381c5fd0f79))) (q (q (w 0xf1c1a446138c26 0x140c3e04349886e 0x1a3c18548198f6e 0x26dc43f468f8c0a) (w 0x22ee26084dc9137 0x273a479c4c109b5 0xfec21c49418426 0x26562d3888292eb)) (q (w 0x9142d889df0a8d 0x26be17f84088a8f 0x28924dbc0510331 0x34415c41e183c2) (w 0x1aac1be873d018e 0x10ac45e84ea939f 0x277e45785c293a3 0x15f42ef49f38a4a))))) (q (q (q (q (w 0x27e645e84ee93eb 0x106a337c2ad0cdd 0x168c36349fb87f6 0x28364c086a09403) (w 0x2696446890d1349 0x113e22784550815 0x1c4222ac0d3085d 0x13042c14a0f911e)) (q (w 0x285e1608276942b 0x294620d80330839 0x20a623b882901e5 0x1152529c4770811) (w 0x298e2d582ef05da 0x1b3c536c6391131 0xf3440b8a6314df 0x23e412b47e58fca))) (q (q (w 0x187c208888a94e3 0x2dc18984228823 0x29d614a825694e7 0x13c253bc5fd1035) (w 0x57c1364a798672 0x29f62d9869694f7 0x179a53fc1ed02d1 0x16cc22c4a818566)) (q (w 0x2a0e15985e288b3 0x159a542c311083d 0xac42f045678986 0x2a2630f86e8950f) (w 0x10e2545c89d01e5 0x170a1e3c437078e 0x8e450d4a8d8ae2 0x192c3444a1b8596)))) (q (q (q (w 0x2a4629284dc951f 0x3da549c5c90ce5 0xc4426d4a9580ca 0x2a661198554952f) (w 0x231240ac3fb1029 0xdd254dc3fb087e 0x117c20e4a9d87c2 0xd041b8446588ca)) (q (w 0x4745478276953f 0x2a8611c8672951f 0x155a551c23904ad 0x142c2df4aa58462) (w 0x2aa61ff841c954f 0x92555c59f0b7d 0x167c55340258a4a 0x2ab62c485be954f))) (q (q (w 0x1552538ca710819 0xcf427c4aaf8a8a 0x111c2e34ab18b66 0x137c20b82689567) (w 0x1f9453b8824882f 0x29de1e2854e8fcb 0xc441b54ab58aae 0x153a55bc33707c2)) (q (w 0xc444fd4ab98a8a 0x2aee2bf84da93f7 0x15fc26f8a7f09b5 0x2af622d84b094ff) (w 0xa4a55fc18f050d 0xea41904107820e 0x9e2560c36b0986 0x5c3574ac39142)))))) (q (q (q (q (q (w 0x210e4218013001a 0x2b160af824704c9 0x233a492c32d1249 0x16d414148cf8442) (w 0xcc20c8320958f 0x29562d98a548833 0x2b2616282c90c89 0x7a4565c03502d1)) (q (w 0x2b3e26e8acd89b6 0x149412e85df0af2 0x1f8c0698a9495a3 0x13bc0ff8180952b) (w 0x130438e418189d6 0x15742ac827695a7 0x2b562c585be8ab3 0x16ac56bc8a104ed))) (q (q (w 0x2b66446888f01a6 0x2b6e01880270369 0x1782384c70904ad 0x16fa56ec5790566) (w 0x10aa56fc0f3008a 0x22f619489db117a 0x222603483291111 0x4d42d3832909dd)) (q (w 0x2ec3aa41398272 0x12d621f84b48eab 0x1e9a570c2ff09a5 0x2b964f58ae38bfa) (w 0x3e2573c5fd0f31 0x18c07c4045808a 0x1e62575c63715d3 0x149445d4ae595ca)))) (q (q (q (w 0x2bbe069827895db 0x16b43d0849b1179 0x111a578c5c3026a 0x171c2b98577082e) (w 0x2bc43ce815f0b86 0x2b943c2842501a6 0x1e5220bc799069a 0x105e20b879d879a)) (q (w 0x126c578c93d0859 0x1e543c880d307da 0x1e342e385c5088a 0x1e1409b8135082e) (w 0x170a20bc79915ca 0x57c5484af38b2e 0x105e579841695eb 0x185c579c0d30855))) (q (q (w 0x141c19481390de6 0x24f444141398936 0x1e34222879101a6 0x1e543d0849b0272) (w 0x170c2cb85af0b5a 0x4e609b81350b8e 0x1e12379c1630a65 0x1df43cc8ae50272)) (q (w 0x2b9c3d34139882e 0x10b209cc139082f 0x130434b477d8ab6 0x1e561d4831a8d2f) (w 0x10f23d3c475114d 0xa7c56248a78182 0x4dc09a8aee853f 0x1e0409988d5117e))))) (q (q (q (q (w 0xa5448441338272 0x4cc4f58784826f 0xca449f4133882e 0x1e3449ec49b1213) (w 0x16b422287850f42 0x4d42e185c70b62 0x4cc3c881390f02 0x104c47941338f32)) (q (w 0x4e62bd8420826b 0x105a3c0c98501e5 0x2b8c3ce85a30266 0x155c1e281ea8267) (w 0xd418d44178a9e 0x4ce09987988f0b 0x23d23c6c59915a9 0xbc425f47918566))) (q (q (w 0x10661d3841885e3 0x276225fc43f13f5 0x13f42cd479989fa 0x10e27e80428b37) (w 0x2a9a3cec59d1559 0x10fc55b47a18b0e 0xe0e241838293b3 0x11524fdc4fd1475)) (q (w 0x16544cd44558b56 0x26962d389a49337 0x2b0a382c5930e09 0xe242594a3b8b56) (w 0x15cc27c44af895e 0x140451344b389ea 0x1414285886289eb 0x1f1c036882689f3)))) (q (q (q (w 0x2a9e0ab8a40944f 0x118e003800f08c5 0x2ade235847306f9 0x12f40a5859309a5) (w 0x25600b80949587 0x2e415b89bb11d9 0x270440c4ae3891a 0x2b544cd87129033)) (q (w 0x162c38f8ad49337 0x8e430f82588e3f 0x80c17081ac9383 0x5e42d48501146e) (w 0x23c412c420389ea 0x52c11c85930cb2 0x17341f886a685c3 0xe6c51586110612))) (q (q (w 0x1344392802106a2 0xf44e086e909a6 0x1bdc17081af035a 0x164c333860f0d2a) (w 0x13bc020826f0fca 0x12f42d481790a02 0x144c0a582390406 0x1a9a101c13309ea)) (q (w 0x1a9a170c5d107ee 0x1a342e783091046 0x4cc1cd86ab144a 0x18141f7881e8613) (w 0xc242e882e10d4e 0xd441cd81dd0406 0x270437484d309a2 0x10413787e50b26))))))))) (q (q (q (q (q (q (q (q (w 0xf40d684f50a26 0x5e428084ef035e 0x10609984bd0b52 0x962170c2f10e0d) (w 0x4cc347430982a2 0x14b411685568737 0x102c47c8252845b 0x177c2f08469052a)) (q (w 0x1ec40bc827887ef 0x23cc271880902be 0x164417d88070a4a 0x1a2c36384090aba) (w 0x220c36488c10d9e 0x17363f185ab01a6 0x11dc3a98a8d11d9 0x201424d85cd08d2))) (q (q (w 0x22cc221880313d6 0x23b2221c5b9069a 0x179a2e6c5d3090e 0x105413345cf8752) (w 0x12242418a128ba3 0x150c2a082a501da 0x223451d81710966 0xc8c31785ad111e)) (q (w 0x186c44380f71012 0x126c406878900d2 0x24e440180d3100a 0x28ea307c9eb0fc6) (w 0x1ffa346c88f111a 0x183e3d8860f0c5a 0x5c40af89db100d 0x253a347c1bd037e)))) (q (q (q (w 0x13fc4e8835f0a6e 0x2cc3908807097a 0x8cc34780570d6e 0x1a8c38a8a950e76) (w 0x10ac36786cb0c72 0x16b43ff88090652 0x34c30785c30c5a 0x2014401849b0b56)) (q (w 0x183e4f587e31272 0x2012347c89d08a9 0x34c53789950936 0x20044f587e30d2b) (w 0x110c22346b78c1e 0x1adc40485ad0b82 0x200a221c60f084a 0x1e12221c443079a))) (q (q (w 0x136c26e860f874e 0x134a35bc52513e6 0x1bde2c982591512 0x1c86079889d1105) (w 0x7e40fb895909d9 0x13ae19484ea83f3 0x1fb442c84f50f79 0x13ae25e84ea8e4b)) (q (w 0x215a39dc0d301e9 0xad42f3481f8bfa 0x31c216489d8a5a 0x31c196892a929f) (w 0x24ae09989950852 0x25662d38329085d 0x9e224bc0bb092d 0x1c424e0c0d70482))))) (q (q (q (q (w 0x1e8606987a10d1a 0x26fe3d289bf0f39 0x2712509c5f91071 0x21824e2c5190c06) (w 0x5c3804a258bee 0x1d1e3a38013001a 0x187c515c8850e09 0x28ee56a871b0e26)) (q (w 0x29be024804d0869 0x2a2616580db04e5 0x129606684a50859 0x1c2a34ec69d0665) (w 0x4cc302470b8266 0x1609980048c0b 0x208a304c1330c11 0x4cc15c48238266))) (q (q (w 0x182e099860a8573 0x199a308c1330c21 0x4cc33446678266 0x199609986648cd3) (w 0x1cf20e3c133038d 0x4cc511473d8266 0x37609980dc9447 0x87a322c1330c89)) (q (w 0x4cc03b421f8266 0x29160998a4480ef 0x1aca4f7c13313dd 0x4cc4e746b38266) (w 0x2a560998ac8939f 0x60a099c1330e11 0x1eea384c6110caa 0x1542564c84b0296)))) (q (q (q (w 0x61c0ec455183d6 0x15c42be85d5050e 0x2b9e069872095cb 0x4c3704aef8b56) (w 0x2bde42e8017001a 0x173a57cc2b906f9 0x174c24845cf874e 0x96257dc5e10bce)) (q (w 0xa40db4afd8296 0x4f44ab4aff837a 0x129c192842892af 0x3343904b018b32) (w 0x7240e982ba9607 0x22a62ca88a883a7 0xa4a55fc5b5157d 0x9da582c5790b02))) (q (q (w 0x2c1e11c85ab01a6 0x1c4c30f88c11291 0x8c43e249498e36 0x2c2e301887a9613) (w 0x136a1a3c04d068d 0x52c0d94b0d86ca 0x1aac3488332961f 0x2c462bb860c8d23)) (q (w 0x280e2df8a030361 0x2bda589c1791269 0x8d44a24b158bfa 0x14641c583850a36) (w 0x2c262828b08928b 0x11ea4b7c17912dd 0x146454b447b80c6 0xd944a24a978a3a)))))) (q (q (q (q (q (w 0x146c26d854d0b8e 0xd824a2c51d0a32 0x19c0d9865d0d4a 0x8d43a38219106a) (w 0xbec1c2838f0716 0x147426e814309b6 0x146c28c854d07a6 0x12442ef8b0a962f)) (q (w 0xe2c57b85190a3e 0x2712585c38f070a 0x2a5c57b8b0b0556 0x136c26e8acb162e) (w 0x147428c851f039e 0xe141c7838b0f8a 0x21dc584894510ee 0xa0c3fa451d928a))) (q (q (w 0x219a28fc17102f2 0x5e43d0451d8a3a 0x219e0cc82828f43 0x147a4a2c1790361) (w 0x1fd228fc5b7048a 0x52c3ee851f128a 0x147e28081b30362 0x16fa23dc47b0f89)) (q (w 0x11ec28f865b0e2e 0x1f1428082e50432 0xe2c1c788510b42 0x147e28e8587070a) (w 0x95416281e30405 0x23c42d082391626 0x134432b890d111e 0x12f40a58659110a)))) (q (q (q (w 0x2ba43a342038a02 0xe3c1c58385046a 0xa0c4db82848cb3 0x197431b86588e2f) (w 0x171441a46598f8a 0x52c32c81b300d2 0x1f1428e85010432 0xe141c5838f10a2)) (q (w 0x2bda28fc51f10ee 0xe2c1c784c50012 0x147c3ee4659870a 0x147e28e87c50cb2) (w 0x16c42a3824510cd 0x9cc2f989d28a8f 0x195c447890d0d1a 0x140406980630362))) (q (q (w 0x8d43a381790b42 0x8642a387f50363 0xe3c1c5838503aa 0x14743e284e505ca) (w 0x17dc4da45478a3e 0x26dc14145f39622 0x21ea32cc2450512 0x6c232ec5f71482)) (q (w 0xe3c1c583850432 0x1f143fa851f0a3a 0x147e0ea85f28363 0x196428f816b0cb9) (w 0x73c2a388770362 0x131427282e503aa 0x11ec0d941b18a3a 0x8642df871b0cbe))))) (q (q (q (q (w 0x52c2c985a10a02 0x6c43ee87c50a3a 0x75631b80f2839f 0x73e0e789eb10ed) (w 0x1fd40bc82030359 0x1f742c9814b039e 0x147428082190362 0x21ba0d6c2310f8a)) (q (w 0x21da0d6c1ad125e 0xe2c1c781ad162a 0xae434e41ad870a 0x73e019831a8363) (w 0x86613c856d08a9 0xb9626e8acb09b5 0xbd601980a505e9 0x6b4406860110b9))) (q (q (w 0xe16194889a835b 0xe121c5c57704c9 0x25da1c2c88d121a 0x146c2a7438f8652) (w 0x94a0d6c1ad0a32 0x164c12a447b8286 0x1c642df45198296 0x14764f786648a37)) (q (w 0x6f228fc49b15e5 0x29741af454780ae 0x51c10d81b28be7 0x53418384d2828f) (w 0x5ec1978798829b 0x1966253837c8437 0xae232ec8a104b1 0x86234ec0c701a2)))) (q (q (q (w 0x866069803d0076 0x60e0c181c70ca5 0x3d205bc0b7131d 0x10ba3a3c05901a2) (w 0xcbe34e82b9065e 0xe7e182839f080d 0x145c0e286610e0d 0x24ac19683be838b)) (q (w 0x1430581c50d56 0xefe486888d07da 0x101e33686d30901 0x19864af844906e1) (w 0x712336c69d0cb1 0x144c57c41c58a2a 0x13d60bc84f51382 0x1a640d08a310cd5))) (q (q (w 0x13d40d883331382 0xe6417f83070432 0x102c206873b089e 0x1c6c31c868b0b12) (w 0x243438988851182 0xfb422a83b914c6 0x1c4444680d31106 0x277210cc59d0f3a)) (q (w 0x13d63a887530ec6 0x13d426282b713d9 0x11c42378861098a 0x17fc205846908d6) (w 0xfb43ce87131182 0x5341cf83bf0b12 0xfb42ce8589097a 0x2214460871104a2))))))) (q (q (q (q (q (q (w 0x344063879d0e26 0xa341214471937e 0x13c451980ec851b 0x202412285b50516) (w 0x13d60d687890fc6 0x13d4289c2ad13d9 0xafc14687070976 0x1c8c12885890bea)) (q (w 0xfb42ce84290646 0x150c259428d911a 0x1e242f182a50326 0xc8c3f18809035a) (w 0x22341f6859d0852 0xb5414444bb8e22 0x238c25d44f58b6a 0x17fc262828d0b92))) (q (q (w 0x184420584690182 0xbfc18381b10776 0x162438988c1081a 0x11c44df80c701a2) (w 0x22341f6859d0852 0x1dea146c79d0e22 0x21cc3fc881109ea 0x3042ff828d0bee)) (q (w 0xa3623889bf019a 0x6bc0d981f50309 0x290401880be830b 0x31c56f40bf947a) (w 0x9442ce844f077e 0x1c44486821b051a 0x221425e839f029a 0xfb43ce87131182)))) (q (q (q (w 0x1a7455b414d8b12 0x167424c8adf0437 0x23041f685890816 0x3d21ddc79d0e26) (w 0x11c634e82b900b2 0x1a6421780030665 0xdf4335869d08e2 0x16744058003894e)) (q (w 0x1c44446871b0c72 0x102c2068399089e 0x1c4c46083ed0b12 0x50c52043338f3a) (w 0xccc0018a310fe6 0x221438d86390b3a 0xe642278711111a 0x103418382ff0816))) (q (q (w 0x1e7438988c107da 0x17dc43c43338b12 0xbfc18383330006 0x102c206844f0732) (w 0x18e41f6859d0b12 0x223438988c10e36 0x5342ff879d0e22 0xbac2064003851a)) (q (w 0x864001414d9182 0x16243ce8713029a 0x238c3e4400387da 0xc1c1df846f029b) (w 0xfb4205840d08d2 0x34406387b304a2 0x16d43e084bd0ae2 0x3343b382d50512))))) (q (q (q (q (w 0x12f41cf87af0182 0xb5414485b50f82 0x26fc06080cd0ece 0x1ec41f6859d0b12) (w 0x1c4c44288c10bfe 0xc3d7879d0e22 0xc1c1dd87bc8433 0x1ecc1f68589081a)) (q (w 0x1e7438988c10f86 0x1c6a001c2190006 0xe001879d14da 0x1c1c0aa81c10485) (w 0x194c3288451030a 0xbc40348325139e 0x1a741cd86090c22 0xbb406880c701a6))) (q (q (w 0x5561cc888d0852 0xbb41948a390735 0x140e28154830b 0xbb406880c701a6) (w 0x6120aac88d0852 0x28e40aa41858732 0x1624205840d030a 0x1c6c32f863904a2)) (q (w 0x167421487131182 0x1e74388888d07da 0xc4df80d1018e 0x292c1d9837c82ab) (w 0x1a74002839b038a 0x109c06380d305d6 0x9442ce8a39030b 0x1c6435287110006)))) (q (q (q (w 0x18e43a38155089e 0x102c20683990e36 0x1c4c46083ed0b12 0x16742c48adf0f3a) (w 0x716095877282ab 0x86601083510735 0xee401083511265 0x113c121c42f01ea)) (q (w 0x102c20683991106 0x4ac3b3428d87da 0x15c40a642f1819a 0xb543a78289135a) (w 0x3343d7876705e2 0x1ec414680c101a6 0x162420584690bfe 0x1f0c3d983ed0b3a))) (q (q (w 0x230438d86390006 0x1e74388888d0e26 0x86407c400382aa 0x94c0f18522829b) (w 0x1f5451d814b02ab 0x1a7437d871b0c3e 0x22342ce842905da 0x10341cc89bf0e22)) (q (w 0x23041f685890816 0x18e40a6879d0e26 0x10a417680c70e36 0x344388888d0b3a) (w 0x102c2068399137e 0x1c4c46083ed0b12 0x18e451c85f70f3a 0x536001879d0e36)))))) (q (q (q (q (q (w 0x144411e84710cb1 0x78e51d814b12c6 0x22343ed81850485 0x1c1a0c2c2eb0e8e) (w 0x86428b8515047a 0x86621780f5051a 0xe6a121c7db0cd9 0xbac3a380c7149e)) (q (w 0x1d1c44681850432 0x10341cc82eb089e 0x2b7a0c2c3ed0816 0xe64175844f0486) (w 0x23041f6840b081a 0x16242ce879d0e26 0xbac227861f03c6 0xfb4205840d0732))) (q (q (w 0x230438c86a5030a 0x1c4438d86390e26 0xc2c4859d0f3a 0x1c6c31c8a39029a) (w 0xe3de85fd0f3a 0x19642ce869d15bd 0x1a7401080f8829b 0x102c1cc814c830b)) (q (w 0xfb42068307089e 0x16243ce87131182 0xe2fe8002829b 0xb3c169813d03b1) (w 0x78e0d68285050e 0x76e0a281db04a5 0x1c1210cc54309f5 0x22520aac14b02aa)))) (q (q (q (w 0x90e0a58239028a 0x198c34983250615 0xe6424086d10da6 0xc2e29284e285e3) (w 0x270a042c2010109 0x11ec4f44201855a 0xcce292825d052a 0xa0a1a8c2b304b9)) (q (w 0x94a1cfc13f027a 0xb821d9c1450536 0x9e413b81790be2 0xeee2bc84da85c3) (w 0x1c1a1dfc57309b5 0x35c4fe44278be2 0x76206bc241084e 0x6b404341d9835a))) (q (q (w 0x9060d688b0810f 0x252a213c1ad0dc5 0x6b4153444f835a 0x11460d6895c854f) (w 0x2782150c1ad0541 0x6b4152446f835a 0x360d6800c854b 0x5a009c1ad0025)) (q (w 0x6b40764017835a 0xfe0d6803e81db 0x1252198c1ad0661 0x6b44674471835a) (w 0x2560d680948903 0x2b9224ac1ad12ad 0x39414041ad835a 0x5c00986dc8933))))) (q (q (q (q (w 0x4ac39744bb801a 0x1552094c129025a 0x242c56a44f58a6e 0x17c60e2875c8a23) (w 0x14a60ad852909b9 0x194600680170d35 0x134a329c4bd09a1 0x6240dd465f897a)) (q (w 0x19ae11981bc8cc7 0x19b609e89a1050d 0x8a6111822903b1 0x2b7a349c0cd01e5) (w 0x255234cc59d019a 0xb640ec469b82be 0x12f40c042d985b6 0x14462c485108303))) (q (q (w 0x215a352c0d3137d 0x1942368c85915a6 0xb3c0ec46518026 0x1b8e1748a670da7) (w 0x1c6655382ad0462 0x1cbe3f680d315bd 0x16242ce8861147a 0xa4c0c381d88e8f)) (q (w 0x6b43b9824113ca 0x2a9c05f80a3014a 0xcd40e28405048a 0x1624430872f055a) (w 0x29043d5472f8b3a 0x1cbc3a347638276 0x17f425485f70e5f 0x37c35847478006)))) (q (q (q (w 0xb6c14080e50ef7 0x1e2c51682a5030e 0x63424c478b8f12 0x17f43a388048933) (w 0x1cba3a3c5fd0faa 0x1cbe2fb80030bfa 0x1e6615689bb11c5 0x1e76234852111f9)) (q (w 0x76402b820d1239 0x22742ea80f105d2 0x1fe415688e30462 0x1204533420d8f0e) (w 0x2a9c47185d503b2 0x8343b18861055a 0x280436784690c72 0x162439780cd1106))) (q (q (w 0x17dc2fe80030b3a 0x8363a386a50e8e 0x178c35880a30359 0x1cbe12287890c1a) (w 0x88c1408adb0ef5 0x126439782a5030e 0x2804234889d05b2 0x1dee3c587890b12)) (q (w 0x61c052829303b1 0x6b424c82810d62 0x2554306815705b2 0x2963c582450f12) (w 0xad415282d91205 0x1e243bd80c1014a 0x61c1118546814b 0x1e2451682a501e2)))))))) (q (q (q (q (q (q (q (w 0x6f20d6c8110fc6 0x17540c6806d0452 0x1a6c2f1872f126e 0x6d2149c89d0f12) (w 0x61c11180f100ae 0x6b414982a504c6 0x1b2423486391182 0x3344418a010d9e)) (q (w 0x17dc40880a50eda 0x8343c486a50fc6 0xc2ce858907da 0x2962fe87d50e8e) (w 0x57c14f8481037d 0x83616986d2835b 0x1f52149c5fd1009 0x394370429f8bfa))) (q (q (w 0x17fc052449981be 0x23043898ad4814b 0x16742c483ed081a 0x160438e4547814a) (w 0xc2c3d545f7957e 0x614146430b8276 0xdf42ce8589029a 0xbac25384a30732)) (q (w 0x1c4c460871b0c72 0x167456a8711111a 0x2942888547014a 0x1fb20a6c3ed0b3a) (w 0x14941dd41858bfa 0x5bc0db43bb8dda 0x273a369caff0d37 0xc8c19486d108d6)))) (q (q (q (w 0x16741f684291602 0xe64175830105fe 0x17f4330882e8733 0x223421483230732) (w 0x2b5438d87110c72 0x16e41f68425080a 0xbec0a680a50b3a 0x7aa1ccc1850a8e)) (q (w 0xe64288454787c2 0x296052859d07da 0xa0a9c1df02a5 0x5343524003814a) (w 0x17f442d40038006 0x37c41340038006 0x88c57f40a581ca 0x5361a381bc81cb))) (q (q (w 0x14ca1a3c4770d8d 0x1cc335415b82b6 0x13ce2a184f28733 0xfb420689731131) (w 0x19864fc84548a23 0x1c32203c305080d 0x19ae2f385d30a56 0xa32352c5450aa5)) (q (w 0x1a2446086370c2e 0x289c33146d18d06 0x92401982f303b2 0x272413284df0a66) (w 0x1ea40ce8ac504da 0x14c418d453382be 0x6ee0b881ba8a63 0x9da331c5f90fd9))))) (q (q (q (q (w 0x34c0ea471d8d06 0x9a42bb85c28e5f 0xcc3ca474782be 0x762019c4df09ba) (w 0x99c136824702ae 0x1cbc34489fe8ef7 0x185443942b98572 0x2474497844f02e2)) (q (w 0x115230ac86b0462 0x50c3ce478b8646 0xe2c25e85e111c6 0x170c15688590ae2) (w 0x215c4028591125e 0x1e7654688e28f2b 0x2bc3ae847f055d 0x15c03680710dc2))) (q (q (w 0x20142c680d3035a 0xfb443087ed0f36 0x6ee0a181ba855f 0xae4023868904e5) (w 0xc1c1be89770e5e 0x9ca15cc0d3060a 0x223c2ac437d808e 0x1c5439585628ab3)) (q (w 0x14e421486cb0c2e 0x217a2b1c32d094e 0x1fb44f5872b8006 0x1f764f587ec8f8b) (w 0x21f43008719101d 0xc3fb87a90bf2 0x1b1a406c9eb0feb 0x9042c8876b019a)))) (q (q (q (w 0x11a44e181570fde 0x1e7417485710716 0x1e1c24d82310b86 0xab449787f10b4e) (w 0x17e43fc86010fc6 0x1f163e287f5101a 0x10323fac6010e55 0xca406c59105fe)) (q (w 0xce0af8a7b1392 0x101441b880d10d2 0x289c1ba4835855a 0x173444086cd00fe) (w 0xd1c3b0485d833a 0x164420682fb10ba 0x230441a853310d2 0xfb424d88830d92))) (q (q (w 0x10142128449055a 0x1fd440780d3068f 0xc39585f910fa 0x2182299c7c50b56) (w 0x128c15c48358bf6 0x16442888aef0573 0xfb442c88570ac6 0x24bc13787e50b56)) (q (w 0x170c2b98af50582 0x158e3e28533106a 0x9f241ac47f12fd 0x1b429b891d02e2) (w 0x1b8415f84a9089e 0x1b34174877302ae 0xaac095860d0716 0x131411885c30aee)))))) (q (q (q (q (q (w 0x9f64978859097a 0xfb413e88350eb9 0x171c2028425088e 0x9f606988610b1a) (w 0x9f442b82af0e8d 0x10142e38805088e 0x14cc2b1826f084a 0x270c3ca427d8f8a)) (q (w 0x170c2218571055a 0x14cc1f6856304fa 0x15c48a861484fb 0x18042fc881101e2) (w 0x1b2c38a86cf0c72 0x6b2155c49b1106 0xaac0af84df06ce 0x171c2b9844701a6))) (q (q (w 0x17e43d588110b86 0x16ac21284050c02 0x6b613e85330f8a 0x4c41a580731491) (w 0x106424882410712 0x4541d5852d08c6 0x178419a88cd1386 0x111c2b882ad05d2)) (q (w 0x170c22182310f3a 0x1804155c92f0b8e 0x9f40d68425080a 0x17e43ea41ad8a66) (w 0x250c0cd427d8fc2 0xabe0db81bf0096 0x1f541d5c49b15cd 0x27ac3e584198b56)))) (q (q (q (w 0x6b60d680030fbe 0x532231cb0d0aad 0x92c44b83c90452 0x5360c78abf0bee) (w 0x10bc253803d0d21 0x18c436480f51106 0xcbc32c453387da 0xcbe1f685331106)) (q (w 0xdc41ba83c10695 0xcae1958af88ac7 0x223431b86c30519 0x222c146c6750cfa) (w 0x6ec46a45f781a6 0x1654368828d04f2 0x2c1a0ddc239104a 0x132c20646158d16))) (q (q (w 0x1a462ca8a708cb3 0xc3a3c5f910bd 0x1eae1f285568f2b 0x1e56001879510f9) (w 0x224a3e2c3ed12fd 0x27ac3fc80d30582 0x20440d687950b46 0x169c2d587f0906b)) (q (w 0x17de2ca85f690bb 0x219e2fd85f91009 0x24bc3af4835906a 0x4ec09e81b690df) (w 0x21e64f587e690ef 0xfb4383862f1131 0x172c383c2390b2a 0x169c25e89eb0fda))))) (q (q (q (q (w 0x6b43ca892f10b2 0xb2c2f8487b8bf2 0x17dc368829d160e 0x27ac3f287ed01a6) (w 0x1e5441a85950b46 0x20d62fc81ad10f6 0x126c57389eb0ff1 0x20d43ca85a310c2)) (q (w 0x1034203840a8f2b 0x165447888c11152 0x10bc01182f0880f 0x22a412c840d0816) (w 0x1a2447888c10c2e 0x16541f682770d06 0xc1c10d42f18472 0x86e1f6840d0816))) (q (q (w 0x128c16084070e39 0x101e11c83ed094e 0xbc2217c239142d 0xbc62d584a30582) (w 0x1c762d184a91605 0x160412584f303b1 0xb662da82d90516 0x2b042a285430695)) (q (w 0xba42aa852508de 0xf7441b82310aae 0x230436c84b907a6 0x1d243b0890108ee) (w 0x23a416a812d0256 0x1ea41f68425080a 0x14b437148358936 0x11a42f3887b8462)))) (q (q (q (w 0x1ea415985a30d8e 0x11dc50048818936 0x1de406688810ec2 0x11242ca849b106a) (w 0x2bba224c405084a 0x11243fb88358936 0xc3fa880f0e56 0xbc2395c795035a)) (q (w 0x50c4b142f1880e 0x4060808120880f 0xcca090c9eb0fe1 0x27ac3f2479588d2) (w 0x220631780f28feb 0xeaa44bc13b1521 0x39434d489b8b4e 0xba4292846f041e))) (q (q (w 0x8c412085550aae 0xf4c3c3876b122e 0x33436c84b913d6 0x11dc48086c71182) (w 0x126c2ca825107da 0x1a6e4f5875081cb 0x33409589eb0ed5 0x11a454685e29153)) (q (w 0x1a6c15988a90d8e 0x39624d859501ca 0x169c07289eb0fc5 0x20d43f840e59136) (w 0x27ac49780e50d37 0x11a420886ce9137 0x16541f686c7085a 0x16544bf44118b56))))))) (q (q (q (q (q (q (w 0x223406b832e9153 0x23c425e8307111e 0x222c2fb86910cea 0x11a423e85e3052a) (w 0x16541f6875d1152 0x1f9406982390b56 0x1dcc09584a304de 0xcbe25485c30ae2)) (q (w 0x226c40281ad071e 0x21640d685ab15ce 0x1f7449781ad1136 0x1020d6c1ad1136) (w 0x1bdc33a8307121a 0x52c25e820304b2 0x90a1c7c2390b2a 0xbfc47d42438292))) (q (q (w 0x216223ec5950296 0x16c43f84691925e 0xf744e6489b925e 0x1f3622187cc9163) (w 0x10340d084cb0f7d 0x187c46080f511aa 0x1b2430b856f0c72 0x220c57885c90d9e)) (q (w 0xfb406982390822 0x168c39044118b2a 0x22140aa44cb8936 0x1b940aa456f91e2) (w 0x86c36286c10c3e 0x1bec2b786c9124a 0x23fc18283070d3a 0x16541f684bd0296)))) (q (q (q (w 0xfa427a41558996 0x254439b84ed046a 0x186c317856b0f9e 0x34c0bc868d15e2) (w 0x14cc182840c8437 0x235433e88f10d86 0x23c40a588d48997 0x2c1c276c6830da2)) (q (w 0x132a27ac59501a6 0x168c1f6814b08fa 0x11f611c80d30b2a 0x235431c81a101e9) (w 0x220c1468af10d9e 0x16541f680d30472 0x14ce4d488828997 0x19a407a82e10c5d))) (q (q (w 0x9e446a81450342 0x1b4414682c50592 0xfb4069823909ea 0x68626585950b46) (w 0x682170c38f08f9 0xac456541a18b46 0x14944e184db09ba 0x17640aa838f8fde)) (q (w 0x9443f285730ae2 0x16b441a87af0fe2 0x5560d685c30b62 0x1f2c06986f10435) (w 0x126c2d183ed0fb2 0x1b1c2ae8af08437 0x11f61f680d302f2 0x16b42b8866f0435))))) (q (q (q (q (w 0x5542e181ad0b62 0x55457387ae82ab 0x16c42d181ad0936 0x128c17041558b86) (w 0x86e2d181a10822 0x1b0c12988e50815 0x134437486e70c3e 0x52c25e83f70a42)) (q (w 0xfb410d87f10fde 0x1fb210dc5950fca 0x15c410d84c50342 0x170c2d887e50b5a) (w 0x6b43de81ad02aa 0xbc44c41a182aa 0x1dcc096874300c6 0x11a40a1847d0952))) (q (q (w 0x5e415688e304ca 0x15c42d188590faa 0x16c43f685ad0aee 0x1ef40d081550b86) (w 0x1c12017c1ad02aa 0x1b14360861f0dca 0xa0c4a1871682ab 0x86e24e8b028343)) (q (w 0x9e2170c3b30e15 0x34c2ca823909da 0x94c09b870487ef 0x5e41fb87cc8823) (w 0x16b42d888090fc6 0x1ec43fd85c30b2e 0x2a82017c1ad005e 0x20d43f941ad8b2a)))) (q (q (q (w 0xbc2e1885b0b62 0x11f62a084b2805f 0x962251c32106dd 0x174c2f142438486) (w 0x2354266840c8997 0x1b3c364861f1182 0x16541f680d31106 0x133628087bc881b)) (q (w 0xfdc14681a311a9 0x68e2ca85ab01a6 0x902146c2b102dd 0xfde2f082e90a5a) (w 0x137415882ad1595 0x8c423144ed89b6 0x16b434d44638a4a 0x13d62d688590b62))) (q (q (w 0x20d43d7455d8b86 0xeac3e5456f8b62 0x10142b780e50556 0x14042d88597084a) (w 0x39601785c30aba 0xcbe27f832f0819 0x1fb419782ab0fa9 0x10142ae80e5099a)) (q (w 0x16c42cb802f084a 0x68c1c740e58b86 0x68e0ce87e504a2 0x6742b8866f0831) (w 0x1f2c10087ee865f 0x15cc2b881a3065e 0x13a44bb41a38b62 0x34c11c86d104f2)))))) (q (q (q (q (w 0x118c35b432f8b2a 0x1ebc3f7838f8b8e 0x165c2b98405065e 0x68c27a85b10fca) (w 0xcbe01785c301ca 0x15c43df82010f59 0xe3c15587d68757 0x15cc21284050756)) (q (w 0xbc07281a3065e 0x1a5440440e58b86 0x170c2d887e30b5a 0x1c1c3ed40e581ca) (w 0x109428087c30556 0x169c20285150a2e 0x68e2e185b10fe6 0x1b2413c84e908a9))) (q (q (w 0xfb411c81ad0d06 0x1f6a0d6c0d30b4e 0x68c43281ad0402 0x170c2b885b10fe6) (w 0x1454405892f10da 0xbe01780e50a2e 0xcc4072c5410aa9 0x174c2ea870d00fe)) (q (w 0xc3c5658a870f52 0x130429284db09ba 0xc6c15885ce8347 0x136c26e80351596) (w 0x137a100c4c10a4a 0xc6a18ac31502ce 0xcbe0b3831b8b9e 0xe3e106824d158d)))) (q (q (q (w 0xc3c04a83e10aad 0x137426d85d30662 0x1ef42858856812b 0x10662a785250757) (w 0x1dfc2858a910f3d 0x1062266c13b0282 0x137e19885430bfa 0x6f2274c24b158d)) (q (w 0x25227ac9070902 0x14944e180250af2 0x15762fe8858812b 0x137426d82ad065d) (w 0x1efc26085250402 0xc6c26d42019032 0x1304548852502c2 0x140404a886882c3))) (q (q (w 0xe8c2ab431b8f52 0xcbe292825d15f6 0x4ac42f821b0ef1 0x15be0318a5a8437) (w 0x1d24362863915d1 0x1de442f812d1202 0xfb410d87610e3a 0x19a6017861b8b46)) (w 0x6ea337c49b10bd 0x19bc206853300ae 0x168c43a872b01a6 0x377))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,1805979735667294212),(4,1026920227353051177),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,139103590383803),(22,84930876043463644256976904),(23,1139547600761561152),(25,8449563658843757912233),(31,9335178503470605254818),(32,59488956659663841706005026728650768388),(33,13208413748962577801223),(34,3088392),(41,1107994922022486151),(42,74960337616136971368841336),(59,1788082988123496479),(63,1117012568382709880),(65,30239120154632),(66,9961593115210722435078),(67,4422080338314117699579800034803847),(74,9335083936125573103778),(79,12544308438262509395987),(82,9150409306713055330424),(91,8449599696438547423365),(95,76472380379407893694480530),(107,68627683121562325692598760503062749203),(110,212945636025492529259076435972),(114,127007553347760),(118,76473634929162033890295970),(128,389329884951174371177438964367626783047694),(131,75564874335441879278280851),(144,136904633532470),(148,87415469604880),(153,51177630859696522518938014279056539652),(154,8707903660213745164501),(155,139102985756733),(156,1130524467044843668),(163,89464348029149190027550728),(166,69823362190028924658139286),(169,10773348932546904498180),(170,12581165904211053289513),(173,1139536614974136489),(176,76473081517828225436713129),(180,810742502202318980),(181,1026915284316102788),(182,1026919682362613892),(183,1026919682631049348),(192,59488916131983744046693912907222417414),(193,262474118076930293647676858374),(194,12214804534),(203,819750800968704134),(204,1035923583082487942),(205,1035927981531652230),(207,105565330874422),(208,609136019684333936175377432744),(209,5132063717807273762735238409420920),(211,1040453574143418569),(213,139102516781244),(214,302089107688868350873332801589),(216,252563344724350999821138575364),(221,74959636356083712405200949),(226,106113408958494),(227,1769972931565568044),(231,954875284611965077),(233,864795044384989340),(234,3514390),(236,102266259734690),(237,1387137825576951849),(240,37480722203628425615786021),(241,9076667379610442629270),(243,139100369068205),(245,131407076245678),(252,7261870196598804012843447135625254),(254,11437512780695877312527),(256,5131974576753941799110387325239336),(257,89767022214937607485693993),(259,125732343802867218601263118),(262,869299743725289634),(268,9076838540037124907174),(269,74960521966450580833099861),(270,9150661547879103561848),(271,32038895664264827462058000),(276,102266461036706),(278,139102180974737),(287,2941239),(288,869299742987010207),(289,3457034752924249220849907083382167543126048774),(297,169328817643556),(301,287229896621907367363218743308),(302,139103590645948),(312,279253416017051656),(313,1396149973036613654),(317,819741999438938135),(318,16912908340),(320,104465886920854),(324,1107989974220185750),(326,76472970675221550867980420),(327,1270082716897075218),(329,12885893184),(335,12080586804),(336,869298643609600157),(338,1139514621721690274),(339,1139514621251829917),(341,76473745533060883294789696),(343,69520355917830426748854436),(348,160630891506385709763584599651670213247031),(355,14610298741271156064322),(364,69822218365786218780942486),(368,51177630859696522518938014278855401478),(370,8707894651362471149736),(376,1382806833200303608436959859097684952037629974),(377,887298196832829572),(378,7342691439533838475398),(379,950348591616016516),(380,124804368744580),(388,11363716822490753155077),(389,125907236053116),(394,1031448572972146821),(397,5132063708739001891465280147480617),(398,1026932878649892996),(399,1026937276696404100),(400,1026937276964839556),(405,17614096576439607659686152916426702852),(407,9335083942172551413916),(408,106115355779234),(409,11364333886019655467061),(410,12617949347),(419,344406965306812296297532448995012208402454),(420,4990042280206309504225034221305990),(421,1035945575865442438),(424,1139536614571647133),(430,89464348038150891455676424),(446,11437301115362016935943),(448,923326993851793540),(449,1139531116745236680),(450,1022574139598789428403421913126),(451,932334193106534532),(453,135802303979684),(454,986377388634980484),(455,69822587350210587676393619),(456,119860593524899),(460,110512261349521),(461,247610980104290664207699984388),(463,135252682399907),(469,1026913082138239072),(470,1067447680156934276),(472,108203214755541699263078479),(473,1387137825308483613),(477,139103590645956),(479,135805525598404),(483,9076770979996205965462),(486,2040023),(495,12101532540045925842961),(507,76473782331960244063977631),(508,14757800630218742456338),(515,1387199400644091954),(516,186923151433796),(518,292185587300780317980792119349),(519,287229897544375185335105331212),(520,7221300466436869591622176962060324),(523,129757808558254),(524,76473339533530282561708128),(531,1040435979809554582),(533,1540282755446259734),(535,11437512786193771044886),(536,1265563178176659478),(538,999917878962077846),(541,7969952822025367494789),(545,1139547607808778304),(548,42041865882179839850792174796755607605),(551,1135037963283333292),(552,869298644079460514),(554,1540278906820018231),(556,8523368657784919367830),(561,76473007717343880562614441),(562,986407079945396372),(567,1139516821281816738),(568,65894390187793823386845316),(573,169335864131637),(574,127007486165158),(576,869296994543542434),(583,9335169515514481582200),(586,1040433780048076967),(587,7859209291242790887558),(588,824246153117728864),(593,564564738657337360201624387716),(594,12618104421206981230623),(599,14967029918),(601,130857387475110),(602,968391031363379333),(603,15436906723),(605,1035947774888738918),(607,1031445275377049801),(609,972891882211819653),(613,139102986657980),(614,1139503075641204841),(619,14462598659849064669190),(623,5132021616359556236369240242724969),(628,1040435980078080166),(629,886400735498763035597402202185),(630,76473265985276658643869864),(633,1108012517094187174),(634,869296994006646920),(636,1035953266741813289),(648,522465391235596343),(649,9335079442971306139816),(652,11363649245956354228265),(653,1927607168887849064),(654,262463237744594295481530769412),(655,1540284404713701431),(657,1639378441399271468),(660,125909249401001),(664,626466879220458551021313228932),(665,4353854987594887249928),(666,1135037413527748780),(671,1648378493358686254),(675,1076486768806142126),(680,8707899145068238733486),(684,1860050971695439894),(686,15436030054),(689,69521204585161854402232454),(691,68916741666351189388239046),(695,468400752277356561),(717,13208413752811003355174),(738,16711868617),(742,139102919237789),(743,139101979844796),(744,8154438278809367519410),(760,106109314777116),(761,13909313449923613081608),(763,2393586806745581217320865332912181),(770,1751936540138848260),(771,7969952822025031950483),(772,1769950938648330244),(773,1787965337157812228),(774,103366241173637),(775,995412079304810661),(776,1823994134176776196),(777,2150158270771006118234128973406212),(778,1950106471568433205),(779,3514711),(780,128452426897000134244352014),(781,74960521799799250463662121),(782,3514653),(783,3547445),(784,15237542059880044871702),(787,1067478469435760772),(788,3318031),(789,3481873),(790,16711852233),(793,66801010733996155004666020),(795,3514649),(796,3547417),(800,3416349),(802,262470492037476332793191841836),(803,3547421),(804,963857187447693335),(805,3514655),(806,3547423),(808,981897982156013608),(809,107598678076773038438522916),(812,102762974766786574360920101),(813,3481897),(814,846844078439378445775355019286),(815,107598678058758090038738980),(816,2393581855892524277896355246432294),(817,12214837302),(818,1783483730447679532),(819,1819512527466643500),(820,626455994976809262548049633321),(821,76473819473163965187981432),(822,9076761955202617335966),(823,136347495686231),(824,14942340130748496445506),(825,126035018231867610875183154),(827,2531609),(828,3449141),(831,11474343210751126437896),(832,9335174022961527431336),(834,3449143),(837,3547447),(838,15237433991081509568534),(839,1265559329550417975),(840,16710942816),(841,18791194655),(843,9076870067985376272585),(844,544999333566275615),(849,3481929),(850,1062963875161702575),(851,130568490055422470280331314),(852,1026900988382969956),(853,14610298737421724516418),(854,900800198816596040),(855,954843394345042004),(856,864771401797632064),(857,421967749342159459622661963987299036446724),(859,9335174023513498091720),(860,1134987379439861884),(862,2810167),(863,3449173),(865,3514709),(870,103366241001619),(872,6308121575647700780568141032341526),(873,8412526042313049579686),(874,963850593599782998),(875,1531279404817883141),(877,104465885880343),(878,1035908187637710950),(880,80273342496864),(881,7121289989798959087778),(882,3481957),(885,2941225),(886,139105000005852),(887,2924825),(889,1139536614974202029),(890,125908041703600),(891,31435797993673398306619428),(896,657604719426961424),(897,11275280424),(900,252559716987521837668862312452),(902,1117012568181407864),(903,1040455772025577638),(906,3481959),(907,74357424264358147099312296),(908,9334921796642577653922),(910,5839167519),(911,4464643547772372820018),(912,531476438915391510),(913,3383679),(914,108207347177530716070912096),(917,9150346227178059522133),(919,28790415415),(920,106113408417808),(921,8486403092793753395252),(925,153937466810376),(926,8052963399303364416785811996065796),(931,16644022392),(938,959366238378991749),(945,869295345544487036),(957,6936791018916199809172),(958,12618104435501102194710),(960,522446697188851734),(962,954875284611965093),(965,1540340479806816311),(966,206716307046453),(968,139101979811997),(970,11364333886018044010549),(972,1139531664957284500),(974,1139547609687924917),(976,36573806527536961952342057),(978,12618117933655130808342),(979,12544348983854101094485),(981,129756131041456),(986,125356406153333),(994,522468140149022742),(1006,16710893622),(1010,1491011),(1018,2039875),(1022,8412616116501197168692),(1030,1531279404348096585),(1033,93393799696301145501483044),(1034,968391031363502228),(1036,1035937876733272169),(1038,1026924081684324520),(1039,15301812324),(1041,262468981064678267941168398340),(1043,1116972980930379896),(1044,436895897662758934),(1050,53332153114679),(1057,981901280825409620),(1064,981902380337037398),(1070,126456051982423),(1075,1572989),(1079,136899667476508),(1083,11812544675),(1084,136902620020790),(1085,76473302716614328085455010),(1087,12618036868861838114889),(1088,3375126),(1090,3416421),(1091,423386198426435592),(1092,3800466176181677662239),(1093,1387155418501275701),(1094,3383639),(1095,3383607),(1096,2547993),(1097,531458844581601302),(1098,3456759802112509794809503356636015011421011972),(1099,139103590695075),(1100,18791194679),(1101,136905774383158),(1102,139102986346669),(1103,10367601645863683375126),(1104,1540282755446104086),(1105,11437512784544503603222),(1106,11437373172956055117855),(1107,9076798001593970114583),(1108,414377900465627158),(1109,14093843957549575594046),(1110,1067452076055625780),(1111,139104798736604),(1112,99135754568056224505733137),(1113,8006751685094735937600),(1114,2531613),(1115,27807249431213007027019788),(1116,4464535452037144952900),(1117,129757876101284),(1118,31133566520765789206003734),(1119,2548021),(1120,3416405),(1121,139103590695108),(1122,9335025395928628043977),(1123,8191327264457543114887),(1124,1026887242541228128),(1125,1585320401255923739),(1126,135802303979668),(1128,7969952819276588228756),(1129,3407880),(1130,1387155418165714980),(1131,139104060145843),(1132,972887478728573000),(1133,138555109081185),(1134,1139511323186667653),(1135,117110606307475),(1136,106115624304809),(1137,1139548159443738805),(1139,436895897662758920),(1141,107598678058756988312379428),(1142,1139548159443640477),(1143,9335025395928627650708),(1144,3416373),(1145,129757876101316),(1146,139101979771037),(1147,1265575270992486450),(1148,2793781),(1151,287233524912201906522698580004),(1152,12544222866021097578525),(1153,855784546259771542),(1154,106114214822024),(1156,31133308234815862091456550),(1158,3383655),(1159,139104194699472),(1160,1531287650685190195),(1161,12885893216),(1163,139102180974761),(1164,4464391319254735290390),(1165,968374537145335958),(1166,106114214838408),(1167,16711999704),(1168,1031448573777617060),(1169,10921269651312637935624),(1171,1387172462475051061),(1172,136905708183753),(1174,1031427681043259565),(1175,2040039),(1176,11363716799950899028004),(1178,11437512784544503603238),(1180,16711868629),(1181,1400671166997774358),(1182,31133418915280304348766246),(1183,3468379737511575330854),(1184,1108016912255041711),(1185,106115489980583),(1187,1531287651155091507),(1188,13909367499717016461348),(1190,12101519016052702871593),(1191,12618104422856248672275),(1192,153934379532305),(1193,117658348167263),(1194,103366375415972),(1196,12618036865013211799574),(1197,12101532526851584983081),(1200,2531336),(1201,1387155418031472676),(1202,531454996156506134),(1203,3691421727),(1204,105565196656692),(1205,2695176),(1206,92368641007625),(1207,11437445230550092947487),(1208,105564391350312),(1210,9076770979996407218326),(1211,47834460635191),(1212,26297162157928486757777430),(1213,138551351017569),(1214,1950105371452784676),(1215,522468140014780438),(1216,229254349103172),(1217,9224227824150620070042),(1218,1265575270522699812),(1219,116561118240852),(1220,1031448573777313925),(1221,89464237222577360865640456),(1222,1265576920259928114),(1224,10920927395334150496294),(1225,963862685744357416),(1226,12618036868861838139414),(1227,79171279986697),(1228,972895731307806868),(1229,36574359943365023043649589),(1230,15973589168),(1231,2433032),(1233,1540287703248609311),(1234,124825649627337670324174870),(1235,954848893044170884),(1236,23018520584),(1237,3800421132486003834888),(1239,1531279404817883209),(1240,9150553435095270719608),(1241,109960826789897),(1244,71937838568131166416920721),(1246,1040435979809603759),(1249,139105000005820),(1251,1139540460714762404),(1253,124806717800596),(1256,2393596711475411674350242536931350),(1258,1040435979809628310),(1259,1139536614974324900),(1260,1031442526463713481),(1261,13208332683068834390054),(1263,139104932954332),(1265,1108016365720871110),(1266,869295344537821334),(1267,1130533264211607716),(1269,2039991),(1270,9335079442970970595496),(1271,1787965339640979460),(1272,1116998821131255824),(1273,139104932896988),(1274,139104060407987),(1275,7932901679850289528979),(1277,544994935452770340),(1280,4280068014048962846742),(1281,299617157098853683939135242248),(1282,18790735891),(1283,4280059002999739441183),(1284,139102986404027),(1285,614083549412826601206813065336),(1286,180875837481028),(1287,3088695),(1288,9150589481488032718968),(1289,138551887667272),(1290,9224480049372071608498),(1292,153936527171606),(1293,1396180759362314271),(1294,990910129817329812),(1295,16644571233),(1296,9150553421901131186296),(1297,6896306499370943028834304690012164),(1298,16912425056),(1299,74960817064825511073480744),(1300,8523395679932775022793),(1301,126041880375620437686001705),(1303,9076798001594171465878),(1306,74960521975457778678505545),(1307,108203214755541699464142895),(1308,18790817797),(1310,1139516820879220884),(1311,107598678076773038438522948),(1312,1139516820879220900),(1313,1513259508011958288),(1314,37480722140567033904218156),(1315,990910129817288852),(1316,905332389907144840),(1317,12101532530700077023273),(1318,108312969494662),(1320,990910679573217413),(1321,1531277205324726301),(1322,1040449725718405270),(1323,968378385771700374),(1324,76170185763930494244798588),(1325,468400752277356552),(1327,11437512780695877238815),(1328,74357719596934553157623974),(1330,1108012517094252719),(1331,869298094457880751),(1332,869298094457880735),(1333,7969961829224622252167),(1335,999917878961578119),(1337,8117540287063193264261),(1338,1387212596864000050),(1339,129756399526064),(1340,9076870067985174880457),(1342,1071983720075550921),(1343,8449559153044570308740),(1344,1139540462862344349),(1345,1139548159443738781),(1346,8449581680390569533588),(1348,1396163716931960863),(1349,2809878),(1351,292182261315754679271159971862),(1352,139103590695076),(1353,126039777491838627939500082),(1354,262470492037476332793527459884),(1356,130855843733649),(1357,1139528917520589001),(1358,972891332455989384),(1359,8523368650087397916807),(1361,1387172460931506229),(1362,129756332302505),(1363,9334921796642577686697),(1364,990910679572709523),(1365,1693419988130267191),(1366,1693419988264484949),(1367,114363102265519),(1368,1071983719337238694),(1369,136903560691912),(1370,15839387824),(1372,129756265054383),(1373,129757741736132),(1374,122610379243678),(1377,107598235332395619655786537),(1379,1040435979809603750),(1380,8412679160296561352741),(1382,71335072983966311997833381),(1383,8707894651363075195048),(1384,1139536614571540648),(1386,1693419988264484917),(1387,846844682976075229385384714262),(1388,1860038328989499447),(1390,1139540463332106397),(1391,545000433883349014),(1392,881448370657337264749968695332),(1393,139102516584605),(1396,18790817809),(1397,28790038545),(1398,139103724937380),(1399,51682885673015),(1400,292182262238213482896630792214),(1402,1139536614974202025),(1403,119860593524832),(1404,262470492037476332790507159556),(1405,9335115467371016847516),(1406,11363716822490753155113),(1407,96768366002309),(1410,1022421581635739802),(1411,1396163717401862197),(1415,89464348029142593159110664),(1418,119860593524857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652165,get4 s2652165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11263fb844910bd 0x1f1c01786958376 0x19a601786690d37 0x1de234ec66f15dd) (w 0x30406689d505aa 0x1a74234897f0fee 0xfb443489ed0b22 0x28c21346c7805e)) (q (w 0x1a743fb8a3d017e 0x168c01784050436 0x86e34e87f6817f 0x130437980bf041a) (w 0x2fe01787a90d8e 0x280453480cd0ef1 0x5ac2c8846903ce 0x1b1e520886913da))) (q (q (w 0x19a43ef80bf10e1 0x217a05fc19d005e 0x168c01780d3068e 0x2a9c1068ac6868f) (w 0x1fda373c245031e 0x1ea41a3c6e7068e 0x1f7c05f87c7005e 0x2fe01788710cd2)) (q (w 0xab430dc61b0fbd 0x1bc601780bf0cd3 0x2bfc3fb838f144d 0x125424081bb09ea) (w 0xab43ef86f10f8e 0x1ea405f82b10546 0x2fe0178871106e 0x1a720ddc02f0c35)))) (q (q (q (w 0x254363438f805e 0x1834017819d0f52 0xe3c3fb866f048a 0x178a1c7c1bb005e) (w 0x11a436484e71526 0x8e4500899515e2 0x16542d383ed01a6 0xbc43a872b0892)) (q (w 0x832224c02f0cde 0xba410d8495954e 0x1ea422487df0462 0x20dc017838f0f8e) (w 0x19a405fc0bf005e 0x1a543ef421b805e 0x86c3e3802f055a 0x215a05fc02f017e))) (q (q (w 0xe3e417821b812a 0x67426644498a16 0x139e2ce8720899b 0xc2fe84cd0891) (w 0xcc42a184188893 0x17f4266819d0aba 0xa8c23780030a0a 0x106600184cd0892)) (q (w 0xb543b944498f7a 0x334266c7ed05d2 0xc206823109ce 0x1ab230dc38f0b3a) (w 0x19a600b800d0026 0x17f43ea861b0891 0x186e20c87028893 0x139c34ac0d30fd9))))) (q (q (q (q (w 0x186c11882e9092a 0x21da224c4490bfa 0x186e3bf84e78462 0x222a224c4190892) (w 0x19ca0a9c8d502a6 0x2c1c48c86830992 0x34c2ce85ef0bd2 0x162400183ed0472)) (q (w 0x126c34ec7d50993 0x126c3de46c98892 0x1bc411884cc8de3 0x126c25484190d92) (w 0xdf40d844cd8892 0x131c183888f01ae 0x14444bb82bf0c5e 0x1ef411882e91132))) (q (q (w 0xfb413780d30fca 0x129c24d85890b3a 0xba206bc00309fa 0x1bc411887ed092a) (w 0x10641c784cd01ae 0xe7a06bc4490936 0x1e1c2da81b185aa 0x13f4264837d8f46)) (q (w 0xe7e25487650006 0xe7c253c8970f3d 0xcd41cfc1410f06 0x35e05f844901ae) (w 0x112627e84df0f81 0xc2ce840d053d 0x131e0c386d2853f 0x1314263829f0309)))) (q (q (q (w 0x126c34e87ec830b 0x112424084c7030a 0x1f520c2c003098a 0x17f4367861f1116) (w 0x1fba14fc0d30f4a 0x26a43d24449898e 0x240c0de80c100ae 0x84c10785fd0fda)) (q (w 0xa7c22485250a9e 0x21942fb87d6853f 0x6b2224c26f0fca 0xc2ce85f70a2a) (w 0x21643ea826f0fca 0x1124292854f0a86 0x6b624d859d0bd2 0x240c57f84990ee5))) (q (q (w 0x6b43f6820d030e 0x6b614f84a90936 0x6b214fc67704a5 0x11bc0c287030902) (w 0xab415182b1052a 0x13f4206837c830b 0x1d9425380030b3a 0x5043c1839f0e3a)) (q (w 0x35c1568419030a 0x6ec34d40bf817e 0x22e206bc02f0fbe 0xc299835906aa) (w 0x1454339418581a6 0x17a458386830da2 0xfb411c81850bde 0xc28485890b46)))))) (q (q (q (q (q (w 0x61613787e501a6 0x6b62a7854308dd 0x22b4118816182c2 0x17643c187fd0fb2) (w 0x1fc429281608377 0x15720b0c2310fde 0x58439080c1029a 0x5362d18425080a)) (q (w 0x5043cf85310615 0x5862ec800b0276 0x8040b085030299 0xd3400185090a1e) (w 0x150c42c414d880a 0x7142a7832f08de 0x126c11888570a4a 0x6140b0814d0952))) (q (q (w 0x142428182010376 0x101406b80030a1e 0x14ca06bc0bf069a 0x19bc06980690b46) (w 0xcc20a6c0bf005e 0x8341748185804a 0x29043d482ad02c6 0x6ec33786c68377)) (q (w 0x5343fb82450c1a 0xbc06b82ad033a 0x13fc1a38870829b 0x1f1c395803310d2) (w 0x2fc1a68405029a 0x1ea443a80d7055a 0xd3c4bb414d805e 0x218c37387ef0a22)))) (q (q (q (w 0x101410081610066 0x143c2c482ad069a 0x53400185030a12 0x11f2001c0bf01ae) (w 0xa4c40740338672 0x1db2001c003005e 0x1e2406080cd05b2 0x2fe0608126805f)) (q (w 0xa06bc3e101c9 0xce407640e58c02 0x1ea42e985db0e1a 0x53624385e2824f) (w 0x217a093c571024d 0x14b40ec416181ca 0x175453285e70377 0x217a0e2c5e30af2))) (q (q (w 0x150453c42018c02 0xb66104854e8527 0xb62185c5010ca5 0x2b3c4e142d9841e) (w 0xcbe29285710ae6 0x79426e43398b86 0x3943de434785ca 0xd560b884b2869f)) (q (w 0x15e42ea8a6503b1 0xdf6191888686b3 0x136c26e85cf0f09 0xe7e29289c30af2) (w 0x1036376857905c9 0xa54290881304a9 0x10663188ae884ab 0xaea224c6bd0859))))) (q (q (q (q (w 0x16cc34b42918522 0x11f62808ac28577 0x10ba243c58b1555 0x50444b442f8b4a) (w 0x129e2c58aa28933 0x208a264c5b514c9 0x77452244cd85de 0x12961f984a483bb)) (q (w 0x13aa184c5930611 0xbac1cd44dd8b4e 0xe6e09f866c85d7 0x252226fc3350ef5) (w 0x169c1c244eb8b2a 0x14c62d389d0870b 0x23fa0fcc17d03f1 0x164451145338b22))) (q (q (w 0x1060a580408abb 0x137215bc2b70d99 0x164c10144dd89fe 0x7e62d481f88407) (w 0x1ada2e7c0690e75 0x1fb22edc5c30ae6 0x1cbc34445f781ca 0xb0442c817904e6)) (q (w 0x24bc00180d30c02 0xd3e1a789eb0bee 0x178c2f385d50375 0x2aba153c2a70377) (w 0x3943ee45f787c2 0x145c28a86a681cb 0x2bbc58382f10d16 0x168c1f682390b2a)))) (q (q (q (w 0x180413787e50582 0x176430087d501a6 0xae2178c0e50006 0x14444bb8aef0772) (w 0x1f942d588570b22 0x180442d82c104de 0x170c2b98af50006 0x3961a782f101ca)) (q (w 0x1f6215cc06501f1 0x196c02042f1925e 0x3940b0434f921a 0x15c42be828a81cb) (w 0xee657f80a482c3 0x18ba11fc23f09dd 0x8240cb45118c42 0x25e2019c03301ae))) (q (q (w 0x34c2d586610ad6 0x36c2248a88832f 0x9ca104c5ab0952 0xa9426f42738cfe) (w 0x1efc27e87c08893 0x141442c44f989f2 0x17fc00145158f7a 0x1604142400381ca)) (q (w 0x2b3445d40e58ae6 0x232442c45178982 0xa9450481d88c43 0x142427e88328ca7) (w 0x20c428188628cc3 0x3417c46618cc2 0x178a336c013002e 0x2214208466f8af2))))))) (q (q (q (q (q (q (w 0x3ca208c14b11e2 0x31c3c0467f913e 0x31c33f423d847a 0x10c407940c787ea) (w 0x19fe4788a2a8863 0x14945688135088d 0x12243284697923e 0xffc47746518906)) (q (w 0x1044469469b8162 0x1a9e2468a808d3b 0x153c1c183170439 0x149422584db068e) (w 0x19720d1c4c10346 0x18c431788f1111a 0x26240188422843b 0x14ac1c843478632))) (q (q (w 0x19bc2da81c50526 0x7162f185d30bce 0x443a6848d0d5d 0xa2a1c1c0150016) (w 0x142c33f465d846e 0x1ade4cb80f88d5f 0x6dc57f81ed02dd 0x120c244870c8d7b)) (q (w 0x174c462870c8d8f 0x120457f46c98af6 0x279414180a50496 0x1ea40c785b505aa) (w 0x8c443d8556814b 0xa5c14d86668903 0x94c0a781328ccf 0xc2418188ea8267)))) (q (q (q (w 0xe8418e414f82a2 0x6c60d8839a8d9b 0x1c221cdc02109a5 0x2c441344d387ea) (w 0x10b416484d28da3 0x16ac4468ad90d1a 0x134e069826f0fca 0x10be317888f085d)) (q (w 0x10ba369c59315f9 0xfd4121442f81a6 0x126c162842d0ab6 0x9e40bb826f0fca) (w 0x223458382390b56 0x18c431788f1111e 0xbca0bbc87501a6 0xc5c1c88013002e))) (q (q (w 0x64c15342438632 0xbf41954317827a 0x147a195c36106be 0x223434684d3008e) (w 0x9ea023c49b01a6 0x36439e427b81a6 0x5cc49a40d98c16 0xf1400941738592)) (q (w 0x8e428c43618742 0x146647886d289a7 0x1032373c5f70d8d 0x1b9c29280950562) (w 0x254151833108de 0xb9c35246e78f52 0x832173c46f0bba 0x1bc617485570a5a))))) (q (q (q (q (w 0x14941888abb1509 0x120c1fe841a8de7 0x5e428880f28df7 0x154a382c0d30472) (w 0x19dc25347078786 0x2b64440470981e6 0x1b9c434470b81b6 0x1c2e165870a8e3b)) (q (w 0x95a395c49b0ef2 0x18bc478888d0efa 0x8e406980f30c62 0xf6c04280968e5f) (w 0x1914314805d00ea 0xcb41f986670d66 0x10ac21682c902fe 0x223456c868d0c56))) (q (q (w 0x3cc3178635111e 0x1cbc14d8297018e 0x4ac09687610e92 0x8e424d8875104a) (w 0x1cac02ec0d30232 0x95a03ac8710b46 0x223421688a10ab6 0x3cc318862f11e2)) (q (w 0x2ae204bc0cd010b 0xcc423786c70bba 0x10aa08cc7a90546 0x1a7c36583850db6) (w 0xa5404b432d8d46 0x245a314c7790936 0xba4363820d14ee 0x1ea4118887b0bce)))) (q (q (q (w 0x20dc369871c8c57 0x23c444689a31142 0x1f1c07986310c5e 0xf42322c0cd04a2) (w 0x1514045833b00fe 0x294438682f30c4e 0x9742bd85d30836 0x2a0434d82a70bc6)) (q (w 0x22e3d4848d0f22 0x1de4314862b0c89 0x18a6438849b0b46 0xb540c383b91205) (w 0xa8c198846f0773 0x156c43f469f8f52 0x18bc478888d05c2 0xb8603480f90c62))) (q (q (w 0x1044365c4190e91 0x1b9c434812d0a02 0x21406882e1106e 0x21d441282510232) (w 0x7cc1598761052a 0x4663e387a908de 0x28dc0ee469f8d3e 0x19fc369856f0476)) (q (w 0x1b9c18d88690296 0x12e41ee83db106e 0x18e4478890d0dbe 0x176457486310c5e) (w 0xc6e23487c704a2 0x14041edc4110831 0x1d2418d825d10d2 0x1a7c31587c7025a)))))) (q (q (q (q (q (w 0x21c403a87f70c52 0x1de203ac49b0b46 0xa5424d85a3012e 0x29439787f6812f) (w 0x19f457587488833 0x52c0c982531372 0x68c39788690fee 0x1f1c2a18251084a)) (q (w 0x149428b456f8832 0xc94236832a8a2f 0x22c41af84b90606 0xc0e286806707ba) (w 0x11bc198856f012d 0x1ea42d182950546 0x126c38540978936 0x4c404c81bc8657))) (q (q (w 0xcac3fb818f0902 0x22c11887790f52 0x22e04b8425095e 0x1a4c2c9814b0439) (w 0x10940d180cd10d2 0x71a04cc7c704a2 0x81429f86fd0766 0x10b41de85650bea)) (q (w 0x185c396811f0856 0x1a2c07e88f10c96 0x229454786830d12 0x3f611c82cb01b6) (w 0x126c3bc808b0131 0x416481828117 0x18bc0238ad90d1a 0x106414d829701e6)))) (q (q (q (w 0x674272849b10ea 0x605287f701a6 0x296069817701e5 0x1b1c0b8892301ad) (w 0x20dc06081c50516 0x1b4c18182371142 0x223432d86a30dbe 0x18bc31a863911e2)) (q (w 0x1d240318ae90c62 0x1fdc2da82d5025a 0x21a4063814b014a 0x209412884250346) (w 0x1f1c095876110ea 0x4ac3b08001014b 0x126c03a80970116 0x1d650f85fd0b46))) (q (q (w 0x36c58381d50d11 0x25e24d86448117 0xb2c06d893b1149 0x61c1cc813082ef) (w 0xacc237872f0fee 0x22a0c1c7a9052a 0x60c31587f70596 0x126c21280970896)) (q (w 0x126c07e408b8ef2 0x178c2958126812f 0x60c06b86c70bce 0x21c422580990462) (w 0x168c21287790116 0xee408c408b8936 0x15bc39788710fee 0xa54151846f0662))))) (q (q (q (q (w 0xc6c1ed40998f52 0x21c4280812d0e92 0x29624d87c7014a 0x21c402e862b0fed) (w 0x1d8443480a50002 0x112c04c812b012a 0x17f43d4849b0116 0x287c03a84250b46)) (q (w 0x194c2b882188003 0xab4471889d0cde 0x1a2c4468ad680bb 0x16742df871b0e22) (w 0x22e0ab826480eb 0x22a04cc63309c1 0x23841fb82410afa 0x5aa045c2ad0462))) (q (q (w 0x20da052c1e7030a 0x135a07ec74900ca 0x182408f853b0a72 0x18c325872d0bea) (w 0x15941fa805f00b2 0x82404186890d16 0x334165817912de 0x1b1c1f186f08233)) (q (w 0x8d4174820d113a 0x209408c87f70262 0xab43bc8ae30f52 0x150c32941198f8e) (w 0x35c2aa822d0d8e 0x1a411a883707d2 0x18bc4a880f70e92 0x12743d482cb15b2)))) (q (q (q (w 0x15042a94127819a 0x834363852d07c6 0x65402982e900ba 0x2ec0988827046a) (w 0x28f412285b50166 0x46443881270fee 0x1de424e87a90f8e 0x238a029c2ad15c6)) (q (w 0x46615686c70cd6 0x21a093c06b010d 0x5741e88827009a 0x72410982110492) (w 0xdfc26f826704da 0x73416e41838712 0x1ac04381a38392 0x60c05980bb104e))) (q (q (w 0x4641bf838907c6 0x8c44708131092a 0x287c25782ad00a6 0x2b8c3d484250b46) (w 0x14e00085fd0fbe 0x1a34317895113e1 0x2920c1c0d302f2 0x29041228a690c1a)) (q (w 0x172052c2ad0116 0x1b7c0b884b908d2 0x3dc31786390d1a 0xf841f183c11366) (w 0x1a3202ec0d307a6 0x221c317832306aa 0x8d43a4806312a2 0x21c42a0805d0aaa)))))))) (q (q (q (q (q (q (q (w 0x2943fb80d30306 0x22c08c849b0f8e 0x1ea43ef8053143e 0x2632000c0010bfa) (w 0x14e04280f30ac2 0x1edc02ec32902ed 0x25c3e040858ece 0x165c3bb875f10da)) (q (w 0x1dd402e8830812f 0x254c14a872e80bb 0x187c3694119884a 0x164c0a5830b0dd2) (w 0x21402e81838472 0x123429080970c5a 0x254c08c85e30bc2 0x16b42cb8571084a))) (q (q (w 0x21614a805280bb 0x148418586ef01e5 0x164c0a580850bc2 0x1fbc3f887af019a) (w 0x16c42d6805d0ed6 0x17621289530ae2 0x25e07986770da5 0x170a08cc3e305cd)) (q (w 0x24bc431405d80ba 0x17619c805c838b 0xc240fd86b3008d 0x23c4447868d15b2) (w 0x31c07986310c5e 0x1cbc14d829701a6 0x264c3e1874f0f7e 0x1f9411c85ab084a)))) (q (q (q (w 0x16ac382404784de 0x24bc04b8862838f 0x8e402380d3038e 0x27ac3d740478256) (w 0xb8431687e6838f 0x11bc04281f301a2 0x1fcc3c387e5052a 0x2ba439c40858936)) (q (w 0x19fc31880d1825a 0x1d4404285e10a42 0x170c28085710b62 0x27ac3f74085838e) (w 0x87a042c047010a 0x6bc181823b03ea 0x1a8c36f86d303b6 0x18d431c88f10cb6))) (q (q (w 0x1b7c18141d58c62 0x126c31a86390d46 0x2084436883301f2 0x4b449789b30e8a) (w 0x7140a58593047a 0x21444d892910de 0x1740958047038e 0x1a44d540478672)) (q (w 0x33431682f10f9e 0x4b439b405d8002 0x5e4346862f12a2 0x292a042c2f101a6) (w 0x140439b83dd065a 0xb5409687cf0e66 0x1f2c497862d05e2 0x126c02e8769010a))))) (q (q (q (q (w 0xce402387ad0fae 0x180440340478002 0x216300880880bb 0x180424d89090ffd) (w 0x24bc316808502f2 0x71602389710002 0x18043b688890ffd 0x27d412a85e2838f)) (q (w 0x164c1458161046e 0x276c375898a82c3 0x23c4442814e83b7 0x3e433386310c22) (w 0x169c3a982e1018e 0x1fec40585010b26 0x1a40ed817502f6 0x5840608886829f))) (q (q (w 0x53c24682a705b6 0xca403481db02e2 0x180424d87890ffe 0x42d88929038e) (w 0x53e28084bd0296 0xa2c060849b00a5 0xa440b480070332 0x270c14a81d303d2)) (q (w 0x136c27185790b02 0x149424685c10826 0x13940a7805d15a2 0x7140cf85b112e2) (w 0x3e2029c0470002 0x8f40ea414f853e 0x52c2c980f914b6 0x12ca0b0c0690a1a)))) (q (q (q (w 0x7242a1802f06fa 0x1d4c24682a7062e 0x1fec3ff806902c2 0x180424d87891016) (w 0x14c042869700ba 0x7140cf85b11252 0x11c4b88001084a 0x1782017c04712d2)) (q (w 0x1af40db8aff051a 0x14e2468a82808f 0x34c0b0c68d1101 0x4b4032873882d3) (w 0x22f4317827b01f2 0x5a43f384ff070a 0x5c431689eb0936 0x1fbc49e883082d3))) (q (q (w 0x27ac023817102d2 0x170c2b882310c5a 0x5d620984da82d3 0x5820bdc52513e6) (w 0x5a409080d30936 0x5ec0238171125e 0x170c2b885c70ae6 0x34c45e41218462)) (q (w 0x1f2c17887cf0936 0x11c0b881210fae 0x170c2b8857302f6 0x27ac118862d0b8e) (w 0x1b3c2f686148243 0x13fc194851f0a62 0x5a6069849b097a 0x2b6418482c90d65)))))) (q (q (q (q (q (w 0x18c431788f1111e 0x3cc063829b052e 0x8e42d587530e5e 0x31e069880b0936) (w 0x5bc0c4806d0371 0x29440e482230d62 0x31c24682a70d36 0x22cc3ff85c10aea)) (q (w 0x174300878902d2 0x67c3fa85b90006 0x401789eb0242 0x31e2ad868e80bb) (w 0x5a618883bf1251 0x1bb41dd85d30485 0xca4545851e8333 0x5a430087ff01a6))) (q (q (w 0x4840cf805d0a4a 0x176000802f13d6 0x48402e892f0109 0x4844b48001005e) (w 0x8fa017c001005e 0x1764bc82790ad2 0xb607b802d04e1 0x2160cb856d00b9)) (q (w 0x1a042e1857302f5 0x1e72090c4430b8e 0x110a0b4c2ad0ba2 0x170c2bb81690c02) (w 0x6000802f0b8e 0x1ada017c57b0835 0x1dcc38d812d0c72 0xeac3da86990b7e)))) (q (q (q (w 0x168c000885f0f7a 0x19c2f985be82f7 0xf8c41787430652 0x15142a983d307c2) (w 0x65e241848915ee 0x65c15885250819 0x11bc19888590a2a 0x1e6c2d182a30a2e)) (q (w 0x1f542c585250f7a 0x143c2c58698832f 0xb5458387ec833f 0x1c6c345819f0ee6) (w 0x143c17485bf057e 0x162c0cb838f030a 0x1f543cd885f0f7a 0x154a0cbc4c50b46))) (q (q (w 0xcc4352419f8796 0x5ea0dcc2a308de 0x217a0bdc001032e 0x5ee0bd80011226) (w 0x216439285eb0f41 0x20120cbc7ed0f7a 0x442f85ff0a26 0x18340b541c582f6)) (q (w 0x71e15682451482 0xf840198235010d 0x1a4031882f0e86 0x65c06980f700ae) (w 0x2b8c3de81c70fda 0x243438d863915ee 0x17fc40285bf0e22 0x41d588570b0e))))) (q (q (q (q (w 0x1a4c3b940338b3a 0x20ba052c79b014a 0x65c06982931432 0x15c42bc80a50fda) (w 0xcc0e481cd007e 0x1c6c3888639121a 0x120c2448af70b7e 0x16743de879b038a)) (q (w 0x201442b85870756 0x442f817b0bfe 0x29655c81d88067 0x2bdc04c81630f36) (w 0x15e42be85d30912 0x270c0c2802504ba 0x244c292879b055a 0x5ec000885f0066))) (q (q (w 0x12a416580748067 0x167456f407581b6 0x11bc0dd40db81a6 0x14242fb882e82f7) (w 0x14ac2e98adf15ee 0x1c2414a85e70bc6 0x8c42c3859d01a6 0x1fb20cbc79b02f6)) (q (w 0x8c442b8197098e 0x1f543cd817b0392 0x49c370419790be 0x2cc05d8af707c6) (w 0x1e642e981310a56 0xab404588e30bce 0x5ec0e4819715c6 0x20ba093c2310f36)))) (q (q (q (w 0x215c284862101ae 0x166c2f68b06832f 0x62c0c388590fda 0xb5c046821702e2) (w 0x1fb2046c2310a8a 0x23423780db14d2 0x1c443b9868b121a 0x1f5456a86990e36)) (q (w 0x215c2c3859d0f36 0x12242418af7032e 0x1fb2046c0010462 0x23843b9849500ea) (w 0x65c04682ad0116 0x49c241848915ee 0x161c3cd80330462 0x1d6000885f10ae))) (q (q (w 0x244a046c3e106e5 0x1d6000885f00ea 0x36e241848915ed 0x8a405241278332) (w 0x14942bc85d502b6 0x8c455c846e814b 0x2944e1891302b7 0x217c03a8525024e)) (q (w 0xce01980010f36 0x129a03ac4a902ed 0x34c04241278c3e 0x5de0bc8329010b) (w 0x2f20cbc263036d 0x1a434e41bb8146 0x215c34087d50f7a 0x2140b88046838b))))))) (q (q (q (q (q (q (w 0x170c42c85710652 0x27ac497879d0fda 0xcc0bd8225038a 0x20bc2d180010f36) (w 0x5e442c41c58002 0x1f540a5892f04e6 0x15b43c541c78f7a 0x22342a182770966)) (q (w 0x5e43178859111e 0x194c01680f702e2 0x34c03481c7113a 0x1e6c01987bd0582) (w 0x16ac000880510ae 0x13742f5842a838f 0x185c34387150652 0x1f5458386910d12))) (q (q (w 0xb0400080d30066 0x5c40cb8420839b 0x1d541948085063a 0x15dc11188590bc6) (w 0x194c49785710aea 0x1e6c0e6889d0b86 0x71c40285ab10ae 0x44178033038a)) (q (w 0x21600080330fba 0x214019852b13bd 0x65e21780f2810b 0x26142e741c581a6) (w 0x1f542c982390296 0x1720e3c7bd0242 0x1f54023823902e2 0x15c42bb832902d2)))) (q (q (q (w 0x8c42e385c310b2 0x16ac06981c7125e 0xcc3ee880510ae 0x2a5413b405d8002) (w 0x25342b683f305fa 0x51c259832308aa 0x223432d86a30a82 0x18bc31a8859111e)) (q (w 0xb407b817102f2 0xebc42d881b00d2 0x51e00080d30b56 0x11242ee82231571) (w 0x170c2e38415119a 0xcc0a387bd039a 0x1f7400080db0f36 0x442b803300ba))) (q (q (w 0x176000882f010a 0x270a042c1210671 0x36c04280a502b6 0x14943cd880513e6) (w 0x216409a891e810b 0x1a4069802d02f2 0x1ef44f989eb0fda 0x1740428525105e)) (q (w 0x170a016c0010066 0x7143ea8af50ae6 0xb44f587ed014b 0x1740008033010a) (w 0x1a42016c0330c5a 0xb4019800109fe 0x1ef4283869080bb 0x29404288568243))))) (q (q (q (q (w 0x215c09089eb0fda 0xb4019800100ba 0x176316882e805b 0x60198001005a) (w 0x2aca016c39105ed 0x20f42fe8845084a 0x2562019c0010006 0x16ac0bb40858ada)) (q (w 0x4864978840814b 0x8c42e18571008d 0x29628380a4808f 0x409ac5fd1079) (w 0x34c04b41478006 0x1f444f587e90472 0x20fc0a388450d02 0x51e00080030f72))) (q (q (w 0xab43f487050fa1 0x1ee43c9809513d6 0xcc0018001108a 0x4d442281210b4e) (w 0x261c0008003028e 0x4860008003107a 0x441e85fd1089 0x5c40b041358006)) (q (w 0x34c24d82ab008e 0x109409a89eb0fd2 0x4840008003107a 0x15cc231404785be) (w 0x17f442285c30b8e 0xc41e8033008e 0x20f44c381210002 0x2bda000c0030002)))) (q (q (q (w 0x15e42764033861a 0x11e29286ed04ba 0x48617682ef0851 0x178a09ac195158d) (w 0xcd43c1402f805e 0x1cf406a80d8828f 0x366333825681ab 0xe6a0adc31106dd)) (q (w 0x24720a8c0f902a2 0xe8426d416185b2 0xb3c2744169874a 0xca44ad417789ea) (w 0xdd4026836a832b 0xf841f2800c838b 0x7361fa894e838f 0x13820e9c2cf1305))) (q (q (w 0x14ca0eac1670632 0x143417f86f70ada 0x1142df41db8296 0x79e2a089e2808b) (w 0x20f20f4c9270815 0x169450d42098bf2 0x8760658ade8433 0x11210fc0011075)) (q (w 0xac42f3422980c6 0x43cb423b8a5a 0x262c0fa81b2847b 0x1120d9c14b00d2) (w 0x1d8c38c41f580d2 0x240c237423f8bb2 0xbfc51f425585c6 0x9c61e4855284c7)))))) (q (q (q (q (q (w 0x212a139c8130da5 0xc42142778a4a 0x283c49a428d90a2 0xa7e00088da8523) (w 0x18e407c80210811 0xaae36c88c10dbe 0xb0607580e305e5 0x3cc07c80390ab9)) (q (w 0xa8c08342db8dae 0x272c4c441078baa 0x84266416782ce 0x3e4204840b0072) (w 0xf427742dd81e6 0xee02180f70076 0x100c12680e30159 0x1fac00187e8807b))) (q (q (w 0x2b612583308087 0xb861bf83a10aa1 0x2032173c47f0f89 0xbbe0ed82ed8ad2) (w 0x4f609e814109ed 0xbc61d8832706b5 0xbf60a0813b13ad 0x2482181c5fd0f35)) (q (w 0x51a0a0c1410276 0x209a18dc783055a 0xd3c33d43238bfa 0xaf2193c2390cea) (w 0x72c0a382690172 0x1e0c0eb813b027e 0x3a416a828a827f 0x110420f41478b6e)))) (q (q (q (w 0xaf6000887c8397 0x105a0f3c34303cd 0x7960e481e503da 0x3da195c52709b5) (w 0x16c0bf832d8a22 0x72e1fd81ca82ff 0xcd60f1824b03b1 0x1bda1a7c06906b9)) (q (w 0xffc3034355897a 0xd560a5835486b7 0x10721aec4ab0485 0xe74175435f890a) (w 0x102404f805900d2 0x3cc51c80f90222 0x27e31b861d0d86 0x124a1bec52f0f55))) (q (q (w 0x321c2c37f0712 0x1f821c7c471066e 0x85404843918002 0xe6e03488e68123) (w 0x28bc255838f0871 0xe8607483fb1536 0xe461c883cd0fa5 0x28021d2c0070179)) (q (w 0xba21d5c49b0b1a 0xf9437a40ad815a 0x89423781848763 0x10dc2308582830b) (w 0x79a051c0a3014e 0x149c47940a78b66 0x16dc21e41e78486 0xf3c04843b981d2))))) (q (q (q (q (w 0xeee23780948123 0x17641c885fd0fbd 0xfa454c43918faa 0x9340718286877b) (w 0xcec0ad40e38b6e 0xe4413e415b80da 0x3e00783a4849b 0x9f620d82f508cd)) (q (w 0x187c17ac9271201 0xe4636c88c10dbe 0xe9618982c114a9 0x1b8209dc13b15d9) (w 0x114449643bf8bf2 0xc3dd43cf841a 0x90c26d43d18f72 0x2114001885287b7))) (q (q (w 0x106c242800e87e7 0x2bb21fac3fd083e 0xfde29288f30c1e 0x41a0b3c0bb02cd) (w 0xb4c1e7410785a2 0x98e2c8826285a3 0x6521e7c59115c1 0x8e402041958a0e)) (q (w 0xd662b883588083 0xb820e4c1c9098d 0x141c1a742e18752 0xd562808354869f) (w 0x11206ac12101a9 0x4f407641218b12 0x4f6067817e81db 0xea0a8c59302a1)))) (q (q (q (w 0x4140e9403b89fa 0x19a2082c5d70542 0x95a0bfc4bb0a06 0xa0a150c2390b1e) (w 0xa7412b4403841a 0x279c4e1440d8b1e 0x8437b44138a4a 0x80c49881af064e)) (q (w 0x52c25e823902f2 0x10660588aa8882f 0x394481852903b1 0x5fa072c2850496) (w 0xf140cc84890906 0x19842928aa50a9e 0x2c3a0bfc8190462 0x1c5402041998a1a))) (q (q (w 0x9e40d7868700be 0x106280814b0406 0x76c362856b12f9 0x218202fc14b05de) (w 0x76e43e81af8bfa 0x2182101c307064d 0x27ac0ed42858936 0x1fe41428aee83b7)) (q (w 0x91448d41db83b6 0x5de0c78176850b 0x2482177c9410e2d 0xc9e2bf8a7f0052) (w 0xb542db80e901c9 0x7be0f783ac81cb 0xab40c2881d0661 0x9744f643ad8462))))))))) (q (q (q (q (q (q (q (q (w 0x10862fe8848883f 0x121a214c4510499 0x270c00442918522 0x4e4029442b855a) (w 0x49e09386e88273 0x2962216c2ad0499 0x156456f442f8166 0x20ba21bc59f0c5e)) (q (w 0x111a21cc8390bf2 0x76c4234441879a 0x11262fc844390aa 0x8e4369820306a9) (w 0x11d406983aa8407 0x1060bc804086ab 0x20ec2fc80010885 0x1d5c04f867c8757))) (q (q (w 0x11a414a82b31116 0x1edc2628047073e 0x20b449c882b0b2a 0x24e43dd40478002) (w 0x50c14a82ae813f 0x1f9c11c825904ae 0xabe11889eb125e 0x1f9c2d788991059)) (q (w 0x19f431b89eb0b86 0xabe2c982af073f 0x1bb42ed852502e9 0x8e41cf840d1072) (w 0x170c3f385710ae6 0x171c157883113d6 0x16bc029844682eb 0x10e42e385c30ae2)))) (q (q (q (w 0x26ca0bac1750eae 0x103407b8757025e 0x1a0c34488f10c6e 0x8e4069817904f2) (w 0x20b441988790b4e 0x5d43db8939125e 0x20c2157c5c70882 0x11c1cfc6310a32)) (q (w 0x1edc096873f15d2 0x5d415788390472 0x11c1cf80f28873 0x1dbc06582390f6e) (w 0xabc41c81750872 0x24bc426404790f2 0x10c1e8884b0406 0x27ac2e284050006))) (q (q (w 0x5d4316821e82eb 0x5d612883390b8a 0x1eec3d783550f71 0x34413d42038f7a) (w 0xfb436288a90c72 0x163c1aa84750f4e 0x11fc25485f081a3 0x1a541f687211152)) (q (w 0x3441d5421f907a 0x17e442440d1843e 0x110c10180d1043f 0x18b42e185c50b2e) (w 0x346023817513d6 0x212434a82e71079 0x1dc20bac5f90b1e 0x1fac3ad89670256))))) (q (q (q (q (w 0xd544b385f08407 0x5d410186630412 0x155c2a3854e82eb 0x18b44f58174855f) (w 0x5bc48241758b8a 0x22da173c00700da 0x1d04332847700f2 0x27bc427883b1092)) (q (w 0x9d413c8899058a 0x19d433e888f0c6e 0x1d6203cc23904a6 0x6c03c82030006) (w 0xda4482814302de 0xa5415983bd0aaa 0x66c0f98943041e 0x1af4296817105ce))) (q (q (w 0x24bc2e3823104a2 0x27ac31685c50086 0x58200dc5c30b2e 0x8c42ab82af06d2) (w 0x10c292801a8087 0x5d422187f5125e 0x3442e385c50c5a 0x12a4390401b808e)) (q (w 0x16343e2847f0be2 0x27ac42e85f90d2a 0x10943168443125e 0x109431684430412) (w 0x450940478002 0x1102023c047105e 0x16e441688d91272 0x15c4215844880f3)))) (q (q (q (w 0x22c22440d18b86 0x84c0f5408b8f2e 0x4c424883bd0712 0x14ac4708267022a) (w 0x17e422182ad0f3a 0x3443dd80430116 0x171c2e188490aee 0x11c03c85c50c5a)) (q (w 0x6e00d824d125e 0x10611c85a90081 0x14ec0be81f90c31 0xdaa023c2c903fa) (w 0x10fc1d040798676 0x2b605681a08117 0x20ba068c22b06f9 0xfc12641618bfa))) (q (q (w 0x14940c28556807f 0x8fc156841e82eb 0x6862fe8a248337 0x5ac09883e90459) (w 0x183404a8a69022a 0x290451e83ad0336 0x68418d823f055a 0x5ae0b0824d048a)) (q (w 0xb542ab83e90261 0x179c24682cf0662 0x155a0cdc20d0a5a 0x45c0f8816d038e) (w 0x17842e9819b15f6 0xcc41be82d30776 0x83429685e7059e 0x66e000842082db)))))) (q (q (q (q (q (w 0x5840b5825102d9 0x1c3c56e813082db 0xfa40bb818f06c6 0x14b40b68481055e) (w 0xb3c0b0820d0662 0xc0c23782d305aa 0x16dc056416d85a6 0x21220bbc16d11c2)) (q (w 0x5dc0cd41f98002 0x22e2db808a82ef 0x179c337854b09e1 0x4c40778113067a) (w 0x74c05581350246 0x8ac19884270496 0x2ae2da82e9046a 0xd6414980d11629))) (q (q (w 0x16d405585790ba6 0x2ae0b0816d02ee 0x49402783e9011d 0x160410b85550516) (w 0x13242a1819301ae 0x52c129404f8b6a 0x4ca047c71b0c3e 0x1f0425e803b02a2)) (q (w 0x243404787c30f66 0x1c4431c861f110a 0x162c2df871b0e26 0xa542cc84f9103e) (w 0x66a01dc46f03e6 0x150c0c984b3067a 0x2ac0b0846f0076 0x1604177403b82d6)))) (q (q (q (w 0x145c172854f0ae6 0x5ac128803b0a4a 0x11bc11282b102da 0xe34146403b8156) (w 0x6ec37980e501be 0x14941d880430262 0x13c1cc8aff00da 0x61c27a85f70392)) (q (w 0xa8c112803b04aa 0x58405582b308de 0xc0c0b6816b04a2 0x10e00188488077) (w 0x26f2027c5fb1009 0x2584369408f85a6 0x26004824c8157 0x12ca068c00110c1))) (q (q (w 0x9aa06fc5410686 0xdca072c2490166 0x3be1b884b306c2 0xd7a021c0431079) (w 0x97c2f2412387fa 0x174c24183fd142a 0x1edc17f87b8824b 0x4d602584b28267)) (q (w 0xb20a8c0d30c91 0x144077402d801a 0x4c01640518092 0x3e433b8308805b) (w 0x1a405540ef80c2 0x8644488a188157 0x180443041618196 0x1ffa0bbc81102db))))) (q (q (q (q (w 0x4a43a541938036 0x3e406580650e62 0xa82094c2df01e6 0x10720e4c0f30cee) (w 0x74e2e9848304fa 0x1d3c473812d12d9 0x6020fec01b0256 0x1b6432a84b906a6)) (q (w 0x23040308611121a 0x239c06180c90d76 0x13fc4148477135e 0x25b44b583de8187) (w 0x30c3a7812f0e6a 0x7f43b389670942 0x1f0427f85a10f66 0x271a061c01b125e))) (q (q (w 0x50c061824d055a 0x1b9413183cf0a42 0x4cc23b89af0d82 0x13fc25e834d0f72) (w 0x32600d892f0f82 0x27e3e48001013d 0x144c1ef84691419 0x30c097824d0e6a)) (q (w 0x1ee409980c90e9e 0x1f0426284ff013e 0x1ef400d834d125e 0x19442ed409f8f92) (w 0x6142ab854f078a 0x27c3df89f30a4a 0x6c1a6877f0f92 0x93204fc7bd0bf2)))) (q (q (q (w 0x18407a40c38c1a 0x4ce2cf821c8193 0x15ac2b4865912c5 0x1c4c460871b0c3e) (w 0x2e605c824c8303 0x7f6292824311e5 0x1c0c3e3809f12e1 0x924126409f8f7a)) (q (w 0x55e0ab824c8407 0x932104c2650499 0xa24126420f84d2 0x8b6133824c843b) (w 0x93211fc2a90499 0x9b4126424984d6 0x2f612880bc8497 0x93205ac0b50499))) (q (q (w 0x2cc12640af815e 0x2ee05d824c8167 0x9320aec15d0499 0x9841264245848a) (w 0x91e123824c84ab 0x9320afc15f0499 0x9440b7416382c6 0x97e15a824c82df)) (q (w 0x932130c8ed0499 0x2374126426592aa 0x9a6152824c84cf 0x93202ac0550499) (w 0x28f4126426b94ae 0x9d6520824c84db 0x93213ec43b0499 0x94453f428991c6))))))) (q (q (q (q (q (q (w 0xa8625a824c8517 0x932151c5cd0499 0x125c12642a595c6 0xab61c5824c8553) (w 0x932158c79d0499 0x94419742b5856e 0xb3e18a824c856f 0x93204cc0990499)) (q (w 0x59c12641d583aa 0x6ee12881ba82cf 0x932172c35b0499 0xb4412642e791be) (w 0xbbe12883f485a3 0x932007c251001d 0x9441934285850a 0x396072824c84a3))) (q (q (w 0x932181c42f0499 0x4941264315875a 0xc1c4888308824b 0xc1e2108852849b) (w 0x8e413c81730a39 0x5240a28935058a 0x4ac0b08770828b 0xadc42a840d0eb6)) (q (w 0x8e4564801b0b86 0xadc2e14161833a 0x103436988551096 0x297c3b8812b0eb6) (w 0x6c1a78657111e 0x5e40ce82390b52 0x5860b0892f109a 0x223c32d8145069d)))) (q (q (q (w 0x5e40b086750cf6 0x21342d48817109e 0xae43a04161925e 0x19f431b882d025a) (w 0x19d444782190ee2 0x5bc14a89c2833b 0x15c0a181e5029e 0x7960de81b715fe)) (q (w 0x11bc2c9827705b1 0x24d415f82e914ea 0x1d0415c862f111e 0x21540f28171025a) (w 0x16a43cb819d081a 0x15c411c892f109a 0x20b40b087bb0462 0x5444b241618eb6))) (q (q (w 0x21342d481610ee2 0x4240944161925e 0x1dc410c86890c6e 0x6c1a681610256) (w 0x116c1d1870c8253 0x67653986d082c3 0x2c653980b10701 0x8b20f2ca510375)) (q (w 0x73c124422d885a 0x25420983a70afa 0x73e216825d1386 0x2014417821b10c1) (w 0xd0c0bf421b8f36 0x12b403283b9008a 0x5ec09680db0e86 0x22c1fd858b105e))))) (q (q (q (q (w 0x20f43f680e904d6 0x1e6c42488050ee6 0x22e068859910c2 0x1d0a001c00303b5) (w 0x280c033817f825a 0x1ef401d85890a1e 0x19e2cc87730fda 0x3a419a822705d1)) (q (w 0x1dcc3f6846f0b6e 0xc033879b1092 0x7ec402808b10c2 0xb0c16682c903ee) (w 0x3ca033c2bf03e6 0x23040f4408b91ee 0xcaa0edc59511e2 0x71c1ba41e9861e))) (q (q (w 0x7ee300884883ef 0xc1a113c2e10641 0x236c42f42498b86 0x19b429283da84d7) (w 0xa740a742778926 0x50c2fe88610eba 0x15c490862d04d6 0xade49488da84f3)) (q (w 0x217c430801b009d 0x15cc0d0834d056e 0xf8413b848304f2 0xc441b8836b0746) (w 0x2a6c37d8276809f 0x289213cc9d90622 0x2a1215bc5fd03f2 0xc44038802704a2)))) (q (q (q (w 0xadc13c8a2484a3 0x24e413542c38bfa 0x9aa13cc2c304f2 0xb0c42980010586) (w 0x243c1c242c384f2 0x158c1a583630792 0x13c13c82c3125e 0x7a4249404f8622)) (q (w 0xbbc54286f30afe 0x13e188804f001e 0x15fc1ff83470179 0xc44027841b0846) (w 0x1b454e8012809f 0xff414582f703d2 0x106c05b84190afe 0x2de02783110282))) (q (q (w 0xa2c17b83e102b5 0xc440a083ff005a 0x4c1f0807882b7 0x56c08a8a8480f3) (w 0x13c05b848b090a 0x56c12881f682b7 0xc4402780b7090a 0x1e41678386809f)) (q (w 0x2a14091857f005a 0xb940a080b911a2 0x106a016c311009e 0xe041c382f704ee) (w 0xc4402782e50282 0xf940e2402d805a 0x15fc13e407980f2 0x1e401640b7859e)))))) (q (q (q (q (q (w 0xb602780b70622 0x1bec03cc1a104d5 0x1faa05cc02d0622 0x2e2091c27b02a2) (w 0xdc205cc5730b82 0x214a0a8c33f14de 0x7a642f815b853e 0x2a7a0d7c603035d)) (q (w 0x8a209ac341026a 0x1d0c3de85150b0a 0x7a409a81af10c2 0x160c316859702a2) (w 0x136c0af82550a92 0x7141f480b91242 0x2a1420d845b08ba 0xb41fe86fb071a))) (q (q (w 0x50402782e5016e 0x10fc15b402d8622 0x34c0e4404f805a 0x2e629281a0816f) (w 0x111421f804f03d1 0x7bc04d402d805a 0x4d614e80b6809f 0x133a0a0c6e30fed)) (q (w 0xfca0a8c2ff0302 0x34c21841818336 0x6be23785e68337 0x98a013c0271331) (w 0x33c30241c589fe 0x267c1a741e9818a 0xe2424841f780d2 0x15c4124422986fe)))) (q (q (q (w 0x4a43f542498bc6 0x92421689eb0b86 0x8b2124c1fb1006 0x15dc22384150252) (w 0x27ac2e185c70fd6 0x7ec401801b069a 0x165404541298492 0x71e0e3836c83f7)) (q (w 0x27a0dfc1bf013d 0x57c04f424991c2 0x946101820e82bf 0xcc212ac91d013d) (w 0x98e2ab85e10baa 0x177c22f80bf0e11 0xec457b85d30956 0x140c310882f0a4a))) (q (q (w 0x150c2a288590e3e 0x84c10a859f03f2 0x8643b982390416 0xa542538675111e) (w 0x1b4a05fc7ed085a 0x12ac57b420b8ad6 0xb442b4213895a 0x8562c48587107a)) (q (w 0xfec54d81d3071d 0x8ac0f841d3867e 0x1b1c36485e28457 0x83404780ac84ef) (w 0x23e11d817b10f6 0x15342ab822303d5 0x12c455e84ca815b 0x9e62fe86e08447))))) (q (q (q (q (w 0x1532056c37f0159 0xbcc0e8892f03d6 0xea41bf831f07ca 0x74637083230642) (w 0xbcc13c89390f51 0x1ae213dc6d503a2 0x209c13ec0010c06 0xd3413d86e10036)) (q (w 0xade30087888517 0xa2e37082f30516 0x16c423e81b1027d 0x2943508787110a) (w 0xbec49786dd032a 0x10940e886a905e6 0x180c413413f84f6 0x1ab400086b9027e))) (q (q (w 0x4fe13d86e10516 0x65613d827d0dc1 0xc7436686270159 0x1ea4497813f013e) (w 0xada056c2f3032a 0x1b84056834d0036 0x2b617981950f52 0x2b454883bf0d71)) (q (w 0x1b52056c2f9149a 0xadc370413f8002 0x209a0d8c4e7032b 0x72c31b85610a36) (w 0x164c05e80f90156 0x27c0348109015a 0x1aa400086d50636 0x1e3a0e5c0ad05fa)))) (q (q (q (w 0x240e580bd102a 0x1aa42858001047a 0x27c37080ad05fa 0x14340e541098212) (w 0x1aa408487a90036 0x42604f80ad05fa 0x1e4c084812f0031 0x143400d87a88397)) (q (w 0x18c429084110d5e 0x2f420a80f90d4e 0x4e6246813883a3 0xa9409c81d1005d) (w 0x42400c83830566 0x2b417e86a900c6 0x72c380809f0f26 0x660ca86b90362))) (q (q (w 0x1ea400d805f0635 0x1aa400c861b0bfa 0x65437080ad05fa 0x24e409f40198d72) (w 0xe341c382790e1a 0xbe35c80190702 0xa3413c83cd0e19 0xe0435c838d005e)) (q (w 0x4a200cc019070e 0x93c083402f8002 0x2b62fe829e80c7 0x252083c3c302c1) (w 0x16940b940958932 0x4160eb81048213 0xc5209cc59f1145 0x4ec0ba413f8636)))))))) (q (q (q (q (q (q (w 0x5861bf81e68277 0x100a0b9c50d0365 0x2a40514175848a 0x2a62ca83908147) (w 0x9320cac59f0521 0x16a409e41b18b2a 0x6ce2808416827b 0x27a023c5a1008d)) (q (w 0x55c04f415982b2 0x72e110809e82af 0x27a0e8c22f013d 0x8cc04f41d78462) (w 0x1ce039809e83cf 0x27a037c06f013d 0x1b404f406b80d6 0x5760ae809e80db))) (q (q (w 0x27a0c3c187013d 0x62c04f41898312 0x6460c8809e8317 0x27a0c7c18f013d) (w 0x63404f407180e2 0x6de0db809e831b 0x27a0dac1b5013d 0x165416e409f837a)) (q (w 0x662fc8018837b 0x88613c83cd104d 0x1342117c0731491 0x7b40db42318ad2) (w 0x14dc0b8854f089e 0x6600c86e08467 0x8f607a801f04b1 0xa601480e30031)))) (q (q (q (w 0x232c2ae835705d5 0x1431e810306f6 0x1ea071c09d0072 0xb1c0e084b907ae) (w 0x24041ce84cd01c6 0x188c33e86c314a6 0x374302860b1116 0x76c31880f90072)) (q (w 0x222a054c09d0152 0x2a406e8111116a 0x76c31880f90072 0x15b42074039813a) (w 0x7c010801d04b6 0x19e417a401d8b2a 0xe408786430d7e 0x76c31880f9003a))) (q (q (w 0x127c2fa401d8b2a 0x24d40a981ff05b6 0x1c8c35f86790212 0xb2431f8643111e) (w 0x75c0b881b4803f 0x1a14010c109126a 0x203c30886670592 0x17d201cc1430532)) (q (w 0xe740de82c70a7a 0x1a2c010409d94a6 0xe4394809d0d8a 0x182c07c80570286) (w 0x203c30886670592 0x1b0c04e40218532 0xe633a867d0e46 0xb2401c802104b1))))) (q (q (q (q (w 0x165430586110cce 0x2304396809c8043 0x20ca01cc6830d16 0x4b42e2874500ca) (w 0x24bc4048777109a 0xe449a817d0042 0x169414e80030532 0x199416485fd0472)) (q (w 0x8607c82970536 0x1c8c49a81ff0be9 0x6f436286bb0d16 0x40c1bd837908ae) (w 0x169400f8021021a 0xa6c33282c90c76 0x24c25c401f852e 0x8631282c700f6))) (q (q (w 0x841cb85e90971 0x230432386d9021a 0x1594147840b0d8a 0xa6c2ca80f9003e) (w 0xb1c2fa401f8c76 0x2254182856503fe 0x9645298901126a 0x23c4460888f0e46)) (q (w 0xb2400f86310c5e 0x27bc0f486650c9e 0x31406785a50472 0x7e14d82970b2a) (w 0x862e982b30299 0x8e418488f90dad 0x32c00f801c8073 0x2214118840a803f)))) (q (q (q (w 0x15a4139407b9182 0x16540aa840b0ada 0xb7c50f40938296 0x23bc535819c813b) (w 0x2a61fd848d087e 0x62a067c1590369 0x19bc0bd829509a6 0xcf42d98ab109e2)) (q (w 0x150c2a481ae81bb 0x1e6c2ff880501ba 0x38e02b81be81bb 0x40e15082e50dc1) (w 0x25d2084c3e115ed 0x384370410d8692 0xca0a6c8c7086a 0xaa410189f708ca))) (q (q (w 0x5343708103066e 0xce150879b118e 0x148414a8127147d 0x174c17d85df0bc6) (w 0xe242c986fb01b6 0x49e1e587068207 0x1e6c57b838f0119 0x4361fd810c811b)) (q (w 0x9a026c04d12e9 0x12402640278056 0x1260c7809e8057 0x682026c5fb01a1) (w 0xd9c0df40018002 0x84c111414d8ace 0x11bc0a681a702a7 0xcf406b85430342)))))) (q (q (q (q (q (w 0x421080b90c42 0xea42aa879b100a 0x9a40a940b98aae 0x14d40d380d70a86) (w 0x1084190862102de 0x401a84d903da 0x15542ab83a90172 0x20140eb85ff0f36)) (q (w 0x4ec0d040018bfe 0x1414285885910ae 0x4c205cc5ff100a 0xb2c06588930546) (w 0x1b400c80630ee6 0x764117836f00e2 0x35c2a1833d15ee 0x14b429587ed0c42))) (q (q (w 0x6840fc803b0a4a 0x41a685bb0f36 0x2e40eb85570aaa 0xaba000c5ff100a) (w 0x149404a854f017e 0xec0eb80638c42 0x130446140b9869a 0x150c23785e0817f)) (q (w 0x281c3b9414d8a92 0x20f458282bf0482 0x5ec23480db08be 0x14b40c581d908de) (w 0x1e6c0a6854f0966 0x29f20a9c5d303ae 0x2e419e8153029a 0x7e401d85d30fda)))) (q (q (q (w 0x20142de879b0342 0xf9457b834d0bfe 0x68205cc00107c2 0x142c42c8857017e) (w 0xaea05cc0b90a0a 0x6840fc85d3029a 0x1414285885910ae 0x2bdc2ff88050f36)) (q (w 0x2fe00083e107ca 0x215c06e88bf0271 0x1dcc37682890596 0x28a4060821308b6) (w 0x7e420085d308b2 0x1fb41f083e515ee 0x18c1a681a10076 0xd941a681a10076))) (q (q (w 0x2fc0eb80010172 0x532000c5ff100a 0x5a42a78af70ba6 0x7e409d8525014e) (w 0x216442b84c10342 0x143c281850903ae 0x20143cd8001105e 0x30432e40018bfe)) (q (w 0x18e414a80f30e3e 0x57a031cad50e36 0x15f404c80f700d2 0x149412e89c30af2) (w 0x161c41e88570436 0x10dc09985d90b12 0x10b416f82cb0196 0x10b43cd82628173))))) (q (q (q (q (w 0x3760a18208817f 0x1ee216852100f6 0x4262e983e50211 0x11a403d85e104c6) (w 0x1e6c2d9833d01da 0x176416f834d0436 0x42405f407b885a 0x27ea05fc42d0bc2)) (q (w 0x7e403d885901ba 0x176416f834d0436 0x2fc2908713085a 0x1ee2cf82150b7e) (w 0x1ec123833105d1 0x1e6c05f852d0482 0x1ee21680b90ee6 0x1ec41e843f0065))) (q (q (w 0x7e405f852b0426 0x112019c0b90ee6 0x167c096874300ca 0x1ee1e08270808b) (w 0x75407380e10441 0x1ec2b88579087a 0x9740c289c301b6 0x1142c388570a4a)) (q (w 0x2e43b9842d0f36 0x7e41fd8033105e 0x1140d58212808b 0x2e43b9842d03f2) (w 0x179c1d18262808b 0x2fe216879b0a56 0x10cc57b833100f5 0x15c42bd85d30baa)))) (q (q (q (w 0x133a06ec79b0bc2 0x149442b82ff05da 0x2fc10980dd0a42 0x2ab438988c1110a) (w 0x11441e844d0b12 0x2e43b98033105e 0x167c0fc85b9085a 0x19c0b881948067)) (q (w 0x27bc02b8665036a 0x17c456f8121052e 0x215c36981b103ae 0x176442d881b0a4a) (w 0x230411c858b0b3e 0x77c34582190e26 0x187c46a81431116 0x116019878d0e36))) (q (w 0x1b4c0eb80e30241 0x102417d841310ae 0x50c02285e708d2 0x167c44588d5052a) (w 0x1c4c460861f0472 0x116019878d0e36 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121032800),(1,8322211925),(2,1805979735667294212),(4,1026874047126208553),(6,119860593524869),(7,85771907293237),(9,119860593524871),(11,119860593524883),(12,9798992004),(13,16711688264),(14,144295842330121435528249463895821725704215),(15,144295842330121435528249441377823521693700),(16,139102919336093),(18,139103590383803),(19,972895731307323525),(20,7932924201697455186054),(21,9076770979996406718599),(22,15369674953),(23,16980582614),(25,76471679078830483146465332),(28,3726656680787983114245),(29,1139516820878729288),(30,968374535534575763),(31,9335178503470135394356),(32,3800484172986658922518),(33,139102583947360),(34,76471679078830483146711095),(35,1052357243690878499665100554287),(36,1040432131048800296),(38,6443163713),(39,586846449257846766231025156228),(40,69823509836049005923197063),(41,1139548158973976733),(42,74960337616120477553459252),(46,136903492632648),(47,454910296507981865),(49,4989943236841736601581758201004085),(53,79723788034088),(54,110510113611816),(55,79723788017704),(56,110510113595432),(57,110510650499112),(58,391851654179627039),(59,1788082988123496479),(60,2064632),(61,129756265242800),(63,1117012568382709880),(65,30239120154632),(66,12618036865012607639574),(67,4422080338314117699579800034803847),(69,522450545680990230),(70,65894427130823216108470368),(71,5132058767860173273211210206429346),(72,131402243891334),(73,32644834507276464907788329),(74,1139536613296578748),(75,454892702778335254),(76,4787215711312250152694669764755508),(78,16643792961),(79,96768164429864),(81,74357276821028091041325203),(82,463918595274367017),(83,127008962699471),(84,626472621212277855036726550648),(85,454903698096013353),(86,16643792983),(87,86321663205428),(88,4462664967283202742408972254486662),(89,117107988783156),(90,86321663090740),(91,562997786204102709),(93,117107988668468),(94,702643465285042229),(97,103366039478324),(99,1265575822560378935),(100,153936527015941),(103,6494033127949890265128),(104,8322285655),(106,983027758704023976658424029188),(107,127007486189744),(108,1000348643310819624366475952157),(109,1139532216055480416),(110,5132034004525768267186251708727392),(111,127008023109798),(114,959370085729984564),(119,454903698096013317),(126,1117002668415320073),(128,389329884951174371177438964367626783047694),(129,344402147321902210516295658045095429988405),(130,8080543201829485658269),(131,1117015317967151224),(134,609136020532996767301737037958),(140,76472712483857113344655505),(145,117659959279639),(146,5132058767558347808823805551616052),(147,129757339050160),(148,139104932773974),(154,562997785868541981),(155,139102985756733),(158,463910897484972039),(159,139101174374452),(160,614076597093113522025726410806),(162,6287839163020258618901046197796901),(163,7932969247040450379935),(167,32988905897992),(168,7647349868947484674557901529489461),(171,95118829191208),(172,95118829854760),(173,136353804124257),(174,90718635196456),(175,125905154768936),(176,1040457422635442381),(177,125905692565556),(179,125908376657972),(180,125909249695949),(181,869295341517209652),(182,16912449601),(185,10920927395334150545449),(186,74356059173765447081541684),(187,16913006716),(189,1139531664957227170),(191,106113543176208),(192,139104865665236),(193,3984960646211910934569),(194,1139536612759576738),(195,100617059360808),(196,96218475716648),(197,127005338427432),(198,100616522227752),(199,127005875298344),(200,127004801294376),(201,136902620020800),(203,391848905400557590),(204,89464237222577361335427080),(205,51682885550135),(207,1062972121566273712),(208,2064505),(209,105015575683230),(211,1040453574143418569),(214,76473265994265715688210594),(217,35062649252999981638787113),(218,792724804889280552),(219,96768164659240),(220,76473265890690621108625570),(221,702644564997996597),(223,96768030212136),(226,13134568225872584286281),(227,65894427067769522454855813),(228,562982942461566998),(229,106114751782952),(230,1540295950055694355),(231,76473007654280289156612148),(232,106114751537192),(233,626464763231352861892042875042),(234,8707894651364685422644),(235,12953460776),(236,102266259734690),(237,1878051627853119541),(238,4575283464424686755886),(240,37480722203628425615786021),(241,9076667379610442629270),(242,544758907139085328025107210293),(243,11879456808),(245,131407076245678),(247,130302598029444),(250,4464643554372395540521),(251,463910897484898340),(252,16980295776),(253,382838957232504854),(254,9335092958719668560078),(256,16643981377),(257,12013690932),(259,125732343802867218601263118),(260,103366039732276),(261,1387164217211527209),(262,869299743725289634),(263,97867541938228),(265,1004420928095117408),(268,170427993727007),(270,1107989974219931700),(271,14362320982),(275,69521647298010223811608708),(276,121510263644316),(277,8707732500884695056524),(278,1139516820543406132),(279,905332389907144744),(281,9298185930629127143463),(285,139102986444973),(286,93097618809454420990017541),(287,106115557072948),(288,869299742987010207),(289,1031444175731146949),(290,12282388532),(291,12550823988),(292,106115624304680),(293,103365100077108),(296,90169886793780),(297,169328817643556),(298,106114013265960),(302,139103590645948),(303,139100905906228),(304,1139548159443443764),(306,103366375276596),(307,1139511321575858228),(309,16913465464),(310,1139516820878950452),(314,1139516820879081524),(315,626472621249171345934132936824),(320,104465886920854),(322,968374536339898420),(324,1139548159443738676),(329,1108012517094449353),(337,139102919041076),(338,139102516387892),(339,1139531663682060445),(341,194069977014277),(342,135802303840308),(344,1139547609687924788),(346,139098758209588),(348,18791079953),(350,136347764326487),(352,7932987261437885997188),(360,8449478085502699847732),(365,102769025321361849212117070),(371,117110606028852),(376,7261914762440218286556985017573444),(385,9298118361792853803060),(389,107598678076772488547999780),(395,9335092953769517047965),(406,4353679326865300570120),(408,106115355779234),(409,11364333886019655467061),(424,1139536614571647133),(430,69219231389185426411004063),(455,8043748802220925706402),(461,3579051196404717658141),(466,69823399142073764716929186),(473,1387137825308483613),(476,8191322758108935544991),(483,9076770979996205965462),(486,2040023),(505,1139547059529613432),(507,9335092958719869878472),(508,14757800630218742456338),(515,1387199400644091954),(516,186923151433796),(521,1139536612960993444),(532,869298643609600052),(534,139101174472756),(536,51682885550102),(538,999917878962077846),(545,138552828133500),(567,1139516821281816738),(573,169335864131637),(583,9335169515514481582200),(593,564564738657337360201624387716),(594,1540295949854367775),(595,1387175209710575669),(603,15436906723),(607,1031445275377049801),(609,972891882211819653),(612,127008761110703),(629,1697907642758242340),(633,1108012517094187174),(655,1540284404713701431),(657,1639378441399271468),(664,272378244514564324466885181462),(671,1648378493358686254),(738,16711868617),(749,1139547610292060360),(760,106109314777116),(776,1823994134176776196),(777,2150158270771006118234128973406212),(779,3514711),(782,3514653),(783,3547445),(795,3514649),(796,3547417),(800,3416349),(805,3514655),(806,3547423),(813,3481897),(815,107598678058758090038738980),(817,12214837302),(819,14905446626656480772125),(823,139103456428220),(824,14942340130748496445506),(825,126035018231867610875183154),(831,15385071003414905135145),(837,3547447),(840,16710942816),(846,76472675126447617643716616),(849,3481929),(851,1139540462392582301),(853,14610298737421724516418),(857,421967749342159459622661963987299036446724),(865,3514709),(867,9335169515514951745656),(869,1873633794092630057),(873,1387164214124494889),(882,3481957),(886,139105000005852),(902,1117012568181407864),(931,16644022392),(966,206716307046453),(968,139101979811997),(970,11364333886018044010549),(1006,16710893622),(1044,436895897662758934),(1050,53332153114679),(1070,126456051982423),(1075,1572989),(1090,3416421),(1094,3383639),(1095,3383607),(1097,531458844581601302),(1107,9076798001593970114583),(1109,14093843957549575594046),(1111,139104798736604),(1118,31133566520765789206003734),(1120,3416405),(1130,1387155418165714980),(1131,139104060145843),(1133,138555109081185),(1139,436895897662758920),(1144,3416373),(1146,139101979771037),(1158,3383655),(1161,12885893216),(1175,2040039),(1180,16711868629),(1183,3468379737511575330854),(1185,106115489980583),(1187,1531287651155091507),(1192,153934379532305),(1203,3691421727),(1213,138551351017569),(1215,522468140014780438),(1216,229254349103172),(1219,116561118240852),(1224,10920927395334150496294),(1229,36574359943365023043649589),(1230,15973589168),(1234,124825649627337670324174870),(1235,954848893044170884),(1239,1531279404817883209),(1240,9150553435095270719608),(1249,139105000005820),(1261,13208332683068834390054),(1269,2039991),(1272,1116998821131255824),(1282,18790735891),(1285,614083549412826601206813065336),(1288,9150589481488032718968),(1292,153936527171606),(1294,990910129817329812),(1295,16644571233),(1296,9150553421901131186296),(1306,74960521975457778678505545),(1308,18790817797),(1313,1513259508011958288),(1315,990910129817288852),(1320,990910679573217413),(1322,1040449725718405270),(1328,74357719596934553157623974),(1331,869298094457880751),(1344,1139540462862344349),(1351,292182261315754679271159971862),(1354,262470492037476332793527459884),(1357,1139528917520589001),(1369,136903560691912),(1370,15839387824),(1388,1860038328989499447),(1396,18790817809),(1398,139103724937380),(1404,262470492037476332790507159556),(1405,9335115467371016847516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10fc41782b902fd 0x179c244821301ba 0x2164081808c80cf 0x20bc02b81a7087e) (w 0x4b43a182b901f2 0x149429588570426 0x20f4253829500ce 0x187c10c8773008a)) (q (w 0x1e3438d868b0c72 0xce0fc80010066 0x166403181f5030d 0x1e6c237803b05a6) (w 0x1162c581f90b6e 0xf8c031c19f0879 0x14b406d806780f6 0x75c174820d0476))) (q (q (w 0x3cc0fa87430182 0x162c2db879b0572 0x166402281f907f6 0x1fb43c6871b0c72) (w 0x215a022c7ed0076 0x50c17d82ff0826 0x1c4c46084eb0812 0x215c2908150811b)) (q (w 0x234234825d0bce 0x1e3401d8713110a 0x11441e87ed0b16 0x215a046c0010066) (w 0xbfc30f81db0f2a 0x266c38d871305f6 0xa5401d85990f1a 0x4022883d011a)))) (q (q (q (w 0x7d201dc0330fda 0x83442b81570b0e 0x4fc174859905a2 0xec0b5842d04ea) (w 0x43cd80330fda 0x10a40c381748003 0x40d04033847e 0xbc40f040019226)) (q (w 0xee25e81c50cbe 0x6b412e809507ed 0x6d2022c1850a4a 0xfc0c484150056) (w 0x15f412380190bc6 0xab412582090176 0xae0eb842d01ca 0x22a01fc3c30879))) (q (q (w 0x1ec031408d8182 0x2e60c584f280c7 0x205fc42d0bc1 0x5c00c40018bfa) (w 0x1fe2006c00d0026 0x992009c873014a 0x3ac142401782ae 0x97c00b40db831a)) (q (w 0x2c0088018802f 0x1cc0df400b802a 0x120c006401183a2 0x107405881ba802b) (w 0xdac02880710746 0xfec19e8a5506e2 0x146005830d087e 0x32058c18708dd))))) (q (q (q (q (w 0x153c2bc854502d2 0x74c50540dd8aae 0x10fc54d8a511422 0x3425b80a281c3) (w 0x4341e38a9b097e 0xfec0dd800f017a 0x29c0b0870c801f 0x2f6256835c8147)) (q (w 0x1072071c3cd0401 0x149406e40e583ca 0x4dc0d940dd8dda 0x203a073c5930306) (w 0x40e23480ed86a2 0xf0c1e088a71431 0xc2c37485550c72 0x21c418b8a608213))) (q (q (w 0xcc438685450212 0x16dc1fd817b0f22 0x1484159866f0042 0x20dc02985d50d4e) (w 0x52c00588690152 0x11a408188690b26 0x6e2010c0e3101e 0x90c160807b007e)) (q (w 0x1bb419985d30632 0x11a412e8525030a 0x23c400585b707f6 0x20dc03480f90c62) (w 0xfe071880f005a 0x20dc034850d0d39 0x29441d2800e8207 0x3e21f8a1d0836)))) (q (q (q (w 0x8401f88690206 0xf341fd84690b6e 0x18dc4a840218016 0x1d2410c80cb0d12) (w 0xfe095812f0ef2 0x2f4510807b0879 0x22bc2e983190486 0x14940c286ed0666)) (q (w 0x23c405ec00b07f6 0x259c07c87790c62 0x426016883700d2 0x10fc43880e514a9) (w 0x424434810301ce 0x11a401087f7007e 0xf341fd80e3101e 0x16dc1fd800e8043))) (q (q (w 0x72c533400f8016 0x1a9c159808e807f 0x2c029857d0ae2 0xfe401b8004811f) (w 0x28411e811f01ee 0x23c431b864b08a6 0x1a0c3448a8f0ce6 0x86406582cb097a)) (q (w 0x2e43bc88710942 0x1014412817b0256 0x15c415984690cde 0x8e42c980530b92) (w 0x1de2002c00b0b4a 0x143fb403792ce 0x10940768869011e 0x217c071880f08d2)))))) (q (q (q (q (q (w 0x1bb42e980dc800b 0x14e005817b03ae 0x23e071880f08d2 0x28600583fb01c1) (w 0x2a3c478810b04ad 0x86406582cb0d06 0x36205cc2390b4a 0xebc318867111e2)) (q (w 0x14ac07e870d01f2 0x178c2f3812d0ba6 0x5ec0f9882510ea 0xae44f840dd8016) (w 0x95c33e863701c3 0x28441b80dd052a 0x1de425080b881bb 0x203c234823901ba))) (q (q (w 0x2e6071846d08f2 0xa0c14082370119 0x83401f8187052a 0x217c05c87f70b6e) (w 0x21a42c980050ec2 0x5ec11d8021011e 0x38c1e6880f08d2 0x259c0a040058016)) (q (w 0xacc0eb812b0ef2 0x1c32010c00b0476 0x132414981d9020a 0x18c4442830b10e2) (w 0x16dc097874915d2 0x4ac3bc89670fee 0x840a5805f106e 0x974337852110d2)))) (q (q (q (w 0x11a411d8a810f22 0x11dc3b082b30b2a 0x203c42f8005108a 0x236c00580e3079a) (w 0x3ca002c3cd10be 0x1b7c1558639003e 0x1acc01188d48043 0xfc414d88f1111e)) (q (w 0x284425580508047 0x28d425c403f834e 0x224c31c85ef0dbe 0x1464b3877901e6) (w 0x14c2928ab50d8d 0x11c06c405383ae 0x18d4478888f121a 0x38411c86310c5e))) (q (q (w 0x1402880c50c22 0x1de42d4882510ea 0x11e11c813d12ce 0x284403d85710879) (w 0x30424486c70bc2 0x224c237817b0a5a 0xfec15f82d70482 0x13fc023408d8016)) (q (w 0x164c11c883701de 0x11e3b0805310d2 0x74c03f84c31415 0x2a6c0508a110906) (w 0x259c3bc8047087e 0x18447340478016 0x7c02840538602 0x21d4002842500a6))))) (q (q (q (q (w 0xb240114051904a 0x25fc318862f058a 0x20a407988930116 0x8e2ca85a90472) (w 0xa5401c809510d1 0x20dc011801d003e 0x259c023884500a2 0x209443a8005084a)) (q (w 0x7646d85a90ec2 0x8e14080b105d1 0x11e00580e905aa 0x1b1a011c00b0045) (w 0x83411d852d00ce 0xfec2db81d70046 0x46436340538016 0x6d40188035148e))) (q (q (w 0x1bc0eb846f030e 0xc600580531362 0xba4106827f019d 0x14c4d8806f0062) (w 0x2bea018c00b03ae 0x8a40f5855307ce 0xb4c171823b0a5a 0x27a01ac00b041a)) (q (w 0x11bc4d8818700de 0xc401a82e90046 0x2c0eb80470262 0x21c400e87f711b6) (w 0x2241f5401d90be 0x37c4ce8555042e 0xcb2011c18b0a86 0x37c21e81710182)))) (q (q (q (w 0x1b1c07e8a110686 0x8c0bd812d0912 0x8e42d983fb011a 0x75c02387f70b4a) (w 0x14442240238016 0x169442f88370046 0x8e0eb80470fee 0x12e454a83d70e91)) (q (w 0x17bc14d83ef045e 0x7ec4bf82fb060a 0xe400f88291126 0x1142ca802110d2) (w 0x8c19e803f108a 0x11c3fb82390b4a 0x209443a8005084a 0x743b0885f03ae))) (q (q (w 0x1ac014401f8016 0x63c02481b70262 0x259c3fb402183ae 0x7400f87790042) (w 0x4ac00ec85f11b6 0x634143401f806e 0xf40ac89b10032 0x45c08988d703e2)) (q (w 0x83411d852d022a 0x7c3fb85b705d2 0x2c00e81d70566 0x7642f8a1f04d6) (w 0x30450881d30869 0x8e44b380970ef2 0x2a6c0168869087e 0x251c369401f8016))))))) (q (q (q (q (q (q (w 0x862ca88f11182 0x9dc11280d710e1 0xacc3fb82a701ce 0x10fc40780a9091a) (w 0x8e005802d10d2 0x1fdc0bc814503ed 0x1ec43883b90b42 0x122436380a31422)) (q (w 0x14940c280bd0906 0x18c4478882510ea 0x1a407c862f111e 0x1fda014c00b07f6) (w 0x8dc11c8171028e 0xa443480ab1322 0x1a407c86350cb6 0x52407f86128053))) (q (q (w 0x19040a7810f0222 0x3e431888f10766 0x59403e822a8063 0x18c2a289b103b2) (w 0x154c12e80250d8e 0x8d42db83fb0a4a 0x7740cc40358016 0x21a4286867f02e6)) (q (w 0xc414a8297006a 0xf641ea83dd0e92 0x259c25c87f707a6 0x1401487790942) (w 0x196c318882510ea 0x3e431c86df0c6a 0x104a014c5d900d2 0xbec14a856d080e)))) (q (q (q (w 0xe6c0ed840b10d2 0xa4422859500be 0x18c446088f1000a 0x20dc46d806901f2) (w 0xc4c01381c68053 0x1b1c1c783c71362 0x1fdc2db800f0906 0xfec21f8a9b003e)) (q (w 0x1b2a007c00b003a 0xa542ab81db07d2 0x2c04a8525030a 0xed42af88aa803f) (w 0x43c16d840b0236 0x94c33e861d0d86 0x82c26a40278b2a 0xe541c9861f0dca))) (q (q (w 0xb6c35586c50d82 0x84318814b0b2a 0x6a40d282068063 0xed404085230126) (w 0x199c166803106ee 0x12e452180270536 0x1ad437c86110942 0x4b43bc8077140a)) (q (w 0x2ba407c874900b2 0x1b643938a3901e6 0x21a40a580210c62 0x17640078845003e) (w 0xd344128875000a 0x743b0880f0052 0x27442f88db10be 0x40c434400f90be))))) (q (q (q (q (w 0x74159848d04ba 0x217c46d880f001e 0x1ec0938432804f 0x270c24785710af6) (w 0xacc292818504ba 0x17c43488db0016 0x203c0138845089a 0x7441b885f001e)) (q (w 0x236a013c85f013a 0x4bc3a440238046 0x21a4010863115d2 0x21144078005003e) (w 0x7400780270046 0x27442f88db10be 0x2c0ec400590be 0x760058240801f))) (q (q (w 0x5ea00fc00b071d 0x2c16840218016 0x9e00581848047 0x112014c00b039d) (w 0x2c01540318016 0x2e00580328057 0x56c002c3cd0009 0xd615e88528067)) (q (w 0x40201bc29d0391 0x1bfc29f81c3040a 0x7342fa80d50c76 0x185c39680c9094a) (w 0x1a24345862f0c96 0xb2c10c832515b2 0x172c0668075006e 0xcc42f40378952)))) (q (q (q (w 0x223404282568067 0x3d4318862f11e2 0x24bc06987f08073 0xfe09a8872807b) (w 0x21ca022c12910a9 0x2042023c92f005e 0x140234049805e 0x1b400c40478066)) (q (w 0x27ac3f4405180e2 0x16610f804480a7 0x3d202fc033000a 0x34c1948039018e) (w 0x1d0c24d819a8073 0x11ec0da406380be 0x24fc36781710c3e 0x1dca033c49b0a3e))) (q (q (w 0x79c0338805025a 0xe402b806500c6 0x17c023832900ea 0x1401787f88073) (w 0x27ac01c80478066 0xf444940398066 0xf6497885d0fe2 0x48a02bc0d31125)) (q (w 0x1784218852d003a 0x15c3fc87ed0936 0x2174002803d0652 0xafc019892f00be) (w 0x75c2e182e90ae2 0xcc01c829513d6 0xe600280330092 0x1401c801b0091)))))) (q (q (q (q (q (w 0x4ac3af40398066 0x24bc01b803f0eee 0x17c2d185d90066 0xa742fc85f0806f) (w 0xdc1948075016e 0xcc4f5866300be 0x6c433403790ce 0xde01c8033006e)) (q (w 0x11c02f80d3032e 0xe42fd80368073 0x4a01bc03313d6 0xcc4978005005e) (w 0xe62fc805f006e 0x104400802d100d 0x20243f180d3106a 0x24bc01c801b0ffe))) (q (q (w 0xe601b805f0066 0x1fb201ec6910065 0x17c01ec03d014a 0x201201fc039006e) (w 0xcc01c803f0036 0x17c300803c8073 0xe201bc0370072 0x174021403d8c02)) (q (w 0xdc01e85fb10c2 0x1600280330072 0x1600289eb0065 0x12019c3e70019) (w 0x29c0fe40058002 0x562448014806f 0x12c18182510031 0x75c0b381b7037e)))) (q (q (q (w 0x2bb201cc00502be 0x14942d98037024a 0x140154037800a 0x449c887c8057) (w 0xfe49c8a1e807b 0xfc002815f0055 0x449c885f007a 0x450f885e8057)) (q (w 0x1de2020c939007f 0x41c041843d1442 0x15143fb855302f2 0x2640b1800f14ce) (w 0x15c42bc807b03aa 0x2fc46b8871002a 0xdc013825d004a 0x1a421683fb0a4a))) (q (q (w 0xac002802d106e 0x24e4000803d0082 0x3c0008034801f 0x5b401c8810804b) (w 0x27ac009801a804f 0x1140138177125e 0xba013c00f004a 0x3e0138025001e)) (q (w 0x17e400740258bf6 0x80c059820e804f 0x9c42f402b800a 0x12c00c40358002) (w 0x75c0df81b702ce 0xae002815f0056 0x3c10f89390069 0xae0158804801f))))) (q (q (q (q (w 0x64c01580a510b1 0x9c01a892f005a 0x1fb2007c025001e 0xd2007c00f004e) (w 0x252007c00f13d6 0x21c2012c005085a 0xc40a1815f03ee 0x9e002800f0052)) (q (w 0x274407802511b5 0x9c46d40258002 0x2744078025106e 0x261a012c0010fee) (w 0x9e1a6801b001e 0x9c00185c50089 0x176c4234027804a 0xf340224029801e))) (q (q (w 0x9401380290006 0x16bc55940258bf2 0xc02240278b86 0xa600282088007) (w 0x2ea015c0050495 0x14122402d800a 0xd6002842c8063 0x99a01bc00504c1)) (q (w 0x1402a4039800a 0x106002821c807b 0x30a021c00504d9 0x141444045800a) (w 0x12600282a2808f 0xac2025c0050549 0x1415a4055800a 0x17600282e680af)))) (q (q (q (w 0x22011c0050045 0x140574009800a 0x18e00280b480bf 0x572033c0050459) (w 0x140ab4069800a 0x5e002801680df 0x2a038c00501b5 0x442f4005800a)) (q (w 0x41e6885e8017 0x940264075804a 0x6c1a68026809b 0x1d4424804d100a) (w 0x94007800110be 0x9e0318018804b 0x136221800307e5 0xca031c0010401))) (q (q (w 0x18a019c09b07c6 0x6042214063879a 0x27ac2fd8063001e 0xd446d4063804a) (w 0x16dc02080eb007a 0x203c429885f0046 0x8e03180250002 0x442287470099)) (q (w 0x27ac0118425001e 0x16943fb400f804a 0x11400c40238b32 0xe400c402580ba) (w 0xd4124403980ae 0xae034802a807b 0x62412a40418032 0x14012404d80da)))))))) (q (q (q (q (q (w 0x1601885b700e2 0x6600c802d0055 0x1140f18039134d 0x16dc0388043002e) (w 0x6200bc0350062 0x64412a401980ba 0x235c014402580da 0xf400e806f0a5a)) (q (w 0x17c013401d806a 0x1a41f084a2804f 0x1240df801f001a 0x15c02881d70f22) (w 0x89c1b7401f801e 0x1b419f8025009a 0x9600781d7000e 0x243435184ff0075))) (q (q (w 0x18bc31a8871110a 0x15c407884fb0c62 0xdc33789430a8a 0x11a4239846b0042) (w 0x342c885d9104a 0xbfc024803511ea 0x1b62014c00f10d2 0xd1401484b91302)) (q (w 0xf7402488f5001a 0xbfc01a812f0e92 0x214c025884510d2 0x9c020400d801e) (w 0x20dc25080cb001a 0x4bc00f877901fa 0x5c01187f70256 0x214c42f804b00ae)))) (q (q (q (w 0xfc03c80350002 0x120c1f18086801b 0xca00ac0150912 0x179c10885d303de) (w 0x1ac00a8021008e 0x1400c81a3000e 0x7401e81d7006a 0x1a4048804e800b)) (q (w 0x442aa80250aae 0x1e0eb807307d2 0x3fc07d83d915f1 0x12e402d8061076e) (w 0x1b64078811f023a 0x1b1446086390c9a 0x32c0038837135e 0x211400b84770fee))) (q (q (w 0x1de409884a1000a 0x1d8401e801d057e 0x21a443a8825001a 0xfc000885310be) (w 0x217c004800f00f2 0xf34000c00f0002 0x2b4000c00100b2 0x4212802e800b)) (q (w 0x1e2fc800512f6 0x2602a841500cd 0x75c006c2330a61 0xca425e84ff117a) (w 0xbc43588730026 0x34c137892f084a 0x6c000849b001e 0x22f2008c007000a))))) (q (q (q (w 0xca425e84ff001a 0x17e4008400d801e 0x16c400487f88023 0x14c2e185c70aee) (w 0x1c00284250006 0xe2fc80110002 0x1600180d10001 0xc005400790ce)) (q (w 0x269411989da8013 0x3c27f8329121a 0x2c31780f08017 0x1dcc096874300ca) (w 0x2940eb800d0952 0x400285d901a6 0xc42b892f10b2 0x3c00380090036))) (w 0x180090fba 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h63 h64 h80 h92 h112 h116 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),(R u121 Z2102 121),(R u64 (R u63 Z3274 63) 64)⟩,⟨Z320,(R Z1388 u92 92),Z2353,Z3572⟩,⟨(R Z643 u5 5),Z1727,Z2651,Z3823⟩,⟨Z957,(R u101 Z1890 101),(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1213,(R Z2168 u122 122),Z3341⟩,⟨(R u1 Z424 1),Z1529,(R u63 Z2392 63),Z3653⟩,⟨Z750,Z1763,Z2753,Z3875⟩,⟨Z992,(R u101 Z1932 101),(R u63 (R u57 Z3010 57) 63),Z4003⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1251 57),Z2252,Z3452⟩,⟨Z512,(R u63 Z1560 63),(R u121 Z2516 121),Z3712⟩,⟨(R u85 (R u65 Z875 65) 85),Z1801,(R u120 Z2838 120),Z3908⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R (R (R Z3099 u116 116) u122 122) u128 128),Z4027⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4139 u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1322,(R u101 Z2316 101),Z3517⟩,⟨Z551,(R u64 Z1615 64),(R Z2592 u122 122),Z3774⟩,⟨Z925,(R Z1844 u44 44),(R u57 Z2922 57),Z3958⟩,⟨(R u21 Z1083 21),(R u120 Z2043 120),(R (R Z3206 u122 122) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),(R (R Z2139 u10 10) u44 44),Z3319⟩,⟨Z334,(R Z1392 u92 92),Z2372,Z3578⟩,⟨Z671,Z1734,Z2661,Z3835⟩,⟨Z968,(R u101 Z1895 101),(R u57 Z2949 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1221 120),(R Z2191 u44 44),Z3388⟩,⟨(R u65 Z441 65),Z1537,(R u63 Z2401 63),Z3663⟩,⟨(R u80 Z805 80),Z1773,(R u120 Z2792 120),Z3883⟩,⟨Z1008,(R u101 Z1937 101),(R u57 Z3014 57),Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4124 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1271 121),(R (R Z2272 u76 76) u112 112),Z3460⟩,⟨(R u12 Z517 12),(R u63 Z1571 63),Z2545,Z3718⟩,⟨Z897,Z1814,(R u120 Z2888 120),Z3915⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),Z3105,Z4032⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4145,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1338 u92 92) u122 122),Z2329,Z3525⟩,⟨Z557,(R (R Z1654 u92 92) u128 128),Z2604,Z3783⟩,⟨Z930,Z1862,(R u57 Z2926 57),Z3964⟩,⟨(R u85 Z1107 85),(R u120 Z2056 120),(R u64 (R u63 Z3214 63) 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1169 85),(R (R Z2143 u10 10) u44 44),Z3325⟩,⟨(R Z352 u69 69),(R u85 Z1475 85),(R Z2377 u112 112),Z3635⟩,⟨(R (R Z697 u10 10) u16 16),Z1752,(R u37 (R u21 Z2710 21) 37),Z3858⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u57 Z2954 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4106,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1226 120),(R Z2195 u44 44),Z3433⟩,⟨Z492,Z1541,(R (R Z2432 u112 112) u127 127),Z3670⟩,⟨(R (R u80 (R Z825 u76 76) 80) u112 112),Z1787,Z2796,Z3897⟩,⟨(R Z1014 u28 28),(R u37 Z1959 37),(R u121 Z3029 121),Z4019⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u37 Z2284 37),Z3495⟩,⟨(R u12 Z521 12),Z1582,Z2563,Z3742⟩,⟨Z903,Z1822,(R u120 (R Z2908 u116 116) 120),Z3945⟩,⟨(R u85 Z1065 85),Z2009,(R u57 Z3124 57),Z4039⟩⟩,⟨⟨⟨Z183,Z4151,Z183,Z183⟩,Z1352,Z2336,Z3559⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u37 (R u1 Z1678 1) 37),(R Z2641 u116 116),Z3789⟩,⟨Z936,(R Z1868 u116 116),(R u121 Z2935 121),Z3971⟩,⟨Z1128,(R u57 Z2074 57),(R u63 Z3227 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,Z2161,Z3334⟩,⟨(R u80 Z397 80),Z1512,Z2387,Z3644⟩,⟨Z724,Z1758,(R u101 (R u85 Z2736 85) 101),Z3863⟩,⟨Z985,(R u37 Z1910 37),(R u63 (R u57 Z3000 57) 63),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4112,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2220,Z3439⟩,⟨Z504,Z1546,(R (R Z2457 u16 16) u44 44),Z3703⟩,⟨(R u21 (R u1 Z849 1) 21),Z1797,(R u63 Z2823 63),Z3902⟩,⟨(R Z1038 u116 116),(R u37 Z1969 37),Z3052,Z4023⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4134 u112 112),(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1312 u10 10) u28 28),(R u37 Z2296 37),Z3509⟩,⟨Z530,Z1591,Z2586,Z3759⟩,⟨Z921,Z1834,(R u57 Z2914 57),Z3950⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2022,Z3158,Z4043⟩⟩,⟨⟨⟨Z261,Z4158,Z261,Z261⟩,(R Z1365 u28 28),Z2344,Z3566⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R Z2645 u116 116),Z3813⟩,⟨Z945,(R u37 Z1875 37),(R u121 Z2939 121),Z3978⟩,⟨(R u21 Z1133 21),Z2086,(R u64 (R u63 Z3267 63) 64),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4069,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u64 Z3276 64)⟩,⟨(R Z323 u5 5),(R Z1389 u92 92),Z2361,Z3574⟩,⟨(R Z644 u5 5),Z1728,Z2655,Z3824⟩,⟨Z959,(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1215 120),(R Z2169 u122 122),Z3372⟩,⟨(R u65 Z434 65),Z1530,(R u63 Z2394 63),Z3656⟩,⟨(R u80 Z751 80),Z1765,(R Z2777 u56 56),Z3880⟩,⟨Z993,(R u101 Z1933 101),(R u63 (R u57 Z3011 57) 63),Z4004⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1256,Z2257,Z3454⟩,⟨(R u12 Z513 12),(R u63 Z1562 63),Z2537,Z3713⟩,⟨Z883,Z1808,(R u120 Z2839 120),(R Z3909 u112 112)⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z4028⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4141,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1331,(R u101 Z2317 101),Z3519⟩,⟨Z554,(R u80 Z1635 80),(R (R Z2593 u116 116) u122 122),Z3776⟩,⟨Z927,Z1851,(R u57 Z2923 57),Z3959⟩,⟨(R u21 Z1085 21),(R u120 Z2047 120),(R (R Z3207 u122 122) u128 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),(R (R Z2140 u10 10) u44 44),Z3321⟩,⟨Z345,Z1393,Z2373,Z3579⟩,⟨Z681,Z1735,Z2662,Z3840⟩,⟨Z969,(R u101 Z1896 101),(R u57 Z2950 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1223 120),(R Z2192 u44 44),Z3395⟩,⟨(R u65 Z443 65),Z1538,Z2421,Z3665⟩,⟨(R u80 Z806 80),Z1774,(R u120 Z2793 120),Z3885⟩,⟨(R Z1010 u28 28),(R u101 Z1939 101),(R u57 Z3015 57),Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1274 121),(R (R Z2274 u76 76) u112 112),Z3465⟩,⟨(R u12 Z518 12),(R u63 Z1572 63),Z2551,Z3721⟩,⟨Z898,Z1817,(R u120 Z2889 120),Z3940⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63),Z4034⟩⟩,⟨⟨⟨Z173,Z4146,Z173,Z173⟩,(R Z1339 u122 122),Z2330,Z3538⟩,⟨Z558,(R u37 (R u1 Z1666 1) 37),Z2615,Z3784⟩,⟨Z932,(R Z1865 u116 116),(R u57 Z2927 57),Z3965⟩,⟨(R u85 Z1108 85),(R Z2059 u112 112),(R u64 (R u63 Z3219 63) 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),Z2154,Z3327⟩,⟨Z366,Z1496,(R Z2379 u112 112),Z3637⟩,⟨(R u80 Z701 80),Z1753,(R u37 (R u21 Z2716 21) 37),Z3859⟩,⟨Z980,(R u37 Z1906 37),(R u57 Z2955 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1227 120),Z2217,Z3434⟩,⟨Z495,Z1542,(R (R Z2433 u112 112) u127 127),Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z2797,Z3899⟩,⟨(R Z1015 u28 28),(R u37 Z1960 37),(R u121 Z3039 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1309 u10 10) u28 28),(R u37 Z2285 37),Z3500⟩,⟨(R u12 Z522 12),Z1584,Z2565,Z3746⟩,⟨Z906,Z1825,(R (R u120 Z2909 120) u128 128),Z3946⟩,⟨(R u85 Z1066 85),Z2011,(R u121 Z3137 121),Z4040⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R Z1362 u28 28),Z2340,Z3560⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R Z2642 u116 116),Z3791⟩,⟨Z941,(R Z1869 u116 116),(R u121 Z2936 121),(R Z3972 u112 112)⟩,⟨Z1129,(R u57 Z2076 57),(R u63 Z3231 63),Z4059⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4085 u112 112),Z35,Z35⟩,Z1193,(R Z2164 u122 122),Z3335⟩,⟨Z402,Z1517,(R u63 Z2388 63),Z3645⟩,⟨Z736,Z1760,(R u101 (R u85 Z2742 85) 101),Z3864⟩,⟨Z988,(R u37 Z1911 37),(R u57 Z3001 57),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2221,Z3445⟩,⟨Z505,Z1547,Z2488,Z3707⟩,⟨(R u85 (R u65 Z862 65) 85),Z1798,(R u63 Z2824 63),Z3903⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1970 37),(R u64 Z3057 64),Z4024⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4135 u112 112),(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1313 u10 10),(R u101 Z2304 101),Z3512⟩,⟨Z531,Z1596,(R (R Z2588 u116 116) u122 122),Z3760⟩,⟨Z922,(R Z1839 u44 44),(R u57 Z2917 57),Z3951⟩,⟨(R u21 Z1078 21),Z2026,Z3192,Z4044⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4159,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1366 u28 28),Z2345,Z3568⟩,⟨Z619,Z1712,Z2646,Z3817⟩,⟨Z946,(R u37 Z1879 37),(R u121 Z2940 121),Z3979⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),(R u64 (R u63 Z3268 63) 64),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4070 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1145 21),Z2117,Z3317⟩,⟨(R Z326 u5 5),(R Z1390 u92 92),Z2362,Z3575⟩,⟨Z654,Z1729,Z2656,Z3830⟩,⟨Z962,(R u101 Z1892 101),(R u57 Z2947 57),Z3985⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4097,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u120 Z1217 120),Z2170,Z3375⟩,⟨(R u65 Z437 65),Z1533,Z2395,Z3658⟩,⟨(R u80 Z755 80),Z1770,(R u120 Z2790 120),Z3881⟩,⟨Z999,(R u101 Z1934 101),(R u63 (R u57 Z3012 57) 63),Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1265 121),Z2263,Z3456⟩,⟨(R u12 Z515 12),(R u63 Z1566 63),Z2541,Z3715⟩,⟨Z894,Z1809,(R u120 Z2842 120),Z3911⟩,⟨(R u21 Z1057 21),(R u101 Z1987 101),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4029⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4142,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3521⟩,⟨Z555,(R u80 Z1640 80),Z2594,Z3780⟩,⟨Z928,Z1855,(R u57 Z2924 57),Z3962⟩,⟨(R u85 Z1103 85),(R u120 Z2049 120),(R Z3209 u122 122),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R (R Z2141 u10 10) u44 44),Z3322⟩,⟨Z346,(R u21 Z1458 21),Z2374,Z3620⟩,⟨(R (R Z693 u10 10) u16 16),Z1749,Z2663,Z3841⟩,⟨Z970,(R u101 Z1898 101),(R u57 Z2952 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1224 120),(R Z2193 u44 44),Z3427⟩,⟨Z455,Z1539,Z2426,Z3666⟩,⟨(R u80 Z811 80),Z1782,(R u120 Z2794 120),Z3886⟩,⟨(R Z1011 u28 28),(R u101 Z1941 101),(R u121 Z3027 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1277 121),(R (R Z2275 u76 76) u112 112),Z3467⟩,⟨(R u12 Z519 12),(R u63 Z1573 63),Z2557,Z3722⟩,⟨Z899,Z1818,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3942⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),(R u57 Z3111 57),Z4035⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,(R (R Z1340 u92 92) u122 122),Z2333,Z3540⟩,⟨(R Z559 u76 76),(R u37 (R u1 Z1672 1) 37),Z2616,Z3786⟩,⟨Z933,Z1866,(R u57 Z2928 57),Z3966⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),(R u64 (R u63 Z3220 63) 64),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),Z2156,Z3328⟩,⟨(R Z374 u16 16),Z1500,Z2382,Z3639⟩,⟨(R u80 Z710 80),Z1754,(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨Z982,(R u37 Z1908 37),(R u57 Z2956 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4109,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1228 120),Z2218,Z3436⟩,⟨Z502,Z1544,(R u64 Z2443 64),Z3691⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,Z2804,Z3900⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),(R u121 Z3040 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1310 u28 28),(R u37 Z2287 37),Z3505⟩,⟨Z525,Z1585,Z2566,Z3756⟩,⟨Z908,Z1828,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3948⟩,⟨(R u85 Z1068 85),Z2016,(R u121 Z3138 121),(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z258,Z4156,Z258,Z258⟩,(R Z1363 u28 28),Z2341,Z3563⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R Z2643 u116 116),Z3792⟩,⟨Z943,(R Z1870 u116 116),(R u121 Z2937 121),Z3973⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),(R u63 Z3237 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4086 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1194,(R Z2166 u122 122),Z3337⟩,⟨(R u1 Z417 1),Z1519,Z2389,Z3651⟩,⟨(R Z747 u16 16),Z1761,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨Z989,(R u37 Z1912 37),(R u57 Z3002 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4115 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2222,Z3446⟩,⟨(R Z506 u76 76),Z1550,(R u57 Z2490 57),Z3708⟩,⟨(R u85 (R u65 Z868 65) 85),Z1799,(R u63 Z2826 63),Z3905⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1971 37),(R u64 Z3063 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4136 u112 112),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1314 u10 10) u28 28),(R u101 Z2310 101),Z3514⟩,⟨Z538,(R Z1605 u127 127),(R (R Z2589 u116 116) u122 122),Z3763⟩,⟨Z923,(R Z1842 u44 44),(R u57 Z2918 57),(R Z3952 u112 112)⟩,⟨(R u21 Z1080 21),Z2029,Z3204,Z4045⟩⟩,⟨⟨⟨Z285,Z4165,Z285,Z285⟩,Z1367,Z2347,Z3569⟩,⟨Z621,Z1724,Z2649,Z3820⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3981⟩,⟨(R u21 Z1141 21),(R u121 Z2096 121),(R u64 (R u63 Z3270 63) 64),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1154,(R Z2138 u44 44),Z3318⟩,⟨Z333,(R Z1391 u92 92),Z2365,Z3577⟩,⟨Z656,Z1732,Z2657,Z3833⟩,⟨Z967,(R u101 Z1894 101),(R u57 Z2948 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1219,Z2188,Z3384⟩,⟨(R u65 Z440 65),Z1536,(R u63 Z2399 63),Z3661⟩,⟨Z776,Z1771,(R u120 Z2791 120),Z3882⟩,⟨Z1001,(R u101 Z1936 101),(R u57 Z3013 57),Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1268 121),(R (R Z2271 u76 76) u112 112),Z3458⟩,⟨(R u12 Z516 12),Z1570,Z2544,Z3716⟩,⟨Z896,Z1813,(R Z2858 u127 127),Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z4031⟩⟩,⟨⟨⟨Z160,Z4143,Z160,Z160⟩,(R (R Z1337 u92 92) u122 122),Z2325,Z3524⟩,⟨Z556,(R u80 Z1646 80),Z2598,Z3782⟩,⟨Z929,Z1859,(R u57 Z2925 57),Z3963⟩,⟨(R u85 Z1106 85),(R u120 Z2053 120),(R (R Z3210 u122 122) u128 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R Z2142 u10 10),Z3323⟩,⟨(R Z348 u69 69),(R u21 Z1467 21),Z2375,Z3632⟩,⟨(R (R Z694 u10 10) u16 16),Z1750,Z2667,Z3854⟩,⟨Z971,(R u101 Z1901 101),(R u57 Z2953 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4105 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,(R Z2194 u44 44),Z3432⟩,⟨Z491,Z1540,(R (R Z2431 u112 112) u127 127),Z3668⟩,⟨(R u80 Z817 80),Z1785,(R u120 Z2795 120),Z3896⟩,⟨(R Z1013 u28 28),Z1958,(R u121 Z3028 121),Z4018⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3488⟩,⟨(R u12 Z520 12),Z1580,Z2562,Z3724⟩,⟨Z901,Z1821,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3943⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),(R u57 Z3112 57),Z4038⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,Z1341,Z2335,Z3545⟩,⟨(R Z560 u76 76),(R u37 (R u1 Z1677 1) 37),Z2618,Z3787⟩,⟨Z934,(R Z1867 u116 116),(R u57 Z2929 57),Z3969⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R u64 (R u63 Z3221 63) 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2158,Z3331⟩,⟨(R Z375 u16 16),Z1506,(R u63 Z2385 63),Z3641⟩,⟨(R u80 Z712 80),Z1755,(R u37 (R u21 Z2720 21) 37),Z3862⟩,⟨Z983,(R u37 Z1909 37),Z2999,Z3998⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4111,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1235,Z2219,Z3437⟩,⟨Z503,Z1545,(R u64 Z2449 64),Z3696⟩,⟨(R u21 (R u1 Z847 1) 21),Z1796,Z2806,Z3901⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1962 37),(R u121 Z3041 121),Z4022⟩⟩,⟨⟨⟨Z141,(R Z4133 u112 112),Z141,Z141⟩,(R (R Z1311 u10 10) u28 28),(R u37 Z2291 37),Z3508⟩,⟨Z528,Z1587,Z2567,Z3758⟩,⟨Z920,Z1831,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3949⟩,⟨(R u85 Z1069 85),Z2020,(R u121 Z3150 121),Z4042⟩⟩,⟨⟨⟨Z259,Z4157,Z259,Z259⟩,(R Z1364 u28 28),Z2342,Z3564⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R Z2644 u116 116),Z3810⟩,⟨Z944,(R u37 Z1873 37),(R u121 Z2938 121),Z3974⟩,⟨(R u21 Z1131 21),(R u57 Z2083 57),(R u64 (R u63 Z3265 63) 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1206 u56 56),(R Z2167 u122 122),Z3339⟩,⟨(R u1 Z421 1),Z1527,(R u63 Z2390 63),Z3652⟩,⟨(R Z749 u16 16),Z1762,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨Z990,(R u37 Z1913 37),(R u57 Z3003 57),Z4002⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1248 57),Z2251,Z3451⟩,⟨(R Z507 u76 76),Z1553,Z2511,Z3710⟩,⟨(R u85 (R u65 Z873 65) 85),Z1800,(R Z2829 u56 56),Z3906⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1972 37),(R (R Z3076 u28 28) u44 44),Z4026⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4138 u112 112),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1319,(R u101 Z2311 101),Z3515⟩,⟨Z550,Z1606,(R (R Z2591 u116 116) u122 122),Z3764⟩,⟨Z924,(R Z1843 u44 44),(R u57 Z2921 57),Z3954⟩,⟨(R u21 Z1081 21),(R Z2034 u56 56),(R (R Z3205 u122 122) u128 128),Z4047⟩⟩,⟨⟨(R Z298 u69 69),Z1384,Z2348,Z3570⟩,⟨Z622,Z1726,Z2650,Z3821⟩,⟨Z956,(R u101 Z1889 101),(R u121 Z2942 121),Z3982⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),(R u64 (R u63 Z3271 63) 64),Z4067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
