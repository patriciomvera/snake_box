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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (lf 97318121808009) (lf 119311039013061) (lf 15906676941)) (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (lf 11879702673) (lf 14027448521) (lf 8121147447)) (node (node (lf 100615985488007) (lf 13087719478) (lf 100615985488007) (lf 100615985488007)) (lf 33539064504349) (lf 14564368585) (lf 3391749)) (node (node (lf 1581201) (lf 15772467302) (lf 1581201) (lf 1581201)) (lf 46734412161093) (lf 1859683) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 1925325) (lf 131407143362735)) (node (node (lf 113811198828687) (lf 1335363) (lf 113811198828687) (lf 113811198828687)) (lf 92484965266054652776169490) (lf 6107603027) (lf 2040054)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138605) (lf 9224371956933029675162) (lf 3522841)) (node (lf 55528088969221) (lf 117111747289221) (lf 107598678076771388835266596) (lf 3260747))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 14027432133) (lf 974899)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 99517749035156) (lf 12544308438262509879364) (lf 8389501021)) (node (node (lf 1279072875734867994) (lf 1597547) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 4362592287) (lf 16980353237) (lf 3408169)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 135805726941383) (lf 3424599))) (node (node (node (lf 1140924421) (lf 116558702215196) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 100949364644900102929432590) (lf 1728691)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 1107986125593821334) (lf 12618104422856248573974) (lf 8255168575)) (node (node (lf 10551960982613777367054) (lf 14227955796) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4362575921) (lf 14967070935) (lf 3473717)) (node (lf 127004935774343) (lf 1646665) (lf 57731139051561) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 92919873962120) (lf 936859236700815496) (lf 15906480301)) (node (node (lf 9887797121270329483268) (lf 15771877406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 14027432137) (lf 7986798679)) (node (node (lf 819742003734659206) (lf 125356540198966) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738221977629) (lf 1117012018962530504) (lf 3522821)) (node (node (lf 319523) (lf 16644923512) (lf 319523) (lf 319523)) (lf 55530236715013) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (lf 3288702989) (lf 1794243) (lf 15906513073)) (node (node (lf 44533509398541) (lf 14227767331) (lf 44533509398541) (lf 44533509398541)) (lf 12550856883) (lf 6107586579) (lf 2056315)) (node (node (lf 120407194820755) (lf 138551351017536) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472861) (lf 68725718605853) (lf 3490077)) (node (lf 88255274378863047984037892) (lf 7822338331541218279556) (lf 130307497435301) (lf 3539279))) (node (node (node (lf 10134560903) (lf 15771762704) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 15906480325) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 121510330671253) (lf 139105067180253)) (node (node (lf 14832345243) (lf 16913031292) (lf 14832345243) (lf 14832345243)) (lf 4228309023) (lf 139103053717709) (lf 3162411)) (node (lf 56628003282983) (lf 127007486189767) (lf 1071983720075411622) (lf 3391835))) (node (node (node (lf 4899020805) (lf 136349911810076) (lf 4899020805) (lf 4899020805)) (lf 8781505959783715618958) (lf 16040714439) (lf 8121131093)) (node (node (lf 2080563207) (lf 13087703092) (lf 2080563207) (lf 2080563207)) (lf 4228341811) (lf 9076798002144061571270) (lf 1024065)) (node (node (lf 10671546511) (lf 125358687682646) (lf 10671546511) (lf 10671546511)) (lf 12953559217) (lf 14966972575) (lf 3408183)) (node (lf 6715398561535624495238) (lf 57729259986953) (lf 876643) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 876603) (lf 630851) (lf 9298226494919463764140)) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 14027432081) (lf 16712130775)) (node (node (lf 2293782) (lf 136351656640566) (lf 2293782) (lf 2293782)) (lf 68723570810925) (lf 104576584825608357357961242) (lf 3326221)) (node (lf 1368227) (lf 97926681079912863791333380) (lf 59930162520101) (lf 3375433))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 6241787981) (lf 130857723101360)) (node (node (lf 14026940553) (lf 15301640227) (lf 14026940553) (lf 14026940553)) (lf 11363716799950764785700) (lf 14698602707) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 14228676692) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 68725718491165) (lf 3440927)) (node (lf 125905692598437) (lf 1630279) (lf 1062975421309026468) (lf 3375445))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 8707854109071898083468) (lf 2023651)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (lf 11437512784544503480342) (lf 990909030104334484) (lf 139105000063196)) (node (node (lf 14832345237) (lf 126457259802696) (lf 14832345237) (lf 14832345237)) (lf 106115691372719) (lf 9298154428528259072156) (lf 3326251)) (node (lf 56628540203047) (lf 127007083520135) (lf 66527500755045) (lf 3318163))) (node (node (node (lf 4899282953) (lf 92369580261406) (lf 4899282953) (lf 4899282953)) (lf 35737416622097) (lf 16040714383) (lf 8389566517)) (node (node (lf 5838659591) (lf 125356405981236) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 9076798002144061472918) (lf 3187075)) (node (node (lf 12953313437) (lf 136353804124246) (lf 12953313437) (lf 12953313437)) (lf 581699) (lf 14967087321) (lf 3309885)) (node (lf 22542605918217) (lf 99135754491495030974873608) (lf 1925347) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (lf 3959857203) (lf 14027399313) (lf 16577650871)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 16846151899) (lf 3408153)) (node (lf 29140078370853) (lf 125908377215173) (lf 59930162274341) (lf 3539273))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 5167947789) (lf 958563)) (node (node (lf 10109185075051814371347) (lf 1925155) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1387172460931489828) (lf 12544308438262509879364) (lf 1135045110511911098)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 4362592315) (lf 139103053766869) (lf 3309861)) (node (lf 125906229502117) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3490133))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 7449747535) (lf 2056403)) (node (node (lf 810733704834072708) (lf 126455112319016) (lf 810733704834072708) (lf 810733704834072708)) (lf 135801968320663) (lf 12618104422856248672326) (lf 1007711)) (node (node (lf 34636696870927) (lf 138551887888456) (lf 34636696870927) (lf 34636696870927)) (lf 105015642808479) (lf 6376087583) (lf 3309875)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 66527500754985) (lf 3375461))) (node (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681342992) (lf 44535388905489) (lf 2023543)) (node (node (lf 47832446984199) (lf 136351522422836) (lf 47832446984199) (lf 47832446984199)) (lf 16845856923) (lf 136903762043093) (lf 3260675)) (node (node (lf 1581215) (lf 15772450916) (lf 1581215) (lf 1581215)) (lf 1630403) (lf 14832836817) (lf 3440961)) (node (lf 10920940892388331929636) (lf 114912455614661) (lf 68726792429613) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 114912455598217) (lf 15906676909)) (node (node (lf 15944059559941) (lf 125354929586206) (lf 15944059559941) (lf 15944059559941)) (lf 106114751766697) (lf 114912858284177) (lf 974951)) (node (node (lf 118208171532423) (lf 109963377180726) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 16711885013) (lf 3416479)) (node (node (lf 105563720745104) (lf 136354877866086) (lf 105563720745104) (lf 105563720745104)) (lf 55530505183301) (lf 6913040483) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (lf 1925307) (lf 1695939) (lf 1076488969238724782)) (node (node (lf 927837190414786694) (lf 1597603) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282405043) (lf 5704933395) (lf 16712122584)) (node (node (lf 87421711769747) (lf 12885778496) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 1810525) (lf 3244315)) (node (lf 55528894341157) (lf 125907840311429) (lf 107598678076773038304034852) (lf 3293515))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14832771277) (lf 1007715)) (node (node (lf 14161207443) (lf 16912449571) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 1531287651155091524) (lf 8389500989)) (node (node (lf 1279072875734867980) (lf 16643981379) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 4228341815) (lf 14832803997) (lf 3457321)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 22541129293829) (lf 117658213859356) (lf 22541129293829) (lf 22541129293829)) (lf 12819226767) (lf 14027448519) (lf 1126035161941164210)) (node (node (lf 2080563219) (lf 100067638165556) (lf 2080563219) (lf 2080563219)) (lf 1107989974220062870) (lf 103367511432038389123694614) (lf 7449862207)) (node (node (lf 10671579287) (lf 15772319828) (lf 10671579287) (lf 10671579287)) (lf 1441187619047702576) (lf 14967070879) (lf 3506485)) (node (lf 100617059360903) (lf 44535120453701) (lf 66527500509225) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 96768366002312) (lf 972888033719779464) (lf 139104127590605)) (node (node (lf 9887797121271134814221) (lf 136350046027806) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751733905) (lf 14027432137) (lf 7986798647)) (node (node (lf 963857191810515078) (lf 126456051843126) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311925) (lf 6376104027) (lf 3547567)) (node (node (lf 417827) (lf 16912449643) (lf 417827) (lf 417827)) (lf 55531042086981) (lf 1876069) (lf 3211591))) (node (node (node (lf 10000343173) (lf 85771570872336) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 1925339) (lf 15973843152)) (node (node (lf 10035389090457605750792) (lf 14228414548) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282388627) (lf 14430150867) (lf 1024123)) (node (node (lf 120409073901723) (lf 13422362691) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 68725718556749) (lf 3522845)) (node (lf 88255274414894044026257412) (lf 8412634141899923931268) (lf 129757741859012) (lf 3178833))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 13758931085) (lf 679987)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 11437512784544503578662) (lf 990910679573217476) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 116561655005256) (lf 103914386186389) (lf 103914386186389)) (lf 4228243487) (lf 121510330736797) (lf 3195179)) (node (lf 30239321546759) (lf 113812943986823) (lf 1108012517094375590) (lf 3178845))) (node (node (node (lf 2751602697) (lf 138548935098396) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 13893165199) (lf 8121131061)) (node (node (lf 3691241495) (lf 109963242962996) (lf 3691241495) (lf 3691241495)) (lf 3959840795) (lf 8191327264458147414166) (lf 991297)) (node (node (lf 122606218076311) (lf 126458199326806) (lf 122606218076311) (lf 122606218076311)) (lf 106115624304816) (lf 122610245099679) (lf 3473719)) (node (lf 8486285992611741450374) (lf 57729259970569) (lf 1007723) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 647235) (lf 1957999)) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (lf 7084346957107568115856) (lf 14027432081) (lf 16712130743)) (node (node (lf 18790662152) (lf 138550679928886) (lf 18790662152) (lf 18790662152)) (lf 68723570810909) (lf 14832853203) (lf 3457297)) (node (lf 1466531) (lf 117111747322053) (lf 55531981545509) (lf 3408201))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 7315529805) (lf 15973613744)) (node (node (lf 7674638247921714299016) (lf 15302156388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387172460931489842) (lf 14430134419) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 14362001475) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401632412) (lf 12839492372788972978204) (lf 3490079)) (node (lf 99517145063557) (lf 47834058006599) (lf 129757741613220) (lf 3391829))) (node (node (node (lf 11208417415) (lf 92369446043676) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 1695823) (lf 2023635)) (node (node (lf 117108525670533) (lf 116559507521576) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730988573316399126) (lf 990910679573102740) (lf 139105000063164)) (node (node (lf 12684861581) (lf 13422649416) (lf 12684861581) (lf 12684861581)) (lf 106115691372703) (lf 1826911) (lf 3391789)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 57731273498697) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 98966650126366) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605737) (lf 8781650092566125265038) (lf 7852564565)) (node (node (lf 5838921751) (lf 126455917625396) (lf 5838921751) (lf 5838921751)) (lf 16845873339) (lf 9076798001593970114710) (lf 3195139)) (node (node (lf 1302685) (lf 138552827412566) (lf 1302685) (lf 1302685)) (lf 680003) (lf 1827037) (lf 3350935)) (node (lf 57727112241189) (lf 12101532526851584983048) (lf 2056427) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 1695949) (lf 16040911055)) (node (node (lf 96216999387271) (lf 12885426211) (lf 96216999387271) (lf 96216999387271)) (lf 3557187603) (lf 1712273) (lf 2039929)) (node (node (lf 17044376608787) (lf 116561118134336) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 14967070875) (lf 3424537)) (node (lf 55528357437477) (lf 117111478853765) (lf 107598678076773038304280644) (lf 3162443))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 7315628109) (lf 958547)) (node (node (lf 10134659219) (lf 1335403) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 51131384569883) (lf 15435874371) (lf 51131384569883) (lf 51131384569883)) (lf 35738356211743) (lf 121510733455517) (lf 3211559)) (node (lf 125906229436549) (lf 47833655336967) (lf 108203214782563847118798886) (lf 3539285))) (node (node (node (lf 1140924423) (lf 10469531676) (lf 1140924423) (lf 1140924423)) (lf 16040468655) (lf 6375989319) (lf 2056371)) (node (node (lf 954848892909928580) (lf 11275165736) (lf 954848892909928580) (lf 954848892909928580)) (lf 855784546461073558) (lf 12617996332616565440534) (lf 909407)) (node (node (lf 10551960965571011592206) (lf 117661971955796) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 864796144299262110) (lf 6376054863) (lf 3375413)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 57731273269289) (lf 3391845))) (node (node (node (lf 110512261177481) (lf 13087522846) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 1513254010252525640) (lf 991351)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 9224227824150620029082) (lf 14564384969) (lf 3293443)) (node (node (lf 12953297041) (lf 136354743648356) (lf 12953297041) (lf 12953297041)) (lf 1728707) (lf 1810649) (lf 3506497)) (node (lf 10920940888539839889416) (lf 110514274869385) (lf 13429720636300764741676) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96768366002340) (lf 972891882211819716) (lf 16980484301)) (node (node (lf 24740957921293) (lf 126454441230366) (lf 24740957921293) (lf 24740957921293)) (lf 11879686313) (lf 1712335) (lf 974935)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 136903762026697) (lf 3457285)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3260741))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 1794255) (lf 16040960209)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550840499) (lf 6107619411) (lf 16712122584)) (node (node (lf 120407194837147) (lf 15772155968) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 68725718605909) (lf 3391773)) (node (lf 55528894275589) (lf 125908377182341) (lf 130307497681093) (lf 3342667))) (node (node (node (lf 4764917767) (lf 125353990062096) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 15906513101) (lf 1007667)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (lf 103366241058964) (lf 121510599237843) (lf 68726792364093)) (node (node (lf 10537361557) (lf 16644595832) (lf 10537361557) (lf 10537361557)) (lf 4228341791) (lf 16980353229) (lf 3506473)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 1108016365720846534) (lf 3490135))) (node (node (node (lf 40133315338245) (lf 125354795368476) (lf 40133315338245) (lf 40133315338245)) (lf 16040583343) (lf 16040730831) (lf 8389599349)) (node (node (lf 3691175955) (lf 105565196386356) (lf 3691175955) (lf 3691175955)) (lf 9076653868811560468630) (lf 122609976533143) (lf 14093861976347205419070)) (node (node (lf 10671579279) (lf 136353669906516) (lf 10671579279) (lf 10671579279)) (lf 12953575613) (lf 14967038159) (lf 3522869)) (node (lf 127005875364007) (lf 57729259987013) (lf 893035) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 96768365985928) (lf 972891882211819656) (lf 139104127590573)) (node (node (lf 774704907479523460) (lf 138549069316126) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953460905) (lf 114912724066449) (lf 7986667575)) (node (node (lf 18790662152) (lf 12214689846) (lf 18790662152) (lf 18790662152)) (lf 35738221912093) (lf 8255152219) (lf 3383707)) (node (node (lf 811043) (lf 16913358972) (lf 811043) (lf 811043)) (lf 55531042021381) (lf 57731139264581) (lf 3227975))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 1053962173398220994) (lf 15973843120)) (node (node (lf 10035389090457605734408) (lf 14362001443) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482805) (lf 14698586323) (lf 8389615707)) (node (node (lf 120409073868947) (lf 13423370312) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 51132995575837) (lf 3359007)) (node (lf 99517413531813) (lf 8412670170696942895236) (lf 129757741858980) (lf 3211601))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 15906611405) (lf 111830139851395718072385586)) (node (node (lf 117108525670547) (lf 11274838056) (lf 117108525670547) (lf 117108525670547)) (lf 11437512784544503578646) (lf 990910679573217428) (lf 139105067049149)) (node (node (lf 121506572230805) (lf 117661166649416) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405495) (lf 139103053717661) (lf 3244331)) (node (lf 56628540153895) (lf 127008023060679) (lf 1108016365720617126) (lf 3277149))) (node (node (node (lf 4899086345) (lf 10603487262) (lf 4899086345) (lf 4899086345)) (lf 35737416622121) (lf 16040845519) (lf 8389566565)) (node (node (lf 5838725143) (lf 116560312827956) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 9076798002144061571222) (lf 8389599297)) (node (node (lf 8191210140077751713934) (lf 14362173526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1597507) (lf 122609976598687) (lf 3506487)) (node (lf 1384489) (lf 12101532530700077023300) (lf 1941739) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 745551) (lf 7449927759)) (node (node (lf 17043571204103) (lf 12080930868) (lf 17043571204103) (lf 17043571204103)) (lf 1466419) (lf 1712329) (lf 16577781975)) (node (node (lf 18790662152) (lf 12885450816) (lf 18790662152) (lf 18790662152)) (lf 68723570745373) (lf 16846135515) (lf 3522835)) (node (lf 1859747) (lf 125907840344261) (lf 59930430971941) (lf 3457353))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 6241755205) (lf 15839396016)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 1387172460461703204) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 14362894422) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 14832853205) (lf 3522847)) (node (lf 125906229469349) (lf 56630151028807) (lf 1892455) (lf 3424597))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 5436465223) (lf 2023603)) (node (node (lf 117110136348821) (lf 117659019165736) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841239) (lf 1761367) (lf 139104999932092)) (node (node (lf 1302559) (lf 15772221512) (lf 1302559) (lf 1302559)) (lf 106115691307167) (lf 6376087639) (lf 3178801)) (node (lf 88859811120685952352403462) (lf 118211393151111) (lf 57731273498665) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 100066161770526) (lf 110512261111943) (lf 110512261111943)) (lf 26941055115281) (lf 1712209) (lf 7852564533)) (node (node (lf 47832446984211) (lf 12080472116) (lf 47832446984211) (lf 47832446984211)) (lf 16845889723) (lf 14564384981) (lf 3227907)) (node (node (lf 12953313425) (lf 126459138850916) (lf 12953313425) (lf 12953313425)) (lf 811075) (lf 1827033) (lf 3375425)) (node (lf 57727649128487) (lf 12101532530700077023240) (lf 1941613) (lf 3309933)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 1679555) (lf 16040911023)) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (lf 3959873587) (lf 1728595) (lf 1693419988264583272)) (node (node (lf 32437673631771) (lf 117660629778496) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 14698569883) (lf 3473689)) (node (lf 29139809902597) (lf 125907571875973) (lf 107598678076773038304280612) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 7315496973) (lf 958515)) (node (node (lf 10403094675) (lf 1925283) (lf 10403094675) (lf 10403094675)) (lf 103366241173668) (lf 1531287651155091538) (lf 8389615725)) (node (node (lf 51131384569869) (lf 15436636262) (lf 51131384569869) (lf 51131384569869)) (lf 4362592311) (lf 139103053766813) (lf 3309863)) (node (lf 6641602578041397330052) (lf 56629748359175) (lf 108203214755541699262988326) (lf 3359063))) (node (node (node (lf 2751537159) (lf 13087506460) (lf 2751537159) (lf 2751537159)) (lf 12819226791) (lf 7449731143) (lf 1859795)) (node (node (lf 954862087519248530) (lf 15771959336) (lf 954862087519248530) (lf 954862087519248530)) (lf 1107989974220161190) (lf 12618104422856248672278) (lf 909375)) (node (node (lf 10551960982613777399830) (lf 125358553464916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 860289795624386718) (lf 6376054815) (lf 3391797)) (node (lf 100616656707719) (lf 8486466154191170060422) (lf 66527500738633) (lf 3424613))) (node (node (node (lf 756683911430455428) (lf 109961766567966) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 1513254010252525584) (lf 8121147495)) (node (node (lf 118208171532435) (lf 105565330604086) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 16711885015) (lf 3326211)) (node (node (lf 1286289) (lf 138553766936676) (lf 1286289) (lf 1286289)) (lf 1859779) (lf 1810641) (lf 3522881)) (node (lf 10920940892388331929608) (lf 114912455614601) (lf 13429788191944845393964) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 16980484269)) (node (node (lf 42333143965709) (lf 10604077086) (lf 42333143965709) (lf 42333143965709)) (lf 12953460909) (lf 14027448465) (lf 974903)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977645) (lf 16711885001) (lf 3514795)) (node (node (lf 303139) (lf 16643981419) (lf 303139) (lf 303139)) (lf 46734143692805) (lf 15504023779) (lf 3293509))) (node (node (node (lf 9592613182895642705925) (lf 3506559) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1417261) (lf 1925327) (lf 16040960177)) (node (node (lf 26939175837705) (lf 13423108168) (lf 26939175837705) (lf 26939175837705)) (lf 12148170899) (lf 5839151123) (lf 2040024)) (node (node (lf 102815008776339) (lf 136352327729216) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 51133398294557) (lf 3440925)) (node (lf 88253503491431971867082756) (lf 8412670172896167502018) (lf 125909316706469) (lf 3391821))) (node (node (node (lf 4765048839) (lf 9664552976) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14832738501) (lf 811091)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 119311307415701) (lf 114852565098911132447113276)) (node (node (lf 12684861595) (lf 16912449603) (lf 12684861595) (lf 12684861595)) (lf 4228309039) (lf 16980353181) (lf 3522857)) (node (lf 25841275035655) (lf 118211393167559) (lf 1108016365720846502) (lf 3539287))) (node (node (node (lf 2751537157) (lf 126454307012636) (lf 2751537157) (lf 2751537157)) (lf 16040452239) (lf 14966972615) (lf 8121131109)) (node (node (lf 5838659603) (lf 12080144436) (lf 5838659603) (lf 5838659603)) (lf 4094124083) (lf 135804653068439) (lf 1024121)) (node (node (lf 12819095707) (lf 138552693194836) (lf 12819095707) (lf 12819095707)) (lf 12953575601) (lf 14967038111) (lf 3359031)) (node (lf 127005875298439) (lf 40136939708425) (lf 909419) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 483373) (lf 972891882211803272) (lf 139104127393965)) (node (node (lf 918828892453732493) (lf 11274616867) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879653521) (lf 1712333) (lf 16712130791)) (node (node (lf 18790662152) (lf 15772074038) (lf 18790662152) (lf 18790662152)) (lf 33538661785629) (lf 6376087635) (lf 3244301)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (lf 97926090784102505085681668) (lf 57731139264549) (lf 3342663))) (node (node (node (lf 13221568645) (lf 9663963152) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 1679437) (lf 130857723101360)) (node (node (lf 11879456905) (lf 14362632278) (lf 11879456905) (lf 11879456905)) (lf 1387141674136125476) (lf 14295916691) (lf 8389615675)) (node (node (lf 837756402579759250) (lf 14227767363) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 68725718556701) (lf 3408159)) (node (lf 95119098552453) (lf 8412670172895966150788) (lf 125909249589412) (lf 3293521))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 3288719375) (lf 15906480269) (lf 2056439)) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (lf 11437512780695877238806) (lf 972894631594852500) (lf 139104127525053)) (node (node (lf 12684861589) (lf 125357748158536) (lf 12684861589) (lf 12684861589)) (lf 106115691405471) (lf 139103053652125) (lf 3309867)) (node (lf 56627600613383) (lf 118210990497927) (lf 9076870067985174806694) (lf 3342685))) (node (node (node (lf 40134926016521) (lf 10940039198) (lf 40134926016521) (lf 40134926016521)) (lf 26941189333009) (lf 14966972559) (lf 8389566549)) (node (node (lf 3691175943) (lf 117659824472116) (lf 3691175943) (lf 3691175943)) (lf 12685107379) (lf 9076770979996205891734) (lf 3162371)) (node (node (lf 10671595665) (lf 15772336214) (lf 10671595665) (lf 10671595665)) (lf 565315) (lf 1004422578034032798) (lf 3522871)) (node (lf 26940786663461) (lf 12101424440460528091144) (lf 1958123) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 876635) (lf 7449927727)) (node (node (lf 25840603766799) (lf 12214255651) (lf 25840603766799) (lf 25840603766799)) (lf 3691421747) (lf 14027399313) (lf 16577781943)) (node (node (lf 2293768) (lf 13087801408) (lf 2293768) (lf 2293768)) (lf 95509714830349899919622172) (lf 14832853147) (lf 3375385)) (node (lf 1351717) (lf 112713432342661) (lf 57731139018789) (lf 3490121))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (lf 90673421238059478307602444) (lf 7315497029) (lf 974965)) (node (node (lf 5570224147) (lf 15436374118) (lf 5570224147) (lf 5570224147)) (lf 11363716799950764785700) (lf 1744981) (lf 16846119099)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 16980353243) (lf 3227941)) (node (lf 125905424130181) (lf 43435608825863) (lf 57731273252903) (lf 3473749))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 6376005711) (lf 2056419)) (node (node (lf 117110136283269) (lf 125355600674856) (lf 117110136283269) (lf 117110136283269)) (lf 105015642742935) (lf 52232641372183) (lf 139104060407996)) (node (node (lf 17044242358287) (lf 136352864600136) (lf 17044242358287) (lf 17044242358287)) (lf 105015911309471) (lf 52232909938719) (lf 3277107)) (node (lf 100617059377319) (lf 127008023044231) (lf 66527500755017) (lf 3342691))) (node (node (node (lf 110510650499205) (lf 105563719991326) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 44535523123217) (lf 7852433461)) (node (node (lf 47832447049751) (lf 15772057652) (lf 47832447049751) (lf 47832447049751)) (lf 12550824091) (lf 119311441764553) (lf 3252619)) (node (node (lf 1302673) (lf 15301697636) (lf 1302673) (lf 1302673)) (lf 1614019) (lf 1827025) (lf 3408193)) (node (lf 26940786647049) (lf 12101532530700077006856) (lf 68726792429645) (lf 3342701)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 1794253) (lf 16040714415)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 5839167571) (lf 16712122584)) (node (node (lf 50029859676187) (lf 125357211287616) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 16846119067) (lf 3490073)) (node (lf 55528894308389) (lf 125908377247941) (lf 107598678058756990325784612) (lf 3244363))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 100344827939109294114897932) (lf 974931)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 103366241173652) (lf 1531287650685304900) (lf 8389615677)) (node (node (lf 1279055281468424204) (lf 1925187) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 4362592303) (lf 14832804045) (lf 3375401)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 131407143526599) (lf 3408215))) (node (node (node (lf 4899020807) (lf 109961632350236) (lf 4899020807) (lf 4899020807)) (lf 11745419407) (lf 7449862223) (lf 1859763)) (node (node (lf 954862087519248516) (lf 136350717116456) (lf 954862087519248516) (lf 954862087519248516)) (lf 1107989974220161174) (lf 12618104419007622332438) (lf 778303)) (node (node (lf 10551960982613777399822) (lf 126458065109076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1581121) (lf 6375989279) (lf 3424565)) (node (lf 127005875314855) (lf 8486466157489704943750) (lf 66527500738601) (lf 3457381))) (node (node (node (lf 900799099506311300) (lf 116558836432926) (lf 900799099506311300) (lf 900799099506311300)) (lf 12953460911) (lf 14027448521) (lf 8121147479)) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 136903762043081) (lf 3350935)) (node (node (lf 1581213) (lf 15435915366) (lf 1581213) (lf 1581213)) (lf 1613893) (lf 122060556402896) (lf 3547567)) (node (lf 10920940892388331913224) (lf 119310502125705) (lf 16980484325) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb8a4c8c3b909b1 0xb7a16dc2db0caa 0x127c26e42e38546 0x1f6e40d87da9327) (w 0x136e270863f09b5 0x45438b870d0f7a 0xa5c33b82b289c3 0x265e41187bc932b)) (q (w 0x192416749998f22 0x208c3b3499b8b7a 0xb344cfc717133b 0x20624d0c2970222) (w 0x197c2e348199036 0x3cc08849a38caa 0x24404e80b2934b 0xe41d5409d885a))) (q (q (w 0x1b4426584cd0bfe 0x4ba4d3c4ad0d66 0x1c5a0a2c145017a 0x26ae26e89a9932e) (w 0x13724d6c06d022a 0x13324d7c6410c96 0xb324d8c6d10cb2 0x26d607b89b3852e)) (q (w 0x20824dbc49f0979 0x194c27849b99046 0x15941e384eb89d6 0x26ee1cd84ce89e3) (w 0xc2415949bd81ae 0x2706325863b137f 0x270e47d85ff11e1 0x1b424e2c3250da5)))) (q (q (q (w 0x5e444649c78c9e 0x8924e5c9291393 0x16e21a7c34f06aa 0x206c39243558b06) (w 0x1ef441187b08e4b 0x273e0bc8926939b 0x203439349d19116 0x208437249d38ebe)) (q (w 0x206c3bb48218e1a 0x275e40b879c93ab 0x13644ecc9cd097d 0x19324edc49f0cd2) (w 0x1d7a3ffc70d0ffe 0x1ff43e1475f901a 0x26743ad49dd8fd6 0x2786323859e93bf))) (q (q (w 0x16aa4f1c81b0f65 0x77c2e549e58bfe 0x1d724f3c3cd0d2a 0xabc4eac36313aa) (w 0x27ae34c82de93d3 0x1ed24f6c3cd09dd 0x130439387b5901a 0x159c27649ef8286)) (q (w 0x27ce1c984ca93e3 0x6b40da89790449 0xf3c27549f5831e 0x276e33f89da93ef) (w 0xae24fcc99d0ee9 0xd8c31e87790ebe 0xa0c112477993d2 0x27ee3b382ca93d3))))) (q (q (q (q (w 0xaba4fec2970569 0x1a92157c2b90c7a 0x17fc36b42b98d26 0x1c1e38387288d4b) (w 0x1e8a394c1b50419 0x84c20c874f0fa2 0x280634886a293ff 0xafa501c1dd05c1)) (q (w 0x281e0678a05854e 0x1b52504c28d06d5 0x18ec2614a0b864a 0xbf436a44bb8976) (w 0x1d42506c5230987 0x202a3a8c2130dfe 0x1332507c75d1036 0xcb436a4a118956))) (q (q (w 0x285635a82249427 0x103250bc54d0999 0x89250cc40b0882 0x206c3ae4a1b8472) (w 0x23044a28018943b 0x287e30286d6928b 0x1f4c3b14a218a9e 0xad4512c7b91447)) (q (w 0x1eda514c4bf144f 0x12fc515c7df0ffa 0xcb415f4a2d8b3e 0x28c60eb82da945f) (w 0x13ba3dcc7d30f71 0x6441044a338cc2 0x17d436b4a35831e 0x28e64f1880a946f)))) (q (q (q (w 0x18aa51dc8230fc9 0x1acc2904a3d8bfe 0x1d8c383813e947f 0x29062a2857e827f) (w 0x84a521c64b097d 0x784105474f8e9e 0x291e2a38a12948b 0x18aa524c4690c45)) (q (w 0x6b41064a4b8892 0xa1431a42838506 0x1c0c3b44a4d8c0e 0x27f414b875d059a) (w 0x62381c6810cd6 0xb8243dc86f10f6 0xa8c5174a4f8d32 0x2946146820a945f))) (q (q (w 0x20723afc75f1039 0x1a3c34f4a53901a 0x295e19e82ca94ab 0x29663ae881b0e81) (w 0x198a52dc3990b5d 0x192c1594a5d8d6e 0x2986282869e94bf 0x186420c89d70ff1)) (q (w 0x209440687c08c33 0x1fe640386f48f83 0x892412c0050e9a 0x1e7a4ebc31d0656) (w 0x1fe620c80050ff2 0x1e7a531c68f0d41 0xa8c1604a65900e 0x1ecc40d879294cf)))))) (q (q (q (q (q (w 0x29ae30585aa94d3 0xb2a536c60b0b59 0x29c63438a6f852e 0x29ce18f832f0449) (w 0x32237ec6ff0df9 0x191c2cd46ff854e 0x29de11f822494eb 0xb8c16082bf06ae)) (q (w 0xaa43314a798546 0x12e41bf85aa94f7 0x1f163e987c494fb 0x32c5024a7f8eda) (w 0x32e0658a2e940b 0x28ba540c2a90449 0xcf45384a2f81a2 0x2a0e32384be94e3))) (q (q (w 0x2462542c6b30cc5 0x18aa543c91f070a 0x1a7a544c633047a 0x29fc26d4a8b89f2) (w 0x26d634689b4951b 0x2a3e3158a890c21 0x1e5a548ca7f059d 0x1c2c3904a938fa6)) (q (w 0x12e254ac1170e43 0x1ed440e4a97870a 0x1bdc37a80048f6b 0x1bde38689fa8deb) (w 0xdaa40ec719022d 0x12f24fdc25d04ae 0x18aa54cc2b50c96 0x11143084a9b88ea)))) (q (q (q (w 0xfca54ec62d0c66 0x1ac08a4a9f8bc2 0x29762588a5c9543 0x23c254fc071153d) (w 0x240a551c8eb070a 0xb7a552c909070a 0x2a060c881e51502 0x198a553c2a30579)) (q (w 0x1c2c3a34aa985ea 0x1dbe385876e8e8f 0x1d92555c1db0449 0x2094109470b8e16) (w 0x20960dc8aa68ecb 0x240a3a6c74d0425 0xfca556c8d103be 0x1e7c20c4aaf80e2))) (q (q (w 0x2ac618c82248f3f 0x45a092c1250a41 0x206c38c4ab380b2 0x1f6c3c9475d8eba) (w 0x2ade01b82be956b 0xad255cc23f057d 0x1a1c52b4abb8cee 0x2af61a489a094af)) (q (w 0x2b063438abf81d6 0x1c743cac7fd0f29 0x12fa562c1171587 0x1b44194ac794d2) (w 0x18342d64ac980e2 0x1a1c07582d09597 0x2b3e4f18718959b 0x2b4e08b8ad1897e))))) (q (q (q (q (w 0x1bbe37886ef0009 0x1d6a378c3491599 0x1ff43a14ad5932e 0x137a56bc71d0e87) (w 0x1a3407989a51352 0x2a4426f4ad9893e 0x2b763858aba95b7 0x2b7e25e8acf0221)) (q (w 0x2aea570cacf0979 0x452571c1870316 0x203438d4ae581de 0x2b9e15482fa8e37) (w 0xb2616886410591 0xad2168c0ed10e9 0xa5c1674ae98eba 0x2bb61d285ae95d7))) (q (q (w 0x1c363868767059d 0x288e38f8a230565 0xe942694aef8c6e 0x12bc155866295e3) (w 0x23f40ef88ca95e7 0x2bde411873e95eb 0x1a3456d47678ece 0x2be625584ec95b7)) (q (w 0x137a051c25f0145 0x29fc26f4afb81c2 0x2ac2169c68d05a6 0x277c1594ab18642) (w 0x16bc22485ac95fb 0x2c063a381f895ff 0x1f62581c4ab099d 0x19242ce4b059046)))) (q (q (q (w 0x3dc1694b07856a 0x1c40fe42d38692 0x2c2e28386a69613 0x1a4c586c5070d45) (w 0x54008810a961f 0xee42ae84da9623 0x137c32385b89627 0x2c5e0bc8874962b)) (q (w 0x36a58cc52f136d 0x13f45004b1b8176 0x196c11c82bc963b 0x2c5a58fc23d0da6) (w 0x26a40874b2181da 0x2a9a592cb131647 0x12f255bc2a3156e 0x47c4ff4b278a5e))) (q (q (w 0x12542034b29823a 0x2b3c0874b2b89f6 0x264c3e086e4965b 0x2cbe0bf88688f83) (w 0xd6a598c5030d45 0x172a599c2150432 0x42a59ac68f0b0e 0xfda59bc009000e)) (q (w 0x2cb425f4a6994d2 0x1f7652987dc965b 0x2c0a529c56509d1 0x15842744b3989ea) (w 0x12cc2774b3b8962 0x12fa59ec69901fe 0x2786339838513c2 0x13ba59fc0ff1289))))))) (q (q (q (q (q (q (w 0x12f25a0c4f30aea 0x20fa5a1c993139a 0x2c625a2c07100d6 0x26345584b478cde) (w 0x1f4c3f64b49864a 0x2d36390810e9697 0x12fa570cae1021d 0x2d3e48f8a870ce6)) (q (w 0xaf23cbcb4b0f2d 0x2d2e10c82a5037e 0xb823f3c81b0fcd 0x25125a8c05500ae) (w 0xafc55380bb006e 0x185c4ff4b538546 0x14bc59746178c2a 0x2d5e24a840e96ab))) (q (q (w 0x171a4ccc99907e5 0x70c2dd4b598b0e 0x26dc4e684de96b7 0x273624f86890772) (w 0x13043dac7b50d8d 0x1b1c3ee859c8983 0x1f7633685f90336 0x166a5aec7d30fc1)) (q (w 0x47c0a04b5f9456 0x1fae3fe87ea96c3 0x1eca5b1c52f1399 0x2a8c25f47b38fce) (w 0x1f723f3c3e1093e 0x2bdc3f247dd862a 0x2bde04b8b288fcb 0x46c04a80970ec9)))) (q (q (q (w 0x2560ae8161023a 0x2d964b9855d1119 0xafa3efc7fd0fbd 0x79416e4b678cb6) (w 0x2dae4cb880896d3 0x13b25b6c34d0449 0x13d457c4b6f8af6 0x2dc61bf859e95f3)) (q (w 0x2dce015802d0589 0x2dd634b80bb05c5 0x254251cca390979 0x259a5bbc5e30bb2) (w 0x1b4a5bcc6650cd2 0x1b9c4b94b7b8bfe 0x2dfe373896696fb 0x137c2cf8b050f79))) (q (q (w 0x1ef62c183b9070a 0x2612582c6e712b1 0x1b9c4894b818dce 0x286e12c8a1a9707) (w 0xaf25c2c04d0b95 0x197c1604b878cbe 0x2e2e24a86329713 0x125c6c44f0121)) (q (w 0x21459446fd8dfa 0x13aa5c7c1410286 0xc545c74b918ac2 0x57404c80971652) (w 0x1c9e393873102c2 0x1cc62c386950b95 0xd6a5c9c1e705c1 0x1ba44934b9585da))))) (q (q (q (q (w 0x2e660dd82c0972f 0x127c1c289d909b9 0x98416e4b9b8ce6 0xb8c12e82e0973b) (w 0x12143194b9f8546 0x1ad45cf82249743 0x1b9c4944ba38c9e 0x2e9e2c185ba974b)) (q (w 0xb8a5d4c69716d1 0x2e7c5ca4bab8d2e 0x2ae41604b9585c6 0x2b1e56383f29573) (w 0x16f23bec77f0ef9 0x2ebe1dc8bad8b06 0xafc5cf8a791729 0x1a245d74a798546))) (q (q (w 0x2ebe12186d6972b 0x6fa04fc09f08e5 0x2ec616084cf0732 0x1c7a5d9c4950819) (w 0x2d742cf4bb596ba 0x2cb408786470e3e 0x1c06d4b5d8ce6 0xb725dcc00f176f)) (q (w 0x20343f44bbb80a6 0x20363328b188fd3 0x133258cc6e71189 0x1b9c47d4bbd8a82) (w 0xc9c18d8224977f 0x2f0e33b8b269783 0x2f1610a821d0669 0x2d0a5e3c5870b89)))) (q (q (q (w 0x9fc5e04b43893e 0x2f2e1a982da9793 0x2eca39ac77f0e69 0x29943c14bcd87a2) (w 0x16c2532c3910832 0x2f463688bcf8cae 0x2f4e4ac838512f9 0x1ae2051c0510145)) (q (w 0x17bc31146b98be6 0xf7e1bc83de8c47 0x16221edc37907b5 0xde41ec458986fa) (w 0xe9e1bb83a687b3 0xeba25ac37b0969 0xddc1d443af86ee 0xeae1bb83aa8753))) (q (q (w 0x13c21d6c3770759 0x6440f444f189f6 0x7ae0c881ea83d3 0x18421eec37907b9) (w 0x63c0df46118bda 0x6f60c781bc837f 0x29220e0c18f0381 0x1a4c1714a498bde)) (q (w 0x2a2e3488a8a97ab 0x286a5ebc6930d41 0x17942fe4a1b831e 0x17ee2f285fa8bfb) (w 0x7520e9c18903a5 0x62c15041d58312 0xe461b783908543 0xf121e1c3710785)))))) (q (q (q (q (q (w 0x61c0d343c586e2 0xe3e1b7838e834f 0x6a22c2c5e90b09 0x61c0d541a9830e) (w 0x2f6633589fc8357 0x27f2522c0751489 0x1a3c58649fd8cee 0x2e562e98b94961b)) (q (w 0x28024c8c6891321 0x3b458944ff89fe 0x2c9e3378b269627 0x2a0258fc32b163d) (w 0x8845a54a818d2e 0x269e21489a69697 0x27230bc5e70c2d 0x1a243de409d8026))) (q (q (w 0x1bee37d80048f7b 0x12379c6f30009 0x1c0401340058df2 0x1c0638280268df3) (w 0x2e2013c709004d 0x1d2410940b98e2a 0x84e3a582128e0b 0xa8211bc753046d)) (q (w 0x1d6415047098eae 0x1c563cd84188543 0x10623a4c79d0831 0x1e8c20c474b8f42) (w 0x10663d284188ea7 0x118221fc7a7087d 0x1f2428844618f52 0x1d5e3eb85848a23)))) (q (q (q (w 0x19322c2c7d50b09 0x201432647599002 0x1936401864c8f37 0x1be2396c8230e59) (w 0x206c11b46f99036 0x10fe40d843e846f 0x1d62288c81b0a21 0x1ff438947599036)) (q (w 0x1c063fe87008e27 0x1cca38fc7d30e3d 0x1dfc39547338fa6 0x9e3bf80268e57) (w 0x1c1205cc77f0171 0x205438a4705902a 0x1bce40b86f28e2b 0x1d22109c8170425))) (q (q (w 0x201c39b4749902e 0x1dfe40387828e6f 0x1e123c1c8070f19 0x1fec00247858ff6) (w 0x1d2e3fd874a800b 0x1eba3c3c7d10f0d 0x1f4437d478d8fa2 0x1d4e3e887528df7)) (q (w 0x62388c7730e21 0xdec00c44238846 0xdde1bb801886f7 0x623b9c89f0031) (w 0xdb400c479d9282 0xde61bc801886db 0x621bec37d0031 0x10a400c441d883a))))) (q (q (q (q (w 0x1e8646780188853 0x623d1c9390031 0x24c400c47a5925a 0x1ea648b80188f4f) (w 0x623d7c9490031 0x240400c47c9926a 0x1f4e49e80188fa3 0x623eac8e90031)) (q (w 0x217400c47d7907a 0x5e00b842c8033 0x10b23fdc8a30859 0x4c216400d801a) (w 0x10b645e87fa8027 0x1dca2c4c1950b11 0x22ec3ce4773830a 0xdb6450836c8f3b))) (q (q (w 0x1d5a1bec19506f9 0x6342c24757831a 0x1e8644887a08b0b 0x1e923d1c8b30f45) (w 0x22ac3d347a5914e 0x1ea644e87a88f4f 0x1f223d7c8c50f5d 0x22643e847c9915e)) (q (w 0x1f4e45b87d28fa3 0x1f5a3eac8950fa9 0x214400c47d79062 0x1fee54082da8033) (w 0x2723fec41f134d 0x174c3de409d800e 0x20060cf8b068f7b 0xdea401c19f0b45)))) (q (q (q (w 0x133426984af0736 0x177c4a748058a82 0xa643b248078bc6 0xe6420748158536) (w 0x5c4a24817892a 0x206e4c4800d0026 0x103a411c7db0b39 0x172a418c495073a)) (q (w 0x21460ef883d8d2e 0x18d435a82850661 0x21762ff86d70da2 0xb0244fca0f0565) (w 0x2572451c1b5054e 0x27fa45ec6690cce 0x167c2f2822b086e 0xee447948cf8b3a))) (q (q (w 0xeec37a48e991d6 0x240626e84db094e 0xe0c0438479087d 0xb0221fc5f70a62) (w 0x24b615189178366 0x24c644185dd10f9 0x24d648485dd1205 0x24e64ae85dd1295)) (q (w 0x25f249ec67f1325 0x15fa4a0c6650cce 0x19ac4784949890a 0x177447849a78cce) (w 0x17744ac4a8191d6 0x20c4f74b0792fa 0x5825edc673071a 0x58404c815d15ee)))))))) (q (q (q (q (q (q (q (w 0xa5c57e89b495ef 0xdc15e4bdd8676 0x2d2e5a582a517bf 0x1fe25f0c781071d) (w 0xfda5f1c4a30942 0x2b3c25d4be5958a 0xaca5f4c11717cf 0x290e50e89e31486)) (q (w 0x1b5c36a823d1429 0x7240e78764847b 0xdc12181be8ecb 0x1b5432d82bd057e) (w 0x2d2c15f4a158dae 0x39437a4b4b854a 0x2fb632c84ee97d7 0x4425f7c1cd174d))) (q (q (w 0xa7c1664bf181ca 0xb7a072c0e517e7 0x1a64151810506a6 0x203a5fac9111116) (w 0x148c51b4bf78e86 0x2fee071811097f3 0x12f4325863f0599 0x1c6438b89e3133a)) (q (w 0xb325fec0eb0222 0x1ad436a4bff8c96 0x300e22580909803 0x5be41c816f10b1) (w 0xdb2602c1cd0b79 0x27ca603c0cf01ae 0x35c2664c098a92 0x15b42b5881a9817)))) (q (q (q (w 0x4c00b87a88ad7 0xe141fb456d801a 0x72c1674c0d80e2 0x2fae0778bea981f) (w 0x20b2608c0710229 0xb320bdc17b02e2 0x40c4fb4c1381d6 0x305602c810c93ef)) (q (w 0x305e07e81031289 0x12e259fc107167d 0x17f260cc37306de 0x10cc60dc7150fe2) (w 0x306a219c5e50456 0x1c143aa4c1b8bca 0x1c543d5427984f2 0x1a541e684e88eab))) (q (q (w 0x307611585fc8f57 0x167260fc2a3057d 0x9844eb4c218bd2 0x1eba611c1910bde) (w 0x16f2612c10701fe 0x9345d34045808a 0x19c08b425184a2 0x117e22f85b8984f)) (q (w 0x21ae192832310d5 0x112614c325183d 0x1c8440940438086 0x30ae34e8115008b) (w 0x7ea616c5830b35 0xc945534c2f80e2 0x30ce21d8c1a9863 0x30d621a843b0b45))))) (q (q (q (q (w 0xc94161865b0da9 0x30e621d859a986f 0x134261dc3cd0b89 0x12642044c3d8956) (w 0x2eb633e8bac987f 0x3082620c07107e9 0xec1bb4c218bca 0x311603881169887)) (q (w 0x6fa623c1e505c9 0x1745724c498c0e 0x2de05b84bc95cb 0x3400b80130f45) (w 0x68403381fe9897 0x12ac27b89ec80cf 0x313e33e8ba6989b 0x1eba628c69905c5))) (q (q (w 0x1d0c0fe4c5381ae 0x2b5c0ff4c558e3a 0x2a4c4084c57822e 0xc944628b4898b3) (w 0xdc5d781be9693 0x310a5d7cc291862 0x4141724c43831e 0x15b6492856c98b7)) (q (w 0x31762f285e90b35 0x203a62fc0eb059d 0xde2630c69d0fd6 0x1fd42fd4c63802e) (w 0x9cc3a747f58ea6 0x7942e34c6584da 0x4c3e44c678c3a 0x31a64b78017001a)))) (q (q (q (w 0x2ca635c35106d5 0x2cfc2764c6d814a 0x2ae45d84c6f8d32 0x2ec64de82a7019e) (w 0x1a641e7810709dd 0x31ce25084b898e3 0x15ae60b856b09d5 0x7f260bc68b17dd)) (q (w 0x1e541fb47e58fca 0x35460f4c758e3a 0x31144ab4c778646 0x31ee0e681fa98f3) (w 0x16f263ec6b31035 0x160c2ea8bef08ba 0x1eaa5f7c1cd0d16 0x1bc263fc4f70956))) (q (q (w 0x892640c115133e 0x1ad42e585c504c2 0x1b5c36a86070cae 0x321630d881a9907) (w 0xdaa640c0eb1901 0xf342064c87866e 0x1204245881a9913 0x3236640888a9917)) (q (w 0x133426784470755 0x324600480cf191f 0x45a649c6b50da5 0x2adc0df4bb5976a) (w 0x18742e64c95954e 0x45c56b81fa992f 0x326e30386d29933 0x42264ec22513ae)))))) (q (q (q (q (q (w 0x327e27684e900aa 0x310a0e3c1c703f9 0x341d54ca18026 0x133426784471947) (w 0x329e3b787ee994b 0x32a608a899f0591 0x133237bc6f70e7d 0x16f227cc4ab09f2)) (q (w 0x160c34581cd0fca 0x2b5c08a47e58baa 0x32ae38d810c95af 0x32b6143827f0449) (w 0x32be0c9818f0579 0x172a658c0db0581 0x166a659c4f30cba 0xa444244cb58fb6))) (q (q (w 0xf1c1e78c62996f 0x32e63458c0498c7 0x26f265dc0cf06f1 0xe5c2074cbd8956) (w 0x171413081e8997f 0x17c42c44cc18b96 0x103401784048b13 0x33161d784049987)) (q (w 0x133a663c99d0591 0x2f7c15f4cc9819e 0x332e07082c897bf 0x1dc1cb848d080d) (w 0x123628a86b8872f 0x14561e7810709d5 0x1fba35cc4b306f5 0xd645b44ccd8e42)))) (q (q (q (w 0x333e1d8840c96d3 0xaf2668c0eb1101 0x19543698bdf1892 0xc943508c498c9e) (w 0xe0c2fb859a99a7 0x306449743838cda 0x3ac19d82cc99ab 0x33661d884e899af)) (q (w 0x81a66dc4490755 0xec41f74cdd832e 0xf0e02383c299bf 0x116622c84550b71) (w 0xdc41b783ed1255 0x338e0eb82dc99c3 0x6fa672c6691685 0x2dec6244ce78732))) (q (q (w 0x33ae23383de99d3 0x2382676c55d1685 0x1bac46f4cef8dce 0x33ce2b986d499e3) (w 0x1b4267ac54109a5 0x1ba44704cf78bfe 0x2e4e34b8b9299f3 0x130632186470981)) (q (w 0xfca321cb1d11a9 0x12c5c24cfb870a 0x33f63008634970b 0xf6a67fc5f50b35) (w 0x2362680c4ed08ce 0x339a681c8d10bae 0x1e041c84ce78736 0x2ae40df47818dde))))) (q (q (q (q (w 0x6e42d64d058582 0x265c4c94d078c06 0x2a5e3398a969a13 0x16aa685c5870b59) (w 0x9945ce4d0d8b0e 0x343e25584ee973b 0x134a688c6891325 0x2eec5ea4d1399ce)) (q (w 0x12ea5ddc2a30d26 0x14c0f54bd5870a 0x345e0e182da9a2b 0x1bf268cc2311835) (w 0x106448080e701e2 0x27742dc4d1b8f3e 0x271c3504d1d89b6 0x1cdc3cf4d1f8bfe))) (q (q (w 0x348632d86d08e6f 0x33a2691c9dd0b79 0x12ac2654ce9864a 0x349e3428b429a4b) (w 0x132a694c3851459 0x344a695c5010732 0x13d45084d138a02 0x344e68982c09423)) (q (w 0x2c564cb8a3b1629 0x7aa50dc34d1435 0x2a9a696c2db04ae 0x140c15c4a1b9436) (w 0x34c62a086d69a5f 0x12fa699c4950c69 0x3445cc4d3596be 0x34e60838d0e9a6f)))) (q (q (q (w 0x34ee2b2847f0afd 0x143e285850f0979 0x20ea69ec0f309bd 0x126c1f78d3f80da) (w 0xfbe1b7837108ea 0x34fe0be8d3f0229 0x2db61b58c6b16d9 0x198a6a0c99d1011)) (q (w 0xcf41664d438b0e 0x351e36a89469a8b 0x352626580390999 0x4426a5cbe70221) (w 0xa9c6214d4d8e42 0x251a6a7c2c5057e 0x12542bf4d519416 0xdcc1b88d3c9aa7))) (q (q (w 0x26926abc68d1aab 0x356e3e38d598e42 0x357e4998d5d9aae 0xaca6b0c8ff163a) (w 0x1b9c4a34d63944a 0x147c3738d509acb 0x202434e4d518a2e 0x1b9c4a14d67932e)) (q (w 0x13ec2bf4d699ac2 0x130c4ca4d6b892a 0x12fc3dd84c38e16 0x35b6335836f06e6) (w 0x132c05e803901b1 0x35be28b851d099a 0x13d46b8cd3d1265 0xacc3ad89971ade))))))) (q (q (q (q (q (q (w 0x24bc36a82fd0652 0xdc46b489471ada 0x1a0428b851f06e6 0x3544473866b052e) (w 0x35466b0894311fe 0x35a6069839b09a5 0x1b546b6c2fd0565 0x166a6b9c9471adf)) (q (w 0x17fc49b86670bba 0x35d61ba836f0bea 0x24aa6bbc6eb1229 0x1bac4a14d79892a) (w 0x354448a8d611af7 0x35861e485c49aa3 0xb126bec5df0b3d 0x1a5461d4d7f836a))) (q (q (w 0x5c006836c9877 0x24ba6c1c4851b03 0x199433489470a82 0xbc419181349b0b) (w 0xdc42f183f29b0f 0x1a542774d8986de 0xdbc0cf8d7c9b17 0x35926bec66b06ea)) (q (w 0x90c0de4d8d8a82 0x364619486d69b1f 0x30124f6c69513d9 0x1b52602c37506e2) (w 0x123c6c14d938652 0xa9c0d9836c9b07 0x13426cac2bf058a 0x31c6c28d310b52)))) (q (q (q (w 0x24bc60381bb06da 0x19944a383250cd2 0x13426cbc667126e 0x4d41b6854d074a) (w 0xb0c33082a5054e 0x24bc1928c071b2e 0x199c3348947126e 0x359c69e4d978cca)) (q (w 0xa9c52381349acf 0x3544161865b054a 0x202c34e4d99864a 0x177c2cf87db1b37) (w 0xdbc1b681b3119a 0xafa6cec19706ea 0xc9449b8d9d018a 0x367e1cc84ce9b3b))) (q (q (w 0x1ad46d0c1790265 0x368e36b86d30a8e 0x368a6d2c3d31981 0xc946cc8d9d0bfe) (w 0x23fc6a88d970d02 0xbdc5ef4d979aca 0xdb46c380d1026a 0x3466a88d97017a)) (q (w 0xacc35486bf1a8d 0x1eec3d8870b0ffe 0x534069892f097e 0xdd41b783730296) (w 0x150436a414b8cd6 0xbc417c86e7128e 0x1a040a5813501ba 0x23fc05e88e7052e))))) (q (q (q (q (w 0x3446a880bd06da 0x3040b581088297 0x24ec27b8c7f13da 0x12ac2ee85d11256) (w 0x5ae1948d64829b 0x24ac49985dd1acd 0x24aa17bc50109ea 0x1ffc28087d91aea)) (q (w 0x1b5c32c86a9099a 0x1b9c4a3854d0daa 0x1a041ba837302d6 0xdcc1b882f682d7) (w 0x1c2c6b942f78d02 0x24ac6ba86590fc6 0xbdc40289b1099a 0x19ac14b88a10a82))) (q (q (w 0x35c217bc9370d76 0x1f7c35e859b029a 0x1d6c3b089970ffe 0xbdc4a383130566) (w 0xdcc1b8816b10b6 0xa5c340837506de 0x344473866b11fe 0x33120a5c14b126e)) (q (w 0x13ec302814d9986 0xf340b5cd33092a 0x251c495893b051a 0x24cc46685dd0ba2) (w 0x355c6be869d0d7e 0x1ffc3ef880b132a 0x1edc4f1870b132e 0x24bc25f87bb0f62)))) (q (q (q (w 0xdbc1b989370296 0x23fc14b868106ea 0x52e06888e70cd6 0x24bc3ff87b11831) (w 0x1b4c69885230d52 0x17fc1ba83730d4a 0xbc41948da085ef 0x1a04373894705ee)) (q (w 0x239c33588ff052e 0x3466a8814b01a2 0x35da0a5c3ef1af1 0x5cc09a40d181a2) (w 0x1b5417bc2f1026e 0x140c2a08d490cb2 0x2c043f143ef86da 0x1afe3ed85a08d7b))) (q (q (w 0xdcc35486870ffd 0x5cc09b4b0186ea 0xbdc2a386d50d6a 0x24ac0368be8826f) (w 0x20ec56c893309e2 0x1514006817702c6 0x4c417c86d50a46 0x24bc17b8137026a)) (q (w 0xdbc49f837107de 0x3444a18d5111fe 0x1c2c3f1413786da 0x3ac1b78d4a85ef) (w 0x49c43c8541125e 0x5246d041278a46 0x502093c6d5024e 0xc2433b82b313a6)))))) (q (q (q (q (q (w 0x24bc15f88e7052e 0x148c2a3854110b6 0x1b5405e80c50232 0xaca093c127122a) (w 0x1a820a4c7ff0eb6 0x13f44f842f98c9e 0x13e62a484f887df 0x49a4e9c2971825)) (q (w 0xfbc099412785f2 0x1ccc3b149f18d22 0xcec075899502ba 0x48c196887911ce) (w 0x5c27c892f13e2 0x13b4277855308ce 0x31c05e8119127e 0x1a4417882fd0182))) (q (q (w 0xfba091cd5f09fa 0x4cc6ae89330d22 0xbc409189150652 0x4dc06380c1024e) (w 0x3444a18d5111fe 0x133422384ce8247 0x1a2c2ed8c04824f 0xfbe49f8d82826f)) (q (w 0x278c5a38d3f10b5 0x34f43e387bf0e42 0x140c499892f01e6 0x1a9c1b9837109fa) (w 0x13e63438b0b1256 0x251a42dc3cd1265 0x3444a1812309f2 0xd244e940d191fe)))) (q (q (q (w 0x13e628186a68247 0x274e274805509d9 0x4c08183d509d5 0x3c2a385450262) (w 0x3066399876c93e3 0x16b263fc10309e5 0xea42d74cc58bfe 0x351e02984ee9a7f)) (q (w 0x35461b78373097d 0x35766ab87bf13c6 0xdbc1b98677097d 0xdcc33784be9abf) (w 0x355c3df89e306de 0x32c26b3c503125e 0x1a843278655148e 0x35743398937036a))) (q (q (w 0x239c4668d67128e 0x278c3f58d5f026e 0x24ac6ab87bf0f86 0x3c2818507125e) (w 0x154c2bf4137800e 0x4de09b86a69963 0xeac6b8c4490da1 0x18141d54d738c9e)) (q (w 0x4dc49d4d798bfe 0x35f60368114826f 0x2c744998a63026d 0x302209bc8ff01a2) (w 0x4d26c1c4ab09ee 0x103a28fc6b50a3e 0x178c34e4d878902 0x35ee09b8d7a9b2f))))) (q (q (q (q (w 0x1b541788179025d 0x15046bd89151b33 0x35ee068800f0a3e 0x367649786691ab9) (w 0x23fc09b89431af6 0x1bac0bf89149af7 0x35ee09b89431af6 0x368628d85670261)) (q (w 0x1b526d1c2f10da9 0x368c0974da7864e 0x3c28f8d989b47 0x145c2bd89f08a3f) (w 0x24fc0bf8da10a3e 0x35ec4998d77001e 0x34606881371286 0x145e327865913a5))) (q (q (w 0x147e0ae8c190599 0x27da4f8c2970eb1 0xa5c15949f78ace 0x250c0688d649833) (w 0x367449940d1826e 0x4de47f84fb0a02 0x18d26a8cd51125d 0x23346ba8d7b851a)) (q (w 0x35d60a5869d0bc6 0x278c3ca87df1016 0x35d26ccc92b0f6e 0x265c3ed87951012) (w 0x24cc69e87bf0f86 0xdc46cc8d5109ea 0x24ac47f868106e6 0x35943758915026e)))) (q (q (q (w 0x239c19286a4826f 0x19ac6c28947126e 0x245409b86650cce 0x1bb448a41378dd6) (w 0x1c456283f29aeb 0x36661b783710bc6 0x1014257804d06f5 0xe646958a5b005a)) (q (w 0x36644958495102e 0x2b440884d999142 0x2b4a568c36f06e6 0xdcc0bb883b00d6) (w 0x3ac568483b86de 0x19a441d887915a7 0x23fa41dcd99125e 0x35d2569c66515a6))) (q (q (w 0x2b4c43c8d7582f2 0x814025807e95a7 0x24541468181041a 0x24bc52d8aed0dda) (w 0x16b42ff894715a6 0x4dc41d88cd036a 0x4c1f7483b91fe 0x2b4e4f184be87df)) (q (w 0xdcc2eb869d1016 0x3666334868106de 0x12dc40589e31aa1 0x159c43c4d518cd2) (w 0x2b64568893301d6 0x366449584950afe 0x161c49d83710cd2 0x2b4647f81371076))))))))) (q (q (q (q (q (q (q (q (w 0x21e440980eb1a99 0x251c3328d750d3a 0x24ac2d285d70da2 0x2b444978d2b0996) (w 0x195c32e85871276 0x4dc47f86811076 0x24ac0388d888b4b 0x1a046308c049077)) (q (w 0x167c0cb820895a3 0x24cc6aa87bf0fb6 0x23345d983cf00ae 0x2f3449d85d115a2) (w 0x199c340837506de 0xf7c233857e980b 0x31861468d7688cf 0x17d42e18cdd0b41))) (q (q (w 0xdd41b78d330c66 0x2ecc6308467092a 0x1efc3ed84d5180a 0x199c34084951aaa) (w 0x16862ef869c88cf 0x265c4048467119a 0x119e33386811aaa 0x83422480171885)) (q (w 0x31842bf8d330ac2 0x23345d983c7127e 0x1254644893b15a2 0x24cc644893b0ba2) (w 0x12543338c0508ce 0x301625784cc88cf 0x318431a4c07980e 0xdb460383af0892)))) (q (q (q (w 0x119c017849500ea 0x23fc09b85a5126e 0x24cc25589ec98c3 0x45469e892f01c2) (w 0x202439089971aa2 0x2b4434e893b1026 0x16463088cd0bbe 0x1a041b9837108ce)) (q (w 0x4dc2d289370cce 0x34f442d446791fe 0x24ec4048997080a 0x23342ef8ad10d3a) (w 0x199c340837306e2 0x3cc270485b892a 0x154c49d83cd1266 0x354434e857f0ba2))) (q (q (w 0x1e41b68c07125e 0x103c202805900ea 0xdc424a846710b6 0x199c09b88ff0d02) (w 0x1a72233c5a5126e 0x1b423e485b8d02 0x104420987390f1a 0x104441d81a68823)) (q (w 0x166c67083f30462 0x20443ed8a930b3e 0x24ac2ee885b1016 0x169449b866708ce) (w 0xdd41b7800106e2 0x3352000c2ad11fe 0x1a7440589e31b1a 0x69e6c285230d02))))) (q (q (q (q (w 0x36545ef801701b5 0xa9430885410a6e 0x2ac41b5835d0432 0x2914226861d0c36) (w 0x5fc14686350c66 0x15f449f88a102f2 0x24ac49d88cd1aee 0x69c2ee85d10bbe)) (q (w 0x69e47f80010b16 0x18d436986b51959 0x1b9c4a385ff064a 0x69c49b86eb122a) (w 0x449f88a10afa 0x69e0098d808003 0xfba208c5ff1925 0x16821f7c485127e))) (q (q (w 0x24fc0d344138d02 0x119e334869c834f 0x28fa2d0c5870b5d 0x2dec49b45a58ac2) (w 0x2acc644478d8bba 0x1c8469e89331077 0xdcc1b884bf0f76 0x24bc335868106de)) (q (w 0x2dec49b85d11276 0x2c043c6892b092a 0x278c4cb880b0d3a 0xdbc1b984bf0f62) (w 0x239c33582970d02 0x23fc09b8001125e 0x24ee6b184be8f1b 0x1e3417e836f06e6)))) (q (q (q (w 0x239c33588ff052e 0x1e366b2892f0002 0xbf46aa8ad50565 0x1acc2d286d51266) (w 0x34425686e7128e 0x19ac47f82970d02 0x3463c6800111ce 0x9fc51fc61f0c65)) (q (w 0x11245e083ef034e 0x24fc45086d10daa 0x15fc236863295a3 0x1b5c22483ef034e) (w 0x32b43ad82b305fa 0x132c56886b51602 0x19ac14b893f1142 0x9a40e182d295a3))) (q (q (w 0x15a4237836510f2 0x69c13f861f0afe 0x24cc3028bc107de 0x196425586d10daa) (w 0x1bac4a3891515a2 0x24fc45083710dce 0x4dc068829706e6 0x1e3447f800111ce)) (q (w 0x1012000c78d1b1a 0x1d643b440d18792 0x69e32c86d0826f 0x110422282d38996) (w 0x4353894287df 0x24cc6b3894688df 0x250c23788ff09fa 0x8e4565478d8002)))))) (q (q (q (q (q (w 0x104436982250cae 0x18ac31a825b13ae 0x24fc450814b0bfe 0x1e346ae8673126e) (w 0x278c3ca8d5f11ce 0x1a3469e87bf0f86 0x13f42818933125e 0xdc4000894308de)) (q (w 0x1a92000c8ff06e6 0x65c106414b865a 0x12041cc840488df 0x187c316478d878e) (w 0x22861cc8d2490f3 0x188a473c4b109d9 0x363c2d548ff84b6 0xb92497c65d0b5e))) (q (q (w 0x1504265493f8d32 0x2b560ef82e095a3 0x299a580c2650449 0x11241d74c07836a) (w 0x18b2630c4051986 0x2f262ff8b7b1792 0x1e9a649c9af059d 0x258c009800d002e)) (q (w 0x13b41eb86b899ab 0xaf235cc69509d6 0x27a2670c1b5054a 0x9f431649e984f6) (w 0x349636b8a730c3a 0x35360ed827d0415 0xf7a6a8c69705b9 0x10142078469009a)))) (q (q (q (w 0xe426483ae9aab 0x313634a8c4c9abb 0x29da53dc69714f5 0x111c36886a50d6a) (w 0x16b4130803b0752 0x2cd42ff85c50b56 0x1a7c2838b310b0e 0xec0de4a778d1e)) (q (w 0x35962d5823f1abf 0x94c0e94d678b5a 0x21420e9c5b90b7a 0x120c04f42538b0e) (w 0x18f431b82cc813f 0x12bc06786fe8907 0x14dc25885a48c6f 0x11fc24480128b4b))) (q (q (w 0x35d6335869c8dff 0x1a346bbc9af0599 0x36064cb899d01e6 0xa601980290405) (w 0x361601b802b0405 0x27ca40ac8150565 0x1a1c44b49f38a7e 0x1f1424f8d3c9b13)) (q (w 0xee4281876d1152 0x62434788b514ae 0x264a6c6c68d0316 0x11434e4d8f8f8a) (w 0x127c3de4d958222 0x2e544ee84da8f7b 0xd446714d998772 0x61c0c48c2e9b3b))))) (q (q (q (q (w 0x245e06b8916985f 0x22fa501c1071405 0x13dc65e4da18dce 0x36a61c2859e997b) (w 0x61c0c4806b03f5 0x22fa6d5c181105e 0x19ec34e4dad8dd6 0x36c6375889a9b5f)) (q (w 0x82c10482bb1436 0x226c61488c29437 0x230a6d9c6eb0dce 0x1bb444d4db58dce) (w 0x2aa26dbcab11186 0x6b40da82250b12 0xaf2554c8b9030a 0x45a6dcc2a305da))) (q (q (w 0xcac6db4045808a 0x2aa46dc8225057a 0x2e7c45c8185017e 0xa8c17081df05c6) (w 0x2f7a554cbd7117e 0x8346dc82250476 0x2aa43b981b30056 0xb845cf82e303ba)) (q (w 0x2aa615188b9030a 0x36de0d9802b0411 0x36dc3b980491435 0x2f5c45f88b905ae) (w 0x1bb44614a1b8176 0x174445885b30bfe 0x226a6dcc67d1b2a 0x19a46dc8dbb851a)))) (q (q (q (w 0xe401588a9041a 0x1dcc45a89170366 0x286c16e805303be 0xa8c55480e10176) (w 0x36ea50dcbd7117e 0x1dcc024820b0dd6 0x286c05d82d91b6e 0x2db216ccbd7117e)) (q (w 0x61415d81ad051a 0xd445184a1b9172 0x61450d82bd1562 0x36c416c82a31172) (w 0x22fc6d98bd7117e 0x36cc45f42d997ae 0xd446d84a1b97ae 0x2d660f28b589553))) (q (q (w 0x7945b6caa905b9 0x2f5c45f82a30d2e 0x36ce3348d949b63 0x78c3b980d71152) (w 0x36c445a85d90cfa 0x223c50d80bb01c2 0x2e7c5eb88bf05b2 0x2f5c45f82a316da)) (q (w 0x137436d85ba96db 0x18ec38b89971476 0x6340c48d950222 0x22d42ec80e10cfa) (w 0x22b416c888f1b62 0x2f5c45f8b6d0d32 0x36e455482da9b73 0x20ba554cbd7117e))))))) (q (q (q (q (q (q (w 0x22941bf83b1187e 0x12fc2de805900d6 0x278c51d81fb185e 0x204c40588090e8e) (w 0x624334849f08ce 0x176433e818d030e 0x35c0678772985f 0x2aa40f18c2f1152)) (q (w 0x22d45b68699115a 0x2f5c45f8a1b1b62 0x89250dc2d9111e 0x17fc20885ad0372) (w 0x286c45c818513ae 0x22d42ef88b10b0e 0x223c5eb88bf0bb2 0x2f5c45f8db505b2))) (q (q (w 0x2aa603581169437 0x6043a2882f0e3e 0x286c375889b1b56 0x2f5c45f82d9111e) (w 0x20be2ff8d0a85b3 0x175c45888b5036a 0x1fac2dd4a1b8bba 0x19841604b6d8ed6)) (q (w 0x1a746a082ce985f 0x1dca61fc18b0312 0x36ae0068013002e 0x22d43b980751799) (w 0x177c2e880cf111e 0x12ac65e88b1177a 0x1dce28085411142 0x286e50d85e3111d)))) (q (q (q (w 0x3ac5e6c17910d9 0xb6444b8681187e 0x22c42ff8d30987f 0x30fc33486671152) (w 0x30fe375889b064a 0xdfc3b486670d7d 0x34ac56882cf1162 0x17d4456865901e6)) (q (w 0x34c428087731416 0x61c0c581890a82 0xb6444b8681031a 0x2294375889b064a) (w 0x18ca35fcc3f1436 0x1254303836b1602 0x6142ef888f13d2 0x30fc50d88a51172))) (q (q (w 0x282c35a83250dae 0x22c23b9c6eb1136 0xc9436b87730bfe 0x34ca3b9c6eb1136) (w 0x16b40dc822504fe 0x17fc36986570d6a 0x226c19288b9030a 0x30fc50d88a50dd6)) (q (w 0xcdc5fe886c9437 0x223c146836b02f2 0x148c50d88b10bbe 0x1afc45486690ee6) (w 0x1bac44d8325187e 0x282a35fc2d9112e 0x193c3b9c6a70af6 0x1afc45f888f8d42))))) (q (q (q (q (w 0x141c6c688a49437 0x2c7435386a1115a 0xb6444b8a1b1136 0xb3a35fc6bf117e) (w 0x2c744564a1b81e6 0x2a4654884dc9603 0x2b2a61fc1b51989 0x13dc6cf4d8d8372)) (q (w 0x2f417d4db18956 0x362616c8d889b73 0x34f26ddc4490751 0x19bc24f87590f7e) (w 0x1a9c28188a90d56 0xb6444b818d0316 0xee46c486bf1186 0x298c45a8b0b114a))) (q (q (w 0x36d216ccb1d115a 0xb6616c88bf0d7e 0x2ec235fc1db192d 0xc646704bb1895e) (w 0x171c23483d8992f 0x36d60d7820c9b13 0x277c0c581891435 0xb64449818713fa)) (q (w 0x286e3ad8ae28313 0x264c44d80ed1799 0x1ffc4cb86d90dd6 0x19dc24f818d0316) (w 0x28da0c6c2d91126 0x63445f4ae385fa 0x63616c88931436 0x6340c48bd7112d)))) (q (q (q (w 0x62427c88a88313 0x4420c6cdad0313 0x5e443680ed15d2 0x224c33581870316) (w 0x226c0c488bf05b2 0x1a5c5ac4189831a 0x21b651284bc831b 0x2c040c4c6850311)) (q (w 0x286e1a882da912f 0x279a574c8b91b55 0x119431149e78b0e 0x16ea580c62d0c6a) (w 0xec1d44b598dba 0x36ae30386d6979b 0x36b6302848f0c69 0x18cc303861f0449))) (q (q (w 0x36b457484850c6a 0x614375889b195a 0x1ad444b88bf1172 0x125441d4dbd8d66) (w 0x174445288b509f6 0x22b467b88b10bba 0x36f43b1871f0312 0xad450e880b1aea)) (q (w 0x19ac33d81870316 0x225c45f82d91126 0xfac20788a49077 0x1d8c38f811700b2) (w 0x225c45f866b056a 0x61c16c88930316 0x2f226dfc37f090a 0x177445a88b10c36)))))) (q (q (q (q (q (w 0x36fc27d88a50bae 0x14dc4548ae90976 0x20ec29185450a82 0x36f46ba86eb1136) (w 0x22b445c81850cf6 0x202c3b187b90312 0x22fc33582b5143a 0xb64449818b112e)) (q (w 0x19ec6ba4185830e 0x12ac27a8bbc830f 0x6160c288c28313 0x6160c288971b41) (w 0x1d5a0c5c3750b09 0x111c6ae42d986ea 0x161627d89f686eb 0x205a3abc4f71141))) (q (q (w 0x17445d648178a02 0x224e2e88c4e9077 0x119a44bc69716d1 0x199c209489b8cfe) (w 0xfbe22183ee8827 0x280a221c6991a71 0x13dc3c648a18d32 0x1e3629c87fc89ef)) (q (w 0x200a3fec5011009 0x545d848038cea 0x22963468d3c900b 0x290a454c4fb1a75) (w 0x178460648ad8cee 0x130631c84c09163 0x2c5245ac67f19c9 0x19d440048b98d12)))) (q (q (q (w 0x22fe3468c929003 0x37a461cab91a25 0x173206ec0dd0012 0x305a06fc5c90ca2) (w 0x12bc64845c98baa 0x1ef633987bc8b9b 0x27de2ec85df12e9 0x280e46f80751289)) (q (w 0x167a521c1ad1861 0x2ba62c1819f0cea 0x32820a5c5470295 0x2d9c5094b15802e) (w 0x284e2a680d5065a 0x202a5b4cb771a05 0x35d25bbcd75115a 0xad244fc66b113e))) (q (q (w 0x7e25d6c2970e16 0x175412882550dee 0x9462e481cd0d16 0x19d43a08a1d0569) (w 0x1e6a12ac19f052e 0x1bec1c786ad0946 0x841f38437183a 0x1f8c2cf859d119e)) (q (w 0x7ec0fc8041175a 0x1c143c387f104aa 0xb1c00086750e9e 0x7342ea85bd17de) (w 0xa5c12885830d16 0x6142e485e7033e 0x1ac4254879a84a3 0xe3c5f1879a84ab))))) (q (q (q (q (w 0x1e7c60d877f0d5e 0x2f82254c185086e 0x9543cd86ef0942 0x8ac12884a90d62) (w 0x167c2ce83e7086e 0x433a8bad0fc6 0x17242f38bef058e 0x16f40fd804103f2)) (q (w 0x160c34581cd0baa 0xb643ff4255830a 0x1abe0c287808953 0xa2630382890c69) (w 0x12f4358ca25055d 0x1b44369852305fa 0x1bde2a388588ddf 0x17fc5bd86570b59))) (q (q (w 0x1e1e2c486628f03 0x1b5a3d9c7b31729 0x265c45f4bad8892 0x30fc5a748bf933a) (w 0x127c45287bf13c6 0x248448e89190772 0x194434786910a0e 0x2f5c47e86a10d4e)) (q (w 0x22925d8c4f91236 0x1c41dc81131352 0xdfc5f44bc981e6 0x10145f0c52300b2) (w 0x154c24a857f081a 0x356c4528d110762 0x232c5e489190a0e 0x23f4079849f1762)))) (q (q (q (w 0x2fbe27c891b17ae 0x2d3c45283b114ed 0x1c6438b89e3132e 0x141c48c80710226) (w 0x2fbc490868f0d3e 0x249444e849f01e6 0x232c27c891b11fa 0x247253bcbd71762)) (q (w 0x2f3253bca77163a 0x16ac2d68bb1888e 0x137a5f7c5ff1a3e 0x1a241dc84a701ce) (w 0xad417b859e981b 0x26a44c94c178cea 0x3cc4e649a98222 0x19fc3448982989f))) (q (q (w 0x324e1dc85b89923 0x3cc0894ca18b06 0x312e4bc8c4a99cb 0x340e303832b0dad) (w 0x344e24a85010afd 0x136407383bf0ff1 0x137a3fcc1851a22 0xb3a688c6890772)) (q (w 0x34e63468b95194e 0xb3a65dc0d71975 0x226a69ec0f5053e 0x13425b5c93d16d6) (w 0x1a044834d5b8756 0x1a344b84d5d8cfe 0x17f26d0cd5d1222 0x18ec2cf859b0462)))))))) (q (q (q (q (q (q (q (w 0x5c3eb4dbd8c8e 0x36fe4248013001a 0x20026e0c4f515a1 0x202c3858dc38fb6) (w 0x13aa6e2cd751026 0x2cea6e3c049009a 0xb226e4c695079a 0xf126e5c34901ee)) (q (w 0x156c4ff478f8f1e 0xaca6e6c1850aaa 0x19742684dcf8532 0x374e07681149ba3) (w 0x2ca204ac1850129 0x6143934b29830a 0x2e3e0c28b8e8e4f 0x1d9230bc1850c2d))) (q (q (w 0x6144674765830a 0x160c28004919f 0x2f8a379c1850de5 0x61437e4be3830a) (w 0x1bd60c286f48dfb 0x1d3a37dc1850df5 0x61457b474f830a 0x1d460c2875095ef)) (q (w 0x1c123a6c1850e99 0x6141094705830a 0x24060c289008427 0x31924ffc18513fd) (w 0x61413c4c65830a 0x2fae0c28bea84f3 0x205268dc1851a35 0x11d431a4185830a)))) (q (q (q (w 0x24242e8890a902b 0x375e37d874e9bab 0x37662c381df0b8d 0x376e4b4819f11a9) (w 0x18ba1f1c3e30b79 0x10dc2fe4ddd8c46 0x19d42c18ae90b3a 0x75c1124437833e)) (q (w 0x193c32d86b505c2 0x90c11c862e9bbf 0x6a437d87389bc3 0x34a62c18d289bc7) (w 0x1a346f2c0f31351 0x1814245862a9bcf 0x37ae37e84189bd3 0x192415b85910981))) (q (q (w 0x19242dd44c18ce2 0x1dbc2c8ca3b059e 0x13b26f6c8131012 0x37be259869901fe) (w 0x12546f8c5ff0c69 0x2eb62238bac9be7 0x8126fac19f0569 0x21f26fbc20b005a)) (q (w 0x240c4758df99582 0x2aae0c88aaa9bf7 0x147409a4dfd81be 0xf6c2754135818e) (w 0x3b44d44dff8d72 0x85410e83309c03 0x7841eb85ca9c07 0x91c0474e058d2a))))) (q (q (q (q (w 0x26fe33b89be811f 0x2b52703c3811bd5 0x35c2684ad58d2e 0x1a3407982cc9c13) (w 0x3b426e4e0b852e 0x2a62706c6850aba 0x204c405870b13c6 0x38460cf8daf1c1f)) (q (w 0x18aa709c28d11b9 0x38562f685ef092a 0x10842d58bcd0b59 0x384a70bc5f10bda) (w 0x1a5c6ec4e198bc6 0x386e02683d89bb3 0x7fa70ec4010b55 0x1e0c1e24e1f833e))) (q (q (w 0xf5c63f47838f3e 0x388632a8bde98ff 0x2fde34e8bf703f9 0x384a711c1cd14dd) (w 0x7345664e138bb2 0x32de0358cb6959b 0x385a712c1cd1951 0x18ac35384010a06)) (q (w 0x17c42f685ef0b56 0x1d1454983f68803 0x9ac4aa806f03fe 0x10ac21382911b7e) (w 0x65c2d5837f0842 0x18ac23a85f10b5a 0x237470a85ef0bda 0x26344e288f680df)))) (q (q (q (w 0x17b42f986650cd6 0x2624709806e8be7 0xb74487406f8802 0x25e2200c1c3039a) (w 0x1924649406f80de 0x27160f582dc8e8b 0x1002709c1cd03f9 0x243a200c6990546)) (q (w 0x67c47b84011c26 0x10062ea81ff03fa 0x1a7265bccb711b9 0x32dc2008743101e) (w 0x23742ea836704d6 0x109c2158c690d06 0x100603786670842 0xac41a1823304a1))) (q (q (w 0x287434182971c46 0x167439f8a3b133a 0x160c0cf87410fb6 0x345416f42518baa) (w 0x1af42ce42b185ba 0x10ac58e8c688d7b 0x10044c48421084e 0x2eec15189c48803)) (q (w 0x1b8c5d349c58d26 0x267451d88bf0592 0x3cc03581fd0e7e 0x36fc0e686830baa) (w 0x27144878ba78522 0x109c210821f04d6 0x23742da83670856 0x2d224e2c40100de)))))) (q (q (q (q (q (w 0xb725ddce210dce 0x345615182e31a2a 0x26363738c311319 0x2e9a709c6e30591) (w 0x10ac213842104d6 0x2374487840100de 0x108610f8bba8803 0x345421081bf1319)) (q (w 0x86c4e289890802 0x162c2da8367043e 0x32dc0ff440180de 0x9ac34e88130e8e) (w 0x67c33a86830baa 0x100447b88dd00de 0x109e38f81108843 0x2f5c4c4442b8ec6))) (q (q (w 0x7e2210c421131b 0x243c0e689c584a2 0x23dc33a819f0842 0x1bc2ea826b0802) (w 0x2602037c28d11ba 0x2222200c06f14c6 0xec406f442182f2 0x2e9e07988be9113)) (q (w 0x2374036828b1091 0x262470c8c4107ea 0x1bc421048498802 0x243c34e88130ede) (w 0x37c2e281c30d2e 0x260433d85f30be2 0x255470c85ef00de 0x2122037c4011312)))) (q (q (q (w 0x1a744088a931536 0x17bc33d85f30bda 0x10044c489551c32 0x1be70a806f0762) (w 0x1e3a200c7211af9 0xe41d444218dfa 0xb3c32588a48be7 0x16b46af85aa8f1f)) (q (w 0x1bc37589249093 0xe405e837891bb 0x25e44fa85ac9777 0x17c42f68223043e) (w 0x3cc5ff88a48447 0x20244cb88130ede 0x237453189888be3 0x27d62558dc092f3))) (q (q (w 0x2ffe2a084ab1a91 0x16725b8cb7109a1 0x263265bc22d0466 0x2a6c1f6498d91ba) (w 0x23dc11185d3070a 0x1f0c3b787951c16 0x243c19e88a50f8e 0x255424f83b9131a)) (q (w 0x13f4283896312de 0x24942f685ef0a06 0x260446e898900de 0x23744c486a712f2) (w 0x67c33a89c48447 0x18aa46ec5d5039a 0xa4c2f685ef0936 0x88c037821f0436))))) (q (q (q (q (w 0x86e07684e080df 0x7fa10fc6550579 0x15c6a3422380e2 0x243e02b83da91ef) (w 0x18b2492c3b915b1 0x1be03785ed0bde 0xfb22f6c197055d 0x1a722f7c59b156a)) (q (w 0x2fac3a649559022 0x25be01b81bc92c7 0xfd24bcc0590415 0x16423743f598b2) (w 0x22b2237c3f70b3e 0x14946394981870a 0x1c143f84989870a 0x1fc63b285bc8e0b))) (q (q (w 0x26360cd827303fd 0x167a23ec75508f9 0x20ea3aac1a1071a 0x10620e7c1cf0782) (w 0x72c37a483b8ab6 0x26bc15a49c58e9a 0x39c07886fc956b 0x316617e86d697d7)) (q (w 0x3cc020803f0f1d 0xcfc19c874e807f 0x31ce2a38d908f1f 0x166a069c0d315e1) (w 0x70c66e44338866 0x174078811295e3 0x1bf41e084de99bb 0x30e425c4d1597d6)))) (q (q (q (w 0x1c243ff4c398716 0x117a108c5eb0422 0x8443cf87f9077e 0x265c24f80050dea) (w 0x1f34299445f9476 0x125420447098e96 0xec46a3cab30e97 0x37065f5883a9b23)) (q (w 0x37aa108c5e90421 0x7342e48d3d0bce 0x7c461087489c2b 0x10841e28d3d0f16) (w 0xe141c6803f1c2a 0x12fc672850f086a 0x1c843b78669097a 0x202c3ed89e31026))) (q (q (w 0x229422d8d571476 0x265c0798993093e 0xfe33f889b1012 0x215c42c886b175d) (w 0x162c1968a1490d7 0x14944e5858b10d6 0x1bac25e85230a4e 0x202c4f18b6b01da)) (q (w 0x117c334849f1136 0x19a42c187551872 0x2024156849f0cfe 0x226c40587db13c6) (w 0x21ae5b580f101ce 0x320a174c2e90541 0x1a5c17285c51846 0x227447e89210546))))))) (q (q (q (q (q (q (w 0xc9450a4baf80de 0x1ffc2c08baf1aaf 0x19a4372833705d2 0x13641d889b9055a) (w 0xba64cb849f0cfe 0x275c0f2861d01bd 0x2484037889d0daa 0x19fc26c83b111fa)) (q (w 0x2ebe4048997093e 0x385634b835305c5 0xba43548a0b175d 0x148c07086eb0b16) (w 0x108422e86fb097a 0x278c25f8385071a 0x39c07886691016 0x19fc26c886b16d6))) (q (q (w 0x226c4048997093e 0x24a470a888c85d3 0xba437389851226 0x2dac07680e10dd6) (w 0x9340ea42e990d6 0x36a0eac1fb03fe 0x9366148c31006e 0x143c22f80e71b29)) (q (w 0x73c17482ad0cfe 0x30e43aa88091476 0x202c4f187db0b06 0x73e334849f1136) (w 0x2fac37e805d0225 0x137c00183c490d7 0x1d245f5886b0f16 0x248c001c55b0832)))) (q (q (q (w 0x265c40987210cfe 0x12fc21a850f1012 0x278c24f8669097a 0x30c25d7c89b1016) (w 0xc610890d032e 0x204c390867f175e 0x143c40489970fb6 0xe341c284bd086a)) (q (w 0x202c4f1849f097e 0x262a5d7c6691136 0xe345d780030dce 0x12fc2878435070a) (w 0x127c33f8669097a 0x202c4f188130e42 0xe44d8809132e 0x17426f804703f5))) (q (q (w 0x1bac0014baf81e2 0x12fa001c2e9039e 0xa0e7c9e306de 0x226c40581cf007e) (w 0x2382001c49f0cd2 0x5fc429403f9416 0x148c6ab88e1101a 0x162c24f8669097a)) (q (w 0x232c44d880b13c6 0x204a001c6eb0006 0xba644d81cf9ab2 0x1ffc0d5820f0541) (w 0x1cec39c850d03aa 0xb6403883b31a36 0x2fac35786f30df6 0xdc407880e701e6))))) (q (q (q (q (w 0x6ae21a899709b2 0xdc41dc8c270d5d 0x1410881aa841f 0xdc407880e701e6) (w 0x83a0d5c99709b2 0x309c0d5420f886a 0x19a425e84bf041e 0x204c3a38721055a)) (q (w 0x19fc26c880b13c6 0x226c4048997093e 0x83e5b580f101ce 0x83a150c5230d49) (w 0xee4357420f8006 0xdc407880e70356 0x6ae21a899709b2 0xb664898bcb1119))) (q (q (w 0x84462084570831 0xdbc5f580050d5e 0x1626b80e701e6 0xc156867f184e) (w 0x143c4088a931012 0x204c3908cdd041e 0x19a425e84bf086a 0x226c40589e3093e)) (q (w 0x83e33f86691b2a 0x1aba108c6ed1245 0x299222bc02107ce 0x44c22d802107ce) (w 0x264c28783e789be 0x127c25e84bf086a 0x3b40b888708e73 0x2c9c327803e94cb)))) (q (q (q (w 0x29941a9885305c6 0x3cc07688c910e2 0x1bac465873901c2 0x19fc33484bd0a46) (w 0xc46d88cd093e 0x202c4f188130e42 0x83c44d8809132e 0xfe37588ca8007)) (q (w 0xabc14c8cb7062d 0x1ffc37588e5033e 0x105428684210b06 0x1bec3b8867f0a66) (w 0x1b14157420f86e2 0x83a18bcdc5033e 0x1f6c38583850dce 0x12f425f843501e2))) (q (q (w 0x1f3c40589e30cd2 0x19fc26c837110d6 0x39c4048997093e 0x226c409872116d6) (w 0x29cc15044158272 0x92c48f889d1252 0xa643a786eb00de 0x14cc20b850d0ffe)) (q (w 0x1c8409c886b0f9e 0x7540cc86fb0316 0x1bcc39d86af0772 0xdc407880e708ae) (w 0x3cc21a899709b2 0x278c25f84bd0356 0x202440987471016 0x19fc24f8b6b1136)))))) (q (q (q (q (q (w 0x84468d418b8cd2 0x1abc1d9818b0a4a 0x2dac07880e7082a 0x265c33f84d906e2) (w 0x12f425f84351012 0x202c4f1849f0cd2 0xcdc372418b9136 0x1a5c14a864505be)) (q (w 0x67c22e89211576 0x239447e84190ff2 0x127c26c83711246 0x67c18482ae8357) (w 0x149c37581aa8423 0x26e43ed870b041e 0x12f421a80f301c2 0xdc443587cf01e2))) (q (q (w 0x20244cb867f09b2 0x204c3908b6b01ce 0x278c24f84bf070a 0x6ae334889b1016) (w 0x6ac406831710a9 0x12f4409870b0cfe 0x202c4f1849f0cd2 0x45a0c5c18b1136)) (q (w 0x1c840c581ab88ae 0x2dac07880e71026 0x265c33f84d906e2 0x12f425f84351012) (w 0x202c4f1849f0cd2 0x204c3908c271136 0x1bac472418b9136 0x62e001818a841f)))) (q (q (q (w 0x3b4150c17910e5 0x8cc2fe431796d6 0x37140cf8415855e 0x1fdc409870b062e) (w 0x19fc26c837117d6 0x10d45b58809132e 0x127c33484bd097e 0x6ac44d880b13c6)) (q (w 0xdc407388130e42 0x20244cb867f09b2 0x12fc21a8b6b01e2 0x278c24f8669097a) (w 0x309c373889b1016 0x226c40987210316 0x21ac41d418b8006 0x67c55d85e50536))) (q (q (w 0x141f341ab9b8a 0xdbc66e899711ea 0x17a414d87fe800b 0x44c39c84570bd6) (w 0x23d46e0431789be 0x39c62286ae87cf 0x1418b836f19ba 0xdbc2878cdd132e)) (q (w 0x127c25e84bf086a 0x143c1f38d94800b 0x12f425f843506de 0x226c40589e3093e) (w 0x1c2c0d586690cfe 0x12fc21a836f0a1e 0x2a4c002849f097a 0x1c8440589e31022))))) (q (q (q (q (w 0x19fc44d88091026 0x309c0c580030cd2 0xe44d88130e42 0x2fac35783b30831) (w 0x161b880f101ce 0x62e18381a3055d 0x21c40bc8003007d 0xfe0018b6b01da)) (q (w 0x20ec33f8beb1b29 0x236c466838d0357 0x127c25e84bf086a 0x202c4f1803f0a1e) (w 0xc5e00186691136 0xf9e5f58021022d 0xc5c39c855b0832 0x265c40987210cfe))) (q (q (w 0x10d446d88cd1012 0x143c24f84bd097e 0x202c4f18003007e 0x6aa001c6691136) (w 0xe3428784bd086a 0x202c4f1849f097e 0x21c201fc6691136 0xc5e07681ab82f2)) (q (w 0x37aa20bc4950809 0x27fa22bc3870766 0x2e8a22ec3bf0392 0x79c2e5450d80de) (w 0xd440c882248a1f 0x1bc16f82e1069a 0x75639d81d48a4b 0x1d32362c6eb1749)))) (q (q (q (w 0xc1c157473b84de 0x105440047718332 0xecc1c84415833e 0x1f2c3e687150f0a) (w 0x1cea38ac4350a66 0x151c432473b84ea 0x1f2e2a3885e8f0b 0x2dea3e6c5ff0b65)) (q (w 0x17b45e8480d864a 0x17b62ff86a505fa 0xeee1c083bb08ad 0x16ea22bc6f50fe5) (w 0x64416e47f38eca 0x1640fe483b8326 0x66418782ae90d7 0x73437084a89137))) (q (q (w 0x14ca254c2cf059a 0x502299cc350a16 0x16aa173c2eb05ce 0x1b843ff42eb8cae) (w 0x3d607a8bf28dc3 0x6f2370c29f0dc2 0x270c6864a658c1a 0x892593c8f111e6)) (q (w 0x1bc04e422580de 0xd3e037834e813b 0x2a723fdc06f0ff5 0x1bc5394a9d80de) (w 0x2ac60378ab094e7 0x2f02547c06f151d 0x1bc4eb4ba380de 0x29e60378a7893af)))))))))) (q (q (q (q (q (w 0x8f2006c06f0019 0x1bc009423d80de 0x5e03780168027 0x32725e0c06f1905) (w 0x1bc6524bf380de 0x30e60378ca2986b 0x318a641c06f1959 0x1bc4f44c6380de)) (q (w 0x32760378d2493d3 0x2c5237fc06f0dfd 0x1bc6fe4b1580de 0x2aae0378aaa9947) (w 0x1f52037c06f1bbd 0x40416d4ca5801a 0x3400b87d0995b 0x349600b87ae99bb))) (q (q (w 0x122423f86ff001a 0x5c00987d29ab3 0x5c44154dc1801a 0x2e20b7c16f02ea) (w 0x112430840b98236 0x125431a84090506 0x28e46ba4283851a 0x28e61d88afa9057)) (q (w 0x2bee0bf8179109d 0x329600b80131949 0x37160d886030b59 0x377e0c9818f0581) (w 0x1e8600680170f41 0x74a6fec5830b39 0x10426f41d38086 0x340098d249c2b)))) (q (q (q (w 0xbfc183874e9a4b 0x385e2c1859e860f 0x82a70cc1d90411 0x2c441704e21851e) (w 0x11d42bf4b118322 0x9f414282249c4f 0x442103c2071c53 0x5fc43b4e2b81da)) (q (w 0x3b46ca4e2d82e6 0x2a9a718c67f1c5f 0xd5c1124e33836a 0x19a4415435786b2) (w 0x38d60798b6a9057 0x275a71bc53d0ad9 0x37a4369863504b6 0x1b5a71cc6050916))) (q (q (w 0x1ab42884e3b847e 0x2e614d80b88a23 0x3372356c0130f41 0xd3411247a18026) (w 0x38f61b58c6b19bb 0x38fe5218325051a 0x1672720c2a315a9 0x77c6a84e438bea)) (q (w 0x2c5c0798d949c8b 0x19fc4e58c291c8f 0x75c1124e498cd2 0xd3e1a78bcb05f6) (w 0x2f2e1468d551715 0x15f42bd837510fa 0x220c4428a0b1a52 0x2f4720806f069e))))) (q (w 0x93471981970176 0x12dc1518c311486 0x5fc334849f09aa 0x272c7238325195e) (w 0x1a7c67f0cd2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,756671264831758421),(2,2150183033198975158103979327676420),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,15975186632399147565061),(20,792726454290980997),(31,299613529878659497325310419010),(33,108203214755541699262603271),(34,3088392),(51,10920940921525859852293),(55,76473819180403598646591638),(71,1067465272343003277),(74,389300641935207681905832873525591345864708),(78,4422080338314117699579800034803847),(79,71939277553794800009076881),(81,113260906021007),(91,12544308438262509395987),(92,130869245478019521155612691),(101,1139511323186667667),(104,8523368653936427344068),(105,8449599696438547423365),(110,116560313417877),(111,130857387475110),(114,1396180759832092691),(122,11437512798288868728851),(145,1396180759362314271),(146,75566055071195379098968221),(147,972894631594926228),(154,116010960257179),(155,93998484012079937745469490),(159,1391645272152686604),(162,102265185853589),(164,302093037177397441584142131250),(165,139103590326429),(166,68916741666351189388239046),(181,76472970774313388463407280),(183,87415469604880),(189,106113408417808),(194,51177630859696522518938014279056539652),(195,206716307046453),(196,139102651064468),(197,1387164214929825837),(198,1071983720276615343),(211,139104060408019),(212,10773348923201055662084),(213,106114146697246),(222,810742502202318980),(223,1026915284316102788),(224,1026919682631049348),(227,89464347790448513903558663),(231,25300754487),(233,59488916131983744046680402108340305943),(234,7951437456570546440298380358909958),(244,819750800968704134),(245,1035923583082487942),(259,6862949995027451101320),(263,105565196853300),(264,11363649248705133223965),(265,1769972931565568044),(269,423386198426509320),(271,135802303979684),(273,10920940906132697063460),(274,102266259734690),(283,126034501461787381667758092),(286,9335043396581027332258),(294,76472380379407893694480530),(296,89767022214937607485693993),(297,1040457421293019305),(298,59488956659663841706005026728650768388),(316,32038895664264827462058000),(321,623990695988032628884596138120),(324,139102180974737),(336,106114952101918),(343,169328817643556),(344,74357424264358147099312296),(348,16711876791),(356,1396149973036613654),(360,819741999438938135),(361,9335115471769868869828),(364,76169447826614099730939934),(365,104465886920854),(369,1107989974220185750),(371,1279072875667939357),(372,544992735355641911),(373,138004548853956),(379,2924853),(380,2056441),(387,14905446628856040955950),(395,869287092898037783),(423,262728064474465294145353979082607142895646),(426,108203214782563847118823494),(427,860288145685758111),(438,80273342496835),(442,125359158239381),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(449,107599010100150317097787465),(455,11953868503918762827780),(456,11953940561512800755716),(459,7969916788280344584325),(467,1026937276964864197),(468,954875284611965060),(469,1026932878649892996),(470,1026937276696404100),(471,1026937276964839556),(477,2150158273491421285300415744196626),(481,12027664488512367419431),(482,12027736546106405347334),(492,963883583378350214),(493,1035941177416278150),(494,1035945575462789254),(495,1035945575865442438),(497,7261394823392441142174833466449958),(499,15090697708023463821335),(503,1139529467276435661),(506,13909313449923613081608),(512,238049166540817),(520,139103590383803),(521,1693419987123232809),(522,7383678602129042596359145750175785),(523,118760746303684),(524,15053020595190753755202),(526,923326993851793540),(528,252563344724350999821138575364),(529,932334193106534532),(531,3514390),(532,986377388634980484),(533,2531350),(534,119860593524899),(537,3969701444668359264244805556172129060753260593),(539,7383678546517717019819654160678953),(543,126035128835749417312296977),(545,7969961830873688367239),(555,1643850149081956356),(556,108203214755541699263078479),(558,144296839210555928168030771995941166981159),(559,20740267558423888096876013748736350676202091059389844777123844),(560,130568047225458517709733902),(563,1693419988264484949),(567,484616592413366102561293096728963014271044),(574,32039854998555396720312336),(577,1396180210076278806),(582,138555311235258),(596,4605659275829367098530534787743053578370359318),(602,981902380739747986),(605,186923151433796),(608,6247291673463565650618358855860277),(609,130875555151805764021444661),(621,1540282755446259734),(624,423386198426435592),(629,999917878962077846),(632,118211393167510),(635,1031442526463713481),(636,2040021),(639,16711868617),(646,76473819180408546650243222),(647,9076838540037124972679),(648,126035128804232467466305562),(650,8191327264457543311495),(651,1130525566757953671),(655,292182261315754679271159971862),(658,9076667379610442629270),(665,59157704398015019554447763373967048732),(693,614083549412826601206813065336),(694,981897982156210240),(706,118210990170247),(708,15436906723),(712,8377402724799867251619418779992086),(720,127008962543780),(722,139102919516314),(740,13208364209366676987945),(742,8412688192242479177875),(758,11364333886019655467061),(759,2353026940507877404997256078737476),(760,13909376504166485573687),(761,954875284611965077),(765,1639370194458083372),(766,1639378441399271468),(776,1135037413527748780),(779,33551491928950896100589612),(780,274854729019115366590001463342),(785,131407076245678),(795,959366236768223379),(801,136900472651816),(806,129359564235807841105625138),(850,139103590645948),(854,981897982156013608),(855,247610980104290664207699984388),(856,187470759501860),(860,69823657410009289765077124),(862,2353026940507877404979661744947236),(863,1108012515215138985),(866,16913006713),(880,68627683121562325692598760503062749203),(887,626473226449514000504806875172),(888,170427993604127),(889,1769950938648330244),(890,1787965337157812228),(891,1139532214645030940),(892,15384890822040441913349),(893,1823994134176776196),(894,1842008532686258180),(895,119860794826887),(896,15680038727219794739205),(897,4464391319254735290390),(898,1643872141999194156),(899,3514653),(900,307041169708493860410606764060),(901,3547445),(902,15237542059880044871702),(904,3350797),(905,3481873),(906,168797668292200872429664898447055129903108),(909,3449113),(911,3514649),(912,3547417),(914,3416349),(915,4683326650489069047411050351887272877389692945),(916,1031423832282701960),(917,3547421),(918,3383583),(920,1040457422433992870),(921,3514655),(922,3547423),(923,10810269458237556883522),(924,465562775817031554876993872192497070391318),(925,14610298719827592028177),(929,3481897),(930,886400735498763035596462563379),(931,3547433),(932,14499618272979467206722),(933,110514207752328),(934,1783483730447679532),(935,1819512527466643500),(936,1842030525603495980),(937,14942340130748496445506),(938,881448370657337264749968433157),(939,1031445275377049801),(940,126035018231867610875183154),(942,2531609),(943,3121461),(946,2150190453584585897409895756611588),(947,2548009),(951,3547447),(952,1387144422915153961),(953,1139548161389895861),(956,2398355985748044677156),(958,3547457),(959,3252549),(960,139103590383780),(961,2150187984958800258232302042628102),(962,1139536064882180124),(963,9224480048822248685746),(966,1139531116745236680),(967,1819512527936544812),(970,3481929),(971,2941257),(973,130568490055422470280331314),(974,80273342496875),(975,14610298737421724516418),(976,981897982156128310),(977,1026900988382969956),(978,900800198816596040),(979,954843394345042004),(980,864771401797632064),(981,8523395679932775022793),(983,1134987379439861884),(985,12581143384562709635110),(986,103065538357668497993728060),(988,3514709),(990,31133566489239492302766102),(992,302093036956018501051574894614),(994,3514711),(996,963850593599782998),(997,1139532215181967388),(998,139103590449316),(1000,819735405523927094),(1001,1035908187637710950),(1002,810728206269186100),(1003,657604719426961424),(1005,3416421),(1006,2535603289261842429467073706270749),(1007,3481957),(1010,31133566412661804285370376),(1011,841868142127126952721036943412),(1012,3449191),(1013,3481959),(1016,32702415023542671729326757736682564768141433520132),(1017,32702415028987521927355516847590045967915260461060),(1018,269902968788186869195566759980),(1020,31240913386211602475062111454624386613639194394628),(1021,1040435979809554582),(1022,9335011878529454473350),(1023,124826092412252981700476978),(1024,107605761626497342771732521),(1025,107598382910851808959569961),(1026,7969952817076222886035),(1027,1026930674324283433),(1030,1139548160047718581),(1034,15839133777),(1035,125908377215112),(1036,3416445),(1037,1117012568181407864),(1038,3407880),(1040,15237560108917197619262),(1041,126034796825896133218549796),(1042,1031427681043259565),(1045,36574359943368872475377717),(1047,139103724937380),(1048,1031443075413639301),(1053,135252682399907),(1054,1040455772025577638),(1060,8707894651362471149736),(1064,1040455772025577641),(1069,1693419988130267191),(1070,626466878999079603339101806748),(1077,10921089541962830520358),(1078,1391676062706606162),(1084,129756265054383),(1085,711649014467035166),(1092,130857387212871),(1095,139104932602037),(1097,13208413752811003355174),(1099,1040432131183337631),(1101,1387137825308483613),(1103,4464643547772372820018),(1104,968374537145360519),(1105,1031423831812767891),(1106,1540278906820018231),(1108,120960709157065),(1110,1878047778421571637),(1112,12101519022650443767849),(1114,4464535454786058362902),(1116,124825649627337670324174870),(1118,125358553636981),(1119,15237433991081509568534),(1121,66498779297103047728365716),(1127,3969690553638714945877731433676775144420655140),(1134,3800484172986658979881),(1139,9076798003793396162710),(1140,8486403092793753395252),(1147,9076770979996205637767),(1151,131407076245681),(1152,8052963399303364416785811996065796),(1159,1035941177416278183),(1163,959366238378991749),(1170,463918596079820855),(1174,824258248953725061),(1175,8449559153044570308740),(1176,8412616104406569263134),(1178,8412616117600708796470),(1180,8412670170691841892436),(1181,35061985084649333556944946),(1182,12618117933655130808342),(1183,7932955736241568268438),(1184,138553766912117),(1186,1116972980930379896),(1188,122060556402895),(1194,1927607168887849064),(1201,262463237744594295481530769412),(1207,810742502202318997),(1212,96768366002185),(1216,15385039467770274086965),(1220,102763306875734995457712201),(1222,89464348029149190027550728),(1224,12618036868861838114889),(1225,12618104422856248696854),(1226,1387155418501275701),(1227,3383639),(1228,12654934849062871531528),(1229,7261870196598804012851693875413014),(1230,3383607),(1231,2547993),(1232,531458844581601302),(1233,130857387319462),(1234,18791194679),(1235,125356406153333),(1236,531476438915391510),(1237,10367601645863683375126),(1238,35666780058375670506635281),(1239,1540282755446104086),(1240,9335115471769868869780),(1241,11437512784544503603222),(1242,11437373172956055117855),(1243,1531287651155107925),(1244,3383679),(1245,7969952822025367224453),(1246,7969952822025367494789),(1247,11363577191111095369757),(1248,1387154319325175837),(1249,1067452076055625780),(1250,17613609726801645310645872814238875652),(1251,139104798736604),(1252,138551418126366),(1253,138546787123230),(1254,35062649212482430412857366),(1255,136350113136704),(1256,136347495432222),(1257,9076798002144061571207),(1258,1391648023146627120),(1259,1139514621721690274),(1260,1544798449567416388),(1261,4464535452037144952900),(1262,2941271),(1263,2548021),(1264,107606942200102011332534308),(1265,3416405),(1266,139103590695108),(1267,8523427204579471057065),(1268,869296994543542434),(1269,968378385771675798),(1270,8523368657784919367830),(1271,287229897544375185335105331212),(1272,1032478869355459468289500438581),(1273,972894631594926281),(1274,139102651064516),(1275,1035953266741813289),(1276,2629943),(1277,106115489980583),(1278,1387155418165714980),(1279,262470492037476332793191841836),(1280,16711876823),(1281,74960817064825511073480744),(1282,103366241001619),(1283,117110606307475),(1284,106115624304809),(1285,1139548159443738805),(1286,139104998891581),(1287,3088693),(1288,120960709206164),(1289,139102516584605),(1290,9335079442970970595496),(1291,9335025395928627650708),(1292,972890232944377992),(1293,869295345141858454),(1294,3416373),(1295,139102986543292),(1296,139101979771037),(1297,1265575270992486450),(1298,2793781),(1299,1535791248164929572),(1300,35061985084649333087158308),(1301,2924885),(1302,287233524912201906522698580004),(1303,1139511323186667653),(1304,855784546259771542),(1305,9076770979995400429718),(1306,11342733448),(1307,139102986403949),(1308,12618469245764227489874),(1309,3383655),(1310,139104194699472),(1311,114363102265519),(1312,1139532766012637389),(1313,9334921796642577686697),(1314,1040442026653720711),(1315,139104999612573),(1316,131407076188334),(1317,130855844028613),(1318,139102180974761),(1319,968374537145335958),(1320,106114214838408),(1321,9076770979996205965510),(1322,16711999704),(1323,1396151622304153638),(1324,2531625),(1325,1031448573777617060),(1326,9076816018191838306482),(1327,1387172462475051061),(1328,136905708183753),(1329,2040039),(1330,76473302878739515617616004),(1331,100617461989524),(1332,12581147876616525348872),(1333,1139536614974398660),(1334,1139536614974398628),(1335,11437512784544503603238),(1336,1396151622304178214),(1337,1139514621251829917),(1338,107598678076773038304157764),(1339,1139547607808778304),(1340,74356022280282247196229780),(1341,9224412492627606724791),(1342,841870561787042513105321631826),(1343,2810167),(1344,8412616116501197168692),(1345,1531287651624853572),(1346,9335160511064878760114),(1347,8412616123095850721344),(1348,15973613741),(1349,16711868629),(1350,1400671166997774358),(1351,1135037963283595468),(1352,292182262238213482896630792214),(1353,3514697),(1354,3547144),(1355,12544240884268099321929),(1356,102770058384061024948363300),(1357,15973843025),(1358,1135037963283333292),(1359,12101519016052702871593),(1360,153934379532305),(1361,8412616116498780954676),(1362,8412616117598292582454),(1363,103366375415972),(1364,18790817809),(1365,1040433780048076967),(1366,8523296573793340145704),(1367,12101532526851584983081),(1368,869298644079460514),(1369,2293897),(1370,846844078439378445775355019286),(1371,103366375415941),(1372,99517749108884),(1373,1387155418031472676),(1374,531454996156506134),(1375,64874877460511),(1376,3691421727),(1377,2695449),(1378,2695176),(1379,287233524321834031972079927304),(1380,92368641007625),(1381,1139536614974136484),(1382,11437445230550092947487),(1383,2793753),(1384,1139529467276443844),(1385,1878064821992833092),(1386,1040432131183288470),(1387,19931512840),(1388,47834460635191),(1389,26297162157928486757777430),(1390,1950105371452784676),(1391,522468140014780438),(1392,4280059003001081348104),(1393,139102985756733),(1394,153935319212039),(1395,9224227824150620070042),(1396,107598235332395619655786537),(1397,11437512780696078565398),(1398,1031448573777313925),(1399,1265576920259928114),(1400,792726452276879397),(1401,9224480046622218576019),(1402,8523260544995784310824),(1403,389300641935232441916208542080267184160785),(1404,1108007568553975958),(1405,12952256540),(1406,1400683259813601330),(1407,125909249663140),(1408,129757808558254),(1409,972895731307806868),(1410,138551887863880),(1411,9298185943824139755625),(1412,10920940906132697063462),(1413,2040009),(1414,16711999689),(1415,16711753911),(1416,9076761955202617335966),(1417,1540287703248609311),(1418,981897982156251301),(1419,106115086336030),(1420,16912769145),(1421,954848893044170884),(1422,2040023),(1423,139100369068205),(1424,869294789479546903),(1425,23018520584),(1426,3800421132486003834888),(1427,7231934393003637768244),(1428,2150128559605231334346751075393563),(1429,968384434092408968),(1430,4280027476153482788872),(1431,136352394838044),(1432,16712122581),(1433,105565935476894),(1434,1121523316177813670),(1435,117658348609669),(1436,118211795779732),(1437,1108005919353659590),(1438,972895730301067411),(1439,9150553435095270719608),(1440,1108003719927611542),(1441,35667591746645609616678934),(1442,109960826789897),(1443,1531292598621872157),(1444,869298644079460476),(1445,1026924081684324520),(1446,29058318344),(1447,102767107283366575700852800),(1448,1107994922022486151),(1449,74960337616136971368841336),(1450,9150454324015550668885),(1451,118760746287240),(1452,108203214755541699262930982),(1453,108205022599515166275854434),(1454,31435797935126602009722888),(1455,103065206253218178899132484),(1456,10478165015064549253149),(1457,309520072470535032056739766294),(1458,1135024764445753439),(1459,138001327235220),(1460,1035937876733272169),(1461,4464580491881843695638),(1462,93998336402091954316001318),(1463,9076798004892840640662),(1464,59155108469967490513573168272642949156),(1465,103366240837765),(1466,8523251546600475107475),(1467,36574359943365023043649589),(1468,138552693170293),(1469,139105000005820),(1470,138552827387990),(1471,138552693170260),(1472,138553901129830),(1473,138550679904310),(1474,1108012517093875847),(1475,124807187701924),(1476,124806717800596),(1477,15973556400),(1478,1067447680156934276),(1479,386578382959305069783817540949021254983697),(1480,986407080079966358),(1481,1040432131183132807),(1482,13208332683068834390054),(1483,136352327770232),(1484,1031423832416747653),(1485,35667038344320649416744982),(1486,1108016912255041711),(1487,1107986125795221654),(1488,15973605552),(1489,1139516821281816738),(1490,138551350992960),(1491,1860038328989442086),(1492,1040435979809603759),(1493,1040435979809628310),(1494,139101979844796),(1495,6937316980619277223369842771656711),(1496,995412079304810661),(1497,118760746303624),(1498,2924552),(1499,954848892909928583),(1500,116558702747783),(1501,7342691439533838475398),(1502,1139529467276443796),(1503,138550545686580),(1504,76473634929162033890295970),(1505,12544348966810663952413),(1506,1135011022027219100),(1507,1108016365720871110),(1508,3800421137436625002537),(1509,569517707961677439213285941417),(1510,954875284611965093),(1511,1130533264211607716),(1512,9335115476717939490980),(1513,9298185943824139460677),(1514,1531279404817883209),(1515,2039991),(1516,1387175209375014948),(1517,250091696365813772688004620293),(1518,35062058795060036347797535),(1519,103366241173637),(1520,121509256437845),(1521,262468981064678267941168398340),(1522,468418346611146760),(1523,154487558414404),(1524,50583239688200),(1525,1842020080779714564),(1526,9261373529272213880982),(1527,9335174023513498091720),(1528,18790932499),(1529,9335178503470605254818),(1530,74961333785352945877303326),(1531,299617157098853683939135242248),(1532,139100838273117),(1533,18790735891),(1534,4280059002999739441183),(1535,1139529467410686085),(1536,139102986404027),(1537,887303695062114436),(1538,990910679572709523),(1539,1031424932129874068),(1540,9335025395928628043977),(1541,8117540287063797440645),(1542,1540287703248609299),(1543,93696104699460626541625351),(1544,153936527171606),(1545,11437512784544503578655),(1546,18791604246),(1547,31435797993673398306619428),(1548,1387172460931506229),(1549,37480722203628425615786028),(1550,1639378441399271473),(1551,103366375415956),(1552,13134604256868827963428),(1553,1139542110049312935),(1554,9298127387684947132540),(1555,18790817797),(1556,1139516820879220884),(1557,4464643554372395122696),(1558,107598678076773038438522948),(1559,116010624778388),(1560,1139516820879220900),(1561,37480722217145821701881900),(1562,564566552341255224669725327508),(1563,9335043399330074755220),(1564,8412697195593711812805),(1565,1071983720075550921),(1566,990910129817288852),(1567,1139536614974202025),(1568,12101532530700077023273),(1569,108312969494662),(1570,18791079977),(1571,74357461157846294518423702),(1572,9335165015761937146024),(1573,1026940575633997924),(1574,1040449725718405270),(1575,35062649212482430412857399),(1576,968378385771700374),(1577,76170185763930494244798588),(1578,10367538570177045381128),(1579,468400752277356552),(1580,139104060407869),(1581,74356870862035935812698271),(1582,13134604256868827963460),(1583,11437512780695877238815),(1584,71637267500358471861739718),(1585,65894390187793823386845316),(1586,14905446628855839596585),(1587,1108012517094252719),(1588,981902380337037398),(1589,869298094457880751),(1590,4219251282054889266484086431613062),(1591,614085362838499057492575682680),(1592,7969961829224622252167),(1593,139104060186781),(1594,10367538587771379154952),(1595,959372835784401053),(1596,1261144248528338985),(1597,89464348038150891455676424),(1598,9335183041156771053688),(1599,74357461301979076927676551),(1600,30239120154632),(1601,106115355779234),(1602,9150661547879103561848),(1603,106115489988671),(1604,8523368657784785150088),(1605,1117012568382709880),(1606,9150296695275451105288),(1607,68916741670855888258367620),(1608,136354877857879),(1609,886400735498763035597200875593),(1610,8412562074958963245224),(1611,1031430430090764457),(1612,468396903785332744),(1613,139104999669933),(1614,76473265994280557752893597),(1615,609133602681357536392912289938),(1616,886400735498763035597402202185),(1617,8781690619463803961513),(1618,981897982156111924),(1619,2941239),(1620,279253416017051656),(1621,28253011976),(1622,855784545655709831),(1623,12617949347),(1624,120960776274015),(1625,74357461301979076122427542),(1626,126034796825896133218549828),(1627,107598678058756990325727277),(1628,108202698242201285109932073),(1629,7859209291242790887558),(1630,968391031363379333),(1631,7969930301278451204229),(1632,74357461319984127709347974),(1633,972891882211819653),(1634,139103590695076),(1635,1860020734655774742),(1636,7969952822025031950483),(1637,1396198901773951014),(1638,2941209),(1639,972891882211311687),(1640,963857187447693335),(1641,9335174022961527431336),(1642,981901280825409620),(1643,11437512786193771020319),(1644,9076798002144061571143),(1645,1067478469435760772),(1646,7121303500597706981538),(1647,12101960372664677203976),(1648,1031427681311695017),(1649,9076653868811560542377),(1650,153937466810376),(1651,7859218307238809895077),(1652,9335178537006515265704),(1653,1035950524204638342),(1654,35667591737635661448208406),(1655,138549740380200),(1656,136350716665896),(1657,139104999956668),(1658,1139529467276329108),(1659,139105000005852),(1660,138549739921448),(1661,99135754586077220420763656),(1662,125908041703600),(1663,107603142224867673034735684),(1664,4990042280206309504225034221305990),(1665,139102986346669),(1666,8412530547011919970436),(1667,125909249466541),(1668,15237542081323005026326),(1669,129757876101284),(1670,129757876101316),(1671,9076770979996407218326),(1672,12618036865013211799574),(1673,122060556378313),(1674,8296352314547516503271453585719300),(1675,104465886789671),(1676,37480722203628425615786021),(1677,465525886210949823445525536671426889138180),(1678,2393596711475411674350242536931350),(1679,139104932896988),(1680,139104060407987),(1681,103669742931986839857840166),(1682,1135026966690889852),(1683,4280068014048962846742),(1684,287233524986002393616418938916),(1685,1031445275242807497),(1686,69520245214845237038596230),(1687,16711852215),(1688,139104060350652),(1689,15839338672),(1690,287234733948715503540039729220),(1691,1031423832416821381),(1692,255046176679795867854066466838),(1693,990910679707410633),(1694,11437512798288398827539),(1695,69219342056134121580953732),(1696,3088695),(1697,9224480049372071608498),(1698,11437512786193771020310),(1699,153945118392516),(1700,990910679573217413),(1701,50583239688214),(1702,127005338443912),(1703,887312492832915590),(1704,1040435979809603750),(1705,122060556402889),(1706,72241804197143180798927044),(1707,9335079442971306139816),(1708,1135026966892191868),(1709,564567156693471053444235296900),(1710,117659958976631),(1711,887308094182588581),(1712,9076870067985174880457),(1713,1535791248634716210),(1714,71335072983966311997833381),(1715,8707894651363075195048),(1716,8117540287063193264261),(1717,122060556394697),(1718,1387212596864000050),(1719,93096623288848604392235058),(1720,1139548159443837125),(1721,76473671809139382561579140),(1722,1693419988264484917),(1723,846844682976075229385384714262),(1724,1139541011276013700),(1725,129756332302505),(1726,153936527015953),(1727,1031427680908943508),(1728,1860038328989499447),(1729,1139528917520589001),(1730,792726454291046533),(1731,972891332455989384),(1732,609136323133382041686701817990),(1733,8523368657784919343254),(1734,1139536614974202029),(1735,15827837891681710678038),(1736,153945118376007),(1737,1139548159443738781),(1738,545000433883349014),(1739,13872496543863465910313),(1740,31133566520765789206003734),(1741,1873563973359403112),(1742,9076667379610442653865),(1743,8449581680390569533588),(1744,136353804632183),(1745,76473782453540939986329746),(1746,609136323133386549133479051398),(1747,1139548159443738797),(1748,881448370657337264749968695332),(1749,139102986404013),(1750,16980222128),(1751,206716307144808),(1752,1031442526463664276),(1753,545000433077886998),(1754,792728653515522181),(1755,815244452427899013),(1756,75564874335441879278198931),(1757,1067469673342738564),(1758,901327947572963502295234478148),(1759,981897982155816976),(1760,1035947774888738918),(1761,126041880375620437686001705),(1762,125909249401001),(1763,999917878961578119),(1764,1040451924943102153),(1765,1396163716931960863),(1766,262472003526792244406432153644),(1767,1387172460931538997),(1768,1022438075987951764),(1769,153937466613768),(1770,8486529194685113376822),(1771,262463237744553761983627837444),(1772,1071983720276615337),(1773,8412679160296561352741),(1774,8707899145068238733486),(1775,12148039828),(1776,130855843766437),(1777,247607956756593339174915981316),(1778,531476438915391543),(1779,51682885673015),(1780,139104194502857),(1781,262470492037476332790507159556),(1782,933442456991607486040481513494),(1783,999917878961954963),(1784,139103590547632),(1785,139103590490288),(1786,11363716822490753155113),(1787,96768366002309),(1788,900806791724982325),(1789,900819993113116744),(1790,107598678076773038438522916),(1791,4503229787095005882048728666259588),(1792,531476438915391519),(1793,864795044384989340),(1794,1040455773166313607),(1795,17614096571487847391846150224063021060),(1796,8117526774614708363397),(1797,1396163717401862197),(1798,188022327492639),(1799,13909367499717016461348),(1800,299616552193208532248845262889),(1801,11437481277489053745174),(1802,103367511400510438926000135),(1803,107598678058758090038738980),(1804,788222854529351815),(1805,963883583378350217),(1806,8707894651364954480841),(1807,89464348029142593159110664),(1808,92919873806472),(1809,93696104915640006664953897),(1810,3800308532600386011144),(1811,122060556402769),(1812,102266461036706),(1813,18791194655),(1814,10536615966),(1815,4464643554372395655199),(1816,544999333566275615),(1817,1031427681043259561),(1818,4464580491881843695671),(1819,76472712479359561232523328),(1820,9335178513917307953314),(1821,1139540462862180517),(1822,7121289989798959087778),(1823,9334921796642577653922),(1824,1040432131384615062),(1825,107603142224867673034735652),(1826,1040435979809603753),(1828,32071296880917089179612182689721352222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x391e0c78c311189 0x1b9c1a7c34f1c91 0x1ea2724c0030aba 0xb6c0808e4b81f6) (w 0x307c4eb81d706b2 0x2d32496c89d125a 0x345437e87c700b6 0xe2c1c6841917d6)) (q (w 0x39044908583145a 0x65c06d80b50176 0x38cc5538bdf123e 0x19fc334849f096e) (w 0x23f4151855b0aaa 0x36125a6c91505d2 0xb6c05d80db04fa 0x2d344eb81d706b2))) (q (q (w 0x12dc0b981771072 0xba447e892d113a 0x32b2174c55d10ee 0xba44944b4d83ba) (w 0xba637380031c92 0x157417482a111c9 0x1b9c1a7800285d3 0xc945b38a0a869f)) (q (w 0x75c0ef8a4896cf 0x2e2c5288283195b 0x9745284283851a 0x43c1b5822500b2) (w 0x282c1468d030d6a 0x97644c8913064a 0x1b44ac87290505 0x604087884d00b2)))) (q (q (q (w 0x27a46354283851a 0x290c50586b5044a 0x9747238283064a 0x349c3e385230e42) (w 0x19a41a780ed1326 0xba437380030cfe 0x1ba12ec2e91c6a 0x2f7c36a87a90176)) (q (w 0x392a141c2a3113a 0x75c13e82db1b0a 0xd5c5a6828313ae 0x19a469385231a06) (w 0x8921a7c92d113a 0x1ea40eb80bd05f6 0xd5c0378b4d05b6 0x22745538bdf035a))) (q (q (w 0x28c2037c92d0546 0x1ca619589d706ae 0x22741a780e100de 0x75c13e897880df) (w 0x307c1a7c9d7021e 0x24b649488fd113a 0x77403a8e290415 0x1b541418b4f0d6a)) (q (w 0xa0e681889d1c66 0x9f408780590405 0xa0c4eb82bb03ae 0x148c39089e3125a) (w 0x264c69387c70f7e 0x24a4037887701da 0x227471a88fd0dce 0x19fc334849f04ba))))) (q (q (q (q (w 0x1d2a037c2e90006 0x23ac5c58a51195a 0x12fc02c806d06fe 0x1c844f1828d021e) (w 0x3b44c987c70f7e 0x60441a817910e6 0x1bc4728e3511c6 0x19fc334849f05d2)) (q (w 0xd4466e40038006 0x9761c38e0680df 0x35d2001c6eb0005 0x12fc141c9e31016) (w 0xc33f8669093e 0x2b5432f885085d3 0x63c3e688c4925b 0xfc1f3873892f3))) (q (q (w 0x10d420c867f0cd2 0x1c841b7855b0aaa 0x265c40589e31026 0xc33f8d751012) (w 0x19fc001882b05d2 0x17fc175403f893e 0x1b145a783e799ee 0x351c48c4cad8dd6)) (q (w 0x19fc26c83b106fe 0x351c43e4cdd893e 0xdfc66e80ed02f2 0x127c33f84d90762) (w 0xa0e1418cac99bb 0x32b65b580ed15f5 0x2dac4cb800509b1 0x32b42938d751012)))) (q (q (q (w 0xf841c383850506 0x148c001867f093e 0x812002c43506fe 0x3372141cdf70382) (w 0x204c4048721132e 0x2dac001867f1aea 0xba401f86eb000a 0xfe4968920800b)) (q (w 0x19fc24f80051055 0x38c444340038006 0xc4c3da400582f2 0x248a174cbc30a5e) (w 0xc33486eb000a 0x40407d89448007 0x34444ee8b94800b 0x20ae6c485ca8f6b))) (q (q (w 0x29e24eec6e9131d 0x2dae1518ab90a4a 0x27ba656cd9d1561 0x27be296838b010e) (w 0x32b25dbc0bb176d 0x386c1054cad8546 0x280c05d82da99bb 0x36dc102820904b2)) (q (w 0x75c0da8c0703da 0x25ec4ab8e3313ae 0x2b2a603c8c1131e 0x1ec7104d478362) (w 0xaf40cb8a2c9b0b 0x367630e85c69b13 0x26926dbc05907e5 0x381e24f84bf159e)))))) (q (q (q (q (q (w 0x206a691cd231149 0xe2c3844e358ad2 0x1ef457887b49c93 0x9f424f8d4d1306) (w 0x1acc302881a95e3 0x187c3184e4b8dae 0x275c367827d1c9b 0x394602589449c9f)) (q (w 0x278c38f87c50e71 0x892729c7690eda 0x2b2c1124e558c1a 0x396622383a89caf) (w 0x395a72dc41f0add 0x95c4eb8ce1170e 0x386272bc209041a 0xe41bb82251406))) (q (q (w 0xaf42d78acb054e 0x7b467082c5170e 0x395a501c1b51182 0xea251ac1b5146a) (w 0x70c1044a6d94da 0x33863398d348413 0x32841f686131535 0x1da41664a9b8772)) (q (w 0x386607984269a6b 0x1eec10687211565 0x34a425f8e29032e 0x1a8432a8d89063a) (w 0x22641c28673093e 0x2ace531890b0b06 0x1bf26c4c6731c0d 0xf0420c899d0dc2)))) (q (q (q (w 0x2b7c285855b0e2e 0x127c6f389a515b2 0xe2c1c680f30d1a 0x25442c186731b12) (w 0x1954350450b94c6 0x36ea6c4c1b50582 0x36ee2d785ad0072 0x395e32886550582)) (q (w 0xb1415281ad0449 0x1db40724e5d857e 0x282a72fc6fd1c32 0x14bc5704e6185f2) (w 0x23a44cc8d109cc7 0x8224ccc8eb11e6 0x127c3de87b5032e 0x12e65af84b88413))) (q (q (w 0x33142d581b71cb1 0x270c68f86a10ca2 0x2e2a3dac58b0d76 0x89440d87bd8c3e) (w 0x1ad435986051c52 0x293446086d50dae 0x1db41644b5f892a 0x2b6470c8e5f008e)) (q (w 0x3cc1c5838d0832 0x11e02382c89c33 0x45272fc99d0905 0x156c12e4c7598ea) (w 0x399e0db83a89ccb 0x70c1d88b3511d1 0x1dbc4cb82c9114a 0x39a607987bb0f62))))) (q (q (q (q (w 0x21a4735c17f172d 0x349a736c0030a5e 0x1ba44e880ed0aba 0x39b60018e6d0cde) (w 0x894070804915e1 0x1ad4286897b12ae 0x291c0a5894516be 0x230451780cb065a)) (q (w 0x1a5c6ce40cb9a06 0x34a451689830b02 0x65c0da897b070a 0x275c71481d7040a) (w 0xc460849f063a 0x36c05d850c945f 0xa8c60f8bdf0daa 0x3b4394888a95e3))) (q (q (w 0x25ea694c8c101c2 0x28bc1028673036a 0x275c0eb831d1c52 0x1c62517c0031182) (w 0x260c08785831046 0x18740cb80590bea 0x2e2c102820b1a66 0x28bc60389570ce6)) (q (w 0x275c71481d71a52 0x340c0658af1063a 0xc4c788c1096e 0x1f7c2c18e428197) (w 0x14343db89830da6 0x19cc05d84bd1c82 0x25ec0cb81ad01b6 0x38cc60f8aa717be)))) (q (q (q (w 0x208e15188c1096e 0x208c517c4851c9d 0x151c29b85451036 0x39b44c780cb0a46) (w 0xc24f89111182 0x2732411cbd70197 0x5fc42b852f1642 0x1ba447e866f139b)) (q (w 0x208c4858b0b1206 0x1a82411c0cb14c6 0x2424578c1b51cae 0x244c58589031566) (w 0x12dc065882317ae 0x208e3608cb48197 0x160c54d85f50971 0x1e543d88a3b070a))) (q (q (w 0x12e624f8a970f6e 0x19bc34680f319d9 0x27440bf88690a5e 0xc06586e9124e) (w 0x2ace1c28e06952f 0x151467b4c078ce6 0x331401783a90cae 0x25ec0da8a350f9a)) (q (w 0x263c25b8957180e 0x156c70c4a358006 0x21a46f38e070a4e 0xb1c000868d02e6) (w 0x127c56f833d0ce6 0x2d7a65ac67301e6 0x33b64c7832d0a8e 0x381c29386df1c31))))))) (q (q (q (q (q (q (w 0x1a3424f867315be 0x116c07982c70002 0x390e4348de715b2 0x17fc18e8e291a65) (w 0x33b4721897b1406 0xc4c788c1146a 0x12fa501c0cb152e 0x36ea51ac673070a)) (q (w 0x2a5e0da8d7f170e 0x25f45e98db70411 0x34443e187950772 0x36226bfc49f12b2) (w 0x19446bf81b51b76 0x261458586a101e6 0x362653184b70dd2 0x1efa6dbc6c10b35))) (q (q (w 0x301c28548239046 0x25d2285c2c70002 0x142c4a78c07924a 0x155470c450b94c6) (w 0x30fc585850a9c33 0x280c6c486a10ca2 0x5e4442450b8196 0x349c6c4c55d187f)) (q (w 0x3cc0bf88670a5e 0x35fa721c9851242 0x12e407988a51046 0xe1472183b90b06) (w 0x12e6346849f0ce6 0x5fc0798b6310c9 0x25f448f89750cde 0x14bc56f44b98972)))) (q (q (q (w 0x5fc337885f1047 0x12e448c895901e6 0x127c25b8b0b15e2 0x32c501850b14c6) (w 0x12e62bd8e608197 0x142c06586a714ee 0x15745cd40cb9406 0x24840798179110a)) (q (w 0x142e346895112ea 0x23e210fc1b5043d 0x822501c00317ae 0x127c479899900b2) (w 0x82655188f111d6 0x278c5a3817f10a9 0x23cc68889998f7e 0x280c47180f314c6))) (q (q (w 0x1ba44728b0b11d6 0x23ec00188f9093e 0x3cc1044a038196 0x12dc5318b0b0f6a) (w 0xc47c8bd711c6 0x8945558d9c8413 0x2aae32b86b50f6b 0x1dbc3f587450599)) (q (w 0x1a3468887c70f86 0x32c1048a028e8b 0x82670e86348197 0x280e29b85451949) (w 0x3372569c67715a5 0xaa44d184691c52 0x268e0ef8ad5125a 0x137c2ad80410f05))))) (q (q (q (q (w 0x1c643df81131326 0x17c0894041893e 0x103c23183de96c7 0xe742d9440b8816) (w 0x1ee439c4b9b836e 0x1d6c3b189970e3e 0x44a66ec9950e73 0x9400f88ad0e32)) (q (w 0x33760798cdc9aff 0x260a70ec6510b5d 0x390e0e181df172a 0xde2727c42b055d) (w 0x28944df4e6196a2 0x3ec08087ae944b 0x39b62c984be81f7 0x27722fdc7050bf5))) (q (q (w 0x19dc49d47058006 0xc38289269277 0xd661ac82e48e0b 0xec41dc892d1305) (w 0x2d54693492d89b2 0x5e444580ed0aba 0x39be06586770006 0x263a738c48b0c69)) (q (w 0x1c1638280031cde 0x1c12737c49f15bd 0x148c6934e7397ae 0x15746c7876c9ceb) (w 0x363e0798349136a 0x1a1437488fd10ee 0xe1439c4e779ce6 0x19dc24f89951276)))) (q (q (q (w 0x24ee07982970d1a 0x1c844d28e7311f9 0x1ba442c8bc30f76 0x39dc065849f02e6) (w 0x2a543dd4e738196 0x2a6c2fa8ce0952b 0xcf44d04a9b8b06 0x1a145eb891301e6)) (q (w 0x39cc49480cb0e0a 0x1a24346890a99c3 0x337633b8cdc9ce7 0x2682559c6771565) (w 0x17d440a433b8676 0xc4c17484c108de 0x1e543dd870b0a5e 0xe1425f87b70fbe))) (q (q (w 0x5fc43342e98cee 0x1306531886688df 0x26860c781910409 0x127c35582e90981) (w 0x1a2454d42e9851a 0x1ec451d817f05d2 0xe1425f87b70f2a 0x702174c677093e)) (q (w 0xba467044c19bee 0x240a174c0cb0e0a 0x1eec385899517ae 0x5fc42f8bc30626) (w 0x1c146708b0b093e 0x2bea174c2e90196 0x27344854a9b8692 0x321c70549cd8cee)))))) (q (q (q (q (q (w 0x3cc49d8e5305fa 0x32c33b828d139a 0x382a4e6c0010d0a 0x2a6e72983131536) (w 0x33845eb8a631399 0x253a4e6c2e90e0a 0x2c2c4814c879616 0x3cc54d8cdc9cef)) (q (w 0x27345eb80011cee 0x1c1467086770d0a 0x272a174c0cb05d2 0x298c4c289cd9626) (w 0x265c585895906be 0x1ce455d4a9b8f62 0x387414b80f3032e 0xe145eb86a11226))) (q (q (w 0x2a6c25f837f17a6 0x19dc24f8b0b12b2 0xba44a3870519c2 0x244a174c0cb0d0a) (w 0xefc6f5470597ae 0x392425e49478782 0x28744f189bf097e 0x9438a4a9b8cee)) (q (w 0xad425f84bd09be 0x28744f187c5137e 0x127c16687690eda 0x44a38ac2970cee) (w 0x3c438c87bf1c2a 0xec4129898297a7 0x34d2129c4df1a22 0x156c2aa833d1536)))) (q (q (q (w 0x206a54dc297093e 0x3512670c5370a8a 0x265c4964d35852e 0x127c1c284bf0f62) (w 0xcf438a492d8d0a 0x331238ac68d0aaa 0x26fa6a2ccf70cae 0x148c2a3886910da)) (q (w 0xa346f8486d8cee 0x1a142ae8e009bd7 0x5cc70ac88b1c03 0x9c41b14e498006) (w 0x62c6e7878f0ea2 0x1c6438f8a1d0ef6 0x2faa138c3090cee 0x9c4088811700c2))) (q (q (w 0x127c4f784190ea6 0x15542ad83090cee 0x39ee0bb884a9cf3 0x39e643489431cf2) (w 0x39f634b81df05c9 0x22b440ec06d1039 0x45a73fc309070a 0x1d4c5f5827100c2)) (q (w 0x19dc18489ef0832 0x28c1724271893e 0xbc4290816d0ca6 0x1acc36a83310552) (w 0x39f431140a386ae 0x37a46d68d2104fa 0x158c05149ef8c0a 0x29341ab89ef1036))))) (q (q (q (q (w 0xd8a051c8c1092a 0x50c05389ef8f1e 0x1c2c39581170316 0x1eec37d877d0e42) (w 0xc2433b84bd17b6 0x28c2298270814f 0x255c05385230a4e 0x3c40bb884b1cfe)) (q (w 0x39e44d480e101ce 0xba4156849f0d0a 0x21a4065835f1286 0xc70a80031c92) (w 0xaa46ce82248147 0x1a5c1ab82e50cbe 0xc051891097b7 0x1dfc12983908147))) (q (q (w 0x1e7c45689971afe 0x14b438c8717055e 0x127c56f81110e72 0xc244bd89430cee) (w 0x123c58a425390d2 0x21741f386b3090a 0xab41c8ccf71a8a 0xba43bfc97b06be)) (q (w 0xc06580a31c92 0x48437a87229aff 0x45c0a18141003a 0xa643dd87210e56) (w 0x35fc291886d097a 0x155412980e701e2 0x250c33b849f0ab6 0x21a406583090146)))) (q (q (q (w 0xba434281551c92 0x1b4200ec0031222 0x486305839505d6 0x50c00f822f1bc5) (w 0x1c2c3958117055e 0x148c25e87bb0e42 0x26a407380f10efe 0x7b424f8685003a)) (q (w 0x28c4a182e90cee 0x392443480cb0612 0x760018e150006 0x26fc00fc75d1349) (w 0x5cc44540a3852e 0x21a4079868d0676 0xc00e822f8146 0xda4699401d8196))) (q (q (w 0x17d4175c6d704a7 0x68c15b86490b3a 0xd141a5813b0e9e 0x106404c816102b6) (w 0x1b437e86fb12ae 0x1f6c087805b00c2 0x1c8439a870b0172 0x14b429387c70f7e)) (q (w 0x127c3428d271326 0x21a406589430cee 0x3b40c0884b02fe 0x249c0bc888b0aba) (w 0x56e00182e9003a 0x16c030806d0d5d 0x2e44f1810f097e 0x14b43e387bf0e42)))))))) (q (q (q (q (q (q (q (w 0x127c3428d271326 0x32c0ad80ed0cee 0x212c0bf88691286 0x5e4445855d0302) (w 0x39d4001801d124e 0x5e444580ed0aba 0x7449380cb0cee 0x181c71e40b98006)) (q (w 0x56e36b810f851a 0x3cc0d1ca9b0e29 0x1c563f585b8856f 0x17b2391cbd71215) (w 0xdfc552877f8a46 0x28744f184bf097a 0x5dc41b4a9b8cee 0x9741f98d7f80da))) (q (q (w 0x2f4c08880e709ae 0x21d454d87190f26 0x2e424f8bd70002 0x156c2ae868505d2) (w 0x135e06583e10aaa 0x135a6f1cbd70001 0x1a1435d80cb056e 0x135e17480b91bc6)) (q (w 0x2a6c38c8d7f022d 0xf8424f8bd710ea 0x32c26b8e011bce 0x39da26bc0b905d2) (w 0xadc6f34a9b97ae 0x1aec06584d71536 0xba405c8de30d0a 0xade1c28ad28173)))) (q (q (q (w 0x3312174c54f1c6d 0x2f5c43a44d7831e 0x35fe17c86d495a7 0x1f1a6f1cbd711f9) (w 0x2d0c26e85230986 0x130e3468677093e 0x1a9c283817910f9 0x24964928e378aba)) (q (w 0x24ec29182fd1afd 0x24945858919189e 0x32c3468de50cee 0x2482492c2c70002) (w 0x1a346f289251b12 0x347c484492594c6 0x278c25e852317ae 0x1a141dc84d90f7e))) (q (q (w 0x1efc15b8677093e 0x127c34283b909b2 0x15740bc8ad2856f 0x32c4928a9b056e) (w 0x1c8a15bc9251bc6 0x249415b872394c6 0xe3451d8254856f 0x94415a8c170eb6)) (q (w 0xa5c33b819f0b06 0x67c1c28a28856b 0x289c25e49258cee 0xc942bd8a149277) (w 0x28a653b88e4944f 0x12fc0f8859311ad 0x1c2c4f1811313fa 0x1efc3e2864d0e42))))) (q (q (q (q (w 0x264c54886a90f8e 0x127c07982970986 0x2ec17045938cee 0x28b253bc1eb0c9b) (w 0x12fa569c9250c92 0x28743dc80410716 0x27f2020c9fd0ec6 0x1da47298a1d033e)) (q (w 0x19dc0798e0b189f 0x67c49280409aff 0x3cc33b8685093e 0x7c40894041852e) (w 0x2a443e389fd0e42 0x3cc14b89930e72 0x264a492c677093e 0x12a438b4a919646))) (q (q (w 0x6640f887510226 0xd0c1a382cf13fa 0xa5c6bf8e530e72 0x19dc342849f01e6) (w 0x67c1c28ad283e3 0x7c449244a98cee 0x10615a804083e3 0x34420f8c68503e1)) (q (w 0x15740d542b59646 0x2b4e0bc8882924b 0x1a8a12ec36f04b9 0x2f244754d898af6) (w 0x357a6f1c8f311c6 0x2dec2d585ad064e 0x1026f2c9090bfe 0x1a140f885930aaa)))) (q (q (q (w 0xabc50684bc8083 0x1f8c3f0870b0f72 0x160c37785f50b3a 0x1044858909033e) (w 0x10633b8001093e 0x162c0f88e01162d 0x4347864f0082 0x10615b86a10d26)) (q (w 0x232407989250985 0x1a4c32782b70082 0xc9462440418d42 0x130c70082a08987) (w 0x203424f8de28987 0x1a3c32784c31616 0x10435082b70d26 0x164e70088708987))) (q (q (w 0x1042618773118d 0x10615b86a10c9e 0x1edc38587df1001 0x27ec15844c38f76) (w 0x313c167477385ba 0x28360798677052e 0x1c2c3ed85f51001 0x148c3e387bf0dae)) (q (w 0x19dc24f8d2709ba 0x1c2c1574c4f8d0a 0x313c4c982fd0f8e 0x15b2627c19f0d0a) (w 0x2b8c4004de38d66 0x28345144ae3855e 0x1a4c49088fd039a 0x245435086790d1e)))))) (q (q (q (q (q (w 0x10615b80411196 0x27c215bc6891925 0xd243e049f18cee 0x3cc0bc88870aba) (w 0x1a8433c8693121a 0x1042f585e71246 0x1f0630d80de8083 0xba42b686b30da9)) (q (w 0x27f42cb84be85d3 0x1f1c3df870b13c6 0x19dc24f80f31326 0x324e28389029327) (w 0x27f271ec75d0225 0x3cc506873903e6 0x7020f9c6770d1a 0xc946af4739864e))) (q (q (w 0x27f62d585ad064e 0x8262ff828d0411 0x242c35385070a15 0x162c35086930d1e) (w 0x174c71b89928a17 0x392658588ea9c6f 0x1a9c6498e370972 0x19e4020850b0ba6)) (q (w 0x2fba285c6a10d26 0x12dc4ba8c939616 0x379271bc68f0ca2 0x7b400082ad03e6) (w 0x193c6748e4883e7 0x193c2ed81f303da 0x7ce71b86930ca2 0x394c16785b715b1)))) (q (q (q (w 0x33a633b80f3052e 0x826353820917dd 0x12dc67488c91212 0x1a4c00086790ca2) (w 0x1a8428581f31c6e 0x20344634ce98082 0x23c26f2c64f11ae 0x379410486a70972)) (q (w 0x7cc6748651096e 0x7ce35080410a16 0x1042e98b0b1231 0x7cc350868f1242) (w 0x824649891e8413 0x12dc350865103e6 0x174c585895283e7 0xb3c2db88a48413))) (q (q (w 0xa5c4f887690f7e 0x12e60798689093e 0x25dc25c880d11e9 0x193c349890d0412) (w 0x248c531897f0d42 0x1040f985eb0bd2 0x7ce30d86328083 0x2eb2104c61b0c55)) (q (w 0xec6af83a9064e 0x161c2ff85ab0b5a 0x1a3e3468d8e8a17 0x16ba406c25701bd) (w 0x25ea4f8c5ab14ca 0x6ec2d74a658bc2 0x2eb41d44c93873a 0x18d26afc1bb19d3))))) (q (q (q (q (w 0x320c1ca8b150902 0x2c562d685ab0d66 0x363e468850b100d 0x22442ef8cc51165) (w 0x2e2a6f2c18f032a 0x39d66418e378c3a 0x2dec20886571629 0x320c6994b158bfe)) (q (w 0x39f62ff8b150636 0x39fe45b88d913ee 0x3a0647885df118d 0x16b42d583251abd) (w 0x235c2c385ff0a16 0x33a42d54d5f96d2 0x161c66285ff036e 0xe740db85a099d3))) (q (q (w 0x1fac3aa82548b43 0x1da43b587db0e86 0xa5c0cf85830ce6 0x21f458a888284ab) (w 0x23446f988d69d07 0x50c0438b8e9d0b 0x148c32b8a7c971f 0x29f62ff86a516f6)) (q (w 0x200262bc06b18ad 0x278c3ed84bd17f2 0x2742400c677143a 0x35425fcc0411c02) (w 0xa8c0ef8a4300de 0x28360e68a0c9d0f 0x18f431c8b6d059d 0x3a260bc888a96db)))) (q (q (q (w 0x2832745ca4300dd 0x38047444a0d8d12 0x2c544844e8d8082 0x3a0a747c8991206) (w 0x3a462ef8e8382f2 0x17640f68d8f12a1 0x3a4e0f68de49b1f 0x3a4274ac67f1351)) (q (w 0xc74a80ed1d26 0x3a442ae8e829d23 0x3a4600185df1d26 0x3a4c0f68e751cfd) (w 0xc2ec84b71b1e 0x3a4418d83251746 0x3a526c7c0031d26 0x34ca18bcd8f062e))) (q (q (w 0x3a540768b17021e 0x19fc0018993051a 0x37dc024807e9cff 0x24d40c089a30416) (w 0x264c73f8951155a 0xc33f84d50b16 0x379c7474aad851a 0x39fe1468d33021e)) (q (w 0x39fc4a88ce9129d 0x1e92556c4b7155a 0x3a3e00b800d0026 0x1a9431a8537090a) (w 0x39fc6d6894f0bfe 0xc5c1468aad0ba2 0x238a18bcd8f0006 0xa34699810f1bce))))))) (q (q (q (q (q (q (w 0x363c18b88c711d6 0x363c0bc8592862f 0x3a540798b208b27 0x164c146836b1d16) (w 0xa344d04317862e 0x363c18b88910b27 0x1da42c78758862f 0x1b7c36c8e0b0e06)) (q (w 0x127c14b80f30cfe 0xa842c7c6690006 0x18d2381c3170aba 0x2c5c08786d70afa) (w 0x363c3818925051a 0x1082381c3170aba 0xe344ce86e1008e 0x2b6419b87170b1a))) (q (q (w 0xa341b589a51c0e 0xb1c07980010356 0x1574334867f093e 0x11e00185d10ab6) (w 0xa3458b8e8b06d5 0x3a0c3818047124a 0x11e18b855d1b1e 0x226434b83531075)) (q (w 0x17442c78353916e 0x10862ae886f0006 0x10842c6c4d71165 0x32bc210c195112a) (w 0x11e5fc8317008e 0x17444688e7511b1 0x23ac71b88f2862f 0x174433f89930dc3)))) (q (q (q (w 0x38dc48547038006 0x75c141483b926a 0x1744381883a8507 0x1c0e001858b0506) (w 0x162c41d858f0dc1 0xa0c38180030ba2 0xc2c5831713d2 0x1b866418e84862f)) (q (w 0x26544758df311e1 0x3cc49e87c70e16 0x249614189088e07 0x24f24d0cdf31205) (w 0x82c07080591646 0x99413089a11462 0x1c0c49285ff0c5a 0x25dc66e88f08e07))) (q (q (w 0x2542556c2c70002 0x17a425c4b219be6 0x4001867f19ba 0x37cc47544b9858e) (w 0x18b430e8b210972 0x19fc36c8aad0bfe 0x2c46f9807e8973 0x28c41058df70092)) (q (w 0x268431a806f03ae 0x1c0c25c89250bfe 0x12e63ae82ae8163 0xc5c37089e90161) (w 0xc6c19382fd1746 0x264c1a940b1864a 0x1634001867f0ba2 0x22542108e0110de))))) (q (q (q (q (w 0xc946c780b1032a 0x7e00f89948163 0x11e5fc80b1008d 0x2a441f583e913b5) (w 0x1d62058c0f30006 0x382c3b48e530bd2 0xa5c05886df0db2 0x17743348685093e)) (q (w 0xb1c00080f30006 0xc5e30e8ba28163 0x108667483538c5a 0x2a0447989c3051a) (w 0x10822c6c6bb112a 0xa34484890b0bfe 0x3b44d18c3e8843 0x12dc21089a901c2))) (q (q (w 0x25e2210c68509aa 0x63c0ca88b314da 0x108236cc6bb0016 0x178c6af86d90bae) (w 0x12dc1f080030bba 0x18d42be86a48843 0x187461f46e18bfe 0x17fc31686e11746)) (q (w 0x10842ae828d15a6 0x357c2c680b10db2 0xc2f185dd0bae 0x11c1f084b717f2) (w 0x19cc1c28b2c8163 0x10860798071093e 0xdac2c6c4111905 0x1b8619281b900de)))) (q (q (q (w 0x242470383e515b1 0x1b6454b89751d0e 0xc941f084b71abe 0x175c2ee85e30cd2) (w 0x11c0588e8d0006 0x1acc30d856c808f 0x8e45d68b7b0c5a 0x16b442485ab047e)) (q (w 0x247c49085ff0b0e 0x2c60f685df0bb2 0xc33f858f1325 0x1b543028de287cb) (w 0x1b661e487c08b1f 0x1c0e29b85450ad9 0x1b64381858f0dad 0x174449083e515ea))) (q (q (w 0x249c00180b111ca 0xf9602389190082 0x247c2088e291be5 0x2c4465889d07ca) (w 0x10449389190006 0x33a449043e5808e 0xf842ee85d7123e 0x2c446584b707ca)) (q (w 0x11c02089270006 0x22b42cb82ae87cb 0x163e3e387bf0e16 0x3840768bdb10ed) (w 0x14842b64759913a 0x89436882f10c0a 0x214435f86570cba 0x137c49e83b10aa6)))))) (q (q (q (q (q (w 0x1c0c526858f0eb2 0x2bd434b86d9092a 0x1744490801f11fa 0x239433f889d093e) (w 0x249c00180b11196 0x24641f282fd0082 0xa3c31a401f808e 0x2b7c070816c8eb3)) (q (w 0x3804236847110ee 0xbc467b85230e06 0x38a431586b505da 0x127c2ff8df3092a) (w 0x11c4938669113a 0x246400f891f0082 0x249c00180b11196 0x7e1f280470082))) (q (q (w 0x11042238c9d10b9 0x33142d581b70752 0x247c49085ff0b0e 0x22741f085dd0bae) (w 0x29aa1f2c0b11196 0xf9400f47c1872a 0x11c4938003096e 0x12040f9401f8082)) (q (w 0x122c302863483e7 0x1ad471481f30ada 0x1bca1f2c89d0d66 0x1e2c07283af0036) (w 0x116c1e286df0e96 0x2f4c45a80590762 0x12dc0798ce5114a 0x1eec390876f0cfe)))) (q (q (q (w 0x12f44f187b1132e 0x10a21e2c669093e 0x15b417480bb176e 0x1a5c36c82e117be) (w 0x23f457a82a3183e 0x12dc36a8523078a 0xf9471c858b122a 0x177c46585d11242)) (q (w 0x177448c801f113a 0x11c02089270006 0x187413e8b8a85d3 0x7c44e82e913ae) (w 0x177448c85df1196 0x249c00185d11242 0x18aa174c0470082 0x8942b6861d0902))) (q (q (w 0x22745bd84110d66 0xfe440643c58bfe 0x275c30e862b0c5a 0x36342d58395078a) (w 0x176448c89210b0e 0xf162ff889d0bc6 0x18d46118403040d 0x175c13e89190c5a)) (q (w 0x2dec49089d7063a 0x1f342d686570b0e 0x17fc1e288cb036a 0xc44e82e9123e) (w 0x7c0208047124e 0x206c1e48bc0803f 0x193c46086b30d92 0x148c0708ade8083))))) (q (q (q (q (w 0x1041ab86d50ff6 0x11e46086070c0a 0x18ac2a285371909 0x125448880470dae) (w 0x23e4700888b045e 0x7c339849f14c6 0x12f418486b0808f 0x892103c5230f96)) (q (w 0x319c36b82e98c0e 0xf1636a86570d6a 0x11c1f2ca6312ad 0x100e586897a808f) (w 0x5cc73c4047808e 0xdfc3428d9109b2 0x1ee471584bf1116 0x1d6c3b189970e3e))) (q (q (w 0x261c339849f055e 0x298c47c819f003e 0xf94023840305fa 0xf9630d8d60808f) (w 0x18ca201c2570c59 0xd5c172826104ae 0x1fdc20a46b1844a 0xa6c38587df1a2a)) (q (w 0x12f449d87bb0f6e 0x160c516838b071a 0x175424f8677033e 0xa6c14c8dd6882b) (w 0x92c38587ff0ee2 0x167411287e30fb2 0x17d430386a90d6a 0x1b5c36a8bd3071a)))) (q (q (q (w 0x160c1038801145a 0x253c4a8819f0baa 0x141c4a988a71256 0x19dc342849f0d3e) (w 0x81e0238693003e 0xcf42ea82551c45 0xa5c2ea890a8e97 0x19dc25e893b0986)) (q (w 0x1b542fa8523033e 0x277c71144c38da6 0x1e1414b833d137e 0x1b5426189751212) (w 0x127c10386a10c9e 0x39243428047003e 0x130e2ea8dfc840f 0x130a3c2c50712a1))) (q (q (w 0x1d842fa87cb8fbe 0x19dc0cf82af0dde 0x214630f862a901b 0x1de2201c2610805) (w 0x313c07082e5066e 0x70c19881390a66 0x319421b81f9044e 0x308437d87cf0fee)) (q (w 0xa6c14c84151a2a 0x265c3a187df17a6 0x28741b7838d0292 0x1aa435a875b0ec2) (w 0x20341578a2d0cb6 0x127c0cf85d50b06 0x19dc17e835f0d76 0x253a0a4c685003e))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c3c281490a0e 0x81c02386930d46 0x242c19e8d7e8293 0x39cc000801f12fe) (w 0x2422299c49f101a 0x14cc4ba8977141a 0x52400086a10c9e 0x392410382fd008e)) (q (w 0x1d9463286bc8293 0x2aec17f829b0df6 0x1f8c38582af0ee2 0x148c36b85f50986) (w 0x28b41c686bb082a 0x1efc5d785830cee 0x7c4008741033e 0x250c4c385d5093e))) (q (q (w 0x7e41ab8d16840f 0x1fdc21b8c1d044e 0x17540cf80e117d6 0x1aec700888b0222) (w 0xe2c1c688c11286 0x17542c1849f145a 0x23e433b819f0986 0x1d8c3a187df0e3e)) (q (w 0xbf40cf82af0ec2 0x11c4c18c91040e 0x7e60a488f912f6 0x24440e6825514e1) (w 0x25ec4c185d503f2 0x7c023814911f2 0x52611c8634808f 0x193c3288d6716f5)))) (q (q (q (w 0x81e35081f98bfe 0x5242d64227808e 0x14f432b8c8b1092 0x5262ff86d70da6) (w 0x95642482390b59 0x8ec19882ed0561 0x161c67b8b7b0a8e 0x95432886570cbe)) (q (w 0x37cc24a862b04b6 0x7c1af89570bfe 0x206a17fc047044e 0x153c29e8c8b10a2) (w 0x29cc424865719ee 0x23042ff8149065e 0x52405188688293 0x11c00f82ff1222))) (q (q (w 0x11e11388f912ae 0x237c051cb0b11a1 0xec42f74047808e 0x12a20a4c4750bea) (w 0x892113c49f0bc2 0x195c35a82ff98ce 0x148c54a89b68717 0x1ac407082b4882b)) (q (w 0x196c459838b12ea 0x181462584850d6a 0x1b5436b86b30c0e 0x38040388883082a) (w 0x1a4c33b849f044e 0x13640788e64882b 0xeec342849f09be 0x265c159829b086f))))) (q (q (q (q (w 0x45c38c8717143a 0x2192254c6770a4e 0x12f425f84a902e6 0x38040388883152a) (w 0xbf41138977126e 0x105633b849f082a 0x2422254c227008d 0x4254897703e2)) (q (w 0x1f9a0f8c047082a 0x1c44788673152a 0x15e41048a02882b 0x7c420a42098d9e) (w 0x2eb45e641f1808e 0x2dec32b85ab0b5a 0x81c0f844158bfe 0x2f5c55988c883e3))) (q (q (w 0x81c46b44a9918e 0x7c602381f10952 0x1c2c15781970b59 0x21a418484bd0f76) (w 0x1a9432b85230a8e 0x7c33b849f16f6 0x81e113897b0bfe 0x12a667b86571091)) (q (w 0x25ec2ff8547065e 0x23e446f8207044e 0x1fc2197c04703e2 0x342c4c185db0772) (w 0x65c0cc819d1476 0xa6c14c86ef0f62 0x21b436684bd0c92 0x250c4c3849f0a46)))) (q (q (q (w 0x25ec2ff801f0cee 0x16b214cc207044e 0x195c35a8331047e 0x7c1af829919ee) (w 0x81c113897b0bfe 0x237c197868511f2 0x15fa023c04703e2 0x39520f8c47f0ad2)) (q (w 0x153c36842078d6a 0x17454842278c16 0x29fc26e429981e2 0x1b5410386d6865f) (w 0x1d1c435420794e6 0x14f617683308a67 0x2b2a1acc1e506b1 0x26fa2bcc60d1c76))) (q (q (w 0x151c10346a9852e 0xd6634b8358840f 0xbec063851d0969 0x300a063c2a914f6) (w 0x113c0474035806a 0x113e27d8dc8811f 0x2ffa25ac2a3122d 0x1754574451d89ea)) (q (w 0x1bbe3468d3c8d7b 0x3d23b2c66b10b5 0x1a1c69a40f58d1a 0x135e0ca84d68ee3) (w 0x319a3bcc66b1831 0xdcc5f147858d2e 0x1efe3448ca086e7 0x32ca1b7c36f0d5d)))))) (q (q (q (q (q (w 0x19ac6cb46af8d2a 0x1f9e3458e228f9f 0x1d523f8c6bb164d 0x19cc4c447558ce6) (w 0x20360c98b109003 0x383a424ccaf1cb9 0x1a342f8485b8cee 0x1e0e1b887828be3)) (q (w 0x251a1ddc3710775 0x3ac19d485d86e2 0x21963458b6c8677 0x5aa435cddf14f1) (w 0x1a2468e416b9be6 0x21be3398a2c90db 0x1fe21b8c37108b9 0x174c3df445d8d12))) (q (q (w 0x94633a82508f7f 0x339222ec49f08b9 0x19445f747f980e2 0x1ecc51a48b58d42) (w 0x151c50a47b3893e 0x3c53b4917865a 0xafc64a80db042a 0x24961518693156e)) (q (w 0x7340e584350f05 0x120c1648e0715be 0x116c38b8555133a 0x254c56c89a51bce) (w 0xcf424f80f31616 0x15fa21ac01f1cee 0x10d23c1c5630a6e 0x2b1a051c0a317ae)))) (q (q (q (w 0xf844848aa50ce6 0x242c1dc85db116a 0x127c25b8bd714c6 0x25fa21ac07107c2) (w 0xec41dd8977166a 0x120c45281c3097e 0x265c51a82c901ea 0x1c5c2aa89e3133a)) (q (w 0x1fe45e48a910e32 0x1c421a833d01e6 0x3d6342801f093e 0x70c195835705b9) (w 0x235c48b87b3124a 0xa8c3498891096e 0x380443888b511b2 0xf8425b88c914c6))) (q (q (w 0x23641dc8ad901ea 0x11c05180f514c6 0x1b5c35a82e88147 0xba653980f58daa) (w 0x1dbc2f585e90f35 0x19dc6f38e0b0346 0xcf4342849f052e 0x68e07982c70002)) (q (w 0x2b6438b85b7198d 0x2c3406588f3134a 0x3cc0d188f511d6 0x2a6c00f833d0d76) (w 0x116c70c43bb8146 0x19cc7038ad91bce 0x2c2c4a98af1190e 0xb1c000868d096e))))) (q (q (q (q (w 0xeec54d801f067a 0x317405c43bb8146 0x1f7c45283e9086b 0x2cb43d887b7132e) (w 0x127c1c28673146a 0x1b408b43e981e6 0x16de2e9872288b7 0x1d622f4c01f0172)) (q (w 0x22d448445eb8936 0xf8425b85e917ae 0x17a45eb890c8bd3 0x82464e83908bd3) (w 0x12fa104c89514aa 0x1f1c1f5876f0906 0x3cc24f8d11056a 0x270c1048414856b))) (q (q (w 0xad447988f10d76 0x23d406588f11cd2 0x17a40d183e9067a 0xd7c24f84b70d76) (w 0x28c1dd801f07c2 0x7c1f485b68413 0x28d43db87df086a 0x7c24f83850ce6)) (q (w 0xad46038908856b 0x8245788bd714c6 0x12dc05183bb07c2 0x8263e587608147) (w 0x25ea15ac9df0fcd 0x144d485a11cf2 0x222c0b98bdb01c2 0x293446086851c02)))) (q (q (q (w 0x8bc48881df092a 0xeee0518987003e 0x212c053852704e1 0x39c07883bf02ee) (w 0x39e42c789a909b2 0x261c00e8943093e 0x21a41848c911306 0x11c700888b02e6)) (q (w 0x29e05188f9003e 0x11b420882f102d9 0x38a440d800508e2 0x14dc2a28b9b0c56) (w 0x25ec1c885ff1be6 0x222c0b98357014e 0x29341af88c11c02 0x7c1178911092a))) (q (q (w 0xeec05188f9008e 0x29e05188f9008e 0x2f6a117c5631c69 0x126c14489a901c2) (w 0x116c0b9884b1cf2 0x1eec4c1872103be 0x230424f8a350ba6 0x1a144c3801f003a)) (q (w 0x116c42542718146 0x26dc3dd872102ee 0x25ec0b983910a46 0x23e41af867704e2) (w 0x29c4ab801f008e 0x1aec0d140478146 0x11c70a40a7803e 0x28c47c80a71222))))))) (q (q (q (q (q (q (w 0x1ec40708d08808f 0x1a1424f8a35125a 0xd5c0638224814f 0xd646c689d70716) (w 0x31e15185870d2e 0x19cc05341a39306 0x2a2404f8292814f 0x206c30d83c903e6)) (q (w 0xf142a285370ae2 0x230434b835913ae 0x117a04fc4950546 0x1eec3d88721184e) (w 0xa260358e7a84e3 0x45c26c8059199d 0x1eec3d88721132e 0xf7c2e0838a8723))) (q (q (w 0x206c0268de91c72 0x340c0f88b57080a 0x12f425f852306fe 0x230424f84d50722) (w 0x12543c180470146 0x1c8414481168723 0x127c144c4bd0f76 0x1c521ddc0a30ce6)) (q (w 0x217420c87c30c2a 0x12fc1c686fd08ba 0xeec296852704e2 0x27c4c185830baa) (w 0xd7c4a18987093e 0xa643398911055a 0x26a407380e111be 0x222c0b988690d0a)))) (q (q (q (w 0x28c023801f1c02 0x1a14700888b0722 0x27e05186731222 0x2f7c5f98db901b5) (w 0x34a42868a31183e 0x9c615188c101c2 0x1f1c5af8721069d 0x127c5a184dd0a46)) (q (w 0xa6602380a31182 0x3b413883571115 0x27c6768a4d0532 0x11c46084b70d76) (w 0x19cc24a89110d0a 0x2144f7409f8146 0x1c4c3bd80ad027a 0x9dc08b871d0e3e))) (q (q (w 0x1eb4425847b00d6 0x14b43a4875302ee 0xa2446f8943130e 0x19cc1f0849f11be) (w 0x5cc43485550ab6 0x7c04f855d1116 0x37dc00240ad8146 0x275c39481d704fa)) (q (w 0xbec5f9413d9182 0x36c2868a31017a 0x4f460f8bdf16a6 0x2b45268357169a) (w 0x27c2ae888b02e6 0x244415188c1096e 0x27e24a80470146 0x2dec11286571b19))))) (q (q (q (q (w 0x18ac12d89d70822 0x27c4bd8df30bfe 0x11c05188c1092a 0x2b662288de813f) (w 0x222c002813d17bd 0x29c4c1855d1c82 0x7c4c3801d0ba6 0x2b402382a30146)) (q (w 0x127c51a87bb0e42 0x28c04f89571222 0x264407081a2803b 0x127c25b84d509ba) (w 0x10dc1f940a79182 0x1c41dc85db181a 0x6ec00280c68347 0x15540d189831a16))) (q (q (w 0x222c4cb8795014e 0x2b470087170e3a 0x261c25b84d511be 0x1a1402388c11286) (w 0x17fc04f89571222 0x27e051801d12f6 0x38cc6a28a2f19c1 0x1432053c8c1036a)) (q (w 0xa8c5bd82bd0372 0x25ec053809e818f 0x28c4888047003a 0x32d204fcde7003b) (w 0x7c700888b130e 0x29f2053c0a3003a 0x278c4ce89d70906 0x18ac38c871704b6)))) (q (q (q (w 0x12546f985ff134a 0xcf402388c1093e 0x25ec00e801f01e6 0x32023c0a3014e) (w 0x381a053c48908fe 0x265c24180e5086e 0x15544d28717133a 0x250c4c3809f01e6)) (q (w 0x7c00e833d0d0a 0x76051804712ae 0x2eb4315861d13ad 0x16ac0dd83a9091e) (w 0x11e2ff85871a16 0x1c5a04fcca70b79 0xdd420340a38e1a 0x68e1e084e281cb))) (q (q (w 0x2b6a138c61f0449 0x3cc3468d230c92 0xa6626189828513 0x157407b832f1b95) (w 0xc341b1432f8d1a 0xd3e307800c861b 0x23421c8c6051939 0x174446c43bb900e)) (q (w 0x7a1dfc9f711ae 0x235a00ec01d0dd6 0x7e40383bb0bba 0xeee2ee85e311ad) (w 0xf061fc84410751 0xfa62c38d651a15 0xfe647885d111e5 0x10d64eb8c010449)))))) (q (q (q (q (q (w 0x10de2ee85d112a1 0x10dc4a785d712e9 0x117600b887a886f 0x18746a68e1b1945) (w 0x195c36a445f843a 0x38ac07689aa88f7 0x255c598894a89b3 0x21fc0b9886089c7)) (q (w 0x28743ed8ae28ae3 0x26ac088458f833e 0xabc0d281848b43 0x370a0c5c6750316) (w 0x2c344b245b7943a 0x17a635986d08b83 0x14044f8803719e9 0x1c362c3839914b6))) (q (q (w 0x1c562ff83e90d49 0x1ca606684af142d 0x1c5c50e89971569 0xdc26947498e32) (w 0x1d4e1d28aed006f 0x43403581811095 0x237c4e880ed0eb3 0x151466a479b924e)) (q (w 0x161c52d47ad8a6e 0x182c1cf85b08f67 0x1f2e06c84cc8f87 0x8146fb82430381) (w 0x14e42a4881a900f 0x23c612c822490bb 0x19643598c091035 0x36b42428c7c91eb)))) (q (q (q (w 0x9141428a4d0da2 0x77c34b83c517b6 0x322a1e2ca631182 0x1e46a4840f095a) (w 0x43c31a492b8736 0x6dc576492d851a 0x151c43049378b0e 0xc1c0c5493b8a82)) (q (w 0xc1e22083aa8317 0x69e30281a71811 0x24f638b899d0ee1 0x25ec4a3c6751be9) (w 0x1c7c3fc89570e1a 0xa5c3b4876d143a 0x1dc446f801d12ca 0x3cc49e470d81e6))) (q (q (w 0x25d6480874c927b 0x21624bcc2910c65 0x106c72d48599c5a 0x4c00b83769313) (w 0x264e1d2839f085a 0x26860c881e505d1 0x4920eac6f303a9 0x4962a686b3095a)) (q (w 0x1574270861d1111 0x1c417489a101da 0x1704271893b0ae2 0x138e00e88611156) (w 0xb422b8c29719ad 0x71453742d181e6 0x3e460746f3868e 0x222603787fa81f3))))) (q (q (q (q (w 0xaba49dc3ab15a1 0x28744a349a194b2 0x12a619384a89347 0xdac31a860700dd) (w 0x14e425684ca934b 0x268e4d187689353 0x28744e049ab852e 0x136671584d90e32)) (q (w 0x270e088875d0ef1 0x13744d7863b0565 0x1c6438b8a1d132e 0x276e07689af8222) (w 0x201a1f4c5ff07d1 0x67c3a449ef8386 0x198416e47498cea 0x109c3b649f18ca6))) (q (q (w 0x27de07b8e0b084f 0x283603783651b55 0xd2407b8a8d1369 0x28b61a489f6942f) (w 0x28be24e864716e1 0x35da52ac6671b29 0x204c404876f132e 0x1a7252cc67f0d3a)) (q (w 0xaf2432c8651bda 0x1b44ab4a6b835a 0x392c5054a6d9096 0xd7242ec32510ba) (w 0x18c210cc2150432 0x2bba1aec6070476 0x19064d781110c82 0x4c1bd80d909a1)))) (q (q (q (w 0x264c2168017001a 0x1c2c4a349af8c16 0x19d40cf84c30fc6 0x28b44384a77852e) (w 0x38ac076874894f3 0x9e403186f48e93 0x1bcc11583430e9a 0x29bc0fd86ef01f2)) (q (w 0x23742ea89ab14ee 0xa5c34681cd04a2 0x18e0cf82c70002 0xc2407cc4b9022d) (w 0x37dc39c86d28457 0x364a128c807040a 0x1acc4c942798a9a 0x33da25cccf707ce))) (q (q (w 0x191c04f454d8d66 0xa243258adb059e 0xa262c7880a813f 0x1d2239cc5410b1d) (w 0x15744ed47498aba 0xbf40bc887111bb 0x1bc46449ab8d0a 0x5e46418a7906d6)) (q (w 0x34c436a86070d6a 0x26ae2a088911356 0xaba4edc7391015 0xdfc2fa880305ee) (w 0x150435989a90da2 0x276c34e42f7833e 0x1a144d4c5df1007 0x276c46e888293b7)))))))) (q (q (q (q (q (q (w 0x276e17e868502f2 0x29de6f288031165 0x26a444189f71211 0x320c1b5833700de) (w 0x1b5430386b502f2 0x269c53b89db1a62 0x1e6a4d4c5410d0a 0xbf415787630e3e)) (q (w 0x26d448849db86be 0x1c5c19b806f133a 0x2744641879b06d6 0x34c436a86070d6a) (w 0x23044bd819f13b6 0x15041af89ab1352 0x1a1471788728f37 0x23e474089a702f2))) (q (q (w 0xfd434e479b8f36 0x26a63358e3087eb 0x25be2d8896f09a1 0xc6c5d18c831c99) (w 0x15042548d309357 0xd72254c79b0bfe 0x2c4401435d88da 0x1bac058c8cb123e)) (q (w 0x83c4d3867f0952 0x8ac434479b8952 0x374c445822f024a 0x140438c895700e2) (w 0x67c2a082f70b1e 0x14c05d837c824b 0xbbc3fd8d5114f6 0x2f74198853d1222)))) (q (q (q (w 0x35243c1814f1116 0x260c2808495177a 0x4942f085d512ae 0x237c17e8541095a) (w 0x23e433a84a9124e 0x14e30386050d96 0x24443fd80e10221 0x1f7c26189830e1a)) (q (w 0xbf429e82af0ec2 0x23e40cf8675124e 0x5f4425412591be 0xd041b1827705ef) (w 0x1c6409281731116 0x237c17e87390eee 0xa4a092c92711f2 0x7cc2068257015e))) (q (q (w 0x260c28086d90792 0x4942f085d512ae 0x181c029881b090a 0x237c25485f50c0a) (w 0x7fc135863480a7 0x49646f895700e2 0x123c092850111e9 0x150436886b31036)) (q (w 0x14040a789b08527 0xcc41498485024a 0x150436886b5033e 0x23e44bd87390e82) (w 0x2b44ab429391be 0x344c1ae88f4815b 0xa4c0568501092a 0x23e446f87390e32))))) (q (q (q (q (w 0xa4e2a086d112f6 0x260c28083e511e9 0xa4c2f085d512ae 0x14c368864f0cae) (w 0x12a43cd88df12f6 0x2c447240538a82 0xa62058c9a70dd6 0x2b43b083e50fbe)) (q (w 0x67c33a8309055e 0x1c46e9429391be 0x2a84425429992ae 0x5cc44580ed02fa) (w 0x237c38c829310d2 0x260c02089568527 0x1f6c39c84c30bc2 0x206c33a819f0526))) (q (q (w 0x237c47c897b124e 0x181432786b30162 0x1b5423d86850bea 0x150425480531a62) (w 0x17b41bf8aae8083 0x204c408870b1526 0x246433583b90d3a 0x1bac47288cb1242)) (q (w 0x1964695871516d2 0x1f9a029c54119ee 0xd04488836313f2 0x95c12c888b05ba) (w 0x1214318817304d6 0x25bc11289930c3e 0x237c46082fd0662 0x2b2058c92711f2)))) (q (q (q (w 0xdfc03883f31586 0xee4058823f17a2 0x237c4c189570bb6 0x1ad43598d2b00a6) (w 0x1a1432786570cb2 0x33dc35287151a42 0x12a42a080410bfe 0x30c45ef81be8083)) (q (w 0x892029c3250546 0xd2452c40b190f2 0x355a11fc0f70aba 0x5e443d42598a82) (w 0xa4e009800d002e 0x1021aec55d0b41 0x15a40b6425984b2 0x19fc6ca416d8142))) (q (q (w 0x177c261c0f30953 0x1bac46588fd0cce 0x160467f86d08b43 0x187434b85cf0cae) (w 0xee41d8892103ca 0x14041bf8919153e 0x1b2e2a08bbd09a2 0xec423980a110ed)) (q (w 0x137426f85530aba 0x21dc1ab816c89bf 0x187c26f80e101da 0x1b44302856d090a) (w 0x196424e84ad026a 0x137e10e889d0a82 0x78c080835705b5 0x35c71787a910ee)))))) (q (q (q (q (w 0x168426f86cb019e 0x20443ed89971526 0x199c34e880b1012 0x227448f85df086a) (w 0x284c33f86eb1196 0x96402085411a06 0x7d40f788ce89bf 0x15541b18649053a)) (q (w 0xb3416484830ab6 0x1f6c4ce8d810ef6 0x44438c87170e3e 0x2ca0fac33d01e6) (w 0x120e14080730136 0xd4604822f0306 0xd624a85410996 0x244450a82fd03e9))) (q (q (w 0x92c4bd88df1286 0x150468188c1086a 0x1d320fac9270d0a 0x574480898d023a) (w 0x1c7439689970e86 0xd0407682990e2e 0x17844c389430aba 0x25d20aec95700e2)) (q (w 0x9dc1b186df0672 0x1dec0bb898d1096 0x1c7438f89970e86 0x261c4a181150e2e) (w 0x28ba2aac0710bc2 0xd8c4c881ef0c76 0x2e543df878f0db6 0x1f6c4cb8a3b131a)))) (q (q (w 0x1e4c3c8877d0e8e 0x260c1dc8a9f0f32 0x39c07883590df6 0x574445855501c2) (w 0x6c01d82c505fa 0x92c4c389430756 0x17841bf82a3124e 0x237c4ab807112f6)) (w 0x1cf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(2,9150409306713055330424),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,16979255381),(15,1026930677478531177),(19,15975186632399147565061),(20,792726454290980997),(26,23112760236267284961401860134203019865046901645432),(27,8117540287062857785477),(31,59848912444900099224289344),(32,9335169511114690330711),(33,108203214755541699262603271),(34,3088392),(35,76473081517828225436655778),(41,76472970675218252400263336),(49,262474421894989846224837189673),(51,10920940921525859852293),(55,869299743725289634),(71,130302598054029),(74,389300641935207681905832873525591345864708),(78,4422080338314117699579800034803847),(79,292185285143080856073082814486),(81,10367601624420723245078),(83,119860794826885),(86,1261144248528732280),(88,8707795550180168007842),(91,12544308438262509395987),(92,6235476935654773530689),(99,76473007546188401682432150),(101,6235476935654773530676),(104,8523368653936427344068),(105,8449599696438547423365),(110,116560313417877),(111,130857387475110),(114,564567459035597412695129890952),(115,102032733336235600040240498765732254176488421140226030648097955869),(122,1139531664621682850),(124,32988905897992),(125,9297983259302731743356),(135,76473302716614328085455010),(144,1139536614571745481),(145,1396180759362314271),(146,6004207332274678097714813332160548),(147,972894631594926228),(154,116010960257179),(155,93998484012079937745469490),(158,626472620252912044218952966264),(159,1391645272152686604),(162,102265185853589),(164,4807448595150206818313201607319620),(165,139103590326429),(166,68916741666351189388239046),(173,76472675527315821960700066),(174,2765564650452147531518353226668825342510342148),(181,9335020891778640822448),(182,7637807826662893764758),(183,87415469604880),(189,106113408417808),(194,51177630859696522518938014279056539652),(195,206716307046453),(196,139102651064468),(197,8194856082979735404887902930714630),(198,1071983720276615343),(209,846786653983331404975054176263),(211,9335043411976606294217),(212,10773348923201055662084),(213,106114146697246),(222,810742502202318980),(223,1026915284316102788),(224,1026919682631049348),(227,89464347790448513903558663),(231,25300754487),(233,59488916131983744046680402108340305943),(234,402911604467305548626650698080924291088388),(244,819750800968704134),(245,1035923583082487942),(248,990910679170490527),(249,127007486189744),(250,42041865968844710393245400510965416023),(252,1139546510780170408),(259,1139536611484385437),(260,93393799696300595745202212),(263,105565196853300),(264,11363649248705133223965),(265,1769972931565568044),(268,105015575683230),(269,423386198426509320),(271,1112515014659842217),(273,10920940906132697063460),(274,102266259734690),(275,1139548160047816861),(277,292763115253374984),(279,1117015316825890936),(283,126034501461787381667758092),(286,9335043396581027332258),(287,4464634540574930034719),(294,76472380379407893694480530),(296,626473226154712924729873080486),(297,129755862540477),(298,8707894651362471190696),(300,76473708702623681219985495),(302,262470492295739760873408970758),(312,1076474122878681250),(316,1139548158973976733),(321,68915524037109542349537449),(324,113950593542029196153757737),(329,981897982156218398),(332,84633957858870504177606687),(336,106114952101918),(343,169328817643556),(344,74357424264358147099312296),(346,11400551742402673942569),(347,108202919607636519910301769),(348,16711876791),(356,1396149973036613654),(360,100066162040855),(361,9335115471769868869828),(364,76169447826614099730939934),(365,104465886920854),(369,1107989974220185750),(371,1279072875667939357),(372,1139531663682060445),(373,1139540462862409921),(379,136349978918928),(380,2056441),(383,74357461319977530706722978),(387,1026935627428962436),(390,11806208975237974171677),(395,9335128988614521233570),(407,391858251249270815),(413,531460493849042975),(423,9335119974269313196165),(425,76473265994265715688210594),(426,108203214782563847118823494),(427,860288145685758111),(428,8523220018653901873302),(430,531472590288707606),(438,80273342496835),(439,30225949719762040749342724),(440,17614360255194815450199064448174727207),(441,32039670540121858879045636),(442,125359158239381),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(449,107599010100150317097787465),(453,76473819464162811703558306),(455,11953868503918762827780),(456,76473081477291978419093661),(459,7969916788280344584325),(467,1026937276964864197),(468,954875284611965060),(469,1026932878649892996),(470,1026937276696404100),(471,1026937276964839556),(477,1026913082138239049),(479,1035953269896061033),(480,954878033323925636),(481,12027664488512367419431),(482,626467483461876808017211736184),(492,963883583378350214),(493,1035941177416278150),(494,1035945575462789254),(495,1035945575865442438),(497,7261394823392441142174833466449958),(498,1108012517094449353),(499,139103590645956),(500,9335092958717722132648),(503,1139529467276435661),(506,299617157098853701533469032456),(508,8486529193585601749044),(512,238049166540817),(513,15839125671),(517,69521204585161854402232454),(520,139103590383803),(521,1693419987123232809),(522,1139536614034833596),(523,118760746303684),(524,15053020595190753755202),(526,923326993851793540),(528,3726634162791054237737),(529,932334193106534532),(531,2547734),(532,986377388634980484),(533,2531350),(534,119860593524899),(537,3969701444668359264244805556172129060753260593),(538,9335043392732535292066),(539,1035953272043544681),(543,126035128835749417312296977),(545,7969961830873688367239),(551,127008291610825),(555,1643850149081956356),(556,108203214755541699263078479),(557,18791079953),(558,65894058146376852752597022),(559,69823362217059868673933481),(560,130568047225458517709733902),(563,1693419988264484949),(567,126456790040604),(573,139103456428220),(574,32039854998555396720312336),(577,7674750854405274304647),(582,138555311235258),(596,544999333566275606),(602,959367338091946117),(604,1139536614571811022),(605,186923151433796),(608,68915413338628502156787877),(609,544999333566275639),(619,16980418723),(620,35666780058366323315695645),(621,1540282755446259734),(623,76473708702623679541878871),(624,423386198426435592),(625,5132058766046489350810700978921500),(629,999917878962077846),(632,118211393167510),(635,1031442526463713481),(636,2040021),(639,16711868617),(645,626467483794048822777889587368),(646,76473819180408546650243222),(647,9076838540037124972679),(648,126035128804232467466305562),(650,8191327264457543311495),(651,1130525566757953671),(654,139102651064453),(655,292182261315754679271159971862),(658,9076667379610442629270),(665,15975497418159247663142),(670,7084410015749225414812),(678,139103590645979),(693,614083549412826601206813065336),(694,981897982156210240),(696,11437512786193771044895),(700,1139536614974521517),(706,118210990170247),(708,15436906723),(710,9335083931727190958242),(711,126039851738175487900819497),(712,8377402724799867251619418779992086),(713,12953395363),(722,139102919516314),(731,15385071003414905135145),(736,1040448075644993620),(740,13208364209366676987945),(742,8412688192242479177875),(756,139104060408027),(757,15839076497),(758,11364333886019655467061),(759,2353026940507877404997256078737476),(760,1697904892972613687),(761,954875284611965077),(765,32947139744644019507281964),(766,1639378441399271468),(776,1135037413527748780),(779,33551491928950896100589612),(780,274854729019115366590001463342),(785,131407076245678),(795,959366236768223379),(800,423386197755600918),(801,136900472651816),(806,9076622340864584360083),(839,391859900516835359),(850,139103590645948),(852,11363577191111229612061),(854,981897982156013608),(855,8523395679381877997718),(856,4989987801776456564631918716641430),(860,69823657410009289765077124),(862,13134545706772720951337),(863,1108012515215138985),(866,16913006713),(876,127007486189734),(880,76473007568706399819309218),(887,1396163716931960851),(888,170427993604127),(889,11437512780696078639145),(890,1787965337157812228),(891,1139532214645030940),(892,15384890822040441913349),(893,1823994134176776196),(894,1842008532686258180),(895,119860794826887),(896,15680038727219794739205),(897,1139532215585603648),(898,138555176222774),(899,3514653),(900,307041169708493860410606764060),(901,3547445),(904,3350797),(905,3481873),(909,3449113),(911,3514649),(912,3547417),(913,16710942774),(914,3416349),(915,4683326650489069047411050351887272877389692945),(916,1139529467276009619),(917,3547421),(918,3383583),(920,1040457422433992870),(921,3514655),(922,3547423),(923,10810269458237556883522),(925,14610298719827592028177),(929,3481897),(930,2231322579062905063612209149960214),(931,3547433),(932,454911394677334047),(933,292184982837829966172917243945),(935,1819512527466643500),(936,1842030525603495980),(937,8449626720235536687237),(938,107598235323386772274356229),(939,1031445275377049801),(940,10331293680095862267926),(942,2531609),(943,3121461),(946,1693419987324559413),(947,2548009),(951,3547447),(952,1396151622304178198),(953,609136019684333936175377432744),(956,1387175209710575669),(959,11364333886018044010549),(960,139103590383780),(961,1139531116745195679),(962,127008761110703),(963,9224480048822248685746),(966,1139531116745236680),(970,3481929),(971,2941257),(974,80273342496875),(975,14610298737421724516418),(976,981897982156128310),(977,1026900988382969956),(978,900800198816596040),(979,954843394345042004),(980,864771401797632064),(981,8523395679932775022793),(982,1139532215988371540),(983,1134987379439861884),(985,1040457422299799716),(986,74357461319977529968500898),(988,3514709),(990,113812943798447),(991,13208364209366677250121),(992,1139536614974398665),(993,9335083949870810767524),(994,3514711),(996,963850593599782998),(997,544758907139085341219582263428),(998,139103590449316),(999,13872496543860580065321),(1000,819735405523927094),(1001,1035908187637710950),(1002,810728206269186100),(1003,657604719426961424),(1005,3416421),(1006,2535603289261842429467073706270749),(1007,3481957),(1010,31133566412661804285370376),(1011,11437445230550093045801),(1012,3449191),(1013,3481959),(1016,9334935305786890158132),(1017,32702415028987521927355516847590045967915260461060),(1018,269902968788186869195566759980),(1020,1261055729318944809),(1022,9335011878529454473350),(1023,124826092412252981700476978),(1024,12544348975607361216585),(1026,7969952817076222886035),(1027,8744783610621226983590),(1030,1108003168359571614),(1034,15839133777),(1035,125908377215112),(1036,3416445),(1037,1117012568181407864),(1038,27917885457),(1040,15237560108917197619262),(1041,4612208482718910226454),(1042,1031427681043259565),(1045,74357461319992925010313350),(1047,139103724937380),(1048,1031443075413639301),(1053,564555670532967981389502529590),(1054,1040455772025577638),(1060,846776247426293908),(1064,129756332417199),(1068,105557411479580),(1069,1697907642758242340),(1070,76473708635065838518837368),(1074,299617156877492785292129910806),(1077,9076662876011016405140),(1078,272378244514564324466885181462),(1079,31435797993682746101760036),(1084,129756265054383),(1085,711649014467035166),(1092,8523265057398753345686),(1095,139104932602037),(1097,13208413752811003355174),(1099,1040432131183337631),(1101,1387137825308483613),(1103,4464643547772372820018),(1104,968374537145360519),(1105,1031423831812767891),(1106,1540278906820018231),(1108,120960709157065),(1110,1878047778421571637),(1112,12101519022650443767849),(1114,1139547610292060360),(1116,124825649627337670324174870),(1118,125358553636981),(1119,15237433991081509568534),(1121,66498779297103047728365716),(1134,531472588812492831),(1139,9076798003793396162710),(1140,8486403092793753395252),(1144,860289795288826018),(1146,626473529124141192270933729400),(1147,9076770979996205637767),(1151,131407076245681),(1159,1035941177416278183),(1163,1139536062198382749),(1170,5050889512643931194787782383173788),(1173,614084758375580238029991747704),(1174,76472232805458052931461282),(1175,8449559153044570308740),(1176,8412616104406569263134),(1178,8412616117600708796470),(1179,1040457422299537541),(1180,8412670170691841892436),(1181,626466576620073274987484086404),(1182,1265559328409444405),(1183,7932955736241568268438),(1184,138553766912117),(1186,1116972980930379896),(1187,1387164214124494889),(1188,122060556402895),(1194,1927607168887849064),(1201,262463237744594295481530769412),(1212,130855843930257),(1216,15385039467770274086965),(1220,122609909473438),(1222,89464348029149190027550728),(1224,12618036868861838114889),(1225,1031444175731146949),(1226,1387155418501275701),(1227,3383639),(1228,103672510285883561860571188),(1229,7261870196598804012851693875413014),(1230,3383607),(1231,2547993),(1232,163281503690788),(1233,1400675013006606377),(1234,76472232805458052931518626),(1235,125356406153333),(1236,544992735355379743),(1237,76473265890690621108625570),(1238,35666780058375670506635281),(1239,5132036482521614609740739795910812),(1241,11437512784544503603222),(1243,1531287651155107925),(1244,3383679),(1245,7969952822025367224453),(1246,7969952822025367494789),(1247,11363577191111095369757),(1248,1387154319325175837),(1249,544968543952085014),(1250,17613609726801645310645872814238875652),(1251,139104798736604),(1252,138551418126366),(1253,138546787123230),(1254,103372455294566928533233728),(1255,136350113136704),(1256,136347495432222),(1257,9076798002144061571207),(1258,1391648023146627120),(1259,1139514621721690274),(1260,1544798449567416388),(1262,138555109081153),(1263,2548021),(1264,107606942200102011332534308),(1265,3416405),(1266,139103590695108),(1267,8523427204579471057065),(1268,869296994543542434),(1269,968378385771675798),(1270,8523368657784919367830),(1271,8744783610621226983463),(1272,116011228913830),(1273,972894631594926281),(1274,139102651064516),(1277,106115489980583),(1278,76473265985276658643869864),(1279,262470492037476332793191841836),(1280,16711876823),(1281,1139532215585505332),(1282,103366241001619),(1283,117110606307475),(1284,106115624304809),(1285,1139548159443738805),(1286,9335043399330745999522),(1287,3088693),(1288,120960709206164),(1289,139102516584605),(1291,3468379737511575330847),(1292,972890232944377992),(1293,869295345141858454),(1294,3416373),(1295,139102986543292),(1296,139101979771037),(1297,1265575270992486450),(1298,12581062299975925776413),(1299,9335079441322038698152),(1300,1139547607807819828),(1301,2924885),(1302,47832447229983),(1304,855784546259771542),(1305,9076770979995400429718),(1306,1531279404348096585),(1307,139102986403949),(1308,12618469245764227489874),(1309,3383655),(1310,139104194699472),(1311,114363102265519),(1312,1139532766012637389),(1313,9334921796642577686697),(1314,1040442026653720711),(1315,139104999612573),(1316,131407076188334),(1317,130855844028613),(1318,139102180974761),(1319,968374537145335958),(1320,106114214838408),(1321,9076770979996205965510),(1322,545000433078018070),(1323,1396151622304153638),(1325,1031448573777617060),(1326,9076816018191838306482),(1327,1387172462475051061),(1328,136905708183753),(1329,2040039),(1330,9150611947252722769961),(1331,100617461989524),(1332,12581147876616525348872),(1333,846776247694762153),(1334,1117002668415320073),(1335,11437512784544503603238),(1336,1396151622304178214),(1337,1139514621251829917),(1338,107598678076773038304157764),(1341,9224412492627606724791),(1344,8412616116501197168692),(1345,1531287651624853572),(1346,9335160511064878760114),(1347,8412616123095850721344),(1349,16711868629),(1351,1135037963283595468),(1352,4353854987594887249928),(1353,3514697),(1355,8449563658843757912233),(1356,102770058384061024948363300),(1358,1135037963283333292),(1359,12101519016052702871593),(1360,153934379532305),(1361,8412616116498780954676),(1362,8412616117598292582454),(1363,103366375415972),(1364,18790817809),(1365,76473819464162810965336226),(1368,869298644079460514),(1372,99517749108884),(1373,1387155418031472676),(1374,531454996156506134),(1375,64874877460511),(1376,3691421727),(1378,2695176),(1380,92368641007625),(1382,11437445230550092947487),(1383,2793753),(1384,1139529467276443844),(1386,1040432131183288470),(1387,19931512840),(1388,47834460635191),(1390,1950105371452784676),(1391,522468140014780438),(1392,4280059003001081348104),(1394,153935319212039),(1395,9224227824150620070042),(1397,11437512780696078565398),(1398,1031448573777313925),(1400,9187509989583680348329),(1401,9224480046622218576019),(1402,8523260544995784310824),(1403,389300641935232441916208542080267184160785),(1404,1108007568553975958),(1405,12952256540),(1406,1400683259813601330),(1407,125909249663140),(1408,129757808558254),(1409,972895731307806868),(1410,138551887863880),(1411,9298185943824139755625),(1412,10920940906132697063462),(1413,2040009),(1415,16711753911),(1417,1540287703248609311),(1418,9335083936125573103778),(1419,106115086336030),(1420,16912769145),(1421,954848893044170884),(1422,2040023),(1423,139100369068205),(1426,3800421132486003834888),(1428,2150128559605231334346751075393563),(1429,968384434092408968),(1431,136352394838044),(1433,105565935476894),(1435,117658348609669),(1436,118211795779732),(1437,1108005919353659590),(1438,972895730301067411),(1439,9150553435095270719608),(1440,1108003719927611542),(1442,109960826789897),(1443,1531292598621872157),(1444,869298644079460476),(1445,1026924081684324520),(1446,855784545857036423),(1447,102767107283366575700852800),(1448,1107994922022486151),(1449,74960337616136971368841336),(1450,9150454324015550668885),(1451,118760746287240),(1452,108203214755541699262930982),(1453,108205022599515166275854434),(1454,31435797935126602009722888),(1455,76473708666588286795718776),(1456,10478165015064549253149),(1457,153936527015943),(1458,1135024764445753439),(1459,1139531664957284500),(1460,1035937876733272169),(1461,9076622342513583374484),(1463,9076798004892840640662),(1465,103366240837765),(1466,8523251546600475107475),(1467,36574359943365023043649589),(1468,138552693170293),(1469,139105000005820),(1470,138552827387990),(1471,138552693170260),(1472,138553901129830),(1473,138550679904310),(1474,1108012517093875847),(1475,124807187701924),(1476,124806717800596),(1477,15973556400),(1478,1067447680156934276),(1479,47189744013587044282383003897085272081),(1480,986407080079966358),(1481,1040432131183132807),(1483,136352327770232),(1484,1031423832416747653),(1485,1062975419631083653),(1486,1108016912255041711),(1487,1107986125795221654),(1488,15973605552),(1489,1139516821281816738),(1490,138551350992960),(1491,1860038328989442086),(1492,1040435979809603759),(1493,1040435979809628310),(1494,139101979844796),(1496,995412079304810661),(1497,118760746303624),(1498,2924552),(1500,116558702747783),(1501,7342691439533838475398),(1502,1139529467276443796),(1503,138550545686580),(1505,12544348966810663952413),(1506,1135011022027219100),(1507,1108016365720871110),(1509,569517707961677439213285941417),(1510,954875284611965093),(1511,1130533264211607716),(1512,9335115476717939490980),(1514,1531279404817883209),(1515,2039991),(1516,1387175209375014948),(1519,103366241173637),(1520,121509256437845),(1522,468418346611146760),(1523,154487558414404),(1524,50583239688200),(1526,9261373529272213880982),(1528,18790932499),(1529,9335178503470605254818),(1530,74961333785352945877303326),(1531,299617157098853683939135242248),(1533,18790735891),(1534,4280059002999739441183),(1538,990910679572709523),(1541,8117540287063797440645),(1544,153936527171606),(1545,11437512784544503578655),(1546,18791604246),(1547,31435797993673398306619428),(1549,37480722203628425615786028),(1551,103366375415956),(1553,1139542110049312935),(1554,9298127387684947132540),(1555,18790817797),(1556,1139516820879220884),(1557,4464643554372395122696),(1558,107598678076773038438522948),(1559,116010624778388),(1560,1139516820879220900),(1561,37480722217145821701881900),(1562,564566552341255224669725327508),(1563,9335043399330074755220),(1564,8412697195593711812805),(1565,1071983720075550921),(1566,990910129817288852),(1568,12101532530700077023273),(1569,108312969494662),(1570,18791079977),(1571,74357461157846294518423702),(1572,9335165015761937146024),(1573,1026940575633997924),(1574,1040449725718405270),(1576,968378385771700374),(1577,76170185763930494244798588),(1578,10367538570177045381128),(1579,468400752277356561),(1580,139104060407869),(1581,74356870862035935812698271),(1582,13134604256868827963460),(1583,11437512780695877238815),(1584,71637267500358471861739718),(1585,65894390187793823386845316),(1588,981902380337037398),(1589,869298094457880751),(1590,4219251282054889266484086431613062),(1591,614085362838499057492575682680),(1592,7969961829224622252167),(1593,139104060186781),(1594,3837283095438514372616),(1595,959372835784401053),(1596,1261144248528338985),(1597,89464348038150891455676424),(1599,74357461301979076927676551),(1600,30239120154632),(1601,106115355779234),(1604,8523368657784785150088),(1605,1117012568382709880),(1606,9150296695275451105288),(1607,68916741670855888258367620),(1608,136354877857879),(1609,1031448572972146821),(1611,1031430430090764457),(1612,468396903785332744),(1613,139104999669933),(1615,609133602681357536392912289938),(1618,981897982156111924),(1620,279253416017051656),(1621,28253011976),(1622,74356059200793093166407842),(1623,12617949347),(1624,120960776274015),(1627,107598678058756990325727277),(1628,108202698242201285109932073),(1629,7859209291242790887558),(1630,968391031363379333),(1631,7969930301278451204229),(1632,74357461319984127709347974),(1633,972891882211819653),(1634,139103590695076),(1636,7969952822025031950483),(1637,1396198901773951014),(1638,2941209),(1640,963857187447693335),(1641,9335174022961527431336),(1642,981901280825409620),(1643,11437512786193771020319),(1644,9076798002144061571143),(1645,1067478469435760772),(1647,12101960372664677203976),(1648,1139547059999326328),(1649,9076653868811560542377),(1650,153937466810376),(1651,7859218307238809895077),(1652,76473081517828225436713129),(1653,1035950524204638342),(1655,138549740380200),(1656,136350716665896),(1657,139104999956668),(1659,139105000005852),(1660,138549739921448),(1661,99135754586077220420763656),(1662,125908041703600),(1664,4990042280206309504225034221305990),(1665,139102986346669),(1666,8412530547011919970436),(1667,125909249466541),(1669,129757876101284),(1670,129757876101316),(1671,9076770979996407218326),(1672,12618036865013211799574),(1673,122060556378313),(1676,37480722203628425615786021),(1677,465525886210949823445525536671426889138180),(1679,139104932896988),(1680,139104060407987),(1682,1135026966690889852),(1683,4280068014048962846742),(1685,1031445275242807497),(1686,69520245214845237038596230),(1687,16711852215),(1688,139104060350652),(1689,15839338672),(1691,1031423832416821381),(1692,255046176679795867854066466838),(1693,990910679707410633),(1695,69219342056134121580953732),(1696,3088695),(1697,9224480049372071608498),(1698,139103590645924),(1699,1139536614974136489),(1700,990910679573217413),(1701,50583239688214),(1702,127005338443912),(1703,887312492832915590),(1704,1040435979809603750),(1705,122060556402889),(1706,72241804197143180798927044),(1707,9335079442971306139816),(1708,1135026966892191868),(1709,564567156693471053444235296900),(1710,117659958976631),(1711,5131974576753941799110387325239336),(1713,1535791248634716210),(1716,8117540287063193264261),(1717,122060556394697),(1718,1387212596864000050),(1719,93096623288848604392235058),(1720,1139548159443837125),(1721,76473671809139382561579140),(1722,1693419988264484917),(1724,1139541011276013700),(1725,129756332302505),(1726,153936527015953),(1728,1860038328989499447),(1729,1139528917520589001),(1730,110512261349521),(1731,972891332455989384),(1732,16712122589),(1733,8523368657784919343254),(1734,1139536614974202029),(1738,545000433883349014),(1740,31133566520765789206003734),(1741,1873563973359403112),(1742,1108012517094187174),(1743,8449581680390569533588),(1744,136353804632183),(1745,76473782453540939986329746),(1746,609136323133386549133479051398),(1747,1139548159443738797),(1748,881448370657337264749968695332),(1750,16980222128),(1751,206716307144808),(1752,1031442526463664276),(1753,545000433077886998),(1754,792728653515522181),(1755,881451091183166767883663155268),(1757,8449626715836416032917),(1758,901327947572963502295234478148),(1759,981897982155816976),(1760,1035947774888738918),(1762,125909249401001),(1763,999917878961578119),(1766,262472003526792244406432153644),(1767,1387172460931538997),(1768,1022438075987951764),(1769,153937466613768),(1770,8486529194685113376822),(1772,1071983720276615337),(1773,8412679160296561352741),(1774,8707899145068238733486),(1775,12148039828),(1776,130855843766437),(1778,1139503075641204841),(1781,1139536613766340777),(1783,999917878961954963),(1784,139103590547632),(1785,139103590490288),(1787,96768366002309),(1788,900806791724982325),(1789,900819993113116744),(1791,4503229787095005882048728666259588),(1792,5839167519),(1793,864795044384989340),(1794,1040455773166313607),(1796,8117526774614708363397),(1797,1396163717401862197),(1798,188022327492639),(1800,299616552193208532248845262889),(1801,11437481277489053745174),(1803,107598678058758090038738980),(1806,135805055565988),(1807,89464348029142593159110664),(1808,92919873806472),(1810,3800308532600386011144),(1811,122060556402769),(1812,102266461036706),(1816,544999333566275615),(1817,1031427681043259561),(1819,127007083331759),(1822,20736819208),(1823,9334921796642577653922),(1825,7261716711681375559422779744510025),(1826,1040435979809603753),(1827,869295345544487036),(1831,32988905898006),(1832,9150337241971252297848),(1835,9113723013288842141860),(1836,995412079304810628),(1839,1860050971695439894),(1840,74356280534697629862477956),(1841,37783211890433312575111176),(1843,69218825511269061470003365),(1845,136349978959992),(1846,102762974766786574360920101),(1847,522468140149022742),(1848,129756131041456),(1853,136350113136656),(1854,1139536613296578722),(1856,8412526037911579992116),(1860,136352394838046),(1863,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c740d087430249 0x1784125829902ba 0x3c64bd88df12ae 0x3c444580050d61) (w 0x123c1d086d10c9e 0x134428080e70c0a 0x8745098869177a 0x150468188c1086a)) (q (w 0x7d415189270d0a 0x39e020825909be 0x222c078c0ed06b9 0x40444b83dc824b) (w 0x284689816d08e6 0x1354092822f06ae 0x9640fa82a30d0a 0x8745098135093a))) (q (q (w 0x181440d861f090a 0x39c25686590da2 0x340c26f88c1086a 0x167a050c0410a82) (w 0x39e2f081a10712 0x344a080c95702ba 0xd62a08501006a 0xd7431d86470201)) (q (w 0x1416d410181da 0x402002c8c106ae 0x237c05687190fb6 0x1b44302809c815b) (w 0x1964256828100e6 0x2b424a80350306 0x25140f180051116 0x7d405080cf01ae)))) (q (q (q (w 0x21a421a824b0d0a 0x137c460897b124e 0x15046818a1304b2 0x121442840058082) (w 0x1ce32c84d11326 0x18c42b482810305 0x131c242861f0afe 0xaec3e18bd10ada)) (q (w 0x1bac44e843500e6 0x195c2ff8d031426 0x33dc35283250d66 0x2762a08041000a) (w 0x10d403982bb0b59 0x195c359809d1182 0x142ff8cf70d4a 0x1602085411a06))) (q (q (w 0x2372020cba301e9 0x12044d240738cfe 0x1204206409d851a 0x351c71480b08143) (w 0x2b62ff86570d6a 0x2c62a086b31add 0xa4c302848f0c61 0x1b42058c28d0162)) (q (w 0x3d62a086b3100e 0xa4c3028d6d1a61 0x1c2c058826101ea 0x8fc14b87651026) (w 0x269c2a08041051a 0x2c411f82a08163 0x38c458b40b1934e 0x854146828281eb))))) (q (q (q (q (w 0x269c05880f48203 0x2c62a080410202 0x3d610a845f086d 0x5e430e8a2d1109) (w 0x13542e880f51716 0xbf44e140f5851a 0x312c07986b30daa 0xa346d6854101ea)) (q (w 0x2a0471b83f881eb 0x37542da883a824b 0x404058812501ea 0x142a08041051a) (w 0x8fc35f84368163 0xa4c5c583790cce 0x35c62587a10026 0x1acc3028265019e))) (q (q (w 0x28246358b670c9e 0x2c41928a0b1a62 0x142a08041051a 0x3d62428a3e8163) (w 0xa342a080410162 0xc9415e40b1800a 0x2c2092c18f0326 0x285a058c0050b26)) (q (w 0x28b44e841358aba 0x40448888f906be 0x57646085410082 0x1040ae80f510b9) (w 0x1414680b11182 0x33c6ad40b18a82 0x130a07ac12f0012 0x1a5c35f415d8cce)))) (q (q (q (w 0x158c039887682db 0x1ce35986d505fa 0x148417881470661 0x1b4436a860700e6) (w 0x23942a086b3095a 0x1ad47148dac80e7 0x15b40f7c6050da2 0x1ce44e854100e6)) (q (w 0x1640248b25007d 0xaec3d48203009a 0x75c1d584d1019e 0x3b411f88fd096a) (w 0x247c48c85dd0cce 0xd5c5a687a8807f 0x4a40ae88fd096a 0xfc43b85630a42))) (q (q (w 0x107c35984ad0daa 0x340c44e843504fa 0x247c48c85dd0a82 0xfc6d6856c807f) (w 0x340c44e843504fa 0x60a01fc54100e6 0x9842b687831b0a 0x140424a8b8b1b5a)) (q (w 0x340c21a827d007e 0x1bac44e80731426 0x29cc0c1403f8a82 0x9f4147823d00e7) (w 0x352449d415d9716 0x116c41c41f58a82 0x1c84718887702ee 0x19fc4728d751026)))))) (q (q (q (q (q (w 0x247c48c85dd0cce 0x10d413e8a3e8497 0x150412582599a06 0xfc375889d090a) (w 0x7c4236815c8497 0x227412585011a26 0xfe2a0803f0dd6 0x13542b785750f19)) (q (w 0x5740f7822e82bb 0x24420f7c8c10a82 0xee46c0898302da 0x374c27087170762) (w 0xba40be884b00da 0xd0407684d910d2 0xcc20b6c8c10aba 0x1b4436a82f10c0e))) (q (q (w 0x150435984ad0a42 0x1ad452682248497 0x123c69886d11c06 0x1504125881b0c0a) (w 0x5b444581731182 0x249c2a088f903de 0x8ba0f7c68512ae 0x10d413e815d1b5a)) (q (w 0xfc0f78d031182 0x57600285410162 0x1acc25680f50a41 0x8745098dad1036) (w 0x340c460843504fa 0xcf465440f58a82 0x70c0eb891101e6 0x59c425826900da)))) (q (q (q (w 0x9f44ab817702ca 0x92e68188c1086a 0x212c07984010fdd 0x24442c185d3056e) (w 0x187409e898302ee 0x148436a824b0c26 0x10d44ab86b3095a 0x4f62a08d031182)) (q (w 0x3d409e8dad1035 0x340c21a827d02ba 0x25ec460854103de 0x2c4002803f124e) (w 0xa3c03d8c6c81eb 0x380c06c8183001e 0x251209ec14f092a 0x4f421a80cf006a))) (q (q (w 0x12b4266814f0122 0x1b44302881b045e 0x344c47a892b149a 0x3d4280849516be) (w 0x2c401f88c10a82 0x1b6c1aa4035800a 0x3d62e983b91322 0x186c1e28a3901bd)) (q (w 0x244472180f51306 0x28ec4e082b3052e 0x1c6438b8a1d132e 0x21a4425830908b6) (w 0x5b4445817302ee 0x150447c86750d0a 0x255c01a892712f6 0x3d600280b1007e))))) (q (q (q (q (w 0x138438b86db1171 0x96407a413d822a 0x1401f88c10a82 0x3d601a84850162) (w 0x2e2c13e828f00e5 0x2d7c68981f108da 0x230401a80f50a02 0x150400280b1007e)) (q (w 0x33dc05684b8806b 0x150401a84d7007f 0x3cc04f4005800a 0x1ce192821e806b) (w 0x27e0e683b90069 0x15fa056c0bb01b1 0x382a058c5010912 0x1c5c6e940f595fa))) (q (q (w 0x1b6c26d415d9b02 0x1dac3f583b90f7e 0x4420b6c76d0f8a 0x67c11541ef927a) (w 0x264c4d782d283e3 0x10b41bd421f8a82 0x196411380130457 0x87c568872901a6)) (q (w 0x1210fc5411326 0x5e443f400589f2 0x2592125c23f044f 0x89c00e80051c62) (w 0x177412cc01d000a 0x252c4b2895d117a 0x92a141c005003a 0x1bac48d424b803a)))) (q (q (q (w 0x744b282830527 0x1b7445c4283800a 0x1a3404f42998be2 0xade531895e8543) (w 0x257446985e10541 0x57215dc01d000a 0x340c21a415d8aba 0x252c15d82b685a7)) (q (w 0xaee002801d0506 0x140bc874910fd 0xae451388ed003a 0xaec482895d11a6) (w 0xd7600e80050506 0x21fa10dc55d0435 0x21841dc821b02e6 0x246c469807103e2))) (q (q (w 0x144ae894b06ba 0x138c4af43ab803a 0x7c4349869b0756 0xd7448d88d300e2) (w 0x252c14182bb120a 0x7c600e800512ba 0x275c5cf80e10279 0x298c4af89250772)) (q (w 0x1c40f888ed122e 0x178415d89050d26 0x25744a588ab11a6 0x4f6141801d000a) (w 0xa34350864f04a1 0x246c0b6877083e3 0x257469c81c303e2 0x2f5c4828297055a))))))) (q (q (q (q (q (q (w 0x3cc15b8005003a 0x740028bd7120a 0x164710884083e3 0x1d1436d84e1135a) (w 0x246c19e82cd0c96 0xd40b681c3111e 0x1a245eb890501e6 0x298c4af83b90ba6)) (q (w 0x7c44768005003a 0x4f400e800512ba 0x74002894b0506 0x4f62ed82a0806b) (w 0x252c2f1867f013d 0x27e002801d11a6 0x89a023c0470a15 0x252c2f1866b1c62))) (q (q (w 0x5b6002801d11a6 0x30a412680bb018d 0x24140b688ed064a 0x31cc023895f013e) (w 0x259401a88ab0bfe 0x2594149801d000a 0x26aa04fc01d000a 0x7e46c440c7890a)) (q (w 0x18d4315825b13ae 0x347c20a87ad090a 0x27c01a88ab0bfe 0x335204fc005003a) (w 0x18d424287ad0bd2 0x5b62ff828d1b5a 0x1404f8035003a 0x27e002801d0526)))) (q (q (q (w 0xd404f88b512c9 0x18a01ac005003a 0x741af88d312c2 0x22f41254063800a) (w 0x74469895d0bbe 0x18c476409f800a 0x25942e08cd312be 0x744ae8035013e)) (q (w 0x6044204063800a 0x177c45e8258813f 0x18c4828b0f12ca 0x74469895d006a) (w 0x144558e7d000a 0x141498035003a 0x2c2c4b24063803a 0x1401a806303e3))) (q (q (w 0x1bac0f84063803a 0x28ec4f788928497 0x19fc1568d751012 0x9464ae85d1051a) (w 0x269443f823f1209 0x944476832502f2 0x22f44ae88ab0ba2 0x2e2c3098d33092a)) (q (w 0x18c375891b051a 0x8fe00e8005006a 0x7cc30e87ad0081 0xa345c5823f12be) (w 0x1445586eb1236 0x7c40318035003a 0x7c601a8005003a 0x7c40b6824b1235))))) (q (q (q (q (w 0x1400e803500c6 0x1a9432b89fc800b 0x354201ac5ff19ee 0x32bc44a406383ce) (w 0x8fe1cc840883e3 0x92e49085d1123d 0x94647985d711d5 0x69a12cc1ab1195)) (q (w 0x6f20d3c5010a82 0xdfc5e842838066 0x103c02684048543 0x2e8c1b28ce28577) (w 0xfa1aec6610ca6 0x136a01fc4d70a82 0x20221d5c8b90dc6 0xd3457342998532))) (q (q (w 0x88410e82d2878b 0x496092889c843b 0xf7645985dd114d 0xe2404180650df1) (w 0x192c4374065834a 0x67c2f08385182e 0x105606b8b988803 0x4c00680170f39)) (q (w 0x130e070893e88bf 0x131e25584f509d1 0x317226cc6990d41 0x211c0368385176a) (w 0x18c226fc6670302 0x348413f84e3973a 0x7d466d804107de 0x13d428e89f50a82)))) (q (q (q (w 0x162c26f89610956 0xfbe4a986991176 0x33a2022c0450d39 0x236c4bf8dd9062e) (w 0x19a402285e30bae 0xc5e4a988bb096e 0x25842a0803f0069 0x17741f74317862e)) (q (w 0x211c036831712ee 0x138a18bc9530302 0x1b5c6908ba306d2 0x15cc2b0845f0c0a) (w 0xfbe34c88bb0aca 0x1e7422f83c71985 0x15fc6f785370a8a 0x125427d83ef0a2a))) (q (q (w 0x1bac4c58923062e 0x13644c3867b0dce 0xfbe1c28c5c862f 0x25b222fc61b178d) (w 0x12f218bc90d062e 0x7144e244df94be 0x22621e80888aab 0x171c2e2805703d1)) (q (w 0xacc3af86c6887b 0x156e18986710a5e 0x2f0a091c6870245 0x4ba2b4c66f1ac6) (w 0x58c06082f1028e 0x1e322d0c6d50b3f 0x14dc6a945c1892a 0x17062e089648bd3)))))) (q (q (q (q (q (w 0x174c2c185f50bdd 0x1b444c18673070a 0x33dc34a83b112f6 0x58c4ab88e709d6) (w 0x744b885a50bd2 0x15fc23a86b30b82 0xfd22e0c6a70a6e 0x239c27586790762)) (q (w 0x22f449c85a502c6 0x33dc420895b00da 0x11d4359878d1296 0x15fc0bb85c1000a) (w 0x14dc2bf84950a6e 0x1b42ee804487eb 0x17be334894d12d2 0xf6c13480110449))) (q (q (w 0x239c2758695121e 0x17bc4214693884a 0x189434986b18cf6 0x5942f48cf70c52) (w 0x14095816302ce 0x15fc0bb83f50b82 0x14dc36886d5048a 0x33dc2f7412b8d66)) (q (w 0x1694421867b092a 0x170400286b30256 0x14dc2bf817707ea 0x58e110812e8257) (w 0x1b520b2c0eb1b29 0x3c1ed4147828e 0xbc42cf812f09d6 0x1bac48e41678daa)))) (q (q (q (w 0x170633d804487eb 0x14dc35981470b49 0x51c00e86b0828f 0x33dc2f4812b0306) (w 0x14dc2bf849b0d66 0xd34314836a8bdf 0x167c084812f0dae 0x1a5447389d30182)) (q (w 0x109425885a502ce 0x5fc095857f0d66 0xe145f2459f8a6e 0x25a44a6806d0bba) (w 0x126c2f7859f1086 0x15fc23a86b319ee 0x167e2f4801d0a6e 0x59c34a85a111cd))) (q (q (w 0x4ac29b86b3084a 0x25c20a3c1470b4a 0x167c00e81470d4e 0x59e29b857f092a) (w 0x24722cfc00512b5 0x5122d0c6eb000a 0x12b45de852105e2 0x1b542cf85370d66)) (q (w 0x4ac29b86b3028e 0x14dc2bf849502ce 0x1b5419482928257 0x24e20a2c6b30a6e) (w 0x9e42d0414799ee 0x4ac359814509ea 0x134467b8cda828b 0x1b440978009017a))))) (q (q (q (q (w 0x25a2097c6d505e2 0x9e62ee816799ee 0x9141988179025d 0x1b54368852105e2) (w 0x1acc4ad8501095a 0x140a2812b0a6e 0x4bc50585a0825f 0x27a097c5370d66)) (q (w 0x19ac33d804500da 0x1bac48d8a0b11da 0x13ec27a81471296 0x4ac29b86b3025e) (w 0x4be0358044813f 0x51e03681811069 0xa4e475867b008a 0xb920b1c01502c5))) (q (q (w 0x1acc6d142f180ae 0x1bc62382248653 0x4be33d812e8663 0x13cc1ed8da70661) (w 0x3c060812d018a 0x5e40bf81630652 0x1a642d28537084a 0x4ac27d84b10d66)) (q (w 0xc9c36b40c18ac2 0x2e8c67b8100818b 0x1acc29b8a0b0daa 0x82c03a810a825b) (w 0x75c51882dd0556 0x1b541b283691746 0x43414a8a228217 0x22240f280e105ba)))) (q (q (q (w 0xcc62ec80448653 0x1ac194896b0cfa 0x210c4b888d50cd6 0x2c3c0c08a0b11de) (w 0xbf406081790216 0x1b545d18365064e 0x42e00286b30a6e 0x25ac335806b0661)) (q (w 0x23bc421897111aa 0x19e434b812d000a 0x14dc5058b0f0216 0x42e0c080c10d66) (w 0x4b633582790b81 0x45c38c898102cd 0x13e436a895b05fa 0x2534036812d12e2))) (q (q (w 0x14dc50588ef1086 0x4b60c086b30182 0x59e420806d1295 0x4b2078c68501e1) (w 0x14457412d800a 0x304096810b04f3 0x42e2ef80448183 0x31e5bd85ff018d)) (q (w 0x150471f81010081 0x4b64f4836a8203 0x1aec72386e11861 0xcc66f7824c8653) (w 0x289c2a0857312b6 0x1419489171aae 0x1d0c4078d7489e7 0x177c33d81fb0b43)))))))) (q (q (q (q (q (q (q (w 0x2574476806b033e 0x17a642088d312ca 0x27d46988c4d19b5 0xc9c0e181eb0bd2) (w 0x3fc29282e1042a 0x242798699163a 0x1022f4c2ab001e 0x7ec07081c31436)) (q (w 0x163c38c8741021a 0x1ac4b885ef8bbe 0x25a46ed854109f2 0x23bc4ad88d51086) (w 0x60427980050bd2 0x18a61e384e88bd3 0x177c33a867b1b29 0x177c2d0467981c2))) (q (q (w 0x326c03745a18cf6 0xb8416d865b06ca 0x19e42d081fb0386 0x1ac0cf89650bbe) (w 0x25744768699163a 0x144ad884111a6 0x2ef22d0c18109e6 0x12ac27a851d01b2)) (q (w 0x376c03585ee8cf3 0x2354421896912e2 0x13e40bf867911de 0x6042f485a10a82) (w 0x19e22d0c4f3000a 0x5445788ab02fe 0x1427985a10bd3 0x2f4419382828b43)))) (q (q (q (w 0xe5430584510dae 0x34ec66a42838912 0x31a193c4fb0506 0x15941e384e90cb2) (w 0x30427d83270f5a 0x19ac02240c78d32 0x17be2f18071064f 0x234c33d80c71296)) (q (w 0x2c744b240c791da 0x13cc2f4895b018e 0x112063c5a1000a 0x150401a44f380e2) (w 0xfc063c5a1018e 0x31c45781008b43 0x38fa080c0050b42 0x5a2d0c6bb1c8e))) (q (q (w 0xb7c2b28365175a 0x19e415580ff1bde 0x13d44fa85a102fe 0x31c06081010d32) (w 0x335404e83a68203 0x27645580c1175a 0x101c28a80790845 0x15946f7847f078e)) (q (w 0x59c49c8326874f 0xe9c3d6815a8b43 0x60404e85a109f6 0x2594476867b1156) (w 0x294204ec16d163a 0x1d8c38f810d00b2 0xb7407082950566 0xd945d181d71462))))) (q (q (q (q (w 0x23b4335809d05fa 0x2c744b288ab0d32 0x93407f8524813b 0x2740b6c2a31486) (w 0x4044ad869902fe 0x5b204ec005018e 0xd3409940c78d32 0x12cc07f82df0192)) (q (w 0x1b5a064c6990556 0x13bc2b98379069e 0x40627d84f109da 0x1594276857b02b5) (w 0x3040808b41121e 0x43c36941018d32 0xb841b281010cb2 0x228456a82df0a4a))) (q (q (w 0x5fc0bc80c90d32 0x28c45d141018182 0x2dbc36a413386ca 0x196c330813319e6) (w 0x4b2080c6990202 0x27a2096c2a905aa 0x8120adc36b05f6 0x1bc1b382d70486)) (q (w 0x5fc09886d302b6 0x4b609680c102f2 0xde40d780290491 0x15cc2bd86c909d2) (w 0x1bc16b80410cb2 0x1ad44f4836b06a2 0x3240838699025a 0x404060817902fe)))) (q (q (q (w 0x11ac23482688053 0x15ec2748379001a 0x32096c5450ae6 0x13a42bf8463088a) (w 0x1594302800c8263 0x15dc20241318262 0xde410584e900fe 0x4c6096813106ee)) (q (w 0x56e6fb807f0415 0x56a0b6c3851859 0x4b4690813109f6 0x2e8c1ae81d705ba) (w 0x41c014836506d2 0x31c06e80c90202 0x3040bf81790302 0x164c34c809d096e))) (q (q (w 0x31e23486308053 0x24b2064c8af021d 0x22bc06486d70afa 0x326014809d003a) (w 0x287415781970409 0x75c07081110e32 0xbf41b48ba30266 0x22bc71f88ef0192)) (q (w 0xa604e801d0052 0x1ac4b8867b0215 0x289c42186730d46 0xca40c08c4912d2) (w 0x7401488d5064a 0xfa458a40c9813a 0x177c4a6896b12d2 0x19ec34e87cf0bb2)))))) (q (q (q (q (q (w 0x2354457871f1022 0x40600e88ef0cee 0x25a4085c2911be1 0x125c085410f8bbe) (w 0x1ac4218071129a 0x25c40648101022e 0x7401488d517ae 0x216c0c3410b813a)) (q (w 0x253424b810f0a46 0x45c035884300e2 0x23545eb89710202 0x23bc014810b1bb6) (w 0x4b604e801d0192 0x4b42c7880b030d 0x125c087810b12d2 0x1ac0388843129a))) (q (q (w 0x2f5c4b88101022e 0x324477802911aa 0x25a2064c09d003a 0x16dc47c41018bfe) (w 0x1834121897b1862 0x13ec314410b8bea 0x19dc54c410f8aca 0xca42d888f9032e)) (q (w 0x43c4ab838512f6 0x42c36986570cb2 0x148c6708be906fe 0x1c6450e89e3141a) (w 0x1a6404e8b1d022e 0xd445d1806f0192 0x9bc0e3410b80d6 0x255c1c0825d13fe)))) (q (q (q (w 0x1284159810f0602 0x12f4325849d0946 0x28744f187431136 0x45c5f487190e3a) (w 0x151c670886908a6 0x19dc03589430a46 0x8f44fd82dc825b 0x4c636a836b0cb6)) (q (w 0x25ec456837f0bd9 0x32458e809d0b1e 0x1ac08b8719143a 0x4cc19288f88267) (w 0x2c7434c813105fa 0xdaa098c10b0192 0xc941948053163e 0xc5c098812d11f2))) (q (q (w 0xa4163809d003a 0x2c74425810b0d32 0x2c7446081810192 0x2c7401488df0192) (w 0xda436b40538192 0x13ec630816b0217 0x260c4ab8c8b079a 0xd44bd85d50bc2)) (q (w 0x330c1bd412d91be 0xf1c08785151bde 0x159434c84fb08fe 0x260c194850a8263) (w 0x338409889570bb6 0x30404e84b7025a 0xa446f80531182 0x255c53280c9163a))))) (q (q (q (q (w 0x14c0968ce10262 0x12dc06088c111be 0x32458e8029013a 0x4b633485c080a7) (w 0x4ce4f1880b1b5d 0xcc20adc6690976 0xa404e84b7144e 0x384455141878192)) (q (w 0x4b20adc66902b6 0x4b60ad894f00e2 0x234446b813317a9 0x61c00f8669025a) (w 0x324014809d0aca 0x4b62a3852300a6 0x312c00b824d02b5 0x15142a3812d0d5a))) (q (q (w 0x27425b80c10a46 0x4b60148053003e 0x4ce33d858f1b35 0x355c405858f0525) (w 0x274334801f025a 0x19a46d7802900a6 0xa404e8053003e 0x253c33d84f282b7)) (q (w 0x274334801f02b6 0x29d20adc02900a6 0x1f6c36b84bf0bea 0x202c17e818793c6) (w 0xe140d7c69d16ee 0x231c46888d70cf6 0x2740ad801f0cd2 0xa40968d5700a6)))) (q (q (q (w 0x2b245a288d0825b 0x71e33d815b808a 0x11e6f2804716d1 0x4b40238181038d) (w 0x14c3348029096e 0x15141414047813a 0x71e0978dbe825b 0x148c070849d15bd)) (q (w 0x13ec69d84f1021e 0x8f40e386ac847b 0x304194812d038f 0x19a406486990052) (w 0x604029809d008e 0x71e33481c6825b 0x4bc42281331069 0x23642c181d2825f))) (q (q (w 0x35c2099c3b1079a 0x4cc5a084070cb2 0x38c51d86fb0e7a 0x16402d806101c2) (w 0x1a740228d951012 0x235c12c88330cf6 0x12246ab812f119a 0x60409681c70a8a)) (q (w 0xa406082c706be 0x11c27d86690d32 0x16e029809d0192 0x341bb8c63082d) (w 0x18627d8013002e 0x1514302810b1b59 0x37940988061013b 0x11c02980290182))))))) (q (q (q (q (q (q (w 0x25a2014c05b0192 0x11e46a89710bbe 0x14e634801d19a9 0xf6a02dc65d09d1) (w 0x3292060c4630026 0x158409540c9891e 0x4ae2b381088217 0x105a096c1790211)) (q (w 0x318c1bb812f89f6 0x1032099c4fb0216 0x1bfc00985651b8e 0x13ec0858c630266) (w 0x10b409684f08267 0x42c01481330022 0x12450c412d89f6 0x2fb2099c3cf09f6))) (q (q (w 0x181436881c78c9e 0x4cc1e784fb0a8a 0x26541168af68267 0x1db450e87331576) (w 0x1f5414b81230ed2 0x63c0758349186e 0x1e9c43d87d70032 0x4cc20e87d10f3a)) (q (w 0x6040bf855301b6 0x360c244857f02f2 0x4096842f0a8a 0x3400cc4fb0052) (w 0x4b627d810b002e 0xdda099c0070211 0x132a0e9c10701fe 0x49a11ec9930a7e)))) (q (q (q (w 0x2e2457641278cc2 0x35450842498376 0x195433084e8849b 0xde41bd84e884df) (w 0xa4e37487a88507 0x241216ac6eb0f51 0x247216bc907003a 0x158c04f40038006)) (q (w 0xbee1548c82813f 0xc0620d84411bb9 0x39ba07ac29701e9 0x2ac442443298a5e) (w 0x10043238a348663 0x6440ca85ca869f 0x22bc34a83cd06bb 0xe9e00288ee86cb))) (q (q (w 0x4400580150525 0xfa600288c48527 0x6540c880111055 0x4400582d48323) (w 0x1bb43d44441802a 0x1116008800b002a 0xfb622c83b507d9 0x1a7222cc60b0b61)) (q (w 0x63c52d446b8bb2 0x63c57f450b832a 0xf0c2dc4195832a 0xd9445b43c38b76) (w 0xb0406a83328a2b 0x63c0c9821703e2 0x304a06ac8950442 0x150c12641f18692))))) (q (q (q (q (w 0x14fc29a842c8443 0xcce51b859a849b 0x132a2b1c6e70f5d 0x32b4719458f89ea) (w 0x16de2a184ca8b43 0x274a282c5050995 0x15844e945c18aca 0x74337898e8bd3)) (q (w 0x183600289dc8c17 0x144c74629924e 0x15a618985688cf3 0x117a0ffcad703fd) (w 0x90c580445f87a6 0x2baa11cc2150472 0xec01b4693839a 0x1a8e1cc892e806f))) (q (q (w 0x367a358c6010b55 0xaa411246a38d46 0x3ac21545258a4a 0x11b4275442b97b2) (w 0x1c463d46bf88d2 0x1a541e98a528d97 0x12ac29a84cc8dc3 0x1be63088d328dc7)) (q (w 0xaba37fc5871079 0x12bc664470d8626 0x1ca63858bd88e2b 0xcca399c4af099d) (w 0x22b425f82fd0c8e 0x1ce633b89e30fb6 0x1cf64178e671a19 0x12fc25e837f0efd)))) (q (q (q (w 0x158447347458cee 0x1d3614682048e93 0x13323afc3cd082d 0x14823b5c4af019e) (w 0x1d242b080bd0c9e 0xdba05ec4ab0dc6 0x2dc02e80710872 0x309c08b81430976)) (q (w 0x1c7c38387b90222 0x2b405e80d8816f 0x14d427a84cd1a92 0x182473840bd8962) (w 0x318c1e3800c86df 0x1b8e29a8ca48873 0x23ea3bec6e911c9 0x99c052477f800a))) (q (q (w 0x13ac4ce8cca814b 0x4da3c1c3b10e7e 0x4de14f86ef094e 0x70c1d88a3305c9) (w 0x23ba253c5bb0b72 0xa0a377c77f163a 0x40e35c810301fa 0x323a3bfc00701b1)) (q (w 0x1e5c54f478f815a 0x32624280c88f23 0x23b424f89991149 0x23a435388e30a06) (w 0x23bc3778b0b17ae 0xe9c5df4797963a 0x1a640828af88f33 0x1e761de83f28f37)))))) (q (q (q (q (q (w 0x1eb6315827f0c45 0x1e5a3b3c7670de1 0x15523cbc8f914c6 0xbec1b54555853a) (w 0x3bc0e580a285f7 0x72e31f864b15ca 0x26da3d6c7ad0c69 0x33f23dfc7f9159e)) (q (w 0x2e8c2c647c38916 0xe4c652458d84fe 0x12ac370875f089e 0x13dc4f986e28fd7) (w 0x12ac3f583f90eae 0x8f465244f789ea 0x1d2405d84cc8dc7 0x24dc3ea86e30a6a))) (q (q (w 0x161c37088c71c0a 0x94454085e30d2a 0x12ac27a84f711d6 0x117e34a845e89ef) (w 0x264c3abc6011a19 0x29623880a48fd7 0x11c6034805f0de9 0x1fe61de83b504b9)) (q (w 0x34323bec7970ef9 0x2e8c58a47978c06 0x200e37588f88ff7 0x5aa403c6bb0dde) (w 0x13dc40388e5051a 0xfe41d383cd1d02 0xfe635d86ef11f2 0x1ef42be854d1949)))) (q (q (q (w 0x16343fd87c30c6a 0x1ef61fc85ff112a 0x1fc23e1cdf307f1 0x2e6c1ce88c70bb2) (w 0x23e41fc85ff0b16 0x23ca3f8c6bb0dde 0x231c12a85d90b0e 0xe9c27d810a8ff7)) (q (w 0x371c07e87d4900f 0x103423684f10306 0x125444a8439194a 0x11b6315854509f6) (w 0x201c24a820719ee 0x9f414787f10f7a 0x17fc3fd8e290d6a 0x23e41d3889507f2))) (q (q (w 0x81e3e186bb0dde 0x19441d3810f1405 0x33dc2ff82550cba 0x9562ff82550cae) (w 0xe9c403854708d9 0x38a435a8cf70afa 0x163412a8b9b051e 0x9566f985ff112a)) (q (w 0x191c27483b10b71 0x59443943a7893a 0x9544d3820702f2 0x23e401488e30d02) (w 0x23e410786bb0dde 0x15fa103c6bb0dde 0xf5c6c540c98192 0xaac07f82e084ab))))) (q (q (q (q (w 0xf2c11f43f98d32 0x1b9c3be423f80ea 0x1df2103c20711f6 0x168a236c6ef0d36) (w 0x1c7c08b422d845a 0x168c0a3820e8b47 0x23ac4aa846d11f2 0x269c33d84f7040e)) (q (w 0x107c255841b0dc6 0x1dfa0a3c46d11f2 0x2eec29044f7801e 0x159465245a38996) (w 0x150406446e38ac2 0x23e4064c6e711f6 0x2f40a386e308da 0x51447d40bd8272))) (q (q (w 0x215425b86e70192 0x23e40a386e3017a 0x23c205ec4f508da 0x422064c2ed0476) (w 0x841c741458966 0x38c07486f48043 0x1a5c1e8850e828f 0x16b41228aa68477)) (q (w 0x994172438f8372 0x1b8e34b81e5031a 0x2eaa176c2ed183d 0x2fe05f82ed0186) (w 0xbcc17a8b75183d 0x161c34b80bf0cc6 0xe3c11240bf8546 0x2fc00a858703ca)))) (q (q (q (w 0x30c151864c8187 0x91416142ed8d2e 0x8921c7c1b90b5a 0x171c176838f173a) (w 0x1a5c00a80bf0186 0x2e6205fc2a30b0e 0x30e0dd8c931b76 0xe2c36a8e590b55)) (q (w 0x15437189d70bfe 0x1a5c11d81e7107a 0xbb62c38d8d0546 0xbb43d3801d0f91) (w 0x63c41742ed817e 0x1b8e37389448c9b 0x1bac49446ef8f5e 0x193632688c48deb))) (q (q (w 0x63431083d91079 0x36ec16189d703ca 0xbb400381bb1926 0xdda0c6c2a30b0e) (w 0x16bc01c8dbb0476 0xa8c2c381b9071e 0x2d4441e42ed817e 0xa8c2c3869703ce)) (q (w 0x1ebc5eb86e2871f 0x63405f838f0c43 0x30e15185870186 0x6365eb86e71181) (w 0x30e061838f8c9a 0x4a0c8c50b0321 0x198c25689930d62 0xf6402a82e505ea))))))))) (q (q (q (q (q (q (q (q (w 0x341c11282a30b86 0x30c0c885870f0a 0x1bba2e1c61b0d2e 0xdda326c1e70376) (w 0x1932377c5af15da 0x79c37785ff17ae 0x161c05f85c30b96 0x16ac34b80c30322)) (q (w 0x172c0f386ef1886 0x64405f85870b86 0x1bba2e1c6970186 0x17140f383790376) (w 0x64405f85870b8e 0x1012326c6970186 0xde42d586250a02 0x170c11d8c930732))) (q (q (w 0x1a5c06181910c9a 0x1882061c0bf0b0e 0x1bbc0dd81b90716 0x30c2558663017e) (w 0xe3c34b85870546 0x1a5c1eb850e8323 0xe8c30d800c8717 0x17fc310438f86ee)) (q (w 0xe3c2d785ab0376 0x794176822514ba 0x1a5c2e585c506ba 0xe2c0c880bf0546) (w 0xbfa0f2c5870186 0x16bc1d1800d14ba 0x1a5c17683790376 0xe2c0c880bf0546)))) (q (q (q (w 0x30c0f283d30b0e 0x63c0ca8d3e817f 0x7941e680bf0016 0x161c061838b0322) (w 0x30e2588a84817f 0x6ec00683a308b1 0x6e419582c28323 0x1bc5588824832b)) (q (w 0xbb60838b9283cb 0x15a217fc9930b55 0x744b8435d893e 0x14fc356438f92ca) (w 0xe643cb43d78a6a 0x31630780c488b3 0x17fc6868bb1105d 0x14d429f881a8a1f))) (q (q (w 0x14412f81e88ad3 0x171406f84730d2e 0x7a6334860a80a3 0x1e6a044c2350111) (w 0xc8453542358ace 0x2c629f80b08b87 0x27ca124c0d70491 0x19cc1f745cb8a02)) (q (w 0x12c625885e887df 0x1d7a2dbc5030b6d 0x1a6462d45e989f6 0x7961a881e48c17) (w 0x11aa307c5dd19f5 0x19cc0b6446b8cfa 0x18863398da882db 0x40a312c64f1555))))) (q (q (q (q (w 0x377c5b541038d2a 0x18621680608c9b 0x1cf2180c4490601 0x176c36546638bfe) (w 0x4de34681368d97 0x1d2a377c27718ad 0x1a2c432473d8d16 0x1d7e3358d948e97)) (q (w 0xe9a3bec6690089 0x1a6425343a78c7e 0x25642eb8984894f 0x26142e8897c8eff) (w 0x240c2eb890a8f2f 0x1ef60378e448f37 0xa4630982911715 0x10f23abc3950ead))) (q (q (w 0x10f631785c704ae 0x34ca317c5d91309 0x2382301c603050a 0x2a3a3e1c97d0bbe) (w 0x3c44e547d59496 0x7437386eb093e 0x1fee24284728fe3 0x201e6e085d71d1d)) (q (w 0x209646585e31231 0x20ae4ac85e311c1 0x7a41ac6e70efd 0xe54030483b851a) (w 0x21162f4845f089e 0x211e4b4801d12b9 0x1a402f8bf10df9 0x19c415946fd822e)))) (q (q (q (w 0x1bc16e4849852e 0x246c3f8891c90ab 0xc4c159485d924e 0x33460248658ce2) (w 0x6d41e0843c90df 0x161c34a85c50376 0xca21e0cd0d1a16 0x1bac4c1432981da)) (q (w 0x1716002896a887b 0x12241ed488f963a 0x106c2bf851709d2 0x2522244c6590c9e) (w 0x223c21e45178aca 0x89221ec17f1242 0x197e32f82a91b8a 0x12e42a48539100d))) (q (q (w 0x17fc6bd862d08ca 0x11965b4828d086e 0x1e7225cc00511c1 0xfb43cf837308e2) (w 0x14e631f84a10946 0x152624f89d91a21 0x1e764b980f30e09 0x19dc2a483eb0225)) (q (w 0x174c4be8af111f6 0x127c68887c70e42 0x272a1f5c95912ce 0xfac05c80cb0246) (w 0x261468887c70ede 0x25645eb8a631226 0x262c4b3849f1616 0x13e43ce897311c2)))))) (q (q (q (q (q (w 0x178470f40b9963a 0x1014223814c8197 0x4f458e897287d7 0x2c2c4ac40b98172) (w 0x298c4c240b98172 0x2b7205cc7050172 0xd3c20087bb0c92 0x1f6c4f0434f833e)) (q (w 0x150c6b4440193c6 0x1dbc51d899a888f 0x30ba382c8131012 0x1ebc65d89bd0376) (w 0x1e761cc8715118a 0x201e25685351a55 0x263c3f8881712cd 0x1b7c4d9488f8172))) (q (q (w 0x265c3ce84db11f6 0x1346728717133a 0x3cc344888f00b2 0x263c3f889670a02) (w 0x136e1d889730172 0x25043cb82990d39 0x1a242da83b109b6 0x25cc05c898f01e6)) (q (w 0x3cc1d585f08533 0xeae34e8809132e 0x2eca26dc3491119 0x14040798c2b00b2) (w 0x16d43cb87f112ce 0x2e44c786891282 0x201c6ac84048be3 0x140414c85f10732)))) (q (q (q (w 0x2e44c787f112ce 0x27a4102429992e6 0x23ec2f8c1b5192e 0x1a26462866b1282) (w 0x263a3cec0791b69 0x832447c0b90fe2 0x2f144fd4893836e 0x225e0ba884c912b)) (q (w 0x223c44dc84512e5 0x125441548a192ce 0x1adc2568d42914f 0xf941128d250552) (w 0x161c46286970f0a 0x349222cc75708b2 0x229c403850101a2 0x223c4b383990eae))) (q (q (w 0x17644c2882b0f86 0x17644c2889b11c2 0x34647087c31056 0x7ea22cc4591141) (w 0x154c02c88bf0e7e 0x186c02881c30812 0x3492028c6d90902 0x3cc02886d9900e)) (q (w 0x1ecc1cc8757032e 0x21144b9888f12ce 0x34447084591226 0x1d5c36c40518b0e) (w 0xf244b9888f12ce 0x2a9a028c051079a 0x128c12e44599692 0x97625d84bd0942))))) (q (q (q (q (w 0x14e236cc2a3149d 0x22c425d8a350862 0x1f8451d8a930f72 0x10c61c285830fb2) (w 0x12ec51a843b06e5 0x1ba448e443b870a 0xa5415e83230eaf 0x10ec1b987b10ffe)) (q (w 0x1a0c2c1867312da 0x1e441aa42958d56 0x1a0c2f08615076a 0x5b41c182948c2b) (w 0x17844b689330862 0x18542c1834f11de 0x306c2cd4295870a 0x22c454f864708aa))) (q (q (w 0x1d0c3ca8a35131a 0x14b429389e30fb6 0x45c5f487190e3a 0x24cc4b98a27123a) (w 0xe1433985e10b16 0x7b41a788ef00e2 0xe0c2978be88707 0xa521c1c071070a)) (q (w 0x178470b8755032e 0x2a7c1de85830ce6 0x1c440454295870a 0x1d1c03386ef0452) (w 0x2004013852b0832 0x10c43dc81a10976 0x115414a87e30fc2 0xe142f088b1153e)))) (q (q (q (w 0x298c4b5813900e2 0x12dc284893312da 0x9e0388ac507c2 0x9c033c17f1239) (w 0x9c48b8972804f 0x7b41a788ef0b16 0x9c1c18862804f 0x11543aa8372804f)) (q (w 0x22c454f86470396 0x278c3ed8795146a 0x2fa438c871d0a5a 0x1c41c285e1022e) (w 0x28d43238db68117 0x1c8462241cb8976 0x115423c87088453 0x28d44588a9f0942))) (q (q (w 0x1c6438e89e30f2a 0x1c41c2811717d2 0xa5609c896d1266 0xa5614a817d1085) (w 0x18fc23382b912e1 0x1eec4098907146a 0xa5443182290116 0x9e2f0896d004e)) (q (w 0x8a43dd87e30395 0x9c1c285e10ce6 0x22e1d084d2804f 0x32aa0e5c079197d) (w 0xb452d422980b2 0x2efa14ac65d125e 0x11b440143738052 0xef603c88928707))))))) (q (q (q (q (q (q (w 0x2394236837311f1 0x91c5c643738706 0x11b410788f8848f 0x16e02d8c3a841f) (w 0x5e46d980eb10e5 0x11b447c820f0d02 0x2f4476837311c6 0xdce23688f90f32)) (q (w 0x23e21c1c48f19f9 0x2efa218c46d0f32 0xe0c21880bd0cc6 0x2a042f188c7051a) (w 0x23e410788eb04a2 0x2f6103837308da 0x30aa103c0ef16c5 0x384c5d3420f80da))) (q (q (w 0x3cc409876f1012 0xdce216843884a3 0xc942c68b4b1905 0x17444b54383851a) (w 0x11b64d586d28863 0x11aa23ccab10179 0x1532284cacd1a82 0x1ed4218452b8a6e)) (q (w 0x8743278969008e 0x282c352847b1a06 0x10c634d88af064a 0x2b045fe80bd0a46) (w 0x35743348db30692 0x241c0bc888101d6 0x109c091454d8052 0x22040758431017a)))) (q (q (q (w 0x1504014890702f2 0x1d7a213c54d12b6 0x2e2c4a6443181d6 0x31a4333861f041e) (w 0x1b5c35989690c0a 0x2f41928a0b0d4a 0x35740c088430862 0x241c0bc888101d6)) (q (w 0x22bc020827f0052 0x109c2a6895b0a82 0x19942978bfc884f 0x153624a8bca8863) (w 0x66c13a8085046d 0x8de3ed85f9196e 0xaca13ac42716f9 0x174614b830913aa))) (q (q (w 0x185629b854518d1 0x2f21fac27507e9 0x9c4ad4325864a 0x1ebc06788a2804f) (w 0x9242f8820d0096 0x23140da8c9713d2 0x281c629463f800a 0xcc64628ab10662)) (q (w 0x32ec1ff83fb0e65 0x187403c80df0f5e 0x29141988d4d03b6 0x23143cb8b07051a) (w 0x1426a829887f7 0x17c42e586f887ff 0x170c42a8653051a 0xffc48988c50546))))) (q (q (q (q (w 0x1a221ffc005130a 0x24c1344665800a 0x282414681611692 0x1f1c30986dd0e6a) (w 0x22345b28b1310da 0x1bc16d80e101f6 0x135415184b50b86 0x25641dc877f118a)) (q (w 0x18fc4be858307fe 0x244a25ac005130a 0xee433284b50756 0x26141ff89590efe) (w 0x1a721d5c0050cfe 0x17c21ffc94107f6 0xcc225ac005118a 0x1ef22f8c1e103b6))) (q (q (w 0x12a2332c2a30b86 0x17c425a83fb1282 0x2314332891301e6 0x9443a544a9800a) (w 0x261433f83fb07fe 0xeac00280f30386 0xcc2128c63f0952 0x94448981d703ba)) (q (w 0x94600284a90756 0x7ec39f89971399 0x101a198c35f00e2 0x140440383ab9ab2) (w 0x6e4198895919ce 0x11640cb88e101a2 0x261402580570386 0xa8c5ef87af03ce)))) (q (q (q (w 0x15e4628ab1140e 0x1c840ba8aa91099 0x11ac7188813111a 0x79c4c280571282) (w 0x2f7c3d788e101a2 0x23145588a070546 0x223407d82d880af 0x18ec71840fb9226)) (q (w 0x15c07d80f181e2 0xa8c4628ab117be 0x365202bc0d11226 0x3c407d84151282) (w 0x38448982a30cfe 0x225a07dc91305b6 0x32620dcc8e100d6 0x23840cb81b90386))) (q (q (w 0x33c62941b981a2 0xb640dc82c085b3 0x22320dcc2a303c6 0xd4407d81b901e2) (w 0x15e48980d100ae 0x244c02b8bd7131d 0xb0401d8b3880af 0xa8c0838c2505b2)) (q (w 0x13d447b40f192e6 0x3c4170864d05b2 0x15c4b984ab0d32 0x365202bc9130546) (w 0x3c634087171cbe 0x15ec70440fb8222 0x1a744a083a5099e 0xfcc2b28cd88373)))))) (q (q (q (q (q (w 0x133c29a837f001a 0x1c427a8127099a 0x198432a8cbd12b2 0x19840e781b8824f) (w 0x2a4c09389730d02 0xa9c3d781b91022 0x49e34082d90cc2 0xeac4ac80711855)) (q (w 0x20244cb88a50762 0x13144b980f30826 0x1a0424e84ab0a26 0x6e42bd84ce8373) (w 0xb401d897d1282 0xb6409382c1082a 0x73e28088048373 0x18f431c8b590595))) (q (q (w 0x267451d880f0d3a 0x734365873f0e86 0x12346a143318d02 0xc6615f83190d2a) (w 0x265c26e86df01e1 0x30ac08a863b0e2e 0x261418c897301e6 0x73c4ac80710662)) (q (w 0x6e43d78d05095e 0x49c16081970d02 0xb64470805701a2 0x31d413588148373) (w 0x36944c941ff83fe 0x25cc44681290d2a 0x38407980eb0c6e 0x169c198898503fe)))) (q (q (q (w 0x13444ac837f0b52 0x10543d784af039e 0x49c1608197058e 0xb64470805701a2) (w 0x3cc4b941298372 0x341401d8c3d1856 0xb0434081291282 0x238402b80d1024e)) (q (w 0x2562094c1b905b2 0x49c09480711186 0xb64470805701a2 0x170400941278372) (w 0x60442641298962 0x3ea0e7c06b0373 0x7fe44680eb0692 0x7343a586dd01f5))) (q (q (w 0x3ec07589ca81f7 0x23841af8695130a 0x7fa07dc0d100ae 0x13d407d89d30ace) (w 0x12ac09380d100ae 0x1c840e7811481f7 0x1444be84131026 0x3cc4708299130a)) (q (w 0x14602b80fb12e6 0x27246e9834901e1 0x2384028895900e2 0x3ec4b980f301a2) (w 0x161c683405180ae 0xf3427d805a81f7 0x161c6e2405b8d2a 0x73e3f5856c824f))))) (q (q (q (q (w 0x73c25686b714f5 0x49c2c3889d044a 0x376423485870f0a 0x22e29f808a824f) (w 0x1ea20ffc29f0aa9 0x259a14cc76b1a92 0x1f9a14fc973111e 0x48a18cc2971346)) (q (w 0xcc614b886513be 0x215a1d5ca6312d5 0x1c321fdc17f0a5e 0x156a104c5f50412) (w 0x5c444043ff8d56 0x123648388631582 0x5e442f832910f9 0x74447866f02fe))) (q (q (w 0x2c2c35385031296 0x2c2c58e894c8653 0x67c39443298652 0xf2e1e584048953) (w 0x184225acd4f1605 0x34cc1de81cb0f3a 0x72e24a8029051a 0x314416d88950a49)) (q (w 0xac21dec06f0d32 0xac65e2833505de 0x330a177c2fb0ee5 0xef427d849509ca) (w 0xbee014800b02fe 0x330a19ac44d0c21 0x188c319444d879a 0x1542262c4950262)))) (q (q (q (w 0x13462b288a9098e 0x144e1e3856508e5 0x91419a82fb1ad5 0xac53342fb8052) (w 0xbec15881bb1062 0xa41778253048a 0x1134005817f0d32 0x6ee27d81cb092a)) (q (w 0xd341a88c830989 0x13ec226800b0376 0x12ac2e541bb892a 0x10941e384d084a7) (w 0xa1c1b742b18836 0xbee373829e85df 0xbea1b7c0290376 0x5e42b744c58052))) (q (q (w 0x107c1b780b18162 0x2d5a1b7c1bb0836 0x3429a84d30056 0x105a268c39b0a02) (w 0xd9c69645258792 0x11a40bc8b370c66 0x14940e58007092a 0x330c280839b09a2)) (q (w 0xdbc26284950a02 0x1fc445741bb8376 0x1fc443041cb9156 0x1b9c692436790c6) (w 0xb6a1cdc02906df 0x1e5a268c04b0092 0x2f46aa89a90732 0xa341288b8b03e6)))))))) (q (q (q (q (q (q (w 0x2f20f9c501092a 0x7cc02b80d11352 0xb1c1af86e71396 0x15e262839b0052) (w 0x90c31181df0e99 0x2e2c6998611042a 0x1f2a068c029051a 0x103403e800f154e)) (q (w 0x16fc579842883e7 0x90c12281f307a2 0x12b40bf8611042e 0x2a3c34b8d130a32) (w 0x109440380d10052 0x125428085350302 0xf144068c8283e7 0x1a5c0f98d3306d2))) (q (q (w 0x344c28d851902f2 0x85430841f38a6a 0x2a3c0f986230f5a 0x201c21284950052) (w 0x6ec1fa84c500ae 0xdac5e2862280af 0x16844f3860300de 0x164c09880d083e7)) (q (w 0x5fc5c5813103e6 0x1a64014828d0b26 0x74c1bc840481a3 0x10120e9c10701fe) (w 0x10e4009801706ee 0x13ec09881d30e92 0x60403e41f38d32 0x85e00884fb081a)))) (q (q (q (w 0x14542ec867d1b65 0xf1c216874901c2 0x7cc44888ab042e 0x13ec26a849501a2) (w 0x1d2421c40d18d32 0x1a6427d80ff167a 0x12c4278801283e7 0x85e34c84fb020e)) (q (w 0x85c01481f30ac5 0x9342b08d6a842f 0x936255810f085a 0x15c34c821701a2) (w 0xa458c40578376 0x198408389ea81a3 0x377210bc4fb18e2 0xd44641839b8c12))) (q (q (w 0x85c1a6c34d00de 0xd3210bc41b092a 0xaac07f82df0836 0x12542da8217083a) (w 0x2e0210bc0d10d32 0x12c49f434d8052 0x322459e866106ee 0xd341e689ed0bd2)) (q (w 0x13ec24a82ef00de 0x3fc20e404b81a2 0x34410b804b020e 0x12c05884c48097) (w 0x6ec02b841b083e 0x12c0148b048097 0x2c663b80bc80af 0x142068cbf30179))))) (q (q (q (q (w 0x1464b9829f04a2 0x108a0ddc005084d 0x144b442178056 0xd361d1800c84a3) (w 0x2f433a8aa5097d 0x19d45528a751212 0x1b5a1d1c909017a 0x148c0c343c58a8e)) (q (w 0x19cc08b8be90e32 0xf461c986ac830f 0x109e0cf8a1d055d 0x8ea1a8c3511751) (w 0x1ba405c423b8cba 0x74e0e989ec898b 0x184228ac1db1b39 0x9ec1024245848a))) (q (q (w 0x7fc164451983b6 0x7fe1638001059a 0x234a25ac4b50179 0x330a28dc8d1070a) (w 0x148c25e4525814e 0x15560798cd08aa3 0x30ba115c00d0455 0xde60580d7006e)) (q (w 0x1efa013c02712d1 0x7448e455b8a5e 0x4c11545639236 0xe462a783908457) (w 0x30420b3c1670229 0x3ac091854f933e 0x168619489188adf 0x76c13d84c10a31)))) (q (q (q (w 0x5bc42744c1842a 0x45c075806d02f6 0x21220b7c35f0222 0x1be20bdc1110eba) (w 0x2a3c524825b042a 0x131228cc495029a 0x1a9c27e894d003a 0x2c2c48c84f91296)) (q (w 0x1a4459d44c58652 0x16a62b086ac8b4f 0x1382191c3230179 0x157407b81811592) (w 0x23240d588d50772 0x298c46c8d2f1516 0x380432140f78652 0x3dc469835f04b2))) (q (q (w 0x6ae4c984ca81ef 0x16fe34884ab021d 0x5922e0cbdf0179 0x1b9c25c41658d02) (w 0x12e607b88df11aa 0xefc2b083d10bd1 0x12ac1eb8d2b1a26 0x39f42918d56877f)) (q (w 0x2b044708bfd017a 0xefc46986690862 0x5e443883491122 0x237c02588c90972) (w 0xefe0bf885301ee 0x3dc46f867b1b65 0x234c0d38cee87a3 0x232407583bf07a2)))))) (q (q (q (q (q (w 0x21c407b88df0096 0x16a4689443182f2 0xf4446983d70862 0x12c46480eb077e) (w 0x5e443880f711be 0x371c03e404b8972 0x15941e38cc3081a 0x12e427d804b0302)) (q (w 0x113c292404b892a 0x191c7368aba877f 0x278c409870b0c92 0x117c00f43d19016) (w 0x88405e43d796d2 0x23540028cf88443 0x3de58e80f71196 0x33c2218c48f1481))) (q (q (w 0x264c68644b981ee 0x2da41eb8d5f0bfe 0x35f407885dd0776 0x96441980eb0692) (w 0x12c46488d10302 0x1b9c47080290216 0x3dc46f84b91196 0xc6c6418dac8097)) (q (w 0x22442a286050dae 0x149c37e841884b3 0x214c103825d0a5a 0x5fc22988db119a) (w 0x204c405872113c6 0x19a446883d70d3a 0xcca18dc0291192 0x227c40582fd0fb6)))) (q (q (q (w 0xa5c6ba83d10a36 0x33dc05e88d70776 0x1ab435985371416 0xa446482590636) (w 0x234433d86eb1196 0x13d4469866909f6 0x235407b88df0096 0x237c37388e1000a)) (q (w 0xa9c05e404b81ee 0x6b60d680bc81ef 0x2f212cc2bd0179 0xb8c05e42a78582) (w 0xafe15f80bc857b 0x2f2160c3210179 0xb1405e42c38586 0x36615680d8858b))) (q (q (w 0x2f2067c0cf0179 0x6cc05e40d781ae 0xa8e15180bc8367 0x2f2152c2a50179) (w 0x6d405e42e3863a 0x6f615681bc836b 0x2f20e0c2ad0381 0xcac05e431b865a)) (q (w 0xc8655380bc863b 0x2f2195cb730179 0x2ae405e432d963e 0xeee4eb80bc8667) (w 0x2f21ebc86b0179 0x2e7c05e44b996a6 0x14965c380bc8a37 0x2f22d4cbf50179))))) (q (q (q (q (w 0x173405e45f198a2 0x180e40280bc8b9b 0x2f231bc9bd0179 0x312405e46399846) (w 0x18fe52380bc8c77 0x2f2321ca0b0179 0xab4497464d9a6e 0x19fe68180bc8ccb)) (q (w 0x2f20a5c14b0179 0x32ec05e46899426 0x37615680dc8d5b 0x380a35bc2ad1bf5) (w 0x143405e46df855a 0x1bbe50280bc8a1b 0x2f237cce330179 0x395c05e470996ce))) (q (q (w 0x1ca657880bc8e23 0x7e2399ca970179 0x324c05e41f9855a 0x1ce03980bc8e6b) (w 0x14f221ac4350179 0x170c05e453d855a 0x87e156821e8b87 0x2f2092c1250179)) (q (w 0xb4c05e421d843a 0x92612480bc85a7 0x2f2056c2ad0159 0x1c5405e474b8ed6) (w 0x1d3650380bc8e2b 0x2f23aec2ad0f1d 0x64405e41e583ca 0x6560ca80bc8323)))) (q (q (q (w 0x2f227bc2ad09ed 0x2fc05e4415882a 0xf061e080bc817f 0x2f236cc6d90179) (w 0xab414a445988b2 0xa6614c80bc852b 0x2f2028c0510179 0xe0c05e42d985b2)) (q (w 0x1a8e15686a28707 0xe8a07dc0fb0179 0xdc05e43a3855a 0x2f615684c0806f) (w 0x2592156c3f512e1 0x66415742b7856e 0xb3c37989628983 0x6645378343052e))) (q (q (w 0x15bc4404199833a 0x25cc432886302e2 0x376c19486a103f2 0x1a820cec1ed052e) (w 0x251c4b9896903f2 0x22040b8886310ca 0x1b2c39f899d18be 0x7b414b868b0652)) (w 0x674531896b039a 0x33b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,7896071221203576725568),(2,2072663),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,9335020885730789572740),(14,16979255381),(15,1026930677478531177),(16,11953868503918762827785),(19,8412679184485817327657),(20,16980123831),(26,1139536614571647144),(27,990910679572586548),(31,139103590588585),(32,1139531664957227170),(33,108203214755541699262603271),(34,545000433883349000),(35,9150611998933997396054),(37,1376296),(40,9298122889581065871412),(41,9335034403677772824780),(43,106115153993800),(45,1071983719807115465),(48,981902930092851401),(49,1040435979809603719),(50,126034243265919892595023877),(51,117658280968256),(55,869299743725289634),(57,9335165016312028405812),(68,1207024624592855044),(69,972894631258914949),(71,130302598054029),(74,389300641935207681905832873525591345864708),(78,16980222145),(79,1139531112919277652),(80,972891332456005768),(81,10367601624420723245078),(82,131402243891334),(83,119860794826885),(86,702644564997996597),(88,959372835784204340),(91,1062187616245388292750414520349),(92,16913473660),(94,8523422688883470835765),(95,127008962437172),(96,8486484173537817460935),(97,9335160511064878801074),(98,1139531665762689197),(99,1062963875161890992),(100,105016045478050),(101,89464237222577361335427080),(103,117107988783156),(104,9335178503470135394356),(105,8449599696438547423365),(106,1135024216971960372),(107,117107988668468),(108,702643465285042229),(110,116558702747701),(111,130857387475110),(114,564567459035597412695129890952),(115,107598678045244540498288645),(120,10367615162158445682710),(122,4280036472357084651573),(123,12013690932),(124,32988905897992),(125,127008962355252),(128,1139541012214743126),(129,69823657410009289765150852),(133,139102919524567),(135,1108003719927685321),(144,1139536614571745481),(145,170427993727007),(146,139099160182836),(147,571997517012227921815161610304),(148,9076770979996205940871),(149,8228216230860037439622),(150,9335020888480307290305),(151,118210990489796),(152,968387732828512418),(153,819742003734659205),(154,391851654179627039),(155,36876517584271886373928979),(158,463918595274367017),(159,1391645272152686604),(162,7933050311282644934790),(163,1787965338030366724),(164,4807448595150206818313201607319620),(165,139103590129716),(166,68916741666351189388239046),(173,60452489735325099859279976),(174,391847256132935688),(177,89620802142363),(178,544999333566013471),(179,10331131554359178592278),(181,9335020891778640822448),(182,107598382910852910686052425),(183,1261114003435216924),(189,562982942461566998),(194,51177630859696522518938014279056539652),(195,76471494534826902380118024),(196,139102651064468),(197,8194856082979735404887902930714630),(198,12282257533),(200,76473007717344430653481012),(202,9335083923479846879284),(204,6287839163020258618901046197796901),(206,762646327728140965562447994921),(209,846786653983331404975054176263),(211,139102516781257),(212,10773348923201055662084),(213,69219120722233432773116110),(214,95119098552372),(215,42041297796427924946929879755795234869),(217,92919806599220),(218,125905424130100),(220,138551418126352),(221,139102583791737),(222,774711505958502453),(223,1026915284316102788),(224,1026915284114505781),(227,1130522268155822230),(229,117661972586617),(231,69823915673432424395046976),(233,4685771473528018525867083314774148),(234,402911604467305548626650698080924291088388),(242,8449478085502699847732),(244,136347294294101),(245,1035923583082487942),(247,391848905400557590),(248,1396180759362289695),(249,7933018796532291616915),(250,76472970778817538450620616),(255,6287839163020111044943508718927876),(259,153936527286279),(260,4807240596137916488540355744268317),(263,36574359997418664267792401),(264,11363649248705133223965),(265,1769972931565568044),(267,7637681711578803675270),(268,105015575683230),(269,47833453682696),(270,139102986395700),(271,76473007681314534593249333),(272,118211795460148),(273,10920940906132697063460),(274,102266259734690),(275,116561185243166),(276,28253954070),(277,981900731069595794),(278,881448370804924729786653712429),(279,1117015316825890936),(282,118211795673247),(283,69288544868722721246115820953237954577),(284,15436456101),(285,1040447525889695879),(286,69219046926248289211367629),(287,69218862422775455957721223),(290,1135037413527748797),(291,130302598029444),(292,125908376657972),(293,8486529200182671515712),(294,9076766475296664264867),(296,139103523487844),(297,118211795853513),(298,8523368657784918950023),(300,103366039732276),(302,841834289473951532704093249542),(311,999917878962077875),(312,1076474122878681250),(314,117660697174102),(316,16980295843),(321,609133602681357510002217107588),(324,113950593542029196153757737),(328,110513871790191),(329,12886237309),(330,567040921078029975301299183669),(332,544758907139085347815174963252),(335,138552828133500),(336,9335115476717939228741),(337,12282388532),(338,12550823988),(339,97867541938228),(342,16644751446),(343,169328817643556),(344,9298267016869340323996),(346,11400551742402673942569),(347,116556286443604),(348,16711876791),(349,972891882211803271),(350,1107989974219931700),(351,103366039601204),(352,106115557072948),(353,846774597487591476),(354,103365100077108),(356,1396149973036613654),(360,100066162040855),(361,1139531663682060340),(362,864771401797632121),(363,1139528367697477686),(364,9298118361792853803060),(365,104465886920854),(369,139100906020916),(371,1279072875667939357),(372,1139531663682060445),(373,1139540462862409921),(374,1040449723704950919),(375,112713432309933),(376,74356280566225577106915463),(379,136349978918928),(380,2056441),(381,138552828133497),(383,8707894651365021622478),(384,1035940627458949294),(387,1026935627428962436),(390,11806208975237974171677),(395,7181353014),(396,3800484176835083935785),(397,139100905775156),(398,139100905906228),(400,103366375276596),(401,106115556941876),(402,139101174472756),(403,545000433077624840),(404,16711688264),(405,103363288014900),(406,139100100599860),(407,391858251249270815),(408,562980193548099613),(409,97868145918004),(410,1135037413527888044),(413,531460493849042975),(422,1031444175261311109),(423,454910296507981865),(424,1040437629077045423),(425,76473265994265715688210594),(426,108203214782563847118823494),(427,860288145685758111),(428,8523220018653901873302),(430,4612077878327770497053),(434,127007083225174),(435,963886878959804444),(438,80273342496835),(439,1135026966690889849),(440,17614360255194815450199064448174727207),(441,8043748803320638677191),(442,125359158239381),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(449,1139516820476411956),(453,1040455773166428295),(455,1139547059529613432),(456,9335092945522240274589),(459,7969916788280344584325),(461,69520909401230075711832237),(465,59157542396255108832378981830990676021),(467,7261711771709979369254528056352851),(468,954875284611965060),(469,136903559790678),(470,1026937276696404100),(471,1026937276964839556),(477,1139514621251829812),(478,623986766683903410619867693206),(479,8523368657784315363461),(480,589330793846625478553500041268),(481,59489565169092874325779411905010057288),(482,139104060145821),(485,7969930302377963323527),(488,13909367504665758572597),(491,9076662876008936013876),(492,963883583378350214),(493,1035941177416278150),(494,1026930677142986857),(495,1035945575865442438),(497,7261394823392441142174833466449958),(498,1108012517094449353),(499,139103590645956),(500,10939760727),(501,68916926151808524284928198),(502,7261914762440218286556985017573444),(503,13134563722822712729673),(506,14362288214),(508,118209782268051),(509,7121262936309786910774),(511,4612172453919945277469),(512,15385052987366054633508),(513,15839125671),(517,69521204585161854402232454),(520,139103590383803),(521,1693419987123232809),(522,1031441424602669108),(523,118760746303684),(524,15053020595190753755202),(526,923326993851793540),(528,3726634162791054237737),(529,932334193106534532),(531,1878056573977665577),(532,986377388634980484),(533,544965795038658591),(534,119860593524899),(536,139103120851149),(537,3969701444668359264244805556172129060753260593),(538,9335043388884110295092),(539,1035953272043544681),(540,8043748802220925706402),(541,6896289168210393001981410084438020),(542,139103657238630),(543,126035128835749417312296977),(544,12886237305),(545,7969961830873688367239),(546,105564056035449),(547,972894630990553221),(550,8523368657784785150085),(551,127008291610825),(555,1643850149081956356),(556,7121267466852214210612),(557,18791079953),(558,65894058146376852752597022),(559,127008962699471),(560,130568047225458517709733902),(562,76473044552275886439604329),(563,1693419988264484949),(565,1693419988130258985),(566,76473782525626025237815458),(567,126456790040604),(568,1787969188669833225),(572,869298643609600052),(573,139103456428220),(574,32039854998555396720312336),(577,7674750854405274304647),(580,75868581683011965159137485),(582,7896075758337100521500),(595,487320242947858609722049228362674099511394),(596,15975425358916412153897),(600,1108005919353659527),(602,65289927318511755197464628),(604,74960337616120477553459252),(605,186923151433796),(608,1387141674136084521),(609,7932955736241568268311),(610,2039880),(611,1108007568553976006),(616,104465886683271),(619,16980418723),(620,16711868599),(621,1134993975837974583),(623,102770058384061024948420661),(624,423386198426435592),(625,74357645706351824906617007),(629,999917878962077846),(632,118211393167510),(633,4464643554372395540521),(635,85771907293237),(636,2040021),(639,16711868617),(642,9187469457737461080260),(644,36574286151872483321782303),(645,125908377215139),(646,76473819180403598176731188),(647,9335092958719869878472),(648,126035128804232467466305562),(649,8781618567368733696142),(650,1108012517094187177),(651,120960776331471),(652,76170813164935020925255881),(653,1107986125392363572),(654,139102651064453),(655,292182261315754679271159971862),(658,124807187562548),(661,16980418779),(665,15975497418159247663142),(668,32704756601788517444756623521200286780203114971140),(670,7084410015748688412725),(676,35062649189963331959029782),(678,69521204585161854402699433),(679,170978957402134),(680,1531345377126162514),(682,117658347823127),(685,309520071880230207900501745693),(689,1139528367697559616),(692,1117014217918627960),(693,614083549412826601206813065336),(694,981897982156210240),(696,11437512786193771044895),(700,1139536614974521517),(706,118210990170247),(708,15436906723),(710,1139536612759576738),(711,990910129817403588),(712,8377402724799867251619418779992086),(713,12953395363),(719,139102583947348),(720,136902620020800),(721,340319257460493890709275695937201821098118),(722,139102919516314),(723,1121516718235771078),(724,74961333785319406343454750),(731,1121513419298078877),(735,1121514519011123401),(736,103366039478324),(737,869292596228595764),(738,139103657705574),(740,13208364209366676987945),(741,117112082899145),(742,8412688192242478899252),(744,35061247124807245332086813),(756,127008023060676),(757,15839076497),(758,11364333886019655467061),(759,545000430997250089),(760,968378385771446324),(761,954875284611965077),(765,32947139744644019507281964),(766,1639378441399271468),(769,7969952817075350298676),(773,7932955736241568268447),(774,136347495620673),(775,99136381775375726545518600),(776,1135037413527748780),(778,1139532216122589270),(779,33551491928950896100589612),(780,274854729019115366590001463342),(784,107598235323386772274618404),(785,131407076245678),(786,9335183031808640229538),(788,136352327729239),(791,9298194909241751183401),(795,7969952822025367101492),(796,1139542110049198132),(797,9335165015761937039412),(799,139104999415860),(800,423386197755600918),(801,1139548159443738676),(806,1031422181739896884),(815,8449433042908752453794),(817,76473081517828225705246889),(818,8449559153043764707381),(828,136347764326487),(831,139102986281012),(836,139102516387892),(839,391859900516835359),(841,93696104915636158239940630),(849,567041827846181647173513412661),(850,139103590645948),(852,11363577191111229612061),(854,7859209280796557885492),(855,8523395679381877997718),(856,125909249663172),(859,900819991636017205),(860,69823657410009289765077124),(862,13134545706772720951337),(863,1076479072627450006),(866,16913006713),(869,10920936402533539455012),(876,968374536339898420),(879,864795044049289269),(880,1040450275608510671),(881,1116972980930379901),(887,103364630306868),(888,170427993604127),(890,138551351017593),(891,1139532214645030940),(892,1031427681043161140),(893,1823994134176776196),(894,1842126184121909303),(895,1040457421293019302),(896,15680038727219794739205),(897,1139532215585603648),(898,933442456770242035414397665302),(899,3514653),(900,1139531664957014068),(901,3547445),(902,1387177408263913501),(904,9113723013288842002484),(905,3481873),(906,972894630654926900),(909,3449113),(911,3514649),(912,3547417),(913,16710942774),(914,3416349),(915,4683326650489069047411050351887272877389692945),(916,9187509989583680249908),(917,3547421),(918,3383583),(920,1040457422433992870),(921,8449563658843757813812),(922,1031448572971753524),(923,10810269458237556883522),(924,1032518465439133596885661024309),(925,14610298719827592028177),(926,31133566480221296723927081),(929,3481897),(930,102770059001129490444861493),(931,3547433),(932,1108005919353659542),(933,990910679572701236),(934,117110606028852),(935,1819512527466643500),(936,1842030525603495980),(937,8449626720235536687237),(938,107598235323386772274356229),(939,117660630098006),(940,10331293680095862267926),(942,4624924244112600568734388795244597),(943,545000433077624854),(946,1693419987324559413),(947,163281168023583),(951,3547447),(952,1396151622304178198),(956,1387175209710575669),(958,545000433077886984),(959,9298194951023394496617),(960,139103590383780),(961,735403486688466248008510922790),(963,9224480048822248685746),(966,1139531116745236680),(970,3481929),(971,9298194966416557285481),(973,8486403093895547002934),(975,14610298737421724516418),(976,981897982156128310),(977,1026900988382969956),(978,900800198816596040),(979,954843394345042004),(980,864771401797632064),(981,8523395679932775022793),(982,1062975969856962753),(983,1134987379439861884),(985,1040457422299799716),(988,3514709),(992,1139536614974398665),(994,3514711),(996,963850593599782998),(998,139103590449316),(999,13872496543860580065321),(1000,819735405523927094),(1001,1035908187637710950),(1002,1135037963283595461),(1003,657604719426961424),(1005,3416421),(1006,2535603289261842429467073706270749),(1007,3481957),(1010,31133566412661804285370376),(1012,3449191),(1013,8523427206229543993549),(1016,8120885333),(1017,32702415028987521927355516847590045967915260461060),(1018,269902968788186869195566759980),(1020,262474421489152474352848510994),(1021,1071978770998018190),(1022,9335011878529454473350),(1023,124826092412252981700476978),(1027,125908779966665),(1035,125908377215112),(1036,3416445),(1037,1117012568181407864),(1038,27917885457),(1040,15237560108917197619262),(1041,4612208482718910226454),(1042,7379562412979373547584),(1047,139103724937380),(1050,1135033563357323369),(1053,8412616123651780976745),(1054,1040455772025577638),(1058,127008962699465),(1059,1139536064413335652),(1060,1387177408733831221),(1064,129756332417199),(1066,74356059173768746019111074),(1068,105557411479580),(1069,1697907642758242340),(1070,1117010369560707136),(1074,1387177408264028189),(1078,272378244514564324466885181462),(1079,990910679572783251),(1084,129756265054383),(1085,711649014467035166),(1092,8523265057398753345686),(1095,138546787311701),(1108,120960709157065),(1110,1878047778421571637),(1112,12101519022650443767849),(1114,1139547610292060360),(1139,9076798003793396162710),(1147,9076770979996205637767),(1151,131407076245681),(1176,8412616104406569263134),(1178,8412616117600708796470),(1180,8412670170691841892436),(1184,138553766912117),(1186,1116972980930379896),(1188,122060556402895),(1212,130855843930257),(1216,15385039467770274086965),(1220,122609909473438),(1225,1031444175731146949),(1226,1387155418501275701),(1227,3383639),(1230,3383607),(1232,163281503690788),(1244,3383679),(1245,7969952822025367224453),(1247,11363577191111095369757),(1249,544968543952085014),(1251,139104798736604),(1253,138546787123230),(1255,136350113136704),(1256,136347495432222),(1257,9076798002144061571207),(1262,138555109081153),(1263,2548021),(1265,3416405),(1266,139103590695108),(1268,869296994543542434),(1272,116011228913830),(1274,139102651064516),(1277,106115489980583),(1279,262470492037476332793191841836),(1280,16711876823),(1287,3088693),(1294,3416373),(1295,139102986543292),(1296,139101979771037),(1298,12581062299975925776413),(1300,1139547607807819828),(1301,2924885),(1306,1531279404348096585),(1309,3383655),(1310,139104194699472),(1312,1139532766012637389),(1318,139102180974761),(1320,106114214838408),(1322,545000433078018070),(1323,1396151622304153638),(1328,136905708183753),(1329,2040039),(1332,12581147876616525348872),(1334,1117002668415320073),(1335,11437512784544503603238),(1336,1396151622304178214),(1345,1531287651624853572),(1347,8412616123095850721344),(1349,16711868629),(1351,1135037963283595468),(1352,4353854987594887249928),(1353,3514697),(1358,1135037963283333292),(1360,153934379532305),(1362,8412616117598292582454),(1364,18790817809),(1374,531454996156506134),(1375,64874877460511),(1376,3691421727),(1382,11437445230550092947487),(1388,47834460635191),(1391,522468140014780438),(1392,4280059003001081348104),(1402,8523260544995784310824),(1404,1108007568553975958),(1405,12952256540),(1409,972895731307806868),(1410,138551887863880),(1411,9298185943824139755625),(1412,10920940906132697063462),(1413,2040009),(1418,9335083936125573103778),(1420,16912769145),(1421,954848893044170884),(1422,2040023),(1428,2150128559605231334346751075393563),(1429,968384434092408968),(1431,136352394838044),(1433,105565935476894),(1437,1108005919353659590),(1438,972895730301067411),(1439,9150553435095270719608),(1442,109960826789897),(1443,1531292598621872157),(1447,102767107283366575700852800),(1450,9150454324015550668885),(1451,118760746287240),(1453,108205022599515166275854434),(1454,31435797935126602009722888),(1456,10478165015064549253149),(1467,36574359943365023043649589),(1468,138552693170293),(1469,139105000005820),(1471,138552693170260),(1473,138550679904310),(1474,1108012517093875847),(1477,15973556400),(1479,47189744013587044282383003897085272081),(1480,986407080079966358),(1483,136352327770232),(1486,1108016912255041711),(1488,15973605552),(1489,1139516821281816738),(1490,138551350992960),(1494,139101979844796),(1497,118760746303624),(1500,116558702747783),(1502,1139529467276443796),(1510,954875284611965093),(1511,1130533264211607716),(1514,1531279404817883209),(1515,2039991),(1516,1387175209375014948),(1520,121509256437845),(1523,154487558414404),(1524,50583239688200),(1531,299617157098853683939135242248),(1533,18790735891),(1534,4280059002999739441183),(1544,153936527171606),(1546,18791604246),(1554,9298127387684947132540),(1558,107598678076773038438522948),(1561,37480722217145821701881900),(1562,564566552341255224669725327508),(1564,8412697195593711812805),(1568,12101532530700077023273),(1569,108312969494662),(1573,1026940575633997924),(1578,10367538570177045381128),(1580,139104060407869),(1584,71637267500358471861739718),(1589,869298094457880751),(1591,614085362838499057492575682680),(1592,7969961829224622252167),(1596,1261144248528338985),(1599,74357461301979076927676551),(1600,30239120154632),(1601,106115355779234),(1604,8523368657784785150088),(1606,9150296695275451105288),(1608,136354877857879),(1615,609133602681357536392912289938),(1620,279253416017051656),(1624,120960776274015),(1628,108202698242201285109932073),(1632,74357461319984127709347974),(1634,139103590695076),(1638,2941209),(1642,981901280825409620),(1643,11437512786193771020319),(1645,1067478469435760772),(1647,12101960372664677203976),(1648,1139547059999326328),(1650,153937466810376),(1653,1035950524204638342),(1659,139105000005852),(1664,4990042280206309504225034221305990),(1670,129757876101316),(1671,9076770979996407218326),(1673,122060556378313),(1676,37480722203628425615786021),(1677,465525886210949823445525536671426889138180),(1679,139104932896988),(1680,139104060407987),(1683,4280068014048962846742),(1687,16711852215),(1688,139104060350652),(1689,15839338672),(1698,139103590645924),(1700,990910679573217413),(1701,50583239688214),(1706,72241804197143180798927044),(1711,5131974576753941799110387325239336),(1716,8117540287063193264261),(1717,122060556394697),(1718,1387212596864000050),(1721,76473671809139382561579140),(1722,1693419988264484917),(1724,1139541011276013700),(1726,153936527015953),(1728,1860038328989499447),(1729,1139528917520589001),(1731,972891332455989384),(1738,545000433883349014),(1740,31133566520765789206003734),(1742,1108012517094187174),(1743,8449581680390569533588),(1744,136353804632183),(1750,16980222128),(1752,1031442526463664276),(1753,545000433077886998),(1757,8449626715836416032917),(1758,901327947572963502295234478148),(1760,1035947774888738918),(1763,999917878961578119),(1766,262472003526792244406432153644),(1767,1387172460931538997),(1768,1022438075987951764),(1770,8486529194685113376822),(1776,130855843766437),(1781,1139536613766340777),(1785,139103590490288),(1787,96768366002309),(1788,900806791724982325),(1791,4503229787095005882048728666259588),(1792,5839167519),(1798,188022327492639),(1803,107598678058758090038738980),(1806,135805055565988),(1810,3800308532600386011144),(1811,122060556402769),(1812,102266461036706),(1822,20736819208),(1831,32988905898006),(1832,9150337241971252297848),(1840,74356280534697629862477956),(1841,37783211890433312575111176),(1845,136349978959992),(1848,129756131041456),(1853,136350113136656),(1854,1139536613296578722),(1860,136352394838046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c0b68a2b17a9 0x7e636986d50bea 0x15be0bc8ac11101 0x26743a181990d95) (w 0x7340ce875b0ec2 0x25ac345893312da 0x116c421419994c6 0x1d8c38f894d02ea)) (q (w 0x1d6c4ce81231102 0x70417e8b7a833b 0x1640cb823901f2 0x70610582051bee) (w 0x2e8c33a81010805 0x29bc19b836b1ada 0x210c22d8717133a 0x25cc0e081c302ea))) (q (q (w 0x1a2c457819d10ca 0x193c14b8a6312d6 0x25340cc88d5051a 0x155455e410190c6) (w 0x25ac34581011102 0x4e40b7410194c6 0x2204091876d0e3e 0xca41f0810102e2)) (q (w 0x3422e41018d42 0x7444041398026 0x744b5416f90fe 0x13ec6444171856e) (w 0x13d425581aa82eb 0x6762b285688333 0xe4c28286e7124d 0x6ae2558d831252)))) (q (q (q (w 0x34bc1f08057131d 0x25120e0c6e70052 0x12ac63881c11a92 0x7ca0e0cd2f09f6) (w 0x7060e0801504a6 0x6ac28286eb13b9 0x540f98d830726 0x6aa22ec1c10956)) (q (w 0x14144ee81c10dd6 0x12ac6c183930356 0x125c0c141ab8382 0x111c00685610afe) (w 0x1a6408784fb046a 0x7060d581c10956 0x1ebc4fa824d06ed 0x70458e89450dce))) (q (q (w 0x13ec2558c710d32 0x2b20d5c1ab08ba 0x168c00b41c19a92 0x36427884eb002a) (w 0x13ec3278d49015a 0x13ba056c2530956 0x4a4084874906e6 0x148211ac4fb021e)) (q (w 0x13c40b1842d0ac2 0x8d4327810906ee 0x13c45c8801282c7 0x344a126c3cf09f6) (w 0x58c126c24d09ce 0x13ec11a8d490996 0x58e12981ab0956 0x5c2b080ad11cd))))) (q (q (q (q (w 0x3c3a580bb09e2 0x344a056c25309f6 0x2b605681630ace 0xb520b1c2530499) (w 0x1a440b1894502fe 0x2b406684fb1ad2 0x58c0b9823482c7 0x6ac25580ad019a)) (q (w 0x12ac27d84cd04a6 0x1c7c60a8bb2815b 0x1b9c44681230eda 0xcc44c740cd9706) (w 0x33448888691116 0x60c1468d32819b 0x2ecc03d82bf048a 0x38407e80cd04de))) (q (q (w 0x150c21c85bf0aca 0x13c405d8db109f6 0x540f98535002e 0x180c05685410a7e) (w 0x16fc07080fd019a 0x150c00a81f30872 0x14d400b84f109f6 0x33605685410a7e)) (q (w 0x13242038dc7042d 0x4240248bb281fb 0x13ec1e384f1019a 0x58e255810f0d32) (w 0x12ac07e89bb0845 0x150458c40fd878e 0x15940b1858501fa 0x13ec05680cd092a)))) (q (q (q (w 0x58c2c280fd1182 0x125406680ad09f6 0x15a2066c565163a 0x14fc58e80cd06de) (w 0x2b605685410a6a 0x10e2066c4bb10fd 0x32e207ec5370a8a 0x58e51d82cb0c92)) (q (w 0x6ae40988090ede 0x8d210bc325057d 0x8d632a866101ee 0x34c428e8d7913e9) (w 0x74447424d815a 0x1c642cb88ac84a7 0x19a40888d951c9e 0x2ec5de86c48597))) (q (q (w 0x274c57c889d0506 0x249c34a84f50956 0x1474362433194c6 0xcc653189270662) (w 0xdfc1b7c9f51749 0x1f3c4088a9307e6 0x2464465882500e2 0x298c493867b015a)) (q (w 0x13d407084ef0762 0x249a1b9c6950956 0x24a21b7ca6306de 0x5f4373853d1a62) (w 0xaac41c82e51666 0x336c1f9837900da 0x2a4c1b7837f0742 0x247c2ee8d751022)))))) (q (q (q (q (q (w 0xec41b981df024e 0x3ac277825511fa 0x246434a889d01c2 0x15b42b38877015a) (w 0x12ac27a86e10ac2 0x49e53189270cf6 0x298c493867b0ebd 0x73c48f4127824e)) (q (w 0x73e53189270bba 0x2b448c8561024e 0x49e25584f50dc2 0x264c0708a55123d) (w 0x49c14c84cb04aa 0x15b433d853f039e 0x12ac27a86e10ac2 0x298c49380ad1232))) (q (q (w 0x33dc49441278662 0xb941ad86e705ea 0x1cc428a84e50cbe 0x249c34a889d0b0e) (w 0x2bd447e856714c6 0x130c16541cf83da 0x1b5c69082fd0a7a 0x1b1452683910c0a)) (q (w 0x19ec44e81cf123e 0x2b0457a88fd091e 0x21dc2b285610ada 0x249c093891b0ace) (w 0x1b120e7c1ed14c6 0x298c49381cf0a8a 0x73e2b285610ada 0x298c49385451749)))) (q (q (q (w 0x9562b285610ada 0x24a46d6827d05a5 0x73c12a86e7113a 0x15842b68a63124e) (w 0xa0431841cf8aca 0x1b9416986050c26 0x124416681230c8a 0x1c0c41c876f1372)) (q (w 0x24a455088131012 0x227437380f10d3a 0x9561a480eb0cf6 0x177c4128845123d) (w 0xa664658a63124e 0x2cf40e9823b0f51 0x22741e684fb089a 0x9ac6d689288477))) (q (q (w 0x20f40e18bf70dce 0xaae53189270cf6 0x30440cb80e903a9 0xdfc1c386010b66) (w 0xec430783f3123e 0xe2c3d480b50556 0x1d1c39085b5122a 0x1a744088a931026)) (q (w 0x8ec48c80710cf6 0xa6412a88fd091e 0x159c43b85610ada 0x246c33485530aca) (w 0x232c5318927024e 0x1c0c36840b5839e 0x1b9c2cd89290bea 0x16042c3891f150e))))) (q (q (q (q (w 0x1a7440587db0cae 0x298c49386690cf6 0x3a407181d48597 0x18042d98c11032e) (w 0x183c1f9891f06fe 0xaac05a83b10036 0x1d1c39085b5122a 0x1a744088a931026)) (q (w 0xb2c48c80710cf6 0x95447e848f0476 0x159c43b85610ada 0x298c49386690aa6) (w 0x15940e788cb0532 0x15b205ac1271236 0x28644e84390142 0x6ae0e6868b0355))) (q (q (w 0xb3c32585511ad5 0x21dc2b384eb01c2 0x19a427d81cd0de2 0x202c4f188130ede) (w 0x1764056891b08ce 0x159c6b541cf8d16 0x3ac32388770aa2 0x73c1d887051972)) (q (w 0x202c40489e31476 0x2b448d866908ce 0x73e2ec81cd0d16 0x137a11dc36710d1) (w 0x95633b8a1d13c6 0x103a14cc3950d61 0xf144b940a7814e 0xbf4184830b10c6)))) (q (q (q (w 0xb2e18083ae8557 0x25c2166c00507e9 0xc0616682f5800a 0x18ca198c399082d) (w 0x6f400b820108d2 0x367c016824301b2 0x19443298e1d0b56 0x14fc40384950732)) (q (w 0xac03e435b902e 0x153414a81811b3e 0xde21b3c8170732 0x1ecc1f2802d002e) (w 0x1b121b7c50b0b0e 0x15041ad836f06ce 0xcc440b88070a7e 0xac14a8d9e86b7))) (q (q (w 0xd6a14ac39900f2 0x8045c5435b815a 0xa542348de1037a 0xe6420583df07fa) (w 0x15a2100c0ad0662 0xd6c19882010792 0x263c1b38b968403 0xe6410087b30f9a)) (q (w 0x80658580ad06b6 0x13dc3518075102d 0x362100c201000e 0x134c32e84af0ea6) (w 0x8061cc82010996 0xa6403a8d870025 0x1974256866506f6 0x142c26580d310de))))))) (q (q (q (q (q (q (w 0x8fa069c2010732 0x8ac332837b0902 0x8ae1cc850b095e 0x8fe00984810795) (w 0x14ec11581511b3d 0x54610080d30a96 0x14ec0a88295014d 0x29e1cc820101a6)) (q (w 0x1c542858379082d 0xaea069c399014e 0x18da0a8c23f0916 0x34a100c7350cba) (w 0x29c100839902a2 0xb442aa8906814f 0x140440380a681a7 0x546079817a814f))) (q (q (w 0x2ca02ac05505e1 0x21441dd417b848e 0x169c25883da8403 0x1d12115c69109fa) (w 0x30211fc9bf0c96 0x1964274857f0912 0x15642af84188183 0xa5662185ac848f)) (q (w 0x8ae53184250455 0x6a425083810e6d 0x216c25e84bb004a 0x8b2012c80b13c6) (w 0xc6c36b41a98466 0x8ce2a28a1e845b 0xa663b28a0f17b1 0xd52178c01d04e9)))) (q (q (q (w 0x15cc27443318fd2 0x1b4c36b864f0cb2 0x34cc1b48bac86b7 0xdaa1b3c5e90c0a) (w 0xf1c63042198432 0x2b427d812d08fe 0x26004813286df 0x278c4ce81230199)) (q (w 0x16408687190e2e 0x1cc202840d06fe 0x1cc03e840c80e7 0xdbc00784b3021e) (w 0x38429180090032 0x13c4454818102f2 0x181409683c708fe 0x3e27d80ad058e))) (q (q (w 0x64366801508d9 0x22a40bc800906b6 0xb1c1e3847f09e2 0xbaa00cc00f09f6) (w 0x3c00c812d0a8a 0x66002856e801f 0x1314039c1bb05e9 0x25c2007c3e1001e)) (q (w 0xbf427c89c30c82 0x3360bc82c701a6 0x15042a985650d4a 0x32c2087c5411292) (w 0x12ac36a80cd090a 0x3c08781f50cb2 0xbd2066c5410836 0x6ec066850309ea))))) (q (q (q (q (w 0x402066c0cd09ea 0x43e066838f000a 0x2c74099cac113a1 0x25ea087c35f021e) (w 0x2b0474441bb963a 0x48c066822685d7 0x17746ba88130ede 0x257a17ac10f0d02)) (q (w 0x10ac2eb8197105e 0x2574087866b02ca 0x33411380cd05ea 0xd6e2428dea85eb) (w 0x1b402285e31abe 0x162c0c08179105a 0x19ac34080cd001e 0x81c21d436f821e))) (q (q (w 0x1c844f187db0b36 0x204c40583d1034a 0x24c41c284670532 0x19ac34088871106) (w 0x3c229836f02f2 0x2e820d2c10f05ea 0x81e21b883b0c36 0x178c2ee8d5f06b6)) (q (w 0x59408780cd001e 0x336087866b034a 0xb1c06681790d6d 0x3c6fc40cd801e) (w 0x20ec6d6410f82f2 0x10605e8040834b 0x312c29b800f07ba 0x12c1468dad0bba)))) (q (q (q (w 0x198c066810f0bc6 0x12c1468dad001e 0x370205ec10f0bc6 0x36b405e84370a56) (w 0x175c066800f051a 0x2f608785e30096 0x30e214cc03f04a1 0x13d4085821f034a)) (q (w 0x12c05e829913ea 0x33400785e30bba 0x189402540bd821e 0x174c2f086d11306) (w 0x206c4bd8cdb018a 0x2a2c08588c1043e 0x15044fa851d09ea 0x206c5318dc0818b))) (q (q (w 0x260c4608040834b 0x174c0d285370456 0x3c066810f017a 0x1784025828d1b5a) (w 0x10605e810f0376 0x1acc6d6834d0751 0x3384368858d07ce 0x10458e85ff1182)) (q (w 0x33408780bd018a 0x14dc0d24041801e 0x12c01a85db0a8a 0x660208018806b) (w 0x106002810112e1 0xbaa05ec5611035 0x1de2020c041163a 0x151430286d705fa)))))) (q (q (q (q (q (w 0x1a0434e88130e16 0x31602080190cd6 0x335404f812310fd 0xe141e8859a813f) (w 0x202c3ed887d1106 0x254c1f789768203 0x17d40b28100821f 0xbf400786d70d4a)) (q (w 0x1a74409870b132a 0x10400c866b0d02 0x14dc0b281388203 0x19ac00c80cd0202) (w 0x31404f81790082 0x33434e88130ede 0x10433586810032 0x87c04e81f48033))) (q (q (w 0x9d425584f50216 0x3c0208019000a 0x13e44b84019819a 0x1ccc49c4041800a) (w 0x2764a585e30096 0x89a04fc18102cd 0x27404f80f10692 0xc942cf8b1d12ca)) (q (w 0x89a04ec00f0032 0x1ca04ec09d01d6 0x181435281f50a06 0xc94698800f049a) (w 0x642a086430cb2 0x1b840604073813a 0x27632c864f0aca 0x25ec4ab8385030d)))) (q (q (q (w 0xa0c09581c6813f 0x3400b842d06f2 0x196404e86050252 0xb1c32186d70c9e) (w 0x42c00c8325001e 0x37fa060c573013b 0x3400b842d0212 0x63c16140c58026)) (q (w 0x33621180db0326 0x18ea080c0f7042d 0xc94276864f16f6 0x42414686328213) (w 0x12cc08080bb0d7e 0x30406284850032 0x3c085809d0a8a 0x9bc15f40bb858e))) (q (q (w 0x2ec06d80cd07aa 0x1cc25b8019064a 0x151406080c50a8e 0xb1c007810b013a) (w 0x1afc1c186328177 0x121405d800b0012 0x3c16380c1018a 0x2742a2810b0032)) (q (w 0x27ec105400982f2 0x17044f4843500fe 0x2ee432d86b50b86 0x6042bd87090c86) (w 0xc941af812502fe 0x3c0398019096e 0xc9404f409d8012 0x12c58e895700e2))))) (q (q (q (q (w 0x27c2bd86a4813f 0x3c0048073064a 0xd204fc019013a 0x17840dd898308be) (w 0x27c4ab804b0bb6 0xd60078b1d013a 0x2204fc66902b5 0x60404f40098af6)) (q (w 0x2436b85ff003e 0x3c04e80350d02 0x260398019064a 0x12c1a480711c49) (w 0x25ac007894d0e52 0x5bc16380d314c6 0x64178838f02f2 0x2403984b7003a))) (q (q (w 0x210c0368b5c803f 0x196c12c8181032e 0x211c1c285d303f2 0x25ac0bc80d3003e) (w 0xbc44a6838f14c6 0x1cc25b801d0012 0xb1c0078019064a 0x3e2e981f88013)) (q (w 0xbe4531869b02e2 0x211c27c800512b6 0xe3a00cc30109f2 0x14b429c401f859a) (w 0x45c5ea8a3500d2 0x1c8451d8a930f72 0x174c3f187d90fc2 0x81201ac3850b06)))) (q (q (q (w 0x17d40cb8e290806 0x160c01a816d0c42 0x13e44b5895b0ba6 0x25b4163800114c6) (w 0x218c1dd82ad115e 0xb8c00288af12d2 0x249a00cc0190636 0x210a039c56309f2)) (q (w 0x1ce438c845b02ee 0xe14345833b1102 0x2894431409d8ba6 0x27429185470976) (w 0x5c4002895b070a 0x104423838f14c6 0x6414b800900e6 0x5c200cc00507ea))) (q (q (w 0xe3c0138a63027a 0x9e00c804b0082 0xac5814041859a 0x1ce37c804a8057) (w 0x241a04ec5d302d9 0x5c204fc9050fe2 0x17542ef804714c6 0x2b7a023c84703da)) (q (w 0x22d205dc63d0c96 0x30618c88471616 0x347c30a84850401 0x31645785ff0f02) (w 0x22bc36782010c29 0x1c1d782ba819b 0x15fc3028c6119d6 0x193c24a8a630da2)))))))) (q (q (q (q (q (q (q (w 0x103a06dc5070d3e 0xdd43f7826b0a66 0x11a416185bd0c66 0x18541f580cd0762) (w 0x125434f865501b6 0x11c2c1894d0a0e 0x3040628847004e 0x1a6c531896b0d16)) (q (w 0x9c585894c808f 0x104413840278d36 0x12141008239147a 0x150430a80c1008e) (w 0xcf401385ff1a3e 0x734004891d115e 0x210a013ca6312d6 0x1d8c38f845b0bd6))) (q (q (w 0x256c39482ab132a 0xf8400c85ff007e 0x2474013804b098a 0x2f5c48340198012) (w 0x95440540198032 0xfe00c82ac804f 0x12a023c20d0095 0x1bc2f840c1836a)) (q (w 0x33611e81a4818b 0x32e0cf89a10195 0x188a06dca510095 0x406315863504fa) (w 0xb1c34583ab1b41 0x151c303822c8213 0x4a624a8a3c824b 0x4ae27f80451289)))) (q (q (q (w 0x199c3408b2b00b2 0x1e8c27f89450bbe 0xec40d541398096 0x2b43d384670272) (w 0x1f4c00481cf067a 0x25143d185df0d02 0x330209cc04b09fe 0x21ea0adc695079a)) (q (w 0xebc520856702ca 0x4e427d80ad092a 0x12c3d186670bbe 0x25141be82c702b6) (w 0xa544f2413989fe 0x4e61be81390bfe 0x1b8a0adcb1d0dc5 0x1e9409e88b714c6))) (q (q (w 0x3520b3c3770096 0x339403587d70302 0x104c40987210952 0x12c0e5850b0f46) (w 0x1f240b386bb06ee 0x2304194829281ab 0x1f240b383e101aa 0x56c3d740d586ee)) (q (w 0xdda09cc13902cf 0x17422b416d888a 0x4ac2518dbd0eaa 0xebc25f8583085e) (w 0x5b446284d70f46 0x11ac40589e30fb6 0xdfc1b6804b0bb2 0x1e9c33487d30cfa))))) (q (q (q (q (w 0xddc26a8365015a 0x125420d810080bb 0xd9405683af0892 0x2262080c37709aa) (w 0x40402e813900ae 0x230202ec37707c2 0x1761bb805d09fe 0xddc02e84d702cd)) (q (w 0xdf4662816680bb 0x243e841019886 0x1bac4a2412b8052 0x2314095889d1402) (w 0x4041d684f502b6 0x226202ec37700ba 0x1ebc1bb80d5031a 0xddc2c9805d0256))) (q (q (w 0x1f241f483770526 0x230202ec37700ba 0x1ebc13c8441163a 0x1eba06ac7af0256) (w 0x1744fa4101800a 0x40608087c90f5e 0x4ae3d7812b05a9 0x14c0958b1d1035)) (q (w 0x10743d784290202 0x422029c0d50846 0x1400c41018d1a 0x35600a80d48213) (w 0x2c52095cb4704a5 0x11fc289413989ae 0x59e26b8e7c82b7 0x7ca0b6c41b0fd5)))) (q (q (q (w 0xa8c42a416f802a 0x6362f285fa82e3 0x18620b5c0ad02d5 0x17943fa418f8bce) (w 0x69633b8d268327 0x94a0d5c66d046d 0x1b3c10041b58ab6 0x72e3738052838f)) (q (w 0xe14129866f0a91 0x7e6142804a83e7 0x12a0d6c1ad0095 0xa2c025420184f6) (w 0x85e146804a841b 0x12a10fc28f0095 0x1ec025422784fa 0x1d603a804a80f7))) (q (q (w 0x12a0d9c1b30095 0x76402541d783ae 0x76e0ed804a83b3 0x12a0f0c1e10095) (w 0x6c402541df83be 0x6de0db804a8363 0x12a03cc0790095 0x81402541dd83ba)) (q (w 0x80e101804a840b 0x7aa025c20b0095 0x7b40df41eb83da 0x6f60f681bc837f) (w 0x251203ec1ed00f9 0x3042d741ed8396 0x72c58e89448417 0x8b637689448457)))))) (q (q (q (q (q (w 0x133c11bc6530d3d 0x36606c81ed00ba 0x8dc2db423982fe 0x1ea4116805d01b2) (w 0x7b206cc0530472 0x1f4206cc0d90a06 0xca41dc8bd715b2 0x3643d3822b0f92)) (q (w 0x3d206cca630fa6 0x8ac3e48671067a 0x1f42029c0530616 0x1ea402980f597ae) (w 0x14e0e5894501b2 0x2c2c3d2813d01e9 0x7ca06cca630fa6 0x1e8c3e880f581e6))) (q (q (w 0x1e9406c820b17ae 0x14c1be805d1616 0x812029ca630fa6 0x70c3168a9d0486) (w 0x13e43d3405d8c26 0x1f22029c94500a6 0x14e4a28053163a 0x1444c740d98396)) (q (w 0x77c10141cb8172 0x2c1c37f877e83db 0x8ae10b86f48417 0x176403a822d8096) (w 0x8b211bc6ff130a 0x1e5c2ef807503be 0x79c317422d92fa 0xf3c14f41e783ba)))) (q (q (q (w 0x79c11680a7046e 0x7e40d88202845b 0x15403786f4846f 0x367411b82250552) (w 0x178c34b8587009a 0x2564583877f0416 0x15646281e7045a 0x8dc11282a905c1)) (q (w 0x231434b85871b3a 0x6dc115820283cf 0x8120f3c1e7184a 0xb401785b30c4e) (w 0x6c41024203984a 0x3620d8c2171112 0x1b12016c02d07f2 0xf640f382030362))) (q (q (w 0x1a5c2c385c708d2 0x2c1c3bf820b0bc6 0x1b120d8c8c512b2 0x6c60d883e100ae) (w 0x6c20bac49502e9 0x2d84434405580aa 0x261c19489228363 0x7e4113822483cf)) (q (w 0x2f62b280bc83f3 0x263c30285a51035 0x16ca101c6e90c6a 0x163a105c601073e) (w 0x14582422b8956 0x14fc1cf822b129a 0x85c31a422d8a02 0x1dfc3768921046f))))) (q (q (q (q (w 0x123c0b686010b8a 0x14fc1cf822b083e 0x8b42f185d70a02 0x8e620f816c845b) (w 0x116c425821f0c69 0xabc3b1871f047b 0x8dc24789270616 0xbfc32b86d1131e)) (q (w 0x82c30081970182 0x8e44c185db091e 0x107c20d822d12ae 0x82e28185010a7e) (w 0x8b62478601046d 0xcc0de80b10119 0xc40bf808c8067 0xc601985b11ba2))) (q (q (w 0x160422d8ccd0b71 0x90431885b10c26 0x123c2288031050e 0xee4648820b1096) (w 0x255c116813d1222 0x8ac4b889830a02 0x1804281853f073e 0x18344b840318302)) (q (w 0x249c29f839f0456 0x173a018c5030062 0x8e4018403384be 0x2363f88b7e8063) (w 0x343a058c1271241 0xe9458141279a02 0x398422180528417 0x49e255812680a7)))) (q (q (q (w 0xaa026c04d1a1d 0x124026402b805e 0x1260ef804a805f 0x812026c3031b9d) (w 0x962064c2dd0192 0x1ac3be4237832e 0x31e23180c68473 0xb0423c81d702e1)) (q (w 0x2c00880d482e3 0x385c1f68d1881ab 0x35d2120c583013a 0x77406d4027804e) (w 0x4e4287424380ea 0x16342ff83530d4a 0x97e0ed8d9c8273 0x34009801701b1))) (q (q (w 0x4e2a28537001b 0x16ac6628dad1799 0x33dc179865703f2 0x17fc35d80d50d4a) (w 0x18b40a48632802f 0x97c11380df0b02 0x188a0a4c1db0c3a 0x9c6738862b044e)) (q (w 0x1a0449080291215 0x191c02142798cfa 0x12f412e8c110087 0xa4482427b804a) (w 0x2dda13ec91b0012 0x1a942f682fd06fe 0xfb40d48c328507 0x260404e84bb0942))))))) (q (q (q (q (q (q (w 0x247c5438b4f0b06 0x1f6c51d8a930506 0x2024408870b13c6 0x1aec6ba88131016) (w 0x24642eb89150cd2 0x19a427980168353 0xa16375891904fa 0x348421780c30ad9)) (q (w 0x17d411885fd138e 0x1bf404e86210fee 0x204c40587210fb6 0x19a435d88fd0d3a) (w 0x8c62c185d7122a 0x1814279822709c5 0x1a6415180c30ada 0x19a400283f50462))) (q (q (w 0xb4c2eb86eb04fa 0x272061c6bb01aa 0xfdc2fa87930fb6 0x20e4359806d0da2) (w 0x11d4247849b0ada 0x175c375827d0186 0x8c640584668187 0x18ac2fa809d0fb6)) (q (w 0x2a1c06184850c3e 0xb4c1428589123e 0x246449085d70352 0x1bac13e86bb01aa) (w 0x31644c040c38cf6 0xa0c1d189090bea 0x202c38589e30fb6 0x6a64818d751026)))) (q (q (q (w 0x98c30783b10ff5 0x20dc549836b00da 0x187c04e81810fc2 0x24243d085f50aca) (w 0x9fc35282330dae 0x190c16983250d66 0x240c3cd890b0352 0x35406180090052)) (q (w 0x9f400283f50d76 0x331204ec67b0dd6 0x35406081c70a4a 0x3540e340c38d76) (w 0x2f5413d41c78d76 0xc3c39089e31476 0x9c409880b1012 0x9e2eb86691aea))) (q (q (w 0x44c25e804304b9 0x202439089e31476 0x1c423588131016 0x385a021c5d70cd2) (w 0x1edc32d87df046e 0x2a1c0e38bd5001e 0x9c02180c3123e 0x246449086f70bae)) (q (w 0x9f433489151246 0x114c291867b0dd6 0x9e04e8013090a 0x9545ea830f0049) (w 0x19a46ba880b13c6 0x44e06384e8804b 0x3c32786590d92 0xc9406189090af6))))) (q (q (q (q (w 0x215c0218217004a 0x4481879b1216 0x9c0048029062e 0x4c2298565090a) (w 0x19ec04e85230a8e 0x1bac13e800507ea 0x15e401d81bc801f 0x5c2c3882f1a1a)) (q (w 0x17740d740258bfe 0x19a4012891f150e 0x9f448c867b001e 0x2fc1e040278dd6) (w 0x13cc0a440438bfe 0x10c48f8a870bba 0x19ec01382d30c3a 0x19a435d80d51232))) (q (q (w 0x3c34a86eb04fa 0x11ca013c00507ea 0x159424283d30066 0x1acc30e82330f42) (w 0x190c16983250cae 0x4e433d89350352 0x35401380090052 0x1a54375827d0d76)) (q (w 0x9e00283f5001e 0x1774019c9e30461 0x246448f867b17aa 0xcc5ea40438a46) (w 0x81c33d89031212 0x143c02180090052 0x3c01385230026 0x119a007c6eb04fa)))) (q (q (q (w 0x248413885d90512 0x181433d849504fa 0x22a42b68121123e 0x141fa84fb0216) (w 0x35aa013c6eb001e 0x9942534033816a 0x18c451d80e10c26 0x23f414088091b66)) (q (w 0xc6c0e7818308ce 0x9c4013858305a6 0x247c019824b1242 0x19ec11986050242) (w 0x9f435d80d50ada 0x159c454810b0dd6 0x141fa84fb1ad6 0x8e2013c00f092a))) (q (q (w 0x181441b82711baa 0x4b40c0867b06ce 0x9c004802902ce 0xfd4375827d1152) (w 0x9e0078495000a 0x9f40508be1025d 0x3f42a284fb0216 0xfd400786bb01aa)) (q (w 0xce01386eb000a 0x10e2b2861b00b5 0xa40b38dd51b65 0x10c33d80330012) (w 0x9c00984f101c2 0xfd4375827d001e 0xbc059400f800a 0x96c2e6818301b2)))))) (q (q (q (q (q (w 0x18ac31182670dbe 0x112c4e38567029e 0x7d466d83070862 0x12ac12685171326) (w 0x147405685410312 0x3c27a810b13ea 0x2c2013c00507ea 0x3c01385b50dd6)) (q (w 0xc92013c00507ea 0x119413c824d064e 0x60441b806d06be 0xa400780ad1206) (w 0x141fa80270012 0x242433380448067 0x1b844c9867b126a 0x240c41b806d0066))) (q (q (w 0x9c00480290302 0x13d405689f50216 0x141fa800f0956 0x9e0738d1a801f) (w 0x2232019c00f0d89 0x16e4c289130a12 0x20d203fc32b00fd 0x3c17d409d801e)) (q (w 0x2c60078b048143 0x2e0a05ac3131329 0x136c02d40c3801e 0x35f202dcb790dce) (w 0x39e1a480eb01e2 0x2c4007888d109a 0xcc0bc81810dce 0x6e2090c09d0186)))) (q (q (q (w 0x35d4409872108b6 0x19ec0588033001e 0x1162096c6e7013a 0xdac635806f035a) (w 0x2de4279821702e2 0x14434c809d0cf6 0x2c4007812101aa 0x1ba097c033025a)) (q (w 0x5c41b58321035a 0x10544a0406f842e 0xa8c0708c25041e 0x1b6447b81268273) (w 0x4bc25584f50272 0x14434c8181109a 0x27433d80b1001e 0x1b9c019812d0242))) (q (q (w 0xd7c55f89ca813b 0x486007867b0066 0x12402a80590089 0x85c090891303be) (w 0x19ec335809d0066 0x2c433d85ef001e 0x30458340458dce 0x35f40e180f1040a)) (q (w 0x1b407583491902 0x124176807e80ab 0x15448982a302e2 0x1a544468181109a) (w 0x3c06a805102f2 0xcc10b809d0162 0x12d2024c6e7008a 0xbb427a847905b2))))) (q (q (q (q (w 0x274151805106a2 0x1c43be896701aa 0x19ec02480b10bc6 0x1160078033008a) (w 0x213402280e70185 0xd7c00781811396 0x2c402485e30066 0x2b0444640458dce)) (q (w 0x15c06181790dce 0xcc02283e1001e 0x1463b78acc8093 0x2de41af81651395) (w 0xf8400780570186 0x1563738033008a 0x81412c826108f1 0x1e5c11680c1046a))) (q (q (w 0x5e41f0805701aa 0x85c31980490142 0x3c02284950066 0x318202ac6e700aa) (w 0x34cc02a8845079a 0x13ec24a8033042e 0x16a02ac0450142 0x3c02b80c302f2)) (q (w 0x154019804507c2 0x11e42928b8480af 0x60430e81bf00fa 0xd9403087d505de) (w 0x21142f481750086 0x15c227844d0d2a 0x125426a84fb00aa 0x124022800f0142)))) (q (q (q (w 0x1b9c0e540438066 0x1140248043015a 0xc82007c00f0066 0x41c36c4033835a) (w 0xc74019404383ba 0xe001891a8067 0x54005801101b1 0x464f1823e8017)) (q (w 0x56106807b008d 0x11611381db0095 0x1f32024c4e5072d 0xabc4bd837f032e) (w 0x12e50e8981115a 0x25ec22f816d1035 0x53c12640558bc2 0xcf415a40578312))) (q (q (w 0x15c4b2405b8d52 0x18658e89dd163a 0xd8c1bf88ad0eed 0x212c0a9827708a2) (w 0x1814247817d05fa 0x222c40d83411442 0x1f60b9810b0a2e 0x1c640cb82a11159)) (q (w 0x17fc17e811701f2 0x1c41a7897b0d4a 0x1f603e84fb12ae 0x288418f81f91b59) (w 0x2c08585171036 0x27622d82f680ff 0x260c34a825f05d1 0x1ce417e85d308f6))))))))) (q (q (q (q (q (q (q (q (w 0xe1404e87190096 0x13ec4ab801712f6 0x2c25b807d00fe 0x2c74030852300fb) (w 0x25ea030cb1d13ba 0x14f2058c957069e 0x2c44b240c39666 0x7ac28e8397004a)) (q (w 0xb7408384e5167e 0x181469089c705be 0x7dc1b14025817a 0x1c7c3ba82af021a) (w 0x1da43b6899d143a 0x94488812301d6 0x1b7c1a085750306 0xc2444582330186))) (q (q (w 0x159c43489dd017a 0x87c6d6402586be 0x2f44ee80250306 0x42012c35f0ace) (w 0x263c38c897b143a 0x255c2978c79069e 0x21a427a84fb12ca 0x32008cb1d00c2)) (q (w 0x2c6218810b0a2e 0x9400880c393ba 0x462918b1d00c2 0x2c7403080250185) (w 0x20409f40c38a46 0x24c12780b30316 0x80a040c30902be 0x157c1b180810232)))) (q (q (q (w 0x16439787770682 0x116c425821f0936 0x114c02f8bfb0df6 0x45c03481470f3e) (w 0x263c02587190222 0x222c4c389430612 0x25ec22d884b02ee 0x263c02580170e32)) (q (w 0x255c293852d0a5e 0x30c27a84fb12ca 0x18443483090022 0x1332008c523163a) (w 0xc44260405f8382 0x2061008c6a80c3 0x147c50e813b0565 0x48c07583490ed2))) (q (q (w 0x31fa049c2970d0e 0xa448840c38d2a 0x15940cc40298012 0x13dc6ff40d58ac2) (w 0x12ac6a484cd00be 0x13d428b805f8016 0x148c434852f12ca 0x444938029131e)) (q (w 0xf84008892702fe 0x18d4224822a81cf 0x148c434852f12ca 0x249c10b8029131e) (w 0x39c05e848f0022 0x39e008892702fe 0x263c0568b5512c9 0x8243d640f18052))))) (q (q (q (q (w 0x3542bb897b033e 0x263c338898300be 0x13d428b88690052 0x17e27a805e81f3) (w 0x75404183890e01 0x1d8408680e301d2 0x109c38687190e82 0x24c02a897b033e)) (q (w 0x17c2a9856101aa 0x222c42580f90b6a 0x13d40bc81810a2e 0x21a4297831312ca) (w 0x263c33889430a46 0x255c07380710052 0x5fc008892701e2 0x4658e8011124e))) (q (q (w 0x15625184a10ff1 0x51c0ab873b0155 0x4740358083021a 0xc4c71e884880bf) (w 0x13c43a4800c8127 0x2c11240ab89f6 0x39e005847881c7 0x1ff2074c00b0775)) (q (w 0x2c06840f18016 0x3e60058c8281a3 0x1ae208cc00b0871 0x2c35641218016) (w 0x4b6005850c824f 0xb4a097c00b06ad 0x2c09841398016 0x40e00581028263)))) (q (q (q (w 0x74a09dc00b03c9 0x2c1de413f8016 0x3f600580fc828f 0x14a062c00b0189) (w 0x2c0fc40538016 0x1be005806e829f 0x3220a9c00b02e1 0x3ac049400b8016)) (q (w 0x6dc01580468127 0x32630486348057 0x31c1f885691c4d 0x1b1c2fa85990b2a) (w 0x287440c8795055e 0x4344bd87190e3a 0x31bc07083b10056 0x19c40088af9098e))) (q (q (w 0xc4c34c8957042e 0x4cc488817f10d2 0x13d42558029131e 0xae493818114da) (w 0x6141db847708c1 0xd2c0ac80851652 0x1c9c0a081430dba 0x1c6c3928a1d00ca)) (q (w 0x19c408687190e42 0x3240a340658626 0x10bc4bd806501c2 0x67405e857701aa) (w 0x212c536802b0aa6 0x440bc81811116 0x255c10b8943130e 0x4cc488817f10d2)))))) (q (q (q (q (q (w 0x249c014898f0d56 0x259412a881c8057 0xc4c4ab80110056 0xa44c7817f10d2) (w 0xae49381811096 0x263c488829707fd 0x17d405689650052 0x85c699817f10d2)) (q (w 0x2d5a032c9270056 0x36403c80471886 0x31e1778146810b 0x90c042816f01fe) (w 0xac27d817f00ca 0xae4938029042e 0x222c0bf809310d1 0x249c014898f02f2))) (q (q (w 0x19601580711222 0x64c1a5855f0129 0x47c0418087031a 0x50c030804d0d8e) (w 0x287440c872d0282 0x43438c87170e4a 0x13635583130ce2 0x38457c819d01a9)) (q (w 0x261c008858b009a 0x1c4014898f1286 0x222c03286990056 0x21a40c0884b02f2) (w 0x17a030c92702fe 0x1c1c0a081430152 0x1d843b187130e3e 0x1c40cf80cb0e1a)))) (q (q (q (w 0x1844bd405f8626 0x5fc425886900be 0x440bc81811116 0xa44c78943130e) (w 0x17e4ab802b124e 0x18612a871918f1 0xa44c780110626 0xac02f8965124e)) (q (w 0x1a4a02fc927165e 0x3ac05a868b13be 0x384035804c80cb 0x18040c080ab1096) (w 0x250c4c380110f5a 0x4c434c858b092a 0x21144c180651222 0x2b44b281791116))) (q (q (w 0x249c014898f0056 0x32244c1404d80be 0x196049806500b2 0x1a0c30b80230fe5) (w 0x8e35e85d50b06 0x11340a68b3f018d 0x17dc0118983079a 0x4435586c70bf2)) (q (w 0x2b43388943130e 0x21a4189849509f6 0x24444bd8029131e 0x6c408e811b00ca) (w 0x1c1c40f81410286 0x1d8c3858a3b0fbe 0x67c386875b0ec2 0x21a4189804d12f6))))) (q (q (q (q (w 0xac014898f0022 0x5e4445849509f6 0x17c0568965124e 0x13b2011c92702fe) (w 0x14742a0875d004a 0x8c4b284ab09ea 0x150406a80b08057 0x121411e404d89ea)) (q (w 0x5c0258ce10e32 0x255c2ff804d12ca 0x17e37480228097 0x21a4184804b13b9) (w 0x15046b9404b8046 0x2594015851d13ea 0x2242e98c2c8057 0x11c40f6870f1306))) (q (q (w 0x87c488829b032e 0x1aa44df82af0286 0x164536806900da 0x2fa4385872b0fbe) (w 0x2f541c287bb0f6e 0x19d418489571286 0x17e02f898e80cb 0x12c4bd80650056)) (q (w 0xae011801110d2 0x27742a38057002d 0x27200bc02b0046 0x15c4b2838517ce) (w 0x5c4bd89dd0022 0x5e4ab80230056 0x2c2015c06112c9 0x13d40118541004a)))) (q (q (q (w 0x21a4184802b00be 0x4600b80230022 0x151c02b807d12c9 0x8c4ee80110046) (w 0x16cc24b808e8023 0xe740db803d081e 0x1974637401780f2 0x338405580250f82)) (q (w 0x8c34c8131167e 0x13ec00b801109f6 0x5e00880ad01ba 0x9ac488833d0ba1) (w 0x259433b8df3002e 0x440118869015a 0x36b408c816a802f 0xfaa015c4fb0216))) (q (q (w 0x159c01ecd6b01fa 0x5c015821f0306 0x2b4011835f092a 0x8c4ee801109f6) (w 0x12e1e683be802f 0x4427d854700fd 0x5e01189dd002e 0x16c31181311221)) (q (w 0x211451e898304b6 0x2b44b280231be6 0x4424a8869002e 0xf342b386ae80b7) (w 0x260c44581c301c2 0x1a1c2b88a710ee2 0x2b44b280230e7a 0x35aa030c0170022))))))) (q (q (q (q (q (q (w 0x24440988ce1004a 0x8443ad899d00c2 0x5c008805b12f6 0x5e02f802310d2) (w 0x2594011854700f9 0x27740088017015a 0x29a425d40118046 0x12f402a8c40802f)) (q (w 0x1c6438e89e30f2a 0x3200bc071002e 0x8e2b280d50a7e 0x25c2008cb1d0021) (w 0x15600880258cf2 0xc606680311035 0x3b4189855d0c81 0x444b889cf1116))) (q (q (w 0x16e4938029131e 0x16c434817f124d 0x17e38f875880b7 0x15602d86e900a9) (w 0x16e1c785411a25 0x1862ab811f0a21 0x9f2032c541071d 0x644b9406989f2)) (q (w 0x256c27c805480db 0x5e444040798022 0x26543ad899d0246 0x1e603c8011123a) (w 0x241c03c83130919 0x154008891d00da 0x1b4374805517ae 0x244a03cc0550022)))) (q (q (q (w 0x4602a80110212 0x1a602a80690171 0x1f60a8831315f5 0x298c4af83b9026a) (w 0x241402a832900f2 0x154353850317ae 0x1fc27c891a80ff 0x1f2034c05500d2)) (q (w 0x69203ec2530d1e 0x21d4168855d07f6 0x1e403e825302f2 0x216203ec05517ae) (w 0x94c47e829706ba 0x1e447e868f00f2 0x1545eb806900fa 0x1e407981ef00d3))) (q (q (w 0x1ba403440118022 0x4602a8bd70022 0x15612984f91209 0x94c27c8b0b1295) (w 0x1e62ae84e080d3 0x9f203ec4930019 0xaec1ef401d803a 0x3c008407f880a)) (q (w 0x13d42a080b08023 0x2161c580d88107 0x3412285650225 0x261421e8866801b) (w 0x226097860a810f 0x23e4a682531295 0x2472049c2170c65 0x1a64055409d84ea))))) (q (q (q (q (w 0x4c447f40a9820a 0x3c545898e816b 0x32606b820a818f 0x3512026c04d018d) (w 0x92063c0110182 0x2e4012c04d001e 0x4417184108197 0x940268108819b)) (q (w 0x13637480258196 0x337a065c00f124d 0x58a06ac0df08ea 0x14a403040dd933a) (w 0x33c1534061894a 0x4406440df81ee 0x37e00880de8193 0x9240238e510409))) (q (q (w 0x4406080df042e 0x37e007804d124e 0x13d457c87490045 0x1c40bc8c8c8047) (w 0x255c3748927039a 0x3c05380df004a 0x12c40938b3a81ef 0x1b842b48031099a)) (q (w 0x13d407b89830d2a 0x4400789710956 0x3de1a4815c8063 0x1c401286e913a2) (w 0x29c4ab80df0062 0x41c06c4025801e 0x13d401180c901fe 0x9448889710d32)))) (q (q (q (w 0x86c4454023801e 0x37c038803182f2 0x29c4ab80230772 0x13449380bf1306) (w 0x44012800f1222 0x26742c8402389f2 0x1bbc19580d8804b 0x36ea026c0110646)) (q (w 0x1494023804d00ea 0x8c1918217058a 0x28a026c0110182 0x1b2051c1110176) (w 0x3c4b2406d84a6 0x2ee0088258814f 0xafa064c011054d 0x4416040df8022))) (q (q (w 0x46e00882c28227 0x33a08ec0110589 0x4406b40cf8022 0x47e00882a281af) (w 0xc6a091c0110549 0x4418e41278022 0x39e00880e6825f 0xcca099c0110659)) (q (w 0x4407441358022 0x50e00884b881d3 0x16a20a3c0110a35 0x4415e41518022) (w 0x34600880d082af 0x18da0acc0110b99 0x4431c415d8022 0x58e00885c082bf)))))) (q (q (q (q (q (w 0x19fa0b2c0110c99 0x440a541678022 0x5ae00886888297 0x4b20b6c0111451) (w 0x4431f412d8022 0x5c6008871082df 0x4e20bec0110439 0x4411041398022)) (q (w 0x62e008874a830b 0x4ea0c6c0110e99 0x441eb413b8022 0x64600881908327) (w 0x2fa0cac0110329 0x441e040bf8022 0x3ee00880fa8333 0x8d201bc011006d))) (q (q (w 0x440e3419f8022 0x30600880c0834b 0x492062c0110189 0x440d941258022) (w 0x1ce00880728353 0x1ba019c0110065 0x44021406f8022 0x4600881528087)) (q (w 0x3760e6868b01b9 0x3ec0cc861d01c5 0x12140d240fb8046 0x30406387810026) (w 0x31c007898e818f 0x54e37480c7963a 0x37cc099825b01c5 0x185a071c0cd0252)))) (q (q (q (w 0x9cc2dd85270a5a 0x18f4324829d04ba 0x3bc52b83b503fa 0x267451d80dd0e86) (w 0x1c5c38e8ca913c6 0x31e403885db0e32 0x52c43480e312ae 0x3c4b28987131e)) (q (w 0x2c740008023039a 0x3ea06ec33d0d0e 0x260c4c785ff019a 0x1ba458e80dd001e) (w 0x1401f40dd82a6 0x37401180a0807f 0xa7c084838e8143 0x5c435040e38046))) (q (q (w 0x38a077c0c10046 0x28606e80a10dd2 0x2ff202fc05f0ed9 0x14bc4e880dd8692) (w 0x263c337817f10d2 0x259405089270012 0x38e58e8023001e 0x8c01f808d0139)) (q (w 0x23658580ee807f 0xcbc42c852f0145 0x1b4079808d039a 0x246c42e891d093e) (w 0x398a04ec1010046 0x7a424f80a380b2 0x259407980470476 0x23410b804d12e2))))) (q (q (q (q (w 0x8c004829f0182 0x127c1978e8881df 0xf84194897112ca 0x255a07dc023007e) (w 0x2202084c971027a 0x65c0bc86cb0ece 0x1a841948171027a 0x3bc0e680fb0212)) (q (w 0x38c01f8023013a 0x298c42e409d8142 0x28c11d40fb9242 0x30410b804d008e) (w 0x25c424f866f0046 0x1b94148884a808f 0x1f1438b88271542 0xd242ae8e0d1b02))) (q (q (w 0x127c02389d101e6 0xf84194897101e6 0x2414f86ab0202 0xfc01182b701f6) (w 0x184c24d8978808f 0x209c55086e51096 0x38346c087c50e2e 0x13607983490aba)) (q (w 0x255c0da817f0475 0x2414f866f12e2 0x2a42051c023056e 0x3cc44281098aba) (w 0xca44b5817900e2 0x11c07780a314c6 0x8c04e82b701f6 0x284071803f0202)))) (q (q (q (w 0x11e34381f0807f 0xfc58e800f1221 0x21d40698108813b 0x23f4194817900e2) (w 0x1a14488808d0dd2 0xb5c483809f1226 0xfc0118905013a 0x27605c898e807f)) (q (w 0xe3a04fcb1d1305 0x8ea036c29f00da 0x127c036866f1046 0x75c00540a192e2) (w 0x259c66280e90ca2 0x1cc060811f0046 0x3c03640a3807e 0x1ba401180a3018e))) (q (q (w 0x39c0eb820480db 0x2c7406540a3842e 0xfc03986990022 0x28c42e40c780da) (w 0x1cc0608023011a 0x1b6063806d007e 0x1364039c023014d 0x3154554408d807e)) (q (w 0x2d46f940a380d6 0x29e01f80bf0252 0x187c0c88b3f05c9 0x195c359815f04ca) (w 0x47c67b86a50272 0x2ca205ac03f0d32 0x12ec0a084530702 0xd8405a85230026)))))))) (q (q (q (q (q (q (w 0x9dc425849b0c62 0xc5c135826d04e6 0x17fc4a182c709aa 0x278c392895710d2) (w 0x2340a58c790e32 0x236036803f014e 0x46c05ac5f3179d 0xbf40cb823316f6)) (q (w 0xd0404683630446 0x176c2ff811f0046 0x1d0c05f898312ae 0x31e438f877b0e3a) (w 0x236036803f014e 0x30603682771cf5 0x65406882330169 0x65c0448215025e))) (q (q (w 0x30458482230386 0x1c743a1808d1116 0x3344ab8c790bb6 0x260c4c785ff014e) (w 0x2fc08f8023001e 0x226374806d007e 0x1f6059848700f9 0xa7a044cb1d0111)) (q (w 0x1ba40448023003e 0xa00fc03f17ae 0xe49089270bb2 0x5c32387ed07c5) (w 0x2b842ed80b71a96 0x2e2c5a2895718f2 0x260c036858b0302 0x14bc337803f017e)))) (q (q (q (w 0x7c4938029131e 0xbf45ce825710d2 0x70c0a181eb02ca 0xb740708107167e) (w 0x4ec341869902ae 0x3c493898312e2 0x47c163831700e6 0x7c036803f017e)) (q (w 0x3b40bf80a0802f 0x217400789651116 0x7c011801709aa 0x2fc011800280e7) (w 0x135400f806d007e 0x5e40394003802e 0xe01f8bd70006 0x5e33d86871221))) (q (q (w 0x7e0c6816301b1 0x8e06780d701b1 0xfe06b81a90191 0x36406780ff0325) (w 0x1a6408f8043007e 0x1b60d4811c807f 0x1ce03a81d901b5 0x1a640218011003d)) (q (w 0x35c036401f823e 0x36a036c18d01b2 0x1d52044c07503c2 0x1d42046c38d1506) (w 0x1022050c315060a 0xf3c04480730596 0xc10b800700ea 0x1e542e98240800f))))) (q (q (q (q (w 0x2940bd40739476 0x18cc00386350352 0x85c03d8499002a 0x149c2968072800f) (w 0x565f487170e3a 0x6fa03ac1cd1901 0x174436407b826a 0xee42c185d31b32)) (q (w 0x9444be405d8006 0x125401e40898006 0xf6001808309f6 0x53c2b2801302f9) (w 0x28a01ec02b007a 0x3c0dd40a384ee 0x222052c00312d2 0x22637480a509aa))) (q (q (w 0x220c27c8e0112b9 0x294044891f02f2 0x226001800f12f6 0x3a400986cf10f1) (w 0x1f92052c0e90502 0x125404940a78f06 0x2ce08982188127 0xc2558159193d)) (q (w 0x2a621880a8816b 0xfe409681df0f0d 0x58c06c84b301fe 0x47c34c80430066) (w 0x197404240338006 0x12c1e6813f167a 0x3c2042c49509f6 0x14d461a40b78046)))) (q (q (q (w 0x40c37080231a92 0x13d425585670186 0xbc03e40bf8006 0x60c113809b138e) (w 0x3a466d844b0046 0x6242a081f50f1a 0x614126851d13ea 0xc01e84ab09ea)) (q (w 0x28d43258cd68183 0x1c6438b89e3133a 0x3ac06089650222 0xf44ab800902aa) (w 0x29b2060c09d163a 0x30e01e8b1d02ee 0xfcc32384550865 0x1dec1b18a3507ee))) (q (q (w 0x149c4f187db0f2a 0x1c6438e871f05fa 0x30c08b818717d2 0x21a44b28673070a) (w 0x222c2b381730106 0x2c7401e89570182 0x31e1638001013a 0x49c51080bd1ad5)) (q (w 0x2c6c27540cb8a8e 0x67c08c80df02c6 0x42c0568233017a 0x27458e80cb09f6) (w 0x3a4140802a819b 0x2c740658183019a 0x33604e8009058e 0x58c067c1bf0175)))))) (q (q (q (w 0x49c092816f0cb6 0xa0403e40d18006 0x60c4e3802f0136 0x3a466d844b0046) (w 0x27d40c4854103ea 0x42c255824d0a3a 0x153c566402f8006 0x3ac19e82b71296)) (q (w 0xbe27a802e80fb 0x298c0388075010d 0xc3203ac86910be 0x23408781ff04e6) (w 0x278c3ed899d0ef6 0x44438c87170e3e 0xbc03e867300ea 0x240aa80eb019a))) (q (w 0x1a1c19e80c701a2 0x56a03ac003013a 0x58c0b480e90c3e 0x3f42b584f104de) (w 0x159c6b584310026 0x27458e84fb1116 0xfb 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,229),(2,2072663),(3,532378297377613492784093863976),(4,16980123703),(5,74355911599816155940028456),(6,41875671904553900648658445291492974768),(7,121),(8,1107991623890296872),(9,16980353230),(10,32521544854112645941321238883513518799020533981192),(11,16644489335),(12,139104932773974),(14,139102448705600),(15,968391030826524712),(16,11953868503918762827785),(17,14295408774),(18,1022574139820154865833218457622),(19,2182529575755597087560306168418967103093982491587895640105),(20,139104865493112),(21,139102650966192),(22,7932924201697455186054),(23,76472491149953675086250140),(24,9150454321264556818440),(25,1139528915842687016),(26,883921228384465493431780130845),(27,120960776315013),(30,139102650966056),(31,968391030759415848),(32,1139536064412196919),(33,118209782013992),(34,127005338173480),(35,170427993702431),(36,552186547448562092710214901893),(37,1040450275608436869),(38,41209982676479538546454526285519855647),(40,15975344272682642645023),(41,4990007617582904150088096790118520),(42,1121496371095593014),(43,139102651064477),(45,9335169516064774627448),(46,5111603006147615921457261021822998),(47,11474991812665854468118),(48,15385147557460805148701),(49,1040435979809603719),(50,1139547059999391864),(51,117658280968256),(52,136897519870024),(54,117110605922344),(55,135252883726376),(57,318060485263919523933607609272752870099989353760063554),(58,532351698020808579292277956639),(60,391851652568760328),(61,8412517029064869969961),(62,968384429125730334),(63,69521204585165703364550852),(64,869298094457872424),(65,139103120842965),(66,127008023060663),(68,100),(69,972894631258914949),(71,963886881912619080),(73,130855374168104),(74,389300641935207681905832873525591345864708),(78,16912449656),(79,126458266583142),(80,15089999660526044823581),(81,468410098126209041),(82,139103053521041),(83,3311962868617140189177299075061215906807201800),(84,76472749417889752843477151),(85,1108003719524982934),(86,14430150857),(88,1139532766281138391),(89,869294795453210782),(90,609133602681357538043387887774),(91,139102516748422),(92,16913473660),(93,12617924772),(94,1117015317564457080),(95,1040449725718397087),(96,4361025110186980390396404888305695),(97,9335020862636145573897),(98,968380035039068310),(99,35725517702651743468969948372877631528),(100,11946721428),(101,9335169512215611154552),(103,8412562072209579868201),(104,16979828777),(105,117659959279639),(106,812160605380813636410018398216),(107,14295408773),(108,9798992004),(110,522468140014559263),(114,564567459035597412695129890952),(115,12953559214),(116,16980091054),(122,3800484190580992712759),(123,47832447049736),(124,12953534641),(125,963886881375567936),(133,139102919524567),(137,12953559213),(140,981902929958609095),(141,103366039732372),(143,1499315),(144,8523395679932774531204),(145,1532083),(147,16980091037),(149,186922815889437),(152,118211393167543),(155,36876517584271886373928979),(156,16980345006),(158,463918595274367017),(162,7933050311282644934790),(163,135252212572310),(164,4990044743691245491173045704359976),(166,68916741666351189388239046),(168,9150553440590747844638),(172,1026939476592099475),(174,972894631594893445),(177,12617924741),(179,16980345005),(181,16980287645),(182,139104932593728),(186,127008023060616),(194,14430150813),(195,76471494534826902380118024),(197,120960776315027),(199,33551455035463848864268334),(206,9150589484787306242168),(209,846786653983331404975054176263),(211,139102516781257),(213,8458074321168365905515481684746257),(237,127005338427432),(239,127005875298344),(243,65977878904896),(249,3800484190580992712726),(265,1769972931565568044),(267,12953460776),(275,11879702568),(276,28253954070),(277,120960709206212),(279,1117015316825890936),(281,16980222140),(289,905329640255578152),(291,15053020597939398524959),(344,9298267016869340323996),(347,116556286443604),(348,16711876791),(356,1396149973036613654),(360,100066162040855),(363,1139528367697477686),(365,104465886920854),(371,1279072875667939357),(387,1026935627428962436),(395,7181353014),(404,16711688264),(408,127243796441494256620445766),(410,1135037413527888044),(426,108203214782563847118823494),(428,8523220018653901873302),(440,17614360255194815450199064448174727207),(455,1139547059529613432),(461,69520909401230075711832237),(467,7261711771709979369254528056352851),(471,1026937276964839556),(481,59489565169092874325779411905010057288),(512,15385052987366054633508),(528,3726634162791054237737),(543,126035128835749417312296977),(567,126456790040604),(574,32039854998555396720312336),(577,7674750854405274304647),(616,104465886683271),(632,118211393167510),(636,2040021),(652,76170813164935020925255881),(692,1117014217918627960),(720,136902620020800),(740,13208364209366676987945),(741,117112082899145),(756,127008023060676),(776,1135037413527748780),(785,131407076245678),(788,136352327729239),(880,1040450275608510671),(888,170427993604127),(893,1823994134176776196),(909,3449113),(911,3514649),(912,3547417),(913,16710942774),(914,3416349),(915,4683326650489069047411050351887272877389692945),(918,3383583),(935,1819512527466643500),(936,1842030525603495980),(939,117660630098006),(951,3547447),(970,3481929),(981,8523395679932775022793),(994,3514711),(1002,1135037963283595461),(1005,3416421),(1006,2535603289261842429467073706270749),(1023,124826092412252981700476978),(1040,15237560108917197619262),(1112,12101519022650443767849),(1151,131407076245681),(1220,122609909473438),(1227,3383639),(1230,3383607),(1244,3383679),(1262,138555109081153),(1265,3416405),(1272,116011228913830),(1279,262470492037476332793191841836),(1306,1531279404348096585),(1309,3383655),(1328,136905708183753),(1329,2040039),(1334,1117002668415320073),(1351,1135037963283595468),(1358,1135037963283333292),(1360,153934379532305),(1362,8412616117598292582454),(1382,11437445230550092947487),(1412,10920940906132697063462),(1413,2040009),(1422,2040023),(1439,9150553435095270719608),(1442,109960826789897),(1451,118760746287240),(1453,108205022599515166275854434),(1479,47189744013587044282383003897085272081),(1483,136352327770232),(1515,2039991),(1524,50583239688200),(1558,107598678076773038438522948),(1584,71637267500358471861739718),(1596,1261144248528338985),(1645,1067478469435760772),(1673,122060556378313),(1689,15839338672),(1700,990910679573217413),(1701,50583239688214),(1706,72241804197143180798927044),(1717,122060556394697),(1728,1860038328989499447),(1763,999917878961578119),(1766,262472003526792244406432153644),(1792,5839167519),(1803,107598678058758090038738980),(1845,136349978959992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676425 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5608b80350029 0x1c41c288850ce6 0xbc43e8a6310fe 0x274445884f110e) (w 0x9dc0538b08810f 0x73403881771082 0x259415b894b09fa 0x9dc23e408d8ace)) (q (w 0xfcc458836308aa 0x1dec17e85270a5a 0x1c7c0c38be90f2a 0x31e403883850e3a) (w 0x26e4c3895710d2 0x254441f81cd0145 0x29e1c28be88147 0x5dc2918b450146))) (q (q (w 0x26c53184fd0162 0x21c2b38083011a 0x31c068807500fa 0x243438089067a) (w 0xb1c000800f013a 0x21e0b6892680eb 0x3c04e800900ea 0x1a0c01a80728013)) (q (w 0x1c5c38e85270a5a 0x5240888d4b1306 0x21a4339838501c2 0x3a40938965028e) (w 0x244434c8033007e 0x2c7401e894312ae 0xd61af809d0112 0x13c400981470271)))) (q (q (q (w 0xe408d40138d32 0x8cc08c84070076 0xe627d810b092a 0x2946b580490179) (w 0x4c59f80770072 0x2c7427d80cb0306 0x2a2009c11f013a 0x13ec48880130ace)) (q (w 0x61a009c09d163a 0x25944ab838500e2 0xe602b8127163a 0x222c4b283410135) (w 0x5201dc0891286 0x1a0c0388673154a 0x4481890510ae 0x298c27e82b91216))) (q (q (w 0x22401c802f0076 0xd7c0098035013a 0xed44ff40158006 0xd640cd83f31306) (w 0xce407484010f2a 0x1c74293852d067e 0x2fa404d81870e32 0x47c0828385022e)) (q (w 0x2444434896500e2 0xbe044894312ae 0x148c0388aa517d1 0xae40588903120a) (w 0x5cc041802f09fa 0xd400980150ace 0x56001809d06be 0x27458e80290025))))) (q (q (q (q (w 0x21c58e80288027 0x2740048317002a 0x644b84009801e 0x260c0578174802b) (w 0x32c2ea81550306 0xa401e807d0056 0x18ca00cc09d163a 0x89c30e81db01aa)) (q (w 0x1c7429187950272 0x25941c2811717d2 0x260c44580bf0186 0x255c2f085d30182) (w 0xa449386870032 0x2a00ccb1d013a 0x3a402281df005a 0x174c01980431306))) (q (q (w 0x255c08f86990bc2 0x2c7400c80131222 0x22404e80150012 0x371c0a24009801e) (w 0x1c9a005c7ab0242 0xf342a989830662 0x31846b5842f0762 0x184c42583350c22)) (q (w 0x24c00380b31a66 0x434386bb042e 0x125427d8987058e 0x25940bf88690a5e) (w 0x5e44458349015a 0x17c56640138006 0x560bc888b01d6 0x154c425871b0e4d)))) (q (q (q (w 0x662178181021a 0x5d40a680590016 0x5404f804b079a 0x14bc07583490026) (w 0x5fc0bc88691116 0x12544b286e9124e 0xb1c00080ad09f6 0x22009c003130e)) (q (w 0x154c41040158dd2 0x18c42bf87170c26 0xdc66d8307021a 0xae00184f50456) (w 0x16740e886c3171d 0x1c5c39287db004a 0x2ec0cb810d0e32 0x184c30f858301ce))) (q (q (w 0x2d431889830caa 0xcd42be84530dc2 0xac2918569033a 0x13d40c0884b14da) (w 0x19b435586bb0956 0x2cc4c380010d0e 0xd2407582c7042e 0x5e4445817f10d2)) (q (w 0x14bc06e402d8006 0x21a40168965005f 0x19b40bc817f1116 0x26404b818e805b) (w 0x26e40b08c2d0dca 0x1c5c2a987db0e5a 0xc1c086857f0e32 0x1b041158d4906fe)))))) (q (q (q (q (q (w 0x1aac29185310a52 0x434380890cda 0x12ac1a480eb058e 0x2e3a019c00309ea) (w 0x157c12381c50142 0x10fc4ce87270de2 0x1c6438b871b0e4a 0x1c41638001021a)) (q (w 0x212c019834901d6 0x261c0c2818110d2 0x255c044802d00e2 0x192c51a40339116) (w 0x1c5c4f1899d008e 0x3ac03881150e32 0xb4445803312ca 0x4c4ab8015124e))) (q (q (w 0x5e400780890012 0x2c740078015124e 0x3c73580088027 0x24c0408622805b) (w 0x21434c81310022 0x51c143839a8023 0x125434c80c50156 0xb9c1094033810a)) (q (w 0xf0c0e487ff0f16 0x1b6c2af85bb074e 0xd651d86830aa6 0xcdc36e8b5b05b9) (w 0x1cb451d8035012a 0x6c38c87170e4a 0xcc0708b3f1542 0xac40c087dd1096)))) (q (q (q (w 0x160c37489270022 0x25944c1852f0d06 0xf8405684fb010a 0x250c33686ab0d76) (w 0x6e4348699023e 0x21a44b2852f014d 0xda429a800c8067 0x58c06b80370116)) (q (w 0x12ac27a815900a6 0x249c0c08a6d0066 0xb400d89570dd2 0x2444445811f0d32) (w 0x2435d800f0112 0x2c740018013062e 0x5540a88b96801b 0x3c009800d163a))) (q (q (w 0x8a4393400d8012 0x10bc224855316ae 0x1844297884b0afe 0x34cc4b28007066a) (w 0x1aec05684fb092a 0x21a44458943130e 0xaa003c003042e 0x60453680330ad2)) (q (w 0x255c2e9809f0c36 0x85c0598a9d000e 0xd2407586ab0d76 0x5c48886e9124e) (w 0x62003c0031116 0xebc02c800b0a5e 0x12c0ba85e912ca 0x255c04f80ad09f6))))) (q (q (q (q (w 0x249c00385e10baa 0x244407583490dd2 0x21a44458943130e 0x29b401940078006) (w 0x604008801f12ae 0x255c042809e8017 0x249c00585e10baa 0x2e5a003c0070dd2)) (q (w 0x3c016800702f2 0x2c7400680890012 0x1c00a8066800f 0x360bc87568017) (w 0x1a9c281802f12b5 0x224004866d1102 0x3c4b88bd7120e 0x34003800b10c6))) (q (q (w 0x272003c0070012 0x3c3748009800a 0x2624689400b800e 0x125431a83350c22) (w 0x604536400d8006 0xb1c059800d01ee 0x85c00486bb09aa 0x5e44458e0112ca)) (q (w 0x34089806c8023 0x3610b81790486 0x255c53683b90061 0x1bc34b8983001a) (w 0x259400889110302 0x249c0bc888b1c02 0x3c00486bb0016 0x385a004c00709aa)))) (q (q (q (w 0x1bec0d081fb0042 0x363a8874f0f12 0x8bc0c180910905 0x69c05b805b006e) (w 0x5ac4ab84950a02 0xe3c020813902ce 0xd7c4ee800300ca 0x1c007891109aa)) (q (w 0x48c01b80ce8023 0xc07c828706d2 0x20a43908aa08027 0x4c31986130dca) (w 0x263c35580f30d0a 0xd24003855d0052 0x140424a80091222 0x249c44581811096))) (q (q (w 0x2a3a00ac00f0022 0x14441440178006 0x184c30d86e51306 0x5429f8569002e) (w 0xa44c786ab0d0a 0x24441a480070aba 0x249c44584950012 0x3da00ac00f0022)) (q (w 0x1c00a895700e2 0x3c44589110012 0x259424f804c802b 0x1c342888b002a) (w 0x263c35589110012 0x3c00889270052 0x3c008892702f2 0xc03d80c88023))))))) (q (q (q (q (q (w 0x16ec1b88354802b 0x9a461686130bee 0x28ec265804f06fe 0xb6c0d587db00c2) (w 0x175438c871713e2 0x260c55081e30b06 0x3641b5806301ce 0x261c0c580370026)) (q (w 0x4e33680ed023e 0x1aac3728613151d 0x12544dc8029131e 0x265c26e849d0b96) (w 0x6044258aa10e2e 0x259407686850aba 0x222c00486291c02 0x5e001800f000e))) (q (q (w 0xd1426880e50025 0x540118017066e 0x22424a850102ba 0x38044b28029131e) (w 0xc41d8817f10d2 0x265c26e849d00d6 0x6044258aa10e2e 0x24008811f0c52)) (q (w 0x222c07686850aba 0x460018007001e 0x255c1d9843f004d 0x265c26e86470022) (w 0x1c6438b87db00c2 0x212c0358aa10062 0x263c43481810cda 0x3b4314802902fe)))) (q (q (q (w 0x1a14044888b0aba 0x250c4c38009000e 0x140034009801e 0x240bc892713ba) (w 0x1040344005801e 0x2f5c26a80550172 0x7cc48140098006 0x3e5eb8723120a)) (q (w 0xadc48d821700b9 0x4ac23789208023 0x36043d8801103e6 0x21fc0f988848023) (w 0x15741a480108027 0x3c37485a10026 0x1a6c531808905a2 0x2f5c35385031616))) (q (q (w 0x1c00280090d76 0x246c07a88fc801f 0x5e400585a101f6 0x1a9c5eb8503001e) (w 0x1c26a80891616 0x10416b400b800a 0x13e4002400f8006 0x1400480068023)) (q (w 0x1f5447f8d328013 0x146420d807f0892 0x125400486bb0027 0x298c00384d50a0e) (w 0x260018011000a 0x1ba405c800f011d 0x1c26a80110012 0x68c0064009800a))))) (q (q (q (w 0xd1c1a1864b1b9a 0xb24167819b0bee 0x1dbc3e28e17185a 0x1fbc3f6873f0fb2) (w 0x35542e4802506fe 0x1aac33681370c26 0x17540e680f3151e 0x23f42e580b90b06)) (q (w 0x79c32980871242 0xf8424a8a610652 0x1c34284d50112 0x4005869b14c6) (w 0x1428184b70012 0x3dc44240018006 0x298c09e892102f2 0x1e443a400d80e2))) (q (q (w 0x242c1dc817905a2 0x1684038800d11fa 0x1453180070002 0x4a000c0090016) (w 0xc5318507092a 0x4f421082b68007 0x1684044800b0d36 0x1354000801d0006)) (q (w 0x2e00380050012 0x242c0f9817901a5 0x168400588fd120a 0x24000801d0006) (w 0x298c00384d50112 0x28bd7000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1027,Z1855,(R u120 Z2791 120)⟩,⟨⟨Z247,Z3971,Z247,Z247⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R u57 Z3003 57)⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,Z1506,(R u112 Z2260 112),Z3330⟩,⟨⟨(R u112 (R u80 Z823 80) 112),Z4149,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,Z1723,Z2488,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u101 Z1892 101),Z2851⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,Z1256,(R u57 Z2070 57),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4072,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1537,Z2325,Z3439⟩,⟨Z899,Z1756,Z2566,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3907,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1338 u92 92) u122 122),(R Z2142 u10 10),(R u64 Z3172 64)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4093,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R u63 Z1563 63),(R u112 Z2367 112),Z3509⟩,⟨Z934,Z1785,Z2637,Z3719⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3950,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1168 85),Z1983,(R u121 Z2944 121)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R Z1391 u92 92),(R Z2195 u44 44),(R u63 Z3227 63)⟩,⟨⟨(R Z749 u16 16),Z4118,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u64 Z1621 64),(R u112 Z2409 112),Z3568⟩,⟨Z972,Z1818,Z2663,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1039 u92 92) u116 116),(R Z1867 u116 116),(R u120 Z2795 120)⟩,⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1224 120),(R u112 Z2048 112),(R u57 Z3013 57)⟩,⟨⟨(R Z559 u76 76),Z4057,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1512,(R Z2273 u76 76),Z3338⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4157,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1728,Z2537,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1079 21),(R u101 Z1898 101),(R u120 Z2901 120)⟩,⟨⟨Z369,Z3995,Z369,Z369⟩,(R u121 Z1274 121),(R u57 Z2083 57),Z3105⟩,⟨⟨Z657,Z4077,Z657,Z657⟩,Z1542,Z2339,Z3456⟩,⟨Z906,Z1760,Z2586,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,(R Z1362 u28 28),Z2161,Z3192⟩,⟨⟨(R u80 Z701 80),Z4100,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u63 Z1572 63),Z2372,Z3517⟩,⟨Z943,Z1797,(R Z2643 u116 116),Z3735⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3958,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1180,(R u101 Z1996 101),(R u57 Z2949 57)⟩,⟨⟨(R u12 Z517 12),Z4037,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u21 Z1458 21),Z2217,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u80 Z755 80),Z4125,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u80 Z1646 80),(R u112 Z2417 112),Z3574⟩,⟨Z983,Z1828,(R u37 (R u21 Z2719 21) 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1057 21),(R u37 Z1874 37),Z2804⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1228 120),(R u112 Z2052 112),(R u121 Z3028 121)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4062,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1518,Z2299,Z3380⟩,⟨(R u85 (R u65 Z868 65) 85),Z1735,Z2548,Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3899,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u80 Z397 80),Z4001,(R u80 Z397 80),(R u80 Z397 80)⟩,(R Z1310 u28 28),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨⟨(R Z666 u69 69),Z4082,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1547,Z2349,Z3463⟩,⟨Z922,Z1765,(R Z2592 u122 122),Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),Z1957,(R u121 Z2936 121)⟩,⟨⟨Z502,Z4022,Z502,Z502⟩,(R Z1366 u28 28),(R Z2168 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u80 Z710 80),Z4107,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1584,Z2380,Z3525⟩,⟨Z954,Z1801,Z2649,Z3756⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3963,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1190,(R u101 Z2000 101),(R u57 Z2953 57)⟩,⟨⟨(R u12 Z521 12),Z4042,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1481 85),Z2221,Z3318⟩,⟨⟨(R u80 Z806 80),Z4130,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u37 (R u1 Z1672 1) 37),(R u112 Z2462 112),Z3603⟩,⟨Z992,Z1841,(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨Z309,Z3986,Z309,Z309⟩,(R u57 Z1242 57),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,Z1527,(R u101 Z2316 101),Z3433⟩,⟨Z894,Z1752,Z2560,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3903,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u57 Z2916 57)⟩,⟨⟨(R Z429 u10 10),Z4006,(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R Z1314 u10 10) u28 28),(R Z2138 u44 44),(R Z3155 u127 127)⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,(R u63 Z1557 63),Z2361,Z3495⟩,⟨Z927,Z1773,Z2615,Z3713⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨(R Z506 u76 76),Z4027,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1387,(R Z2191 u44 44),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z738,Z4112,Z738,Z738⟩,Z1596,(R u63 Z2398 63),Z3560⟩,⟨Z968,Z1813,Z2656,Z3775⟩⟩,⟨⟨⟨Z183,Z3967,Z183,Z183⟩,(R Z1206 u56 56),Z2024,Z2999⟩,⟨⟨Z532,Z4047,Z532,Z532⟩,(R u85 Z1493 85),Z2252,Z3323⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z4143,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,(R u101 (R u65 Z1698 65) 101),(R u112 Z2472 112),Z3616⟩,⟨(R Z1011 u28 28),Z1845,Z2771,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1036 u92 92),Z1857,(R u120 Z2792 120)⟩,⟨⟨Z258,Z3973,Z258,Z258⟩,Z1219,Z2044,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z556,Z4053,Z556,Z556⟩,Z1507,(R u112 Z2261 112),Z3331⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4151,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,Z1724,(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1073 85),(R u101 Z1894 101),(R Z2858 u127 127)⟩,⟨⟨(R Z349 u69 69),Z3992,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1265 121),(R u57 Z2074 57),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z645,Z4073,Z645,Z645⟩,Z1538,Z2329,Z3445⟩,⟨Z901,Z1757,Z2567,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z447 65),Z4013,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),(R (R Z2143 u10 10) u44 44),(R u64 Z3173 64)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4097,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R u63 Z1566 63),(R u112 Z2368 112),Z3512⟩,⟨Z936,Z1787,Z2639,Z3721⟩⟩,⟨⟨⟨Z153,Z3951,Z153,Z153⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z513 12),Z4034,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1392 u92 92),Z2196,(R u63 Z3231 63)⟩,⟨⟨(R u80 Z751 80),Z4119,(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R Z1627 u16 16) u28 28),(R u112 Z2412 112),Z3569⟩,⟨Z979,Z1819,Z2667,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1040 u92 92) u116 116),(R Z1868 u116 116),Z2796⟩,⟨⟨(R Z271 u5 5),Z3978,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1225,(R u120 Z2049 120),(R u57 Z3014 57)⟩,⟨⟨(R Z560 u76 76),Z4058,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1513,(R u37 Z2278 37),Z3339⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4158,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1729,Z2541,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3896,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z378 u16 16),Z3996,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z660,Z4079,Z660,Z660⟩,Z1544,Z2346,Z3458⟩,⟨Z908,Z1761,(R (R Z2588 u116 116) u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3915,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,(R Z1363 u28 28),(R Z2164 u122 122),Z3193⟩,⟨⟨Z703,Z4103,Z703,Z703⟩,(R u63 Z1573 63),Z2373,Z3519⟩,⟨Z944,Z1798,(R Z2644 u116 116),Z3742⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3959,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1182,(R u101 Z1997 101),(R u57 Z2950 57)⟩,⟨⟨(R u12 Z518 12),Z4038,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1464 21),Z2218,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z763,Z4126,Z763,Z763⟩,(R (R Z1654 u92 92) u128 128),Z2421,Z3577⟩,⟨Z985,Z1834,(R u37 (R u21 Z2720 21) 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1878 37),Z2806⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,Z1229,(R u120 Z2053 120),(R u121 Z3029 121)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4063,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1519,(R u101 Z2307 101),Z3395⟩,⟨(R u85 (R u65 Z873 65) 85),Z1749,Z2551,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,(R (R Z1311 u10 10) u28 28),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),Z4083,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1550,(R Z2353 u48 48),Z3465⟩,⟨Z923,Z1770,(R (R Z2593 u116 116) u122 122),Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z1958,(R u121 Z2937 121)⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,Z1367,(R Z2169 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u80 Z711 80),Z4108,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1585,Z2382,Z3528⟩,⟨Z957,Z1808,Z2650,Z3763⟩⟩,⟨⟨⟨Z174,Z3964,Z174,Z174⟩,Z1193,Z2009,(R u57 Z2954 57)⟩,⟨⟨(R u12 Z522 12),Z4043,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1482 85),Z2222,Z3319⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4131,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R u37 (R u1 Z1677 1) 37),(R u112 (R u80 Z2465 80) 112),Z3613⟩,⟨Z993,(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101),Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R u120 Z2838 120)⟩,⟨⟨Z332,Z3987,Z332,Z332⟩,(R u57 Z1245 57),(R u120 (R u112 Z2057 112) 120),Z3052⟩,⟨⟨Z619,Z4068,Z619,Z619⟩,Z1530,(R u101 Z2317 101),Z3434⟩,⟨Z896,Z1753,Z2562,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,(R (R Z2139 u10 10) u44 44),Z3158⟩,⟨⟨Z681,Z4089,Z681,Z681⟩,Z1559,Z2362,Z3500⟩,⟨Z929,Z1774,Z2616,Z3715⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3947,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R Z507 u76 76),Z4028,(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1388 u92 92),(R Z2192 u44 44),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R Z746 u16 16),Z4114,(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1603 u127 127),(R u63 Z2399 63),Z3563⟩,⟨Z969,Z1814,Z2657,Z3776⟩⟩,⟨⟨⟨Z186,Z3968,Z186,Z186⟩,Z1213,(R (R Z2032 u48 48) u56 56),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z550,Z4048,Z550,Z550⟩,Z1496,(R u112 Z2254 112),Z3325⟩,⟨⟨(R u80 Z817 80),Z4145,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u101 (R u65 Z1703 65) 101),(R u112 (R u80 Z2474 80) 112),Z3618⟩,⟨(R Z1013 u28 28),Z1848,(R Z2776 u56 56),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1037 u92 92) u116 116),(R Z1865 u116 116),(R u120 Z2793 120)⟩,⟨⟨Z261,Z3974,Z261,Z261⟩,(R u120 Z1221 120),(R u120 (R u112 Z2045 112) 120),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,Z1510,Z2263,Z3334⟩,⟨⟨Z830,Z4152,Z830,Z830⟩,Z1726,Z2511,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z648,Z4074,Z648,Z648⟩,Z1539,Z2335,Z3452⟩,⟨Z903,Z1758,Z2573,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z449 65),Z4014,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1340 u92 92) u122 122),Z2144,Z3178⟩,⟨⟨(R u80 Z698 80),Z4098,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u63 Z1569 63),(R u112 Z2369 112),Z3514⟩,⟨Z941,Z1788,(R Z2641 u116 116),Z3722⟩⟩,⟨⟨⟨Z154,Z3953,Z154,Z154⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u57 Z2947 57)⟩,⟨⟨(R u12 Z515 12),Z4035,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1393,Z2214,(R u63 Z3237 63)⟩,⟨⟨(R u80 Z752 80),Z4121,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u80 Z1635 80),(R u112 Z2413 112),Z3570⟩,⟨Z980,Z1821,(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1041 u92 92) u116 116),(R Z1869 u116 116),Z2797⟩,⟨⟨(R Z294 u69 69),Z3979,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1226 120),Z2050,(R u57 Z3015 57)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4059,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z1514,(R u37 Z2284 37),Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4159,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1732,Z2544,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3897,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R Z379 u16 16),Z3997,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1288,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z663,Z4080,Z663,Z663⟩,Z1545,Z2347,Z3460⟩,⟨Z920,Z1762,(R (R Z2589 u116 116) u122 122),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3916,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),(R u57 Z2929 57)⟩,⟨⟨Z492,Z4020,Z492,Z492⟩,(R Z1364 u28 28),(R Z2166 u122 122),Z3194⟩,⟨⟨Z704,Z4104,Z704,Z704⟩,Z1580,Z2374,Z3521⟩,⟨Z945,Z1799,(R Z2645 u116 116),Z3746⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3961,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1187,(R u101 Z1998 101),(R u57 Z2951 57)⟩,⟨⟨(R u12 Z519 12),Z4039,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u85 Z1475 85),Z2219,(R u64 Z3277 64)⟩,⟨⟨Z776,Z4127,Z776,Z776⟩,Z1659,Z2426,Z3578⟩,⟨Z989,(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u37 Z1879 37),(R u63 Z2823 63)⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,Z1235,(R u120 (R u112 Z2054 112) 120),(R u121 Z3039 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4065,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1520,(R u101 Z2310 101),Z3410⟩,⟨(R u85 (R u65 Z875 65) 85),Z1750,Z2554,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),(R u37 Z1910 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z406,Z4003,Z406,Z406⟩,(R (R Z1312 u10 10) u28 28),Z2112,(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z4084,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1551,(R u112 Z2356 112),Z3467⟩,⟨Z924,Z1771,Z2594,Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨⟨Z504,Z4024,Z504,Z504⟩,Z1379,Z2170,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z724,Z4109,Z724,Z724⟩,Z1587,(R u63 Z2394 63),Z3545⟩,⟨Z962,Z1809,Z2651,Z3773⟩⟩,⟨⟨⟨Z177,Z3965,Z177,Z177⟩,Z1194,Z2011,(R u57 Z2955 57)⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R u85 Z1488 85),(R u112 Z2250 112),Z3321⟩,⟨⟨(R u80 Z811 80),Z4141,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u37 (R u1 Z1678 1) 37),(R u112 (R u80 Z2468 80) 112),Z3614⟩,⟨Z996,(R Z1843 u44 44),Z2753,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R u120 Z2839 120)⟩,⟨⟨Z333,Z3988,Z333,Z333⟩,(R u57 Z1248 57),Z2064,(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z621,Z4069,Z621,Z621⟩,Z1533,(R u101 Z2320 101),Z3436⟩,⟨Z897,Z1754,Z2563,Z3663⟩⟩,⟨⟨⟨Z87,Z3905,Z87,Z87⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2140 u10 10) u44 44),(R u64 Z3160 64)⟩,⟨⟨Z691,Z4090,Z691,Z691⟩,(R u63 Z1560 63),Z2365,Z3505⟩,⟨Z930,Z1775,Z2618,Z3716⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3948,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨(R Z508 u76 76),Z4029,(R Z508 u76 76),(R Z508 u76 76)⟩,(R Z1389 u92 92),(R Z2193 u44 44),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R Z747 u16 16),Z4116,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1605 u127 127),(R u63 Z2401 63),Z3564⟩,⟨Z970,Z1815,Z2661,Z3778⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3969,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1215 120),(R (R Z2035 u48 48) u56 56),(R u57 Z3001 57)⟩,⟨⟨Z551,Z4050,Z551,Z551⟩,Z1500,(R u112 Z2255 112),Z3327⟩,⟨⟨(R u112 (R u80 Z818 80) 112),Z4146,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,(R u101 (R u65 Z1704 65) 101),(R u112 (R u80 Z2476 80) 112),Z3619⟩,⟨(R Z1014 u28 28),Z1851,(R Z2777 u56 56),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1038 u116 116),Z1866,(R u120 Z2794 120)⟩,⟨⟨Z262,Z3975,Z262,Z262⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,Z1511,(R u112 Z2266 112),Z3337⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4156,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1727,(R u121 Z2516 121),Z3639⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3885,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1076,(R u101 Z1896 101),(R u120 Z2889 120)⟩,⟨⟨Z365,Z3994,Z365,Z365⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z656,Z4076,Z656,Z656⟩,Z1541,Z2336,Z3454⟩,⟨Z904,Z1759,Z2577,Z3672⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2158,Z3183⟩,⟨⟨(R u80 Z700 80),Z4099,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u63 Z1571 63),(R u112 Z2371 112),Z3515⟩,⟨Z942,Z1796,(R Z2642 u116 116),Z3724⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3954,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u57 Z2948 57)⟩,⟨⟨(R u12 Z516 12),Z4036,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1452 21),Z2215,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u80 Z753 80),Z4122,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u80 Z1640 80),(R u112 Z2415 112),Z3572⟩,⟨Z982,Z1822,(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R Z1870 u116 116),Z2799⟩,⟨⟨(R Z297 u69 69),Z3981,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1227 120),(R u120 (R u112 Z2051 112) 120),(R u121 Z3027 121)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4060,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1517,(R u37 Z2287 37),Z3375⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4165,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1734,Z2545,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3898,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),Z1905,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u80 Z396 80),Z3998,(R u80 Z396 80),(R u80 Z396 80)⟩,(R (R Z1309 u10 10) u28 28),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨(R Z665 u69 69),Z4081,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2348,Z3462⟩,⟨Z921,Z1763,(R (R Z2591 u116 116) u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1132 21),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨⟨Z495,Z4021,Z495,Z495⟩,(R Z1365 u28 28),(R Z2167 u122 122),Z3204⟩,⟨⟨(R u80 Z709 80),Z4106,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1582,Z2375,Z3524⟩,⟨Z946,Z1800,Z2646,Z3749⟩⟩,⟨⟨⟨Z160,Z3962,Z160,Z160⟩,Z1188,(R u101 Z1999 101),(R u57 Z2952 57)⟩,⟨⟨(R u12 Z520 12),Z4040,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1478 85),Z2220,Z3317⟩,⟨⟨(R u80 Z805 80),Z4128,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2434 u127 127),Z3579⟩,⟨Z990,(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u37 Z1885 37),(R u63 Z2824 63)⟩,⟨⟨Z308,Z3985,Z308,Z308⟩,(R u57 Z1239 57),(R u112 Z2055 112),(R u121 Z3040 121)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4066,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1524,(R u101 Z2311 101),Z3432⟩,⟨Z883,Z1751,Z2557,Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1102,(R u37 Z1911 37),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z421 1),Z4004,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1313 u10 10),Z2117,(R u121 Z3150 121)⟩,⟨⟨(R Z670 u69 69),Z4087,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,(R u112 Z2358 112),Z3491⟩,⟨Z925,Z1772,Z2604,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨Z505,Z4026,Z505,Z505⟩,Z1384,Z2188,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1591,Z2395,Z3559⟩,⟨Z967,Z1811,Z2655,Z3774⟩⟩,⟨⟨⟨Z180,Z3966,Z180,Z180⟩,Z1199,Z2018,(R u57 Z2956 57)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R u85 Z1490 85),Z2251,Z3322⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z4142,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,(R u101 (R u65 Z1692 65) 101),(R u112 (R u80 Z2470 80) 112),Z3615⟩,⟨Z1001,(R Z1844 u44 44),Z2770,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R u120 Z2842 120)⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,(R u57 Z1251 57),(R u57 Z2067 57),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1536,(R u101 Z2322 101),Z3437⟩,⟨Z898,Z1755,Z2565,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z1931,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2141 u10 10) u44 44),(R u64 Z3162 64)⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4092,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,(R u63 Z1562 63),(R u112 Z2366 112),Z3508⟩,⟨Z932,Z1782,Z2632,Z3718⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3949,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨(R Z511 u76 76),Z4031,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1390 u92 92),(R Z2194 u44 44),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R Z748 u16 16),Z4117,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1606,(R u63 Z2402 63),Z3566⟩,⟨Z971,Z1817,Z2662,Z3780⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3970,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u120 Z1217 120),(R u112 Z2042 112),(R u57 Z3002 57)⟩,⟨⟨Z554,Z4051,Z554,Z554⟩,Z1501,Z2257,Z3328⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4148,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,Z1712,(R (R u112 Z2482 112) u128 128),Z3620⟩,⟨(R Z1015 u28 28),Z1853,(R u120 Z2790 120),Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
