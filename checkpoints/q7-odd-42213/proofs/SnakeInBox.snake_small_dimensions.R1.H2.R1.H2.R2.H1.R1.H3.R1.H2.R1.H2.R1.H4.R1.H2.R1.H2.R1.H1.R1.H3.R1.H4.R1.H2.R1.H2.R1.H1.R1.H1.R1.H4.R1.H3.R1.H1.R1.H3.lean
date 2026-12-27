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
private def s2675166 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136125476) (lf 1826911) (lf 3211631)) (node (lf 113811198697607) (lf 4362592287) (lf 1925347) (lf 11274838056)) (node (lf 10671579287) (lf 99135754491495030974873608) (lf 974935) (lf 123159664394326)) (node (lf 96768366002340) (lf 14295916691) (lf 3440925) (lf 96768366002340))) (node (node (lf 10000343173) (lf 11437512784544503480342) (lf 794717) (lf 9663963152)) (node (lf 99516339626117) (lf 12953559217) (lf 9298226494919463764140) (lf 138550545711156)) (node (lf 811043) (lf 1053962173398220994) (lf 2072701) (lf 983147)) (node (lf 15906250925) (lf 999917328870719638) (lf 3391789) (lf 15906250925))) (node (node (lf 11208417415) (lf 12685107379) (lf 107598678058756990325784612) (lf 117658348077086)) (node (lf 118208171532435) (lf 117111747322053) (lf 130857723101360) (lf 15772155968)) (node (lf 125905424130181) (lf 14027448519) (lf 1024121) (lf 125905424130181)) (node (lf 16040452239) (lf 991329) (lf 3440961) (lf 16040452239))) (node (node (lf 110510650499205) (lf 139101174472891) (lf 1108012517094375590) (lf 14227767331)) (node (lf 981886983818403986) (lf 56630687948871) (lf 2056371) (lf 16912449603)) (node (lf 127005338443943) (lf 123709085556937) (lf 3391749) (lf 127005338443943)) (node (lf 12953460905) (lf 139103322218715) (lf 3391835) (lf 12953460905)))) (node (node (node (lf 1597573) (lf 1387172460931489828) (lf 6376054815) (lf 3252619)) (node (lf 11879456905) (lf 4228309039) (lf 68726792429613) (lf 117659019165736)) (node (lf 15100797085) (lf 936859236700815496) (lf 16577781975) (lf 15772336214)) (node (lf 10994736881380318609442) (lf 12544308438262509879364) (lf 3490079) (lf 10994736881380318609442))) (node (node (lf 13221601413) (lf 135802505322663) (lf 15101305041) (lf 117657408552976)) (node (lf 810733704834072708) (lf 581699) (lf 13503516619794991923246) (lf 116560447045686)) (node (lf 1859747) (lf 14027432133) (lf 114852565098911132447113276) (lf 16912449656)) (node (lf 15906218125) (lf 9076798001593970114710) (lf 3424565) (lf 15906218125))) (node (node (lf 2751537159) (lf 12550824091) (lf 129757741858980) (lf 11274616867)) (node (lf 118209782145159) (lf 117111478853765) (lf 974931) (lf 14227767363)) (node (lf 8412490009117514285188) (lf 13893165199) (lf 991297) (lf 8412490009117514285188)) (node (lf 26941055115281) (lf 14832853147) (lf 3211591) (lf 26941055115281))) (node (node (lf 900799099506311300) (lf 106115557138589) (lf 57731273498665) (lf 15033172003)) (node (lf 10537361557) (lf 113812943986823) (lf 1126035161941164210) (lf 123158724870216)) (node (lf 100617059360903) (lf 14027432081) (lf 3547567) (lf 100617059360903)) (node (lf 1466419) (lf 123709890928845) (lf 3391845) (lf 1466419)))) (node (node (node (lf 1335443) (lf 99517749035156) (lf 123710025162959) (lf 3391869)) (node (lf 12013707411) (lf 106115691372719) (lf 15906676941) (lf 105565196386356)) (node (lf 15101075613) (lf 114362699776136) (lf 1024123) (lf 126458870415456)) (node (lf 1532067) (lf 117112082825364) (lf 3457321) (lf 1532067))) (node (node (lf 7231862348606289805445) (lf 1107989974220161174) (lf 15504023779) (lf 13087506460)) (node (lf 1237015) (lf 1630403) (lf 131407143362735) (lf 12214796342)) (node (lf 55528894308389) (lf 15906480325) (lf 139104127525053) (lf 55528894308389)) (node (lf 7449485359) (lf 8120885321) (lf 3359031) (lf 7449485359))) (node (node (lf 2751602697) (lf 68723570860085) (lf 1892455) (lf 12214255651)) (node (lf 18790662152) (lf 125907840311429) (lf 811059) (lf 15033172035)) (node (lf 30239724216359) (lf 1712209) (lf 8120967233) (lf 30239724216359)) (node (lf 11879702697) (lf 14698569883) (lf 3195211) (lf 11879702697))) (node (node (lf 918828892453732493) (lf 139100905971885) (lf 66527500738633) (lf 1925155)) (node (lf 14832345237) (lf 127008023109831) (lf 8389566517) (lf 117661971955796)) (node (lf 8486322024707295297670) (lf 15101206673) (lf 3457297) (lf 8486322024707295297670)) (node (lf 3959873587) (lf 139103322218653) (lf 3539301) (lf 3959873587)))) (node (node (node (lf 4630585349) (lf 11437260579116744491030) (lf 122609976598687) (lf 3359103)) (node (lf 12013756563) (lf 1581121) (lf 15906480301) (lf 116560312827956)) (node (lf 1335331) (lf 1794253) (lf 16980599003) (lf 138553498501216)) (node (lf 7315365933) (lf 103367511432038389123694614) (lf 3195179) (lf 7315365933))) (node (node (lf 10134560903) (lf 4228358203) (lf 59930162274341) (lf 10940039198)) (node (lf 5838725143) (lf 55530505183301) (lf 15906513073) (lf 109964048269376)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 139104060407996) (lf 95119098552453)) (node (lf 16040468655) (lf 8120868937) (lf 3522871) (lf 16040468655))) (node (node (lf 92918464454791) (lf 68723570810925) (lf 131407143297191) (lf 1597475)) (node (lf 120409073901723) (lf 8412634141899923931268) (lf 2023635) (lf 1925187)) (node (lf 56628540203047) (lf 14027448521) (lf 3227907) (lf 56628540203047)) (node (lf 11879686313) (lf 68725718605853) (lf 3391821) (lf 11879686313))) (node (node (lf 43432789811215) (lf 9298010295745849426076) (lf 893035) (lf 1335416)) (node (lf 17044242358287) (lf 8486430125394151096454) (lf 991351) (lf 14227955796)) (node (lf 10920940888539839889416) (lf 6107619411) (lf 3473689) (lf 10920940888539839889416)) (node (lf 12148170899) (lf 139103053652125) (lf 3457383) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 11363716799950764785700) (lf 6510338079) (lf 3482023)) (node (lf 927837191354310790) (lf 4228341815) (lf 2056427) (lf 13087604776)) (node (lf 10671579279) (lf 110514274869385) (lf 974903) (lf 125358687682646)) (node (lf 92919873962120) (lf 14698602707) (lf 3490077) (lf 92919873962120))) (node (node (lf 11074084997) (lf 93696104730988573316399126) (lf 123710025212113) (lf 10939924496)) (node (lf 117108525670533) (lf 106115624304816) (lf 1957999) (lf 12214362166)) (node (lf 1351843) (lf 1679437) (lf 8389615725) (lf 1925240)) (node (lf 12684992677) (lf 1108007568553951382) (lf 3178801) (lf 12684992677))) (node (node (lf 13355901063) (lf 12685107355) (lf 107598678076771388835266596) (lf 123155906297886)) (node (lf 118209782145171) (lf 125907840344261) (lf 15973613744) (lf 12885884992)) (node (lf 125906229502117) (lf 16040730831) (lf 1024097) (lf 125906229502117)) (node (lf 8781505959783715618958) (lf 991305) (lf 3178821) (lf 8781505959783715618958))) (node (node (lf 110512261111941) (lf 139100906021045) (lf 1108016365720617126) (lf 14228414548)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 1859795) (lf 16913031292)) (node (lf 100616656707719) (lf 14027432137) (lf 3416479) (lf 100616656707719)) (node (lf 11879653521) (lf 139103053766869) (lf 3318163) (lf 11879653521)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 6375989279) (lf 3449251)) (node (lf 7674638247921714299016) (lf 4228309023) (lf 13429720636300764741676) (lf 123156577386536)) (node (lf 12953313425) (lf 936859236700815496) (lf 16577781943) (lf 14362280022)) (node (lf 1433773) (lf 121510330671253) (lf 3211559) (lf 1433773))) (node (node (lf 11074183301) (lf 135801968320663) (lf 123709958095056) (lf 9664659472)) (node (lf 954848892909928580) (lf 680003) (lf 16040911055) (lf 117659958689846)) (node (lf 1351717) (lf 14832771277) (lf 139105067180253) (lf 1351717)) (node (lf 8707709976289488437388) (lf 8120885333) (lf 3473717) (lf 8707709976289488437388))) (node (node (lf 1140924421) (lf 16845856923) (lf 125909249589412) (lf 11275624488)) (node (lf 819742003734659206) (lf 125907571875973) (lf 974899) (lf 14228676692)) (node (lf 8412526037914533249156) (lf 16040845519) (lf 794689) (lf 8412526037914533249156)) (node (lf 35737416572945) (lf 14967070931) (lf 3342663) (lf 35737416572945))) (node (node (lf 15944059559941) (lf 139101174472885) (lf 66527500755017) (lf 15033720928)) (node (lf 12684861595) (lf 127008023060679) (lf 8121131109) (lf 13422649416)) (node (lf 127005875364007) (lf 15101206729) (lf 3383707) (lf 127005875364007)) (node (lf 3691421747) (lf 139103322218709) (lf 3424613) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 123710025162911) (lf 3416479)) (node (lf 14161191059) (lf 106115691372703) (lf 15906676909) (lf 12080144436)) (node (lf 15101075601) (lf 12175328519692063703106) (lf 8389615707) (lf 15033262176)) (node (lf 1053944579064430754) (lf 990909030104334484) (lf 3506473) (lf 1053944579064430754))) (node (node (lf 1006706695) (lf 1107986125593821334) (lf 8634112179769926238370) (lf 117658213859356)) (node (lf 2080563219) (lf 1728707) (lf 1076488969238724782) (lf 138550679928886)) (node (lf 55528088969221) (lf 13758931085) (lf 139105000063196) (lf 55528088969221)) (node (lf 7449600047) (lf 712777) (lf 3408183) (lf 7449600047))) (node (node (lf 4899086345) (lf 68723570860061) (lf 108203214782563847118798918) (lf 12215148598)) (node (lf 17044376608787) (lf 125908377182341) (lf 111830139851395718072385586) (lf 15033983072)) (node (lf 56628003282983) (lf 44535523123217) (lf 3162371) (lf 56628003282983)) (node (lf 12953460911) (lf 16846119067) (lf 3244363) (lf 12953460911))) (node (node (lf 918828892453707908) (lf 139100905971869) (lf 66527500738601) (lf 1335403)) (node (lf 12684861581) (lf 118211393151111) (lf 7852564565) (lf 123159530176596)) (node (lf 1384489) (lf 1728595) (lf 3375385) (lf 1384489)) (node (lf 3691405331) (lf 139103053717709) (lf 3359079) (lf 3691405331)))) (node (node (node (lf 4630618117) (lf 11437512784544503578662) (lf 1008928926708908190) (lf 3383707)) (node (lf 7748434236364146507923) (lf 1441187619047702576) (lf 139104127590605) (lf 117659824472116)) (node (lf 303139) (lf 1695939) (lf 16980598971) (lf 15301804132)) (node (lf 90673421238059478307602444) (lf 122609976533143) (lf 3244331) (lf 90673421238059478307602444))) (node (node (lf 11208302727) (lf 4094124083) (lf 107598678076773038304280644) (lf 10603749406)) (node (lf 5838921751) (lf 55530236715013) (lf 15973843152) (lf 116561118134336)) (node (lf 125905692598437) (lf 1695823) (lf 909407) (lf 125905692598437)) (node (lf 12819226791) (lf 696393) (lf 3350935) (lf 12819226791))) (node (node (lf 110510650499207) (lf 68723570810909) (lf 1108016365720846534) (lf 1335363)) (node (lf 837756402579759250) (lf 8412670172895966150788) (lf 2023603) (lf 1597547)) (node (lf 88859811120685952352403462) (lf 114912858284177) (lf 3252619) (lf 88859811120685952352403462)) (node (lf 12953460909) (lf 68725718556701) (lf 3539279) (lf 12953460909))) (node (node (lf 9961593105863934074886) (lf 1564735) (lf 909419) (lf 16912449571)) (node (lf 34636696870927) (lf 8486466157489704943750) (lf 8121147495) (lf 15772319828)) (node (lf 10920940892388331913224) (lf 6107586579) (lf 3490073) (lf 10920940892388331913224)) (node (lf 12550856883) (lf 8265136760400524181660) (lf 3539303) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 1387172460931489842) (lf 52232909938719) (lf 3359091)) (node (lf 44533509398541) (lf 4228341791) (lf 1941613) (lf 109962437656616)) (node (lf 12819095707) (lf 114912455614601) (lf 7986798647) (lf 126458199326806)) (node (lf 96768366002312) (lf 14430134419) (lf 3359007) (lf 96768366002312))) (node (node (lf 13221568645) (lf 105015642841239) (lf 15101321437) (lf 13087408144)) (node (lf 117110136348821) (lf 1597507) (lf 7449927759) (lf 13087719478)) (node (lf 1368227) (lf 7315497029) (lf 8389501021) (lf 16912449643)) (node (lf 15906218149) (lf 1108003719927611542) (lf 3375413) (lf 15906218149))) (node (node (lf 13356032135) (lf 16845873339) (lf 107598678076773038304034852) (lf 10604183582)) (node (lf 118208171532423) (lf 112713432342661) (lf 15839396016) (lf 138551351017536)) (node (lf 125906229436549) (lf 14966972615) (lf 1024065) (lf 125906229436549)) (node (lf 1450033) (lf 104576584825608357357961242) (lf 3227973) (lf 1450033))) (node (node (lf 110512261177481) (lf 139100906021021) (lf 66527500755045) (lf 14362001443)) (node (lf 1279072875734867994) (lf 118211393167559) (lf 1859763) (lf 116561655005256)) (node (lf 127005875314855) (lf 114912724066449) (lf 3457285) (lf 127005875314855)) (node (lf 12953460881) (lf 121510733455517) (lf 3514795) (lf 12953460881)))) (node (node (node (lf 1335431) (lf 103366241173668) (lf 123710025195735) (lf 3187075)) (node (lf 10134659219) (lf 4228243487) (lf 13429788191944845393964) (lf 11275272232)) (node (lf 15101075615) (lf 110514207752328) (lf 16577650871) (lf 138552827412566)) (node (lf 1532077) (lf 120960574963908) (lf 3375401) (lf 1532077))) (node (node (lf 13221666949) (lf 855784546461073558) (lf 1859683) (lf 10940022812)) (node (lf 954862087519248530) (lf 811075) (lf 16040911023) (lf 123157516910646)) (node (lf 29140078370853) (lf 15906513101) (lf 139105067180221) (lf 29140078370853)) (node (lf 1433647) (lf 712789) (lf 3506485) (lf 1433647))) (node (node (lf 40133315338245) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 12080021539)) (node (lf 963857191810515078) (lf 125908377247941) (lf 1007667) (lf 14362001475)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 8389599297) (lf 8412526040113556504708)) (node (lf 11215908654132681342992) (lf 16846151899) (lf 3457353) (lf 11215908654132681342992))) (node (node (lf 24740957921293) (lf 139101174472877) (lf 66527500754985) (lf 15301640227)) (node (lf 14832345243) (lf 118210990497927) (lf 8121131061) (lf 13422755912)) (node (lf 127005875298439) (lf 123709085524113) (lf 3178761) (lf 127005875298439)) (node (lf 3959857203) (lf 123709890928797) (lf 3457381) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 103366241058964) (lf 123710025097375) (lf 3441021)) (node (lf 10403111059) (lf 864796144299262110) (lf 16980484301) (lf 13087703092)) (node (lf 105563720745104) (lf 1695949) (lf 8389615675) (lf 15772418144)) (node (lf 7315267629) (lf 120960574849172) (lf 3522857) (lf 7315267629))) (node (node (lf 4764803079) (lf 1107989974220062870) (lf 1876069) (lf 10469965852)) (node (lf 2080563207) (lf 1859779) (lf 16040960209) (lf 12885450816)) (node (lf 55528894275589) (lf 15906611405) (lf 139105000063164) (lf 55528894275589)) (node (lf 11879702695) (lf 991319) (lf 3473719) (lf 11879702695))) (node (node (lf 4899282953) (lf 35738221977629) (lf 108203214782563847118798886) (lf 12885426211)) (node (lf 32437673631771) (lf 8412670172896167502018) (lf 2056439) (lf 15301640259)) (node (lf 56628540153895) (lf 44535388905489) (lf 3187075) (lf 56628540153895)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 3293515) (lf 11879702673))) (node (node (lf 17043571204103) (lf 139100905906333) (lf 57731139051561) (lf 1925283)) (node (lf 14832345229) (lf 127008023044231) (lf 7852564533) (lf 125358553464916)) (node (lf 26940786647049) (lf 6107603027) (lf 3408153) (lf 26940786647049)) (node (lf 12282405043) (lf 121510330736797) (lf 3408231) (lf 12282405043)))) (node (node (node (lf 9592613182895642705925) (lf 11437512784544503578646) (lf 1004422578034032798) (lf 3441023)) (node (lf 117108525670547) (lf 12953575613) (lf 139104127590573) (lf 123157382692916)) (node (lf 319523) (lf 1794255) (lf 16846119099) (lf 15436021862)) (node (lf 11879686309) (lf 135804653068439) (lf 3309867) (lf 11879686309))) (node (node (lf 13355786375) (lf 3959840795) (lf 107598678076773038304280612) (lf 13087522846)) (node (lf 47832447049751) (lf 55531042021381) (lf 15973843120) (lf 117660629778496)) (node (lf 99517145063557) (lf 7449731143) (lf 909375) (lf 99517145063557)) (node (lf 16040452263) (lf 991317) (lf 3375425) (lf 16040452263))) (node (node (lf 110512261111943) (lf 68723570745373) (lf 1108016365720846502) (lf 1597603)) (node (lf 981871590655615122) (lf 1630279) (lf 2056419) (lf 983107)) (node (lf 100617059377319) (lf 15101206735) (lf 3293443) (lf 100617059377319)) (node (lf 11879686289) (lf 68725718491165) (lf 3391829) (lf 11879686289))) (node (node (lf 96216999387271) (lf 35738356211743) (lf 1941739) (lf 16912769148)) (node (lf 10551960982613777399830) (lf 1646665) (lf 8121147447) (lf 14228062292)) (node (lf 97318121808009) (lf 14430150867) (lf 3522841) (lf 97318121808009)) (node (lf 12282388627) (lf 9298167940976811278492) (lf 3178861) (lf 12282388627))))) (node (node (node (node (lf 1335429) (lf 1387172460461703204) (lf 6376087583) (lf 3539315)) (node (lf 10035389090457605750792) (lf 34638307647519) (lf 68726792429645) (lf 116559507521576)) (node (lf 10671546511) (lf 114362699792580) (lf 7986667575) (lf 14362173526)) (node (lf 96768365985928) (lf 1744981) (lf 3440927) (lf 96768365985928))) (node (node (lf 11074117765) (lf 105015642742935) (lf 15101321425) (lf 116557896908816)) (node (lf 117110136283269) (lf 565315) (lf 7449927727) (lf 109963377180726)) (node (lf 1466531) (lf 100344827939109294114897932) (lf 8389500989) (lf 16913358972)) (node (lf 15906349229) (lf 1108007568553853078) (lf 3391797) (lf 15906349229))) (node (node (lf 1122313) (lf 16845889723) (lf 129757741859012) (lf 138549069316126)) (node (lf 118209782210711) (lf 125908377215173) (lf 958515) (lf 13422362691)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 991329) (lf 6641602578041397330052)) (node (lf 26941189333009) (lf 14967087323) (lf 3293509) (lf 26941189333009))) (node (node (lf 756683911430455428) (lf 106115557138605) (lf 57731273498697) (lf 14362632278)) (node (lf 1279072875734867980) (lf 127007486189767) (lf 1728691) (lf 117661166649416)) (node (lf 127004935774343) (lf 15101206733) (lf 3514795) (lf 127004935774343)) (node (lf 7084346957107568115856) (lf 139103053766813) (lf 3375461) (lf 7084346957107568115856)))) (node (node (node (lf 1597575) (lf 103366241173652) (lf 123710025195679) (lf 3219847)) (node (lf 10403094675) (lf 106115691405495) (lf 16980484325) (lf 138549740404776)) (node (lf 15100780689) (lf 114362699792520) (lf 991337) (lf 125359358771296)) (node (lf 1532079) (lf 120960574963860) (lf 3408169) (lf 1532079))) (node (node (lf 13221798021) (lf 1107989974220161190) (lf 6913040483) (lf 10469531676)) (node (lf 954862087519248516) (lf 1614019) (lf 16040714415) (lf 12214689846)) (node (lf 55528357437477) (lf 14832738501) (lf 139105067049149) (lf 55528357437477)) (node (lf 3288719399) (lf 794711) (lf 3522869) (lf 3288719399))) (node (node (lf 2751537157) (lf 1548349) (lf 129757741613220) (lf 12080930868)) (node (lf 188425) (lf 117111747289221) (lf 811091) (lf 14362894422)) (node (lf 1368103) (lf 8781650092566125265038) (lf 8389402689) (lf 1368103)) (node (lf 106114751783081) (lf 14967070875) (lf 3162443) (lf 106114751783081))) (node (node (lf 42333143965709) (lf 139101174472861) (lf 57731273269289) (lf 15435874339)) (node (lf 12684861589) (lf 127007083520135) (lf 8389566565) (lf 138551887888456)) (node (lf 8486285992611741450374) (lf 14027399313) (lf 3326223) (lf 8486285992611741450374)) (node (lf 3557187603) (lf 139103322218701) (lf 3506533) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 1499191) (lf 122610245099679) (lf 3539325)) (node (lf 14161207443) (lf 860289795624386718) (lf 16980484269) (lf 109963242962996)) (node (lf 123155906789520) (lf 1679555) (lf 8255135803) (lf 15033368672)) (node (lf 4094009381) (lf 1761367) (lf 3162411) (lf 4094009381))) (node (node (lf 4765048839) (lf 9076653868811560468630) (lf 59930430971941) (lf 10603487262)) (node (lf 3691241495) (lf 1613893) (lf 16040960177) (lf 13087801408)) (node (lf 99517413531813) (lf 15906480269) (lf 139104999932092) (lf 99517413531813)) (node (lf 12819243183) (lf 794709) (lf 3506487) (lf 12819243183))) (node (node (lf 79791760605864921497911300) (lf 33538661785629) (lf 108203214755541699262988326) (lf 12886237248)) (node (lf 50029859676187) (lf 7822338331541218279556) (lf 2023651) (lf 15435874371)) (node (lf 56627600613383) (lf 123709085573321) (lf 3195139) (lf 56627600613383)) (node (lf 106114751766697) (lf 1810525) (lf 3342667) (lf 106114751766697))) (node (node (lf 25840603766799) (lf 7084401006900703232156) (lf 66527500509225) (lf 983075)) (node (lf 1302559) (lf 7896134315035445444742) (lf 7852433461) (lf 126458065109076)) (node (lf 10920940892388331929636) (lf 5704933395) (lf 3424537) (lf 10920940892388331929636)) (node (lf 12550840499) (lf 139103053717661) (lf 3424615) (lf 12550840499)))) (node (node (node (lf 9463472261) (lf 11437512780695877238806) (lf 1843297) (lf 3539327)) (node (lf 117110136283283) (lf 12953575601) (lf 139104127393965) (lf 12080578612)) (node (lf 417827) (lf 1794243) (lf 1135045110511911098) (lf 138553901154406)) (node (lf 12685025453) (lf 1108007568553951430) (lf 3326251) (lf 12685025453))) (node (node (lf 10134610055) (lf 12819341499) (lf 107598382910851810972958756) (lf 116558836432926)) (node (lf 100615985488019) (lf 97926090784102505085681668) (lf 130857723101360) (lf 123158187999296)) (node (lf 125906229469349) (lf 100949364644900102929432590) (lf 14093861976347205419070) (lf 125906229469349)) (node (lf 16040583343) (lf 794697) (lf 3408193) (lf 16040583343))) (node (node (lf 92918464454789) (lf 106115557187765) (lf 1071983720075411622) (lf 13422362659)) (node (lf 981886983952629915) (lf 43435608825863) (lf 2056403) (lf 1597560)) (node (lf 96218610196615) (lf 14027448465) (lf 3350935) (lf 96218610196615)) (node (lf 106114751733905) (lf 123709890978005) (lf 3539287) (lf 106114751733905))) (node (node (lf 113809185431687) (lf 4362592311) (lf 1958123) (lf 105564391079976)) (node (lf 10551960982613777367054) (lf 40136939708425) (lf 974951) (lf 138552693194836)) (node (lf 792726454291169416) (lf 14698586323) (lf 3391773) (lf 792726454291169416)) (node (lf 1482805) (lf 9298154428528259072156) (lf 3309933) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8b611684db0469 0x17a211ac1f50461 0x13dc10245e98c26 0x186c2d8472b83d6) (w 0x184630986108e5b 0xc84039807f0115 0x123c01682d880ff 0x1464299838d071e)) (q (w 0x23c06d472f86fe 0x137c1c740e981d2 0x872399c5330e63 0x186239ac0bd03d6) (w 0x13641d347378c36 0x104417283a18742 0x1ce61648390874f 0x1cf626f873b814e))) (q (q (w 0x14ca39fc2550409 0x10bc229474189aa 0x15fe309857e8e87 0x1c5c322810d0d85) (w 0x15ac30c853e8e8b 0x16fe30985be8c33 0x134a2e8c60f0ba1 0x16a2302c56b0c0a)) (q (w 0x1cb42d245a98c16 0x177630985dc8e8f 0x16fe14d85bf0b4d 0x143411847498402) (w 0x1d3617583a48e97 0xe823a7c2c10719 0x1194387475185da 0x1d5639685bc8ea7)))) (q (q (q (w 0x131c2e085a90411 0x83a2e0c7490536 0x75c0c9474989b6 0x1d5e160839483af) (w 0x81a2d8c5b10435 0x131c100475983d6 0x123c29c42018412 0x159e2b385828413)) (q (w 0xc4c2ce85e30ba9 0x58c11945838312 0x1d762a187288eb7 0x1d7e04f81f9041d) (w 0x523b0c1e10545 0x9ac29b476385da 0x6242af859e8ecb 0x167e1be838e8abf))) (q (q (w 0xe3a3b3c2730a6d 0xca4187476987ee 0x6740c9476b861a 0x1dbe30985a68edb) (w 0x1b7e33c86df0029 0xfe43b8c4950a71 0x1dd62f285ac8ee7 0x8b23bbc2ed0749)) (q (w 0xac43b1477982ba 0x48c09281828ec7 0x1df624285388ef7 0x17ca3bfc40d0ea1) (w 0x179e2f387818c36 0xf523c1c48f0975 0xfbc21547858a32 0x16762ce81888f0f))))) (q (q (q (q (w 0x1d9a3c4c5490d7d 0x764262478b87e2 0x158c2d9478d892e 0x1d640f585a7043a) (w 0x522b1c4fd09da 0x8ca31cc6390c7a 0x7840c2463d8a1a 0x16a62d486148eb3)) (q (w 0x1d5a30ac60b0c29 0x184c2c7475787ea 0x15a42ef45a78b4e 0x112a1ccc5b90732) (w 0x147427445df858e 0xc4c2e886008a3b 0x18242ac44a98952 0x1806000859b0ba3))) (q (q (w 0x1e3e13182710325 0xc4c00085d10ba5 0x1e460f582028ba3 0x111a3c9c1f50421) (w 0x7ac10d47958936 0x64a3ccc5030f2f 0x13a213ac26504ea 0x7ec0c9479b83f6)) (q (w 0x1e6613f87988f3b 0x1e7e26181a10975 0x128239ac5070e69 0x15f23cfc4bb0f3e) (w 0x1564000457d8ad2 0x15ac2d845598ab6 0x6ec0da82a28ab7 0x130c19684a08ad7)))) (q (q (q (w 0xe0c28e45b1897a 0x5ac3ce82308a3b 0x7d4106479d824a 0x1e8e12384e88f43) (w 0x16e22cac5690b29 0x15a42d745b98ad2 0x16be30081888ad3 0x622300c1430f41)) (q (w 0x174c189459b8b36 0x97e12f81928ba7 0x83a3d2c5e90b1d 0x13dc10347a78346) (w 0x173630185cc8f53 0x8823d5c49d0891 0x23d6c503016e 0x1eb22a9c5550aa6))) (q (q (w 0x180c2c845558516 0x15de30585768b23 0x8623d7c1fb0499 0x87a10cc2210996) (w 0xb4c225422183d6 0x15ec3ba82048997 0x1ec616983948eeb 0x1ece1c081fd09d1)) (q (w 0xe8a3dac61b0b19 0x99c12f47b786fa 0x1ee63a3820484bf 0x1eee22583310891) (w 0x10f23dec37d0721 0x2aa3dfc20709a2 0x67410647c1811a 0x6860d0853509c2)))))) (q (q (q (q (q (w 0x1f0e06a80d70b05 0xa523e2c1110c69 0x33214ac18b031a 0x17aa3e3c0050006) (w 0x10441cf45eb8c2a 0xe0c206839e8c2b 0x30c1c283a48f93 0x30c36f47cb8a1a)) (q (w 0x7dc0a4820c8f9b 0x11411947cf831a 0xac36f47d18086 0x7d410787a1011a) (w 0x129425385828fa7 0x1f561ed87c4894b 0x11723ebc36b0621 0x53c22a47d98862))) (q (q (w 0x14fc26682228fb7 0x182c301861d0b6a 0x88e22a85f70bf2 0x4bc29485eb0879) (w 0x17ba266c4ef0912 0x35c07245eb8bca 0x17e630185f88bdf 0x17ca266c25d0999)) (q (w 0x1dc3e145f38f6a 0x1d403b85ae8c3b 0x3f407f80d501a6 0x17b630185ec80eb) (w 0x64a3dac4e1041d 0x23411a47dd851e 0x123c29a47df8a16 0x1f8e2a0870c8fc3)))) (q (q (q (w 0x1bba3f2c5410dfd 0x150438f46ef8a82 0x1ace2a086b28e3f 0x8423b6c1b70ed9) (w 0xdac26147e789ca 0x1fae19b80728fd3 0x394073806d0f85 0x1fbe20683a08fdb)) (q (w 0x1dc3e1825d0fd9 0x161c07f80fd00f2 0x151436145818b02 0x1fc60a282108b0f) (w 0x8ca3f9c1bd045d 0x6ee0fa82350376 0x11523fac5410d89 0x142c11a47f7885e))) (q (q (w 0x1e9e3d382108ff3 0x5223fdc42f08ad 0x1ff61088391058e 0xc3a2f3c5e70881) (w 0x17ac2bd47ff86d6 0x20061d986ec8bd7 0x19f22fbc60b0bed 0xfac1c7460b8a82)) (q (w 0x9b413081929007 0x62c0c78278900b 0x2026218845a900f 0x1132405c2ef0ffd) (w 0x147a406c53309ba 0x11fc259451f8906 0xbee15882fa88ff 0x10ca17cc2b105f1))))) (q (q (q (q (w 0xac417b4433856a 0xb5615782d485ef 0xb5a16dc2af05b5 0xabc16c42d7855e) (w 0x5c6092817085b3 0x12820b7c12502dd 0x48c0a444a188fa 0x51e09181468293)) (q (w 0x5320a5c1230295 0x48c3b6414d8246 0x123623c848c8967 0x56a245c4790915) (w 0xaa4171415b823a 0xafe15382be85c7 0x1e720d0c2710341 0x6443e7476d8a16))) (q (q (w 0x1cbe18f872e8f3b 0x88a252c47b0949 0x3c03f42238a0a 0x15762ae800080ff) (w 0x72000c5570001 0x159400e45578ac2 0x15862cb8188803b 0x66a0c4c5990311)) (q (w 0x173c189419b8b42 0x165e2ea83128acb 0xc9a189c5d70625 0x176c19f43278bb2) (w 0xf162f083c4867f 0x1612269c60709a5 0x184c2ab45858c36 0x66e309819a8aaf)))) (q (q (q (w 0xf12193c613064d 0x180c2b843c58c26 0x76301801c8ae3 0x16222bdc5e50af5) (w 0x18342b045898bca 0x159630685648ac3 0x622000c60f0001 0x18242e241898c1e)) (q (w 0x16862f185c68b33 0x165a2aec5e30ab9 0x16ec2b745978bc6 0xc6e18d80148adf) (w 0x52159c2b30029 0x196400a42af855e 0x171636d80148b77 0x52152c2a50029))) (q (q (w 0xad400a42b18562 0xc5e18b8014856b 0x5218fc31f0029 0x1b2c00a45c78d06) (w 0x175635b80148b9f 0x522ebc6e30029 0x1a9400a45d98d9e 0x178636980148bb7)) (q (w 0x522f1c6950029 0x18c400a45e58c4a 0x4e0098320802b 0xc82301c65d0641) (w 0x3c19040098012 0xc8633a8602801f 0x16ea219c1290865 0x19cc2e245bb8232))))))) (q (q (q (q (q (q (w 0xa9632d82a48b8b 0x171a15ac1290569 0x198c2e745c78c96 0x175632b85d48b9f) (w 0x17622ebc67d0bad 0x194c2ed45d98cce 0x178633585e08bb7 0x17922f1c64f0bc5)) (q (w 0x18b400a45e58c46 0x180e3b6822c802b 0x1fa303c3190e5d 0x4c43df407f8006) (w 0x111609884448c13 0xe541c082c90565 0x16ba306c3eb071e 0xc42307c1ef03da))) (q (q (w 0x1b7a309c36b058e 0x1c8c004800f0026 0xdac16583108c37 0x189628584608c47) (w 0x1b92316c28b0e69 0x160a318c3ab0762 0x110423c8195064a 0xd54193464b887a)) (q (w 0x121c1ee82b900de 0xc9e09e82108573 0x3fa1aac35d0855 0x3fc03c80fd0c3a) (w 0x7ac3dc87348c3b 0x1bf232cc27d0ca7 0xac106465d876e 0x19d63ce81f70ce7)))) (q (q (q (w 0x17422e1c5c3057d 0x16ba2e8c37706ea 0x5220abc15302ae 0x834107802b034a) (w 0x1a0e29c853709c2 0x19d60fb8675041d 0x1fda34ac4df0749 0xa4c11846a582aa)) (q (w 0x191428681f5018e 0x146c29b46b78d62 0x1b3e19980728d97 0x115a369c02f05b1) (w 0x29c15246db82aa 0xba418446e3813e 0x1db6197861a8e5f 0x1e761fb80a5071d))) (q (q (w 0xe3a3dfc3f30e9d 0x105c30d47cf814e 0x31c1d1880f8832 0x20461be87bf0a1a) (w 0x2400780130ba9 0x205605b821c9027 0x1b7c3a8c0c50ea1 0xe341c782c9013e)) (q (w 0x3143bb481786fa 0x206602380d08eef 0x206e06080c50dbd 0x12323e6c0c90f99) (w 0x159623c85650bfa 0x7360e685610b45 0x168e28482eb073d 0x83a246c1950919))))) (q (q (q (q (w 0x46c0bc481d83ea 0x6bc3fb481f823a 0x9ac40e41b18362 0x2086217843a8fef) (w 0x14da411c26b0f41 0x2096135821309c2 0x1fea413c37d0725 0xbc15744fb89f6)) (q (w 0x20a624b81488ff7 0x8d2415c37d0e99 0x48c3fd482d8a1a 0x1b0636088128ff7) (w 0xac2409c0b7043d 0x17fc245482f8026 0x5ac22e45978b2e 0x3c2ec45ff895a))) (q (q (w 0x1c2638480130012 0xa8a418c2910545 0x20c04548338526 0x14343e683a2906b) (w 0x27c3d387fc906f 0xe923fec73b03f2 0x20e628682ed0192 0xe441e782e50ed9)) (q (w 0x27c04d87cb071e 0x20dc41c86df0186 0x20ee1be873b03ea 0x20f640d880f0741) (w 0x20fe2a3854b0d85 0x1bb2420c5050d49 0x1db2421c547077e 0x27c04d83910792)))) (q (q (q (w 0x136c17282ed0dbe 0x205c40d87b70742 0xedc37e837d0e76 0x100420186450edb) (w 0x205e42185470e16 0x11a4352833d08ad 0xcf60aa8505085e 0x7c40f982870b5d)) (q (w 0x7c605b88130432 0x4bc0bb81950879 0x17a440981f1098e 0x17ec2fa85b90b2a) (w 0x1ac441d865c83e3 0x8661be85a283e7 0x172c07f856f00f5 0x129c2db82e30b12))) (q (q (w 0x88c2aa833d08ae 0x1c74217815503e2 0x1bf432282190516 0x19dc1db80cf0eda) (w 0xbf438d86dd0e42 0x210c40b81f30a06 0x12402785470e16 0x41c045407b80a2)) (q (w 0xc01483a90196 0x186c16d8383000a 0x130c26284ab0662 0x142417582190616) (w 0xdbc03d84690e3a 0x11c028862b03ca 0x210c0f982170e36 0x1ee2a3870b107e)))))) (q (q (q (q (q (w 0x118422d81bd0325 0x14dc24b84dd0a36 0x15ec06842238a72 0x129e2aa85b7050f) (w 0x86405b871d02aa 0xedc3b686fd0c8a 0x1c2c0f9807b0e16 0xc3a03dc8430a8e)) (q (w 0x128c29f44c785d6 0xd641b1861a8adf 0x18d406980008b2b 0xb8c3ce80fd0b92) (w 0xcf422b87290b12 0x15540f885430b6e 0x55408586450516 0x131c38e8469085e))) (q (q (w 0x144067862b06de 0x19dc023804f0092 0x140c17e86dd0e42 0x1c2c1db86fd06fa) (w 0x130c0f280668093 0x106c263834b0072 0x9ac11183e30b2a 0xe9440d85430e52)) (q (w 0x19e420f850905d6 0x33e1be873b0e46 0x42e32280b7094d 0x150c39487bf101e) (w 0x124067871d02aa 0x7cc1db86fd06fa 0x20fc421881700f6 0x151c385871b02e6)))) (q (q (q (w 0xe4419782d88093 0x1404f807b871e 0x7c628d8534819f 0x32a0f9c4970a69) (w 0xede1d1839f0086 0x1632253c00f0ff5 0x1e94220455b8ab6 0x16be08d8121103e)) (q (w 0x64a2e5c57701a1 0x8322fac1db03a6 0x1182352c1270246 0x20ba3b6c3a909c6) (w 0xac23cec2e505da 0xdf439d47a5813e 0x206e1628310902f 0xc1a219c4810865))) (q (q (w 0xc1a240c30f004a 0x27c1c8482f85b6 0x19ce339820e9077 0x18416283650611) (w 0xbb406483a0858b 0x21161c282b286cb 0x14d433988290419 0x872414c4d509b6)) (q (w 0xb6213ec0b704fa 0xdc17148478662 0xb8e0ae822e806f 0x1a3a424c2c70291) (w 0x1524346484b8a82 0x213e2128536909b 0x14ca428c3eb0729 0x12442624853891e))))) (q (q (q (q (w 0x215e2a3868a90ab 0x21661d1834505f1 0x1122424c2c91091 0x112242dc4930286) (w 0x10c4223485d8862 0x1fce0df87f290bf 0xe52430c37d0749 0x1040b748499092)) (q (w 0x2196270853290c7 0xe32433c37d0719 0x21241084869858e 0x12ce14784b29093) (w 0x21ae11681b502dd 0x14e2259c4b30f41 0xdac262486d87d6 0x21c6064886090df))) (q (q (w 0x21ce20883570855 0x1f7615188310fb9 0xe3a43ac27f0439 0x1b8243bc38d005a) (w 0xdac21548798eca 0x21f62a086e090f7 0xf241e9854110f1 0x21fe2a086dc90f3)) (q (w 0xe34047802d0151 0x9bc1e483d1071e 0x1b841de86c90a6e 0x21e41e483d310fe) (w 0xb241ca43d18dba 0x93c10248798146 0x1b4243fc6e10a6e 0x11c421d48818a8e)))) (q (q (q (w 0x121424786d509d6 0x1ad2441c2ad054e 0x152436e48858a92 0xf461e886b5110f) (w 0xa92444c2e708b5 0x382445c0130012 0x21f2134c24304d2 0xfac440488d87d6)) (q (w 0x22460d28146911f 0x1b6a3a6c5090e99 0x14da36dc2ad0552 0x4f4152489384de) (w 0x2256107821503f2 0x7e4070878b1101 0xf4410984e103ee 0x2144364489784d6))) (q (q (w 0x1fec1e083bd0da2 0x226404c820e9133 0xb1c1c8409984d6 0xf0c36486c71133) (w 0x43406f489b877a 0x21f404c8896913b 0x1b241be86cc8133 0x225e1de83b51136)) (q (w 0x28407082490ce5 0x26404782a504d2 0xef4364409987a2 0x14da124c0a30143) (w 0x92c2a086e1111e 0x92407080ad0486 0xf4404782a5011e 0x9bc43e42498132)))))))) (q (q (q (q (q (q (q (w 0xfdc39885368497 0x92e12585410dc2 0x137c2f8856910fd 0x1ccc1c786c71106) (w 0x7ac32d83eb0c1a 0x9a6440852109da 0x17b4291850f0875 0x8142d285ab0c0a)) (q (w 0x18bc13486e104b6 0xab415382ab0496 0x13b435181eb09fa 0x92436a80990d26) (w 0x926240882e8133 0x92e437836b092a 0x28204cc0990141 0x2272134c48f10da))) (q (q (w 0x1b84134824304de 0x2642a386d10a82 0x110a04cc88507a2 0x15a42f842698bd2) (w 0xe8c1a283a4854b 0xab60f58814854f 0x1b721a2c5450dc1 0xa2c15640998132)) (q (w 0xe7c02183a2855b 0x31417983a087a3 0xfbc06e800f0877 0x16da287c00b07e2) (w 0x123c22445238b12 0x18be16b844a8c1b 0x135416c83310a65 0x123c24a82d88e63)))) (q (q (q (w 0x20be1be87be902b 0x38628d83d301c1 0x1b721e9c3590621 0x43406d487f8a8e) (w 0x1ad4441c5370486 0x21fc36883eb110e 0x221e04c800b01c2 0x1b7444383ab0d91)) (q (w 0x152408886b4910f 0x21fc36886dd110e 0xf3c20980dc910f 0x2c0708882879f) (w 0x3841e4850e81c3 0x2c36c8111079e 0x1b7444386cd110a 0x26643f86d10132))) (q (q (w 0x38626a84df07a1 0x3f607e85230439 0x8121e4c4130ea1 0x26443e43cf83d6) (w 0xdf443440998dba 0xe9c3bf800e8a1f 0x17ec2dc85548a47 0xc3a2fdc6db02aa)) (q (w 0xb0417685230072 0xdf41c7838d0dc6 0x1b1c36486cd06d6 0x1b641e183bd076a) (w 0x1b461c0838e8a47 0x7c236dc00f1115 0xfac1a241f1891e 0x1b6e36c86da868b))))) (q (q (q (q (w 0x1b3410c85fb0dad 0xef41da86c70d92 0x1094086863b0786 0x11cc351852309fa) (w 0x17ee36a8681110a 0xc1c02e838b1129 0x12bc1a3825f0ffe 0xd143cf86db0d6a)) (q (w 0x1b241f583df07d2 0x10a436c865b077a 0x1b1a1a2c5230bf6 0xd161a285238786) (w 0xc1c01e86e3112d 0x2841b58613058e 0xd161a283c30d8e 0x130a2fdc40d0f09))) (q (q (w 0x2234050465b895e 0x10ac1ab85228d03 0xe6431646b58d02 0x104431d86cd017a) (w 0xaa435a8401082a 0x2f634984fd0556 0x1504370882f0a45 0xed4366840d0db6)) (q (w 0xaae3518345017a 0xe341ccc4df0a65 0x1e12291c329065a 0x21f429186db06fe) (w 0x26405e82ab0856 0x26635183450d02 0x2f628482eb08c5 0x220436e80990141)))) (q (q (q (w 0xb1c18340998dba 0x12f2050c2e506b2 0xe0c1d142ab895e 0x148e2718446868b) (w 0x138c2258891088d 0x18ee28682368c5b 0xe32340c3c70835 0x594119469387d6)) (q (w 0x1ad603083088d47 0xc1c240833105b5 0x2400985ce8d8f 0x211236ac6fb001e) (w 0x14241d083a305ea 0x75e0e781d68daf 0xbea36cc50b045d 0xc1c1888347007a))) (q (q (w 0xb41c582da8db7 0x1b8e284882a8dc3 0x51a3a8c50b0f35 0x111c0d1877f805e) (w 0xf841c185fa8f0b 0xd5c1b0800e8bf7 0x9c00f817e8f37 0x183e3078204803f)) (q (w 0x20ae26e826f0a69 0xc9a3a7c3e90e9d 0x3243ad4327814e 0x21162a086768eb7) (w 0x195243ec5470ced 0x82c259887f8a92 0x19a2259c1850306 0x1fdc33d48818a8e)))))) (q (q (q (q (q (w 0x220e2a485410caa 0x1952442c5410cf5 0x153612f867b0a9a 0x4fc0c984330f45) (w 0x1e8e3388119026e 0x221e0fa823f0419 0x64c10682710a99 0x46404987a3110e)) (q (w 0x59411a81bb0ce2 0x153633b81f50466 0x221c0c9819f0ce5 0x16ec09e8021030e) (w 0x6ec11a81630a9a 0x7d433881190466 0x4f401081828a9b 0x16ec01c84b28307))) (q (q (w 0x19dc33882270306 0x78432a44b3811a 0x221e1de86608f47 0x8bc02085bb064e) (w 0x7d42a6808d0966 0x15243d143278cee 0x60c2dd8039030a 0x19dc193808d0456)) (q (w 0x4dc0f087dc8307 0x8ae33881190416 0x83412f82910ef1 0x7d433881190456) (w 0x220c33b887f0306 0x205c2dd41838cee 0x199433080c90186 0xf0c1da83bd0cbe)))) (q (q (q (w 0x5ac3ec422b8cee 0x12ce11581ba864f 0x14342a6c3b50cc9 0x64a259c6770966) (w 0x123c0f884490286 0x12cc33881190f1e 0x19bc239866d0862 0x60c324867708da)) (q (w 0x1e72259c677110a 0x13ec33747a3881a 0x13ee08e82dd05d6 0xc4418782b70bce) (w 0x179e27581210236 0x19dc2f3836d1101 0x17cc40f47d98966 0x1842dd87cb09f6))) (q (q (w 0x19dc3ec804700b6 0x13ee25981830c92 0x205c1be883900cd 0x60c33b83bd0cc2) (w 0x1edc3d1830c8be7 0x198415b8361102e 0x8ac02885af0cd2 0x17cc2f383c1077a)) (q (w 0x19b427584fb0c42 0x192433b86710232 0x60e28684b30306 0xb1c43484230621) (w 0x19a4330837d0f6e 0x19dc1e083bd0456 0x19820c1c1830a1a 0x1f2c1de83031076))))) (q (q (q (q (w 0x16c03085bb070a 0x60e33b81830be6 0x60c115c3c30cbd 0x60e33b854d0cee) (w 0x4fc181c48f10b9 0x11c4235866d0cde 0x11ae1f585328847 0x16ea238c4e70421)) (q (w 0x12ce004800f0026 0x19bc2dd805d1015 0x11cc232809f0c92 0xdf440b866d1006) (w 0x1922232c3eb0a1e 0x18da211c42308ee 0x10ac20a85b91026 0x10fc3cd800f0be2))) (q (q (w 0x27c15b866d0b76 0x200c34988690f7e 0x121426f85190e7a 0x4741f5886d0eca) (w 0x48408d8671023e 0x9ac0c1865109fa 0x8ac44385490caa 0x16cc27582688457)) (q (w 0x1a4c10f866d056e 0x199426f80bb10d2 0x21b42328765090a 0x46c08f811d07d6) (w 0x60c32884fd0242 0x197c2a4865504d6 0x19dc443822b0846 0x60e0a187aa823b)))) (q (q (q (w 0x47633b811d1101 0xb5a115c37d1131 0x47444242698662 0xe043fe411d8cee) (w 0x11741a382f68847 0x119609c8186887f 0x19b223bc24f0ef9 0x110e15b84850886)) (q (w 0xc9a27dc3b50ced 0xa4411643278a16 0x12ce33884b289fb 0x153624a83670989) (w 0x130c24b84af0325 0x1534259835d098a 0x4642a486550bea 0x146428d86770ce2))) (q (q (w 0x21a422185328233 0x197c1be83eb071a 0x4841de83c30cc2 0x16ac2f684fb0cca) (w 0x47c33b84ed040e 0x21f433481190236 0x200a08cc11d0c9a 0x46433d411b86fa)) (q (w 0xcbc3704119908a 0x47e2868870823b 0x181a090c50d0eb5 0x13d4222444387c6) (w 0x108e0088422888b 0x2122259c4f50c11 0x1405744fb8f4e 0x135c23140ad815a))))))) (q (q (q (q (q (q (w 0x11a442040af88be 0x33e1c080ce88bf 0x118e346805d0dbd 0x110209bc1371045) (w 0x16be217813109ea 0x1d9a253c013094d 0xfdc05282730f6a 0x7ac2b482068b77)) (q (w 0x6cc2ad81768bcf 0x55428284690362 0x1dbc10341b188be 0x4c40f584f50b1e) (w 0x144c1bb84d28367 0xc94246855d057e 0x10f4325801905fe 0xd42f385f10882))) (q (q (w 0x17f40d9817902ee 0x13d42ce85610b42 0x115c19e82170132 0x10bc282815508d2) (w 0x11ec09881eb0362 0x134a0d8c11908be 0x134a0d9c51706f6 0x166428a82bf0ba2)) (q (w 0x46419285d30aca 0x154c1ba85c2857f 0xafc28b81b309a6 0xbfc19281950362) (w 0x179c2f88441087a 0xcf410b809909ea 0xd40bb845f08f6 0x554234845702f2)))) (q (q (q (w 0xd608c842f0a0a 0x13120d9c135040d 0x11220eec49703ba 0xafe24787e109ba) (w 0x110217fc3310a71 0xc9627a8207054a 0x86e11c823b0435 0x14e211cc5470e1d)) (q (w 0x1e92138c49704e2 0x150438c433d814e 0xdde2f484b286eb 0xdee01c803d0741) (w 0x115e28482eb0f91 0x81222fc2c90d69 0x46403a448d83da 0x134e08c87c280eb))) (q (q (w 0x1fb228ac1190b01 0x46425245178232 0x55e08c8156894b 0x22a9c1190aa5) (w 0x4642ac40018232 0x156e08c861c8ab3 0x166a2aec1190abd 0x4642b0455f8232)) (q (w 0x62608c81888ac3 0x7322b2c1190b05 0x46430741cd8232 0x1c0c09886888233) (w 0x160e23f84be8b03 0x12fe0d2819d097d 0x15e02b85530ad9 0x4c004800f0bc1))))) (q (q (q (q (w 0x134422a45538e2a 0xe8a268c781043e 0x15b61c2850d0186 0x16661b5848f0989) (w 0xfea17fc32f05fd 0x166e29a85390a32 0x602103c131040d 0x1bf22cec1850046)) (q (w 0xe822d0c3c30776 0x9da2e1c6d705f2 0x1c22e8c18b031e 0x13dc39f40718352) (w 0x1b9c1dc86f08ba7 0x142c35143b98c62 0x141c05d821c8bcf 0x4c40bd421d83d6))) (q (q (w 0x17ce0aa87968a0f 0x1eb2303c5470aa5 0x11ac37d460982aa 0x1c542a08727077a) (w 0x11ae23e84830a8e 0x80c14181990361 0x1dbc27f81eb0be6 0x10f42c687810e5a)) (q (w 0x10bc098858f0bd2 0x218c11841b188d2 0x11ac3914283845e 0x5de0d8817688d7) (w 0x11f6224877f088d 0x23e016808f0561 0x21da241c37d0d25 0x10f22c6c3eb06fa)))) (q (q (q (w 0x5da0ccc1970332 0x11a40aa813109ea 0x7b40f7815682ef 0x7be26d820c83db) (w 0x80a307c04505f1 0x51a101c13109ea 0x15842fe461d8056 0x4cc15e84408ac3)) (q (w 0x28e05187b08267 0x56a15ec26b0d05 0x56e0bc817b035e 0x1fdc411802b0155) (w 0x4c412a8200835f 0x17f61b583068883 0xb8617081530ac9 0x64a2b2c16d08c1))) (q (q (w 0x8cc1478291024a 0x56a310c46b0462 0x15243fa415b8b16 0x7240e3855e8b17) (w 0x157e247844e838f 0x3920abc15708a9 0x111a11dc23d0476 0x12740a3423d89ba)) (q (w 0x64e2358192893b 0x180a03fc46b00fd 0x11ac2d8460388d6 0x9d623582748b63) (w 0x1e7a12fc46b04bd 0x11ac402463188d6 0x1926235878e8c6f 0x3a004c46b0011)))))) (q (q (q (q (q (w 0x11ac009400f88d6 0x88e23582228027 0x1e722fac46b0be9 0x11ac0eb464b88d6) (w 0x1936235879a83af 0x178a235c46b094d 0x4c2eb44a78012 0x4c00784a68ca3)) (q (w 0x4ec2498448894f 0x2400985c68927 0x1956217843c8b8f 0x1946004800f0ca1) (w 0x10aa32fc1e30309 0x7640c9435186a2 0x4fc3d0466183a2 0xf1628983c48ccb))) (q (q (w 0x64a289c00f0b8d 0xa8c41885c7851e 0x4dc13581e10cd3 0x78436d87e88cdb) (w 0x48c411867c8cdf 0x171e14885c68ce3 0x8f6429848f0479 0x5362ce814d0301)) (q (w 0x118233bc35908fd 0x1514394443f887e 0x4ee09d87aa8cf7 0x117232fc0650cbd) (w 0x105430d46a3895a 0x146424a861a8d6b 0x12bc26046e18a72 0x1c5601d86de8df7)))) (q (q (q (w 0x1072391c32f05ad 0x1140b847278632 0x11240168268808b 0x12bc3f442698896) (w 0x19840c9861b0e7b 0x14e428d8519092a 0xdac3c686790a6e 0x1d6e08885868e7f)) (q (w 0x129a0f7c13f03dd 0xbea3b3c3e107de 0x1df618683110682 0x1e3e0a082cb089d) (w 0x1e6e1ab83610c35 0xac23cec4d70895 0x1584245479f8fa2 0x150e2a187168917))) (q (q (w 0x6022b0c3630989 0x186a3d1c123024a 0x21d23d2c3e107de 0x137430647a783d6) (w 0xa8443747ab90a6 0x19a23d8c5390f5b 0x14e4334c1e1092e 0x1836091860c8f6b)) (q (w 0xa0a3e1c08d0465 0x12ca3ecc22f0ad6 0x2ba259c20108ee 0x146429b47dd8956) (w 0x9b4135877e8fdb 0x130a3fac4470892 0x9b417f47fd8956 0x1124017877f05ae))))) (q (q (q (q (w 0xb5e218848f088e 0x1276223849d0895 0x112a3bfc4750e35 0x1312402c2cb028a) (w 0x17d4161846b06b2 0x11ae22484470a32 0x612405c1fb0db1 0x11aa3bdc77b03ae)) (q (w 0x123c3f081f109ba 0x17e4099803488d7 0x16cc2da85e90b22 0x7ac098842f09e6) (w 0x39c03785168267 0x1ba4235870e89e7 0x1e8e0f087a28a2f 0x17d20a6c15d0299))) (q (q (w 0x171c151881383e2 0x1f7240fc26b0286 0xb0c3ca47dd85ce 0x1ff61ac87fc8f2b) (w 0x14ac30d82e70445 0x14da111c6790a32 0x135411143e787ce 0x210624b81928447)) (q (w 0x17ca422c4ab1111 0x4ce13f84690266 0x17b432ac4690ca9 0x218e25784ba9093) (w 0x67623e819d0891 0x146c438c5ff0325 0x137423e487589ba 0x1054215487d90a6)))) (q (q (q (w 0xfe4299487f86ae 0x8fc13b43f98936 0x174e0f585d29103 0x1c2014c0290d9d) (w 0x11a42d74071866e 0x16be28187a6866f 0xf3a306c1290c19 0x142c2ff43cf89da)) (q (w 0x6ce27a81b28bff 0x17ca367c5090ed9 0x166412545f38a0a 0xd609880348497) (w 0x6c2154c2a905c1 0xfc434141b189ea 0xf8421542e184e6 0x146c420476d881e))) (q (q (w 0x9d43d3c5370a72 0x220e1ac865a9083 0x17ca424c8490b55 0x164401a48858e8e) (w 0x103c35a45918f02 0xd841ab8008881f 0x221e32a871c8d6b 0x8c224fc49f0011)) (q (w 0x2172444c4d709ca 0x1c423c2c4310f0a 0x1b2c0c947538ea6 0x2415a46cb8c92) (w 0x14da445c00f0026 0x17a4259488d89ba 0xdda259c1310ede 0x146429943778ede))))))))) (q (q (q (q (q (q (q (q (w 0x12740158850911f 0x127621882c70bbe 0x224624787850411 0x225604e83810ed1) (w 0x132c44bc02b0729 0x44c315489b85a6 0x2e444ec0d100a2 0x1b0c38b868d0e8a)) (q (w 0xf841f786d4913f 0x228e21885de9143 0x229624d82cd0899 0x1ecc43b80a9071d) (w 0x186a453c51906fe 0x186a454c3e307e6 0x22ae26f85190f7e 0x21dc188837f0f35))) (q (q (w 0x13123cdc2c900c6 0xb62456c1e10cd2 0xe643df48af8652 0x27436f48b1892a) (w 0x81e27a82069167 0xecc376849d0e36 0x2ec2d785b30ede 0x1a341d686fd03d6)) (q (w 0x127618a87268767 0xaba393c3b51001 0xb34190800f0026 0x40ad42cd85a6) (w 0x56e0f5827c8003 0x9f614481510f2d 0xa261948343001d 0x1a4a1a1c5c70c05)))) (q (q (q (w 0x169c10042d985b2 0x80e0f582028b4f 0x21f23cbc76f040d 0xa8437d480184da) (w 0x171a45ac6370a62 0x22de15184c5092e 0x123c16385231131 0xf8c1bf838c8a47)) (q (w 0x1e5e3cb85b29173 0x8ba3c2c48f0f09 0x1bb245dc4d909ce 0x1d92029c62b00a6) (w 0x1b8613588a90dc2 0xa5e0c5818d052d 0x67e24b819f0981 0x3c15980a90725))) (q (q (w 0xb3419080130012 0x15a410348bd8936 0x13d409886550be2 0xd7c45a48bf83d6) (w 0x8f428c82cc916b 0x1464429423d90a6 0x230e1f584b29183 0xebc462c3b50e2d)) (q (w 0x23261da868c918f 0x1114152c2a50401 0x22e429982b7090a 0x111609883eb0a32) (w 0x8042d6857b113d 0x1ac2465c299049e 0x9ec2e3872d0e6a 0x17d444f82a30ae6))))) (q (q (q (q (w 0x14dc24b851b0e8a 0x1c6c09888cb10da 0xa6446483b50cf2 0xed434f473587d6) (w 0x1cd61d788c70e6a 0x13041ac83b10dd1 0xf8c1f98553095e 0x9b4247887c913f)) (q (w 0x98431b85f5113e 0x145a43ec48f0cd6 0x19ac38b887d0762 0xd2c2604517886a) (w 0x113430e839290fb 0x18dc2fa86fa889b 0x2004436461d84c2 0x1cd4247851707d6))) (q (q (w 0x1e2438b4517875e 0x67a39ac517075e 0x23415a47898696 0x180c36c87510082) (w 0x9dc44086b10482 0x1db407786450cb2 0x1c741b5880310ee 0x111423a84690dda)) (q (w 0x93c39a83eb06fe 0x13d428b86c30d1a 0xad624b852d0d3e 0x1ac428588450e4d) (w 0x10f438e842d0766 0x8042d585ed0caa 0x4c427a86c3049e 0x79a1d9c68d0d3e)))) (q (q (q (w 0x1ff418781b50112 0x1bb438e87dd05ce 0xd741d9847508d2 0x125424b82b50c36) (w 0x1a3439a8517090a 0x9dc07787328113 0x79e1f585330a36 0xdac43d87891155)) (q (w 0xfac29981e70e4e 0x145c1da871b0112 0x17b444340898e6a 0x80439385ab108a) (w 0x1a3409884f504aa 0xad602880d083cf 0x191405c810f0c56 0x15d40f386350212))) (q (q (w 0x88c37641e78d1a 0x230c32a84750e3a 0x13d409881e70bd2 0x1a7c38d86c30c36) (w 0x135428c83b50d1a 0x14dc4468485092a 0xfac28b808910da 0xec435c40898e6a)) (q (w 0x214c26f88690a92 0x1d542f941e787d6 0x8bc14086b10536 0x7140da81b70c8a) (w 0x12bc1ae84c10212 0x9dc2268193059a 0x1a7c3468679049e 0xd2c21541b78d86)))))) (q (q (q (q (q (w 0x229430d835d033e 0x79c38e81b70346 0x137426f851b0a32 0x824448886509aa) (w 0xfac044848f10a6 0x64a044c5170e6a 0xfac15e419f8556 0x8420d1c8c70112)) (q (w 0x139c24a84fb0da6 0xfac401873310a2 0x16c03e808a836f 0x1efc207811503aa) (w 0xdac1f5838d0052 0x75402d808a8053 0x103c30d81150102 0xdfc299849500e6))) (q (q (w 0xdac43d802909be 0x27c05386df0e4e 0x9c433c86cb036e 0x68c1da85bb07d6) (w 0x21ea040c089118e 0x218a014c3eb0052 0x137c1c982cd06ba 0x10540ea81148347)) (q (w 0xd74257842b0982 0x68c10588a50d82 0x16ec2a486570d96 0x146426e848f04e2) (w 0x204429820904d6 0x6de46383eb0112 0x1b2c0d1820b0891 0x137428c81b70cf2)))) (q (q (q (w 0x20424788530412 0x22446383eb04e2 0x22631b87a68103 0x68e0f08359116d) (w 0x6de1f183f30aa5 0x146c09d8661033d 0x53209dc48f09ba 0x196a0cfc18b03c2)) (q (w 0x93c32941e786ba 0x1c9c3a2873f0516 0x67c358829907d6 0x13d433c83eb0112) (w 0x1b82105c71b0d3e 0x19e4044820b03ce 0x2041d781e1076a 0xf3a0f3c8c707d6))) (q (q (w 0x9d408a420b8ad2 0xfac43b82d88447 0x9de2a6861a84eb 0x2c0f180651069) (w 0xdac2e880a9022a 0xa436f42ab81de 0x1cc15586cb013e 0x103c1bf838f01de)) (q (w 0x1e3429984950c36 0x1cfc43d88ab0f36 0x19e41f5872706d6 0x20446381e7076a) (w 0x7440f182228053 0x21ec43f834b0fd2 0x19e401487270e7e 0xfac04081e7076a))))) (q (q (q (q (w 0x4ec11e4029918e 0xa4306807390a6 0xa604088c707d6 0x2a2040c26b03dd) (w 0xd84215413b811a 0x7be3dc821c83cf 0xb3445e83990d25 0xc84159421d87d6)) (q (w 0x137c1fc800f0447 0x87434988950146 0x1bf210ec3eb059a 0xa61d68029076a) (w 0x187211ec2710d95 0x223c36a427186ba 0x1534262835d1142 0x1952155c48f03c2))) (q (q (w 0x13743fa42d9890a 0xe4e24788530412 0x193a1ccc16d0db1 0xb1c18543af8d4a) (w 0x1dec147880a8763 0xfe61f588b08767 0xc1a013c027028d 0xb8a207c311007a)) (q (w 0x139c26c8637053a 0xd641b1800885c7 0x18341f58072882b 0x10b614787ae80e7) (w 0x63e0c8818f0479 0xaec035804d0aad 0x29c3f8404d826a 0x111600985c4826b)))) (q (q (q (w 0x1112226c37d073d 0x21ec41c8411081a 0xfac417837d0b1a 0x1c9438986f90dd6) (w 0x15042a383bd0786 0x12ac40444458e42 0x1abc222870689f7 0x8142d48528888b)) (q (w 0x145e12d84f107b6 0x36a156c5030559 0x40404a824301d6 0x110a2abc5370a5b) (w 0xf8443d45a986d6 0x18362d486fc8ba3 0x1744329c5a10dd9 0xf84215860d070e))) (q (q (w 0x195e2d086e48c1b 0xbe40e1800d0325 0xd141d085090c1e 0x12e425a83b9063a) (w 0x40408281030ba2 0x10ac2d4860d01b2 0xf842998537034e 0xdac1dc40d98a32)) (q (w 0x16a430680d90bf6 0x36a06cc3e10856 0x3ac29b41038322 0xe8400582f881d7) (w 0x14dc121852d01b6 0x4162a486bc81b7 0xf8428c80eb0bf5 0x14242ab834481d7))))))) (q (q (q (q (q (q (w 0xf8428c831d01b6 0x36e07585fb01b2 0xdac1de83ad0e16 0x1bc2075c3e10856) (w 0xa435e41918052 0xf5412180e88773 0xf8428c837f1006 0x146406d85370322)) (q (w 0xdac07580d907c2 0x40a06cc3e10856 0x103406c40db8022 0x125c136853881d3) (w 0x18dc429819e81d7 0x14641f087650a6e 0x61402e80cc8207 0x5743bc822f03fa))) (q (q (w 0x14dc14e82a10c6e 0x3440f487748323 0xd0c0b580b1045e 0x21a421988a68487) (w 0xef406c86f10796 0x1a2427680510486 0x1d9434d86290e16 0x3a408681910226)) (q (w 0x18dc14e826d049e 0xa428c83e10a6e 0x1604152882081b3 0x1a4c43482b70e06) (w 0x13b423683bd0de2 0x1a6c38586890e0a 0x14cc12784850052 0x136428581030a6e)))) (q (q (q (w 0x14641f0876501b2 0xf0c38540d981d2 0xa407481038dce 0x36401486668323) (w 0x224a06cc0e90322 0x36606c851907c2 0x6463f0848f04e1 0xfac336819f0111)) (q (w 0x90e0eb82a2833f 0x1484338881f1045 0x1bc42b681ae84e3 0xb8415e83eb084a) (w 0x1b92152c02904e2 0xb8637e83c30e9a 0x120c43686e3108d 0x62c136816f05c2))) (q (q (w 0xe1406186210466 0x7f400580050a1a 0x53c27e808885c3 0x163c06881790162) (w 0xd0e23984b30aea 0x16041f580510e16 0x1bc434486290e06 0xa9401482e10d36)) (q (w 0xa1c2c942e18226 0x11b6172839e8797 0x22840f687dd0ded 0x1b943b784b3040e) (w 0x72406883c30aea 0x14436483cb02f6 0x11cc09881130c4e 0x5c1e58179029e))))) (q (q (q (q (w 0x14405880c90b9e 0x11cc09881130c4e 0xe9c45084b282f7 0x11cc2c783c30dca) (w 0xa740f985c683db 0x53c119822d09c2 0x11cc0bd81ed02f2 0x143402881310dfa)) (q (w 0x189c34386f50d32 0x85c01484450de2 0x5ee1708113054a 0xdf42c680a91005) (w 0x1604028834283db 0x1a2431487030e16 0xfac08881ed0d36 0xa408982e102f6))) (q (q (w 0x4440f6417b854a 0x7ce00886670cc6 0x5ee01482a502f6 0x14e4406826d004d) (w 0xd84161849b0672 0x9c43986d4804f 0xe7c26f8190840f 0x81c450841105ca)) (q (w 0x1b920c8c50d01b2 0x1bf40c882078786 0xa415281f30de2 0xfac1c9419182f6) (w 0x1cc0bdc17b0322 0x5ec333819e80e7 0x19b2039c02900e6 0x4a0c8c5210ce2)))) (q (q (q (w 0x8c4208829d05fe 0x7b40fe80c30ada 0x143424181910222 0x1ce0bd80d900e6) (w 0xbfc36a81a305a9 0xc6a0cfc66301b2 0xb94184836500c6 0x68e208856d06ae)) (q (w 0x81c0d188a10f69 0xaac37e8663033e 0x3440238758833f 0x7a410285ad0af6) (w 0x5743bc822f0162 0x67c127829d0c6e 0x198c286869909da 0x30c310419f8dfa))) (q (q (w 0x4de0fa8137035e 0x1bc42868111033e 0x1ce014817b00e6 0x37a09bc50d026d) (w 0x30c118809b051e 0x26e28681fd070a 0x1094158849f0a71 0x37e1d383a3074a)) (q (w 0xe9430784110745 0x37e28680d901be 0x14d20bdc3bd0ca5 0xa7406f84df0cd2) (w 0x179c11886210466 0x43404d850d0242 0x18da06fc0d90222 0xe8a090c29d0ef2)))))) (q (q (q (q (q (w 0x13842738121109e 0x90a06fc50d01be 0x75a0cfc1fb044a 0x6020d1c2a3049a) (w 0x171c14f8227034a 0x44406e85350346 0x3760cf80d9021a 0xac409c801f0355)) (q (w 0x137c212852b073e 0xa442e382270112 0x37428d81d70546 0x44404d80c90a1a) (w 0x7e06f80d9021a 0x241a483470385 0xfbc212839f0562 0xd04196800881bb))) (q (q (w 0x5ea0cfc39f0856 0x1254004417b870e 0xc1a0cfc19f0822 0x6141cf8069084e) (w 0x3740cf82af0562 0x57411780dd10ca 0xa74150863705c6 0x26c06f80c9003e)) (q (w 0x4340898137015a 0x1cc1c380d90222 0x130200fc7a30a1a 0xef4385409b868e) (w 0x1cc00f80dd875a 0x37606e8072803f 0x1c6a06fc41108d9 0x14d424283770abe)))) (q (q (q (w 0x18dc0d684f2826f 0xc240118137049e 0x15fc2ee8389056e 0x13dc02880d10aea) (w 0x44c3a2869f0c56 0x137c1b982b3035e 0x37c1b2856d0162 0x10441ab83a705ca)) (q (w 0xfc43d286350676 0xe1c14c841f07ae 0x143410b83ad088a 0x1a340bd86790dba) (w 0x4de03980dd003e 0x14e4432829d046d 0x3440a780b1092a 0x12cc2ba858f02f2))) (q (q (w 0x7fc013871b0262 0x44c31580510a1a 0x36409b88730c36 0x7c346807302f6) (w 0x9c415e402781ba 0x7c09b80270d3e 0x4de1508538804f 0x165417586c70496)) (q (w 0x11a423a871d0dda 0x67e34683930e36 0xd942b684810565 0x14341ab82e501be) (w 0x9c416b41a38822 0x68c376846f0e3a 0x1cc1c3819f0f4a 0x1a34013867901b2))))) (q (q (q (q (w 0x1bb43bf80dd003e 0x9c0cf87a50346 0xe1c06c86790d1a 0xef406e801f00e6) (w 0x192c2fe401f80e6 0x4c0048027855e 0x4dc2a64073801e 0x1b5206cc3ef092a)) (q (w 0xbe206ec709075a 0x32a09bc341001e 0x434065419f8826 0x9e0748026835b) (w 0x3c208837b061d 0x3a432580270c9a 0xc840d683a6804f 0x3a400f8027001a))) (q (q (w 0xbb401c876a804f 0x6be26a8694835b 0xbb41f784950a66 0x65c2ad41ad835a) (w 0x1dbc2c487a90e56 0x7ac15685b30b6e 0x2dc14588250bc6 0x18e42f280150246)) (q (w 0xc5c2ed85c50b9e 0x44420080ab035a 0xd84215810d0226 0x9c19183ef105e) (w 0x2400ac01f0132 0x32a013c0e90026 0xa43ae41ad8006 0x32406182ae83af)))) (q (q (q (w 0x7b61e0865c83d3 0x7ce16683e90719 0x81e0a287e70995 0xe7a112c0a50b3d) (w 0xe7a121c4db09ce 0x1752126c2b10566 0x7ec2fa42718a92 0xc541948582854b)) (q (w 0x7be0f581ee8557 0xaf6092812908c1 0x10fa16ac0290d35 0x4960948125001a) (w 0x44006800704e1 0xb862a3866a85af 0xb8e09481230bbd 0xeba17fc34105f1))) (q (q (w 0x1eea194c64f04d6 0x114a094c1290246 0x16aa01bc455006e 0xcb60f585a50b22) (w 0xc82112c3ed0449 0x175a1a1c3e907be 0x10441e843498a82 0xdde20683d086cb)) (q (w 0x1b0c1c4c0290cf5 0xebe01487288727 0x8821e5c2f109f5 0xbc44b422182aa) (w 0x11b6163862c887f 0x2262237c491088d 0x7ec0c9446d88da 0xd2c1d044738c42)))))))) (q (q (q (q (q (q (q (w 0xbc430a449b868e 0x96c100449f8a12 0x12e61c0883a8967 0x17f227dc40d0689) (w 0xf941c744fd85d6 0xe0404f838e8a57 0x155e24c85608a5b 0x156e18a831d07f9)) (q (w 0x158632582e50011 0x2a2041c1c10105 0x4ec03d41c18006 0x143406387b680f7) (w 0x12ec0e9847e8adb 0xa9615282a28b03 0x21522c0c5810989 0x18dc409459186c6))) (q (q (w 0xf34274459383a6 0x24604680910746 0x217a1e5c5090795 0x20a1e6c2cd0922) (w 0x10a434e4083869a 0x16a634f834d8a8e 0x129a2e2c63708d5 0x131444185a91182)) (q (w 0x1a722d4c5c50b22 0x1a722e8c5990aa2 0x1a7a2eac2d501d2 0x3042f145518aa2) (w 0xd2c1d3811506f6 0x193c2b084a7061e 0xd2e25d83ef06d6 0x154434e80df0ecd)))) (q (q (q (w 0x67427184d705aa 0x193c2c98691091e 0x123c0ce84dd10a6 0x164c2a88690833b) (w 0xfc41a544bb8c9e 0xd3416a869d0baa 0x146c42984bb0d3e 0x6743c781e30cc2)) (q (w 0x676247864f0b26 0x1a421a5c69f0ba2 0x123c0ce834b0b52 0xb74229419d8c9e) (w 0xd2e1b984cf073e 0xb5441783bd0d31 0x151c34f434d8d3e 0x17541a6856086e7))) (q (q (w 0x114e16a864f06e6 0x129c43983eb0491 0x1754229819d069a 0xdcc16a869d06d6) (w 0x7f40618232833b 0xba41d842338a1a 0x150434f42d580ba 0x1a5a0cec19d0d42)) (q (w 0x67634f819d0786 0xf520e0c00b0381 0x1b8a047c38d011e 0x32a1a6c2c903d2) (w 0x2d42ac4373870a 0xbbc2b243b18166 0x69c3d042ef8a16 0x8da229c1430892))))) (q (q (q (q (w 0x142c0b58327037e 0x8fe11f881c837f 0x24c11f80970ff1 0x91c3ef881c812f) (w 0x142c04b84e9048a 0x64a04bc1f50862 0x44218816b08a6 0x7d43e1423f812e)) (q (w 0x84a122c50b047e 0x11260a18449034e 0x91422487f30325 0x4404b823f08ba) (w 0x25e0fa84310a16 0x51440282690fe1 0x14dc3918446847f 0x6fc324848f10ea))) (q (q (w 0xbbc0b686250086 0x10c40c181f50a16 0x173c1d685d88307 0xc0a0c1c0970306) (w 0x150436f41bf8246 0x6fc33e42458bae 0x12c417b8624837f 0x84c324816b064e)) (q (w 0xc0a2880504d2 0x60e0fa84310306 0xb413482ef055d 0x10c40a184490896) (w 0x1892134c09703ea 0x10c4285816d0fa2 0x60c04b824503ea 0x60e0fa8431047e)))) (q (q (q (w 0x6fe0df85410cf1 0xb8c09241838306 0xb34237800e824b 0x8dc12384e906fe) (w 0x7d422c82f70086 0x10c42ff885b0326 0x12ac2858183024a 0x5b40a282448087)) (q (w 0x112c26582ae846f 0x8fc2478236847f 0x25c021846102da 0x142c0c181250862) (w 0x5b411f87fb088e 0x25c218804308c2 0x10e2858183024a 0x5b41588145047d))) (q (q (w 0x25c218845d08b6 0x5b62858183024a 0xac422384b5060d 0x10c1778805058e) (w 0x142c0c1812502da 0x912021c0970862 0x8fc0a2814310ea 0x10c1be84e9012e)) (q (w 0x6fc285843103ea 0x142c17a8564824b 0xb44255800882db 0x123c1224183855e) (w 0x60c2258447028a 0x5ac13481930a3a 0x142c230845b057a 0x5b4092809703ea)))))) (q (q (q (q (q (w 0x21c20c1c4310086 0x112c16880090a3a 0x142c13482b1028a 0x5b4092809703ea) (w 0x10c0c182f10862 0x48c094862e812f 0x60c1758097000e 0x10c4021816d024a)) (q (w 0x25e39381028087 0x40e2e3825f0c01 0x1c2a092c2cd088d 0x702094c6fd075a) (w 0xdfc1c8838d07ca 0xf7c1f485128307 0xf7c1f4861a837f 0x6de1f581b6846f))) (q (q (w 0x79a11fc4130ad9 0x29c10341e787d2 0x9161c18376840f 0xd2081c2910205) (w 0x135443a403583d6 0x5360c5814c848f 0xaaa039c32100e5 0x141409942698662)) (q (w 0xaae264834a8267 0xf2c22b82c300e5 0xcdc388407389fa 0x13c410242bd8e1e) (w 0x171c11742d183d6 0x13c412d820485df 0xcb400c832485e3 0x5540d8879102f2)))) (q (q (q (w 0x66098842f03d6 0xbe217ac09d0da1 0x10ac070839f06c2 0x38626f84d5062a) (w 0x64a17bc41106a9 0x7ec44487790926 0xa434742f98462 0xa1e14385ac8607)) (q (w 0x922192c4750a0d 0xd2193c307065e 0x5e42da804f0bf2 0x11a409881b1043e) (w 0x13e1f68878806b 0x87e1bf83df10d1 0x61a196c06308c9 0x201c2b5432f8282))) (q (q (w 0xd860fa863c8697 0xee404485f50e79 0x199c2a385490e02 0xeca1bbc5370a36) (w 0xb3c1ca439182ca 0xece3f98282859f 0x172a1dcc0631035 0x8c2ef4449808e)) (q (w 0xbe2225c4e30c5a 0xbe6149850d018e 0x1faa197c063065d 0xec0b841a98352) (w 0x114e190856082e3 0x9ac2c986750be9 0x824341445983c2 0x118630e853488bb))))) (q (q (q (q (w 0x672232c5470e01 0x12c03a425f84be 0xf3c0688401032e 0x1dbc2bd858910f6) (w 0x158c2d985b7012e 0x12e14580b7055a 0x12543848377012d 0x9ac3b285390a32)) (q (w 0x1b34383804b033a 0x44c31481110c66 0x7c355810d0c82 0x12e1de86f107d6) (w 0x11920cbc20b0be1 0xdac337404b8096 0x724036819a8417 0x17a42448199025e))) (q (q (w 0x66602587e2825f 0x7ac12a85bf0409 0x4160cc81048337 0x3a0e4c26b0339) (w 0x216a1b2c24506ca 0xfa416743778862 0x1c341d686fe859f 0x73602881cc879f)) (q (w 0x73201ac1550069 0x11e40ca827d0436 0x6c43cb801902f2 0x4c423488bf02ee) (w 0x5de0aa81eb09fe 0x5e60f587970be5 0x7ac17887470559 0x6c614581ee832b)))) (q (q (q (w 0x73624288490965 0x12f20f7c5110a2d 0xd210dc4c50cee 0xc1a01ac1eb0a0a) (w 0xcb4250427d85d2 0x784437832f0772 0x11ca174c36b003e 0x1434416822d0696)) (q (w 0x904141432d8b8e 0x1f62120c80704f2 0xe6c2404279854a 0x1c088832d06d6) (w 0xcd42504283803e 0xcbe1758480854b 0xdac0d1847f0985 0x21cc22683fe866b))) (q (q (w 0x10441a7434b8822 0xa0c43d434f85ca 0xa0e00f81a7054a 0x51431180210f25) (w 0x1eb40d382830482 0x444286801f04f2 0xba41b5832f000e 0xa442fa8334828b)) (q (w 0xcbc0038145051e 0xdf43a7414586d6 0xc74172834a8483 0x76c2ab4283862a) (w 0xd2e2a083ce866b 0xd2a1dcc01f028a 0x43420e434b803e 0xc641dc81e783ce))))))) (q (q (q (q (q (q (w 0x1f5a1dcc145062a 0x241ef83950042 0xb9c2fe43cf8592 0x130c14f886a87ff) (w 0xdac1a3810d0f8e 0xf3c1ff82e90006 0xd2c1b584810592 0x19420a2c1450772)) (q (w 0xed4082429f8a82 0x7a415883068593 0xc1a0f4c0c90186 0x15840078013055e) (w 0x14340d181e909f6 0xba41de866285d3 0x13ec2b042e986d6 0xee628680c30f96))) (q (q (w 0x32412283a7001d 0xee41a443cf8a1a 0x21ea1a4c3cf003e 0x37c1908343081a) (w 0xd24174834386fa 0xba60a282c90a1a 0x1d2a1a4c01f0c15 0xf3e41c84e70192)) (q (w 0x17d41ffc4990b05 0x119614785c70522 0xf3e18a836b079e 0x30c118831508c9) (w 0x11441e7831703fa 0x7f61a4850d06d6 0x18ea1e7c01f0e3d 0x1f2c27382af0076)))) (q (q (q (w 0xbac3a684fd098e 0xdac19a85c7079e 0x30c18b43cf8692 0xd240fe83cf0192) (w 0x7f40f3834a83fb 0x51417483150632 0x51400f86ee828b 0x79c2a386e883cf)) (q (w 0x644135845c83fb 0xd262a3837485d3 0xdbc0ee434b83ce 0x20cc0788149022e) (w 0x1164174867308d6 0x64413588230fee 0x6740fa834b0652 0x45a0c8c1fd03ce))) (q (q (w 0x17d414984c506de 0x125c29c83f7051e 0x105426241dd8b8e 0x166c07a81ab0296) (w 0x171429a851903ba 0xa3c2fa85570522 0x3d62e384970a72 0x3d2025c0290095)) (q (w 0x7f40c881ff03ce 0x1894415811681eb 0xdbc1c88165060a 0x125c07a88ad0436) (w 0x7f40f385c70bea 0x18dc1488293051e 0x3d60f3829105c2 0x9e20a5c0210635))))) (q (q (q (q (w 0x6ae07a87610a1a 0x12a0eec0290e01 0x12dc22d41ab8356 0x3b41758539111a) (w 0xe640808117019a 0x180c0fd842d012a 0xa8c0f281db0bea 0xcd430340958a16)) (q (w 0x137428c8247108a 0x79c0d5850b012a 0x187204ac1fd01ea 0x121445c855306b2) (w 0x17b415e8655056e 0x80437985ab105e 0x1c443808131077a 0x8e41e080290d16))) (q (q (w 0x12a066c24f09da 0x12b40b580af05d6 0x7f40f38637019a 0xeca066c191012a) (w 0x11f425e84d709ca 0x7fc066848f0f0a 0x74c13680f50322 0x372066c0950c6e)) (q (w 0x148c17c80bf063e 0x1742c881170276 0x220c0a6865f0b3a 0x334090815d0ef6) (w 0x9bc31b826103a6 0x7fc0fe81e7012a 0x2560f382e10322 0x2fe098876f0401)))) (q (q (q (w 0x1d32024c0490339 0x69c25040cd83d2 0x2bc144830e81bb 0xdfc29540af861a) (w 0x3d635a848081db 0x2ba080c0090445 0x11c2020c0390082 0x2be3e780a7087e)) (q (w 0x144a080c00f0201 0x23c1c74121881a 0xe320a6c51907c6 0x99c106416b859a) (w 0x19cc0ce41438286 0x1a242a08302834f 0xef434641ab8d1a 0x1a1c1fc884a83cb))) (q (q (w 0x21ea0f3c68d03ca 0x1a1c0df81e70242 0x19a090c1ab03ca 0xb94240830f06f6) (w 0x6ac09081130822 0x115c07a412186d6 0x6ae112819c81eb 0x15ba052c0a50339)) (q (w 0x6fe2b984c10e6e 0x1a120f2c3670f0d 0x213433f81210786 0x48634688570d1a) (w 0x6720f3c1f90339 0x8440ce41e9841a 0x7ee11a819c83f3 0x6720fec20f0339)))))) (q (q (q (q (q (w 0x84c0ce420d84ce 0x84610a819c841f 0x672054c1ff0151 0x29c0ce409f813e) (w 0x4f609e819c814f 0x6720fac1f50339 0x98c0ce41f783ee 0x4fe09f819c8427)) (q (w 0x6720a3c1ff028d 0x1e840ce421584e6 0x6860d0819c8437 0x672111c6490339) (w 0x6ec0ce42258fa6 0x8d63f8819c8377 0x67211cc6b70339 0x33c0ce4247905a))) (q (q (w 0x986211819c819f 0x672131c73b0339 0x1e2c0ce42679052 0x9b63b2819c84d7) (w 0x672139c1ff0c59 0x1d240ce4279902e 0xa3e2dd819c8513 0x2b215ec33d0339)) (q (w 0x19940ce40ad83fe 0xb86402819c859b 0x2202040c0810339 0x7fc10e42e983fe) (w 0x63e0c7819c843b 0x67211ec23d0339 0x7fc09d4207840e 0xbe6296819c8277)))) (q (q (q (w 0x672181c4b90339 0x7fc03d433d8ebe 0x40e081819c80f7 0x7020c1c1ff0305) (w 0x4d40ce41c183fe 0x10e021819c826b 0x112a1a5c3610339 0x11640ce436183fe)) (q (w 0x7fe0ff846c8723 0x6721bbc3770339 0x50c0ce40af815e 0x676082870a8287) (w 0x5aa096c12d0401 0x1d402b416b86fa 0x34407f82570066 0x8da019c1b3040a))) (q (q (w 0x21e445940578822 0x21e404e83168367 0x1b142a086c284af 0x21dc36f43b3905e) (w 0x5161be8839028a 0x51400882410771 0xecc2a4867a828b 0x51400883b9105e)) (q (w 0x5142a483b28783 0x51441783b30cf6 0x10ac1b681148767 0x8fc0278009081a) (w 0x5141be850d01be 0xd0c157404f8766 0x1b7c2a085d70906 0xdf441c850d009e))))) (q (q (q (q (w 0x4ea027c3b30782 0x23c009414590ee 0x2a41d383a10022 0xdf426a88770276) (w 0x114c1d2408f8482 0x37c1b280cb09f6 0xc8420683d4847f 0x32c15783a701b6)) (q (w 0x3a06dc23f09aa 0xabe17683a70fde 0xabe157839d10f5 0x8fc43b838d01b6) (w 0x36e120804f06fa 0x4c206808f0689 0x2c17c808d074e 0x104c43d408f8482))) (q (q (w 0xaba047c08f01b6 0x44413840db8482 0x27443c80db0dbe 0x42411f40db811e) (w 0xdf4047809d01b6 0xdf41c78241009e 0x15ec40c87fe809f 0x150432382ad0b6e)) (q (w 0x654394408f8d66 0x23c35886350c8a 0x4540f0886e811f 0x1ffc03281fd01ba) (w 0x2c4060808f0486 0x8ac1f685610822 0xf7c00983a7011a 0xfac1f480110772)))) (q (q (q (w 0x3040478261009e 0x441dc85610162 0xf7c00983a707da 0x23e02783eb07d2) (w 0xe2c184837b0295 0x32c01c87fe813b 0x143417283a7011e 0xc6a06dc37d01be)) (q (w 0xb941be809d0e72 0x2741f5860a813b 0xdac20880db0792 0x27433c804f011e) (w 0x23c02780db0792 0x8da047c41106d6 0xf7c1f4808f053e 0x18fa027c04f07d6))) (q (q (w 0xfbc2b0408f877a 0x7240fe409d87c2 0x139c0f3823e81b7 0x2054241414b89b6) (w 0x656027886d0b1a 0x1b0c02783c30d71 0x8fe161846e8457 0xb6a120c4150621)) (q (w 0xa4385426184d2 0xa7e1ad872e84d3 0x492157c75d0e2d 0x4961fe888b091e) (w 0xabc2a383b50e01 0x8409d83a106d6 0xdfc1e383e31132 0xcac1b58359024a)))))))))) (q (q (w 0xd0e163830d060e 0xb1c41788b90249 0xfac0ee40a18142 0xd162a3837503bb) (w 0x4c0be83470985 0x8c0d280a9028e 0x13643ce84471132 0x87c1b582c709ae)) (q (w 0x19a1adc61307d2 0xd8408988990042 0x82e30982c70416 0x211401180130561) (w 0xe2e17184311146 0xd6c1c5820b0b15 0x87c1f4854703ba 0x7761a183450c26))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76472860093842898354847876),(12,287233524986002379870711488553),(14,15680038727219794739205),(15,139103321989303),(19,76472860093845647872565441),(20,2072663),(25,126718214638985246930134824598474894277902176573863807387078672402),(26,3800484172986658922518),(27,59489565169092874325779411905010057288),(32,8523377657286786998407),(33,127008962437172),(34,1035937327917416615),(36,1026874047126208553),(37,139102583791737),(38,126034243265919892595023877),(39,123709488275657),(41,109960827437065),(43,8302039257396666867832),(56,130302598054029),(57,1040457423105220809),(58,389300641935207681905832873525591345864708),(61,564565040962561201013081014325),(63,4422080338314117699579800034803847),(64,9335165016312028405812),(65,131402243891334),(68,1139531664957227170),(71,116558836736030),(72,74357276821027540949966995),(74,1139516820878729288),(75,1753288),(76,1491011),(77,1062963875161890992),(78,76472860120872193237770402),(79,117107988783156),(80,626466879146712115370532610204),(81,1031445275242373253),(82,117108525670452),(83,117107988668468),(84,702643465285042229),(86,116558702747701),(87,120960574332980),(94,1071983719337238694),(95,1878056573977665577),(102,571993285661219343515241431172),(103,1026937826451808308),(108,139103322087617),(109,1139516820543406132),(110,1135037413527748797),(111,9076811512392852299977),(112,75868581696523863821312205),(116,139103322202327),(117,139102986444973),(118,120410818715796),(122,8523409190180961697925),(126,292182261315754679271159971862),(128,981900731069595794),(129,8449478085502699847732),(130,14362288214),(133,711634715513503752),(140,51177630859696522518938014279056539652),(141,1139534415213011092),(142,125359158239381),(143,968391031162069127),(144,1376296),(146,567044245993045367547785478300),(148,14363033720),(150,1387141674136084521),(151,69288544868722721246115820953237954577),(153,31133566480221296723927081),(154,1031441424602669108),(155,8486484173537817460935),(157,702644564997996597),(158,92919806599220),(159,125905424130100),(161,1031430429486719028),(162,66498779337621698667257909),(163,774711505958502453),(164,1026915284316102788),(165,557138004968402315688916795444),(166,626464763342024317485643481222),(171,32702415028987521927355516847590045967915260461060),(173,11437512786193771044895),(181,8449599697538193727694),(182,1040455773166428295),(183,1035923583082487942),(184,1035927981531652233),(187,35062649253002180662042665),(188,3800484176835083935785),(189,1638485),(193,986405429536940085),(196,1769972931565568044),(199,139102986395700),(200,869295341517209652),(201,102266259734690),(202,1139534415213011132),(203,1607851591451729973),(204,117660697174102),(205,35061247124807245332086813),(206,1753174),(207,68010305569553751114662022),(208,139100100599860),(209,8302003220902126739618),(211,103366039478324),(212,130302598029444),(213,1013428127953821748),(214,819742003734659205),(215,138003139313814),(216,4280036471257237463071),(217,66498779297089851642396792),(219,1139532216055480416),(221,1107986125392363572),(223,695793636376379212890335068222),(224,85771907293237),(227,14610298719827592028177),(228,139101174472756),(230,4807240596137916488540355744268317),(235,8053858391),(238,4645219033418987232832783075188789),(242,139103322226893),(243,12013690932),(244,103366039732276),(246,1736801),(247,4612172453919945277469),(248,139103590383803),(249,69219305189672520399831245),(250,12282388532),(251,12550823988),(252,97867541938228),(253,1107989974219931700),(254,103366039601204),(255,69218862391228814532313141),(256,169328817643556),(257,11363649245956488470569),(259,125908376657972),(260,139103590645948),(261,4665521253387850420837444861607989),(262,106115557072948),(263,846774597487591476),(264,103365100077108),(265,139100906020916),(266,139100905775156),(268,1040453574143418569),(269,103366375276596),(270,76473007712840831496470581),(271,1031448024424554697),(272,93696104915636158239940630),(273,1139514621251829812),(274,6936800013468721676340),(277,1013428127954108480),(278,104465886920854),(281,118209782268051),(282,1031422181135917108),(283,1013431426489106552),(284,7932969212397511671838),(285,1279072875667939357),(286,1139531663682060340),(287,125909249663177),(288,981895232839811205),(289,122060220711091),(290,1108009218089869447),(291,968378385771446324),(292,8412670175095459225798),(293,9335065927774914527408),(294,74357129229031411410845828),(299,544758000149532182776164556934),(303,869298643609600052),(304,69521647298010223811608708),(305,959382182840803380),(307,9335165015761937039412),(308,16980295800),(309,1139548159778988084),(310,1139548159443738676),(312,864771401797632121),(313,8449559153043764707381),(314,76472970819349935096955080),(315,9335065931073784774776),(316,968391031362986036),(318,936862535437025415),(321,76171403447234030657413276),(323,20736819208),(324,135802303709236),(327,139102516387892),(330,105565935476894),(331,105015575683230),(335,7637857377802727260295),(338,1135037413527888044),(339,1108003719927685270),(340,17614360255194815450199064448174727207),(341,886439425257561279649062641747),(342,170427993727007),(343,16913268856),(344,896305396087570564),(345,950348591616016516),(346,153934379532305),(348,126035128835749417312296977),(350,7859209280796557885492),(351,139103590383780),(354,923348437818286213),(356,1753209),(358,1031427681043161140),(359,1013427027905249413),(360,1387177408733831221),(362,69218862422775455957721223),(363,12886237305),(364,107603142224867123278454820),(365,1026937276964839556),(368,1031448572971753524),(369,125908377215139),(372,7084410015748688412725),(375,74356059173768746019111074),(376,1387177408264028189),(378,120960574529683),(379,123709823836367),(380,120960574447668),(381,1035945575865442438),(383,1035942826683719814),(385,117111142899764),(393,15053020595190753755202),(395,923326993851793540),(397,932334193106534532),(399,986377388634980484),(400,119860593524899),(402,89464237222577361335427080),(403,8412710709691397251270),(404,139101174259764),(406,623986766683903410619867693206),(407,1040449725382860933),(410,112713432309933),(411,13134545706772720951337),(414,117110606028852),(415,130568047225458517709733902),(417,69219157593195334711083061),(420,16913268857),(421,968374536339898420),(422,69823399142073764716929186),(423,71939388270291888180371598),(424,123709958094929),(426,123709958095055),(432,567040921078029975301299183669),(434,9076811512392852275335),(441,7933050311282644934790),(442,138553498476640),(443,127008962355252),(445,122060220211335),(452,8053776449),(456,1139516820476411956),(457,12885885015),(460,1040435979809603719),(464,122060220711062),(467,1013428127551529110),(471,8322482263),(472,1787965338030366724),(475,74357129229057802106028178),(476,68010010372119423368839315),(482,126035128804232467466305562),(485,127008962699471),(486,8523427206229543993549),(488,1108007568553951367),(489,113812943962248),(499,1139548159376588957),(511,69520909401230075711832237),(519,114362699776135),(537,15436906723),(541,999917328669073543),(544,11363649248705133223965),(545,139102919499976),(546,7181353014),(548,28253954070),(550,1108007568553976006),(559,7859249834636969386117),(560,76473782525626025237815458),(561,7416248718502241697832),(571,139102985756733),(575,131407076245678),(576,114362699792517),(577,1139534415213011140),(581,32947139744644019507281964),(582,1387172460931538997),(589,131406069620886),(590,122609909473438),(591,1040455223410835663),(592,1135037413527748780),(594,33551491928950896100589612),(596,274854729019115366590001463342),(601,1387177408263913501),(607,130855843766437),(611,1040449725382860936),(614,2535603289261842429467073706270749),(616,8377402724799867251619418779992086),(617,2150128559605231334346751075393563),(633,47189744013587044282383003897085272081),(637,1108009218089869462),(638,1040455223410761924),(647,1031445275377049801),(650,4683326650489069047411050351887272877389692945),(654,9076816018191838306482),(655,138555311210682),(657,1139536614101950612),(673,15033409656),(678,139103322087600),(681,1008926177124515936),(682,170427993604127),(685,1135030266232430748),(686,1842030525603495980),(687,139103590449316),(688,8043748802220925706402),(691,3514653),(692,3547445),(696,3481873),(699,3449113),(701,3514649),(702,3547417),(703,3416349),(704,1062975969856962753),(706,3383583),(707,12885926008),(708,3514655),(710,1139534415213011077),(714,119860794826872),(715,269902968788186869195566759980),(716,1139536614907257008),(717,76473265962750964663812252),(719,120960709206164),(720,1736777),(721,1040453574143393993),(723,163281503690788),(727,1396151622304178198),(728,1135037963283333292),(732,3547447),(736,2398355985748044677156),(737,549710364806472495737670254724),(739,869299743725289634),(742,3481929),(745,11363577191111229612061),(747,1134987379439861884),(749,819735405523927094),(752,1008886589873487968),(756,3416421),(757,2924825),(758,3481957),(759,10478165015064549253149),(762,106115355779234),(763,3449191),(770,124826092412252981700476978),(772,11437445230550092947487),(776,3416445),(777,1031448024021803144),(780,15237560108917197619262),(781,119860593524856),(784,9076667379610442629270),(792,1135037963283595468),(795,1139516821281816738),(809,14228717688),(811,14228717652),(829,16912416833),(832,1008928926910234782),(849,1108012517094187174),(867,8744783628215560773830),(871,8523395679381877997718),(875,8523395679379461947524),(877,8818579612809165349060),(879,80273342496888),(881,1040449725718405270),(887,138551887863880),(893,1062963875161702575),(906,752181411314696312),(915,1638487),(917,1387155418501275701),(918,3383607),(920,76473671809139382561579140),(923,3383679),(928,139104798736604),(929,108203214782563847118823494),(930,65977140641822),(931,2548021),(937,8486529217774857560160),(939,959379434061930644),(940,106114214838408),(941,123705595240568),(942,16912416865),(945,7933005284632488460420),(948,1139527817807241364),(951,3416373),(952,139102986543292),(953,139101979771037),(955,9076766473647195152519),(958,8486466154740724072582),(960,3383655),(961,139104194699472),(970,1139536614974398665),(971,1400675013006606377),(972,1396151622304178214),(975,74356280534697629862477956),(978,1139534415615606904),(981,139103590645924),(984,9335115474518916276417),(985,9224480046622218576019),(987,1108007568553975958),(990,118211795779732),(991,1139527817807634633),(992,954848893044170884),(994,123708011118620),(996,1108009218089869510),(997,118210789040275),(998,968374535333118072),(1002,8301904096624911294549),(1003,123708548612232),(1005,108205022599515166275854434),(1008,139105000005820),(1010,138552693170260),(1012,130856984846512),(1014,139102986657980),(1017,1108016912255041711),(1021,108312969494662),(1022,127007486189744),(1031,1004420928095117432),(1032,76472491149954224238092408),(1036,18791604246),(1040,107598678076773038438522948),(1043,990910129817288852),(1047,1139528917520589001),(1048,869298094457880751),(1051,8191322758107928494200),(1052,968389382095954055),(1054,7933018794881413316728),(1055,1572961),(1056,1139531663682060445),(1057,1638497),(1059,1067478469435760772),(1068,609136020496080754009288392838),(1070,129757876101284),(1072,1108003720128938134),(1073,129756332417199),(1074,139104060407987),(1075,120960709206212),(1078,1139540463198052540),(1079,129757473218736),(1081,1013430876867518665),(1083,120960574963845),(1085,123709958095049),(1086,1062972121566273712),(1089,113812943798447),(1090,11400551742402673942569),(1094,139103456428220),(1100,1031441426750709908),(1101,1031448574247477381),(1102,10331190097304432746518),(1105,1040457422299799716),(1108,1139532216055480440),(1109,9335183021915317543032),(1111,1026935627428962436),(1114,76472712483857113344655505),(1116,139102919499972),(1117,116011228913830),(1119,3984960646211910934569),(1122,15033172055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675166,get4 s2675166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18c01083611131 0x2841ba4345858e 0x7762a381dd009e 0x13c050804f055d) (w 0x5f43f440a183ba 0x156c1a384bf028e 0x1df417d8305068a 0x51e0508343058e)) (q (w 0x51c17382370a85 0xa40ee83430e52 0x51e05081dd0e16 0x1ca42ad820b0b0d) (w 0x51c451855f05f6 0x2840ee8343058e 0x8fc30983fc8143 0x148c0ff84e300ba))) (q (q (w 0xc0e081831132 0x2a2050c2c70142 0xe5427183811136 0x28616380a1071a) (w 0x8fc02e83d3001d 0x138c1bf82730566 0xb8c1c680a305ea 0xb52051c0a1058e)) (q (w 0x40413982b306b2 0x51e16382e30702 0x5f6007835904f9 0xf940a380f11131) (w 0x3c605080a307ea 0xf9407883450481 0x28616380a10146 0x4040be82e10635)))) (q (q (q (w 0x1d5c44c80ed09c6 0x28418182e3014a 0xdac09240a3858e 0xc6c1598307071a) (w 0xc0c17182b1062e 0x28e05182c70142 0x2960be8363081d 0x3b617084e304c5)) (q (w 0x3b416380a50145 0xd2415740a18142 0xb1c45c821f0147 0x75c38540a18142) (w 0x3b60d4808a814b 0xa7a078c8630445 0x38409b405b80b6 0x38626f839f0856))) (q (q (w 0x406203840b0625 0x1dc2092c2150a71 0xeb40cc413787de 0x5f62fb8742828f) (w 0x135426f8425073d 0xa8a0c1c5350a72 0xb9436341a9852e 0x776027802706ae)) (q (w 0x1912002c0050359 0x15cc39682ad011e 0x204187804701a2 0x204033830e8103) (w 0x774005838501be 0x4340588005002a 0xb941ab83a70226 0x13c10b8495004e))))) (q (q (q (q (w 0x14bc00884608017 0x4340028183002a 0xb941ab83a710e6 0x1ec200ac00b042e) (w 0x2c00a802707de 0x2c02582688017 0xd5420880970017 0x2c329401587d6)) (q (w 0x12e1e18027802a 0x12c033c3bd0dc9 0x560058015004e 0x9da013c40d0c35) (w 0x1e9404480e903a6 0x12e13480150cf2 0x12c00585a100cd 0x87406c827480cf))) (q (q (w 0xa40cc837d01d2 0x54005804b00ce 0x12e0058656802b 0x2c24a820904e9) (w 0x9b426f81c910da 0x12e025801507d6 0x1354208849f01c1 0x67c0d7406789be)) (q (w 0x4c19082b1049a 0x19c24a83650012 0x9b429c84d509be 0x540e4800b042e) (w 0x206212806781d2 0x4c19080cb0b85 0x83a047c00f0012 0xc6c05581270246)))) (q (q (q (w 0x32e0f380da812f 0xe8c26a87e104cd 0x78426140d98392 0x32c046849b01b2) (w 0x23c1ae8015070a 0x3a403383ef0102 0x7f2065c2170016 0x2ac04b82f30486)) (q (w 0xe1c00a81c90196 0x20404783f10096 0x2c074806707de 0xe442614097842e) (w 0x25c00380050936 0x85c040808f06ba 0xfbc07480150016 0x4a2005c10d00ce))) (q (q (w 0x12c1c3800b028e 0x56014819c8017 0x482025c0210f79 0xc741fd4067859a) (w 0x61c0904081862a 0x25e09f8120811f 0x186a055c5c7048d 0x169c19240cb83e6)) (q (w 0xf8c00740d98262 0x1d6409040db87e6 0x106420b855281bf 0x20bc0a6856081c3) (w 0x14da091c2ed06fa 0x1c5a093c8a91156 0x125c092413f8a92 0x1634374412587e2)))))) (q (q (q (q (q (w 0xf441cf824d0246 0xdac3c1414786fa 0x106c34087ec829b 0x61e2a385e08307) (w 0x67e00f800b0bb5 0x19e20d6c2d70cf1 0x6b40cf85e10a8e 0x67c0c341ad8bae)) (q (w 0xc7c18d861b0bae 0x9c20c3c1ad062e 0x175c2a385e1033e 0xc6c18b831f0c36) (w 0x440d6419f835a 0x75e2a381d6835b 0x3820eec4190875 0xca41c840e18826))) (q (q (w 0x7fe1ab834e83e7 0xee2104c3150799 0x7d4177420b8022 0x87e23c848a843b) (w 0x24211fc04f0495 0x11ec25440918126 0x90623c85968127 0x4ba00cc4690031)) (q (w 0x14c4078412f89de 0x67e2a0819e81e3 0x4820ecc1d90241 0x73c09041398272) (w 0x77e0ef8120839f 0x4820f0c1e10241 0x74409041e383c6 0x196032812083a3)))) (q (q (q (w 0x48202fc05f0241 0x174090405980b2 0x4f609e812080bb 0x4820aec15d0241) (w 0x584090415f82be 0x59e0b3812082c3 0x4820b2c1650241 0x18c09041418282)) (q (w 0x58e0b1812080c7 0x4820c0c1810241 0x614090417f82fe 0x5be0b9816e8243) (w 0x1b7a0a4c1730291 0x8c1198173833e 0x6161b584c68047 0x11820cfc5ef0c69))) (q (q (w 0x1b8c0d7871d05b2 0x6be050871b0cf2 0x2340108039030d 0xcdc15b87bd0612) (w 0x2360988729035e 0x61e28c826f07cd 0x6be0ec81d10325 0x9a0ecc299107d)) (q (w 0x20e40d940278822 0x6ce1be83f70ed2 0xd9c24881e10989 0x91e1d587e48467) (w 0x58209cc13902fd 0x2234044824f0406 0x1afc25180bd08b6 0x13e42a4853f0692))))) (q (q (q (q (w 0x22617585090cd6 0xd242a480950d7d 0x206418740bd85fa 0x190c15685b70af6) (w 0x5ca101c6ad0162 0x80c06080c50902 0xef437940bd817a 0x9fc0bc40c18582)) (q (w 0x30412440c582ee 0x30605e8861060e 0x3842a983830b45 0x190c060836306b2) (w 0x14240f58797055a 0x1c3c27580c50e22 0x13ac062871105d6 0x216443040c18e1e))) (q (q (w 0xbb401c8860818b 0x80e1de871682f3 0x45a125c2d30f79 0x36c08e805b03ba) (w 0xa3c26a828904da 0x9e40e4833d02e6 0xc741ac807e80b7 0x1ddc0c18117052e)) (q (w 0x5cc02d814702f2 0x7cc417833d0546 0xdf4335828f0392 0xd2437480a104f2) (w 0xf0c0c883b50e02 0x1c5c10186f30d7e 0x61c09d859e80b7 0x187c04485110e32)))) (q (q (q (w 0xab42d985b90ede 0x1c3c35680050516 0x1b8c35f87170142 0x1632182190802) (w 0x1a04002809506e9 0xd8c1ac80e10aa6 0x1b8c1758219017a 0xbf438b82030de6)) (q (w 0xd22002c05b0d7e 0x1fe17e8717012a 0x342044c82f0691 0x121405888210bd6) (w 0x11c26184c50936 0xd64183830f056e 0x13d433585530ac2 0x22406081e10e1e))) (q (q (w 0x2843a9807f0d5a 0x1afc38b80050e22 0x22610186f300b6 0x121412781971041) (w 0x146415b85330a6e 0xc7427a88b9036e 0x1fc35680890692 0x1c5c00287110ea6)) (q (w 0x16c35f80a10e1e 0x1c02002c2030de6 0x1c5a002c005118a 0x1600286e90786) (w 0x16e3cf811f0dbd 0x312002c13f0009 0xf4430407f86fa 0x96012804a807b))))))) (q (q (q (q (q (q (w 0x48201cc0390079 0x944246403d82ca 0x2261a0809a8097 0x2241af887d0751) (w 0x97c0ae821c812b 0x340d6409b841a 0x58c06f40bd800e 0x58435140c180ba)) (q (w 0x36e2a38004818b 0x24007801302e5 0x3e1f783e10013 0x1aec005801f0d51) (w 0x148405e80f08027 0x386044839e817b 0x152406d83bd0025 0x4c2a4822a8027))) (q (q (w 0x3c606d8029020a 0x2c00f83c30d4d 0x414009804f01e2 0x1f94009c0db0052) (w 0x4e00986ee81e3 0x4a082c25b0e55 0xef407840138786 0x3c402782c881e3)) (q (w 0x1822009c01301b6 0x3241a540db8b72 0x340b940f182c6 0x23a003c011000e) (w 0xb12006c1df00ca 0x7dc28e40118736 0xe3c12b813a823b 0xc1c02080630656)))) (q (q (q (w 0xdf417586e3061a 0x18da020c0070582 0x48c41e411f82ba 0x4fe4178877101e) (w 0x143c00484330121 0x2a403f82a7105e 0x1fe1be813b0382 0x1c6c1e582090c35)) (q (w 0x3bc0ca409188ea 0x9fc44240a98236 0x2a437e40ef8ba6 0x4ee33d854b0e2e) (w 0xeec38d82c30dd9 0x72c19c85c10262 0x43c127862b01e6 0xa043b9849506ce))) (q (q (w 0x3a417b86450c36 0x6bc2a640f38212 0xbdc30d877304ca 0x3cc084c00701d2) (w 0x152c38b83d701e7 0xba2087c67b0276 0xb14329413b852a 0x8c41cd87cd0b1a)) (q (w 0x9c24a88650e82 0x3440ba829a828f 0x1dbc2bd85bd0402 0x2dc2d985b70e5a) (w 0x4540a386b1055a 0x191409b813b0502 0x18d433d802704aa 0x153209dc2990826))))) (q (q (q (q (w 0x19ec09d811503c6 0x4ee14c8413004e 0x79407482f70011 0x43c09d867b028f) (w 0x43e1eb854b0e2e 0x620a2c145071d 0x6627a88bf08ee 0x210a096c2590259)) (q (w 0xd3403f41618142 0x1fe2cf838d10ee 0x1fa0b1c4210e2d 0x1fe003850d06fa) (w 0x4fa0bac1cf1061 0x81209fc00706fa 0x16cc07e876f01c6 0x140c15680b70516))) (q (q (w 0x7c35840e383d6 0x10440b5401f8016 0x7042e1416b881a 0xdf443b838f028a) (w 0x1bf417b8145800e 0x1ca41eb863507b6 0x43c3618163003e 0x43c36181630222)) (q (w 0xcc4433417985fa 0x18d41ed86fd098a 0x78400f872907ae 0x9c1b3810f0d86) (w 0x1b0c088816302f2 0x1bf20bcc163021e 0x7c394804f0faa 0x4c40e685808307)))) (q (q (q (w 0x5140b584270e36 0x7c39484f10e3a 0x720c3c2f70c6a 0x2d4000806b0576) (w 0x163c2d580d10166 0x4c405f84b30aea 0x5ac07180910e36 0x11440a28401081a)) (q (w 0xbdc322862b030e 0x96c37e810d0226 0x1b741eb863507b6 0x15400f872909e2) (w 0x1b0c0c186ed02f2 0x1b0c0888163021e 0x102000c163021e 0x7610c880f082e))) (q (q (w 0x48c2ca84811079 0x20bc09f880f07c6 0x34c0194041800e 0x3f43b7857b0b12) (w 0x100c14585b30b6e 0x2dc27a81eb055a 0x1b7439080410c8a 0x1d74019c0a10e36)) (q (w 0x141442183bf03da 0x47c15140418c6a 0x31c1498091845a 0x1c04840b3800e) (w 0x125c04a88a88123 0x78404885c701d6 0x256003837d0a1a 0xbc41388b51151)))))) (q (q (q (q (q (w 0x18dc0ae817f0056 0x2543e6805f03c2 0x89c09c402b800e 0x17c01582a30b8e) (w 0x1c0f080950f9a 0x13041b4859a8057 0x3ac24b808108fe 0x1c2e38291053a)) (q (w 0x57402f81208103 0xa8c04886370f9a 0x2cc08b802b0102 0x1ac43ae800703c2) (w 0xae38b871d0082 0x7b2020c8430e2d 0xac38b8041003a 0x45c02c8022803b))) (q (q (w 0x7840b2803d0302 0xefc01981ec8047 0x8c35885031086 0xac31a8717003a) (w 0x210200ec7170eba 0x7b41fb81271106 0x7413780071086 0x20fc157871703c2)) (q (w 0x5dc38e401d8e2e 0x204440786b10432 0x20bc050871b09ea 0x1fc15388a88047) (w 0x2c405b86b10a1a 0x117c3e6402b86fa 0xf8c4548561054e 0xd4358850d00fe)))) (q (q (q (w 0x18ac1b784c70e3a 0xce068804700a2 0x49c0e987fd0e39 0x9bc35888410032) (w 0x1c6c36181b307ee 0x1c7200cc0070142 0xa9c04687cd065e 0x49c28682e506b2)) (q (w 0x804156824f0d62 0x15cc3b785e90e5a 0x4c427a837d0aea 0xcc29080a10e36) (w 0x1efc01186450056 0x28438d837d003a 0x1b0c38b884303da 0x71c0434023800e))) (q (q (w 0x1ac06883b101f2 0x1d72015c0d500a2 0x1c5c0ec87170046 0x7b400c875c8047) (w 0x1c5c00e80230082 0xb4200cc71703b2 0x2200ec25b050e 0x64a011c3a709f6)) (q (w 0x1c12f4033800e 0xf60038222806b 0x158202cc0070be9 0x1c36b405f800e) (w 0x20600382bc80ff 0x68a043c0070479 0x1c081408d800e 0x25600380cc8123))))) (q (q (q (q (w 0x272059c0070659 0x1c3b1409d800e 0x2ae00380aa816b 0x6ba02dc00700b5) (w 0x1c04d40bf800e 0x7605b801c800f 0x1cb420f82ad0e89 0x1ca40f582f10b4a)) (q (w 0x1f1400c86c3003e 0x23a04dc0190d86 0x1312012c141004a 0x8dc1a840cd8932) (w 0x10e421b80890602 0x17341008529090a 0x15d42bc876f0c22 0xb7401280d10e36))) (q (q (w 0x1edc22688370162 0x1bb40f084f10002 0x44431a825b0a1a 0x7c394809b0d62) (w 0x1b0c089805306fa 0xd4c19f40258032 0x1b4269811905be 0x39c29e828d01f6)) (q (w 0x1dbc026851501ca 0x15d42be85770afe 0x13612d84f101a2 0x13405880cd0165) (w 0x109c0b583230e36 0x942008057004e 0x44c322862b00a6 0x1b743908001021a)))) (q (q (q (w 0x44431a86ed03c2 0x1ca4288809b0d62 0x168400c86c3003e 0x7ac0f740258dda) (w 0x1bf400f87290d62 0x44431a8485009e 0x1b0c01281e110de 0x1fec3eb404d8032)) (q (w 0x1b60b98063011e 0x30c044c3350165 0x134060806d0416 0x7c0f080250222) (w 0x18d2012c0190d86 0x4343228111003a 0x64361801f0e52 0x13601280550d62))) (q (q (w 0x904146840b00e9 0x35c035806f043e 0x39c096804b0a52 0x1dbc308858501ca) (w 0x3442ba85730afe 0x12e288825b09e2 0x2c43db805702d5 0x1c8400084350096)) (q (w 0x15400f87290dba 0x1914026850d004a 0x18d4089862b021a 0x13600c86c30222) (w 0x39407380850055 0x16b42b8857b0ace 0x4c406c84b30b56 0x1c6a015c25b00aa)))))))) (q (q (q (q (q (q (q (w 0x18ac31a802b009a 0x43408986450222 0x1ca436e87210002 0x9400c86c3003e) (w 0xae37685a10dda 0x41428287470441 0x144025404d816e 0x44c011862b0162)) (q (w 0x1c8400085810922 0x143421a836b0dba 0x1c7402686b1011a 0x1bf4086864500e6) (w 0x7c3948025009e 0x12e01580190d86 0x13402384c70e39 0x6c0ab404d803a))) (q (q (w 0x11a421784ff094a 0x1f34044401b866e 0x1c74175832f0492 0x14a424484870036) (w 0x1b7439080010a22 0x96c1b5804f09e2 0x1c6c00f87290c6a 0x354069804d0d62)) (q (w 0x185c07280e7033e 0x15a43c085ed0ace 0x12cc2d285ab0b5a 0x96c025871b0262) (w 0x7c39480010c6a 0x434322836b004a 0xac02786fd0d86 0x6436181110032)))) (q (q (q (w 0x1ec09d83a28003 0x1bf41be858d07d6 0x51a00dc0010032 0x1684012c3eb02d6) (w 0x2015c6ed0032 0xac33d404b8a8a 0xfac398402b8002 0x1bf400d858d0906)) (q (w 0x12c394401b8032 0xac0bd801b0097 0x6405485a08037 0x1bb4000801b0cf6) (w 0x113c1b680708037 0xb2c0a080310622 0x138c41b402b80c6 0x1e94011813b0f2a))) (q (q (w 0x4286808d0f9a 0x2b401580190036 0xae00c801b009e 0x714358827f0335) (w 0x1bf427b85990056 0x6c0008635009e 0x17c11f402b8032 0xc9a018c0e90a9a)) (q (w 0x104c026c87b013a 0xac01881e3022a 0x13c000829906d6 0x433d80190036) (w 0x14617580f48057 0xac00c83f10211 0x1ac2015c0010cf6 0x6e4077847f011a))))) (q (q (q (q (w 0x166403987830e3a 0xac02786fd0002 0x6400d836b0c6a 0xbac20986ce80c7) (w 0x1c74322814f0162 0x140c0ad87990b5e 0x13c37e80010266 0x1ae01580190036)) (q (w 0x2343d2813b10f5 0x1694396806b0d62 0x6c031871b0882 0x431a802b0032) (w 0xfc4079402b8096 0xac02786fd0002 0x433d80190036 0x5ac1f480088003))) (q (q (w 0x5c404740198822 0x4052401b8302 0x12e1d7870a8057 0x75c3a240638002) (w 0x1ae000870b01ee 0x11c0bf8045061d 0x1eca00ec6b1003a 0x8a423f831d0a3e)) (q (w 0x304151818100da 0x62c0c681a5003a 0x10cc16084a101ba 0x1ca403586450db6) (w 0x44431a80a1003e 0x130c43783ad0dfa 0xac38b836b03c2 0x438587270d86)))) (q (q (q (w 0x1ac40b28180803b 0xc6425081a50362 0x1ff411b887b083a 0x19140f0886f003a) (w 0x96c05084f100d6 0xeb437e81110c6a 0x1ca4000870b0e4e 0x1b0c0158717003e)) (q (w 0x1162bd889c803b 0x7409884b30b5a 0x284088871b0c6a 0x1ca41d687270dfa) (w 0x2e40158717003e 0x1c2c361806b0c8a 0x151403140018002 0x35c1e240018002))) (q (q (w 0xda4004401d880a 0x600980008057 0x5ca031c3eb028d 0x1044070406b82da) (w 0x130a004c00901ba 0x66435e406d83c2 0x31c286802280df 0x1ee000811c80e3)) (q (w 0x92a042c0130e51 0x9438b4089814e 0x960428013107e 0x94050801f0081) (w 0x1eaa012c013010a 0x12a020c001012e 0x7c2012c0250026 0x92025c0010426)))))) (q (q (q (q (q (w 0x4c361409b8a8a 0xde41ec801c814b 0x79c04f81f8803b 0x2260008088815b) (w 0x602056c0010159 0x784103808f0e2a 0x1b0c0008097015a 0x6204dc0130136)) (q (w 0x9200cc7b709f6 0x42a056c7170a9e 0x1b0c0aa8055021a 0x26c01286ed0a8a) (w 0x4c0b087170142 0x91404087c8804b 0x127c11b80cb071e 0x1c5c012871d0a12))) (q (q (w 0x4c385837d02c2 0x9605087270002 0x22406180c902e5 0x1c2c056850d0032) (w 0x6600980250d62 0x50c31081350f99 0x1c2c28680190d86 0x9400986b103ea)) (q (w 0x6605087270002 0x7b2012c72d09a1 0x4c37e40818032 0x26e00081e88113) (w 0x832050c00103f9 0x410740ad8002 0x30e00082108167 0x29a04fc001013d)))) (q (q (q (w 0x40fa40a78002 0x32e00081f6818f 0x852066c0010391 0x401a40d38002) (w 0x35600081a0806b 0x89201ec0010079 0x40dd40d78002 0x386000823481b3)) (q (w 0x7ea071c0010471 0x410d40e58002 0x33e00080ce81cf 0x9e2075c001034d) (w 0x413540ef8002 0x3d6000818e81e7 0x6aa043c001010d 0x417c40f98002))) (q (q (w 0x3f6000833c81f7 0x10a048c0010121 0x402440438002 0x40e00083768093) (w 0x52a057c001015d 0x405e41058002 0x25e0008096817b 0x492055c0010155)) (q (w 0x409e41098002 0x19e00080668217 0x1a078c00101e1 0x20400240018002) (w 0x3c1ae80bc800f 0x21404b8041057e 0x186a020c545000e 0x2174019849100f6))))) (q (q (q (q (w 0x40c1e58509018a 0x1ee04b871d0862 0x166406a81b90065 0x1ca40bd804b029a) (w 0x151400c80130dfa 0x6f40c04033800e 0x6e0f0806d0036 0x1a4121802101c1)) (q (w 0xec1b5837105fe 0x60404780270036 0x1ec0f0823308a2 0xcc04b80130d86) (w 0x1142db401b800e 0x55405b85550043 0x1cc086871d0c8a 0xcc361801b02f6))) (q (q (w 0x1c00c80130dfa 0x54123806e800f 0xeb437e40158032 0x6400a81288037) (w 0x1ac2003c033000e 0x4a2003c0070026 0x6404440158026 0xd40ae81808077)) (q (w 0x4052404583c2 0x10400380670a1a 0x1141d686bc8097 0x1040038067012e) (w 0xaa020c04b0076 0x1d72015c08b06be 0x39406480d7019a 0x1c2c38b80910a1a)))) (q (q (q (w 0xcc00380130d86 0x6d43f4817a808b 0x8bc064816f0fe6 0x1c2c048850d01ca) (w 0xec02280130d86 0x1040038043018e 0x6400a40078066 0x1ac2003c007072e)) (q (w 0x1200ac4f90a06 0xd640934019907e 0x3bc05a8463061e 0x3ac0b940339086) (w 0x29c0b9403b81fa 0x42c0614041813e 0x1740af80de8087 0x3c4000803a808b))) (q (q (w 0x10a01dc0c70a1a 0x10e07e8173014e 0x12e02e816701bd 0x19e12e82530ab9) (w 0x12c02282610615 0x784001805d05da 0x3f40194003800e 0x12438b81ed019a)) (q (w 0x28c009870b0e2e 0x3b200cc0070032 0xc262810b0106 0x1941b7800d0986) (w 0x75c00c400383c2 0xdac0264005800a 0x3d2006c00700c6 0x3405f8411001e))))))) (q (q (q (q (q (q (w 0x4c38d400d8062 0xd7437d4019800e 0x75401e800f0a62 0xdac0364033807a) (w 0x12605681a8808b 0x1c1be80cf076d 0x1360f280708097 0x2543e584e300d5)) (q (w 0x1761b5805105d6 0x1f43a080390055 0xccc020811503a2 0x9d4221803d108e) (w 0x1634241811b07d6 0x341be80f9032a 0x2c07b85a1000e 0x196394800d0dda))) (q (q (w 0x191420980630b41 0x1ca400686ed00ca 0x1dcc013887a801b 0xe82032c3f101a6) (w 0x17c05080eb0f82 0x13c09b8027020a 0x1a6394806501d2 0x1a401e81d50061)) (q (w 0x2c10b8065022a 0x26a018c0050e52 0x138407580698292 0x1c069810901e6) (w 0x1f40ea802a80d7 0x10408a87410072 0x9d401e88470666 0x1634241811b07d6)))) (q (q (q (w 0x1c074837d032a 0x3dc018802b8ca6 0x1ca4006806b0016 0x12bc0ff400b800a) (w 0x90c0758107007a 0x3c04e883d074e 0x1914209887b03ca 0x18c329400d8e52)) (q (w 0x3432280318826 0x1400987290016 0x3c06c80868017 0x2ca006c50d074e) (w 0x17c184802f005a 0x3e074836b026e 0xcc43d8011004d 0x343e68061001e))) (q (q (w 0x31c3948065022a 0x34209804c801b 0x194a006c7290d62 0x34394802b0152) (w 0x3401880050532 0x3600287290532 0x2c006801f0d85 0x1c2c00280130e52)) (q (w 0xdec1b9400b8026 0x1452006c5a300fe 0xbac200871d02fa 0x1b1c43d832305ba) (w 0x128c31582a50942 0x114001804910de 0x264281852103c2 0xf6c1b58721042e))))) (q (q (q (q (w 0x13c37e81110c6a 0x1408686450516 0x84304400f800e 0x460868645016e) (w 0x100431585770a29 0x86191811301a2 0x6141248047001a 0x4438e805105d6)) (q (w 0xf6c05b828b001e 0x44408686350c8a 0xdac37e85450d86 0x85c04c8005009e) (w 0x2a007c0070e42 0x100430c40118a8a 0x130421585730946 0x2bc42388af01a2))) (q (q (w 0x9e003800510ce 0x10f40ac852709e5 0x15cc2bf85e9004a 0x26c09580d10aea) (w 0x128c257842f006a 0x12c260871d09b6 0xa94214833b093e 0x9c1eb823700ae)) (q (w 0xdf4089862b00a6 0x140c27785110a42 0x78402487210132 0x18d414580b7042e) (w 0x1408686450222 0x9637685a1000e 0x14fc03c80770125 0x161439b80ff1042)))) (q (q (q (w 0x15d42b984010bd2 0xadc45780d10856 0xf64292886710ee 0x13bc28883d707ba) (w 0x85c04c85030032 0x141be828b016e 0x19c279402b800e 0x1554205810102a2)) (q (w 0x15fc15c872d0a2a 0x3442ba85730aee 0x2dc02a82170132 0x18d4315802b0516) (w 0x1439080f90226 0x1bb400c802500aa 0x4436185a10c8a 0x64005800f0dda))) (q (q (w 0x44361810d0026 0x12007c013000a 0x46009800b0eb6 0x4022817508fd) (w 0x1402e850d011a 0x3640ed83fe8003 0xdac28680ab0046 0x622011c00500ba)) (q (w 0x54c30285c90476 0x102c22a82ab006e 0x1e0427f84010a76 0x14f43ed822e804b) (w 0x1e04012807504f6 0x15d42b9857f0b0a 0x2c43e682b5002e 0x44c266862b0046)))))) (q (q (q (q (q (w 0x151436180010506 0x1c741ed84ff085e 0xbf4027805d0dfa 0x13bc2888521000a) (w 0x18d428680c70dba 0xa841ef8008802f 0x3ac05380af059e 0x16841be80cf00b6)) (q (w 0x5c37685450d86 0x1914063850d0022 0x4c00c80050d62 0x3c222800b0a42) (w 0x38c2c34009800e 0x4c007800901ee 0x112428a40098016 0xc8c19884010fae))) (q (q (w 0x12841ed862b0856 0x21bc37e8003054a 0x1c84290804f06d6 0x1431a86450dba) (w 0x9a001c00703c2 0x44c02985a1046e 0x1bb4233871d0956 0x78402485b10006)) (q (w 0xa2c05b85110a42 0x5435885450d86 0xe00380050c8a 0x11c00683db0041) (w 0x61427e86fd05b6 0x1bb438e804f00a2 0x1b0c001847508d2 0x1ac405b828b0a8a)))) (q (q (q (w 0x191436e8721000a 0x194a001c0070c6a 0x1c72000c0010076 0x11d423486ed00ba) (w 0xc2a286c30002 0x4342c34001800a 0x4c00280110002 0x67400480190016)) (q (w 0x400983888003 0x128424e887a8007 0x141b584c5054a 0x1243938009800e) (w 0xebc2908397042e 0x2e002810d03c2 0x30400480ad0085 0x1c9c0f08005021a))) (q (q (w 0xeb437e800b0d62 0xebc29080030d86 0x2600083970026 0xa8406580af00d1) (w 0x2e003805903b6 0x14fc30f857d0569 0x140400584c30946 0x1ca428880bb001b)) (q (w 0xa2c0008409003e 0x18ac1b580090d62 0x1b0c00286450226 0x18c2007c0130006) (w 0x36c30f4011800e 0x128c255853f0e3a 0x3c1f482370022 0x7c39485110a02))))) (q (q (q (q (w 0x1ac414580010812 0x14322836b0012 0x1c9c00980030d86 0x4c000801b0002) (w 0x1400186c3021a 0x102400640038026 0x7c39485110172 0xeb437e81130c56)) (q (w 0x4c32280090726 0x14000872706d6 0xa8406e86fa801b 0xad2007c007006a) (w 0x5240ed81a5037e 0x8dc00780e701d6 0x1024280800d07d2 0x7c39485110172))) (q (q (w 0xeb437e81130c56 0xc00480c70726 0x1c9c1b580130c8a 0x3600380050002) (w 0x121c22a82a90e85 0xadc0e188210946 0x743c0838d007e 0x22ec116812f0bd2)) (q (w 0x10bc23485750ae6 0xd438e82b502d2 0x2c0b982a30732 0x31c39080fb015e) (w 0x522005c4ef0172 0x39c07582a303b6 0x2c1f48237001e 0xdac006827b050a)))) (q (w 0x1ca428080190e4e 0x1bf4089862b003e 0xe4c0888635075a 0x140018009018e) (w 0x1c00980010c8a 0x19ec01480008007 0x14001810d0d86 0x26)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h63 h64 h80 h92 h116 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s2675166 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1309 u10 10) u28 28),Z2382,Z3820⟩,⟨Z345,(R u63 Z1563 63),(R u101 (R u85 Z2745 85) 101),Z4020⟩,⟨(R u80 Z751 80),Z1841,(R u63 (R u57 Z3011 57) 63),Z4124⟩,⟨(R (R Z1037 u92 92) u116 116),(R u121 Z2100 121),Z3454,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1366 u28 28),(R u64 (R u44 Z2447 44) 64),Z3898⟩,⟨Z502,(R u80 Z1646 80),Z2804,Z4048⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z3158,(R Z4156 u124 124)⟩,⟨(R u85 Z1106 85),(R Z2218 u108 108),Z3528,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1478 85),Z2565,Z3971⟩,⟨Z551,Z1749,(R (R u120 Z2909 120) u128 128),Z4074⟩,⟨Z925,(R u101 Z1985 101),(R u64 (R u63 Z3265 63) 64),Z925⟩,⟨(R u85 Z1171 85),(R u44 (R u12 Z2242 12) 44),Z3616,(R u85 Z1171 85)⟩⟩,⟨⟨Z180,Z1530,(R Z2644 u116 116),Z3995⟩,⟨(R Z669 u69 69),Z1782,(R u121 Z2941 121),Z4099⟩,⟨Z969,Z2048,Z3330,Z969⟩,⟨(R u120 Z1226 120),Z2358,Z3735,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1314 u10 10) u28 28),(R u63 Z2401 63),Z3854⟩,⟨(R u80 Z396 80),(R u63 Z1571 63),Z2771,Z4024⟩,⟨(R u80 Z807 80),(R Z1866 u108 108),(R u121 Z3039 121),Z4128⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2142 u10 10),Z3465,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1385,(R u80 Z2476 80),Z3908⟩,⟨(R Z506 u76 76),(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56),Z4054⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),Z3183,(R Z4165 u124 124)⟩,⟨(R u85 Z1112 85),Z2222,Z3566,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1490 85),(R (R Z2589 u116 116) u122 122),Z3981⟩,⟨Z558,Z1753,(R u57 Z2921 57),Z4081⟩,⟨Z932,(R u101 Z1997 101),(R u64 (R u63 Z3271 63) 64),Z932⟩,⟨Z1194,(R u101 Z2311 101),Z3644,Z1194⟩⟩,⟨⟨(R Z189 u76 76),Z1538,Z2651,Z3999⟩,⟨(R u80 Z698 80),Z1798,(R (R u121 Z2945 121) u122 122),Z4105⟩,⟨Z979,(R u120 Z2053 120),Z3339,Z979⟩,⟨Z1235,Z2366,Z3776,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1338 u92 92) u122 122),Z2413,Z3874⟩,⟨(R u65 Z440 65),Z1584,(R u120 Z2791 120),Z4035⟩,⟨(R u80 Z819 80),(R (R Z1870 u108 108) u116 116),(R u63 (R u57 Z3106 57) 63),Z4134⟩,⟨(R u85 Z1069 85),(R (R Z2167 u108 108) u122 122),Z3512,(R u85 Z1069 85)⟩⟩,⟨⟨Z87,(R Z1390 u92 92),(R u121 Z2516 121),Z3948⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),Z2851,(R Z4062 u124 124)⟩,⟨Z898,(R u101 Z1937 101),Z3204,Z898⟩,⟨(R u21 Z1133 21),(R u44 Z2231 44),Z3572,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1507,Z2594,Z3985⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z1757,(R u57 Z2927 57),Z4085⟩,⟨Z941,Z2011,(R u64 Z3283 64),Z941⟩,⟨(R u120 Z1215 120),(R u101 Z2320 101),Z3663,(R u120 Z1215 120)⟩⟩,⟨⟨(R Z297 u69 69),Z1544,Z2661,Z4006⟩,⟨(R u80 Z710 80),Z1808,(R u57 Z2953 57),Z4114⟩,⟨Z988,(R u120 Z2057 120),Z3395,Z988⟩,⟨(R u57 Z1248 57),Z2371,Z3783,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1362 u28 28),Z2426,Z3880⟩,⟨(R u65 Z449 65),Z1606,(R u120 Z2795 120),Z4039⟩,⟨Z830,(R u101 Z1891 101),(R u121 Z3137 121),Z4139⟩,⟨(R u21 Z1085 21),Z2196,Z3519,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),Z2560,Z3962⟩,⟨(R u12 Z519 12),Z1724,(R u120 Z2901 120),Z4067⟩,⟨Z921,Z1957,(R (R Z3210 u122 122) u128 128),Z921⟩,⟨(R u85 Z1159 85),(R u44 Z2237 44),Z3579,(R u85 Z1159 85)⟩⟩,⟨⟨Z173,Z1518,Z2639,Z3990⟩,⟨Z660,Z1761,(R u121 Z2937 121),Z4092⟩,⟨Z954,(R u120 Z2043 120),Z3321,Z954⟩,⟨(R u120 Z1221 120),Z2339,Z3672,(R u120 Z1221 120)⟩⟩,⟨⟨Z309,Z1551,(R u37 (R u21 Z2710 21) 37),(R Z4012 u124 124)⟩,⟨Z735,Z1814,(R u63 (R u57 Z3000 57) 63),Z4118⟩,⟨(R Z1013 u28 28),(R u57 Z2076 57),Z3436,(R Z1013 u28 28)⟩,⟨(R u121 Z1271 121),Z2375,Z3789,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1310 u28 28),(R u63 Z2392 63),Z3830⟩,⟨(R Z352 u69 69),(R u63 Z1566 63),(R u101 (R u85 Z2746 85) 101),Z4021⟩,⟨(R u80 Z752 80),Z1848,(R u63 (R u57 Z3012 57) 63),Z4125⟩,⟨(R (R Z1039 u92 92) u116 116),(R u121 Z2102 121),Z3456,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z64 65),Z1367,Z2463,Z3899⟩,⟨Z503,(R (R Z1654 u92 92) u128 128),Z2806,Z4051⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u64 Z3160 64),(R Z4157 u124 124)⟩,⟨(R u85 Z1107 85),(R Z2219 u108 108),Z3545,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z2566,Z3972⟩,⟨Z554,Z1750,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4076 u124 124)⟩,⟨Z927,(R u101 Z1987 101),(R u64 (R u63 Z3267 63) 64),Z927⟩,⟨Z1180,(R u44 (R u12 Z2243 12) 44),Z3632,Z1180⟩⟩,⟨⟨Z183,Z1533,(R Z2645 u116 116),Z3996⟩,⟨Z681,Z1787,(R u121 Z2942 121),Z4100⟩,⟨Z970,(R u120 Z2049 120),Z3331,Z970⟩,⟨(R u120 Z1227 120),Z2361,Z3756,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1331,(R u63 Z2402 63),Z3861⟩,⟨Z402,(R u63 Z1572 63),(R Z2776 u56 56),Z4025⟩,⟨(R u80 Z811 80),(R Z1867 u116 116),(R u121 Z3040 121),(R Z4130 u124 124)⟩,⟨(R u85 Z1060 85),Z2161,Z3500,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1387,(R (R Z2482 u108 108) u128 128),(R Z3915 u124 124)⟩,⟨(R Z507 u76 76),(R u37 (R u1 Z1677 1) 37),(R u120 Z2838 120),Z4055⟩,⟨Z883,(R u101 Z1933 101),Z3192,Z883⟩,⟨Z1128,(R u44 Z2226 44),Z3568,Z1128⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1493 85),(R (R Z2591 u116 116) u122 122),Z3982⟩,⟨(R Z559 u76 76),Z1754,(R u57 Z2922 57),Z4082⟩,⟨Z933,(R u101 Z1998 101),(R u64 (R u63 Z3274 63) 64),Z933⟩,⟨Z1199,(R u101 Z2313 101),Z3651,Z1199⟩⟩,⟨⟨Z258,Z1539,Z2655,Z4000⟩,⟨(R u80 Z700 80),Z1799,(R u57 Z2948 57),Z4108⟩,⟨Z980,(R u120 Z2054 120),Z3341,Z980⟩,⟨(R u57 Z1239 57),Z2367,Z3778,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),Z2415,Z3875⟩,⟨(R u65 Z441 65),Z1585,(R u120 Z2792 120),Z4036⟩,⟨(R u80 Z823 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),Z4135⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2168 u122 122),Z3514,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1391 u92 92),Z2537,Z3951⟩,⟨(R u12 Z513 12),(R u101 (R u65 Z1703 65) 101),(R Z2858 u127 127),Z4063⟩,⟨Z899,(R u101 Z1938 101),(R (R Z3205 u122 122) u128 128),Z899⟩,⟨(R u21 Z1144 21),(R u44 (R u12 Z2232 12) 44),Z3574,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z159 12),Z1510,Z2615,Z3986⟩,⟨Z619,Z1758,(R u57 Z2929 57),Z4086⟩,⟨Z943,Z2018,Z3317,Z943⟩,⟨(R u120 Z1217 120),(R u101 Z2322 101),Z3665,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z298 u69 69),Z1545,Z2662,Z4007⟩,⟨(R u80 Z711 80),Z1809,(R u57 Z2954 57),Z4115⟩,⟨Z989,Z2064,Z3432,Z989⟩,⟨(R u57 Z1251 57),Z2372,Z3784,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1363 u28 28),(R Z2432 u127 127),Z3881⟩,⟨Z455,(R (R Z1627 u16 16) u28 28),Z2796,Z4040⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R u121 Z3138 121),(R Z4145 u124 124)⟩,⟨Z1102,Z2214,Z3521,Z1102⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1452 21),Z2562,Z3967⟩,⟨(R u12 Z522 12),Z1728,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4068⟩,⟨Z922,Z1958,(R u64 (R u63 Z3219 63) 64),Z922⟩,⟨(R u85 Z1166 85),(R u44 (R u12 Z2238 12) 44),Z3613,(R u85 Z1166 85)⟩⟩,⟨⟨Z174,Z1519,(R Z2641 u116 116),Z3991⟩,⟨(R Z665 u69 69),Z1763,(R u121 Z2938 121),Z4093⟩,⟨Z962,Z2044,Z3322,Z962⟩,⟨(R u120 Z1223 120),Z2348,Z3688,(R u120 Z1223 120)⟩⟩,⟨⟨(R Z323 u5 5),Z1553,(R u37 (R u21 Z2716 21) 37),Z4013⟩,⟨Z738,Z1817,(R u57 Z3001 57),Z4119⟩,⟨(R Z1015 u28 28),(R u57 Z2083 57),Z3437,(R Z1015 u28 28)⟩,⟨(R u121 Z1274 121),Z2377,Z3792,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1311 u10 10) u28 28),Z2395,Z3833⟩,⟨Z369,(R u63 Z1569 63),Z2753,Z4022⟩,⟨(R u80 Z753 80),Z1851,(R u57 Z3014 57),Z4126⟩,⟨(R (R Z1040 u92 92) u116 116),(R u121 Z2106 121),Z3460,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z65 65),Z1379,(R u80 Z2465 80),Z3905⟩,⟨Z504,Z1659,(R u63 Z2823 63),Z4052⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u64 Z3172 64),Z4158⟩,⟨(R u85 Z1109 85),(R Z2220 u108 108),Z3563,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),Z2567,(R Z3978 u124 124)⟩,⟨Z556,Z1751,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4077⟩,⟨Z929,(R u101 Z1995 101),(R u64 (R u63 Z3268 63) 64),Z929⟩,⟨Z1182,Z2299,Z3635,Z1182⟩⟩,⟨⟨Z186,Z1536,Z2649,Z3997⟩,⟨(R (R Z694 u10 10) u16 16),Z1796,(R u121 Z2943 121),Z4103⟩,⟨Z971,Z2050,Z3334,Z971⟩,⟨(R u120 Z1228 120),Z2362,Z3763,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1336 u92 92) u122 122),Z2409,Z3866⟩,⟨(R u65 Z434 65),(R u63 Z1573 63),(R Z2777 u56 56),(R Z4031 u124 124)⟩,⟨(R u80 Z813 80),(R (R Z1868 u108 108) u116 116),(R u121 Z3041 121),Z4131⟩,⟨(R u85 Z1062 85),(R (R Z2164 u108 108) u122 122),Z3508,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1388 u92 92),Z2488,Z3942⟩,⟨(R Z508 u76 76),(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),Z4056⟩,⟨Z894,(R u101 Z1934 101),Z3193,Z894⟩,⟨Z1129,(R u44 (R u12 Z2227 12) 44),Z3569,Z1129⟩⟩,⟨⟨Z154,Z1496,(R Z2592 u122 122),Z3983⟩,⟨(R Z560 u76 76),Z1755,(R u57 Z2925 57),Z4083⟩,⟨Z934,(R u101 Z2000 101),(R u64 Z3277 64),Z934⟩,⟨(R Z1206 u56 56),(R u101 Z2316 101),Z3656,(R Z1206 u56 56)⟩⟩,⟨⟨Z261,Z1541,Z2656,Z4001⟩,⟨(R u80 Z701 80),Z1800,(R u57 Z2950 57),(R Z4111 u124 124)⟩,⟨Z982,Z2055,Z3351,Z982⟩,⟨(R u57 Z1242 57),Z2368,Z3780,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1340 u92 92) u122 122),Z2417,Z3876⟩,⟨(R u65 Z443 65),(R Z1603 u127 127),(R u120 Z2793 120),Z4037⟩,⟨(R u80 (R Z824 u76 76) 80),(R u101 Z1889 101),(R u57 Z3112 57),Z4136⟩,⟨(R u21 Z1080 21),(R (R Z2169 u108 108) u122 122),Z3515,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1392 u92 92),Z2541,(R Z3958 u124 124)⟩,⟨(R u12 Z517 12),(R u101 (R u65 Z1704 65) 101),(R u120 Z2888 120),Z4065⟩,⟨Z903,(R u101 Z1939 101),(R (R Z3206 u122 122) u128 128),Z903⟩,⟨(R u85 Z1156 85),(R u44 (R u12 Z2233 12) 44),Z3577,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1512,Z2616,Z3987⟩,⟨Z621,Z1759,(R u121 Z2935 121),Z4087⟩,⟨Z945,Z2024,Z3318,Z945⟩,⟨(R u120 Z1218 120),Z2325,Z3668,(R u120 Z1218 120)⟩⟩,⟨⟨Z305,Z1546,Z2663,Z4008⟩,⟨(R u80 Z712 80),Z1811,(R u57 Z2955 57),Z4116⟩,⟨Z1001,(R u57 Z2070 57),Z3433,Z1001⟩,⟨(R u121 Z1265 121),Z2373,Z3786,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z1364 u28 28),(R Z2434 u127 127),Z3883⟩,⟨Z492,(R u80 Z1635 80),Z2797,Z4041⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R u121 Z3150 121),(R Z4151 u124 124)⟩,⟨(R u85 Z1103 85),Z2215,Z3524,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1464 21),Z2563,Z3968⟩,⟨Z531,Z1732,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4069⟩,⟨Z923,(R u37 Z1970 37),(R u64 (R u63 Z3220 63) 64),Z923⟩,⟨(R u85 Z1168 85),(R u44 (R u12 Z2239 12) 44),Z3614,(R u85 Z1168 85)⟩⟩,⟨⟨Z177,Z1520,(R Z2642 u116 116),Z3992⟩,⟨(R Z666 u69 69),Z1765,(R u121 Z2939 121),(R Z4097 u124 124)⟩,⟨Z967,(R u120 Z2045 120),Z3325,Z967⟩,⟨(R u120 Z1224 120),Z2349,Z3708,(R u120 Z1224 120)⟩⟩,⟨⟨Z332,Z1559,(R u101 (R u85 Z2736 85) 101),Z4014⟩,⟨(R Z747 u16 16),Z1818,(R u57 Z3003 57),(R Z4121 u124 124)⟩,⟨Z1027,(R u121 Z2093 121),Z3439,Z1027⟩,⟨(R u121 Z1277 121),Z2379,Z3810,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1312 u10 10) u28 28),(R u63 Z2398 63),Z3841⟩,⟨(R Z378 u16 16),Z1570,Z2770,Z4023⟩,⟨(R u80 Z755 80),(R (R Z1865 u108 108) u116 116),(R u57 Z3015 57),Z4127⟩,⟨(R (R Z1041 u92 92) u116 116),Z2117,Z3463,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z67 65),Z1384,(R u80 Z2470 80),Z3907⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),(R u63 Z2824 63),Z4053⟩,⟨(R u85 (R u65 Z873 65) 85),Z1931,(R u64 Z3173 64),Z4159⟩,⟨(R u85 Z1111 85),(R Z2221 u108 108),Z3564,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R u85 Z1488 85),(R (R Z2588 u116 116) u122 122),Z3979⟩,⟨Z557,Z1752,(R u57 Z2918 57),Z4079⟩,⟨Z930,(R u101 Z1996 101),(R u64 (R u63 Z3270 63) 64),Z930⟩,⟨Z1188,(R u101 Z2304 101),Z3639,Z1188⟩⟩,⟨⟨(R Z188 u76 76),Z1537,Z2650,Z3998⟩,⟨(R (R Z697 u10 10) u16 16),Z1797,(R u121 Z2944 121),Z4104⟩,⟨Z972,(R u120 Z2051 120),Z3337,Z972⟩,⟨Z1229,Z2365,Z3775,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1337 u92 92) u122 122),Z2412,Z3868⟩,⟨(R u65 Z437 65),Z1580,(R u120 Z2790 120),Z4032⟩,⟨(R u80 Z818 80),(R (R Z1869 u108 108) u116 116),(R u64 (R u44 Z3069 44) 64),Z4133⟩,⟨(R u85 Z1066 85),(R (R Z2166 u108 108) u122 122),Z3509,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1389 u92 92),(R u57 Z2490 57),Z3947⟩,⟨(R Z511 u76 76),(R u101 (R u65 Z1692 65) 101),(R u120 Z2842 120),Z4059⟩,⟨Z896,(R u101 Z1936 101),Z3194,Z896⟩,⟨(R u21 Z1130 21),(R u44 (R u12 Z2230 12) 44),Z3570,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1500,(R (R Z2593 u116 116) u122 122),Z3984⟩,⟨(R u44 (R u12 Z574 12) 44),Z1756,(R u57 Z2926 57),Z4084⟩,⟨Z936,Z2009,(R u64 Z3280 64),Z936⟩,⟨Z1213,(R u101 Z2317 101),Z3661,Z1213⟩⟩,⟨⟨Z262,Z1542,Z2657,Z4003⟩,⟨(R u80 Z709 80),Z1801,(R u57 Z2951 57),Z4112⟩,⟨Z985,(R u120 Z2056 120),Z3390,Z985⟩,⟨(R u57 Z1245 57),Z2369,Z3782,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z35,Z1341,Z2421,Z3879⟩,⟨(R u65 Z447 65),(R Z1605 u127 127),(R u120 Z2794 120),Z4038⟩,⟨(R u80 (R Z825 u76 76) 80),(R u101 Z1890 101),(R u57 Z3124 57),(R Z4138 u124 124)⟩,⟨(R u21 Z1081 21),Z2170,Z3517,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1393,Z2554,Z3961⟩,⟨(R u12 Z518 12),Z1712,(R u120 Z2889 120),Z4066⟩,⟨Z920,(R u101 Z1941 101),(R (R Z3207 u122 122) u128 128),Z920⟩,⟨(R u85 Z1157 85),(R u44 (R u12 Z2236 12) 44),Z3578,(R u85 Z1157 85)⟩⟩,⟨⟨Z164,Z1517,Z2618,Z3988⟩,⟨Z622,Z1760,(R u121 Z2936 121),Z4089⟩,⟨Z946,Z2042,Z3319,Z946⟩,⟨Z1219,Z2329,Z3670,Z1219⟩⟩,⟨⟨Z308,Z1547,Z2667,(R Z4011 u124 124)⟩,⟨Z724,Z1813,(R u57 Z2956 57),Z4117⟩,⟨(R Z1011 u28 28),(R u57 Z2074 57),Z3434,(R Z1011 u28 28)⟩,⟨(R u121 Z1268 121),Z2374,Z3787,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1365 u28 28),Z2435,Z3886⟩,⟨Z495,(R u80 Z1640 80),Z2799,(R Z4047 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R Z3155 u127 127),Z4152⟩,⟨(R u85 Z1104 85),(R Z2217 u108 108),Z3525,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1475 85),Z2564,Z3970⟩,⟨Z550,Z1734,(R u120 (R Z2908 u116 116) 120),Z4070⟩,⟨Z924,Z1983,(R u63 Z3237 63),Z924⟩,⟨(R u85 Z1170 85),(R u44 (R u12 Z2241 12) 44),Z3615,(R u85 Z1170 85)⟩⟩,⟨⟨Z179,Z1527,(R Z2643 u116 116),Z3993⟩,⟨(R Z668 u69 69),Z1772,(R u121 Z2940 121),(R Z4098 u124 124)⟩,⟨Z968,(R u120 Z2047 120),Z3328,Z968⟩,⟨Z1225,Z2356,Z3724,Z1225⟩⟩,⟨⟨Z333,(R u63 Z1560 63),(R u101 (R u85 Z2742 85) 101),Z4019⟩,⟨(R Z749 u16 16),Z1822,(R u63 (R u57 Z3010 57) 63),Z4122⟩,⟨(R Z1036 u92 92),(R u121 Z2096 121),Z3452,(R Z1036 u92 92)⟩,⟨Z1288,Z2380,Z3816,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
