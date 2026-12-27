import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (lf 286725) (lf 1080961229026328744) (lf 131407143526599) (lf 3195245)) (node (lf 7674566190327676371080) (lf 4228309039) (lf 9298226494919463764140) (lf 117658348077086)) (node (lf 981886983818403986) (lf 15906513101) (lf 1153060608667254972) (lf 16107724912)) (node (lf 10920940892388331929608) (lf 14967087323) (lf 3326251) (lf 10920940892388331929608))) (node (node (lf 4630585349) (lf 846777897163571364) (lf 66528037642281) (lf 3424633)) (node (lf 46730922074131) (lf 1859779) (lf 1974385) (lf 15301640227)) (node (lf 52231030431767) (lf 62128917192783) (lf 1157563659344281824) (lf 126458199326806)) (node (lf 1532067) (lf 68725718556749) (lf 3408193) (lf 1532067))) (node (node (lf 11208351879) (lf 4094124059) (lf 16712081641) (lf 125353990062096)) (node (lf 117110136283269) (lf 15503777927) (lf 2056419) (lf 15771959336)) (node (lf 29140078370853) (lf 14430134419) (lf 3178761) (lf 131956697071716)) (node (lf 15906218125) (lf 15101321435) (lf 3342667) (lf 15906218125))) (node (node (lf 9731907717) (lf 8389107757) (lf 68726792429613) (lf 138548666662936)) (node (lf 118208171532423) (lf 1679555) (lf 2072827) (lf 15435874358)) (node (lf 8412490009117514285188) (lf 1843415) (lf 3490077) (lf 8412490009117514285188)) (node (lf 8781505959783715618958) (lf 1876069) (lf 3211615) (lf 8781505959783715618958)))) (node (node (node (lf 1335429) (lf 12550824083) (lf 1071984270166999206) (lf 3211631)) (node (lf 7674638256168252833928) (lf 12819325087) (lf 62129856700463) (lf 138549069316126)) (node (lf 10478164998020038606868) (lf 8707854109071898083468) (lf 140754267521246) (lf 16913031292)) (node (lf 8560118009301034123428) (lf 9224371956933029675162) (lf 3506485) (lf 8560118009301034123428))) (node (node (lf 11074084997) (lf 846777897163456660) (lf 128108608659625) (lf 3539321)) (node (lf 29139004497941) (lf 11953868503918561476612) (lf 13577312605488510992432) (lf 1335403)) (node (lf 8191210140627843104910) (lf 62128917192721) (lf 3252619) (lf 136353804124246)) (node (lf 4094042157) (lf 139103322218653) (lf 3522881) (lf 4094042157))) (node (node (lf 7305658333200028598407) (lf 12819325107) (lf 893035) (lf 10939990040)) (node (lf 30238247673875) (lf 1712327) (lf 1728691) (lf 116560312827956)) (node (lf 29140078338053) (lf 51132995510293) (lf 3277077) (lf 131956831289446)) (node (lf 3288719375) (lf 14967070879) (lf 3260753) (lf 3288719375))) (node (node (lf 9887797121270329483268) (lf 95509714816837451367415836) (lf 139104396091621) (lf 10469425180)) (node (lf 963857191877664902) (lf 1794243) (lf 2056379) (lf 16643981366)) (node (lf 56628540153895) (lf 1761433) (lf 3227941) (lf 56628540153895)) (node (lf 7583703087) (lf 1603340847951945796) (lf 3375457) (lf 7583703087)))) (node (node (node (lf 1597575) (lf 1387141674136010772) (lf 62129454243941) (lf 3441009)) (node (lf 10403094675) (lf 21475344444) (lf 132507192058063) (lf 1335350)) (node (lf 121506572181645) (lf 5436465167) (lf 137454927200446) (lf 126458065109076)) (node (lf 8560118009301034107016) (lf 53332555816989) (lf 3522875) (lf 8560118009301034107016))) (node (node (lf 7231862348606289805445) (lf 136901614280873) (lf 16712016103) (lf 3416479)) (node (lf 46732801155093) (lf 15369543813) (lf 141303419363505) (lf 16643981347)) (node (lf 88521357631633) (lf 14027448465) (lf 3350935) (lf 15033262176)) (node (lf 7315365933) (lf 8265136760400524181660) (lf 3227973) (lf 7315365933))) (node (node (lf 13745036271621) (lf 1548349) (lf 1925347) (lf 13087473688)) (node (lf 47830836387863) (lf 1044949476048404616) (lf 991287) (lf 131953475846196)) (node (lf 99517413531813) (lf 1531274456545656852) (lf 3408153) (lf 16108052592)) (node (lf 11879702695) (lf 14966972575) (lf 3424597) (lf 11879702695))) (node (node (lf 112710479126669) (lf 103915996946589) (lf 139104396091565) (lf 123155772080156)) (node (lf 153933305790472) (lf 6241787981) (lf 208915598770236) (lf 14362001475)) (node (lf 127004935774343) (lf 16711852185) (lf 3424553) (lf 127004935774343)) (node (lf 3288670225) (lf 1062977070778040516) (lf 3490145) (lf 3288670225)))) (node (node (node (lf 1089541) (lf 1387141674136010772) (lf 66527500754985) (lf 3539313)) (node (lf 7748434236364146507923) (lf 581699) (lf 16040911055) (lf 14228414548)) (node (lf 8117414157133615890572) (lf 16040845519) (lf 17249018081) (lf 136353669906516)) (node (lf 1417379) (lf 53332555767837) (lf 3211583) (lf 1417379))) (node (node (lf 2617434119) (lf 136351858458776) (lf 16175145189) (lf 3539325)) (node (lf 99516339626131) (lf 14430101703) (lf 8892402629997261095088) (lf 11274731560)) (node (lf 1368227) (lf 16175079633) (lf 3514795) (lf 138553498501216)) (node (lf 12684992677) (lf 53332690001999) (lf 3162443) (lf 12684992677))) (node (node (lf 9740061023700435124228) (lf 4094074925) (lf 62129722662957) (lf 126454038577176)) (node (lf 84023517546408279781031942) (lf 745551) (lf 2039929) (lf 14227767350)) (node (lf 125905424130181) (lf 14430036119) (lf 3522841) (lf 138555109113976)) (node (lf 11745419407) (lf 193520556818512) (lf 3359063) (lf 11745419407))) (node (node (lf 96217938911367) (lf 851282596235411612) (lf 130307497500845) (lf 136349911810076)) (node (lf 87421711769747) (lf 7315497029) (lf 1153060609606910172) (lf 15301640259)) (node (lf 26940786663433) (lf 2039961) (lf 3195179) (lf 26940786663433)) (node (lf 97318524493969) (lf 1062977070777794724) (lf 3424613) (lf 97318524493969))))) (node (node (node (node (lf 286727) (lf 1080961229026328720) (lf 127008828350631) (lf 3309933)) (node (lf 7674638247921714299016) (lf 4228309023) (lf 1957999) (lf 123155906297886)) (node (lf 981886983952621714) (lf 15906480325) (lf 17249034479) (lf 16643981379)) (node (lf 10920940892388331913224) (lf 14832853203) (lf 3391797) (lf 10920940892388331913224))) (node (node (lf 4630683653) (lf 846777897163571348) (lf 132506789404901) (lf 3449251)) (node (lf 46731190509587) (lf 1613893) (lf 62129722695761) (lf 15302156388)) (node (lf 10551960982613777399822) (lf 53331750412305) (lf 3162371) (lf 14362173526)) (node (lf 1053944579064430754) (lf 68725718556701) (lf 3440961) (lf 1053944579064430754))) (node (node (lf 11208417415) (lf 4228341787) (lf 136905372803241) (lf 136349106503696)) (node (lf 7822122132367603810436) (lf 127008023109831) (lf 2056371) (lf 136350717116456)) (node (lf 55528357437477) (lf 14698569875) (lf 3293453) (lf 136354743648356)) (node (lf 8707709976289488437388) (lf 15101321431) (lf 3178833) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 8389107741) (lf 110016382146554406048989228) (lf 86871887822876)) (node (lf 711652314142883974) (lf 1794253) (lf 16980599003) (lf 876598)) (node (lf 1368103) (lf 16711950551) (lf 3522845) (lf 1368103)) (node (lf 1450033) (lf 59930430971973) (lf 3293535) (lf 1450033)))) (node (node (node (lf 1597573) (lf 837768498751226002) (lf 1044962122311188646) (lf 3285391)) (node (lf 1543675923) (lf 12819226783) (lf 13503521126143666798638) (lf 11275624488)) (node (lf 10478164998020038606860) (lf 1695823) (lf 140754267521214) (lf 117661971955796)) (node (lf 8560081976655523119240) (lf 1810525) (lf 3522869) (lf 8560081976655523119240))) (node (node (lf 10000375941) (lf 34638307581975) (lf 136905372803303) (lf 3187075)) (node (lf 46731190542357) (lf 11953940561512599404548) (lf 13577312605488510795824) (lf 1925283)) (node (lf 8191210140627843072142) (lf 12396644407632502292496) (lf 3260675) (lf 138552827412566)) (node (lf 3288702989) (lf 139103053717661) (lf 3547567) (lf 3288702989))) (node (node (lf 1122313) (lf 12550824091) (lf 909419) (lf 98966247473176)) (node (lf 47830433718291) (lf 1630345) (lf 137454121795762) (lf 117659824472116)) (node (lf 55528894341157) (lf 186923151433796) (lf 3227927) (lf 136354877866086)) (node (lf 4228243495) (lf 14967038159) (lf 3293521) (lf 4228243495))) (node (node (lf 9887797121271134814221) (lf 103916399665309) (lf 132507057823949) (lf 13087506460)) (node (lf 1253401) (lf 1053962173398220994) (lf 16846119099) (lf 16912449590)) (node (lf 88859811120685952352403462) (lf 16711868569) (lf 3211559) (lf 88859811120685952352403462)) (node (lf 3288703017) (lf 1603340847951945764) (lf 3408225) (lf 3288703017)))) (node (node (node (lf 1335443) (lf 169328817643556) (lf 57731273498665) (lf 3457393)) (node (lf 14161207443) (lf 21475344432) (lf 132507192058031) (lf 1335363)) (node (lf 6936696433977169445004) (lf 7449862223) (lf 17249050873) (lf 14227955796)) (node (lf 483373) (lf 68725718605909) (lf 3178813) (lf 483373))) (node (node (lf 1105927) (lf 136901614280857) (lf 136904835915945) (lf 3441021)) (node (lf 46732801187861) (lf 8412670172895966150788) (lf 141303419347121) (lf 16644333688)) (node (lf 303139) (lf 16174948557) (lf 3416479) (lf 15772418144)) (node (lf 11879686309) (lf 1826911) (lf 3293509) (lf 11879686309))) (node (node (lf 22541666164741) (lf 4094124085) (lf 2056427) (lf 117657945423896)) (node (lf 30238247673863) (lf 647245) (lf 843863) (lf 136351522422836)) (node (lf 125905692598437) (lf 1761367) (lf 3424537) (lf 16643981419)) (node (lf 12819243183) (lf 8265145767599913156766) (lf 3473749) (lf 12819243183))) (node (node (lf 87420906365063) (lf 139100905971885) (lf 132507057627309) (lf 125354795368476)) (node (lf 153933305774088) (lf 7315529805) (lf 208915598639164) (lf 14362894422)) (node (lf 783718705347707014) (lf 2040033) (lf 3457321) (lf 783718705347707014)) (node (lf 7583703081) (lf 1062977070778040484) (lf 3514795) (lf 7583703081)))) (node (node (node (lf 872488965) (lf 1387141674136010772) (lf 66528037642341) (lf 3252619)) (node (lf 1220629) (lf 1614019) (lf 16040911023) (lf 14362001443)) (node (lf 1302559) (lf 16040714383) (lf 17248952545) (lf 138552693194836)) (node (lf 1532077) (lf 68725987057741) (lf 3277119) (lf 1532077))) (node (node (lf 79187223900077411688054791) (lf 136351858360472) (lf 16712016101) (lf 3383707)) (node (lf 117110136283283) (lf 15503843527) (lf 9445818464107209818288) (lf 13087604776)) (node (lf 1466531) (lf 16174948497) (lf 3547567) (lf 126459138850916)) (node (lf 11611185293) (lf 53332690001951) (lf 3195211) (lf 11611185293))) (node (node (lf 92918464454791) (lf 4094074909) (lf 68727060930637) (lf 15771828248)) (node (lf 87421443301523) (lf 876623) (lf 25233924200) (lf 14362001462)) (node (lf 99517413499013) (lf 999917328870719638) (lf 3277083) (lf 99517413499013)) (node (lf 16040452263) (lf 193520556802128) (lf 3244381) (lf 16040452263))) (node (node (lf 927837191354310790) (lf 1564735) (lf 139104127393965) (lf 98966650126366)) (node (lf 102815008792731) (lf 5167947789) (lf 1153060609606910140) (lf 15302418532)) (node (lf 26940786647049) (lf 1794139) (lf 3244331) (lf 26940786647049)) (node (lf 132503030849681) (lf 1892455) (lf 3457381) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550840499) (lf 131407143297191) (lf 3342701)) (node (lf 7674638256168252850316) (lf 4228243487) (lf 62129856897103) (lf 125354929586206)) (node (lf 1286173) (lf 15906611405) (lf 17248936159) (lf 16644595832)) (node (lf 101716168335525) (lf 14967070875) (lf 3424565) (lf 101716168335525))) (node (node (lf 78582687194285503361908741) (lf 828761849185206420) (lf 136904835916005) (lf 3473785)) (node (lf 46732801122323) (lf 55531042086981) (lf 62129454063665) (lf 15435874339)) (node (lf 10551960982613777367054) (lf 62128917192781) (lf 3187075) (lf 15772336214)) (node (lf 1417261) (lf 105181121517887267174711324) (lf 3473729) (lf 1417261))) (node (node (lf 13355901063) (lf 1414164371881811994) (lf 16175145129) (lf 85772107743256)) (node (lf 1237015) (lf 127008023044231) (lf 1859795) (lf 12080037940)) (node (lf 55528894308389) (lf 8043744303020015894674) (lf 3326221) (lf 138553766936676)) (node (lf 1433647) (lf 14967070935) (lf 3211601) (lf 1433647))) (node (node (lf 11342520453) (lf 68723570810925) (lf 110016824881924623630434348) (lf 10940022812)) (node (lf 963857191877664914) (lf 1695939) (lf 16980598971) (lf 1925174)) (node (lf 30239724216359) (lf 15101255833) (lf 3359007) (lf 30239724216359)) (node (lf 3288719401) (lf 59930430971941) (lf 3318163) (lf 3288719401)))) (node (node (node (lf 1204359) (lf 1482805) (lf 1071984270166769830) (lf 3342703)) (node (lf 1812127763) (lf 105015844126878) (lf 13503516619794991923246) (lf 12080930868)) (node (lf 10478164998020038557708) (lf 6376005711) (lf 140754267390142) (lf 123159530176596)) (node (lf 8560118005452542083208) (lf 53332555817045) (lf 3359031) (lf 8560118005452542083208))) (node (node (lf 11074117765) (lf 1396149973036613654) (lf 16175145191) (lf 3219847)) (node (lf 29138736029701) (lf 15369609413) (lf 13577312605488242360368) (lf 16107044899)) (node (lf 8191210140077751713934) (lf 12396716465226540220432) (lf 3293443) (lf 125359358771296)) (node (lf 7315267629) (lf 139103053652125) (lf 3178821) (lf 7315267629))) (node (node (lf 13745036271623) (lf 16845856923) (lf 1941739) (lf 10200989720)) (node (lf 17044108140551) (lf 1712325) (lf 991335) (lf 123157382692916)) (node (lf 55528894275589) (lf 186923151433748) (lf 3277079) (lf 138553901154406)) (node (lf 4228243471) (lf 122609976598687) (lf 3342673) (lf 4228243471))) (node (node (lf 86321394720901) (lf 139100906021045) (lf 132507057823917) (lf 116558702215196)) (node (lf 13745439023113) (lf 1679437) (lf 2072701) (lf 14227767363)) (node (lf 96218610196615) (lf 16711950549) (lf 3309863) (lf 96218610196615)) (node (lf 3288702993) (lf 1603338648727093284) (lf 3440993) (lf 3288702993)))) (node (node (node (lf 1597587) (lf 169328817643540) (lf 66528037642343) (lf 3482023)) (node (lf 12013756563) (lf 21475328048) (lf 16175194319) (lf 1597603)) (node (lf 8117414157133615939724) (lf 14027448519) (lf 17249050865) (lf 15772319828)) (node (lf 10994736881380318609442) (lf 53332555767885) (lf 3277117) (lf 10994736881380318609442))) (node (node (lf 1543577607) (lf 136901614182553) (lf 15638257833) (lf 3473789)) (node (lf 46732801122309) (lf 1630279) (lf 9445818464107210014928) (lf 16912449571)) (node (lf 319523) (lf 14027432081) (lf 3449251) (lf 131956428636256)) (node (lf 12685025453) (lf 53332690034775) (lf 3342661) (lf 12685025453))) (node (node (lf 22541666230281) (lf 4094124061) (lf 1941613) (lf 123155503644696)) (node (lf 47830433718279) (lf 630851) (lf 843831) (lf 548918)) (node (lf 99517145063557) (lf 1540282755446259734) (lf 3473689) (lf 16644923512)) (node (lf 16040468655) (lf 1843297) (lf 3490133) (lf 16040468655))) (node (node (lf 96217938927759) (lf 139100905971869) (lf 139104127590605) (lf 126454307012636)) (node (lf 1269787) (lf 5436448781) (lf 1711436585126035516) (lf 15033172035)) (node (lf 1035923583015338118) (lf 1843353) (lf 3522857) (lf 1035923583015338118)) (node (lf 62125695639569) (lf 1044961022799544484) (lf 3539297) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 99517816152213) (lf 62129454227497) (lf 3375481)) (node (lf 15944596496403) (lf 1630403) (lf 16040714415) (lf 14362632278)) (node (lf 34636696870935) (lf 8781650092566125265038) (lf 141304224751857) (lf 123159664394326)) (node (lf 1433763) (lf 53332555702301) (lf 3350935) (lf 1433763))) (node (node (lf 11208302727) (lf 1531963) (lf 136904835899561) (lf 9664118800)) (node (lf 99516339626117) (lf 15503909063) (lf 9445818464106941382832) (lf 117659019165736)) (node (lf 1859747) (lf 14430150867) (lf 3358983) (lf 15301697636)) (node (lf 15906218149) (lf 53332689936415) (lf 3244363) (lf 15906218149))) (node (node (lf 9731907719) (lf 8389107765) (lf 68727060930605) (lf 131951596797976)) (node (lf 87421443301511) (lf 12175328519692063703106) (lf 17249018041) (lf 15033172022)) (node (lf 125906229502117) (lf 1761493) (lf 3391773) (lf 125906229502117)) (node (lf 16040583343) (lf 15504023779) (lf 3293533) (lf 16040583343))) (node (node (lf 26939175837705) (lf 4228341815) (lf 8855504637150434525356) (lf 10603642910)) (node (lf 120407194837147) (lf 7315628109) (lf 1153060609606779068) (lf 15436636262)) (node (lf 10920940892388331929636) (lf 6376104027) (lf 3260715) (lf 10920940892388331929636)) (node (lf 97318390276241) (lf 13208364209916567142438) (lf 3359079) (lf 97318390276241))))) (node (node (node (node (lf 1106053) (lf 12148170899) (lf 1071984270166999238) (lf 3162479)) (node (lf 7674638256168252850312) (lf 11732412989545260630046) (lf 62129856897071) (lf 136350046027806)) (node (lf 10478164980977407000588) (lf 15906480269) (lf 17248936127) (lf 16912449603)) (node (lf 101716705222823) (lf 14698569883) (lf 3473717) (lf 101716705222823))) (node (node (lf 10000343173) (lf 846776247694688404) (lf 15638257893) (lf 3506553)) (node (lf 15944596496389) (lf 55531042021381) (lf 13577312605488510992464) (lf 15436374118)) (node (lf 8191210140627843104918) (lf 53331750395921) (lf 3227907) (lf 131955757547606)) (node (lf 3288703013) (lf 139103053766813) (lf 3506497) (lf 3288703013))) (node (node (lf 13356032135) (lf 12819341499) (lf 16712016041) (lf 86871619387416)) (node (lf 17044108140563) (lf 1630405) (lf 1859763) (lf 13087703092)) (node (lf 55528088969221) (lf 1744981) (lf 3178773) (lf 15772467302)) (node (lf 4228259887) (lf 122610245099679) (lf 3244369) (lf 4228259887))) (node (node (lf 11342585993) (lf 68723570810909) (lf 110016824868412175078228012) (lf 98966515908636)) (node (lf 963853893275631750) (lf 1794255) (lf 2056411) (lf 16107044918)) (node (lf 25841275035655) (lf 2040023) (lf 3522847) (lf 25841275035655)) (node (lf 3288719377) (lf 59930162274341) (lf 3342687) (lf 3288719377)))) (node (node (node (lf 1335431) (lf 33538661720085) (lf 1908841) (lf 3408241)) (node (lf 10134659219) (lf 4228358193) (lf 16175194343) (lf 442403)) (node (lf 88521223397525) (lf 7449747535) (lf 140753462083774) (lf 125358553464916)) (node (lf 8560118009301034123400) (lf 68725987057755) (lf 3408183) (lf 8560118009301034123400))) (node (node (lf 11074183301) (lf 101716973658265) (lf 132506789404841) (lf 3391869)) (node (lf 46730922074117) (lf 15369674949) (lf 13577312604388730732592) (lf 16107462768)) (node (lf 88521357631641) (lf 16174948559) (lf 3326211) (lf 126458870415456)) (node (lf 4094009381) (lf 9298167940976811344076) (lf 3195205) (lf 4094009381))) (node (node (lf 22541666164743) (lf 9224227824150620029082) (lf 1958123) (lf 10201096216)) (node (lf 30238650343447) (lf 1613961) (lf 991319) (lf 125356405981236)) (node (lf 88255274414894044026257412) (lf 186922681532436) (lf 3375385) (lf 16107044971)) (node (lf 7449600047) (lf 14967038111) (lf 3391829) (lf 7449600047))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 139104396091597) (lf 117658213859356)) (node (lf 153933305790484) (lf 5436448837) (lf 208915598770268) (lf 14228676692)) (node (lf 127005338443943) (lf 2040021) (lf 3408169) (lf 127005338443943)) (node (lf 7583703085) (lf 13134568226422339960868) (lf 3473761) (lf 7583703085)))) (node (node (node (lf 873787397950718084) (lf 169328347742228) (lf 62129454243881) (lf 3506545)) (node (lf 14161240211) (lf 565315) (lf 16175194287) (lf 14227767331)) (node (lf 8117414155484147122316) (lf 16040714439) (lf 17249018097) (lf 131955623329876)) (node (lf 1433773) (lf 68725987057749) (lf 3326269) (lf 1433773))) (node (node (lf 2617319431) (lf 101716906541208) (lf 136905372803301) (lf 3506557)) (node (lf 83418980840616371454885892) (lf 12027664488512300269574) (lf 9445818464107210014896) (lf 16912769148)) (node (lf 1351843) (lf 132506252353741) (lf 3457285) (lf 136354475212896)) (node (lf 15906250925) (lf 53332690034719) (lf 3162439) (lf 15906250925))) (node (node (lf 9739988966106397196292) (lf 8389107771) (lf 68727060930661) (lf 125354526933016)) (node (lf 47832447000599) (lf 745549) (lf 712759) (lf 1597494)) (node (lf 125906229469349) (lf 14967038151) (lf 3490073) (lf 136355548954736)) (node (lf 12819226791) (lf 193520556818524) (lf 3539285) (lf 12819226791))) (node (node (lf 113810124972175) (lf 139100905906333) (lf 139104127590573) (lf 131951865233436)) (node (lf 10404369013426501148690) (lf 6241755205) (lf 1711436585126035516) (lf 15033983072)) (node (lf 1384489) (lf 16711950489) (lf 3162411) (lf 1384489)) (node (lf 7583703057) (lf 1062975421309026468) (lf 3391845) (lf 7583703057)))) (node (node (node (lf 2483101701) (lf 103916265447589) (lf 66527500738601) (lf 3408249)) (node (lf 29138736029715) (lf 1728707) (lf 8855513644349823500462) (lf 15033720928)) (node (lf 52231030431771) (lf 1712209) (lf 141304224751841) (lf 125358687682646)) (node (lf 1532079) (lf 68725987057693) (lf 3375425) (lf 1532079))) (node (node (lf 13355786375) (lf 4228358203) (lf 15638241449) (lf 117657408552976)) (node (lf 117110136348821) (lf 14430036103) (lf 9445818463007429755056) (lf 126455112319016)) (node (lf 1351717) (lf 14698602707) (lf 3383707) (lf 15772450916)) (node (lf 15906349229) (lf 12913148743045081579550) (lf 3293515) (lf 15906349229))) (node (node (lf 11342520455) (lf 4094009373) (lf 68726792429645) (lf 136349643374616)) (node (lf 118208171532435) (lf 1695949) (lf 140754200363192) (lf 15301640246)) (node (lf 125906229436549) (lf 16711868629) (lf 3440925) (lf 125906229436549)) (node (lf 16040452239) (lf 8634112179769926238370) (lf 3162463) (lf 16040452239))) (node (node (lf 97317584773263) (lf 4228341791) (lf 9298240007368015970476) (lf 116558836432926)) (node (lf 120407060603027) (lf 14832771277) (lf 1139548160517701820) (lf 16107044931)) (node (lf 10920940888539839889416) (lf 6376087579) (lf 3309867) (lf 10920940888539839889416)) (node (lf 132503030833297) (lf 128108608413863) (lf 3178861) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6e37084150dcd 0xf5c19283b505b9 0x188c2f6475d87b6 0x554114475f8aa6) (w 0x18cc2774761817a 0x18c42fb47638a6a 0x1d961dd83548bef 0x17623b3c0b10429)) (q (w 0x18ec2c647698c76 0x18ba3b6c54f0ed7 0x1dc62f5876f8c62 0x123b9c3d709de) (w 0x13e23bac04f00a6 0x3443b2477789c2 0x1dde28987768ecb 0xdd61bc83750e6d))) (q (q (w 0xdd432f83730ca9 0x1576318855c86eb 0x4342c286230abd 0x18c42d042118422) (w 0x16ee31685ba8abf 0x17a23bcc4e109f9 0x188c2c2477b8c76 0x105620a84ac8b0b)) (q (w 0x17ac3bec6310b9d 0x1dee3bd85d88eff 0x17c23c0c2bd0815 0x1e0e2d385f18be6) (w 0x157c2c1478587b2 0x1e2631185d08f0f 0x167a3c5c4e109f5 0x115427f478d8ed6)))) (q (q (q (w 0x14e42b0478f8716 0x15fc2f285be8ac3 0x68a3c8c19505ba 0x88a3c9c44f092e) (w 0xafc00b4795840e 0x65429885808f2f 0x1e6613a84fc8b03 0x152a3cdc27b0525)) (q (w 0x18c42c1454b8c36 0x1acc38280168b07 0xeb423785008c63 0x1e762f985888e0b) (w 0x1e8610b879f8baa 0xde439447a3869e 0x1e1c14a47a586d2 0x1ea62f985d48f4f))) (q (q (w 0x137a3d5c51309bd 0xa743cb47ad8462 0x1ebe22a85008f2f 0x168c3d8c6230c41) (w 0x17f631d85fc8f67 0xbaa3dac4e30711 0x15fc0ca47b7874e 0x10d40b8818e8aff)) (q (w 0x1eee1d487988f73 0x3fe1a180ff0711 0x8542c2c5850c65 0x18ca3dfc4f30f7b) (w 0x1e9c10d47c18c46 0x8523e1c14503e6 0x145c39347c58f0e 0x1c3a3e3c29503e6))))) (q (q (q (q (w 0x1e3411647c987e6 0x157e2af862e8f1b 0x161410947cb8522 0x15c431185a28b0b) (w 0x1f3e181847e8f9b 0x19323e8c4eb0995 0x16ec30447d389ae 0x1384284460985ba)) (q (w 0x1f5e30d85268fab 0x11fa3ecc0050af6 0x1f6e1f883f5037a 0x11fc0db81bd0321) (w 0x1f7613981a2837b 0x1f722b8c6230ae1 0x1f5c2de47dd84da 0x13c23ebc2dd000a))) (q (q (w 0x18bc27947df88aa 0x13ca3f1c5330fc3 0x18bc27847e58ee2 0x186c2de47e78a66) (w 0x1fae3bf834a8fd3 0xe2607e83a70711 0xfca3f6c47507e1 0x139426547ef88ea)) (q (w 0x9dc0d147f18412 0xeb43db426f84de 0x14be298852e84ef 0xfd40db84b30f9d) (w 0x8c40ab83f30322 0x14cc2e7834a8967 0x14cc2f583d68a63 0x194a3dbc4f30c5e)))) (q (q (q (w 0x1e523e7c2bd0fa6 0x5140be47958172 0x132a3fac41d0fe7 0x2cc1a647f789c6) (w 0x11ec0d147f98732 0x13f427184e505d6 0x9de13b826f0a02 0xa423b8c77107b5)) (q (w 0x1b2a3fdc3d70f06 0x8c43fec6c509ae 0x1d9a3ffc4df06ae 0x1dfc1eb480184ba) (w 0x14e42c488008eff 0x2c41cb834d0baa 0x1b7c22b86e68a73 0x1c7c22b87268bab))) (q (q (w 0x11541f885d509ae 0x17ac299862f09de 0x5cc0e884bd07ae 0xb1c16485390ffe) (w 0x11c09c83b306ae 0x1f3c201840507fe 0x1f2c27947ff872e 0x1f2e1cb86d104ba)) (q (w 0x8543c3c7870521 0x1b3c058825d1007 0x1744058834c900b 0x1b2a403c6330a6a) (w 0x2012403c807057a 0x13bc22a845707e6 0xbaa403c397100e 0x12f425b831508e6)))))) (q (q (q (q (q (w 0x135c3624315853a 0x17441a680b108e7 0x2012404c6330a6a 0xfd440484ef08ae) (w 0xc543e58807058e 0x68c1188185030e 0x9ec0eb84df02e6 0x143c22984e709d2)) (q (w 0x11c09c87ff0a12 0x1f3c201840507fe 0x6dc25a47cb872e 0x1dec1eb47ff897a) (w 0x201e1ab850e900b 0x1f22404c3570a11 0x18bc278845508ae 0x97414885a10a66))) (q (q (w 0x8c40c2835f0d92 0x201c13d81d702e6 0x1b26023813909be 0x1b243e4c36f0e15) (w 0xdbc26b86d88d93 0x101420186c91017 0x7cc14946c987fe 0x12d43ff8480901b)) (q (w 0xb2425e87168903 0x61c0b9480f86de 0x137c407818783a2 0x10141ff80470272) (w 0x68a364c7cb0d92 0x157c27847cb89d2 0x204612e8295101f 0x204e12e845d09e1)))) (q (q (q (w 0x156240ac76f0aa1 0x2ac33345598a76 0x205e3c486328ccf 0x115415184ef06a2) (w 0xd3240cc3f307ea 0x1240dc6370f52 0x1efa40ec5290a4e 0x14e43e7481f84ba)) (q (w 0x115c1f8871e9043 0x3ec093482388aa 0x208e4118726904b 0x98412b85810c19) (w 0x209e17c84ee8c1b 0x15d2414c1e30525 0x81c00b45758a76 0x68a415c2230ec2))) (q (q (w 0x2c410b482d82de 0x14ee29d858a905f 0xd323ecc7d90329 0x17ac418c5330b9e) (w 0x20d6151834a9067 0x144241bc57b0329 0x1d8c2e8483984f6 0x20ee40d84ee8ec7)) (q (w 0x16f416e483d872e 0x9c413581a2907f 0x8c4415c82b04e3 0x210e2af84f69083) (w 0x17bc309c6150c25 0x13ba422c3db095e 0x2022423c5330c5e 0x11e41f9480989c2))))) (q (q (q (q (w 0x13a40c282eb0346 0x75c284817309ce 0xa7426f880706ae 0x1fd21abc0470272) (w 0x6e4111447983e6 0x4b403f81268373 0x199e058866680ff 0xa4a04ac0950415)) (q (w 0x149c3ba420b8b46 0x11dc1f947f58a52 0x212e3be85509093 0x148e29285230009) (w 0x3cc292c8310aa1 0x213e26b86ea909b 0x173c29985a10529 0x213c3954851869a))) (q (q (w 0x15ca42ac2bd10a7 0x15562aa85738c2a 0x20ba42bc39907ad 0x128c1ed48598a76) (w 0x14cc2b785eb02fa 0xd2c35c85cf03e6 0xfcc151813f02ae 0xe5c22a85d507e2)) (q (w 0x5bc41544a38dce 0x3c402786b909ba 0x14a4293800501aa 0x2ac3ae86690b7a) (w 0xc8404d80a1015e 0x17ac2e883db069a 0x18cc29985350aa2 0x1b9436a81390c5e)))) (q (q (q (w 0x128c27786e30d1e 0x11c14e86c50dce 0x135c1cb840307fe 0x1f2a251c51702c6) (w 0x1f8c2d044dd88a6 0x3ba2e8c2950b7b 0x14423aec34d1096 0x128a3e5c4e70792)) (q (w 0x208c41d44a38a72 0xffc16383970a2e 0x215436484a30806 0x5ca415c7cf057a) (w 0x208a420c1391082 0xc7c22a84b9106a 0x14d42f683db09de 0x1406980f10aa6))) (q (q (w 0x15ec29485270eea 0x1f841308257032a 0x1bc41cb85cf0c5e 0x3c229ac7230d36) (w 0x1dd400285cf81a6 0x6542bd85290a4e 0x16843e3826104ae 0x1af429a85330aa2)) (q (w 0x21040e281d102de 0x2bc055866f0db6 0x1b2c415809b0142 0x1a6c39187251042) (w 0x11c14e84a30de2 0x1f3c201840507fe 0x128e42a86c9057a 0x168c293c6230aa5))))))) (q (q (q (q (q (q (w 0xa4c299c0ef0a53 0x154e41885a08a6b 0x144c251457b8526 0x1b26270850a8c5f) (w 0x4e43d6817303ae 0x9ec3c34775808e 0x138412d850b0ece 0x1b2c0b782770cde)) (q (w 0x35c3928775046e 0x137c2028139053a 0xffc251862f0576 0x1fe2365c7cf057a) (w 0x1b143bac3990efe 0x5cc13b82310cd2 0x142c28481d70766 0xa7436586e509c2))) (q (q (w 0x137c20280470272 0xffc251862f0576 0x61e09c81868d97 0x1b2436d827b0459) (w 0xecc3ea477f82c6 0x1764365877f06aa 0x18bc20282b50b1a 0x19a22c6c2bd0946)) (q (w 0x9dc1eb85d98732 0x1b243ea81d70766 0x101414e81390dca 0x17a4251862f0576) (w 0x19ba365c58d0a7e 0xecc13b83d70732 0x1c9436487d503ae 0xaec14e84d70272)))) (q (q (q (w 0x14fc36584050bd2 0xaf4251862f0b1a 0x128e068867c84ef 0x1f2229fc2771015) (w 0x9de13b853f057a 0x1ae229fc04b01e1 0x2b4079458d89ae 0x155c3ce82148bd3)) (q (w 0x1e0c1ed462f81de 0x9de1bc82768d97 0x1f523bfc51d0979 0x2cc3df47878a26) (w 0x115c277426784ce 0x93412584ca8f3b 0xb742dd85e0849b 0x7c414a45bb877e))) (q (q (w 0x1efe26b871c8bc3 0x201c3e3c3730dba 0x11c09c817303ae 0x1e363c682928f93) (w 0x3ba3e3c2770f8d 0x2c43e7c22d0eda 0x1b74366870d019e 0x1f861e783c30d06)) (q (w 0x2c412e87bd09e1 0x1c3439c872d08ae 0xc541b187350d9a 0x114c27384dd06ae) (w 0x4e40b187e10a12 0x201c13d880906be 0xc541b18654862b 0x1eb40b787c70586))))) (q (q (q (q (w 0xffc02381870f92 0x11e13b84050806 0x137a18ac4d70db9 0x11e1bc83ff008e) (w 0xd5e1fa830307e5 0x1efa1afc5330529 0x11c28c86dd057a 0x98c14a404784ee)) (q (w 0x99e1d1826687ff 0x13c2201c7630695 0x162c10b440588ae 0x12da299c6390b56) (w 0x1ea2c5c4bd0602 0x2ac33441d983b2 0x1d8e03781188e1b 0x17e23dec49b0345))) (q (q (w 0x18b42d745f98f82 0x8823e0c5c50b5f 0x1f1e0cd820502c2 0x18423e4c13f0451) (w 0x17e427a46118c46 0x17e630a85fa89eb 0x8a22fdc0fb049d 0x1f22013c0270052)) (q (w 0x10c0b940298136 0x11a427d404383ae 0xfe01f840a8c47 0x8823e4c4c10a15) (w 0x14bc00247e1898e 0x108420f87408a5f 0x20260398086900f 0x18820dcc1b90449)))) (q (q (q (w 0x115c40746118c22 0x16a62d585a88c43 0xc72405c1b30401 0x34072482180ee) (w 0x1c06140e581d2 0xf7420340e9801a 0x159e2d585669047 0x19a2415c7b30525)) (q (w 0x137241ac6eb04c6 0x2106287850d092e 0xaac16e87e90b61 0x68c144850c8fd3) (w 0x6ec0b0484b89ba 0x1040ec402d805a 0x10e09c80428083 0x127a016c1370059))) (q (q (w 0xa841ef4161889e 0x76614f83448377 0x5ca14fc29b0565 0x4e40ba41738272) (w 0xace226847c82eb 0x2521a2c44d08fd 0x112423340958496 0xf7e22484648497)) (q (w 0x5aa231c44908c5 0xa5c155416b826a 0xa6614c82b68557 0xaa215bc44b0915) (w 0x112c24642a9852e 0x53e099814e88cb 0x6f2233c05f0f71 0x6843e341bd889a)))))) (q (q (q (q (q (w 0x11f629680048343 0x92002c52b0009 0x14f401d40258a6e 0x11fe2bb81948077) (w 0x652245c5790329 0x164412241958afa 0x12362dc82dc848b 0xb7224fc5bf05b9)) (q (w 0x18ec2b242dd8b82 0xee31d803a8a57 0x155a012c6150049 0x16ac2b1452d8be6) (w 0x9162d582448a6f 0x177a29ec62b0b6d 0x18ac30345578c56 0x11fe315847e8ac7))) (q (q (w 0x1802246c62b0919 0x18b424545658c5a 0x15a630d85688917 0x17222bbc61b0b61) (w 0x182c00245798c16 0x6563058194800b 0x16ca2a1c5e50a85 0x17942e5457d8bca)) (q (w 0x16ae2f285dc8b23 0x11f22d8c5e50bc5 0x179424f447d8bca 0x165e2ce8596893f) (w 0x5a2a2c59d0a89 0xa6c00b42e585ca 0xa7614e80168537 0x5a150c2a1002d)))) (q (q (q (w 0xba400b42e185c2 0x167635d801685d3 0x5a2d9c6fb002d 0x1c2400b45b78dde) (w 0x16fe38080168b73 0x5a2e0c6f3002d 0x1bf400b45c98dae 0x177632880168b97)) (q (w 0x5a2efc6f7002d 0x19ac00b45e38d8e 0x5600a82ea802f 0xbaa2f2c69505d5) (w 0x44175400b8016 0xbae35585e48023 0x2520ddc13d0375 0x4f415040958276))) (q (q (w 0x1676345859c8543 0x16da2d9c6a30b65 0x1adc2dc45b78d32 0x16fe35785be8b73) (w 0x17222e0c69d0b81 0x1a9c2e545c98d22 0x177632485dc8b97 0x178a2efc69f0bbd)) (q (w 0x199400b45e38d1a 0x12ce21e84b2802f 0xfda2f2c145042d 0x18c22f9c4f708aa) (w 0x1d540058011002a 0x181e2fb83ea8c03 0x1e42305c7b30521 0xfb422481ad05f2))))) (q (q (q (q (w 0x106c373461587d6 0x106c38b461b8dbe 0x17e41f5462b8e1e 0x1e9c109462d8b0e) (w 0xb408882288c77 0x180403b83310102 0xa52088c3ad074e 0xbc110465184a2)) (q (w 0x6860d08205005f 0x18860f986210529 0x19ae1cc80ab0699 0x1a5614080c90fb1) (w 0x7cc1cc80ab10a1 0x1aae12882750cde 0x94435586210e55 0x1aee22b883a8d57))) (q (q (w 0x1b62363c4e10a19 0x3bc029804f0d2a 0x1c4c376869701e6 0x60c027881c8d2b) (w 0x9a409f809d014e 0x20dc04d85930452 0x12a422c869508fe 0x19fc1e785110906)) (q (w 0x94436c82830502 0xa5413d823f09c2 0x13b410681f30526 0x19fe38986ed0d2e) (w 0x68610281a10445 0x1c3a34ac0c91039 0x15d42ac85a90cfe 0x136c31286130c52)))) (q (q (q (w 0x18ae38c84a10c56 0x19fe190832505b9 0x89c15984c309fd 0x464016806f00e2) (w 0x29e05380f2805b 0x1a5e1ed878f095d 0xe4436bc3b707ad 0x164c2cc8269050e)) (q (w 0x160423f848b0cfe 0x50c1f54391847e 0x8ea1c8c39108b2 0x1c2c315817701d6) (w 0x166610285fa88ff 0x18ae078822b0301 0x12a2377c1f30529 0x5f2225c4490896))) (q (q (w 0x93a379c1350266 0x68c07c820709c6 0x1dc03a86310c02 0x1b4038806f00e6) (w 0x1d543598089010e 0xf1c19f83888def 0xcd4300438989c6 0x1bee02586f70662)) (q (w 0x81c1a080df0131 0x18c204cc0b901f2 0xc7c37b806100ba 0x15d42ac862a8def) (w 0x1b404c85b28c57 0x1bee1c486fa8dfb 0x153606c80050a99 0x60405780a10072)))))))) (q (q (q (q (q (q (q (w 0x1bcc2ac80f301e2 0x180c12547018aea 0x34c2974709893e 0x3cc07880af0142) (w 0x32405080ee8e27 0x14c027852e8e2f 0x14ba389c7170e26 0x1c0405780a1019a)) (q (w 0x1e3e2ac80f301e2 0x1bcc26d85730c49 0x184426d45738d62 0x1d0a308c7530896) (w 0xd2a3d3c421083a 0xe3436b47b3871a 0x28406380ee8f73 0x20ce41983d68f8f))) (q (q (w 0x1d72428c3c50c01 0xa41f64855819e 0xa614b86f9069e 0x15b40e584cd02d5) (w 0x2841f3847d02fa 0x13fc1c5834d0696 0x18a42ba84a908aa 0x1894309861f0efa)) (q (w 0xe4414a456d89b6 0x14c027856d039e 0x16a4276820d0e02 0x1a5c30f85f70c52) (w 0x189430986270be2 0x20721c8c4e109b6 0x1e3c029804f0f8e 0x15643dc883f0cfe)))) (q (q (q (w 0x1b7a2b6c3250642 0x1a5c314856d0722 0x189430986270be2 0x16a414984e109b6) (w 0x134426d86290daa 0x1e9c23f86110ae6 0x6940ea81a28723 0x15fc09880990dee)) (q (w 0x14c027847d0cf2 0x156431587170cd6 0x1d543a986b10d66 0x9ec19486430e06) (w 0x1bdc0ea880a8adb 0x8a433c82070262 0xd3404d80ab0446 0x12a422a84ff0716))) (q (q (w 0x1444241856d0c32 0xa041418687079e 0x8ec250827b04fa 0x190c27080eb02ee) (w 0x12c0c1456d8652 0xb41148111027e 0xd34343809b0262 0x19fc33c838d0f72)) (q (w 0x15c42f887130cd6 0xa4c2d185a70a4e 0x1ac43d384a10ada 0x8ec0d087030ea6) (w 0xca4321817701d6 0x120c22c84a88223 0xf3c23e85110afe 0x18ac3438053009e))))) (q (q (q (q (w 0x9ec13e82810506 0x156430982930e2e 0x1ac42eb85d30b52 0x1bea22cc7030ea6) (w 0x69409881a303aa 0x190c1cc857f0cf2 0x13c02a83db08fa 0x18ac2f8871700a6)) (q (w 0x12b430c86170ab2 0x1a1c1e785110906 0x9ec13e82810506 0x1d543a986b10d66) (w 0x1a5a2b6c4e10e06 0x16942d386130be2 0x1164088856d0526 0x6843a187a709c2))) (q (q (w 0x4460bb80eb0476 0x21222cc4e509f9 0x6542ca456d80ee 0x444374461184d2) (w 0x44623f83910e52 0x19bc1d580bf0059 0x142a4402d8c7e 0xfac0a382a88723)) (q (w 0x27407743ab87d2 0x1fd441b447f8192 0x9f42a4c2810c56 0x16a414a825f0526) (w 0x156423f85750de6 0x185e1ae811088ff 0x18fa37bc1b10c21 0x1a0402a802d0262)))) (q (q (q (w 0x11fc141862b0cde 0x16a425081770526 0x1894309844b0c52 0xfaa016c6f109b6) (w 0x1b6a37dc1b1035e 0x4443d38617005a 0x185e18284fc805b 0xf1e1e683c70c01)) (q (w 0xb41e6c35d0e51 0x16a414a402d8222 0x1e9c088c4db0c52 0x1c62380c02d04a2) (w 0x1df4335878f86ba 0x1ca433c82950b42 0xb412882750e02 0x1b40308088805b))) (q (q (w 0x1c0602e880880c3 0x3c23fac32507b5 0x1a82404c04f019a 0x1a52405c13307d6) (w 0x7cc016469581a6 0x1c1c22b83e8805b 0xf6a42dc2970df2 0xc140e1485d872e)) (q (w 0x2c05e811902b6 0x3ec2d986fd0346 0x1cc03b807501fa 0x1cfc351812b024e) (w 0xc4c1ec41198132 0x112c33f82dd095a 0x70e26886ea82b7 0xe5c182c76f0f39)))))) (q (q (q (q (q (w 0x1b7c38b85488dfb 0xa54149825704c2 0x15642d481c30dfa 0x1bcc30f85f710b6) (w 0x184c22586290aea 0x56a2a4c4db0c4a 0x73c2c084ef071e 0x12a412b8261064a)) (q (w 0x115c14a8293095e 0x112c2a4871b0e1e 0x15d42d481f30de6 0x189c2f8876f0c52) (w 0x17dc42d86250c26 0x1e9c01684db0c3e 0x12342d683aa82b7 0xc8419284ef071e))) (q (q (w 0x1dbc2fb8457095e 0x1894309844b0c3e 0xd740ad454989b6 0x7cc37e854882b7) (w 0x216c0ad871f0e56 0x1e9c26d861f0bee 0x1c04318415b805a 0x1e743ac454980c2)) (q (w 0xa4c13d850e8dfb 0xf5c24183b30a42 0x16a430985f10952 0x1bf431c86350c6e) (w 0x1d6422b84a107aa 0x37c07086308c6b 0x1d0c3d386348dfb 0x18d60f9802d02b6)))) (q (q (q (w 0x18d4380c3970f1d 0xb40ad87290eb2 0x56e14b834a805b 0x5fc09a80390a45) (w 0x2bc05083e701e2 0xcb41a6834b00aa 0xf7c2ff86030b22 0xf6c1eb82f3061a)) (q (w 0x15d42ac81ad02b6 0x17c430f877d0c52 0xcb231ac4db0c4e 0x8ec114479d83e2) (w 0x3c401c817e90b7 0x217e2ba8559009e 0x217c29785cd0f39 0x26c050885b027e))) (q (q (w 0x5dc0758275069a 0x202c3be815b0c52 0x14c415382a50bee 0xf5c186861f0c6a) (w 0x189c2f8802d07b6 0x19ac334479d89b6 0x7c419685cd0e26 0xf6c1eb830d0f3a)) (q (w 0x189c2f886290ab2 0x17dc405877d02b6 0xb431a8531054a 0x1baa3cec4db0c3e) (w 0x7c419685cd0e26 0x1e741ed83d7061a 0x18d44058531054a 0x17dc3148559005a))))) (q (q (q (q (w 0x1df40ad86270be2 0xf7a31ac4db0c3e 0x5fa3cec48d0bfe 0x11243ce417f80a6) (w 0xcb424685c28f3b 0x17142d783aa891b 0x6b41ef4861865a 0xaa429785b487bf)) (q (w 0x21822dac2970046 0xcb42e2856507be 0xbbc17983e890c3 0x136c30f85f710c2) (w 0x1f52430c30d03e2 0x1b8424788638a2a 0x123c3ea48658dce 0x21a601180f290cf))) (q (q (w 0xf6c31a802d10c1 0x136c31385f107ae 0x218628a86c68c6b 0x13ba435c4e10a21) (w 0x6a427b486d8892 0x14c2438c46110df 0x164419642a5854a 0x13cc12b88738afe)) (q (w 0x13ca43ac30d10da 0x21d41ed487784ae 0x123c21684b890eb 0xa6415b83fd0d4a) (w 0xcb42e1853d0ac6 0xc356880b08aa 0x78c0f28875026a 0x21c430e85fd0bee)))) (q (q (q (w 0xf6c186831f0ede 0x187c15286270be2 0x1b62001c1f109b6 0x117c277413586ba) (w 0xc3443688728533 0x189c2f883db0532 0x136c30f876f10ee 0xff63e0832c856f)) (q (w 0x409983ed0552 0xc3443881e5056e 0x189c2f883db0532 0x136c30f85f70ede) (w 0x4ce1c880b68003 0xb400181f10001 0x4fc42d40018c6a 0x17c400083d68007))) (q (q (w 0x1baa000c4db0c4e 0x2bc07942b790ca 0x153a25cc0530723 0x14c434403b8076) (w 0x3c4045852e8a7b 0x158e0bd814701e6 0x1a222e1c5590c51 0xbbc15445fd879e)) (q (w 0x18d624784bc8c3b 0x1814291856302fd 0xb5c196417f8bfe 0xbf43ce456385b2) (w 0x64e30a83eb0326 0xbde17b82fd07dd 0xbf6050809d0749 0xeae1d5834907d1))))))) (q (q (q (q (q (q (w 0x3342a38557077d 0xe541ce8133016e 0x2de045837d05a6 0x492099c3490b69) (w 0x136a0e3c1c70392 0x176c1d241c98b86 0x4cc154809d0aee 0xaf4203409d8692)) (q (w 0xaa6247842d0267 0xb4e1d984cd056d 0xf7c1d543a5805a 0xcb42e285af0aca) (w 0x151e1e7867c8757 0x15de26682b7856e 0x187c2fb81f10755 0x18a42ac817b01e6))) (q (q (w 0x90409145af89b6 0x207441b827f0522 0xc442bb81239012 0xe941ec85af05b6) (w 0x7ac0f28001005a 0x189c2f885670b52 0x3c4079808b028e 0x136c314855902f6)) (q (w 0xbc405b83d88483 0x51c07880f30482 0x1564000820d02f6 0x136c31385f10c52) (w 0x5ee1be8192816f 0x17c40bd83ab07b1 0x187c2fb82f70c4e 0x136c314855901de)))) (q (q (q (w 0x5fc2d582fc8327 0x2741f783df0c06 0x14c0bc819305b2 0x15d42ac80f101de) (w 0x17dc17b862910be 0xfaa04ec4db0c3e 0xcb42e2856507be 0x5e60bd83d905ee)) (q (w 0xada091c1230a99 0xc442668123018e 0x5e416d82d307b2 0x159c2ac85a903d6) (w 0x18a442f86270be2 0x27426d861f0bee 0xfb204ec1f103ca 0xb405b809d0a7a))) (q (q (w 0x17dc31485590002 0x27626884db0c3e 0x2de270845509f1 0x1ab440581238a2a) (w 0x48c1f441798d6a 0x27414b87070dfe 0x136c30f85f702f2 0x276000838b005a)) (q (w 0x4d2091c44907d5 0x9fc1484179872e 0x13440bc417b84ae 0x89a000c001013a) (w 0x13c2e7409d8136 0x426886de82f3 0x5fe050834c8003 0x11f42b4814f10bd))))) (q (q (q (q (w 0x21ba0a7c57f106e 0x123c2904193835a 0x60a0d6c50d0a22 0x15da120c14700a6) (w 0x134409a42b7850a 0x50c0d883ea85a7 0x1bcc30f85f70c22 0x136c3148575047e)) (q (w 0x8343718399072e 0x16a414a8293056e 0xb4c1cb84db0c52 0x3ba15bc02d0002) (w 0x5f41f7822b0692 0x165413481430362 0x5e411d8029000a 0xe5c1cc82b70e2e))) (q (q (w 0x94411f824105a6 0x17dc14a82930de6 0x16a42ac85750efa 0x3ac26d86290c3e) (w 0xa60008177041a 0x3cc115c5550305 0xb4e247840c856f 0x3cc0c1809b0005)) (q (w 0xb6612881108007 0x3ac2ac85750005 0x20742e3400382ee 0x1541a6832d0142) (w 0x14c216dc15b009e 0xb6400142f185de 0xbc42ac84b905b6 0x17c41ed83d7061a)))) (q (q (q (w 0x18a430f86270efa 0xb6601684db0ae6 0x60c1a583e709dd 0xbc618684b905b6) (w 0x98424582810269 0x16a4088829310ee 0x21b431485750de6 0x426d861f0ede)) (q (w 0x1dbc14c832d0b8a 0xf6c1eb830d0c3e 0xa426d86270be2 0x98c0884135805a) (w 0x4d602a813485ef 0x36217ec2850525 0x18ac0e588370a96 0x1bcc2d4829310ee))) (q (q (w 0x15d40c0803910da 0x156407880f30116 0x187c3b786290073 0x484149408b89b6) (w 0x3c40c181430116 0x18a42ba85590b52 0x136c31385f107ae 0x22e0148001026a)) (q (w 0x36630e82ef07f9 0x48c1f781cb0ded 0x1bcc30f85f702fa 0x48e11f86290aea) (w 0x155c2bc8563077d 0x50c13485930b2a 0x48e11f830d0246 0x1a419685450b99)))))) (q (q (q (q (q (w 0xb54196406985ea 0x3dc2ad8579000a 0x1a4083808d06fe 0x4fc42d809b01de) (w 0x364091825f07da 0x8fc001804f00aa 0x3ac088829304a2 0x15642d48177041a)) (q (w 0x1bcc30f85f70a6e 0xc3431485750482 0x189c2f883db07ae 0x4fc1f6400589b6) (w 0x15404d80d910b6 0x944090800301de 0x5dc07581110526 0x90430f85f70b52))) (q (q (w 0x18a42ac830d0aea 0x4016800509b6 0x189c2f883d707b6 0xe045802909b6) (w 0x1613984710f15 0xc014800105b1 0xa60d081a28007 0x12e43e38285029d)) (q (w 0x3842d9408b8ab2 0x4c404c811900c2 0x2104258851080c3 0x1840ff81fb09ba) (w 0x1a1401c80550c82 0x19cc18f83b30116 0xbdc13083db07ae 0x1cf4351820d072e)))) (q (q (q (w 0x1dbc12886f90d42 0x9ec31385f10c3e 0x18a42d48293047e 0x1de201cc11109b6) (w 0xe438740618a2a 0x1843a2803986ba 0xa72045c11104a2 0x21843a2408d802a)) (q (w 0xe2c1eb83b30072 0x17c401687410116 0x16a4149827b0c4e 0xc00084db0c52) (w 0xe17984ee8003 0x1ee440487c70fad 0x1f1c3ec40398972 0x15640bd84b91012))) (q (q (w 0x22e0f581e50b52 0x21dc001830d0f21 0x18e41ed83d70f72 0x7ac0f2808b0bea) (w 0x10c1ad408b872e 0x1a141e780d98a22 0x130426287450116 0x123c25e84070a2a)) (q (w 0x1a8439e817705a6 0x190419d81e30df2 0xd74387880703e2 0x103c20c873b057a) (w 0x9843ec40f7883e 0x20243e38285020f 0xa4c14a817b0972 0xf5c2fa85a90ab2))))) (q (q (q (q (w 0x75c3ee4119872e 0x1d1428a80610d92 0xecc1e786850232 0x101c26084c501b2) (w 0x1a8c0bb82d3091e 0x1be4350873d0e7e 0x103c1ae870f01ee 0x106439d82bd100e)) (q (w 0x142a091c001083e 0x1d14149851504f6 0x1a142fa81190b52 0x3641d983cf07ae) (w 0x123c20384c1098a 0x1a8439e817705a6 0x3dc1ae870f0df2 0x201c20781230716))) (q (q (w 0x107c20c873b057a 0x133439040018002 0x3de247840881b3 0x48e0f281eb0afd) (w 0x1cac337827500c1 0x1b6a09ac3970732 0x6000814389a2 0x5400580110b81)) (q (w 0x4c42a4414f8e4a 0x22c34380990343 0x1ac419d835d0e32 0x190c0f187030ea6) (w 0x157c0bd42d583e2 0xb663c885bb10ee 0x90c1df85b10245 0x14dc148810b023e)))) (q (q (q (w 0xbd427b86390b52 0x98c18682d708be 0x98414282d88217 0x149c2d182950526) (w 0x122a01cc5bb0072 0x1e242e2863310ee 0x14c02a82db065a 0xa1e2cd8286823f)) (q (w 0x123c1ad84c5080d 0x19e216dc42d057a 0xbbe3db826305aa 0x602179c0010dd1) (w 0x1f9217ac2930f9a 0x9f412242f784c6 0x1714279848b0c72 0x42c16c832d06fe))) (q (q (w 0x98c17b83db061a 0x1d4c35882d50cf2 0x7c43ab87290e06 0x1c0401681eb03ca) (w 0x43a1872905e6 0x1c6438b847c8217 0xa04130835d0afe 0xa540bc824110ee)) (q (w 0x15642ba876f0526 0x1ac42fa85eb0b52 0xefa120c7030ea6 0xa4c38982830bce) (w 0xe415285a10aa2 0x5e201cc3db061a 0x8a440e813f0456 0x213404d80a1015e))))))))) (q (q (q (q (q (q (q (q (w 0xbc208fc837023e 0x1df43b785270ae2 0xa0414985a10b46 0x1c6401c82d7023e) (w 0x94412b826106ba 0x9041ed830d0ba2 0x1c0438187530d62 0xa0417a411f8e52)) (q (w 0x42c08f422b82ca 0xbcc11d8743005a 0x42e00080eb02ee 0x90408fc70105dd) (w 0x1d0c085870107ae 0x401687570e52 0x1304288410b85e6 0xb4c16d84070086))) (q (q (w 0xecc021c2bd091e 0x4643c7424182ee 0x10c1e78687023e 0x1c0c3a986b102ee) (w 0x104c3a5840f0482 0x1d5c394810b0e86 0xa2021c001005a 0xbfc27c40298fba)) (q (w 0x74c300846f0976 0x1f5428583c50796 0x14540028029092e 0x1d643aa86b309c2) (w 0x149c2d182908053 0xa611d80288217 0x12e208fc52901e5 0x10c01442418ab2)))) (q (q (q (w 0x5dc394802d0eae 0x162a000c00101d6 0x68a014c42d091e 0x1394205840703b6) (w 0x140427e84710982 0x10e42a8686805b 0x19aa08cc08b0231 0xf8c27742458efa)) (q (w 0xa963be876f0696 0x1b1c3ea81dd1095 0x124c2064005800a 0x47e08f829285ab) (w 0x68c3ee847109f5 0x1f1c25c881c85b3 0x130420442db9012 0x145c247850905df))) (q (q (w 0x130420342f18856 0xbc424782770a12 0xa42178c5170856 0x79411542f3901e) (w 0x3c43b6822c8457 0x124415d840c85eb 0xa0c06782f485ef 0xdfe3c183d685eb)) (q (w 0x144c3c543a58526 0x6042aa80f08757 0xf7e28986c6877f 0x21521f4c62b0525) (w 0xe5c1eb43fd8156 0x12461cb883288bf 0x882193c32707b5 0xff2258c13b026e))))) (q (q (q (q (w 0x1d7c1ec43fd8732 0x1314205452981e6 0xe5c375453d86b6 0x15261cb85308a8b) (w 0x5e05f80c1002d 0x23615c82bf0119 0xa4c2d385f10071 0xe608c808b076e)) (q (w 0x1d4400a80110b7d 0xc8430684648117 0x12a40b481650c42 0x8b4405844b095e) (w 0x16943b585f70c26 0x115c149859f0b42 0x1d22060c41d03e6 0x210c14a411989aa))) (q (q (w 0x152e130845d02cb 0x5ca00bc0bb002d 0x2ee205840703b6 0x82a0b9c4d50e8d) (w 0x9142d0420b8a4e 0x6ee22881ba848b 0x2017c02f0445 0x7740b0455586ce)) (q (w 0x156e30b83aa8aaf 0x142a2b1c2b30755 0x7ec26e81a30512 0x1d4042456583fe) (w 0x159e26a8720810b 0x2fe05f82710445 0xe22b4c5550db5 0x1c8c378869b0506)))) (q (q (q (w 0x159425e4039872e 0x159424785668acb 0x1c9402a863f0676 0x78c1f445658d3a) (w 0x53c2fa80290b52 0xecc1e883c907ae 0x15942b3851705e2 0x1c2c1cb80390d02)) (q (w 0x15a4000851706de 0x41a1f4c5550e3e 0x1c5c0bc88770502 0x78c14982950972) (w 0xa42d485590ede 0xf5c0a785f50bd6 0xbc41d983d10792 0x1a041f484130e42))) (q (q (w 0xdbc38583970072 0x1c8c378869b0a2e 0x42aa871f0ad2 0x41e1b780008073) (w 0x20740608281106d 0x13c35d80a101da 0x1884130825700a6 0x205427740c1872e)) (q (w 0x20dc057869501e2 0xe5c060822b109a 0x95c13081070e16 0x1c9c20e84570c42) (w 0x1c8c378869b0072 0x155438f872b0ad2 0x30621885668073 0x15542b480010072)))))) (q (q (q (q (q (w 0xdbc09a870a8073 0xe0c26540ed8716 0x6ec1028061020f 0x123c16c87dd029e) (w 0x1dfc2378497092a 0x7c431f833b097e 0x147434e872503c6 0xecc1d2413589c2)) (q (w 0x8ae36487d504f6 0x156c2658383029d 0x1f740dd820500c2 0x125c24a848f05b2) (w 0x1c9427081350456 0x4076851d0d3a 0x1842076c0390aaa 0xa4c14a827d0502))) (q (q (w 0x12a430c85a908fe 0xe2c0d2822b0906 0x156c27e84550566 0xdbc38586ab0756) (w 0x4106851309c2 0x15a439186f10d36 0x1c7c20e803909da 0x1554076872703e6)) (q (w 0x155400085690182 0xe60f382fc8003 0x1bb204ec2510139 0x15f430140c182b6) (w 0x4d623180ed8556 0xe420d2c76f0531 0x7b414a405180a2 0x7b61de83d88377)))) (q (q (q (w 0x8ae3d882a509b5 0x17b214cc5a10b46 0x8b2115c5eb0456 0xd42116c0cf0506) (w 0x1022152c2a7015e 0x189a023c407008e 0x11a427c42fd8be2 0xfe01e803e8723)) (q (w 0x21121d2c329095d 0xaaa1f4c1f70652 0x13da155c5230b5a 0x5741f944138ee2) (w 0x9dc204446388da 0x10dc26f446d880e 0xf741f8447f8a2e 0x159622a8555884a))) (q (q (w 0x15a624181e30951 0x15ce21283dd08d9 0x4222bbc42509bd 0x10441f540f581ea) (w 0x9840c982948af3 0x15f61be834c8327 0x56a2c9c3dd0995 0xa0c149415b872e)) (q (w 0x166e26b86f08b2b 0x101a2d5c4d10e05 0x14222d6c4990576 0x2cc10a45af891e) (w 0x138428984fc8b63 0x170e28f87ba8b6b 0xa4a2e2c63909e5 0x5c420545cd83e2))))) (q (q (q (q (w 0x1746070835a8b9f 0x176e14b80b1069d 0x155e28485570a19 0x179e16083dd0b9d) (w 0xd1225dc1d30975 0xf741fa45ed8382 0x180e15e840c8bff 0x12aa306c1bf0689)) (q (w 0xd9c2cd46158c26 0x9d4311459b8daa 0xcbc25e461d89c2 0x1628a80048c57) (w 0x632320c3bb07ad 0x166c2d5466b82e2 0xde4381459b8daa 0xda437845ab899e))) (q (q (w 0x147628e84de8d13 0x10ac350c51709bd 0x1aae30f84da8d4b 0x14722d5c5ab0d11) (w 0x542db46898856 0x1ab638a80110016 0x9c42ccc2890b31 0x7fc0fd81a309ba)) (q (w 0x7fe1cb877283f7 0x177235ac3311041 0x196c0058011002a 0x6fc12381a28cb7) (w 0x22a35dc4fd09f2 0x582045c7510016 0x20a36ac1df0636 0x42c07746ed863e)))) (q (q (q (w 0x1540f8811e8217 0x98c14c8290823f 0x72407742998746 0x1bce1ee82a88de3) (w 0x1a3a37bc05501e5 0x57442446f989a2 0x135c1b3869a8dff 0x5dc11d468f8d1e)) (q (w 0x1a6e24786c88477 0x1a3e34786f90d61 0x1154358c25109fd 0xf6c25781110716) (w 0x4ca37cc1f70652 0x26c40c470f87ba 0x1c5628c84de8e27 0xb5238bc3970699))) (q (q (w 0xc0c0de42d582de 0x18aa0dec3f307ea 0x123c0234303892a 0xc1c0e082b28c57) (w 0x1cae1ca87f48567 0x15521d4c3a909f9 0x1e7c1a6473d8546 0x18ae215862a8e7f)) (q (w 0x17b22d5c5ab0c9d 0x176c2d54307860e 0x17b628a869a8bb7 0xb5230ec5150c39) (w 0xe840d242d5885e 0x156e270855a834b 0x152a327c4490e11 0x144c2ad454b83de))))))) (q (q (q (q (q (q (w 0xe1d080028ab7 0xe8620c841f0e75 0x1a6e36180670c85 0x1c261c6839505b9) (w 0xaaa39dc14d042d 0xe9c3cc42ab8d1e 0xb3425a44e389c6 0x1db619f835a859b)) (q (w 0xb743b8c3930695 0x1dfe347852f0556 0x50a3cec49b0819 0x126c2884143899e) (w 0x1ba426b87288f3f 0xd523ddc1430f63 0x13d42bc477b8ef6 0x15e622787bc89eb))) (q (q (w 0x14ba291c68f0a45 0x1a3c40e452f8d1e 0x11f6347847c8f7b 0x16022bfc68f0afd) (w 0x1a3c41b45818d1e 0x122e347848a8f83 0x15320cac68f0329 0x1a3c3c8454d8d1e)) (q (w 0x48e34781228f23 0xb6a308c68f0c21 0x1a3c34a42db8d1e 0x1a56213870e8d1f) (w 0x1502387c0b11005 0x16602c85238a46 0x150623783330969 0x20b23e6c52f05b9)))) (q (q (q (w 0xe1c08047d78272 0x67c13c4101812e 0xed441f419f832e 0x96c2d847d98772) (w 0x1f9621184088b63 0x1e423fac43b07e5 0x133c392480788ba 0x113c22881331013)) (q (w 0x203e41584da9017 0x144240ac4d70dc9 0x207622784530786 0x1d1c410c4d50dc9) (w 0x94c12c85809057 0x20de2698724905b 0x210603181550319 0x1e6a421c2610f21))) (q (q (w 0x148c02b479b83c6 0x148e1c984ee80af 0xa5241bc8370e8d 0x11c0b9484d841e) (w 0x5ce3728451089e 0x5ce0b98431106d 0x5ca1bfc37f0529 0xaa4404417386ce)) (q (w 0x1d5422888210e8e 0x1c92228c75102e6 0x1ccc13d8815103a 0x136c31485a90526) (w 0x5cc3aa84510842 0x114436081f30d82 0x113c22988388dcb 0xdf427747258766))))) (q (q (q (q (w 0xa541c586b086fb 0x16a4226845307ae 0x136c31385f10c52 0x1d5437286c10842) (w 0x142a226c45102e6 0x128422784530a42 0x11440b986e507aa 0x19fa226c44d04f6)) (q (w 0x113e1eb83d9071e 0x114e06580d50a5d 0x18a42d4844d0525 0x1d54360842109b6) (w 0xa4c392845102e6 0x108426d86290b52 0x11440b987550d82 0x113622886c103e6))) (q (q (w 0x113441584351015 0xc9a0b9c1730eaa 0x182c26d43278736 0x11460d884ae889b) (w 0x112a305c0550305 0x96410d444b83e6 0x11dc1fb41418282 0x12603980488d63)) (q (w 0x1b06211848f1045 0x1b9613f82850f81 0x1c961ee848f0fc9 0xfc2399c4c107e1) (w 0x68a3a3c3dd0846 0x5cc25941a382e6 0x9be0b9826e8967 0x1f6a138c17304e1)))) (q (q (q (w 0x5cc240475182e6 0x1d560b987dc8903 0x2a3edc1731095 0x5cc008400b82e6) (w 0x560b980148023 0xb2002c1730009 0x5cc16c402d82e6 0x2fe0b980be85b3)) (q (w 0x1aea046c1730119 0x5cc0fd46bb82e6 0x5ce0b987d683f7 0x1a8c35787250d4d) (w 0xa042bf47d78272 0x2c00a85c88fbb 0x5400885ca8fcb 0x4dc11248098016))) (q (q (w 0xa8c2f9480b8276 0x205614581a28be7 0x130c10287930a21 0x2076058864c8f27) (w 0x2c433d48218d8a 0x10a42ff467b8c8e 0x94c12c857e9047 0x195405886cc9057)) (q (w 0x20de145850e8d9b 0x1b4632e80b10da1 0x199c32280b30c95 0x1b3c05886568c97) (w 0x1b3e145879e8ccf 0x3c2153c2a7069d 0x3ec0d1404d809a 0x20e614287908f3f)))))) (q (q (q (q (q (w 0x1d5218bc3170a11 0x150427d84bf03aa 0x18f227dc46f0666 0x1c34326484b8652) (w 0xc0618082d08e1b 0x14ba3f2c0110fc9 0x17fa42dc0a1015e 0x2ac32f45ff82ae)) (q (w 0x134c2e5485f8cf2 0xfe4183803090cb 0x19c405586548063 0xea628f83a88ce3) (w 0x212228fc43309bd 0x124c204484982a6 0x68c26e859890d3 0x1b3c24d82ee8b33))) (q (q (w 0x1802177c16f086a 0x11dc0d146cf8792 0x21c61a987ba90df 0x1722335c4350cd5) (w 0x7e40c740db81b6 0x21d626986e090e7 0x18623ecc7bd0fb1 0x156c2b148798b52)) (q (w 0x21ee1bc88708ac7 0x135c38a843310e9 0x135c370471590e2 0x17c335487d89a6) (w 0x21fe28987ac8cd7 0x8a410281510345 0x220e13888818446 0x7e40c7816f10e9)))) (q (q (q (w 0x1a4404d870d1106 0xfa431e80671076 0xe5c28b86e70baa 0xc5422386eb09be) (w 0x1c56438887b0e2a 0x1c52442c3970eb9 0x111c43f471589ae 0x1c564388715110f)) (q (w 0xf742ff82cf0965 0x116c40342cf888e 0x137c16788748967 0x1c5443884d7088e) (w 0x172405c86688bff 0x111c43f85fe8e2b 0x21c22ffc47310e2 0x12a22ffc5ff0462))) (q (q (w 0xd3a187c4af061e 0x82c07844af8042 0x21d60f48292900f 0x11ca24ec49d0a21) (w 0xf4436745ff8bfe 0x21fe1ee862a8d9f 0x1442444c4d70dd1 0x18ba36ac12b0daa)) (q (w 0x1464438488b81a2 0x36e06e80da8a33 0x1cd206ec3bb0f6d 0x14ec28b8639080a) (w 0x834366872d042a 0x17fc12e88710a32 0x14e43e9421590f6 0x213c2ff887b042a))))) (q (q (q (q (w 0x1b361bc8658842b 0x5d228cc5190629 0x5640de417583a2 0x145c11a83dd00c6) (w 0x193433e86e101b6 0x10f406e84d309ae 0xe5c12e8871042a 0x18e2ff85190a72)) (q (w 0x3f407c81d90b25 0x19f40978127012a 0x140c28386690c82 0x15cc13385f10a0a) (w 0x135c27986e10c6e 0x8341a9834709a6 0x1f4c1cb85ff04ba 0x17fc28c853900c6))) (q (q (w 0x18e427821510e2 0xf6a06ec2a30ac9 0xa24412412f8652 0x8561b98870837b) (w 0x135c32682350a3d 0x18e438806310fa 0x17fc03185390629 0x622031c84f042a)) (q (w 0x12b20c4c1370272 0x7dc14942158652 0x10f621f85e684cf 0x140e194878504cd) (w 0x1cec28cc72b0fb1 0x175c3be853b0bd6 0xe960fb83a48a3f 0x1b222b2c27d0fb9)))) (q (q (q (w 0x1e2a2f3c49b0516 0x1ccc27c478588ee 0x1d72399c475055a 0x144c43847b78732) (w 0x9bc01647d980c6 0xde4326402d85aa 0x20961b986dc8fbb 0x219e37088670dcd)) (q (w 0x21c243dc0d101dd 0xf443f2488d8fba 0xad43b2488f8792 0x19a41c58769005a) (w 0x21ec3db875d0a9e 0x1504447867d01a2 0x1a4443386e7091e 0x35428f402d8dc2))) (q (q (w 0xe2c1a6875d0196 0x166c1d986c70d76 0x111c01684e10d22 0x1f6444680b1104a) (w 0x147e2ff806310e2 0x19a41c5826f09f9 0x147c3ba88330ecb 0x2c441284e10d22)) (q (w 0x18c43887d9111a 0x344085451f8bfe 0x1b2433e825104f6 0x65c24d85e70ac6) (w 0x128437083e10a3e 0x2c44128447005a 0x18c43887d9111a 0xe2c399410b8bfe)))))))) (q (q (q (q (q (q (q (w 0x1f6c1d9888f1066 0x1d943ae451f8d22 0x19f406883bb0eea 0xf7424d88490a3e) (w 0x138408586df0ae6 0x209422386910dc2 0x18c43887d90162 0x135c269888d0bfe)) (q (w 0x42e3d0834c80c7 0xc64363451f828a 0x179218cc4e10a16 0x1f6a2ffc5d70a76) (w 0x1b1c14587550f0a 0x1cf639e834a8e67 0x1c01e829f05a1 0xa7e03c81a2807b))) (q (q (w 0x1d96158815f07e9 0x208a3b4c49b0811 0x17923c2c2b102b2 0x5cc3b445e58b06) (w 0xab43f641738346 0xde411b84de8ed3 0x1f661a987bb0f43 0x179c23882890345)) (q (w 0x1f62238c3ab0bda 0xb2425e47d9885a 0x1f6628a87d88fb7 0x21f23f6c0b11065) (w 0x134c35f47d98fb2 0xa2614488149047 0x1b4232dc3790cb5 0x199a368c379101a)))) (q (q (q (w 0xdc02b466786f2 0x1972406c4790306 0xcc4040465d86f2 0x219e30784a8902b) (w 0xe2c08581450dbd 0x2de05b83ea8217 0x161c2fc86e7083a 0x42c36f8145042e)) (q (w 0x15c4406410b89ae 0xecc28186d10b46 0x126418c878704f6 0x2c42d580a5016a) (w 0x29620e814503e6 0x15c61d383ad0cb5 0x94422a862d0425 0x2942b884fd09f2))) (q (q (w 0x199c0a2841d09c2 0x19741ba86cd0162 0x1f64269810b0162 0x7cc12d8294814b) (w 0x16a42ff87410ce6 0x1fe433b410b8bae 0x1fe433942138e6a 0x17e405b43758e5a)) (q (w 0x1074128821b0b0e 0x84c1ba81450ef2 0x1f64085834d0716 0xde432540b7814a) (w 0x2961b980a5016e 0x1e8205bc1610d91 0x29605288230862 0x292085c055056d))))) (q (q (q (q (w 0xde411b40a58a26 0x1462109c43b0f56 0x32c2ac85eb0972 0x1d742eb877d01aa) (w 0x139443740cb869a 0x29610980a486eb 0x84e23a83ad09f1 0x3c2052c0a508e5)) (q (w 0x135c4104473809e 0x13f41ba850089cb 0xc6405b437584de 0x9e61238278816f) (w 0x21c2280c1e91055 0x1c41844519814a 0x11d415683ad066a 0xe161c281028613))) (q (q (w 0x25e04b838703b1 0xbda0ecc3c50ed9 0x8bc42042f7885a 0xe1e210844a845f) (w 0xaaa002c3cf0009 0x16ac02b42ab852e 0x112e138859880af 0x22022b8c80b1105)) (q (w 0xa5c3f444b18962 0x12ce22484b2852f 0x1e52238c51308e1 0x4ec3c9459984ea) (w 0x18b621887aa8bff 0x61a065c0cb1065 0xaec18182f7007a 0x4f423883d3065e)))) (q (q (q (w 0x1384215862b0b5e 0x1d7201ec55b0a26 0x1b9c32e818781ae 0x138c3cc838b007a) (w 0xd4c1a382750752 0xf217bc51309c2 0x13842d784fd0702 0x1f6c169403d8a26)) (q (w 0xf43aa81d703a6 0x123c31585ed027a 0x1eda01ec5130856 0x197439a867701ae) (w 0xd4c1a3803d0dce 0x75e316837305ee 0x61c2cd86e30195 0x1e641c583150fa6))) (q (q (w 0x32e119851309c2 0x1b1c13d81f30af5 0x13f41c583b10702 0x144c27083470ab6) (w 0x1a442f3875485a7 0xd7c06880d70cfa 0xb4c068c7d304a2 0x7cc28982330196)) (q (w 0x32c21884de8197 0x32e0eb83730a26 0x13f410281070115 0x1f5c3aa81a30ab6) (w 0x18ac28984e107f6 0xbac14e80ba820f 0x84c00880150016 0x68a0ebc3dd09c6)))))) (q (q (q (q (q (w 0x1b1c2c9813b0492 0x13f41d883810706 0x126c28984e10ab6 0x34421283dd008e) (w 0x8cc28986ff068e 0xdcc21283dd0f56 0x126c08381f303ae 0x138428980470932)) (q (w 0xf8421283dd0dfe 0x32e052858d0196 0x21f2068c4410a39 0x179c33e40cb8196) (w 0x13f4128826f1116 0x1dd43f686690716 0x41e28984e10d22 0x17ac14984a507b5))) (q (q (w 0xd342eb877d0b52 0x126c13d86bb0716 0x41c1d987870d8e 0x13842898063005a) (w 0x1a44371864d0dba 0x10cc1fd82350d8a 0xb643e84330f56 0xb4031c3d51049)) (q (w 0x32c44384d70196 0x32e11a864c805b 0x2222083c3e3069d 0x6c4254402d805a) (w 0x8ce30b878a83af 0x8d61e884990d69 0x201a124c41702f9 0xf443e42d380aa)))) (q (q (q (w 0xf61a3835301a2 0x34632480ab0cc9 0x18f414681310ad9 0x21141f48319063e) (w 0x1b9c3f281f3083a 0x66c0db81c10dbe 0x158c1c58455032e 0x138c3cc878b0ab6)) (q (w 0x1c3428984e104ea 0xb3201ec03d09ae 0x34416c83f9092e 0x10dc30e826d043e) (w 0x1384234862308fe 0xecc39940d18a26 0x17c432083d70cfa 0xc6413d82930b4e))) (q (q (w 0x1a4437387e503e6 0x1e641c5821309c6 0xb4386851309c2 0xf406884d70a32) (w 0x16341bc8519005a 0x112c3678836807b 0x1b2c13340d18d66 0xf443841b78652)) (q (w 0x74c1c0850e807b 0x10e427d84b70762 0x125c30e839108d2 0x145427086230eaa) (w 0x84e03b88148383 0x11a01ec03d0629 0x11e1ee84250932 0x170c1bb84d70e19))))) (q (q (q (q (w 0xf401680a509c2 0x2960598668807b 0xb201ec03d10e1 0xf4443837909ca) (w 0x19640558674805b 0x2ce26a874a807b 0x1602016c02d1111 0x12d210fc1ef03d2)) (q (w 0x188c19c8755092e 0x11a427085150382 0x1ae421086e68383 0xb6267802c859b) (w 0x68a16cc0b101dd 0x3da175c75508b2 0x13f207bc139027a 0xdbc2db42f78982))) (q (q (w 0x10742f288668607 0x15ac01b816a862b 0x94c12c81cb0916 0xc661b786d882d7) (w 0x1d7c0774377805a 0x7260e480f28723 0x48a1d4c52f0cfd 0x1404149441784a6)) (q (w 0x65414344418522 0xa1e0e981a2832b 0xdde26783770dd1 0x116612a825f0afd) (w 0xa4a1f6c02107d9 0x135c1bb41e783ce 0x86c0d3829486ef 0x35423941a784b2)))) (q (q (q (w 0x86e426818281ab 0x128a07fc0ff0029 0x11ec0d1446981ae 0x86a239c5fb08e3) (w 0x1e1a10dc5a90aea 0xb8c1e9447f87a2 0x1cc04043d385be 0x20626b85c880e7)) (q (w 0x65e0cb819b0519 0x1a9a0cdc49508fd 0x16ba146c13d0c56 0x134432643c18782) (w 0xe761ce83da88ff 0x44202bc03700ad 0x1592245c1f30842 0x7be14a829103de))) (q (q (w 0x114a1cec3250739 0x14c05344a380a6 0x129602985e8814f 0xa521c3c3870e9d) (w 0x21d212fc25f03d6 0x11660f784590502 0xfb217ec2fd09b5 0xfba1f6c5e9029a)) (q (w 0x182a1f7c01f0042 0x1bec30841f583ea 0x12de1b38722896b 0x161226fc09b1079) (w 0x52e13288130296 0x99609d813d0995 0x1ab2271c4cf0d39 0x172a272c14f005a))))))) (q (q (q (q (q (q (w 0x841a844fb89aa 0x17d42ac80af01e6 0x101a280c5eb0efa 0x3ba161c4990586) (w 0x1f3200ec0f1003a 0x138427f4037806e 0x147626885c88a33 0x14be36d802d0db1)) (q (w 0x15ae2c086050495 0x102a2b6c0010d79 0x1a7415e8139027a 0x160626a85c88af7) (w 0x161632483790d65 0x996270833d04c9 0xcf626783690b81 0x163600780090026))) (q (q (w 0x170e27085150c45 0x1616324858d0b09 0xd1409e813706ad 0x21ac290434587e6) (w 0x6641a243578a1e 0x17021a2c13d026e 0x4c00484cf04ca 0x4c0048631001e)) (q (w 0x51442c458d801e 0x426d85e30c52 0x16cc21a859d081e 0x1a9c267857b084e) (w 0x3c0048013099a 0x18c42c686990b0a 0x163600780130012 0x106c26d87e70c3d)))) (q (q (q (w 0x3c00980090c62 0x179e2c686b708ae 0x1a342f38251044d 0x179e04d81370276) (w 0x1dbc303820f0809 0x115c2f384db0c3e 0x18c42c686b70836 0x83e00780130012)) (q (w 0x2c42db835d09c5 0x101600780090026 0x4f415787df07ed 0x4ec11382510d6e) (w 0x17cc29842af826e 0x1dbc1578699072e 0x103c12884db0c3e 0x10143468345044e))) (q (q (w 0x26c2c2820f0d46 0x4f409b813b0942 0x24318858d0d6e 0x172a107c00f0026) (w 0xd1421382af899a 0x24318858d0942 0x1016351800f0026 0x2298c5e50d55)) (q (w 0x1674298868d099e 0x101420d858507c2 0x4c0048631041e 0x3242e44531801e) (w 0xd41f783a500b2 0x17dc30980ef01e6 0x18a430f86250ab2 0x115c2c2869309b6))))) (q (q (q (q (w 0x1adc10784050836 0x4c00486310b1a 0x83e2988177001e 0xada1a2c43b0689) (w 0x51c0f98621013a 0x16cc09b813b00a6 0x4c25084ed068a 0x276107800f0012)) (q (w 0x6340c480670405 0x1a2c22382310313 0x664250809d074b 0x83c0ce8139026e) (w 0x53429984f0813b 0x2742f180ad04ba 0x128427683450b66 0x83c00780090026))) (q (q (w 0x5361b385c0813b 0x101600780090026 0x4c004802d0605 0x1014181c20f001e) (w 0x276107809d0d6e 0x14b41d585a70ca1 0x1fd21d5c0d7003a 0x172209ec13d026e)) (q (w 0x115420281f30756 0x24009820f013a 0x66425083a5001e 0x83c0ce8139026e) (w 0xe9422b86b6874b 0x24009813d0b66 0x27422a820f001e 0xd1422b85b2874b)))) (q (q (q (w 0x2400984a10d6e 0x6221d5c20f001e 0x67409c81370332 0x17e429683ec8313) (w 0x2b439d85870b12 0xe942f1813d0b66 0x24009809d08aa 0x62a04ec20f001e)) (q (w 0x78c2ac868f0a7e 0xa0413e86390f82 0xbcc278814b1022 0x1aa43498139026e) (w 0x111c0c482310bc6 0x1adc04e86210d16 0x83c1a285b30756 0x3c00485c90942))) (q (q (w 0x221434c409d8026 0x101404d801701ae 0x974131868d044e 0x1adc2e4809d04a2) (w 0x4c10781370276 0x15ea00bc00f0012 0x27610784310606 0x172c10784d30299)) (q (w 0x3c0048017013a 0x13ea00bc5850026 0x4c2e484d70af6 0x5c207800f0012) (w 0x5c1b9869e802f 0x2b62678630813b 0x5e00b83610d3d 0x138a09cc4d10c61)))))) (q (q (q (q (q (w 0x2404e8631002e 0x13ca00bc00f0026 0xd742db409d8726 0x14741b386008277) (w 0x5c17082e905ca 0x17241b38138827b 0x284057847c8273 0x53621880ba8297)) (q (w 0x1d420c4c06f0225 0x2040a741998876 0xb8417282e9027a 0x2c4317413d802e) (w 0x22c005813c829f 0x17602e80728117 0x1ce27b855f0ddd 0x9220cec39b07b5))) (q (q (w 0x211c30f420f83e6 0xf5c186832c8493 0xbec15542f387b6 0x4341a8817f009e) (w 0x15843d480a701e6 0x18d2053c0ab0a5a 0x794149417f8a36 0xc0e372829285f7)) (q (w 0xc1ed88270fd5 0xae4005432d872e 0x77c03d408d811a 0x77e0ee81a280f7) (w 0x51e0a380af056d 0x12fc25e81bf03bd 0x1f2423641bf848e 0x25e04b824c83bf)))) (q (q (q (w 0xf6a126c46b0e8d 0x134436242b78722 0x1ee18d807a868b 0xf6a18dc3bd05b9) (w 0x8c14b42fd85fa 0x12541e5886286a3 0xe4e27385568723 0x210a188c3110f21)) (q (w 0x5ec1498295050a 0x1aec0ee87d482f7 0x21221d2c4e10a1a 0xa1a1d5c3dd0852) (w 0x172123c247036a 0x3343de4287866a 0xd0c3e843ed818e 0x101609e85be8687))) (q (q (w 0x1fda00bc0170d5d 0x2f4202441b867e 0x57435844298172 0xab418085548863) (w 0xf74212803f0582 0x13042748172807f 0x88c103813c8877 0x5a09ec22902be)) (q (w 0x3dc00b428d851a 0x1126224856a81ef 0x7020dfc247037d 0x7c408541c18872) (w 0x91e0f882d28217 0x5fa0a3c053028d 0xd243f142d38672 0x21b41a8433984ba))))) (q (w 0x9321a4c34b069a 0x139c1e0424d855a 0x9840dd43518a36 0x13740e884088377) (w 0x34c42d41d18982 0x1e0c0f301e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,1711436583582441549),(2,9335137987016877424799),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(14,153933305790469),(18,128450877253388956818538501),(19,846777897163235461),(20,1153054011261821104),(22,16979255381),(23,846777897163571333),(24,5111761501465224958596606862622853),(27,2150158270771006118231380328521732),(28,175925014814737),(29,84929621543246900267909127),(30,8486204919017993052181),(31,1121523316177870983),(32,113260906135695),(33,614066016483056349791312355348),(35,136904701681871),(36,59847953106111429574983815),(38,1261021641035620359),(40,1261054626585780229),(43,1438954134037080383492),(44,19948751844240868136501252),(46,7674566198024459092103),(48,139104395952316),(49,16711950390),(52,33852911673054519103692804),(57,4612194984565083177001),(61,131402243891334),(63,67102393548584484380786833),(64,80273342496855),(66,62870636662092569238446220),(69,8855419053362740609158),(70,981902929958592674),(74,12081062043),(75,1017931177758515355),(76,968373436358566035),(78,1711436583985127484),(82,702608274738290709),(83,1062182780246930390111800762393),(86,1116972980930379863),(89,136354877866039),(91,9445872508401847091374),(93,8560329705973257404550),(95,64382089111547529435299997),(96,186931204554819),(101,1121498023382663192),(104,5192910948732926531045456912556152),(106,1261055727171215367),(108,126458199482454),(109,716156463525953590),(110,1121523316177084485),(114,117658348617879),(116,954848893111279751),(118,1643868844672458756),(122,10478448742390829391892),(123,15571148963),(127,75566055071188231870718099),(128,116010960257179),(131,12544276920213017632788),(133,3837107434709196111889),(136,66527433293872),(140,131956831289399),(143,279245718563225617),(145,1819512527466668073),(151,1585329197751697425),(153,1071984270166999255),(154,33853944789819434383802372),(156,118207298977924),(157,968354193227153492),(158,69217939977471082215030897),(160,1387137825308483604),(161,1753209),(163,31435797935115607229014021),(165,14942245541958624911366),(166,9187519004479382159494),(167,382838957232300054),(173,1531292599292960835),(176,1080995317645164718),(178,563009333223718960),(181,262474118261465293877613486089),(185,70126220951326327857029282),(186,126455716831366),(188,1261038134985170951),(189,6490680590218210865775342847918111),(191,8892375605650248040624),(195,3394592769463074103316),(196,56825896815999337094086801),(201,1711543788650594349),(202,32038858770779428822024222),(203,12819210398),(204,76171514195260165181767876),(205,1139547611097325727),(206,1585335794821365837),(207,103915929854108),(208,614081130122138649675026276472),(209,102266259734690),(210,1878069770868924493),(211,1441321209106374676),(214,76171551124778208997392574),(219,508960090381336593),(220,828761849185280148),(221,175930249420817),(222,8191196629828961018006),(223,77380144830929270763659426),(224,9335137994715539349666),(225,16912449657),(227,10551960975468025602070),(228,544992731194359816),(232,75868876875959185482023074),(235,111225344864159680141066285),(236,120410953269398),(239,77380440005869244704604257),(243,175926021578769),(246,1585320400517718047),(247,14906410425567597264951),(250,89464680084040120937947153),(253,72844459150362295791755409),(255,563009333559541845),(261,18858098736),(263,10920981455021548027940),(264,27807507699135889570693132),(265,7637672709877039988872),(266,111225344864159682556985361),(269,130870057134768111030018056),(271,1842034377115516977),(277,13023964332519596982357),(278,1396146123605008409),(279,8560104494653659881605),(281,1153060609606656188),(282,1040445326664917137),(285,136351858229289),(288,1950105370647273477),(290,1445708812404367385),(291,279245718563242001),(292,207266331328604),(293,13429788191944442740780),(294,132506655170765),(303,175924880678941),(306,139102651064483),(307,175929444253713),(311,1139514621251829917),(312,851279847053607069),(315,1121523314164293729),(316,860291444757594268),(323,7563885733582201782407),(324,105014904504479),(326,16711442534),(331,32040223973969267557703684),(332,4612231009513341698077),(333,887298196832829572),(334,896305396087570564),(335,6862963503626974257287),(336,124804368744580),(338,12544240884268098854917),(339,1531279404347588613),(340,132506655146199),(341,3689691126247949647876),(343,1035908187637710969),(345,131957302001805),(347,3579082725447514112020),(353,1044962122311327951),(358,1080956277666684982),(359,77682782190776390266560681),(361,1085495069049102512),(362,1085494517078286505),(364,1261054628464893974),(365,119996218156275477900419097),(366,15053020595190753755202),(368,923326993851793540),(370,932334193106534532),(372,986377388634980484),(373,77380587498728999716487330),(375,1040453571458703519),(376,1121528813870366817),(377,106397868842561390946910224),(378,247718872306884616),(379,1153060608063275196),(381,175926021578793),(382,544992736026787920),(384,8744801638765108428936),(385,14611262516536061296671),(386,1878069771674361948),(387,138554573168781),(388,1139536613564719249),(391,13577312604388730724400),(392,2150158271677700482952799449350159),(394,279807698323486957053413761044),(395,1153058958460182727),(396,16710795318),(397,1010191112170186333738192355359),(403,1585335794821341201),(406,1711436584387780685),(412,15385147554161062486037),(414,689131016330182777),(417,1017933924859789459),(418,12080586804),(420,7708157486396970445839439959277644),(424,132506655138011),(427,9150666055327424430270),(431,270242367599198228),(442,77380587539282836839481501),(443,2072663),(446,1711436585126060123),(447,436900847075950640),(450,1004404982089474194),(451,1657456612388724777),(452,1139531116677685405),(456,139104395911375),(457,9445813956108596502734),(462,1585329197751574557),(464,1035953266741813289),(466,1153060607727730850),(468,2292174757820739162940198124306436),(469,1139537714687090857),(479,31433842382079911780335624),(480,123622995615119366364012552),(483,9150589481488032718968),(486,136353737015382),(489,1008928926440464542),(495,139104932839614),(500,4169450606599229636625),(502,14647012049144898576388),(503,13134568226422339477509),(510,3579051186506629881881),(511,175930249445405),(513,563009333223923780),(514,131951194325124),(521,4612172460519632535612),(522,111225640025578959729721392),(523,14905446626656480796713),(525,1139534965237276850),(532,1080963426908545158),(536,9335083949869669720237),(541,9261310487120881983650),(542,127008962322567),(544,14906410425567597281333),(548,37480722248663321169739820),(549,6678505075586893078685),(550,66527433310268),(551,1010265462141191375150966882370),(552,111225344837124888237309997),(553,15089828501747556081668),(556,14906410425567597223965),(559,1585335794821480533),(561,8892375604550803300525),(562,1648378493358686254),(563,1040432680804884615),(564,86867257270295),(568,9335119967121145446562),(569,344407298506296692558429452282793032933533),(572,10920981453922841731110),(574,1823994134176776196),(575,10201538584),(576,633901471333153050184327495884),(581,66528037273641),(582,277330608654923736974124138512),(584,563003286044188692),(590,1126021966526398639),(591,14942340130748496445506),(593,123615875086324775648419849),(594,1261037035473543173),(599,1531270603892400133),(600,6936804533563708219540),(601,309519165997544756919495245870),(602,59153161093694333277679636634717765660),(603,16710983766),(604,1261054627659587589),(605,77380144857966262831538351),(623,671105071203491925),(625,14362632313),(626,9335034403677772824780),(634,309519165960709828213360525348),(640,1589821251701121029),(641,508960090515554321),(652,139104060407996),(654,80273342496889),(655,3726656680787848798228),(657,1711436585126027349),(658,154487558414356),(659,3449113),(660,3579091732646768836616),(661,3383583),(662,3514649),(663,139102583947318),(666,279249566853939220),(667,3547421),(668,563003285439946777),(669,3547445),(670,70126220933327874010955926),(672,9445872508952140120269),(673,3318029),(674,1134960438653132854),(675,122609975345182),(676,1878069770600489028),(677,68727060791341),(678,212945636025492529259076435972),(681,176477790969876),(682,1121526065091354820),(683,9445858997602965242062),(684,3547417),(685,139104932700348),(686,3416349),(689,9335174029560946065580),(690,1819512527802261548),(691,126458199195703),(692,13577880095875534782568),(694,68916667739741308687400985),(696,6789217066326523355284),(697,1121527164602982497),(698,3547433),(699,1153058409308528824),(700,1076487317018214562),(701,127558852304982),(702,1531276106215890964),(703,1819512527466643500),(704,80273342496871),(705,3416373),(709,9445818464106941358256),(712,3318097),(713,1126026915805282482),(714,175925551824927),(715,3350845),(716,1139511872942481555),(717,67),(724,3547457),(725,548888),(726,127558852821199),(727,1153058959735447774),(728,169330495365149),(730,139104932823228),(731,954843394345042004),(732,1134987379439861884),(733,262472003637517751443241058334),(734,176480005619772),(736,963850593599782998),(737,139104396026044),(738,237502900961340),(740,80273342496822),(741,1035908187637710950),(742,175926021529617),(743,8560329705973257412743),(744,8191322758108935348359),(746,1080989263283986486),(748,702614874425565238),(749,186922681524277),(750,684627416702812184),(751,1008886589873487968),(752,175925887311889),(754,1878056573507805204),(756,1261037034399662085),(758,139104396042430),(760,3514721),(763,3416421),(766,1135029716073283614),(767,8892330547111032938668),(768,1117012568181407864),(769,1071984270166909094),(772,13540387581146570522690),(774,1135039063399170237),(776,307041168527758110209454997532),(777,3481969),(778,15680241429891399680048),(781,1080989263015518262),(784,563012082606768169),(789,136905372786914),(792,1116972980930379896),(797,32988905996324),(800,1585320401323089951),(807,307042076661112988414421516332),(821,1040432680335081607),(824,8264843990133075779605),(829,6641539518845151330325),(831,123314603042287727034376258),(836,1139547611097522360),(839,14647012062339038109700),(842,130857387729111),(843,61151627840759840220177423281523654704),(845,1116968032187777040),(848,136905372795064),(850,136905372786872),(861,77380587633858430155210914),(864,132506655170758),(868,140754468847806),(870,136904633532440),(874,619042563678369192688057835670),(875,1585320401323122719),(882,1783483730783207455),(886,6493907013966452818001),(887,175929444237353),(888,544992731194376212),(889,132506655170775),(891,1261030437329993745),(892,7464798320405253631385951831597073),(894,9150553421901131186296),(895,9335097462319832539309),(896,9150553403207352852573),(898,9445872508949925167261),(900,123314344747336099095494722),(902,702645110458204181),(903,382840057213919257),(905,574473397570256378651057291349),(906,6678392464703473762332),(907,1531292599292960788),(914,132506655170726),(917,1585329197751640141),(925,1387164214124249093),(926,102767882208768708227858517),(927,169880721203220),(938,1139514621721690274),(941,1080990362527146038),(942,414377896640167956),(943,2892057),(944,6936804533563372576901),(945,66497856833787026402869393),(946,1044961022799421573),(947,1387155418501259289),(948,1139538264443338957),(949,3383607),(951,3416445),(952,1531292598890307652),(953,563009333559541852),(954,436900846606131229),(955,139104932954332),(957,1589822351347335190),(958,3416405),(959,462804790350093481308189430282135533568004),(960,1044962122311327910),(961,2892097),(962,127008962322565),(963,139104932970718),(964,3449173),(966,279253416688271382),(967,136353871233108),(968,262470492037476332793191841836),(970,846777897163399315),(971,968383332164452484),(972,9445872513898734067869),(973,21476401329),(974,1044962120431952038),(975,6420241645857945133211),(977,382843355278901268),(978,10268639318),(979,1117018059497611305),(980,3514709),(982,1153058409375244457),(983,1153060607593250925),(984,16644751480),(985,1531277205727518788),(986,9335052421375286984858),(988,1585320401255964703),(989,2031830),(990,1787965337157812228),(991,123159664394295),(992,1783483730447679532),(993,4169419057209629024276),(994,176475643224084),(995,1261054626988498963),(997,130856582103199),(999,2287643984011888607252),(1006,16710549528),(1008,1022420481855627428),(1010,119860593524790),(1015,9335097462319832735908),(1016,1139534964633067667),(1017,89464348029142593159110694),(1021,436900847075967036),(1022,14362771508),(1023,9445818464106941382829),(1024,1387177410411536409),(1025,34088887427092),(1026,188572754493532),(1028,1035947774888738918),(1031,66527433310256),(1035,3121493),(1036,574473397570256365454703108116),(1037,209463139803156),(1038,684593876228808725),(1039,68725651185684),(1042,16710893622),(1044,21476286526),(1045,1819512527668027438),(1046,1842030525804879918),(1047,1387155418031357977),(1048,229254349103124),(1050,138548934582326),(1052,2150158270771006118244577152696351),(1053,563009333223923732),(1054,563009333559468052),(1055,14610298737421724516418),(1058,34156139369260889183748144),(1061,648580475258544182),(1063,16912449623),(1064,9150589481488167305336),(1065,16913186940),(1066,3394583745769534332948),(1067,1585320401457291293),(1069,15089819494548301324294),(1070,1585335794821406800),(1071,9150287705672744869909),(1072,139104395968702),(1074,1035908187637710935),(1076,8892375605650314879142),(1078,208915598762076),(1080,2031703),(1081,70124486727690471911596168),(1083,208915598639163),(1084,3023169),(1086,1884247),(1087,136905372786917),(1090,4612122914322164924436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ae21382b107e9 0x11b61ee84270f01 0x1d2a143c071050d 0xb438884cf06da) (w 0x175a1b6c3610e42 0x77a120c4530482 0xfc20efc517091e 0x127a180c2ad0602)) (q (w 0x4fc27a43f1877a 0x115c111822504a2 0xc9c3dc831a844b 0x216c2d385f107ae) (w 0x91c08f85cd019a 0xec06a411f872e 0x2bc42d8453009e 0xd3412088848077))) (q (q (w 0xa4c0e581cd0076 0xb7424f87910246 0x3ca01dc3b50772 0x592091c0ef0946) (w 0x5960f5826108c2 0xed416e867f0339 0xefa0cec44f0772 0xb6c181416782ce)) (q (w 0x9060a5834c839b 0x91e1dd877b0c81 0x20fa181c3670ff9 0xe7c1ed431b85b6) (w 0xeee0b1846c864f 0x1b4a1c9c2e70725 0x1c82181c303068a 0x108c23143458bda)))) (q (q (q (w 0x14e418143bf87ba 0x113e1e588508847 0x4d2230c3c50725 0x1d2209ac3e705f2) (w 0x133c06c42f9899a 0x118e216857a81b3 0x19b224ac4cf0e41 0x169a251c397073e)) (q (w 0x12fe37780a7814e 0x1df41a4c76f0691 0x16841da83b908b6 0x7cc377837f00e6) (w 0x2841554073872e 0xd2c06a84b90e56 0x1df429385f10e2e 0xe5c2d085a30b4e))) (q (q (w 0x67442d812281ab 0x6761b3852e8247 0x108c06542ab86de 0x1bac21285770f5a) (w 0x1932065c8250556 0x108e1bc83b98a72 0xb3c18188250dd6 0xdbc15586d90196)) (q (w 0x13761cb86d88197 0xcc2ac85eb0245 0xd2c0a685d70efa 0xce2cd82a3058e) (w 0x1dcc05d82b50075 0x66422a82ed007e 0x35412b80330aaa 0xf8437380730a96))))) (q (q (q (q (w 0x1b8c2cd842507ba 0x1b641b386db0d72 0x193406582ab0dd6 0xf74315882506f2) (w 0xe5c18c403386de 0xaac37580330077 0x94c3b34033904a 0x1ce1a18014807f)) (q (w 0x164a05dc3730e39 0x1372065c4eb0706 0x19f4072824706e2 0x8bc06d40d58db6) (w 0xecc3bd845e81b7 0x10041b785110db2 0x6e421d82890996 0x39c1038093011e))) (q (q (w 0xd6436d80d501b6 0x9dc15a8231008a 0x20141aa40458866 0x80c04b807e811f) (w 0x144417784010346 0x10ec144808f0766 0xb2c0c7818d0366 0xad400b86d9072e)) (q (w 0x8c41b786dd0db6 0x1bac022843304ee 0x1161b380170dba 0x11433e803b048d) (w 0x1bac15a83670db6 0x5bc3ce403b8dba 0x15c426f86d8808b 0x1fe36e8017017e)))) (q (q (q (w 0x1d8438a84c70b9d 0x414138857100fe 0x1c5a047c045002e 0x1e2436c864d0156) (w 0x13dc319836f06f2 0x23c41a8669073e 0x1bac01986df08ae 0x10cc11886e70dba)) (q (w 0xc0a01dc03b011f 0x1bac01d83190846 0x205c38b403b8dba 0x1fc41a870d09ee) (w 0x81c3b983b305de 0xb2c0c68155053a 0x8c404782770582 0xe5c29c84690606))) (q (q (w 0xde436c86db0c9a 0x10cc00b836f06ce 0x1bac01986df08ae 0xaac01d86e70dba) (w 0xd9c36d403b80c6 0xb441e884e80c7 0x23e1da877280ff 0x114c42d804f02cd)) (q (w 0x1fc047867f0f22 0x211412b83250642 0xe5c0b28621028e 0xdcc1b386dd0db6) (w 0x1074371859b08ae 0x1fe0f980330dbe 0x1ae403f819d0dd5 0x1f74373803b068e)))))) (q (q (q (q (q (w 0xb4337403b8632 0xd9c393407f8cda 0x24e22a8314811f 0xa4c23c816b0305) (w 0x5142d0856f0dde 0x60a04bc1f3083a 0x179404b405780ae 0x60008302812f)) (q (w 0x1f0a05fc09b1075 0x1f9206ac25b0152 0x209206dc32f0666 0xf4a072c03b05e2) (w 0x120438681d30896 0x124418184bd0ffe 0x14e428b848f03be 0x10ac06d83790c9a))) (q (q (w 0x13b4019869107aa 0x18c1a988250076 0xdbc36c80e50766 0xcec08f863c80c7) (w 0x120413d867d0d72 0x77c1e483030f5a 0x193429c8517091e 0x1b8c2cd842b06f2)) (q (w 0x209401d84ed0066 0xb8c1b786d901ca 0xaac375403380c6 0xee26b80338066) (w 0x18e1b383790ca6 0xe9206dc2bb0469 0xa2c09440e58a26 0x9c40c440e780ea)))) (q (q (q (w 0x2e407c80e70896 0x44c037844a823f 0x98c337411381ce 0x54008808a8247) (w 0x3c606780f08117 0xd9c01983730f7d 0x51e11886a48253 0x1eb20a6c4330f59)) (q (w 0x5962198303059e 0xc0c03183670ad9 0xd9c42941678252 0x23c43f816682d7) (w 0xec04781470076 0x21cc31f41478606 0x5bc02283290596 0x5c12882710826))) (q (q (w 0x26c42a40458942 0x75422584b10d02 0x119c160840d02a2 0x1e5420281710cd6) (w 0xe5c22b80450ec2 0xcc1b3870b0e3e 0x10cc00b812900c6 0x59401d836f0462)) (q (w 0xc0c0a384a109da 0x115c40d84f6808b 0x1c7c33781230156 0x1141b384a30e16) (w 0x51c276806302ca 0x11601d836f0252 0x7cc13180a707fd 0xd9c385866f0d7a))))) (q (q (q (q (w 0x18c1b781470946 0xec022816707c2 0xd242d040a78252 0x166c24f85650526) (w 0x116c30a85ee8247 0x16ea0b2c72b064a 0x7cc1eb872b02f6 0x175c3be85a90bd6)) (q (w 0x12dc09481470b36 0xec02283670d7a 0x152c0b2812282f7 0xd9c35e817b03e6) (w 0x120c1f08033028e 0x4a402281670ae6 0x1af2091c03b096e 0x5e4019416586ce))) (q (q (w 0x154401d804502ca 0x2bc3bf417b80c6 0xbea050c7170142 0x3ba0c1c57f0502) (w 0x60c23e81898192 0x8f42bc41998b36 0x6640298024833b 0x4bc0c1854300d6)) (q (w 0x60c0a5813f05ae 0xfcc151815d033a 0x148c22a845d0aaa 0x2842e987a90c6e) (w 0x16842a885eb02f6 0x128400b83030b36 0xf840198063028e 0x59c2b9842507ba)))) (q (q (q (w 0x12dc05381050252 0xb5c01d804502ca 0x37429140258246 0x943be876f0f66) (w 0x1140b381290246 0x115439e40258076 0xec02281670efa 0x2172022c76f09de)) (q (w 0x9419080450bd6 0x1c2a012c129028e 0x92022c36f06ce 0x4a401d8045072e) (w 0x10cc2128166804b 0x94289816a8077 0x22c10280ca80d7 0x11c24d82eb0346))) (q (q (w 0xf742b986ff0ed2 0xec035814d02ce 0x4a4181816b005a 0x940a384a1002e) (w 0x5c26b8044802f 0xe9c04540178066 0x94412d855b00fe 0xf7c1d2827b0e1e)) (q (w 0xfec146801700c6 0xe0404540258a26 0x1384289855b09fa 0x9bc3ba807e8077) (w 0x126401283b30076 0xfec14680170936 0x158c1e88196804b 0x9ec38782510076))))))) (q (q (q (q (q (q (w 0x942b986c90f0e 0x12842898063002e 0xddc022836f06ce 0x6fc16482d4804b) (w 0xee27080610d76 0x2154272819b0d01 0x150401d838b0702 0x77c178823706ce)) (q (w 0x23c2158689091e 0x2c41b78033004a 0x3ac1068377008a 0xfec146801700c6) (w 0xddc05d40258a26 0x22a012c02506ce 0x200a01dc3a7075a 0x824039404584a6))) (q (q (w 0x1c7429c870a808f 0xdbc1b9806300c3 0x5c012816b06ce 0x4ba00bc03309ae) (w 0x1b6a012c6f70ebe 0xc5c2ab403390fa 0x1ae118830280c7 0xc0a039c169041d)) (q (w 0x10b4301402f805e 0x23e21682d280ff 0x142a050c4d30d79 0xc0a053c4970976) (w 0xd9c05040bb844a 0x1c5a050c0170d7e 0x43c09540cb8efa 0x116c20940dd825a)))) (q (q (q (w 0x81c181410f864a 0x32400d847c8247 0x3bc079810d01a6 0x16a42ac853703de) (w 0x90c08e81948253 0xffc14880ef03d2 0x15642d4854b0252 0x42613185370212)) (q (w 0xe8c2e285370219 0x4760a88302821b 0xc0a094c2210605 0x89c18141478446) (w 0x5461148302829b 0xc0a05ec0bd0605 0x55418140b98172 0x59610e830282ab))) (q (q (w 0xc0a0b3c2050605 0x9b4181416b84d6 0x55e0ab830282f7 0xc0a0aec15d0605) (w 0x83411c415f82be 0x66613a8302832f 0xc0a0cdc2730605 0x9c4181419d8f32)) (q (w 0x25610680948367 0xc0a013c0270605 0x1f8418141b98eaa 0x26604c8302837f) (w 0xc0a002c0050605 0x8340cf41d383f6 0x77e106867a833f 0xc0a0fdc5ff0605))))) (q (q (q (q (w 0x1e5418142038896 0x81e38a8302840b 0xc0a104c5990605 0x1d9418140d181a2) (w 0x7060e08302841f 0xc0a106c20d04f1 0x4f4181421d8852 0x8862188302827b)) (q (w 0xc0a111c3bf0605 0x44c181411f823e 0x1c6400b87108227 0x89e1ee846a844b) (w 0x40e08183850725 0x159a114c0c908f9 0xb4390422f802e 0x1d8c1014231844a))) (q (q (w 0x135437442358366 0x59c0b5814c846f 0x44c07381b282d7 0x43e1cd810e81cf) (w 0x44e27383c50a11 0x1812016c02d109d 0x8bc36d42398b2e 0x207c19c85488487)) (q (w 0x50c3d24247872e 0x9b62de85e084d7 0x18c2138c4cd0e5d 0x13343704273855e) (w 0x9de26786da84eb 0x9e61b7835d0f75 0x58c0b487250e95 0xa3626886b882d3)))) (q (q (q (w 0x1b0a041c1e30105 0x1b0a050c4cd0142 0x28435f8017051a 0x42608485c48143) (w 0x11bc38280a704dd 0x26c0a6428d8666 0x2d605a873a8557 0xb41d180ab030d)) (q (w 0x180400b88088157 0x135c11787ba830f 0x2dc0cf84fc845f 0x151436c40b789c2) (w 0xad62ec86d8833f 0x1d9a15dc4d10db1 0xb9c1d842c98e7e 0x64405042cf85be))) (q (q (w 0xb4e26381468323 0x1b720abc1570141 0x63405042d589a2 0xb5e05e814c831b) (w 0xb7e285879b0b15 0x1722171c49300fd 0x1da42d68173008e 0xb341ee83ab087a)) (q (w 0x1a44207875b0c36 0x8ce270823282e7 0x186c166878502e5 0x120c0eb41738eb6) (w 0xecc1db85110f22 0xc942f8861307ae 0xbf431386250642 0xf2c04541d789b6)))))) (q (q (q (q (q (w 0x19fc0f6408b878a 0xb3612c882d0f22 0xb9e2028463055d 0x172a175c36f0d65) (w 0xa6a177c0170b02 0x204177863105ce 0xb9e00b88648537 0x1702177c4d30b81)) (q (w 0x138c17542f185ce 0xd9c139426584ca 0x16dc01685c108c6 0x9962dc840504ca) (w 0xba426784d3030d 0x61e13282e105ca 0x61e0c3835d0b81 0xba40c3813909c9))) (q (q (w 0x16e413282e505c2 0x99622280a0830f 0x8c2139c0010bbd 0x4c41434231892a) (w 0x70613c81c0850f 0x47a0d6c0170359 0x5c1ab411f8026 0x39e09880e685c3)) (q (w 0x12ba11ac1310469 0x110c05042e5815e 0x7f60fe80a085d3 0x28208ec11d0141) (w 0x10fc05042eb888e 0xc0e21780a085f7 0x28218ac4350141 0x19c05041f983f2)))) (q (q (q (w 0x16e02d80a080cf 0x28202fc05f0141 0x5b4050415582aa 0x5be0b780a082db) (w 0x2820b8c1710141 0x564050415382a6 0x19603280a082b3 0x2820c2c1850141)) (q (w 0x63c050406b80d6 0x2860c580a0831f 0xaaa0bbc1770401 0xe3c36b418b827e) (w 0xa7436084048403 0xd9c31842ab855e 0xdac17742ab8556 0xcf431880170b96))) (q (q (w 0xb9e1738630855f 0x123c07b829d080d 0x61a07bc2a1080a 0x61e15785dd0a72) (w 0x18c40c383630bbd 0x3da09dc13b0a3a 0xbc207bc4050606 0x4ec2e080ad0276)) (q (w 0xba403586a0815b 0x4ee31880ad080a 0xaac21b813707e9 0x18c4150829b080a) (w 0x9ca09bc2e70b82 0x18c415785dd06c6 0x4ec17385c1015a 0x2042e040ad826e))))) (q (q (q (q (w 0x98c08440818272 0x1d4c33c885f0213 0x126c17041378cbe 0x82c1e041398516) (w 0xb1c1ad413b8502 0xfe415683c7030f 0x82e1fc82b10dfa 0x84600f801b0421)) (q (w 0x7ba139c02d0f49 0xac401841ef8f8a 0x71c188403182b2 0x4943dc853507b2) (w 0x4941908838824b 0x1ee42a7852b07b2 0x49607785590bea 0x19e438183a3026d))) (q (q (w 0x2160fc8084826f 0x14620e3c09f042d 0x5c420642178076 0x5d40c6429b8582) (w 0xa7c05641758322 0x49c09580f901f6 0x3e620f87f2815b 0x29a093c2e90d41)) (q (w 0x8cc27c81b905fe 0xe92053c4e108de 0xa6a119c3c5074e 0x21a2132c265091e) (w 0x74214ec30302de 0x5fe247817f0ffe 0x54008800b0101 0x11dc0a983f28017)))) (q (q (q (w 0x5610f82dc8023 0x1d320a9c1a908a1 0x1c341a641d186da 0xa7e264814c843f) (w 0x68a150c4d104e9 0x11bc00542ab83f2 0x8cc146800a855f 0x8ce27085150722)) (q (w 0xa520f6c32103d9 0xa1413f82cd002a 0x1cac0f6849f0882 0x1df42ed86290b52) (w 0x189c2f887b90c3e 0x4c442584ac851b 0x3140ca86d503d2 0x207401f82d9034e))) (q (q (w 0xb0613d811b0c9a 0x1baa10ac1f70429 0x1f02163c64d0a72 0x3341f680590072) (w 0xfc2ed82e50f8e 0x1c7a01cc0b1034e 0x97401688530b86 0xbec018405984a2)) (q (w 0x87e15a821e8063 0x132410e82bf0ba1 0x2a12ec12902a2 0x134437342cd88f6) (w 0x24007808085bb 0xa7c1ad40098026 0x3e15f80e101d2 0x102420582c500f5)))))))) (q (q (q (q (q (q (q (w 0x56411340138082 0x68c19f87f101ee 0xc543b480110016 0x11b40b7817107ba) (w 0x70c29c82d48083 0x16b41b4847f0082 0x11ca03dc31507ba 0x131c17b84ff0a0e)) (q (w 0x9bc270840b081a 0x5661b4847e81d3 0x4cc0c883e70ad1 0x71c262813f069e) (w 0xd4062854d06b6 0x151c0e486f10096 0x1b7436f828d016a 0xd4c18a86e30dce))) (q (q (w 0x14ec058859b057a 0x184c30f877d0c52 0x2d626884db0c4a 0x56405a84d10c35) (w 0xda426c807b032e 0x1ee0a182a10012 0x1ee03d83610285 0x145408982df0015)) (q (w 0x154a05ac4e10722 0x8cc05a80a5056a 0x134400486eb0dba 0xa8403d848f0606) (w 0x13441dc86dc814b 0x2960a18369014a 0x5fc16183370015 0x146c1e185af0982)))) (q (q (q (w 0x2940a180b586a2 0x24150807b0606 0xf742d6804080f7 0xc7c0414041862a) (w 0x8d425384a90026 0x146410e84550566 0x120c24d803b02e2 0xc5409985ad0816)) (q (w 0x1040338199057a 0x1f1c1f783a88027 0xecc2a3845507b2 0xe2c1c6835b0a32) (w 0x7241a680c5006a 0x1b742cd86e30de2 0x17dc3be86290ab2 0x136c31385f10c3e))) (q (q (w 0x115424c8216806b 0x4fc0c283eb081a 0xd404d82d3029a 0x1b7c00984c7098a) (w 0x87c31e81990082 0x17dc2f886130df2 0x187c31386250efa 0x1b74326817309b6)) (q (w 0x1ec373800909c2 0xa841b482bd062a 0xa8c20140138dd6 0x55c1f983f508aa) (w 0x92426d403587ba 0x67c01a861b0baa 0x4c18a84ed0dba 0x2a009c07b0542))))) (q (q (q (q (w 0xe4428a80a70226 0x51c0178206806b 0x53405e8206805f 0x19a40d9802f030a) (w 0xecc0d6827b0532 0x131c36f822b08be 0xaa4379816f0982 0x1b740cf826500fe)) (q (w 0x4c24780350dd6 0x4e03d82a10012 0x4c403781fd0111 0x89c0b880f6805f) (w 0x1344009407b88da 0x68c02380f68027 0x934113829d0b5a 0xc0c1ee822302ae))) (q (q (w 0x4c0a1404784ca 0x16c07080488027 0x4a024c2c502e2 0x4e15d814306c2) (w 0xa2c03a81f903c1 0x113202dc49b02de 0x136a041c80f082e 0xbe4052c421051a)) (q (w 0xb02053c6e30026 0xfc1498195090e 0x19f42a386690282 0x1384370881d0c9a) (w 0x16c41b481f30dc6 0x16a42ac853b0c26 0x108426d86290c4a 0x9c417c80a70026)))) (q (q (q (w 0x91c37540a781b2 0x1b9c21084db0c3e 0x134413880a70026 0x196440081d0814f) (w 0x136c314853b06ca 0x4c26687490842 0x1462053c0d9014e 0xb8424184a908aa)) (q (w 0x3dc24c803a81ef 0x9bc3d740f785c2 0x120c24d85050952 0x1b8c052801282b3) (w 0x94413d80f6814b 0x16a433181110526 0x14ec2d886250c26 0x193207bc4db0c52))) (q (q (w 0x13fa0b9c0c505b2 0xec00581bd08e2 0x1be431e80db0262 0x189c2f8838904de) (w 0x138426d86250c26 0x3dc0b986690272 0x18a429d85b10ab2 0x11e434240f789b6)) (q (w 0x5640ca86950396 0xeb4149803f034e 0x2c32381df0cc6 0x3dc1e583cf078a) (w 0x15d42d480a70012 0x7cc37186250c26 0x136c314853b0b62 0xb1c00983690842)))))) (q (q (q (q (q (w 0x732052c0a506d2 0x1b72053c1f30282 0x20a052c4d1014a 0x1ef423e81a70dca) (w 0x33402985a90a76 0x1bc40e48629018e 0x29416e405389b6 0x109c3b4408386c2)) (q (w 0x20c0a140a587ba 0x92c11c82688107 0x144424184a90362 0x1cac149827b047e) (w 0x1932063c1f30dde 0xf84000865909aa 0x16a41b48353018e 0x17c431286130c52))) (q (q (w 0x4c21084db0c4e 0xf2063c4e10106 0x15f40ca83e700e6 0x1e4422481d70f66) (w 0x13fc1678161038a 0x144424184a908aa 0xc34128825504f6 0xbf4377825f0526)) (q (w 0xe6442b839d0182 0x7cc1b480c7020a 0x1df431485750b52 0xe1c31385f10c3e) (w 0x108426d86250c26 0xf613884e10026 0x432b81cf0969 0x146422a84750952)))) (q (q (q (w 0x187c2fb83d70716 0x184c1c386270be2 0xa4c11f82510c4a 0x18a42d486ef03e6) (w 0xcaa039c42109b6 0x6c42e381f5061e 0x73416d8153035e 0x7cc37a86550d06)) (q (w 0x189430985750ab2 0x136c31485a90dde 0x215c03940c78842 0xf3c04582ed018e) (w 0xd4c041803d0766 0xe1c31385f106d2 0x108426d86250c26 0x3b43d9403d8026))) (q (q (w 0xc840d8864f0496 0xc6a039c4150952 0x121428785fd0f72 0x1cac13d80730906) (w 0x44414984b907c2 0x1d3438385210002 0xe1c01e87390cc2 0x15643be85f10c26)) (q (w 0x187c31386250b52 0x13640f984db0c52 0x4c21083530106 0x1e5c2e8403d86d2) (w 0xa140eb4073880a 0x16a4149827b047e 0x5f2066c4db0c52 0x19141f380a300ae))))) (q (q (q (q (w 0x8c05280010cae 0xdec3d9857d0016 0xf5c06080cd0b76 0x115427f838b0076) (w 0xc8424184990952 0x94413d869705c2 0xd4c377872b0526 0x16a40f9803d06d2)) (q (w 0x187c3be86290aea 0x189430986f9070e 0x108426d86270be2 0x8e27080830026) (w 0x73c23285ab0c11 0x115423a84a90002 0xc841c5838d0a32 0x1a5c14983d7070e))) (q (q (w 0x9442d485f10c26 0x122c31486270c4a 0xbb421081f309b6 0x4c01183b30116) (w 0xf41fd83530106 0x19c41a6402389c2 0x115427f838b0076 0xb8424184990952)) (q (w 0x184c30f877d09c2 0x9ec37782510c4a 0x18a42d481f30526 0x31a02bc42109b6) (w 0x1cc41e7808b05da 0xf41b4801300ae 0x12ca011c1c30046 0x15f201ec7b9050a)))) (q (q (q (w 0x6540e5817d0316 0x13bc268803d0b76 0xecc186850d0986 0xf5c17e825104f6) (w 0x152c19686ef0526 0x15d42d481f306a6 0x56c31385f10c52 0x1dbc43b886d0efa)) (q (w 0xe5c21084db0c3e 0x4c04184d90a42 0x1ca011c02309da 0x8c16a403d8012) (w 0x87409e402386c2 0x8e01186e680af 0x8a039c4c90079 0x134426786db09a2))) (q (q (w 0x86c02787bc8047 0xa4c02986e5013e 0x18a42ac84a50b52 0x13e088825909b6) (w 0x8e26880230db1 0x14e1e480fd01cd 0x1d12041c34510a5 0x107c01183a10bda)) (q (w 0xda4041409f8026 0xb413d8023099a 0x1df42ed40a38c9a 0x4c26d804f0c3e) (w 0x20c3798274809f 0x13c060c419013e 0x4c01686e30046 0x31e2e186ea809f))))))) (q (q (q (q (q (q (w 0x94406380010db9 0x136c31485a9052a 0x13c009802d0046 0x704379874c819b) (w 0x106404f80838106 0x24051804f019a 0xb413d80230026 0x27e2a38860809f)) (q (w 0x1b6c04f83690cc1 0x8c06080128147 0x27c37540c1805a 0x6540e580f900b2) (w 0xfc0588111034e 0x28c2d485750a76 0x8c06084db0c52 0x4c01686e304f6))) (q (q (w 0x28c011403f809e 0x9440634059805a 0xb401180010222 0x14341409f8026) (w 0x20a002c71d0e72 0x14000809f0832 0x24027803f00b2 0xb413d80230026)) (q (w 0xfe37986de800b 0xcb422f820107e1 0x1dbc2f8857f02b6 0x187c31382610efa) (w 0x1b82027c4db0222 0x106420f803f807e 0x9fc142804f00b3 0x13e37180130046)))) (q (q (q (w 0x1ecc291801f0269 0x72c2dd817d0302 0xcb41eb8195061a 0x56c43b82fd0326) (w 0x15d43be876f0be2 0x18a430f86270b52 0x4c01184a109b6 0x13c1a986e3072e)) (q (w 0x4c0118059000a 0xd8426886dd04ee 0x203c26884cf0db6 0x106401f8022800b) (w 0x4c002803f883e 0xbca002c4d104ee 0x21dc2bf8591065a 0x7c4371876f072e))) (q (q (w 0x17c430f81eb03ca 0x6e2027c4db0c4e 0x1662e18035092e 0x166c23e814b0311) (w 0x44c014800a8107 0x140f185150722 0xa843758023091e 0x4a014c4d104ee)) (q (w 0x1401184a1009e 0xfc16a84d10052 0x4e26882770026 0x78c04780d906c2) (w 0x1b640118013000a 0x4e1ae800589a2 0x8e00483030169 0xa613388790429))))) (q (q (q (q (w 0x14ec3be803905b1 0x17d42f585a90ab2 0xe605883d90a52 0x1df429382e501e5) (w 0x14d42d085a307da 0x127c41f80150882 0x86201fc0b1008a 0x16841f685830292)) (q (w 0x1e44416829506be 0xc8433f883f002a 0xda432f404f8162 0x159204fc367011f) (w 0x156429d8083034e 0x20c22040a38b52 0x2b205ac5a90ab2 0x24036806f0512))) (q (q (w 0x1d5c00b811880db 0xd9c37440ad8dce 0x16a441480888183 0x17d4098833500e2) (w 0x140c1ec869b0c86 0x22407d82aa818f 0xcd4038802f022a 0xa434d86430262)) (q (w 0xc8430080c70626 0xb92014c0090616 0x4ec2d0868f0efa 0x543c884410a6a) (w 0xe34384849f107e 0x9640588045072a 0xe2401440718e1e 0xe61de80388053)))) (q (q (q (w 0x1c419080290d0e 0x1d4c1c5870f04a2 0xb64172868e8053 0x183c2ac877d01e6) (w 0xa3c3e084ad0c32 0x9f414080b104b2 0x8400f87a28113 0x34c296847d01e6)) (q (w 0x53c0f785890192 0x7e05880890ece 0x8624f882d03dd 0x120c00f83210cfe) (w 0xa0c34383cf0a22 0x1384014827b0502 0xe3405883670ea6 0x27c060859b072a))) (q (q (w 0x7e0048233015a 0x202014c0090465 0xd6c00c80898682 0x5c43e780c50d1e) (w 0x4e430080e902c6 0xe434383cf0712 0xc2c19082590f82 0x2c4038870f008a)) (q (w 0x1d2c1b482bd0cbe 0x103c1ea838b09aa 0x1d5c3818753003e 0xe637480090052) (w 0xe541c680210e11 0x94409f863a8043 0x190c28c83f903ee 0x1d0c1848475055a)))))) (q (q (q (q (q (w 0xa9c23e40458eae 0x162406480d30f52 0x2c43b3814f03de 0xb6439d868e813f) (w 0x2b605885590a76 0x175c30c81070955 0x96414787c1015a 0xc843008045013e)) (q (w 0x2c424180210616 0xf3c1c4865f0a22 0xa0c13e868704e6 0x1d4c20784ed0716) (w 0x9ec27087570e06 0xa400f80390dd2 0xc8424484aa8043 0x1d0c417807107ca))) (q (q (w 0x1042c186130cbe 0x1d2c2d085a506d2 0x7c14084d50526 0x840f487030ea6) (w 0x1ba400480290eae 0x7e1b3878f06ce 0x7c33c83990f1d 0x3941e282ae8043)) (q (w 0xe2c00483910eee 0x2dc23d820c8073 0x3942da85130116 0xe400480170eee) (w 0x7e010801f0716 0xd9c00f87010eb1 0x53c11481ee803f 0x860a780d30162)))) (q (q (q (w 0xe61cb83670f1d 0x94c09280cf0dd1 0x1a1c3a187c304b2 0x1d4c22783cf014a) (w 0xecc3ab80b10e06 0x4940678096808b 0x1c63e1825904a6 0x1c643a583950089)) (q (w 0x7c01c875906ba 0x1c60588070808b 0xcfc3da80950835 0x109c05282c30016) (w 0x11ec3cf408b87ba 0x36c1598601022a 0x14641c481390262 0x42c12886870c86))) (q (q (w 0x1d0c0a287c300e2 0x1c0c3a983d50116 0x243ab874b0162 0x1c641cc8679072a) (w 0xe2c01c875906ba 0xd7a038c045003e 0xfc14281211056 0x25605883bd093e)) (q (w 0x9bc18980930a31 0x22c09c85bb0e86 0x1d5c381875306a6 0x1c404a80090d0e) (w 0x1c0c3a983d5008a 0x19e40588395071a 0x1d641ae87190732 0x7cc3a5838b0072))))) (q (q (q (q (w 0x22a022c01f0eae 0x11b40ed83750a0a 0x1d5c02287a70d2a 0x1c643a583990cf2) (w 0x7c01c875906ba 0x19e401480090716 0x1d641ae87190732 0x7e04782370072)) (q (w 0x13a014c0290eb1 0xc8401f828504fe 0x7e1b3801e8073 0x1cda01fc4d50db1) (w 0x7e00f836706c2 0x1161a080df06b5 0x842a882110bd1 0x1e3c054825b1062))) (q (q (w 0x197c3818753003e 0x34c051404f8eae 0x4bc15b85f50a02 0x1c605881b70652) (w 0xc7c01780850345 0x1bf41ed806d037a 0x4c41e780190a02 0x34c05a406d8012)) (q (w 0x16ec2be875d0bae 0x1cac1eb83db0642 0x34c04140858162 0x16a42ac844105b2) (w 0x1d72042c0850bea 0xa0412c87c10d1e 0x1b4042802104fa 0x2c438183530236)))) (q (q (q (w 0x1d4c3ab80710c86 0x1c434d8043003e 0x19e41ae87190162 0x197c3a9801f009e) (w 0x1c62010c7370eae 0x96c054835d0592 0x13e32f8043803e 0x1cac1ed87b90071)) (q (w 0x8601086e88073 0x1c64014c5390051 0x84021867906ba 0x12fa010c7370cbe) (w 0x5da021c25b01aa 0x4ac043806f03ba 0x1dc198831d0426 0x4c430083c7011a))) (q (q (w 0x147c3a1406d8012 0xe2403640718612 0x3cc062804b00e2 0x94321852505b2) (w 0x1d5c02186790162 0x14e43ac8021003e 0x1cdc32f835d0e32 0x156429d80a68087)) (q (w 0x1a1c01c85f50b52 0xd7438c80b10086 0x1c0c3a9801f0eae 0x7e01087370cbe) (w 0x1c6402780290cf1 0x1cdc32f801f06ba 0x860328030803f 0x6ca014c0090345))))))))) (q (q (q (q (q (q (q (w 0x240dc40318012 0x10e004808c8073 0x80a025c00903a5 0x24144404f8012) (w 0x1c6004879680db 0xd2020c0090081 0x2402340358012 0x14e0048052808f)) (q (w 0x7a004c00900b1 0x7e1b3836906c2 0x16638885390e99 0x194a03bc01f0f75) (w 0xdcc03b40858f4a 0x22e1b78076810f 0x8c2046c3310015 0xb438d801709a6))) (q (q (w 0x22c00f80770486 0x19402f8080811f 0x134c02c872e80bf 0x18403b801709da) (w 0x16600f808f0116 0x1dc26980170d99 0x21c02c801f010a 0x6600c8080803f)) (q (w 0x7a02cc0750051 0x4c0a1406189a2 0x21600986da80ef 0x4c38e406180c2) (w 0x133c030801e810f 0xcd4046401f803e 0x22e135865280c3 0x197a046c60d07e5)))) (q (q (q (w 0x22e045836908fe 0x272047c6f30165 0x21c404540938ede 0x5440df8712812b) (w 0x1d5c02380b2812f 0x243944047803e 0xe5c004c02d0eb2 0x27600f82790e32)) (q (w 0x51a04bc01f012d 0x7ec04fc07901ba 0x13c03680810dfa 0x1c6404b815d02be) (w 0x81434383b304f2 0x9441364097803e 0x15417a87b1012e 0x8ec04e83d702d2))) (q (q (w 0x25403b86e901d6 0x12343b7800280ab 0x217411687b90b1e 0x4c408f81a08007) (w 0x190c00186870096 0xc7c1d9830d00aa 0x2740b4885d07ae 0x11c13c87190ea6)) (q (w 0x10e4374859b012a 0xe00f80770eae 0x20c43b81930305 0x16a42ac876f02f2) (w 0x12e2fa85eb0a02 0x1d4c13c87190006 0x1ba43ab8047013a 0x1c64004809500ee))))) (q (q (q (q (w 0x7c03b875704f2 0x2ac04787288007 0x19e43ab82790e32 0x1dc37480950006) (w 0x131416b803c8007 0x2600f8099098e 0x7dc0b1869b0141 0xa0c29a87cf03c6)) (q (w 0x12740054047819e 0x13841c4806d009e 0x1040594055803e 0xe5c01687590e52) (w 0x152047c2790e32 0xf3c00487ef0022 0xb43ac87290332 0x7c0ab82790e32))) (q (q (w 0x1314031835a8013 0x3bc06288190982 0xf3c04c852500f6 0x7c17d81570942) (w 0x1ca406b888480ab 0x24276852100aa 0x1c641ea80470d0e 0xbec0ab84a104f2)) (q (w 0x28202ac01f011e 0x20401481f902da 0x83c008805f0c86 0xa0c2638123036e) (w 0x240cc8687029a 0x5ac17d84a10eb2 0x45a004c01f02ae 0xc1c2308103075e)))) (q (q (q (w 0xfd41f9807b055a 0x9e40a684c70246 0x7c0ab816b05f6 0xedc14b85488023) (w 0x1fec08785a1077a 0x1ca400882510522 0xf8434384d70506 0x13b4250875307aa)) (q (w 0x532008c2790e32 0x13242628301011a 0x26401e805f00e2 0x8417d8157079e) (w 0x148400887bb003e 0x26c057800909da 0x1c641ea808f00aa 0x1ba400184a104f2))) (q (q (w 0xfd2004c077012a 0x55c26384c9030e 0x132a008c01f05f6 0x8600f820f0112) (w 0x76c0ea82cb0141 0x10c03687cb02c2 0xd6c23b84750572 0x4401084c50416)) (q (w 0x10427082fb02ae 0xb439483cf0eb2 0x4600f82790e32 0xac418f835905a1) (w 0x31437e82b700ca 0x1e4096402185f6 0xe40bd810100da 0x1c007803d0336)))))) (q (q (q (q (q (w 0xf3c0108011001a 0x55c01687590e52 0x19e41cc80eb10be 0x42400f82790e32) (w 0x217c1cc80470d0e 0x55c17d80090cf2 0x1c6404a80eb0b36 0x1dc374875304f2)) (q (w 0x2600f80030942 0x83c15683c70079 0x1d2a007c01f07ea 0xa0c26a878d0776) (w 0x460f98729019e 0x1324036809f009d 0x38412e803d02ba 0x1c0088687079e))) (q (q (w 0x66411d820900ae 0x1c6401687590e52 0xc25086e904f2 0x1dc04a80eb0012) (w 0x135c0084007803e 0x2400186e90023 0x342010c077012a 0x174037804f03aa)) (q (w 0x190c0d08131050e 0x4bc02b8205063e 0x12c11d852110ba 0x1284374875307aa) (w 0x25407580090006 0x1c64003839709da 0x1dc010868704f2 0x24c2dd4041803e)))) (q (q (q (w 0xdfc2d084d70642 0x12c377885d0e56 0x84020825103e6 0x1c642cd8007072e) (w 0xc374875304f2 0x1e03b80950012 0x1d442281d50dd9 0x1b401484550a22)) (q (w 0xac207822107ee 0xf400782b1004e 0x4a4264812302ce 0x13842508151037e) (w 0xb439483cf0eb2 0x3e00f82790e32 0x4f40a3800d00e5 0x4b2006c01f0942))) (q (q (w 0x30c048824f00b2 0x1b437e800d02ca 0xe64007815d02be 0xf3c3ac84e10cf2) (w 0x9e438c802d0e52 0x157407a400d803e 0x1d42d080c5025a 0xe4377835f00da)) (q (w 0xf3c00682510336 0x94321823b03e6 0x19e41cc80110d0e 0x24075800710be) (w 0x1d6404a86e90006 0x9e438c802d0e52 0x422004c01f00ee 0x166c3a980090732))))) (q (q (q (q (w 0x1c64003867910be 0xc04a80eb04f2 0xd9c117400380ee 0xcc1b38002800f) (w 0xe0018017000e 0x1c62003c02d0485 0x7c0a34009800a 0x3e00f814c801b)) (q (w 0x48a008c01f02a1 0x7c0b34021803e 0x9e00f8198804b 0xc2015c01f0339) (w 0x7c308402d803e 0x600f80008063 0x2ea01cc01f009d 0x7c05c403d803e))) (q (q (w 0x10e00f80bc8083 0x552023c01f00d5 0x7c08e404b803e 0xd600f8034809f) (w 0x1cda00fc01f00a5 0x9e43978017000a 0x202029c4d50006 0x134c36d40438086)) (q (w 0x15e043873680ab 0x176001805986c2 0x9e402e80050e51 0xd8c029405d89ae) (w 0x1ba2029c22f00ba 0x14c36e808506c6 0xca001c3530006 0xc13b86e9002e)))) (q (q (q (w 0x5bc171400380a6 0x106020804280a7 0xa82021c1f9031d 0xa4202ec23707f6) (w 0xdf202fc25704fa 0x1df42dd877107c6 0x79a031c1a50ede 0xc8c03140658502)) (q (w 0x15642fa83d710ba 0xa94120868f009a 0x1f042bf83970efa 0x18e0dd805f00ca) (w 0x144041868f0099 0x15fc3e080630aa2 0x1360dd805f00ca 0x1f400d830d00d1))) (q (q (w 0x3cc19383d70356 0x4dc2a885eb07fe 0x217c065810d048a 0x19e41d1826301d6) (w 0xbc01c40098012 0x6e033806100b6 0xf34009c0130f75 0x340c2800e805f)) (q (w 0x131c016800d8082 0xaa4029826500fe 0x1ca402e874b091e 0x1d6401780090026) (w 0x8c2478057006a 0x4c394805d0e96 0x131c00640098116 0xaf4099829b081a))))))) (q (q (q (q (q (w 0x38c0ec400d862a 0x28407f800b02e2 0x8f4014804f08f6 0x78c0f4869b0062) (w 0xa442ca82670352 0x22c08280eb0ea6 0x126c18a82bd0eae 0xec015850509fe)) (q (w 0x3427080090932 0x1d2c3948759004e 0x1ba4343828300ba 0x1cac01b400b8026) (w 0x1f1c00e87b903da 0x149c2f8822d01e2 0x167c2d185a70ed6 0x166c34380cf0016))) (q (q (w 0x17411286e90ea6 0xbc00980090eae 0xe24166400b8116 0xec27f800b0072) (w 0x9c00684990936 0x1743a5875909c2 0x2e00480130e52 0x3639581a50bd5)) (q (w 0x3e02f80150b29 0xef400783050b41 0xe5c22b81ff076e 0x115c02683e8801f) (w 0x10400f4015872e 0x5200dc01b0092 0x6c321812f0f06 0xe5c006800f0d0e)))) (q (q (q (w 0x1d0c3a9859b0016 0x894394874b0dd2 0x4c004875700ba 0x164001808b005e) (w 0x62005c0130e52 0x34c29e808302e2 0xf3c02280ef018a 0x11641fe86870a4a)) (q (w 0x15c42f8399048a 0xd741b08315044a 0x1d2c3748753057a 0x243ab872900ba) (w 0x3ac009800b0cf2 0x4c37484d70116 0x1e1b380068013 0xa4040816d0085))) (q (q (w 0x94010804f0096 0x5b40da80288017 0x440ba818d0322 0x5c01e80250016) (w 0x2e03380bf008e 0x1c42006c36f0011 0x2400b800d007e 0x1e0048007001b)) (q (w 0x3e11783670011 0xbac1f4800b0c79 0x1b8437385d50822 0xe5c00b800f0dbe) (w 0x11c0938007001a 0x152003c0030012 0x3c37086dd06c6 0x1e0048017000e))))) (q (w 0x1c001800100ad 0x1437484d70116 0x63dd836104f2 0xcc117800386ce) (w 0x8003002e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h91 h100 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1230 u96 96),Z2632,Z3811⟩,⟨Z401,(R u32 Z1558 32),Z2804,Z3971⟩,⟨(R Z669 u69 69),(R u101 Z1934 101),(R Z3210 u122 122),Z4096⟩,⟨(R Z1014 u28 28),(R u101 Z2304 101),Z3525,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1336 u122 122),Z2665,Z3860⟩,⟨Z463,(R u101 (R u65 Z1704 65) 101),Z2859,Z4001⟩,⟨Z743,Z2019,(R Z3316 u96 96),Z4126⟩,⟨(R u85 Z1069 85),Z2346,Z3615,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1455 21),(R u100 Z2690 100),Z3910⟩,⟨Z505,(R u100 Z1801 100),(R u121 Z2939 121),Z4029⟩,⟨Z894,(R u121 Z2106 121),Z3351,Z4144⟩,⟨(R u85 Z1112 85),(R u127 Z2411 127),Z3670,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1515 32),Z2771,Z3938⟩,⟨Z556,(R u101 Z1890 101),(R u127 (R u121 Z3132 121) 127),(R Z4058 u91 91)⟩,⟨Z932,(R u108 (R u100 Z2254 100) 108),Z3456,Z932⟩,⟨Z1180,Z2541,Z3752,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),(R Z2642 u123 123),Z3820⟩,⟨Z405,(R u127 Z1595 127),Z2816,Z3979⟩,⟨(R Z694 u16 16),Z1957,(R u127 (R Z3258 u123 123) 127),Z4100⟩,⟨Z1037,Z2325,Z3569,Z1037⟩⟩,⟨⟨(R u65 Z64 65),(R Z1340 u122 122),Z2677,Z3864⟩,⟨Z471,(R Z1734 u36 36),(R Z2881 u64 64),Z4007⟩,⟨Z774,Z2031,Z3322,Z4130⟩,⟨(R u21 Z1078 21),Z2371,Z3619,(R u21 Z1078 21)⟩⟩,⟨⟨Z139,(R u85 Z1484 85),(R u37 (R u21 Z2710 21) 37),Z3921⟩,⟨Z515,(R u108 (R u100 Z1849 100) 108),(R u121 Z2944 121),Z4039⟩,⟨Z900,Z2135,Z3417,Z4150⟩,⟨(R u21 Z1132 21),(R u127 Z2424 127),Z3692,(R u21 Z1132 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1525,Z2790,(R Z3945 u91 91)⟩,⟨(R Z563 u91 91),(R u101 Z1898 101),(R u127 (R u121 Z3144 121) 127),(R Z4062 u91 91)⟩,⟨Z945,(R u108 (R u100 Z2258 100) 108),Z3491,Z945⟩,⟨(R u32 Z1191 32),(R (R Z2562 u49 49) u58 58),Z3758,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1309 u25 25) u28 28),Z2648,Z3828⟩,⟨(R u65 Z437 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2838,(R Z3986 u91 91)⟩,⟨Z715,(R u37 Z1962 37),(R u127 (R Z3263 u123 123) 127),Z4117⟩,⟨Z1041,Z2333,Z3596,Z1041⟩⟩,⟨⟨Z87,Z1435,(R u100 Z2681 100),Z3875⟩,⟨Z475,(R u100 Z1754 100),Z2894,Z4011⟩,⟨Z805,(R u100 Z2044 100),Z3328,Z4135⟩,⟨(R u21 Z1085 21),Z2377,Z3635,(R u21 Z1085 21)⟩⟩,⟨⟨Z152,Z1500,(R u101 (R u85 Z2745 85) 101),Z3927⟩,⟨Z519,(R u100 Z1867 100),(R u59 (R u57 Z3003 57) 59),Z4046⟩,⟨Z920,(R (R Z2143 u44 44) u58 58),Z3433,Z4155⟩,⟨(R u85 Z1156 85),(R u127 Z2428 127),Z3710,(R u85 Z1156 85)⟩⟩,⟨⟨Z288,Z1543,Z2794,Z3952⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1907 37),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4083⟩,⟨Z972,(R u108 Z2265 108),Z3510,Z972⟩,⟨(R u32 Z1199 32),(R Z2588 u122 122),Z3762,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1313 u25 25) u58 58),Z2656,Z3832⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u127 Z2849 127),Z3996⟩,⟨Z723,(R u101 Z1998 101),(R u127 Z3296 127),Z4121⟩,⟨(R u85 Z1061 85),Z2342,Z3608,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1443 u91 91) u96 96),(R u100 Z2685 100),Z3879⟩,⟨Z491,(R u100 Z1796 100),Z2908,(R Z4018 u91 91)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2054 100),Z3337,Z4139⟩,⟨(R u85 Z1107 85),Z2387,Z3661,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1511 32),Z2766,Z3933⟩,⟨Z538,(R u37 Z1879 37),Z3052,(R Z4054 u91 91)⟩,⟨Z925,(R u108 Z2205 108),Z3439,Z4165⟩,⟨(R u85 Z1167 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3716,(R u85 Z1167 85)⟩⟩,⟨⟨Z343,(R Z1547 u96 96),Z2798,Z3958⟩,⟨Z645,(R u37 Z1911 37),(R Z3205 u122 122),Z4087⟩,⟨Z995,(R u108 (R u100 Z2269 100) 108),Z3519,Z995⟩,⟨Z1214,(R Z2593 u122 122),Z3778,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1232 u96 96),Z2636,Z3816⟩,⟨Z402,(R u32 Z1559 32),Z2806,Z3972⟩,⟨(R Z670 u69 69),(R u101 Z1937 101),(R u127 Z3239 127),Z4097⟩,⟨(R Z1015 u28 28),(R u101 Z2307 101),Z3564,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1337 u122 122),Z2674,Z3861⟩,⟨Z466,Z1712,Z2871,Z4002⟩,⟨(R Z748 u16 16),Z2020,Z3317,Z4127⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2348,Z3616,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1461 21),Z2691,Z3915⟩,⟨Z507,Z1808,(R u121 Z2941 121),Z4031⟩,⟨Z896,(R u121 Z2109 121),Z3378,Z4145⟩,⟨Z1128,(R u127 Z2414 127),Z3689,Z1128⟩⟩,⟨⟨Z181,(R u32 Z1516 32),Z2776,Z3940⟩,⟨(R Z559 u91 91),(R u101 Z1891 101),(R u121 Z3137 121),(R Z4059 u91 91)⟩,⟨Z936,(R u108 Z2255 108),Z3458,Z936⟩,⟨Z1182,Z2553,Z3755,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1282 u91 91),(R Z2644 u123 123),Z3823⟩,⟨(R u1 Z408 1),(R u127 Z1599 127),(R Z2830 u63 63),Z3982⟩,⟨(R Z695 u16 16),Z1958,(R u127 (R Z3259 u123 123) 127),Z4114⟩,⟨Z1038,Z2329,Z3570,Z1038⟩⟩,⟨⟨(R u65 Z66 65),Z1358,Z2678,Z3866⟩,⟨Z472,(R Z1735 u36 36),(R Z2883 u64 64),Z4008⟩,⟨Z775,(R Z2033 u36 36),Z3323,Z4131⟩,⟨(R u21 Z1079 21),Z2374,Z3620,(R u21 Z1079 21)⟩⟩,⟨⟨Z141,(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z516,(R u108 (R u100 Z1853 100) 108),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4040⟩,⟨Z901,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3425,Z4151⟩,⟨(R u21 Z1140 21),(R u127 Z2425 127),Z3694,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z271 u5 5),Z1532,Z2791,Z3948⟩,⟨Z565,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),(R Z4063 u91 91)⟩,⟨Z962,(R u108 Z2259 108),Z3500,Z962⟩,⟨(R u32 Z1193 32),(R (R Z2563 u49 49) u58 58),Z3759,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2651,Z3829⟩,⟨(R u65 Z447 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2839,Z3991⟩,⟨Z718,(R u37 Z1972 37),(R u127 Z3291 127),Z4118⟩,⟨(R u21 Z1046 21),Z2335,Z3598,(R u21 Z1046 21)⟩⟩,⟨⟨Z88,Z1436,Z2682,Z3876⟩,⟨Z478,Z1763,Z2900,Z4012⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2049 100),Z3331,Z4136⟩,⟨(R u85 Z1103 85),Z2382,Z3639,(R u85 Z1103 85)⟩⟩,⟨⟨Z155,(R u32 Z1501 32),(R u101 (R u85 Z2746 85) 101),Z3930⟩,⟨Z520,(R u37 Z1873 37),(R u59 (R u57 Z3013 57) 59),Z4047⟩,⟨Z922,Z2170,Z3434,Z4156⟩,⟨(R u85 Z1157 85),Z2430,Z3712,(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1544,Z2795,Z3953⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1908 37),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4084⟩,⟨(R Z983 u91 91),(R u108 (R u100 Z2266 100) 108),Z3512,(R Z983 u91 91)⟩,⟨(R u32 Z1200 32),(R Z2589 u122 122),Z3763,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1314 u28 28) u58 58),Z2658,Z3854⟩,⟨Z459,(R u101 (R u65 Z1692 65) 101),(R u127 Z2850 127),Z3997⟩,⟨Z724,(R u101 Z2000 101),(R u127 Z3298 127),Z4122⟩,⟨(R u85 Z1062 85),Z2343,Z3610,(R u85 Z1062 85)⟩⟩,⟨⟨Z113,(R (R Z1445 u91 91) u96 96),(R u100 Z2687 100),Z3881⟩,⟨Z495,(R u100 Z1797 100),Z2909,Z4021⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2056 100),Z3339,Z4141⟩,⟨(R u85 Z1108 85),Z2389,Z3663,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,(R u32 Z1512 32),Z2767,Z3935⟩,⟨Z539,(R u37 Z1880 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z4055 u91 91)⟩,⟨Z926,(R Z2222 u123 123),Z3446,Z926⟩,⟨(R u85 Z1168 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3745,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1553,Z2799,Z3964⟩,⟨Z647,(R u37 Z1912 37),(R Z3206 u122 122),Z4088⟩,⟨Z1001,Z2276,Z3521,Z1001⟩,⟨Z1218,Z2594,Z3780,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1268 121),Z2639,Z3817⟩,⟨Z403,(R u32 Z1561 32),Z2812,Z3973⟩,⟨Z671,(R u101 Z1939 101),(R u127 Z3245 127),Z4098⟩,⟨Z1017,(R u101 Z2317 101),Z3566,Z1017⟩⟩,⟨⟨Z61,(R Z1338 u122 122),Z2675,Z3862⟩,⟨Z469,Z1729,Z2878,Z4003⟩,⟨(R Z749 u16 16),Z2025,Z3318,Z4128⟩,⟨Z1076,Z2354,Z3617,Z1076⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1470 u25 25) u61 61),(R u100 Z2692 100),Z3918⟩,⟨Z512,Z1811,(R u121 Z2942 121),(R Z4034 u91 91)⟩,⟨Z898,Z2112,Z3380,Z4146⟩,⟨Z1129,(R u127 Z2420 127),Z3690,Z1129⟩⟩,⟨⟨(R u100 Z183 100),Z1518,Z2777,Z3942⟩,⟨(R Z561 u91 91),(R u101 Z1894 101),(R u121 Z3138 121),(R Z4060 u91 91)⟩,⟨Z941,(R u108 Z2256 108),Z3460,Z941⟩,⟨(R u32 Z1187 32),Z2554,Z3756,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,(R Z2645 u123 123),Z3825⟩,⟨(R u1 Z417 1),(R (R Z1600 u91 91) u96 96),(R Z2832 u63 63),Z3984⟩,⟨(R Z697 u16 16),(R u37 Z1960 37),(R u127 (R Z3260 u123 123) 127),Z4115⟩,⟨Z1039,Z2330,Z3572,Z1039⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1362 u25 25) u28 28),(R u100 Z2679 100),Z3868⟩,⟨Z473,(R u100 Z1750 100),(R Z2884 u64 64),Z4009⟩,⟨Z776,(R Z2034 u36 36),Z3325,Z4133⟩,⟨(R u21 Z1080 21),Z2375,Z3632,(R u21 Z1080 21)⟩⟩,⟨⟨Z146,(R u85 Z1493 85),(R u101 (R u85 Z2736 85) 101),(R Z3924 u91 91)⟩,⟨Z517,(R u108 (R u100 Z1855 100) 108),(R u59 (R u57 Z3001 57) 59),Z4041⟩,⟨Z903,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3427,Z4152⟩,⟨(R u21 Z1143 21),Z2426,Z3696,(R u21 Z1143 21)⟩⟩,⟨⟨Z284,Z1533,Z2792,Z3950⟩,⟨Z567,Z1905,Z3158,Z4081⟩,⟨Z968,(R u108 Z2261 108),Z3505,Z968⟩,⟨(R u32 Z1196 32),(R (R Z2565 u49 49) u58 58),Z3760,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2652,Z3830⟩,⟨(R u65 Z449 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u127 Z2840 127),Z3992⟩,⟨Z721,(R u101 Z1985 101),(R u127 Z3292 127),Z4119⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2340,Z3602,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1440,(R u100 Z2683 100),Z3877⟩,⟨Z479,Z1765,Z2906,Z4013⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z2050 100),Z3333,Z4137⟩,⟨(R u85 Z1104 85),Z2383,Z3641,(R u85 Z1104 85)⟩⟩,⟨⟨Z158,(R u32 Z1503 32),Z2753,Z3931⟩,⟨Z521,(R u37 Z1874 37),(R u59 (R u57 Z3014 57) 59),(R Z4051 u91 91)⟩,⟨Z923,(R (R Z2192 u41 41) u44 44),Z3436,Z4157⟩,⟨(R u85 Z1159 85),Z2435,Z3713,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,Z1545,Z2796,Z3954⟩,⟨Z618,(R u37 Z1909 37),(R (R Z3183 u58 58) u61 61),Z4085⟩,⟨(R Z988 u91 91),(R u108 (R u100 Z2267 100) 108),Z3515,(R Z988 u91 91)⟩,⟨Z1201,(R Z2591 u122 122),Z3764,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1322,Z2660,Z3858⟩,⟨Z460,(R u101 (R u65 Z1698 65) 101),(R u127 Z2852 127),Z3998⟩,⟨Z736,Z2009,Z3301,Z4124⟩,⟨(R u85 Z1065 85),Z2344,Z3613,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1447,Z2688,(R Z3902 u91 91)⟩,⟨Z502,(R u100 Z1799 100),Z2910,Z4024⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2093 121),Z3340,Z4142⟩,⟨(R u85 Z1109 85),Z2391,Z3665,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1513 32),Z2768,Z3936⟩,⟨Z543,(R u37 (R Z1888 u5 5) 37),(R u108 Z3097 108),(R Z4056 u91 91)⟩,⟨Z927,(R u108 (R u100 Z2251 100) 108),Z3452,Z927⟩,⟨(R u85 Z1170 85),(R u121 Z2516 121),Z3747,(R u85 Z1170 85)⟩⟩,⟨⟨Z365,(R u32 Z1554 32),Z2802,(R Z3965 u91 91)⟩,⟨Z648,(R u37 Z1913 37),(R Z3207 u122 122),Z4090⟩,⟨(R Z1011 u28 28),(R u37 Z2278 37),Z3522,(R Z1011 u28 28)⟩,⟨Z1220,(R Z2617 u49 49),Z3784,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),(R Z2641 u123 123),Z3818⟩,⟨Z404,(R Z1579 u63 63),Z2813,Z3978⟩,⟨(R Z693 u16 16),(R u101 Z1941 101),(R u127 Z3246 127),Z4099⟩,⟨Z1020,(R u101 Z2320 101),Z3568,Z1020⟩⟩,⟨⟨(R u65 Z63 65),(R Z1339 u122 122),(R u100 Z2676 100),Z3863⟩,⟨Z470,Z1732,(R Z2880 u64 64),Z4004⟩,⟨Z773,Z2026,Z3321,Z4129⟩,⟨(R u21 Z1077 21),Z2365,Z3618,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R u100 Z2693 100),Z3919⟩,⟨Z513,(R u108 (R u100 Z1846 100) 108),(R u121 Z2943 121),Z4037⟩,⟨Z899,Z2117,Z3412,Z4149⟩,⟨(R u21 Z1131 21),Z2421,Z3691,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1519,Z2778,Z3944⟩,⟨(R Z562 u91 91),(R u101 Z1895 101),(R u127 (R u121 Z3143 121) 127),(R Z4061 u91 91)⟩,⟨Z942,(R u108 (R u100 Z2257 100) 108),Z3467,Z942⟩,⟨(R u32 Z1190 32),Z2560,Z3757,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1305,Z2647,Z3827⟩,⟨(R u65 Z434 65),(R u32 Z1608 32),(R u127 Z2837 127),(R Z3985 u91 91)⟩,⟨Z698,(R u37 Z1961 37),(R u127 (R Z3262 u123 123) 127),Z4116⟩,⟨Z1040,Z2332,Z3574,Z1040⟩⟩,⟨⟨(R u65 Z69 65),Z1434,Z2680,Z3874⟩,⟨Z474,(R u100 Z1752 100),(R Z2885 u64 64),Z4010⟩,⟨Z804,(R u100 Z2043 100),Z3327,Z4134⟩,⟨(R u21 Z1081 21),Z2376,Z3633,(R u21 Z1081 21)⟩⟩,⟨⟨Z149,Z1496,(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z518,(R u108 (R u100 Z1859 100) 108),(R u59 (R u57 Z3002 57) 59),Z4042⟩,⟨Z908,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3432,Z4154⟩,⟨(R u21 Z1144 21),(R u127 Z2427 127),Z3708,(R u21 Z1144 21)⟩⟩,⟨⟨Z287,Z1536,Z2793,Z3951⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1906 37),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4082⟩,⟨Z969,(R u108 (R u100 Z2263 100) 108),Z3509,Z969⟩,⟨(R u32 Z1197 32),(R Z2567 u58 58),Z3761,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2654,Z3831⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1666 1) 37),(R u127 Z2841 127),Z3995⟩,⟨Z722,(R u101 Z1996 101),(R u127 Z3295 127),Z4120⟩,⟨(R u85 Z1060 85),Z2341,Z3604,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1441 u91 91) u96 96),Z2684,Z3878⟩,⟨Z484,(R Z1787 u36 36),Z2907,Z4014⟩,⟨(R u85 (R u65 Z862 65) 85),Z2051,Z3334,Z4138⟩,⟨(R u85 Z1106 85),Z2386,Z3642,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1504 32),Z2764,Z3932⟩,⟨Z522,(R u37 Z1875 37),(R u59 (R u57 Z3015 57) 59),(R Z4052 u91 91)⟩,⟨Z924,(R u108 Z2201 108),Z3437,Z4162⟩,⟨(R u85 Z1166 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3715,(R u85 Z1166 85)⟩⟩,⟨⟨Z335,Z1546,Z2797,Z3957⟩,⟨(R Z644 u5 5),(R u37 Z1910 37),(R (R Z3184 u58 58) u64 64),Z4086⟩,⟨Z989,(R u108 Z2268 108),Z3517,Z989⟩,⟨(R u32 Z1202 32),(R Z2592 u122 122),Z3776,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1325,Z2662,Z3859⟩,⟨Z462,(R u101 (R u65 Z1703 65) 101),Z2855,Z4000⟩,⟨Z740,Z2011,Z3302,Z4125⟩,⟨(R u85 Z1066 85),Z2345,Z3614,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R u100 Z2689 100),Z3908⟩,⟨Z504,(R u100 Z1800 100),Z2911,Z4027⟩,⟨Z883,(R u121 Z2102 121),Z3341,Z4143⟩,⟨(R u85 Z1111 85),(R Z2408 u63 63),Z3668,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1514 32),Z2770,Z3937⟩,⟨Z551,(R u101 Z1889 101),(R (R Z3100 u122 122) u123 123),(R Z4057 u91 91)⟩,⟨Z929,(R u108 Z2252 108),Z3454,Z929⟩,⟨(R u85 Z1171 85),Z2537,Z3750,(R u85 Z1171 85)⟩⟩,⟨⟨Z387,(R u32 Z1556 32),Z2803,Z3970⟩,⟨Z651,(R u101 Z1933 101),(R Z3209 u122 122),Z4095⟩,⟨(R Z1013 u28 28),(R u37 Z2291 37),Z3524,(R Z1013 u28 28)⟩,⟨Z1224,Z2630,Z3810,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
