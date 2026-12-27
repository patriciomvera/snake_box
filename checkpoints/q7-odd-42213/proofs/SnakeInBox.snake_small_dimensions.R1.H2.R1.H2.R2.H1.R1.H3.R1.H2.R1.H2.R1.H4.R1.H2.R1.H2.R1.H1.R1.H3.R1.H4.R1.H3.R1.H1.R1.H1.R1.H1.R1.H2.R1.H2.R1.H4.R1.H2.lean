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
private def s2752569 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 13356277897) (lf 136904835899561)) (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430754) (lf 53331750395921) (lf 141303419363537)) (node (node (lf 46732801187861) (lf 16107044899) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 1745049) (lf 141304224751857)) (node (node (lf 981886983952621714) (lf 131955757547606) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 14967038111) (lf 3522857))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 62129722662989)) (node (node (lf 112711552966797) (lf 92369446043676) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 16174948497) (lf 991335)) (node (node (lf 7822122132367603810436) (lf 131952670539816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 15435915366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325087) (lf 1603340847951945796) (lf 3309885))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 7315497029) (lf 139104127590573)) (node (node (lf 10035389090457605750796) (lf 10603749406) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16040468655) (lf 14295916741) (lf 208915598770268)) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (lf 16711622837) (lf 123709890977949) (lf 3391763)) (node (lf 87421577519247) (lf 1630403) (lf 131407143297191) (lf 3227973))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 7449731143) (lf 16175194287)) (node (node (lf 14161191059) (lf 1597475) (lf 14161191059) (lf 14161191059)) (lf 7583703081) (lf 118211661586583) (lf 17248936159)) (node (node (lf 12416393365) (lf 16912449603) (lf 12416393365) (lf 12416393365)) (lf 9224227824150620029082) (lf 53332690034719) (lf 3522845)) (node (lf 1351843) (lf 125907840311429) (lf 66528037642281) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 15637995657) (lf 16175145129)) (node (node (lf 11342585993) (lf 117657945423896) (lf 11342585993) (lf 11342585993)) (lf 3288702989) (lf 15101206735) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 16912449571) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 16711950489) (lf 1157563659344281824)) (node (node (lf 51129237020685) (lf 126458870415456) (lf 51129237020685) (lf 51129237020685)) (lf 139100905906333) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 15503532199) (lf 1695939) (lf 68726792429645)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 14295916691) (lf 2039929)) (node (node (lf 47830433718291) (lf 13087703092) (lf 47830433718291) (lf 47830433718291)) (lf 12819308695) (lf 53332555816989) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819226783) (lf 130307497681061) (lf 3277119))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (lf 97318121824421) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 7674566190327676371080) (lf 123155906297886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 14832803989) (lf 1711436585126035516)) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (lf 101716973658265) (lf 139103322218709) (lf 3277079)) (node (lf 8191210140077751713934) (lf 55531042086981) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 22541666164741) (lf 117657408552976) (lf 22541666164741) (lf 22541666164741)) (lf 876591) (lf 16040730831) (lf 16040714415)) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 1761493) (lf 16040845503)) (node (node (lf 50029859676187) (lf 125358553464916) (lf 50029859676187) (lf 50029859676187)) (lf 8389107771) (lf 12913148743045081579550) (lf 3227941)) (node (lf 1351717) (lf 12027664488512300269574) (lf 15638257893) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 1712265) (lf 893035)) (node (node (lf 9887797121271134789636) (lf 10201423896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (lf 169328347742228) (lf 6376104027) (lf 3227907)) (node (node (lf 10478164980977407000588) (lf 136354475212896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1135011022429847708) (lf 15101321437) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (lf 15503515783) (lf 1925339) (lf 110016824868412175078228012)) (node (node (lf 113810124955783) (lf 10469859356) (lf 113810124955783) (lf 113810124955783)) (lf 4228259887) (lf 8043744303020015894674) (lf 2072827)) (node (node (lf 47830836371475) (lf 125356405981236) (lf 47830836371475) (lf 47830836371475)) (lf 12819161239) (lf 53332555767837) (lf 3293449)) (node (node (lf 52231030431767) (lf 16644923512) (lf 52231030431767) (lf 52231030431767)) (lf 21475344444) (lf 1044961022799544484) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 128104984289447) (lf 14832738445) (lf 62129856897071)) (node (node (lf 7674638256168252833928) (lf 15771877406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719401) (lf 6376054807) (lf 139104127525053)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 139103053717709) (lf 3424537)) (node (lf 88521357598865) (lf 14295867589) (lf 66527500755045) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 16040845519) (lf 62129454063665)) (node (node (lf 46731190509587) (lf 15033720928) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 16711950551) (lf 140753462083774)) (node (node (lf 10404369013426501148690) (lf 131955623329876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8389107765) (lf 15101321423) (lf 3227943)) (node (lf 55528088969221) (lf 13893165191) (lf 132506789404841) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 630851) (lf 1925347)) (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 132506252353741) (lf 1859795)) (node (node (lf 99516339626117) (lf 125355600674856) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 14832853203) (lf 3318163)) (node (node (lf 88521223397517) (lf 15772450916) (lf 88521223397517) (lf 88521223397517)) (lf 4228243487) (lf 1876069) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 6241787981) (lf 139104396091597)) (node (node (lf 44531361882121) (lf 138548935098396) (lf 44531361882121) (lf 44531361882121)) (lf 7449600047) (lf 186923151433748) (lf 2056379)) (node (node (lf 10671562903) (lf 131953475846196) (lf 10671562903) (lf 10671562903)) (lf 104465954029718) (lf 68725718556749) (lf 3244301)) (node (node (lf 10551960982613777399822) (lf 138554572243056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1597507) (lf 13208364209916567142438) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 5436465223) (lf 16175194343)) (node (node (lf 1812127763) (lf 11274616867) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 14430134423) (lf 1139548160517701820)) (node (node (lf 153933305790472) (lf 16107044931) (lf 153933305790472) (lf 153933305790472)) (lf 12819341499) (lf 8265136760400524181660) (lf 3277083)) (node (lf 1008894837687255184) (lf 14295801989) (lf 66527500754985) (lf 3342667))) (node (node (node (lf 11342520455) (lf 86871619387416) (lf 11342520455) (lf 11342520455)) (lf 1532079) (lf 1712209) (lf 13577312605488242360368)) (node (node (lf 46731190542357) (lf 15436374118) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328744) (lf 16711868569) (lf 17249050849)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810909) (lf 122610245099679) (lf 3408169)) (node (lf 55528894275589) (lf 127008023109831) (lf 136905372803301) (lf 3244381))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 1712327) (lf 15638241449)) (node (node (lf 10268778629) (lf 10201096216) (lf 10268778629) (lf 10268778629)) (lf 1417261) (lf 62128917192721) (lf 141303419363505)) (node (node (lf 46732801122309) (lf 16107462768) (lf 46732801122309) (lf 46732801122309)) (lf 1532083) (lf 16711852185) (lf 141304224751841)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 14966972575) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 11745435815) (lf 1695949) (lf 62129722662957)) (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 132506252353681) (lf 991319)) (node (node (lf 7822230218758660702340) (lf 136350717116456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163456660) (lf 1810525) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 15772467302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819226783) (lf 1603340847951945764) (lf 3326269))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 5167947789) (lf 130307497500845)) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819226791) (lf 14295916693) (lf 208915598770236)) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (lf 12416524441) (lf 139103053766869) (lf 3178773)) (node (lf 122606218043535) (lf 1728707) (lf 1071984270166999238) (lf 3293509))) (node (node (node (lf 13745036271623) (lf 92368640737296) (lf 13745036271623) (lf 13745036271623)) (lf 385069) (lf 7449862223) (lf 132507191861423)) (node (node (lf 14161207443) (lf 1335363) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 122609976533143) (lf 17248936127)) (node (node (lf 6789122479188201341064) (lf 16913031292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 53332690001999) (lf 3359007)) (node (lf 1368227) (lf 125908377182341) (lf 13282196222757368004648) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 1712325) (lf 16712016041)) (node (node (lf 11342651529) (lf 123155503644696) (lf 11342651529) (lf 11342651529)) (lf 7315267629) (lf 16174948559) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 16912769148) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 2039961) (lf 3162371)) (node (node (lf 51131384569877) (lf 15033262176) (lf 51131384569877) (lf 51131384569877)) (lf 851282596235411612) (lf 193520556818524) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 1794255) (lf 68726792429613)) (node (node (lf 96217938927759) (lf 123155772080156) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488437388) (lf 14698602707) (lf 25233924200)) (node (node (lf 17044108140551) (lf 116560312827956) (lf 17044108140551) (lf 17044108140551)) (lf 12416508055) (lf 68725718605909) (lf 3408135)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 4228358193) (lf 130307766132901) (lf 3326271))) (node (node (node (lf 79187223900077411688054791) (lf 3539321) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 101716168335525) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 990909030104334484) (lf 141304224768221)) (node (node (lf 14429708439) (lf 15301640259) (lf 14429708439) (lf 14429708439)) (lf 136901614280873) (lf 139103322218701) (lf 3293463)) (node (lf 88521357631641) (lf 55531042021381) (lf 1071983720075411622) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 123154966773776) (lf 22541666230281) (lf 22541666230281)) (lf 876603) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 15944596496403) (lf 14362001443) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 16711868629) (lf 140754267521246)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 15101321435) (lf 3309861)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 128108608659625) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 1908873) (lf 909419)) (node (node (lf 86321394720901) (lf 15771828248) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 15101206733) (lf 2056419)) (node (node (lf 86321931657349) (lf 116559507521576) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136010772) (lf 6241869851) (lf 3252619)) (node (node (lf 10478164998020038606868) (lf 138553498501216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1135011022027194524) (lf 9445746397716005126304) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 15771861020) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719375) (lf 1744981) (lf 16980599003)) (node (node (lf 47830836371463) (lf 126455917625396) (lf 47830836371463) (lf 47830836371463)) (lf 104465954128038) (lf 68725987057741) (lf 3326217)) (node (node (lf 10551816850382935736334) (lf 16912449643) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 175926021685296) (lf 1062975421309026468) (lf 3440961))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (lf 101716168335497) (lf 15906480269) (lf 62129856700463)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 1540282755446259734) (lf 1153060609606910172)) (node (node (lf 1261021641035644936) (lf 1925187) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 121510330736797) (lf 3473689)) (node (lf 88521223381137) (lf 15369609413) (lf 57731273498665) (lf 3244363))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (lf 1532077) (lf 14966972559) (lf 13577312605488510992464)) (node (node (lf 46732801122323) (lf 15301640227) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833297) (lf 15101255833) (lf 137454927200446)) (node (node (lf 87421711769747) (lf 136353669906516) (lf 87421711769747) (lf 87421711769747)) (lf 4094009373) (lf 123710025097375) (lf 3260711)) (node (lf 29140078338053) (lf 15503909063) (lf 16712016103) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 745549) (lf 2056427)) (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 132505178579089) (lf 1859763)) (node (node (lf 117108525670533) (lf 126455112319016) (lf 117108525670533) (lf 117108525670533)) (lf 846777897163571364) (lf 14832853147) (lf 3326211)) (node (node (lf 103914654638235) (lf 131956697071716) (lf 103914654638235) (lf 103914654638235)) (lf 1432179320012783646) (lf 59930430971973) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3228023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128485) (lf 7315529805) (lf 139104396091565)) (node (node (lf 44533509398541) (lf 10940039198) (lf 44533509398541) (lf 44533509398541)) (lf 11879702695) (lf 186922681532436) (lf 16846119099)) (node (node (lf 10268893319) (lf 136351522422836) (lf 10268893319) (lf 10268893319)) (lf 104465551376534) (lf 68725718556701) (lf 3326221)) (node (node (lf 10551960982613777367054) (lf 138555109113976) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 565315) (lf 131407277777063) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 6376005711) (lf 132507192058063)) (node (node (lf 1234000593027235859) (lf 11275624488) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 3288702993) (lf 14967038151) (lf 1153060608667254972)) (node (node (lf 153933305774088) (lf 16107724912) (lf 153933305774088) (lf 153933305774088)) (lf 12685107355) (lf 9298167940976811278492) (lf 3293467)) (node (lf 1335331) (lf 15369543813) (lf 66528037642341) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 10200834072) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 62128917192783) (lf 13577312604388730732592)) (node (node (lf 29138736029701) (lf 1925155) (lf 29138736029701) (lf 29138736029701)) (lf 1080961229026328720) (lf 1843413) (lf 17249018097)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 95509714816837451367415836) (lf 14967070879) (lf 3424553)) (node (lf 88253503491431971867082756) (lf 127008023044231) (lf 16175145189) (lf 3277149))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (lf 125905692598437) (lf 1908935) (lf 16712081641)) (node (node (lf 11342520453) (lf 13087473688) (lf 11342520453) (lf 11342520453)) (lf 3288703013) (lf 12396644407632502292496) (lf 141303419347177)) (node (node (lf 83417800140907063963435012) (lf 16643981347) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466515) (lf 2040033) (lf 141304224686305)) (node (node (lf 51131384569883) (lf 138552827412566) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 1679555) (lf 68727060930637)) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 14430150867) (lf 843863)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 12819308723) (lf 53332555817045) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1564847) (lf 1603338648727093284) (lf 3162431))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 7315628109) (lf 139104127393965)) (node (node (lf 97316511015053) (lf 116558836432926) (lf 97316511015053) (lf 97316511015053)) (lf 11745419407) (lf 117112149942421) (lf 208915598639164)) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (lf 16711622825) (lf 121510733455517) (lf 3277077)) (node (lf 8191210140627843104918) (lf 1859779) (lf 1071984270166999206) (lf 3342661))) (node (node (node (lf 22541666164743) (lf 98965710602256) (lf 22541666164743) (lf 22541666164743)) (lf 483373) (lf 6375989263) (lf 16040911055)) (node (node (lf 14161240211) (lf 1597603) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 999917328870719638) (lf 17248805055)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 53332690001951) (lf 3522847)) (node (lf 1466531) (lf 8412670172895966150788) (lf 132506789404901) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 1908933) (lf 9150666052579048063144)) (node (node (lf 9887797112474236461060) (lf 125354526933016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4094009381) (lf 14027448465) (lf 9445818464107209818288)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 169328817643556) (lf 1117015867253227672) (lf 3187075)) (node (node (lf 51131384569869) (lf 15772418144) (lf 51131384569869) (lf 51131384569869)) (lf 1135011022429913260) (lf 193520556818512) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 11745419399) (lf 1925327) (lf 110016382146554406048989228)) (node (node (lf 113810124972175) (lf 125354795368476) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 14430134419) (lf 17249018041)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 12819259559) (lf 53332555767885) (lf 3178761)) (node (node (lf 34636696870935) (lf 16108052592) (lf 34636696870935) (lf 34636696870935)) (lf 175926021685296) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 128104447402149) (lf 15906480325) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 126454441230366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 1761367) (lf 141304224768189)) (node (node (lf 14429642887) (lf 15302418532) (lf 14429642887) (lf 14429642887)) (lf 136901614280857) (lf 123709890863261) (lf 3375385)) (node (lf 88521357631633) (lf 11953868503918561476612) (lf 1908841) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 125353990062096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318609442) (lf 16040714439) (lf 1974385)) (node (node (lf 29138736029715) (lf 14362632278) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849681) (lf 14430150809) (lf 140754267521214)) (node (node (lf 10404369013426501156891) (lf 14227955796) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094074925) (lf 123710025195679) (lf 3326245)) (node (lf 55528357437477) (lf 14430101703) (lf 136905372803303) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 1044949476048404616) (lf 1941739)) (node (node (lf 95117487743109) (lf 131951596797976) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 16174948557) (lf 2056403)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 6376087579) (lf 3260675)) (node (node (lf 10478164998020038557708) (lf 126459138850916) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1564735) (lf 15504023779) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 1679437) (lf 132507057823949)) (node (node (lf 927837191354310790) (lf 131951865233436) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 51132995510293) (lf 16980598971)) (node (node (lf 10256777031044682629126) (lf 12080472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 104465954128022) (lf 53332555702301) (lf 3178765)) (node (node (lf 10551960965571011592206) (lf 16913358972) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 21475344432) (lf 1062977070777794724) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 101716168319113) (lf 8707854109071898083468) (lf 13503521126143666798638)) (node (node (lf 1543675923) (lf 136350046027806) (lf 1543675923) (lf 1543675923)) (lf 3288719377) (lf 14967038163) (lf 1153060609606910140)) (node (node (lf 153933305790484) (lf 1597547) (lf 153933305790484) (lf 153933305790484)) (lf 4094124059) (lf 139103053717661) (lf 3490073)) (node (lf 123705863938193) (lf 13758931077) (lf 66528037642343) (lf 3260747))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 16040714383) (lf 13577312605488510992432)) (node (node (lf 15944596496389) (lf 15302156388) (lf 15944596496389) (lf 15944596496389)) (lf 132503030800529) (lf 2040023) (lf 17249050873)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 8389107757) (lf 15101321375) (lf 3309863)) (node (lf 55528894341157) (lf 14430036103) (lf 136904835915945) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 745551) (lf 1941613)) (node (node (lf 95118293049477) (lf 10469269532) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 16175079633) (lf 1728691)) (node (node (lf 117110136348821) (lf 11275165736) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 14967070931) (lf 3350935)) (node (node (lf 121506840682651) (lf 136354743648356) (lf 121506840682651) (lf 121506840682651)) (lf 12819325087) (lf 57731139018789) (lf 3178813))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 57727649128457) (lf 5436448781) (lf 132507057627309)) (node (node (lf 44533509398537) (lf 92369580261406) (lf 44533509398537) (lf 44533509398537)) (lf 12819243183) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 118207768879239) (lf 138550545711156) (lf 118207768879239) (lf 118207768879239)) (lf 12416622761) (lf 105181121517887267174711324) (lf 3457297)) (node (lf 88521357615255) (lf 581699) (lf 128108608413863) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 7449747535) (lf 132507192058031)) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (lf 7583703085) (lf 14967038103) (lf 17249034479)) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (lf 16845873339) (lf 1826911) (lf 3326235)) (node (lf 303139) (lf 125908377247941) (lf 62129454227497) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 10939990040) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 53331750412305) (lf 132507192107241)) (node (node (lf 46730922074117) (lf 1335403) (lf 46730922074117) (lf 46730922074117)) (lf 1482931) (lf 16711950549) (lf 17249018081)) (node (node (lf 981871590655615122) (lf 14362173526) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 14967038159) (lf 3457321)) (node (lf 88255274378863047984037892) (lf 8486466157489704943750) (lf 132506789388457) (lf 3293533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 1630345) (lf 136905372803241)) (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 12396716465226540220432) (lf 9445818464107210014928)) (node (node (lf 83418980840616371454885892) (lf 16644333688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550824083) (lf 1843353) (lf 141303956250849)) (node (node (lf 33537050976269) (lf 125359358771296) (lf 33537050976269) (lf 33537050976269)) (lf 139100905971869) (lf 1843297) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (lf 11342766215) (lf 1794253) (lf 68727060930605)) (node (node (lf 87420906365063) (lf 116558702215196) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 14698586323) (lf 205616728293462)) (node (node (lf 17044108140563) (lf 12080144436) (lf 17044108140563) (lf 17044108140563)) (lf 12819308711) (lf 68725987057755) (lf 3358983)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1564831) (lf 13134568226422339960868) (lf 3211583))) (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 6493974569610265067656) (lf 117658348077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 14832804037) (lf 1711436585126035516)) (node (node (lf 10671546503) (lf 15033172035) (lf 10671546503) (lf 10671546503)) (lf 16711622809) (lf 139103053766813) (lf 3227927)) (node (lf 8191210140627843072142) (lf 1613893) (lf 1044962122311188646) (lf 3162439))) (node (node (node (lf 13745036271621) (lf 116557896908816) (lf 13745036271621) (lf 13745036271621)) (lf 876589) (lf 14966989007) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 14227767331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91882494582086001678942224) (lf 15101255893) (lf 16846282943)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 4094124061) (lf 53332689936415) (lf 3178789)) (node (lf 1859747) (lf 1630279) (lf 136904835916005) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 1613961) (lf 1925227)) (node (node (lf 9887797121270329483268) (lf 126454038577176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 117108525670547) (lf 11274838056) (lf 117108525670547) (lf 117108525670547)) (lf 169328817643540) (lf 1794139) (lf 3219847)) (node (node (lf 10478020865789331144716) (lf 131956428636256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1135011022429913244) (lf 193520556802128) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (lf 15503581351) (lf 1794243) (lf 110016824881924623630434348)) (node (node (lf 113811198713999) (lf 126454307012636) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 14698569875) (lf 140754200363192)) (node (node (lf 47830433718279) (lf 123157382692916) (lf 47830433718279) (lf 47830433718279)) (lf 12013854871) (lf 68725987057749) (lf 3211529)) (node (node (lf 52231030431771) (lf 16643981419) (lf 52231030431771) (lf 52231030431771)) (lf 175926021685296) (lf 1062977070778040484) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 101716705222823) (lf 15906611405) (lf 62129856897103)) (node (node (lf 7674638256168252850312) (lf 10604077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 52232641372183) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 15435874371) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424494424216) (lf 139103322218653) (lf 3408153)) (node (lf 123705863954589) (lf 11953940561512599404548) (lf 62129454243941) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 126453501706256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433773) (lf 13893165199) (lf 62129722695761)) (node (node (lf 46730922074131) (lf 15033172003) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 1843415) (lf 140754267390142)) (node (node (lf 10404369013426366930962) (lf 15772319828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094074909) (lf 15101321431) (lf 3211559)) (node (lf 55528894308389) (lf 15503843527) (lf 16175145191) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 647245) (lf 1958123)) (node (node (lf 112709673787525) (lf 136349643374616) (lf 112709673787525) (lf 112709673787525)) (lf 11879686309) (lf 14027432081) (lf 2056371)) (node (node (lf 99516071190661) (lf 123156577386536) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447589) (lf 14967087323) (lf 3293443)) (node (node (lf 88521223397525) (lf 15301697636) (lf 88521223397525) (lf 88521223397525)) (lf 4228341791) (lf 8634112179769926238370) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 5436448837) (lf 132507057823917)) (node (node (lf 26939175837705) (lf 136349911810076) (lf 26939175837705) (lf 26939175837705)) (lf 4228243471) (lf 186923151433796) (lf 2056411)) (node (node (lf 10268893331) (lf 15772057652) (lf 10268893331) (lf 10268893331)) (lf 101167016493206) (lf 68725987057693) (lf 3195149)) (node (node (lf 10551960982613777399830) (lf 136355548954736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 21475328048) (lf 1892455) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (lf 6789194545579406164104) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 138549069316126) (lf 1812111379) (lf 1812111379)) (lf 7583703087) (lf 14430134471) (lf 1153060609606779068)) (node (node (lf 1261021641035644936) (lf 1925315) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228341787) (lf 139103053652125) (lf 3522841)) (node (lf 1008894837821505688) (lf 15369674949) (lf 62129454243881) (lf 3293515))) (node (node (node (lf 10268778631) (lf 85772107743256) (lf 10268778631) (lf 10268778631)) (lf 1433763) (lf 8781650092566125265038) (lf 13577312605488510795824)) (node (node (lf 29139004497941) (lf 15435874339) (lf 29139004497941) (lf 29139004497941)) (lf 797232803100295312) (lf 1761433) (lf 17249050865)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 8389107741) (lf 14967070935) (lf 3326247)) (node (lf 55528357404677) (lf 15503777927) (lf 15638257833) (lf 3539287)))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (lf 56627600613383) (lf 876623) (lf 68727060930661)) (node (node (lf 112710479093893) (lf 10940022812) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 15101206673) (lf 137454121795762)) (node (node (lf 117110136283269) (lf 15771959336) (lf 117110136283269) (lf 117110136283269)) (lf 828761849185206420) (lf 14698569883) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564859) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (lf 10920688686960707141640) (lf 6241755205) (lf 139104127590605)) (node (node (lf 10035389073414974177288) (lf 98966650126366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11879702671) (lf 1531274456545656852) (lf 68726792364093)) (node (node (lf 14429659287) (lf 14227767363) (lf 14429659287) (lf 14429659287)) (lf 12416622745) (lf 139103322218715) (lf 3522833)) (node (lf 122606352326811) (lf 1614019) (lf 127008828350631) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 5436465167) (lf 16175194319)) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (lf 3288670225) (lf 122609976631447) (lf 17249034431)) (node (node (lf 10268893333) (lf 16644595832) (lf 10268893333) (lf 10268893333)) (lf 16845889723) (lf 53332690034775) (lf 3490077)) (node (lf 319523) (lf 117111747289221) (lf 66527500738601) (lf 3244369))) (node (node (node (lf 9731907717) (lf 92369177608216) (lf 9731907717) (lf 9731907717)) (lf 1925307) (lf 62128917192781) (lf 141303419363565)) (node (node (lf 46732801155093) (lf 1925283) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 2040021) (lf 17248952545)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 122609976598687) (lf 3506473)) (node (lf 88255274414894044026257412) (lf 1630405) (lf 16712016101) (lf 3162463))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc36c8555116d 0x137c2c249bd86c6 0x137e34e851d0676 0x1d444dfc8451011) (w 0x8341c183229383 0xbf419a49c38232 0x1c8442b86c0938b 0x27262fb8414938f)) (q (w 0x134a4e5c8551025 0x27363a687290fe6 0x134a4e7c56502b2 0x3fc18749d18aca) (w 0x275642f87f293a7 0x201c4ebc85510a5 0x162c4edc6c113b3 0x277e314853313bb))) (q (q (w 0x27860328069000d 0x17124f1c2cb0165 0x2a406549e58d36 0x10ca4f3c4330146) (w 0x1b4a2b6c5730ada 0x95418e45738d62 0x4340cf49e98642 0x3dc18749eb82e6)) (q (w 0xc0c0bf49ed86de 0x4b44e849ef860a 0x1dce415877293a3 0x24aa4f8c6f50ae5) (w 0x25ca4f9c93b09fe 0x221a4fac50b0a02 0x27d44fbc89709fe 0x27ee283899093f3)))) (q (q (q (w 0x141444549fd8a16 0x1ec24ffc9fd112e 0x213c3e84a0190aa 0x281635886d69407) (w 0x248a503c85f1009 0x1b5a1a6c349069a 0x282637c86b1070a 0x1e52505c3a90501)) (q (w 0x175433c4a0d908a 0x28461fa805e941f 0xcd2509c3a70671 0x21543f44a15874e) (w 0x1fca50cc807142f 0x8a42e34a07940e 0x171a50ec3f31437 0x203c4064a1f87e6))) (q (q (w 0x1634510c7b7101b 0x289650087929447 0x1c7c513c7930621 0x28ae42287ea9453) (w 0x1b52516c855100d 0x26641404a2f8d62 0x28c60f082010412 0x261a519c6f91409)) (q (w 0x283418a4a358ba2 0x8041404a378f66 0x28ee285893a9473 0x28f6291861d0db1) (w 0x1d2a51fc6330db5 0x1c8c3af474b8e32 0x1e2c40187d68ebf 0xa02520c26d0842))))) (q (q (q (q (w 0x291630b8a438cc2 0xc72523c227066d 0x8041914a498602 0x148c1b186d69497) (w 0x1e320c7c191031e 0xce23c6c26d0e3a 0xe1c36b4a4d844e 0xe9431d8280949f)) (q (w 0xe541da4a51873e 0x1d1e41e874694a7 0x29562c68a210769 0x295e19f83431219) (w 0x1e4a52cc2970501 0x257c00d4a5b90aa 0x18e436d495f920e 0x203c3cc4a5d8aae))) (q (q (w 0xc44530c7ef14bf 0x260a532c4bb14c7 0x163a533c4f70a16 0x176c4464a699432) (w 0xc1400d4a6b912a 0x29be11485c894db 0xce2538c3870639 0xe7c1404a738446)) (q (w 0x1c7c3f484ba94eb 0x29e630f888c94ef 0x12fa53dca25076d 0x203c3f74a7d94d2) (w 0x2a0637a86ae94ff 0x210a541c61d0db5 0x2a1e3d98a85908a 0xcda40dc85f1035)))) (q (q (q (w 0x1acc2904a898d3a 0x2a363c5826c9517 0x97a547c5491465 0x293a548c5f70456) (w 0xa5c17d4a4f8a9e 0xfdc53683369527 0xe945494a6d8452 0x2a4e19c825f04ba)) (q (w 0x5e42904a958452 0x230c00d4179895e 0x14dc0ca48c39176 0x78c0f28336952f) (w 0x29c617e8a709533 0xc3c506ca0d10ad 0x14dc1bc8a9b8d8a 0x211442b4a9d81ee))) (q (q (w 0x2a8650686c4953f 0xb84551ca7b0629 0x14dc3624aa583de 0x2aa6512830e954f) (w 0x2a861b88aa10619 0x2aae1a383411101 0xec4556ca0110a5 0x2ac642a8778955f)) (q (w 0x177418682410f26 0xc32559c1ef05c2 0xb7c4334ab5941a 0x1dec42287b2956f) (w 0x2aee55483b69573 0x1a7a55ec3d70b61 0x1bd444c46bb8d76 0x10845018828957f)))))) (q (q (q (q (q (w 0x2b0e35886ea9583 0x1e1c562c83d0e21 0x16b453c4ac7800e 0x16c4151864894f3) (w 0xa8c1304ac98b5a 0xa02565c649053a 0x21143bd4acd870a 0x904568c831159f)) (q (w 0x2b361bf8acc95a7 0x2b143e94ad5863a 0x27ba562c421000e 0xcd40e381c9039a) (w 0x2b5e30e86c293df 0xc1434f86df0669 0x1c7c42986c495b3 0x163c4ec86c495b7))) (q (q (w 0x28e651c831e95bb 0xc3256fc3e31591 0x214c3614ae186e2 0x20f43e94ae38e3e) (w 0x2b9e17e831e95cb 0x1482574ca19096d 0x16b2575c1770a8e 0x1ad434f4aed8c7e)) (q (w 0xd8c18e4307860e 0xe041c4828095df 0x1c6e38e871a8703 0x1a7a38ec30101cd) (w 0x1fa425b4af18d6e 0xa7c1404af38e3e 0x271418f831d073a 0x43400d4af585fa)))) (q (q (q (w 0xbf418e811915ef 0xddc4408aab10ee 0x1a7a57cc36306e2 0x187453c4afb8606) (w 0x12dc1e386c114f3 0x1f9e29787e710a2 0x214c38f88070b15 0x2be457ec6c510a3)) (q (w 0xeca57fc52f0782 0x177433a86570572 0x1c3c3de8829079e 0x10843e787d10e1a) (w 0xb8435b8433086a 0x2be41d3887f0de6 0x224c0f185b70452 0xa453c88831122))) (q (q (w 0x1fac25b84b9078e 0x1c7c39087b1105e 0x1741e0885310ae 0xfbc2df85c10b7a) (w 0x221c44c852f112a 0x21e42af856309fe 0x1c3e1f988890aca 0x1c3c36083ff14f1)) (q (w 0x78c44c852f15fe 0x22542df85bd00ba 0x2922387c4ff110e 0x4345384829821a) (w 0x29e60f782409493 0xc0c1404aff8bba 0x2c0e08c8a709603 0x1c3e37d86f50e1d))))) (q (q (q (q (w 0x2c164408aab1389 0x7a4583c5b11119 0xf1c582830d15fe 0x1de43ca87eb096e) (w 0x214c42b871f0e42 0x2be443f86c505c2 0x1fcc26981250452 0x22643f386e50e52)) (q (w 0x86c0f183c10dea 0x15742df85bd00ba 0x22541f988890e1e 0xf9c27f88870df6) (w 0x1b942978abe8dcb 0x1a7a372c4ff110e 0x40425c470f8d66 0x28b43c947298a62))) (q (q (w 0x1fce4ec858e8fcf 0xc340f481ef160d 0xffc42b87210f2a 0x2aac43f83710d8a) (w 0x221c29785bf0452 0x1b942de86af09fe 0x162c51083b08f2b 0x1abc19386ec93b3)) (q (w 0x1e5444c4a2d8d62 0x17042de86e5145a 0x1e561b889d28dcb 0x1e5250cca190b15) (w 0x2aae3f787230f32 0x2afe07f852f0972 0x1e6457cc371061d 0x3fc25c87ef0e46)))) (q (q (q (w 0x1f9e3f3830e960b 0xec2557caaf0d89 0x24c2512c30f144a 0x187430f85ad06e2) (w 0x2144583c6c10d8a 0x18f434348518a5e 0x2c2e1b88afc9613 0x100c4288b091272)) (q (w 0x1ae4219828107fe 0x1574235861b0d6e 0xc9c1a086f10dda 0x214629781e30782) (w 0x2c26347829d0d0d 0x2c364e88a070b15 0x16f411788510d5d 0x2592428c5bf0b82))) (q (q (w 0x16b44b44b0f89fe 0x1dec3618aff0c3a 0x1ecc38f872110a6 0xb841b883b70f62) (w 0x8a41a0891313e6 0x1aa435784ff07fe 0x2c462de85bf0436 0x192a589c2e10769)) (q (w 0x25c258ac6871612 0x2c5e27f84030d1e 0x13fc201868712e1 0x1ae41408b17053a) (w 0x1aba58bc6ed0c36 0x78c1178b17064e 0x214458885c10b7a 0x2c4635c828090a3))))))) (q (q (q (q (q (q (w 0xedc58bcaad0d85 0x4b44e74b1986e2 0x2c6e5848280939f 0x2c623abc7250ead) (w 0x163258ec2e10c3e 0x3e44514b1f8906 0x2c8e51588569643 0x2c9642d8a7f0971)) (q (w 0x1c440034b278d8a 0xdc454d4b298e26 0x2cb655f86e49657 0x187430f85ad12f1) (w 0x2ac655887e8965f 0x712598c61d0d81 0x2cbc4c04b3382ea 0x2cd60358158965f))) (q (q (w 0x12da35dc4ab0d75 0x4940aa4b378a5e 0x2cee22086c09673 0xcd259ec2cf0769) (w 0x2cfe0f1822f1602 0xc6a5a0c0e9097d 0x26fc3bd4b4385fa 0x1e0639287808ef7)) (q (w 0xc424dfc2250501 0x5d41404b4581fe 0x2d26392879a968f 0x2d0a563cac704d9) (w 0xd045734b4b841e 0x2d3e582890c969b 0x2d4638f87e90971 0x1e1c1364b53900e)))) (q (q (q (w 0x2d561ca86f28f0f 0x1b024e3c9c70fd5 0x2d5e2978b25964a 0x1f4c2104b598c3e) (w 0xe0c1be828096b7 0x2d7e55686c896bb 0x186c34b835d1471 0x20ce41a88329473)) (q (w 0x163c33d8b619016 0xe542ae86f296c7 0x1bd437d89b896cb 0x15ec0bb852096cf) (w 0x12b41834b698d6e 0x1e4c42a874e860f 0x2db61708afe96d7 0x1ee433d87251071))) (q (q (w 0x2dbe01a831c8e4b 0x289e1da8a01144d 0x16925b8c29f0639 0x2c82409c71f1026) (w 0x2641554b2181fe 0x2dd61a08b4296e7 0x16ba5bbc3411389 0xf1c25d4b798c82)) (q (w 0x285c3a74b7b8b62 0x1c34385800696fb 0x2e060b981c496ff 0x56c5c1cb510e9d) (w 0x2d7445c8531170b 0x8bc5a68b7501d2 0x2e1e4da86e503c6 0x1fa438f87b1076d))))) (q (q (q (q (w 0x14c45c5c4b91713 0x3a41b18b5d1172 0x8e41178b4d16ea 0x7a44da81e3124a) (w 0x2e3e29884b8971b 0x7a45c382291719 0xc745ae88b8970f 0x2e364da80e901f2)) (q (w 0x2dd418e803515ed 0x2bde17e834116ba 0x6c07080dd15b1 0x2b665ba831d006a) (w 0xd0435782fd0b7e 0xf040f1805d0b7a 0x17743bc82409723 0x1fa45b3871f05c2))) (q (q (w 0x38c34f4b938972 0xd641ae8b77172b 0x84c107801b0502 0x2e445c9899f0b62) (w 0x2e3457b88b90a62 0xbf449286af07fe 0xf04114822f0682 0x16f402e821b03c6)) (q (w 0x2e1c4da86e50b7e 0x1df641a877c970f 0x1ae458d4b8d8ea6 0x2d9c4dc86ed0942) (w 0x1c343de83cf16da 0x14b443a80070e16 0x19403580690252 0x56c0aa84b90976)))) (q (q (q (w 0x1c8c3a787790fde 0x2d143c987990e3e 0x3fc4b08909136a 0x7bc2d8899e8e17) (w 0xe9c385470d83d2 0x86c0f189d111ae 0x249411785c10b7a 0x1fd2385c3e70452)) (q (w 0x2494386870b1452 0x24f407f83ff0452 0x1b942df85bd170e 0x162a385c3f3130a) (w 0x494269470d8a62 0x1fbe5a48b448e47 0x2b6258dc66f0b1d 0x2dda56cc2fd0682))) (q (q (w 0x5541d88125072a 0x1fa438f874f0f62 0x15945864b878972 0xe7c4688280961b) (w 0xbf41a08b77142a 0x2c4630d8b109723 0x1bcc071851d0961 0x2e441988b110d3e)) (q (w 0x2e1c0748b4d053e 0x78c17e8ad906c6 0x2b6c3d8451d8966 0xf1c5834b87876e) (w 0x214e3f48853096e 0x14bc2c588070e3e 0x187c1e989309723 0x12a583c6c1160e)))))) (q (q (q (q (q (w 0x3f400389e1025e 0x1c843f584b901de 0xed415b8b0710ae 0x214c38f872b0f62) (w 0x1c64388878b04da 0x10843e987d70e26 0x1bcc35b8433086a 0x2e442ae85630abe)) (q (w 0xfbc5c3837506d2 0x22fc48682e1074e 0x24d446e89371272 0x8a4117851d124e) (w 0x17410d83c10df6 0x2c342df85c10b7a 0x55228ec3e70a5e 0x2d12388c4b916fa))) (q (q (w 0x15ec379471383ba 0x2afc28e47198d6e 0x1bec5978b248a3b 0x15742c547218a5e) (w 0x16f41ff87208e57 0x1c2c428851d0b7e 0x2bda390c6e507e6 0x22a43c5c1e3045e)) (q (w 0x2cb4496872101f2 0x1741e0851d12fe 0x1c2c42883f30dca 0x1b960bb84328a3b) (w 0x1ecc385c8450ea1 0xed43a8c1550e43 0x1fae18183608fa7 0x1472429cb510f61)))) (q (q (q (w 0x1ac437649e18dea 0x14c450c872895ef 0x1fa650087e89433 0x1abc2e0832715ed) (w 0x14762de851d13c2 0x1bd42e085bd1459 0x1c7c3c9830e93c3 0x78c17e8ad48e3f)) (q (w 0x28061f185b08f27 0x2e1a516c72102b1 0x25c256ac3770a6e 0x2b541708b078df6) (w 0x147427f897510a2 0x8a44894ad593c2 0x2b5628e84ff15aa 0x25bc56a878b114d))) (q (q (w 0x13fc28e83c100ba 0x2bc62578af095ab 0xf041f783d30866 0xc1428e896f0b7e) (w 0x16b42d780390036 0xf0430e861f12d2 0x27844ba805d03c6 0x2c3628e85bd0b7e)) (q (w 0x2c62596c3710d85 0x8a4597c91305c2 0x2b5449589e112ea 0x1bca56acb0d0a3a) (w 0x3ec0ad4b0d874e 0x214456a8b0696a3 0x14764f0851d12ea 0x1472428c1730345))))) (q (q (q (q (w 0x297c187451d89fe 0x297e0aa89e18eaa 0x2b562698a070b19 0x332583c0ed02a9) (w 0x201c2c64b9185e6 0x12a4182869e9727 0x2e660b980e6972f 0x12a41828b9b821e)) (q (w 0x2e7e1d086f2973b 0x14725d0c799061d 0x1c04347451d8a16 0x2e9637a8ac29747) (w 0x29a62988a690e51 0x2a6e1bc81011535 0x1b025d3c0e90971 0x14bc5854ba98c3e))) (q (q (w 0x14bc2b28b0a9757 0x108450188009617 0xd6c1c64a038ad2 0x1ae41cf86f286b7) (w 0x2e7e35c8b9e871b 0xeda059c2c50165 0x1aa44fa4bad85be 0x2ebe1b88ab293eb)) (q (w 0xe4a5d8c29f0721 0x12ea1c7c38f04e6 0x190c2d643939556 0x264c4c78baf130e) (w 0x14145848917125e 0x11ac219840307fe 0x1bc430d86b71622 0xc9c1a08af70dda)))) (q (q (q (w 0x78c10d8229045e 0x17042df85bd0782 0x2aae2de86af0a3a 0x1aba1c9c0ff0725) (w 0x11bc3724bb38682 0xf042b681c7038a 0x16c422685ae8adb 0x2ed656882448dcb)) (q (w 0x10cc32183d30b59 0xe3437982810d6e 0x16fc2de83c103c6 0x2aac37e898d0b82) (w 0xe3611783ef0a3a 0x16b432186ad167d 0x23242bd843307a6 0x16f41e08977025a))) (q (q (w 0x142c445898d0b7e 0x2ebc4c3838d07de 0x263c37a8993125e 0x2aac37e821b0df6) (w 0xe3426d81250a3a 0x264c4978baf130e 0x86c37d898f0dea 0xe3628e8aab0dfa)) (q (w 0x1a7c09684d712ed 0xe9c19684d79192 0x222c2df838d0dbe 0x147455586fd0a16) (w 0x285436f84d6865b 0xcb41a082fd16ee 0x142c44585bf024a 0xcb628e8aab0dfa)))))))) (q (q (q (q (q (q (q (w 0x3fc1c6c4ff12cd 0x1d441db44d78a3a 0x264c1b884d70b7b 0x1bec4c782e10dea) (w 0x2aac37e850b1116 0x259a26bc32d0a3a 0xd8c2de84ff01f2 0x24bc3c58ad91156)) (q (w 0x1741e081e309ae 0x263c170898d0b7e 0x1bf4285888b0df6 0xcb6196851d1556) (w 0x245a26bc377076d 0x2a6a196c32d0452 0x271c25b45bf8a76 0x2aac37e832c8ea3))) (q (q (w 0x187c361432d8a3a 0x211440a85a08f17 0x2a6e36189c790ae 0x1e6e3dd879b0621) (w 0x1a22555c53b164d 0x2d256cc68f0892 0x4c0a74b27858a 0x14ec25c4b3f802e)) (q (w 0x33a5dcc0f9176f 0x16542e34bbb8156 0x53a5dfc5e7177b 0x6a25e0c00b0012) (w 0x199c1404bc38132 0x2a7e54f8814978b 0x2dbe17e8b6f16e9 0x1bba5e3c14512bd)))) (q (q (q (w 0x2e0c0a94bc98aea 0x1efe42787be9797 0x3e45554bcd8fba 0xbfc10b831a979f) (w 0x4644af4bd184e6 0x16c02e833697a7 0x2f5e0f4832297ab 0x20c25ecc5950b89)) (q (w 0xb0c1194831908a 0x2a2634e8a89066a 0x1b1a5edc3790625 0x211440a4b239646) (w 0x1b1c54f85a2902b 0x26b2422c62b03da 0x5a40c94bdd8c0a 0x2f86302897097bf))) (q (q (w 0x205a363ca9f0d8d 0xd645d84817906a 0xb3254fc31f063a 0x8bc1994bb18156) (w 0x2f960ba836097c7 0x2f9e016802f0645 0x29625f4c6330da9 0x1a4c3764a59857a)) (q (w 0x2fb634d831a97d7 0x1a3a5f7c69b063d 0x1a5f8c5fb093a 0x177c4cd471b8e36) (w 0x8c419b4bf38bc2 0x2fde05581c697eb 0x29d25fcc0a7019d 0x9e41c84a75874a))))) (q (q (q (q (w 0x2ff6109831e97f7 0x1bb45ffc2c70665 0xcda600c6b1074a 0x300e17e89c50586) (w 0xc7a602c6b50502 0x20c44214b7196e2 0x210e1b18bd69063 0xeca5ebc64d0de5)) (q (w 0x187c58b47e98fd2 0x1ee63dd87b8962f 0xe8c19c82c5038d 0x302653a89c4980f) (w 0x11da605c29705f1 0x30045664c0d815a 0x38434f4c0f85fa 0x4400481209823))) (q (q (w 0x305602c83329827 0x170a60bc3c70075 0x6b40c94c198b2a 0x1d963dd87649837) (w 0x2c4260eca870769 0x307e37886ef0cc2 0x30864d48377115d 0xf3c2108ae50f81)) (q (w 0xbf409c8a1495cb 0x2e7c5058c1e9847 0xe843774a0b8cb2 0x85a5cfcb110502) (w 0x278a612c0330542 0x15459349e388ea 0x2ce02a80b2964f 0xff2612c1e11849)))) (q (q (q (w 0x185c33543fd8782 0x165e1e285968cd7 0xf92258c3c30961 0x78c11943e5877e) (w 0x191e30a86468467 0x192a324c6150c91 0x78410b464b8c2a 0x8560f08214842f)) (q (w 0x308a10cc1e10431 0x78452c4c23867e 0x18c6308863094b3 0x18b2317c6110c5d) (w 0x77c110462d8c22 0xf3e1dd83ce8443 0xfaa1f4c3bd07d1 0x7740fd43eb877a))) (q (q (w 0x1956309865483f7 0x195a1e6c3bb0799 0x7740fe46578c26 0x7fe0ee81fe83fb) (w 0x2dba548c0791521 0x18545654b6f8682 0x15b60e7856c9597 0x29b213ec27d17a1)) (q (w 0x300c57a4a6d8782 0x279e00a89e695eb 0x1a38bc717000d 0x1c9c02540078e2a) (w 0x36e3a080da8097 0x9b238ac78304d9 0x1e2413647278f0a 0xa563c7829484db)))))) (q (q (q (q (q (w 0x10823a0c7cf0841 0x1f5421047838fa2 0x1e263eb84208f0b 0x1a9a210c7d90841) (w 0x217c3b146a79076 0x12e42f804a8ec7 0xa5206dc85501b5 0x20d439e429590aa)) (q (w 0x1d5640787548e7b 0x1cfa3b0c7bb0ec1 0x21343d2473f8f76 0x1e9642687c68f1f) (w 0x209a3ddc84d0ffd 0x213438a47c7909a 0x1d0642687408e2b 0x208239bc84f0e6d))) (q (q (w 0x213c39347cf909e 0x1e0e42787828e4f 0x1dc23b4c83d0ed1 0x20f43e04771907a) (w 0x1f2641e87c88f83 0x1a9a3e8c83d1039 0x20ac3f046a7907a 0x1e41580068fab)) (q (w 0x1e12136c82b04d9 0x200c39847859056 0x1d6e401875a8e63 0x1f2a3e1c8030f85) (w 0x200c3f147cb9006 0x1f6640187fc8faf 0x1e2238bc8030e2d 0x1eb43d547899006)))) (q (q (q (w 0x1db63d6876c8f57 0x1dda3aec7ad0eb9 0x1eb439947778f5a 0x1e8e3d687a28e67) (w 0x6a39dc7ad0e75 0x10a400d47ad92ae 0xf0e1e1801a8853 0x6a1dfc3bf0035)) (q (w 0x255400d47e191c2 0xee61dc801a8fc7 0x6a1e0c3c10035 0x109400d43c5878a) (w 0x10be217801a884b 0x6a3fec9110035 0x250400d47ff929a 0x203e4b1801a9007))) (q (q (w 0x6a40ec95b0035 0x254400d4821928a 0x20ae442801a904f 0x6a41ac9490035) (w 0x229400d483b9252 0x6600c84328037 0x10ca41ec8e50865 0x54219400f801e)) (q (w 0x10ce47f883c802b 0x165a3d6c8ff0f59 0x76c3f0459783ce 0x1f8e47e87e28fc3) (w 0xf121dcc8e30771 0x236c3fe43c583ce 0x1ffe47a87fe8ffb 0x203a401c8e91005))))) (q (q (q (q (w 0x240c40e480f9216 0x20864768820903b 0x20aa413c8f9104d 0x23c441a482b90fa) (w 0x20ee46f883a906b 0x279a00dc89f0035 0x7bc188483d8012 0x1b2430e85b2909b)) (q (w 0x21560f7830c909f 0x217e1b783711171 0x257a442ca5b10a9 0x26c400780150032) (w 0x23864e585a2914b 0x238e09d813712bd 0x1b5a472ca9f0665 0x244632388ff854e))) (q (q (w 0x2a4412e82970431 0xc7210cc22b0bee 0x1a5c35c8b710722 0x24a653a83348723) (w 0x29024a0ca870761 0x1694308828b0882 0x196434449458b46 0x2536103831e9293)) (q (w 0x176c498495185fa 0x176c4dc49559272 0x176c4b84957933e 0x176c4d2495b92d2) (w 0xddc45149638ba2 0x244436949e786e2 0xccc1cf8a589223 0x17c44f2825f04ba)))) (q (q (q (w 0x2792543c2290cb2 0x1682548c6590be2 0x8a42e24bd1878e 0x1654614c659184f) (w 0x2b4433d4c2b8bfa 0xb8c0358483048e 0x1e5c40b85a2985b 0x30c653d830c985f)) (q (w 0xc6a619c3c70995 0x9f417f8c35806a 0x30de3de83cc84fb 0x2c5e1708b17076d) (w 0x30e629880f90971 0x14c453ec0f914f9 0x30f63f884b89877 0x188461fc47f16c5))) (q (q (w 0x14c407c8b8a9883 0xd8c1c388a905c2 0x2e2c58b89849717 0x187c5924b8b86c6) (w 0x311635886ee9887 0x9f617f827d0639 0x311e23d847f0841 0x19ca624c10d1005)) (q (w 0x3d40ad4c4b8c42 0x163c51e867a989b 0x313e2b0858a947b 0x1e9c1bd839b0a52) (w 0x1c543938c470f3a 0x168a628c3530f1a 0x3144629c62303da 0xdc22583e498ab))))))) (q (q (q (q (q (q (w 0xcec1f985bb082a 0x25ac19086d90de6 0x18430e85810296 0x19d446286a103d2) (w 0xae41cc8241048a 0x11e46298c51056a 0xed451e83b7072a 0xc2417e86b105c2)) (q (w 0x24fc47389690d7a 0x212c3c087b912da 0x212440688411396 0x256c35588471066) (w 0x315e4b289730cda 0xeda62cc2ff17c9 0x31761b18c5b85c2 0x1aac42587b918ae))) (q (q (w 0x315e336897312b6 0x317e30886130ce9 0x31860ef81dd0481 0x5cc18086b306c1) (w 0x2ac4af88a50502 0x26c04c80a7015a 0x241c06880cf0126 0x12ac5754c639362)) (q (w 0x20e2575c6b30af2 0x50c0734c658eae 0x4340b98301095a 0x1fc039895e81cf) (w 0x1ffa0a1c47918c6 0x50a631c09301ce 0x1c3a4414381ce 0x3bc0238749826a)))) (q (q (q (w 0x56c0ac824501fa 0x319e3c08c610eae 0x31a63c488230c61 0x3f4077812b0e35) (w 0x1d5c0ad815918ce 0x1aac3be884698d7 0x31be4828c6d98c2 0x26bc62f88310d55)) (q (w 0x17842ee899c9063 0x31ce29284b698e3 0x311263ac2210481 0x14946274c778b02) (w 0x31ee093815498f3 0x31fe38d8c7d81de 0x162a640c44f0c8d 0x320e2918b5396a6))) (q (q (w 0x11c4642c5771149 0x882643caf7188a 0x1dd415a8c898d42 0x3bc2cf87170482) (w 0x1b6429184b9096e 0x212c3c086750c3a 0x211c4198841142e 0x31541db4c8b8d56)) (q (w 0x1a40328c8b0572 0x1ee435e830918ce 0x28f442089cb1096 0x211c4198849101a) (w 0x2ca262ac6b10d56 0x31ac034806518fa 0x1d5c63c8b5b188e 0xc82646c47f08f6))))) (q (q (q (q (w 0x1ffc1408119041a 0x71c0ba80a70156 0x52c0e680e7038a 0x21b4456858105fa) (w 0x315447a89991196 0x285c4258c39191a 0x203451e84831082 0x1aac42388331092)) (q (w 0xc8262ac3950d62 0xbf4647c0e903d2 0x252c25d85a51923 0x31541da4c938776) (w 0x285c4e58c930f72 0x3156355884b1082 0x15743c185250b15 0xae41cd86f30f4e))) (q (q (w 0xe9c64583530c9a 0x25e446383b5076e 0x319c034806518aa 0x11ec23f8c93191a) (w 0x20c463786b1147a 0x272c50b884b0f72 0x20cc424880d1082 0x31c462b86ab108e)) (q (w 0x193431186749063 0x29c5e9832098ab 0x39c0a181c71816 0x120c439866d039a) (w 0x52c379833b058e 0x50e35882fd0b02 0x311c40c8c530f19 0x1e7a5e9cc79191a)))) (q (q (q (w 0x314c645c37b04da 0x201c3dc89cb076e 0xe645e98c959022 0x22dc0a188d5072e) (w 0x1af411a83091872 0x260c4ae89af120a 0x29c0e34bd3872a 0x46408681cd12be)) (q (w 0x21cc2988321116e 0x904035858f03d2 0x20dc3c08c67101a 0x193410d86791072) (w 0x16040a586f30676 0xbf44c1895d0356 0x194077871a906f 0x1d5c635815500d2))) (q (q (w 0x163441c84210362 0x30e464a8a3d18f2 0xe641cb86b10d7a 0x167c0958c7498d7) (w 0xdec07c8c3b02aa 0x1c5432787710f3a 0x314c33d86790f0e 0x1e044e58833076e)) (q (w 0x201c40587b90eae 0x30ee2b3858d1022 0x31aa620c52d1881 0x23541cb83991876) (w 0xc241ca8bd3106e 0x25744d789050d7a 0x91a41bcc410d62 0x2b3c385815b191e)))))) (q (q (q (q (q (w 0x31e463f8c4697a7 0x23541d381429877 0x2f4c03480651876 0x203451e8c39116e) (w 0x1ed43db870b1066 0x8d441b83b50f66 0x260c4ae89af120a 0x105241bc6b105fa)) (q (w 0x112c33583f30b76 0x13925e9c66d0846 0x12ac3358c3b87e6 0x1b645e985590856) (w 0x1bcc19d86750c3a 0x50c03082ad0572 0x319c62885810296 0x11e46468c5311aa))) (q (q (w 0xed41db8a3d072a 0x1ee440b8833100e 0x20dc3f887ed142e 0x26744c182fd0d62) (w 0x20c448289af12ba 0x8d4184858718ae 0x50e35e8c710cda 0xf323f6c0070e89)) (q (w 0x20c62d085a303e2 0x322a41bc4e90285 0x132436c4bd38522 0x19d40f4861d0642) (w 0x132615a82b90482 0x315e148828d0b45 0x1ac451e84c918a2 0x25e417e83b5076e)))) (q (q (q (w 0x318462f88371286 0x1e044e5880d1066 0x210442488470f72 0x31c418486ab1096) (w 0x1b5a264c1430d7a 0x28bc6438837889e 0x15e44524c518d62 0x13a44c145798afe)) (q (w 0x50e0a184c90aff 0x132642587b9076d 0xd8c6388c6b8d56 0x13a44b94c758286) (w 0x285c643cc3918ff 0x260c45b83b70f62 0x50c1b1838718ea 0x24c03f80d08287))) (q (q (w 0x2fe60398bf898eb 0x34264ac47f0b1d 0x1fc0078497012e 0x139425684ab0786) (w 0x2b416282330b82 0xcec0e386f3014e 0x325e0a58581074e 0x3266032812b02b1)) (q (w 0x326e0ee85a311e5 0x16820a1c2e10285 0xeec4a589610c3e 0x327e297858e993b) (w 0xaaa650c61f11c1 0x4640d4820d089e 0x1ffc6318281001e 0x2b4055817702ea))))) (q (q (q (q (w 0x23d40e381c5014e 0x1632631c0e71332 0x311c210867908c6 0x83401d4ca398be) (w 0xa0407483c70126 0x5d425c84b7101e 0x71c0e280a70156 0x39c0a581cd00c2)) (q (w 0x323443a88d718ce 0x162c2c7855d0906 0x26d4485878118c2 0x1e8c629837a994b) (w 0xc2465285251946 0x317c61c88b91882 0xedc1da839506a6 0x203450b87b9133e))) (q (q (w 0x21044e58c9d1092 0x1aac42388331096 0x314e4eb8ba89883 0x3a460b4ca58a5e) (w 0x12e425b8c0b0ffe 0x71c06282bf014e 0x52c0e6806118c6 0x32344658c6701ce)) (q (w 0x162c2ae866d046a 0x30e4456848310da 0xd8c2c7878118c2 0x1ee41da8395076e) (w 0x285c620852f194a 0x272c64e8849101a 0x20cc62f884b1082 0x328a062c6ab108e)))) (q (q (q (w 0xae43c686c10a4e 0x19d41b4837508fe 0x187c1db83b50cf6 0x317c062897512d2) (w 0x1e043dc82e118c2 0x212440689d71096 0x272c64e88471066 0x31c40a186ab1082)) (q (w 0x302e35089a8818b 0x1a41e64c1787e6 0x20c2620c2470b4e 0x149c3a08c8d8f7a) (w 0x19ec23d847f0d82 0x21044eb89cb0c3e 0x1aac423883318be 0x31627480c49947))) (q (q (w 0x26141708ca51945 0x272c64e80c512f2 0x50c63886ab1082 0x31d45fc895e818b) (w 0x328e5d489ba993b 0x1c241da83950de1 0x19d42c5864d0aba 0x216c3dc8833101a)) (q (w 0x161c651885d10b2 0x328e4dd861f0cda 0x328a5e3c14d178d 0x50c062899d18e2) (w 0x14bc63f4ca385c2 0x260c4dd8ca3194b 0x12da062c143018a 0x11c5bf41438776))))))))) (q (q (q (q (q (q (q (q (w 0x167c0ac824303be 0x12dc03580fd01de 0x208c3eb84870972 0x10ec22d862f103e) (w 0xa2c0a1858f0b16 0x285c42587810eae 0x1aac424880d1082 0x329e0958ac49947)) (q (w 0x8e419080e902b5 0x9a44a282fd03d2 0x1d5c3ee878304d6 0x9ae42089cb1096) (w 0x9ac654c2df090d 0x32ae17e832084d7 0x1940ac80470485 0x32a2656c7810eae))) (q (q (w 0x7a4656871b0fca 0x12e407480ef1956 0x285c0a1884b070e 0xf2c1e489cb1936) (w 0x116c4208ca315e6 0x2034062858f0b16 0x652654c6ab1092 0x99c458808f01f2)) (q (w 0x121c3ee87370f06 0x50c3b0826b06c6 0x212c16f8841142e 0x1cde1d38c4484d7) (w 0x22d444d8caf8dee 0x32a41358c791872 0x163c2c5855d08b6 0x326c50b8849101a)))) (q (q (q (w 0x2bcc1e583c91396 0x1aac42080c51946 0x139434a8c9684d7 0x305c17e814b039a) (w 0x1f743c18c7911ae 0x22e416f8875090e 0x162c2ae845b1872 0x242c4d989b50b1e)) (q (w 0x8d457983c904d6 0x212440682cf018a 0x1aac4208a170286 0x1d0440f862e84d7) (w 0x32a603482429947 0xa2c651c6111945 0x32ce01485a69963 0x32d624387410fb5))) (q (q (w 0x121c3ee87bf1061 0x18be145862e996f 0xa41e6871b0f89 0x18bc65b4cb98776) (w 0x32ee24387dd0f9e 0x8bc46283a31761 0x25bc4b582810cba 0x13a4433897111d2)) (q (w 0x10dc21d85a09763 0x1aac42089cb1976 0x2b0a65dc45b05be 0x32bc4b84cbd8dee) (w 0xa40ad4cbf89d2 0x9ac0628cba9983 0x2124406858b0b1e 0x1bdc622426b8d56))))) (q (q (q (q (w 0x26ac65788ce9977 0x168a661c55d1406 0xd8c6558cc583d2 0x330e66181b10762) (w 0x78c30b82c71599 0x332635886f2998f 0x332e0a68145101d 0x1b02653cca71405)) (q (w 0xa1c3644ccd8c22 0x2bca668c62b199f 0x1f5c2434cd38792 0x1b141b48cd5951a) (w 0x1b1266bc45b199a 0x335c2c74cd986d2 0x19642f7868a99af 0xfa432a85b911ee))) (q (q (w 0x121c3ed87a50f8e 0x144808c9b0c3a 0xb3c1688cd703be 0x334441f881b1396) (w 0x163c22d847913ae 0x21046698849101a 0x1b02002c2df0d56 0x333466a43e98c52)) (q (w 0x20342c783e908b6 0x21044eb8cd91092 0x2f3424345b98d56 0x7742d283cd0cab) (w 0x334416885b90006 0x20342c783e908b6 0x21044e589d71092 0x1fb408340038d56)))) (q (q (q (w 0x1416f80028f4b 0x32aa001c26b018a 0xc2c5426b83d2 0xe3558849101a) (w 0x1f1e03480fd02b5 0x3302025c04b0e99 0x35438d47db80d2 0x8e40f8815b02b2)) (q (w 0x206e3ab884a8fdb 0x1ac41d385810ddd 0x33062c088d6979b 0x1a3a668c4370799) (w 0x7c46594cd58cb2 0x2dfc3f68ca89967 0x121a3f6c81f104a 0x328a654c41d0836))) (q (q (w 0x25142d18265088a 0x10fc22285a6928b 0x3bc075853c9947 0x1e1459487fb19af) (w 0x12d42d04cdb96b6 0x1b5a418c83119bb 0x32c266fc3210d2e 0x1e344124445888a)) (q (w 0x15a2658c6110c5e 0x41c09587430f76 0x105c29685350f4a 0x329a670c0d50a22) (w 0x35428884451966 0x32ce25a8cb8994f 0xace15882b30375 0x1bc240dc81b0d55)))))) (q (q (q (q (q (w 0x26e44d48cc10cb2 0x1f043fc853c9973 0x12d465983cd01d6 0x32ce27489748ff3) (w 0x329c2228cc31365 0x14440ac815b01d2 0xe1c37b88b4888b 0x12843454ca78642)) (q (w 0x21d44d486590bde 0xe145d84cc39372 0x330c65383210a62 0xb3c30e8cb106a2) (w 0xfcc2e14ca785fa 0x338e32c85ef1963 0x32cc37b8cbf11a5 0x329e0748ca719ba))) (q (q (w 0x22bc44f88b31415 0xe1c1c288b51136 0xe9c46b489f99be 0x2ec265cccb91417) (w 0x227c1c2837f0a62 0x1a846538cb919be 0x3142ae84450ace 0xb7c0018523059e)) (q (w 0x272c3dc82d905a2 0x56c07481e91082 0x1aac42587570472 0x1f3c3178830888b) (w 0x1efe24387dd0f7e 0x1bcc418c58111a5 0xbf419d8cc70dee 0xd8c36683b1072a)))) (q (q (q (w 0x129426546cd9956 0xcec6638af6913f 0x331e1b183b1072a 0x1a8465c82fd19be) (w 0xb7c3df4cdd824a 0x8e40ad88411396 0x337e355884b0eae 0x1a843668cc1194d)) (q (w 0x6e2366c0e9024a 0x1e1c1cb83b106aa 0x33721aacc991652 0x107c22f83550d9a) (w 0x314222858d19be 0xb4416f80030a46 0x272c3b287b905b2 0x7a4424880d1082))) (q (q (w 0x56c06a80e903e2 0x212c3ab823902b2 0x33842c644458d56 0x5640ad84450872) (w 0xc184823903e2 0x2124406884b0eae 0x14444a244458d56 0x1b343df858c8d9b)) (q (w 0x272c6518849101a 0x212c3ab81551082 0x1f6466b47bf8d56 0x169c31788230fda) (w 0x8dc3df841d0ff2 0x1d5c0ac815500d2 0x328c4258cad0f02 0x8de35588411396))))) (q (q (q (q (w 0x1f743e7862f0b45 0x1b342c68ca3090e 0x325c0e688b4883b 0x234c4388cbf0a62) (w 0x1bdc35889ad1206 0x168a317c2fd059e 0xb3c3178cc30c3a 0xe541b183b08c5f)) (q (w 0x32e43588c450dae 0x15742b386a10c5e 0x272c42587b90a46 0x1d22366c6ab1082) (w 0x1bdc41847bf86aa 0x1b5a317c62f1982 0x18bc65c86b1198e 0x1a843df812705fa))) (q (q (w 0x107c366858d08be 0xb642918235083a 0x20343b287570f72 0x272c4258cad1092) (w 0x8dc09286ab1082 0x169211bc2df05a2 0x111411b841d8fb6 0x212c3ab8003018a)) (q (w 0x8de35588411396 0x1b4a222c6f718ed 0x1bdc317c6b10c3a 0x24244808c9b0d9b) (w 0x256436685a08f7f 0x1efc11b83bb12c2 0x31435588411396 0x168a11bc0030a46)))) (q (q (q (w 0x13a449f46cd8c22 0x129408e8c328f7f 0x239c44e85a50f9f 0x121c2c647db83ba) (w 0x8bc5ae47ed8ad2 0x20c61c18bb08ff3 0x32aa438c4e9114d 0x23124a2c8711062)) (q (w 0xd444a24bb189d2 0x14cc3f6841f0e2a 0x14bc29b87db0a4e 0x1f543dd81e90a46) (w 0x1d0c3a2812b0d42 0x3a406a81070f4a 0xb7c168815902b6 0xc24142823903e2))) (q (q (w 0x20344258757059e 0x1efc42089cb0fb6 0x14bc29b86ab1092 0x3543d241078a46) (w 0x1d1622f858c883f 0x1d24210856706aa 0x73443347ed8e36 0x30940d4889f118a)) (q (w 0x20c64388831128a 0x227e11884e912d5 0x20c4619c039077d 0xcec44f81e3128a) (w 0x464401483185fa 0xcec44f8831023a 0xd441b483b1072a 0x169a418c2fd10e2))))))) (q (q (q (q (q (q (w 0xe6c1e683b10d7e 0x1c9c38a87a70f7a 0x1a8441843cd8d9a 0x1fb40698127079a) (w 0x149c29980c5046a 0x20343b287570f72 0x14dc3ed88490f7e 0x272c36685230a5e)) (q (w 0x1aac4258cad1082 0x272c3ab841d024a 0x1076355884b1082 0xf345d8814b1061) (w 0x14bc29b87db0a66 0xe5c1d843cd8a46 0x117c0da483186d2 0x29042b3858d10e3))) (q (q (w 0x1a841e649459062 0x1e9406980d7128a 0x10740ac815500d2 0x14cc06282350612) (w 0x1d943ab87b90a4e 0x1f6c42487bf101a 0x1b34291852f0a6e 0x212c65688411396)) (q (w 0xb7c16882d90d56 0xc11b8107059e 0x13a44b44003818a 0x8de001852f020f) (w 0x31d406780a70ffd 0x56c4658061039a 0xf3606980ef024e 0x1946568c8f02b5)))) (q (q (q (w 0x12841e6441d8eae 0x252c47989970fda 0x159c1aa43cd8f8e 0x32c0e680a51196) (w 0xc842508c2501a2 0x1840748cdb01de 0x10741e6815902aa 0x1d5c3b2880d0f8e)) (q (w 0x21b442588490f72 0xb7c16882d90d56 0x23cc4cb82cf046a 0xe1c292852d1296) (w 0xbf44cf8531115a 0x266c11b84e912d2 0x12e2052c0c50006 0x7fc656423781de))) (q (q (w 0x2a343c387170ed2 0x311452886d486ab 0xec435886f706c6 0x15744cc88f50362) (w 0xe1c07c88ac879b 0x1d24032841d02b6 0xd5466c899f079a 0x23cc4cb8309046e)) (q (w 0x1d5c3e387b91296 0x10dc25b43cd85fa 0x3bc59487df090e 0xf340ac815500ca) (w 0xb7c4cd894b11e6 0x1f1c22d82d905a2 0x162c2c781070eae 0x212450b89d7101a))))) (q (q (q (q (w 0x41e355884b1082 0x3c00c80150ffd 0x1f6e1458cce879b 0x31400180a5020d) (w 0x272c38a8c8c8007 0x1e0463080a59082 0x1ee41db83b506a6 0x30ea083c6ab1096)) (q (w 0x196438447ed8d2a 0x1bca4a2c6ef0de6 0x227c11987ed0cb2 0x1fb62c082fd0676) (w 0x1a843f684e912e1 0x41c15683991762 0xed41ca8235024a 0x41e355884b0f72))) (q (q (w 0x902052c0a50d55 0x294135c2b504d6 0x1d5c083815501d2 0xd4c1b1878118c2) (w 0x1ee41db8375076a 0x1682052c6ab1096 0x2944b688b10f9e 0x148c29985370d7e)) (q (w 0x1ee41db88411396 0x3222052c6ab1096 0x1dcc0f68241195a 0x31843d387a90e4e) (w 0xedc1a9839b0f02 0x1aac42587b9076a 0x8843bb87c4820f 0x1a412347739882)))) (q (q (q (w 0x3ac63d477783e2 0x2a343ce871706f6 0x1a843b947cf8e2a 0x7b414882411946) (w 0x1d5c0838c990f9e 0xd4c63088411396 0x1ddc3dc83b7076a 0x41e355884b0f02)) (q (w 0x16323b9c4e912d9 0x16323e7c5111952 0x14f420b84390ad2 0x1eec3ea87d90f9e) (w 0xdec3ce879f0f42 0x1ac437b818e882f 0x160465f418f9966 0x6140c747a191a6))) (q (q (w 0x63465987a10316 0xad4122806b082e 0x1e0418482630732 0xd4c424880d0ec2) (w 0x212c3dc83b7076a 0x1efc08341858d56 0xc240528773030a 0x7b414885a2814b)) (q (w 0x318442089cb1916 0x1aac425878106a6 0xe6a083c5310a5e 0x1e3c5bf8155024e) (w 0xbf43ce84b5083a 0x1844133837b0b42 0x272c3ab8309020e 0xd4c1b18c611082)))))) (q (q (q (q (q (w 0x1aac42587810eee 0x1052083c5310a5e 0x26a460b84a10bde 0x20720c2c9b910ea) (w 0x269445a82310232 0x1ac465586d70dee 0x4941e3833b030a 0x34c07781550976)) (q (w 0x1ac0f48b7f05fa 0x1a843ce806100ca 0xad41bd8c670482 0x324c08382630732) (w 0x285c3ab85230612 0xd8c63088411396 0xedc1da8353072a 0x212c3c087770f72))) (q (q (w 0x294298852f0d56 0x552052c0c50006 0x1df412241078eaa 0x2e3412341858ea6) (w 0x19642e4418f82b6 0x56c648824684cf 0x10764098778882f 0x1e3e252811d0995)) (q (w 0x31aa3d0c1e11865 0x1e0420b47bf86c6 0x7a42d344178eae 0x3bc59487de8f9f) (w 0x19403584b9090e 0x10dc57947d98286 0x1f643df84169027 0x116c40987570f8e)))) (q (q (q (w 0x285c406858f0b16 0x31bc42588411092 0x1b023dfc0c50d56 0x1f6412384b70b3e) (w 0x231244fc45b0f8e 0x1fb627489710fda 0x4940aa80e91955 0x1a8412081e90fda)) (q (w 0xe5439382ad056a 0xed466c836306ea 0x1d5c3dc823518d6 0x3334425878118c2) (w 0xc355884113ae 0x275c1f484870fba 0x163c2c5845b1082 0x2943558849101a))) (q (q (w 0xddc63547ed818a 0x1fb603587ec9163 0x16e4528c3990769 0x1ac3f68cb70c56) (w 0x1e0463087b9018a 0x162c22d80031096 0x2124406858f07d2 0x1aac42089cb13ae)) (q (w 0x1d1c09a47ed814a 0xed466c82b50f0e 0x11c6668c610f72 0x56c06a8781048a) (w 0x212c023c75702b2 0x1d1e355884113ae 0x7b43a381b10769 0x1d5c3dc8159048e))))) (q (q (q (q (w 0x20342c5884b0f02 0x1fb43a3c6ab1092 0x19523f6c0a50006 0x2f4a32accd1086e) (w 0x90436685a7056a 0x1e0463088411396 0x15a2366c3531096 0x1e7c3dd87d51952)) (q (w 0x1b340f6837b0f3a 0x1f92366c35308b6 0x10f404784870e76 0x1c20c84868f3f) (w 0x14540b887590faa 0x5543cf819101b2 0x16940f48cab01d2 0x1ac32a86cd06e6))) (q (q (w 0xd8c1a9841700ca 0x1ee41848c6b076a 0x21044e587610eae 0x212c3c0877718c2) (w 0x20342c7858b08b6 0x16920c8c6ab1092 0x3a432a8cab03d2 0x6c420b815500d6)) (q (w 0x1ee463583b506c6 0x1e043bb88411396 0x1aac425875708b6 0x163c00180c50322) (w 0x1aac424880d0b16 0x2b0a0c8c7ed014a 0x18ec51744178cbe 0xc3df4419870a)))) (q (q (q (w 0xd52052c191014a 0x1d5c3e38c7d0732 0x31d40a487fe8323 0x5260e680e718c6) (w 0x2c4460f86830de5 0x21b40a482f305da 0x644465804700d6 0x162c45684790aba)) (q (w 0x14bc45883750b1e 0x23cc4cb88f50612 0x21044eb83631296 0xd4c1ca8849101a) (w 0x1aac42587b9076a 0x1bdc502414998d6 0x13a40a489688323 0xd8c0c8899f0293))) (q (q (w 0x641e0435598d6 0x52465d899e8cab 0xd54291858b0aba 0x212440680c51336) (w 0x212c3dc83b5072a 0xe05280030d56 0x2b12052c43b0d81 0x1f1c63c8c9918fa)) (q (w 0x1e24411862c8293 0x26431d82aa86ab 0x326463e8ac68d9b 0x1ee43ab88310f8e) (w 0x29023ddc2d905a2 0x31e466c80a508b6 0x204442e858f0b16 0x14bc16c82d10f76)))))))) (q (q (q (q (q (q (q (w 0x1bcc19884e48f77 0x1eec46585810fab 0x1bdc3498699133e 0x99c32c868f0b86) (w 0xb3c4a588f3132e 0x2fcc16f886d0942 0x26541f984e912d2 0x1fb62ef85cd0bb2)) (q (w 0x31f41cc8375158d 0xedc41887c71932 0x20443dc8757076a 0x2b32436c52f0b16) (w 0x1bdc0c88af70586 0x1604465886d133e 0x1a4c34c87d50aba 0x23d413386590b86))) (q (q (w 0x252c47989971332 0x173427489690fda 0x17644ca83f317e6 0x1bb2161c0030bbe) (w 0x267c1da86f7072a 0x232c408886d0f72 0x1f542ae85810b16 0x19642e186930d32)) (q (w 0x252c479899704ce 0x148c3f684e912d2 0xfcc5f985cd0586 0xc2ef85d9132a) (w 0x1a645e884ca8007 0x8e611c85a28587 0x90c0f487f91955 0xb0c2e2821b0472)))) (q (q (q (w 0x17bc32c868b0c3a 0x22a408e88ed12fe 0xb7c43484a1059e 0x1fb6350897a8473) (w 0x272c42587810472 0x8e62ef86ab1082 0x17bc3fcc6590b89 0x1a84120897b0436)) (q (w 0x1afc65582c303d2 0x47411c8c6b06c6 0x212c3c085371152 0x177c35588411396) (w 0xec41ca8af68473 0x1bdc56683630cc2 0x25fc11c89850322 0x1aac42587b911da))) (q (q (w 0x198456642398bbe 0x64437b8ac30587 0xb4416c85b8958b 0x2124406858b05be) (w 0x9aa5d8c5df0d56 0x1ac45485b9023a 0x1d1c458836306ea 0x9ae5d88c6b076a)) (q (w 0x162c2ae8ac5130a 0x23b44bf89810472 0x212c3c087b911d6 0x177c3558849101a) (w 0xb4416c8a8c8473 0x25e406282388b73 0xe1c0c842398006 0x14bc29889851152))))) (q (q (q (q (w 0x1456289848e8f 0x1d1c3df858b0aba 0x23b44bf80c51302 0x177c3558849101a) (w 0xc11c896512f2 0x1ee4475826a8473 0x20342c5884b0f02 0x9ae2ef86ab1092)) (q (w 0x23b44bf8a751889 0x261437b84190dee 0x3144c0826b0e8f 0x8e4291858b0aba) (w 0x177c3558849101a 0x1062135c00312f2 0x143a348b18dee 0x260413589650f7e))) (q (q (w 0x148c2c5855d018a 0x1aac424880d0472 0xe00189790bbe 0x6400780151041) (w 0x2d4065400592fe 0xc65289828473 0x1d1e0e68c9c84d7 0x25cc3dd88d501ce)) (q (w 0x26bc48284a109d2 0xb7c43982cf12ba 0x336455688308f77 0x2b165208a030f7f) (w 0x260c06287bb136d 0x28ac6434bb18006 0xddc4c186c510ae 0x2ec60018bb1116e)))) (q (q (q (w 0x71417982ed168d 0x21cc25081cd193a 0x11c073814b00d6 0x260c4d8890711aa) (w 0xe541ba880713ae 0xedc1bb88b7076a 0x2902023c8110f72 0x11c2b085670732)) (q (w 0x2414274897319a6 0x15744c1895d135e 0x201c4eb8cd9076a 0x20443dc83b706ea) (w 0x2b125e9c58f17a3 0xedc1da83750732 0x280c0a4870b0f66 0x215c66c87268293))) (q (q (w 0x1f642438a2b0fba 0xe6a3ecc06900d6 0x9b41da87a98f52 0x21743be8cd90f6a) (w 0x1f663ec8c67048a 0x32740e282f3168d 0x1f764d88907039a 0x196427286990b85)) (q (w 0x562562c5ef07e6 0x3f407787550e92 0x1ac1228b850efe 0x1f741198873007a) (w 0x52c4ae8905046a 0x2d1e10d898311aa 0xab43ec83751089 0xcec10d8ac5168e)))))) (q (q (q (q (q (w 0x2354073814b074e 0x26bc48281490ac2 0x11e42ae82fd12ba 0x26dc5e88bd308b6) (w 0x5264c184e912e6 0x20043ee82ad0e4d 0x23542b480e70296 0x15744c189af120a)) (q (w 0x2b1a2b4c45b08f2 0x15a464c8c7d0732 0x1f1c1b48375072a 0x1ec43a783b7076a) (w 0x106c2408cd310e6 0x241427489730292 0x2f4c4c1895d135e 0x227c63f4149936e))) (q (q (w 0x275c3858acf07d2 0xedc3d887b3142e 0x24140a488b706ee 0x2ec44db8bd31306) (w 0x52600180c5133a 0x2bf41bb87bb116d 0x3144db89830ad3 0x11a3ddc0030292)) (q (w 0x25cc43688d50b02 0x25744d7890509d2 0x5243dd858b1306 0x9ac00180c5136e) (w 0x5266528568808f 0xcc4135c6930de5 0x19641338ac50b86 0x1eee2ae856987e6)))) (q (q (q (w 0x23540a4886d18fd 0x26bc48285690b02 0x269c2e687bb12ba 0x260c023899d0ba6) (w 0x11e00180c5136e 0x1bdc20c8a750ddd 0xb0c62841498d62 0x1bdc20c8a7515ee)) (q (w 0xb0e4dd89b1120e 0x1eee38587b30761 0x1f662ab85471149 0xb0a3eec7570f8d) (w 0x260c06289b7008e 0x17bc2b440038006 0x10dc4e386c0808f 0x196456c40c58c52))) (q (q (w 0x125445242c38bde 0x1bec5d945698916 0x285c61c48018bda 0x12dc2cd86c0908b) (w 0x2e7a436ca1713ae 0x10646228ac30592 0x227e358869e8833 0xd045a18b6f042d)) (q (w 0x31f43e38b28958f 0x543d04b479932 0x2ec634985c4970b 0x17b437d86590dd6) (w 0x1bac34985c297a3 0x17b45e886590a3a 0xfbc2e44bd18df6 0x16044624bd38cb6))))) (q (q (q (q (w 0x3096510858a982f 0x28ba619c14b1429 0x2e340ac4c398dea 0x311261dc245171b) (w 0x187c33d4c418dea 0x318e23686f298a3 0x2d4a633c52f0b15 0x12042c74c6f8a5e)) (q (w 0x321e29b858a98f7 0xc6a644c61b0dd5 0x3222646c1e503c2 0x27042c64c898c2e) (w 0x171a648c15b191f 0x30b2649c4e50d32 0x14bc5794c9783d2 0x47408f801a9933))) (q (q (w 0xfb41fa8654993b 0x328e1bb8b168cab 0x26b400c80151039 0x32a6623858e994f) (w 0x189c5afcb5f076d 0x2df45db4cad86ea 0x32ce55683b696fb 0x1ec264ec1111939)) (q (w 0x18642cb4845908a 0x32de1b18b168b2f 0xa61acc350639 0x20dc61c4cb989ea) (w 0x330e17e8c32997f 0x15ca58ac65f1629 0x332663c6390aa2 0x1bb2667c2ed0156)))) (q (q (q (w 0x2b1a669c6610752 0x2f8a66bc341181e 0x2d7418e4cdd8746 0x3a46214cdf823a) (w 0x26045c5852f063a 0x2ecc27f86fb12ca 0x25925c5c34105fa 0xc74074811d16b2)) (q (w 0x328c58b88a906c6 0xbf45c586051302 0x32e44bc89850682 0xa8c5ba4b598006) (w 0x1ac46078cd70daa 0x23b45c5c3410dea 0x32e411a800312fe 0xb54528400396b2))) (q (q (w 0x310e0a1893e96b3 0x32e61e787c31045 0x275c1f44cd78c5a 0x338616d83b687d3) (w 0x16323a8c6290ea1 0x88c1994ce58ace 0xfcc114826699cf 0x6c42c54ce98c12)) (q (w 0x19642f785c299d7 0x30a62f88c2899db 0x2024542886d0d55 0x3f425f4cef900e) (w 0xcb42e24cf18796 0x20344244cf38b86 0x33de08a831c99eb 0xff267cc66b0dd9))))))) (q (q (q (q (q (q (w 0x18cc369446b88d6 0x12f653f84bc99f7 0x24824e3c9c70d91 0x8ca67ec9190bb6) (w 0x33fe02e82c70b82 0x19ea680c53116a5 0x120c5b14d038906 0x2d842c74d0585ca)) (q (w 0x1db46234d078cf2 0xf2c0fd858f18f2 0x2dfc3de83ce9a13 0x1fce3f986c88f7b) (w 0x342e18f8b71042d 0x1b62686c09901a1 0x129c2654d0f8c82 0x344e2f686ae9a23))) (q (q (w 0x14762e1851d0b89 0x16ba68ac5650b19 0x17e43574d178b2a 0x16b268dc6fb1a33) (w 0x2ffa68ec5e70b2a 0x8c45df4bff8592 0xbf460a8b76977f 0x34663808d18982b)) (q (w 0x8ca68fc4790d19 0x187c4ed4d2180b2 0x179c2ca851c93b7 0x1bbc5ff8b109a47) (w 0x1a42692ca750de2 0xe0c5a54d27893a 0x34ae08c8bfc9a53 0xeda696c5cf0b45)))) (q (q (q (w 0x12e23edc3750fb6 0x165434f4d2f8a22 0x41e08387989a63 0x552699c52f0285) (w 0x14c425f4d3581ee 0x12f45d04d3781f2 0x34e633086f0897b 0x2aba69dc4a30b25)) (q (w 0xfbc2e14aaf8a76 0x1baa69fc6651a7b 0x15c43784d418cb2 0x4041874d438cbe) (w 0x351e15182149a8b 0x352632f85830de1 0x293a6a5c5550db1 0x165455e4d4d8d62))) (q (q (w 0x1ac437a86d69a9f 0x354e3588cd29aa3 0x21e0e8808702c5 0xed26aac85d0d89) (w 0x1ee440c4d5785be 0x356e5a487949ab3 0x8526aec6330b5d 0x3fc25d4d5f8c86)) (q (w 0xc5c2d74d618776 0x35961b7830e9ac7 0x19226b3c2bd0d19 0x16542d84d698552) (w 0x35b61f985c89ad7 0x1b226b7c2a70c91 0x26c0684d7186e2 0xe1c5f44d738936))))) (q (q (q (q (w 0x1bdc6a94d758d62 0x106637b84189aa7 0x162a6bbc1e90b69 0xbf419b4d798aca) (w 0x16c46a385ac9af7 0x8a412e4d478d32 0x35fe10585b09afb 0x3606351850b12b9)) (q (w 0x1b4a6c1c4f71285 0x361635886330dee 0x1aba6c3c7010d5d 0x362e2f68d898df6) (w 0x360a6c6c8410d55 0x8a419b4d819b02 0x105e2b884169b07 0x8523b8c7710441))) (q (q (w 0xe9c19d42a18542 0x364619e831c9b1f 0x364e19e820915cd 0x36562fb808504b9) (w 0x26526cbc3710761 0x2c526ccc9790d4a 0x2c5637f8423091e 0x5400780191005)) (q (w 0xe8462c4d9b92de 0xa045888b5d18b3 0x8526cec2f305da 0x16b414f80398072) (w 0x28fc36986930b5e 0x286a6cfc7010c66 0x12346064da18b2a 0x5400c882a981b)))) (q (q (q (w 0x1c726d1c893001e 0x5238ec4a90222 0x2bda6d2c4890926 0xd641404da794ea) (w 0x36a636b86d3054e 0x329e4d6800f194d 0x36ae01a802d04ad 0x2dc2553c379154d)) (q (w 0xbbc12d4dad822e 0x2ef26d7c07d0406 0x2fcc2ec89a507e6 0x17ac6d04db18b9a) (w 0xb2c23a866a9b43 0x2b860ee8ae09b67 0x31826dac6fb1201 0x36de17083b51572))) (q (q (w 0x23ba6dcc13f11d5 0x81c46c800309e2 0x5340a287e117fa 0xd0417e8b4d11d6) (w 0x36f61708c609b77 0x36fe29b837715f9 0x134a6e0c2290665 0x3743f04dc387ce)) (q (w 0x88c5668b6f063a 0x76c5bb8c150666 0x37161a082fd11f6 0x4dc3f0811717f9) (w 0x2e2a6e3c2fd0276 0x2b3418d8a750402 0xbf40ed88fb074a 0xd7c6084dc98682)))))) (w 0x8a414087e10b2e 0x23ec0ed8201044e 0x35f85fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,981902380337037398),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(28,887308094182588581),(35,132506655113431),(37,84929621543246900267909127),(67,55616823417926319323906193),(82,1711436584052203597),(89,113260906021007),(98,4612154448320146317389),(109,1878015339741216787),(115,968373436358566035),(131,169876224393236),(161,186923151433795),(164,9335137997464989507746),(188,9224371956933029240979),(194,10367538570177045381128),(199,31433842382078812268691464),(200,139104395952316),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(266,810742502202318980),(267,1026915284316102788),(268,571997213710776280842255786116),(272,1324114368627269638),(281,1035923583082487942),(283,1531274456545304595),(284,4219251282054889266484086431613062),(307,1085495069048881318),(309,130857119236286),(310,14794766160564486242338),(318,8412562077158187901096),(330,126034501461787381667758092),(336,810740302977540228),(345,10551960975468025602070),(353,1153054011261821104),(387,1139534964968611987),(406,136904701436071),(422,833265447134494760),(426,2271899778577775274351287710793772),(429,1135011022027194523),(431,37886872268291288577022059796877049891),(448,9335106447525364908189),(454,136904230830164),(455,138551150149788),(456,9298289517823301746836),(457,562996687229329433),(476,80273342496835),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,8634103167071704154212),(487,1459221259950268420),(498,1026937276964839556),(500,1878069770868981837),(501,1468229558850871302),(510,1035945575865442438),(523,1153060609002840271),(524,76473450475233194047455391),(526,1337626270712234020),(527,1703885830509216145508482672541700),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(535,986377388634980484),(537,119860593524899),(546,1139543211305844895),(565,1035950524204638342),(600,981902380739747986),(606,3394583752918306299924),(612,25300533296),(619,175930249445405),(623,67708074096648892068446366),(654,9187550532977523703905),(692,1117025213370474616),(694,579423947990079194407487381654),(697,140754468831452),(700,9150589481488032718968),(703,136353737015382),(715,15436906723),(732,14905446625006944854050),(734,270242367599198228),(735,68725181423645),(790,13429734148748914294828),(791,140754468700269),(792,13429788191944442740780),(803,1080994217999302828),(804,1135039063399170220),(805,1135037413527748780),(810,70730204196258027511496836),(811,1648378493358686254),(821,1080995317645164718),(851,218261112012886),(861,1017933926738911410),(867,1607853793696514108),(870,626470504595802700874704461969),(882,1044961022799618212),(901,3449113),(902,1585320401457291293),(903,1139534965237235890),(904,414377896640167956),(905,1387155418031349785),(906,14352044302795457003554),(907,14942159955973048942596),(908,130856582103199),(909,15089733908562725355524),(910,959366236768223379),(911,229252201357332),(912,2629913),(913,1540314091997552710),(914,11843318661460032880688),(915,14499618255385133416482),(916,1531277205324603421),(917,193529012559964),(920,3318025),(921,3350793),(923,140754468716703),(925,3350797),(926,3481873),(927,3547409),(928,14352044320389790793794),(930,1585320401457242127),(931,614081130122138649675026276472),(932,212945635287622766310694371332),(933,3318039),(936,4612140932572992086084),(938,3514649),(939,3547417),(941,3318043),(942,3350811),(943,3514653),(944,3547421),(945,3383583),(946,3547423),(948,3252517),(950,3350821),(952,1787985130246430726),(953,14429282388),(955,89464348029139843910148101),(957,2892073),(958,3481897),(960,3547433),(961,14499618272979467206722),(962,14794766178158820032578),(963,14610298719827390726178),(964,14942340130748496445506),(965,1711436585461653564),(966,15089914065743839068194),(967,8117535783463230546077),(969,76473191995613640287117460),(970,1387177410411536409),(973,238047824478228),(975,33852911673054519103692804),(976,108312969494662),(977,3350845),(978,1703885830509216145507382959587332),(980,1801474489457164318),(981,3350847),(982,129202415255684),(988,3547457),(989,18858098748),(990,247610979993596671374374518788),(991,68725651234847),(992,3252549),(993,3318085),(995,1261054627659587589),(996,3252551),(997,3318087),(999,13134824933800324931652),(1000,3252585),(1001,279249566853939220),(1002,75566645376010738036424871),(1003,3318097),(1004,9335169515514481582200),(1005,1711543788650594349),(1006,1950105370647273477),(1008,80273342496803),(1009,80273342496875),(1011,194067829268500),(1012,187470893776944),(1013,1126004373065261210),(1014,126458199482454),(1015,1950105371452669977),(1017,4612172460519632535612),(1020,1085495069049110694),(1022,756685010740740136),(1023,1026900988382969956),(1024,136905372786869),(1025,954843394345042004),(1030,3514721),(1031,1134987379439861884),(1033,1878051627853291597),(1034,3449189),(1035,3481957),(1037,18858582120),(1038,1080944183911415920),(1040,963850593599782998),(1043,1035908187637710950),(1044,846777897163399315),(1045,684627416702812184),(1048,175930249535519),(1049,3481969),(1050,1008886589873487968),(1051,9445872513899875115196),(1053,810728206269186100),(1054,38884340957047103400135936313234882695),(1057,828761847171096613),(1058,1445708812404367385),(1062,1387164214124421140),(1063,940903649198873063455611125820),(1064,66497856775239681491239059),(1065,176477790969876),(1066,1387164214594281513),(1071,138548934582325),(1078,15385147565158326566997),(1080,86441664455166845994090518),(1090,1878056573977665577),(1103,139103389237426),(1106,1117012568181407864),(1112,139104395632813),(1121,711649014467035166),(1136,1878060425221546020),(1137,1116976830361927800),(1138,76169115852790163351765140),(1151,9445872513899875238061),(1160,77380587633869427754893516),(1172,8633904986695585251478),(1184,25300549692),(1186,76171551124778208997392574),(1188,9445818463007429943472),(1190,6789217068525546537093),(1192,828761848581095557),(1194,8855464075059792781364),(1195,9298240002412830990441),(1197,8855464092651978825812),(1199,1116972980930379896),(1201,1080990362527146085),(1246,626473226892776360600414953525),(1247,70730683680981960566825122),(1248,2892057),(1249,828761848849604741),(1250,104465954152598),(1251,37782916828106975731023932),(1252,8523332619641111781512),(1253,3416421),(1254,1265563178176659478),(1255,3579060201952221798408),(1256,12618009843414641926169),(1257,1387155418501259289),(1258,3383639),(1259,3416445),(1260,436900847075967036),(1261,1589839395522650204),(1262,563009333559541852),(1263,563005485268844621),(1264,154485410668564),(1265,131401304367238),(1266,1071984270166614182),(1267,98966516506685),(1268,6936791021115222950025),(1269,56826191963905616159858828),(1270,169328347684889),(1271,549711270910469337107540353166),(1272,139104932954332),(1273,98964100251700),(1274,16711360596),(1275,83570937462808),(1276,8053751832),(1277,136349710483552),(1278,10268639328),(1279,8053850136),(1280,8560320698775009263749),(1281,262472003637517751443241058334),(1282,140754468700348),(1283,2892119),(1284,1139534415548293293),(1285,138551283908638),(1286,3121461),(1287,111225640025578959729721392),(1288,7932847631706153353351),(1289,101166211129494),(1290,101167016435862),(1291,3416405),(1292,436900846606131229),(1293,1044962122311188649),(1294,1044962122311327913),(1295,1044962122311327910),(1296,2892097),(1297,176478126587984),(1298,34088887427092),(1299,279252317176627220),(1300,229251731456020),(1301,3449173),(1302,176473294159880),(1303,140754468831420),(1304,6863004042621361627236),(1305,139103322210492),(1306,8412724170455587283040),(1307,1445688469291827220),(1308,621503028255454755554388623508),(1309,98966315139124),(1310,61151627840759840220177423281523654704),(1311,9445872508951536042172),(1312,2150158270771006118241827568320546),(1313,8892407132494289535138),(1314,1085498914319466658),(1315,828760199313670279),(1316,1139511872942481555),(1317,6936804533563641110676),(1318,855785095612776583),(1319,9445872513899069612189),(1320,175925082054687),(1321,21476401200),(1322,436900846270660656),(1323,101715093651496),(1324,1053947328648847525),(1325,3416373),(1326,9445872508949925167261),(1327,270245116378267668),(1328,2793781),(1329,187470289600532),(1330,382843355278901268),(1331,10268639318),(1332,436895898468261917),(1333,8855464059666629992472),(1334,69822808715641422282408068),(1335,1071984270166769833),(1336,1139511872942481556),(1337,855785096015585430),(1338,128655679652002),(1339,229253879201812),(1340,89464348029142593159110694),(1341,20737130544),(1342,29319845709414273399365657),(1343,3514709),(1344,139104932921528),(1345,1153060607593250925),(1346,3449209),(1347,8892384612846750998664),(1348,69521019982594984262156422),(1349,9335052421375286984858),(1350,14905446625006743552034),(1351,139103322153148),(1352,1085494515803168934),(1353,594281343343683199175385809032),(1354,594281345077744697747761660040),(1355,85838345315539249942134796),(1356,12349366422),(1357,4612172464368527114300),(1358,563003283292266521),(1359,76169374120719644240347284),(1360,68725651185700),(1361,270245117921886228),(1362,4169419057209629024276),(1363,1711436584387518493),(1364,176475643224084),(1365,562996686692261908),(1366,3121473),(1367,562996686826733597),(1368,2793769),(1369,4169419057209629024294),(1370,209460992057380),(1371,954842291477291049),(1372,2629929),(1373,32988905996308),(1374,1044961022799683748),(1375,563003285439946777),(1376,13540387581146570522690),(1377,140754468847838),(1378,1085494518689226902),(1379,9187505472788638302376),(1380,623994323983129723818510745796),(1381,623994324093810174514053849224),(1382,9335106447525834768546),(1383,3449129),(1384,3023145),(1385,13614165527149926465572),(1386,3579091736498750930966),(1387,208923115102268),(1388,9445818464106941358256),(1389,229256563753020),(1390,563003285909930044),(1391,5111761502069798697521240633606277),(1392,169333179719715),(1393,229256563884092),(1394,262473514794756239832709087236),(1395,101167217803412),(1396,194069977014340),(1397,1139531116677685405),(1398,9335097462319832735940),(1399,828761849185075261),(1400,124259512238227),(1401,229254349103172),(1402,70728949664515535502753940),(1403,140754468847806),(1404,169333179719700),(1405,137454121795771),(1406,563003286044246076),(1407,89464680070535919931039782),(1408,1053940730773733538),(1409,1139511872942481541),(1410,563000536660877337),(1411,1261037034399776787),(1412,9445818464106941382829),(1413,4612122915425703338015),(1414,137454927200415),(1415,136903559659604),(1416,138000387637410),(1417,175929444253737),(1418,76171219020335037466550479),(1419,563012082606768169),(1420,68726724927536),(1421,12987016794579848142940),(1422,563012082606710825),(1423,1585329197751713809),(1424,810733700538114069),(1425,1535796199658586172),(1426,563009333223923732),(1427,113260906135695),(1428,14647012050793696116740),(1429,68725651185684),(1430,208915598770229),(1431,64079267108596195745497141),(1432,208923115102300),(1433,67102393593621030745907350),(1434,1261030437330010129),(1435,1531292599292960836),(1436,153941761531924),(1437,1711436584052170821),(1438,21476286526),(1439,963859941059395735),(1440,1531305793096949828),(1441,103366442524836),(1442,1387155418031357977),(1443,983009019136208714960434618393),(1444,3547445),(1445,1031427681110368429),(1446,136901345706132),(1447,54407860551667615931891737),(1448,1261037034399662085),(1449,436900847076155412),(1450,137454927200319),(1451,563009333559468052),(1452,175925014814737),(1453,14610298737421724516418),(1454,8633927506343123763357),(1455,563009333223718960),(1456,3023201),(1457,34156139369260889183748144),(1458,137454926159935),(1459,141303955292272),(1460,990912328638914717),(1461,2531609),(1462,10920981453922841731110),(1463,136901815607429),(1464,828761849185280148),(1465,71333560125763489279221905),(1466,136901815607460),(1467,136901949825174),(1468,9335097462319832473764),(1469,102767254987942251570307092),(1470,1265580220472336404),(1471,14351864145614343290884),(1472,67102393472023290916814995),(1473,154487558414356),(1474,70730204155725630730969234),(1475,68725651243056),(1476,22884614192),(1477,76473745623141671935213730),(1478,163279154626568),(1479,1531277205324406804),(1480,72845455256526777146785932),(1481,228704928907344),(1482,1126024163603177619),(1483,137454121820307),(1484,63475173286816934754680979),(1485,64383048328718116948459667),(1486,959354142341644435),(1487,77379886531457549583270047),(1488,235299515310100),(1489,76473745654672370307825840),(1490,139104932970718),(1491,186926976696405),(1492,1711436585461653596),(1493,563003286044188725),(1494,175925887311889),(1495,4612194980714175078438),(1496,1130534363924848806),(1497,140754200363189),(1498,13614165527149926465544),(1499,1531292598487195668),(1500,1531292598487195673),(1501,62870636662092569238446216),(1502,1044962122512515238),(1503,1121523316177813639),(1504,963857191877664901),(1505,66497856833787026402869393),(1506,8818597636552047034530),(1507,1117010915222388856),(1508,1153058958661370015),(1509,3394583729276255895560),(1510,140754468659359),(1511,562996686692261913),(1512,1121528813870366817),(1513,1085495069048955046),(1514,109413756452999),(1515,137453853196399),(1516,1071984270167023782),(1517,11363757328497979400212),(1518,136904970150000),(1519,85837127803408787481796628),(1520,1121524414547886164),(1521,1040435979876712623),(1522,75564874335441879278280861),(1523,846777897163235461),(1524,9445872513900143747260),(1525,140753462124734),(1526,1022420481855627428),(1527,1022418282630906004),(1528,9445818464106740195504),(1529,1080989263015518249),(1530,1040432680938946695),(1531,67102393539577835217404049),(1532,7674638256169192398983),(1533,1135011021691650204),(1534,8449437547608159715461),(1535,131403989008559),(1536,1153060605177249967),(1537,101167217893526),(1538,626473528607488225424522363030),(1539,8191183127276483240086),(1540,8633904988344852693142),(1541,138553901154425),(1542,8781650092015765151889),(1543,77380587561783793217347746),(1545,954848893111279751),(1546,1121500773169406087),(1547,1004420928631373854),(1548,1071984270167023814),(1549,703177749932507118923143110676),(1550,25300549680),(1551,9445818455308029493410),(1552,1135033560404377661),(1553,12148007065),(1554,176478126587996),(1555,1071984270166999209),(1556,132506655146153),(1557,132506655170729),(1558,279807093712985176152765308945),(1559,1391671665465532452),(1560,32988905996324),(1561,118209849475231),(1562,846777897163571333),(1563,1747442840008957956),(1564,139104932954300),(1565,31433842382079911780335624),(1566,237500686311444),(1567,34156139369260889183723568),(1568,139104932839614),(1569,186931204554819),(1570,140754468716734),(1571,123314603042287727034376258),(1572,64079746868077093224218708),(1573,111225344864159682825683021),(1574,1261023840260128773),(1575,1585320401323122719),(1576,111225787599528250737033264),(1577,1878069771674361948),(1578,111229993457177056514539565),(1579,1603338648727035949),(1580,9224218816401206665373),(1581,175929444237353),(1582,175934544945193),(1583,1657386792460812336),(1584,1333122667527872547),(1585,1126021966526472382),(1586,3023129),(1587,1585335794821480533),(1588,2515288693821595319438654726225964),(1589,66527433293872),(1590,544992732738035747),(1591,563003286044188692),(1592,1117018059497611305),(1593,1531277205727518788),(1594,7674638256169058181253),(1595,1153060607257723039),(1596,1585320401255964703),(1597,1585320401323008017),(1598,1261054626988498963),(1599,136353871233108),(1600,1080994217999442092),(1601,995348850271756308),(1602,9150589481488167305336),(1603,1585335794821480477),(1604,17181794526),(1605,2515281252579394438835855339831324),(1606,103366442524835),(1607,154487894032464),(1608,3579091732646768836616),(1609,70126220933327874010955926),(1610,1585329197751697485),(1611,408554369103544751602471739409),(1612,1878069770600489028),(1613,1603406818918072355),(1614,959366236432547868),(1615,1585335794821406800),(1616,15385147569556574478372),(1617,563012082606612509),(1618,9150553403207352852573),(1619,1080983771162443888),(1620,1010265461698437987236408148034),(1621,103366241058964),(1622,563012082002690093),(1623,139104395968671),(1624,1071984270166999255),(1625,25568968752),(1626,277330608654923736974124138512),(1627,851249056633888809),(1628,1643868844672458756),(1629,139104395968702),(1630,139104396099806),(1631,9445872513900680421564),(1632,1135029716073283614),(1633,118209849499807),(1634,1603372184301797477),(1635,1153060609002741965),(1636,139104194642110),(1637,1135025313731870844),(1638,208915598762076),(1639,72845455265533977341075596),(1640,1459212464192790532),(1641,1153058959734988959),(1642,9445818460808339390640),(1643,33853944789819434383802372),(1644,208915598639163),(1645,1382790497486574173689316830798016512346079236),(1646,1040432680939151519),(1647,579420320474669516182225436829),(1648,175925887344657),(1649,132506655146199),(1650,1585320400517718047),(1651,855785096216961193),(1652,132506655056041),(1653,12986944727637142265879),(1654,132506655146182),(1655,13023964332519596982357),(1656,12544240884268098854917),(1657,1121527164670107874),(1658,3088737),(1659,6936804533563976556697),(1660,77380476908363490189099182),(1661,9445872513900143747292),(1662,8855464068462723014696),(1663,131404995559591),(1664,436900846605934612),(1665,111225344855152483302244369),(1666,4169450606599229636625),(1667,34156213156237184021954608),(1668,263407994123715282749315435502526718220154642180120607),(1669,68915560935102388437680260),(1670,62870636653085369849487496),(1671,9335178527112722612397),(1672,990912328840544404),(1673,1153058409979633848),(1674,1585320400987488287),(1675,1062977070912282788),(1676,1139547611097505976),(1677,136905372770488),(1678,1121526065091354820),(1679,9445818464107209556049),(1680,1035923583082487959),(1681,1121527164602982497),(1682,77379886531463047544144034),(1683,9445818463007429894320),(1684,1031425481885720733),(1685,8449437547608159789189),(1686,13134590746619634556964),(1687,1531276106215890964),(1688,1126026915805282482),(1689,1531292599292960835),(1690,1261037034668236822),(1691,12544222866020157857817),(1692,1153054010657718447),(1693,77380144799411771899379857),(1694,1071984270166999247),(1695,127558852821199),(1696,1153058959735447774),(1697,1153054010859184318),(1698,1387155418501259293),(1699,70126147096801536703266948),(1700,1153054009651085471),(1701,9335178530960543547549),(1702,1153060607928737949),(1703,1044962122512638116),(1704,139104932823228),(1705,139104395583647),(1706,237502900961340),(1707,175926021529617),(1708,2924865),(1709,1950127363832848409),(1710,9335137996365948010660),(1711,71637304344289428509073540),(1712,1531270607046877209),(1713,71335183677961894706487477),(1714,169328347684884),(1715,77380144857966262831538351),(1716,1135039063399170189),(1717,1044962122512498852),(1718,1071984270166909094),(1719,1135039063399170237),(1720,1711436585126035509),(1721,72845344589573134576918664),(1722,9445872508951535722653),(1723,1062977070777794597),(1724,1585320401323089951),(1725,101167217819798),(1726,8560329682881567031432),(1727,8560320698773868454021),(1728,1253443),(1729,1040432680939102358),(1730,139104396026076),(1731,1139547611097530552),(1732,136905372795064),(1733,136905372786872),(1734,27918278760),(1735,97867676246166),(1736,846776247694729364),(1737,125906229469332),(1738,8523224517305122979973),(1739,175930249560117),(1740,126459139768420),(1741,981901280825409620),(1742,596757827774519329196113895569),(1743,626472924403049034315482955944),(1744,127008962560169),(1745,981897982155882520),(1746,1053966022494265479),(1747,9445872507302603751586),(1748,633901773896631326170330546338),(1749,6789194545579406041221),(1750,6789217068525815013509),(1751,8560068465856640852101),(1752,72543482024493511703601193),(1753,131957436235919),(1754,141303955193891),(1755,508963936658595875),(1756,84122773667875),(1757,75262310672490262348193817),(1758,1333127619088293923),(1759,68725987065885),(1760,1040435979876712617),(1761,1540340480276619286),(1762,9335174002070001098787),(1763,8449437547606482018339),(1764,9335174022961393213475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c6e4820f14e9 0x23ec0ed83a5159a 0x16f2608c34105fa 0x1f845b7836305c2) (w 0x49460a80e901ba 0x34644808dc511b2 0x30445bb8dc710f6 0x1a946dd4dc98682)) (q (w 0x37243c9822f11ee 0x21ec17e833311f6 0xd046088b771b8e 0x371447d81db1716) (w 0x1a9447547939822 0x14bc28288ee9823 0x5543a78a170972 0x1e4c484811d11ce))) (q (q (w 0x5526ddc0e9024a 0x3a409287bb8f76 0x24246dd889d06ee 0xd0460a83950f26) (w 0x36ae14c8daa9b8b 0x239c5becb7d02a9 0x22746e287e1023e 0x242407480dd1b76)) (q (w 0x24026ddc1250f26 0x181447988d9162e 0xd8c5d985ff0c16 0x1e4c48482fd063a) (w 0x2e526e2cdbb0682 0x8a43f08a390b2e 0xc740ed80590446 0x81c6c9834105fa)))) (q (q (q (w 0x2c6c6304dc7969a 0x275c567880d0d92 0xedc3d887b30f6e 0xccc6e388d905c2) (w 0x14bc37d8a751202 0x23bc6e284ff11ce 0xc745b883630a0a 0xbf447d81db1b76)) (q (w 0x2c6e3c989090682 0xd8c1ca8aaf1211 0x1e4c5bb8b5d113a 0xd0458d8c0311f6) (w 0x13ac6084aaf83b6 0x47c3f0823111ee 0x2a7c55788e70222 0x1e4c47d81db16ba))) (q (q (w 0xd0417e83371806 0x2402557cb1b16ee 0x23642e686051b6e 0x8241af4c11849a) (w 0x76c1078c0886bf 0xbf4557831b11f6 0x326a6dbcb1b0682 0x187c2ee83b51ab2)) (q (w 0x36dc6da88f305c2 0x1e4c4848c110d5e 0xcdc1af88d9072a 0x2abc18e8b6f0636) (w 0x2ddc1a08c0305fa 0x142c43d435f9636 0x47c4a6435f86be 0x25360a68a468f27))))) (q (q (q (q (w 0x8c4523c6a111ed 0xd7c3518904955f 0x30462f78a469637 0x1e0463082e11202) (w 0x24142e686ab1096 0x31b61708c6c9ab3 0x291a6acc35f1ab1 0x24146ac88d90bee)) (q (w 0x1a8c6dc4d5986be 0x272c30e8c9a9b6b 0x42c08b87e09b6f 0x36ee1148a469b73) (w 0x241419e82fd066e 0xb412e4dc586be 0x80453a4dc7840e 0x371c3f0804f04ba))) (q (q (w 0x356447d81db0662 0xcca6acc0dd067a 0xbf46e28d591b76 0x356619e835f120a) (w 0xcdc0a289510fc1 0xbf419e894d1ab2 0x241458d88eb1b76 0x8bc5ec4d5986be)) (q (w 0x36ee40d815497b3 0x16543518ce311d5 0x176447b85df11e6 0x356446c85e11202) (w 0x36e26e2c35f120a 0xcdc1af8905155e 0xec2557c33f05fa 0x27141ca8aaf15de)))) (q (q (q (w 0x1aac42587b905fa 0xcfc6e2835f120a 0x2abe1af89051b6a 0x291c577c59519c5) (w 0xd7c48282e11202 0x23ba6dacd5911b2 0x23ac6da800309de 0x3184557887b1636)) (q (w 0x2414355884b0f02 0x37146ac88d906be 0x2abe035815a86bf 0x2de258dc5e11b79) (w 0x13d44754c61841e 0x36d632c8af69ab3 0x18746dcc3630db1 0x163c33d8c6b0a46))) (q (q (w 0x32c26dec2e50906 0x181c6c44dc58b2a 0x1bcc34a84e49b93 0x373637e86ae9b97) (w 0x326a6e7c52f0971 0x23726e8c8f30c3e 0x132a6e9c35f15c2 0x176c6e84dd587ae)) (q (w 0xfdc2e34dd191e6 0x19646794dd78456 0x376e5a48dd29bb3 0x377622982a90c8d) (w 0x32526efc08b02c5 0x155444e4de18a5a 0x378e1b1836f0dae 0x23726f2c5550dad)))))) (q (q (q (q (q (w 0x2eea6f1c35f1bc6 0x176c64d4de785d2 0xc0c5f24c9b91e6 0x37ae14e86469bd3) (w 0x376e3c58ddb10b9 0x24243bc8db71871 0x2acc5d78b6d06c6 0x179c2fa88f311b2)) (q (w 0xd7c46e81df0b9a 0x1a8c4828d8b1202 0x23ca0efc6a511ee 0x23dc6c589011bb6) (w 0x1bd448483710d4a 0x1a8c48281df0d5e 0x36525d7c35f11ba 0xc1402d87e10416))) (q (q (w 0x8a46d083330672 0x23dc5d78d230dc6 0x1abc6e688ef0d4a 0x1f86351890503be) (w 0x23641708a7b1ba5 0x1bd448483710fc2 0x362c48081df0d5e 0x1a9447b835f11ba)) (q (w 0x2b820efc6a3120a 0xd7c46e837114f6 0x77c1a288d905c2 0x30c23f0c6a3120a) (w 0xb841af88dd03ba 0x24140ef834511b2 0x298425c4a7b8d46 0x148c07f871315c3)))) (q (q (q (w 0xd8c6f186d711ce 0x242435886f514f6 0x21ec1af88dd0fc2 0x1a8c48281df068e) (w 0x99c2018b088fc3 0x1a4c376832714ea 0x1bec2f6865919e6 0x23ec0ed87e11202)) (q (w 0x24140ef86a511ee 0x17b46ec41df8d46 0x29ee0ef8d588fc3 0x23dc50ec5951439) (w 0x77c27b88ea975f 0xd8c6f288e69ab3 0x23740ee830d0e26 0x19646d34db786be))) (q (q (w 0x187464d89010c76 0x29ec48288fb03b6 0x37663338bd89937 0x1b4c36b8c9b0702) (w 0x23ec0ed85551937 0x1e5c40b86a111ee 0x29ec48286b11b6e 0x326a6edcd5910f6)) (q (w 0x1a8447b88fb03b6 0x237407f84b90a46 0x29fc6ed88e706be 0x36dc3cb88170f32) (w 0x21ec53d89050d62 0x33a446c41db9ab2 0x23ac2ed85df1202 0x23ee53d890503be))))) (q (q (q (q (w 0xe5464dc36f0761 0x296c3d8856f188a 0x76c44e80f70622 0xd7c46e8d5910f6) (w 0x36de0ef88eb03ba 0x23bc39484e911cd 0xc443cc8a7f1b6e 0x21ec0ed889d01ee)) (q (w 0x77c47581dd1ab2 0x17dc0edc35f11ba 0x77463688d883bb 0x24042e68a7b120a) (w 0x29ec4828a4703b6 0x29ec608890483bb 0x76e48481dd03b6 0x23dc47d8aef11e5))) (q (q (w 0x77c47586ab0d42 0x296c4208a7b120a 0x2eba0eec1db1ba6 0x1aac46c86a10b9a) (w 0x205c4208b1b1ba2 0x374c3cb8a5b0efa 0x77448081df11d6 0x76e53d890503b6)) (q (w 0x28744808b1b11b1 0x23ec48488f30dee 0x12e4355852f0b9a 0x1df453f884111ee) (w 0x1e5c3cc8a5b0d42 0x23bc47380ff0e26 0x13dc27784e910f6 0x29ec48281df11d6)))) (q (q (q (w 0x76e0ed835f11ba 0x35a20eecd811105 0xd0460a41df88a6 0x1c4e6b081dc86bf) (w 0x254243dc6f71b69 0x1bdc6ba4883867a 0x23662f58a1c913b 0xfa21c8c6b10721)) (q (w 0x1ac465f43e98a72 0x239e2f08db091bb 0x862475c42d1629 0x184463442198012) (w 0x23ce16e8cac91df 0x2372062c5390189 0x1e410c48dd8dea 0x204e21c88128433))) (q (q (w 0x29247bc5f91b3d 0x177c4ca48fb8a72 0x22443949018bb2 0x1e44af49059246) (w 0x14b421049099246 0x645c249518a4a 0x291e6ee81a8943b 0x90a53dc1f90621)) (q (w 0x1ef210fc21f00ca 0x1be456147bd83b6 0x2c6e37f8d3a962b 0x1a425c2c3450d5d) (w 0xc525d7c63b05e6 0xd8c25c8c1194c2 0x305636986d50a46 0x208a634c5970d3d))))))) (q (q (q (q (q (q (w 0x113436d48238fae 0x32b63038b8498db 0x1a8c65fc6a5134d 0xf364cc83cc9a77) (w 0x307a6acc53f0a96 0x2b0c33082a71b52 0x1b4c31c83cd0ad6 0x266420b8d591466)) (q (w 0x33da6acc6b111ea 0x89c12e43498692 0x12ac2724cf780ea 0x7240e5817e9ac3) (w 0x2cec25b417f838e 0x35a64eb8a170a72 0x76c5bf87430209 0x1d0e33385c8820b))) (q (q (w 0x1bca36ec6dd0d3d 0x281c2694d758cce 0x1b1e3638d2c940f 0x172c5e2c6171789) (w 0x12642a685929b03 0x364617e8d909b3f 0xfaa6d8c3750d89 0x1be439b47cd8f9a)) (q (w 0x244432086d29b6b 0x36de34c84ca9223 0x162a6e8c12d02b1 0x2dfa21cc58d0872) (w 0x76c0034b7f83b6 0x1c6e0ed871a800f 0x1c5a594c1db1651 0x76c546471783b6)))) (q (q (q (w 0x1e360ed878c951b 0x1c523c3c1db0f0d 0x76c393471583b6 0x9b60ed826c8e4f) (w 0x29023a4c1db0e91 0x76c2dc4a4183b6 0x322e0ed8c8a8b73 0x336a5a3c1db168d)) (q (w 0x76c3d24cdb83b6 0x76e0ed841e8f4b 0x107e16784790d21 0x374e03a822704bd) (w 0x1fea656c7011959 0x353c4bd47858f0a 0x17a46e247fb92f2 0x35406b81b69a9f))) (q (q (w 0x32d416d8a409b8b 0x376e4f2833685b7 0x165411485eb0b89 0x25e40f789149bc7) (w 0xa8c14b868a9bcb 0x1cb65bf872c9bdb 0x14945a94def80de 0x5441a4df18abe)) (q (w 0x37ce4c68019001e 0x37d631c84950d0d 0x37de2ab85471b45 0x6a26fcc6330d21) (w 0x31b20dfc1a7037e 0xbc12c4c6d8896 0x1a5c3694dfb84be 0xaa415381a89bfb))))) (q (q (q (q (w 0x26fe0f189be9bff 0x16d2700c33f1805 0x9e41c54e038422 0xcf45a14e0584de) (w 0x8ac1fd85c69c0f 0x35606a81049c13 0x4162b1855f16b5 0xce419a82231601)) (q (w 0x2ff2705c3451603 0x1bca706c117067e 0xdbc6a24e0f94ea 0x1e4e19e87929a8b) (w 0x212a708c11f0995 0x17942e2479b8f36 0x1a7c07087ac9c27 0x186430d8c35063a))) (q (q (w 0x2d6c3e483ea8f5b 0x18541eb85ac8f93 0x189c5204e158c32 0xccc69083348c4f) (w 0x385e03582449a43 0x25fa3e6c71b0f99 0x18646588e198d46 0xe42d64e1b8c2e)) (q (w 0x185413a80398b5e 0x44c0b14e1d8c32 0x16402a817e9c3f 0x17dc17c40598022) (w 0x388613d82750bde 0x263438384a30d0d 0x186430a86170a3a 0x128c37f86869c47)))) (q (q (q (w 0x2342712c6150c2e 0x15742b286f3074e 0x26c2468c6170c36 0xbdc17c8e231c36) (w 0x26c2711c27b04ea 0x30743554e278d46 0x388e7108e22983b 0x9ec4cc8a310b5d)) (q (w 0x9fe30c861504fe 0x388430c8617184d 0x1a844d14a319c46 0x4e419c4c279462) (w 0x1a944d14e218686 0x186c2b786f29c47 0xbf41994e298c2e 0x38b637a8b849c57))) (q (q (w 0x33642af82b91481 0x21641da858b0cea 0x205c3d88807105e 0x9740f485a31942) (w 0x11ec27a808912fe 0x173c30f8b63018a 0x24dc479834b04fe 0xb3c4a9860f160a)) (q (w 0xbec4d68a311346 0x9d413d8b850df6 0x26d427f896f0a5e 0x31661389b11c5a) (w 0x26c4062850b1125 0x13c44c640c5984e 0x268c352897f018a 0x31661389b11462)))))) (q (q (q (q (q (w 0x183e1b2836d0f19 0xc324a9c6a512fd 0x38c63d88e2f94b6 0x2902719c4f912a5) (w 0xb3c5294e3586ea 0x1b6396806c9c6f 0xe542ae847914a9 0x1bec37686eb0d0e)) (q (w 0x38944c68c271362 0x9d406282f705f2 0x185413d86170c36 0x1a844d840c5859e) (w 0xbe43368bdd0e5b 0x268c13d8275046a 0x26c252ac0c51462 0x295448f8c270c16))) (q (q (w 0x14ac36040c5818a 0x20b2668ccd114ab 0x1944520482d8f1a 0x38e627a84b09c4b) (w 0x2d3434f84c301c2 0x1864218861b05fa 0x31461389b10492 0x38ee4a989a28493)) (q (w 0x38ec61384f91361 0xc2c1db4e3d9462 0x390655f89b49c7f 0x13c44b7898d1c5a) (w 0x94461389b109d6 0x224c1248937018a 0x28c44d189531c7a 0x309c5ee89b08493)))) (q (q (q (w 0x9ec13a82f90cda 0x128434342518492 0xbe417b86150c2e 0x94413a824904f6) (w 0x1c04720898c84a3 0x309c4d882510e0e 0x9ec13a824905f2 0x944719889284a3)) (q (w 0x309c4d88a311346 0xbf471c869e84a3 0x186c2598251126e 0x8cc00886190862) (w 0x28c4062827b0492 0x254a008cc271362 0x268c008896f09d6 0x4661389b11462))) (q (q (w 0x227c2c884d50b09 0xc9458e89b50da6 0x186c64486ed074e 0x1a244d68431085a) (w 0x2ecc49b86150022 0x185c30c8345123e 0x4470e89988023 0x463578bb3068a)) (q (w 0x234463340c58dea 0x216c27a880d12fe 0x13fc4b7852f0d92 0x26b406289b50c3e) (w 0x4437e898d0df6 0xedc64c87b08493 0xf1c26082e112de 0x266413f85ad123e))))) (q (q (q (q (w 0x186c17e869f0492 0x3144da86190c2a 0x1bf44c686fb135a 0x253425842498022) (w 0xc743d684ff021a 0x166417e8ac70d3e 0x1864218861b04ea 0x9241bb88b306c6)) (q (w 0x319a124c0c5136a 0x1ee440383b516ca 0x14bc25b87f1142e 0xf1c17084ff12de) (w 0x266413f85ad123e 0x26d430a861b0492 0x26b430c8617018a 0x4437e898d0df6))) (q (q (w 0x185c6798e228493 0x25bc275897f0c32 0x26d41248937157e 0x26342858893018a) (w 0xd04124c0110dfa 0x2c741a2891e84a3 0x3144da8251126e 0x4437d89ad0492)) (q (w 0x2afc70a896e8493 0x9244cc8251126e 0x3144da86fd131a 0x46008850b1126) (w 0x4600885f31c75 0x42062cc25076d 0x1884520401189ea 0xd8c18742498c46)))) (q (q (q (w 0x9d6008872c84a3 0x91a13dc715103d 0x386213fc1ed05b2 0x186413a89a319c6) (w 0xbde4d680111362 0x12a418281411735 0x9d613a89a2885b 0x311a218c2370e91)) (q (w 0xb841d745918f1a 0x18860088e268c33 0xe543108e2912fd 0x212c3dc83b5131a) (w 0x26c417b85e10d56 0x247c170891f0022 0x186c5aa462185ee 0x36e2311c55d0c2e))) (q (q (w 0x186c2c583b70a46 0x203442587b90c2a 0x247c2f086ab1092 0xbdc00889b10c42) (w 0x186c38486ec8c2b 0x18842c3866d0c2e 0x18541ca82f70022 0x16342938c468c2b)) (q (w 0x4bc38d46178b16 0x18541da461b8252 0x1784355884b0f72 0xbdc00889b1123e) (w 0x212c3dc83b50c46 0x26c448f85e10d56 0x1b0a30ac2f70022 0xb8430a462186d6)))))))) (q (q (q (q (q (q (q (w 0x386a17bc2f7123e 0x311c2c646158bee 0xbdc30a82748c47 0x71a008c0111362) (w 0x10042da42758166 0x20470f42f78812 0x10262998c7a8803 0x1aaa30ac47b12a1)) (q (w 0x11f4520472d9282 0xa4433d47ad96b2 0x224e1828b98903f 0x22ce032812f02ad) (w 0x2346231845b0cf1 0x311248fc5751b69 0x189433d49378df2 0x1ccc037494191f6))) (q (q (w 0x253631586c28e67 0x90c12382af0441 0xabe03582468487 0x22fa4a9c61b12a1) (w 0x7d418a496f942a 0xdd44a641f586da 0x25fe37c8d4c929b 0x30224c6cc231191)) (q (w 0xcfc17e833703c6 0x16e41d649998022 0x8c408588349347 0x266419b8dad16e2) (w 0x26664c4833f05fa 0x26b608a833f14e1 0x9024d8c33f066d 0xda436149b583fe)))) (q (q (q (w 0x28c61708c5e8d87 0xcea563c7710f0d 0x446024b558d36 0x2e6611885c696cb) (w 0x26c25cdc33f1131 0x17bc1334bdd85fa 0x7ac1b68314980b 0x17e053805e984b)) (q (w 0x30662f286591831 0x309e4c3891f1195 0x31ee31985fb0b69 0x1e1a644c36b0619) (w 0x290a6a6c3970732 0xa7c60f8ac306b2 0x1ac45f48c7b03c2 0x11d43794a438022))) (q (q (w 0x1cdc43c4c7b838e 0xa8601982a09b6b 0x36e60f281e30665 0x384a70ac6590dd9) (w 0x1daa709c5950cb2 0x222a70cc3cf0f86 0x1a4c2d6498d931a 0x38763338b149c37)) (q (w 0x852711c5e50b59 0x16547114e278c82 0xa0600882809c47 0x2b7a41ec0111079) (w 0x4457a4adf8022 0xe06008838095eb 0x2b225aec01116b9 0x442b64ac98022))))) (q (q (q (q (w 0x29660088a588adb 0x2b3253ac01114e9 0x445cf4acd8022 0x303e0088c0e973f) (w 0x24a2604c0111811 0x4454349298022 0x3e008800e950f 0x6200ac0110029)) (q (w 0x440a440198022 0x106600884188293 0x2e2a66fc01119bd 0x4432a4b8b8022) (w 0x34960088d248cab 0x369a6d4c0111b51 0x446ce4da78022 0x36960088da49b3b))) (q (q (w 0x382a50ec0111439 0x447074e0b8022 0x26fe00889be9c1f 0x26ca008c0111601) (w 0x384c47c4b01999a 0x38a60f188f51206 0x20ea4c6c98d125d 0x51c19c4e33801e)) (q (w 0x77409980d49c73 0x2b1e15a8ac681ab 0x383a421c8430d91 0x37fc3234e3b97fe) (w 0x6a40c886d908a6 0x390600c880e9c7b 0x38f61c386b11c79 0x3c00c8015104d)))) (q (q (q (w 0x1b2414681fa9c87 0x39164eb861f1942 0x2f2a5f8c66117e1 0x547194bcb80c2) (w 0x18dc2d74e338032 0xc7a723c5fd040a 0x213a724c1e503c2 0x18dc2da484f878e)) (q (w 0x42725c5fd040a 0x1bba726c139074e 0x4e41d38a150d2e 0x394641986749c9f) (w 0x394e00780190ff9 0x34e272accd3173d 0x303c6c84d398752 0x21e407f88be9caf))) (q (q (w 0x35ae2f58d6a9cb3 0x390600780151c81 0x396e1b2836d1519 0x397644580ff125d) (w 0x1b5272fc6611599 0x1ac471d4e618c82 0x290e37b8a429c77 0x398e44a80ff1271)) (q (w 0x2c8443b81011101 0x24c407f888c9643 0x35d61d48d749ccb 0x39245b88e3b1599) (w 0xcca71dc2fd1b22 0x191c53a8425044e 0x1b6464682010412 0x292458181911c0e)))))) (q (q (q (q (q (w 0x292635882fd070e 0xcda581ca7519cd 0x292a673c1e3167e 0x292e1d28a7516ba) (w 0x31a4d8c2271361 0x6a40e0838105d2 0x2812063c0930342 0x5620e0c6f90702)) (q (w 0xe5c5204e6780c6 0x293609d8a4c9cd3 0x96c17582f10501 0x5d41404e6b8c12) (w 0xe040d481a30132 0x19ac215817e9cdb 0x39be1cc8a4082ff 0xa02738c2091c0d))) (q (q (w 0x1612739c3a3073a 0x39d66228af708e2 0x15ca008ca750021 0xb045664e778c76) (w 0x12546fa86d50d22 0x1bdc73b4e798c72 0x381e1008e069cef 0x6a73dcdff0db1)) (q (w 0x39f60078019002a 0x1a5c114858319f1 0xe9c50a8a131c9e 0x39fe14f86da99f3) (w 0x37ca740c4490829 0x261a741c57b0b06 0x1b62742c9891b42 0x13c12b4e878c8a)))) (q (q (q (w 0x3a2e6d089a89d13 0x17c432c82f10d11 0x394e00a8e529d1b 0x360a747c6510cf1) (w 0x1a6c50d4e9185fa 0x286a749c5f71b06 0x3a5e4138e958bee 0xa0271cc2271c71)) (q (w 0x51c41a4e9986c2 0x3f438d4e9b8282 0xf1474b4e9d81de 0x39cc59982809d2f) (w 0x39cc1c08e7a9d3f 0x1a4c34d833b0746 0x3a4e5368e929cf7 0x33dc6e9839d14b1))) (q (q (w 0xa8c140439d949a 0xc3c14681fc99ef 0xbf44724ea18622 0x237c5a6890691cb) (w 0x5044af4ea383c2 0x1a944994ea5828e 0x225a754c2291d4f 0x209a755c8b701f2)) (q (w 0x17d47534ead8d4a 0x2d746c84eaf9b9a 0xbf452583330446 0x88c1d283329497) (w 0x3abc49d4eb196ba 0x3aba759c6a31d5f 0x3abe3518ea31496 0x1bcc258842b0cd5))))) (q (q (q (q (w 0x77c01d4eb58d3e 0xe9c75483329d6f 0xa5c1404eb9917e 0x2146fd825d0582) (w 0x20ec181832f0c16 0x2d8433c4dfb860a 0xb942418d069d77 0x36cc21589ef10ca)) (q (w 0x284c53982290cd6 0x1bec32689391bf6 0x3ae434b86ef0de6 0x310471c893d0a5e) (w 0x24bc2b288bf074e 0x3a8c7578a4b1276 0x29d24f7c55d0d46 0xccc12b8d078532))) (q (q (w 0x3abc1148d3a9d5f 0x20410383231d73 0x32fa75ec2fd11c6 0x1a8c7558ebd1d22) (w 0x9346e64ebd81d2 0x3af471d8b4d11ca 0x159446a424d81d2 0x3af64c88eab1846)) (q (w 0x8a42cb8b951d69 0x383c47286fb17fe 0x38ec6048a751a4a 0x93475e8b710722) (w 0x133425982fd1b26 0x9362ae80e90d46 0x2c8435185091275 0x1bcc4f1817e91cb)))) (q (q (q (w 0x1bec1148697060a 0xcd45398273010e 0x38e409c8e4f1c42 0x159445f83a71c9a) (w 0x24ec59088e5125e 0x3a8c2ae89ef049a 0x222a043c6a301d2 0x34ea0bfc8ab01f2)) (q (w 0x238c604424d9d22 0x2dc44418eab11cb 0xf0a441c0e905fa 0x2e562cb869f01c6) (w 0x29d41af83330452 0x2dc410383911812 0x364c5258883169a 0x220e07486a305fa))) (q (q (w 0x28ea5ffcd8b1271 0xf9c50d4e218d46 0x38ee35284d31266 0x2ea471d85951261) (w 0x275c29786a51266 0x319c40289d5100e 0x39144a087bc900b 0x23cc3c3876705ae)) (q (w 0x20140978b2916fe 0x275c41984b719b2 0x319c403880b142e 0x1bd449c893d0a5e) (w 0x3f430586af0df6 0x24bc710888101de 0x24ec49382351d66 0x3a475180871106))))))) (q (q (q (q (q (q (w 0x2d7470340878d46 0x2aaa441c3a31ce6 0x80418d494186ee 0xccc1d28a7516ba) (w 0x43408c895f044e 0x1a8c48382fd1496 0x2f5e2ae8bd69c0f 0x238c04082071d71)) (q (w 0x934351890705fa 0x80410388e49c43 0x38841914e3b920e 0x257a710c6a31c76) (w 0x45c08588e31362 0x26c617e86a31c42 0x26ec757853b1795 0xe9453a8acd0402))) (q (q (w 0x49469d82290666 0x934351890705fa 0x38866e08d3a9797 0x2f2c191820114ea) (w 0x1a8c45b890705fa 0x2f041d38e209797 0x133425980dd0242 0x225c5e5824d05fa)) (q (w 0x21c3518e071362 0xd247518eb0849b 0x53a1a4c2fd022a 0xccc44182bd1d12) (w 0x220e17e8b5d0446 0x26c63518ea31495 0x220e08683191105 0xccc34f82231621)))) (q (q (q (w 0x51c73983c50786 0x2f2e53a835e9497 0x2dd41008a4b029e 0x43417e84cd1106) (w 0xe9c6dc48838232 0x220e2668883167e 0x292e5ba82011811 0x300c19b81e316ba)) (q (w 0x1a8c1a489b11106 0x2e521a4c24d05fa 0x220e11182291472 0x26c61988dab1ce5) (w 0xbf45b88a750665 0xbf418e8d931106 0x2dc45e58b4d040e 0x220e17e86a31d46))) (q (q (w 0xc6417e815d1d5d 0x4844d8814e82bb 0x29d20aec0dd02ba 0xccc0ae8b750402) (w 0x2aac457415d85fa 0x26a218cc3630d4a 0x2b3418c89b18d4a 0x57411482230633)) (q (w 0x9341a480871106 0x3ab251cc4b3099a 0x5741148a3916de 0x220c06e84cd0966) (w 0x4820aec24d0692 0x28e606e80090276 0x34555c15f0241 0x220c06e8a3902ba))))) (q (q (q (q (w 0x5761a4824d0966 0x220e18e8acd153d 0xcdc0f18e910631 0x78c52582fd1806) (w 0x9341a4815d066e 0x24f20aec2fd010e 0x24e437a892f100a 0x17d46c58b851b9a)) (q (w 0x24ec4f786a51266 0x93609286a302ba 0x365218cc15d1d4d 0x3740af8123006a) (w 0x5742598ea70247 0x9360ae8ea9049a 0x27941a4c6e31709 0xcdc19c8ea70bea))) (q (q (w 0x934351815d1276 0x37ea126c15d1d52 0x284c69183331c72 0x187c45f8931074e) (w 0x216c64386c90aca 0x2edc50b8a7f100e 0x24bc49e853113ce 0x2e146e689390dea)) (q (w 0xc642fa8d8b0452 0x237c043824d1146 0x21e351815d1276 0xaf448480dd0671) (w 0x180c6e3825904ba 0x88c1048d93046a 0x9362fa86ae82bb 0x2674738815d1599)))) (q (q (q (w 0x2de20aec9071376 0xcf449d4319840a 0x21e3518087068a 0xb3c172890504bd) (w 0x19742e24805846a 0x27be2a088a493cf 0x28e61408b1118b1 0x17dc6ba86671761)) (q (w 0x3aac3884a4b844a 0x15ec4524a9f912e 0x2e561728872967f 0x16ba5d8c70519f5) (w 0xa025e5c6330bfa 0x14c454f4c598c82 0x2ca40824dab916e 0x37363dc88389b8f))) (q (q (w 0x189a6fdc52f0e21 0x117433a46278c4a 0x27401d4e078cf6 0x38863ab8dd0813b) (w 0x1bca71dc0250975 0x2da445285830cd2 0x28544694e458d3a 0x2292744c125025a)) (q (w 0x15344f74ea98cca 0x18d41e985b493df 0x2cfe2c18b3e9d63 0x3ace22785170ab1) (w 0x27f23f0c5950fc1 0x274c44b49fd8b0e 0x1e2c42e8b4913fa 0x26dc04383710d46)))))) (q (q (q (q (q (w 0x26ec4ce86ff0d46 0x186c2104eb58d46 0x3ad637e8eb49d73 0x1bca75ec6a313f9) (w 0x16d275fc1c71b66 0x3b06301820b07b6 0x34ec11488050b79 0x3fc1b886a3024a)) (q (w 0x29b2402c603010e 0x34ec6d082291b2a 0x225c4028011040a 0x3ad437f89b71d7a) (w 0x201635189bb120e 0x3fc1b8812514bd 0xf4c20a4a6d810e 0x242402b80b1002a))) (q (q (w 0x292c74f40b192be 0x15b4237864307fa 0x2141ed8ec1082a 0x241c11a80b10012) (w 0x5cc0bb81c70c06 0x15d40e783a7038a 0x122424988a48163 0x73c0e281770162)) (q (w 0x297a058c3a70aea 0x292e46a856d825a 0x14ec45b8a6d0162 0xd0c44b80ff160a) (w 0xdc475a84cd100a 0x2c604386a31376 0x82c1ed8eb71d81 0x2c637e80b0900b)))) (q (q (q (w 0x204536ca871a75 0x2afc44b834311c6 0x37b425785689d6b 0xcd436f86e30d3e) (w 0x165c101895f060a 0x18245438dd304c2 0xd0c00882f10116 0x225c3848eb5120e)) (q (w 0x264404389bb157e 0x98236fc6a30162 0x4417882050116 0x17f435189070686) (w 0x225c36f8eb51d6f 0x26ec3848991157e 0x1b7e05880870d46 0x35f275ac56515f9))) (q (q (w 0x2054305861f198a 0x279275ec6c510ae 0x8a46c183390dc6 0x3b1635289889d87) (w 0x263a763c50b0dbd 0x2d2437d885d0f16 0xc2472e8987061e 0x21c1b886df0162)) (q (w 0x34144304ec99d8e 0x225475e861f0112 0x1a9444786fb068a 0x3b242978abf111a) (w 0x1b7c04383711d8e 0x2f565ea83c09d7b 0x3512764c5f51d85 0x21d2530c72914c2))))) (q (q (q (q (w 0x96404482cf1a06 0x12ec0f4859f1afa 0x296c50b8833168a 0x4940aa874f0ea6) (w 0x17d411483451d86 0x3fc3528b671352 0x264c4cf8ec71132 0x1b7c05880871d7a)) (q (w 0xc1440288349d7b 0x48c3718333080e 0x8a46f18ec300b6 0x1a946e489891d0a) (w 0x2c404383090966 0x3af430083450b32 0x35fc41540b18dbe 0x223c0a081470b2a))) (q (q (w 0x12dc1e3850b10f2 0x1a9436288571456 0x14bc1b886011d6a 0x142c4474123957e) (w 0x48c3528ec91aff 0x3af41a280b1157e 0x203a058c0870dbe 0x2d12091c141028e)) (q (w 0x26a42ca85b103d2 0x285c25d83c70d4a 0x4940aa874f14b6 0x3b244d84dc981fe) (w 0xd1476388991b92 0x1b7c75e8601010e 0xf1c53b40b18162 0x29de10582568dbf)))) (q (q (q (w 0x29026e4c5eb1af9 0x257a742c5390a56 0x9ec3164ebd860a 0x3b1e241858e84f7) (w 0x27ee35189fb112d 0x23521d0c3a11665 0x3532599ceb50272 0xdc45994ecb9652)) (q (w 0x1a8c4dd852f010e 0xc1457885689667 0x80c151895f0d22 0xbc42cb82611ba6) (w 0xd0c0088eb7150e 0x182404586a3120e 0x33e2578cb330162 0x33e61a1801104de))) (q (q (w 0x2ccc5788b0b11aa 0x241c058889713f6 0x2bc604386a31376 0x269a1d1c3a30675) (w 0x297a585c6a51856 0x2f22599c0ff06e2 0x124c45286b7074e 0x15d40e785930912)) (q (w 0x14ec45b856d11aa 0x2c44c88b050a46 0x2bc407f89bb06e2 0x2bc455f80870d46) (w 0x164e35189bb010e 0x223a578c4950d21 0x1a944664bc98d4a 0x3ade3008b849ba7))))))))) (q (q (q (q (q (q (q (q (w 0x2e12766c6a313fd 0x2c42c98ecf8c16 0x164e1a2824c8163 0x96252cc39f14b1) (w 0x97a768c1e103c6 0x3b4e1148a1b080e 0x360a76ac69b0b95 0x264275ec4011d7a)) (q (w 0x3b5e35180b10df2 0x1004084839d12bd 0xe7609c81cb1bbe 0x2792200c4830cf1) (w 0x2f161998303178a 0x8a46be820314ea 0x241c4718d3b0bee 0x3b6e3518ed98116))) (q (q (w 0x3b6c69d85f71d85 0x3b6e17283b49d87 0x120c2918ae91a29 0x285443986d911aa) (w 0x1a6c1e382ef0532 0x8142d785b504c2 0x1ac448380110c82 0x1a8c76188969dbb)) (q (w 0x120c5118eda9d87 0x1e346f886229dbf 0xd0c761462386da 0x5b2761c6a3112e) (w 0x1c6c06d830f06ca 0x285c3ae84bb0796 0x60c3a7895114b6 0x25746d581550e22)))) (q (q (q (w 0x371a06dc0ff02a2 0xf2c4a9416d9bc2 0x19ea3aec4bb0972 0x1fbc3f84ee185ae) (w 0x29ec4a9858a9dc7 0x1fc450b8b49100e 0x14323aec0ff0eba 0x12cc0a884cd0b0e)) (q (w 0x167c7708a8c92a7 0x2d1425d871706ca 0x20cc0fa8a7b061e 0x201c4058b49142e) (w 0x1d7423d858d1022 0x1d76097812901fe 0x3b0e76189531dad 0x235276bc507112d))) (q (q (w 0x27ec770c5650e6e 0x1a8c76180b10aba 0x3b9616b867493f7 0x3b62773c4570841) (w 0x34144db4ee98686 0x3af2775c5230c3a 0x1a8c69d8ee90432 0x3bb61a185990612)) (q (w 0x36a2681c2e51a05 0xe2436a8a911dd6 0x446c1833904de 0x21cc69d82291dd2) (w 0x241c0438eed03a6 0x2c43588ec30d46 0x286445b4a918686 0x21c3518a911b07))))) (q (q (q (q (w 0x3b344fd86a3112e 0x19646fa8b3e9523 0x2bda766c6b11a82 0x22da775c6670752) (w 0x153c0e04eed8a8e 0x82c6e48d3a8383 0x225c1a188e30102 0x19946f14eef8d46)) (q (w 0x14fc2a588a51a76 0x1ac400886410da6 0xd0c4c889071dde 0x2a444ce86a3112e) (w 0x3bbe35180b11d86 0x2854102869b1795 0x2f2e09c8e4d19f2 0x238c160808114ed))) (q (q (w 0xe040088da70446 0x39d2160c9070712 0x190453bc54714ea 0xb0467cca2f0dae) (w 0x360c4838bcb0d62 0x2c404384cd0686 0x2a444ce88971d86 0x27ec77785870d46)) (q (w 0x264448f80b08583 0xd8c51949fb8d46 0x5543a78a5b061e 0x27ec46a8a91825a) (w 0xb0407f80b10a9e 0x2f2e3518991010e 0x235409689e11a69 0x2f2c45b836f13f6)))) (q (q (q (w 0x21c16080ff0d46 0xc0c4f3828093f7 0x279e739833b0d36 0xb064fd89530581) (w 0x18fc1e98e1b0da5 0x23542ae873692a7 0x14c438849fb8aca 0x2c437a82c09797)) (q (w 0x29a62418a688163 0x134c2c6847b0f91 0x1d343ab89d51022 0x5523e4c1550d4a) (w 0x3b3c1604d35825a 0xe0436b40b18162 0x386e3328ba49b07 0x37dc31d8583173d))) (q (q (w 0x334c1c086d70daa 0x1632669c87d0d62 0x12e2761c67316c2 0x3bbe0f78a6394c6) (w 0x1ac437684711889 0x1fc45a4884c9de3 0x3bd616383389de7 0x12ea77bc5171c65)) (q (w 0x18ec53a4ef98b3a 0x142c43f4efb90f6 0x3bfe28b88a49dfb 0x16b401986cf0351) (w 0x20c70f40338b62 0xcd4118830512be 0x44c0194e1f8672 0x389c2d8403387b6)))))) (q (q (q (q (q (w 0x7a46b54e278b5a 0x1de03b895e9e03 0x3c0e1ed82130b61 0x3c1648b85df130d) (w 0x261a67ecbf319f9 0x1712783c98f0bb6 0x177c4864f098cce 0x17844864f0b9262)) (q (w 0x3acc5174f0d9272 0xf6c1058d6a9d67 0x3c3e52d884c9ad7 0x12c2788c12d11a9) (w 0x2dac18a4f138a32 0x266c2ea899496d7 0x3a3631d8e8c9e2b 0x3c2614089bf1e11))) (q (q (w 0x369a576c3d315d9 0x30e432c8f178c76 0x3c6e285887d1e33 0x28ba78ec5470dad) (w 0x3c6c48386591e2e 0x196c21982809e2f 0x1acc35a851d0cba 0x197631c863b0d26)) (q (w 0x369a771cee30971 0x3fc7714f1b8cb2 0x3c6a771c52303de 0x1b5c7718f1f91be) (w 0x197661c863b0cba 0x141432e88f11e31 0x148c09687108cbb 0x1ac476686d711aa)))) (q (q (q (w 0x3c5c32e893b01fe 0x3b3631d82808cbb 0x19744ce88f51e31 0x363c45d465d8bde) (w 0x49478d81e503c6 0x1e643aa8d3502aa 0x3c7c0f780ff062a 0x18ec14c89489dc7)) (q (w 0x2e8a4a4c3631dc6 0x100c6024ba385da 0x369c771cb09064e 0x21f478bc65910f6) (w 0x17bc28586af1292 0x18ec14c86889293 0x241c32c8da71e33 0x2eee1768bba9e37))) (q (q (w 0x25262f789491e35 0x267447a8f170d5d 0x19762f7865d1292 0x197203bc08300ed) (w 0x196c69e40838dee 0x25266f482808cbb 0xe9c6a985830866 0x34f652e86b10e6e)) (q (w 0x29d434f80170961 0x151c69e8e75064a 0x18ec38086b10dae 0xc9434f4d3d9872) (w 0x156428b85191882 0x1ac436b8d3d11ba 0x165c26684b30d5e 0x2622192c5870e02))))) (q (q (q (q (w 0x213461345198a0a 0x1fc43ab8b491a6a 0x1ac436b85230972 0x181419289ff01fe) (w 0x3102192c7010106 0x34f453a85590a2e 0x237436b85050c76 0x18143588a811872)) (q (w 0x1334259832511be 0xc9638080830b2e 0x1a3a613c0ff16a5 0x39cc19d82c70576) (w 0xe2453b4d3d8502 0x3fc5908cd310fa 0x1b4626686d1182a 0xe0453f8729115d))) (q (q (w 0x369c18a86610f32 0xd8c44788f901fe 0x334e3308da694ef 0x3fc590887d0702) (w 0x168c40c8b49062a 0x187431d8a770ba6 0x1b4a53bc1ef06c6 0x7bc53b86b10da2)) (q (w 0x1abc1a38d990b0e 0x334a368c701099a 0x1b4253bc3810712 0x174c2d146d18c0a) (w 0x30543cb861d102e 0x261a669c1ef062a 0x3fc28c8cd31ab2 0x1b4438089ff0d62)))) (q (q (q (w 0x3a9c19283630106 0x3bfc37743258106 0x18e46d38a750cbe 0x241c51786d70c76) (w 0x1cda368c6f70d62 0x19f46d34d53967e 0x3566787874e8cfb 0x34ea6f4c0ff1a6a)) (q (w 0x1a42041c083064a 0xe42d7840b052e 0x17e42ca8d1d064b 0x145c75885589dff) (w 0x305453b873703d2 0x34d43588a2f119a 0x18cc2598eff111e 0x1c042fc86af068e))) (q (q (w 0x148c25c87f10eae 0x16643368e2911ee 0x3bfc4474eb18a0a 0x1abc1a38eb101fe) (w 0x3ac62fc87010c66 0xc962fc83250b59 0x3a9c04186a51d61 0x20c31987011dfe)) (q (w 0x28bc78d8d3a9d4f 0x20c75385fb0c66 0x1a9448d40838dee 0x1abc46d8f171d4f) (w 0x20c49186050e02 0x19f631d867c8107 0x368a68bc5e51a2d 0x2c4c7314da38a16))))))) (q (q (q (q (q (q (w 0x142c7324b138a16 0x91c021806c9ccb 0x142c44a4eb196da 0x3c5e24680c89dff) (w 0x3c6e6d386670701 0x1ac46698aa51349 0x3c7e19385c899a7 0x199477883ef0d5e)) (q (w 0x298c0f783cd0be6 0x298e29185470aae 0x3c6a790c6671b4d 0x168a791c3891206) (w 0x3c8c2ee862f8c5e 0x28141888797102e 0xe2478d4f2583de 0x1ac4793c6d71e37))) (q (q (w 0x298e5318f2511ea 0x148c36b836319a5 0x298c6cc8eef0d62 0x2b3c7584a63899a) (w 0x157476f8b130f66 0x19947788ba5072a 0x3fc0ee80f30206 0x2c4e2ee81ef05c2)) (q (w 0x334e2a385571b45 0xd8c30e8c2f0619 0x2c4c66986d70da6 0x39940f785dd0d62) (w 0x3bfc4ff8d7f01fe 0x20c3528a6301fe 0xb841b783b694c7 0x1ee4779899b115a)))) (q (q (q (w 0x1ca445a499b8fe2 0x1ca44564b13931e 0x205c3174c2f930e 0x17741b183150f2e) (w 0x2c4c61781ef140a 0x20c4cd84b90a46 0x142c590462f94c6 0x18be2828a630c5e)) (q (w 0x386a40bc66b15ed 0x155c5a98e530aba 0x1ac479385230a8e 0x22f24cdcea711b6) (w 0x298e2ae85650e6e 0x266e4cd8a611141 0x266e4cd8505122d 0x18bc4cd80ff1df9))) (q (q (w 0x32415f82f88c5f 0x1ac0c742bf81a2 0x1ddc55884ba9337 0x1ec41d74ab18796) (w 0x18be37a862e9627 0x18fc2258d771829 0x160c653495392a6 0x1b5a60ac7370af6)) (q (w 0x269445a85231e46 0x4b43528bcb0e22 0x22544a98c1511a6 0x1ac4282850b131e) (w 0xd8c55d4c158bfe 0x309c29186b10dae 0x201c3e3816c985f 0x285c09781290eae))))) (q (q (q (q (w 0x5b625c87110fe2 0x5b262cc6b518b1 0x22ec4678da90a46 0x31041d283a71182) (w 0x30bc2b2855d0d62 0x199c5e448c185c2 0x21dc1c088cf9b4e 0x148c29886d71222)) (q (w 0x254c285887d16a6 0x305446085ff0d62 0x15742858db4985f 0x30544608c2f0aca) (w 0x305674187369183 0x1b5a617c5ff1501 0x1c4452d852304a2 0x232469a812d0e9e))) (q (q (w 0x1ac44a98505182a 0x20c46089ff0bfe 0x39cc4a448c18c5e 0x23024a4c6d90c82) (w 0x29d477848c18dea 0x1b5c36a8df70c82 0x233a60ac87d0d62 0x21f460a83810712)) (q (w 0x33e2467c50b1642 0x3fc4674c158d62 0x230637a88c10c5e 0x3bc445e857b1ca5) (w 0xd8c53a856d1882 0x236c29186d71222 0x233e07f86f50d62 0x254c4678a63184d)))) (q (q (q (w 0x141477e891701fe 0x23042ff86b10dea 0x22fa317c62f0106 0x23062ae85650e6e) (w 0x162c2c6861b0c29 0x1c2c40681550f8e 0x1b5a30ac7b30f6e 0x310477888dd1dee)) (q (w 0xed41db839506c6 0x230430a48cf8d62 0x24d451d8881119e 0x20c49c82e1124e) (w 0x24ba531c62f121a 0x18bc5318cd38a0a 0x33e6032815894c7 0x11ec6238cdb0c36))) (q (q (w 0x37842c5858d0a4a 0x1ecc3db870b101a 0x28ec44088cf01fa 0xb8449389350d7a) (w 0x243453188c11272 0x18bc669862f0106 0x316436d462f8dea 0x205a460c3810dae)) (q (w 0xd641c548179de2 0x1ac45198911119f 0x298e11783a29477 0x31663208e7f16f1) (w 0x309a6bbc2d71cb5 0x5ec1b0416d82da 0xa0453a88a50606 0x309e36c86410c7e)))))) (q (q (q (q (q (w 0x22dc6ec816d0a46 0x26bc55d836306de 0x1ac4170890712ba 0x173463885951a7e) (w 0x36a255dc5d7134e 0x2cfc6228a611dda 0x241c4a98eeb114a 0x29862ca8d3f0d62)) (q (w 0x151c2ab8a1d0b5d 0xcc4a48e270d9e 0x34fc3588dd90702 0x16b2019c1cb0b2a) (w 0x151c2ab85af143a 0xcc5304a1d8d9e 0x175c4d38abb112e 0x20c4db892318e2))) (q (q (w 0x18bc49d89070b9a 0x1ca41b78b888067 0x241c6ec88c09577 0x37641c08c269183) (w 0x148c5c4c6b1120e 0xcc46a856516a6 0x31c44d385951a7e 0x2aec45b85cd0bae)) (q (w 0x248c04189b705c2 0x1f22019c62f1276 0x26bc6f8895d0eba 0x254430d80da8ebb) (w 0x14b4032875d0ac6 0x5b45588df1031e 0x7bc170895d135e 0x2c3206dc9231276)))) (q (q (q (w 0x229459f816d8cca 0x1d7635885470aae 0x1b640e58161148d 0x5860e581391c3e) (w 0x582558c3631549 0x2ac435883a70eba 0x22dc4ce80db112e 0x20c4db82e11576)) (q (w 0xcc317893b1246 0x28745c440db8356 0x16542f48a611a7e 0xb8455d88b701b6) (w 0x24ec4918083136e 0x1943e440db8c5e 0x5862b2812d031e 0x1ed41da83990c45))) (q (q (w 0x15943bf877d101a 0x1dc46a6462386ca 0x10c51387718732 0xdb43118b6d048e) (w 0x188e17081ef154a 0x17a43e4cd3f1711 0x188c4ce8a1d8b2a 0x23542b28b530a46)) (q (w 0x25744d785b701b6 0x26dc1708abb116e 0x18bc49d89230106 0x193c71240338066) (w 0x125c04d845481b7 0x188e31f83d30aae 0xce31780331a75 0x27fa513c91f1321))))) (q (q (q (q (w 0x298651388d51bd2 0x14fc62288c11475 0x254c69f88a50ad6 0x29844ce85950bd2) (w 0x1be435880831246 0x18bc49d80331322 0x1b62019c62f1a76 0x1d763ae86b1148e)) (q (w 0x72c3ae83631861 0xdb402187708ebb 0xedc1da8b6d048e 0x7bc17087b90f02) (w 0x12d42d248c18bba 0x230440888190b16 0x26bc3ae88d50aca 0x3fc44b80e905c2))) (q (q (w 0x16642db8101116e 0x1d764db85dd03de 0x17a469f87d91711 0x20c3ae899d0b2a) (w 0x24ec08088b71246 0x288c1db40838c5e 0xcc0418d3a8ebb 0xcc07f89ff0c5e)) (q (w 0x21ca019c62f1276 0x147c25840839dbe 0x2bec1b080e581ca 0x15dc6b0451f8606) (w 0x1e4e17e87929033 0x29324a9c2fd1c19 0xcf47484a238686 0x29362f78bd29477)))) (q (q (q (w 0x28c220bc6f9082d 0x17bc32e4a318bc2 0x10662c084188cbb 0x1b23dec3bb0f79) (w 0xef43e6406d83ba 0x1f360f28ce6877b 0x3932524c33d1491 0x2d7451c4a618686)) (q (w 0x35609680d49473 0x2012558c3451d91 0x1bdc53b4805810a 0x19f6342867c94ef) (w 0x2b92342ce4915e9 0xcf40ae4abb8776 0x2b9619e8e5682bb 0x189a57ac5f71da5))) (q (q (w 0x184412446278c22 0x36e30980da8493 0x3912441ce491105 0x340634b898d2e) (w 0x2e261d48b88818f 0x39ea4a4c3811291 0x7340634bd383ce 0xe1c6468b8a818f)) (q (w 0x179c5404c278682 0x309e1a08c2719cf 0x347518aab1531 0xc242598b8b002e) (w 0xd046738c270682 0x38746d44aab8c5e 0x18146c34c27988a 0x35863db8a5299cf)))))))) (q (q (q (q (q (q (q (w 0x3a8c54c815f0f99 0x29d43208c3882bf 0xe9c0af8b8b181e 0xc2437a8c011a42) (w 0x18bc26682fd0682 0x1874728415f9556 0x16745a2462f8f6a 0x1d3c50b84bb14b6)) (q (w 0x17d4716459d82aa 0x1bd430586ae8f9b 0x3b32555c15f068a 0xe0436b86db0d6a) (w 0x122c331868e9b0f 0x368e20785b48cc7 0x14326dac0931d49 0x2aac6f4c4cd0966))) (q (q (w 0x1c442918a909c1b 0x161c51388d5025a 0x2aac49d88971c1a 0x2a4634b833a944f) (w 0x173c13082f1136d 0x269c0f4899d0102 0x8a4189831912be 0x2d24511869b060a)) (q (w 0xe9c5308a151426 0x22dc394836f0fe2 0x24ec4838991073a 0x2aac4d782c10b9a) (w 0x289c09c80330686 0x361a1ceca270a0e 0x22c5364a239a72 0xcc51383431556)))) (q (q (q (w 0x3af40e98a9294c3 0x8a40458ed9116e 0x173c4d38a190432 0x24ec1a18a61136e) (w 0xcc16085cd144e 0x23544c88565135e 0xe762cc8aab073a 0xe744ce8b0b0065)) (q (w 0x3b6476e4a619556 0x26bc16085cd0116 0x267453089b714db 0x289c4c88343073a) (w 0x289c2838aab0066 0x289e1488674873b 0x29867398bf71d3d 0x241c3688e5f1b4d))) (q (q (w 0x26dc368c8b10dee 0x28ba549caab073a 0x247c2864837906e 0xe7425984cd1846) (w 0x3c4c44f4b0b9556 0xa8c11886d90b2e 0x42c18d895f041e 0xcd44418acd1b5a)) (q (w 0x26b45ee8e011812 0x23540968897067e 0x12cc26682fd1616 0x1ac41ce8aab120e) (w 0x19946064883824a 0x98c1bd4b0b8b06 0x311c3d587a30736 0x162c2c685310a4a))))) (q (q (q (q (w 0x2f2c1bd4bf786a6 0x1eac3d1839b04c6 0x2fdc2b1855f0842 0x20441da8de106a6) (w 0x1d543ab85bd0f6e 0x247c44b899102aa 0x26bc35e81ab1846 0xb841ce830912ba)) (q (w 0x322a131caab1526 0xed40f683970732 0x225c2de861502c2 0x14c429688b7135a) (w 0x1af42ee8df116a6 0xe74184895d135e 0x23542b28a9305c2 0x2aac491888304c6))) (q (q (w 0x18562ca87c882c3 0x34ec6d58c831439 0x22da3d5c5651556 0x26743d589ad1a02) (w 0x23541ce856502c2 0x2aac491888304c6 0x28247908acc82c3 0x2a7c2918d3b1466)) (q (w 0x1ac45278aab120e 0x33da131c39d0df2 0x303c18d8a2f04fa 0x98c3d5c33f1802) (w 0xbf455589070b32 0x30223e4c6f9073a 0x303c471831b041e 0x2674131833f12a6)))) (q (q (q (w 0xbf455589070f92 0x5844c886f9073a 0x2d0a0b0c8831556 0xe9453a8acd0402) (w 0x173c4d382290666 0x1af417e833d02ba 0x26bc160815d920e 0x2a4c0b08aab073a)) (q (w 0x98e416865682c3 0x1eaa1cec1770389 0x14420a47ab85fa 0x9f61bf827c8f93) (w 0x34ea416c15f1bd1 0xa0453a8333045e 0xcfc17e827d16e2 0x241c019816101d2))) (q (q (w 0x1bc213ec82d02be 0x1a242ac82bd0a2e 0x33ec31985fb1cf2 0x2fa45668661113a) (w 0x239215ec6f70d62 0xcfc17e895316e2 0x2b478b4883920e 0x20b4441827c913b)) (q (w 0x584074803302be 0x179c3328cf284fb 0x3e4450482d8b2a 0x40445748e590fe) (w 0xcc4bf827c935b 0xcc48387aa9413 0x5840af8a091d56 0x24ea3d5c27d0df2)))))) (q (q (q (q (q (w 0x225c75580ff12fe 0x9f60af827d02c2 0x1eac0b080e91105 0xce0af803304fa) (w 0x57e44780f9115d 0x3fc44b83430065 0x9f655581611276 0x3fc44b808b150d)) (q (w 0x24ec0198aab02c2 0x2aac69d827d1556 0x74c54a89a68f57 0x3ba44ce8ddf0b9e) (w 0xb042e680e914da 0x40445b8991135e 0x58407f88970116 0x24ec55589b70066))) (q (q (w 0x40613e87ab1556 0x2aac48386f715c9 0x58407480330202 0xb7416b878c84fb) (w 0x9f40ae89b68f57 0x26bc01982c10202 0x3fc76b41019556 0x40455581611276)) (q (w 0x3aac4bf810082bb 0xcc11a815d069a 0x29c2019caab02c2 0xcc0ae816101d2) (w 0xcc2838eaa8067 0xce55581610202 0x40645e85df1195 0x240448c85d11235)))) (q (q (q (w 0x22c453a887a82bb 0x18ec78c86d482c3 0x1bdc43d865914ea 0x1984343427d8d62) (w 0xaf45f4849d159a 0xaf631986b10dee 0xb0648e85e11355 0xcd2019c6a30065)) (q (w 0x3fc0aa434d8d36 0x21ec7468a749413 0x79c6144a1d8dee 0x17444994a1d943a) (w 0x28d44c44a339262 0x78c0f387f8946b 0x6400783c4949f 0x258c78a4a6d802a))) (q (q (w 0x2a1e34986d694e3 0x2a4e34d83031e11 0x2a561148a750666 0x2a7e49c85d51265) (w 0x200a1f5c7cb07d5 0x4c48387cb89fe 0x17bc13e8017001a 0x3c7c7784aab8066)) (q (w 0x151c6cd866507de 0x1abc35888dd0dae 0x2b961b1836f114e 0x24ac4898971154a) (w 0x2f2e019896912e6 0xdbc45b85551409 0x26dc49d8aa506c6 0x2f2c27f8923133a))))) (q (q (q (q (w 0x4a408383109797 0x27364e68154820f 0x1de41da82b515fd 0x1c5c72d8f0f0f62) (w 0x41c0c7806500d2 0x31c41708aa515ff 0x248c4ce89b703de 0x2fde37a89af12ba)) (q (w 0x2f2c5fb86f51275 0x3c3c3d84bcb9556 0x3006282896697ef 0x2a940f782e115fd) (w 0x26bc4ae899d136e 0x248a57fc5cd0be6 0x24ea57fcaff0be6 0x264257fcaff0be6))) (q (q (w 0x2bfc5e54c0d89f6 0x10c1104aff9556 0x3542110c7270ede 0xd8c1b788770aaa) (w 0x1dbe0198887154a 0xd941b682b50441 0x22343b788948443 0x2bfc44b888110fe)) (q (w 0x18cc192476f9556 0x2b92192c5950e02 0x15ec39b4aab8dea 0x2aac2de812d118a) (w 0xcc41686f51b36 0xb842ca85e715da 0xcc19284ff12e2 0x129c45247378ede)))) (q (q (q (w 0x129c57d4aab95f6 0x34fc555828095cb 0x16b415186b11bb2 0x17a457683d7157a) (w 0xcc4b989070b2a 0x2bfe48f88d49557 0x1cde3b787371555 0x2aae2a185511ca5)) (q (w 0x18fc1408ae51ca5 0x1bd455586d318b2 0x179c3588dd9105a 0x1cdc49188db1226) (w 0x27cc3b785950066 0x1cde01989f70066 0x17a3b7cebb0b19 0xfdc0a3805f80e6))) (q (q (w 0x27040aa49f78462 0x2aae2b2812d0b1a 0x2b9669a89c11af1 0x15ca40dc81b02b5) (w 0x311a2b9c6b111fe 0xd942dc48ff8e36 0x1cde35187369797 0x17e11883f700bd)) (q (w 0x30a61d88d770769 0x3166049811b0351 0x366a679c0ad038d 0x2af267bc53f0a96) (w 0x33a680c5950bd2 0xf742d9446788ce 0x1f344b94d398c7e 0x359445b4d778066))))))) (q (q (q (q (w 0xc3a6efc5931b57 0x23524decab1137a 0x26f26f4c8a502da 0x4946ef86cb0d9e) (w 0x164c4fd46cf8aaa 0x1b2c37a8de8937b 0x162c6bc855d137a 0x1b3c0aa87571022)) (q (w 0x1b3e29185430aa2 0x2cfc3798b691d51 0x34e45c449fb8c8a 0x396c38b81f9133a) (w 0x22dc4fd8281055a 0xc4418781e906de 0x1a6c34e83030db2 0x25744d7833b1522))) (q (q (w 0x4bc46a83a7120e 0x8a4092812d0252 0x36042ae8dc2967f 0x241c4fd82811aea) (w 0xc0c34e869b1522 0xf9c74a49fb8676 0x22dc4fd88d513a2 0x1a6c36c830f06de)) (q (w 0x2754114833b1522 0x311a4fdc1550e9a 0x34540db878d0a26 0x235416b856515ca) (w 0xd9450e83a7136e 0xe543dd83b506da 0x1d343b1895d135e 0x1d5c40887550f6e)))) (q (q (q (w 0x22406347bb82aa 0x2e52063c48310e6 0x19345238677039a 0x15746ba86f31292) (w 0x241c08d80c70b1a 0x187450e89b70d62 0x9b43d440c79d4a 0x20cc0638daa84db)) (q (w 0x5543ab88110ea6 0x96c1e88dea818f 0x7a404485f7082a 0xf9c18888731b42) (w 0x34544e884790906 0x1b644db80c711aa 0x1eec4fd86b1143a 0x1d343ab89d51022))) (q (q (w 0x1b3c27f8b3f02aa 0x31e39b8d770452 0x1b3e2a185511149 0x379a063c251018d) (w 0xa9c140838b039a 0x21cc19d83031bfa 0xedc1d880bd072a 0x148c23c8a0506c6)) (w 0x163446a8061024a 0x34d40ad81550b16 0x8a44de8593120e 0x4a3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,981902380337037398),(3,1805979735667294212),(7,119860593524869),(8,828756900778885270),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(25,16979255381),(28,71335183677961894102401192),(35,132506655113431),(37,84929621543246900267909127),(44,549711270910478348705445650567),(47,1040418935164510343),(54,885524789128048197636),(59,1116976830026424440),(65,74958714018894321384407102),(67,6235476935654773530676),(78,59243748473242993550229637),(82,1711436584052203597),(88,761166618121920597),(89,113260906021007),(98,436900847075950640),(99,419269917567645207752645504915593633144852),(106,26296055177628833498177540),(109,279808000370424893023302664236),(114,117661972979867),(115,968373436358566035),(128,8412471989218493407262),(130,119687567288493311217205314),(131,3209972179398599802899),(145,1134994527406293116),(161,186923151433795),(164,1139543211775533218),(174,1035953269896061033),(175,8486204919017993052181),(176,1139543212379512994),(182,1126026915335495839),(188,9224371956933029240979),(191,8264843990133075779605),(194,10367538570177045381128),(199,31433842382078812268691464),(200,139104395952316),(223,67405731857672160349945996),(224,1139534412461129885),(237,207993875794555024665588318212),(238,548888),(239,138554573168781),(250,1387164214124453908),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(266,810742502202318980),(267,1026915284316102788),(268,8523422683936004055175),(271,89464348038143194538647559),(272,32040297639339025064321033),(281,1035923583082487942),(283,1531274456545304595),(284,4219251282054889266484086431613062),(289,732949363142068955020605325318),(292,279807395833728110513388732462),(294,1153058409308160169),(296,32156604521670420479521520851514217905952938729492),(305,33551602663459632861003820),(307,1085495069048881318),(309,130857119236286),(310,3910993502291873857566),(314,549707644132933932576710770832),(317,277331515939669825596911108140),(318,1139543212447031458),(319,10920940921525658525704),(320,102266259734690),(330,126034501461787381667758092),(336,98967322140813),(343,89464347790445215033270289),(345,10551960975468025602070),(350,76473450466229845163942050),(351,594274089346039146732810502280),(352,1080956277666701417),(353,1153054011261821104),(365,18611342099260499994968268333337944110),(379,1062975419496824969),(387,1139534964968611987),(396,9335097462319832473769),(402,76473745654668521815572648),(406,136904701436071),(420,1121527714425594025),(422,124807321944214),(426,2271899778577775274351287710793772),(429,1135011022027194523),(431,136901949825159),(448,1139514621251829917),(454,136904230830164),(455,138551150149788),(456,1130504673687732372),(457,562996687229329433),(462,67103463518288104782012566),(464,8191196629828961018006),(465,801736952080752790),(476,80273342496835),(478,3763487110841554223108),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1026940575633997924),(487,1459221259950268420),(498,1026937276964839556),(500,1878069770868924493),(501,1824013929413140486),(510,1035945575865442438),(512,111225344864159682556985361),(516,1585335794821341201),(523,139104395993295),(524,9335137987016877424799),(526,1337626270712234020),(527,9445818463007428714545),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,117108659953811),(535,986377388634980484),(536,56494056015493839417948360825565659140),(537,119860593524899),(540,193520556818509),(546,1139543211305844895),(563,67405252188283597323616392),(565,1035950524204638342),(600,981902380739747986),(606,3394583752918306299924),(612,25300533296),(619,175930249445405),(623,67708074096648892068446366),(652,136904633532512),(654,9187550532977523703905),(655,75566202618122521378521275),(692,1117025213370474616),(694,3210003713942242926612),(697,140754468700333),(700,9150589481488032718968),(703,136353737015382),(712,2292174757820739162940200808988716),(713,140754200354985),(715,15436906723),(718,31738029390022012227993620),(732,1819512527466668073),(734,270242367599198228),(735,68725181423645),(775,1842030525804879918),(778,626472621839548233731789791352),(779,1010265462141191375150966882370),(780,1441214007326769193),(781,15089828501747556081668),(784,1711436585125765173),(785,1139536613564719249),(787,309519165997544756919495245870),(790,13429734148748914294828),(791,11843877110563008741424),(792,13429788191944442740780),(803,1080994217999302828),(804,1135039063399170220),(805,1135037413527748780),(810,8043748802220791185540),(811,1648378493358686254),(814,132506655146191),(817,9445818460806728515759),(821,1080995317645164718),(830,1139543212782592162),(834,828761847910023316),(851,218261112012886),(861,1017933926738911410),(865,208915598770235),(867,309519165960709828213360525348),(870,626470504595802700874704461969),(871,9335169515514951745656),(872,1139547061341298808),(878,1157556511042060466),(879,229261395533844),(882,1044961022799618212),(901,3449113),(902,1585320401457291293),(903,1139534965237235890),(904,414377896640167956),(905,186922681524277),(906,1751958533056086060),(907,1823994134176776196),(908,130856582103199),(909,1842008532686258180),(910,959366236768223379),(911,229252201357332),(912,2629913),(913,1540314091997552710),(914,11843318661460032880688),(915,1769972931565568044),(916,1531277205324603421),(917,193529012559964),(918,66527433310268),(920,3318025),(921,15089616805076205092868),(923,76473081297127651217694740),(925,3350797),(926,3481873),(927,3547409),(928,14352044320389790793794),(929,1044962120431952038),(930,1585320401457242127),(931,614081130122138649675026276472),(932,25994340227052891329839108),(933,3318039),(936,4612140932572992086084),(938,3514649),(939,3547417),(941,3318043),(942,436900846270644272),(943,3514653),(944,3547421),(945,3383583),(946,3547423),(948,3252517),(950,3350821),(951,34156213156237184156172336),(952,32040297639329678275895302),(953,14429282388),(955,89464348029139843910148101),(957,2892073),(958,3481897),(960,3547433),(961,14499618272979467206722),(962,12876304794493026664514),(963,1783483730447679532),(964,14942340130748496445506),(965,1711436585461653564),(966,1842030525603495980),(967,8117535783463230546077),(969,117110136447109),(970,1387177410411536409),(973,207261498900500),(975,33852911673054519103692804),(976,108312969494662),(977,3350845),(978,207993875794555023565875363844),(981,1842034377115516977),(982,435579043897361968613270922093486078681105),(988,3547457),(990,3689691126247949647876),(991,68725651234847),(992,3252549),(993,3318085),(995,1261054627659587589),(996,8560226107788530868359),(997,1121476580557750356),(998,139104932913321),(999,13134824933800324931652),(1000,3252585),(1001,279249566853939220),(1002,75566645376010738036424871),(1003,3318097),(1004,9335169515514481582200),(1005,1711543788650594349),(1006,1950105370647273477),(1008,136905372786917),(1009,80273342496875),(1011,194067829268500),(1012,187470893776944),(1013,1126004373065261210),(1014,126458199482454),(1015,1950105371452669977),(1017,4612172460519632535612),(1020,1085495069049110694),(1021,70125593703468927250366550),(1022,756685010740740136),(1023,1026900988382969956),(1024,136905372786869),(1025,954843394345042004),(1026,9298240002965606924421),(1030,3514721),(1031,1134987379439861884),(1033,229253879308365),(1034,3449189),(1035,9445872508401847091374),(1036,120410953269398),(1037,544992731194359816),(1038,1080944183911415920),(1039,111225344837124888237309997),(1040,963850593599782998),(1041,2990417),(1043,1035908187637710950),(1044,846777897163399315),(1045,684627416702812184),(1046,136904701681871),(1048,175930249535519),(1049,3481969),(1050,1008886589873487968),(1051,1153060609606656188),(1053,810728206269186100),(1054,4422080338314117699579800034803847),(1057,940890047122979238019804659749),(1058,1445708812404367385),(1062,1387164214124421140),(1063,940903649198728926824843747388),(1064,66497856775239681491239059),(1065,176477790969876),(1066,1387164214594281513),(1071,138548934582325),(1078,15385147565158326566997),(1080,86441664455166845994090518),(1085,139104396042430),(1089,9150616484390676627576),(1090,1878056573977665577),(1097,7748348669620493910163),(1102,7637672709877039988872),(1103,139103389237426),(1106,1117012568181407864),(1112,139104395632813),(1113,10330568516986596392967),(1120,1072090230086712597654138069023),(1121,711649014467035166),(1127,860291444757594268),(1128,13577312602189103489072),(1132,127008962699433),(1134,139104932700348),(1136,1878060425221546020),(1137,1116976830361927800),(1138,6198808653876867432469),(1139,8855405520568055570473),(1141,9298244508218461790415),(1143,307042076661112988414421516332),(1145,68727060791341),(1147,76473745654667421699965096),(1149,1711436583582441549),(1151,2292174757820739162940198124306436),(1152,1035953266741813289),(1154,1116968032187777040),(1156,9150242661430939549736),(1160,77380587633869427217891501),(1167,16980385951),(1172,828760199515095190),(1179,139103322226878),(1184,68725181227028),(1186,76171551124778208997392574),(1188,626473226191728006767756697757),(1190,208915598712877),(1192,123314344747336099095494722),(1193,125906229338245),(1194,8855464075059792781364),(1195,9298240002412830990441),(1197,8855464092651978825812),(1199,1116972980930379896),(1201,1080990362527146085),(1207,6789212564924643311646),(1215,139103321890973),(1222,1008859096579031064),(1228,8264956580677139873888),(1229,31433842382078812268691473),(1233,122113314174700370147098665),(1238,8486204891529061244949),(1240,138553901154391),(1242,49187358565167906820731697376048496644),(1247,1040433780048076967),(1248,2892057),(1249,828761848849604741),(1250,104465954152598),(1251,37782916828106975731023932),(1252,8523332619641111781512),(1253,3416421),(1254,3468379737509561810964),(1255,3579060201952221798408),(1256,12618009843414641926169),(1257,1387155418501259289),(1258,3383639),(1259,3416445),(1260,436900847075967036),(1261,1589839395522650204),(1262,563009333559541852),(1263,563005485268844621),(1264,154485410668564),(1265,131401304367238),(1266,1071984270166614182),(1267,596757225156261413453569450134),(1268,6936791021115222950025),(1269,56826191963905616159858828),(1270,169328347684889),(1271,9150598491985956544632),(1272,139104932954332),(1273,98964100251700),(1274,16711360596),(1275,127004264505479),(1276,8053751832),(1278,15100747896),(1279,8053850136),(1280,8560320698775009263749),(1281,262472003637517751443241058334),(1283,1589822351347335190),(1284,1261054628464893974),(1285,138551283908638),(1286,3121461),(1287,111225640025578959729721392),(1288,7932847631706153353351),(1289,101166211129494),(1290,101167016435862),(1291,3416405),(1292,436900846606131229),(1293,1044962122311188649),(1294,139104396042409),(1295,1044962122311327910),(1296,2892097),(1297,633901773564535889646083891357),(1298,34088887427092),(1299,111225344864159680141066285),(1300,229251731456020),(1301,3449173),(1302,176473294159880),(1303,140754468831420),(1304,1657391190910001193),(1305,8486529193585601749044),(1306,8486529217774857560160),(1307,1445688469291827220),(1308,6678505075586893078685),(1309,127005741097110),(1310,61151627840759840220177423281523654704),(1311,9445872508951536042172),(1312,262470492037476332793191841836),(1313,1139543212245631172),(1314,1085498914319466658),(1315,594282856124500891624589729940),(1316,1139531664151879837),(1317,614066016483033818049145937940),(1318,132506654990502),(1319,132506722295971),(1320,175925082054687),(1321,21476401200),(1322,1711436585126027349),(1323,101715093651496),(1324,12819243173),(1325,3416373),(1326,9445872508949925167261),(1327,270245116378267668),(1328,549697367230418014353709252753),(1329,1040429382202810518),(1330,382843355278901268),(1331,10268639318),(1332,4169401056555014791185),(1333,8855464059666629992472),(1334,124809201172684),(1335,1071984270166769833),(1336,1080990369707925609),(1337,855785096015585430),(1338,12819202210),(1339,1139543209560785053),(1340,89464348029142593159110694),(1341,1387164214124249093),(1342,29319845709414273399365657),(1343,3514709),(1344,139104932921528),(1345,1153060607593250925),(1346,3449209),(1347,1153060608063275196),(1348,69521019982594984262156422),(1349,9335052421375286984858),(1350,1819512527466643500),(1351,139103322153148),(1352,138001461330070),(1353,8560329680132989329570),(1354,8560329682881768399010),(1355,85838345315539249942134796),(1356,12349366422),(1357,4612172464368527114300),(1358,563003283292266521),(1359,8855473082259047522356),(1360,68725651185700),(1361,270245117921886228),(1362,4169419057209629024276),(1363,1711436584387518493),(1364,176475643224084),(1365,3579060207449779937300),(1366,3121473),(1367,1261030437329993745),(1368,1157562008935407766),(1369,4169419057209629024294),(1370,209460992057380),(1371,954842291477291049),(1372,2629929),(1373,32040223973969267557703684),(1374,1044961022799683748),(1375,563003285439946777),(1376,13540387581146570522690),(1377,140754468847838),(1378,1085494518689226902),(1379,32040297639337375192899590),(1380,76171182117838041390874820),(1381,623994324093810174514053849224),(1382,1139514621721690274),(1383,3449129),(1384,3023145),(1385,13614165527149926465572),(1386,3579091736498750930966),(1387,208923115102268),(1388,9445818464106941358256),(1389,229256563753020),(1390,563003285909930044),(1391,623994323909329235074650570885),(1392,169880721203220),(1393,229256563884092),(1395,101167217803412),(1396,194069977014340),(1397,1139531116677685405),(1398,1139538264443338957),(1399,132506655170775),(1400,9445818463007429730480),(1401,229254349103172),(1402,1040455771085996201),(1403,140754468847806),(1404,169333179719700),(1405,137454121795771),(1406,563003286044246076),(1407,1139547060267057182),(1408,208924121587804),(1409,6789203556077598482594),(1410,563000536660877337),(1411,1261037034399776787),(1412,9445818464106941382829),(1413,1040445326664917137),(1414,137454927200415),(1415,136903559659604),(1416,138000387637410),(1417,228702579818544),(1418,139104194666718),(1419,563012082606768169),(1420,68726724927536),(1421,8892344075504718184593),(1422,563012082606710825),(1423,1585329197751713809),(1424,810733705034899477),(1425,1535796199658586172),(1426,563009333223923732),(1427,113260906135695),(1428,1787965337157812228),(1429,68725651185684),(1430,208915598770229),(1431,64079267108596195745497141),(1432,208923115102300),(1433,562996686222467094),(1434,1261030437330010129),(1435,1531292599292960836),(1436,153941761531924),(1437,1711436584052170821),(1438,21476286526),(1440,1531305793096949828),(1441,103366442524836),(1442,1387155418031357977),(1443,119996218156275477900419097),(1444,3547445),(1445,1031427681110368429),(1446,136901345706132),(1447,54407860551667615931891737),(1448,1261037034399662085),(1449,436900847076155412),(1450,124807321796758),(1451,563009333559468052),(1452,175925014814737),(1453,14610298737421724516418),(1454,851279847053607069),(1455,563009333223718960),(1456,3023201),(1457,34156139369260889183748144),(1458,76473819184912146277613718),(1459,141303955292272),(1460,990912328638914717),(1461,1265544484197007380),(1462,10920981453922841731110),(1463,136901815607429),(1464,828761849185280148),(1465,71333560125763489279221905),(1466,136901815607460),(1467,136901949825174),(1468,9335097462319832473764),(1469,102767254987942251570307092),(1470,4612068840340310900756),(1471,1751936540138848260),(1472,67102393472023290916814995),(1473,154487558414356),(1474,140754200363177),(1475,68725651243056),(1477,9335174022960722018466),(1478,163279154626568),(1479,1531277205324406804),(1480,72845455256526777146785932),(1481,228704928907344),(1483,137454121820307),(1484,1044962122311188615),(1485,1135008823070654488),(1486,959354142341644435),(1487,9445732860525622345887),(1488,235299515310100),(1489,626472924403076057561709273233),(1490,139104932970718),(1491,186926976696405),(1492,1711436585461653596),(1493,563003286044188725),(1494,175925887311889),(1495,77380587593332631719485585),(1496,9335178533710396661980),(1497,140754200363189),(1498,13614165527149926465544),(1499,1531292598487195668),(1500,1531292598487195673),(1501,72845455265533977341075592),(1502,1044962122512515238),(1503,1121523316177813639),(1504,963857191877664901),(1505,66497856833787026402869393),(1506,70126220789195641760039074),(1507,1117010915222388856),(1508,126454038454296),(1509,14905446626656480796713),(1510,140754468659359),(1511,562996686692261913),(1512,1121528813870366817),(1513,5132011720998753298403897048744084),(1514,7342632901535245418628),(1515,137451705065567),(1516,1071984270167023791),(1517,11363757328497979400212),(1518,99516943638678),(1519,85837127803408787481796628),(1520,1121524414547886164),(1521,1040435979876712623),(1522,75564874335441879278280861),(1523,846777897163235461),(1524,9445872513900143747260),(1525,140753462124734),(1526,1022420481855627428),(1527,1022418282630906004),(1528,9445818459158669033647),(1529,1080989263015518249),(1530,1040432680938946695),(1531,1445711009280237588),(1532,7674638256169192398983),(1533,1135011021691650204),(1534,8449437547608159715461),(1535,9187518981388429557812),(1536,136903425523796),(1537,101167217893526),(1538,132506654916774),(1539,8191183127276483240086),(1540,828761848782536854),(1541,138553901154425),(1542,136353737015392),(1543,9445872480361213501602),(1544,1535760461839237140),(1545,954848893111279751),(1546,5192923325413974309105822640357533),(1547,1004420928631373854),(1548,132506655170758),(1549,703177749932507118923143110676),(1550,66527433310256),(1551,9445818455308029493410),(1552,1135033560404377661),(1553,12148007065),(1554,1387137825308483604),(1555,633901773896617818122308255906),(1556,14906410425567597281333),(1557,132506655170729),(1558,279807093712985176152765308945),(1559,139104932896952),(1560,32988905996324),(1561,118209849475231),(1562,846777897163571333),(1563,1747442840008957956),(1564,139104932954300),(1565,31433842382079911780335624),(1566,237500686311444),(1567,34156139369260889183723568),(1568,139104932839614),(1569,186931204554819),(1570,140754468716734),(1571,123314603042287727034376258),(1572,64079746868077093224218708),(1573,111225344864159682825683021),(1574,1261023840260128773),(1575,1585320401323122719),(1576,111225787599528250737033264),(1577,1878069771674361948),(1578,111229993457177056514539565),(1579,1603338648727035949),(1580,66498779238544706290983045),(1581,175929444237353),(1582,175934544945193),(1583,1657386792460812336),(1584,9335097462319832539309),(1585,1126021966526472382),(1586,3023129),(1587,1585335794821480533),(1588,1126026365982359730),(1589,66527433293872),(1590,1153060606586691772),(1591,563003286044188692),(1592,1117018059497611305),(1593,1531277205727518788),(1594,7674638256169058181253),(1595,1153060607257723039),(1596,1585320401255964703),(1597,75566055012632637669105814),(1598,1261054626988498963),(1599,136353871233108),(1600,1080994217999442092),(1601,995348850271756308),(1602,9150589481488167305336),(1603,1585335794821480477),(1604,1387177408666705956),(1605,307041168527758110209454997532),(1606,103366442524835),(1607,154487894032464),(1608,3579091732646768836616),(1609,70126220933327874010955926),(1610,1585329197751697485),(1611,408554369103544751602471739409),(1612,1878069770600489028),(1613,175926021627933),(1614,959366236432547868),(1615,1585335794821406800),(1616,15385147569556574478372),(1617,563012082606612509),(1618,9150553403207352852573),(1619,1080983771162443888),(1620,1010265461698437987236408148034),(1621,103366241058964),(1622,139104932995241),(1623,139104395968671),(1624,1071984270166999255),(1625,25568968752),(1626,277330608654923736974124138512),(1627,851249056633888809),(1628,1643868844672458756),(1629,139104395968702),(1630,139104396099806),(1631,136354877866071),(1632,1135029716073283614),(1633,118209849499807),(1634,1603372184301797477),(1635,1153060609002741965),(1636,139104194642110),(1637,1135025313731870844),(1638,208915598762076),(1639,72845455265533977341075596),(1640,940932357460450251106844975108),(1641,136901278040116),(1642,9445818460808339390640),(1643,33853944789819434383802372),(1644,208915598639163),(1645,168797668150216573936684183442075429158916),(1646,1040432680939151519),(1647,64382089111547529435299997),(1648,175925887344657),(1649,132506655146199),(1650,1585320400517718047),(1651,139104932995256),(1652,132506655056041),(1653,12986944727637142265879),(1654,132506655146182),(1655,13023964332519596982357),(1656,12544240884268098854917),(1657,67103020796430335752716433),(1658,3088737),(1659,9335065932723455115348),(1660,1261030437330010119),(1661,9445872513900143747292),(1662,1080989266169765993),(1663,131404995559591),(1664,127008962683044),(1665,13577312604388730871825),(1666,4169450606599229636625),(1667,105016045478050),(1668,263407994123715282749315435502526718220154642180120607),(1669,68915560935102388437680260),(1670,62870636653085369849487496),(1671,9335178527112722612397),(1672,990912328840544404),(1673,1153058409979633848),(1674,1585320400987488287),(1675,1085497268072390820),(1676,1139547611097505976),(1677,136905372770488),(1678,1121526065091354820),(1679,9445818464107209556049),(1680,8486358059002610696360),(1681,1121527164602982497),(1682,9445732866023583219874),(1683,9445818463007429894320),(1684,1031425481885720733),(1685,8449437547608159789189),(1686,13134590746619634556964),(1687,1531276106215890964),(1688,1126026915805282482),(1689,1531292599292960835),(1690,1261055726500126740),(1691,12544222866020157857817),(1693,16644882519),(1694,42540184500298837219520936209307394198),(1695,127558852821199),(1696,1153058959735447774),(1697,1153054010859184318),(1698,169330495365149),(1699,70126147096801536703266948),(1700,1153054009651085471),(1701,9335178530960543547549),(1702,1783483730783207455),(1703,130857387729111),(1704,139104932823228),(1705,9445872512798148518008),(1706,237502900961340),(1707,175926021529617),(1708,1265567024185417748),(1709,1950127363832848409),(1710,9335137996365948010660),(1711,71637304344289428509073540),(1712,28724158512),(1713,71335183677961894706487477),(1714,169328347684884),(1715,77380144857966262831538351),(1716,229256563695693),(1717,127008962322565),(1718,1071984270166909094),(1719,1135039063399170237),(1720,1711436585126035509),(1721,72845344589573134576918664),(1722,1126026915335233695),(1723,9335092949370530627671),(1724,1585320401323089951),(1725,101167217819798),(1726,8560329682881567031432),(1727,136904633532440),(1729,77380587633858429014261917),(1730,139104396026076),(1731,77380587593326032367927453),(1732,136905372795064),(1733,136905372786872),(1734,27918278760),(1735,97867676246166),(1736,103366241099924),(1737,125906229469332),(1738,8523224517305122979973),(1739,175930249560117),(1740,126459139768420),(1741,981901280825409620),(1742,72844459150362295791755409),(1743,77380144799411770892746909),(1744,127008962560169),(1745,1062977070777532553),(1746,123709689569415),(1747,1153060608801079458),(1748,77380587633858430155210914),(1750,6789217068525815013509),(1751,8560068465856640852101),(1752,208915598639149),(1753,131957436235919),(1754,74959267587870612826202232),(1755,1022438075987951764),(1756,12752191651),(1757,544992731194376212),(1758,7464798320405253631385951831597073),(1759,68725987065885),(1760,1040435979876712617),(1762,10551960982613777358867),(1763,2150175607069896720337864199553028),(1764,8523427187534893187208),(1765,8781650096413811916950),(1766,3023169),(1767,1531292599292960788),(1768,1261055726500126728),(1769,126454441107486),(1770,1031445275242807444),(1771,1044962122310951047),(1772,127558852845743),(1773,8781695141205238923414),(1774,131957302001805),(1776,1585329197751640141),(1777,130857387729065),(1778,8412679160296561352741),(1782,8892402627796626940069),(1783,19948751844240868136501252),(1784,436899197473169428),(1785,1008926177124515936),(1786,9445872508952140120269),(1787,9335047910074916995096),(1788,77380587593332633129058480),(1789,4612122914322164924436),(1791,8744747577974843482260),(1792,99517547618454),(1793,8707908163811694452869),(1794,103915929854108),(1795,13577312604388730724400),(1796,8560329705974398263431),(1797,9187334327205899813014),(1799,1126030763625906338),(1800,8117526774614708363397),(1801,132506655170726),(1802,1153058959735447742),(1803,89464347790445215167488017),(1804,1319609671501783044),(1808,1950106469487812616),(1809,1085497268072390852),(1812,89617714692196),(1813,104465954152614),(1814,139104932921513),(1815,229252201357348),(1816,176475643224100),(1817,981897982156111924),(1818,2535563670948496279326199804018734),(1819,21476401329),(1820,855785095612850311),(1821,1531270603892400133),(1822,76472970796814341418229908),(1823,1441181021038223381),(1824,1135026966690889852),(1825,1035947774888738918),(1827,1085493419445690537),(1828,101167217795220),(1829,1085493417432424617),(1831,1153043562746863769),(1833,981897982156013608),(1834,77380476912862689488027807),(1836,6641539518845151330325),(1837,1819512527668027438),(1838,8264952076524132671509),(1840,9445872513899338105005),(1841,8855247886883912065045),(1843,1261021641035620359),(1844,2150158270771006118244576347389983),(1845,72844643581776435227148424),(1846,5131994375935408803559223275454609),(1847,2150158270771006118244577152696351),(1848,125906699329705),(1849,105014904504479),(1850,77380587516763741875585182),(1851,139104395952301),(1854,981897982155915292),(1856,8744801638765108428936),(1858,2535563671855448907461402672087084),(1859,9335178522163913654445),(1860,72542338380399187759144983),(1861,9298190446327275421798),(1863,111225344837137533896097839),(1865,8523224517304854429828),(1867,7305671841799350550630),(1868,619027450555899340452879679642),(1869,1008893737839919200),(1870,15089819494548301324294),(1871,549697972062271710891632468118),(1872,93098061459254595310223364),(1874,1116980128896811128),(1875,126455112196136),(1877,9150287705672744869909),(1878,1035908187637710935),(1879,467996952005378106702003716232),(1881,633901772937351095292698001564),(1882,4612122918174616682527),(1883,140754200338601),(1884,2150158273491163044391430960373764),(1887,619042563678369192688057835670),(1888,129757741392005),(1889,34156213174255431157792848),(1890,126458870366295),(1891,1585329197751697425),(1893,262463237929012188374643032068),(1895,17181909161),(1896,1044936280432255139),(1898,1071983718196207782),(1901,175929444253713),(1903,508960090515554321),(1904,633901773822790251698073624663),(1905,633898146676441623361836490925),(1906,13577312605488510992431),(1907,15053475467550016503874),(1909,1153060608331341983),(1911,3726656680787848798228),(1912,140754468593854),(1914,1076464776895651990),(1916,12544258903614410760212),(1917,1139543212782575778),(1918,136900472274968),(1920,1040457421158686757),(1921,1044961022799421573),(1922,8412724196295184293984),(1923,8855464099249048592480),(1924,70126220951326327857029282),(1925,8412526037911579992116),(1926,8855247895680609230900),(1927,1878056573507805204),(1928,9150296695277598482455),(1933,9445872503451293073565),(1934,9445872513898667016349),(1936,9445872503450353631394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b21c5cb391561 0x1b2c367858b0aba 0x36bc4af416d8a46 0x21cc2fb805f1e12) (w 0x1a6c18183050906 0x163450e8d8f136e 0x96a02fc9070452 0xa8c14e86cb8bee)) (q (w 0xa7c36547a98452 0xa043d486d90532 0x1ac46c78d750606 0x4940b6805f0aba) (w 0x56c0aa88d500c2 0x9441c589071a6a 0x296c3aa880d0f62 0x35dc11480c70f32))) (q (q (w 0x1f344c8405f8e6e 0x24ea02fc73700be 0x17e39b805f0f9a 0x2bfa063c7030b25) (w 0x25ca0b6c0c7025a 0x297a128c033151e 0x24ec0b6825106c6 0x17e39b805f018e)) (q (w 0x31e151829d04b5 0x1be40e085731e41 0x1a8c02f416d8a92 0x70672d830e80bf) (w 0x9461b383731519 0x309a1c5c0250b49 0x169635886f90aea 0x17c35187cd112d)))) (q (q (q (w 0x43c428405f8e6e 0xc5414283b68d97 0x15546c1470386da 0x5400c83be8e6f) (w 0x1ea61f183dd0866 0x20423ddc3d9077d 0x33e23e6c0c30e7e 0x2ac45c24851825e)) (q (w 0x38fc12349bd8bea 0x1d543be87b713f7 0x366a502c1590ea6 0x1a8c4c84a1d9e3a) (w 0x2ac635188b6951f 0x15542b98f210e6d 0x13ec54745738d62 0x2b9635189728e6f))) (q (q (w 0x297239bc0330e6e 0x3dc5584aff94ee 0x8c43dd84ca9563 0x2e7419a83390d3a) (w 0x1eee1d38db90aaa 0xe046a580c70c8d 0x37541ff83d10e86 0x17dc2aa86b10996)) (q (w 0x31e2aa84cb081e 0x2f0259fc3d10995 0xe040d481a7037a 0x1b8c333809f0676) (w 0x17141fb83c1114a 0x12a42538a1b1a7e 0x17dc063869d0d32 0x241c2b985550452))))) (q (q (q (q (w 0x7346168872818f 0x31c430e8a4703de 0xe044a48d4b133a 0xf64265869d19ba) (w 0x155435887bb1d4a 0x31c49189b7120e 0x396c0328716837b 0xed41db81590732)) (q (w 0x31c23ddc7b90eae 0x19450285cd0c2a 0x274468a847b077a 0x4b43dd87f71022) (w 0x248c17081bd11aa 0x16dc26680c7069e 0x155407680fb01d2 0x1a8c4db895d135e))) (q (q (w 0x31e39b805f1562 0x6f65f286450501 0x31e01980c715c9 0x241c45b86f70ae5) (w 0x31c02f80f70d46 0x27ea063c03315ca 0x9f21dec7b90f02 0x160c5d24573949e)) (q (w 0x109c2c246158cca 0x13fc06345858846 0xe0446e8a1c8e6f 0x1ac44748eeb0c2a) (w 0x18ec4b846158dea 0x39d44088a751182 0x148c2a389691af2 0x3c6c61c86d7182a)))) (q (q (q (w 0x164c4898c010b0e 0x23a44b685b7099a 0x185446286f50d62 0x31c02f80f7114e) (w 0x169202fc7370066 0x154471940c78a92 0x1856351893a8b4b 0x150c2d2473780be)) (q (w 0x24ac27f87368b4b 0x39b239bc05f0066 0x14d452047bb839a 0x1cdc35188969183) (w 0x1cdc019888709fe 0xb8417288628e6f 0x281605380c893f7 0x297a50ec1ef0b45))) (q (q (w 0x2dac0ad4ab181ee 0x2ac61b78ab095cb 0x358a5b5c56b1a81 0x346451f88f70d26) (w 0x23de2fc863319f6 0x2e8a219c4330785 0x2c2453a4a3f8cc2 0x2e563c485b89713)) (q (w 0x38425cec5350b1d 0xbb41404ba387b2 0x10e021806c97cb 0x1b617085e118d5) (w 0x1ff25cec47f1739 0x2fe60e68c7517f2 0x30062aa811d1c79 0x1d0a29ec7850a79)))))) (q (q (q (q (q (w 0x1a430d4743845e 0x30560348c4c8f0b 0x26aa613c06916a1 0xb641db4a319462) (w 0x12347294c4d86e6 0x14a46234cfb892e 0x268268cc58d0b16 0x33d43554d3990f6)) (q (w 0x3ec076871a9ac7 0x288e37b8a229aeb 0x35de30183d70829 0xcf41c28b031599) (w 0x7e41c54b0385fa 0x180c55e41f996a2 0x1cb41ca8db88717 0x2d4619e83631606))) (q (q (w 0x3a41008b391251 0x2d446c88b43191a 0x169a5a8c33d05fa 0x2d422d3c023004a) (w 0x2d46355884b0eae 0xd8c2c7841f076d 0x18cc6c28be90a46 0x212c3dc86f70d62)) (q (w 0x225220fc849101a 0x22d2646c88f0baa 0x2da26c0c8af0baa 0x51c19d4b69894e) (w 0xabe17182ae9b07 0x375a6c8cc571915 0x1b626d5c6990bee 0x8c46c14daf889a)))) (q (q (q (w 0x8a419e8e2a9b07 0x11b6236866a9b73 0x2a4427282c70b82 0x370e37786f10d2a) (w 0x26844d58ce912f9 0x1a842ef85db123a 0x23644cb4dd78d46 0xb064d582c10bb6)) (q (w 0x26cc580852f0ee5 0x24d269cc97d1a72 0xc9c4d98b2d1696 0x18442f28e13083e) (w 0xec41b188fd14ea 0x107e1ca884b0f72 0x265a160caef0581 0x338a160c2c11bae))) (q (q (w 0x268437f8d410d26 0x20cc5188b4b8ade 0x1dca6ebc6ab108e 0x212c3ab815501fe) (w 0xcf412b47738d56 0x24741678229040e 0x1844d58a3118be 0x1d5c41981591696)) (q (w 0x2684355884b108e 0xcf475783229697 0x317e17e8229040e 0x24745188aef0005) (w 0x564074806118be 0x211c3ab883302aa 0x2d2c4c586ab1096 0x22443f18773126a))))) (q (q (q (q (w 0x49409f8145029a 0x25f44d082c111fa 0x2244276896c8ee7 0x26cc58080030a5e) (w 0x28c469c8161083e 0x210442389d71066 0x24746eb898b0d56 0x25f44d088fd1476)) (q (w 0x107c50e89969123 0x275c4198a311a72 0x1aac42088471396 0x26843088dd71316) (w 0x17dc2e3441f92fa 0xcec34d88fd87e6 0x172250ec91d0452 0x17dc51dcc930dd2))) (q (q (w 0x24741148a1d07e6 0x1dcc4488935083e 0xb064d0897d0582 0x107e4d784f512f9) (w 0x191a160c6a10582 0x23742d582a30cfa 0x2ecc6078b751872 0x107e160841e8b57)) (q (w 0x2cb233ec5f30b85 0x1a944b247738c3a 0x25aa46ec96b1123 0x177433a4a1d8d4a) (w 0x373433b4b018c3e 0x317e35189649697 0x34e60f281e70d3d 0x24b26ebc05d0675)))) (q (q (q (w 0x23b26efc92b0066 0xcc6cd4de78d46 0x9425f4de9800a 0x20443ab80fd02b6) (w 0x2da2012c807142e 0xfe42e14b698a8a 0x840aa4deb8cca 0x33643c3402182b2)) (q (w 0x15bc49b4dfd8fb6 0x383635886d8926f 0x17660c805d1c25 0xb5616a82d71969) (w 0x14dc401878f0035 0x18c200dc5230a5e 0x312a3c7c78d104a 0x179c2d84c4b88fe))) (q (q (w 0x384e35489f89c23 0x35f20a7c0dd029d 0x2b2a70dc3450bea 0x79c2e340318062) (w 0x23b41f98acb83c6 0x15f42bb8e329c3b 0x3896351892c9c3f 0x389e43e850b120d)) (q (w 0x345a715c2e10ff9 0x129469c4d178c66 0x15bc58a44a58d62 0x38fe1bb872c9a73) (w 0x391635184f71041 0x3936009800d002e 0x394635886f717d1 0x11be23784751b95))))))) (q (q (q (q (q (q (w 0x39347134dcb838e 0x17ec55e487d90fa 0x2a9a713c1e703c2 0x7843724aa7941a) (w 0x1b962d7864903ce 0x33263788cc90e11 0x79c0f082710dc9 0x393631286c08dcb)) (q (w 0x3435184a51041 0x344af8013002e 0x1fba72bc013002e 0x1aac41d884b03de) (w 0x17dc3fe85cd0006 0x1a8c70e85e90ffe 0x3400b86a111f2 0x395c474887d0026))) (q (q (w 0x4c00b800d12be 0x1aac57188408fdf 0x5c006895f0bb6 0x1fbc485861f0026) (w 0x395c1b183209caf 0x3a40f081e511be 0x2384185878a9caf 0x395c355884113ae)) (q (w 0x1fbc48585db0c3e 0x4c00b800d12be 0x397e29386c09caf 0x3fc40184e91bcd) (w 0x3996009800d002e 0x79c1eb8ad70b65 0x79419083631216 0x213c57945b383c2)))) (q (q (q (w 0x275c2d988e90a5e 0x17341b186ab1082 0x399446f86e50642 0x3a443e8e5711ea) (w 0x79c0f081e50cda 0x344af87ef1216 0x209a0f3c013002e 0x1b942f485b38d42)) (q (w 0x344af87ef0cda 0x213e47a8013002e 0xa474cf0f1b19 0x1ff447488df0d46) (w 0x213c2ed887d0b32 0x5c006895f03ce 0xcf454c48e98026 0x20ec1ca8d9691eb))) (q (q (w 0x55409288f50676 0x1aac42587b90eae 0x176c43e81e303ca 0x1fbc48581e7109e) (w 0x4c00b800d12be 0x17fc37241e591d2 0x3b4404482fa83cf 0x13d441046e584ba)) (q (w 0x3401987ca8fdf 0x1f2e0f28013002e 0x78c0f082710dc9 0xb840c7427184ee) (w 0xdc45ba88de84ef 0x9c2372c1e106c6 0x2c5c46d860b068a 0x79c3ff890b0dca))))) (q (q (q (q (w 0x3400b866d03ca 0x1f2c70e41e78026 0x1fba138c1e50be6 0x9c441381e50d4a) (w 0x5c009800d03ce 0x79428288f083cb 0x9c6351895e83cf 0xeda372c14b1b1d)) (q (w 0x13bc47847cb85ca 0x79c4af8de703ca 0x7960098017001a 0x20ea0f3c14b14c1) (w 0x212c3ab8a0916a2 0x292441d47ef8d56 0x149473e8a4106ca 0x162c386847b0a46))) (q (q (w 0x494272855d0b1a 0x378427b882b0fde 0x257c3558849101a 0xf041dc87e309ea) (w 0xb5c16e83b10786 0x37cc1da82e10ffa 0x10bc212842909de 0x13a440147ef83ca)) (q (w 0x3a5a3f7c7ef109f 0x23a60f283c10baa 0x17344748e2d1149 0xed417087fd0fde) (w 0x79421784250852 0x175474b87fc8fdf 0x257c474c6ab0bc2 0x2a140f283c109ea)))) (q (q (q (w 0x2b223f7c7ef0f66 0x2a141e686ab0b9a 0x319c297880913b6 0x1394274855d1006) (w 0xf0c1e083bf078a 0x13bc6f9880f0cda 0x79421784250852 0x39c471583b49013)) (q (w 0x276c1b187b9079a 0x6c2c589d91022 0x10bc2128429077e 0x2afc42748f583ca) (w 0x37cc3f7880f13b3 0x10bc212842909de 0x19bc3604a4983ca 0x2a1440686ab0b1e))) (q (q (w 0x1ec43d987b713ae 0x37844ed87fe8cdf 0xb5c3fe8a411ce2 0xed4418836305c2) (w 0x13a4401866f0762 0x23d447985610ace 0x230c524883b0036 0x13dc41588090296)) (q (w 0x37cc1df83b90fc6 0x10bc212842909de 0x19be3f7880f03ca 0x19bc3f7c4f51149) (w 0x794212842f0852 0x23d663c8ca88cdf 0x944eb8e4d079d 0x23d440389db15d2)))))) (q (q (q (q (q (w 0xe646a6878d0f82 0x20240a588c3072e 0x1f8c35e801b11e6 0x20ac33783bf0772) (w 0x10942148df309ee 0x200c0f284ef085e 0x227a00dc95f09d2 0x13d400d47c185fa)) (q (w 0xf141e187c1101e 0x2764415401b83ca 0x10a42778df309ee 0x20ec0f2842f084a) (w 0x3c041e648098036 0x176c5a287fd104e 0x36ec52d85e10baa 0x200c50480ff0e9e))) (q (q (w 0x109421483bf09d2 0x6c41d81e5085e 0x20244078c4112be 0x49426e866f072a) (w 0x163463c85909013 0x1ee45a4880d0e06 0x3fc474884b1092 0xee43f184e91006)) (q (w 0x109421484ef1be6 0x157400d883b085e 0x16044618399072e 0xf0c1e0880909ca) (w 0x10a43f7866f03ca 0x20ac0f2842f084a 0x3f438b401b89ee 0x1a8c00243b981de)))) (q (q (q (w 0x10bc21284290036 0x17fc564466f83ca 0x229458e83cd0bff 0x10bc1e2866d0cde) (w 0x7942128429077e 0x13f445243cd8d7a 0xf3440786a31bd2 0x1094214801b000a)) (q (w 0x1ffa1e6c1e5085e 0x203c2ff852f1dde 0x200c6f4882b01fe 0xf1433684ff0a16) (w 0xf346f9801b077e 0x79421784250852 0x10bc00d800504e2 0xf360f284250852))) (q (q (w 0x10bc00d86a50009 0x3a5c0f284250852 0xf343fe81e50782 0x17cc36e86ae879b) (w 0x2c94401467d8cfa 0x7a45a680e909fe 0x205433e88271a5a 0xd0417e8ba910ae)) (q (w 0x22942ff87ff0c3e 0xefc1e2866d0cde 0x10a421783c30782 0xf3441d81e5084a) (w 0x14146f943cd8d7a 0x10bc27f88030a5e 0xf340f284250852 0x10bc00d800504e2))))) (q (q (q (q (w 0xf360f284250852 0x1a8c6f484ff1149 0x6c00283cd101e 0x7942128429085e) (w 0x17fe24b8414879b 0x112410a802f0829 0x112656485ad0546 0x19be349844b1b5d)) (q (w 0xc34187810303f9 0x45c41041fd86ca 0x4ec410467d8216 0x3c1e646dd826e) (w 0x369400c87e3994e 0x1cc50247ef8926 0x15b607f856c9013 0x230e3648aad18b5))) (q (q (w 0xac41cd48e986ee 0x3b40f781068737 0x276e5c6824693b3 0x2f6a502c5330b1d) (w 0x1cc20a4a4981ee 0x399c1734a8587ee 0x1c9c38b8791025e 0xedc1d882b1151a)) (q (w 0x162c22d848685cf 0xd6c0d447278b1e 0x165470841a18342 0x19422187bc8353) (w 0x56c0ca84bf046e 0x1d543af8a7f182a 0x37c1e0423781f2 0x1bfc66a40df806a)))) (q (q (q (w 0x353416883b486b7 0x20c43ed8b470f0e 0x201c3dc875713ae 0x160463388bf1022) (w 0x14bc49a89270aba 0x1b046d8862c897f 0x2ab66a683b48f23 0x1ef42cf859b0481)) (q (w 0x12dc4eb8d690d82 0x37f41da82b5142e 0x3bc40887b90f02 0x285c25c83b90b72) (w 0x275c66c8935124e 0x23ec0824ad78a5e 0x214456b858f18ce 0x249c1a784f5125a))) (q (q (w 0x14bc0a88235126a 0x2ffa56bc9d70f8e 0xed415c89331602 0x1ee441987870d4a) (w 0x314408880b06ea 0x12dc08287bd18ce 0x336449a83b90b72 0x12e40778b2913ae)) (q (w 0x35a44938a170a5e 0x12e40778b2915ae 0x249c496850d10a2 0x1f1c2c384b302a2) (w 0x2ba2286c52f142e 0x14bc47d858f1676 0x2b5e57789329017 0x3a574c63d15e1)))))))) (q (q (q (q (q (q (q (w 0x26fa32ac65507da 0xc6447e883b060e 0x2a7c2ca8d6b1c12 0xc1e2e689551e1a) (w 0x2d218cc2e10edd 0x1a9449648fd8596 0x13fc27a8dde937f 0xb241404a9f927a)) (q (w 0x5340a2883a95e3 0x7c407e818e95e7 0x2d4629d88e89677 0x1a4434782a715e1) (w 0x1134018468f86b2 0xc610585af0b62 0x2bc659a8483191d 0x280a5c6cbeb0a39))) (q (q (w 0x1e3447a4bdb88f6 0xb8e1718e1691eb 0x24ca5f5c6351c45 0x7ec4704bff8d42) (w 0x1e1c49887690c3e 0x19b435e8831100a 0x243416b82dd126a 0x2016074801d05c2)) (q (w 0x6ca23ac47511f9 0x29040b281b3872e 0x16342ae85671516 0x143c25585471bc2) (w 0x125c24f8e33125e 0x24f40658479091a 0x36ec5908093100a 0x249c6f7812b007e)))) (q (q (q (w 0x1d943dc8841126a 0xb741678849101a 0xb94432808905ae 0x1d5c63e82e1121a) (w 0x24ac44086ab1096 0x159c2104805803a 0x24bc2878de10b1a 0x123424b849f1c66)) (q (w 0x24c38d80cb08f2 0x56c0ac8b210256 0x2400e8475100a 0x21244068935124e) (w 0xb944328089059e 0x1d5c63e82e1121a 0x220445f86ab1096 0x358c2c744759256))) (q (q (w 0xe2e105838a893f 0x201635184f71259 0x2102470c4e91c49 0x9c0ad48fd98a6) (w 0x27ca013c067017e 0x18dc71140bf8966 0x323e14b8a949883 0x28843e54ca784be)) (q (w 0x2d1c4864a219d8e 0x2a7c350893a9953 0x285c59084b899ab 0x387c6a04d2d9082) (w 0x389457783069ac7 0x363635e8a9f1276 0x1bdc32c8df51ac5 0x389418385cd0d62))))) (q (q (q (q (w 0x28cc35e8a9f1276 0xc1e35e8a9f1276 0xc1e1838d8d1265 0xc1a519c4ef125d) (w 0x1af454f893b0d42 0x2a7c402893a860f 0xa455d48058d7a 0x363625b84b91ac7)) (q (w 0x369640c832f0d3d 0x19945768e330956 0x353c2ca85e90b8e 0x2a7c49d8e2507e6) (w 0x13926d7c6b10d7a 0x34b2197c69d065e 0x2ffa696c8a30a62 0x1af454f893b1b5e))) (q (q (w 0x1cae291872a9b5f 0x1e8401a85a51b6d 0x172412d84750cca 0x5341148a1b1d2e) (w 0xfcc2db8307028a 0x1af454f893b1c4a 0x243404485f7059e 0x52c172886505c2)) (q (w 0x1af454f893b1c4a 0x24ec0a58e2488eb 0x322a2d2c6bd153e 0xe5c1cc86f318aa) (w 0x20cc1da83b7072a 0x212c42380f90f72 0x13a449586ab1b76 0x36bc4988307126a)))) (q (q (q (w 0x1af454f893b1c4a 0x169445f84dd0d62 0x3894092888108ea 0x4fc35e8a9f1276) (w 0x1af454f893b1c4a 0x1af454f893b17fe 0x322c0c18d2c88eb 0x155c71944dd926a)) (q (w 0x1bcc69686651c1a 0x22fc33a85810c3a 0x24ac26e83990572 0x5441f984e91032) (w 0x24bc62b836306a6 0xedc1da8395126e 0x272c42388330f72 0x11d4355884b1082))) (q (q (w 0xc1c6d789310d62 0x1af454f893b1c4a 0x1af454f893b17fe 0x2a7c470893a89bb) (w 0xfcc5ff45a58d7a 0x389470f8c5589ca 0x11d435e8a9f1276 0x335635e8cd498af)) (q (w 0x19bc63686e11961 0xfcc2fb89c909ca 0x19bc66a89328cdf 0x11d47128c57092e) (w 0x22435e8a9f1276 0xb9443282e1121a 0xf0a337c36309ba 0xfcc6d589c907aa)))))) (q (q (q (q (q (w 0x237c24b8cd51266 0x2194170890d0112 0x19bc25684dd05ca 0x1af454f893b1c4a) (w 0x24cc2fb8dea9393 0x12ac4e48e3319aa 0x24ec712866f0d32 0xb8448686bd153e)) (q (w 0x66474c466f89ba 0x32c06783810132 0x123423786691a5a 0x1bcc34e84ab1c66) (w 0x1ac446f8e1f18ae 0xb3c23a85a51256 0x2194170890d0112 0x389449b892f05ca))) (q (q (w 0x11be35e8a9f1276 0x36cc1658dab0169 0x26c06880cb039a 0xb2e24b84230112) (w 0x228e4518b21171d 0x1bcc0e68b2709bd 0x26c16580d10196 0x24bc1ca80891146)) (q (w 0x39a2165c4970846 0x162c45f847b0a4a 0x249c2ae85810b1a 0xb2c62a8de1126a) (w 0xe5449b892f08de 0x2194486866f0e5a 0xb7416b82e505c2 0x285c40684dd059e)))) (q (q (q (w 0x54435588411092 0x24ec712866d060e 0x24ac35886bd153e 0x2202165c4750b4a) (w 0x32a2165c2cb100a 0x1152183c881124e 0x2ffa04fc3d5013e 0x1af454f893b1a82)) (q (w 0xb2c49c86f70d62 0x37d432c8bfe88df 0x24ec16589390dee 0x2ffa23ac6bd153e) (w 0x11bc70f84750bde 0x1af454f893b1c4a 0x32f2165c2cb1272 0x79a237c65f0afa))) (q (q (w 0x51419b41e7839a 0xfc46bb4475860a 0x157c6c643f180f2 0x12a408784ca89bb) (w 0xa1c1da44cb87ae 0x5e635b817889bf 0x38d222fc45f1481 0x20c41da83b70732)) (q (w 0x19be37b8cc68b4b 0x1bbc6d482c91585 0xb2c49e48058d62 0x27265228e0e9147) (w 0x22a226dc4db0de5 0x1152522c88901ee 0x3b2a04bc3df012e 0x2ca21efc1270256))))) (q (q (q (q (w 0x1c5262ac1270256 0x261262bc399072e 0x10fc3de4c6d8d46 0x2e6221fc4bb0972) (w 0x29d428f4ca987ee 0x2f64164833a9963 0xd646584bd9845e 0x5c17e85950676)) (q (w 0x12b4254869504e6 0xc9c18e4cb181c6 0x621acc2fd06b2 0x16bc22686490cba) (w 0x27141bf83170b62 0x1a5413985950a3e 0x12bc07184ad0952 0xc5c1ac8cb0862f))) (q (q (w 0x2c4434f431781c2 0x5c2ca82fd062e 0x229a18bc27304f2 0x1adc00c435986ee) (w 0xc84070869f1a7e 0x16c42d7844d054e 0x16541178281041e 0x32c618b801705fa)) (q (w 0x38419d86e70d3d 0x32c42e282fd01ba 0xa9c19040e18b2a 0x26ea658c20f0b5e) (w 0x37641404cbd98da 0x5c18b80e11962 0x240a070c2fd0b2a 0xc5e0f081e51a2e)))) (q (q (q (w 0x8c4663cf030781 0x16542e285c303c6 0x2b3474c41e381c2 0x1ac43338a7501ca) (w 0xbf42ca8c61113e 0x32a43d040e583c6 0x109c3248ac90b5e 0x1654588869f0962)) (q (w 0x196407280e105fa 0x32a41df40e583c6 0x83c65885b1006e 0x78e07082fd0b2a) (w 0x16c66340e581ca 0x3941178bd90b8e 0x39607082fd0b2a 0x39444fc1e51c51))) (q (q (w 0x240a072c5b70b32 0xefa5ecc1e51c4e 0x84c630c5b11402 0x17142e182310782) (w 0x3945ec80e10b2a 0x33561e6881c998f 0x16c2630cc610426 0x1a7c1078cb1098a)) (q (w 0x16c19d86e714ea 0x165463082310b8e 0x3945ec80e105fa 0x2ecc13844c5998e) (w 0xf5c41085ad0cfe 0x331c2628ca91e06 0x396070859501ca 0x19221fdc3fb1731))))))) (q (q (q (q (q (q (w 0x16bc007837f0cb6 0xdc3d083e10642 0x20721bfc595077e 0x16c4109801b0cb2) (w 0x78c14086bb06fe 0x171c2e18acb045e 0x3941fd80e105fa 0x38607283f30b2a)) (q (w 0x1c3a072c1e51205 0x28b462d41e38956 0xf86351892286ff 0xfee10783850641) (w 0x9b2262c6a31111 0xb74136465b85a2 0x4ec5fa469f85ae 0xbf45b889288d77))) (q (q (w 0x43408c8cd48dcf 0x221c01988888e1f 0x244c0198914903b 0x3862f480e0945b) (w 0x24ea565c7a90b59 0xcc4c14b719c4a 0x357c0d44b9992e6 0x179c2ca87a91596)) (q (w 0xce417e834e8f53 0xf8448a4cb18676 0x31061eb8c4087c3 0x1b24158843b1481) (w 0x1f6c66c83b70762 0x331e4288b288563 0x1ae47844d2d982a 0x17bc5274d5f8d26)))) (q (q (q (w 0x23e20f2c1e51206 0x2c6a0f2c1e50d42 0x304425d490383aa 0x293e52780e49823) (w 0x1b7267bc54919ed 0x78406f46dd827e 0x16ae37a85aa81bf 0x1e3a6bbc5831b95)) (q (w 0x341c347478f8c22 0x29860e68a608d1f 0x1b9a15ec5fb0579 0xb7c4cd46e79c92) (w 0x41e07681069337 0x2df2134c26905a9 0x1a459d42d581f2 0x9a613482da9677))) (q (q (w 0xac216dcccd1bf9 0x174446542b1999a 0x17444cf4b7d919a 0x12741ad4d8d9352) (w 0x36ae2ea89a89b53 0x36be46685d511a5 0x372e44c80ff1279 0x37d61b884b515b5)) (q (w 0x77e0ef8dff0341 0x358a6d5cdab1371 0x358e25b84b9199a 0x2daa5f5c3d317d5) (w 0x26a25b5c6ff0d6e 0x29d460f4dfd8bb2 0x38261ba8ce09bff 0x358a0f2c1e514e9))))) (q (q (q (q (w 0xaec2e24d639ad2 0x1f8a708c6931622 0x2fea70bc17702e6 0x1a8c4dd4bfb84de) (w 0x144628886c49c3f 0x1b16050863d08a9 0x16c2142c2850b45 0x24a2711c5e907b6)) (q (w 0x17a450f4e27827e 0x13f44d34a1f8b2a 0x25ec019896b0d46 0x36dc2d844fd89de) (w 0xa021f1c20b07c6 0xc0c1a68a731c8e 0x9e417c4a73866a 0x217c5594e2984e6))) (q (q (w 0xdc01a85b1133e 0x1ec4dc81630226 0x203c2dd865913c6 0x1a5c1828233161a) (w 0x2854603821b00aa 0xe9c0e3834d1426 0x21d22ddc9250272 0x72c0e888b914d2)) (q (w 0x1bf45b385bb1326 0x387a2ddce1f068e 0x16ee2dd8e4f068e 0x1bf62bd81cb0739) (w 0x261242fc0f91171 0x26cc05849e38d4a 0x2ace70b81a294d3 0x2dea603c06b1875)))) (q (q (q (w 0x63c3a781e9142e 0xd04373418f82b6 0x26c25bdc0e91b96 0x13d44f14e2b8be6) (w 0x38ce2828e1e93c7 0x21443e381290f79 0x285c38584bb1412 0x2e4a3dec7b10f66)) (q (w 0x186c21f8c47142e 0x282442887c70252 0x190c5644b939be2 0x285c25d83c71a3a) (w 0x147c1408b930e9e 0x14b43de8c5b06c6 0x166425984cd16a6 0x162433b47bd8b2a))) (q (q (w 0x309425c8de111de 0x296c50b88331022 0xb843a787530eae 0x285c4038de09727) (w 0x4a430d843f0842 0x2e4c50488510f8e 0x22646f887bd0ac6 0xe9c285893d1b96)) (q (w 0x242c4b089b301c2 0x199c3268599124a 0x387c69186591372 0x34725c9ce331326) (w 0x1adc720864307a6 0x38d6416890b1622 0x264c69186671726 0x35825c9ce1f1c66)))))) (q (q (q (q (q (w 0x372c50487bd0eaa 0x4b417080e1127a 0x242c4b089b31132 0x199c71a86591372) (w 0x264c2b28e1f1a46 0x2e4c46b850b1c66 0x1ef670f85cd124a 0x2e3432c8ee314e9)) (q (w 0x2d9c6c58b938cb2 0x1ef44cf85dd1372 0x387c71989931216 0x1ef64d885cd124a) (w 0x1f7630d87dd0fe1 0x26c22ffc3d30bfd 0x387c54f83411a26 0x348e3368e1f16ce))) (q (q (w 0x296c60c884d133d 0x1a941f3874f1352 0x2e326b0c9cd02aa 0x34f25c6c6fb0cb2) (w 0x1ae472084951612 0x1bc4376857b0d2e 0x34f61d38d491216 0x38d635b857b0ddd)) (q (w 0x1f2667f87c90465 0xc0c14082f315d1 0xf1c43a87c90676 0x242c0f78a651336) (w 0x2d52532c495124a 0x18d41e985ad0f92 0x390424a8a65133e 0x2e3469e86611c6a)))) (q (q (q (w 0x181437d83a71a92 0x49409688d714cb 0x264c44c8dcb1ac2 0x348c18487bd1c66) (w 0x387c2858e1f124a 0xf542918454971b 0x494091829b0e22 0x299424a8ae90c7a)) (q (w 0x22646e58d491c82 0x16ec1d38dff1c6a 0x15742b288d716ce 0x264c4858605171a) (w 0x19b470f87bd1c66 0x387a1eacd230612 0x20a440745bb9c56 0xd8c54288b916de))) (q (q (w 0x2d4c2de84790a62 0x2bc443a82e11556 0x142c44c8925025a 0x387c2dd8a9f0682) (w 0x26e471989930aca 0x2f046854a6587aa 0xbf41a080e916f6 0x299436f874e950b)) (q (w 0x13340d58a851a6a 0x2a7c070850b1132 0x217c2de46df9c3e 0x48c5b7836316ba) (w 0x235c66e8a15024a 0x26e4170890b0dbe 0x226449282fd07aa 0x387c54f83410a16))))) (q (q (q (q (w 0x378475c41239362 0x4a438b81c08dbf 0x194c40889cd1692 0x11ec18c858d08c2) (w 0x1ef44b089b30ac6 0x38cc4c983d51372 0x1a4032812301fe 0x276438d41c1924a)) (q (w 0x30fa18ccabb0842 0x37c418c852d0882 0x1b7c504431981fe 0x1fc450b8757100e) (w 0x1a40e083190976 0x1ef44b089b300ca 0x37c449289b905c2 0x38cc4c983d501fe))) (q (q (w 0x16540c741c18246 0x70413b81ef133e 0x26e417087bd01fe 0x249409185bb07aa) (w 0x142c44c41239362 0x48e70f8123031f 0x63c70f41c194d2 0x7062e681c0831f)) (q (w 0x178c16b86510ced 0x1f440fe8a4111de 0x1edc082876d0e06 0x16244a88a5b1066) (w 0x1d3c3a987550a5a 0x25844d98a090e22 0x48c11a8e1f0d52 0x158c0c780ff1be2)))) (q (q (q (w 0x203a0fece331326 0xc61a683050062 0x38e40fe8125066a 0x7042b288d7074e) (w 0x267c4c989b9068a 0x7f671981231c3e 0xe9c50a8e390061 0xc6092812d11ae)) (q (w 0x273435283e71d15 0x48c1a281fd0062 0x267c0c780ff0382 0x48c4d980b11c3e) (w 0x26f4092859c8063 0xc405885cf1352 0x48c70f89b31372 0x26a2018c18f01fe))) (q (q (w 0x387c1a289e31b16 0x97a018c0310246 0x387c54f834b0452 0x48c01880870b9a) (w 0x29646be40b19366 0x21c2e680b11b72 0x48c54f834b1366 0x29ba058ce1f0062)) (q (w 0x2c42038db90dc6 0x26cc043824d0b9a 0x48c0188a9f0696 0x16b2018c9b11c3e) (w 0x3462043c3d31d02 0x2ca438d80b1820a 0x13b465e41238f4a 0x2fd4605418f8a06))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c6d6810b101e 0x261409f890b1c4e 0xbf40c789750062 0x7f62b387888383) (w 0x7060a88b9b0381 0x2612126c56716b5 0x63c4ba803109f2 0x1b1a0c7c1c11376)) (q (w 0xc7418f836303d2 0x3844bd41c18c3e 0x3c2c2ec8ad68633 0x136a281c2351e1a) (w 0x319c2ae832f19fe 0x228c26dc697046a 0xe9c26d4589866a 0xb6c18388bf12de))) (q (q (w 0xed416888a30a5e 0x275c42587570f72 0x1aac424880d1082 0x8d40a8834f0a06) (w 0xe542c442db9276 0x1aac424880d05b6 0x8d40a8834f0a06 0x13a449542db9276)) (q (w 0x12c42842db85b6 0x3f474e861b00ca 0x12e43ee8dfa8097 0xed415a82b70096) (w 0x10843c48a410b72 0x327a025c55f0ac6 0x29fc403885b014a 0x35a440340a5942e)))) (q (q (q (w 0x29425b8437193e 0x24ac4968ddf0062 0x162c2868806814b 0x1d5c4288b29020a) (w 0x3bc0528927126a 0x24ac01884b901fa 0x137215bc92d1bbe 0xed452082b91602)) (q (w 0x2f443db89390fb6 0x16e442889330eaa 0x24ec3c48b290d4a 0x15742b1855f020a) (w 0x204441c8c670d46 0x249c49a8cd9056e 0x12e407e80ef014a 0x24ac4968ddf0062))) (q (q (w 0x21446e38c66856f 0x217442d8757101a 0x12e407780fd056e 0x377c0188927126a) (w 0xade052892b125a 0x133c2108e9d02a9 0x336402585630abe 0x216c3ed885118ce)) (q (w 0x29fc3dc8757100e 0x29415b87f1142e 0x24d44958ddf0062 0x56a025c92d124e) (w 0x2d7a052c1550f0a 0xade16c83750c56 0x157c2108c471409 0x192a183c6170ac6))))) (q (q (q (q (w 0x1aaa154c2a908a6 0x1d0461b44cf9e1a 0x1376470892a89b7 0x1aa45b8852f1465) (w 0x140c47e86aa8a07 0x140e45185dd09ba 0x2fa286c12d06fd 0x12da05fc92b0a06)) (q (w 0x14bc02545899d0a 0x14bc669459d8966 0x228c281893b017e 0x140c282893a8b77) (w 0x24bc27a804a8bc7 0x12cc44085bb0bc6 0x142c281893b017e 0x2ab2025c5031276))) (q (q (w 0x2d1c6a640bf968e 0x29043e18cd08a07 0x12e221bc437151a 0xbcc5f243b98772) (w 0xb64659894c8b77 0x281c6bc45e386ea 0x1bec2c946178aca 0x10843168a548b27)) (q (w 0x13d44df462b904a 0x243409289bc8c97 0x142c44089f30b3a 0x24bc54f84f50d52) (w 0x194632589330a0a 0x20ec329c2031b29 0x26f454a8e390282 0x237c1a283a70452)))) (q (q (q (w 0x24cc2ce890d0c16 0x22fc28588810c96 0x27cc29786510c2e 0x24bc54f84f5125a) (w 0xcca328c6a90a0a 0x29bc34d8b850dc6 0xf9c1a282291436 0x182c32589330ca2)) (q (w 0x27cc440859d121a 0x141449784f50a16 0xcea2cec6a9153e 0x2645c8460b93ca) (w 0x19465a38b5a8c97 0x2dc230ac59d0c29 0x194c74946c78b3a 0x4646f80110452))) (q (q (w 0x9646e4829d05ed 0x36842f58a95040a 0x51471242f78452 0x2a54329883b0dbf) (w 0x4417b85f70432 0x8a42ce893b11be 0x167436f893a8023 0x194e1f98a3a8433)) (q (w 0xc1410c833b0d8e 0x389210cc5f70452 0x32a434d833b0ca6 0x167449d82290bee) (w 0x1b7c0a68b708dbf 0x162449546df8b3a 0xf1c1ec82b908ba 0xed436186750cf6)))))) (q (q (q (q (q (w 0x285c4eb88330076 0x210442380e90f72 0x24d43558dbb1096 0x24ec165893d124e) (w 0x1934305445d8b3a 0x20cc1da8675072a 0x212c42381250f72 0x255430f86ab08ba)) (q (w 0xa7449c8ec11262 0x96c73582cf0536 0x1b7c41d8203010a 0x237c13982830432) (w 0xb2c49e85f70452 0x295c440859d1276 0x24b2008c2350022 0xfcc2ae821989a6))) (q (q (w 0x199c3a18e0f07ce 0xf9c10c445d91be 0x383c537855d09c6 0x2a4c19d81251abe) (w 0x4453a82290bee 0xb5c21b421991be 0x19cc2d0847b05ba 0x13bc30f892f0cea)) (q (w 0x24e436388d91262 0xd4410c864d0cb2 0x2754419845d0502 0x20fc42389cb13ae) (w 0x249c49a86ab1082 0x167449d82cb127a 0x2a4c19d81251abe 0x4453a82290bee)))) (q (q (q (w 0x389210cc01d11be 0x10de2ce893b19d2 0x236400d89550431 0x1854496814d028a) (w 0x2a4c19d84371272 0x237c2fb801114ea 0x46114859d1276 0x163a10cc4e10675)) (q (w 0x2c4457d44378a6e 0x12fc440445d8502 0x11c2b7892f09ee 0x24f44958011121a) (w 0x11e424f44bf8596 0x3b1c432807f082a 0x17a4277892f07b6 0x44486804b1262))) (q (q (w 0x33d42ce893b07e6 0x13bc497852f099e 0x24f425f89391e1a 0x442ce893b0596) (w 0x1704379404b9256 0x13a402544cf89ca 0x319c497404b8d8e 0x1b1a270c55d0ade)) (q (w 0x1c22271c4b3097e 0x28cc2ce85870596 0x1b1c0258af31b86 0x138449e458989c6) (w 0x1aac424880d0596 0x138c78686c70b12 0xb2e008859d1276 0x220449782db1961))))) (q (q (q (q (w 0xb2c49584ed09ce 0x1674363804b15e6 0x24ea025c011121a 0x3c32165c59d09ba) (w 0x24b425986ab097e 0x167449d82cb0d46 0x12cc25f42db8022 0x24ec16586a3125a)) (q (w 0xed417089390b3a 0x243416d884b0f72 0x46008804b072a 0x2ffa025c2d10f0d) (w 0x462ce893b0022 0x32d2165c2b10b1d 0x4b426942db91f6 0x254c36e89c4897f))) (q (q (w 0x260c350831889a7 0x1bc4683868c8633 0x142b8865f091e 0x18cc5f4853f0a96) (w 0x123e35888ed1762 0x25e226ec87b12f5 0x15c400244e18bb6 0xa426d44e38ad6)) (q (w 0x13b6298897489cf 0x32122b8c0930195 0xe4400845898afa 0x342c0858cd48723) (w 0x261401889748b3b 0x46c0878cd48c17 0x1b1e5538a488c2b 0x1b7e2cf844119ad)))) (q (q (q (w 0x33523a0c6a11349 0x37fa3c2c14d028a 0x1a8c3f647bd8ade 0x1e6e07f879a8fa3) (w 0x349a3eec6a31151 0x13c19c47ed8bf6 0x17bc70e483b80a2 0x2196351897a90bf)) (q (w 0x10ec24388230c59 0x18b60c78898890f 0x208e2978537114d 0x1392440c6a312ed) (w 0x10e429e48a38caa 0x22fe35189788a7b 0xdc401c861d1185 0x8dc3db40398022))) (q (q (w 0xeda46fcc5b11b3 0xd944e948e19696 0x3adc3418af491fb 0x231a341c595068a) (w 0x221a486c8a9039a 0x1ea400c492793ea 0x16545cb86b7105a 0x12bc69847a981c2)) (q (w 0x38c705492b8d6e 0x190c53a845d042a 0x641e98d1d0352 0x16544168dd91256) (w 0x335418280e10bce 0x179c2ca8ca901c7 0x1bba182c7e101ca 0x136426a83350d5a))))))) (q (q (q (q (q (q (w 0x11745888a750d3a 0x13562f385951bb2 0x22544dc8abf12e1 0x2afc01c887e89b3) (w 0x117201cc0110a5e 0xe459746ad9bb2 0x182c68e82110c3a 0x13d41ed8e2309b2)) (q (w 0xc1428584ff1ad6 0x442f385950fc2 0x319433b403981c2 0xc161708483155e) (w 0x7341da8503118d 0x20e445487b90eae 0x238433b836f06da 0xc1443482e11286))) (q (q (w 0x2d1c486482d81fe 0x250c3ab8b4913da 0x24343f884ba921b 0x11fc23d8abb16b6) (w 0x3c28782bf105a 0x250c00e83ef0806 0x259407f830510d2 0xd8c28f42bf8c9a)) (q (w 0xa0447086b5073e 0x171c20a822f08f2 0x28b440e82e1057e 0x844017861d09ea) (w 0xf6c7118d1d0542 0xc5c28e864d0b32 0xe42f38aed0e6e 0x38c07080110b2a)))) (q (q (q (w 0x179c6548039062e 0xe42f38e2d0b2a 0x190414f8c3881c7 0x179c2ca84d516f2) (w 0x107c0718981062e 0x38e01c80e10e6e 0x179c07183471501 0xc92071c4ff0072)) (q (w 0x38401c80e3195a 0x38e2bd839c8073 0x264a108c69d0431 0x1ea466a42198a0a) (w 0xe4c4b383dd15be 0x442f38595078e 0x6a210cc21901c2 0x16545df82190892))) (q (q (w 0x12c210cc0e10bce 0x109c22e800b09fe 0x6a456482a3042a 0x39407085951a3a) (w 0x8641ff85e71bb2 0xe427a85051116 0x86628289768353 0x25da0d4c50b0351)) (q (w 0xa7e28489f50066 0x6a414f87370431 0x1f8401c80e109ea 0x1a0c07282f68073) (w 0xe601c83451bc6 0x2bd42038c8f1c35 0xd142fa80e51436 0x1a6c1a48dc08353))))) (q (q (q (q (w 0x6a61a285f50352 0x29bc2038ca71c35 0xd142fa80e50352 0x1b2c1e641a98452) (w 0x153c36d429f98b2 0xafe2af89dc8543 0xf3217bcb1d0021 0x45c08586dd17ea)) (q (w 0xdd43c6430585fa 0x229c01988a8862f 0x33540a38bf4864b 0x33745ae8b6f1052) (w 0xd2617e834101ca 0x2f8c5ae8dbf1169 0x15945c5818f14ea 0x4fc09c898111a6))) (q (q (w 0x16745b78dad1812 0x263c07288950d76 0x2f8a0c7c2fd0682 0x2d7418e4393874a) (w 0xc740748dfa873b 0x39466f8b5d12e2 0xf7627f8970879b 0x3a241e688b505aa)) (q (w 0xbf41c989b9131e 0x3945c580030682 0x63e0c78921131e 0x201a16ac03307b9) (w 0x142c26c43cd910a 0x444c782d509fe 0xe40d48505031e 0x63c27a8980831f)))) (q (q (q (w 0xb561b88884831f 0x222458e87371131 0x18843d543dd911a 0x1ec442e8307076e) (w 0x1e6452d8b49101a 0x13fc489444986e2 0x17c4928abf0963 0xd1c0d4887f122a)) (q (w 0x182a26ac3410022 0x147e02f851d89fe 0xd1c5878011163a 0x153e1a0801101fe) (w 0x2034428871b060d 0x316c3d987b70e16 0x25e402f899f06e2 0x3ec1a3854f132e))) (q (q (w 0x153e1a0801101da 0x250c58e805f12c1 0x422bdc0111296 0x147e1a083470a3e) (w 0x1c2c40680a5060d 0x265c62d87b30f6e 0x4428f8b1d06e2 0xc1e1a383410af6)) (q (w 0x1e5c3be8ac716d9 0xb845fb83b50622 0x2a941b68365083e 0x147e2ee827700ca) (w 0x153c1838de512f2 0x6a401c85b70af6 0xd040088347031e 0xe426a83dd09aa)))))) (q (q (q (q (q (w 0xd040088347031e 0x2db41108246860f 0x1ec43bc8c5b076a 0x88617085dd03de) (w 0x91a183c4f5060d 0x3c3c11040438086 0xf7600180108443 0x2232024c0490ee1)) (q (w 0x267c297850b160a 0x25e427f89690066 0x153e285873689ab 0x13fc1848b1d0c16) (w 0xe40c784f509aa 0x222407f851e8af7 0x13540f785b70a16 0x13fc4b28039031e))) (q (q (w 0x245226ac57b09ea 0xc245a7451f8a9e 0x13fc4898efd0a5e 0xc2426a851f124a) (w 0x239226ac4f50352 0x14bc59280e9073a 0x249430f84b105fa 0x246417e8b8b0726)) (q (w 0x17221cec0e50a16 0x8c41af83f70dc6 0xd8c1ac831d0e1e 0x25a42f98bb3162e) (w 0x3a459244b185fa 0x153e17e831d0a3f 0x373c0748cc51699 0x1b2442b8a2b102a)))) (q (q (q (w 0x177430f854f06c6 0x3e42de454f8a5e 0x494456850b111a 0xb8418e86e716ba) (w 0x15ee17e83930a9e 0x308c50a8b391119 0x1d5c4038d791196 0xbf46e787f1142e)) (q (w 0xd8c2bd459d8a5e 0x153c2ce80e9063a 0x153e01882fd01ca 0x12c22bdc53711d1) (w 0x3945c5854f09fe 0x3945c5851d073a 0xc28588888963 0x1354008839d0962))) (q (q (w 0x6a401c830709ea 0xe541af4003831e 0x4b441a80e90fa6 0x20a44648b6f063a) (w 0x2d44455834916ba 0x13fc28589671116 0x245c072839305c2 0x261c30f897705fa)) (q (w 0x264c019838c860f 0xbdc27a8977060e 0x25da17bc917130e 0x264c019830789ea) (w 0x6a40c7838d05ee 0xbde00185050072 0xd261b780f71549 0x2c744c98737060d))))) (q (q (q (q (w 0xbdc1a383410022 0x63c0018987122e 0xe01c81a90a0a 0x63e07f8a371759) (w 0xdc40c7850b1115 0x13fc4b3803307aa 0x6a611a84a110d6 0x279a17bc6a913fd)) (q (w 0xaa404c868b19fe 0x23c463a80d11d36 0xcb44f34307839a 0x23c42f68e9b065b) (w 0xcb62f6832c868f 0xcb40e186fb1ca9 0x24c06481a506ba 0xbcc2dd8175068e))) (q (q (w 0x23c401c8415060e 0xc2f680330a46 0x166c5964093839a 0x4a438b87750486) (w 0x2324049806102ae 0x1d5442e8d351166 0x22ac1e383cb0efa 0x21ac3cb87991692)) (q (w 0xc542df8b051822 0xdc417b80ff031e 0x16dc4b3803307aa 0x25dc0d48235128e) (w 0xe44c381ef09ea 0xa01cc4ff0006 0xe601c89170b26 0xc01c88010021)))) (q (q (q (w 0x15342a0800e8073 0xe628280388127 0x55e2a385571b35 0x2e4a0bac8850e9d) (w 0x344c01c85ed149e 0x2afc1ee40398006 0x229c08c8c48831f 0xc37d8038834b)) (q (w 0xe61708b008007 0xc20d4c8fb1481 0xc820e1c0331b9e 0x1d72121c3010222) (w 0x6c6f442f785ca 0x152400780150032 0x250445a401b8a96 0xcb61f78b0a860f))) (q (q (w 0x187c4eb88431941 0x1bd440243478a5e 0xe362aa88a886bb 0x10ca1c9c377179d) (w 0xddc454439d801e 0x32414d80a287ab 0x543f140a3819e 0xf243a8429b8032)) (q (w 0x19942be8ac28867 0xe7600a839c8963 0x13561bb88d909ad 0x259228ec7b90769) (w 0xa6a2a0c4ff09ea 0x28922a4c5470aae 0x154414d454b86ca 0x2afc4b2454f8a86)))))))) (q (q (q (q (q (q (q (w 0x2704763455192ee 0xd2c0084593955e 0xcc5db80308697 0x16760018ea68b37) (w 0x1a322f3c29d1c05 0x315458345ed9662 0x159c2108b5b0e36 0x17d661a80108be7)) (q (w 0x33ca310c58318f5 0x23945c746838b06 0x17bc6b646b59142 0x360c1188ed48d77) (w 0x12b43fe46cb87ee 0x1b7646d87851146 0x246a3a8c5110561 0x120c399475d8d42))) (q (q (w 0xc4914733988e 0x17bc6d447719236 0x47608e80108eeb 0x1bb23bcc6a51229) (w 0x423c6c6611ace 0x13d43bc41c18382 0x2ca23cbc0031236 0x4bc0948105003e)) (q (w 0x5540ad8c87152e 0x2e843a788070ebe 0x27823d4c0f70e3e 0x45400847e186e2) (w 0x1f8e50b8dce822b 0x71a3fecb770021 0x1fca0cbc1c9032e 0x42312c47f0c4a)))) (q (q (q (w 0x1f840ad43018602 0x20762938afc9003 0x120631484810fe5 0x38d2314cb6f0021) (w 0x25fc008482d874e 0x228e350896a9087 0x22ce29d83771aa9 0xb5c1ab81ad04d9)) (q (w 0x23cc26b83b102aa 0x1d840c987570f72 0x1d840ca48d986ee 0x42470c53b1aaa) (w 0x83400843838706 0x8061008010841b 0x4218dc31b0021 0x270c008431f863e))) (q (q (w 0x23a64e2801091cb 0x4218ec31d0021 0xc8400843418682 0xc8e19180108643) (w 0x42486c9eb0021 0x43400841198232 0x42e0858010821b 0x42088c1110021)) (q (w 0x47c0084117822e 0x81e1038010823f 0x42495c9e90021 0xcfc008433d867a) (w 0xbf617e8010867f 0x4217fc2ff0021 0x824008437d86fa 0x83e10780108413))))) (q (q (q (q (w 0xd3a109c2130021 0xc2410a434f8612 0xe3e184838e842b 0x421c3c3870021) (w 0x2d0c0084385870a 0x24be5ba8010925b 0x42342c6850021 0x2ecc008493196ba)) (q (w 0x24d65f380109267 0x4249ccc230021 0x303c008493b959a 0x25066048010927b) (w 0x424a5cc030021 0x2fb4008494d97fa 0x25be5f7801092ab 0x42073c0e70021))) (q (q (w 0x22c400841498292 0x106620c80109163 0x424bfccab0021 0x3274008499799be) (w 0xd7e1af80109363 0x424d9ccc30021 0x34ac00849bd9a52 0x1c7638e8010937f)) (q (w 0x424e1c3091a8d 0x2b9c00849c59b26 0x278e6ce801093b3 0x423c9c7930021) (w 0x254c00849e79c02 0x27a61848e0492a7 0x424f5cb650021 0x2f7400849999332)))) (q (q (q (w 0x27d61848e5c93e7 0x2c824ffc3091cb1 0x28e40084a058612 0x286e1848e62940f) (w 0x42414c8290021 0x38f40084a2d9ce2 0x1b4636880109467 0x42441c8830021)) (q (w 0x5840084a379e06 0x17e184805e82c3 0x233a15ec2bd0021 0x2c0c00848cf8612) (w 0x28ee60080109473 0x1cda2d5c5ab0021 0xc240d047378612 0x1f063e080108343))) (q (q (w 0x42373c6e70021 0xfec0084a4998c2 0x1c3e387801087f7 0x77a070c0e10021) (w 0x35ec00841df8612 0x134e26980108613 0x42182c3050021 0x18b400843198632)) (q (w 0x19f633e80108c5b 0x42121c2430021 0x6940084a579746 0x461a38010834b) (w 0xd1e4b9800312d5 0x208252cc5951c45 0xa6a532c1470282 0x2592534c5450aa6)))))) (q (q (q (q (q (w 0x1f542e44a6f8aaa 0x37ac33286930d32 0x25ea1fcc3f90afa 0x260a1a3c3470066) (w 0x2aa462d47d59a76 0x122624487ee9503 0x314a3f7c1e90645 0x2f0c5034a859d0a)) (q (w 0xb9458c4a939262 0x22ce3dc88b2952b 0xc5a4b7c96f0b61 0x14cc312431786d2) (w 0x2a9e3328cc8953f 0x2be2554c33f11d1 0x73c6cf4aad94b6 0xa1614582849577))) (q (q (w 0x2b1e35b85770dd5 0xf72018c0330061 0x1f7445b4acd81c2 0x18d42fd85ac8fbb) (w 0x42421243d387a6 0x1e8c41241098226 0xdbc1c689848227 0x8242da438d86e2)) (q (w 0x335c52a46358c06 0xa844c2441b8836 0xd8c1b783711152 0x2bdc68386888543) (w 0x2cac6fa8c988d13 0x1aa418c47a38a5e 0xb4c747431994ce 0x14a629488c095af)))) (q (q (q (w 0x156c53686331595 0x261454e88888ab7 0x1a8445748c19152 0x2b2e350888e94db) (w 0xff256fc6a11311 0xfc2573c42317d6 0xe744e183c30916 0x17ec1eb8bd90952)) (q (w 0x270e2d9895e87e3 0x100c60c84e90fa1 0x15542a1855a95e7 0x12a4253839c8a87) (w 0x13ec2748880873b 0x2a261a78a888ab7 0x1054028804f0675 0x2be602d8dd695eb))) (q (q (w 0x2bee31b820f0b69 0x19fe72a867f0de5 0x361434384710a85 0x18cc3378a430dee) (w 0x11c627d85fb07ae 0xfc22a1c58304d5 0xe3c3f543f1894e 0x151428b851b1392)) (q (w 0x1f421c7ca750d6e 0x1f4228dc4e91856 0x1f422c1c4e91a02 0x2b9c1c7800f07de) (w 0x854004802f082a 0x13a42fd83d717b2 0xe3e28d858315e6 0xfbe371834f1a41))))) (q (q (q (q (w 0x37b42d686910d36 0x9bc6208637052e 0x2bcc2fd83d7071e 0x146c2c184ff0a02) (w 0x1f421c7caf308e2 0xe3c274851b81c2 0x11ac32f826a871f 0x37b41f786908b07)) (q (w 0x16b42da869b052e 0x9bc7258c410c6e 0x13fc2fd850107ae 0x1743e843ef95e6) (w 0x2304216811b1042 0x156c27485010d46 0x2bd202ecaf308e2 0x15c20a455b95f2))) (q (q (w 0xbac1118079059a 0x2af414082150cc2 0xf5c2ad869b0606 0xfbc53a8af30bf6) (w 0x37c19d405797b2 0x29cc12a824b082a 0x2bcc2fd83d7042a 0x53c5ec83ef14ea)) (q (w 0x1404274805d00ae 0x92e2c183fc81bf 0x92c20a8253069d 0x2af434d834d0676) (w 0xf5c02b814f01be 0x13fc27485fb0a02 0xfbc53a805d15e6 0x92c20a405797b2)))) (q (q (q (w 0x2401a802d157a 0x13a42fd83d700ae 0x2f641f78a7515e6 0xd42ca86ac806b) (w 0x130c2fd8bd907de 0xe7432e87d0806b 0xd46db8dd507a6 0x146c1c784e907ae)) (q (w 0x340469d403589d2 0x13fc27480351306 0x176352898280af 0x27143c9811112bd) (w 0x92e53a86ec81bf 0x13a44c180e11a75 0x95627f803504a7 0xd4367848b08e1))) (q (q (w 0x157433f438f89fe 0x35e42c5839511aa 0x216c3dc880d1b2e 0x18dc30e8d7110ba) (w 0x2f6455e85b50d26 0x13ec4c885fb07ae 0x26ec29184e91306 0x95427f8035071e)) (q (w 0x163c55a82b087df 0x1ec440385630abe 0x7a41b88adb15fa 0x148c1c789bb07de) (w 0x260c27d899112ba 0x95427484ff006a 0x32242048268871f 0x21743a38b4910e6))))))) (q (q (w 0x163c46a82b1085a 0x158c2af8565076e 0x2b6c57e87b1100e 0xac61b889af12ba) (w 0xdc46cb839b076d 0x9541b88e308737 0x1b0c5068c8887df 0xfbc670839b06aa)) (q (w 0x1e9c216874710e6 0x158c2b2878311aa 0xdc44d7895d0b32 0x95415885330a4e) (w 0x264433684e91306 0xe6e27d84ff006a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,981902380337037398),(3,1805979735667294212),(7,119860593524869),(8,69289741610123846512237058394652581940),(10,119860593524871),(12,119860593524883),(13,9335065932723857768561),(16,153933305790469),(18,1589821251701121029),(19,84634842762101855451463685),(24,8322211925),(25,16979255381),(26,132506520821881),(28,13577366650333441073193),(33,49183545333495303771220688615141146628),(35,132506655113431),(36,32040297675368920990933023),(37,14610298719827592052777),(43,132506520821924),(44,549711270910478348705445650567),(46,136353804124263),(47,9335092916379678318617),(54,66528037273641),(59,1116976830026424440),(65,74958714018894321384407102),(67,8560320698774472671368),(73,1013431426018943109),(75,71334740884036637108084869),(78,59243748473242993550229637),(79,8707854109071897763973),(81,515044717463179285298995593348),(82,123622995624126564679229460),(88,67798660490777699302040510613112242205),(89,113260906021007),(95,53174799168554637821224831493932834841),(98,436900847075950640),(99,9335092956520309342367),(106,26296055177628833498177540),(109,279808000370424893023302664236),(111,74961850384252406162456628),(112,15504023604),(113,8080529676185585819798),(114,1966243),(115,968361341596360756),(128,8412471989218493407262),(130,119687567288493311217205314),(131,391842307055493139),(132,7563894739682481840262),(133,84122639949876),(134,86321663205428),(136,117107988783156),(137,2990397),(138,86321931657268),(139,84122639835188),(140,86321663090740),(142,117108525670452),(143,117107988668468),(145,32154296157679423409392996117591471140535823024132),(161,186923151433795),(164,1139543211775377460),(167,7895918115861831000198),(171,9335047913376740253780),(174,1035953269896061033),(175,8486204919017993052181),(176,1139543212379357236),(182,9335092956520309342365),(186,1265567024655278121),(188,999920078253432979),(191,8264843990133075779605),(194,10367538570177045381128),(199,68913383840948738905677849),(200,139104395952316),(203,67102393467518591308046478),(208,623988277066311086771828523061),(210,7822090597270244720668),(212,517249969057418876661654349337364661649452),(217,10551803339584053624846),(222,344407298506296692558429452282793032933533),(223,67405731857672160349945996),(224,3732404118460760474107254697328692),(225,1531277205459083284),(237,207993875794555024665588318212),(238,548888),(239,623994324093756107127457480757),(241,1139534965237276850),(242,12819202169),(243,67103315863271821324558481),(250,1387164214124453908),(252,107604728590813164038463493),(253,10773132750418941878276),(254,1002763471934474052088797610015),(255,10773348927599370608644),(256,95119098552372),(259,92919806599220),(260,125905424130100),(262,95118829854772),(263,125905692565556),(264,968389931717607590),(265,125905155432500),(266,774711505958502453),(267,1026915284316102788),(268,136903559741526),(271,89464348038143194538647559),(272,34156065573279591496491028),(281,1035923583082487942),(283,1062182780246930390111800762393),(284,4219251282054889266484086431613062),(289,959370085729984564),(292,279807395833728110513388732462),(293,1153058959533637794),(294,980480551227337207140613373983),(296,1819512527667970077),(297,1117018615964434484),(298,132506520821812),(305,33551602663459632861003820),(307,1085495069048881318),(308,2271892346101135253292024943034417),(309,130857119236286),(310,3910993502291873857566),(312,1116972980930379863),(314,549707644132933932576710770832),(315,34155991511547983381561352),(317,277331515939669825596911108140),(318,1139543212447031458),(319,10920940921525658525704),(320,102266259734690),(322,1603338648726937645),(330,126034501461787381667758092),(333,131956026753228),(335,4462657532085520261415322724122737),(336,77379960331966627763953717),(340,138554371768461),(343,89464680084040120937947153),(344,22655650691136814222297587266870678633301303271460),(345,10551960975468025602070),(347,563005484932898857),(350,9335137994715539193908),(351,4612172460519632625751),(352,8121049174),(353,1153054011261821104),(357,63145470000283397004509128841547497532),(362,1878069770868662313),(365,63140865378314569076675581791762399248),(369,89464680084040121072164881),(371,29233155003409967067571155160699942528771351003140),(379,4169401061504629309457),(382,1466420),(383,12550823988),(384,12013690932),(386,69822255173696624142237748),(387,8855139785649448198164),(388,101166211055668),(395,1842040974185308206),(396,1031441972680376372),(397,846777896962129972),(398,846777896961998900),(399,828760198978109492),(400,846774597487591476),(401,846777896022474804),(402,1139528367697264668),(406,127007485845649),(407,999917328065257639),(414,12416524340),(415,12416393268),(416,16711622708),(419,9335088446873300566118),(420,4169419053360532922393),(421,136901614182452),(422,124807321944214),(423,1116994423688986677),(426,2271899778577775274351287710793772),(428,954848891298807869),(429,8892375605650248040624),(430,1139547609822363810),(431,136901949448244),(446,103916399468596),(447,4169234399177667166216),(448,1139514621251829917),(449,103915459944500),(450,139100905906228),(451,139100905775156),(453,1031448573777354885),(454,8154424768003639320629),(455,132506520887509),(456,1130504672009945140),(457,68725181227033),(461,4888627755401019809070712554774564),(462,117112150016204),(464,8191196629828961018006),(465,801736952080752790),(476,122416283436329225825755142),(478,130870057134768111030018056),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1589826197825953833),(487,1459221259950268420),(489,132506520928461),(490,963856090553565245),(494,8412152194057900466201),(495,262463237929012188375112933380),(496,136353804517416),(497,70126147137343278460076165),(498,1026937276964839556),(500,1878069770868924493),(501,1824013929413140486),(504,72846230199949899548622901),(508,127558852731087),(509,9335083923479846879284),(510,1035945575865442438),(512,111225344864159682556985361),(516,1585335794821341201),(523,139104395993295),(524,9335137987015602331700),(525,7707625168251068814067339037605892),(526,1337626270712234020),(527,876630),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,117108659953811),(535,986377388634980484),(536,56494056015493839417948360825565659140),(537,563005484933226573),(539,1585335794821365789),(540,193520556818509),(543,102762384398875186411126788),(546,1139543211305844895),(548,6267574086694326884336513531265077),(558,1017928976185000098),(559,2150158271677700482952799449350159),(563,67405252188283597323616392),(565,1035950524204638342),(566,1080995317645107374),(567,139104395911375),(570,118209849376915),(576,37782658542159797596684305),(579,33853944789822183766851600),(580,131956496613585),(583,77380587593330983593230422),(591,544992736026787920),(594,139102651064483),(600,1153060608331669711),(606,3394583752918306299924),(607,12617996332615759814681),(610,117657945710616),(612,25300533296),(613,1031445275242373267),(615,619039843300095640392799936662),(617,8449464570853513150516),(618,309515236361419176376063467545),(619,175930249445405),(620,76171182027723709994508341),(621,262470492258846274375257702404),(622,9335137986467725099094),(623,175926021693485),(624,8412679134459850465366),(625,1013432526067826774),(627,262470492258846274375257702421),(630,9298113844446847803421),(638,139103657795686),(641,5679337158002905140103077129609241),(646,34155364407820619358609416),(648,1711436584253612092),(652,136904633532512),(653,125908443668532),(654,29058646064),(655,671105071203450965),(660,2150175606465101724096830399414301),(670,479138177808791629520348145696749822427164),(672,16710811732),(673,1071981519777022111),(676,1139542661952815261),(677,34088820318228),(679,1139542661952872654),(680,67707742059714627722715161),(685,8560226106688616677511),(692,1117025213370474616),(694,3210116307782694330393),(696,62870636581019528467644549),(697,139104396050663),(700,9150589481488032718968),(701,4612194984565418565661),(703,136353737015382),(706,1008928926440464542),(708,1117015317564457080),(712,2292174757820739162940200808988716),(713,34155733486817281222803473),(715,15436906723),(717,1531271707766267924),(718,136900472660008),(722,6490680590218210865775342847918111),(723,13134568226422339477509),(725,1139547607271751732),(729,1035908187637710969),(732,1819512527466668073),(733,1085469776657268881),(734,270242367599198228),(735,68725181423645),(753,68726255099945),(755,8560320682279919001733),(758,940911810001746959790855135324),(761,3122248623636678218380139993803310265511493636),(762,846777896961876020),(767,8560320687229130383496),(773,138552828133500),(775,1842030525804879918),(778,1080981019094589574),(779,3579082729298824781846),(780,1441214007326769193),(781,15089828501747556081668),(784,9224304386441984860310),(785,1139536613564719249),(786,4612194978517769363516),(787,309519165997544756919495245870),(788,136901815214132),(789,555403963680349886941672969790262272868396),(790,138546787024920),(791,11843877110563008741424),(792,13429788191944442740780),(794,1062975419295539252),(803,1080994217999302828),(804,1135039063399170220),(805,72845455256526777952116878),(808,46525130010744942251767831227258888217),(809,8560329699925473673366),(810,981902929958592674),(811,1648378493358686254),(813,32038858770776679908712478),(814,132506655146191),(817,9445818460806728515759),(821,1080995317645164718),(823,139104395894989),(830,7895895596213285339188),(833,7637807818416556523665),(834,828749752678121524),(836,633901773564607956040912707746),(839,77380144830929270763659426),(847,4169441576857368928286),(851,218261112012886),(854,70126220964859119521857698),(858,102764893475897357523132456),(861,1085498367583903910),(865,208915598770235),(866,72845898136035275568423069),(867,4612122896730717134873),(869,1071983717659172999),(870,626470504595802700874704461969),(872,1139547061340799028),(878,4868328016148233798365072602464296),(879,4132561602806427197444),(882,118209446723743),(883,101165137297460),(894,8080529675635695755414),(897,1441321209106374676),(901,3449113),(902,1585320401457291293),(903,1080950232232017972),(904,414377896640167956),(905,186922681524277),(906,1751958533056086060),(907,1823994134176776196),(908,130856582103199),(909,1842008532686258180),(910,959351393092788276),(911,229252201357332),(912,2629913),(913,1540314091997552710),(914,11843318661460032880688),(915,106397868842561390946910224),(916,1531277205324603421),(917,193529013575777),(918,66527433310268),(920,3318025),(921,18777495616067495222806115129147572228),(923,1139537709519003701),(925,3350797),(926,3481873),(927,3547409),(928,131956831363184),(929,127558852591791),(930,1585320401457242127),(931,614081130122138649675026276472),(932,25994340227052891329839108),(933,3318039),(936,7708107968795214563182758626607164),(938,3514649),(939,3547417),(941,3318043),(942,126455112474664),(943,3514653),(944,3547421),(945,3383583),(946,3547423),(948,3252517),(950,3350821),(951,34156213156237184156172336),(952,92367030632488),(953,208923115102261),(954,132506655137968),(955,89464348029139843910148101),(956,117659019305000),(957,2892073),(958,3481897),(960,3547433),(961,14499618272979467206722),(962,131955824976004),(963,1783483730447679532),(964,14942340130748496445506),(965,1711436585461653564),(966,9445858998153123594415),(967,37480722248663321169739820),(968,114861382656086964934770764),(970,1387177410411536409),(971,16711483432),(973,1697903792319922201),(975,33852911673054519103692804),(976,108312969494662),(977,1878069770600489013),(978,207993875794555023565875363844),(980,20771337609743962153329685008660799513),(981,1842034377115516977),(982,435579043897361968613270922093486078681105),(988,3547457),(989,626464157218677831915835392145),(990,9445818456958974656674),(991,68725651234847),(992,139103389237300),(993,3318085),(995,1261054627659587589),(996,591805464962388550286618984615),(997,175929444237329),(998,13023761630398553096200),(999,13134824933800324931652),(1000,15436791929),(1001,279249566853939220),(1002,136354878636152),(1003,3318097),(1004,9335169515514481582200),(1005,1711543788650594349),(1006,136353804419100),(1008,154489772744724),(1009,1878069770600488980),(1011,194067829268500),(1012,187470893776944),(1014,9445818463007228567728),(1015,846777894947946533),(1017,4612172460519632535612),(1020,1085495069049110694),(1021,70125593703468927250366550),(1022,136901949571124),(1023,1026900988382969956),(1024,562979092157333512),(1025,954843394345042004),(1026,1153060607727730850),(1028,7674566198024459092103),(1029,1711436584387780685),(1030,3514721),(1031,1134987379439861884),(1033,229253879308365),(1034,3449189),(1035,9445872508401847091374),(1036,120410953269398),(1037,544992731194359816),(1038,563003286044237884),(1039,111225344837124888237309997),(1040,963850593599782998),(1041,954848891298914397),(1043,1035908187637710950),(1044,846777895552704564),(1045,684627416702812184),(1046,17181663391),(1048,175930249535519),(1049,3481969),(1050,1008886589873487968),(1051,1153060609606656188),(1053,104465953792135),(1054,4422080338314117699579800034803847),(1057,139103321694260),(1058,1445708812404367385),(1062,1387164214124421140),(1063,968354193227153492),(1064,1261055727171215367),(1065,176477790969876),(1066,1387164214594281513),(1071,132506654629974),(1074,126458199482470),(1078,15385147565158326566997),(1080,86441664455166845994090518),(1085,139104396042430),(1086,1335320),(1088,123159664599136),(1089,9150616468997178064948),(1090,1878056573977665577),(1096,117661972095060),(1097,7748348669620493910163),(1102,7637672709877039988872),(1103,10939580516),(1105,126458065264724),(1106,1117012568181407864),(1112,139104395567156),(1113,176480005562397),(1119,125358687854692),(1121,4612194984565083177001),(1127,860291444220592181),(1128,13577312602189103489072),(1132,1072093857122443868022692323348),(1134,126458200227924),(1135,279804675418570056375554252825),(1136,4612068857383009550348),(1137,1116976830361927800),(1138,828757449729155124),(1139,8855405520568055570473),(1140,104465953898548),(1141,9298244508218461790415),(1143,307042076661112988414421516332),(1145,68727060791341),(1146,479136350120297424656264737148861141057567),(1147,77380587629366377950445736),(1149,1711436583582441549),(1150,1387155418434150425),(1151,2292174757820739162940198124306436),(1152,1035953266741813289),(1153,8892344075504718160017),(1154,1116968032187777040),(1156,9150242661430939549736),(1158,56825417196149820548546612),(1160,77380587633869427217891501),(1167,16980385951),(1171,136903425425432),(1172,828760199515095190),(1173,6936777505367129137204),(1174,103366442385460),(1175,136901815468084),(1176,851275997957562420),(1177,140754200363060),(1178,846777894210412596),(1179,139103322169534),(1180,10671562804),(1181,1139514621251829812),(1182,9445872480361213345844),(1184,828756900309024820),(1186,76171551124778208997392574),(1188,626473226191728006767756697757),(1189,101166815035444),(1190,8449437545956878884916),(1192,123314344747336099095494722),(1193,125904350126132),(1194,1022420481855488052),(1195,9298240002412830990441),(1197,8855464092651978825812),(1199,1116972980930379896),(1201,1080990362527146085),(1207,70126147029240944149037108),(1215,103365100077108),(1222,1008859096579031064),(1227,64382089098034530724585524),(1228,8264830478235084783668),(1229,3837107434709196111889),(1233,122113314174700370147098665),(1238,8486204891529061244949),(1240,959348643239198748),(1241,118209849319476),(1242,49187358565167906820731697376048496644),(1246,1031425481348718644),(1247,8449437545957482864692),(1248,2892057),(1249,1117019161224069252),(1251,37782916828106975731023932),(1252,9224457526423246438562),(1253,3416421),(1254,3468379737509561810964),(1255,3579060201952221798408),(1256,12618009843414641926169),(1257,1387155418501259289),(1258,3383639),(1259,3416445),(1260,101166076821556),(1261,31433842382078812268707848),(1262,563009333559541852),(1263,563005485268844621),(1264,154485410668564),(1265,72844311508854062303027252),(1266,1071984270166614182),(1267,96217536315444),(1268,103915594154037),(1269,76473819184907197804101684),(1270,169328347684889),(1271,9150598491985956544632),(1272,139104932954332),(1273,91269733990452),(1274,8264825944947502260245),(1275,127004264505479),(1276,8053751832),(1277,92368641335345),(1278,15100747896),(1279,5829855721168379822101),(1280,8560320698775009263749),(1281,262472003637517751443241058334),(1282,702645110458195989),(1283,6420241645857945133108),(1284,1261054628464893974),(1285,138551283908638),(1287,111225640025578959729721392),(1288,7932847631706153353351),(1289,101166211129494),(1290,101167016435862),(1291,3416405),(1292,436900846606131229),(1293,8855121764102300934165),(1294,126458064986196),(1295,127008962699430),(1296,508960090381320209),(1297,76473450421188897732288669),(1298,34088887427092),(1299,111225344864159680141066285),(1300,229251731456020),(1301,3449173),(1302,125906699231284),(1303,140754468831420),(1304,1657456612388724777),(1305,76472970796802796344737844),(1306,8486529217774857560160),(1307,1044961022799028276),(1308,1139514620916285492),(1309,9335079439120800653364),(1310,61151627840759840220177423281523654704),(1311,76473745654669070162059409),(1312,262470492037476332793191841836),(1314,7895909108658213396501),(1315,594282856124500891624589729940),(1316,4868352778273971378809521342300212),(1317,614066016483033818049145937940),(1318,132506654990502),(1319,15571148963),(1320,175925082054687),(1321,21476401200),(1322,1711436585126027349),(1323,990909030103818292),(1324,127008962281605),(1325,3416373),(1326,9445872508949925167261),(1327,270245116378267668),(1328,67101729398243836627697809),(1329,1040429382202810518),(1330,963857741566214230),(1331,10268639318),(1332,1080985420899664029),(1333,8855464059666629992472),(1334,126454307168284),(1335,9335047914472962965588),(1336,1080990369707925609),(1338,12819202210),(1339,1139543209560785053),(1340,89464348029142593159110694),(1341,1387164214124249093),(1342,29319845709414273399365657),(1343,3514709),(1344,508939746798805012),(1345,1153060607593250925),(1346,567611759503734255396903468784800263159852),(1347,1153060608063275196),(1348,5030607097900721360412539876327477),(1349,9335052421375286984858),(1350,1819512527466643500),(1351,136354475016279),(1352,138001461330070),(1353,4462560964904438174258791158259764),(1354,563012083076472849),(1355,85838345315539249942134796),(1356,12349366422),(1357,4612172464368527114300),(1358,563003283292266521),(1359,563012082338471996),(1360,68725651185700),(1361,270245117921886228),(1362,4169419057209629024276),(1363,74962256293717063541317822),(1364,104463873523764),(1365,3579060207449779937300),(1366,229256563433492),(1367,1261030437329993745),(1368,29139004497942),(1369,39881302513753237893680934626924855430),(1371,954842291477291049),(1372,2629929),(1373,77380144799411770892738717),(1374,1044961022799683748),(1375,563003285439946777),(1376,13540387581146570522690),(1377,140754468847838),(1378,1085494518689226902),(1379,140753462059223),(1380,76171182117838041390874820),(1381,126454038732824),(1382,8522832658500157775897),(1383,3449129),(1384,3023145),(1385,13614165527149926465572),(1386,3579091736498750930966),(1387,111225344837137533896089641),(1388,9445818464106941358256),(1389,229256563753020),(1390,563003285909930044),(1391,126458870571104),(1392,169880721203220),(1393,229256563884092),(1394,2213847999418284015624),(1396,9445818460806594298029),(1397,1139531116677685405),(1398,1139538264443338957),(1399,132506655170775),(1400,34155733495824480477560849),(1403,140754468847806),(1404,109414159106183),(1405,8892375604548789968948),(1406,563003286044246076),(1407,9445872508949924954269),(1408,111225787599531549271654441),(1410,563000536660877337),(1412,9445818464106941382829),(1414,137454927200415),(1415,136903559659604),(1417,228702579818544),(1418,139104194666718),(1419,563012082606768169),(1420,68726724927536),(1421,8892344075504718184593),(1422,563012082606710825),(1423,1585329197751713809),(1425,1535796199658586172),(1427,113260906135695),(1428,1787965337157812228),(1429,68725651185684),(1430,208915598770229),(1433,562996686222467094),(1434,1261030437330010129),(1435,1531292599292960836),(1437,31435797935115607229014021),(1438,21476286526),(1439,990909030104408212),(1440,1531305793096949828),(1442,1387155418031357977),(1443,119996218156275477900419097),(1444,3547445),(1448,4612194984564613259293),(1449,436900847076155412),(1450,124807321796758),(1451,563009333559468052),(1452,175925014814737),(1453,14610298737421724516418),(1456,3023201),(1457,34156139369260889183748144),(1459,141303955292272),(1460,120410818732189),(1461,132506655138011),(1462,10920981453922841731110),(1465,71333560125763489279221905),(1470,8486529181490973843486),(1471,1751936540138848260),(1472,67102393472023290916814995),(1473,154487558414356),(1475,68725651243056),(1476,77380144857964063808282786),(1482,262470492037476332793191866409),(1483,137454121820307),(1484,1139547059529613432),(1486,1585329197751574557),(1487,9445732860525622345887),(1488,235299515310100),(1490,139104932970718),(1491,186926976696405),(1492,1711436585461653596),(1493,563003286044188725),(1494,175925887311889),(1495,77380587593332631719485585),(1498,13614165527149926465544),(1500,1531292598487195673),(1501,72845455265533977341075592),(1502,1044962122512515238),(1504,963857191877664901),(1505,66497856833787026402869393),(1506,70126220789195641760039074),(1507,1117010915222388856),(1508,126454038454296),(1509,14905446626656480796713),(1510,140754468659359),(1513,5132011720998753298403897048744084),(1514,7342632901535245418628),(1515,137451705065567),(1516,15369674915),(1517,18777495616069006712212121279420448798),(1519,85837127803408787481796628),(1520,1121524414547886164),(1528,9445818459158669033647),(1529,1080989263015518249),(1532,515036255277603405470345863208),(1533,138551150108828),(1538,132506654916774),(1539,31433842382079911780335633),(1541,138553901154425),(1542,136353737015392),(1545,954848893111279751),(1546,1261030437598470149),(1547,1004420928631373854),(1548,132506655170758),(1549,703177749932507118923143110676),(1550,66527433310256),(1551,9445818455308029493410),(1552,1135033560404377661),(1554,1387137825308483604),(1555,1261037035473543173),(1556,14906410425567597281333),(1558,279807093712985176152765308945),(1559,139104932896952),(1560,32988905996324),(1561,118209849475231),(1565,31433842382079911780335624),(1566,237500686311444),(1569,186931204554819),(1570,140754468716734),(1571,123314603042287727034376258),(1573,111225344864159682825822285),(1574,175924880678941),(1575,1585320401323122719),(1576,111225787599528250737033264),(1578,14647012049144898576388),(1579,1751958533391613983),(1581,175929444237353),(1582,175934544945193),(1583,117661972242516),(1585,1126021966526472382),(1587,1585335794821480533),(1588,1126026365982359730),(1589,66527433293872),(1590,138552827412601),(1591,563003286044188692),(1592,1117018059497611305),(1593,1531277205727518788),(1594,7674638256169058181253),(1595,1153060607257723039),(1596,1585320401255964703),(1598,1261054626988498963),(1599,136353871233108),(1600,1080994217999442092),(1601,995348850271756308),(1603,1585335794821480477),(1604,1387177408666705956),(1605,307041168527758110209454997532),(1606,8855473066865884733464),(1608,3579091732646768836616),(1609,70126220933327874010955926),(1610,1585329197751697485),(1611,408554369103544751602471739409),(1612,1878069770600489028),(1613,175926021627933),(1615,1585335794821406800),(1616,15385147569556574478372),(1617,563012082606612509),(1618,9150553403207352852573),(1620,127558852821127),(1622,139104932995241),(1623,139104395968671),(1626,277330608654923736974124138512),(1627,851249056633888809),(1628,1643868844672458756),(1629,139104395968702),(1631,136354877866071),(1632,1135029716073283614),(1635,983009019209995691254668738564),(1636,9150666055327424430270),(1637,1135025313731870844),(1638,208915598762076),(1639,72845455265533977341075596),(1642,131951194325124),(1644,208915598639163),(1645,168797668150216573936684183442075429158916),(1648,175925887344657),(1649,132506655146199),(1650,1585320400517718047),(1651,139104932995256),(1652,132506655056041),(1653,12986944727637142265879),(1654,132506655146182),(1655,13023964332519596982357),(1656,12544240884268098854917),(1659,1139534415615606868),(1660,1261030437330010119),(1661,981899629007347752),(1662,1080989266169765993),(1664,127008962683044),(1665,13577312604388730871825),(1666,4169450606599229636625),(1667,105016045478050),(1668,263407994123715282749315435502526718220154642180120607),(1670,62870636653085369849487496),(1671,9335178527112722612397),(1672,990912328840544404),(1674,1585320400987488287),(1675,1139543212379906212),(1677,136905372770488),(1679,9445818464107209556049),(1682,9445732866023583219874),(1683,9445818463007429894320),(1686,983009019209995691254937231378),(1687,1531276106215890964),(1689,1531292599292960835),(1690,1261055726500126740),(1691,12544222866020157857817),(1692,139104194666711),(1693,16644882519),(1695,127558852821199),(1696,1153058959735447774),(1697,1153054010859184318),(1698,169330495365149),(1701,9335178530960543547549),(1702,1783483730783207455),(1703,130857387729111),(1704,139104932823228),(1705,9445872512798148518008),(1706,237502900961340),(1707,175926021529617),(1708,1265567024185417748),(1709,1950127363832848409),(1710,9335137996365948010660),(1713,8458705741915910259467380671029326),(1714,169328347684884),(1716,229256563695693),(1719,1135039063399170237),(1720,1711436585126035509),(1721,72845344589573134576918664),(1722,15089733919008555704326),(1723,7933032301282316247190),(1724,1585320401323089951),(1727,136904633532440),(1728,8855473069064907989020),(1729,1040435979473903751),(1730,139104396026076),(1731,77380587593326032367927453),(1732,136905372795064),(1734,9298194966416557285481),(1735,97867676246166),(1736,59153161093694333277679636634717765660),(1739,175930249560117),(1740,126459139768420),(1745,1062977070777532553),(1746,75566202640642170125074599),(1747,1153060608801079458),(1749,9298240003512342618217),(1751,8855473070164419616798),(1752,208915598639149),(1753,131957436235919),(1754,74959267587870612826202232),(1755,1022438075987951764),(1757,544992731194376212),(1758,7464798320405253631385951831597073),(1759,68725987065885),(1761,9445813951710079991958),(1762,10551960982613777358867),(1763,2150175607069896720337864199553028),(1766,3023169),(1767,1531292599292960788),(1768,1261055726500126728),(1769,126454441107486),(1770,1031445275242807444),(1772,127558852845743),(1773,8781695141205238923414),(1774,131957302001805),(1776,1585329197751640141),(1778,8412679160296561352741),(1779,14362632313),(1780,9335034403677772824780),(1781,1044962122311327951),(1782,8892402627796626940069),(1783,19948751844240868136501252),(1785,1008926177124515936),(1787,9335047910074916995096),(1788,77380587593332633129058480),(1790,9298194909241751183401),(1791,1153054010657570978),(1795,13577312604388730724400),(1796,175930249420817),(1798,139104060407996),(1799,1126030763625906338),(1800,75868876875959185482023074),(1801,16710795288),(1802,1153058959735447742),(1803,72543150154257864512987270),(1804,1319609671501783044),(1808,1950106469487812616),(1812,131953946140840),(1815,229252201357348),(1818,140752186753183),(1819,21476401329),(1821,1531270603892400133),(1823,563016480854622237),(1825,1035947774888738918),(1826,689131016330182777),(1831,1153043562746863769),(1832,139104396026044),(1833,981897982156013608),(1837,1819512527668027438),(1839,1711436585126076507),(1840,9445872513899338105005),(1847,2150158270771006118244577152696351),(1849,105014904504479),(1851,139104395952301),(1859,9335178522163913654445),(1870,15089819494548301324294),(1871,549697972062271710891632468118),(1872,93098061459254595310223364),(1874,1116980128896811128),(1877,9150287705672744869909),(1878,1035908187637710935),(1881,633901772937351095292698001564),(1882,4612122918174616682527),(1887,619042563678369192688057835670),(1889,34156213174255431157792848),(1890,126458870366295),(1891,1585329197751697425),(1895,17181909161),(1901,175929444253713),(1903,508960090515554321),(1904,633901773822790251698073624663),(1906,13577312605488510992431),(1907,15053475467550016503874),(1911,3726656680787848798228),(1912,140754468593854),(1914,1076464776895651990),(1916,12544258903614410760212),(1917,1139543212782575778),(1922,8412724196295184293984),(1923,8855464099249048592480),(1928,9150296695277598482455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752569 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1634361847d06a9 0x1e645a4880d10ba 0xeda132c2651912 0x20343d8858d04d2) (w 0xdc4186879914b6 0xc5407d82e687df 0x1d5c5a48bad19c2 0x11f42c688110f72)) (q (w 0x41c1b8826507de 0x36dc1e9839c84cb 0xb9e1c783d71baa 0x43c52f87471e21) (w 0x2f0454443ef81d2 0x1d1c1f880090716 0xb9c25483d30cba 0x21cc1f78dd51b6e))) (q (q (w 0x149c299839b04ca 0xf5c5ec85990562 0x26bc4ae866d0a02 0x27e41c784e91306) (w 0xdc427d84ff1322 0x99601a84b304aa 0x2ca42c684090209 0x1e640318067101a)) (q (w 0xb9c074831515ca 0x11e4250848b10e6 0x41c1b889af12ba 0x13ec4c884b313f2) (w 0x13a427f80351306 0x38bc12a42b184aa 0x99436388b685cf 0xb9c3d883b7059e)))) (q (q (q (w 0x27e412a83710562 0x13fc01a89910966 0x36144dd425589f6 0xe3c27f803504aa) (w 0xcda01ac05703d2 0x13c03c8051069e 0x23540928a1480af 0x8d4286837f069e)) (q (w 0x241212ac371112e 0x26ec1b882551442 0x95603085230aaa 0x36dc08d805712bd) (w 0x260c4c882550996 0x14041eb84e909f6 0x15e34d8035136e 0x132c2a985551591))) (q (q (w 0xa8c10a82351212 0x104c55e85ad005e 0x15e01a83d700ae 0xf5c31a8d6f1255) (w 0x35bc4bf4215806a 0x5cc46a42558b52 0x276c092812d0e3a 0x175c12a85b503d2)) (q (w 0x269c10a892305c2 0x154c2aa8ac90b2a 0x26dc1eb84cb0602 0x1842808897006a) (w 0x15c08e84e91306 0x39cc2ad42658826 0x276c4af812d11aa 0x16d40f4820f005e))))) (q (q (q (q (w 0x248c12a82e10bae 0x1a6c2ca8215134e 0x2f642a985551592 0x225c01a89b707ae) (w 0x13a44c180610a02 0x10442098057023a 0x175c616421584ca 0x24242e38873134e)) (q (w 0x1cc02881e90c3a 0x292455e85ad146e 0x264413282151b6e 0x2f6427d8413080e) (w 0x140444b89b707ae 0x15e01a8057023a 0x241210acdb30391 0x1edc1b78c5b0f96))) (q (q (w 0x18407b815b0eaa 0x140444b8057116e 0x37a12ac035136e 0x3b1a06fc92300f2) (w 0x203455780c30312 0x1ed43db870b0e7a 0x62624182e10f66 0x62c0c387cd1d8d)) (q (w 0x1cf406141878906 0x56c2c98753031a 0x120c0c487cb030e 0x2e7409140c385c2) (w 0x1dfc097880d030f 0x9dc12389db01ea 0x7a407089a70bae 0x26bc4ae84b30486)))) (q (q (q (w 0x62606982e1112e 0x30540ad8851030d 0x1ecc3db870b101a 0x34c0c4836318b6) (w 0x21cc03f807312be 0x257425980df0186 0x15c45b8061135e 0xd44db8501112e)) (q (w 0x15e606857f04aa 0x26dc2bf86250f51 0x140444b895d006a 0x26ec6068253135e) (w 0x165469d40c38a46 0xd41eb86031592 0x4143858cc681bf 0x31407d80ed0f66))) (q (q (w 0x18941708a8118b6 0x37c491895d135e 0x22dc2a984e91306 0x26dc28088970186) (w 0x94c4dd8c0d006a 0x21446ba40c38a46 0xdc406140a5814a 0x2e7a061c2531376)) (q (w 0x39cc3848cc90cce 0x27742ae856511aa 0xc3206fc9bb0b0e 0x25140df83630892) (w 0x161c4d7895d1ce6 0x19447f41879376 0x4b42b289cf15aa 0x6240c388d48313)))))) (q (q (q (q (q (w 0x37544918695020e 0x335400e811b07c6 0x14dc29388b70996 0x18741f383f701be) (w 0x7a4151808708a6 0x17a46808ac90b5a 0x25741eb8bd90b2a 0xd44db8057135e)) (q (w 0x13a44c182531376 0x140444b8c0d0186 0x15e27489831a76 0x15c129805f1a75) (w 0x13a44c18501112e 0x17e1a085aa80af 0xc82043c6ff1a85 0xc82061c383041a))) (q (q (w 0xa2c59640df841e 0x2452083c371076e 0x248a0c3c6a309d2 0x245a0c4c18709d6) (w 0x6243bc418b89de 0x61c49180031236 0x6261b2830e830f 0xe1a0c6c70111ed)) (q (w 0x248a0dfc36313a6 0x91e35082438f2e 0x248a12ac6a11245 0x212a132c6a30b3a) (w 0x2c1407042779ab6 0xa2e0c389130a5e 0x394a158c00307c1 0xa2c4928aed1bd6)))) (q (q (q (w 0x245c2ca84f710fe 0x246c2f482b109de 0x1adc6d2428b848e 0x287c1f9828b0956) (w 0x91c48d85950562 0x3b6c1ca8cc8848f 0x58a145c0030b0e 0x1cb2038c071027a)) (q (w 0x1ad4489413d89be 0x9a42d24163830e 0xb9e46c8d548563 0x13921bfc2130641) (w 0x1d421c5c4ad028a 0xc821c7c45b06e2 0x275c6b1439b9682 0x34221ebc031142e))) (q (q (w 0x326465088f31ae2 0xf864eb861f0a5e 0x18e452e878d0701 0xfbe72983e3892a) (w 0x340c1cb85670491 0x20cc76d8b59163e 0x211c29287b9101a 0x1aac24f884b1092)) (q (w 0x243c4908cfd0906 0x61c48982471232 0x101e023875c87e3 0x11bc37b86b107dd) (w 0x157420343ef91b6 0x24642978cef18ce 0x244c3cb8923048e 0x39dc1404411830e))))) (q (q (q (q (w 0x2b1c545817b0cc2 0xfbc2a384ab0aee 0x236c20889250dee 0xd4c12443ef8316) (w 0x19ec33c88d10572 0x212c3dc83b518d6 0x20342c688471066 0x6ca208c6ab1092)) (q (w 0x5645208cdb007e 0x4942b380211b76 0x2bac40c8165117a 0x163467d84ab1516) (w 0x203416b89fb05ba 0x249420887570eca 0x1494296884b1092 0x1aac20185230a5e))) (q (q (w 0x1e5c4918cfd093e 0x91c48c890f123a 0x13bc48b83ef1242 0x13dc43f81871226) (w 0xfc412141b388f2 0x15dc45e8cfb10c6 0x245c1f781b30b02 0x3a419041b389de)) (q (w 0x25fc10686dc8487 0x183c1a8870f0502 0x22f463c84211482 0x2b405780a905ae) (w 0x4f439683b510c6 0x19941ca828b08ee 0x247412a891b154e 0x1ee40d9890f11b6)))) (q (q (q (w 0x21244068de11096 0x248c1238cfd0d56 0x24840c389130f2e 0x108c277891707de) (w 0x6fc1f684570856 0x33f4355884b1692 0x244c3cb8923048e 0x13dc43f83ef030e)) (q (w 0x2be5a481be8153 0x37ba09ec6ab1096 0xb9445e8bf901a6 0x10442f982cf13f6) (w 0x10429287330b1a 0x28240fc881b0972 0x2464487891d01fe 0x285c4258757048e))) (q (q (w 0x20346f088411396 0x61c48986ab1092 0x19cc2318782837f 0x1bc399872f0b1a) (w 0x12e402085a70a4a 0x272c50b8dbb1036 0x378442388331082 0x8363558849101a)) (q (w 0x60413c8e290471 0x2c004807f084e 0xa8c0e682170c8e 0x3a44bf8a33034e) (w 0x218c30e8ddd041a 0x152409e8dbd0db2 0x243c48e86b10152 0x20cc424880d1232))))))) (q (q (q (q (q (q (w 0x61c48986ab108e 0x248c1238cfd037e 0x13bc48b81b30f2e 0x13dc43f83ef1242) (w 0xf8472f8bda8153 0x275c30f8c9f18ce 0x21244068de11082 0x1f3c4bf42398d56)) (q (w 0x187410680e9096a 0x36f42c585490db2 0x4f4054855d0afa 0x6fc11c89250d62) (w 0x211c4e5880d1066 0x33f435588411092 0x245c0d987971246 0x2464487891d09de))) (q (q (w 0x13340c38913048e 0xfbc49084f710fe 0x33f42e787708153 0x4f649082471232) (w 0xeda081c10314f5 0x99448a40bd817a 0x15bc20340a98152 0x1e5c4918265122a)) (q (w 0x245427b81628367 0x6cc48b80a904ca 0x1574023815c82c7 0x201c420870d0d56) (w 0x245405488a1048e 0x244c3cb892304ca 0x285c0b14047830e 0x11e0d98917008e)))) (q (q (q (w 0x210450b84f70d69 0x2a40c389130d56 0x1e5c4918265122a 0x24540c58047027a) (w 0x14fc00d404784ca 0x22940018e428037 0x4f631f829a8153 0x1ac440b89e90dad)) (q (w 0x1b5464086d682bb 0x8043c2892882c7 0xbf451c892d0bea 0x53411683a2830f) (w 0x6ce51680468317 0x17b20dfc7a31081 0x12846f6420d8a46 0x13b445c422d8bde))) (q (q (w 0x3fc58742399046 0x91e3548a671112 0x1acc17686630009 0x297447686d71b0e) (w 0x9962918eee84ab 0x91c557886904aa 0x22a438086050a82 0x299c444836306de)) (q (w 0x25e41238d590d52 0x1502123c3631ca2 0xc543cc8a7f0972 0x8d47288de5048e) (w 0x3fc5378a4484ab 0x299c444852304aa 0x291212acd510d52 0x1aa453388ed14ee))))) (q (q (q (q (w 0xf1c3e4428b84aa 0x22a41818d370676 0x28fc57b83810502 0x1284092868f175e) (w 0x29fc434854102aa 0x2b943cc806b0eaa 0x25dc00188ed062a 0x8d430288890a0a)) (q (w 0x91c3548a670e02 0x259212ac28b04aa 0x148c1e384c7097a 0x3794319818d0b6a) (w 0x91c145825503d2 0x1c044998605046a 0x32b4023418d8c0a 0x2b844e9418d831a))) (q (q (w 0x108c2158558848f 0xd8c1328d5084ab 0x13fc4b280ff154a 0x2604023897907ba) (w 0x1aa45338889031a 0x3bc42a44265985e 0xd8c1ca88a91aa2 0x2d2462d83b51a8a)) (q (w 0x11c17088390f72 0xa2e37a818d1302 0xd8c291885318b5 0xc5637a8a2f13e2) (w 0x1914488855d1905 0x19d4326824b174a 0x3fc14583150c3a 0xd0435886f50a82)))) (q (q (q (w 0x25ec2eb88ed04ca 0x6344c082e10006 0x11c3548a671112 0x63637a8ecf0432) (w 0x1ff466a8141029d 0x4037426586be 0x1c142474135826a 0x212c3dc82ca8517)) (q (w 0x2124406884113ae 0x98613080468597 0x11a18ac69b0639 0xc0418f42098412) (w 0x4fc4f343018216 0xe8e59b803086a3 0x2eec4f18d0d140d 0x1d603a804687c3))) (q (q (w 0x11a0b4c16916b5 0x33a4440425d84ba 0x25da1f6c0031322 0x15742c08d8f0e46) (w 0x12fc35d897687df 0x20fc4ea83ef1192 0x17241f3855d0d36 0xfb478286ab0cb2)) (q (w 0xfbe00189910b2a 0xfc63768e3715b1 0xd8c190811d12cd 0x22ac0f4828d0a06) (w 0x9041da83b714f2 0x100e4a3898b09ae 0x36dc0f7811d03ad 0x113422785a3019a)))))) (q (q (q (q (q (w 0x1a2c4b3861d0552 0x21ac3c3849b168e 0xb3c16f82d105b2 0x1bdc4c988310806) (w 0x1d5c3c089cb07e2 0x1aac42588410f72 0x15dc4648b271be6 0x251c4c583f90b02)) (q (w 0x1a6c34980470cb2 0x16544c383ed1e0a 0xfbc10d80031322 0xc4c888811116) (w 0x47411683208553 0xb443c38b4712ce 0x1d5c6ab83b510d6 0xda442588ab0f72))) (q (q (w 0x264c1b1837106ee 0xe5437b872d0d56 0x9ac6a088c90506 0x3c141548b0d1c1e) (w 0x262c349869b0b2a 0x11c32c894711e2 0x222c001899107da 0x4fc19f89408553)) (q (w 0xfbe31c8df287db 0x1b5c28b844f0009 0x1ac46228ef10daa 0x161b183d5130a) (w 0xfc644789391199 0x68e0b9810d0345 0x176408080e11199 0x18bc5174101808e)))) (q (q (q (w 0x19341ca8385076a 0x34e437c893703ca 0x11c46a82e10202 0x40646b833d0682) (w 0x24f451782a31259 0x22ec37c893703ca 0x235c08084f111aa 0x233407088ca8203)) (q (w 0x61a201c5d50bb6 0x23a20c3c66d1176 0xed42fa83950f0a 0x11c03682e106c6) (w 0x1aac42587b9030e 0x61e33682fd0806 0x22ec0c385ab11a9 0x100e35088cc830f))) (q (q (w 0xd0402388d5159a 0x4044648187067a 0x2352080c8d7099a 0x40446386a300be) (w 0x339a080c8bb11ae 0x58446641878682 0x61c46a88bb0d42 0x40646b810111a6)) (q (w 0x24dc2bb83dd07dd 0x1bdc65d8e51145e 0x1334458846f03ca 0xfbe5a38786830f) (w 0x289a203c6b1106d 0x15843798a410c9a 0x2034419858b0aba 0x2124423847b08fe))))) (q (q (q (q (w 0xa6a208c6ab093e 0x339214dc5770afa 0xdb43078a41188e 0xdfe08c837e8827) (w 0x16ca0abc55502ad 0x257a215ccd510be 0x13fc48344498d42 0x1a8c2828906889f)) (q (w 0x114e1df84ef1042 0x203c231cabf1265 0x1814229883513e2 0x1bec1df887d19aa) (w 0x11342258cd51006 0x10ac1df43e587ca 0x11361f2895f0857 0xf9622683e504e1))) (q (q (w 0xf92226c5111039 0x2084215890709d6 0x10ae35183e5877e 0x241c238c0031d59) (w 0xf961f283bf0856 0x2082215c6a1113d 0x11c4410447d8d4a 0x118a247c4eb0917)) (q (w 0x203c24788030df6 0x33542fc887d1aba 0x20d41df87a1078a 0x257a229c3e508a6) (w 0xf942cc84530856 0x379c22743bf877e 0x13d44e143e5894a 0x200c018882110be)))) (q (q (q (w 0xf964078cd507ca 0x10bc35186a50151 0x2a61f284250852 0x2a605484e91041) (w 0x257c1e28ce30b65 0x37a4215ccd509ea 0x10a4212842f0152 0x11a054c80f07ca)) (q (w 0xf7441a43e58c12 0x10a62918190884b 0x692217c49d0911 0x15bc27141a59362) (w 0x114e0a58a64889f 0xd1a231cbb90061 0x504449434790ca 0x123e63380308913))) (q (q (w 0xc215ec0350579 0xe2436644a598de 0x12f619f84d28713 0x1ef2182c33f0609) (w 0x184c13144bf8dfe 0x9ee308827a84c7 0xd52261c5d715ad 0xeec26d43558c22)) (q (w 0xeee1dd84e6898f 0x332214fc1cd053d 0x3fc38844d38006 0xafe29382be89b7) (w 0x2a4a17bc48305ed 0x1bdc34444df839a 0x139e07e8e3a89c7 0x13ae17e8a991251)))))))) (q (q (q (q (q (q (q (w 0x11a276c607008d 0xbc402342ef85de 0x80e101804685e3 0x11a100c201008d) (w 0x17f4023450d8c02 0x14fe2f580468a2f 0x11a2acc603008d 0x17dc023457f8be2)) (q (w 0xd161a280468b07 0x11a17ac2f5008d 0xba402342eb85d6 0x93e127804685d3) (w 0x11a044c089008d 0x204023408b8116 0x1f603e80468103 0x11a03cc079008d))) (q (q (w 0xd0c0234207840e 0xcf619e80468687 0x11a111c223008d 0x8ac0234225844a) (w 0x8a611480468457 0x11a102c205008d 0x214023420b8416 0x89e1138046810b)) (q (w 0x11a1a5c34b008d 0x95c023425984b2 0x97e12f804684af 0x8ca023c25b008d) (w 0x8d410b4233846a 0x96e11a82f8842f 0xd3a17cc2350c19 0x7a41214235846a)))) (q (q (q (w 0xd3e2938c4e8487 0x306466a459d96b6 0x257a2d3c5b30782 0x8a42e345a989ea) (w 0x169e2d385a88b57 0x16a62978cef193d 0xc41384f908f9 0x257a23ece4512be)) (q (w 0x13d4224447188e2 0x166444f85a68893 0x177c3cd86aa89f3 0x209c001895f03de) (w 0x16ce23e882b0892 0x11242d984f90ffd 0x8a42bf87f88893 0xf1466a86a1104e))) (q (q (w 0xf042e144498892 0xf1466a8659149e 0x20ac55f80a88783 0x13c441a44f988fa) (w 0x213c224895f09f2 0x33542bf83c08893 0x9c4224848a8783 0x3622138c4491042)) (q (w 0x9c466a84ed0696 0x7842d8444992be 0xefc66a85a70bf2 0x11c4410895f078a) (w 0x20ac278842483c3 0x2084138895f08fa 0x7860f0844908e2 0x21044eb85110595))))) (q (q (q (q (w 0x2124406858f08b6 0x208435181e0877f 0x8c18843c58856 0x8a41fb8bbc884b) (w 0x26e46d589570bc2 0x11265de8c0a8857 0xfde11483f71809 0x10ac4cf8d8d0bbe)) (q (w 0x89c1188dfc88e3 0x11241fa860a88fb 0x11f42158471006a 0x182c50f8c0a87eb) (w 0x12a4356442b806a 0x34041058205078a 0x17842ca8a1f0c16 0x242c21589b91b56))) (q (q (w 0xd0c045825c8857 0x11c62748c6c8893 0x11c430586590d75 0x10ae21589571b1a) (w 0x972238c6530675 0x194c0f283290406 0x35dc13a4203810a 0x9d60a58d8f074e)) (q (w 0x173411483f50855 0x56c1db86ab047a 0x296c3aa87b11082 0x1a846b289a90f32) (w 0xb9a11ec0f706de 0x26bc45b8eab06ee 0x4640614329912e 0x199c26940c38d2e)))) (q (q (q (w 0x3aac5ef43f58752 0x110c53e442b916e 0xd8c2968195087a 0x2a3414483b68887) (w 0x5ac4e9893b055a 0x2d243dc8907135e 0x3640ca801f0e2e 0x14c41b187610326)) (q (w 0x5540ad8041116e 0x1d5c0a880af1d56 0x5c41ab83b082d7 0x7c00387590f72) (w 0x1d840c980d9032a 0x10445b853106c6 0x2bc755815502b6 0x1e0b5875702a2))) (q (q (w 0xd8c04780b70759 0xa241d6408f803e 0x1c0d68443011e 0x7c06c8b7f0e6a) (w 0x10429881950326 0x22dc755815b02aa 0x1ee43ab8761015e 0x2682003c36302a2)) (q (w 0xa02047c9af0006 0x35c2057c2f105d6 0xacc22f40d98a5e 0x6ec63c87d30b1a) (w 0x5c637b8afe82d7 0x5ac4db83990b21 0x31e42c681710e06 0x204447e8589086a)))))) (q (q (q (q (q (w 0x1d5c52d87630f6e 0x28243a7874d0eaa 0x15744ae89af120e 0x104c55141ad81fe) (w 0x6ee63c8399072e 0x6ec1ee833d09d5 0xa0c16e899d03ee 0x290438d8e9d0c46)) (q (w 0x2c7c23d8c4710e6 0x25744d7858d18f2 0x241c0b889b7086a 0xe5c093812b024a) (w 0x18fc1ee41bb8732 0xdb42758e0d067a 0x264414182dd076e 0xcf447441f7936e))) (q (q (w 0x1f1c0ad80231452 0x1c0fb83df01fa 0x204440387b90eae 0x25744d783950376) (w 0x241c0b884230fb2 0x39ba003c991024a 0x1d8c2c6816b08f6 0x1d5c4088c790e9a)) (q (w 0x14ec194416b82aa 0x1a8c4c041bb916e 0xace053823283ef 0x136068804d0199) (w 0x33608d810f0789 0xf12087c0ed0621 0x9d208dc13b026e 0xc76242758b02)))) (q (q (q (w 0x2fec119833285d7 0x16dc09f89988623 0xd5e22386da8653 0x28021d6c2f504c1) (w 0x110e29f85950416 0x45e08b82070645 0xc0c19c82230501 0x98222fc92914ea)) (q (w 0xddc3f4447d85e2 0x8244ec448b8b36 0xbae1758a8e89f3 0x1446114857f04bd) (w 0xd7a2c8c5df14f1 0x81c10081e114ea 0x13b62768d8883c3 0x166e1998d0704b1))) (q (q (w 0xeb22b6c3710ad9 0x138c1ab407d80fa 0x15dc6f986390d0e 0x1ac44788d410cb2) (w 0x111c3c643578962 0x18e420386d31276 0x17bc1ab43ad8d62 0x264c44086a11312)) (q (w 0x15dc2a3880486af 0x111e1ee862c880f 0x1a42258c20104b1 0x138e28b863705e2) (w 0xd6c2a3cb091c21 0x3c1e2435b8cb2 0x1a32007c019002a 0x9c200ac4990c7a))))) (q (q (q (q (w 0x6600b800d0026 0x16ba159c0ab0565 0x9c2102c641040a 0x98203ac0750102) (w 0x24b214ec29d0546 0x42c37345a78402 0xe9c75f410b826e 0x1c5c61445b38b02)) (q (w 0x53418445c387be 0x169a184c33d044e 0x25da1c2c33d070a 0x6cc0b142eb85d6) (w 0x370a0b1c93d070a 0x169e2c083a70296 0xcf407286b102c5 0x17ae3d5842082c7))) (q (q (w 0xa1c40f45ed8b4a 0x14bc1df8afc850f 0x3a2f8c6ab06e2 0x3a071cd7701c6) (w 0xcf44d945f3875a 0x17e61e38c988bef 0x162a2fecabf1595 0x24fc4118359077e)) (q (w 0xd5a300c849101a 0x22e2301c9930dee 0x26a211ec899047a 0x1c3c27c44fd89fa) (w 0x3a303c309067a 0x38d400746098c72 0x3a306c6ff010e 0xf8c0074611815a)))) (q (q (q (w 0x1ac437b846f080e 0x101e23d8ce487c7 0xe5c20985eb076d 0x101c3c48c290732) (w 0x1c4c42587b91bc2 0x203463c8841142e 0x2d6454644139092 0x4ac27387171bde)) (q (w 0x282463e881b0e06 0x104c44a8a1b11fa 0x212c5a487570f72 0x1aac4208a170e26) (w 0x189620f84030c27 0x16ca200c2e50801 0x18be430814b039a 0x1cc4273804100dd))) (q (q (w 0x3fc5048c291036 0x133420f8edb0c5e 0x285c42587570f72 0x21ba037c6ab1082) (w 0x52c20085b3039a 0xe5435086f30c9a 0x1aac423883300de 0x89c508406f8b02)) (q (w 0x12ec1e3803b0152 0x5cc0cc810f03d2 0x1040cb81c90e92 0x16cc6d9806109ce) (w 0xe9c0a58b0d1036 0x1bc44a8a1b1412 0x1d5c26686bd0d62 0x285c389884b1692))))))) (q (q (q (q (q (q (w 0x16040d586ab1082 0x1be38485a68077 0x1894037803b14d9 0x2d2426686a91a8a) (w 0x2b7c27b86ab1096 0x15dc31d8dfe8077 0x11bc6fb800f0db6 0x22640b88a770dee)) (q (w 0x37bc5ac87868153 0x66663e812b18aa 0x12ac290817b1391 0x148c0078e770aee) (w 0x12e40b886b108de 0x1c0c273819911ae 0x3fc47e8a091036 0x133420f80190152))) (q (q (w 0x212c5a487570f72 0x210450b87130be2 0x139c0cc417b8d56 0x206c38188fd0957) (w 0x281443b8dbb1136 0x1ee4266841f02f6 0x2d246a287130eae 0x1aac4208a171096)) (q (w 0x643d180a882f7 0x189670c8ea08a43 0x148455f83e31815 0x148635588410032) (w 0x21dc55f8caf0479 0x35140bd85810a42 0x2b7c355884b1692 0x189201dc4f70076)))) (q (q (q (w 0x12e425d852d0056 0x56c01181988057 0x1fc43dc87571412 0x2d14187828d0056) (w 0x23f407f85d5129e 0x10fa0bdc9630e82 0x56c63e812b1c76 0x1e643aa8a7f1412)) (q (w 0x5ee07f896302f6 0x252470686690279 0x2c34575819d0336 0x30f209ec6b10b02) (w 0xdbc29881930ec2 0x7240b2813d1b02 0x52c2d98b0d1b66 0x5ec6d78581074e))) (q (q (w 0x3fc55f8dab0d62 0x59600c8c8d14e2 0x1c0c47e87130955 0xf8c457417b81fe) (w 0x10fe6a2823d9352 0x8f2255c0190d42 0x1e6453f86a10e52 0x2b2c55f84ab0032)) (q (w 0x2b7c266841f02ca 0x6627784f70076 0x228a01dc5130369 0x39444bc40198032) (w 0xd8c1b880310c16 0x1bf4341800e82cb 0x643e841b583a2 0x17d4111893a8033))))) (q (q (q (q (w 0x24a40f287850666 0x74617e833d070a 0xd8c1008ba70645 0x162c2ae83bf1a4a) (w 0x19b40728d330a5e 0x21244068841142e 0x22aa11ec33d05fa 0x8f435543938726)) (q (w 0x26240e889a90e12 0x1aa433680e50d42 0xbf40f1423d8032 0xeb42cb83bf801e) (w 0x12ae23786f7057a 0xac223ec20108f9 0x319c63c852188b6 0x1ee46b4880d1062))) (q (q (w 0x127c42588411092 0x26a4466852f0d56 0x253c47c84ab0bee 0x8f43508989134a) (w 0x1f44351841f0032 0x381c0d4867a847b 0x1a6c1cd41a994aa 0xe6e2da85af078e)) (q (w 0x24c211ec4ef0479 0x8240d9859b0446 0x189619e82fd0ab2 0x29c211ec23d0fa1) (w 0xb9a303c66d0c0e 0x14c40e88dab1842 0x32343038d8102be 0x3944c489a109ee)))) (q (q (q (w 0x8f400c866d0baa 0xb9e27b8aca81cb 0x1ec441884330561 0x31e4633845b10da) (w 0x253c4ca8cef0b52 0x28d46c6852f0d42 0x17dc312841f16fa 0x3943a084cd0956)) (q (w 0xf1211ec019047a 0x3600b800d0026 0x1d841d88c1b02a9 0x14bc6aa87b90eae) (w 0x22bc610815f119a 0x17dc60586a11312 0x1d042558151047a 0x6400680e505ce))) (q (q (w 0x17444bc401389de 0x340198865057a 0x4e00987d0802f 0xb2a00cc6010d55) (w 0x11341428a410a66 0x21044eb89cb18d6 0x1be40b140e58d56 0xcc4683825682c7)) (q (w 0x95e3008974847b 0x3a009c0131145 0x15642d642858aee 0x794108845c8597) (w 0x2ef46ec8595040a 0x36ea108c2290a7e 0x29620ccc81b0332 0x1b8c0de42e78416)))))) (q (q (q (q (q (w 0x172434d8a870db2 0x6f61c086b10b8e 0x222c535861310f1 0x2d1477c802a8663) (w 0x3c1c3a78a5b142e 0x11c40928dbb02aa 0x1a6c372833101fe 0x8a42d5841f143e)) (q (w 0x13dc1f984cd0b06 0x7945e2402b8026 0xd0c224825f052e 0x22e11485830116) (w 0x4c045802b0989 0xb9c1e1425f801a 0x2bb422e800f095e 0x25dc55f860b040a))) (q (q (w 0x37646548d3f0d46 0x4c2c1800d0b2a 0x1172102c25f0056 0x199c023886905de) (w 0x1a744f281e91b7a 0x1d2419d810f0d36 0xe9c0308041024a 0x7e440d8dbb0d62)) (q (w 0x2034419860b118e 0x104c3ab8b491396 0x2104424884704ee 0x25f44c089791096) (w 0x1a8c35589771286 0x3fc0098229001a 0xc4270898083f3 0x8140fc8f07157e)))) (q (q (q (w 0xac009858304be 0x3404580128057 0x2bb4227880483f3 0xb2a00dc6f90036) (w 0x12ec59683c70c3a 0x1e645a48a7f10ba 0x6c3058371061e 0x13bc35185951a7e)) (q (w 0x3fc00680130b06 0x247c0cc88c68037 0x1d5c3dc897d1286 0x40c35186ab1096) (w 0x2d2430588fd03ea 0x176c355884b04ee 0x222407f801b12f2 0x1a8c277898103f2))) (q (q (w 0x8a435d401b8056 0x4c00d802b8cb2 0x1d405785108333 0x376c1998137073e) (w 0x15fc11489e50686 0x15fc13e40758cb2 0x4de009800d0c16 0x220455f808b0989)) (q (w 0x6c009800d026e 0x126400741378332 0x3504349835b1bd6 0x6665b586ff0ade) (w 0x92c22782f10029 0x8a42e286930dd6 0x1a8c37f857f0cb2 0x34009801b026e))))) (q (q (q (q (w 0xccc10183c08037 0xcf411484750612 0x6c009858305fa 0xeb4563800e826f) (w 0x24b20fcc46f0dee 0xc241e082070b36 0xbf419e822908ea 0x81617f831a8407)) (q (w 0x92e03c80850781 0x73404c82ef01a1 0xc8c03c814e84bf 0xe9c100859b04ba) (w 0x22c19b833314ea 0x160c17e833d0452 0x4dc00d8013001a 0x1bfc20b85f28037))) (q (q (w 0x4c00682108117 0x15c209bc01b12ea 0x19cc33a8479059e 0x2d470680890c3a) (w 0x55c4338785029a 0x36f423886e50702 0x27b434d864d114e 0xfe42d587430b92)) (q (w 0x25c44b3800d0452 0x212c5a489750d62 0x211c4198849101a 0x160c09b895b0d56) (w 0x4c27b888707e6 0x203420340898036 0xe5c1cc884901ca 0x25a44ad872d0d56)))) (q (q (q (w 0x8a42d388c5143e 0x25c449f896d0026 0x1af41b887090036 0x6c4b386a90112) (w 0x4c015801b18be 0x317c277801b18be 0x239400c402b8036 0x256c4ba8a750f0a)) (q (w 0x3840e88333066e 0x3417e833d0452 0x259c015801b0026 0x6600d8c5f0036) (w 0xea405582e90599 0x229a044c667044a 0x256c3c288e51c7e 0xbf4199839501c2))) (q (q (w 0x29d462f833d0452 0x8a4199833712ea 0x3417e833d02c6 0x6400d802b0026) (w 0x642bf82028033 0x4e00680130056 0xe7c53a80af0961 0xbf419e82290666)) (q (w 0x4c62f40198afe 0x3bd470740138036 0x1cb200dc26f074a 0xcba015cc1d1796) (w 0xce419a86f308da 0x178420986aa8157 0x107c009874101cb 0x6c05541378066))))))))) (q (q (q (q (q (q (q (q (w 0xe9c0a585810157 0x1aa427b82350806 0x4dc3588013001a 0x157475f413795be) (w 0x4de09b87d0829b 0x26944dc85d90be1 0x235a0abc0e512b2 0x1aac42085a70f46)) (q (w 0x55c35487090bc2 0x234a0b1c4cd083e 0x107c0ab81630b4e 0x1f443548709099a) (w 0x4de56f81370026 0x2ca0abc55d1431 0x35dc0e38a910566 0x12e20b1c14b0b66))) (q (q (w 0xe9c0b141d181e6 0xcec163823282c7 0x13f2101caf90de6 0x2d24279888f0f2a) (w 0x26942f086ab1096 0x4de09b80130d42 0x19d430c861d0541 0x2c54622864d072a)) (q (w 0x1f42108c6f905c2 0x18747064137826e 0x896269864d0cea 0x134c11286650a91) (w 0x19d41c08a82844b 0x9de32686670dc2 0x133420f80e50025 0xd8c1ca82248543)))) (q (q (q (w 0x1ee444d8c6b076a 0x2d246a288471066 0x2852112c6ab1096 0x52c1f984e50d3a) (w 0x232a112c2250597 0x9b46a782b516da 0xed447e870304ee 0x21e44ff889b0aae)) (q (w 0x15f42c08577001e 0x1ee409b800d044a 0x107c42388330f02 0x2d246a282e1099a) (w 0x8d42f086ab1096 0x896354801309ee 0x1aa4112806f11ad 0x1a7426742258542))) (q (q (w 0xb361d38c331426 0x1af455f806f10f1 0x13dc35482250542 0xb8461280be844b) (w 0x16040a582cc8543 0x1ac411a82a11192 0x1d5c3dc81370d52 0x285c389884b1692)) (q (w 0x4c2f086ab1082 0x27d444584cd083e 0xa82166c4f7044a 0x285c38987570f72) (w 0x2d24266841f1082 0x222c2f086ab1096 0x89400984f713ea 0xb9c03788c885cf))))) (q (q (q (q (w 0x1be3548225059a 0x1c5c3818d4d0055 0x1a43dc8b491652 0x206c42581270256) (w 0x78a015c6ab1b76 0x4ae0078577065e 0x2fcc1fc859515da 0xfcc01585cd11ce)) (q (w 0xcba0f1c9ab12b2 0x8d46198a130b82 0x234c2c0814b161a 0x225435886a903c6) (w 0x4c4dc84f71436 0x13620f1c06f026e 0x263c0f186bd09ee 0xed2037c4ef00de))) (q (q (w 0x1c0c6dd87c707be 0x2d243ab87b905c2 0x78e2f086ab1096 0xfd474f83811d0d) (w 0x1ac41d386210a92 0x16542f48aec844b 0x171420285ca859b 0x25e45b6821b17a6)) (q (w 0x9dc3658109059a 0x18842a4800f044a 0x3409c83a70dfa 0x211c4198781026e) (w 0x231c0e582e10d62 0x3514192897d01ca 0x1784355884b1692 0x1bc00986a312ee)))) (q (q (q (w 0x4240df860a8213 0x1aac351806f12ee 0x25e2084c0130bc2 0xcb45b685491292) (w 0xc9413682ad056a 0x23f461283b5118e 0x1ac417080e51a8a 0x1ee44be8137001a)) (q (w 0x2abc4348b490f02 0x1aac425875712ee 0x42444480ff0bc2 0x39600986a300de) (w 0x3fc0728dcf0c15 0x210450b81091112 0x1a8c2f089770d56 0x141c072c06f0026))) (q (q (w 0x844556860a8213 0x231c3dc88330aea 0x78c4258841108e 0x42444480ff0d56) (w 0x1a8c4a1897d01ca 0x7dc03780130bc2 0x294c19a406f80de 0x39617e833f027e)) (q (w 0xcfc09f83050dcd 0x40443c4109899a 0x19d41488c8b0732 0xe541a986f30c9a) (w 0x1ee41708c5b076a 0x1aac42388331096 0x44c1bd41018bc2 0x193433a82910c62)))))) (q (q (q (q (q (w 0xed41ca83530de6 0x44e1708c5b1bc2 0x16641ee862f10ed 0x13dc26681010226) (w 0x36f4518884b0f72 0x212440688471066 0x1bc00985e10d56 0x104413641018d62)) (q (w 0x1b6412a866b055a 0x1bcc32686750c3a 0xed41b18367072a 0x14c46218c5b189a) (w 0x1ee417081010306 0x28c44208a171096 0x178435588471066 0x40656f86b10026))) (q (q (w 0xf7444682b91b21 0x383430e863f0cea 0x21044e5858b0a46 0x20cc5188849101a) (w 0xed41a98363108e 0x212c3dc8c5b05c2 0x1212089c5e10d56 0xa443ef82af1c0e)) (q (w 0x2fc5a38287051a 0xb844a3888b1192 0x211c41987810eae 0x1aac42587b918b6) (w 0x1c3408941378bc2 0x160414d8435026e 0x133403781010aba 0x28c4424880d09ee)))) (q (q (q (w 0x178435588471066 0x32e463941018026 0x11ec14888ef0c62 0x1942089ca0f0cea) (w 0x1bc466081bf98f2 0xe54089864d0c9e 0xed43e385991bc2 0x258438483dd18d6)) (q (w 0x4044c988991352 0x285c40688331462 0x212442387b90eae 0xb84355884b1082) (w 0x1784266806f0d52 0x6fa080c4f70026 0x1042089cde1080e 0xed41ca83530732))) (q (q (w 0x6fe355884b0f72 0x167c07880430481 0xb341ee888d10ee 0x31cc697800f0052) (w 0x310c0df8a030a1e 0x1b6429185490b16 0x193433286750c3a 0xe5451e84d308f6)) (q (w 0x316c6f083b506c6 0xb8408084f7099a 0x285c42587810f72 0x20cc6de8a311082) (w 0x1aac424880d108e 0x1ac403780130bc2 0x195c0ee8ac08087 0x18fc33a83dd0572))))) (q (q (q (q (w 0x148c2928e0d0c3a 0xed42c58a3108f6 0x1ee44068833147a 0x212c424884706c6) (w 0x178417086ab00da 0x10c2ae829b086a 0x16dc266806f0026 0x12e2021c6b10202)) (q (w 0x1b64291854902fe 0x193433286750c3a 0x210450b86b109a6 0x316c1b188471066) (w 0x1ee417083b5072a 0x3c62f086ab1096 0x160414d8435026d 0x13dc00980f11316))) (q (q (w 0x402021c0430202 0x264c03784cd159a 0x4c27b80431132 0x31e41cc86268087) (w 0x9041218d2e81e3 0x3c4501826d056a 0x116c37786970d82 0x127c1b183950aba)) (q (w 0x202c62d83b50b16 0x1ee417084cd11e6 0x2124406884b0f02 0x33646668a171a66) (w 0x1784355884113ae 0x1bc35487090a5e 0x3c602186bd0026 0xdd42d380bf1191)))) (q (q (q (w 0x1aa41708c5b0e12 0x222c4c589470d7a 0x40642587570f72 0x1aaa09bc0f115bd) (w 0x3c400985e10202 0x4dc03781090086 0xed41ba8d4c8087 0x3c61708b4718b6)) (q (w 0x10a06fc38301bd 0x7340b1404389de 0x42609e82148203 0x225209bc0430e81) (w 0x1bc09b8acd09ee 0x4c021898f099a 0xc1418e404389de 0x2b341b18889067e))) (q (q (w 0xbf417087d118d6 0x10c4bb85e100de 0x90209bc0130d46 0x4ec10d867d0fde) (w 0xbf419f88e90666 0x7fc1dc876a8277 0x91412086bf00ca 0xae415a80390cea)) (q (w 0xb84078837504da 0x210c00240f186a6 0x1f1c078860b0df2 0xd8c1ca813b1112) (w 0x285c4198c5b076a 0x211c3dc87570f02 0x1784355884b1082 0x1a8c170897d1286))))))) (q (q (q (q (q (q (w 0x10c09b806f0026 0x228c002c04303ee 0xef40328b288087 0xed40158d4d01da) (w 0x212c3ab8c270f72 0x1be635836d0d56 0x1bc4628c170595 0x13dc44382350086)) (q (w 0xb8449f896d0d52 0x4c00289710bc2 0x221c56688a28087 0x212c3dc804301ca) (w 0x259c26685e10d56 0x14009897105c2 0x3c62998c948087 0x317a021c4ef0085))) (q (q (w 0xf3a002c043000a 0x74425d884d0a5a 0x212c5a4800101e6 0x2622000c841142e) (w 0x182a021c99310f6 0xf8c4d440f389ba 0x1a84002800d135a 0x240443d899e826f)) (q (w 0x4f600985df000a 0x1435084f701e5 0x120bfc031072a 0x1c341bd41bf9976) (w 0xd5c424880d18d6 0x5a0e8c0050d56 0x15740e880178956 0x18b437b887b037e)))) (q (q (q (w 0x21da0e8c005001a 0x222c44c8cbb02ae 0x7440bf88890152 0x140068c570f3a) (w 0xe5c018841f072a 0xdb40f58c3082ff 0xd8c21441d18026 0x21244068c6b0b16)) (q (w 0x1437b86ab06ae 0x21ec0df855d002e 0x340bf81d10c5a 0x1c4a00bc395000a) (w 0x1aac0378841142e 0x55c457417f8026 0x2bbc4d483e31976 0x176409e804301e6))) (q (q (w 0x107c002800d02fe 0x50a021c0130062 0x2fc64589470a62 0xedc4208a170eae) (w 0x332a0a1c84b0f72 0x22e417e833b06fe 0x264a0abce510c16 0x55c1ee8977030e)) (q (w 0x313414682410436 0x1e041db83630286 0x14355884b0f72 0x10c0098031083e) (w 0xaf457789a88287 0x176409e815781e6 0xe6400b80430286 0x14009800d072e))))) (q (q (q (q (w 0x226a00bc031072a 0x10e37b8c7707c6 0x50e02184f71131 0x72c310882d001d) (w 0x1ac437b81710272 0x182c44488a9118e 0x31aa0a1c00d0286 0x1bdc5e6417f86de)) (q (w 0x3cc57789a9119a 0x1400985d9027a 0x17ec2d841878062 0xf1c021899f069a) (w 0x164425d81e902ca 0x1043a482b5021e 0x1c4c11a826d024a 0x1c0c3e38a0902b6))) (q (q (w 0x54447e80ff18d6 0x1d5c3c08b49142e 0x212c42081430f72 0x1aa40c386ab02fe) (w 0x107c1ca8005001a 0x10e00b80130062 0x3141b18eb30321 0x60c37b81bf0aba)) (q (w 0x26340a1862d0a62 0x302a062c031000a 0x31ac1b18e51159a 0x4c018800507ba) (w 0x264c20c88c882ff 0x17640ab418792ee 0x3140c383dd02fe 0x4c00680170086)))) (q (q (q (w 0x5e0188395000a 0x10e00b837118d5 0x3161b8852f170d 0x26240abcaef130d) (w 0x1402185d90bbe 0xbac00b8013018a 0x7f2021c017018a 0x34cc4058c67069e)) (q (w 0x285c4eb880d151a 0x31ac420884906ea 0x12f448040c58d56 0x22320bfc5d9111e) (w 0x5fc070818789ee 0x5fe00985df099a 0x319c1a785210b1d 0x275c3db88111016))) (q (q (w 0x2d1c3a787550eae 0x253c5c383751a9a 0x3142ec817f159a 0x1433683970732) (w 0x107c2978013072a 0x1db44da41bf899a 0x116c136862b056a 0x319c2cc83751016)) (q (w 0x63c63587c7193e 0x212c3c08757083e 0x285c6998849101a 0x1aac42089d719b2) (w 0x8c36f41cb8a5e 0x9041228c7314aa 0x9b422d82b51406 0x127c3ed880b0b16)))))) (q (q (q (q (q (w 0x275c4068d3319b2 0x21243dc8781142e 0x19b4355884b1082 0x107c2978013000a) (w 0x5c02181bf099a 0x1540cb80de8047 0x1b941568233140e 0x308413685810296)) (q (w 0x63c1ba8369119a 0xbf40bf8b87159a 0x107c0df80230bb2 0x1af41ca800d099a) (w 0x5c29780430026 0x25ec07089788047 0x107c06285d90bbe 0x3161cb83990d46))) (q (q (w 0x22220c7c3d3001d 0x1a8c0e588c71272 0x4c06280050cda 0x232c49c888c837f) (w 0x21920e5c3f101c2 0x2b320e8c0130bb2 0x177c0e581d10d46 0x8c06281bf0bb2)) (q (w 0x8e0218013002e 0xedc4458375017d 0x251c3dc875701ca 0x3844c340c59316) (w 0x6fe35085df1312 0x26402641cb8d56 0x8cc25085bb039a 0x9140358ac510d6)))) (q (q (q (w 0x281c139821b0b02 0x9b40a586e5055a 0x25dc06288c9131a 0xda445581bf0d46) (w 0x1e041db837706ea 0xbf40e5884b0f72 0x3402180231316 0x5e00b80050026)) (q (w 0x319c405834f0499 0x2aa2011cd33168e 0x11144664043827e 0xeb4142404d9352) (w 0x31637b8cbb08de 0xbaa0dfc44104f5 0x302a0e5c98715de 0x24dc2b786f10cb2))) (q (q (w 0x5c1ca80050dfe 0x74435080f283a3 0x7463518395000a 0x22220eec4ef002d) (w 0xd8c1b8813b168e 0x2aec1ea84c88277 0x78e46385750c1a 0xedc4a183950275)) (q (w 0x1e040f1841f1a9a 0x1aac42587b90eae 0x4c00286ff072a 0x5c35181d103ba) (w 0x1dd42f785468277 0x127437f86591c2a 0x1a4c35b818e83a3 0x15bc0cc86ef1202))))) (q (q (q (q (w 0x21c37f8013001a 0x2192043c5cd000a 0x342ec808703a2 0x307a043c0050026) (w 0x7d20c7c6ff0ade 0x22c0b88979140a 0x113c2b5828b0a0e 0x22e14186ff1bfe)) (q (w 0x22c3058375076d 0xa0c0c787b91692 0x5c35180870276 0x212c0068005072a) (w 0xe5400b80870d56 0x111a045cc1d002f 0xdc4589413b83f2 0xd8c51241718f46))) (q (q (w 0x5c44d481371ca2 0x26244808017000a 0x4de009808b0bb2 0x163c22d841b1405) (w 0x162c25b80230f8e 0x35a4385880d1b62 0x1edc2978a1713ae 0xed44d487b10f66)) (q (w 0x3409b817f018a 0x142ef80170cda 0x253c4c484cd083e 0x8e009808b0bb2) (w 0x4de0028aef0279 0x55c0b88acd02fd 0x133400b8023026e 0x14009808b0bbe)))) (q (q (q (w 0x4de0b8843e8047 0x12ac57d85f91351 0xed43d88a5b026e 0x1400689011312) (w 0x22c2ec85cd002e 0x9f44cf41378026 0x1734002800d15de 0x61a09ec0130bbe)) (q (w 0x5c40bfc0e1159a 0x29d409b8157027a 0x1400684cd0046 0x4c04585df002e) (w 0x1e8c68b860a8047 0xc344bb897903d2 0xebc3d88a5b0d46 0x177c00b800502ca))) (q (q (w 0x22fa00bc0130116 0x8c3e8801701c2 0x5e009808b0bbe 0x4c2ec84ef10c9) (w 0x2e22011c0170116 0x8c32c8b6b085e 0x1437f85cd001a 0x5e00b808b010e)) (q (w 0x302c65d872b1b09 0x1aac424880d0c06 0x33640df4023800a 0x275c29780d91932) (w 0xb442cc866d15be 0x21e355884105b2 0xe9c44d83e31415 0x2d1c27b80a88117)))))))) (q (q (q (q (q (w 0xd9472887871172 0xe54045872d06c6 0x1c4c04380231a8a 0x1a8c20f8005001a) (w 0x1d5c00b82d905a2 0x210450b884b1692 0xf12011c0130d56 0x79c3258c75014e)) (q (w 0x21e25080e7039a 0x1d942b387450371 0x2a6424880d1096 0x8c00680c51815) (w 0x8e41cd40c5800a 0x21d415585fb0132 0x18dc458820f06c6 0x3141ca8a750e5a))) (q (q (w 0xb3c002800d0c06 0x210450b801705be 0x31601180130d56 0x1f5c06cc80b0e4d) (w 0x275c2978cd9151a 0x342c08086826f 0x5c641883ee82cb 0x222c1c981651192)) (q (w 0x1a8c16784bd02cb 0x251c42587570f72 0x2124406813710d6 0xb4416c86ab1082) (w 0x4c16f80050cda 0xd8c5b94187802e 0x1cb431b820f1156 0x61c1ca8a751c7e)))) (q (q (q (w 0x8c062813710d6 0x1aac4208849101a 0x3416f82d105b2 0xb3c002866d0026) (w 0x8e351841f002e 0x3164cf83e31159 0x1e244a888130b1d 0x210463c816f0152)) (q (w 0x2a63ad8849101a 0x2a40a1821f0099 0x35143c080010e2e 0x7bc50b81030e26) (w 0x1f1472d83650756 0x212c5a488550c1e 0xb4400286ab1082 0x1a8c20f80170026))) (q (q (w 0x40e00080a8809b 0x396c3e2804d0116 0x21541d583650c1e 0x346a28713018a) (w 0xb44351841f000a 0x285c4258b49002e 0x13600986ab1082 0x1bdc23783ad077d)) (q (w 0x180c02683dd0c5a 0x1a8c0028013001a 0x4da026c0230b2e 0xb4416f86a3083e) (w 0x2124406884105b2 0xb544c3408b8d56 0x140218164818b 0x1ee416c82d1059e))))) (q (q (q (w 0x251c355884b0eae 0x5c00982df10d6 0x27cc0388232826f 0x4fc08a833f03a6) (w 0x232445581711116 0xe541d383a51c7e 0x251c43580c5026e 0x1ee43ab804d0116)) (q (w 0xb64355884b1082 0x19b400982df05a2 0x1a8c20f8017000a 0x15740a440238046) (w 0x140068d450e1a 0x8e01187d0809b 0x17f2038c6f71bf1 0x9ec36040c589ee))) (q (q (w 0x4de4eb8d6919b2 0x57c0b880871199 0x121c27b8b57111e 0x163c2c5845b0aba) (w 0x343d8874f100e 0x268416780050cda 0x21bc16c82d1129e 0x14bc00b801305be)) (w 0x10f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,113953212425734460161728531),(1,2040039),(2,16107864185),(3,23112760237626585604553610374489573550683089739799),(6,163),(7,14631420108),(8,69289741610123846512237058394652581940),(9,14228070440),(10,77380144857960215316136109),(11,116556353413168),(12,1085494514661359656),(13,9224371937138867191958),(16,153933305790469),(17,8486511196779278303317),(18,1589821251701121029),(19,84634842762101855451463685),(21,2454434036764687140827306542702612),(24,8322211925),(25,16979255381),(26,16175112405),(28,13577366650333441073193),(29,86441664509216638592270350),(33,118210251923508),(35,8560081975006121230376),(36,32040297675368920990933023),(37,14610298719827592052777),(38,871602884280025370920435228701),(43,136354811519096),(44,549711270910478348705445650567),(46,136353804124263),(47,139104932347956),(54,66528037273641),(55,2454434036764687140831155504537625),(56,9335137996365947863216),(58,8892371064112636403752),(59,1116976830026424440),(60,9195020328),(62,72846340749784110129520680),(64,84121834528808),(65,74958714018894321384407102),(66,9195003944),(67,566268078222563408679563908049805123428404),(68,1040427731861512232),(69,309521583959927511461520613417),(71,8053940326),(73,1013431426018943109),(75,71334740884036637108084869),(78,59243748473242993550229637),(79,8707854109071897763973),(81,515044717463179285298995593348),(82,123622995624126565484666905),(84,4549903340576678518152304512421208330938318866),(85,5071196681653200539107054826307734),(87,1085469776657268776),(88,67798660490777699302040510613112242205),(89,113260906021007),(94,1441196415006154761),(95,53174799168554637821224831493932834841),(97,1130498624762978356),(98,69521167290809353037848629),(99,9335092956520309342367),(102,117108525670534),(106,26296055177628833498177540),(108,7708187260729672706917253289517072),(109,279808000370424893023302664236),(111,8449410521610939695156),(112,15504023604),(113,64987289931640292439728278),(114,1441270088526626864),(115,968361341596360756),(120,1585335795895246925),(121,72845676793112538393657430),(128,594280740282933103197762494505),(129,305338844496202727965984524367005986675786045274185756),(130,119687567288493311217205314),(131,1711543788650274861),(132,23112671055066888795390247706299584841408138420374),(133,101165338615860),(134,86321663205428),(135,1387137824704372755),(136,117107988783156),(137,58491711169031809867253138237641973785),(138,86321931657268),(139,6936804518167793008680),(140,86321663090740),(141,10268893316),(142,117108525670452),(143,117107988668468),(145,32154296157679423409392996117591471140535823024132),(149,76472896987333795291644071),(154,5639163528149288055003540894064646),(155,1032479775828391189484495290412),(157,40047821151071903423029358376666955817),(158,8523364152530252537961),(166,619042563678225061007240380511),(167,7895918115861831000198),(171,8892371098201657999456),(174,633901773527678430297562775605),(176,1139543212379357236),(177,72544035679068982391070761),(180,980480550526275350749570637851),(181,10323037385190202501307625255202574572624629907476),(182,9335092956520309342365),(186,1265567024655278121),(188,999920078253432979),(189,3791562296360821910171568758065473161472958473),(191,69823398633109824769261609),(194,10367538570177045381128),(196,169328750534676),(197,968371788164882567),(198,139104932773974),(200,139104395952316),(203,67102393467518591308046478),(208,623988277066311086771828523061),(209,66497856775239681491230772),(210,671110017394835484),(212,34714767393885434938667962935482419152891448508460),(214,2821381864778700887678782784684391109597798422),(217,125906698272808),(218,61662227279252760223203473),(221,74959156884873877102927957),(222,344404307621648861610824697999007908356253),(224,3732404118460760474107254697328692),(225,1531277205459083284),(229,1085494518822502496),(232,1085494518890348706),(237,207993875794555024665588318212),(239,623994324093756107127457480757),(240,75261720426218402313830440),(242,12819202169),(252,9335137999663542845492),(253,10773132750418941878276),(255,10773348927599370608644),(256,95118829191208),(257,619039541068568668145546608681),(258,846779546632224820),(259,90718635196456),(260,125905154768936),(261,125905155432488),(262,940911810001746966939828617341),(263,125905692565556),(265,125905155432500),(267,1026915284114505769),(268,136903559741526),(272,34156065573279591496491028),(273,11745419304),(275,11208286248),(276,15503515688),(277,127004801294376),(278,8892402627244522250385),(281,1035923583015108649),(282,1116994422614433833),(283,1062182780246930390111800762393),(284,1135023664799686749),(286,472950223541132554774550478888),(291,3394583748519789797396),(292,279807395833728110513388732462),(293,127003392024616),(295,101716705206312),(296,1819512527667970077),(297,1117018615964434484),(299,13909980055241801605204),(300,8560118009300832780328),(301,1080961229026328617),(302,8560118003803140194344),(303,62870525909568882736169000),(304,8560118009300698333224),(305,4095636594410358423596),(306,616566683009358485700018733108),(307,1085495069048881318),(308,2271892346101135253292024943034417),(309,130857119236286),(310,3910993502291873857566),(312,80273342496821),(314,968371787158249616),(318,1139543212447031458),(319,10920940921525658525704),(320,102266259734690),(330,126034501461787381667758092),(333,131956362371276),(334,8744801627218558124072),(335,544757999522153730336105742449),(336,3568538506166218326058950428907607129158000660),(340,72846340961487932533964896),(343,89464680084040120937947153),(344,435582201118127718644768872790005134082079),(345,8486254462465070981161),(347,563005484932898857),(351,563009333559517271),(352,8121049174),(353,1153054011261821104),(358,139103724937421),(362,1878069770868662313),(365,63140865378314569076675581791762399248),(369,89464680084040121072164881),(373,15034138720),(376,132503030833192),(378,132503030603816),(379,508960090515537937),(380,9150666052579048063017),(382,1466420),(384,828752501658509364),(387,8855139785649448198164),(388,118206560108584),(392,5111736729969242351476107371397161),(394,1022420481855356980),(395,1842040974185308206),(396,1031441972680376372),(397,846777896962129972),(398,846777896961998900),(399,828760198978109492),(400,846774597487591476),(401,846777896022474804),(402,1139528367697264668),(404,8523404686578112266292),(406,127007485845649),(414,12415565864),(415,12416393268),(416,16711622708),(417,12416393256),(418,16711622696),(419,1139537163924963430),(420,4169419053360532922393),(421,136901613223976),(423,1585335794821455903),(424,118209245290548),(426,277331515718263861816842534956),(428,954848891298807869),(430,1139547609822363810),(431,136901949448244),(446,103916399468596),(448,1139514621251829917),(450,139099831173160),(451,139100905775156),(452,76473450213997476484194449),(453,122060220711059),(454,8154424768003639320629),(455,940931148534572090232270241845),(456,1130504672009945140),(462,117112150016204),(464,8191196629828961018006),(465,1531277205459083332),(477,32039855012066195602448405),(482,9798992004),(486,1589826197825953833),(490,963856090553565245),(491,126034206458020482953945166),(494,8412152194057900466201),(495,262463237929012188375112933380),(496,4888575746503794659020376374313012),(497,1139543211305615517),(498,16175145000),(500,1878069770868924493),(501,1824013929413140486),(502,968368488757534772),(507,132506654400552),(509,9335083923479846879284),(510,1035945575865442438),(512,13577312605488242499601),(515,1585329197751590943),(516,1585335794821341201),(523,139104395993295),(526,1337626270712234020),(527,876630),(528,15053020595190753755202),(530,1387137823630499845),(533,47192624274229454968167250124931039263),(534,117108659953811),(535,15101280465),(536,56494056015493839417948360825565659140),(539,1585335794821365789),(540,193520556818509),(545,1040457422299242536),(550,1711436584387829820),(553,87421308928086),(559,828756900309024808),(561,1531271707766267929),(563,67405252188283597323616392),(565,1035950524204638342),(567,139104395911375),(570,118209849376915),(574,72846340749789057327202344),(576,37782658542159797596684305),(580,945843343459516563),(581,37782141979266043579965460),(583,1585320401457307733),(594,436900846740611092),(607,1085491219684229282),(609,13577312601638340780073),(611,32039855012066195602448388),(613,1031445275242373267),(617,8855509139100526166206),(618,309515236361419176376063467545),(619,175930249445405),(621,414377898519240726),(623,544746211536181795868957089844),(625,9445818459157528158248),(627,1531270604227944453),(629,101166613708852),(630,136905372401704),(636,1031425479670136872),(641,5679337158002905140103077129609241),(646,136904835899432),(651,132506789388328),(652,136904633532512),(653,125908443668532),(654,29058646064),(655,671105071203450965),(660,2150175606465101724096830399414301),(670,479138177808791629520348145696749822427164),(672,16710811732),(673,1071981519777022111),(677,34088820318228),(679,1139542661952872654),(680,67707742059714627722715161),(684,15638241320),(685,8560226106688616677511),(692,1117025213370474616),(694,4612077878327770341401),(697,139104396050663),(700,9150589481488032718968),(701,4612194984565418565661),(703,132506789404712),(705,15638257704),(706,1008928926440464542),(708,1117015317564457080),(713,34155733486817281222803473),(715,15436906723),(717,574461306762596789910957735976),(718,8032705750616561405189478536462367),(722,6490680590218210865775342847918111),(723,140753596244127),(725,1044962122311188520),(729,75566719199015826537832598),(732,1819512527466668073),(733,1085469776657268881),(734,270242367599198228),(735,68725181423645),(737,3568273057008357681250120187246526333985013764),(753,68726255099945),(755,8560320682279919001733),(757,279806488733480985624857493553),(758,53171655412403580108436261442482028575),(762,846777896961876020),(767,8560320687229130383496),(769,1085490663821090912),(772,1139543212782469326),(773,138552828133500),(774,1085491218946179231),(775,1842030525804879918),(776,981896879624298639),(778,1080981019094589574),(779,3579082729298824781846),(781,15089828501747556081668),(785,1139536613564719249),(788,136901815214132),(803,1080994217999302828),(804,1135039063399170220),(809,8560329699925473673366),(810,981902929958592674),(813,32038858770776679908712478),(821,1080995317645164718),(823,139104395894989),(834,828749752678121524),(847,4169441576857368928286),(851,218261112012886),(866,72845898136035275568423069),(872,1139547061340799028),(882,118209446723743),(897,1441321209106374676),(901,3449113),(903,1080950232232017972),(904,414377896640167956),(905,186922681524277),(906,1751958533056086060),(907,1823994134176776196),(908,130856582103199),(911,229252201357332),(912,2629913),(914,11843318661460032880688),(918,66527433310268),(920,3318025),(923,1139537709519003701),(925,3350797),(926,3481873),(927,3547409),(929,127558852591791),(931,614081130122138649675026276472),(932,25994340227052891329839108),(933,3318039),(938,3514649),(939,3547417),(943,3514653),(944,3547421),(945,3383583),(946,3547423),(948,3252517),(951,34156213156237184156172336),(953,208923115102261),(954,132506655137968),(955,89464348029139843910148101),(957,2892073),(958,3481897),(960,3547433),(962,131955824976004),(963,1783483730447679532),(964,14942340130748496445506),(965,1711436585461653564),(967,37480722248663321169739820),(968,114861382656086964934770764),(975,33852911673054519103692804),(978,207993875794555023565875363844),(982,435579043897361968613270922093486078681105),(988,3547457),(989,626464157218677831915835392145),(991,68725651234847),(992,139103389237300),(993,3318085),(1000,15436791929),(1001,279249566853939220),(1002,136354878636152),(1003,3318097),(1006,136353804419100),(1008,154489772744724),(1009,1878069770600488980),(1011,194067829268500),(1014,9445818463007228567728),(1017,4612172460519632535612),(1021,70125593703468927250366550),(1022,136901949571124),(1024,562979092157333512),(1028,7674566198024459092103),(1030,3514721),(1034,3449189),(1036,120410953269398),(1037,544992731194359816),(1038,563003286044237884),(1044,846777895552704564),(1046,17181663391),(1048,175930249535519),(1049,3481969),(1053,104465953792135),(1054,4422080338314117699579800034803847),(1058,1445708812404367385),(1064,1261055727171215367),(1066,1387164214594281513),(1074,126458199482470),(1080,86441664455166845994090518),(1085,139104396042430),(1088,123159664599136),(1089,9150616468997178064948),(1090,1878056573977665577),(1096,117661972095060),(1102,7637672709877039988872),(1105,126458065264724),(1106,1117012568181407864),(1113,176480005562397),(1119,125358687854692),(1121,4612194984565083177001),(1127,860291444220592181),(1134,126458200227924),(1135,279804675418570056375554252825),(1136,4612068857383009550348),(1137,1116976830361927800),(1140,104465953898548),(1141,9298244508218461790415),(1145,68727060791341),(1146,479136350120297424656264737148861141057567),(1149,1711436583582441549),(1150,1387155418434150425),(1152,1035953266741813289),(1153,8892344075504718160017),(1154,1116968032187777040),(1156,9150242661430939549736),(1158,56825417196149820548546612),(1171,136903425425432),(1174,103366442385460),(1175,136901815468084),(1176,851275997957562420),(1177,140754200363060),(1178,846777894210412596),(1179,139103322169534),(1180,10671562804),(1181,1139514621251829812),(1188,626473226191728006767756697757),(1189,101166815035444),(1190,8449437545956878884916),(1192,123314344747336099095494722),(1193,125904350126132),(1194,1022420481855488052),(1207,70126147029240944149037108),(1227,64382089098034530724585524),(1229,3837107434709196111889),(1233,122113314174700370147098665),(1241,118209849319476),(1246,1031425481348718644),(1247,8449437545957482864692),(1248,2892057),(1251,37782916828106975731023932),(1253,3416421),(1254,3468379737509561810964),(1255,3579060201952221798408),(1256,12618009843414641926169),(1258,3383639),(1259,3416445),(1261,31433842382078812268707848),(1262,563009333559541852),(1263,563005485268844621),(1264,154485410668564),(1269,76473819184907197804101684),(1270,169328347684889),(1271,9150598491985956544632),(1272,139104932954332),(1273,91269733990452),(1275,127004264505479),(1276,8053751832),(1278,15100747896),(1281,262472003637517751443241058334),(1283,6420241645857945133108),(1284,1261054628464893974),(1285,138551283908638),(1290,101167016435862),(1291,3416405),(1294,126458064986196),(1295,127008962699430),(1297,76473450421188897732288669),(1298,34088887427092),(1301,3449173),(1309,9335079439120800653364),(1312,262470492037476332793191841836),(1314,7895909108658213396501),(1315,594282856124500891624589729940),(1317,614066016483033818049145937940),(1318,132506654990502),(1320,175925082054687),(1323,990909030103818292),(1325,3416373),(1327,270245116378267668),(1328,67101729398243836627697809),(1329,1040429382202810518),(1331,10268639318),(1332,1080985420899664029),(1338,12819202210),(1343,3514709),(1346,567611759503734255396903468784800263159852),(1350,1819512527466643500),(1352,138001461330070),(1354,563012083076472849),(1355,85838345315539249942134796),(1357,4612172464368527114300),(1358,563003283292266521),(1359,563012082338471996),(1360,68725651185700),(1362,4169419057209629024276),(1365,3579060207449779937300),(1366,229256563433492),(1367,1261030437329993745),(1368,29139004497942),(1369,39881302513753237893680934626924855430),(1371,954842291477291049),(1372,2629929),(1373,77380144799411770892738717),(1375,563003285439946777),(1377,140754468847838),(1379,140753462059223),(1382,8522832658500157775897),(1383,3449129),(1384,3023145),(1385,13614165527149926465572),(1386,3579091736498750930966),(1389,229256563753020),(1390,563003285909930044),(1393,229256563884092),(1396,9445818460806594298029),(1397,1139531116677685405),(1399,132506655170775),(1400,34155733495824480477560849),(1406,563003286044246076),(1408,111225787599531549271654441),(1410,563000536660877337),(1412,9445818464106941382829),(1414,137454927200415),(1419,563012082606768169),(1420,68726724927536),(1421,8892344075504718184593),(1422,563012082606710825),(1425,1535796199658586172),(1427,113260906135695),(1428,1787965337157812228),(1429,68725651185684),(1433,562996686222467094),(1434,1261030437330010129),(1437,31435797935115607229014021),(1438,21476286526),(1439,990909030104408212),(1443,119996218156275477900419097),(1444,3547445),(1448,4612194984564613259293),(1449,436900847076155412),(1450,124807321796758),(1453,14610298737421724516418),(1456,3023201),(1457,34156139369260889183748144),(1459,141303955292272),(1460,120410818732189),(1461,132506655138011),(1471,1751936540138848260),(1472,67102393472023290916814995),(1473,154487558414356),(1482,262470492037476332793191866409),(1483,137454121820307),(1484,1139547059529613432),(1486,1585329197751574557),(1488,235299515310100),(1492,1711436585461653596),(1493,563003286044188725),(1494,175925887311889),(1498,13614165527149926465544),(1504,963857191877664901),(1505,66497856833787026402869393),(1507,1117010915222388856),(1508,126454038454296),(1514,7342632901535245418628),(1515,137451705065567),(1520,1121524414547886164),(1528,9445818459158669033647),(1538,132506654916774),(1539,31433842382079911780335633),(1542,136353737015392),(1545,954848893111279751),(1552,1135033560404377661),(1556,14906410425567597281333),(1560,32988905996324),(1565,31433842382079911780335624),(1571,123314603042287727034376258),(1573,111225344864159682825822285),(1574,175924880678941),(1576,111225787599528250737033264),(1578,14647012049144898576388),(1581,175929444237353),(1582,175934544945193),(1583,117661972242516),(1585,1126021966526472382),(1587,1585335794821480533),(1588,1126026365982359730),(1589,66527433293872),(1590,138552827412601),(1592,1117018059497611305),(1596,1585320401255964703),(1599,136353871233108),(1603,1585335794821480477),(1604,1387177408666705956),(1608,3579091732646768836616),(1609,70126220933327874010955926),(1611,408554369103544751602471739409),(1613,175926021627933),(1615,1585335794821406800),(1617,563012082606612509),(1618,9150553403207352852573),(1620,127558852821127),(1626,277330608654923736974124138512),(1627,851249056633888809),(1631,136354877866071),(1632,1135029716073283614),(1639,72845455265533977341075596),(1642,131951194325124),(1644,208915598639163),(1649,132506655146199),(1653,12986944727637142265879),(1654,132506655146182),(1656,12544240884268098854917),(1659,1139534415615606868),(1660,1261030437330010119),(1666,4169450606599229636625),(1667,105016045478050),(1671,9335178527112722612397),(1672,990912328840544404),(1674,1585320400987488287),(1677,136905372770488),(1679,9445818464107209556049),(1682,9445732866023583219874),(1683,9445818463007429894320),(1686,983009019209995691254937231378),(1687,1531276106215890964),(1690,1261055726500126740),(1693,16644882519),(1695,127558852821199),(1698,169330495365149),(1701,9335178530960543547549),(1702,1783483730783207455),(1704,139104932823228),(1705,9445872512798148518008),(1706,237502900961340),(1707,175926021529617),(1721,72845344589573134576918664),(1722,15089733919008555704326),(1724,1585320401323089951),(1727,136904633532440),(1729,1040435979473903751),(1735,97867676246166),(1739,175930249560117),(1740,126459139768420),(1745,1062977070777532553),(1747,1153060608801079458),(1753,131957436235919),(1754,74959267587870612826202232),(1755,1022438075987951764),(1757,544992731194376212),(1758,7464798320405253631385951831597073),(1759,68725987065885),(1762,10551960982613777358867),(1763,2150175607069896720337864199553028),(1766,3023169),(1768,1261055726500126728),(1769,126454441107486),(1772,127558852845743),(1774,131957302001805),(1776,1585329197751640141),(1781,1044962122311327951),(1782,8892402627796626940069),(1783,19948751844240868136501252),(1791,1153054010657570978),(1795,13577312604388730724400),(1796,175930249420817),(1798,139104060407996),(1799,1126030763625906338),(1801,16710795288),(1803,72543150154257864512987270),(1808,1950106469487812616),(1831,1153043562746863769),(1832,139104396026044),(1837,1819512527668027438),(1840,9445872513899338105005),(1849,105014904504479),(1872,93098061459254595310223364),(1874,1116980128896811128),(1877,9150287705672744869909),(1882,4612122918174616682527),(1887,619042563678369192688057835670),(1889,34156213174255431157792848),(1891,1585329197751697425),(1901,175929444253713),(1903,508960090515554321),(1904,633901773822790251698073624663),(1906,13577312605488510992431),(1907,15053475467550016503874),(1911,3726656680787848798228),(1916,12544258903614410760212),(1917,1139543212782575778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752569 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a09bc52f026d 0x26a409b87d1018a 0xb6443784a100e2 0x24044c482df05a2) (w 0x8c2e685d90bbe 0xb3c002866d0026 0x198449d4023802e 0x12038ce5103f2)) (q (w 0x182a043c02315de 0x179404380c584fa 0x21e0118005001a 0x11bc56382c3001d) (w 0x196400b82cf0dee 0x33041354137800a 0x19640008ce30152 0x183c1b283ab0e26))) (q (q (w 0x267c42a8e5b0f86 0x8c50b8d45026e 0x21044258b49010e 0x1a8c20f80050d56) (w 0x600b801305a2 0x1f0c00081031415 0xeac1b28e5b0c1e 0x1c4c09b899f10aa)) (q (w 0x1a8c20f80231a8a 0x212c5a4801705a2 0x4c3558841142e 0x4c006813b010e) (w 0x1a8c00280230cb2 0x8b41c44001810e 0x21a453a804d064a 0x203400080f30c16)))) (q (q (q (w 0x1aac42588491692 0xb3c009800d05be 0x8c32c85b7002e 0x1430186a3000a) (w 0x19b404580128003 0x1360008017000a 0x2f0a043c59902ad 0xfb408a81d31262)) (q (w 0xca4154408b86a2 0x261c16a85ef19c6 0x1aac4208001010e 0x1344bb8023000a) (w 0x312000c0130d46 0x1734002800d027a 0x5fa026c0010046 0x177c01184cd1542))) (q (q (w 0x4c00b80010476 0x2a82043c04d0a5e 0x8ec01180e10a5e 0x13400980170002) (w 0x4c00085df117e 0x42ef81cb010e 0x600280130046 0x18dc3f6402389de)) (q (w 0x1dd401187d0809b 0x140008017059e 0x9c200bc8a30003 0x29c0b980d100f6) (w 0x714050849b0b76 0x6d41d081c714c2 0x347a011c1cd0272 0x23144338d150b76))))) (q (q (q (q (w 0x29d41d38d570c76 0x341ca839f0dd2 0xf8c453407b8dee 0xe5403d89651936) (w 0x1bdc0b0887b1586 0x338a03dc659001a 0x1964396839504d6 0x203403d897506e2)) (q (w 0x259c00280171092 0x4c355884b0f72 0x13dc44340878002 0x5c4b28087159a) (w 0x1a8c000801312ce 0x17bc3b9868a810f 0x3c635849b059e 0x5c32c857d0aee))) (q (q (w 0x219c42089d7000a 0x212c3dc8371175a 0x317c00080130d56 0x2124406807b12ea) (w 0x1400b884b0f72 0x21c00989670d56 0x22c55b40a78002 0x2594566888701ca)) (q (w 0x1a8c0098001001a 0x1574053858b0a46 0x203403d8257010e 0x1aac42588490f72) (w 0x1400b89670026 0x341c36d407b8002 0x369c67b800f002a 0x1bfc20b887b1df6)))) (q (q (q (w 0x317a00acb6b0cb2 0x83448140878ade 0x219c1ac82cf0946 0xe546ab872d076a) (w 0x212c3dc86ff0de2 0x4c355884113ae 0x5c00a89750cb2 0x4006800500f6)) (q (w 0x5603d8001010e 0x177c4b48aef18bd 0x542ec896b000a 0x17b2000c0010026) (w 0x49c2e140139062 0x2d243dc87031b76 0x200ac6ab1096 0x82c130401789d2))) (q (q (w 0x2ca203dc0850ab2 0x3b43ab8c5519f2 0x212c16c8d4d01f6 0x1aac635872d0056) (w 0x3c420385a4810f 0x99a045c34f05c2 0x184406740a78452 0xbd4054c1cd1ae6)) (q (w 0xd141a18896818b 0xfcc11481bc81cb 0x3afc071826f0b06 0x160435881cd14c2) (w 0x38e00683a70296 0x3ce76d8dcd0801 0x2c3432680e310e6 0x13d446a86b10b02)))))) (q (q (q (q (q (w 0x285c0bd8a088207 0x201c3dc87571692 0x3fc2c68c911022 0x1c2c273815a826f) (w 0x1ec43d98c55142e 0x2d6c2f58c290fa6 0x4ee07f854b0f12 0x4ec2b3847b026d)) (q (w 0x2574266841f0206 0x16dc353410389ea 0x24415687390cd6 0x1c0c060802704da) (w 0x2d2439f845711fa 0x280c23287b90eae 0x120c200876f1072 0x1bcc439864d05ca))) (q (q (w 0x60c46a858101c6 0x1ac44ae84cd083e 0x40c1ca80ff09ea 0x296c0f983128123) (w 0xedc2de87b118aa 0x2d6c2f58a410c1e 0x4f607f847b188e 0x25442f5860f0b79)) (q (w 0x4f409b85670362 0x2441cb8399027f 0x14b429280ff0206 0x13d44ae84cd083e) (w 0x13d427b88970a46 0x40e27b88968123 0x13d44db414389ea 0x342048c0910293)))) (q (q (q (w 0x125c04d87b9167a 0x24144398811039a 0x4da068cedf0b1a 0xf8c04841378ace) (w 0x183c5124091801a 0x341f1415792a2 0x2414062887282bf 0x3be43c740c58ad2)) (q (w 0x18c3a48293021e 0x56c01380c10cee 0x285c385873d1066 0x1ec43d987b514b6) (w 0xb9476d84650fa6 0x2294439864d01a2 0x160457580e3161a 0x115c23d813711aa))) (q (q (w 0x50c07f81570a96 0x14b435e8523099a 0x26dc4ae89af0122 0x4fa013c6b102be) (w 0x3fc2968525072e 0x267408485b28183 0x2c344db89a70b9e 0x340a585810d62)) (q (w 0xfcc1148c9281a3 0x23542c0814b01a2 0xe540a180c101a3 0x26bc04885cd004e) (w 0x9e0af89b712ba 0x1d9c46a812716fd 0x25744ce8ea11292 0x2d52060c00d01fe))))) (q (q (q (q (w 0xfcc11485ab0ca6 0x10406085cf134e 0x285c385815b09ce 0x1ec43d9812514b6) (w 0x1ac42e683b50fa6 0x342060c14301fe 0xb5c06083950732 0x17342918027055a)) (q (w 0x13d40af89b70122 0x27b2013c4f518fe 0x14c463f40919692 0x1822060c027116e) (w 0x11bc4f8835d0aee 0x233a068c523001a 0x1bd414d815d0c8a 0xc4f8835d1aa2))) (q (q (w 0x9c29180d1001a 0x32944dd40278182 0x14343574027804e 0x9e27a80268183) (w 0x39cc14083030669 0x27840ad40d1801a 0x14bc27a8c7e81c7 0x43e07f82208213)) (q (w 0xb3450f8deb0255 0x49e1f985950bd2 0x26bc093810f1339 0x13a44b989b7134e) (w 0x43e01381091376 0xe640d88e5b0b79 0x3fc2b387890276 0x4943ab8a08824f)))) (q (q (q (w 0x57c087412b9072 0x13a44b98531116e 0x4ea087c1091376 0x36c1ef876f08f6) (w 0x2cec1b6836502d6 0x175c17080ff154a 0x16f4092801a826f 0x3435883630702)) (q (w 0x2ac09586748037 0x383c53a861d0c9a 0x3fc00d8d0f1c1a 0x20a00dc00d0d62) (w 0x16240d68623000e 0x133409b899d0036 0x8d44ae89af0b0e 0x175c17085b702a2))) (q (q (w 0x4044394007936e 0x16dc07f81ef1336 0x20e2c089b70bae 0x6e041801b1339) (w 0x148c00388d50b02 0x14b42928151046a 0x26ec2db8531116e 0x26dc2eb82e10212)) (q (w 0x9c274810f12e6 0x49c00d88d4800f 0xb842eb80070aba 0x25744d78523136e) (w 0x54411a81091376 0x22dc2968525004e 0x16dc27489730a62 0x57c45b4007821e))))))) (q (q (q (q (q (q (w 0x26ec27489730a62 0x1e08180070212 0x4f200dc15f1375 0x11ec09d8399072e) (w 0x1e27a8006804f 0x20e55787211759 0x2642055c58102c5 0x1e00384f509de)) (q (w 0x4064dc852f12e1 0x119a084c80d0225 0x1514007410f88e6 0x91c4b941138aa6) (w 0x1c1b780f709d2 0x10c2095c897024f 0x964038025142e 0x21cc23c825f14c1))) (q (q (w 0x1840128ec70b1e 0x2e0c504815b0082 0x13340d5814b0b02 0x3407f895d000e) (w 0x163c63c8026804b 0x5ec0ad40279bc2 0x1d5c5a48a171412 0x9c40888070f72)) (q (w 0x25cc07f802511aa 0x26dc09588b709d2 0x225c4ae89af000e 0xe3c2c740259322) (w 0x275c3db88110b16 0x4de3a787550eae 0x25cc00dcabf0035 0x9409388b709d2)))) (q (q (q (w 0x237a012c991112e 0x96a093c36f0692 0x71c06780990592 0x2b42468477113a) (w 0x73445285790caa 0x3bbc4ce40ad801a 0x2bac05640cf8c46 0x56c0928061019e)) (q (w 0x164c4398b831412 0x26dc09388b701fe 0x2afc4dd8025000e 0x264444b84e912e6) (w 0x1d5c5a482a0815b 0x235401388110f72 0x13a44b980ff015a 0x25744d78007136e))) (q (q (w 0x1e0128991112e 0x25cc095801b116d 0x264444b800709d2 0x16d42f38648800f) (w 0xa0200dc55900f6 0x344984025801a 0x1ee0068a74804f 0x265a056c00d1275)) (q (w 0x3469240cf801a 0x4ae00689ea824f 0x281a09dc00d1ce5 0x344a4413d801a) (w 0x50e0068a60827f 0x5b2063c00d018d 0x343dd4157801a 0x17e006805e82bb))))) (q (q (q (q (w 0x37fa0afc00d1a0d 0x345ea4161801a 0x59600685ba82c7 0x137a0b5c00d097d) (w 0x34511416d801a 0x5c600683e082df 0x1d20bdc00d07d9 0x340f04075801a)) (q (w 0x61e006823c82ff 0x166a057c00d015d 0x3422f418f801a 0x6600680188333) (w 0x1c20d6c00d03a1 0x340114071801a 0x13dc2778006801b 0xb4c10e8bb4800f))) (q (q (w 0x4dc0ad40238986 0x1e27a80068363 0x6d64b58abf1351 0x6e619582b3038d) (w 0x11520dec9f7053d 0x2cfa050c0a10c86 0x1a544528ca90c2a 0x134c37786650d26)) (q (w 0x159446a83a716d2 0x6fe2c389830aba 0x33540ef8497012d 0xcb44fb81cd114a) (w 0x4a04bcb69085a 0x4e30f8ae30f62 0x11ec56a84611d85 0x3882009c61f0026)))) (q (q (q (w 0x163456a8811008a 0x1143388b18808b 0x297c15f84211aea 0x37bc71041cb86e2) (w 0x11ec20380451022 0x25c46a80130396 0x297c07480fb01da 0x2c744d389af12ba)) (q (w 0x15c4ce861f057e 0xbdc4398abf12e6 0x1c4c189bb06e2 0x185404b4013936e) (w 0x4c09688d513ee 0x22dc0df82f710e6 0x1c2429185330a6e 0x2c742c183710b0e))) (q (q (w 0x2afc4b98057133a 0x260c39b89bb112e 0x4e4d389b7000e 0xb3c46a842d0e8d) (w 0x20341db88b71af2 0x216c43987b90122 0x1b2423c848310ba 0x267430f80130fe6)) (q (w 0xdc455f897300ae 0x26dc4d387371376 0x4e44b80071306 0x4c022c00700b9) (w 0x1cdc02289a68027 0x15e0038983008b 0xeda02ec0131819 0xe9c0e240978e4a)))))) (q (q (q (q (q (w 0x2ccc01841bf824a 0x3b9a0e2c0071306 0x1d1c00e80b30c36 0x154119824f19aa) (w 0x1a5c5488335058a 0x5cc4d7895d1d7e 0x4941d381c7037e 0x22941ed80a08167)) (q (w 0x32a469f802519aa 0x2862f485951bb2 0x2a54439825f0285 0x267458e861f0496) (w 0x5dc21780b30142 0x4940df83a102e6 0x26dc2ba81cf038a 0x14ac29c80131322))) (q (q (w 0x2c1429d88b70a46 0x1744b98031112e 0x2352009c0071306 0x25cc01880130ada) (w 0x225c003898300ba 0x3dc1bc8a5e8027 0x19bc6a9405d825a 0x9ac2e240a18dee)) (q (w 0x15fc2ae8229074e 0x26ea059c0130cb2 0x1160038983008a 0x50e07b85370361) (w 0x1bfc1d38abb0c19 0x5de27d8b9882e7 0x5dc37b8ee11321 0x157400980071306)))) (q (q (q (w 0x2f421e8cb48363 0x20343d88a97086e 0x50c5d0871f0ebe 0x3dc1b7855f0ac6) (w 0x118c27d89728287 0x260c0ad874f142e 0x6fe44b80f7000e 0x11c35b83270ddd)) (q (w 0x23ac151829d114a 0xbc42718d2715d2 0x1bfc0b0849d07ca 0xbcc3ba8cbe808f) (w 0x184023806b10e6 0x1c4c18161037e 0x6fe00986ff112e 0x6c44dd81431322))) (q (q (w 0x260c4d7895d116e 0x225c009866d000e 0x5bc46a41438aba 0x5dc2aa89910aca) (w 0x15744c189bb1732 0x4143f3840882df 0x592033c0671652 0x21cc0e687470742)) (q (w 0x494097812900ce 0x10b43f0815b02aa 0xdc42ae89af12ba 0x2afc4b98b690ad2) (w 0x23540a1889702de 0x4c00389830aca 0x1084299848080cf 0x23540598d3a82ef))))) (q (q (q (q (w 0x2ce00389830aca 0x14cc6448b95076d 0x1d5409b8a5b0f6e 0x2c3209bc3710e9e) (w 0x10d434b88a50cbe 0x2940928421142a 0x8d40f7813702b2 0x15744d7895d0166)) (q (w 0x23545b485630abe 0xd44ce89830aca 0x50c0b78abf12e6 0x2ce0098897000e) (w 0x18e0318d7502ed 0x10843d8853315b5 0x1941678d75076e 0x18c43980c50152))) (q (q (w 0x15a403380b300c2 0x25cc01a8b69133a 0x158c2b28abf11aa 0x260c4d7895d0abe) (w 0x50c0b78371112e 0x2422031c0070026 0x2144f788a502f2 0x138c17888eb15d2)) (q (w 0x58424e83e5008e 0x38c44b40478dfe 0x4c0a1816f06e2 0x148c58d4067800e) (w 0x4b443984db03aa 0x5cc02388d500d6 0x3fc0b786bd00ce 0x264427d8973112e)))) (q (q (q (w 0x4c2ae814300c6 0x2e62023c0071306 0x4b446a80130142 0x1c4c188b71562) (w 0x1f9c6434063912e 0xdbc02380631376 0x19e44b88b701ee 0x17446a8575037d)) (q (w 0x22dc44b80071306 0x18c4dd80671322 0x1ec405e858c80bb 0xc3c3cc8a5b101a) (w 0x2da400980c51002 0x235402e8abf12e6 0xdc40238a5f025a 0x225c0038983008a))) (q (q (w 0xc0c0b2874680c7 0x8d40418a1510e6 0x10b45b4856900c6 0x25cc092812d11aa) (w 0x1c4c18abf14be 0xdc402e88970026 0x15d40b94063808a 0x4c00389831496)) (q (w 0x1141b8805d112e 0x2cfa022c0631322 0x29342e288a50d32 0x2bf432c82290a46) (w 0x3a41f289831a76 0xdc40098007008e 0x25cc5b480571376 0x17444b804501fe)))))))) (q (q (q (q (q (q (q (w 0x2eb43908b3480c7 0x3446da81a080cf 0x10b43a382ed05e6 0x2da42b480e9039a) (w 0x2bf4291823500ba 0x11407f897300c6 0x26ec1b880470026 0x30c202ec89700ae)) (q (w 0x7bc02e887305be 0x25cc01a899d00c6 0xdc4009804501fe 0x17602b89bb112e) (w 0x30142e283ff1b6d 0x18e1f286590452 0x20e1f380a71a75 0x185c29180631a75))) (q (q (w 0x25cc07483e50106 0x4b4009804501fe 0x260c44b805d11aa 0x22143fa4083800e) (w 0x28422c89d08143 0x29421083cd0b1a 0x20c57e853302ea 0x257440e805d11aa)) (q (w 0x11c0038983135e 0x3fc4b98035133a 0xdc40098897008a 0x25cc60680571376) (w 0x4e44b804501fe 0x1c62022c55502b9 0x34ea023c82d0d02 0x414247405780ea)))) (q (q (q (w 0x15e02b801280bb 0x4a03acbab0061 0x17fc45240838a02 0x17a42e0807710e6) (w 0x8cc2448bad0cca 0x3a445b899d0f62 0x2c741eb8059058e 0x1ae45488b2b0b7e)) (q (w 0x1bc437780e50d2a 0x1c241b8882d1c9e 0x25cc5cc80310a5e 0x23541d381390106) (w 0x15742af85630aca 0x260c2c3801302a2 0x25ca02cc9b7000e 0x260c02c808300ea))) (q (q (w 0x260c02b8059800e 0x22141eb4057800e 0x344398bad0f62 0x4c2ae855f0ac6) (w 0x22dc1b8852f00b2 0x25cc01880570b7e 0xe9c00389830106 0x260c041897300ea)) (q (w 0x159403a400d800e 0x20c4b9800d11aa 0x4a006c0071306 0x3600689910a0e) (w 0x2c2009c6a514cd 0x4bc094861b1652 0x299c4444057973a 0x1d6352898080b3))))) (q (q (q (q (w 0x261203bc5050019 0x13fc0064083831a 0x296246800e8143 0x29e1b180e90b79) (w 0xd1a054c53d0b15 0xc44ba80030d4a 0x284003800d0106 0x21403c83c48163)) (q (w 0x1a940da89888167 0x154400680030d7a 0x28600380b10142 0x3435280031afd) (w 0x1dc050800700b2 0x3624d800e800f 0x207203bcb0900f5 0x1a8c00340a18abe))) (q (q (w 0x2f600b88808163 0x1a062c2230665 0x5c44440d1802e 0x25ea072c00701c7) (w 0x5c4c240ff802e 0x4de00b88c6820b 0x64209cc01712ed 0x5c4a14143871a)) (q (w 0x554020881a82c3 0x106355884b0eae 0x1d5c0aa881b026a 0x57209ac6ab1096) (w 0x36f42aa88690112 0x9b476d813482bb 0x1cc4355884b0f72 0x25e209aca8d0e96)))) (q (q (q (w 0x109400a4165802e 0x62440d8041026a 0x1c355884b1692 0x1060448044802b) (w 0x11622184cb0789 0x1e242b0803b0b15 0xfc02289791896 0x1c5c62a803d02b2)) (q (w 0x101c546878704c6 0xd941cb872c8077 0x21a402081370076 0x15540ab89771b7a) (w 0x1400b86b11152 0x5407480fb01da 0x19b407f81050122 0x203442587650eae))) (q (q (w 0x1aac42388331092 0x5c1c64015800e 0x2a4430e86d9000a 0xd8c09286750452) (w 0x31ac0aa83950572 0x1d5c3dc866d076a 0x1aac42388331096 0x1c08282d7000e)) (q (w 0x22a40ae89768077 0x1400b86b1018e 0x4dc01d80e901ee 0xb5c07f810514a2) (w 0x1ee44068833002a 0x1aac4258849108e 0x260200ac66d000e 0xd8c0a1403b802e)))))) (q (q (q (q (q (w 0x443d83950e5a 0xf600380ff01a2 0xea01fc4fb0001 0x540038105007a) (w 0x1a00ac0070582 0x32a4022403d82c2 0x2e5c1e240418b2a 0x5942ca84431952)) (q (w 0x17342b989810bb6 0x2614022c0010d62 0xf400a80d112f6 0x34fc5344015800e) (w 0x160c01a85950082 0x34fc3328542807b 0x44c06680628083 0x18e1148a4d07ee))) (q (q (w 0x5600386a30029 0x1a044c1e90ff5 0x26041b682dd18d6 0x1cdc022807b10f6) (w 0x34443280150506 0x1c0688c6d000e 0x11624b80a4802b 0x1ac45481bd10d1)) (q (w 0xd8c1b7838d026e 0x1784036802b1036 0x1c000897d1286 0x2462f785728057) (w 0x4dc0de82af10d1 0xd8c1c6830b148a 0x250c036802b00de 0x1e04170800112fa)))) (q (q (q (w 0x1c2f086ab1096 0x5439b80911302 0x31b400380d110ca 0x1c350800701a2) (w 0xae00b88a8802b 0xdac644878b0111 0x21044eb884b1692 0x1aac635872d0d3e)) (q (w 0xf44c081650bb6 0x161c068855100c6 0x541b88a9d0056 0x1c16080ff0b06) (w 0x113420383ba80df 0x21244eb8aad101a 0x176c3558a9b1082 0x26040b28a9f0c3e))) (q (q (w 0x5c2a88063007a 0xac1b88abf00de 0x2a742c380ff0582 0x3a015c007002a) (w 0xaa01ec04116d2 0x1c35080070d46 0x4e401f80068057 0xae058802b000e)) (q (w 0x196a01fcb810789 0xdc46cb8c6b020e 0x322442089d70f72 0x177c355884b1692) (w 0xd40b281ef000e 0x4003803b0582 0xdc40434063800e 0xd40b285df000e))))) (q (q (q (q (w 0x1c01d81610582 0xd6003800100c6 0xd4003837100d9 0x1c351802b002a) (w 0xf641e2401581ca 0x140405880148057 0x171a003c0070002 0x352a00ac22b00b6)) (q (w 0x32fa01ac007070e 0x14a201dc00701c2 0x25c5b1837306ce 0x5c003851a80b7) (w 0x18e0038253002f 0x1b6003834b0181 0x1be00383191111 0x20ea043c9550b5d))) (q (q (w 0xcf412c825d02be 0x260a044c007044e 0x13fc031403b8076 0x5041af83c480c7) (w 0xd0417e83a7142a 0xa740434091800e 0x1c10482610532 0x1c0e68170810f)) (q (w 0x2963aa8108812f 0x2c6003837d0409 0x1e4207870f12dd 0xb8a03cc0070412) (w 0x92060cec70ef6 0x984043825d0576 0x1c10480b100f2 0x20e018808280f3)))) (q (q (q (w 0x1ce039807f0789 0x1edc04589c1017d 0x14bc47982e1014a 0x22e000897280ff) (w 0xc7a058c0070635 0x1c47440c7800e 0x346003831c819b 0xc8a072c0070641)) (q (w 0x1c48640ed800e 0x3ee003811c81ef 0x47a07fc0070221 0x1c0fd4105800e) (w 0x42600382fc820f 0x83a088c00703fd 0x1c109411d800e 0x4d60038386823f))) (q (q (w 0x24ba09bc0071259 0x1c3fe4143800e 0x576003868482af 0x18a2013c007004d) (w 0x1c4994161800e 0x5be003893482cb 0x2b20b8c0071271 0x1c4a540ad800e)) (q (w 0x5d6003894c82e7 0x39a0bbc00712a9 0x1c1c840e7800e 0x62600387a482f3) (w 0xf720c6c00703b5 0x1c0674191800e 0x686003835e819f 0x26ca0d8c0070be9))))))) (q (q (q (q (q (q (w 0x1c4de41b5800e 0x6fe00389be837b 0x4aa0e2c00712a5 0x1c4f9412b800e) (w 0x4f6003813c838f 0x20a206ac00701a9 0x1c36841cb800e 0x74e003888283a3)) (q (w 0x17a0eac0071475 0x1c3e0405f800e 0x77600383fa83b7 0x702070c00701c1) (w 0x1c09141c1800e 0x77e0038a568247 0x420d2c0070349 0x1c0864011800e))) (q (q (w 0x786003833e821b 0x4520f1c0070681 0x1c3874115800e 0x466003811883cf) (w 0x8220b6c00702d9 0x1c13241eb800e 0x7ce003831483df 0x68a0fac007040d)) (q (w 0x1c27541a3800e 0x5ee003817a83ef 0x8020fcc0070679 0x1c1a841fb800e) (w 0x7fe003830083fb 0x13e20d9c0070365 0x1c08b4201800e 0x42e003810a822f)))) (q (q (q (w 0x11f2102c0070709 0x1c0bf4207800e 0x826003830882ff 0x1c2061c0070185) (w 0x1c06f4071800e 0x66003801881bf 0xf12003c0070085 0x1c1c03640438232)) (q (w 0x2bc5f8802480db 0x2be24e86ff09c6 0x2094210852b0f21 0x182c0418b988417) (w 0x4e609c8990841b 0x44c1420f89de 0x84e00088968423 0x63a002c0051321))) (q (q (w 0x26ec28b80ad0446 0x7e40f58109136e 0x2d9c0b242158366 0x85600b82150a1a) (w 0x7ac0e281ff0789 0x346c4b941ff83f2 0x25c40fc8063002e 0x9a41d9421d80c6)) (q (w 0x145450181af02ce 0x319c0c9845b087a 0x1ec44038761086e 0x14bc3f188e11aaa) (w 0xd8c4ae8991116e 0x85410e820101d2 0x9c266841f002e 0x7ac28b818f0446))))) (q (q (q (q (w 0x346c0d9810903f2 0x52600b814903f2 0x26dc0b58273015d 0x2be00b814909e2) (w 0xea0a4c29306a9 0x2bc00b81f91a36 0x238421d8148835f 0x327c42d88b50d92)) (q (w 0x201c53f80790ac6 0x70c050850d094a 0x26dc4c081010fc6 0x16640d7898f12b2) (w 0x3a40d9836300c6 0x87435e81f90402 0x1e60578017042a 0x4240df810d0789))) (q (q (w 0xea080c1f90402 0xc1a01dc017015e 0x1434036808903ce 0x85410e80790076) (w 0x80407481b303d6 0x15044b9403b83f2 0x1b62668063002e 0xccc5e3802d030d)) (q (w 0x26ec056822302e6 0x6cc0f58109002e 0x49a016c1f90402 0x3b1c2ae8905010e) (w 0x1f8c403855918ce 0x5c4c888b70a62 0x42401686bd0e12 0x19b40fc820101d2)))) (q (q (q (w 0x1b410481010076 0x368a016c4ef09ea 0x7e40f58087054e 0xff42ff40798366) (w 0xdc17d801b0846 0x18c46e401b84c2 0x83201bc02d01c2 0xdc01680630002)) (q (w 0x38400b87d4806f 0x6a057c02d010f 0x1ec06e81ef0166 0x80407080790332) (w 0x1af4016803b0cda 0x88c04481ff006e 0x7e40f5850d031e 0x6e05781090366))) (q (q (w 0xb6056811d026d 0xde0358185155d 0x5c4db80711375 0x7f4016817a8077) (w 0x204447a402d83c2 0x22dc3ab8531189a 0x394074811902aa 0x4240928785023e)) (q (w 0xed41a98a510cda 0x1edc62d836305c2 0x133420f895d014a 0xb444b803b00da) (w 0x1c600d80171376 0xa3408887691a99 0x86c122824100d2 0x316c1ca80710676)))))) (q (q (q (q (q (w 0x2943db877f076a 0x133420f81090b32 0x175c4ae82e100da 0xec00d80e1134e) (w 0x5c4dd802d112e 0x1e60ce813e80e3 0x7640ee825b1079 0x108c23480790242)) (q (w 0x8cc335800900a2 0xb1c40c838b0392 0x2ac58682031b66 0x52c1d386e50b02) (w 0x18c002807111aa 0x19b400d80e10212 0x26ec01686b10076 0x2b47304009802e))) (q (q (w 0x1be449b83a500f6 0x5c4dd86b10012 0x20c402583b48013 0x32016c503168e) (w 0x1ec2006c0cb0922 0x21cc16f83b30fc6 0xddc0af82a5001a 0x15402888b7026e)) (q (w 0x3a408a811d1032 0x5ec0b181c7078a 0x238c003810b03a6 0x6c08481c503c2) (w 0x2400b899100da 0x275c40880d8801b 0x2d1c01dc74f0eae 0x14bc2dc87870fae)))) (q (q (q (w 0x1efc16f82d905a2 0x1edc1d8404b8a5e 0x14bc2cc8377046e 0x16040dc40518036) (w 0x7340da83a70dca 0xb7c025887311aa 0x107c00d80e10212 0x2574004806d099a)) (q (w 0x2d1c2ce4071802e 0xab418b820a80f3 0x2354501813d089a 0x12e407480df00f2) (w 0x327c2c5845b11f6 0x285c4eb870b101a 0xed43d887b30f6e 0x225c02888b700e2))) (q (q (w 0x6c0848599001a 0x26dc4ae84cd083e 0x2400b89910a5e 0x8dc42d400d80da) (w 0xeac13688b719b2 0xb4416c804b00e2 0x2574266841f0b32 0x6c00489910a5e)) (q (w 0x341ca8007112e 0x1eb2028c06d002e 0x204464f834f0812 0x1c6704802d0eae) (w 0x1c2c4068ceb1669 0x14bc03887b30f6e 0x1f9401d4071872e 0xedc1ba8317017e))))) (q (q (q (q (w 0x116c16d403b8a5e 0x203464f858b069e 0xec3d887b713ae 0xee297839900e2) (w 0x4f402a819701bd 0x6c07081090466 0x47c0cd80e480ab 0xb141e281970392)) (q (w 0x76407380550316 0x1b940a5800704ea 0x22da02ac5810212 0x1540dc81cd09aa) (w 0x23540da86e50b02 0x1c44b80510076 0x2644297800d072a 0x6c07081090b32))) (q (q (w 0x1b400484cd083e 0x36277801712ba 0x22dc1bb88b30765 0x1c0bd81bd072a) (w 0x235403f889703c2 0x18c00287090b4e 0x1b435e84cd083e 0x24170866d12ba)) (q (w 0x13bc00d8017001a 0x1e02f89b8800b 0x304a002c4f50009 0x5cc09d8233037a) (w 0x3a400081d28013 0x18c0458213094a 0x1403782eb0aca 0x3441b18afc801b)))) (q (q (q (w 0xc42978b5301d2 0x159400681e3124e 0x1bc084806305d6 0xa64026400d800a) (w 0x1bfc0fb811d026e 0x26dc0e281e111c6 0x1403786a3112e 0x346c44a4017801a)) (q (w 0x3400b81e30a12 0x22dc1ca848a802f 0x238c0748115066a 0xc40e981c503c2) (w 0x18c04586a30426 0xb84002806f0212 0x2f2200bc01b002e 0x1bc00680170a12))) (q (q (w 0x21a006c00501c2 0x20cc0d44017800a 0xe5c35f837513ae 0x16f43a787530732) (w 0x4b469a87d30e22 0x78c68d8980809b 0x14600b80050d4a 0x3840288d1b1349)) (q (w 0x2872028c01703c6 0x18c002896501c2 0x250c03f821880ab 0x6c028800d083e) (w 0x5c00280550106 0x1fc28c406d8d4a 0x20c036894f1342 0x3400b805100aa))))))))) (q (q (q (q (q (q (q (w 0x36002801b01c2 0x55c19b800902b9 0x6c070810900c6 0x11c2b4400983c6) (w 0x6fc1884047874e 0x29c0ba406382c2 0x494229806d82c2 0x1bc4638a670012)) (q (w 0xb8400680050212 0x78c354801b00a2 0x1b41e24005802e 0x2409281470282) (w 0x3428588788013 0x51c031406d802e 0x42450a8091074e 0x5c0f1801b01c2))) (q (q (w 0x1b400280550066 0x340708dd28067 0xcc0a88009000a 0x144170801703c6) (w 0xf12002c01b0212 0x31a004c0ff020a 0x10a006c10503ea 0x1d3c0164017821a)) (q (w 0x644444401b8f62 0x4ac1148c68805b 0xf14256814508ea 0x7e410482050362) (w 0x3132019c0050212 0x41a021c27f1572 0x48a028c7150ece 0x75202acb9d01d6)))) (q (q (q (w 0x1e7a031c005039a 0xa2405b801f08b6 0x135c0ad84370b16 0x21140dd874f100e) (w 0x54475587e311c2 0x22c45b853b06ee 0xf140bc8b96803f 0x4241d280c480db)) (q (w 0x24036406f83f2 0x7ec0c3813680db 0xcdc199804f00f6 0x34067806d044e) (w 0x3603781f90212 0x40a019c0ad0065 0x2f1c0cc406d8d42 0x1c60fc81fb03ea))) (q (q (w 0x1e600b802701d9 0x2ec0b385eb1969 0x327c0c98567087a 0x1d841d98c6718f2) (w 0x355447087b1100e 0x83c29d83770fc6 0x2f1c0668395010f 0x6d446a895d135e)) (q (w 0x22dc03681511d56 0x7e4104807100f2 0x1bc10880331376 0x165c350800d0116) (w 0x21a044c0050b6e 0x6d446a895d135e 0x1b40a8808b1d56 0x8240388079116e))))) (q (q (q (q (w 0x3410880331376 0xe5403785b70b2e 0x1435081f9019a 0x14406d8ee4810f) (w 0x6542d18167051e 0x2054419842b0326 0x215c42c83c90ec2 0x187c36489c710ba)) (q (w 0x25744d789b70b9e 0x3aac0da88d5133a 0x14ec1bb806d02a2 0x8240388079116e) (w 0x84401989bb03f2 0x1a84006808b00de 0x22400e85b70b2e 0x2e464f4051800a))) (q (q (w 0x23843a7880702a6 0x21cc0b581390fc6 0x2141f2807d040e 0x1b40a8808b1d56) (w 0x1c403c88b706ee 0xcc4dd81f90412 0x16dc2cb800d0422 0x49404486a100de)) (q (w 0x1a940028051010e 0x225c27b89828067 0x37841f4880680a3 0x165c006800080db) (w 0x63c0b74071800a 0x7e408481f504ba 0x13c00440798452 0x7ec05880c7030e)))) (q (q (q (w 0xcdc199800103ca 0x7e408480710452 0x2040c38116809f 0x1e2038c1f90236) (w 0xcdc00c87850b06 0x7e408489a70452 0x53c2c180148033 0xe9c00c80ed02ee)) (q (w 0xccc03d81fb00e2 0x4244d38229066e 0x56019804f03f2 0x7ec00a8583031d) (w 0x269c114833300f6 0xcc08481f9009e 0x215c51581c2802b 0x1d200cc6c901d2))) (q (q (w 0xd1427689a509ea 0x5fa019c0150006 0x1aa401381430396 0x13e0378015068a) (w 0x344b584f51121 0x1400a80030b2e 0x70430f8018801b 0x21dc447888d06ee)) (q (w 0x41a00cc00500b2 0x168c5ad828f0ed2 0xf2c51588151a5e 0x23844e3847b10ae) (w 0x3e43f986c913ba 0xf5430f806d0b9e 0x25e44be897b1152 0x142c04180191286)))))) (q (q (q (q (q (w 0x13c02f823909ea 0x424019800d0966 0x5400186a9068a 0xc6cc4059800a) (w 0x147c0e0406d800a 0x118a037c61f0212 0x1bc4578c211646 0x6402c806d0c3e)) (q (w 0xc27a850b0106 0x8e408483450d52 0x54019805f009e 0xbaa006c00d0966) (w 0x3400a84f50a0a 0x56493808a801b 0x1a8c28080e3112d 0x25a00ac9f9002a))) (q (q (w 0x5200cc4a100e6 0xb7c60340159c26 0x1a8c0c84033801a 0x16627f8990809f) (w 0x44c1e884950d89 0x298c020803d027a 0xf61d381090bde 0x14006804f0029)) (q (w 0x7444dd404f817a 0x1c4db406d89fe 0x8c4015400780da 0xae2f78c05082a) (w 0x1fdc65a876510e1 0x185c4e88ad50a4e 0x34ec4ef802b07ce 0x18425080d301ae)))) (q (q (q (w 0x374401088730312 0x1c4288b351a6a 0x13fc4ae899d135e 0x540c88565025a) (w 0xac2010c005001a 0x34541a7843908b2 0x1edc40889d11062 0x1d343aa875713aa)) (q (w 0x540c885650042 0x13fc4ae89af000e 0x1072010c005001a 0x86c4d3823f0ba6) (w 0x363c01e81f10052 0x2cd45578125031a 0x25744ce810910a2 0x64439806b0306))) (q (q (w 0x1400684ff085a 0x7a415a823e8053 0xd8c1b480e504da 0x1edc6ab8bad1c12) (w 0xa43a987550efa 0x64439806b05be 0x3ec01088d5085a 0x540c881090306)) (q (w 0x3400384ff135e 0x10d465a4021800a 0x1c640208067001e 0x19642f7856309a2) (w 0x14dc69d8dbf15ba 0x340c883770142 0x3ad446a83a7000a 0x8445b853706ee))))) (q (q (q (q (w 0x64427f89af12ba 0x140068007002a 0x1c27f89b6800f 0x13ec0278059009e) (w 0x2f8437d8164800f 0x1e003808b12e2 0x17742eb80031329 0x86002800d18e2)) (q (w 0x140c884e912ed 0x13fc4dd4029801a 0x10e40b4402b809e 0x203469681b7080e) (w 0x1edc07587630e16 0xed43e987af0f66 0x34096856505c2 0x30ec02489ce807b))) (q (q (w 0x126006812d0086 0x2734128847b07d5 0x1b607485bd1556 0x840798bd71dbd) (w 0xbdc092814c80df 0x1c6136835300ce 0x35e420385130151 0x1edc3b1880d036e)) (q (w 0xb841da803d0f5e 0x340968565000e 0x2c9c12d80ca807b 0x125c0c0833b04f2) (w 0x2f040178423084e 0x69c10b86470016 0xd40728ddd0546 0x42407d81350aaa)))) (q (q (q (w 0xcea005c005001a 0x1d0c59380b500a6 0x10341ff840b0146 0x3c1ce8d1103be) (w 0xa8c012402f8212 0x2b41b080e51c1a 0x134c254866702fa 0xbc2138585167e)) (q (w 0x2c0eb81090a9e 0x8bc12d40258d62 0x3245e080950676 0x134c239810f0146) (w 0x4242118665091a 0x92017c00d03ae 0x184032802f00da 0xe6400588b70092))) (q (q (w 0x1a944d3803d072a 0x15940968af110e6 0x54417080210356 0x26bc4c886b1099a) (w 0xac02f895d133a 0x54027866d0052 0x2e002800d000e 0x22dc02b80550fa5)) (q (w 0x2034031877710a2 0x1edc4398acf0e16 0x841da806f0f66 0x26bc358800705c2) (w 0x14006895d133a 0x21cc30e8c96804b 0x4d4031803501ca 0x34358802101f6))))))) (q (q (q (q (q (q (w 0x10c0118070805f 0x21cc0ec806b0906 0x26440a880210cda 0x22dc46a899d135e) (w 0x8e002800d0b6e 0x10542358c6307f9 0x8c03980450ab6 0x76c5cb84a70982)) (q (w 0x19b42db859705f2 0xbc1d386b1099a 0x42402f899111aa 0x48a011c005001a) (w 0x14d43bf80f5101a 0x86c0608245006e 0x494094812f1b1e 0x42400382e10042))) (q (q (w 0x16a01ac00d00d6 0x158c15a83530492 0x2bc401980670abe 0xb840108483006a) (w 0x15a01ac00d000e 0x85c3bf801d101a 0x38340f482a30482 0x298c10d80ad01ca)) (q (w 0xb8401081251b1e 0x76002800d0212 0x7a43db8c5d01c9 0x840ac89db0eaa) (w 0x19d201ec00d05c2 0xae415a824115a2 0x383413681e90c3a 0xd8c1a9837301ca)))) (q (q (q (w 0x10e00682e10042 0x3ac4068b9d0245 0x10c62d85bd0f6e 0x7401e806500d2) (w 0xd4439832d0a9e 0x8c4d38d830012 0xe9c012802f116e 0x26744ae800b11aa)) (q (w 0x42402f8991135e 0xa402782e10056 0x3400a80070cda 0x1d8c6e24009800a) (w 0xed43e987af0312 0x4b42b2800705c2 0x2e00680050322 0x1ec40f6808d0529))) (q (q (w 0x1694520873b062e 0xb8423d847f188e 0x76006861f0af6 0x746288b611a29) (w 0x1a40058399072e 0x4b4578803d00ca 0x42417080210aca 0x187c0c882bf0af6)) (q (w 0x2e002800d000e 0x381c07884c70b41 0x2b3c419880d0eee 0x1ecc3da87b71396) (w 0x64415f80210f62 0x1400680070c3e 0xad45698b00803b 0x39413681e90572))))) (q (q (q (q (w 0xed41b1835306ea 0x3ec005801d18b6 0x257430f857b116e 0xb8401089af133a) (w 0x4240038009009e 0x13fc002800d002a 0x2627d804f00b2 0x2e004805f0115)) (q (w 0x78c0d081a501a1 0x316c1ca83630212 0x25d4651801d076a 0x1c17089670016) (w 0x22c4b4896d002a 0x1414002800d0012 0x4e2003c0090116 0x2600680050322))) (q (q (w 0x142005c4b3000d 0x26004800b0002 0x5607b84510345 0x26c00a8ccf004d) (w 0x34ec0f98cec802b 0x185c57e83e706c6 0x129407480310a5e 0x268a00ec0070aca)) (q (w 0x3341bb8717072a 0x49409980d50262 0xe8c66c83cb003a 0x201c3dc8a1713ae) (w 0x15946bc84a51022 0x26bc0f0817111aa 0x14bc000899d12ba 0x14003800d0062)))) (q (q (q (w 0xec28e401d8016 0x14bc6bc804b1022 0x8e00680070062 0x1dfc594880d00b9) (w 0x914094812f01fa 0x9b415a8033006e 0xb7c5d68d5706d2 0x34003803100d6)) (q (w 0x640e68014804b 0x123c0778dc6802b 0x20340e18cf110a2 0x1ecc3db8a170e16) (w 0x21cc01280198f62 0x1040078435002a 0x34ec32c85ef0e32 0x225c15b895d135e))) (q (q (w 0xc44ce852f003a 0x446a83a7008e 0x14005800d000e 0x4f46f680e4804b) (w 0xd8c1b4826d055a 0x14bc15b8bad1aae 0x21cc0848d83002e 0x1734020800f002a)) (q (w 0x174c4d386590e32 0x235402383a7004a 0x26bc4ae866d0046 0x264400e8897003e) (w 0x40048031133a 0x140058007001a 0x1c6400784350032 0x174c4d386590082)))))) (q (q (q (q (q (w 0x23541d380250b9a 0x7444b801f0046 0x25744ce89af0cda 0x264400480310a5e) (w 0x2c00680070002 0x3a4008400f800a 0x15946bc84a5100e 0x26740f0817111aa)) (q (w 0x84018852f0002 0x460058005000e 0x227404e844b1c2d 0xf140cf816d052e) (w 0x3dc00b874700e6 0xab409e80991012 0x23540e68363062e 0x225c03f801f1186))) (q (q (w 0x21cc23c8c470022 0x187c68282bf16c6 0x3c4db802105c2 0x14bc4ce895d135e) (w 0x44c880090062 0x14003800b001a 0x2aca007c4ef0013 0x20bc01c40118126)) (q (w 0x4422b8263150a 0x1c006836306ea 0x4f406186f2802b 0x5400882ad0cca) (w 0x461b4857506c6 0x6b432c85ef00ed 0x84469d86ff093a 0x560058009001e)))) (q (q (q (w 0x275c2d084b51751 0x1c30f80211396 0x8402685e30036 0x66003800d05c2) (w 0x3200dcea5007d 0x291c04f401d962e 0xd8c00884930a9a 0x360c00b801b003a)) (q (w 0xe9c0e786a51a76 0x225c00c88d50aea 0x25744ce89af13fa 0x26dc084820d0422) (w 0x1c00580050002 0x445a887dc8023 0x83400a89b70c3e 0x24000899d001e))) (q (q (w 0x140058007001a 0x42465b80d08003 0x2004c00d03c6 0x18140b2400b89ea) (w 0x4a007c0010df6 0xb2008c0010d52 0x2c352800d000a 0x5608c80908027)) (q (w 0x2c008801305d5 0x4e28580008023 0x244668015115d 0x4c447807f0af6) (w 0x23c4ca89a50c3e 0xc008894f1312 0x400580830d52 0x14003800d001e))))) (w 0xc28280008007 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h91 h100 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,Z920,(R u100 Z1848 100),Z2688⟩,⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 (R Z1075 u69 69) 85),Z2026,Z2893⟩,⟨⟨Z478,Z4009,Z478,Z478⟩,(R u121 Z1271 121),(R u108 (R u100 Z2264 100) 108),Z3301⟩,⟨⟨(R Z670 u69 69),Z4129,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1536,(R u127 Z2427 127),Z3515⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z962 u27 27),(R u37 (R Z1888 u5 5) 37),Z2765⟩,⟨⟨Z293,Z3943,Z293,Z293⟩,(R u85 Z1108 85),(R u100 Z2056 100),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z507,Z4030,Z507,Z507⟩,(R Z1339 u122 122),Z2325,Z3333⟩,⟨⟨Z719,Z4148,Z719,Z719⟩,(R u127 Z1595 127),(R (R Z2562 u49 49) u58 58),Z3603⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),(R u37 Z1911 37),Z2797⟩,⟨⟨(R Z377 u16 16),Z3967,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1159 85),(R u108 Z2145 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z550 91),Z4082,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1424 91),Z2359,Z3403⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),Z2639,Z3635⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z1041,(R u37 Z1970 37),(R u127 Z2841 127)⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1200 32),Z2211,(R u127 Z3245 127)⟩,⟨⟨(R u108 Z607 108),Z4099,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1496,Z2386,Z3458⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,Z2665,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R u100 Z1854 100),(R u100 Z2692 100)⟩,⟨⟨(R u100 Z186 100),Z3930,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1079 21),(R u100 Z2042 100),Z2907⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,Z1288,(R u108 Z2268 108),(R Z3316 u96 96)⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,Z1546,Z2437,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z971 91),(R u101 Z1894 101),Z2770⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R u85 Z1112 85),(R u121 Z2100 121),Z3052⟩,⟨⟨Z516,Z4037,Z516,Z516⟩,(R u91 Z1373 91),Z2333,Z3341⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,(R u127 Z1599 127),Z2574,Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1016,(R u101 Z1934 101),Z2803⟩,⟨⟨Z401,Z3972,Z401,Z401⟩,(R u85 Z1170 85),(R u108 Z2156 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,Z1434,Z2367,Z3427⟩,⟨Z776,Z1729,(R Z2645 u123 123),Z3645⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,(R u21 Z1052 21),(R u101 Z1987 101),(R u127 Z2852 127)⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,Z1214,(R u108 (R u100 Z2251 100) 108),(R u127 Z3257 127)⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,(R u32 Z1504 32),(R Z2408 u63 63),Z3491⟩,⟨Z883,(R Z1787 u36 36),(R u100 Z2676 100),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u108 (R u100 Z1862 100) 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z272 u5 5),Z3934,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),Z2047,Z2911⟩,⟨⟨Z495,Z4021,Z495,Z495⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u37 Z2278 37),Z3321⟩,⟨⟨(R Z693 u16 16),Z4138,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1550 u96 96),(R u108 Z2462 108),Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z982 91),(R u101 Z1901 101),Z2778⟩,⟨⟨Z344,Z3955,Z344,Z344⟩,(R u21 Z1131 21),Z2112,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,(R u91 Z1384 91),Z2342,Z3357⟩,⟨⟨Z743,Z4157,Z743,Z743⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2591 u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1022,(R u101 Z1940 101),Z2813⟩,⟨⟨Z405,Z3976,Z405,Z405⟩,(R u32 Z1187 32),(R u59 Z2189 59),Z3204⟩,⟨⟨Z565,Z4090,Z565,Z565⟩,Z1447,Z2372,Z3434⟩,⟨Z808,(R u100 Z1749 100),Z2649,Z3663⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u85 Z1061 85),(R u101 Z1998 101),Z2878⟩,⟨⟨Z466,Z4000,Z466,Z466⟩,Z1221,(R u108 Z2255 108),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R Z644 u5 5),Z4120,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1513 32),(R u127 Z2416 127),Z3501⟩,⟨Z899,(R u100 Z1798 100),Z2680,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z287,Z3938,Z287,Z287⟩,(R u85 Z1104 85),Z2051,(R u121 Z2942 121)⟩,⟨⟨Z502,Z4026,Z502,Z502⟩,Z1331,(R u101 Z2307 101),Z3326⟩,⟨⟨Z699,Z4143,Z699,Z699⟩,(R u32 Z1561 32),Z2541,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R u37 Z1907 37),Z2793⟩,⟨⟨Z366,Z3959,Z366,Z366⟩,(R u21 Z1144 21),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u91 Z544 91),Z4046,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u91 Z1392 91) u123 123),Z2346,Z3375⟩,⟨⟨(R Z748 u16 16),Z4163,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1659,(R Z2617 u49 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u37 Z1959 37),(R u127 Z2837 127)⟩,⟨⟨(R u1 Z417 1),Z3981,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1193 32),(R u108 Z2200 108),(R Z3209 u122 122)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4095,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1475 85),Z2377,Z3446⟩,⟨(R Z829 u96 96),(R u100 Z1753 100),Z2656,Z3670⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3919,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1066 85),Z2011,(R Z2884 u64 64)⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,(R Z1230 u96 96),(R u108 Z2259 108),(R u127 Z3293 127)⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,Z1519,Z2421,Z3509⟩,⟨Z903,Z1808,Z2684,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,(R u108 (R u100 Z1849 100) 108),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z182 100),Z3926,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1076,Z2031,Z2894⟩,⟨⟨Z479,Z4010,Z479,Z479⟩,(R u121 (R u91 Z1274 91) 121),(R u108 Z2265 108),Z3302⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,Z1543,(R u127 Z2428 127),Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z967 91),(R u101 Z1889 101),Z2766⟩,⟨⟨(R Z298 u69 69),Z3944,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),Z2057,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z509,Z4031,Z509,Z509⟩,(R Z1340 u122 122),Z2329,Z3337⟩,⟨⟨Z720,Z4149,Z720,Z720⟩,(R u91 Z1596 91),(R (R Z2563 u49 49) u58 58),Z3604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R u37 Z1912 37),Z2798⟩,⟨⟨(R Z379 u16 16),Z3968,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1166 85),(R u108 Z2147 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z551,Z4083,Z551,Z551⟩,(R u91 Z1428 91),Z2361,Z3412⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123),Z3639⟩⟩,⟨⟨⟨Z146,Z3900,Z146,Z146⟩,(R u21 Z1044 21),(R u37 Z1972 37),Z2842⟩,⟨⟨(R u65 Z447 65),Z3991,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2214,(R u127 Z3246 127)⟩,⟨⟨Z612,Z4100,Z612,Z612⟩,Z1500,Z2387,Z3460⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,(R Z2671 u36 36),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R u108 (R u100 Z1855 100) 108),(R u100 Z2693 100)⟩,⟨⟨(R u100 Z187 100),Z3931,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1080 21),(R u100 Z2043 100),Z2908⟩,⟨⟨Z488,Z4014,Z488,Z488⟩,Z1305,(R u108 (R u100 Z2269 100) 108),Z3317⟩,⟨⟨Z690,Z4135,Z690,Z690⟩,(R Z1547 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u101 Z1895 101),Z2771⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,Z1128,(R u121 Z2102 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z517,Z4039,Z517,Z517⟩,(R u91 Z1375 91),Z2335,Z3342⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,(R u32 Z1608 32),Z2580,Z3612⟩⟩,⟨⟨⟨Z113,Z3864,Z113,Z113⟩,Z1017,(R u101 Z1936 101),Z2804⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,(R u85 Z1171 85),(R Z2168 u122 122),Z3187⟩,⟨⟨(R u91 Z557 91),Z4087,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1435,Z2369,Z3428⟩,⟨Z804,Z1732,(R Z2646 u123 123),Z3649⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,(R u21 Z1057 21),(R u101 Z1995 101),Z2855⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1215,(R u108 Z2252 108),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z628,Z4117,Z628,Z628⟩,Z1507,(R u127 Z2411 127),Z3495⟩,⟨Z894,(R Z1788 u36 36),Z2677,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,(R u108 (R u100 Z1864 100) 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,Z3935,Z284,Z284⟩,(R u21 Z1086 21),(R u100 Z2048 100),(R u121 Z2939 121)⟩,⟨⟨Z496,Z4023,Z496,Z496⟩,(R (R Z1313 u25 25) u58 58),(R u37 Z2285 37),Z3322⟩,⟨⟨(R Z694 u16 16),Z4139,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1552 u96 96),Z2485,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,(R u101 (R Z1904 u69 69) 101),Z2790⟩,⟨⟨(R Z349 u69 69),Z3956,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1132 21),Z2117,(R u121 Z3137 121)⟩,⟨⟨Z530,Z4043,Z530,Z530⟩,(R (R u91 Z1389 91) u123 123),Z2343,Z3359⟩,⟨⟨(R Z745 u16 16),Z4158,(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2592 u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u101 Z1941 101),Z2816⟩,⟨⟨Z406,Z3977,Z406,Z406⟩,Z1189,(R (R Z2192 u41 41) u44 44),(R Z3205 u122 122)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4092,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u21 Z1449 21),Z2373,Z3436⟩,⟨Z814,(R u100 Z1750 100),Z2651,Z3665⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3915,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R Z2880 u64 64)⟩,⟨⟨Z469,Z4001,Z469,Z469⟩,Z1224,(R u108 Z2256 108),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z645,Z4121,Z645,Z645⟩,(R u32 Z1514 32),Z2417,Z3503⟩,⟨Z900,(R u100 Z1799 100),(R u100 Z2681 100),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,Z3940,Z288,Z288⟩,(R u85 Z1105 85),Z2053,(R u121 Z2943 121)⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,(R Z1336 u122 122),(R u101 Z2311 101),Z3327⟩,⟨⟨Z700,Z4144,Z700,Z700⟩,(R (R Z1579 u27 27) u63 63),Z2553,Z3570⟩⟩,⟨⟨⟨Z87,Z3853,Z87,Z87⟩,Z1002,(R u37 Z1908 37),Z2794⟩,⟨⟨Z369,Z3962,Z369,Z369⟩,(R u85 Z1156 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),Z4047,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R u91 Z1393 91) u123 123),Z2348,Z3380⟩,⟨⟨(R Z749 u16 16),Z4165,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u37 (R u1 Z1666 1) 37),Z2627,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u37 Z1960 37),Z2838⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3982,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u32 Z1196 32),(R u108 Z2201 108),(R Z3210 u122 122)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4096,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2379,Z3447⟩,⟨Z830,(R u100 Z1754 100),Z2658,Z3689⟩⟩,⟨⟨⟨Z178,Z3920,Z178,Z178⟩,(R u85 Z1068 85),Z2019,(R Z2885 u64 64)⟩,⟨⟨Z473,Z4006,Z473,Z473⟩,(R Z1232 u96 96),(R u108 (R u100 Z2260 100) 108),(R u127 Z3295 127)⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,Z1525,(R u127 Z2424 127),Z3510⟩,⟨Z904,Z1811,(R u100 Z2685 100),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,Z922,(R u108 (R u100 Z1852 100) 108),(R u100 Z2690 100)⟩,⟨⟨(R u100 Z183 100),Z3927,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1077 21),(R Z2033 u36 36),Z2896⟩,⟨⟨Z480,Z4011,Z480,Z480⟩,(R u121 (R u91 Z1277 91) 121),(R u108 (R u100 Z2266 100) 108),Z3304⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,Z1544,Z2430,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u101 Z1890 101),Z2767⟩,⟨⟨Z300,Z3948,Z300,Z300⟩,(R u85 Z1110 85),(R u121 Z2093 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R u91 Z1368 91),Z2330,Z3339⟩,⟨⟨Z721,Z4150,Z721,Z721⟩,(R u127 (R u91 Z1597 91) 127),(R (R Z2565 u49 49) u58 58),Z3606⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R u37 Z1913 37),Z2799⟩,⟨⟨Z382,Z3970,Z382,Z382⟩,(R u85 Z1167 85),Z2152,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4084,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1429 91),Z2362,Z3417⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123),Z3641⟩⟩,⟨⟨⟨Z149,Z3901,Z149,Z149⟩,(R u21 Z1046 21),(R u37 Z1973 37),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z450 65),Z3992,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),(R Z2222 u123 123),(R u127 Z3247 127)⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,(R u32 Z1501 32),Z2389,Z3467⟩,⟨(R u85 (R u65 Z873 65) 85),Z1763,Z2674,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u108 (R u100 Z1858 100) 108),Z2695⟩,⟨⟨(R Z269 u5 5),Z3932,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u21 Z1081 21),(R u100 Z2044 100),Z2909⟩,⟨⟨Z491,Z4017,Z491,Z491⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 Z2272 108),Z3318⟩,⟨⟨Z691,Z4136,Z691,Z691⟩,(R Z1548 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z979 91),(R u101 Z1896 101),Z2776⟩,⟨⟨Z335,Z3953,Z335,Z335⟩,Z1129,(R u121 Z2106 121),(R u108 Z3097 108)⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R u91 Z1378 91),Z2340,Z3351⟩,⟨⟨Z736,Z4155,Z736,Z736⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2588 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1019,(R u101 Z1937 101),Z2806⟩,⟨⟨Z403,Z3974,Z403,Z403⟩,Z1180,Z2170,Z3188⟩,⟨⟨(R u91 Z558 91),Z4088,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1436,Z2370,Z3432⟩,⟨Z805,(R Z1734 u36 36),Z2647,Z3651⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3910,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z2859⟩,⟨⟨Z462,Z3998,Z462,Z462⟩,Z1218,(R u108 Z2253 108),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z642 u5 5),Z4118,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1511 32),Z2412,Z3496⟩,⟨Z896,(R u100 Z1796 100),Z2678,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R u100 Z1867 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z285,Z3936,Z285,Z285⟩,Z1102,(R u100 Z2049 100),(R u121 Z2940 121)⟩,⟨⟨Z497,Z4024,Z497,Z497⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3323⟩,⟨⟨(R Z697 u16 16),Z4141,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1553,(R u121 Z2516 121),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1905,Z2791⟩,⟨⟨(R Z352 u69 69),Z3957,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),Z2135,(R u121 Z3138 121)⟩,⟨⟨(R Z538 u27 27),Z4044,(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R u91 Z1390 91) u123 123),Z2344,Z3372⟩,⟨⟨(R Z746 u16 16),Z4159,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2593 u122 122),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1029,Z1957,(R Z2830 u63 63)⟩,⟨⟨(R u1 Z408 1),Z3978,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1190 32),(R u108 Z2197 108),(R Z3206 u122 122)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4093,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u21 Z1455 21),Z2374,Z3437⟩,⟨Z818,(R u100 Z1751 100),Z2652,Z3666⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u85 Z1064 85),(R u101 Z2000 101),(R Z2881 u64 64)⟩,⟨⟨Z470,Z4002,Z470,Z470⟩,Z1227,(R u108 (R u100 Z2257 100) 108),(R u127 Z3291 127)⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,(R u32 Z1515 32),(R u127 Z2418 127),Z3505⟩,⟨Z901,(R u100 Z1800 100),Z2682,Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,Z943,(R u37 Z1879 37),Z2753⟩,⟨⟨Z290,Z3941,Z290,Z290⟩,(R u85 Z1106 85),(R u100 Z2054 100),(R u121 Z2944 121)⟩,⟨⟨Z504,Z4028,Z504,Z504⟩,(R Z1337 u122 122),(R u101 Z2313 101),Z3328⟩,⟨⟨Z701,Z4145,Z701,Z701⟩,(R u91 Z1591 91),Z2557,Z3598⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z1008,(R u37 Z1909 37),Z2795⟩,⟨⟨Z372,Z3963,Z372,Z372⟩,(R u85 Z1157 85),(R (R Z2142 u41 41) u58 58),Z3158⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,(R u91 Z1422 91),Z2354,Z3395⟩,⟨Z751,(R u37 (R u1 Z1672 1) 37),Z2630,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u37 Z1961 37),Z2839⟩,⟨⟨(R u65 Z434 65),Z3983,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1197 32),(R u108 Z2203 108),(R u127 Z3239 127)⟩,⟨⟨Z593,Z4097,Z593,Z593⟩,(R u85 Z1482 85),Z2382,Z3449⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2660,Z3690⟩⟩,⟨⟨⟨Z179,Z3921,Z179,Z179⟩,(R u85 Z1069 85),Z2020,Z2886⟩,⟨⟨Z474,Z4007,Z474,Z474⟩,(R u121 (R u91 Z1265 91) 121),(R u108 Z2261 108),(R u127 Z3296 127)⟩,⟨⟨(R Z666 u69 69),Z4127,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1532,(R u127 Z2425 127),Z3512⟩,⟨Z906,Z1817,Z2686,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z923,(R u108 (R u100 Z1853 100) 108),Z2691⟩,⟨⟨Z184,Z3929,Z184,Z184⟩,(R u21 Z1078 21),(R Z2034 u36 36),Z2906⟩,⟨⟨Z484,Z4012,Z484,Z484⟩,(R u121 Z1280 121),(R u108 (R u100 Z2267 100) 108),Z3307⟩,⟨⟨Z688,Z4133,Z688,Z688⟩,Z1545,Z2435,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z970 91),(R u101 Z1891 101),Z2768⟩,⟨⟨Z331,Z3950,Z331,Z331⟩,(R u85 Z1111 85),(R u121 Z2096 121),(R (R u59 (R Z3024 u27 27) 59) u63 63)⟩,⟨⟨Z513,Z4036,Z513,Z513⟩,(R u91 Z1372 91),Z2332,Z3340⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,(R u127 (R u91 Z1598 91) 127),(R Z2567 u58 58),Z3608⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u101 Z1933 101),Z2802⟩,⟨⟨Z400,Z3971,Z400,Z400⟩,(R u85 Z1168 85),(R u108 Z2154 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u91 Z555 91),Z4085,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1430 91),Z2365,Z3425⟩,⟨Z775,Z1712,(R Z2644 u123 123),Z3642⟩⟩,⟨⟨⟨Z152,Z3907,Z152,Z152⟩,(R u21 Z1048 21),(R u101 Z1986 101),(R u127 Z2850 127)⟩,⟨⟨Z455,Z3995,Z455,Z455⟩,Z1205,(R u108 Z2250 108),(R u127 Z3252 127)⟩,⟨⟨Z621,Z4115,Z621,Z621⟩,(R u32 Z1503 32),Z2391,Z3488⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,Z2675,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z927,(R u108 (R u100 Z1859 100) 108),Z2700⟩,⟨⟨(R Z270 u5 5),Z3933,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),Z2045,Z2910⟩,⟨⟨Z492,Z4020,Z492,Z492⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2276,Z3320⟩,⟨⟨(R Z692 u16 16),Z4137,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1549 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z980 91),(R u101 Z1898 101),Z2777⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z521,Z4041,Z521,Z521⟩,(R u91 Z1381 91),Z2341,Z3352⟩,⟨⟨Z740,Z4156,Z740,Z740⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2589 u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1020,(R u101 Z1939 101),Z2812⟩,⟨⟨Z404,Z3975,Z404,Z404⟩,Z1182,Z2188,Z3198⟩,⟨⟨Z560,Z4089,Z560,Z560⟩,(R Z1446 u96 96),Z2371,Z3433⟩,⟨Z807,(R Z1735 u36 36),Z2648,Z3661⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3911,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1060 85),(R u101 Z1997 101),Z2871⟩,⟨⟨Z463,Z3999,Z463,Z463⟩,Z1220,(R u108 (R u100 Z2254 100) 108),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R Z643 u5 5),Z4119,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1512 32),(R u127 Z2414 127),Z3500⟩,⟨Z898,(R u100 Z1797 100),(R u100 Z2679 100),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z286,Z3937,Z286,Z286⟩,(R u85 Z1103 85),(R u100 Z2050 100),(R u121 Z2941 121)⟩,⟨⟨Z499,Z4025,Z499,Z499⟩,Z1325,(R u101 Z2304 101),Z3325⟩,⟨⟨Z698,Z4142,Z698,Z698⟩,(R u32 Z1556 32),Z2537,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,Z995,(R u37 Z1906 37),Z2792⟩,⟨⟨Z365,Z3958,Z365,Z365⟩,(R u21 Z1143 21),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u91 Z541 91),Z4045,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u91 Z1391 91) u123 123),Z2345,Z3373⟩,⟨⟨(R Z747 u16 16),Z4162,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2594,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1036,Z1958,(R Z2832 u63 63)⟩,⟨⟨(R u1 Z411 1),Z3979,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1191 32),(R u108 Z2198 108),(R Z3207 u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4094,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1461 21),Z2375,Z3439⟩,⟨(R Z826 u96 96),(R u100 Z1752 100),Z2654,Z3668⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3918,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1065 85),Z2009,(R Z2883 u64 64)⟩,⟨⟨Z471,Z4003,Z471,Z471⟩,(R Z1229 u96 96),(R u108 (R u100 Z2258 100) 108),(R u127 Z3292 127)⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,(R u32 Z1516 32),(R u127 Z2420 127),Z3506⟩,⟨Z902,(R u100 Z1801 100),(R u100 Z2683 100),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,Z946,(R u37 Z1880 37),Z2764⟩,⟨⟨Z291,Z3942,Z291,Z291⟩,(R u85 Z1107 85),(R u100 Z2055 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z505,Z4029,Z505,Z505⟩,(R Z1338 u122 122),(R u101 Z2320 101),Z3331⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,(R u127 (R u91 Z1592 91) 127),Z2560,Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1010 u28 28),(R u37 Z1910 37),Z2796⟩,⟨⟨(R Z375 u16 16),Z3964,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),Z3178⟩,⟨⟨(R u91 Z548 91),Z4081,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1423 91),Z2358,Z3399⟩,⟨Z754,(R u101 (R u65 Z1692 65) 101),Z2636,Z3633⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,Z1040,(R u37 Z1962 37),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z440 65),Z3984,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1199 32),Z2209,(R u127 Z3241 127)⟩,⟨⟨(R u108 Z595 108),Z4098,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u85 Z1488 85),Z2383,Z3456⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2662,Z3691⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3922,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1073 85),Z2025,Z2887⟩,⟨⟨Z475,Z4008,Z475,Z475⟩,(R u121 Z1268 121),(R u108 (R u100 Z2263 100) 108),(R u127 Z3298 127)⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,Z2426,Z3514⟩,⟨Z908,(R u108 (R u100 Z1846 100) 108),(R u100 Z2687 100),Z3750⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
