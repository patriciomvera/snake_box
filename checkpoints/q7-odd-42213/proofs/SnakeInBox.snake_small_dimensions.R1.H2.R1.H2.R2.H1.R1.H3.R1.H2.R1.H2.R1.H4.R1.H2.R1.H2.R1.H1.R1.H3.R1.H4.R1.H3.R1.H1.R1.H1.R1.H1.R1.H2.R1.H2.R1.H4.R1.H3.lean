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
private def s2752569 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 6510338129) (lf 116558433779736)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 68727060930661) (lf 98967321215016)) (node (lf 121506572181645) (lf 1679555) (lf 2072701) (lf 126458870415456)) (node (lf 100617059360903) (lf 118211661586583) (lf 3547567) (lf 100617059360903))) (node (node (lf 11074117765) (lf 169328817643540) (lf 1044961022799544484) (lf 117658213859356)) (node (lf 46732801122309) (lf 4228341791) (lf 1957999) (lf 123157382692916)) (node (lf 999903581552427150) (lf 14832738445) (lf 17248805055) (lf 16107044971)) (node (lf 8560118005452542083208) (lf 2040033) (lf 3318163) (lf 8560118005452542083208))) (node (node (lf 22541666164743) (lf 105015642841255) (lf 66527500754985) (lf 126454441230366)) (node (lf 47832447000599) (lf 1630403) (lf 141303419363565) (lf 131953610063926)) (node (lf 319523) (lf 12396644407632502292496) (lf 141304224686305) (lf 319523)) (node (lf 15906250925) (lf 68725718556749) (lf 3539321) (lf 15906250925))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 16175145189) (lf 14362001443)) (node (lf 1253401) (lf 13893165191) (lf 991335) (lf 125358553464916)) (node (lf 99517413499013) (lf 14430150867) (lf 3309863) (lf 99517413499013)) (node (lf 16040452263) (lf 53332690001951) (lf 13087408144) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 797232803100295312) (lf 17248821469) (lf 126454038577176)) (node (lf 10134659219) (lf 8389107741) (lf 132507057823949) (lf 117659019165736)) (node (lf 990895282651873428) (lf 1794243) (lf 1711436585126035516) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 1761493) (lf 3195211) (lf 8486285992611741450374))) (node (node (lf 7231862348606289805445) (lf 103916265447589) (lf 128108608413863) (lf 15771861020)) (node (lf 86321931657349) (lf 12819325111) (lf 16175194319) (lf 15772057652)) (node (lf 6509813785) (lf 6376005711) (lf 140754267521214) (lf 16912449643)) (node (lf 1433773) (lf 1117015867253227672) (lf 3457381) (lf 1433773))) (node (node (lf 11342520455) (lf 855785096552530070) (lf 66528037642281) (lf 136350046027806)) (node (lf 87421443301511) (lf 55531042021381) (lf 9445818464107210014896) (lf 14362001475)) (node (lf 1859747) (lf 132506252353743) (lf 3227907) (lf 1859747)) (node (lf 12684992653) (lf 139103053766813) (lf 3391869) (lf 12684992653))) (node (node (lf 918828892453707908) (lf 1116994424494424216) (lf 15638241449) (lf 15301640227)) (node (lf 12416393365) (lf 127008023044231) (lf 843831) (lf 131955623329876)) (node (lf 6641602578041397330052) (lf 14698569875) (lf 3162411) (lf 6641602578041397330052)) (node (lf 8781505959783715618958) (lf 15101321431) (lf 126453501706256) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 12282405043) (lf 15504023779) (lf 136349643374616)) (node (lf 12013756563) (lf 139100906021021) (lf 139104127590605) (lf 11275165736)) (node (lf 87421577519247) (lf 6241787981) (lf 1153060609606910140) (lf 15772450916)) (node (lf 10920940888539839889416) (lf 15101255833) (lf 3375445) (lf 10920940888539839889416))) (node (node (lf 13355786375) (lf 828761849185206420) (lf 1071984270166999206) (lf 10940039198)) (node (lf 99516339626117) (lf 12819292319) (lf 16040714415) (lf 13087719478)) (node (lf 237585) (lf 14966972615) (lf 17249050873) (lf 138555109113976)) (node (lf 1925295) (lf 14967070875) (lf 3457393) (lf 1925295))) (node (node (lf 92919001325701) (lf 101717107974313) (lf 128108608659625) (lf 12080021539)) (node (lf 118207768879239) (lf 13758931077) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 55528894341157) (lf 14027432081) (lf 3350935) (lf 55528894341157)) (node (lf 3288719399) (lf 139103322218653) (lf 3539325) (lf 3288719399))) (node (node (lf 113810124972175) (lf 16845873339) (lf 16712016041) (lf 1925155)) (node (lf 102815008792731) (lf 1712327) (lf 17249018041) (lf 125358687682646)) (node (lf 56628003282983) (lf 186923151433796) (lf 3391797) (lf 56628003282983)) (node (lf 3288703017) (lf 14967070935) (lf 86871619387416) (lf 3288703017)))) (node (node (node (lf 4630683653) (lf 12282388627) (lf 1603340847951945796) (lf 92369446043676)) (node (lf 29139004497941) (lf 139100905906333) (lf 9298240007368016167084) (lf 12080144436)) (node (lf 855771350710796430) (lf 14832738501) (lf 17249034479) (lf 15772467302)) (node (lf 128104984289447) (lf 1843413) (lf 3539285) (lf 128104984289447))) (node (node (lf 13355901063) (lf 105015777091763) (lf 1908841) (lf 116558836432926)) (node (lf 1237015) (lf 499761) (lf 13577312605488510992432) (lf 125356540198966)) (node (lf 794649) (lf 16040714383) (lf 17249018081) (lf 794649)) (node (lf 1417261) (lf 1810525) (lf 3408249) (lf 1417261))) (node (node (lf 10268844169) (lf 136901614297257) (lf 16712016103) (lf 1597475)) (node (lf 100615985488007) (lf 125907840311429) (lf 1859795) (lf 16644595832)) (node (lf 125905692598437) (lf 16175079633) (lf 3547567) (lf 125905692598437)) (node (lf 11879702671) (lf 8265136760400524181660) (lf 86871082516496) (lf 11879702671))) (node (node (lf 927837190414786694) (lf 9224227824150620029082) (lf 1958123) (lf 16643981347)) (node (lf 981886983952621714) (lf 1712325) (lf 16980598971) (lf 131955757547606)) (node (lf 127005338443943) (lf 1761367) (lf 3522869) (lf 127005338443943)) (node (lf 7583703057) (lf 14967038111) (lf 98966247473176) (lf 7583703057))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 6510321745) (lf 117657945423896)) (node (lf 936845489248256140) (lf 4094074909) (lf 68726792429645) (lf 100066832859176)) (node (lf 121508719730829) (lf 1794253) (lf 208915598770268) (lf 15033262176)) (node (lf 127005875364007) (lf 122609976533143) (lf 3178821) (lf 127005875364007))) (node (node (lf 11074183301) (lf 169328347742228) (lf 1062975421309026468) (lf 123155772080156)) (node (lf 86321931657363) (lf 4228309023) (lf 16175194343) (lf 125356405981236)) (node (lf 253981) (lf 15906480269) (lf 16846282943) (lf 16108052592)) (node (lf 8560118009301034123400) (lf 1843353) (lf 3514795) (lf 8560118009301034123400))) (node (node (lf 92918464454791) (lf 100617327796375) (lf 66528037642341) (lf 10604077086)) (node (lf 87421443301523) (lf 1728707) (lf 132507192074417) (lf 136351656640566)) (node (lf 1351843) (lf 15101206735) (lf 141303956250849) (lf 1351843)) (node (lf 12684992677) (lf 68725718556701) (lf 3187075) (lf 12684992677))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 132506789388457) (lf 14362632278)) (node (lf 1261021641035644936) (lf 15503909063) (lf 991319) (lf 126458065109076)) (node (lf 125906229502117) (lf 14295916691) (lf 3408169) (lf 125906229502117)) (node (lf 12819226767) (lf 12913153249393756454942) (lf 116557896908816) (lf 12819226767)))) (node (node (node (lf 1204359) (lf 1080961229026328744) (lf 141302345474257) (lf 10201423896)) (node (lf 14161191059) (lf 68723570810909) (lf 139104396091597) (lf 123156577386536)) (node (lf 990895282651873420) (lf 1053962173398220994) (lf 141304224653533) (lf 138553498501216)) (node (lf 1384489) (lf 16711868629) (lf 3293515) (lf 1384489))) (node (node (lf 2617319431) (lf 103915996881045) (lf 127008828350631) (lf 131951865233436)) (node (lf 99516339658901) (lf 12819325087) (lf 16175194287) (lf 131953475846196)) (node (lf 253969) (lf 7449747535) (lf 140754267390142) (lf 16913358972)) (node (lf 1532077) (lf 14967087323) (lf 3539301) (lf 1532077))) (node (node (lf 84122371432581) (lf 828762948696850582) (lf 132506789404901) (lf 138549069316126)) (node (lf 100615985504407) (lf 11953868503918561476612) (lf 8892402629997261095088) (lf 14362894422)) (node (lf 1351717) (lf 123709085573265) (lf 3252619) (lf 1351717)) (node (lf 15906349229) (lf 139103322218709) (lf 3416479) (lf 15906349229))) (node (node (lf 87420906365063) (lf 1531963) (lf 16712081641) (lf 15302156388)) (node (lf 12416393353) (lf 8486466157489704943750) (lf 712759) (lf 136353669906516)) (node (lf 8412490009117514285188) (lf 8043744303020015894674) (lf 3244331) (lf 8412490009117514285188)) (node (lf 1450033) (lf 15101321423) (lf 15771762704) (lf 1450033)))) (node (node (node (lf 1597587) (lf 12550840499) (lf 8634112179769926238370) (lf 138548666662936)) (node (lf 14161240211) (lf 103915996946589) (lf 139104127590573) (lf 136350717116456)) (node (lf 105014032031887) (lf 7315497029) (lf 1153060609606779068) (lf 136354743648356)) (node (lf 10920940892388331913224) (lf 2040023) (lf 3391829) (lf 10920940892388331913224))) (node (node (lf 11208351879) (lf 846776247694688404) (lf 1044962122311188646) (lf 98966650126366)) (node (lf 117110136348821) (lf 12819226783) (lf 8855513644349823500462) (lf 116560447045686)) (node (lf 794653) (lf 16040714439) (lf 17249050865) (lf 794653)) (node (lf 1532067) (lf 14698569883) (lf 3482023) (lf 1532067))) (node (node (lf 10268778629) (lf 101717107974297) (lf 136905372803303) (lf 12080930868)) (node (lf 118209782161559) (lf 15369674949) (lf 2056419) (lf 15436636262)) (node (lf 55528894275589) (lf 132506252353741) (lf 3416479) (lf 55528894275589)) (node (lf 4228243495) (lf 139103053717661) (lf 3383707) (lf 4228243495))) (node (node (lf 113811198713999) (lf 12819325083) (lf 893035) (lf 1925283)) (node (lf 120407194837147) (lf 1908935) (lf 140754200363192) (lf 126458199326806)) (node (lf 56627600613383) (lf 186923151433748) (lf 3424565) (lf 56627600613383)) (node (lf 7583703085) (lf 122610245099679) (lf 10200834072) (lf 7583703085)))) (node (node (node (lf 10000343173) (lf 6863008549520194945170) (lf 1603340847951945764) (lf 98966515908636)) (node (lf 46731190542357) (lf 1135011022429913260) (lf 8855504637150434525356) (lf 13087703092)) (node (lf 999886538786652302) (lf 15906480325) (lf 17249034431) (lf 131956831289446)) (node (lf 6789194545579406164104) (lf 16711950549) (lf 3359063) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 105015777091751) (lf 62129454243941) (lf 117658348077086)) (node (lf 47830433718291) (lf 175926021685296) (lf 13577312605488510795824) (lf 126456051843126)) (node (lf 794641) (lf 8781650092566125265038) (lf 17248952545) (lf 794641)) (node (lf 11879686309) (lf 68725718605909) (lf 3424633) (lf 11879686309))) (node (node (lf 11342585993) (lf 136901614297241) (lf 136904835915945) (lf 1597603)) (node (lf 118209782210711) (lf 125908377182341) (lf 1859763) (lf 16913031292)) (node (lf 99517145063557) (lf 15101206673) (lf 3383707) (lf 99517145063557)) (node (lf 16040468655) (lf 1826911) (lf 10939924496) (lf 16040468655))) (node (node (lf 927837191354310790) (lf 1548349) (lf 1925347) (lf 16644333688)) (node (lf 1286173) (lf 1044949476048404616) (lf 2056411) (lf 136353804124246)) (node (lf 100616656707719) (lf 1540282755446259734) (lf 3408193) (lf 100616656707719)) (node (lf 97318524493969) (lf 14966972575) (lf 100065759117336) (lf 97318524493969))))) (node (node (node (node (lf 1204357) (lf 132503030833297) (lf 15101321437) (lf 123155503644696)) (node (lf 936845489248256136) (lf 8389107765) (lf 110016382146554406048989228) (lf 13087604776)) (node (lf 846763051944411276) (lf 1695939) (lf 208915598770236) (lf 15772418144)) (node (lf 127005875298439) (lf 999917328870719638) (lf 3293509) (lf 127005875298439))) (node (node (lf 13221666949) (lf 1387141674136010772) (lf 1062977070777794724) (lf 125354795368476)) (node (lf 99516071190675) (lf 4228243487) (lf 132507192058063) (lf 126455917625396)) (node (lf 6509813789) (lf 8707854109071898083468) (lf 16040845503) (lf 16643981419)) (node (lf 8560118009301034107016) (lf 16711950489) (lf 3391845) (lf 8560118009301034107016))) (node (node (lf 9731907719) (lf 105015642742935) (lf 62129454227497) (lf 15771877406)) (node (lf 100615582834835) (lf 1859779) (lf 141303419314353) (lf 138550679928886)) (node (lf 1368227) (lf 16174948559) (lf 1157563659344281824) (lf 1368227)) (node (lf 11611185293) (lf 139103322218715) (lf 3219847) (lf 11611185293))) (node (node (lf 112710479093893) (lf 833265998702641304) (lf 16712016101) (lf 15033172003)) (node (lf 84122774184073) (lf 15503777927) (lf 991287) (lf 14227955796)) (node (lf 125905692565637) (lf 14698602707) (lf 3457321) (lf 125905692565637)) (node (lf 16040583343) (lf 15101321435) (lf 117657408552976) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 1080961229026295952) (lf 17248821457) (lf 15771828248)) (node (lf 10403111059) (lf 103916399665309) (lf 139104396091565) (lf 125355600674856)) (node (lf 990895282651824268) (lf 1679437) (lf 139104127525053) (lf 126459138850916)) (node (lf 57727649128485) (lf 1843415) (lf 3342667) (lf 57727649128485))) (node (node (lf 10134560903) (lf 846777897163571364) (lf 131407143297191) (lf 136349911810076)) (node (lf 99516071190661) (lf 105015642808479) (lf 16040911055) (lf 136351522422836)) (node (lf 794655) (lf 7449862223) (lf 140753462083774) (lf 136355548954736)) (node (lf 1925293) (lf 14832853203) (lf 3178861) (lf 1925293))) (node (node (lf 92918464454789) (lf 855785096552431766) (lf 136904835916005) (lf 11274616867)) (node (lf 118208171548823) (lf 11953940561512599404548) (lf 9445818464107209818288) (lf 15033172035)) (node (lf 29140078370853) (lf 15101206733) (lf 3293443) (lf 29140078370853)) (node (lf 15906218125) (lf 139103322218701) (lf 3441021) (lf 15906218125))) (node (node (lf 113809185431687) (lf 12819341499) (lf 136905372803241) (lf 15435874339)) (node (lf 828746454143238280) (lf 1630405) (lf 2039929) (lf 138552693194836)) (node (lf 8412526040113556504708) (lf 1744981) (lf 3309867) (lf 8412526040113556504708)) (node (lf 3288719401) (lf 123710025097375) (lf 136349106503696) (lf 3288719401)))) (node (node (node (lf 873787397950718084) (lf 12148170899) (lf 1876069) (lf 86871887822876)) (node (lf 1220629) (lf 139100905971885) (lf 130307497500845) (lf 138549740404776)) (node (lf 122606218043535) (lf 14832771277) (lf 1139548160517701820) (lf 138553766936676)) (node (lf 101716168335525) (lf 1761433) (lf 3424597) (lf 101716168335525))) (node (node (lf 13355835527) (lf 846777897163456660) (lf 1071984270166769830) (lf 100066161770526)) (node (lf 7822122132367603810436) (lf 860289795624386718) (lf 1974385) (lf 117659958689846)) (node (lf 204817) (lf 13893165199) (lf 17249050849) (lf 204817)) (node (lf 1925307) (lf 16846119067) (lf 3252619) (lf 1925307))) (node (node (lf 11342520453) (lf 136901614297269) (lf 16175145191) (lf 12214255651)) (node (lf 100615985488019) (lf 15369543813) (lf 2056403) (lf 16107724912)) (node (lf 99517413531813) (lf 123709085556881) (lf 3449251) (lf 99517413531813)) (node (lf 11879702695) (lf 139103053652125) (lf 83572547584016) (lf 11879702695))) (node (node (lf 113810124955783) (lf 12550824091) (lf 909419) (lf 16107044899)) (node (lf 120407060603027) (lf 1630345) (lf 2072827) (lf 14362173526)) (node (lf 88859811120685952352403462) (lf 186922681532436) (lf 3473717) (lf 88859811120685952352403462)) (node (lf 3288670225) (lf 14967070879) (lf 10939990040) (lf 3288670225)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 1062977070778040516) (lf 100066027552796)) (node (lf 46732801155093) (lf 1135011022429847708) (lf 9298240007368015970476) (lf 116560312827956)) (node (lf 999903581552459926) (lf 13758931085) (lf 17248936159) (lf 136354877866086)) (node (lf 8560118009301034123428) (lf 2040021) (lf 3408215) (lf 8560118009301034123428))) (node (node (lf 7305658333200028598407) (lf 105015777091735) (lf 57731273498665) (lf 123155906297886)) (node (lf 47830836387863) (lf 565315) (lf 13577312605488242360368) (lf 12214689846)) (node (lf 1335331) (lf 1712209) (lf 141304224751857) (lf 1335331)) (node (lf 12685025453) (lf 68725987057749) (lf 3449251) (lf 12685025453))) (node (node (lf 11342651529) (lf 101716973658265) (lf 15638257833) (lf 14227767331)) (node (lf 118209782145159) (lf 1630279) (lf 1728691) (lf 117661971955796)) (node (lf 125906229469349) (lf 16174948497) (lf 3490073) (lf 125906229469349)) (node (lf 12819226791) (lf 53332690034775) (lf 98965710602256) (lf 12819226791))) (node (node (lf 792713258540826760) (lf 4094124085) (lf 2056427) (lf 16912449571)) (node (lf 103914386186381) (lf 12175328519692063703106) (lf 2056379) (lf 138552827412566)) (node (lf 127005875314855) (lf 14430134471) (lf 3440961) (lf 127005875314855)) (node (lf 132503030849705) (lf 8265145767599913156766) (lf 10201096216) (lf 132503030849705))))) (node (node (node (node (lf 1335429) (lf 132503030800529) (lf 15101321425) (lf 125354526933016)) (node (lf 936845489248239752) (lf 8389107757) (lf 139104396091621) (lf 116559507521576)) (node (lf 990878240020267148) (lf 1794255) (lf 208915598639164) (lf 131956428636256)) (node (lf 6715398561535624495238) (lf 15101255893) (lf 3162443) (lf 6715398561535624495238))) (node (node (lf 13221798021) (lf 1387141674136010772) (lf 1892455) (lf 126454307012636)) (node (lf 99516339626131) (lf 105015911309471) (lf 132507192058031) (lf 12080472116)) (node (lf 253977) (lf 1695823) (lf 140754267521246) (lf 16644923512)) (node (lf 10994736881380318609442) (lf 2039961) (lf 3424613) (lf 10994736881380318609442))) (node (node (lf 92919001325703) (lf 855785096552530086) (lf 66527500738601) (lf 131951999451166)) (node (lf 118207768879251) (lf 1613893) (lf 9445818464107210014928) (lf 14228676692)) (node (lf 1466531) (lf 14027448465) (lf 3187075) (lf 1466531)) (node (lf 15906218149) (lf 123709890977949) (lf 3375485) (lf 15906218149))) (node (node (lf 112711552966797) (lf 1116994424628641944) (lf 136904835899561) (lf 15033720928)) (node (lf 10268893333) (lf 127008023109831) (lf 843863) (lf 15772319828)) (node (lf 125906229436549) (lf 14430134419) (lf 3522857) (lf 125906229436549)) (node (lf 16040452239) (lf 123710025195679) (lf 123154966773776) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 1080961228892078224) (lf 1153045214564942032) (lf 131951596797976)) (node (lf 14161207443) (lf 139100906021045) (lf 132507057627309) (lf 126455112319016)) (node (lf 1302559) (lf 5436448837) (lf 1153060609606910172) (lf 15301697636)) (node (lf 10920940892388331929636) (lf 16711950551) (lf 3211601) (lf 10920940892388331929636))) (node (node (lf 11208302727) (lf 846777897163571348) (lf 1071984270166999238) (lf 138548935098396)) (node (lf 117110136316053) (lf 12819292335) (lf 16040911023) (lf 138550545711156)) (node (lf 237593) (lf 14027448519) (lf 137454927200446) (lf 138554572243056)) (node (lf 1532079) (lf 14832853147) (lf 3408241) (lf 1532079))) (node (node (lf 9731907717) (lf 855784546461073558) (lf 15638257893) (lf 11275624488)) (node (lf 100615582834823) (lf 15369609413) (lf 9445818464106941382832) (lf 15033983072)) (node (lf 55528894308389) (lf 16174948557) (lf 3326211) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 123709890863261) (lf 3506557) (lf 8707709976289488437388))) (node (node (lf 96217938927759) (lf 12685107355) (lf 16175145129) (lf 15436374118)) (node (lf 87421711769747) (lf 13356277897) (lf 25233924200) (lf 123159664394326)) (node (lf 1368103) (lf 51132995510293) (lf 3375413) (lf 1368103)) (node (lf 7583703087) (lf 15101321375) (lf 85772107743256) (lf 7583703087)))) (node (node (node (lf 1089541) (lf 12550856883) (lf 59930430971973) (lf 10469269532)) (node (lf 46732801122323) (lf 139100905971869) (lf 139104127393965) (lf 100067638165556)) (node (lf 122608365592719) (lf 15906513101) (lf 1153060608667254972) (lf 15435915366)) (node (lf 101716705222823) (lf 16711868569) (lf 3490133) (lf 101716705222823))) (node (node (lf 11208417415) (lf 1499191) (lf 1071983720075411622) (lf 13087522846)) (node (lf 7822230218758660702340) (lf 516157) (lf 13577312605488510992464) (lf 123157516910646)) (node (lf 6509764625) (lf 16040845519) (lf 17249018097) (lf 6509764625)) (node (lf 1053944579064430754) (lf 9224371956933029675162) (lf 3375481) (lf 1053944579064430754))) (node (node (lf 92919001391241) (lf 101717107875993) (lf 132506789404841) (lf 12215148598)) (node (lf 118209782145171) (lf 125908377247941) (lf 2056371) (lf 16643981379)) (node (lf 95119098552453) (lf 132505178579089) (lf 3514795) (lf 95119098552453)) (node (lf 12819243183) (lf 9298167940976811344076) (lf 85771570872336) (lf 12819243183))) (node (node (lf 113811198828687) (lf 16845856923) (lf 1941739) (lf 16107462768)) (node (lf 120409073885339) (lf 15637995657) (lf 16980599003) (lf 15772336214)) (node (lf 100617059377319) (lf 117112149942421) (lf 3506485) (lf 100617059377319)) (node (lf 7583703081) (lf 14967038159) (lf 92369177608216) (lf 7583703081)))) (node (node (node (lf 10000375941) (lf 169328817643556) (lf 1062977070778040484) (lf 116558702215196)) (node (lf 46732801187861) (lf 1564735) (lf 9298226494919463764140) (lf 117659824472116)) (node (lf 999903581552459918) (lf 15906611405) (lf 17248936127) (lf 138553901154406)) (node (lf 8560081976655523119240) (lf 1745049) (lf 3211615) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 101717107859607) (lf 66528037642343) (lf 125354929586206)) (node (lf 47830433718279) (lf 1614019) (lf 13577312604388730732592) (lf 15772074038)) (node (lf 303139) (lf 62128917192783) (lf 141304224751841) (lf 303139)) (node (lf 11879686285) (lf 53332555767837) (lf 3473785) (lf 11879686285))) (node (node (lf 86321394720901) (lf 136901614280873) (lf 136905372803301) (lf 14228414548)) (node (lf 7895918115861830975622) (lf 15503843527) (lf 137454121795762) (lf 123159530176596)) (node (lf 125905424130181) (lf 132506252353681) (lf 3227943) (lf 125905424130181)) (node (lf 11745419407) (lf 53332690001999) (lf 100065222246416) (lf 11745419407))) (node (node (lf 936828446616682632) (lf 8389107771) (lf 1941613) (lf 16912769148)) (node (lf 121506572230797) (lf 1695949) (lf 16846119099) (lf 125359358771296)) (node (lf 127004935774343) (lf 14967038151) (lf 3522881) (lf 127004935774343)) (node (lf 132503030849681) (lf 1843297) (lf 13087473688) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2c40b082930469 0x1cd610882488e67 0x1cde058815b0469 0x1ce60e181c50209) (w 0x1cee2aa85cd0a05 0x8822d2c5cb0b49 0x174c2cd473d813a 0x1cfe2e585c88ba7)) (q (w 0x3e23a0c4db0861 0x1d0e083810d04de 0xfb61f683e70615 0x1d1607780a70209) (w 0x1d1e06180c90029 0x26614180990441 0x1d261d3839f0dd5 0x1d24308839d0c01))) (q (q (w 0x1d361d187088e97 0xe84302474f874e 0x144a3a8c74f0c22 0xacc0db475389ea) (w 0x1d5e2de85728eab 0x9223acc2b10499 0x172c2c9475b8562 0x1d7e0be84328ebb)) (q (w 0x180c2fb876185c6 0x17ea3b1c5fb0c12 0x11743b147658eb6 0x16523b1c6090bee) (w 0x13d428847678b7a 0x1dae29a87528ed3 0x1ab23b6c155036d 0x121c28b476f874e)))) (q (q (q (w 0x15b42d0858a8ee3 0x92a2c5c1a705fa 0x854117477382f6 0x1dd60aa8234842b) (w 0x144a3bbc17b0499 0x95c34b4779852e 0x94c341477b8d02 0x6da3bdc77b04ba)) (q (w 0x172c2b8477d8376 0x19ec36c80148eff 0x95c13186c28db3 0xf5424585168f03) (w 0x1e162d185768f07 0x1e2611187878b2e 0x1e2e1ca83a70df5 0x1e3630784430c0d))) (q (q (w 0x10d23c7c2190029 0xa5c117479182fa 0x1e5615481b68f27 0x165a3cbc4810c0d) (w 0x14c427947998b46 0x1e7612f84f28f37 0x16ea3cfc47f0a2d 0x69a2bec57d0b7a)) (q (w 0x5fc0d1456d8ada 0xf443bc45bb88ba 0xb943c7824a8ef3 0x3d41db478f82fa) (w 0x18dc00a40f586d2 0x34406386378c62 0x1d1c31d40c7819a 0x31e06386630d96))))) (q (q (q (q (w 0x5140a3824b0cad 0x1d1e108879281a3 0x8843abc7570b99 0x141a3d0c5070f27) (w 0x1e8e142821f0eae 0x1e962fc82550bf5 0x1e9412d82610d2d 0x15c42e585628f4b)) (q (w 0x7dc222821f031e 0x1d5c10f4571829e 0x13fe27f84de8b97 0x17ea3abc5310c25) (w 0x4b42f847a789d6 0x1eae27a85268f53 0x42b585b50a91 0x1e5e20e87968f5b))) (q (q (w 0x107421081c70939 0x7040e381a48f5f 0xa540db47b1893a 0x172428347b3851e) (w 0x1db411847b58aa6 0x1ede16d87ae8edb 0x8c23dcc285043d 0xf241db47bb8422)) (q (w 0x124420e47bd81e6 0x1f06031807e8f7f 0xa461488299036d 0x137a2a7c5510a9d) (w 0x164c1b8455189f6 0x29c00a45938aa6 0x84411780b10f87 0xa242fc87a50bde)))) (q (q (q (w 0x1f1611b827b050a 0x1e5a3e3c21709bd 0xb1c281879788fe 0xef42c885c706e2) (w 0x135c27887648b23 0x4b42f882b10a5e 0xdec27580b90bf6 0xb742c8855b0b36)) (q (w 0x111420084be8b8f 0x161c2a38583059a 0x13ec185830d05fa 0xac42fb852f03ee) (w 0x17f4305860d02fa 0xb1c00c87970f4e 0x16bc2ca837106e6 0x17242e685530aaa))) (q (q (w 0x10ac21684290582 0x184c1de860f05be 0xf741ef839d0c02 0xb8c30183e10be2) (w 0x140c17687968033 0x184c1de85c70032 0x183c216842b0852 0xe7430082e30c06)) (q (w 0x85605382148033 0x1114166c14f031d 0xf7610b81b6861b 0x6629b85310031) (w 0x17ec2fc87a50e69 0xf86210860687bf 0xf7c10f830d0296 0x15cc2ca8371058e)))))) (q (q (q (q (q (w 0x17342a985550ac6 0x17dc28381f70b92 0x2e42fd817d0f8a 0x156c2cd837b09d6) (w 0x14c430985910a42 0xec0b781450582 0x641ed842b0852 0x14dc30782e30c06)) (q (w 0x6616e839d0c02 0x180400c83bd0ead 0x13dc26f4019873a 0xefc04f83728803) (w 0x151e2758602877f 0x156e0be85fb05c6 0x87c0a5814f07c1 0xbb42e685550ae6))) (q (q (w 0xf862fb82850a0e 0x774296837f0a8d 0xec0a285fb030e 0x8dc1f087a48a8f) (w 0xef4215855b0a8e 0x13cc216839d0c02 0x180a1f0c0190852 0x14a41bf823b0f4e)) (q (w 0x151e27a84f30a4e 0x642a383e10c25 0x1cf200cc42d0852 0x155c2bb83e1850a) (w 0xef41b985478b2e 0xa141104555813a 0x165c2ab85770ab7 0x158e04e83730aaf)))) (q (q (q (w 0x15ce35c84810d81 0xc2a00cc1390031 0x133c264832f091e 0x13ac34b432f8582) (w 0x133c0e084c68b07 0x16461bf852c8b0f 0x61a2cbc37f0a4d 0x6da2cdc1d5032e)) (q (w 0x26c30d45c789fa 0x173c3cc83728c37 0x23abc5070b9f 0x1e822a4c54b0a92) (w 0x11fc281454b850a 0x1e5e078811c8ecb 0x92227fc36509fd 0x1e960a2818307ba))) (q (q (w 0x159a3e2c2110459 0x5e40db45678ab2 0x1f2e04e82228f93 0x69a2acc5590af1) (w 0x58c3e247ad8f5a 0x1f3e12a87ba8f9b 0x69a3e8c5630d01 0x1cec2ca456b8ad6)) (q (w 0x173e2e785028b2b 0xa36149828d036d 0x11f426b82710ed9 0x16c62d985b08e77) (w 0x154e2a985c90a05 0x107a2cbc4f50b2d 0x65418581b7092a 0x149c0c384fb09fa))))) (q (q (q (q (w 0x16441bf81dd0476 0xec0a282c109e6 0xc360fb830c832b 0x8ba2e4c023045d) (w 0x27430d476d8386 0x246048821a8c37 0x1cd210dc2550f89 0x124c20f47d384aa)) (q (w 0x1f5e27586c48fab 0x86c11780230f85 0x1f0e1088255051a 0x1f2a2b2c5b30ac9) (w 0x11f42e347d98ab2 0x1f2e09f87ca8b8f 0x1f0e0a281830f85 0x14a23edc0f30615))) (q (q (w 0x5142cd47dd89ea 0x1a0e27586828b37 0x15423efc2db0841 0xa14282455186d2) (w 0x1f8e158852e8fc3 0x8823f2c0610105 0x20a3c2c55d0f0a 0x86426f4083840a)) (q (w 0xaac29747e786c6 0x661d380188fd3 0x1e823f5c5310f55 0x140a145c28b013e) (w 0x77c03e47ed8902 0x9be137829a8fdf 0x13f40c382a90a5d 0x1fa214dc145035e)))) (q (q (q (w 0x77c03c47e989fa 0x1d26276874880f3 0x1bba2b8c2850ae1 0xe8435b87f189d6) (w 0x61c0ee85910fe7 0x103a2c8c03b028a 0x151c1ba47f58772 0x1fce00c87f28a8f)) (q (w 0xfa43fbc1270c79 0x1e4c28247f987f2 0x12043c9c09d050a 0x1a8436f870b0dfe) (w 0x654197838f0e0e 0x149c23e84fb0b8e 0x165c1c581450ff2 0x6541c78604832b))) (q (q (w 0x1e740bc87f305ce 0x10a401d859b0b22 0x65600c842d0856 0x15c437f84950839) (w 0x1a2c350870b0e0e 0xbc417683a10b0e 0x13ec2e383310616 0x1f74294852d08fa)) (q (w 0x5f40c1823b04aa 0xb040a2816f032a 0x64216842b0852 0xcbe27586b6832b) (w 0x656214819509e5 0x13ca198c09d0a8d 0xe9c0ca454784aa 0x47419a87da832b))))))) (q (q (q (q (q (q (w 0xfb616083ed0242 0xc2c24a82cf0839 0xa6c29781b709f6 0x10a401d82c1028a) (w 0x14e4382842d0856 0xb7c0c58019032a 0x13c43d2429b8306 0xc2c167841d092a)) (q (w 0x1bbc05e863d07ea 0x1c1421584290582 0xa6c16f83a70c0a 0x1c2c35085710dfe) (w 0x5bc29b87070a62 0x2e400c81950a72 0x15c437f829b06fe 0x1c1c298870b0d42))) (q (q (w 0x65429c816f0a6e 0xdf4377437f8032 0x2f631e84df017a 0xdfc28d82b10482) (w 0x14e41d386050856 0x2f2120c019032a 0x8443e9875b0a36 0x10ac05c824104aa)) (q (w 0x65429c83a70c0a 0xe7436f40bd8032 0x1fda1bec09d0483 0x14e41d386050562) (w 0xdf21bfc019032a 0xfd414d437d8032 0x1c1416082cf0616 0xb7c00c81950a72)))) (q (q (q (w 0x125410580868537 0x1ebc20e806306a2 0x1e14071803f0536 0x4d431e86230bce) (w 0x1bfc1be8127025e 0x10a40b782850ae2 0x14c438587050856 0x181429b87070316)) (q (w 0x640ca8539074e 0x2f61bf80bd0306 0x1a843e1812f0c45 0x1c1401d82c1017a) (w 0x65429c83a70c0a 0xb8c3f840bd8032 0x65429c80bd0d6e 0x5f419740bd8032))) (q (q (w 0xa2a05ec0bd0d16 0x16541b8428b8786 0x14e405e86ee8537 0x141205ec019032a) (w 0xb8c05e41958902 0x16042bc8222817b 0xdfe1e1875686fb 0x10a626783170991)) (q (w 0x37a215c1df00f5 0x1872278c011001a 0x1dc08f45718136 0x164603780848af3) (w 0x11342cac4110865 0x1400180de8b2f 0x1d5e030810c8b37 0x86a3c2c4af036d))))) (q (q (q (q (w 0x14aa2e4c2110b92 0x5ac116479d87de 0x92a3d2c1ab0426 0x10c23e1c0390076) (w 0x16f42d347db8822 0x75406781888b4f 0x16f61238249028a 0x91a2d4c5b30b51)) (q (w 0x3c413c45b38306 0x6c00e82348fe7 0x91401b81868ff3 0x121c28847fb83ba) (w 0x1df60eb877c8ffb 0x10dc3ffc4d30a51 0x153e2a780009003 0x482401c1850495))) (q (q (w 0x1ac042480580de 0x1e561578794900f 0x91a404c1670461 0xabc294880b83c2) (w 0x774125480d89ea 0x8c2407c2110e6a 0x16042bf476d8eda 0x16063ca87348aff)) (q (w 0x1eca19dc0710675 0x1f2408c211101a 0x91a409c02f0066 0x10442174815806e) (w 0x1b14144861c902f 0x14ac25585c69033 0x32c3ad481b8a5a 0x1d5440d481d8422)))) (q (q (q (w 0x108a3aac4a30fd2 0xaac295442389a6 0x5aa3f4c5c7036e 0x10aa0e2c021038a) (w 0xcc03c442b8066 0x1fee0a287fa80f3 0xbaa0e2c1430389 0x11e425942eb8582)) (q (w 0x104e16284128967 0x61a1b5c2c306d5 0x5140c44187828a 0x126e23b849a8313) (w 0x126224ec4770939 0x11dc24f449988ee 0x5ae0a1816a893f 0x5b20b4c14302d1))) (q (q (w 0x9d4048416d8286 0x9d6129881c8123 0x12123bec1430ef9 0x5040ba448588e6) (w 0xaf615e82ca82eb 0x1722165c0490b75 0x11dc3d845bb84aa 0x6ce0d987a48b93)) (q (w 0x23c7c2c10f1d 0x15a40d340018a9a 0x15362c482fc834f 0x157217ec58d05f9) (w 0x170c0d3455d8b46 0x15362e2854c834f 0x16122afc5b50abd 0x168400045698b42)))))) (q (q (q (q (q (w 0xc1618280148003 0x52161c2c30029 0x196400a42bf857e 0xb0616080148b0b) (w 0x52162c2c50029 0xc2400a43018602 0x162634280148613 0x522c6c6d10029)) (q (w 0x1b6c00a45a18d8e 0x16d636a80148b47 0x522e1c6cb0029 0x1b4c00a45c58d62) (w 0x17fe2ff80148cb3 0x52342c6cf0029 0x178400a469b8d36 0x4e009830a802b))) (q (q (w 0xc2a2f0c65b0615 0x3c18540098012 0xc2e33985e0801f 0x242209c1490825) (w 0x4f42c24091828e 0xb160a482c48b0b 0x16322c4c64f0b11 0x197c2d0458d8cd6)) (q (w 0x168e33f85a28b43 0x170a2dac6770b69 0x195c2e245c38cc6 0x178633786588b8b) (w 0x1a122ffc5f50bfd 0x194c34d46578cce 0x562ed80148cb3 0x87a2edc14f0445)))) (q (q (q (w 0x740b5465b829e 0x196a32fc2310eda 0x4c36c46738efe 0x1a163938009001e) (w 0x1b6234dc5a50835 0x1412358c0cf018a 0x1b1e0a784810b96 0x1b2e1f283eb001d)) (q (w 0xb2c0d081bb02d9 0x8ba0b6c17f08ba 0x135c27e876d053a 0xb2e3ca8248853b) (w 0xad2367c4a30991 0x13d43d5852b03ca 0x8440ad82308da3 0x1aac22186a28da7))) (q (q (w 0x1ae422186c08dab 0x1b8422186e88db7 0x91c154877c8f4b 0x115c3a081a30342) (w 0x6523d8c17d0946 0x5f4218481d8e7e 0x106a410c4a3103f 0x92a411c5750b52)) (q (w 0x8c11648259026 0x6ce0d98213104f 0x20a611a81c50219 0x5c60b881730f59) (w 0x8ba3d6c4f50a55 0x1fca0d9c2130366 0x11d425c482b8426 0x4fc0c7447588e6))))) (q (q (q (q (w 0xd943de418f8282 0x16fa3dec4f707e6 0x20b60c784ef0aca 0x20be22484450e25) (w 0x144a418c3f90f59 0x13c0434833863e 0x114403483580be 0x4fc20d8668900f)) (q (w 0x20e61718626906f 0x1c7a41dc73f0fd9 0x201c36c483d89c2 0x8441334807906a) (w 0x1eb241fc2350466 0x210e29988418562 0x1eb2422c5330f55 0x52c20d48478a66))) (q (q (w 0x212e27a852e9093 0x141a426c4730a05 0x120c281427f84fe 0xac41fc852a8907) (w 0xc3c15e484f89ea 0x133e25184ce857b 0x1154428c2e3085d 0xac432548538946)) (q (w 0x215e1fc863490ab 0x216627a847f0a1d 0x163242dc027057d 0x21760048013001e) (w 0x14ac29784a30a89 0x1b961c486e490bf 0x216a430c4a30869 0x15f4277485b8286)))) (q (q (q (w 0x218e25487aa8afb 0x219614a848d0ed1 0x73e030848d039d 0x219e29787fb0709) (w 0x10c2434c4e10de5 0x139435a486b8946 0x21be299886490db 0x4c004800f0b85)) (q (w 0x136421748718dee 0x115417184a3070a 0x21d6269852e90e7 0x2184439842f0ff6) (w 0x1a1243bc2e30946 0x21da43cc3d50792 0x128c214487788aa 0xd3c342487b88aa))) (q (q (w 0x14dc2a34345868a 0x7943f4487d88a6 0x219643287ad0f56 0x5aa43fc4f509bd) (w 0x220612a87c50b76 0x10c2441c00f10b5 0xacc40d488589a6 0x222606d875a910f)) (q (w 0x1eb2445c5310ed1 0x50c116488d8a62 0x1364219488f828e 0xef43624891870a) (w 0x164e1de85929127 0x225611981c50209 0x1c8c009800f0b69 0x10bc0f08186912f)))))))) (q (q (q (q (q (q (q (w 0x13a438c48998866 0x104e23d84129137 0x12ca413c827045d 0x20cc445489d83ca) (w 0x22861088888913f 0x228e25582b30a51 0x2202452c4e90de5 0x16ca440c2551022)) (q (w 0xa3411748a7855a 0x71c10d40b38166 0x13d440888810a22 0x2182440c2550a62) (w 0x22a623782e302fa 0x10c2410c4571041 0x3e2455c42f017a 0x2ac11748ad811a))) (q (q (w 0x22c62598528915f 0x7c190810100d1 0x7e03f8085037e 0x622034c4870a1d) (w 0x40601d81e1085a 0x5ae118876d02d5 0x10c20dfc45309e5 0x107a00cc42f0032)) (q (w 0x104420e43218822 0x75403e48b3889a 0x79440548b580de 0x165e0c285969017) (w 0x205610888150fa5 0x6245bc0370311 0x171a45cc44d0822 0x1e54296852b1016)))) (q (q (q (w 0x1a6e0a5869a9177 0x20223e6c2930f99 0x10ec20d48bd8162 0x230620884de917f) (w 0x103a363c2850d8d 0xb7c21748c386be 0x149a463c4ad118b 0x1943a148c98946)) (q (w 0x12a41f5852c8e87 0x233604f82209197 0x1de2467c3ef0a59 0x13d445148d189ea) (w 0x2356130822e91a7 0x9ce13b82730a55 0x5a213bc55907c1 0x227429548d7892a))) (q (q (w 0x75c266489d8a4e 0x236e0e6849c91b3 0xeda46ec4110841 0x10d246fc3e509f6) (w 0xa1428448e185c6 0xd5c031808691c7 0x13d414b87fc86af 0x234e29988d291cb)) (q (w 0x1092432c53310c9 0x5fc0d048e78296 0x23a6108824a82ff 0x1082475c17d0341) (w 0xe9c36b48ed82be 0xe5436448ef89c6 0x23ce29b84f291e3 0x92a477c8ef11e1))))) (q (q (q (q (w 0x2bc11848f182fa 0x218e1f58862815f 0x8ba47ac2b1049d 0x5743dd48f784a2) (w 0x1540d047bb84a2 0x139c38648f988ba 0x4c2d048fb8de2 0x23f6373800f0012)) (q (w 0xa34415c2ab1055 0x8140ff81b70b8e 0xf3c031810691ff 0x9e01381689203) (w 0x134c20f841d0386 0x14f424387710a1e 0x1dc6208875e8387 0x176219dc3470675))) (q (q (w 0x1ea2481c13b025a 0x4c2ff47a98272 0x24163068009001e 0x241e1a1834d001d) (w 0x6da484c7950fb9 0x143c0e5890b84da 0x2444b490d8a26 0x6c0cd47238e46)) (q (w 0x2b43b648978046 0x55c100819e921f 0x11443b8404d809a 0x79c19c84b2833f) (w 0x1ee609f87b88ee3 0x63a488c0d30cc1 0x5f4123491383ee 0x185e0978616922b)))) (q (q (q (w 0x199244bc1bd112d 0x17ca48bc3a10272 0x1dca48bc917074e 0x1384336477381ba) (w 0x19e248dc1851233 0x246248ec91709c6 0x7dc33a891f88aa 0x13bc2e08567031e)) (q (w 0x20b20c7c6790872 0x245c0c7482d83ee 0x193422e8918831f 0x63e48b8679031e) (w 0x1612488c4e31221 0x2462490c0a5015a 0x844125892382fa 0x249648b867904a2))) (q (q (w 0x6e0ad801b0341 0xb40d081550f29 0x4f4122801b0b0a 0x224128818f0ce2) (w 0x63c4918246831f 0x245c33c8211124a 0x1b4c2c2418f84a2 0x1dcc0c7824b01ae)) (q (w 0x1984491821104a2 0x63e48b8679123a 0x19822c2c1830fb5 0x19a420884e310a6) (w 0x19d4220866d088e 0x19e40c7864d0892 0xd7c0424773922e 0x19e448d89208fb7)))))) (q (q (q (q (q (w 0x94c108824b122e 0x159c0c8803f01da 0x245c33c84ef0b82 0x19343b9813f0282) (w 0x19e44888253031e 0x10444294141922e 0x4e41c68664831f 0x5042f9891d0cc2)) (q (w 0x1dce22489128283 0x24460a084e50ca9 0x1982489c1630fa9 0x50432a84eb0726) (w 0x246e0c582668283 0x19e2490c4a30fb9 0x23ca0a0c1411222 0x13541c2446d88da))) (q (q (w 0x14e427948f38a5e 0x248e1de83729223 0x107c210831b0b91 0x19a424088368b93) (w 0x5043dc8650924b 0x19a422189248f73 0x249e25188aa924b 0x126e19181cd0935)) (q (w 0x144a494c05d01d9 0x110c41b492b87a6 0x85c3f948378cd2 0x249e22989268fe7) (w 0x19b43b0c4110ec1 0x24741ca8660925b 0x9ec495865c925f 0x194409f821f0f96)))) (q (q (q (w 0x128c484413f8282 0x11fc41b8675091a 0x245c33c8671027a 0x24ae2578584906f) (w 0x143c28988370522 0x19c409e83d3106f 0x138433684e50caa 0x13d409f85750b52)) (q (w 0x24bc2f989170cf2 0x19c409e88369263 0xdcc1dc84e10cda 0x19740a08651013a) (w 0x16a42bb87991262 0x195427a813f0aea 0x17cc48b867909ca 0x22a4326413d925e))) (q (q (w 0x198422184470cea 0x4fe48b8679123a 0x185a338c48d0a2d 0x4f649785f3027a) (w 0x20b4326461788ba 0x10e448b86790c2e 0x19e448c813d0cea 0x247c33c4617922e)) (q (w 0x19f430b813d122e 0x4fc0c78668827b 0x139427086550cda 0x19e448e866109de) (w 0x1ee43bf85b9122e 0x24b432a4617827a 0x193427284e10872 0x16e43b9892509de))))) (q (q (q (q (w 0x15d43bf85650b52 0x19d448e86610f72 0x245c33c813d0c2e 0x19d43b9864c827b) (w 0x19f433485330ec2 0x13bc1de8439027e 0x1e642dc866d06e6 0x1dfc32a84e10aca)) (q (w 0x1f2c27285750aee 0x17cc332865d013a 0x19841ca838d0712 0x194448b8679123a) (w 0x20d209ec13d0282 0x23bc2fe413f86b6 0x17ce19188da8283 0x24822fec2551029))) (q (q (w 0x94436946178a66 0x194629988e48c9b 0xa7232ac4510ec1 0x13d444f429d89ea) (w 0x5b6001816c8cbb 0x83610681a9041d 0x5b2107c5310cb9 0x117c0e1416d8092)) (q (w 0xc4618884828387 0x120e22084470e19 0x1976349805b0bd9 0x198634980490db1) (w 0xc7618c831d0215 0x432332c0131105 0x19a628b849b8936 0x1eaa0a9c1530445)))) (q (q (q (w 0x14ec461466d8a6a 0x19e612c84f28ceb 0xdcc33ec787044d 0x143c28883b904f6) (w 0x1c36273871c8da7 0x1c4442e476189c6 0x1ee61e283cd0ee7 0x12ac0e5890d1035)) (q (w 0x122c3b983e50f56 0x218c3dc876b0a1e 0x1c4627a866b0e22 0x6823b5c25d115d) (w 0xf8a3dcc04702f6 0xe121f1c54d0b3e 0x12bc21a459f86ca 0x205628c84de8f97))) (q (q (w 0x14ba416c4e310d9 0x13ac37d4837895e 0x1e1242ec82d0d86 0x21b621b878588f2) (w 0x103a441c3e90709 0x23da44fc353079e 0xacc2bc48af8422 0x78c0e4890a8af3)) (q (w 0x47408d81070212 0xd541a580088237 0x78e29a88408393 0x153a0b8c13d02e1) (w 0x4f42a4454f827a 0x609e80008a93 0x15aa2b6c13d0ad9 0x4f40d3456b827a))))))) (q (q (q (q (q (q (w 0x4f609e858a834f 0x68a2c5c3ab07f9 0x92a461c04702f6 0x114421848db8e82) (w 0x132a472c41102fa 0x195a477c1c70376 0x1c140098009001e 0x122c1a784c691ef)) (q (w 0xf541e489049217 0x24661f58904922f 0x43248ec48709a1 0x1f2248fc1cd0396) (w 0x94c40747c9828a 0x24960b284249243 0xf72496c2510f89 0xf76126824902ee))) (q (q (w 0x94c404492f84b2 0x1e542974809815a 0x233614188cc9263 0x1702499c17d086d) (w 0x11f4288437d86fa 0x112c218493588ee 0x10c401d842e926f 0x92a49cc47b08f2)) (q (w 0x22dc124493b81a6 0x138c37b48b7848e 0x214623c847b10a2 0x9e20f80270839) (w 0x82a49ec0a901d9 0x6c40d6845508ba 0x150c1af84c6927f 0x11dc23c80190e0a)))) (q (q (q (w 0x2144393454388f6 0x6b4104820b0a86 0x138c39341ad8362 0x6b649f81ac8413) (w 0x1c9a2a1c4e50d7d 0xac42a1485189ca 0x11e440f45438a5e 0x116c428481f88f6)) (q (w 0x11e44994851835a 0x214421a493388f6 0x6b449986bf08f2 0x21440cc842e90a3) (w 0x6660d6847b08f2 0x207c37b84eb0d7d 0x6b40cc893f05c6 0x66427087188333))) (q (q (w 0x207e1088246835b 0x1c9c09c83a70c19 0xe3c3824851835a 0x1c6427386f710a2) (w 0x6660d687270332 0x18320d6c4e70ded 0xeec28148518272 0x1e7215ec2bd0a07)) (q (w 0x6b438c479d8562 0xac40938644835b 0x96c306847d0a52 0x40c03e471988f2) (w 0x18342f5862901d6 0x45c09c813b0266 0x14a420282b50e0a 0x6640da81b10fd6))))) (q (q (q (q (w 0x143c49a871908f2 0x61a075c47d08ee 0x1bda081c4311272 0x3ac3954117871e) (w 0x6c423c810281d7 0xe2c37b410388f6 0x1afc2aa84eb0dce 0x97c35482630c1a)) (q (w 0x45a075c71901d6 0x1afc075870509d6 0x40c44d40eb8e32 0x13cc38c86bf01d6) (w 0x14e409c870481d7 0x3ae1d3860d01d6 0xe4c07584590359 0x40e0d385ac81d7))) (q (q (w 0xaea08bc1f7097d 0x3ac104419983ee 0x19141f78542835b 0x1c9c23c847d024e) (w 0x2144306870501d6 0x2ec05f854e81d7 0x6d612887348363 0x82617b82ef0849)) (q (w 0x24f2177c57d0575 0xe5407542f780a2 0x1522075c1ad0dee 0x2fc07141ad8142) (w 0xca425e40418082 0xfbc0f140bf865a 0xcb629a87ac83c7 0x48401981df0311)))) (q (q (q (w 0x11de47a82b10717 0x11e630e88f50c29 0x19d223bc3ef08ed 0x14ec296447b87de) (w 0x128c1f7847d8562 0x64c0e88174897b 0x194436041918322 0x89a0e8c6b90c3a)) (q (w 0x23420a8c28102a2 0x17bc30985438a6a 0x18f22a4c5f90c0a 0x5142c0454f84ea) (w 0x3ac12982110496 0x61405286568afb 0x15f4125890f0eda 0x17ae38082530422))) (q (q (w 0x1d1a306c2931051 0x1ada314c0ab04a6 0x94c125454f8a9e 0x11d60fb84748c8b) (w 0x1b12328c1850865 0x1912354c61304a6 0x115443046bf8422 0x53414082268dcf)) (q (w 0xf6035803c829b 0x1bde22584a3102d 0x1ae437f81e30c7d 0xa84152856a8e0b) (w 0x1c6601981888ad7 0x1c9e09083390a5d 0x1cae0a38145048d 0x24da3a3c4a30a51)))))) (q (q (q (q (q (w 0x181240bc4110946 0x134c20e454f8a9e 0x6de07581b690a3 0xa423dbc0eb0f6d) (w 0x3ac146429181d6 0x1ebe07587ae851b 0x1d521f6c0eb07d9 0x3ac3be475581d6)) (q (w 0x1e5607587948efb 0x1fa23d9c0eb0f65 0x3ac40847e981d6 0x160607585809023) (w 0x1ec2165c0eb0595 0x3ac00447b181d6 0x3e075800e8013 0x1b2a009c0eb0025))) (q (q (w 0x3ac43246cb81d6 0x2ce07580b290cb 0x22ea440c0eb1101 0x3ac486489b81d6) (w 0x234607589089177 0x241a47fc0eb11fd 0x3ac0e4490781d6 0x46e075811a8393)) (q (w 0x24ba332c0eb0cc9 0x3ac498490981d6 0x1f2607587c8921b 0x1ca2075c0eb07b9) (w 0x205c33743dd909a 0x21360a2866b0cee 0x19622a7c54f0d41 0x9d430a492f8012)))) (q (q (q (w 0x3c2f049318c3a 0x2182499c0090026 0x3c497486188ae 0x50c118492f8026) (w 0xac40754231828e 0x135c29549358196 0x24de06582b10eb6 0x6da49cc8a30fd1)) (q (w 0x2044457493f8566 0x1b4610986d09283 0x250e34b809d0bf5 0x23724a2c05f0051) (w 0x27435048dd88a2 0x12ac3d949478c0a 0x175e09a85d69293 0x186c2f7809f0bf1))) (q (q (w 0x1a8c04e86068c37 0x20de15988369297 0x92a306c7cd0c19 0x1dd23e6c14509e2) (w 0x1dd61578795051a 0x19124a6c12b0ba9 0x33c3bb464582f6 0x253e0ae892c8eef)) (q (w 0x254615682a7036d 0x1eb43ee833707f9 0x3ae3ca80ea87fb 0x4624a9c1551259) (w 0x46c148852100de 0x247c28a41098212 0x5f41fd88b08233 0x1d6c3ac893709ae))))) (q (q (q (q (w 0x15c42fd411b8562 0x29c05885fe8ae3 0x84432248b18bde 0xfd41fd88f6923f) (w 0x1c040cf86fe926f 0x255e24b851492ab 0x1fa016c02d0335 0x844478495980de)) (q (w 0x23c426d875e92b7 0x11743af495d88ba 0x9e40db495f8bc2 0x35406c865692c3) (w 0x257e162895e92c7 0x6da4b2c349081d 0x4624b3c9510f2e 0x93c15689510522))) (q (q (w 0x257208cc4d309b6 0xa9c3be495d8f1e 0xa9e3bb87b91186 0x19ea3dcc1c7036d) (w 0x50e0a186530f9e 0x25a606c80d50db1 0x18424b5c4e70d49 0x17824b6c62d0136)) (q (w 0x116c4b5496f89ce 0xa3445749719222 0x8443ba824702ee 0x5dc1578246915f) (w 0x25c43564973851a 0x17cc014497189c6 0x25de09c85f892eb 0x91c0cd81bd0f29)))) (q (q (q (w 0x25e40be876092f3 0x25f64ad876092f7 0x25b44bfc6b10b01 0x254108876d0c9a) (w 0x137c04782c29303 0x91c0be89838826 0xa742c087950bfa 0x26043e7876d02b6)) (q (w 0x138c10887bb115e 0x138c3b7429d812a 0xa744b886a112ee 0xa7627180950286) (w 0xab44a8828d12a5 0xa340aa822c92a7 0x5ec12382af0f2a 0x22bc05380b10db2))) (q (q (w 0x25c6271867b0422 0x1ac4028815b12f5 0x25f4271867b0422 0x5540ad897e92f7) (w 0x25ec11a497d8cf6 0x1b624bdc4e312fa 0x2b405286b10c8a 0x191610884e312f6)) (q (w 0x138c4bdc12f0c59 0x138c4b886450c22 0x1dac0a189728c8b 0x37a3b5c2110156) (w 0x91c4a981d7005a 0xb6108828d02ee 0x22be2718143115d 0xb6053822b0059))))))))) (q (q (q (q (q (q (q (q (w 0x91c26f81770b8d 0x3644a882c50586 0x25c63ca85fc92a7 0x86c0aa895301be) (w 0x29c1088379005a 0xac4395402d8162 0xb61bc802d09e2 0x254e10d81550b01)) (q (w 0x203c1258145051a 0x138c3b588af005a 0x260a016c6450422 0x1cee0bb817d0e76) (w 0x1dae122889712a1 0x8443b68795048d 0x84411787bb0e76 0x1db44b887cf02b6))) (q (q (w 0x1cee10884e30286 0x8ac10880e512f1 0x2d43b580de81cb 0x1e52072c08901ca) (w 0x91c072821b02aa 0xdfc31340e58422 0x1c7a115c27b09ce 0x8ae3d9822b09ce)) (q (w 0x1cec072817d02ee 0xde4322802d053a 0x16ec4b7437f86da 0xdb4072817d06fe) (w 0xb439d808906f2 0x33c05a40e58c8a 0x2d21bfc0890006 0x39400380b581ce)))) (q (q (q (w 0xdb439d808906fe 0x8aa072c02d0c8a 0x203c125814512b6 0x92c0a289530422) (w 0xa74322802d01ca 0x1dc408f402d8422 0x1a841d3897681cb 0x1a9422d89110457)) (q (w 0x138c01686ad09ce 0x2dc01188f8805b 0x19e205bc08901ce 0x224126429d8a3e) (w 0x6740d081d70cc2 0x1eec0c584690036 0x13ca1bfc17702ba 0xdfc3d9464588b6))) (q (q (w 0x19ec3988713129e 0x1cee0ac87d486ff 0xb412c82510d59 0x19740d1402d89c6) (w 0x7e60c581eb03f2 0x1a123b5c4a70861 0x171c41547bb878e 0x12bc44247d5836e)) (q (w 0x203e0bc845d106e 0x1842415c3ff0ea1 0xfd4342488592f6 0x1a62a08068912f) (w 0x22be2438463083d 0xb44a7c37910b9 0x5fe22e817e92a7 0x1aea061c0c30b89))))) (q (q (q (q (w 0xa3411a497189ce 0xe9c4a949738156 0x244422d897092f7 0x24464a9802d09d6) (w 0x25c627384eb0d75 0x1e9a0bfc04902fd 0xcba4bdc97b005a 0xb4488897b0272)) (q (w 0xf1c1e780129223 0x244412f895292f7 0x12fc19584b884bf 0x12fe258852e8657) (w 0x160a443c8870fd1 0x1eea016c02d04be 0xb3c212425f879e 0xfec44b45838912))) (q (q (w 0x225e20889268f77 0x1d3a488c4eb0d85 0x1cf4308474f87fe 0x6542e885590e9e) (w 0x1cb4016828509c6 0x1cc4389853b09c6 0x1d3a39ec53909c6 0x1dc4297474f89c6)) (q (w 0xb5421249278242 0xf8a4a9c46902be 0x16c41bd8127017e 0x15d416e81f90ba6) (w 0x8840cf817d0ade 0x138c36b80b90ec2 0xeec1e0809d050a 0x2fe234802d0ac6)))) (q (q (q (w 0x67c0be88f90f1d 0x2fc07581590ec2 0x14ec396874f0c22 0x1cc433d873d07fe) (w 0x254c4b440bf89c6 0x1f84093847f0c92 0x138c11085590ba2 0x7e6016809d050a)) (q (w 0x1d400782cf05f5 0x1d636c8661006a 0x1254175880f12cd 0x254c17d83ed066a) (w 0x1d4001805505aa 0x484234867b0316 0xac408e80ef01e6 0xd34342400387de))) (q (q (w 0x47407980030686 0x1922001c2b107de 0x7e40018075824e 0x18442b183c30c5a) (w 0x1cf41bc80bf04ae 0xe01684e30e62 0x57c16a897512a5 0xde4001885c817f)) (q (w 0x32406140038a72 0x3263d887608187 0x217412b86b100a2 0x7e62aa861106f2) (w 0x137c47783690689 0x864124851b0a3e 0x69420981570db2 0x17423787b11186)))))) (q (q (q (q (q (w 0x19ec12b80eb0406 0x15141bc81f910ba 0xb439885550c22 0xbae27180030e12) (w 0x80c0ac805d0349 0x138c33d825701d6 0x7e442e83ed88c6 0x1c242aa861105d6)) (q (w 0x138c1bc87310a8a 0x23aa0fcc003005a 0x169c23884811092 0x1d02175c5070b9a) (w 0x5f4478824d0a3e 0x146e273870088c7 0x1c1a2b7c3a703f1 0x156429b85d1032a))) (q (q (w 0x8744a386ff0442 0xb414281f90006 0x4ec2ea41958ade 0x96430782eb00b6) (w 0x13ac30485fb0a6e 0xef42aa860709ce 0xb4142856f032a 0x1f0c160419583f2)) (q (w 0x198622d846285d7 0x1cf61df87871199 0x15bc3a7c1390c25 0xc0ca856f8e16) (w 0x86405f8656832b 0x2dc28f824705ea 0x5f447284630072 0x139c236870112aa)))) (q (q (q (w 0xc016821d06da 0x6542338259082a 0x23b42ff40b783f2 0x182406a80d90822) (w 0xdc416383a70be2 0x139c28385cd0ece 0xef41428467025a 0xe9c30440bf8aaa)) (q (w 0x2fc273866106e3 0x65412c80b70aaa 0xcba05bc02d03f2 0x172205fc0b70006) (w 0x98c208805102be 0x18d435d80c30a6e 0x4b427384eb0bf6 0x2dc0fc819508ce))) (q (q (w 0x30e01680bf0aaa 0x3cc077836b1181 0x4b431a811d0122 0x147428c851f0c3a) (w 0x13ac35d88b90516 0x8741bc836d09ce 0x2dc05f80c3005a 0xc2b7819503f2)) (q (w 0x2460af819a8007 0x1b6205bc45111d5 0x40c24240bf8432 0x138c3a686108187) (w 0x65615587968207 0x4b432480cb10b9 0xd120fcc4e306f2 0x1b6426882190aa2))))) (q (q (q (q (w 0x6944618157038e 0xfb43d882030826 0x138c33d825701d6 0xde442e846f00ba) (w 0x46a1f6c1f90006 0x46e12b80eb0352 0xfb4096864910ba 0xde4308810303f2)) (q (w 0x40e271867b0006 0x1b0a0fcc2ad049d 0x4d42f642ad8562 0x19241f7840f06b6) (w 0x1c242b183b9024e 0x138c08187310006 0xb40818555005a 0x1822081c4e30e62))) (q (q (w 0xe8408143ed89ce 0x11b6271875088cf 0xc08184710cf1 0x147e12c864488df) (w 0x13ac2fd82630c89 0xe081800312e2 0xb40018555065d 0x1f5a001c46f08ce)) (q (w 0x68a001c00308de 0x40e0be875f05ea 0x23c2233c4db086d 0x1c2205fc2f7017e) (w 0x11be27180030a6a 0xbdc05182a70db1 0x1d02153c0cb1252 0x1e5412382170f0a)))) (q (q (q (w 0x5f4475815705ef 0x19ec358876108ba 0xde442e855180ba 0x1174231456f89c6) (w 0xde442e856f0ec2 0x15be096864888c7 0x56420f84db0eb6 0x172633d80eb0926)) (q (w 0x118e27184630c21 0x1844231825710b9 0x1662231c4e306f2 0xffc1d446458fb2) (w 0x19861b680e106f2 0xbf2231c46308de 0x95c2a842fd864e 0xc9c0b680be864f))) (q (q (w 0x105410e84e30ec2 0x18b2237c02d04ae 0x2174271846f0266 0x11b4271861106f2) (w 0x128c48587ba88db 0x1f72237c4f51192 0x18b23a6c4af0566 0x2dc3b047858792)) (q (w 0x1b0c358805102be 0x1e1e27186110f02 0x1a143b084ad11c9 0x124c28783c5079a) (w 0x19ec3c384f501d6 0x18443c086c30e12 0x11b438984eb09c6 0x1e1e271800308c6))))))) (q (q (q (q (q (q (w 0x1d6c0ac84db115d 0x46e06589350236 0x1ac40ed80510121 0xa4407588d102ee) (w 0xff2048c67b0532 0x124c3c7c3c90f2a 0x13d404887690a26 0x18b2048c67b0236)) (q (w 0x46c3248091024a 0xc1bc86c30f02 0x1c4c30884630cf6 0x1e1c1ff84e308da) (w 0x78c001409189d6 0x24403a84e30e12 0x1dac0db400389c6 0x254412784db042e))) (q (q (w 0xc33080908237 0x143a001c4e30d86 0x24624882cf10a2 0x1ada001c4eb0005) (w 0x11c433c84638742 0x19861fd87e888db 0x144c2888917091a 0x17d427a88a30522)) (q (w 0x245c24986608cf3 0x13d414885130a22 0x245c04846618bea 0x22341fa83fb120a) (w 0xdca330c6610566 0x1e1e0a7876b8f12 0x13d429483370f59 0x16642ac85da866f)))) (q (q (q (w 0x1e5e0f0824c8f13 0x1ec630b848d0f29 0x1a123e1c3a70bed 0x14c49e47d78756) (w 0x61410c86d900a7 0x10823ecc24d0492 0x10ca3f4c2d502ce 0x12bc218480f806e)) (q (w 0xb540af88dc90a3 0x6dc3e488509147 0x1efe16787be8f93 0x21461d3826509e5) (w 0x222c251848d11a1 0xe9c42885f5115f 0x230e468885c9173 0x19ec2518769091a))) (q (q (w 0x6da45cc3791172 0x6425384a50616 0x123426984f709f2 0x19141b944a78916) (w 0x13e625188d089ef 0xee40a7809d09ed 0x13dc32984f889ef 0x222c24684a70a26)) (q (w 0x129c33388ae894f 0x1d2253c3a110a2 0x11be45c84a708de 0x1c4c33588af10a1) (w 0x1b3a237c45508de 0x13e2253c48d037a 0xe8425381390cce 0x8ec17886e6894f))))) (q (q (q (q (w 0x185c46882f18b0e 0x129c2fa84f78946 0x11541d384f310a2 0x12340de84c8894f) (w 0xde425188c309f3 0x7fc2c846458cf6 0x115425386448b23 0x2312237c53308de)) (q (w 0x1fcc0db44a7894a 0xac446983fb0616 0x1b3e3c184f51082 0x1e5426f801106d5) (w 0xf2436783fd0472 0x123429e84f50a26 0x8e426f43fd9116 0xf641d583ad111a))) (q (q (w 0x13d428983fd041e 0x104c1bc836d09e6 0x99211cc3ff0a7a 0x8e41d6c79b074e) (w 0x1b3e1d087008473 0x156409385db0e09 0x144c1dc83730b32 0x8dc3a8809d09ea)) (q (w 0x11bc2358239075a 0xeac44642398a7a 0x9941fe879507b2 0x144c3b783a1091a) (w 0x13d43cd888b041e 0xdb411c865308d6 0x14f4237841306f2 0x17d414c878e841f)))) (q (q (q (w 0x1b4c04e861b0cf2 0x189a11cc3790a1a 0x15dc1488799077e 0x27446882270956) (w 0xeb613d86090cde 0xa441fec4ab11a1 0x89c04e861b0bea 0x10f420d85ab0ab2)) (q (w 0x9ec23f848d075a 0x8e428743ad829e 0xffc0a783ad09ea 0xde4279825b11f6) (w 0xa641fe42398a7a 0x11ac11c43ad8522 0x16a421e841a8473 0x89c369857508fe))) (q (q (w 0x1c4437f43fd829e 0x13d404e86cf07fa 0x11bc11c853d0ea2 0x11bc4b8820f04f6) (w 0x14aa107c46f12d6 0x23443ca84a90fae 0x1da4289848d0916 0x8e629984f50cf6)) (q (w 0x83e237820f0ec1 0x107c17c81bb09a1 0x117c20888b3004e 0xeac2c183d885f3) (w 0x1b4c1d688410296 0x49c27a87690c82 0x121c1b682f90c12 0x14f422f84f304b6)))))) (q (q (q (q (q (w 0x105425a884d0386 0xbe430441c38742 0x13cc12d81c3013a 0x139c22f853d090e) (w 0x121c17c8971041e 0xbe44b5820f0a7a 0x70e10784870a7a 0x121c3b486450ec1)) (q (w 0x14cc10781c308c2 0x83e273868e8387 0x14f4279864f09ee 0x70c349868308d6) (w 0xaae155893e8387 0x241217cc44b0641 0xe9c3d44321874e 0xf661d3894a8757))) (q (q (w 0x1fa21ec3a70c1d 0x12bc1484347868e 0x100c08b445f91a2 0xff423f871b088a) (w 0x16c43c384f50a1e 0xff60a782270aea 0xb7c279823b0869 0x1dcc22c84ad066e)) (q (w 0xf543b5814f0d72 0x1b02201c3b90792 0x11ae14c867708be 0x111420dc8590835) (w 0x88c2ba85a908d6 0x117a111c14f0ea6 0x1ae427a85130532 0x88e20182230cd6)))) (q (q (q (w 0xee4289827b07f9 0x23ec380878709ea 0x139c27583790446 0x1fac1fd83aa8447) (w 0xf5419043ab895a 0x208c10f43218792 0x144c287827b08fe 0x111427a83ab0642)) (q (w 0xdc404e83d9029e 0x88c04e843d0ea2 0x1892111c1c309ce 0xc863c486ff0266) (w 0xeae38383bf0c55 0xf6637f83bf0c49 0x89c2ba85a90835 0x53c3a9844504f6))) (q (q (w 0xdcc1dc83ab07b2 0xc8611181c30642 0x88c19083a70c35 0x4e42fb42238742) (w 0x1a2a1d5c3a70643 0x88e11183ab0742 0x21c03f81d90415 0xf662bd82ba8757)) (q (w 0x1b4a111c5310445 0x244248831911ce 0x1ea433085ee8123 0xff623283a70266) (w 0xfb646884af07d9 0x21021fec13907f9 0x11943cd4403926e 0xe8420187f68837))))) (q (q (q (q (w 0x106c27a82650122 0xff43a880e108ca 0xcda1fec5310446 0x144448b84930f2a) (w 0xcde2fa84f50a26 0xcdc148829907d9 0xe9c30d85f51286 0xff4111809d09d6)) (q (w 0x1dbc4bb42238a62 0xe8435043378446 0xa42111c223066e 0xfb633483378e9a) (w 0x7e219bc3370a25 0x3dc13c41f98306 0x6dc3ca8685042e 0xff628a84930922))) (q (q (w 0x1eb439e87851175 0x2443a686850f76 0x104446384f50cf6 0x107c332841c8123) (w 0x100e28583c907aa 0x19ec495829107f9 0x106e42e83fd89ea 0x1a143dd84ad0fc5)) (q (w 0x10f627a83c907aa 0x1f6428a80e90935 0x18c4ac40e98196 0x1eec2f6805906a2) (w 0x19ec14888370276 0x10f4074445f89ea 0x117c42e84f50562 0x18b41bc81390c22)))) (q (q (q (w 0x3a611181c30266 0x231c20183fd1221 0x3a4208844f0122 0x88c35681330c5a) (w 0x88c3b082230ade 0x1c240f189108123 0x1924093875081d3 0x88c04880e981d2)) (q (w 0x13d424d85148123 0xd4403f43fd887a 0x20dc03780fd0f76 0xff41f682910212) (w 0x192402c80cb087a 0x1b0c09d812d0bda 0x13d433d841509d6 0x18b404e8611012a))) (q (q (w 0x21e420d40fd813e 0x1c4c208844f118e 0x18b40e1837901fa 0x1d8411186ad013e) (w 0x2743a882230122 0x24611186ad0122 0xdaa04fc3b101f1 0x9e4049c0930766)) (q (w 0x167a07ec2170f8e 0x844404410987e2 0xec612b87768387 0x218a1d9c25112b5) (w 0xfec2bc43ed8a6a 0x100e224847487fb 0x219220dc455094d 0x51c3e6443d87f2)))))))) (q (q (q (q (q (q (q (w 0x11ae12b893488bf 0xeb2237c28d0fa9 0x84436843ad8a66 0xdfe128837e88eb) (w 0x2502248c2510ee9 0x1174081449b84a2 0x4660a481188207 0x2202253c4590f35)) (q (w 0xa5e12a8297111e 0xa5c268c44d0f35 0x2d4068429784aa 0x220400880070286) (w 0x95411b821d06da 0x88c12a84d1052e 0x134609c8706816b 0x98419781390f4d))) (q (q (w 0x4e409985ee84c3 0x188c097860489ef 0x1164279450b89ee 0x2d41d0853104c2) (w 0x39c22f40b58446 0x34611b814301a2 0x20443ca84931115 0x22dc15880d11102)) (q (w 0x95410e8531101a 0x88c1bc80d18422 0x2d605a8971016a 0x1ada073c4590a8d) (w 0x88e2fd81438272 0x116c3cd826304b2 0x98412c897084c3 0x14c423884f284c3)))) (q (q (q (w 0xffc236426184c2 0x13ac05a82610a7e 0x98c12c85fa84c3 0xde41b683a884c7) (w 0x3a2236c26108bf 0x3a6130846d07fe 0x1cb2236c4d7049d 0x14421d81a50406)) (q (w 0x1b6438e814b0e26 0x8640be82250e76 0x1d642ac83b109b6 0x1664158846b0eb6) (w 0xa9c31683bf0506 0x10e4356867b0e12 0x95c13087250006 0xe8c07480cb0122))) (q (q (w 0x696130894f01d2 0x984361805d0191 0x32604880e90f02 0x5b42a880bf0c59) (w 0x1cb421d871d024a 0x3a436187810192 0x1c2439280910006 0x105413081a50c92)) (q (w 0x10e42a885c8817f 0x2fc38987250006 0x1c2427586c30f02 0xe8c130809101d2) (w 0x20144b340bf81d2 0x252446840c992a2 0x21bc299867b0472 0xde405f872d10ba))))) (q (q (q (q (w 0x20cc3b440e984c2 0x9d40f183a8834b 0x1b0c05f836d06f2 0x12b419d422584c2) (w 0x8942b7423987f6 0x984442422584c2 0x2fc29a84f50ef2 0x1da40d987b8854f)) (q (w 0x94c4068811045a 0x19ec20a82a70753 0x14d405f821104c2 0x8b40b185808763) (w 0x94c0e188110d62 0x19ec1d88713054e 0x14d405f821104c2 0x98436182250e12))) (q (q (w 0x5543e2422589d6 0x91c15787950f66 0xdfc21d871d02fa 0x19ec280821104a2) (w 0x1c9400182a790ba 0x8941308379017e 0x3cc08e40bf81d2 0x89610883a881d3)) (q (w 0x3421bfc1390bf5 0xa5e1bc837f052e 0x39e29880e701a1 0x24405f82970ae1) (w 0x2441bc80e709d6 0x6ce14781b281cf 0x117c073c3a701cd 0x91c0c18760852f)))) (q (q (q (w 0x6cc3b681b70f2a 0x2fc04a82530422 0x12fa0d9c67b0122 0x21721d4c3fb0566) (w 0xa5c07383790366 0x70c3b6897e8367 0xec633d82530422 0x21721a3c071068d)) (q (w 0xa5c0d983b18762 0x2541bc809101ce 0x220419740e7817e 0x24407387090cce) (w 0x34422685468367 0x12b445540d18a62 0xcba14bc411089a 0xde404881b301a2))) (q (q (w 0x1862068c0e70e12 0x34204dc5f70136 0x2172073c0910a86 0x24433d8379044a) (w 0x2fc05a80e712da 0x1ab2073c0d10a6a 0x18444b6809d0a86 0x34605a80d1017e)) (q (w 0x2fc04a83790761 0x2d404880d101ce 0x2d6131879a8123 0x184404884eb0f01) (w 0x98405f86ad013a 0x254193892881a3 0x24405f809d0c22 0x984356891104c2)))))) (q (q (q (q (q (w 0x126c48840d181a2 0x344130867b0a66 0x2fe05f80950122 0x34405f82a70e59) (w 0x1c94048800306f2 0x13e4288400384c2 0x185c2518795091a 0x1c82048c4f50a66)) (q (w 0xa05fc6910892 0xf9448c400389c6 0x136c10b87c881a3 0x5f43ca824701cf) (w 0x85e420863e8367 0x89637583a10dbd 0x1c2403ac1e300e9 0x4e40018225073a))) (q (q (w 0x8961cc870883c7 0xcda015c02b02e9 0x17bc1e984f50a62 0x18042fa87a90266) (w 0xe6c30241758006 0x78c308860102ea 0x99425341758006 0xf20bac1750d86)) (q (w 0x61417280d9008a 0x51c0a2824a807b 0x5d6271817483c7 0x3cc08881c900fd) (w 0x72603881208223 0x9861e283cd11f9 0x98e22d82590f35 0x1c220ebc1d7036d)))) (q (q (q (w 0x98e0ba813904c6 0x1b0c001839d0d65 0x14fc28f426384c6 0xe6c359407580ea) (w 0xc13180750d86 0x44203ac4e302ea 0x116c05a411180be 0x5d403a84e30c22)) (q (w 0x4c15f407589d6 0xb6c16b830b001e 0x5d62718708816b 0x6da131c3ad0f05) (w 0x138c3564265892e 0xb6e2718610854f 0x1712193c06b00fd 0xf94464432f89d6))) (q (q (w 0xec627285fa866f 0x6da21dc5870f29 0x60c3e541ff83fe 0x100e201872088bf) (w 0x183a235c6170e2d 0x93a238c609087e 0x207a24bc18501b2 0x12ca24dc17d04a2)) (q (w 0x78421683338666 0x14b426a846d070a 0x1fbc0cd41e18a56 0x17c0ad897303f6) (w 0x129e12e8057000e 0x1c5c39088a90de9 0x111c22186910d7a 0x12fe27284e309c2))))) (q (q (q (q (w 0x2fc22186550e1d 0xef437240bf8e42 0x1bd4235872907ba 0xac4096864287bb) (w 0x2fe0c780be88d7 0x2fe05f84bf0e1d 0x14ec46484d310a5 0x16c420183e90e2e)) (q (w 0x182a25fc4ef0b7e 0x36c0698643024e 0xf7227cc6bd0dea 0x1cfc2d8840308d6) (w 0x1c0c27785b90b7e 0xf7635e86f5097e 0x136c171845d0865 0x1af4348817d049e))) (q (q (w 0x224429284348807 0x100c171845d08d7 0x13e41ee869102fa 0x1c5c37a86bd017e) (w 0x1c941c986f4817f 0xf7427080bf07bb 0xf7622c842e817f 0x1212201c47f0fc1)) (q (w 0x111425c44858626 0x138c36e44bf8902 0x51c0a484de89f3 0x4d409385d8828f) (w 0x144601d824e8a1b 0x144e34e80030d3d 0x23f2298c4e30cc5 0x10ba29ec8710006)))) (q (q (q (w 0xcb229fc4ad05ce 0x13d428a432d87d2 0x1bdc01d88168a87 0x154627285c48077) (w 0x1d2a2b8c44d0841 0xa1415d457989da 0x166604480de8b07 0x167e12c845b11d5)) (q (w 0x16a60a281490865 0x1a7a2d5c66305c6 0xf1c18545c989c6 0x176e1d3867a8617) (w 0x121c17c46198bea 0x51e1b0814685f3 0x51a185c3cf0615 0xe542e1414789ea))) (q (q (w 0x1c008836189c6 0x14cc3fe4643801a 0xce4479464589ea 0x6b219ac121066a) (w 0x190c30c41ad812e 0x212c2a246198bea 0x4e430c464f8a5a 0x199627085e08cc3)) (q (w 0x19a633083a10ccd 0x23d2335c4e30db1 0xe34333466f81b6 0x19a436c85310cc2) (w 0x19860068011000e 0x1542334c0db0191 0xb0c160888301b6 0x17fc09386370cc2))))))) (q (q (q (q (q (q (w 0x15461c786d90722 0xb0c16083f90709 0x241431b80c70cc2 0x154447b8139025a) (w 0x198418083050612 0xe242d040c786f2 0x19de03081048aa3 0xc1406384e310e1)) (q (w 0x19e633083090602 0x1dcc232c4650f5d 0x12d433c86850d8e 0xc1415f8309058a) (w 0x1a0e28086610602 0x138c29e839b0d09 0x31c43886830b46 0x19841848301060a))) (q (q (w 0xef43c3858c8d07 0x17fc04e85a308ca 0xe741d385a10a7a 0x31c15f82c5096a) (w 0xc04182868311ee 0x21c433586610612 0xc041828309018e 0x139c43846838cc2)) (q (w 0xc041828309018e 0x257c197468f8cc2 0x31c43882c10d1e 0x198418083050612) (w 0x21c2197c6830b12 0xc0418280c709d6 0x13ca2c4c6610612 0xf761ee8459102a)))) (q (q (q (w 0x2541ce85cf0b41 0x178445f814b0f9e 0x1fb42e685a707ba 0x16242e282550422) (w 0x1a14232858d0902 0xafc16284b50cf2 0xc1418482c30582 0xcbc32c86610602)) (q (w 0xe8447b42c38a02 0xc241ce85a1077a 0xb0c3308301060a 0xc2406388710cd6) (w 0xb0e3308301060a 0x138c29e839d0d09 0x31c43882c30b46 0x198418083050612))) (q (q (w 0x9440bd819a8587 0xcbe1a882fa8337 0xc5c0b4801d05f5 0xc5e3d7841d038e) (w 0x170a1eec0cf123d 0xb0a22cc0c5019e 0x4c232c7230012 0xc9a279c34d120e)) (q (w 0x7dc2c14327808a 0x154e2a985b88b07 0x4122c4c80f1131 0x3e233cc089011a) (w 0x9bc0864683875e 0x10442b84107820e 0x133e29d84ce84df 0x15c618183cf0e85))))) (q (q (q (q (w 0x144a0f3c1e700f5 0x144e357839d0726 0x1a3e06e80d70cb1 0x1a9200cc7ff0031) (w 0x139434b469189c2 0x1a9606d83848d2f 0x17e20f3c33903cd 0xe242e44339872a)) (q (w 0x1af641d85b88d63 0x6ca072c0e50a5d 0x1b460d186cf8376 0xe12369c38d0d41) (w 0x1b4a121c4dd0486 0x144c35685c90272 0x1ab42e483390a02 0xc92289c5010a26))) (q (q (w 0x2112372c2d100ca 0x92a373c4a907ee 0x227237ac21901ae 0x7943d5470389f6) (w 0x1c1627a852b1176 0x75a387c5130d5d 0xc9a0ebc26d037a 0xb6c301432786a2)) (q (w 0x1c5e17286508e23 0x93a390c79501f9 0x7960c1858503ca 0x1044127826d0e41) (w 0x13540d580110422 0x1616047836706c6 0x844136823b045d 0x127420d80128477)))) (q (q (q (w 0x8a4210841f0636 0x104407e8735051e 0xd9c1b184d50356 0x161207ec369011e) (w 0x3f604580fd0476 0x84407e85c709bd 0x6ac0d780110822 0x231c27d801281fb)) (q (w 0x72c119808b09be 0x58c210841f0636 0x8442088183036e 0x137a0d7c0fd0022) (w 0x224045824f0a46 0x10440d784310422 0x107c0e582328117 0x24ac0db41af82c6))) (q (q (w 0x4407e808b035e 0x1922045c2110822 0x1fa416040fd89c6 0x10bc0a281850397) (w 0x8ee04584110862 0x1e5404987b312c1 0x244c43f84f5095e 0x24e11d82110822)) (q (w 0x1ebc20f871710b5 0x137c1b58303093a 0x22c10884110b8e 0x24e11d84a30126) (w 0x10840128717057d 0x8442088163035e 0x24e049823b8116 0x79421980390395)))))) (q (q (q (q (q (w 0x84420880930306 0xafa049c6610116 0x59c0e5c4210fbe 0x10c421781850582) (w 0x24c330808b0822 0x9b616185b483cb 0x10820e5c1cb02ce 0x137c0b181af06ee)) (q (w 0xe412785230f2a 0x10440e581850866 0x24c330808b0422 0x151c335416383ca) (w 0xb4c2e1841d0982 0x7940b187170fd2 0x24e04584110126 0x12720b1c2e90ca1))) (q (q (w 0x107c004828f094a 0x9442d82d90466 0x31a012c411057e 0x13fc012842102ce) (w 0x16a40c1823b036e 0x22c1088433085e 0xb8c208809302c6 0xd9420040258126)) (q (w 0x24e1aa80848117 0x21b20b1c4e30c05 0x49c30a418389fa 0x72e0678802835f) (w 0x796108876d0595 0x8ee05380b104d9 0xa3e30080030c05 0x18f2012c44f0049)))) (q (q (q (w 0x107215fc5e70256 0x172435642c3816a 0x1bac00186fa85a7 0xb0c46b826e85d3) (w 0x2d62268411016a 0xb0e26984fd0f91 0xdd218dc4e50c69 0x190c2ed43638cfa)) (q (w 0x9861e5826086cf 0xcd21bbc0d308b1 0x142b8433587f6 0x60e26981828803) (w 0x133a0f2c23103c9 0xdbc3da423186b2 0x13ec19b436f850a 0x1e5440d43378a76))) (q (q (w 0x116633087948837 0x134c2e381d50861 0x3cc0778464894b 0x135627187308983) (w 0x108226fc48f0649 0xb2a27fc44f05aa 0x18c193452381a6 0x138c1cd871c864f)) (q (w 0xe3437980030dc6 0x3a61fa80e88737 0xeda2a3c4e50d89 0x13521dbc0f3078e) (w 0xe9c3a745718742 0x13562b8870b09aa 0xbc625182f10f29 0x392197c2cf065d))))) (q (q (q (q (w 0x62072c4fb01e6 0x14aa00cc5370946 0x16222b8c4fb07ea 0xd941f983850d4a) (w 0x16161c6870a87e7 0x20f22c4c4e50d51 0x243c05285a31006 0x34c33f852303ca)) (q (w 0x151c10884d50dfa 0x1bf2291c0e10b12 0x148c39884d5072e 0x734191849e8a47) (w 0xc8e0948338839b 0x1b4a19cc6b10d39 0x127e27682d3077a 0x13ba2a3c12d0c65))) (q (q (w 0x111419c849f0d7a 0xe8435643398e1e 0x4e4350449f8672 0x1ab41d385f9093e) (w 0x15a415e43398672 0x4f6187856d027a 0x7fa15ec80b116d 0xc1c1eb41ff840a)) (q (w 0x14dc28f42ff85fe 0x8ae1d0822a861f 0x20a24fc15711f1 0x8ac153408380c2) (w 0x147e11582d2854f 0x3ac0be849f12b9 0x70410440eb8ca6 0x6cc0ac819d016e)))) (q (q (q (w 0x2de0be819f08a2 0x19640cfc0d70b91 0x11740b681b3093e 0x1ab432980eb016e) (w 0x1ab2075c17d0456 0x11aa0b6c22b033e 0x93c28f819f85c6 0x11740be821902da)) (q (w 0x93c0cf85c882db 0x5f422e871709b6 0xb4a0d9c22b0d5a 0x6ce11581b301ba) (w 0x196402681350bb9 0x11740be816d0366 0x8dc075877b0bf2 0xdec34f404d8316))) (q (q (w 0xb7417183db01d7 0x194c257845f121a 0xe0c16e80ea82db 0xb0c486879107b6) (w 0x1174073824f0172 0x194c026879502fa 0x7cc0f7813c81d7 0x12e425b8419067e)) (q (w 0x1a8c1c684810d42 0x128c355851f0caa 0x6dc13580eb0942 0x1cfc2e985b102da) (w 0x16e42db85bf0b4a 0x1abc34c86a709de 0xb0c11586ad0a26 0x1174073824f0172)))))))))) (q (q (w 0x194c026879502fa 0x22a42e440eb802e 0x3aa09ec22b0d5a 0x35c32a80c70daa) (w 0x4f4153869f01ba 0x1343ca80e7049e 0x8ac356865308ba 0xe04127404d82fa)) (w 0x6dc2e387c681cf 0x1a841ca897681d7 0x13443b813d87d2 0x2db)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(1,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,9187564043776405520481),(13,70124486754712069675851909),(15,8154397711225463095432),(18,127008962437301),(19,71335183677961894102401192),(21,10847144912193109417993),(22,92914571714612),(29,132506655170695),(30,1040432129908023431),(32,10330568516986596392967),(38,1040432131317506100),(41,828748653367836805),(52,9335178533710396661980),(58,1139537711398584407),(60,113260906021007),(65,8892267487368790024334),(69,1139534965237276850),(72,9335137996366081876130),(73,8301958167859664371848),(76,169328347684889),(77,6198808653876867432469),(79,1004404982089474194),(87,7859141737249454194841),(89,64382089111547529435299997),(90,41376907172466382389112919395623305348),(91,8523427187535832752290),(94,136904701436071),(95,7181353014),(97,277331515939669825596911108140),(99,118207298977924),(100,549700692145365843257385468049),(104,1013432525396312088),(114,72544035679071183427592349),(115,64987548226606215304986790),(116,986392782670373014),(117,8338874177855457427618),(122,9224371956933029240979),(126,136350045757470),(128,131404995559591),(129,8523413676736950698153),(131,76170444013856571673182348),(132,120410953269398),(136,557121078272726585324201902213),(139,13577312604388730732585),(140,5132011720999380514724000937722004),(141,4888635188480499354405059534512278),(158,122609976377396),(159,1013406683718885509),(160,548888),(161,123157516566553),(163,139102651064483),(166,1387137825308483604),(168,1387164214124453908),(169,1387164214124249093),(177,117657945710616),(180,810742502202318980),(181,68915560935102388437680260),(182,8892371093251708846132),(184,2150190453584585897409895756611588),(186,136354475016279),(191,1040432680335081607),(193,9261305965379312730274),(195,819750800968704134),(196,1035923583082487942),(199,132506655170775),(200,6004321182859828938078344638955526),(202,999901932285042838),(204,1441214007326769193),(205,55315034761450421757214855),(207,8560329699925473673366),(210,1153060609606656188),(211,1751958533056086060),(214,14647097636781151133702),(215,86871887806489),(216,15089828501747556081668),(218,855784546662424726),(219,102266259734690),(223,1153058409979633848),(225,1031424932129742981),(226,125355601207437),(228,8191286718314182787217),(229,8523224525002509590663),(230,138554371768461),(231,626470504595802700874704461969),(232,76471273520681237493497884),(235,105016045478050),(240,77380107892408975294390422),(241,101167352012950),(242,828762948898046100),(243,131402243891334),(252,8523220018653901873302),(255,1085469776657268881),(262,131953274978448),(263,126455112196136),(266,846777897163399315),(267,77380587534780337327210526),(269,1121499673590669476),(273,123157517369398),(274,136353737015392),(277,16711581748),(280,1085495069049102512),(284,1040445326664917137),(285,1080963426908545158),(288,136904230830164),(289,8191322751510859112615),(303,9150598491985956544632),(304,1139534415615606868),(305,77380587593317786634698909),(306,9335119967121145446562),(310,131951194325124),(311,1121523316177797284),(313,140752388055195),(314,100617461948569),(315,1950127363832848409),(319,208915598639163),(325,68725181423645),(326,851279847053607069),(327,1139528367697231896),(328,1139514621251829917),(331,136904701681871),(333,563009333223923780),(334,9187555036574466367657),(341,105014904504479),(342,1116997721619628086),(350,72241804080033096134967464),(351,123155906691168),(352,896305396087570564),(354,124804368744580),(357,6789226075725002719382),(358,89464348029142593159110694),(365,136349643104280),(372,1139547059529613432),(373,60150848751903525773131908),(375,544992733677715504),(376,633898146455076168887059275938),(379,70126220762173494240002210),(380,1139543212379906212),(382,15053475467550016503874),(383,1135030266232471759),(384,923326993851793540),(386,932334193106534532),(388,986377388634980484),(389,1013431426018992285),(390,10920981453922841731110),(391,1121528813870047401),(392,1711436584656183373),(395,41875550220003123967781196619742249125),(397,100066162319390),(398,923346238124040346),(400,92369178075176),(401,968372882441142303),(403,923325345322639495),(405,13577312604388730724400),(406,139103322169534),(407,8560320687229130383496),(408,562996687229329433),(409,1080995317645107374),(410,968387732090118294),(411,132506655138011),(412,810710062112079913),(413,8781650092015765151889),(418,1117025213370474616),(419,932332543772033160),(427,8892253978219175354504),(432,689131016330182777),(433,3136252770294190866452),(435,1335449),(437,981902380739747986),(439,15385147554161062486037),(440,136904633532440),(443,824242854582845526),(446,207261498900500),(447,100065759469622),(453,69521425837986203972133014),(461,139103657795686),(468,137452846440607),(469,72543223797123918272233608),(470,9335137972723360481437),(472,100065759666200),(473,1040432131384615062),(475,75566165760667020611018909),(479,1531277205324603421),(492,228702579818544),(494,824258248953766023),(495,75262642718388286111776792),(496,1387177410411536409),(497,262472306053458110236139733022),(502,139104395993295),(505,574474002033413920233933308063),(510,113811198828698),(512,8301958157964865077381),(513,208923115102261),(521,15436906723),(525,9445818455307559731362),(529,1130533264211607716),(532,9445818464106941358256),(533,113260906135695),(541,633898146676441610717452755106),(542,9335137987016877424799),(556,12819292332),(559,1044962120432017583),(561,136901412257846),(562,8855419053362740609158),(563,1071983718196207782),(566,1130507972356915350),(567,6678505075586893078685),(568,8855473066865884733464),(570,9445872498502954016926),(571,69521536486930946463096982),(572,53803323994527478711566364),(573,1085491220019667089),(574,8892402623949275848863),(577,1035953266741813289),(578,13429734148748914237484),(584,57732960210173972947640468),(587,8523251546600273862791),(588,1135039063399366828),(589,1040435979809628329),(590,1135039063399170220),(594,75868876875959185482023074),(595,6678482549341814923397),(601,1080995317645164718),(606,1085494518890291359),(607,111225787599531549271654441),(608,72543150154257864512987270),(615,8892375605650248040624),(616,131956428636185),(618,16912449623),(623,72845898136035275568423052),(632,963859941059395735),(633,1080987620258488526),(635,10470228065),(636,117661972242516),(639,1040457423171911813),(641,1711436585126027349),(645,15033663640),(646,10604380185),(648,7342659925882862485639),(649,16980017204),(653,126458870366295),(655,14362771508),(657,138550613057660),(664,14362632313),(670,9335034403677772824780),(671,1044962122311327951),(673,139104060407996),(675,98966650495028),(676,5608368697541545656344),(677,68725651185684),(678,14499618272979467206722),(679,8264573720276410548248),(680,968354193227153492),(681,207266331328604),(682,563003285439946777),(683,187475121578004),(684,3547445),(685,169333179719700),(686,3514649),(687,3252519),(689,563000536660877337),(690,3481897),(691,3547433),(693,1783483730783207455),(695,136350046027873),(696,140752186753183),(697,8855464076159572877366),(700,16710795288),(702,824258249155092630),(703,3547457),(704,6789226077374270161046),(705,11806479219254102499369),(706,138552894521440),(707,9445818464106941382829),(709,8265145769249180598430),(710,1026900988382969956),(712,8892267488468435869832),(713,1878069770600489028),(714,1044962122512515238),(715,9187519006128649724039),(716,7895918115861831000198),(717,963857191877664901),(719,9187518980837935972488),(720,954843394345042004),(721,1134987379439861884),(723,3449189),(725,127558852304982),(728,3481969),(729,8523251547150365376687),(733,1121499673590669445),(734,569509848836932697064733999257),(737,963850593599782998),(738,819735405523927094),(739,138000387637410),(741,209460992057380),(743,563009333223923732),(747,85771570872345),(752,1035908187637710950),(757,67706598221985866740187232),(761,138554573168781),(766,1121500773102297223),(767,684627416702812184),(774,544749234625593171526932471956),(779,139104396042430),(780,1335320),(781,810733705034899477),(788,1139511323186667673),(795,711649014467035166),(802,139104396026044),(806,824258248953725061),(807,9150666055327424430270),(811,1008886589873487968),(813,1387164214594281513),(814,1116968032187777040),(815,68915560935102388437680265),(816,163),(818,1035908187637710969),(820,549710363957796167558068674705),(821,1116972980930379863),(822,139104194666718),(823,968374537145335967),(824,9445872508950931800237),(825,1878056573977665577),(826,1085491220154384529),(827,6936754980772325261457),(828,846763051743076492),(833,995397782834733202),(834,1117012568181407864),(839,7932924209393097015348),(840,126455917781044),(843,100067638714420),(845,1878091761571397733),(850,8191322758108935544991),(863,824258248752439446),(867,563012082606710825),(869,123710025072775),(871,574474000483725267563078525090),(872,4706091011962677355846292991131784),(873,118209580367924),(876,1116972980930379896),(877,8855464076159304409142),(882,8707854109071897763973),(883,139104395911375),(890,968375087236694163),(891,132506655170758),(897,9445813956108596502734),(898,1153060607727730850),(902,136354877866071),(904,136353804386328),(907,1044962122311065735),(908,1035923583082487951),(915,9224371949784257519766),(917,104465954168995),(921,828761848849604741),(922,855785096552554646),(923,6936804533563372576901),(924,779213455781740692),(927,3416445),(928,1071984270166614182),(930,6936791010669057171596),(931,1153058959735447742),(932,16711360596),(933,8053751832),(935,138548666663009),(936,8053850136),(938,77380144826433366442393759),(939,8117414164280441471121),(940,828762947891486870),(941,828762948696793238),(942,3416405),(943,8560329705973257527465),(944,16644882519),(945,68309917077839400690581528),(946,208923115102300),(947,3449173),(950,828761849185280148),(952,131957436235919),(958,105015844151461),(959,3416373),(961,9445872508949925167261),(965,10268639318),(966,8855464059666629992472),(968,8781695141206178586793),(969,563009332753899545),(970,105015642783906),(971,8818399452329718177942),(972,3514709),(973,139104932921528),(974,1153058958661312671),(975,1153060607593250925),(976,563000534983155732),(977,68725651185700),(978,8855464092651978825812),(980,10604445793),(981,140754468847838),(982,140754468716734),(983,76171182117838041390874820),(984,9335137999114860945570),(985,1139514621721690274),(987,623994323909329235074650570885),(990,1139531116677685405),(991,1139538264443338957),(992,7674768858908179153032),(993,136900472274968),(994,846777897297813668),(999,1121496924677243028),(1000,54407860551667615931891737),(1001,1121500773102297238),(1005,8892344050210917433480),(1006,140754468847806),(1008,208915598770229),(1009,1126030763625996447),(1010,7674638263315883761806),(1011,1126024165952250003),(1015,6494042135699504857224),(1016,123159664394295),(1018,1153045214564843613),(1019,123155906297881),(1020,846777897163235461),(1021,105014636109975),(1022,9445872513900143747260),(1024,9445804949457486725286),(1025,8523224525002509566087),(1027,614081130122138649675026276472),(1033,792725353370058887),(1035,132506655170726),(1036,1135007172124975158),(1037,9445818455308029493410),(1038,1878069771674361916),(1040,1085494518957400233),(1042,455617249381100916695742120071),(1043,846777897163571333),(1044,564567155771016743521914953876),(1045,15100477464),(1046,14362787961),(1047,1117018059497611305),(1048,1153060607257723039),(1050,936845490053587077),(1052,968383331761438748),(1054,138553901154425),(1055,74960337607122626161082516),(1057,1139543211775549599),(1059,139104395968702),(1060,1603372184301797477),(1063,1153060607257665695),(1065,132506655146199),(1066,1135012121739755550),(1067,1004420926617862174),(1070,16644751542),(1071,76171551124778208997392574),(1072,1085494517078237350),(1075,619041958920279965994392551591),(1076,126458199482454),(1077,1085495069049110694),(1079,139104395632813),(1080,981902380337037398),(1081,1085494518689226902),(1082,130857119236286),(1083,1085494518689226920),(1085,1153054011261821104),(1086,1121528813870047413),(1088,76473745596095335159365794),(1090,136349912072312),(1091,9445818455306821451935),(1092,968375087236792479),(1097,9297978721614351212598),(1098,564557484106178380711255556244),(1099,136905372786917),(1101,77379443638467942919012514),(1103,9445818456959444689053),(1104,968375087236817055),(1105,127008962322565),(1106,126458199195703),(1107,8523224525002509770911),(1110,981886983952621719),(1112,6678405983748827086872),(1113,1121526065091354820),(1114,6457112614357020278920),(1115,69520245219352135872135336),(1118,8449437547608159789189),(1120,1126026915805282482),(1123,127558852821199),(1124,1153058959735447774),(1125,1153054010859184318),(1126,169330495365149),(1127,1153052361591603359),(1128,9445872507299181199522),(1130,9187325324955051303060),(1132,77380144857966262831538351),(1133,71939646596753318401589398),(1135,1013430877135978650),(1136,1071984270166909094),(1137,1711436585126035509),(1140,828762948898177174),(1143,8892402627796626940069),(1146,824256599485046934),(1147,1008926177124515936),(1150,981901280825409620),(1151,72844459150362295791755409),(1152,8301958157414907936913),(1153,10604380257),(1154,981897982155882520),(1156,75262642858011976906588310),(1158,9224444015624163000482),(1159,6789217068525815013509),(1162,8523251547150365376681),(1163,9335047910074916995096),(1165,1116994424628510761),(1166,77380587593332633129058480),(1168,824258249356419222),(1169,1531292599292960788),(1170,8707908163811694452869),(1171,75566719199019676841795734),(1173,1044962122512392367),(1174,846777347407683748),(1175,981897982156111924),(1176,6678424000340991131676),(1177,1035947774888738918),(1180,77380476912862689488027807),(1181,7932928714643804045465),(1186,59243416400319521383055493),(1190,83572547641368),(1195,9335178522163913654445),(1201,8264965591174996852832),(1202,9445818456959444811983),(1203,549700692219197857197899096214),(1204,9150409306713055330424),(1207,1035908187637710935),(1209,55617266207344130883035289),(1212,3833831032339546779526326211854472),(1213,1013431426018943123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24bc1f983230c65 0x4dc2ee804f065e 0x1a8420888c70bf2 0xce4351844f071a) (w 0xe54171804d0d02 0x14ba026c16d0d56 0x147a09bc385085a 0x5b428f404d809a)) (q (w 0xffc289854482db 0x1a3c0f086d30456 0x4f40b6851f009a 0xac42a3404d8a3e) (w 0xe442fc413d809a 0x18cc271869f024e 0x13411586ad0562 0x1ab4348813d0d42))) (q (q (w 0xc1c381404d8456 0x1ab40268696827b 0xddc39a404d8456 0x75c266416d8386) (w 0xfac25483490a5a 0x1ff41e283cd10e2 0x13d43318069090e 0x6ce1f5896480d3)) (q (w 0x21c20e1c6170de5 0x11f20f7c3e507d6 0x94c0f241f38946 0x20602f80808413) (w 0x5ae0b580a504d9 0xeda115c4d50df9 0x35c136426b87ce 0x138c43442a781ba)))) (q (q (q (w 0xb4e04e837c8587 0x16aa183c4e30c41 0x138c379432388aa 0xce62918612865f) (w 0x1bc219fc4e30ddd 0xc7c083437789c6 0x9e01385f3093a 0xdfa18fc5550bf5)) (q (w 0xe06231837d874e 0x4a1c1c7490c01 0x1f9c27d8297016a 0x230205ac0250822) (w 0x24221b4c4fb06d2 0x1e540758169011e 0xb3c459826f092a 0xa5c49583690026))) (q (q (w 0x864012844d0822 0x1134208871704da 0x1ba2047c8970cc2 0x866307872f0aaa) (w 0x155414580270bdd 0x4e43004027809a 0x5940118027052f 0x228c1c984ff0456)) (q (w 0x225c04783a7073a 0x8e012844d0822 0x8c1c98139051d 0x96c3cd40278702) (w 0xe04011844d004e 0x13740734023873a 0x23e1d0870a804f 0xb5c3db80b504d9))))) (q (q (q (q (w 0x104416383310dbe 0x23c012804d089a 0x23c18b826e811f 0x9422684110b2e) (w 0x141ce836a811f 0x71c0b4830301d6 0x1044459826f0f5e 0x11344958661004a)) (q (w 0xe84302808f05da 0x161c080230726 0x12047c3a10ddd 0xc3774005874e) (w 0x23a05ac3a50e92 0xe4c00280b500ea 0x225c1c08023004a 0x96433080b6800b))) (q (q (w 0x167a002c381000a 0x1d7c08182f50d9e 0x8e12c845b0cc2 0x8c26d829d1229) (w 0x167a011c25908b6 0x8c3c882f50da2 0x5f412c845b0cc2 0x23e1d382230047)) (q (w 0x8c04783ff08c5 0x23e1e885168047 0x188205ac6c70099 0x200a05bc61f0006) (w 0x16ec10a826d01b2 0x95433088a7051a 0x4cc31540e78422 0x243c3ca85b3051a)))) (q (q (q (w 0x183c0e5816b0b76 0x84412a87070cc2 0x5a615785b28207 0x1ba20b5c28d045d) (w 0x134408141c7873a 0x71e00181c68207 0x71c1ce83a70431 0xe84081804d0e0e)) (q (w 0x40e00280230702 0x40e08183930df1 0x184a0e3c2850ce5 0x181c30186c700ea) (w 0x9661ce8686842b 0x1a2403a86950aaa 0x13412d80230bee 0x852137c38104aa))) (q (q (w 0x40c002826f0272 0xe0412a804d04b6 0x158c30342158726 0xc38a83bd074e) (w 0x96e378839d0dc2 0x8ac03ac3a700e9 0xe4c12d821d0d8e 0x180a12dc0050206)) (q (w 0xa3e1d3826f8272 0x1a2212dc25b0726 0x8743e8407580ea 0xe7434387c3077a) (w 0x87412d80750d2a 0x26a03ac3930046 0xef42e7809502d6 0x1a5424082590422)))))) (q (q (q (q (q (w 0x1a34108888102d2 0xe0a04dc661074e 0x2542e7416b8272 0x1f3a12cc211045e) (w 0x169c49180951092 0x9ec28485cd0ece 0xef4222848104b2 0x1894097860684b3)) (q (w 0x4b431f80e704ea 0x5aa12cc4d504b2 0x19844408259073a 0x1d4026828f0136) (w 0x8c00282150726 0x1fda03ac1030702 0x1814097862301ce 0x1a2c37f80b5074e))) (q (q (w 0xc1c986ee8137 0x40c120809b0e16 0xe8400280230702 0x1a0c082402380ea) (w 0x4d41d3860480eb 0x1d4204dc35d0bce 0x40408d40b589da 0x258c0e680610996)) (q (w 0x39e3338835010e 0x258c05ec0bd0235 0x2f2080c66708a6 0x14dc49c40bd88a6) (w 0x42c13880bd022a 0x3c4080805f00fe 0xbec073820503fe 0xee435b8667000a)))) (q (q (q (w 0x2f601184530006 0x15840c884170fc1 0xfc07180bb0002 0x49c020863d017a) (w 0xb242b2855d0ba2 0x15dc2ac8623058e 0x158c1b185e70aea 0x27409a82270516)) (q (w 0xc26a8285016a 0x62c36684270dbe 0x53c1c986ef0136 0xe7401180050dfe) (w 0x1adc18780228003 0x132000c0010d16 0x8c35b800110fa 0xf3c1e380088003))) (q (q (w 0x61d08000800b 0xf5447e403f86fa 0xbc400c40418792 0x6fc00084530cc2) (w 0x8c29b803f0046 0x12fa00cc4eb0003 0x64301402383ee 0x14f200cc393074e)) (q (w 0x3c009803f818e 0x26e1e683cb0012 0x13205ac2df0471 0xacc08f40bb91aa) (w 0xa3433b40bd80de 0x29c07780bd08de 0x414030846e81c7 0x1b9418040e7817a))))) (q (q (q (q (w 0x406144862081e3 0xf1c081c00f08c9 0x40a08ac3cf12f6 0xe843f841038026) (w 0x1eaa000c3930002 0x6208dc4ad07ee 0x40a000c0010272 0x1b7200cc3c907aa)) (q (w 0x175a0b5c6ef0aaa 0x41074191825e 0x7363b284cc837f 0x1c9a0ffc8270099) (w 0xfec0e4420f87f6 0x85622a88e08393 0xb9424b818508cd 0x89e22a8230830b))) (q (q (w 0x8c625588d90a51 0x13211cc3f9110d 0x1f4c02640ab8156 0x96615885708483) (w 0x13212dc4e10dc5 0x58402642718526 0x5560aa804c82c3 0x132116c22d0099)) (q (w 0x1cd4026428f8e66 0x8be117804c8527 0x13212ac2550099 0x8d402642338466) (w 0xa763a2804c846b 0x132164c7370099 0x29c02640b18162 0x296052804c814f)))) (q (q (q (w 0x132056c0ad0099 0x56c026425d84ba 0x946128804c82b7 0x132129c2530099) (w 0x84c02642118422 0x5760ae804c8427 0x9a20b3c1670099 0x8a40264269843a)) (q (w 0xa5614a804c8453 0x13216bc7c50099 0xa34026421b8436 0xb7e3e7804c851b) (w 0x132172c7f90099 0x1db4026427584ea 0xbd63d9804c85e3 0x132181c5810099))) (q (q (w 0x197c026430f8c9a 0xcc6437804c862f 0x1321b1c43d0099 0x2cc0264369907e) (w 0xdae2fe804c8167 0x1321bec8290099 0x22840264381912a 0xede45e804c874f)) (q (w 0x13200dc01b0099 0x23fc02640af815e 0xf36496804c8797 0x1321e8c9210099) (w 0x6d402641d183a2 0xf56314804c836b 0x1321edc5eb0099 0x1afc02643e78afa))))))) (q (q (q (q (q (q (w 0xfee23a804c87e7 0x13220bc21d0c35 0xecc02644199162 0x10f6237804c8767) (w 0x132222c60d0099 0x24c4026444d8922 0x116e4b9804c88a7 0x132231c49b0099)) (q (w 0x8740834465894e 0x8761ee804c820f 0x1320cdc19b0099 0x8ec02641e583ca) (w 0x96012804c8477 0x1321eec8e90099 0xce4026416d82da 0x826104804c8673))) (q (q (w 0x132071c0e30099 0x4371404d81ce 0xb3c19240e78dd6 0x219c21a446780c6) (w 0x12b43c884d309b2 0xfde17383f70a7e 0x1bca235c0011149 0xba2073c0e70006)) (q (w 0xe843988399071a 0xd0e1a184f288df 0x10f223ac69b0469 0x32223ec28d0eae) (w 0x4340d4805f12d2 0x13c4b4448788fa 0x3fc0e4807100fe 0x99c1588487022a)))) (q (q (q (w 0x207413d804d08ea 0x18b4363882f0cc2 0x1c4c2408693025e 0x19241f7846f0e5a) (w 0x4d42f6835b024e 0x1fa07fc3a11056 0xb8436c805f009e 0x3c2133c0710676)) (q (w 0x12640798685064e 0x97c23e81a9017a 0x16bc01184a104ce 0xfbc071835b01fe) (w 0x49c09a86490bda 0x1a4c363812f0c5a 0x1c4c280882b0cc2 0x8e23783a10e5a))) (q (q (w 0xc02078c44d08c5 0x474342806b01de 0x25a407281c90242 0x21207fc6610562) (w 0x75614681d503be 0x13602680bd0519 0x8d205ec77f0ab5 0x149a12ec0ad04ba)) (q (w 0x135212fc4fb07e2 0x11743c840038006 0xc1c316426785c6 0x1d603a810c85c3) (w 0xb3c24484610839 0x2a405183008677 0x188404786fc8153 0x23e13d8283050a))))) (q (q (q (q (w 0xa0e3ee81d70991 0x8142128319020d 0xc661ab848900c6 0xef42a5836f0b25) (w 0x1186270860886df 0x1b62237c4e10e01 0x138435d44758cca 0x122601c8510890f)) (q (w 0x1ad2248c4e90e01 0x1e54294449989c6 0x184409c82248937 0x127629d88ca844b) (w 0x1a2a24fc1610465 0x6fc34944a7871a 0x9dc2e041bf89c6 0x17c058810c84ef))) (q (q (w 0x1e0c1188290897f 0xc82264c34f0916 0x54a190c4a7072a 0x6fc34440a18142) (w 0xf1404d41538642 0x1a1400089328137 0x13ac235885c837f 0x13a41974321846e)) (q (w 0x8442268246878b 0x138c1c3860288d7 0x180415887a90c0a 0x129e142881c870f) (w 0x11341d980dd0475 0x15342c783408997 0x45c19583110f52 0x132c0a981f70256)))) (q (q (q (w 0x1cfc2d88503094e 0x182c0a085b90b7e 0x48c2f784b50bea 0xac42f886070902) (w 0x13bc1c384e30c06 0x15fc2c18762822f 0x8dc27184ef0b82 0xa7c0128411084e)) (q (w 0x16e208bc461022e 0x138c3b1431186de 0x10fc3c684710822 0x8dc25a81170892) (w 0x11541ae88ee822f 0x24141a785868657 0xfdc3fd81090a42 0x99c10a82e310ee))) (q (q (w 0x128c2fa879508aa 0x45c30784e30c06 0x224c359411788c2 0xd0627286b284cf) (w 0xe841a7c1390ddd 0xe1e276878b0c06 0x54a034c54100d1 0x84c13c415d82ba)) (q (w 0x9e626b822e8427 0x54a21fc4e50d6d 0x6840a94047808e 0xf360aa83cc8343) (w 0xcfc30283f90fed 0x1fda253c0010e12 0x128c26984a70fc6 0x94c18144a78c0a)))))) (q (q (q (q (q (w 0xfe429344cb81a6 0x1e7437744d189ea 0x135609381390c76 0x1cac12381770519) (w 0x190226cc2510422 0x1f2274c60904ea 0x77c31b805f0096 0x16f412380cf018a)) (q (w 0x794146879509b2 0x138432480bb05e2 0x94c22985d90156 0x1864108823704ea) (w 0x7445a40bb89d2 0xbc42ff843d00be 0x91c20c80d505be 0x84412a836b0482))) (q (q (w 0xe9c0b142f18562 0x6221b5c2f10c22 0x19a409081a900d6 0x58c1d3c2b107f2) (w 0xac430c8211049e 0x36c0b144538c22 0x18441b5825108a6 0x1ea42ea84f705e2)) (q (w 0x4cc096813b0176 0x139c30140bb8c32 0x93a178c60901b6 0xac417881b50716) (w 0x2ec302821107de 0xdae270861085e3 0xe2e304823707be 0x62430882550495)))) (q (q (q (w 0x8441c582af022e 0x9540dd88248717 0x9c403086110436 0x86e1088795022e) (w 0x1b2c08583b50a5d 0xd5408a84b3001e 0x204c03f82050696 0x456019802f00c2)) (q (w 0x12741af87c1001d 0x2141a5800e876b 0x3dc1da820b0126 0x4542e381b70426) (w 0xbc0198181051a 0x8441c5821b049e 0x1842049c5ef0c32 0x37430184e30742))) (q (q (w 0x152409585d50126 0x181417885f10246 0x19e403a40f78176 0x1d60d5827100c2) (w 0x241427d83e51219 0x1fc0ed834b06aa 0x101c0ea41db80fa 0x14e4123822f1136)) (q (w 0x7563ca821104aa 0x1fc0ed835f0415 0xb6a03ec61900fa 0x17fc06b860303aa) (w 0x1f630c807d00be 0x17fc06b81630ea1 0x7416f836a83ab 0x1814304807d03aa))))) (q (q (q (q (w 0x1cc482407d80ea 0x2434039c4fb0b8e 0x7562cd840107d2 0x240403980d11219) (w 0x79c0ea85ff011a 0x3dc20c807500fa 0x152430286190126 0x175409185ef0176)) (q (w 0x1ce17885f10256 0x6dc2ff808d0425 0x5dc03a82c904f2 0x1134235829309b2) (w 0x1f612885ef0832 0x1e5410081550335 0x1f40bd8043048e 0x4ac2ea807304a2))) (q (q (w 0x84417885f10246 0xe4431040438c32 0x1ce30f8623005a 0x18e401683910c75) (w 0x116c03981230c7a 0x8440d48155015e 0x139c31d402d84a6 0x132c09184e900e7)) (q (w 0x186405d8275005a 0xb7c170407d8086 0x1f6a049c46502b6 0x195c18282070856) (w 0x24a02bc05704da 0x31403e8057015a 0x1e542658303048e 0x2ec30c8211005a)))) (q (q (q (w 0x10c10e825304ea 0x91426c82e0805b 0x3b416f897901a6 0x2b40ad805104ba) (w 0x18da02bc2530422 0x82203ec0150256 0x15c03e80c5014a 0x176202bc21d04ea)) (q (w 0xb402b81310246 0xb602182750c32 0xe9402bc0fd0c75 0x1f631e82750722) (w 0x10c13a80bb0246 0x1f613a807c8127 0x34c37984e10f15 0x34c16140a58086))) (q (q (w 0x10c1d280a50e1a 0x91c3f788b6814b 0x1d402587950b7a 0x179c32b80ab00be) (w 0x33c06280a50c46 0x94c13a86190422 0xb4049807d0256 0xb8203ec0bb0086)) (q (w 0x2ac3118391074a 0xfcc0c4802f01da 0xb4049807d07a2 0xb605d804304a6) (w 0x4840da806f0e31 0x185423c83ef0562 0x49c10882370322 0x1922021c02d025e)))))))) (q (q (q (q (q (q (q (w 0x624157824109c2 0x1f610884770c82 0x1924271838d0c75 0x1f412582550127) (w 0xb4093821108ee 0x1b4022801e80fb 0x1a0c00781050696 0x9c400583c7079e)) (q (w 0xd403f401f80c2 0x18ec084840d0062 0x4f429c864909c6 0x42c04f80f90cea) (w 0xaa41388061003e 0x84423b86310f2a 0x82c042400b8016 0x424295840d076a))) (q (q (w 0x138c2e3863b07d2 0x604324828d022a 0x904244802f0066 0x18c403e800b049e) (w 0x49c10884770a1a 0x18da005c043005a 0x11340bd828f014e 0x1d6c0f1824b0606)) (q (w 0x10c0058251036a 0x2e01681270422 0xe9c00fc33f0e11 0xac447a8241036a) (w 0x188c33385e70c7a 0x4e409a82110016 0x2e016812f024e 0xbe06d851b0ddd)))) (q (q (q (w 0xc621e828d093d 0x10f2017c02f0c79 0x1cac1238177079a 0xac4108825109b2) (w 0x138c12a8806806b 0x233c18582bd0796 0x14ec24e847b06be 0x84400a826d0b86)) (q (w 0x2200ac0350562 0x14ec24e889f0ae2 0xd34207404387de 0xc2022c009000a) (w 0xfbc46780450962 0x832018c0b1000e 0xe0403b81e90222 0x58400e8167087a))) (q (q (w 0x7605880070466 0x834022c04f0221 0xa3403b81e907fa 0x760038519003a) (w 0x10f4146816106d1 0x2c4003801d0752 0xfbc02180e50062 0x138c2f6401d81c2)) (q (w 0xa402780318bca 0x194086822905a2 0x8fc00e8009000a 0x2c401a821104aa) (w 0x35400a804301ca 0xbc1f780db01b2 0x4d409c81270016 0xc200ec2b1005a))))) (q (q (q (q (w 0x14e408f83170222 0x22dc1db88cf03be 0x2c400e8247057a 0x36406a8035002a) (w 0x8441f782b101b6 0x4e4093800b005e 0x190200ac02d026a 0xbc00a838d00e6)) (q (w 0xb409c81270016 0x36c2738620802b 0x2c00a86270c2a 0x2e0168127025e) (w 0x2c000812f05c1 0x5600580010e22 0x118c01284e30045 0x125c1f781f30476))) (q (q (w 0x13200ec2110562 0x4d400e85e5008a 0x9b400a823b0e22 0x36c06a81f30cc2) (w 0x32c1f782b1092e 0x7600580010422 0x2c000812700ad 0x2c0008711003a)) (q (w 0x101420482728047 0x841be8105036e 0x9b422d828d051e 0x94c0e580ab02d2) (w 0x9410886610046 0x6ac24d40218016 0x7140828279115a 0x2ac0b4845b051a)))) (q (q (q (w 0x94108825306ce 0x19c1a984de8047 0x22b4365831d079e 0x1e54154852704e2) (w 0xe421b880109a6 0x8c27880df006e 0x8425183370a76 0xc3a010c01d0016)) (q (w 0x115c0a482eb0036 0x944108882110c2 0x5540bf401b82fa 0x198422687950476) (w 0x8412884630036 0x1ce411a401b8016 0x8f41578795051a 0x19e40e282348043))) (q (q (w 0x941088169051a 0x8e008808901e2 0x21d40c182f30861 0x17c2014c0110a5e) (w 0x4c480850d129a 0x12bc01483e507d6 0x8fc1c08271051a 0x23407880210046)) (q (w 0x6c0088089018a 0x7400580250422 0x4bc09185f08037 0x840d785ee8043) (w 0x409182e08047 0x402b801b0016 0xeaa00dc01d0016 0x14ec1be82e50816)))))) (q (q (q (q (q (w 0x8440b4889b051a 0xa602f80f1004a 0x1a0c25684fd0a5d 0x17c25f8105000a) (w 0x14ec1738102800b 0x14bc29684fb0306 0x8fc002828d095e 0x45c03a80058052)) (q (w 0x152420c85d50802 0x4ac30c86110bfe 0xffc0058001024e 0x8406e80d707d2) (w 0x7400d80d30046 0x1d43ca80048043 0x18dc28680b10802 0x8c01085f10c62))) (q (q (w 0x34c1f480d701ba 0x16005801d0036 0x1ea431e81270c09 0x7606980db0037) (w 0x740008139003d 0x4388800b000a 0x7e002801d0016 0x41442f82a90d05)) (q (w 0xdf417f81c50b16 0xa34059845b04f2 0xf54055816901e2 0x9d41298367018a) (w 0x940008211003e 0x7e002801d0016 0x86099812d0c29 0x842a781230c45)))) (q (q (q (w 0x8dc07082750047 0x7c285801f000a 0xe3400a4005800a 0x127c13640158a16) (w 0x259c146823b01de 0xfbc0a281f3023a 0xac424b81f911ea 0x4049401f8422)) (q (w 0x2c0938005003e 0x138c1c68602803f 0x2c00f80010c22 0x127c2ff401f802a) (w 0x4ec2ea8061053a 0x10f407d86050832 0x127a014c28d0036 0x18414e86570162))) (q (q (w 0xa409a81390bce 0x23d40a2843d051a 0x6c158849703f2 0x141088015003e) (w 0x4ac2a740158016 0xc543f289030bce 0xbfc1d7842b07ae 0x116c222877d0e72)) (q (w 0x8c1ea80ab0166 0x3841d98211046e 0xfcc1b383d104ea 0xf9c0d582530526) (w 0x7e0058005002a 0x8e12980ab03c9 0xe44170812300ad 0x7c01182750002))))) (q (q (q (q (w 0x160058005002a 0x184200ac903057d 0x190200fc649024e 0x13d40d2402389c2) (w 0xb61e980408053 0x19ea017c4e10db1 0x44b74035873a 0xe627385c2806f)) (q (w 0xd2020c0370b85 0x11d201ac1470a62 0xc2e183230726 0x168c13680350b42) (w 0x138c27381be806b 0xd418083050612 0x10c1c485c28087 0xc141808309007e))) (q (q (w 0xd0a01ac5a3006a 0xfa40f7403f86b2 0x11619780e68087 0x73a02bc53b0365) (w 0x94c0b640658532 0x1ce23980c280db 0x38a03ac00110bd 0x432740778022)) (q (w 0x2261fa80e480fb 0x54a046c5330505 0x80c0a940938402 0x2960ab8152813f) (w 0x54a053c15502a5 0x11a40a940ad88a2 0x2c622b8152815f 0x54a059c45d02a5)))) (q (q (q (w 0x7f40a940bb840e 0x33e0fd81528187 0x54a068c19702a5 0x1740a9405b80b6) (w 0x146028815280bb 0x54a024c04902a5 0x95c0a940d782b6 0x37e128815281b3)) (q (w 0x54a070c17702a5 0x5f40a940e382f2 0x39e0ac815281cb 0x54a078c15f02a5) (w 0x5ec0a9405580aa 0x3e60ce815281ef 0x61a07dc1a302a5 0x62c0c440fd8316))) (q (q (w 0x4260c5820a8207 0x9b2085c18b04d1 0x43633282c10dee 0x1b62088c31109dd) (w 0x39421941158726 0x4360868114822f 0xe207ec1dd01f9 0x1b6400085e1072e)) (q (w 0xdc36c403986c2 0xbe1c9802e806f 0x13ba086c6610219 0x1b640a7844705a6) (w 0x17fc01785e10002 0x4342c6402f8072 0x2c4435402f805e 0x13842e285e101ca))))))) (q (q (q (q (q (q (w 0xbc162826d09ca 0x1984160842e805f 0x436162826d0946 0xe42ff85550069) (w 0xd41c78656806b 0x1544017c02f0db2 0x9b4058810c806b 0x19ac01a8040821b)) (q (w 0x170a01ac0350b86 0x170c2718037022a 0x1740d04037818e 0x67c127404181b2) (w 0x8f405281a0818f 0x29602a819f08b2 0x161411583950e9d 0x36449d41158456))) (q (q (w 0x4c607b8036823f 0x1f615984af00f9 0x30e04f80c3036d 0x98a09ec3bd11c5) (w 0x138c37c41458a66 0x47e072811e828f 0x146a0a4c0010921 0x34c1ed41538002)) (q (w 0xc5428b40d3884e 0x5605d801482ab 0x3ea05dc15302e9 0x14a20a9c0e50162) (w 0x16520abc4c3098a 0x3e20acc0e5015a 0x55207cc24703ae 0x23dc24584c7011a)))) (q (q (q (w 0x199c46484a307e2 0x8c2046c11b09ea 0xa428782f5062a 0x232014c4f50916) (w 0xcfc270870108aa 0xf24382408d8e16 0x4e419c411b87e2 0x56e338841a82ab)) (q (w 0x133c0afc5870949 0xb6421141618946 0xda0b2c49502ca 0x26009800f0012) (w 0x3e1a9848f0999 0x44003800d0069 0x124c073841e800f 0x11c0288034801b))) (q (q (w 0x4e05382d68023 0xd61fc82b1124d 0x37c07b80dd07b9 0x37c14a8012808f) (w 0x14605d86ee8027 0xfe415880db03c1 0xcd407480088177 0x3de014800881cf)) (q (w 0x59e09c80050bf5 0x2320b4c55508c1 0x18ba046c70b0a66 0x1c7a0b6c613025e) (w 0x139424341758736 0x12742b8800882ef 0x1c400441798a76 0x12ac13982b480e3))))) (q (q (q (q (w 0xd941e3825f11be 0x9aa0bdc3e90a76 0x220bec4fb06ca 0x14cc373811b0992) (w 0x36c01a411b89ea 0xd627a81390bf6 0x2ec2fd85550d89 0x6c01a817f8a8a)) (q (w 0xd6237839509da 0x145c1f8848d0835 0x14cc37389170012 0x17ec3098145075a) (w 0x60e003836f0303 0x60c2aa811b1079 0x60e27785b9000e 0x18742aa884302d9))) (q (q (w 0x6c1fc81830bde 0x13bc2e08559119a 0xd61ca803508de 0x56a0b6c13908e1) (w 0xeb400483f10792 0x56e29986e7028a 0x23340c1c71f0c4e 0x60a0c3c00709c2)) (q (w 0x15dc3cc84e1077e 0x11842aa8187000e 0xd4237848702da 0x96c1c684e5072a) (w 0x14c0518130800f 0xac406580ed049a 0x1bc201ac05d01b2 0xa14001822b0c8a)))) (q (q (q (w 0x724004405384f6 0x1c16140a381d2 0x7fc07082f4800f 0xb2c22c82a7048e) (w 0x4e10880df0026 0x1c27080050d75 0x22e1fd808a800f 0x1b02003c4e5000d)) (q (w 0xfc400440e189ca 0x2be057841c81db 0x3422c802701d5 0x2b42ca892b0822) (w 0xe541d8400d81ca 0x9c2728142804f 0x136c337801a804f 0x2cc01380e5022e))) (q (q (w 0x9e003839505c6 0x6ec17b40ad905a 0x17406c804101f6 0x58a020c0e50166) (w 0x1c0568041004e 0x138c1a7405d8cc2 0x2172013c02700ba 0x1c1c684ed0082)) (q (w 0x1c1202ec0270cc2 0x14d404d87bf0086 0xb1c23f80ae8137 0x1e642e883750fc2) (w 0xa1411085770ab2 0x1044463809b0456 0x1c059838d09c6 0x135204dc09d0cc2)))))) (q (q (q (q (q (w 0x217427a853509c6 0x110c27782770456 0x174301809b0de2 0x138c1c686f909da) (w 0x542144027804e 0x14cc12f84d10012 0x2c427286c50dce 0x9c251821501ca)) (q (w 0xc7c35b4015800e 0x854072801509ca 0x1c01383950946 0x440618152802b) (w 0x236c12380c50552 0x2c4072874101b2 0x2c404840118946 0x1984276822b10ba))) (q (q (w 0x1040b1405d800e 0x17419f8555105a 0x5401380070cc2 0x14fc1a98008802b) (w 0xfa446484d302c2 0x3a02ec3370a76 0x149c24d8043013e 0x128c072843109a6)) (q (w 0x138c416853b0162 0x9c058801500ba 0x88a00ac661000e 0xe5400a86610026) (w 0x84408f4013822a 0x11fc163829a804f 0x10440ae841f0842 0x15cc2a984ee8137)))) (q (q (q (w 0x1adc133809b0db6 0x294086409b8a02 0x39437a8047048e 0x2cc04d821101be) (w 0x4e00a80070026 0x14cc014825f0011 0x39410a409b8dce 0x35c07c82d6813f)) (q (w 0x39437a8047021a 0x88c023c21101be 0x198400980b1072a 0x432009c015000e) (w 0x21a02ac04900aa 0x4a030c0610126 0x1242cc401389ca 0x29c07c81a1046a))) (q (q (w 0x92c12387950562 0x84406f80e50082 0x1984276885d0166 0x4c00ac015000e) (w 0x3da009c015071a 0xd0200ac53b07da 0x1bb40038661001a 0x7ac040400d8026)) (q (w 0x11fc25b84b9067a 0x37403d854300b6 0xa4401685e3054e 0x187c09d80c70cde) (w 0x10d404c84db0942 0x3941fb811708be 0x1bb437486df0cc2 0x16fc2d885c10ab2))))) (q (q (q (q (w 0x2cc00687a509de 0x1c1ca860105c6 0x3600983410026 0x4c05d812d0c71) (w 0x3428085450682 0x13e400986df09da 0x128c04f400d8026 0x4c1a08007001a)) (q (w 0x13e41c6801309f2 0x33c0f4400d8026 0x12bc07182b300de 0xa3c097861e805b) (w 0x37c01382a70c02 0x91c125879509f2 0x198410880df01ca 0xd04009800d000e))) (q (q (w 0x11c1a040278026 0x1c00680270162 0x4c27c80130cc2 0xabc3cb890c801b) (w 0xccc12140138352 0x9e12682490a5e 0x1062b581ad0441 0x36c1fc8013004d)) (q (w 0x42c1bf80230562 0x3433084ed072a 0x6a009c12d09ea 0x4c2374023821e) (w 0xdbc32540138586 0x2ec1b786c4804f 0xe542f84027804e 0x13bc01385b8808f)))) (q (q (q (w 0x4b427685450892 0x1b0405d8646804f 0x13b42a2812d004e 0x11bc009800d0586) (w 0x25c1b9401389ca 0x18241f08174804f 0x13bc2e085590722 0x34270871b0892)) (q (w 0x11fc04740138026 0x128414f84b90332 0x14d40fb866d0f5a 0x4e00982c28093) (w 0x147425c82910f3d 0x17c202dc4a1095e 0x36c1bf407b8272 0x65413285148103))) (q (q (w 0x177c05a80190012 0xe1426e813b0eb6 0x13d43de829105c6 0x1374352408f80fa) (w 0x23c30e88391112 0x2334213807b0102 0x1ee27785c10ab2 0x198403d83f90035)) (q (w 0xe5408584490026 0x192a00dc4ed001a 0xe54276801b02fe 0x137409b401b825a) (w 0x1ee15888890eb2 0x14042aa817f0be1 0xe54276801b025a 0xfe406d807a8037))))))))) (q (q (q (q (q (q (q (w 0x13d408580230c7a 0x1adc006801309da 0x8a03dc3950036 0x151405d4023872a) (w 0x1adc03d80230c7a 0x6e27284ed0036 0x22243ac842d0485 0xfe406d87e30216)) (q (w 0x13d427681290c8e 0x1cbc1ca80e10c1e 0x6c3838013001a 0x14041ca821880f7) (w 0xe3400d870700f6 0x259c14889568037 0xac4107801900fa 0x113c3df407b89ea))) (q (q (w 0xbcc21b407d8822 0xc340b781190862 0x614054807d0de2 0x64004807b00b6) (w 0x32c15880e9041e 0x16c42b380130cc2 0x18ec0fb84f50b7e 0x156446680b7025a)) (q (w 0x1bbc22484ef0b82 0x20b400d800d09c6 0xc4411540138036 0x138c00d86ef0026) (w 0x4e006844909de 0x6c009834f0c05 0x661d1801389c6 0xfbc02480bd0455)))) (q (q (q (w 0x16fc31d857f0b62 0x13bc09385c10b72 0x4c00c8603013a 0x6c006844909c6) (w 0x59a009c01b028e 0x13940098019872a 0x1409688568037 0x10fc00980048093)) (q (w 0x1ad200dc38d0036 0x6c009805b800a 0x16a009c4e509c6 0xe5414b401b89c6) (w 0xe3400986df00b7 0x2514077803880f7 0x4240de81bb020a 0xe6043807f03b2))) (q (q (w 0x4e03d801309f1 0x1ee1fa80f30099 0x1c5203ec1c30455 0x111c00984830c2e) (w 0xe5403e4081801a 0xc14f801309c2 0x181409285ee810f 0x198404386030302)) (q (w 0x21e09380030026 0x20c442b815b0c29 0x184a047c533108e 0x22047c08f072a) (w 0x514065820f04b2 0x188431d84f50a66 0x23c35a822b0c06 0x4cc046408f8cc2))))) (q (q (q (q (w 0x1904299884e8127 0x1f40c7871f090e 0x4c00684410102 0x4e404740978006) (w 0xa7c009808d0126 0x1bfa043c0870006 0x8c0284093831e 0x63c35c4023825a)) (q (w 0x182204fc4870133 0x29e22080a5872a 0x11c00983f910e5 0x111c04f80a7003a) (w 0x155401180130222 0x172a00ec087001a 0x28c18c85070296 0x18ec37880cb00b2))) (q (q (w 0x4c2f286030c42 0x15541de82850a02 0x10e4223882d09c6 0x25409d801d0222) (w 0xa2c14f83bd0f42 0x8c0438285001a 0x171c0b2802e803b 0x1d401d844b1256)) (q (w 0x1bfc0b782cc805f 0x11bc03a802f08da 0x159c08e80e701de 0x4c33084ef0b82) (w 0xa2c3118501053e 0x36c1fc8087001a 0x7435b80230c7a 0x11044398700805f)))) (q (q (q (w 0x341fc80db005e 0x7431e86b70026 0x7600e80510046 0x120a011c0990d75) (w 0xbe220860900da 0x94023c3950c0d 0x342238379005e 0x3344398176805f)) (q (w 0x215c31a80130bf6 0x740968139000a 0x1d619d800880db 0x4e431d82750c05) (w 0x1b4096849909c6 0x1435b406d803a 0xaa00ec01d00da 0x53c166819303a6))) (q (q (w 0x1b9c01480ec8057 0x1ca036c533108e 0x121428440878626 0x2661de873f0b26) (w 0x1ca00ec4e50039 0x1ce28385050782 0x27e37f818f00a1 0xfa429684a31079)) (q (w 0xa7c009853b065a 0x138403e40a7803a 0x138c14f8013014e 0x1cfc3fa8506814f) (w 0xe3400e40a98b72 0x4c25a8072815b 0xa8427785b90e7e 0x2a2039c2b7054a)))))) (q (q (q (q (q (w 0x5e444f83530202 0x1cc054c63b07de 0x14ec271829f09de 0x102039c01d0026) (w 0x14166802b02e6 0x2fc2b5855f056e 0x156405486c90d6a 0xa7c27785c10ace)) (q (w 0x1cc00680130a76 0x7427180a7015a 0x89c22a815e8057 0xd6429d84a30e8e) (w 0xae272802a8083 0x120c26984fb00e9 0x19841f4805d0a56 0x4c24e853b001a))) (q (q (w 0x104197405d8872 0x34330844100ba 0xfa440d40418026 0x105c0a8405d8a76) (w 0xe8c00a81450de2 0x106c02183e500d2 0x41a00ac1b90a76 0x5341e78063012a)) (q (w 0x48c0028031060e 0x13b42ac80150256 0xfbc31d8043001a 0x6e402e853b0836) (w 0x7427180410056 0x563308013053e 0x18ec1f787550789 0x170400a84990546)))) (q (q (q (w 0xac0dc805d09de 0x74271853b0082 0x560098661053e 0x4e4099812d011d) (w 0xda00ec013011a 0x28c1ab806b0096 0x3341e580770242 0x1240b385df0c6a)) (q (w 0x187435b813b025a 0x741428289000a 0x13bc2e0857f0576 0x138c00a80130cc2) (w 0xaac31a402b89ca 0x85c35c403188b2 0x2940508170806f 0xee40138037059a))) (q (q (w 0x191424688c90a2e 0x2fc00984f50a66 0x1d742ac856709c6 0x9f40a0827b0b72) (w 0x13bc2e0857f0576 0x1b12013c015001a 0x9c198403790aa 0x4e40968031006e)) (q (w 0x82013c0130cc2 0xdc1fc885702b6 0x1984046812d004e 0x20a013c02b0026) (w 0x11f41eb8113062a 0x2ac03d804d0352 0x1242ef80310c6a 0x1adc09d812d02ce))))) (q (q (q (q (w 0xa1414480050c3a 0x13bc2e0857f0576 0x9c28080130cc2 0x3f2013c02b002a) (w 0x9a015c8170076 0x26c0aa402789ca 0x14142801c8063 0x18ec15d86b50562)) (q (w 0x7627286ef025a 0x9c27785c10afe 0xc6a013c4e3002a 0x14cc09686610472) (w 0x4e419c801d0026 0xa1c140808d000a 0x13bc2e0857f0576 0x6e427180150026))) (q (q (w 0x9e1c6801d804e 0x13d41d184d50c05 0x138c013822b0932 0x9e00e80130a76) (w 0x2201bc28505dd 0x14ec24e852b09f6 0x5f40bd403b87d2 0x246c3be822c8087)) (q (w 0xe4426b84fd039a 0x12a402b85270772 0xec02180090692 0x1413d8819113e) (w 0x16e42bf873f0576 0x4c29d84ed0b82 0x13bc1f48501001a 0x5400e8027006e)))) (q (q (q (w 0x5401380370036 0xa141ec401d89ca 0x4b404b402786de 0x11043808015004e) (w 0x8c005800d003a 0x742208013088e 0x63c0404037801a 0x4e4017403b8026)) (q (w 0xdc01d8093004e 0x11042238023002a 0xbe009800d003a 0x1104380812d0c81) (w 0x1c5201bc00d003a 0x4c330818f0122 0xee00684470872 0x10e0128139008d))) (q (q (w 0xdc049803b004e 0x4c011802f0562 0x742238441002a 0xbe41154027801a) (w 0x1bbc378814b06de 0x15ec3bf84e3043e 0x5400980530576 0x56006801d088e)) (q (w 0x5424c802506ed 0x7422380270586 0xac35c4015801a 0x562728014804f) (w 0x34220838d065d 0x10ea015c015003a 0x128c19b8027007e 0x111c21c86610056))))))) (q (q (q (q (q (q (w 0x104009853b001a 0x562728015003a 0x14cc0ad884f0041 0x5dc330808d107a) (w 0x9fc043401d8026 0x1cfc1de813d0b26 0x7b420a84b508de 0x7427785b903e2)) (q (w 0x7600680150026 0x12d4362813303a1 0x4c046800b082a 0xae404c4021803a) (w 0xef413f81a70b5a 0x2c35b40278e7e 0x16e400e8021004e 0x340f681f109de))) (q (q (w 0x2fc00a8013096a 0x187200ec41509c6 0x1892010c6c50236 0x196a013c71502b6) (w 0x84013802b8572 0x540098661119a 0x3427785c10ab2 0x24292808a8043)) (q (w 0x1b41b180290136 0x4e419c85330dce 0x4c330808d0042 0x62010c01d0826) (w 0x6627785b906de 0x1adc00581c70dfd 0x13bc2dc80210032 0x76161801d001a)))) (q (q (q (w 0x5a2010c5331239 0x1c7c161800b072a 0x7d42f4835d0042 0x110424187010d76) (w 0x4c006801d0872 0x2e272801503d6 0x76005818f0025 0x1264010c0910455)) (q (w 0x4c330844b003a 0x21ec004401d8016 0x7ac29986e704be 0x9e00984a3002a) (w 0x2c013802b0e29 0x13bc2e08559002a 0x1984018801d001a 0x76009800b0946))) (q (q (w 0x4cc05b832b00c9 0x1f411585e50f2a 0x19840fa801d0932 0x109c00a81eb001a) (w 0x138c009800b0946 0x762728013011a 0x16e41b780190035 0x66272801d09de)) (q (w 0x129a00dc4150125 0x1bfc0e3885301a6 0x13bc2dc801d0036 0x64377800b0026) (w 0x6421f800d09c6 0x4c01d80228033 0x6e0068447084e 0x198400d80210d69))))) (q (q (q (q (w 0xc27284390026 0x10a00dc0190016 0x109c00980230f46 0x640c684470016) (w 0x6c1de800d002a 0x861de87a2803b 0x2c01080250931 0x3400a8019031a)) (q (w 0x111c1bb801d0036 0x139400e800d0032 0x2c00c8447013e 0xe34005c013001a) (w 0x540f582270586 0x28a005c0130016 0x16c36e40158196 0x66271800b0dbe))) (q (q (w 0x2400781d70a2d 0x185c3d888d104c2 0xcdc251853b07da 0x81420184cc8013) (w 0x13e2007c4a30836 0x178c1af800f07d2 0x16e439f853b0256 0x1bb425e863909de)) (q (w 0x6435980070012 0x1400586610026 0x1e272800b0d66 0x111c370818f09f1) (w 0x1c22086e30026 0xe24003c00b001a 0xd5c03880848013 0x4e41ca86108017)))) (q (q (q (w 0x52435b400d8726 0xe4c1c68708801f 0x4e4308400d801a 0x6633081b68027) (w 0x243200dc6610b8d 0x1984064401d8cc2 0x4633080108043 0x8e37185550e3d)) (q (w 0x9603384950649 0x472013c00d10b9 0xa605c80c1055a 0x1b943f181c10035) (w 0x1fc342877100de 0x4fc027805f068e 0x2242f6803f01fe 0x13ac36182b1026a))) (q (q (w 0xf0c31683ef0772 0x3437d80030ac6 0x1e4c001402b8e12 0x10940788968805f) (w 0x197403082ed0042 0xc622785ed02b2 0x201c16a89250211 0x47427d80f512d2)) (q (w 0xc423384c10d0a 0x113c495802f08fe 0xf0c31683b90e26 0xf405a82b10ac6) (w 0x1b0c00181350bda 0xbe00686fb09d6 0x12ec1bd832907c5 0x201c17d81eb05ba)))))) (q (q (q (q (q (w 0x16bc25080d5058e 0x7401083750b3a 0xb42ab80bd0036 0x1204059865d00c2) (w 0x17b41ad802f0d8e 0xac27586c3026a 0x27439687250dae 0xfbc08783bb0782)) (q (w 0xc2b183c30c5a 0x76384800d0df6 0x5c03c81b105f9 0x40c068826d100e) (w 0x11b412481df0066 0x1c9436b892709ae 0xac4090802901de 0x5e05c80c10d86))) (q (q (w 0x9b434282d50049 0x24ac38b88c70032 0x8200cc44f0822 0x15409a85ed00c2) (w 0x5c00c87130d8e 0x1b0c07780f3007e 0x2e40608029032a 0x1c2439683ef003a)) (q (w 0xee41dd83c10026 0x18442b183c30c5a 0x1bec11286eb0006 0x5e200bc01f001a) (w 0x217429d82b1113e 0x5c006801f07de 0x4e0098709110a 0x4600980110ec1)))) (q (q (q (w 0xe200bc39f0025 0x18c1a88327059e 0x2542f68059002a 0x1b1c2a5813b0e26) (w 0x4b432482b1006a 0xc1de81330c5a 0x4c39680170dd6 0x66013800d0df6)) (q (w 0x1bec00c8011004d 0xc643894011801a 0x55c3d1814b029e 0x2c2c882050036) (w 0x4ec2f68059002a 0xac406580e9068a 0xba400c80270026 0x18b41de854b012a))) (q (q (w 0x1bac00180110516 0x15bc00686fb002e 0x1c241d180128017 0x139c3c5400b8016) (w 0x4e3c586028023 0x2a00ac3a10015 0x139c0224017873a 0xe1c00186ed0002)) (q (w 0xe00b800d0016 0x140427380230e01 0x5c0b5800b0002 0xdc2001c00d0006) (w 0x4c00584e70002 0xe00a8003001a 0x2419f400b89c6 0x4e0048602801b))))) (q (q (q (w 0x2437740158006 0xc1cc80068013 0x2c09c80030012 0x1c1cf800b002a) (w 0x1c37540038006 0xe00180048017 0x1bea002c0090e11 0x2a004c611072a)) (q (w 0x4c30840158706 0x1d2c00a84e3073e 0x1c22009c1390af2 0x3200ac013073a) (w 0xe6400a800d8026 0x4c0078708802b 0x2c1d08003001a 0x4e4002400b802a))) (q (q (w 0x2e1b6800a800b 0x1400580070011 0x2c00386c309d6 0x2172002c38d0006) (w 0xe4c002c0050006 0x42004c321000f 0x9ba005c00509da 0x2c028800709ce)) (q (w 0xc35d4007800e 0x140008009000e 0x41d080048003 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h100 h108 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R u16 Z2444 16),Z3929⟩,⟨Z402,(R u32 Z1511 32),Z2764,Z4017⟩,⟨Z715,(R u101 Z1890 101),Z3158,Z4134⟩,⟨Z979,Z2211,Z3620,Z979⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2591 u122 122),Z3951⟩,⟨Z479,(R u32 Z1556 32),Z2806,Z4041⟩,⟨(R Z775 u80 80),(R u101 Z1940 101),(R u127 Z3247 127),Z4154⟩,⟨Z1039,(R u108 (R u100 Z2266 100) 108),Z3756,Z1039⟩⟩,⟨⟨Z149,Z1378,Z2656,Z3974⟩,⟨Z522,(R u101 (R u65 Z1698 65) 101),Z2887,Z4061⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2033 u36 36),Z3304,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),Z2346,Z3864,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,Z1436,(R u100 Z2685 100),Z3997⟩,⟨Z565,(R u100 Z1798 100),(R u59 (R u57 Z3001 57) 59),Z4116⟩,⟨Z926,(R u121 Z2093 121),Z3505,Z926⟩,⟨(R u85 Z1168 85),Z2389,Z3905,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1229 u96 96),(R u108 Z2473 108),Z3933⟩,⟨(R u65 Z434 65),(R u32 Z1516 32),Z2791,Z4024⟩,⟨(R Z720 u80 80),(R u101 Z1898 101),(R (R Z3184 u58 58) u64 64),Z4138⟩,⟨Z985,(R u108 (R u100 Z2251 100) 108),Z3663,Z985⟩⟩,⟨⟨Z87,Z1325,Z2630,Z3956⟩,⟨Z496,(R u127 Z1592 127),(R u127 Z2840 127),Z4045⟩,⟨(R u16 Z784 16),(R u37 Z1960 37),(R u127 (R Z3259 u123 123) 127),Z4158⟩,⟨(R u85 Z1060 85),(R u108 Z2272 108),Z3780,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1390 u123 123),Z2665,Z3978⟩,⟨Z543,Z1732,Z2907,Z4083⟩,⟨(R u85 (R u65 Z875 65) 85),Z2045,Z3321,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1110 85),Z2365,Z3874,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1446 u96 96),(R u100 Z2689 100),Z4001⟩,⟨(R u108 Z607 108),Z1811,(R u59 (R u57 Z3014 57) 59),Z4120⟩,⟨Z930,(R u121 Z2109 121),Z3517,Z930⟩,⟨Z1180,(R u127 Z2414 127),Z3911,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1265 121),(R u121 Z2516 121),Z3937⟩,⟨(R u65 Z449 65),Z1536,Z2796,Z4028⟩,⟨Z761,(R u37 Z1907 37),(R Z3206 u122 122),Z4143⟩,⟨(R Z1013 u28 28),(R u108 Z2256 108),Z3707,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1338 u122 122),(R Z2642 u123 123),Z3962⟩,⟨Z502,(R u127 Z1598 127),(R u127 Z2852 127),Z4052⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1995 101),(R u127 Z3291 127),Z4165⟩,⟨(R u85 Z1068 85),(R u101 Z2317 101),Z3829,(R u85 Z1068 85)⟩⟩,⟨⟨Z181,Z1422,Z2677,Z3983⟩,⟨Z547,(R u100 Z1751 100),Z2911,Z4088⟩,⟨Z901,(R u100 Z2050 100),Z3328,Z901⟩,⟨(R u21 Z1130 21),Z2371,Z3879,(R u21 Z1130 21)⟩⟩,⟨⟨Z335,(R u85 Z1482 85),(R u100 Z2693 100),Z4006⟩,⟨Z647,(R u108 (R u100 Z1849 100) 108),(R u108 Z3097 108),Z4125⟩,⟨Z943,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3564,Z943⟩,⟨(R u32 Z1193 32),(R u127 Z2420 127),Z3919,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1277 121),(R (R Z2562 u49 49) u58 58),Z3943⟩,⟨Z471,Z1546,Z2801,Z4036⟩,⟨(R Z771 u80 80),(R u101 Z1936 101),(R u127 Z3239 127),Z4149⟩,⟨Z1022,(R u108 (R u100 Z2260 100) 108),Z3715,Z1022⟩⟩,⟨⟨(R u65 Z129 65),Z1368,Z2647,Z3970⟩,⟨Z512,(R u32 (R u16 Z1620 16) 32),(R Z2881 u64 64),Z4057⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z2000 101),(R u127 Z3296 127),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1076,Z2329,Z3859,Z1076⟩⟩,⟨⟨(R u100 Z185 100),Z1429,(R u100 Z2681 100),Z3990⟩,⟨Z555,Z1757,(R u121 Z2942 121),Z4098⟩,⟨Z922,(R u100 Z2054 100),Z3339,Z922⟩,⟨(R u85 Z1158 85),Z2377,Z3897,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1496,(R u101 (R u85 Z2742 85) 101),Z4011⟩,⟨(R Z670 u69 69),(R u108 (R u100 Z1855 100) 108),(R u121 Z3138 121),Z4129⟩,⟨Z969,Z2170,Z3570,Z969⟩,⟨(R u32 Z1202 32),(R u127 Z2427 127),Z3923,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,(R u16 Z2450 16),Z3930⟩,⟨(R Z403 u80 80),(R u32 Z1512 32),Z2770,Z4018⟩,⟨Z717,(R u101 Z1891 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4135⟩,⟨Z980,Z2214,Z3632,Z980⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2592 u122 122),Z3952⟩,⟨Z486,(R u32 Z1559 32),(R u127 Z2837 127),Z4042⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 Z1941 101),(R u127 Z3252 127),Z4155⟩,⟨Z1040,(R u108 (R u100 Z2267 100) 108),Z3763,Z1040⟩⟩,⟨⟨Z173,Z1381,Z2658,Z3975⟩,⟨Z539,(R u101 (R u65 Z1703 65) 101),Z2892,Z4062⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2042 100),Z3307,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1107 85),Z2348,Z3866,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,Z1440,Z2686,Z3998⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1799 100),(R u59 (R u57 Z3002 57) 59),Z4117⟩,⟨Z927,(R u121 Z2100 121),Z3509,Z927⟩,⟨(R u85 Z1169 85),(R Z2406 u63 63),Z3907,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1230 u96 96),Z2475,Z3934⟩,⟨(R u65 Z441 65),Z1519,Z2793,Z4025⟩,⟨(R Z721 u80 80),(R u101 (R Z1904 u69 69) 101),Z3198,Z4139⟩,⟨Z989,(R u108 Z2252 108),Z3668,Z989⟩⟩,⟨⟨(R u1 Z91 1),Z1331,Z2636,Z3957⟩,⟨Z497,(R u127 Z1595 127),(R u127 Z2841 127),Z4046⟩,⟨(R u32 (R u16 Z785 16) 32),(R u37 Z1961 37),(R u127 (R Z3260 u123 123) 127),Z4159⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3783,(R u85 Z1062 85)⟩⟩,⟨⟨Z178,(R Z1391 u123 123),Z2674,Z3979⟩,⟨Z544,(R Z1734 u36 36),Z2908,Z4084⟩,⟨Z883,Z2046,Z3322,Z883⟩,⟨(R u85 Z1111 85),Z2367,Z3875,(R u85 Z1111 85)⟩⟩,⟨⟨Z331,Z1447,(R u100 Z2690 100),Z4002⟩,⟨(R u108 Z611 108),Z1817,(R u59 (R u57 Z3015 57) 59),Z4121⟩,⟨Z932,Z2112,Z3521,Z932⟩,⟨Z1182,(R u127 Z2416 127),Z3913,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1268 121),Z2537,Z3938⟩,⟨(R u65 Z450 65),Z1543,Z2797,Z4031⟩,⟨Z764,(R u37 Z1911 37),(R Z3207 u122 122),Z4145⟩,⟨(R Z1015 u28 28),(R u108 (R u100 Z2257 100) 108),Z3708,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u122 122),(R Z2644 u123 123),Z3964⟩,⟨Z504,(R u127 Z1599 127),Z2855,Z4054⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1996 101),(R u127 Z3292 127),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u85 Z1069 85),(R u101 Z2320 101),Z3830,(R u85 Z1069 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1423,Z2678,Z3984⟩,⟨Z548,(R u100 Z1752 100),(R u121 Z2939 121),Z4090⟩,⟨Z903,Z2051,Z3331,Z903⟩,⟨(R u21 Z1140 21),Z2374,Z3881,(R u21 Z1140 21)⟩⟩,⟨⟨Z336,(R u85 Z1487 85),(R u37 (R u21 Z2710 21) 37),Z4008⟩,⟨Z648,(R u108 (R u100 Z1852 100) 108),(R (R Z3100 u122 122) u123 123),Z4126⟩,⟨Z946,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3566,Z946⟩,⟨(R u32 Z1197 32),Z2421,Z3920,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1282,(R (R Z2563 u49 49) u58 58),Z3944⟩,⟨Z472,(R Z1548 u96 96),Z2802,Z4037⟩,⟨(R Z772 u80 80),(R u101 Z1937 101),(R u127 Z3241 127),Z4150⟩,⟨Z1036,(R u108 Z2261 108),Z3716,Z1036⟩⟩,⟨⟨(R u65 Z130 65),Z1372,Z2648,Z3971⟩,⟨Z516,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2883 u64 64),Z4058⟩,⟨(R u32 (R u16 Z797 16) 32),Z2009,(R u127 Z3298 127),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u85 Z1103 85),Z2335,Z3860,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1430,Z2682,Z3992⟩,⟨Z557,Z1758,(R u121 Z2943 121),Z4100⟩,⟨Z923,(R u100 Z2055 100),Z3341,Z923⟩,⟨(R u85 Z1159 85),Z2382,Z3899,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1500,(R u101 (R u85 Z2745 85) 101),Z4012⟩,⟨Z671,(R u100 Z1867 100),(R u127 (R u121 Z3143 121) 127),Z4130⟩,⟨Z970,(R (R Z2192 u41 41) u44 44),Z3615,Z970⟩,⟨Z1214,(R u127 Z2428 127),Z3924,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1224,(R u108 Z2462 108),Z3931⟩,⟨(R Z404 u80 80),(R u32 Z1513 32),Z2776,Z4021⟩,⟨(R Z718 u80 80),(R u101 Z1894 101),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4136⟩,⟨Z982,(R Z2222 u123 123),Z3639,Z982⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1313 u25 25) u58 58),(R Z2593 u122 122),Z3953⟩,⟨Z488,(R u32 Z1561 32),Z2838,Z4043⟩,⟨(R u16 Z781 16),Z1957,(R u127 Z3257 127),Z4156⟩,⟨Z1041,(R u108 Z2268 108),Z3776,Z1041⟩⟩,⟨⟨(R u100 Z174 100),Z1384,Z2660,Z3976⟩,⟨Z541,(R u101 (R u65 Z1704 65) 101),Z2903,Z4063⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2043 100),(R Z3316 u96 96),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1108 85),Z2358,Z3868,(R u85 Z1108 85)⟩⟩,⟨⟨Z291,(R Z1441 u96 96),(R u100 Z2687 100),Z3999⟩,⟨Z593,(R u100 Z1801 100),(R u59 (R u57 Z3003 57) 59),Z4118⟩,⟨Z928,(R u121 Z2102 121),Z3512,Z928⟩,⟨(R u85 Z1170 85),(R u127 Z2411 127),Z3908,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1233 u96 96),(R u108 Z2478 108),Z3935⟩,⟨(R u65 Z443 65),Z1532,Z2794,Z4026⟩,⟨(R Z723 u80 80),Z1905,Z3204,Z4141⟩,⟨Z1002,(R u108 (R u100 Z2254 100) 108),Z3670,Z1002⟩⟩,⟨⟨(R u65 Z116 65),(R Z1336 u122 122),Z2639,Z3958⟩,⟨Z499,Z1596,(R u127 Z2849 127),Z4047⟩,⟨(R u32 (R u16 Z787 16) 32),(R u37 Z1972 37),(R u127 (R Z3262 u123 123) 127),Z4162⟩,⟨(R u85 Z1064 85),(R u101 Z2307 101),Z3810,(R u85 Z1064 85)⟩⟩,⟨⟨Z179,(R Z1392 u123 123),Z2675,Z3981⟩,⟨Z545,(R Z1735 u36 36),Z2909,Z4085⟩,⟨Z894,(R u100 Z2048 100),Z3325,Z894⟩,⟨(R u85 Z1112 85),Z2369,Z3876,(R u85 Z1112 85)⟩⟩,⟨⟨Z333,(R u85 Z1475 85),Z2691,Z4003⟩,⟨(R Z612 u80 80),(R u108 (R u100 Z1846 100) 108),Z3052,Z4122⟩,⟨Z934,Z2117,Z3524,Z934⟩,⟨(R u32 Z1187 32),Z2417,Z3915,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1271 121),Z2541,Z3940⟩,⟨Z459,Z1544,Z2798,Z4032⟩,⟨Z768,(R u101 Z1933 101),(R Z3209 u122 122),Z4146⟩,⟨Z1017,(R u108 (R u100 Z2258 100) 108),Z3710,Z1017⟩⟩,⟨⟨(R u65 Z127 65),(R Z1340 u122 122),(R Z2645 u123 123),Z3965⟩,⟨Z507,(R Z1600 u96 96),Z2859,Z4055⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1997 101),(R u127 Z3293 127),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u85 Z1073 85),(R u101 Z2322 101),Z3854,(R u85 Z1073 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1424,(R u100 Z2679 100),Z3985⟩,⟨Z550,(R u100 Z1754 100),(R u121 Z2940 121),Z4096⟩,⟨Z920,Z2052,Z3333,Z920⟩,⟨(R u85 Z1156 85),Z2375,Z3895,(R u85 Z1156 85)⟩⟩,⟨⟨Z344,(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z4009⟩,⟨Z651,(R u108 (R u100 Z1853 100) 108),(R u127 (R u121 Z3132 121) 127),Z4127⟩,⟨Z962,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3568,Z962⟩,⟨(R u32 Z1199 32),(R u127 Z2424 127),Z3921,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R Z2588 u122 122),Z3945⟩,⟨Z475,(R Z1550 u96 96),Z2803,Z4039⟩,⟨(R Z773 u80 80),(R u101 Z1938 101),(R u127 Z3245 127),Z4151⟩,⟨Z1037,(R u108 (R u100 Z2263 100) 108),Z3718,Z1037⟩⟩,⟨⟨Z139,Z1373,Z2651,Z3972⟩,⟨Z519,(R u37 (R u1 Z1666 1) 37),(R Z2884 u64 64),Z4059⟩,⟨Z830,Z2011,Z3301,Z830⟩,⟨(R u85 Z1104 85),Z2341,Z3861,(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1434,(R u100 Z2683 100),Z3995⟩,⟨Z558,Z1765,(R u121 Z2944 121),Z4114⟩,⟨Z924,(R u100 Z2056 100),Z3437,Z924⟩,⟨(R u85 Z1166 85),Z2383,Z3901,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z400 u80 80),(R u32 Z1501 32),(R u101 (R u85 Z2746 85) 101),Z4013⟩,⟨Z705,(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3144 121) 127),Z4131⟩,⟨Z971,(R u108 Z2198 108),Z3616,Z971⟩,⟨Z1215,Z2430,Z3926,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1227,(R u108 Z2466 108),Z3932⟩,⟨(R Z405 u80 80),(R u32 Z1515 32),Z2790,Z4023⟩,⟨(R Z719 u80 80),(R u101 Z1895 101),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4137⟩,⟨Z983,(R u108 Z2250 108),Z3661,Z983⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1314 u28 28) u58 58),Z2594,Z3954⟩,⟨Z491,Z1591,Z2839,Z4044⟩,⟨(R u32 (R u16 Z783 16) 32),Z1958,(R u127 (R Z3258 u123 123) 127),Z4157⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 (R u100 Z2269 100) 108),Z3778,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z175,(R Z1389 u123 123),Z2662,Z3977⟩,⟨Z542,Z1712,Z2906,Z4082⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2044 100),Z3318,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1109 85),Z2359,Z3873,(R u85 Z1109 85)⟩⟩,⟨⟨Z293,(R Z1445 u96 96),Z2688,Z4000⟩,⟨(R u108 Z595 108),Z1808,(R u59 (R u57 Z3013 57) 59),Z4119⟩,⟨Z929,(R u121 Z2106 121),Z3515,Z929⟩,⟨(R u85 Z1171 85),Z2412,Z3909,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1234 u96 96),(R Z2485 u80 80),Z3936⟩,⟨(R u65 Z447 65),Z1533,Z2795,Z4027⟩,⟨Z724,(R u37 Z1906 37),(R Z3205 u122 122),Z4142⟩,⟨(R Z1011 u28 28),(R u108 Z2255 108),Z3690,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1337 u122 122),(R Z2641 u123 123),Z3959⟩,⟨Z501,(R u127 Z1597 127),(R u127 Z2850 127),Z4048⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 Z1985 101),(R u127 (R Z3263 u123 123) 127),Z4163⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3827,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1393 u123 123),(R u100 Z2676 100),Z3982⟩,⟨Z546,(R u100 Z1750 100),Z2910,Z4086⟩,⟨Z898,(R u100 Z2049 100),Z3327,Z898⟩,⟨Z1128,Z2370,Z3878,Z1128⟩⟩,⟨⟨Z334,(R u85 Z1481 85),(R u100 Z2692 100),Z4004⟩,⟨Z645,(R u100 Z1848 100),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4124⟩,⟨Z936,Z2135,Z3563,Z936⟩,⟨(R u32 Z1191 32),(R u127 Z2418 127),Z3918,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1274 121),Z2553,Z3941⟩,⟨Z469,Z1545,Z2799,Z4034⟩,⟨Z770,(R u101 Z1934 101),(R Z3210 u122 122),Z4148⟩,⟨Z1020,(R u108 Z2259 108),Z3713,Z1020⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R Z2646 u123 123),Z3968⟩,⟨Z509,(R u32 (R u16 Z1609 16) 32),(R Z2880 u64 64),Z4056⟩,⟨(R u16 Z795 16),(R u101 Z1998 101),(R u127 Z3295 127),(R u16 Z795 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2325,Z3858,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z184,Z1428,Z2680,Z3986⟩,⟨Z554,Z1755,(R u121 Z2941 121),Z4097⟩,⟨Z921,Z2053,Z3337,Z921⟩,⟨(R u85 Z1157 85),Z2376,Z3896,(R u85 Z1157 85)⟩⟩,⟨⟨Z346,(R u85 Z1493 85),(R u101 (R u85 Z2736 85) 101),Z4010⟩,⟨Z654,(R u100 Z1854 100),(R u121 Z3137 121),Z4128⟩,⟨Z967,Z2152,Z3569,Z967⟩,⟨(R u32 Z1200 32),(R u127 Z2425 127),Z3922,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2589 u122 122),Z3950⟩,⟨Z478,Z1553,Z2804,Z4040⟩,⟨(R Z774 u80 80),(R u101 Z1939 101),(R u127 Z3246 127),Z4152⟩,⟨Z1038,(R u108 (R u100 Z2264 100) 108),Z3752,Z1038⟩⟩,⟨⟨Z141,Z1375,Z2652,Z3973⟩,⟨Z521,(R u101 (R u65 Z1692 65) 101),(R Z2885 u64 64),Z4060⟩,⟨(R u21 (R u1 Z836 1) 21),Z2019,Z3302,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1105 85),Z2342,Z3862,(R u85 Z1105 85)⟩⟩,⟨⟨Z284,Z1435,Z2684,Z3996⟩,⟨Z560,(R u100 Z1797 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4115⟩,⟨Z925,Z2057,Z3501,Z925⟩,⟨(R u85 Z1167 85),Z2387,Z3902,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z401 u80 80),(R u32 Z1504 32),Z2753,Z4014⟩,⟨Z706,(R u101 Z1889 101),(R u121 Z3150 121),Z4133⟩,⟨Z972,(R u108 Z2201 108),Z3619,Z972⟩,⟨Z1218,Z2435,Z3927,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
