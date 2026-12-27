import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 155653) (lf 10920940888539839889416) (lf 69825498701855) (lf 86871082516496)) (node (lf 6198790635083801870468) (lf 12349390998) (lf 66528037642281) (lf 1597603)) (node (lf 10256777031044682629126) (lf 8486430125394151096454) (lf 843863) (lf 123158724870216)) (node (lf 105014032031887) (lf 123709085573265) (lf 3522881) (lf 105014032031887))) (node (node (lf 11074084997) (lf 1532079) (lf 1585320401457348688) (lf 98966247473176)) (node (lf 114908697043081) (lf 103915996946589) (lf 132506789159081) (lf 1032227)) (node (lf 14429642887) (lf 1044949476249731208) (lf 3162371) (lf 125358687682646)) (node (lf 2214830097) (lf 186923151433796) (lf 3375445) (lf 2214830097))) (node (node (lf 11208351879) (lf 11745419407) (lf 1876069) (lf 92369446043676)) (node (lf 46732801122323) (lf 1597507) (lf 69826572574823) (lf 13087703092)) (node (lf 102815008792731) (lf 14832738501) (lf 3277079) (lf 131956697071716)) (node (lf 123705863905425) (lf 14967087323) (lf 3391845) (lf 123705863905425))) (node (node (lf 79791760605864921497911300) (lf 97318390276241) (lf 130857387475110) (lf 13087522846)) (node (lf 86321931657349) (lf 8412670172896167502018) (lf 9445818464107210014896) (lf 14362894422)) (node (lf 121508719730837) (lf 16040845519) (lf 3522857) (lf 121508719730837)) (node (lf 8412490009117514285188) (lf 105180088500219139439820828) (lf 3539321) (lf 8412490009117514285188)))) (node (node (node (lf 1335429) (lf 101716168335497) (lf 105785658223678075989245982) (lf 116557896908816)) (node (lf 7379454317793767399556) (lf 12416622745) (lf 136904835916005) (lf 14228414548)) (node (lf 87421443301511) (lf 57729259970569) (lf 140754200363192) (lf 136352864600136)) (node (lf 8191210140627843104918) (lf 114912724066449) (lf 3424585) (lf 8191210140627843104918))) (node (node (lf 13221666949) (lf 11879686309) (lf 1585320401323032608) (lf 116558433779736)) (node (lf 7674638247921714299016) (lf 8523341883) (lf 1941739) (lf 13087604776)) (node (lf 1261025489527685140) (lf 1794253) (lf 3252619) (lf 131955757547606)) (node (lf 53328528744465) (lf 1531274456545656852) (lf 3490133) (lf 53328528744465))) (node (node (lf 13356032135) (lf 1450033) (lf 1603340847951945796) (lf 109961632350236)) (node (lf 46730922074117) (lf 1630403) (lf 132507192058063) (lf 123157382692916)) (node (lf 102815008776339) (lf 5436465223) (lf 3424537) (lf 131956831289446)) (node (lf 1351843) (lf 53332555817045) (lf 3539301) (lf 1351843))) (node (node (lf 92919001325703) (lf 797232803100295312) (lf 57731273498697) (lf 123155906297886)) (node (lf 117108257235077) (lf 1630279) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 8117414157133615939732) (lf 53331750412361) (lf 3326251) (lf 8117414157133615939732)) (node (lf 10847144907794593103878) (lf 123709890928845) (lf 3391869) (lf 10847144907794593103878)))) (node (node (node (lf 1597575) (lf 8560118005452542083208) (lf 123710025162911) (lf 126453501706256)) (node (lf 112710479126669) (lf 16711622809) (lf 132506789404841) (lf 15301640227)) (node (lf 118207768879239) (lf 12101532526851584983048) (lf 25502253148) (lf 125358553464916)) (node (lf 18144022470681) (lf 132506252353737) (lf 3162443) (lf 18144022470681))) (node (node (lf 1543626759) (lf 15906218149) (lf 141302345490593) (lf 126454038577176)) (node (lf 1812111379) (lf 12819325087) (lf 7315693645) (lf 123156577386536)) (node (lf 101715094446217) (lf 1053962173398220994) (lf 3350935) (lf 126458870415456)) (node (lf 88521357631633) (lf 1540282755446259734) (lf 3211615) (lf 88521357631633))) (node (node (lf 40133852209159) (lf 7583703085) (lf 1892455) (lf 125354795368476)) (node (lf 83418980732527781374738436) (lf 55531042054213) (lf 1974385) (lf 131953475846196)) (node (lf 1286173) (lf 7449731087) (lf 3359007) (lf 16643981419)) (node (lf 55528894308389) (lf 53332555767885) (lf 3441009) (lf 55528894308389))) (node (node (lf 110510650499205) (lf 20669964308) (lf 66527500754985) (lf 15771877406)) (node (lf 117110136283269) (lf 127007486189767) (lf 1876181) (lf 16107044931)) (node (lf 1302559) (lf 62128917192777) (lf 3473717) (lf 1302559)) (node (lf 127004935774343) (lf 1008927827197329612) (lf 3506557) (lf 127004935774343)))) (node (node (node (lf 4630585349) (lf 1433773) (lf 1008928926708908190) (lf 85772107743256)) (node (lf 96217938927759) (lf 12685107355) (lf 132506789388489) (lf 16107044899)) (node (lf 14429642899) (lf 1044949476249747652) (lf 141303956250849) (lf 131955623329876)) (node (lf 2214846481) (lf 8855446076609906966728) (lf 3342667) (lf 2214846481))) (node (node (lf 9597689991) (lf 7449468967) (lf 1153045214564941984) (lf 136349643374616)) (node (lf 1220629) (lf 21475344416) (lf 132507057627309) (lf 131952670539816)) (node (lf 828746454143238280) (lf 7315628109) (lf 3547567) (lf 136354475212896)) (node (lf 123705863954577) (lf 14430027926) (lf 3440993) (lf 123705863954577))) (node (node (lf 22541666230281) (lf 7583703057) (lf 130857454854342) (lf 10470015004)) (node (lf 117108257235091) (lf 112713432342661) (lf 141303419363537) (lf 13423370312)) (node (lf 86322065875085) (lf 14027448463) (lf 3408169) (lf 136355548954736)) (node (lf 99517145063557) (lf 6510321693) (lf 3408249) (lf 99517145063557))) (node (node (lf 92919001391241) (lf 846777897163456660) (lf 66527500738633) (lf 11275624488)) (node (lf 1237015) (lf 127008023109831) (lf 991335) (lf 1032259)) (node (lf 105014166282395) (lf 101553901350691461298487312) (lf 3408193) (lf 105014166282395)) (node (lf 1384489) (lf 69825498701911) (lf 3408255) (lf 1384489))))) (node (node (node (node (lf 9518817198302440767492) (lf 10920940892388331929608) (lf 69825364451359) (lf 92368640737296)) (node (lf 7379454313395251101828) (lf 104465954029718) (lf 62129453998121) (lf 13422362659)) (node (lf 87421443301523) (lf 8486466157489704943750) (lf 2039929) (lf 125357748158536)) (node (lf 122608365592719) (lf 132505178595473) (lf 3547567) (lf 122608365592719))) (node (node (lf 13221568645) (lf 1925295) (lf 1585320401457348640) (lf 10201096216)) (node (lf 97317584773257) (lf 103916332548268) (lf 136904835670185) (lf 1335422)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 3187075) (lf 126458199326806)) (node (lf 53328528777233) (lf 186923151433748) (lf 3391829) (lf 53328528777233))) (node (node (lf 13355835527) (lf 16040452263) (lf 59930430971973) (lf 98966515908636)) (node (lf 29139004497941) (lf 565315) (lf 69826572574767) (lf 109963242962996)) (node (lf 120407194837147) (lf 13758931085) (lf 3293463) (lf 136354743648356)) (node (lf 725166411895472272) (lf 14967070875) (lf 3424613) (lf 725166411895472272))) (node (node (lf 84122371432583) (lf 132503030833321) (lf 1908841) (lf 109961766567966)) (node (lf 99516339658901) (lf 8412634141899923931268) (lf 8892402629997261095088) (lf 15033172035)) (node (lf 121508719730829) (lf 16040714383) (lf 3162411) (lf 121508719730829)) (node (lf 8412526037914533249156) (lf 123709890978005) (lf 3187075) (lf 8412526037914533249156)))) (node (node (node (lf 1597573) (lf 101716168319113) (lf 123710025195735) (lf 117657408552976)) (node (lf 86321394720901) (lf 16711622837) (lf 128108608659657) (lf 14362632278)) (node (lf 10671562903) (lf 12101532530700077023300) (lf 25502253148) (lf 13422805064)) (node (lf 8191210140627843104910) (lf 132506252353741) (lf 3457353) (lf 8191210140627843104910))) (node (node (lf 13221798021) (lf 12685025453) (lf 141302345490653) (lf 117657945423896)) (node (lf 7674638256168252850316) (lf 4228243487) (lf 1958123) (lf 109962437656616)) (node (lf 1261025489527685128) (lf 1695939) (lf 3260675) (lf 136353804124246)) (node (lf 6509830169) (lf 14832804037) (lf 3539285) (lf 6509830169))) (node (node (lf 7305658333200028598407) (lf 3288719401) (lf 1603340847951945764) (lf 116558702215196)) (node (lf 46732801155093) (lf 1613893) (lf 1080995317913796814) (lf 125356405981236)) (node (lf 837756402579759250) (lf 6376005711) (lf 3473689) (lf 136354877866086)) (node (lf 1368227) (lf 6510321755) (lf 3211631) (lf 1368227))) (node (node (lf 110511187370119) (lf 1080961229026328744) (lf 57731273498665) (lf 125354929586206)) (node (lf 117110136316053) (lf 56629748359175) (lf 2040037) (lf 15435874371)) (node (lf 8117414157133615939724) (lf 44535523123217) (lf 3178801) (lf 8117414157133615939724)) (node (lf 11745435815) (lf 123709890928797) (lf 3416479) (lf 11745435815)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 123710025097375) (lf 131951059927056)) (node (lf 112710479093893) (lf 136901614182553) (lf 136904835915977) (lf 15302156388)) (node (lf 14429659287) (lf 12101532530700077023240) (lf 25502253148) (lf 126458065109076)) (node (lf 2214846493) (lf 123709085524113) (lf 3195211) (lf 2214846493))) (node (node (lf 2617434119) (lf 15906349229) (lf 141302345375905) (lf 10201423896)) (node (lf 10134659219) (lf 12819226783) (lf 7315693613) (lf 125355600674856)) (node (lf 6789122479188201341064) (lf 5436448837) (lf 3416479) (lf 15033262176)) (node (lf 123705863954589) (lf 122609976533143) (lf 3318163) (lf 123705863954589))) (node (node (lf 40134925950983) (lf 3288670225) (lf 131407277777063) (lf 126454307012636)) (node (lf 83418980840616371454885892) (lf 46734143692805) (lf 62129856946281) (lf 136351522422836)) (node (lf 51129237069845) (lf 14027448519) (lf 3522847) (lf 16644923512)) (node (lf 88255274378863047984037892) (lf 6510321749) (lf 3457393) (lf 88255274378863047984037892))) (node (node (lf 92919001325701) (lf 169328347742228) (lf 66528037642341) (lf 136350046027806)) (node (lf 7822122132367603810436) (lf 127008023060679) (lf 1876149) (lf 16107724912)) (node (lf 86441664234464075638292494) (lf 53331750363153) (lf 3506485) (lf 86441664234464075638292494)) (node (lf 15503581351) (lf 1826911) (lf 3539325) (lf 15503581351)))) (node (node (node (lf 2483200005) (lf 1532077) (lf 1004422578034032798) (lf 86871619387416)) (node (lf 113810124972175) (lf 12819325083) (lf 136904835899561) (lf 16107462768)) (node (lf 10671546503) (lf 936859236700815496) (lf 17249009904) (lf 136353669906516)) (node (lf 6509830175) (lf 8855378520966094717072) (lf 3178833) (lf 6509830175))) (node (node (lf 10134560903) (lf 11879702695) (lf 9445746397716005126304) (lf 10201579544)) (node (lf 29138736029715) (lf 175926021586976) (lf 1080994218402152620) (lf 136350717116456)) (node (lf 828750302635278472) (lf 14027432133) (lf 3293449) (lf 15033417824)) (node (lf 88521223381137) (lf 122060220711062) (lf 3490145) (lf 88521223381137))) (node (node (lf 40133852274697) (lf 91882494582086001678942224) (lf 130857454854310) (lf 10940039198)) (node (lf 99516339626131) (lf 117111478853765) (lf 141303419363505) (lf 14227767363)) (node (lf 103914386186381) (lf 14966972615) (lf 3424553) (lf 16107159664)) (node (lf 99517413499013) (lf 6241820749) (lf 3424633) (lf 99517413499013))) (node (node (lf 110511187435657) (lf 12416508055) (lf 66527500738601) (lf 12080021539)) (node (lf 17044108140563) (lf 118211393151111) (lf 991319) (lf 1597566)) (node (lf 122606352326811) (lf 123709085573321) (lf 3440961) (lf 122606352326811)) (node (lf 26940786647049) (lf 53332690001951) (lf 3539327) (lf 26940786647049))))) (node (node (node (node (lf 1106053) (lf 10920940892388331913224) (lf 69825364353055) (lf 98965710602256)) (node (lf 7379454317793297612932) (lf 12752044182) (lf 66527500509225) (lf 13423108168)) (node (lf 10268893331) (lf 1646665) (lf 25233924200) (lf 126457259802696)) (node (lf 7010483411371519295630) (lf 123709085556937) (lf 3342663) (lf 7010483411371519295630))) (node (node (lf 10000375941) (lf 1053944579064430754) (lf 12986944728738600452128) (lf 13087473688)) (node (lf 6493974569610265067656) (lf 1564735) (lf 893035) (lf 98967321215016)) (node (lf 1253401) (lf 1695949) (lf 3195139) (lf 14362173526)) (node (lf 6509830173) (lf 186922681532436) (lf 3424597) (lf 6509830173))) (node (node (lf 11208417415) (lf 16040583343) (lf 59930430971941) (lf 10469531676)) (node (lf 46731190542357) (lf 581699) (lf 69826438094895) (lf 116560312827956)) (node (lf 102814874558611) (lf 15906480269) (lf 3375385) (lf 15301853284)) (node (lf 303139) (lf 122060556427418) (lf 3457381) (lf 303139))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 62129454243941) (lf 116558836432926)) (node (lf 117108525703317) (lf 8412670170696942895236) (lf 9445818464107209818288) (lf 15033983072)) (node (lf 6936696433977169445004) (lf 8781650092566125265038) (lf 3244331) (lf 6936696433977169445004)) (node (lf 8412526040113556504708) (lf 123709890977949) (lf 3219847) (lf 8412526040113556504708)))) (node (node (node (lf 1204359) (lf 8560118009301034123428) (lf 123710025195679) (lf 123154966773776)) (node (lf 95117487743109) (lf 12416524441) (lf 136905372803303) (lf 15033172003)) (node (lf 118208171548823) (lf 12101424440460528091144) (lf 3113068) (lf 117661971955796)) (node (lf 8191210140627843072142) (lf 123709085556881) (lf 3490121) (lf 8191210140627843072142))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 123710025212065) (lf 123155503644696)) (node (lf 7674638256168252850312) (lf 8523341871) (lf 1941613) (lf 116559507521576)) (node (lf 1261025489527668744) (lf 1794255) (lf 3318163) (lf 14362329174)) (node (lf 6509830161) (lf 120960574849172) (lf 3359063) (lf 6509830161))) (node (node (lf 1122313) (lf 7583703087) (lf 1603338648727093284) (lf 117658213859356)) (node (lf 29139004465157) (lf 46734412161093) (lf 1080995317913600174) (lf 126455917625396)) (node (lf 981886983952629915) (lf 7449747535) (lf 3490073) (lf 15436071014)) (node (lf 1351717) (lf 6241869909) (lf 3285391) (lf 1351717))) (node (node (lf 84122371432581) (lf 1482805) (lf 62129454243913) (lf 126454441230366)) (node (lf 99516339626117) (lf 98531217821735768159698950) (lf 2040021) (lf 15436636262)) (node (lf 8117414155484147122316) (lf 53331750395977) (lf 3391797) (lf 8117414155484147122316)) (node (lf 11342766215) (lf 123709890863261) (lf 3441021) (lf 11342766215)))) (node (node (node (lf 1597587) (lf 8560118009301034107016) (lf 122610245099679) (lf 136349106503696)) (node (lf 112711552966797) (lf 1116994424494424216) (lf 136904835915945) (lf 15436374118)) (node (lf 10671546515) (lf 12101532530700077006856) (lf 69826438225983) (lf 14227955796)) (node (lf 2214846489) (lf 132505178546321) (lf 3244363) (lf 2214846489))) (node (node (lf 4764917767) (lf 15906218125) (lf 1153045214564942032) (lf 15771828248)) (node (lf 10403111059) (lf 105015844126878) (lf 132507057823949) (lf 126455112319016)) (node (lf 720660063086346376) (lf 6241787981) (lf 3449251) (lf 15772418144)) (node (lf 88521357598865) (lf 14899929286) (lf 3375457) (lf 88521357598865))) (node (node (lf 22541666164741) (lf 7583703081) (lf 128108608413863) (lf 131951865233436)) (node (lf 86321931657363) (lf 117111747322053) (lf 13577312605488510992432) (lf 12080627764)) (node (lf 88521223397525) (lf 14966989007) (lf 3227941) (lf 1032299)) (node (lf 99517413531813) (lf 53332555767837) (lf 3482023) (lf 99517413531813))) (node (node (lf 110511187370117) (lf 169328347742228) (lf 62129454227529) (lf 10604232734)) (node (lf 7822230218758660702340) (lf 118210990497927) (lf 1745077) (lf 16643981379)) (node (lf 86441664369572614550798358) (lf 62127843385361) (lf 3522869) (lf 86441664369572614550798358)) (node (lf 15503515783) (lf 69825498701915) (lf 3359103) (lf 15503515783)))) (node (node (node (lf 9463472261) (lf 1925293) (lf 1843297) (lf 10939990040)) (node (lf 927837191354310790) (lf 104466222637210) (lf 136905372803273) (lf 16643981347)) (node (lf 118208171532423) (lf 1044945627757707400) (lf 17249009888) (lf 14228111444)) (node (lf 2214830105) (lf 1744981) (lf 3211601) (lf 2214830105))) (node (node (lf 11208302727) (lf 12819243183) (lf 1153045214564843680) (lf 86871887822876)) (node (lf 46730922074131) (lf 175926021586976) (lf 1067481769849749676) (lf 11275321384)) (node (lf 828750302635262088) (lf 14832771277) (lf 3178773) (lf 126459138850916)) (node (lf 123705863938201) (lf 122060220711062) (lf 3514795) (lf 123705863938201))) (node (node (lf 40134926016521) (lf 132503030849705) (lf 127558852591782) (lf 92369580261406)) (node (lf 117108525670547) (lf 125907571875973) (lf 141303419314353) (lf 14228676692)) (node (lf 121506572230797) (lf 16040714439) (lf 3457321) (lf 16644030584)) (node (lf 125905692565637) (lf 6241820701) (lf 3449251) (lf 125905692565637))) (node (node (lf 110512261177481) (lf 12752191654) (lf 57731139051561) (lf 12080930868)) (node (lf 17044108140551) (lf 127008023044231) (lf 1040487) (lf 116561655005256)) (node (lf 122608365609119) (lf 132505178595529) (lf 3473729) (lf 122608365609119)) (node (lf 57727649128457) (lf 69825498701903) (lf 83572547584016) (lf 57727649128457))))) (node (node (node (node (lf 1204357) (lf 92919941079177) (lf 105784551419033653416149022) (lf 109960827043856)) (node (lf 7379454317793767399558) (lf 12416622761) (lf 132506789404901) (lf 14227767331)) (node (lf 118207768879251) (lf 44535120437257) (lf 17249018041) (lf 131954818023496)) (node (lf 8191075032088930599054) (lf 132505178579145) (lf 3408201) (lf 8191075032088930599054))) (node (node (lf 11074183301) (lf 7315267629) (lf 1585320401457250336) (lf 109961363914776)) (node (lf 7674566190327676371080) (lf 4228341791) (lf 909419) (lf 11274838056)) (node (lf 10330320810210796666888) (lf 1679555) (lf 3227907) (lf 15772336214)) (node (lf 2214797329) (lf 1531274456545656852) (lf 3473749) (lf 2214797329))) (node (node (lf 13355901063) (lf 16040452239) (lf 59930162274341) (lf 13087506460)) (node (lf 29138736029701) (lf 1614019) (lf 110620845065368920025317422) (lf 117659824472116)) (node (lf 120407060603027) (lf 8707854109071898083468) (lf 3408153) (lf 15772467302)) (node (lf 319523) (lf 1810525) (lf 3506533) (lf 319523))) (node (node (lf 110510650499207) (lf 132503030800529) (lf 66527500755045) (lf 117658348077086)) (node (lf 99516071190661) (lf 8412670172895966150788) (lf 9445818464106941382832) (lf 15301640259)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3309867) (lf 8117288054694580748428)) (node (lf 1368103) (lf 121510733455517) (lf 3375485) (lf 1368103)))) (node (node (node (lf 1335431) (lf 8560081976655523119240) (lf 123710025162959) (lf 125353990062096)) (node (lf 95118293082253) (lf 16711622825) (lf 132506789404873) (lf 15033720928)) (node (lf 10268893319) (lf 99135754491495030974873608) (lf 3113052) (lf 123159530176596)) (node (lf 1318945) (lf 132505178579089) (lf 3539273) (lf 1318945))) (node (node (lf 1543577607) (lf 11611185293) (lf 141302345490641) (lf 125354526933016)) (node (lf 7674638256168252833928) (lf 8523341855) (lf 7584194661) (lf 117659019165736)) (node (lf 84122774184073) (lf 1794243) (lf 3326211) (lf 125359358771296)) (node (lf 88521357631641) (lf 1761367) (lf 3178845) (lf 88521357631641))) (node (node (lf 22541666164743) (lf 3288703017) (lf 1062977070777794724) (lf 123155772080156)) (node (lf 46732801187861) (lf 55530505183301) (lf 1076488969238724782) (lf 15772057652)) (node (lf 981886983952621714) (lf 5436465167) (lf 3522841) (lf 16108052592)) (node (lf 55528357437477) (lf 6241869853) (lf 3408241) (lf 55528357437477))) (node (node (lf 92918464454789) (lf 20669964324) (lf 66527500755017) (lf 10604077086)) (node (lf 117108525670533) (lf 118211393167559) (lf 2039989) (lf 1925187)) (node (lf 8117414157133615890572) (lf 62128917192781) (lf 3424565) (lf 8117414157133615890572)) (node (lf 15503532199) (lf 121510330736797) (lf 3473789) (lf 15503532199)))) (node (node (node (lf 873787397950718084) (lf 10994736881380318609442) (lf 122609976598687) (lf 9664708624)) (node (lf 87420906365063) (lf 12819341499) (lf 128108608430249) (lf 1925283)) (node (lf 118208171532435) (lf 110514274869385) (lf 1720444884026638398) (lf 15772319828)) (node (lf 53328528793625) (lf 132506252353681) (lf 3293515) (lf 53328528793625))) (node (node (lf 4765048839) (lf 3288719399) (lf 1013431976714698912) (lf 131951596797976)) (node (lf 84672462880915) (lf 21475344432) (lf 132507057823917) (lf 15771959336)) (node (lf 828750302635278484) (lf 7315529805) (lf 3514795) (lf 131956428636256)) (node (lf 123705863954585) (lf 14899929238) (lf 3408225) (lf 123705863954585))) (node (node (lf 40133852209157) (lf 62125695639569) (lf 131407143297191) (lf 136349911810076)) (node (lf 99516071190675) (lf 125907840344261) (lf 13577312604388730732592) (lf 13422362691)) (node (lf 88521223397517) (lf 16040730831) (lf 3211559) (lf 1925246)) (node (lf 95119098552453) (lf 6510321741) (lf 3252619) (lf 95119098552453))) (node (node (lf 110512261111941) (lf 169328347742228) (lf 62129454227497) (lf 11274616867)) (node (lf 7822230220957683957892) (lf 127007083520135) (lf 1040505) (lf 16644595832)) (node (lf 86441664369572614550798350) (lf 62128917192721) (lf 3375425) (lf 86441664369572614550798350)) (node (lf 8486285992611741450374) (lf 53332690034719) (lf 3383707) (lf 8486285992611741450374)))) (node (node (node (lf 10000343173) (lf 1433763) (lf 53332689952801) (lf 92369177608216)) (node (lf 1187857) (lf 103916399665309) (lf 136905372803241) (lf 16644333688)) (node (lf 14429708439) (lf 1044949476249747592) (lf 17248944352) (lf 123159664394326)) (node (lf 53328528777241) (lf 51132995510293) (lf 3244369) (lf 53328528777241))) (node (node (lf 13355786375) (lf 12819226791) (lf 1153045214430625952) (lf 10940022812)) (node (lf 29139004465171) (lf 21475229728) (lf 1957999) (lf 12080144436)) (node (lf 87421711769747) (lf 15906513101) (lf 3277077) (lf 15772450916)) (node (lf 123705863938193) (lf 1794139) (lf 3539297) (lf 123705863938193))) (node (node (lf 40134926082057) (lf 132503030849681) (lf 1071984270166769830) (lf 98966650126366)) (node (lf 117110136283283) (lf 117111747289221) (lf 9445818464107210014928) (lf 14362001475)) (node (lf 103914386137229) (lf 13893165199) (lf 3506473) (lf 103914386137229)) (node (lf 6641602578041397330052) (lf 6241755165) (lf 3506553) (lf 6641602578041397330052))) (node (node (lf 110512261243017) (lf 12752191638) (lf 66528037642313) (lf 1335363)) (node (lf 47830836387863) (lf 7896134315035445444742) (lf 1040471) (lf 117661166649416)) (node (lf 87421577519247) (lf 132506252353743) (lf 3506497) (lf 87421577519247)) (node (lf 10920940892388331929636) (lf 53332689936415) (lf 85771570872336) (lf 10920940892388331929636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7e2a485dd0b71 0x3b40ed82a104f1 0x8b4117816483b7 0x1ac03a8016845f) (w 0x17062f585c08ec3 0x17a23b1c0cb04e1 0x1d9e2db87658bd6 0x53a3b4c4230a16)) (q (w 0x53e0b3816f0532 0x17d23b5c10d076d 0x179e2f3876d8bee 0x1dbe09f80db02c9) (w 0x40e0818109002d 0x1dc620782ef0775 0x1dce0ce80c5024d 0x9c23bac7650b9d))) (q (q (w 0x17ac2bc47778186 0x1dee2f285928ef3 0x109c2fa85f70b69 0x1dfe2ee856e8efb) (w 0x168a3c0c4a30a11 0x1e162db87838bd6 0xbcc3c3c1ef08b9 0x16ee2de85ba8f13)) (q (w 0x1de42b6478b8afe 0x1e3e2b682728f1b 0x16923c8c2f30771 0x10441db47938bba) (w 0x1e5e17a83ba8f2b 0x15da3ccc1f10095 0x1dfc13b479b8bee 0x1274284479d8af6)))) (q (q (q (w 0x190c075864a8f3f 0x1e8e16a83ac8f43 0x150a3d2c391087d 0x16cc2cb452d8a5a) (w 0x150e10b83230ace 0x1b0a3d3c1ed0501 0x5a3d4c70909de 0x14c42b447ab85ea)) (q (w 0xbd41dc4569842e 0x1ebe27f875c8f5b 0x1e8407180e50d89 0xc7419d831e8f43) (w 0x1ec62f5856c8677 0x1bde34f86f7002d 0x9cc2d485bd0ae5 0x169a3dac3a50f67))) (q (q (w 0x10a22d3c5c50baa 0x3741d647b78f0a 0x17d23dcc2d507de 0x1e3415f45f58f36) (w 0x1eee3db83a88f37 0x1eaa3dec5bd0b51 0x17742ed47ab8592 0x10441dd45db8af6)) (q (w 0x159e2b382168f7f 0xa023e0c35d099d 0xd0419847c383de 0x10f421f835b0782) (w 0x1f1e0a383c48f8b 0x196e32d8661002d 0x19860868111020e 0x1a2c37081030ccd))))) (q (q (q (q (w 0x72c14041038cc2 0x5e60bc80b68cc3 0x1f260878105002d 0x1dfc2f647cb8df6) (w 0x143c3e6c2710eff 0x1f4606183d90f9f 0x9dc3e9c77f0a1d 0x9543cd82768fab)) (q (w 0x12bc28947d783a2 0x1f6e1ec850e8fb3 0x4d23eec78d04e1 0x63c15f47df80f6) (w 0xa2c31047e18492 0x35400b47e38522 0x1de42f447e581c2 0x15623f3c2b90ef3))) (q (q (w 0x9bc0ff856d0bd6 0x1fa60e8825508ee 0x4f23f5c77f04dd 0x1f243b087ed81c2) (w 0x3543b047c9820a 0x1d863e4813b026e 0x1f262ad85dd0af5 0x186a3f7c7dd057d)) (q (w 0x17742c447f18336 0x1fd602e85fc8fe7 0x18aa3fbc5dd0ab5 0x17a428747f989fe) (w 0x1d9c28747fb8a66 0x14323ffc4290ffb 0x143a400c5330bd2 0x200e2d285350bda)))) (q (q (q (w 0x17ac2c348058742 0x1e141d048078b46 0x14be298852e9013 0x14c629985a30741) (w 0x7440ff480b8b0e 0x13ac31741ff88ee 0x189c40282d1101b 0xf4c27f862b05e6)) (q (w 0x33c1d1480f8c76 0x1d9c214481187aa 0x14d42d283a08ecf 0x11f422648138bda) (w 0x203c314481583a2 0x15cc3b1480f89da 0xf4c1d185a90a6e 0x15cc13848178196))) (q (q (w 0x16a62d485371033 0x2076065881b8746 0xae23f3c7e70a1d 0x207e138878d8f1a) (w 0x108a410c3710851 0x13b438648238ffa 0x209e3bc850c904b 0x9541014829857e)) (q (w 0xc4c2c685370abe 0x20ae02f848306e2 0x157c416c5bd0b19 0x14e42a7482f8626) (w 0x92425684e08a9f 0x15e42f682bf0a1a 0x15b42b785330a6a 0x7443f4826f0e32)))))) (q (q (q (q (q (w 0x1c440f786ad0356 0x13bc27684eb0d8a 0x203c22b845503ce 0x20c623e83128adf) (w 0x20be23e882f0401 0x12b425784e10da1 0x20d616883a09067 0x17b241bc0c50c85)) (q (w 0x1ef41d148398f26 0x206a41dc50f0be2 0x149c001481b87a6 0x205c40745278a52) (w 0x11f418845298ade 0x20fe4058310907b 0x622420c05f08fa 0x92410148438282))) (q (q (w 0x17a42af850b1066 0x161c2c685330a6e 0x17c23e82d10622 0x13bc27586a50d96) (w 0x115c22a81e705d2 0x203c2b781ef07a6 0x13fc36345378a52 0x1ea436a82f30abf)) (q (w 0x14a429b850309de 0x14de02f883c8a53 0x15be36182d10d95 0x15ba2c6c3d30741) (w 0xf4c40e84eb09de 0x14e42b047a985e6 0xf4c3d488048ac3 0x14e42ba47a9901e)))) (q (q (q (w 0x1e3e065878e8a73 0xe8a402c81d0d49 0x16dc2d1c5330b46 0x15962b282169067) (w 0xc8a41ec47d0e81 0xa7c11245958b2a 0x17542e948458542 0xb4423a830a8ba7)) (q (w 0x212616883a4908f 0x151a3ddc3d50f75 0x161a2f5c56d0bd6 0x9540ff484b8b82) (w 0x162e2ea858a83ff 0xaf241bc0cb106d 0x1e0c2a3484d8af6 0x148c2908002909f))) (q (q (w 0x148e2ea855c8a43 0x13fc36a455d8a96 0x214e277881710a3 0xf4c429881d0d8d) (w 0x1ea63d4880f09de 0x15ec2a4c5dd0a91 0x1d6a42ac12910a7 0x14cc3c7485789fe)) (q (w 0x13fc33a478f83a2 0x216e27f871c90b3 0x1c32417c1d1105d 0x15b4138485d89fe) (w 0x214c095456d8a66 0x21861b887fe90bf 0x9fa431c4eb0e21 0x31c09648658a0e))))) (q (q (q (q (w 0x21a63d4885a90cf 0x20ae37e82e91055 0x13ac1b3882f0e21 0x20be37e82e909c6) (w 0x21ae0e8847d0401 0xae407c82a510c9 0x14cc2a385790256 0x17c256850d0bd2)) (q (w 0x156c43588628a67 0x92415f857b0a6a 0x1c640d58533105e 0x11540f3805f1056) (w 0x13bc362880f08ae 0x1c3417986fd0a52 0x1ab222bc7a910d2 0x13b43d4845703de))) (q (q (w 0x14a609f816888af 0x2aa299c08f0155 0x734137453584ca 0x17a600e80168ab7) (w 0x2da3d4c05f10d5 0x20ae06e880f827e 0x1c823c5c78b0851 0x51415a482f89fe)) (q (w 0x50c0b44863827e 0x1ede3db881090d3 0x1f94436c1af026d 0x21c606787ce90df) (w 0x21ce33a886f0cb1 0x21d605c818f026d 0x100443bc19b1045 0x4dc05c83a290f3)))) (q (q (q (w 0x21c4326487b82fa 0x17742d2887b076e 0xf4c27f850f0bda 0xf640d287e68b4b) (w 0x206a43ec64b10f7 0x21f42d28873019e 0x13b4152886f02e2 0x42c43282c90a0e)) (q (w 0x16963c6826e82e3 0xedc396478d8336 0x19d443b83f307f6 0x206e276871d07a6) (w 0xb440c787610e15 0x20441d084230cb2 0x16b42fb85a10b6a 0x44c39683fb0762))) (q (q (w 0x19d41e9881b01f2 0xb2417487450e3a 0xec628384ed09d6 0x44c43c83d310b9) (w 0x2dc2f4816c8b43 0x4e415a829b052e 0xf4c1ec864b0fca 0xb244328877078e)) (q (w 0x1684200850709da 0x199a2d0c3b109da 0x1f3a2d6c11309fe 0x17a61e9882310ea) (w 0xfcc1fc83b70ccd 0x168433285ad0bd2 0x141c0f981710762 0x115c02481cb09da))))))) (q (q (q (q (q (q (w 0x7ce0d2882282e3 0xec6191877b0b61 0xa6415144098812 0xa4c03f813c8533) (w 0x16b612982be8b43 0x1f8a2d8c113076d 0x7cc32145e9824a 0x4341db886f07e6)) (q (w 0x66c404842283e7 0x15bc0f9865f0802 0xb240e585e909d6 0x13bc36a83d30092) (w 0x1d8627686c483e7 0x115c17984ef03e6 0x214436341f382e2 0x13bc0b881f30ef7))) (q (q (w 0x7ce42d870c82e3 0x115c22a82910a11 0x1f34286417182e2 0x1f9625784578196) (w 0x1d12408c411086d 0x204c289481b89d6 0x215415f481385a2 0x216e0ce82be90ab)) (q (w 0x204a437c3dd10e1 0x12bc2864813895e 0x17742e1844890e3 0x42c13f48738bda) (w 0x15d413948758522 0xf7441d45758b06 0x139c19f84e090f3 0x906120809c867f)))) (q (q (q (w 0xe8a43fc05f0405 0x86c15a488187ba 0x201c18a48838432 0x221620783b4900f) (w 0xee2443c40b0769 0x46437b48898232 0x139422984e89117 0x17c02c860688a7)) (q (w 0x11c024828089cb 0x22361ae84cc8c0f 0x7da2e8c5dd0ba1 0xf409d488f847e) (w 0x9fc303888e9123 0x223e08983b90502 0x170a449c0cf04e9 0x169c22445c38bba))) (q (q (w 0x17762b783a48b4f 0x198244ac4110879 0x223e44788978226 0x22661bf840f0879) (w 0x10e244dc3ed087d 0x1fb244ec40b07ca 0x15c4449489f80ea 0xee422a82809127)) (q (w 0x1712450c11308ab 0x7c09b48a38baa 0x123428448a58276 0x1622454c519114f) (w 0xc5426b85898ba2 0x20522e8c05d06ea 0xb4444985d50b8a 0x50414e45c583a2))))) (q (q (q (q (w 0x7c0108278853b 0x224e01f845c8bab 0x1dd6285877509ad 0xc52297c52f0005) (w 0xf414048ab80ba 0x22be0fa8280915b 0x2b2458c0990319 0xf7428748b3812e)) (q (w 0x22de121827c916b 0x22e613f823f0501 0x160245dc5790575 0xabc15d45818b06) (w 0x22f61ba84d68577 0xc7a45fc397015d 0x2202460c391091e 0x160c2a94881819e))) (q (q (w 0x160e27d87ae8aa7 0x9023d7c2f71181 0x12ac26740418082 0x132e25584ca8483) (w 0xc02181c2c90605 0xb2417f43018592 0xb8616382e085ff 0xb8a173c2c705cd)) (q (w 0xb1c17242e3858e 0x7de0e581f685cb 0x12ea266c4ab0999 0x12a425e44bb8952) (w 0x7860e481e0897b 0x78a0efc1c903bd 0x7240f241e38392 0x133e25587c083cb)))) (q (q (q (w 0x1e7a3e0c4ab1119 0x71c0f4488d8a32 0x7a616282ec838f 0x74a176c4a7098d) (w 0x1a8c3e541d3838a 0x1f1616387c4898f 0xa2e8c2570ba1 0x14ac00145258a4a)) (q (w 0x85e2b182168007 0xc8a295c5910645 0x165c19145638b26 0xc8e2cc83228b23) (w 0x15322a8c5f70aa1 0x178c10b454d8b7a 0x14ae2f1852a842f 0x158a292c5e50a49))) (q (q (w 0x175c2aa45638bca 0xe2e680028aab 0x164229dc5b30a75 0xcac00b45918b66) (w 0xb1e16380168657 0x5a160c2c1002d 0xc9c00b42c98592 0xcbe1978016864f)) (q (w 0x5a2c9c6a9002d 0x1b6400b45978dd2 0x16ce36e80168b33 0x5a2dec6fb002d) (w 0x1b8400b45cd8de6 0x178e37680168baf 0x5a2f2c625002d 0x1b0400b45f78dca)))))) (q (q (q (q (q (w 0x5e32380168c4b 0xcc200ac0150661 0x2c19846478d02 0x4600883308017) (w 0xb02198c6970c8d 0x19e42c942c18cfe 0x165e34985968b27 0x16ca2ccc6850b31)) (q (w 0x1a8c2de45b38d12 0x173634d85cc8b7b 0x178a2ebc68b0bad 0x18742f245e38d2a) (w 0x17de34785f68bcb 0x5a312c67d0c49 0x120c2e840178c7e 0x18fe0e882728ba3))) (q (q (w 0x1eba323c1d104dd 0x840f0467980d6 0x19fe3d8864683c3 0x2c00880150ded) (w 0x170422546818ea6 0xe4416e83208d0b 0x41416342dd8932 0x33c3f74689821e)) (q (w 0x12bc3f5850c8d2b 0x176c15c469783a2 0x96425788bc8d37 0x1b4426086cc8d53) (w 0x1d14168870a8d83 0x1a24164831c8db3 0x1d6a344c105021e 0x1d1236ec74508e6)))) (q (q (q (w 0x21c2370c70b08f2 0x1ba62e786e58eca 0x1bb608781050b25 0x1bce08781050c49) (w 0x9ba37dc1ef08b5 0x6ac410479b8f36 0x1f2e07c83b88f5f 0x108a3f5c0c50751)) (q (w 0x95415f43f787ee 0x208608b80b68fdf 0x230606d88bd827e 0x150608080030a81) (w 0x230e24084770e85 0x4a2462c3c907ed 0x108a463c0bd01f6 0xc29f48339066))) (q (q (w 0x14fe27b86588007 0xc52464c4f70e59 0x105434045898b12 0x13f43a548cb882e) (w 0x233e2c082be919b 0xc52468c5050bc2 0x16f2469c05f05a2 0x23563ab800b0022)) (q (w 0x4aa46bc36f0851 0x4aa46cc04f01fa 0x4842de48db80be 0x1e5e08e879691bb) (w 0xb0c37384af0891 0x23861e9842891bf 0x1a12471c8710e21 0x6ac15f4685895e))))) (q (q (q (q (w 0x14142f0858104aa 0x14543ae48e59186 0x16ec26a8423057a 0x17bc2f885810ba6) (w 0x12bc0d587d90be6 0x45c08e86f68a2b 0x222e090888a91cf 0x23943a188c30a29)) (q (w 0x13d438d451584aa 0x239428a88e987a6 0x239616183a08a2b 0x13c09580330401) (w 0xef2027c5610a9e 0x14ac2cd48eb823e 0xb1416185368b37 0x14143fd85d891db))) (q (q (w 0x23c6258850a91df 0x4b2001c00301a5 0x1782069c0550192 0x1162479c5050a9e) (w 0xa9c15c48f585e6 0x23e6252844a91ef 0xae2259c4b30a19 0x13d436d48fb8552)) (q (w 0x23fe27a868691fb 0x1d6c3a6851d08a5 0x240627a866488a7 0x109c1b384530509) (w 0xa9425683b707e6 0x114e20e82b90a1a 0x4ac07c890389f2 0x160412481fb0356)))) (q (q (q (w 0x16ec3b285e10a9e 0x14142ef85d909ee 0x241601582c683f7 0x1d942c085151205) (w 0x6ac2ec85df0b76 0x240e07c85050bc2 0x114a483c05f0259 0x114e1e98901023e)) (q (w 0xffc213834f02e5 0x114a0b9c8f70a86 0xc058817309f2 0x240c095812900aa) (w 0xf2c1eb851504da 0x1d942a9854f0b02 0x23fc2ef88fd0b76 0x170447c83d307b2))) (q (q (w 0x17840d5804f0bb2 0x924125824f0a0a 0x145447781fb09ee 0xf4c27a87108007) (w 0x13dc3a240038006 0x2c605e83a2809f 0x2c00a80110b2d 0x234400188ee82e7)) (q (w 0x4b42ae82048007 0xd3e41685de83f7 0x2412001c1ab0005 0x176c28241c98392) (w 0x145608f828488a7 0x2aa199c3330a61 0x165a2a9c09b0706 0x5416445db823a)))))))) (q (q (q (q (q (q (q (w 0xcde19b850a91f3 0x13a47ec5f30a1d 0x159a001c00308f6 0x23ba027c24b049e) (w 0x1c34390847b07a6 0x175a001c00309ea 0x1c9c00a800b0022 0x145c27e82ec91df)) (q (w 0x23a600188e885db 0xeda47fc0030eb9 0xbcc1de4901823e 0x24161f983b69207) (w 0x1f2615e87c90405 0x1004339811f1209 0x23a447f88230e56 0x4841dc40038006))) (q (q (w 0x160415c48e985ea 0x172c15482ec91ff 0xae2176c5630a86 0x4b22e5c5490af6) (w 0x1db428b490990a6 0x17d62fa85169217 0x47c339490d857a 0x152c2c58314921f)) (q (w 0x162e439850a8a97 0xe27781ab0005 0xaf242fc0f910bd 0x34c29349119212) (w 0xe8246cc8d9118e 0x208a489c12b109e 0x440e449158802 0x24661ec8822922f)))) (q (q (q (w 0x1642413c8270571 0x20ca48dc3fd07ea 0x2352062c3d5018a 0x16d246ac757002a) (w 0xba43e545b59216 0x120e241883c8f97 0x80e101855d0255 0xef22aec3d30845)) (q (w 0x109a41ec0f905d2 0xee23afc12d0ebe 0xf4c298491d85fa 0xbbc17a88f88a63) (w 0x247e12f80aa91f3 0x1d3c00a80110b99 0x37e06f82c89243 0xb661c482d90641))) (q (q (w 0xed2491c779057d 0xc7a492c2ef082e 0xb9c18e492780ce 0x152442649298676) (w 0xb6603882d8909b 0x24ae0338395063d 0x24b618f80230631 0x1c72497c2e70631)) (q (w 0x13f4329493189fa 0x1cf249ac6591267 0x24e63a2893789fa 0x24ee17a81210775) (w 0x24f612f80990155 0x7a249fc4fd0e45 0x12c422441e98b0a 0x1d9447842cf859e))))) (q (q (q (q (w 0x2b400e80aa8963 0xffe1ff8426803b 0x11c1ad83b305fd 0x23c62dd85de8b0b) (w 0x25060d48373084d 0x223a4a1c37b0879 0x1624354494588aa 0x1ef41d3458986ea)) (q (w 0x1aa61688310874f 0x103c4a3c03f0601 0x1e524a4c3b70772 0x12b4227494b821a) (w 0x224e01e8892929b 0x253e140803d0271 0x109a2c5c4af0b15 0x1e0c440495191e2))) (q (q (w 0xf4c21185b712a7 0x255e036813c92ab 0x135a4acc1130771 0xd6c180495b86ee) (w 0x4ea4aec3b9076e 0x42603181b50212 0x257e09b803b0279 0x144a4b0c10d026d)) (q (w 0x12bc3ba47678ece 0x11640b8845a8eeb 0x384036813292c7 0x22de12288b692cb) (w 0x1ab23f5c2d10fd5 0x92426a496789da 0x12244b14969897e 0x25b61c884e892d7)))) (q (q (q (w 0xea24b7c5a70749 0xe4421e497185a2 0x1fb603987ec92e7 0x25d625184950601) (w 0x20624bbc3d311c9 0x13fc37c43a7874e 0x23961ee88e49033 0xeb24bcc3910869)) (q (w 0x1f9a4bdc0ef05b6 0x11ec226497d87ba 0x24e049814e92ff 0xb020a7c34f0621) (w 0x9c24c0c0150016 0x12141884983819e 0x25fa162c2c3058a 0x14124bfc2c303a2))) (q (q (w 0x17c24282c5069e 0x1bac3c886d6858b 0x24be496892e869f 0x10f24c2c53904e1) (w 0x14e42e449878702 0xedc1ad83b89313 0x26361c784e89317 0x1bd21d3c0cf074d)) (q (w 0x66c211498f89da 0x264e12982bc9323 0x26561da8047076d 0x1d8a4cbc2fb0775) (w 0x1141dc47638a72 0x266e08e83bc9333 0x266617e899908b9 0x267616180cb0749)))))) (q (q (q (q (q (w 0x10824cfc05b0255 0x65c21149a186ce 0x1e5e20887969347 0x2da4d2c1950571) (w 0x26024d3c10701ae 0x265a377c6ef0022 0xb724c0c40f0222 0x104c21b42dd80ea)) (q (w 0x16a62d483a4932f 0x26a6205840f0ddd 0x10da4d5c07f063d 0xb024d6c3ed0366) (w 0x1df428b49af81b2 0x26be07489ae8efb 0x26c61c78091015d 0x223a4d9c3010769))) (q (q (w 0x44c3c8807f0262 0x26de1528284936b 0xa024d4c9a9076d 0x1be24dcc1ef051a) (w 0x26f637a89bb89ee 0x1e0c4bb49bf89d6 0x25224e0c5050bb2 0x270e089828103de)) (q (w 0x8424e2c3910641 0x1ac09d49c783de 0x253a4e5c10f1393 0x140436f494f821e) (w 0x273e12a88ce939b 0x14124e8c1bd026d 0x25fc2e089d38bb2 0x1afc37a86a708f6)))) (q (q (q (w 0x17061448291051a 0x1bbc48c83ef0c89 0xeb409b83c1031e 0xee41ad83f30b82) (w 0x206436f8113076e 0x26ba377c9bf0dce 0x44c1dc86ef0c0e 0x1b9c40c86df0b82)) (q (w 0x119c1a746ef937e 0x1b6c08989c108f2 0x1b9c40c86df0dde 0x44c13f434f937e) (w 0x16dc4d0832092ff 0x7dc3c184a300fe 0x5c44bb83d30602 0xee41f9835b0c0e))) (q (q (w 0x25fc11f8113076e 0x1b9c2e0834f0dea 0x1b6c40c86df137e 0x1b9c2e081130502) (w 0x1bbc40c86df137e 0x26d44e186a6869f 0x1bc409b813b0fd2 0x1b9c28485190862)) (q (w 0xd3c37183b7137e 0xa040f384ef0d7e 0x25122e0c2910226 0x103c30385c112ea) (w 0x1b8c14883b70772 0x19121a7c113069e 0x1b7a2e0c137037a 0x26f41a786459032))))) (q (q (q (q (w 0x8c0148138869f 0x1afe01f89588d4f 0x5f417383290831 0xbbc09d84eb09da) (w 0x222413f83b7062e 0x5f614881130d4e 0xb9218bc9bb131d 0x1b7c08986a709d6)) (q (w 0x1b8e18b834f1032 0x1a9c0be87ad0581 0x17020bec34f0226 0x1ef41d288e50172) (w 0x26a416b88df0b8e 0x44c0be888d0de2 0xc5c36d834f0586 0xb92160c6450dc6))) (q (q (w 0x1b7c08987910d4e 0xc5c1a786eb1032 0x5f44e6431789d6 0x11a437886d70a32) (w 0x13ac373831708ca 0x5f616084630a12 0x4ea160c07f0275 0x5f44de4317831e)) (q (w 0x5f414889bc82fb 0x51e0a380b682fb 0xb160be82c50c45 0xd3e179849708b9) (w 0x1c84234c5010e79 0xbf404b87988b83 0x35407085b28b8f 0x1a9e1e987688c8b)))) (q (q (q (w 0x1fc236dc28f0f01 0x11fc28246e38356 0x4400a85e48dcf 0x2482375c6350016) (w 0x83a377c74f0016 0x1bc603781d704c2 0xa8a3b4c1130775 0x9ba151c2190442)) (q (w 0x172c0944799838a 0x16412989108b97 0x1fc6450888e8fd3 0x11323d3c1210f4d) (w 0x1a820e2c1c505a2 0x43c140444d89ee 0x113434e46a183da 0xae234ec4ef089b))) (q (q (w 0xe4c19048198326 0x237e02c812c9143 0x10a22e3c0650b8d 0xd7417f48e586e6) (w 0x1e6433d491188b6 0x251629c89218d3a 0x17ca46bc3d111ad 0x26244904945928a)) (q (w 0x118c24e8683038a 0x13ac34884ed0d0e 0x71623e81c492eb 0x1f864b687e1087d) (w 0x19dc0e286830722 0x12b43468509051e 0x143c28683c707a6 0x14e445185790be6))))))) (q (q (q (q (q (q (w 0x1a1c3cc85710f62 0x19ec275869109da 0x143a0e2c9750d3a 0x146434683d3128a) (w 0x7162768687038a 0x1a6427588710d21 0x248429c85f3038a 0x19de0838790838b)) (q (w 0x113233dc7b113a5 0x19ec13741c5838a 0x5f60be8622889b 0x23b40be4623933a) (w 0x171e08e85c68cf7 0x2572258c3db0961 0x11f44694683801a 0x1a360d387e88d0f))) (q (q (w 0x3122c4c4750b11 0x1404440c5833e 0xcd41994087810e 0xcce1ed83368113) (w 0xcde18e80291251 0x189a348c015122d 0xe82272c4e50fea 0x5ca34cc2d1100e)) (q (w 0x11ec35e41738e7e 0x3400280f68d3b 0x37e07880de801b 0x255a078c3cd0741) (w 0x35c09b479981ce 0xfec39647e9820e 0xfe433a47f58802 0x10ea3fac7f50cce)))) (q (q (q (w 0x221a403c38b07da 0x160415b48d385e6 0xe0400548ed8be6 0xcd42114917871a) (w 0x7142904335884e 0x14960e285248a43 0x149a297c1c50a5d 0x7142b34527838a)) (q (w 0x15a60e285688acf 0x85a2b2c1c50ac9 0x7142a04217838a 0xbb60e282ec8a83) (w 0x13a2a1c1c50a85 0x71446c404f838a 0x23661b48542838b 0x1e52490c2af1349))) (q (q (w 0x126c39e4929823e 0x38437b449b892a 0xc40bb494581aa 0xf0420c403182ea) (w 0x255e24588f482eb 0x1e324aec1131371 0xc4437e478d855e 0x84417482f3009a)) (q (w 0x7bc24a87f308be 0x15ec2238445051e 0x74415c88270d5a 0x25ac388878d039a) (w 0x145c25f84ed0e26 0x66c20084fd055e 0x1d62222c4ff104a 0x116c3a1849110e2))))) (q (q (q (q (w 0x1d0a223c1ef09e2 0x1aec0e8882589e2 0xae42bc8765088e 0x11143a5871b0f1a) (w 0xabc28b84bf0336 0x111627b84fd0802 0x1572223c0cb103d 0x111415c857f0b76)) (q (w 0x1116157819b0802 0x1e3639081d10d5d 0xabc22288ff0bf5 0x8a427144458336) (w 0x442fb42318462 0x17ee39a80150016 0xeda47fc52f0645 0x5ec0b7496b8232))) (q (q (w 0x84106416d82da 0x13e43a6417b8426 0x8cc0b7497589ee 0xa2445c4977846a) (w 0x14ac2d783e09313 0x7760ee844e87c3 0x2642166c2cd11fd 0x3a41d6452b87a6)) (q (w 0x7c18d45af85b6 0x178247fc2db075a 0x74410245758aea 0x264617e899a931f) (w 0x4f24cdc1130501 0xea24cec13b0166 0x1a5c36743a98596 0x11602288909343)))) (q (q (q (w 0x1cd428c839709bd 0x137e25484ab12c6 0x1d5a448c1130275 0x137c4d4c75309ee) (w 0x88c10e826904d6 0x137e27b875284d3 0x4d407080d50591 0x12344d447538376)) (q (w 0x88c10e826b04d2 0x88e168858c843b 0x1bea134c49509bd 0x65415e426b8956) (w 0x9a413544df855e 0xc8210ec757043a 0xa3c284426980fa 0x26be27e87568b1b))) (q (q (w 0x1e6a4dac4fd0e8d 0x26544d9479b83a2 0x142e1e6850a9373 0x8743a3c9af0e8d) (w 0x26be08683ba843b 0x251e1dc89470269 0x1cfa024c0490601 0x115c31a49bb89d6)) (q (w 0x12bc34b86b70526 0x13b4367873f0e2e 0x13843a784ef09d6 0x142425484ab043a) (w 0x1386168880a88af 0x2e40c789610e4d 0x10843e7842907f2 0x143c2f885bb07a6)))))) (q (q (q (q (q (w 0xd9c276871707a6 0x115c20e851f09c6 0x19c425484ab043a 0x13bc3678757088a) (w 0x9ac4da421d8522 0x1a5c35b426b8eae 0x9ae28c874f04d6 0x1cd427786cf08ae)) (q (w 0x1cd210ec9bb043a 0x1cfc38b881704d6 0x13bc27584ed0d9e 0x87610e863508ae) (w 0x1d1a135c0cb0ad9 0xc2a1fcc21d092a 0x1ada22bc4491096 0x12343a343f987f2))) (q (q (w 0xafa10ec21d0e9e 0x13bc4d044a99212 0xfe410e84eb0e7e 0x10e0218300843b) (w 0x14142f085390c8d 0x3c616880f087f3 0x812255c04f057d 0xde20e7c1cf049e)) (q (w 0x8744d4459b8b36 0x18d608a882a843b 0x10da338c0b10a81 0x95415b46b78726) (w 0x1c5e3e183008d9f 0xae234dc69b0a09 0xf4421447278356 0xab4154856687a3)))) (q (q (q (w 0x114e22982b68acf 0x71a39ac2d11029 0x71e1008205046e 0xc62102c4a50a19) (w 0x117211bc48f0722 0x155c0e3473f83ea 0x155e04b804a838f 0x1d1e1ed83cd0b29)) (q (w 0x1d3e15382ab0ac9 0x17f23abc863016d 0x874112480b84a6 0x1f1610e87c4844b) (w 0x2a40ac21d1089 0x874008400b843a 0x5610e80148023 0x245a415c21d11f1))) (q (q (w 0x8743484845843a 0x1a460058624843b 0x2c00a80110bc5 0x1fc25089c49097) (w 0x1a46008869090c7 0x22c01648f9802a 0x18b406586c8922f 0x18dc06586d092c3)) (q (w 0x186406786209343 0x32c3174837906e 0x4f24dac6cb1353 0x3842fb49bb80f2) (w 0xac411249bd81aa 0xf5432c49bf8566 0x178c24b87869383 0xb3616982cc9387))))) (q (q (q (q (w 0xb4e05e80c90a5d 0x8924e1c9c30b31 0x1352421c9bf1086 0x6dc09b44c38986) (w 0x13bc34f49cd8216 0x45437b49d38cfa 0x244422e49d58236 0x14042f14911892a)) (q (w 0x276627e86cc93af 0x13bc3ae49db892a 0x277627f86d509f6 0x277e168805b0b11) (w 0x2cc002810f01e5 0x27861f2868081e7 0x278e1c0838d0d01 0x203a472c1ad11c9))) (q (q (w 0x104c340480f81b6 0x279e28c850893cb 0x205413c49e9893e 0x1e1441a49eb81c6) (w 0x27b616983228f0b 0x7924f7c5010e09 0x84c1148911000a 0xfb400a42138422)) (q (w 0x169c1d049f187ca 0xd3426a45a7895e 0x641d249f389ae 0x2136426812a8033) (w 0x27822a5c54b0255 0xb5c22749e187da 0x27c434849f5896a 0x25a422d469187ca)))) (q (q (q (w 0x93612684c292d3 0x112c0e689690419 0x17b42f785c30ba6 0x12bc438849503de) (w 0x13fc280875b0e9a 0xc0a225c28f0a32 0x130e18e832106a6 0x165a225c44b0b05)) (q (w 0x1fb44e8895f020a 0x33c4da8651037a 0x1d122f7c26d0172 0x112e225896989fe) (w 0x253628682cb1299 0x1a024dac13f0ded 0x7bc48849f7870a 0x160c275844a9223))) (q (q (w 0x1cea4fcc51d0897 0x21dc42c49fb89fe 0xebc4fd83d30fea 0x128c38248598216) (w 0x112c42c4877892a 0x14043e1874c90b3 0x21644fc829309fe 0x112e22589fa90b3)) (q (w 0x112c40b84ff0c75 0xb22225c9dd10b2 0x12bc4b748598c0e 0x169e16885a692df) (w 0xdde0d483770851 0x12a24fcc5270e9d 0x69c02d84a984b2 0x27fe3de888093fb))))))))) (q (q (q (q (q (q (q (q (w 0x27a2500c9090571 0x28162c18a03851e 0x4a24f4c29313d1 0x14043364a07832a) (w 0x16a616885a89413 0x27bc06583af0b82 0x4142f145c193ba 0x194c0de87ed13a2)) (q (w 0xa3c2848495129e 0x27be43988708fdb 0x189c505c4af05a2 0x33c2f787ed0c6e) (w 0x13ac14787810172 0x1d24168896e8bdf 0x126e24a88770936 0x277428085ef0a12))) (q (q (w 0x28142258583051e 0x244444982128bdf 0x1704109c28f03de 0x9b41d785010936) (w 0x27742f780cb140a 0x160c147878109d6 0x1254109449b8896 0x127c2c6421389d6)) (q (w 0x169a2e0c5830896 0x1404398874907a6 0x17bc27f870a8bdf 0x277413683af0426) (w 0x112c3c085c10b06 0x11a22e0c583051e 0xebc2e087810426 0x13ac14789dd04da)))) (q (q (q (w 0x112e24d844b0b06 0x256a234c2930f01 0x26fc142449b84b2 0x17be14787c28b83) (w 0x196207fc0ff140d 0xb443da47ed819e 0x1ecc1d1487783a2 0x22aa488c1d10f67)) (q (w 0xb0c16648ab86e6 0xb36264845e8587 0x117e3a184750eb1 0x1d124adc06b0ded) (w 0x113c3a1469d8d3a 0x17ae2f5827692df 0x2432166c2f10599 0x1d44ad44c5898a))) (q (q (w 0x1340f3886a92b7 0x115e174845693bb 0x4ea502c9bf0319 0x7ea503c2910216) (w 0xada0fdc059034e 0x26fc43a4a0d8af2 0x28463ee82b6941f 0x27d2322c0e50c89)) (q (w 0x123c16649f58932 0x284e14982c0859b 0x4b24b9c51912e5 0x279250ac1a700b6) (w 0x22c442149e5881a 0xdec0054843937e 0x50c0c448b1870a 0x25164a28136942f))))) (q (q (q (q (w 0x213602c81a71099 0x156250cc4ff0e99 0x1b409a4a1b8cfe 0x287e3f686d4943b) (w 0x1d324cbc37b132d 0x16f2233c74508ce 0x6f40064a218236 0x1a9423e86ca9447)) (q (w 0x289e27686fc944b 0x4b2514c0270759 0x17c24288f391e6 0x5fc42280a69457) (w 0x26c0c6417f8286 0x8f41124a2d8826 0x28be157881e847b 0x1e1a128c2510acd))) (q (q (w 0x6cc0bf45678592 0x94415f417f8116 0x37429442518572 0x28c60d5869a8a53) (w 0x21fa0e3c525038d 0xdc44a8452583ce 0x11dc381487f8dce 0x267a241c4830e0e)) (q (w 0xaa40274951834e 0x1eba4cfc2bf0572 0x3423d7c6e711e2 0x3460be85210a7a) (w 0x148614681050f85 0x1c2229ec097014d 0x4b2478c61500b6 0xdec21a4a338bd6)))) (q (q (q (w 0x13e2c8804e946b 0xab6156824b0579 0x1cc212fc25f0449 0x154433473189fa) (w 0x219e27b870a80ab 0x16f251bc1a50cb1 0x4545104a39812e 0x1d6c23f870a9443)) (q (w 0x1d34237870a9477 0x28f627e863a88df 0xdf61be83870015 0x1cea35bc1bf0d6d) (w 0x13f43ae4a3f89ee 0x290e27e870a9483 0x29160d281ad0bfd 0x1e423cdc1a50f35))) (q (q (w 0x7bc1424a478226 0x1a160e886849493 0x17e24bfc29112fd 0x129c25285171002) (w 0x44c482897f054a 0x129c27b8750894f 0x200627b8754894f 0x1162482c2ef0769)) (q (w 0x654413497f8992 0x29362528a4b855e 0x18cc52689290cdd 0x29363928755094e) (w 0x129427686a70e29 0x1004480866e894b 0x1d440d584a507e6 0x4a60658128894b)))))) (q (q (q (q (q (w 0x293439988010949 0x1c943aa84a70c66 0x129e2498458894b 0xc941c382410461) (w 0xf3c06842318432 0x5f429385950e8e 0x90612a879a81a3 0x1c3a1e7c1130509)) (q (w 0x13f438946338fb6 0xee420b83008cdf 0x20f41894715876e 0x177c2a7882d0256) (w 0x3f429747338bc2 0x1c72297c32301f6 0x654300479b89ee 0x103c51a47db834e))) (q (q (w 0x20f620789049003 0x8da480c40f1285 0x1bbc42582c71056 0x1bbe00880150016) (w 0xb1a482c40f130d 0x1162163c1210232 0x68c48c44898912 0x250e08c80b68347)) (q (w 0x18ca51ac2c90769 0x17cc0ff87191152 0x18fc2b885390a46 0xa040f384ef0d8a) (w 0x13ac38887c30d5a 0x7d4322864b0522 0x7d605c82910502 0x7fe13a877f11c5)))) (q (q (q (w 0x1b1218bc04d062d 0x13ac38884ef0d2e 0x1ab424687190a47 0x11143874633892a) (w 0x1c440e881fe8c8b 0x1c64454864483ff 0x1ab438e84eb03fe 0x16cc0138633138e)) (q (w 0x43c082812f0cca 0xa4405c81f50216 0x84a013c4ef0d8a 0x1a5c388412f89de) (w 0x7fe29186ac83eb 0x7fa109c11303e5 0xa020ffc2130bde 0x21f2109c3b902e2))) (q (q (w 0x21d409b82a5035e 0x9c22286650216 0x1c3c38e84ef0d8a 0xa440ff87191152) (w 0x7fe2228664804f 0x7dc4a78a230089 0x27a413f8281047e 0x7fc38e45238522)) (q (w 0x1c74013866e83ff 0x18ce0d385ac804f 0x1a2c17981cb08b9 0x192e1f283308c8b) (w 0x1a8a3bfc291112d 0x1a7c3bf868b09fe 0x13dc351461d8c3a 0x192e1f6864a8d17))))) (q (q (q (q (w 0x101a3bfc4f70b79 0x1a2c30e43b18762 0xd4e1a98300880f 0x21da30ec4ed0b65) (w 0xfac1d6487d8196 0x116c3e0845c912f 0x72e10f81cb09a2 0x4c27786970c49)) (q (w 0x12542c9800f0012 0x4c27585970396 0x13520e5c00f0012 0x12bc23284c10dd2) (w 0x135627e85e2843f 0x3c00480130396 0x102c4d941cb8d46 0x26ce27d86f6929f))) (q (q (w 0x271e12c81a7057d 0x178246fc1a711bd 0x29362828a23930a 0x3c0e5868b0ded) (w 0x20420e5c0130012 0x47c421468b8726 0x294627b86f6949f 0x1baa3dfc10d0f7d)) (q (w 0x72c51a4a5392b2 0x196c0ca8a5294ab 0xb241978a550822 0x294e0e583270656) (w 0xee252aca510b79 0x1bac08181cb0592 0x294c2fd81ab0336 0x72c193832b065e)))) (q (q (q (w 0x81c18e4103875e 0xb244ac431d869e 0x166424185248bf7 0x1fdc253848908c2) (w 0x24342bd85e3097e 0x134412a82bd09fa 0x159a241c1cb0592 0x120c2c984d5092a)) (q (w 0x196c15783b507e6 0x16f408181cb0592 0x40c08f83b88207 0x40e52a81cb0592) (w 0xc9c08185fb0dd5 0x40e0e5832f0656 0x117422c82430999 0x40c27d88ee8907))) (q (q (w 0x72c19783270656 0x135627581728913 0xcbc24486810d2e 0x14960e583270656) (w 0x23ba244c4890ded 0xcac19781030a02 0xb244e181cb064e 0x149629285930396)) (q (w 0x40c47784ef1365 0x72c19783270656 0x2122292c5250c4a 0x112c2c946eb909e) (w 0xcac08188ef0d2e 0x11d40e5832f064e 0x135427786250a4a 0x72c19783270656))))))) (q (q (q (q (q (q (w 0x1a82081c4890c3a 0x102c4ca41cb851a 0x35c07385d68897 0x41408785d68913) (w 0x19e033853c89ab 0xbc624982f1125d 0xafa292c1ad0b59 0x23522d6c2530332)) (q (w 0x10a2350c381071a 0x25fa427c36d07ae 0x13b43ae48d585f2 0xf1c3fd48ef8e3a) (w 0x26ce0158a2892ff 0xd6605783590149 0x4d405280d91471 0x10541db49c3836a))) (q (q (w 0xdcc3c585249453 0x28e648e89748f17 0xed2529c4f10e39 0x4aa1b0c45906c2) (w 0x2372019c0510066 0xf9c00544598232 0x25fc2ec48dd87de 0x22124bfc9b30a0a)) (q (w 0x13d40f1488585f2 0x1a744bf871d14a6 0x78e38e88ef14a6 0xeda34eca390b79) (w 0xad4524497f8816 0xb5451c83011367 0x104410c821b043a 0xee41db81e506b6)))) (q (q (q (w 0x8764bf802b09ea 0x270a524c79112e9 0x67c30b863b00f2 0x5b432c89190346) (w 0xfcc20c8229045a 0xca41a183b703ca 0xb8c27a83ab064a 0xac10e873b1492)) (q (w 0x5b601586a3058e 0x79410c821b1365 0x1a8c1dc82fd01be 0x78c4ba816d0056) (w 0x37e38e88ef14a6 0x5b431d80d90d39 0x78c015871d14a6 0xa94518416d91de))) (q (q (w 0x104439d81ef050a 0x25d43c883b70dc2 0x294c0f180df02da 0x1a8c01582c711de) (w 0x119c179831c8057 0x25d206fc4630dc2 0x113436a416d85e6 0xac06f81cd09ea)) (q (w 0x1c744778a5303c6 0x2cc05a81648057 0x2d606182748167 0xac06fc4fb0e59) (w 0xa640b7402b91de 0x68415f419f82ce 0xdfc28c84348347 0x796179823683c7))))) (q (q (q (q (w 0x264a10dc0e5112d 0x13ac365421d8332 0x8b627e86d48453 0x8de41582ef0015) (w 0x120c192835705e1 0xcf447c4275894e 0x1b2a14cc3c106aa 0xe0447c42f19026)) (q (w 0xfb4049431d871a 0x44c2af40938652 0xedc2af43258daa 0x17a428488a50862) (w 0x38409a4325864a 0xc9619286d48687 0x1f9a123c2470139 0xabc3f343578326))) (q (q (w 0x1b52226c6d50757 0x13ac3658255043e 0x124c36684a30d4a 0x1b3210fc49d0da2) (w 0x87c192422d845a 0xdd437484d6843f 0x12bc036860504ae 0x95c3f1813c84af)) (q (w 0x118c27586cb024a 0x6f410f86c3064a 0x21cc3ec425781c2 0x87c2b7832508c6) (w 0xf7427586cb095e 0x95c32184ed0d8a 0x1b544ed8324843f 0x276210fc21f0d4a)))) (q (q (q (w 0xc9410f86d1091a 0x13b4291421f8daa 0x284c4a4813a84af 0x142408987f108aa) (w 0x10b442886c70bd2 0xabc1ab43258856 0x190c208865f06af 0x1b121bac77b0daa)) (q (w 0x181410d805d0d32 0xe2c1cb8a2505c6 0x1a9421f86c306ce 0x1b2c4f485190f4a) (w 0x6f4192821f09d6 0x2e41d187a08437 0x1e4c3f186f313a2 0x86c36887d90bda))) (q (q (w 0x87c092837502a2 0x1a9210dc4eb0d96 0x1814361856f0ba2 0x189403189cb00d2) (w 0x274409d80d50f42 0x1f8c2758151037a 0xb8e10f86f3024a 0xc9632183dd0ec1)) (q (w 0x1b2c257821b05c6 0x22a412b421b89d6 0x86c36887e30de6 0x189210dc21f024a) (w 0x95e1db8995020e 0x157a171c0d513a1 0x87c10d86d504ae 0x87e08f865e8437)))))) (q (q (q (q (q (w 0xedc08e81171469 0xdfc1c588f884af 0x10ae0dc889486eb 0x10e421f840b0639) (w 0x24141f688f8885b 0x10b60df842d07ca 0xf7428888390fd5 0x277c302842d0c86)) (q (w 0x1b2c25784ed0d8a 0x1156275821b0c42 0x226440386910871 0xc42233c4110366) (w 0x15242b7812b0f96 0x13b42bd86c50fe6 0x69c18284eb057a 0x1884216860500b6))) (q (q (w 0x119c32f82af0436 0x94c14786a48623 0x1b5421686050622 0x1812188c4550da2) (w 0x25fc12983750856 0xa3c08f885b0d4a 0x17cc15785810cbe 0x674192850f0fce)) (q (w 0x1b4436a83110c86 0xc4610d862108aa 0x124c268844104e9 0x8a436184ed05e6) (w 0x10ae2328448864b 0x1082216c2f313b1 0x14da22ac3d30ffa 0xba417986c30ade)))) (q (q (q (w 0x13dc36a44678d96 0x91e1b182468907 0x14602b80510a4d 0x1dd202bc5b10d8d) (w 0x96427586cb08ea 0xdec36886050d86 0xd9c47c8375063a 0x120c369833d078e)) (q (w 0x1b1441b883a86c7 0xf1c1b183e307ca 0x1b2424186d30436 0x10043fe842486c7) (w 0xf1c1b383b7043e 0xd8c0d586d50532 0x15a10fc6d50abe 0x1b5410f862109fe))) (q (q (w 0x1dac32f40578532 0x87e0d5819b0c42 0x1b4a14cc4830da5 0x105432f436389da) (w 0xdee27b86d286eb 0xbcc245824308b9 0x1b32121c4cb099a 0x121c46a442591ea)) (q (w 0x129e031853c8917 0x293a265c7850845 0xda421045118362 0x15c21c43fd87fa) (w 0x4641404057887a 0x174601f83b88843 0x268a0a4c1491041 0x13b41bd45e98802))))) (q (q (q (q (w 0x1a4601f853c86f7 0x1a66205840f11f1 0x7bc24886f10b81 0xffe1b483fe8d3b) (w 0x24a266c2450999 0x24e0de800701c2 0x8f22eec7830bb9 0x19a11ec2970456)) (q (w 0x121428240678712 0x18ac061864c8713 0x1bc608f87c28dd3 0x93c07d80fd13f1) (w 0x16042a782bf0256 0x6541c4869b0bc2 0x3f429346f3890a 0xa9c10b40fb81f6))) (q (q (w 0xbdc39f42178556 0x1d7427f872a854f 0x1dae464872a8e7f 0x17323bac4f70d3d) (w 0x53c1c445cd8206 0x1d6a0a7c05f090a 0x13dc31d47a189ee 0x1f0e27d88c88f4b)) (q (w 0x68a3e5c4fb0ccd 0xf2c46c41a384a6 0xcd619a8423084e 0x22223ecc4f70ce9) (w 0x1c5e3d381190e2e 0x281a3f1c97f1089 0xfa434047eb836e 0x5040c547f187c6)))) (q (q (q (w 0x135608984d48ffb 0x1a2a415c1b91459 0x11e4354468b8372 0xd8617c83608d53) (w 0x210a41cca390f85 0xcc4377483b8362 0x11ce2398a0a8663 0x7ea34ec0090d39)) (q (w 0x94c42641fb84a6 0x210e4c589468ddf 0x1bca3c5c1ad0f15 0xe7c3fd46f380be) (w 0x1b5450f87b2873f 0x211600585cc8f67 0xcc2426c143027e 0x79424588d305ae))) (q (q (w 0xf420f2c4d108a2 0x12e41a343d186da 0x2440334095812a 0xa44454852280cf) (w 0x21ce27e87048a47 0x1d3244ac397123d 0xabc508489789ee 0x23560d78a169133)) (q (w 0x207a46cc1c11375 0x11f44c748ef8326 0x1d603a8342923f 0x6e403887c51389) (w 0x25ea038c391125a 0xf941e2434387d6 0xf041f847c58286 0x1f221f8c16b030e)))))))) (q (q (q (q (q (q (q (w 0x4444e447c984a6 0xf341ed859a928f 0x4ac01a82d29293 0xc8c2cd81a711be) (w 0x20b407886870692 0x17642ef87830962 0xb4423e8505029e 0x13bc395847300be)) (q (w 0x1b1c00187250dbe 0x53e2a7844110fa 0x11ce0a785ab1091 0xd429387471069) (w 0x16ac34385370692 0x2f4064814f0b1e 0x12c616887250dbe 0xbae17582cf13d9))) (q (q (w 0x80a0f4c2d303d1 0x12bc1bc81a704a6 0xb3c2b1859d0892 0xd2417581e9006e) (w 0x1724343853701e2 0x53c001858f0b56 0x21f436384730962 0x110439286df00be)) (q (w 0x1b1201bc2d108fa 0x12f2078c48306c6 0x23e20a7c235068a 0x23b428641e9929e) (w 0xbdc49342038552 0x12bc23b89ee846b 0x157a167c4410ade 0xb3c18286d5064a)))) (q (q (q (w 0x1b3424186d301e2 0x7160e2874e859f 0x227c4ce80470b99 0x13f416742eb8276) (w 0xf4c07842cf8daa 0x146418888a881e3 0xc4616f83ac85ef 0x226a12fc26504bd)) (q (w 0x13ac51243458366 0x112c36181e905ee 0x7a642886c711f2 0x63c08f844d0cbd) (w 0x2144363869900ae 0x10d41e383b70a32 0x146442886c70d32 0x289417b822c8893))) (q (q (w 0x214436384eb0d86 0x269431042f79406 0x13f4212444d8436 0x15dc3b68517097e) (w 0x104432f82af089a 0x109642886c707e6 0x47c31282d90385 0x10d41db896b07da)) (q (w 0x23a436a842500ae 0x86c22482f7093a 0x15e28c88510d8e 0xe2c1bf8a0303d1) (w 0x177202bc0570722 0x211c0b385870172 0x50c12b82e90116 0x10dc1b3831d110e))))) (q (q (q (q (w 0x1b2c33e84110372 0x115c44341e98d86 0x12bc2b78367063a 0x1b2c4ef860508ea) (w 0x86c31086c309d6 0x15c368837b0d8a 0xb6636a88510d8e 0x1bea17bc6e50d95)) (q (w 0x145c25f86c1092a 0x10dc1f982f70bf2 0x6fc32f82af05b2 0xf1c1ee864303d2) (w 0x277c352860505e2 0x1b0c27586cb059e 0x15c368821b0c42 0x1b1c36a837b0d8a))) (q (q (w 0xc9411641e990a2 0x1b1c02b86d1060a 0xdd202bc1e910a2 0x1b220f4c21f0336) (w 0x1c52078c05701e2 0x17a210dc6f1023e 0x1b5410d865f1012 0xa3c07880570d92)) (q (w 0x86e00284eb0ade 0x4e405c880312e1 0x86c310811300e6 0x13ac365828f0d86) (w 0x1e24116421b81e2 0x86c3b0421f8946 0xd6c38b421b843e 0x1e9c312888912d6)))) (q (q (q (w 0x86e10f821b051e 0x208a10fc7850a55 0x1b244ac86210356 0xb661f980f100ae) (w 0x8a4220846713b1 0x6ac2ae85b90fe6 0x1a9402b86c90c42 0x1b1416c83f30436)) (q (w 0x1b0a178c6d506f6 0x3c402b86c90996 0x1b1416c83f3085a 0x1d4a17bc6d506f6) (w 0x20fa03dc2f500f6 0xba433e8753009a 0x1b0c2b7847d0d22 0x190c1c7809100f6))) (q (q (w 0x69447c84190c0a 0xbdc0c781e9035a 0x19f422082cf0da2 0x1a9407880570d92) (w 0xb641d9835b0436 0xbc436a837b0d8a 0x7a62d8807b8452 0x1ec1da82f30459)) (q (w 0xeec17488408453 0x8b407c8912845b 0x7a4310422d8ade 0x3c411686ca83d3) (w 0xd8c362805f0356 0x15c364850300f6 0x1a9411486c303d2 0x15e3bd84eb0436)))))) (q (q (q (q (q (w 0x1ee12789230965 0x3c621489cf0b7d 0xa620f4c08f0a69 0x103c3b4405780ae) (w 0x8c0ee421b85f2 0x8c443181de8047 0x12644fa82d705ba 0x4ac07e82d283bb)) (q (w 0xc8c2ca8051025a 0x23141e883ff118e 0x77e0708a1c80a3 0x10a028c19700a1) (w 0x56c49e404386be 0x65e04c81b10316 0x61404b80b70b2d 0x8b608d85968453))) (q (q (w 0x57c11482318c6a 0x56e0ad81b10116 0x57e206841302e5 0x45e08e81170b2d) (w 0x8a620b841502e5 0x23c34989bf02b5 0x12c050836482b7 0x63417d823f048a)) (q (w 0x165c0a1811d0022 0x22c0d8852902d2 0x244114809902b6 0x57408b81868143) (w 0x2440d882290142 0x1c82050c0990116 0x286050811792d2 0x176a0aec3e710d1)))) (q (q (q (w 0x61c27f87210292 0x8a441741418282 0x8943a28141048b 0x22c04786930142) (w 0x56c0ae81730136 0x612050c0910362 0x25c0ac81b10462 0x22c05080dd0b2e)) (q (w 0x2860478693137e 0x1c8427d84ef0e85 0x1cbc114881700ae 0x284388809102be) (w 0x1c8427d87428143 0x23c3498a0f0283 0x28431780910452 0x1f1c0b1829c8143))) (q (q (w 0x25c0b982250b2e 0x23c349809b0132 0x566050808b0122 0x62c0c6813f0459) (w 0x28404581b102b2 0x286349808f137e 0x18bc4f888170e5d 0x36c02b80d502b3)) (q (w 0x5cc1e280dd0e22 0x56e0c1809b027e 0x5764f8838d086d 0x58e397881700ad) (w 0x1c44317815b02ba 0x6c406e80d501b6 0x20ba0adc1830136 0x4fc0ad87451042))))) (q (q (q (q (w 0xcf41aa817282b7 0x59c11e83c10156 0xfc20aec69302ca 0x6c40c380a102be) (w 0x60c1f681628307 0x2840c3815d02c2 0x1d7a0b1c7110362 0xe340af41838356)) (q (w 0x1341b381830e5e 0x5ac11e80a50156 0x35406d862f02c6 0xfcc0ae80b901ba) (w 0x6c4349815b030e 0x56e08a813f0142 0x18bc4a188750281 0x1cbc1f78711102e))) (q (q (w 0x5841e089f102e6 0x205402b809b0312 0x6c409f81850132 0x104408b41418d26) (w 0x1c4431788170e5e 0x5040b380dd01aa 0x61404c881500ae 0x6c434981150312)) (q (w 0x5060ad813f0142 0x35404d81590e21 0x5940c2805701ba 0x504059816b0ede) (w 0x2840d8813f02b6 0xfcc1b884548167 0x5060d880670e06 0xd1c07a89770975)))) (q (q (q (w 0x1cbc1f6838d094e 0x6c403382e50282 0xe7405985970142 0x1d1412284d104da) (w 0xe3c11481168283 0x165c05081b1094e 0x205c31741598166 0x3d40cf415982b2)) (q (w 0xfb425382e5012a 0x1cbc0af839700ce 0x6c40a0874102b2 0xe7405985970142) (w 0xfa4188409584da 0x2ce088891c8143 0x3d607780dd0b99 0x1f120a0c4011065))) (q (q (w 0xfa43d14159881a 0x173433b888e82b7 0x44c4a382c1114a 0x48408c85cc82bb) (w 0x123c179892c82bf 0x10f41e0843e82c3 0x60e065857482c7 0xa0a0c2c4fb0c99)) (q (w 0xc620c3c03d0076 0x48408c82c70592 0x22244bf82368317 0x102c4bc42298232) (w 0x8c62478644845b 0x1c62122c0270c51 0xee214cc637102e 0x255432c429d84f6))))))) (q (q (q (q (q (q (w 0x116c1ae84cc8583 0xa3c24a827d0f0e 0x13bc02b42c783de 0xb5e48d8250859f) (w 0x10fa16cc3d31025 0x1a5c16742dd871a 0xbc63e6887085cb 0x1aac30182d10b11)) (q (w 0x1bb4026889f00da 0x19040de89d1027a 0xa4417880b9019e 0x91416386970c3e) (w 0x1a52178c2cf09da 0x1afc2cb42f58326 0x6f417180930276 0x25fc0b982f50ca2))) (q (q (w 0x86c4a581130cd6 0xb3c12a81170522 0x18bc35984ed048a 0x5ce16384eb05e2) (w 0xb8e34b87e512cd 0x8d449688890205 0x40e249839305e6 0x25433588990e89)) (q (w 0x10da04ac15f076e 0x57e208811f0fc6 0x19ac0ca89090fdd 0x1c0c02f809502be) (w 0x6fc4b487210206 0x13b438880cb04aa 0x69c02c84a8812b 0x2541e3881c80b3)))) (q (q (q (w 0x1c4406580590c1e 0x13ac17186b309da 0x1661678173058e 0x21c204ac0c31309) (w 0x1acc32080950be6 0x9543ee885a8207 0x19420afc0570186 0x40c02b815f0d2e)) (q (w 0x1640b982c709d6 0x247a02cc4ef00ae 0x1b430982531436 0x4f4082804d0b9a) (w 0x2e40de89d112be 0xa442e287b50caa 0x1c1c43e82d10c6e 0x1ae43a0805703a2))) (q (q (w 0x1ca417982748207 0x1c64081849310ae 0x13ac02c84ef09da 0x19fc2db4059858e) (w 0x88a081c3fb0a56 0x4da0afc5730f7a 0x2e430986550376 0x44c3ea878b10de)) (q (w 0x13b438c829907a6 0x1ca435c874103a2 0x13bc02b873710ae 0x5ce27582c700b2) (w 0x13b417989590531 0x15c39b81730e0e 0x215c394805909de 0xa4414c805682e7))))) (q (q (q (q (w 0x1cdc277817309da 0x1a5c317417380b2 0x8d640b89668447 0x91214cc5790fdd) (w 0x13ac11142e389da 0xa4402b861f02e6 0x1942111c2c70516 0x7d2178c64910fa)) (q (w 0x8d427681f5902e 0x15c0b982c709d6 0xb3a111c2230516 0xb643554235846a) (w 0x13b412281130f22 0x13ac35982350c3e 0x84a11ac173058e 0xb9431742f58446))) (q (q (w 0x5cc27582f50226 0xc02b42f5846a 0xebc27681f505ef 0x8d427582f502e6) (w 0x7d434b811683eb 0x9d208bc4eb02e6 0x258c45b84930f82 0x1ab416c86ab0926)) (q (w 0x13ac08b86b309da 0xb3c1118173058e 0x1ac4172872e822f 0x16427582c702e6) (w 0x13b43874059822e 0xe5449685f6822f 0x15e4319860d1256 0xbcc44482770f62)))) (q (q (q (w 0x123443e80cb0e02 0xc5c100417383a2 0x19fc2bc85590572 0xa94140847d03ce) (w 0x14243c888650e02 0x5cc31682910226 0x1cbc08b81d1091a 0x18ca08bc05909d6)) (q (w 0x1c7a0b9c0cb0f3a 0x45e08b81f593f6 0x171c08f869d0acd 0x248450a86690c1a) (w 0x258413585790a8e 0x806136868f0c5a 0x2574100834f0e01 0x123427684210e1e))) (q (q (w 0x7d4147873b03de 0xb3c08b86b100b2 0x21bc1788618822f 0x806454805883eb) (w 0x1c8437f887d0c55 0xa440f984ff0447 0x13b427780570402 0x201c005423589d6)) (q (w 0x4ac4054275913a 0xb1e2c0854f057e 0x189c23e82d1061d 0xabc30042d98c5e) (w 0xb6406585cb02e6 0xb9627282c70b1e 0xb9438888310df9 0x55c0aa802d039a)))))) (q (q (q (q (q (w 0xe2c170800b078a 0x143c1e3843506ce 0x21c163858f0be6 0x9d40c781bf09ca) (w 0x11741b082e90b0a 0x13b42758235023e 0x13bc02b81f901f2 0xa4402c848d0a32)) (q (w 0x2a043c20104f6 0x5840918159068a 0x1c28c8391059a 0xf940054155800a) (w 0x554043415787da 0x80413d829100b2 0xb643b982f0810f 0x9143198608846b))) (q (q (w 0x16042a787f3046a 0xf1c28785f30bda 0x139421e843906ce 0x21f430d42358386) (w 0xabc332866b0cc6 0x10f41e3818f0fce 0x161411a8397086a 0x3e408f845d05d2)) (q (w 0x146427684ef00ae 0x8d62758059091a 0x13ac11a81f503e5 0x7d6277805709da) (w 0x17f44a985790345 0x69c42a42358c32 0x13fc305427584a6 0x15c41b823504ea)))) (q (q (q (w 0x1c442e82358522 0x7d41c881610246 0x804148827b010e 0x123428c84ed09de) (w 0x1400380f900b2 0x55443c8640800f 0x13b4356800505fe 0xabc0ca85ca80e3)) (q (w 0x1324038811f0cba 0x1ab4065845b08ba 0xa44147827b0c3e 0x13bc02b80f909da) (w 0x22a402c8007091a 0xa3c454400780b2 0x1c02c80718d7a 0x1c2c43e863a810f))) (q (q (w 0x27fc32c41f58e8a 0x1c2c13b81550ae6 0x9ec31d80cb10fa 0x744276871d0522) (w 0x1d1445484ef00ae 0x1642758007010e 0x32c2f580fe800f 0x744396863b0cea)) (q (w 0x1c7422c84c71442 0x13b427580710e8a 0x1642778057000e 0x21e0fa86bc80e3) (w 0x27c40f988370f9d 0x8d207fc3c700ae 0x164c2d9864b0372 0x10d407f82c90246))))) (q (q (q (q (w 0x146427780f912e6 0xbfc1c8828f0522 0x13fc2eb40ff808e 0x153c093861a8247) (w 0x209c41b85f3055e 0x25b425681f30a1a 0x13404080a3037e 0x58c173818f0642)) (q (w 0x48c08a841b0652 0x3e417f839101fe 0xa3c148851909de 0x21f42cc4081808e) (w 0x165c2c985b30bca 0x1324040811905e6 0x13ac22e845b008e 0x15c038800709da))) (q (q (w 0xa4402c848d09de 0x198a003c27b051e 0x22a2023c65d10fa 0x1e08b8059000e) (w 0x1c602c88a9022d 0x32c35985a90d55 0x15c27580868103 0x20411184ff09de)) (q (w 0x1c414781f300ae 0x13b427780070a46 0x20608b84eb00b2 0x14341e384ad0fc1) (w 0x14e42bc85f30a1e 0x7ca051c3910f62 0x28c13880570196 0x146424684ed00ae)))) (q (q (q (w 0x45c277808100b2 0x3e60ca8a2e8103 0x21c07c80470cd5 0xabc2d240478196) (w 0x19940e8819501ff 0x11c356871d0e22 0x13ac04087910f2a 0x15c27680070a46)) (q (w 0xa3c02c811709de 0x53c055404780e2 0x139c2748999048e 0x17f4124862b072e) (w 0x16b415b84ff031e 0x15c33f85790572 0xa3c30f84eb0c5e 0x1c291861b055e))) (q (q (w 0x45c28c84ef09da 0x1c60388059091a 0x148c03887950ff1 0x45c27784ed000e) (w 0x148c023863b00b2 0x45c27784ed000e 0x12342c6400780b2 0x191c390404780b2)) (q (w 0x17cc29c84ff0d5e 0x162038c3d30a1e 0xa443fc4081914e 0x7cc14888170c76) (w 0x13b427780570102 0x5c414e4117800e 0x17d43934123800e 0x145a093c2450e3a)))))))))) (q (q (q (q (w 0xf4c043850f0bce 0xa141f982a5024e 0x245430d4127876e 0x1b8c1e98087102e) (w 0xbcc093811f03fe 0x204148812308ba 0x11c277805709d6 0x1c4b184bf09da)) (q (w 0x11e08b8059091a 0x21ac040c033038d 0x191a043c05f08fa 0x13b438e411782be) (w 0x1c08982128247 0x87c33341278522 0xf4c140810b0fea 0x13bc0388056829f))) (q (q (w 0xa44275814f03de 0x1c8437f8127000e 0x1aba038c4eb024e 0x18ac09786ff006e) (w 0xbda01bc4eb0e42 0x45c02b412f902e 0x201208bc00709de 0xf4c08b861f09de)) (q (w 0x1bc430d4117800e 0x13bc02b8445102e 0x18ba0a7c007051e 0x53c08b86b3025e) (w 0x13ac0038071006e 0x189c09786aa822f 0x1c401b814f022e 0x289c01bc00709d6)))) (q (q (q (w 0x161c33d808680e3 0x21e0e885470ab2 0x31c04387b104dd 0x6ac0e88a330176) (w 0x13b4388408780be 0x11440018057010e 0x259c003803709d6 0x1c401b82e3006e)) (q (w 0x1c627681f28007 0x1c427686f10cc9 0x1c14782cf088a 0xe27f8003006e) (w 0x135409b817910e9 0xde31585d70cce 0x9da038c18b0f21 0xdc29080b90f1a))) (q (w 0x14e427f862b0bae 0x11141e9850f0be6 0x15c153850709d6 0x1c4276824509de) (w 0x1c4b184d9080e 0x1642468003008e 0x6f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136904701444223),(3,16711999584),(5,119860593524869),(6,954862087519248519),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1531270603892400133),(14,7674638256168252850309),(17,8707908163810150654085),(19,136903425990740),(21,11073994836),(24,86441664369572614550798343),(25,10330505465492771381255),(27,1121523309667672088),(32,113260906135695),(33,126457260597391),(34,828754151395762311),(35,17181909223),(36,1035941177416278183),(39,262470492037476332793191866409),(40,7140101458947501073167453675315225),(42,10330415394599735599109),(43,1474612),(44,16712073447),(51,61964864567030738534408327),(56,70126220901798828529959044),(58,7416311779893550694533),(61,55528357437472),(64,221519073579203887520513756599410993112634187405393924),(68,229253879308365),(73,8301958157964865118341),(74,238047824420889),(80,1013427027905249413),(81,11401240891563831992521),(88,1531274456545304595),(89,127008022667399),(90,1387137824704405529),(98,436900846605934617),(104,2150165698411241641351949769031684),(105,10330559509787811454981),(111,14362329209),(120,4169401060405117526048),(121,954848893044170887),(122,1080981019094589574),(124,571986291814768660),(125,14647012049144898576388),(127,571986292150370335),(129,30528956005479586696863775),(132,828749752879423623),(145,16711139412),(147,136904701567129),(148,10330559516384881221654),(160,38386973855492673059938324),(163,986374640124461203),(164,968376734893375635),(171,1013431426018943109),(172,123709756268701),(173,1013427027905683604),(174,8855405539813737365657),(176,8892371093253386739845),(182,118210990497913),(184,1121523314164293729),(185,3136185205853278904337),(186,1008928926910234782),(189,8560118009301034123397),(190,548888),(191,557121078272726585324201902213),(193,1697903792319922201),(194,117658214146076),(195,104465953792135),(197,70125630574459421524680836),(203,4888610422728648514998616997470353),(207,66497561681378247422673036),(209,175924612145169),(226,46525129998359798907724407845826060313),(228,108312969494662),(229,11342651527),(231,10920940921525658525704),(233,10773348923201055662084),(237,828761848849604741),(238,596756620619803342067488686233),(239,5903665252851260727429),(240,1026915284316102793),(241,9187564039927511089359),(242,8892371100951109099721),(244,72845455256526777952116878),(251,1035923583082487942),(253,3837107434709196111889),(257,69826236604464),(258,3113067),(267,1751958533391613983),(269,1040455223410811033),(270,1441185968370737169),(274,102266259734690),(276,8302003219252859125907),(278,77380144799410672321093833),(279,6383316631413488566420),(280,1085494517279514710),(283,8043748802220925706402),(286,105016045478050),(288,4169419077550594138141),(289,8855513641600037798089),(294,13577375657532561621039),(296,14906410433264648798240),(299,999917325649174660),(303,1085469776657268881),(308,8560226109437798326417),(309,229253879078937),(332,228706002214944),(337,12685050031),(342,1441221702901375008),(349,1441221702968410143),(352,47152755981377959226679328),(353,262470492295739760873408970758),(354,66525352976425),(359,2039860),(361,15089819494548301324294),(363,6490685544094578573011241157541920),(366,9445746396615486472337),(373,594271974722051058706913894536),(374,519972560421519405021911862392804667146284),(379,8412152194057900466201),(384,1035941177416278150),(385,1035945575865442438),(392,990909029768396933),(401,15053020595190753755202),(403,923326993851793540),(405,932334193106534532),(407,986377388634980484),(408,557138912068617926376648736870),(409,208912914194509),(410,58488181990143065556479070402932736032),(411,70126110207819738898407560),(413,1044947826982305928),(415,9445818464106941358256),(417,1013427027636887685),(418,9445746390018416697501),(425,1035942826683719814),(427,69825162633245),(428,7637744768020833730696),(443,12987016787981905371153),(446,1085487370991116421),(452,206716306792489),(463,229253879210005),(467,414377899526103069),(468,1531332181376016404),(469,69825162641439),(472,2150173131189928875084353894891550),(487,118210252030105),(488,12986944723789791436832),(496,2150173130585465956269840052797468),(507,12986944727639021322271),(508,544992736294903849),(510,12987079838376689000521),(511,12986944720490987782175),(515,1335320),(516,2555846082063747991168796903096350),(528,118209849376915),(533,13134590746619634556996),(546,69825498357791),(547,382840056743985177),(549,123709756727431),(553,66527433310256),(554,53332622876752),(556,118207634505854),(559,9150666049822886010953),(564,1153058407294771353),(567,1035937873914699881),(580,7896021699202881994838),(581,1085494519158989007),(589,13577312604388730871825),(594,876630),(597,14906410421716085186592),(609,70126184003803232857030790),(610,38386863116468792336965664),(611,84122774044798),(615,131407076188334),(618,84122774044758),(623,1441221702968401945),(624,1481739808916807753),(645,208914457780309),(648,67103315863271821324558481),(650,118210252030111),(658,175928370339857),(659,1787965337157812228),(661,1585320401457291295),(662,3318039),(663,2150158270771006118226982751887364),(664,229254684647492),(665,62870636653085369849487502),(668,3547445),(669,3318025),(670,62870046294216368882516103),(671,10469974044),(672,25994340227052891329839108),(673,262470492037476332793191841836),(676,3449113),(677,257515709381282286892631638024),(678,3514649),(679,3547417),(680,3383583),(681,72845418376549429549342860),(682,3252517),(683,59847953106111429574983815),(685,20670881845),(688,3547433),(690,1783483730447679532),(692,1842030525603495980),(694,27984830484),(704,3547457),(705,2031703),(709,508963939276259396),(712,14942340130748496445506),(715,1026900988382969956),(716,900800198816596040),(720,9187383865151929393300),(721,229254349103124),(723,4169432590551117111369),(726,175924612161553),(727,990909029500002437),(728,14899929241),(730,1589840494832894014),(733,3514721),(734,80273342496894),(736,774710406245769366),(737,3449189),(742,131951194325124),(744,118207567437959),(745,3481969),(746,846777897163235461),(747,963850593599782998),(753,1035908187637710950),(754,684627416702812184),(759,136904701190294),(763,1008886589873487968),(765,7932829618957179732100),(771,13356171399),(782,1121476580557750356),(785,186922681524277),(793,175924612112401),(794,117108659953811),(799,1387164214124421140),(803,169331569106985),(813,711649014467035166),(816,12349366422),(823,126458065313876),(824,56494056015493839417948360825565659140),(827,1040449724912705683),(828,8892371098750474723463),(831,229254952820777),(832,1117012568181407864),(833,1035946125218201747),(834,15385093521413041987625),(835,99135643833552435346219033),(836,70125113858433385780805764),(837,8302025743298309906577),(838,279245718563225617),(843,62129185398825),(845,66527433310240),(848,1013429776952729726),(851,486442092378890272),(852,99136381775375726545518600),(859,8302034753246343700625),(863,118207768764551),(871,175929444253737),(876,1026930674659663941),(877,140754200109225),(878,1080989263351193705),(880,1026930674659958889),(882,27985322085),(883,206716307120201),(884,7895909108658213396501),(885,1265567026333163540),(887,279245718563242001),(889,299613528734803709077787713540),(891,1116972980930379896),(915,175928370511897),(920,126458870620256),(921,7647018130937722546051923184918536),(922,13134536690777708732457),(927,16644751480),(931,14610298739071461736514),(935,1783483730783207455),(939,7047439948813941506195),(945,238049972101145),(946,3416445),(947,486442092244631584),(949,16644751446),(950,3383679),(952,1013428127551529110),(954,16644333695),(955,169328347684889),(956,3121473),(958,38387453493361538668937248),(959,80273342496889),(960,1153058407294894249),(961,3416405),(962,1589826199973699657),(965,436899746289098769),(967,15385039467768931754009),(968,127008023060630),(969,3449173),(971,1013428127148531847),(972,6789217058628868120709),(973,14228070484),(975,1153058409979388088),(976,16107118704),(978,10201538584),(980,89464237222577360865640473),(981,7933005284632488460420),(982,118210990096519),(983,4464621025928092917785),(984,3416373),(985,6641530497352715640868),(986,382843355278901268),(987,29319845709414272392757277),(988,959379434061930643),(989,29319587432472643843104788),(990,3514709),(991,1013428126947205273),(993,1753209),(996,31434358890913976117501960),(997,117658348363806),(999,6174449684),(1000,53329870954521),(1001,2531420),(1003,4169419053360532946964),(1004,10604191774),(1005,86871082541081),(1006,21542379540),(1007,7416311777694326096017),(1010,508962288934756377),(1011,6174523424),(1012,7932928713543084351635),(1013,1121520012944941192),(1014,702630816807034901),(1015,175929444081696),(1016,9150598491986426708088),(1017,3449161),(1019,3449129),(1021,3416156),(1022,67102393593621030745907342),(1023,53332488618016),(1024,9445746396616157946057),(1030,136899399024664),(1031,815238954265788563),(1032,8302025743298779676831),(1034,851279847053607069),(1035,53332018634777),(1036,175926021447709),(1037,16711139428),(1038,50583239565337),(1039,34088417493012),(1041,53332622934048),(1042,136353737015396),(1043,7248265248),(1044,7248150560),(1045,8301967182756440096913),(1046,3514697),(1050,1531279404817883209),(1052,10067435641),(1053,67101729398243836627697809),(1054,123709488226505),(1057,69521167628600769326006420),(1058,8855419053362740609158),(1061,1035947774888738918),(1062,72543150154257864512987270),(1063,1585320400316342304),(1065,2629913),(1068,896317491789316228),(1070,117661972291668),(1071,1445738495661514760),(1072,508960090381426720),(1074,141303955832982),(1075,13422764104),(1077,89464237222577360865640456),(1078,6789117977787798569108),(1079,5704687645),(1080,25502294117),(1081,126457260007496),(1083,3726625148993387438100),(1084,5704491028),(1085,6510067741),(1086,3726625148993387438105),(1087,4464621025928227135520),(1088,186922681409565),(1089,12819210398),(1090,127008694264015),(1091,123709756727494),(1092,14430027923),(1093,1117010915222388856),(1094,1121528813467541688),(1096,968375085693083784),(1097,127558852092039),(1098,72846082454832482526281868),(1099,15436030054),(1100,571986292955668500),(1102,9445746396066401747101),(1103,7416419867934143488133),(1104,8560302670631463428232),(1105,3481957),(1106,828750302635278469),(1109,99135754568056224505733137),(1110,101165137207431),(1111,127005942268039),(1112,1013429776953188485),(1113,62870636594538024132477063),(1114,25502064669),(1116,12349464726),(1117,228702579720224),(1118,968361341596369043),(1119,72846082459336082153635976),(1120,968373436358566035),(1121,1117018059497611305),(1122,12986944727088862855199),(1124,14362288214),(1125,9150589481488032718968),(1126,136354877923448),(1127,29058531360),(1128,66527433195552),(1129,1040455223679312073),(1130,67103463518287554891948182),(1131,12987016787981436035104),(1132,8301863588419735814289),(1133,10330505466592283009046),(1134,995412629462950021),(1136,1585320400853270560),(1137,1711493216954359892),(1138,1585320401322975249),(1139,9150553421901131186296),(1140,14430052487),(1141,122060220711071),(1143,279252316035719188),(1144,9150485859658302169097),(1145,4464580457792821952520),(1146,1071984270166909129),(1147,175925820129311),(1149,175930383753248),(1150,3539036),(1151,8117526773515532419205),(1152,9445746393866841956512),(1153,1040453574143320214),(1154,9445746393866841620625),(1155,10330505466592283009044),(1157,1860056472475123774),(1158,4685968442362444513312),(1159,1117010915222290462),(1160,3726656680787848798228),(1163,59243416400319521383055493),(1164,53332622442525),(1165,122408425186410819356295234),(1168,175930383523865),(1170,118211393167519),(1172,15101255839),(1174,1044949476249747589),(1175,70126110207823587592184006),(1176,14227923028),(1177,126454307217436),(1178,15436316700),(1179,126459139055716),(1180,15436906596),(1181,122060220735623),(1182,72845455265533977341075596),(1183,126458199531606),(1184,12986944728737324933137),(1185,118207835963539),(1186,614073875976916142143262736504),(1187,7933005276386017091719),(1188,2271892347914966736099684710367248),(1189,123709487833241),(1190,1711495417118883909),(1192,1261048029516054545),(1195,1071983720276877513),(1196,14430027929),(1197,9150490368207477612664),(1199,828750302635262087),(1201,1121527164670107745),(1202,55616491367525793297211525),(1207,74962108724252676436459620),(1210,1884281),(1213,990909029500035205),(1214,46733405192221),(1215,123709756727446),(1216,1013428127551135879),(1217,169330495365149),(1219,9445746397715132317841),(1220,99517547618454),(1221,14430101654),(1222,77380144848956864352092305),(1224,1040453574142976135),(1227,8302025738900263403679),(1228,127558852731015),(1229,118209849376921),(1230,828750302635253896),(1231,14906410433264178503712),(1232,8855247886883912065045),(1235,968373436022988947),(1236,8412399899736201928725),(1237,8560226109437932544153),(1238,8302034746649542385821),(1239,999917328065093785),(1240,72845344589573134576918664),(1242,74959267587872811111186552),(1243,11141300287),(1244,1035949974515990728),(1246,8264848494286016135264),(1247,105014904504479),(1248,702630817612669013),(1250,8892375602350102446216),(1251,175929443950609),(1254,1013411081899679892),(1256,8301863581822666064020),(1257,10939727924),(1258,1116980128896811128),(1259,1035908187637710935),(1262,89466672481051857104838697),(1264,9150598491985956544632),(1265,9150598490336890331256),(1266,9150598493085333971064),(1267,1121528813937500344),(1268,1121528813467279513),(1269,55617266207344130883035289),(1272,1013431426018943123),(1273,13577312604388730724400),(1275,74961702832839809687953528),(1277,15033172055),(1278,508946891745165329),(1280,279240770760900616),(1281,136905372737705),(1282,67101729398244386517729422),(1284,126454441107486),(1286,27917795376),(1289,9187383865151929393302),(1290,1261048029516038161),(1292,15435874391),(1297,25300475924),(1300,120410952949910),(1301,4464440851152645595156),(1305,1955517018993661739016),(1307,85770363478049),(1309,1080973870188404841),(1310,10201391128),(1311,15033376864),(1312,16643981415),(1313,13422616648),(1314,85771571437601),(1315,127008023060633),(1317,69826236375065),(1318,66527433236500),(1320,1116972980930379903),(1321,15368962132),(1322,136349240836228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa04315810b0ccd 0x24b40b8844509fe 0x141c001803702c2 0x258c26c84ef00ae) (w 0x11c02c848d000e 0x21e40b885c806f 0x1e440b082310315 0x136401b8087075e)) (q (w 0x13bc276896300ae 0x11c003848d0006 0x205c091400380b2 0xc2778057000e) (w 0x2e4085886c806f 0x40c3e787b30cea 0x21e1e9805703a2 0x7bc2f7817b098d))) (q (q (w 0x1cb426d80870d7a 0x13b4093802712c6 0x13bc01b863b0522 0x13ac3a28007091a) (w 0xe02c80470006 0xc42003c3330a85 0x239201bc00b11ba 0x13d402b40478f0a)) (q (w 0x21e27088aa80b3 0x24b2081c1a50f75 0x4442241179162 0xfb44f883e50247) (w 0x48e00a8122824f 0x48a097c1bf05b9 0x6fc097889d120a 0x59c045839a829f)))) (q (q (q (w 0x108a002c005109a 0x146405141558b6a 0x32c2a38a148147 0x1c2c001887282bf) (w 0x59e521870482c7 0x5c627688b511c5 0x1f431d89c70c2d 0x10ac165832100fe)) (q (w 0x1d1436d84af085e 0x5e625180030e9a 0x1f431889c70c21 0xea4190417b80fe) (w 0x1c4c1ee80cf02f6 0x13bc276842f00ae 0x170c0bc84fd0db6 0x17cc2f685810f26))) (q (q (w 0x58c27584a302e2 0x13f43ad41718006 0x5c40c5c74902f3 0x5c600189350006) (w 0x1c820dcc0030315 0xc0a0e3c66b0822 0x212c308831f00ce 0x104c20689c702f6)) (q (w 0x17cc33685810822 0x1cf425788711496 0x5c400184fd09d6 0x10c421784a30372) (w 0xb2c13440678f02 0x170c4e3842b0c2e 0x21c42f985ed0b02 0x1d342758745095e))))) (q (q (q (q (w 0xc3c0842f00ce 0x19e14784a30372 0x5ee03f82eb1355 0x5ec0dcca3d0c61) (w 0xa3c3c0842f0862 0xc0b184a300ce 0x146436d406782e2 0x19e001816700ce)) (q (w 0x59e00184fd0c61 0xbac2d084eb066d 0xa4c03f84a3037a 0xa40ae84c282e3) (w 0x16844ce800d01ee 0x1fc14984a30006 0x96415d400d84da 0x7040db86110cda))) (q (q (w 0x17cc2c0800d031e 0x5c432983dd0a1e 0x59c27e8713059e 0x13440b1800309da) (w 0x13fc2d88728801b 0xa4c0ae40f793d2 0x19e03380f682e3 0x340338a030c6d)) (q (w 0x19e232858a801b 0xf7416584eb0e8a 0x6f421986590642 0x1fc001874d0946) (w 0x1c7423489e90eb6 0xa426140f789da 0x128c00181cb0d12 0x1684509817100fe)))) (q (q (q (w 0x3431d89e901ee 0x1d22006c163080e 0x19ba014c00309fa 0x13f435a40f78006) (w 0xfb409741718006 0x6de12f801c82f7 0x21208bc8d3022d 0xd4a056c0ad003a)) (q (w 0x23c29980a5007e 0x5c435d40438086 0x5c620781e2814b 0x282071c0e300ad) (w 0xf7447e40a181d2 0x78e15080568397 0x15a0eac1d500ad 0xa2c02b41db83b6))) (q (q (w 0x3ae075805683e7 0x15a0fac27900ad 0x36c02b40ed81da 0x35e06b805681b7) (w 0x15a073c0e700ad 0x76402b41ff89e6 0x806143805683b3 0x15a109c28900ad)) (q (w 0x9b414a421f853e 0x8c640a80568447 0x15a11ac5d500ad 0x269c02b42459182) (w 0x9a613682a2848f 0x15a13ac7e900ad 0x262402b42798f32 0xa1e13689a084f7)))))) (q (q (q (q (q (w 0x15a144c80f00ad 0x9b40cf428b93d6 0x77613681dc833f 0x2ba02bc48900ad) (w 0xc389426d871e 0x38448b42958e36 0xa7e3ee87ee853b 0x72a150c6e50e85)) (q (w 0x27dc21f41cb8b02 0xa8e48089e1113a 0x9fa153c9070e11 0x3e431c42b78426) (w 0x25d415dc75d0ce6 0x56c27680b901b2 0x164444822905e6 0x23fa114c9290026))) (q (q (w 0xe1427b85bd02da 0x292a0b6c8e90452 0x9431c8347095a 0x1d7433986f70b5e) (w 0xb540ad84ed02da 0x8a44748929070a 0x2a426e851a82db 0x10d421b83210386)) (q (w 0xb1e520874a8153 0xe4c0e1851b0871 0x88404e80a90722 0xf1400f80250296) (w 0xb6c00583ad0816 0x24a427683430b5e 0x5b4114883d11d2 0x101c2fd85e4803f)))) (q (q (q (w 0x16f42768a50804b 0x7e11488e9003e 0x13e419884d10245 0xfa4276883d0fe2) (w 0x255a00fc01f07c6 0x70413c40a98486 0x5b60c286568297 0xcd2056c3970159)) (q (w 0xc3b541859236 0x169a0e1c4fd0e46 0x24fa110c3d308da 0x1cb2114c72b0006) (w 0xe7c29842438386 0xf82164c3d30f9e 0x1432166c403080a 0x2852113c2bf044e))) (q (q (w 0x1d8c2f042d58196 0x5ba16ec6e705b3 0x4ca170c08b01da 0xc02171c0630222) (w 0xc19688870896 0x1af427b80a485cb 0xb9e2d185d8814b 0x57a175c0cb01f1)) (q (w 0xd24354415f84d6 0x102c34042f1862a 0x185414688d885eb 0xbe612a8259014a) (w 0x1f2217dc2c90bb1 0x7bc052805d80ba 0x1e9431c42ff83ce 0xc3e40b871c8607))))) (q (q (q (q (w 0x1ef42f9894d0749 0x32c13885730a72 0xc561be831a8623 0x185210ac2150149) (w 0x44c13d427984f2 0xc663d583b8862f 0xc6e08381110ded 0x21e23e82d1010d)) (q (w 0x1a0a034c0690149 0x292083c003020e 0x292006c00d0d2e 0x93c2b442118422) (w 0xab415c82bf0552 0x62404b89b48553 0x14043154189831a 0xb3c31c418d823e))) (q (q (w 0x9e613c86f6863b 0xc7e30584fb0c29 0xc862fb81a5002d 0xc960d2819b0c79) (w 0x35c00b81930cb5 0x1b4300432981ce 0xcc631e865b0342 0x66400b806d0bfd)) (q (w 0x4f408283310326 0x5e0c7813712be 0xca407980450501 0x84c0c7801701d6) (w 0x5c08588ac802f 0x160c38640f38426 0x2e4075816d10f2 0x252c07981330fd6)))) (q (q (q (w 0x5c0858213031e 0x15c27d868081d7 0xcac012832f059e 0x101c07380d7064e) (w 0x5c07589cd024a 0x84c4e640178426 0x78202bc01701c6 0x7fc1458883040e)) (q (w 0x84c13d827f0502 0x15c00b8125080e 0x19cc0cc827881d7 0x13ec26a40f3831e) (w 0xc7c0cc87ca82db 0xb3c079816d00da 0x3ac089810f020a 0x38c09e80570426))) (q (q (w 0x5e109818f002e 0x15e00b819b13f5 0x15c33980031411 0x15e08982430216) (w 0x5c02b819b147d 0x44c08580570f96 0x18340d0864e80af 0x8413d828b148a)) (q (w 0x63c073813300da 0x5c09284070426 0xb3c39c40eb80ae 0x5c39d84f701e7) (w 0x29140848320820b 0x84c07180d7064a 0x41409b80eb002e 0x5e02b8213031e))))))) (q (q (q (q (q (q (w 0x15e3ec81950f4a 0x22c11a817f02c9 0xf601e853c81d7 0x26fc0ed885911d5) (w 0x1044122866104fe 0x41602b87c3023e 0x4143d281ab147d 0x6ac18e4105802e)) (q (w 0x3ce00b810501e6 0xe341c981270009 0x22c00e88950702 0x2b2002c09901da) (w 0x144ea85cd111a 0x45408d81eb0476 0x16159827d0132 0x275200ec0ed01d5))) (q (q (w 0x274c118801d059e 0x65431c4005800a 0x13f433a401d8ce6 0x740ca80030cda) (w 0x4140c780f3000a 0x59c00e40ad802e 0x3cc00280ad0c76 0x160c78017020a)) (q (w 0x664318818d0c35 0x5c31c85fd0006 0x1842056c005020a 0x47c001860b0a02) (w 0x2b40d387db0c2a 0x18ea002c105000a 0x3ae31c80ad82ce 0x14f2079c105002e)))) (q (q (q (w 0x20ec0c389e50122 0x1a7c04b81e9137e 0xa2437b4109872e 0x9fc34f89bf03b6) (w 0x42c45788cc8217 0x65416786730eba 0x16082800501e6 0x3ce32b819d0c71)) (q (w 0x14082c19d0a7d 0x3ca085c0170f4a 0x5c002810b015a 0x19640018932815b) (w 0x42c07980ad033a 0x3ca002c017000a 0x5c00281f3020a 0x140f980f30f4a))) (q (q (w 0x5c18140ad802e 0x1a8a079c00503e6 0x13dc30a41058eea 0x78c170410b8c2e) (w 0x1bda087c1891076 0x24f411882e1007a 0x278408789e50122 0xf61cb82851056)) (q (w 0x154c0c089e102d5 0x8c4047826503d2 0x43e1cb82b3137e 0x43c17089d50079) (w 0x225404889e4807b 0xe5c11881970132 0x27543fe81b68133 0x27844f2882b0136))))) (q (q (q (q (w 0x5a208ac39707da 0x45401e813f01b6 0x1f0c30a810f0132 0x2b400281f3031e) (w 0x41449480f3034e 0x10e201ec00503e6 0x4bc0914099881a 0x261a04cc1270132)) (q (w 0x2b40c780990826 0x140f9803d0a36 0x69c00281f30216 0x28fc39c403d81e6) (w 0x6ac00281f3007a 0x15c00e403d81e6 0x5c00281f3007a 0x5e16286d6800b))) (q (q (w 0x13ac01ec4f90ded 0x2662758a5480af 0x109a056c00313ad 0xb9c28240f3860e) (w 0x42e25080a4820b 0x2592087c1bb03bd 0x3bc01b41158376 0x3be036829c806f)) (q (w 0xbc208dc3d31291 0x32400c412388f2 0x4be14980a48033 0x2920b2c49f0149) (w 0x98c052416784c2 0x5b60eb80a482d3 0x2920bfc1d50149 0x124405241818946)))) (q (q (q (w 0x62624b80a4830f 0x2920c6c28f0149 0x974052419784ce 0x1e603c80a48343) (w 0x29203ec07d0149 0x1cc052407f80fe 0x1be03780a480e7 0x292032c0650149)) (q (w 0xa3405241b783b2 0x75e10080a483ab 0x2920ecc1eb0149 0x7bc05241df83e2) (w 0x1de03b80a483c3 0x2920f1c2090149 0x7b405241eb8416 0x7be10680a483db))) (q (q (w 0x7da052c20f0149 0x7e404141f183f2 0x2160fc80848107 0xfda0f9c1f90445) (w 0xbec28241f78796 0x8060f0845c83f3 0x13ec103c5fb0bad 0x279a104c125080e)) (q (w 0x1bda105c12f02ca 0x101c1038209015a 0x28c2fb40ad824a 0x17942e6849d102e) (w 0x9dc01e8599015a 0x179406581d110fa 0x15c2cb403d815a 0x60c282403d807a)))))) (q (q (q (q (q (w 0xc37b81d108f6 0x2b42f2803d0bc6 0xf404c8596807b 0x2b440b85e4807b) (w 0x14640c6850880af 0x59402b85f70133 0x1dfc37b85cd007a 0x15e52a803d8c3a)) (q (w 0x1dfc051c6f7059e 0x81e0df88be8307 0x292045c08b032e 0x60a052c1e1030e) (w 0x840f582098842 0x75403982088043 0x8260ea899a83d7 0x2340b3806f015d))) (q (q (w 0x83e0cb826c841b 0x6860b481a10449 0x9bc2b888a30e69 0x103c17a422383a2) (w 0x2bc01c80aa8477 0x6e00d81d28073 0xa0a0e9c0d50305 0x74a12ec1ed0242)) (q (w 0x44c09d81370d7e 0x9ca130c8a503a7 0x23744bd42638176 0x2de0a280b684cf) (w 0x138a0a2c1e10411 0x181c180426d8342 0xc08982910772 0x1eb44de42739316)))) (q (q (q (w 0x24ec0f842778272 0x25641ad804884f3 0xc024c5b10412 0x39c0db81f48413) (w 0xee01d85d084f7 0x7ba0f8c23f03e1 0x15a0f7c27d047a 0x8f600580150022)) (q (w 0x54008800b0305 0x1a403980568017 0x7b40908280802b 0x754448405783ae) (w 0x6fc0d9860080e7 0x17842a780508243 0x135a028c5df0b76 0x1e28589f3000e))) (q (q (w 0x4c004800f0305 0xbcc0c482008013 0x23c0b380ae801f 0x4742ab40138362) (w 0x2be17e81df00ca 0x9bc13888710035 0x89c34d874f0aaa 0x14e42c0847f032a)) (q (w 0x1b9c2ec87650bc2 0x16040ca87ee8037 0x164208ec5050bc2 0x6fe46283d107fe) (w 0x67a0efc113056d 0x14c16142018172 0x8fe1648a0c80a7 0x9be032806f0b99))))) (q (q (q (q (w 0x2342107c091041d 0x154379404f809e 0x23dc1ff804e84e3 0x17842c0848503ee) (w 0xe242ef85bb109e 0x2b607480ac809f 0x28544a880c701f5 0x1d3c10b856b04b6)) (q (w 0x153c3b282bf044e 0x17842ec82ab0b02 0x31e0ca85050d36 0x25d2074c9c10e39) (w 0x16f20fbc7a5028a 0x4ca10bc0d501c2 0x2382113c1d50226 0x1024079425b86d2))) (q (q (w 0x96c1d183c9074a 0x188c1d7875500a2 0xf4406585d90f06 0x23cc27b85df0b76) (w 0x7dc3cd85050196 0x59c021405190ce 0x9740f6804b137e 0x89c10b80af012e)) (q (w 0x2403c810d03aa 0x66c0d686750c2e 0x14427b863b031e 0x28da021c0510356) (w 0x10e028804309ee 0x13dc23781450c75 0x10e3cd88170086 0x26c0f484171409)))) (q (q (q (w 0x240d8811f0706 0x107c15483228097 0xc4a028c3f506da 0x9ca029c30b00a6) (w 0x75431c409b8226 0x78428a40f3831a 0x7560148758835b 0x28a0f6c4f10e89)) (q (w 0x210a0fbc0d90166 0x18e4072810d035e 0xdc45e8182844f 0x434059898b1452) (w 0x1df2059c63901ca 0x13a425f8367136e 0xfcc46584b9067e 0x110c189425b823e))) (q (q (w 0x209c2bd87f3061a 0xdcc28a82a50e4e 0x294026806f0c2a 0x264417480a302da) (w 0x5a43a1825b077a 0x18d408f85c109e2 0x61c05981ab03c2 0x11143398709119a)) (q (w 0x18d4051425b8012 0x19cc12d897b11d2 0xf1c3ae84450a3a 0x1c6c1ec8657083a) (w 0x6ec03940a387a6 0x173c24d861500f2 0x1d0c22f84af0dca 0x9763ac863909e2)))))))) (q (q (q (q (q (q (q (w 0x15e2139c4450eb9 0xa9415c84f10542 0xa2625788248507 0x1d7446682830359) (w 0x9740d582730ce6 0x6b63ac871b0e12 0x19cc4738791058d 0x28c0d6897b04e6)) (q (w 0xf4c1ec871b0cae 0xf4c38e40a3878e 0x28c12ec4ed035b 0x13b41e9829509fa) (w 0x13f412e40a38146 0x133c136425d852a 0xac44df83870972 0x28a413f800b0566))) (q (q (w 0x63408f83b91316 0x9b600481650006 0x150401987a91049 0x15446d812d0176) (w 0x1bd41d787f70a92 0x93c0c2403380be 0x23ec15f899f055a 0x1114019857b0b72)) (q (w 0x1bd43a881ab0eba 0x277409a40338e12 0xae41528113079e 0x2cc11340bb8336) (w 0x18540dd80bb0ce6 0x19fc2bc85590a4a 0x18e407284f10e86 0xc62019c7090066)))) (q (q (q (w 0x9cc33988e70c6a 0x1c6c32b803312f6 0x13b412e40338012 0xf4c1ec83d70066) (w 0xa52019c3c70146 0x982051c4ed1262 0x18ba0c2c1130522 0xb9207cc1c701f2)) (q (w 0x18ca0e3c519045a 0x1cc2113c2d510a6 0x8b6019873b0006 0x4bc104807f04ed) (w 0x26a407c42098226 0x186c0b9860081f3 0x3e607c81d101fe 0x11ac0e880cb03f5))) (q (q (w 0x1d343a286170c76 0xd1421f818f01f2 0x2c1c5817b086a 0x13ac0b88519038e) (w 0x3e600183c7075e 0x5cc38386b70c25 0x1a5c143863710ee 0x13ac49b40ff83a2)) (q (w 0x104407f881b0006 0x18c4175866c81ff 0x3fc001817189fa 0x1d6c0ca829e82e7) (w 0x3fc31d80cb0cea 0x28c1e380f902e6 0x6f40c240f9845a 0x26207cc22d01f2))))) (q (q (q (q (w 0xabc223409982ca 0xc494817081ff 0x13ac3f2874482cb 0x2640b2875b0c76) (w 0x251c4ce81828133 0xf20b2c07f113e 0x4ec09e811101c2 0x4bc0b28107002a)) (q (w 0x8b407c8099037a 0xf7449a40158146 0x5600a80030146 0x24842bc867f1049) (w 0x1c6c31c89290ce6 0x1d7400a80330e72 0xb3428b403d802a 0x15dc3b6845b097e))) (q (q (w 0xabc52589210672 0x1d4449481e10ce6 0x5439c86390dea 0x13f43a581870066) (w 0xf600a803d02a2 0x69c12c82891051 0x1d6428d814f0c2a 0x1c6c31c83c7007a)) (q (w 0x1d7400a80330e72 0x214c153403d802a 0x544664099857a 0x12c18088ea8147) (w 0x104408f868b0212 0xe44408404b8366 0x121c011808481f3 0x12c25b8097040e)))) (q (q (q (w 0x14440f48265011e 0x89c3a18615072e 0x6cc07c870910fa 0xcc39c83c70822) (w 0x540f9803d0c72 0x18e406582bb0012 0x278a011c015007a 0x89c025c61502b2)) (q (w 0x6cc21d82a30e12 0x200405440858822 0xb1c00e82af0132 0x1a5c3a180850ce6) (w 0x8c3ac851b04aa 0x32c0198739078e 0x8e00a8639007a 0x1852032c0650305))) (q (q (w 0x46a042c70902be 0x17e418685170696 0x25ba04bc26b0b0e 0x12fc04b82cb05a2) (w 0x5ac152823309c6 0x60c174813f0a2a 0x23c1de8021009a 0x14440f08013041a)) (q (w 0x104437a8751023e 0x65c1cb809f0e12 0x21405180af030e 0xcc39c81b301f2) (w 0x18e401e84d1078e 0xaec0048023002a 0x5401e86390196 0x1c244fe804a8027)))))) (q (q (q (q (q (w 0x10440d982a30876 0x32c0198739078e 0x146c3ac8639007a 0x3fa009c0150026) (w 0xf40098673003a 0x543ae80150c72 0x27410c819e8027 0x26c401c80ab0262)) (q (w 0x80444c40218122 0x2512011c24904ca 0x24401180390042 0x224c04140218ce6) (w 0x1d2c3a18957090e 0x12fc3d881350c8e 0x24342bc80b909fa 0x66410e8253103e))) (q (q (w 0xabc18d80210c2a 0x8ec3ae80930716 0x252c33983f3081e 0x83a010c5b1037a) (w 0x78c0f5402380f2 0x2e409a813700d2 0x8c30a8199103e 0x1d7404982af0636)) (q (w 0x16c433981bd0476 0x1ce4009894b0042 0x8e00a83c70066 0x1ce41e3851b029d) (w 0xf600a80230066 0x4d4230803f0105 0x134c05c870905fe 0x146c41488990546)))) (q (q (q (w 0x243425f84c10e96 0x1d7415783f3037a 0x66411d80930636 0x1ce4009894b0ce6) (w 0xf430a82590066 0x8e00a80230eb2 0xf609280f303a5 0x6f411d80930046)) (q (w 0xcc39c80131296 0x4e00985b1002a 0x3cc08988a50079 0x24a439c4023824a) (w 0x30c15d80150066 0x5400986570c72 0xfe4c1871a807b 0x104433982af11dd))) (q (q (w 0x145c1a880d08097 0x15443b681770062 0x2fc06681530aee 0x64c157881f1032) (w 0x1ce41f984110ce6 0xf409287510066 0x54009865707be 0x22ea009c03d0b62)) (q (w 0x7dc3a186e505f2 0xabc27e874b09e2 0x8ec33980a10326 0x1d72018c7590822) (w 0x1422009c0150026 0x51c11b40158302 0xcb417783148067 0xf6133807705b6))))) (q (q (q (q (w 0x6ac00988610e11 0x1d72034c7390eb2 0x16042dd842305ae 0x1d9c2f985f106de) (w 0x13c43a184af0a26 0x6ac37a87510026 0x108a041c7390eb2 0x16fc12888d71236)) (q (w 0x2162a6854f0afe 0x1843c185b706ed 0x14b408080010162 0x19c2000c02f0a76) (w 0x9442bc87830032 0x4b4094802f0002 0x50406581ab010a 0x1c6c3ae80cb0356))) (q (q (w 0x1d6403483050106 0x1bd43a88013075e 0x1f3a000c7390c72 0x18e432b80c30026) (w 0xbe40b871a8033 0x1d7439c851d04b5 0x400c8739005e 0xfcc48c40198c72)) (q (w 0x19cc08f83b700c3 0x1a60d5875d088a 0xee406e87b90065 0xf4474888b0306) (w 0xbc00480690cae 0x1ce431c80010032 0x7443e980b48003 0x4c32b84f10e86)))) (q (q (q (w 0x60a00cc0010c72 0x18d4474892504ce 0xcc22286728067 0x160402840338eba) (w 0x1ffc41185f306d2 0x4c3ae803d8a1e 0x1c240d586f50ea2 0x1a647b84aa80a3)) (q (w 0x18e400c803300a1 0x18e401780010e72 0x25fc00540018e72 0x2411240198ee2) (w 0xce0048230805f 0x1702028c009137d 0x2441d40838012 0x24e0048510810b))) (q (q (w 0x97a04bc00904ad 0x2403840998012 0x27e00487aa80e3 0x7ba050c0090341) (w 0x7244e240098012 0x42c0c18077042a 0x28e494867280ef 0x143c2f985811242)) (q (w 0x18e400080130eba 0x2a617981168003 0x4c07880490001 0x1c241b88657034a) (w 0x2024c7390eb2 0x12602480ab828a 0x1c6c27882410e85 0x1c241b880490f6e))))))) (q (q (q (q (q (q (w 0x195c0d287590026 0x232c4d740498e72 0xcec3ae84450ce6 0xbcc000807f0312) (w 0x13c43d8803e815f 0x9043f787430af2 0x12416380af034a 0xfe3ac86570e72)) (q (w 0xc600080310b61 0x33c000804b0b61 0x195c3ae80310e36 0x2ac1634031807e) (w 0x1bd4009803c807f 0x195c0d287090ea2 0xf63ae8739007e 0x24a433983570eb9))) (q (q (w 0xf601e86570026 0x4c2d883f31045 0x1ce432b81a50002 0x271416583a68093) (w 0xc4009810b00fe 0x7c38d86570002 0x1d0a025c03d0092 0x12c31f801903ba)) (q (w 0x44c28785f30a72 0x33c01880010026 0x12400f871b0cae 0x58437b4019807a) (w 0xe4400c86770cf2 0x4018803d0092 0x232c46a86808033 0x1fec2bc80688063)))) (q (q (q (w 0x6f4011403d8336 0x2ca011c0190002 0x43c04b4049824a 0x1e2c22a861507e6) (w 0x4c08680490e36 0xdc416380190002 0x3c2025c7390eb2 0x12c339819b06e2)) (q (w 0x1ce438480130eb2 0x434018404b807e 0x1c24111803e8063 0x14c0fe830c80d3) (w 0x13a417482cb06ce 0x12dc11783bd089e 0x1a0404283bf0286 0x14e12487511196))) (q (q (w 0x92402984b51319 0xd042ad80ee80a7 0x9940a4819f0dee 0xe3c04884e90132) (w 0x8fc1528031096a 0x14742f9853900a6 0x4340d7850f07fa 0x16dc2c3848b0182)) (q (w 0x1e2c30a89990592 0x4c39c87cf0172 0x400c80490e36 0x1d0c3ae82c7090e) (w 0x4024871b00d2 0xfc38482c70032 0x6ec05d40318096 0x19fc30a85790ab2))))) (q (q (q (q (w 0x39427887430f16 0x1c2400c80010026 0xfc01886730e72 0xb242db81be8093) (w 0x1c243a886f5007a 0x4c024871b0336 0xc4339803f0e72 0x2011c0230063)) (q (w 0x1de4367403d9296 0x19cc3ae82af0a1e 0xc40098023007a 0x22144f0403d8eb2) (w 0xc401e80230042 0x6616380190002 0xb1c00c8a470001 0x1cf200cc4eb0003))) (q (q (w 0x2010c46d08ea 0x2074389402389da 0x13f440e871c8063 0x4c0dc80030062) (w 0xc601180010006 0x8438985a70e79 0x1c7436c80668043 0x62c01084fd0e8a)) (q (w 0x4c27684eb0006 0x8600081630002 0x8428f818d0029 0x1f4450403d8002) (w 0x203201fc6170596 0x3da024c305001a 0x271c01f404b903a 0x15b43a2857900ce)))) (q (q (q (w 0x1d3438e80cb09d6 0xf400f80490096 0x40c080030026 0xa4000403d8042) (w 0x1c4a01ec03d0eb6 0x6ac14c84ed0f1e 0x13f400186310e7a 0xa1c488403f89d6)) (q (w 0x13ac3a080230e32 0x401e8013007e 0x1c7406587d68047 0x6ac275874509da) (w 0xf4011863b0eb6 0x1a5c49b40238002 0x401e800309d6 0x1a2a014c0010052))) (q (q (w 0x185c32c8675024e 0xa7c0d3819d032a 0x1c74065875b107a 0xa431d873b003e) (w 0x8e01e80210046 0x62c001800d1271 0x49418280030a3e 0x36097801509d6)) (q (w 0xc3a486970e79 0x191c3a24015801a 0xafc2bc84fd0f62 0xa440ae818f04aa) (w 0x8c00c8015001a 0x540bc80010042 0x6400080210046 0x1114136866c801b)))))) (q (q (q (q (q (w 0x26c27e80030e9a 0xfcc10b82c0802b 0x1cc2d88139031e 0x9c00a811311d2) (w 0x26c03f812f09da 0x21940f88280802b 0x44c148879f0f5a 0x26c00a80198006)) (q (w 0x193c3c98880802b 0x1c3c28782090bda 0x6400a820b09da 0x400680310136) (w 0x3639f80018026 0x2b2009c1e10105 0xb7c1cc401581b2 0x2340b68359005a))) (q (q (w 0x27200cc167041a 0x8ac04785330072 0x860b7819f04d2 0x2862000c0010485) (w 0x400685010006 0xe03780648003 0x364a083f30e65 0x62011c4f70001)) (q (w 0x24c137818301ea 0x185c4c886350362 0x6b44e3872d0cea 0x19641f984fb0036) (w 0x6ac3d7877710fe 0x14142f085810a72 0x28ec3ad874d0eaa 0x13e400083050046)))) (q (q (q (w 0x1e940008a3f0002 0x7e438e40198002 0x9543d040278002 0xe242f081ab119e) (w 0x451f80010032 0xa63d280008033 0x13ec00040198032 0x1b9c04a85e0805b)) (q (w 0x24a431e40318002 0x10e42088600807b 0xf409083eb029e 0x16044e3801b0062) (w 0x146c00086e70bc2 0x43e180010a06 0x8c16c871c8037 0x437380190036))) (q (q (w 0x1a1401181ec8033 0x437385d908fe 0xb7400040198032 0x81400c80230e3a) (w 0x437385d90eca 0x643d080008033 0x3200cc0010f4a 0x1c32006c1a906e6)) (q (w 0x6e000870f0086 0x438e81f90e75 0x121402a80808063 0x153c02f8305002e) (w 0x74413185610f52 0x41c485e10a72 0x16ec02d800c807b 0xc30b400d8bbe))))) (q (q (q (q (w 0x14140b4800d014a 0xac37080130c6a 0x1cb4182811f0cb2 0x1f4440b801b09e2) (w 0x1cec000874d060a 0xc494872c8007 0x28cc18487b48007 0x294c0658311039a)) (q (w 0x1be43aa80c70dc2 0x61c0018675032a 0x43a684d1060a 0x6ac01e81ec8007) (w 0x424280310e76 0x1cb433a80031252 0x9c2006c0230032 0x1d94102800d032a))) (q (q (w 0xe242f085d90a9e 0x641828003002e 0x427d80230002 0x43d2800109f2) (w 0x3629783b08007 0x2a009c9750001 0xfac0ad899702b2 0x7c37486670366)) (q (w 0x21bc38e400b8172 0x1cb40078974802f 0xc01680230e16 0x2c38e400f8002) (w 0xc011870b0196 0x1d1423d83f88017 0x1d1200cc00109e2 0x14144ba847b03ca)))) (q (q (q (w 0x43ad80df1446 0x6438e401b8e16 0x8c007801b0196 0x120452640038006) (w 0x3c001800b0002 0x3c0018481023a 0x6418740038002 0x8c00780030e76)) (q (w 0xe014800109f6 0xa005c8c90001 0x13ec009800b028a 0x1f0c000400b8002) (w 0x9fc0ec82b4801f 0x27a009c421016e 0x5d41e185af1286 0x9200cc5b10832))) (q (q (w 0xec4c58635006e 0x13c385401b9452 0x5f41dc898b0032 0xc089800b024a) (w 0xebc33a819b094a 0x1cec01380010e76 0xc03085b08033 0xc0728026803f)) (q (w 0xa600c873b004f 0x44c00088390029 0x3a408240158006 0xa4015c0150e3a) (w 0x439d80190172 0x4d400d80308033 0xc0898125035e 0x7a00cc0230032))))))))) (q (q (q (q (q (q (w 0x1cec00c8659034a 0x9c01540198046 0x8c39d80190172 0x19dc4ba40198002) (w 0x4940358075004a 0x44c00081bd026a 0x8200dc0190006 0x9411e89f10122)) (q (w 0x43c42180630436 0x16042d686170d42 0x6c38583890bc2 0x400581250cea) (w 0x6f4089813512fe 0x252c01180030032 0x16b200dc0030032 0x114a00fc00b0fba))) (q (q (w 0xe40208249136e 0x185c3508091014e 0x8c33a80b9003e 0x6f40e981310002) (w 0x2604088897f0022 0x35407081830032 0x26e2008c0030036 0x1efc208879705fa)) (q (w 0x3840c189810022 0xc00c801b01aa 0x1c7432381ec8023 0x7c2bc87ed0f62) (w 0x6e32c800b0346 0x19fc0f3855910d5 0x53414d8745050a 0x60c38e894309e2)))) (q (q (q (w 0x134031806d10de 0x2c3ef81350e16 0x704089897f0cb2 0x5400b401f8006) (w 0x196400d8617003e 0x4400c80230cea 0x4600180191296 0x423888970001)) (q (w 0xc08987910016 0x1214011870a8007 0x4400580010006 0xe02c8001801e) (w 0x7fa005c001059d 0x40ed400f8002 0x5600081f48023 0x39a00bc00101ad))) (q (q (w 0x410f40198002 0x7e00080328037 0x912010c0010469 0x417b40238002) (w 0x9e0008246804b 0x36a014c00104e9 0x4109402b8002 0xc600080e2805b)) (q (w 0x52a019c00101d9 0x40db40378002 0x1600080048073 0x5fa01dc00103ad) (w 0x418b403d8002 0x106000827a807f 0x77a021c00100ad 0x66402e40018002))))) (q (q (q (q (w 0xce01981828093 0x137a025c06f0115 0x243c13f404d84aa 0x195a027c2a5055e) (w 0xc38d405392fa 0x11a02bc4f700ab 0xd9c459404787aa 0x5c00c81030306)) (q (w 0x1e40da81330172 0x640c14059832e 0x44c03f8139002e 0xba00cc0430076) (w 0x9c00a829b007a 0x5e0208183002e 0xfc48182790501 0x440284027805a))) (q (q (w 0x47c011827f0306 0x60a008c0430076 0x6ec08a82e30eae 0x4089802d0062) (w 0x1643ac402f807e 0xad402382210c2a 0x7c14b82d10cae 0x6400b874b0e12)) (q (w 0xb43a18043028a 0x18e401f80010226 0x256c09c4017801e 0xf4c3ab80870e12) (w 0x1d0c018802f0c2a 0xfc0008113005a 0x5e00780170c72 0xa9400b887b0cad)))) (q (q (q (w 0x1c2200bc6390002 0x1d6441a818711ea 0x12fc25787830e96 0x55435385b709fa) (w 0xabc200852b07a6 0x1d0c00280110ce6 0x7844664019801e 0x1004339811f0502)) (q (w 0xec00c8657018a 0x13dc39c8017004a 0x5e3b5800f00ae 0x5a00cc02b0065) (w 0xb4c50040178016 0xae1ed83cd0646 0x55a00bc4ff002d 0x3e40c1892f05de))) (q (q (w 0xe440d98023135a 0x1d0a011c00f0f2e 0xce00784f70016 0x274201ec0450305) (w 0x1c6c02980318062 0xc089802d009e 0x3ac0058017000a 0x5201fc4f70486)) (q (w 0x60c05080390036 0x4a00dc01900ee 0x6e00c801b0232 0xe4424780a900e1) (w 0x10c01d801a8083 0x4c0c1401b802e 0x10c00c803b1116 0xae442f88b88027)))))) (q (q (q (q (q (w 0x12c00a88f1003e 0x13c00c80130072 0x5c01d80430036 0x5c02088cc8027) (w 0xbb41b58686802b 0x15ec11c876d0fe6 0x12410e890d0aee 0x66157803304a6)) (q (w 0x6e38486eb054d 0x6406484050019 0x5c20e86ef0d1a 0x1a1a00cc2af007e) (w 0x1db43f98517069a 0x159447d85770af6 0x17c07e80fb0056 0x242a00fc2af00f6))) (q (q (w 0x152c2a2811b069a 0xae01982d10256 0x7c3a3824b0989 0x17c019802b01f6) (w 0x342a5401f855e 0x32400f84050236 0xf341ed80190036 0x17c37a8017083a)) (q (w 0x13dc38482d1007e 0xabc3f3803300f6 0x1c6c00e8013002a 0x129401f81250006) (w 0x152006c4f70ce6 0x560c883ab07ba 0xfc339800d0cae 0x5a006c00b09ee)))) (q (q (q (w 0x1d2a006c00d1252 0x11f423587090082 0xfc092801d0026 0x13dc00b8033001a) (w 0x1c2423e80108027 0xc00984110046 0x342318033002e 0x54339400d89ee)) (q (w 0x5c00689290cae 0x8a400584f7007e 0x13dc0ea400d89ee 0x209a006c4ff001a) (w 0x12bc002803b009e 0x46007800d0e86 0x174c38d824d000d 0x15e42be80030eca))) (q (q (w 0x1ec46186f5009a 0x4412a8203000a 0x3c0068743095e 0x5c25284f70146) (w 0x13fc0e1800b007e 0x1c27c875c800f 0x46003874c801b 0xe410880090041)) (q (w 0x1f0a004c1e10076 0x1c0c3800908b2 0x1b74002869a8013 0xa04004827d054a) (w 0x34008803b03c2 0x1c3ae800f000e 0xc38e40098016 0x9439d400d800e))))) (q (q (q (q (w 0x46004800f000e 0x9c1f981ad0845 0x16ec31d80050226 0x1d1423d85050bbe) (w 0x3c00480070006 0xbc07483a08027 0x1c2c36c88ab0c2e 0x177c3c1882d0026)) (q (w 0x1cec31d85050bb2 0x11ec27d872d0022 0xc006875d0e8a 0xe0078009000e) (w 0xaf2008c04112e9 0x443ad82550396 0x196400082a5000a 0x3401681130062))) (q (q (w 0xf2009c009000e 0x185c0e080370052 0x79c009870b00ba 0x44c0008281054a) (w 0x13ec3968005005a 0xc3ae874508f6 0x60078009000e 0x4600380110e15)) (q (w 0x160400887ef0eb5 0x1d1423d85050bc2 0x3c0048007000a 0x167c10e83788023) (w 0x150429387ef038a 0x4ac09180bd006a 0x28ac04486a9039e 0x44343805f05a2)))) (q (q (w 0x1584416800501a6 0x17642ef85810a9e 0x431d85050bc2 0x13ec3968003083a) (w 0x1be43a2875d08f6 0x1c00680090eaa 0xb001e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h44 h58 h59 h62 h64 h91 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1013 u28 28),Z2392,Z3897⟩,⟨Z188,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2665,Z3992⟩,⟨(R Z538 u27 27),Z1814,(R u59 (R u57 Z3013 57) 59),Z4105⟩,⟨Z764,Z2046,Z3619,Z764⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1066 85),(R (R Z2456 u44 44) u64 64),Z3923⟩,⟨Z392,Z1543,Z2692,(R Z4015 u127 127)⟩,⟨(R u91 Z558 91),(R Z1870 u108 108),Z3317,Z4125⟩,⟨(R u32 Z791 32),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3707,(R u32 Z791 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),Z2541,Z3943⟩,⟨Z469,Z1659,Z2811,Z4037⟩,⟨Z647,(R u101 Z1936 101),Z3427,Z4144⟩,⟨Z821,(R u101 Z2304 101),Z3776,Z821⟩⟩,⟨⟨Z164,Z1220,(R (R Z2646 u113 113) u123 123),Z3968⟩,⟨Z496,Z1759,Z2907,Z4084⟩,⟨Z716,(R u101 Z1998 101),Z3515,Z716⟩,⟨Z932,Z2351,Z3864,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1023,Z2408,Z3907⟩,⟨Z193,(R u91 Z1423 91),Z2675,Z3996⟩,⟨Z543,Z1834,(R (R Z3103 u108 108) u123 123),Z4111⟩,⟨Z773,Z2050,Z3654,Z773⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1103 85),(R (R Z2461 u44 44) u64 64),Z3929⟩,⟨Z402,(R u32 Z1557 32),(R u101 (R u85 Z2736 85) 101),Z4021⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1891 101),Z3322,Z4129⟩,⟨Z795,(R (R Z2143 u44 44) u58 58),Z3713,Z795⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R (R Z2562 u49 49) u58 58),Z3949⟩,⟨Z474,(R u101 (R u65 Z1698 65) 101),Z2838,Z4041⟩,⟨Z656,(R u37 Z1959 37),Z3434,Z4150⟩,⟨(R u85 (R u65 Z862 65) 85),Z2330,Z3783,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z175,(R Z1229 u96 96),Z2650,Z3972⟩,⟨Z500,Z1765,Z2911,Z4088⟩,⟨Z720,Z2016,Z3525,Z720⟩,⟨(R Z962 u27 27),Z2366,Z3874,(R Z962 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,Z2415,Z3911⟩,⟨Z288,(R u91 Z1430 91),Z2680,Z4001⟩,⟨Z547,(R Z1842 u44 44),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4116⟩,⟨Z778,Z2054,Z3661,Z778⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1109 85),Z2471,Z3933⟩,⟨(R u1 Z411 1),(R u91 Z1591 91),(R u62 Z2770 62),Z4025⟩,⟨Z605,(R u101 (R Z1904 u69 69) 101),Z3328,Z4134⟩,⟨Z805,(R (R Z2192 u41 41) u44 44),Z3752,Z805⟩⟩,⟨⟨Z150,(R u32 Z1197 32),Z2594,Z3953⟩,⟨Z481,Z1726,Z2859,Z4046⟩,⟨Z671,(R u37 Z1974 37),Z3460,Z4156⟩,⟨Z898,Z2340,Z3828,Z898⟩⟩,⟨⟨Z180,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2656,Z3976⟩,⟨Z505,Z1797,(R u122 (R u121 Z2980 121) 122),Z4095⟩,⟨Z724,Z2028,Z3568,Z724⟩,⟨Z972,(R Z2376 u126 126),Z3878,Z972⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1060 85),(R Z2432 u127 127),Z3918⟩,⟨Z334,(R u85 Z1481 85),Z2685,Z4009⟩,⟨(R u91 Z554 91),(R Z1865 u108 108),Z3307,Z4120⟩,⟨(R u32 Z785 32),Z2058,Z3670,(R u32 Z785 32)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1142 21),(R Z2484 u108 108),Z3937⟩,⟨Z459,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2795,Z4030⟩,⟨(R Z615 u108 108),(R u37 Z1913 37),Z3339,Z4138⟩,⟨Z812,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3760,Z812⟩⟩,⟨⟨Z158,(R u32 Z1202 32),(R (R Z2641 u113 113) u123 123),(R Z3960 u127 127)⟩,⟨Z489,Z1751,Z2893,Z4080⟩,⟨Z702,(R u101 Z1988 101),Z3509,Z4162⟩,⟨Z923,(R u62 Z2345 62),Z3859,Z923⟩⟩,⟨⟨Z184,(R Z1335 u89 89),Z2661,Z3982⟩,⟨Z512,Z1808,(R u59 (R u57 Z3001 57) 59),(R Z4101 u127 127)⟩,⟨Z753,Z2035,Z3615,Z753⟩,⟨Z989,Z2388,Z3882,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1014 u28 28),Z2398,Z3900⟩,⟨Z190,(R (R u91 Z1392 91) u123 123),Z2666,Z3993⟩,⟨Z539,Z1817,Z3052,Z4106⟩,⟨Z770,Z2047,Z3620,Z770⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1068 85),(R (R Z2458 u44 44) u64 64),Z3926⟩,⟨Z396,(R (R Z1548 u96 96) u126 126),Z2693,(R Z4016 u127 127)⟩,⟨Z560,(R u37 (R Z1888 u5 5) 37),Z3318,Z4126⟩,⟨Z792,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3708,Z792⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),Z2553,Z3944⟩,⟨Z471,(R u37 (R u1 Z1666 1) 37),Z2815,Z4038⟩,⟨Z648,(R u101 Z1938 101),Z3428,Z4145⟩,⟨(R Z824 u96 96),(R u101 Z2317 101),Z3778,(R Z824 u96 96)⟩⟩,⟨⟨Z172,Z1221,Z2647,Z3969⟩,⟨Z497,Z1761,Z2908,Z4085⟩,⟨Z717,(R u101 Z2000 101),Z3517,Z717⟩,⟨Z933,Z2356,Z3866,Z933⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1029,Z2409,Z3908⟩,⟨Z284,(R u91 Z1424 91),Z2676,Z3998⟩,⟨(R u91 Z544 91),(R Z1839 u44 44),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z4113 u127 127)⟩,⟨Z774,Z2051,Z3656,Z774⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1104 85),Z2464,Z3930⟩,⟨Z403,(R u32 Z1561 32),(R u101 (R u85 Z2742 85) 101),Z4022⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1894 101),Z3323,Z4130⟩,⟨(R u32 Z796 32),(R u122 Z2160 122),Z3715,(R u32 Z796 32)⟩⟩,⟨⟨Z139,(R u32 Z1187 32),(R (R Z2563 u49 49) u58 58),Z3950⟩,⟨Z475,Z1712,(R Z2853 u127 127),Z4042⟩,⟨(R Z665 u69 69),(R u37 Z1960 37),Z3436,Z4151⟩,⟨(R u85 (R u65 Z868 65) 85),(R u62 Z2332 62),Z3820,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z176,(R Z1230 u96 96),Z2651,Z3973⟩,⟨Z501,Z1775,(R u122 (R u121 Z2974 121) 122),Z4089⟩,⟨Z721,Z2018,Z3545,Z721⟩,⟨(R u91 Z967 91),Z2368,Z3875,(R u91 Z967 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1040,Z2417,Z3914⟩,⟨Z291,Z1440,Z2681,Z4002⟩,⟨(R u91 Z548 91),(R Z1843 u44 44),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4117⟩,⟨(R u32 Z780 32),Z2055,Z3663,(R u32 Z780 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),Z2481,Z3934⟩,⟨(R u65 Z434 65),(R u91 Z1596 91),(R u62 Z2771 62),Z4026⟩,⟨Z612,(R u37 Z1906 37),Z3331,Z4135⟩,⟨Z807,Z2214,Z3756,Z807⟩⟩,⟨⟨Z151,(R u32 Z1199 32),Z2627,Z3954⟩,⟨Z484,Z1727,Z2860,Z4047⟩,⟨Z678,(R u101 Z1985 101),Z3467,Z4157⟩,⟨Z906,(R u62 Z2341 62),Z3829,Z906⟩⟩,⟨⟨Z181,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2658,Z3978⟩,⟨Z507,Z1799,(R u122 (R u121 Z2981 121) 122),Z4096⟩,⟨Z746,Z2029,Z3569,Z746⟩,⟨(R u91 Z980 91),Z2382,Z3879,(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1062 85),(R Z2434 u127 127),Z3919⟩,⟨Z335,(R u85 Z1487 85),Z2688,Z4010⟩,⟨(R u91 Z555 91),(R Z1866 u108 108),(R (R (R Z3312 u96 96) u126 126) u127 127),Z4121⟩,⟨(R u32 Z787 32),Z2060,Z3689,(R u32 Z787 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),Z2485,(R Z3939 u127 127)⟩,⟨Z462,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2801 u126 126),Z4031⟩,⟨(R Z616 u108 108),(R u101 Z1932 101),Z3357,(R Z4140 u127 127)⟩,⟨Z814,(R (R Z2221 u108 108) u123 123),Z3762,Z814⟩⟩,⟨⟨Z159,Z1205,(R (R Z2642 u113 113) u123 123),Z3962⟩,⟨Z491,Z1753,Z2894,Z4081⟩,⟨Z705,(R u101 Z1995 101),Z3510,(R Z4164 u127 127)⟩,⟨Z926,(R u62 Z2346 62),Z3860,Z926⟩⟩,⟨⟨Z185,(R u91 Z1375 91),Z2662,Z3983⟩,⟨Z513,Z1809,(R u59 (R u57 Z3002 57) 59),(R Z4102 u127 127)⟩,⟨Z754,Z2042,Z3616,Z754⟩,⟨Z1001,Z2389,Z3886,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1015 u28 28),Z2402,Z3901⟩,⟨Z191,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2667,Z3994⟩,⟨(R u91 Z541 91),Z1818,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4107⟩,⟨Z771,Z2048,Z3651,Z771⟩⟩,⟨⟨(R u65 Z66 65),(R u85 (R Z1075 u69 69) 85),(R Z2459 u64 64),Z3927⟩,⟨Z400,Z1553,(R u37 (R u21 Z2710 21) 37),Z4017⟩,⟨Z565,(R u101 Z1889 101),Z3319,Z4127⟩,⟨(R u32 Z793 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3710,(R u32 Z793 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2554,Z3947⟩,⟨Z472,(R u37 (R u1 Z1672 1) 37),Z2826,Z4039⟩,⟨Z650,(R u101 Z1941 101),Z3432,(R Z4147 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2325 u105 105) u125 125),Z3780,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z173,Z1224,Z2648,Z3970⟩,⟨Z498,Z1762,Z2909,Z4086⟩,⟨Z718,Z2009,Z3521,Z718⟩,⟨Z934,Z2359,Z3868,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1037,Z2412,Z3909⟩,⟨Z285,(R u91 Z1428 91),Z2678,Z3999⟩,⟨Z545,(R Z1840 u44 44),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4114⟩,⟨Z775,Z2052,Z3658,Z775⟩⟩,⟨⟨Z87,(R u85 Z1107 85),Z2465,Z3931⟩,⟨Z404,(R u32 Z1562 32),Z2753,Z4023⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1895 101),Z3326,(R Z4132 u127 127)⟩,⟨(R u32 Z797 32),(R (R Z2165 u105 105) u108 108),Z3716,(R u32 Z797 32)⟩⟩,⟨⟨Z141,(R u32 Z1191 32),(R (R Z2565 u49 49) u58 58),Z3951⟩,⟨Z476,Z1723,(R Z2856 u127 127),Z4043⟩,⟨(R Z668 u69 69),(R u37 Z1961 37),Z3437,(R Z4153 u127 127)⟩,⟨Z883,(R u62 Z2335 62),Z3823,Z883⟩⟩,⟨⟨Z178,Z1288,Z2653,Z3974⟩,⟨Z502,Z1791,(R u122 (R u121 Z2975 121) 122),Z4090⟩,⟨Z722,Z2022,Z3564,Z722⟩,⟨(R u91 Z970 91),Z2370,Z3876,(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1041,Z2421,Z3915⟩,⟨Z293,(R Z1446 u96 96),Z2682,Z4004⟩,⟨(R u91 Z550 91),(R Z1844 u44 44),Z3231,Z4118⟩,⟨(R u32 Z783 32),Z2056,Z3665,(R u32 Z783 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),(R Z2482 u108 108),Z3935⟩,⟨(R u65 Z443 65),(R (R Z1603 u96 96) u127 127),Z2791,Z4027⟩,⟨(R Z613 u108 108),(R u37 Z1907 37),Z3333,Z4136⟩,⟨Z808,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3758,Z808⟩⟩,⟨⟨Z155,(R u32 Z1200 32),Z2630,Z3957⟩,⟨Z486,Z1749,(R Z2881 u64 64),(R Z4049 u127 127)⟩,⟨Z698,(R u101 Z1986 101),Z3491,(R Z4160 u127 127)⟩,⟨Z920,Z2342,Z3830,Z920⟩⟩,⟨⟨Z182,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2659,(R Z3980 u127 127)⟩,⟨Z509,Z1800,(R u122 (R u121 Z2982 121) 122),Z4097⟩,⟨Z747,Z2030,Z3570,Z747⟩,⟨(R u91 Z982 91),Z2385,Z3880,(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1064 85),Z2435,Z3921⟩,⟨(R Z352 u69 69),(R (R Z1496 u89 89) u125 125),Z2690,Z4011⟩,⟨Z556,(R Z1868 u108 108),(R (R (R Z3313 u96 96) u126 126) u127 127),(R Z4123 u127 127)⟩,⟨(R u32 Z789 32),Z2117,Z3690,(R u32 Z789 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R Z2486 u108 108),Z3940⟩,⟨Z463,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2804 u126 126),(R Z4033 u127 127)⟩,⟨(R Z617 u108 108),(R u101 Z1933 101),Z3412,Z4141⟩,⟨Z816,(R (R Z2222 u105 105) u123 123),Z3763,Z816⟩⟩,⟨⟨Z160,Z1215,(R (R Z2644 u113 113) u123 123),Z3963⟩,⟨Z492,Z1754,Z2903,Z4082⟩,⟨Z706,(R u101 Z1996 101),Z3512,(R Z4166 u127 127)⟩,⟨Z928,(R u62 Z2348 62),Z3861,Z928⟩⟩,⟨⟨Z186,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2663,Z3984⟩,⟨Z517,Z1811,(R u59 (R u57 Z3010 57) 59),Z4103⟩,⟨Z760,Z2043,Z3617,Z760⟩,⟨Z1008,Z2390,Z3895,Z1008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1018,Z2404,Z3906⟩,⟨Z192,(R u91 Z1422 91),Z2674,Z3995⟩,⟨Z542,Z1831,(R u122 Z3091 122),Z4110⟩,⟨Z772,Z2049,Z3653,Z772⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1080 21),(R (R Z2460 u44 44) u64 64),Z3928⟩,⟨Z401,(R u32 Z1556 32),(R u37 (R u21 Z2716 21) 37),Z4020⟩,⟨(R Z586 u28 28),(R u101 Z1890 101),Z3321,Z4128⟩,⟨(R u32 Z794 32),(R (R Z2142 u41 41) u58 58),Z3712,(R u32 Z794 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),Z2560,Z3948⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),Z2829,Z4040⟩,⟨Z651,Z1957,Z3433,Z4149⟩,⟨(R u21 (R u1 Z842 1) 21),Z2329,Z3782,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z174,Z1227,Z2649,Z3971⟩,⟨Z499,Z1763,Z2910,Z4087⟩,⟨Z719,Z2011,Z3524,Z719⟩,⟨Z936,Z2362,Z3873,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1038,Z2413,Z3910⟩,⟨Z287,(R u91 Z1429 91),Z2679,Z4000⟩,⟨(R u91 Z546 91),Z1841,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4115⟩,⟨Z777,Z2053,Z3660,Z777⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),Z2469,Z3932⟩,⟨Z405,(R u32 Z1563 32),(R u62 Z2764 62),Z4024⟩,⟨Z593,(R u101 Z1898 101),Z3327,Z4133⟩,⟨Z804,Z2170,Z3742,Z804⟩⟩,⟨⟨Z149,(R u32 Z1193 32),(R Z2590 u113 113),Z3952⟩,⟨Z478,Z1724,(R Z2858 u127 127),Z4045⟩,⟨(R Z670 u69 69),(R u37 Z1962 37),Z3439,Z4155⟩,⟨Z896,(R u62 Z2339 62),Z3827,Z896⟩⟩,⟨⟨Z179,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2655,Z3975⟩,⟨Z503,Z1796,(R u122 (R u121 Z2976 121) 122),Z4092⟩,⟨Z723,Z2025,Z3566,Z723⟩,⟨(R u91 Z971 91),Z2373,Z3877,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 (R Z1059 u5 5) 21),Z2426,(R Z3917 u127 127)⟩,⟨Z331,(R u85 Z1475 85),Z2683,Z4008⟩,⟨Z551,Z1848,(R (R Z3235 u61 61) u64 64),Z4119⟩,⟨Z784,Z2057,Z3668,Z784⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),(R Z2483 u108 108),Z3936⟩,⟨(R (R Z455 u89 89) u105 105),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2792,Z4029⟩,⟨(R Z614 u108 108),(R u37 Z1908 37),Z3337,Z4137⟩,⟨Z810,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3759,Z810⟩⟩,⟨⟨Z156,Z1201,Z2639,Z3958⟩,⟨Z488,Z1750,(R Z2885 u64 64),Z4079⟩,⟨Z699,(R u101 Z1987 101),Z3500,(R Z4161 u127 127)⟩,⟨Z921,(R u62 Z2343 62),Z3854,Z921⟩⟩,⟨⟨Z183,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2660,Z3981⟩,⟨Z510,Z1801,(R u59 (R u57 Z3000 57) 59),Z4098⟩,⟨Z748,Z2031,Z3614,Z748⟩,⟨Z985,Z2386,Z3881,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1065 85),Z2444,Z3922⟩,⟨Z353,Z1532,Z2691,Z4012⟩,⟨(R u91 Z557 91),(R Z1869 u108 108),(R (R (R Z3314 u96 96) u126 126) u127 127),Z4124⟩,⟨Z790,Z2135,Z3691,Z790⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R Z2487 u108 108),Z3942⟩,⟨Z465,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2806,Z4036⟩,⟨Z645,(R u101 Z1934 101),Z3417,Z4143⟩,⟨Z818,Z2276,Z3764,Z818⟩⟩,⟨⟨Z161,Z1218,(R Z2645 u123 123),Z3964⟩,⟨Z495,Z1756,Z2906,Z4083⟩,⟨Z714,(R u101 Z1997 101),Z3514,Z714⟩,⟨Z930,(R u62 Z2349 62),Z3863,Z930⟩⟩,⟨⟨Z187,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2664,Z3991⟩,⟨Z519,Z1813,(R u59 (R u57 Z3011 57) 59),Z4104⟩,⟨Z761,Z2045,Z3618,Z761⟩,⟨(R Z1011 u28 28),Z2391,Z3896,(R Z1011 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
