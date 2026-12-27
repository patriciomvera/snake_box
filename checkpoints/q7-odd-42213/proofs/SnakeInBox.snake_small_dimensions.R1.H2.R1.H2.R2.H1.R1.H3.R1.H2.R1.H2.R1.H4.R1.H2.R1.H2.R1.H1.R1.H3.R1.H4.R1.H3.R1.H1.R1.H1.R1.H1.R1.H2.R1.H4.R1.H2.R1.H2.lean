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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (lf 86441664369572614550798358) (lf 8412670170696942895236) (lf 66527500754985)) (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 125905692598437) (lf 7315529805) (lf 16040911055)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 132505178546321) (lf 3187075)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 16711622837) (lf 123710025195735) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 18144022470673) (lf 127008023109831) (lf 136905372803303)) (node (node (lf 7379454317793767399558) (lf 15771877406) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15503581351) (lf 1695823) (lf 132507192074449)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 122609976533143) (lf 3326221)) (node (lf 828750302635278484) (lf 103916332548252) (lf 8265145767599913156766) (lf 3293515))) (node (node (node (lf 4764803079) (lf 15771762704) (lf 4764803079) (lf 4764803079)) (lf 6509830169) (lf 12101532530700077006856) (lf 8855486620552901755048)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 128105521160329) (lf 8781650092566125265038) (lf 1876149)) (node (node (lf 117110136348821) (lf 13422649416) (lf 117110136348821) (lf 117110136348821)) (lf 97318524493969) (lf 6241869909) (lf 3522847)) (node (lf 837756402579759250) (lf 21475344416) (lf 1153045214564843680) (lf 3490139))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 319523) (lf 876623) (lf 110016382146554406048989228)) (node (node (lf 44532435656713) (lf 13087604776) (lf 44532435656713) (lf 44532435656713)) (lf 1925295) (lf 101553901283135817486237712) (lf 25502253148)) (node (node (lf 10268893331) (lf 15772336214) (lf 10268893331) (lf 10268893331)) (lf 169328347742228) (lf 1008927827197329612) (lf 3309867)) (node (lf 121508719730829) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 122606218076303) (lf 56630151028807) (lf 62129454227497)) (node (node (lf 84122371432581) (lf 10940039198) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 7315628109) (lf 1974385)) (node (node (lf 29138736029715) (lf 15772057652) (lf 29138736029715) (lf 29138736029715)) (lf 15906218125) (lf 8855446076609906966672) (lf 3260675)) (node (node (lf 10330320810210796666888) (lf 16643981419) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973658265) (lf 15101321431) (lf 3227973))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (lf 2214846489) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 24740957921293) (lf 11275624488) (lf 24740957921293) (lf 24740957921293)) (lf 26940786647049) (lf 5436465167) (lf 141303419314353)) (node (node (lf 99516071190675) (lf 1925187) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 122060220711062) (lf 3277079)) (node (lf 1269787) (lf 4228341791) (lf 1585320401457348640) (lf 3244369))) (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (lf 123705863954589) (lf 128107132035271) (lf 1925227)) (node (node (lf 87420906365063) (lf 15302156388) (lf 87420906365063) (lf 87420906365063)) (lf 8560118005452542083208) (lf 44535523123217) (lf 991319)) (node (node (lf 7822230218758660702340) (lf 117661971955796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030833321) (lf 6510321741) (lf 3211559)) (node (lf 1286173) (lf 1597507) (lf 59930430971941) (lf 3318163))) (node (node (node (lf 40133852209159) (lf 136349643374616) (lf 40133852209159) (lf 40133852209159)) (lf 29140078370853) (lf 1679555) (lf 130307497500845)) (node (node (lf 114908697043081) (lf 123156577386536) (lf 114908697043081) (lf 114908697043081)) (lf 1417261) (lf 114912858284177) (lf 16040845503)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 1008927826794610844) (lf 3326257)) (node (lf 8117414157133615939724) (lf 125907840344261) (lf 127558852591782) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 7010483411371519295630) (lf 56629748359175) (lf 66528037642313)) (node (node (lf 110511187370117) (lf 13087522846) (lf 110511187370117) (lf 110511187370117)) (lf 8412526040113556504708) (lf 15906513101) (lf 62129722499121)) (node (node (lf 15944596496389) (lf 13423370312) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 186923151433748) (lf 3416479)) (node (lf 1261025489527668744) (lf 1531963) (lf 15101321375) (lf 3408201))) (node (node (node (lf 13221601413) (lf 9664225296) (lf 13221601413) (lf 13221601413)) (lf 6509830175) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 112709673787525) (lf 1597475) (lf 112709673787525) (lf 112709673787525)) (lf 10920940892388331929608) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (lf 3288703017) (lf 1558297154291458074) (lf 3473689)) (node (lf 87421711769747) (lf 1564859) (lf 123710025212065) (lf 3391829))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 88521223381137) (lf 1044949476249747652) (lf 1958123)) (node (node (lf 96217938911367) (lf 1335403) (lf 96217938911367) (lf 96217938911367)) (lf 876591) (lf 53331750395977) (lf 25233924200)) (node (node (lf 17044108140563) (lf 14227955796) (lf 17044108140563) (lf 17044108140563)) (lf 1080961229026328744) (lf 105180088500219139439820828) (lf 3424553)) (node (lf 88521223397525) (lf 1630403) (lf 1603338648727093284) (lf 3473761))) (node (node (node (lf 40133852209157) (lf 98966515908636) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969221) (lf 1794255) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 15771959336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3020201997) (lf 123709085556937) (lf 140753462083774)) (node (node (lf 10671546515) (lf 136354475212896) (lf 10671546515) (lf 10671546515)) (lf 12819161239) (lf 53332690001999) (lf 3473717)) (node (lf 34636831121435) (lf 125907571875973) (lf 62129454243941) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 8191210140627843072142) (lf 113812943986823) (lf 132506789404901)) (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (lf 11745435815) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 46730922074117) (lf 14362894422) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 120960574849172) (lf 3358983)) (node (lf 88520954912905) (lf 104466222637210) (lf 14967038159) (lf 3539273))) (node (node (node (lf 7231862348606289805445) (lf 117657408552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53328528777233) (lf 12101532530700077023300) (lf 136905372803241)) (node (node (lf 95118293049477) (lf 13423108168) (lf 95118293049477) (lf 95118293049477)) (lf 128104447402121) (lf 14966972615) (lf 2040037)) (node (node (lf 117108257235077) (lf 117661166649416) (lf 117108257235077) (lf 117108257235077)) (lf 7583703081) (lf 122060556427418) (lf 3490077)) (node (lf 120407060603027) (lf 1564831) (lf 1153045214564942032) (lf 3539285))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (lf 725166411895472272) (lf 1044949476249747592) (lf 7584194637)) (node (node (lf 927837191354310790) (lf 16643981347) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532077) (lf 62128917192777) (lf 140754200363192)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 20669964324) (lf 123709890928845) (lf 3162411)) (node (lf 121506840682645) (lf 55531042054213) (lf 1892455) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 116558702215196) (lf 40134926082057) (lf 40134926082057)) (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 16175194343)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 123709085556881) (lf 17248952545)) (node (node (lf 118208171532423) (lf 131956697071716) (lf 118208171532423) (lf 118208171532423)) (lf 104465954029718) (lf 52232641437727) (lf 3277119)) (node (lf 52231030431771) (lf 125908377182341) (lf 66528037642343) (lf 3539313))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 86441664369572614550765582) (lf 8412670172895966150788) (lf 57731273269289)) (node (node (lf 92919001325703) (lf 15771861020) (lf 92919001325703) (lf 92919001325703)) (lf 99517145063557) (lf 5436448781) (lf 16040911023)) (node (node (lf 84672462880915) (lf 125356405981236) (lf 84672462880915) (lf 84672462880915)) (lf 15906218149) (lf 132506252353681) (lf 3195139)) (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 12416524441) (lf 15101321435) (lf 3506497))) (node (node (node (lf 4630683653) (lf 83572547584016) (lf 4630683653) (lf 4630683653)) (lf 2214846493) (lf 127007486173319) (lf 132506789404873)) (node (node (lf 7379454317793767399556) (lf 131951999451166) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15503515783) (lf 5436465223) (lf 132507192074417)) (node (node (lf 46732801122309) (lf 15435874371) (lf 46732801122309) (lf 46732801122309)) (lf 12819226767) (lf 14899929286) (lf 3162383)) (node (lf 828746454143238280) (lf 103916332482716) (lf 1843297) (lf 3342667))) (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (lf 6509830161) (lf 114912455614661) (lf 9150634525732254580904)) (node (node (lf 43432789794823) (lf 15033172003) (lf 43432789794823) (lf 43432789794823)) (lf 6789194545579406164104) (lf 1712209) (lf 1745077)) (node (node (lf 6641530511650192507012) (lf 15772221512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 53332555767885) (lf 3178789)) (node (lf 981886983952629915) (lf 175926021586976) (lf 1153045214430625952) (lf 3178845))) (node (node (node (lf 13745036271623) (lf 10201423896) (lf 13745036271623) (lf 13745036271623)) (lf 1351843) (lf 876635) (lf 132507057823949)) (node (node (lf 44533509398537) (lf 109962437656616) (lf 44533509398537) (lf 44533509398537)) (lf 1532067) (lf 101553901350691461298487312) (lf 17248936159)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 1008927827197329564) (lf 3326251)) (node (lf 6936696433977169445004) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 122608365592731) (lf 43435608825863) (lf 66527500738633)) (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (lf 6641602578041397330052) (lf 7315496973) (lf 62129856946257)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 1744981) (lf 3293443)) (node (node (lf 1261025489527685140) (lf 16644923512) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280857) (lf 123710025162911) (lf 3293509))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (lf 53328528793625) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128485) (lf 6375989319) (lf 132506789224625)) (node (node (lf 117108257235091) (lf 1597547) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 122060220711062) (lf 3375385)) (node (lf 17044376608787) (lf 4228243487) (lf 12986944728738600452128) (lf 3293521))) (node (node (node (lf 79187223900077411688054791) (lf 10200834072) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88521357598865) (lf 114912455614601) (lf 893035)) (node (node (lf 113809185431687) (lf 15435874339) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034123400) (lf 62128917192783) (lf 843863)) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833297) (lf 6510321693) (lf 3227943)) (node (lf 10478164982626875818004) (lf 565315) (lf 59930162274341) (lf 3375457))) (node (node (node (lf 40134925950983) (lf 86871887822876) (lf 40134925950983) (lf 40134925950983)) (lf 55528357437477) (lf 1794253) (lf 1080994218402152620)) (node (node (lf 97317584773257) (lf 125355600674856) (lf 97317584773257) (lf 97317584773257)) (lf 3288703013) (lf 132506252353743) (lf 17181819102)) (node (node (lf 10268893319) (lf 15033262176) (lf 10268893319) (lf 10268893319)) (lf 12819308711) (lf 1826911) (lf 3375413)) (node (lf 8117414155484147122316) (lf 112713432342661) (lf 1071984270166769830) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 8191075032088930599054) (lf 98531217821735768159698950) (lf 66528037642281)) (node (node (lf 110512261111941) (lf 109961766567966) (lf 110512261111941) (lf 110512261111941)) (lf 1368103) (lf 14832738501) (lf 62129454063665)) (node (node (lf 29139004497941) (lf 14227767363) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 186922681532436) (lf 3449251)) (node (lf 88520954929301) (lf 4228341787) (lf 14967070935) (lf 3424585))) (node (node (node (lf 11074183301) (lf 13087408144) (lf 11074183301) (lf 11074183301)) (lf 2214830105) (lf 44535120453641) (lf 136904835899561)) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331913224) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 3288702993) (lf 14967087323) (lf 3490073)) (node (lf 102815008792731) (lf 12819325087) (lf 141302345490641) (lf 3424597))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 123705863938201) (lf 936859236700815496) (lf 1941613)) (node (node (lf 113810124955783) (lf 1925283) (lf 113810124955783) (lf 113810124955783)) (lf 10994736881380318609442) (lf 62127843418185) (lf 17249018089)) (node (node (lf 47830433718291) (lf 15772319828) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026328720) (lf 123709890978005) (lf 3457321)) (node (lf 86322065875085) (lf 1613893) (lf 13134568226422339960868) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 29140078338053) (lf 1925327) (lf 62129856897103)) (node (node (lf 7674638256168252850316) (lf 131952670539816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234853) (lf 132505178579145) (lf 15973728446)) (node (node (lf 118208171532435) (lf 126459138850916) (lf 118208171532435) (lf 118208171532435)) (lf 12752191654) (lf 53332690001951) (lf 3506485)) (node (lf 34636831121431) (lf 125908377247941) (lf 66527500755045) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (lf 8191210140077751713934) (lf 127008023060679) (lf 136904835916005)) (node (node (lf 110512261243017) (lf 125354929586206) (lf 110512261243017) (lf 110512261243017)) (lf 11342766215) (lf 14832738445) (lf 13577312605488242360368)) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (lf 11879702671) (lf 1761367) (lf 3383707)) (node (lf 101715631349909) (lf 103916399665309) (lf 122609976598687) (lf 3162443))) (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 6509830173) (lf 99135754491495030974873608) (lf 132506789159081)) (node (node (lf 112710479093893) (lf 14227767331) (lf 112710479093893) (lf 112710479093893)) (lf 128105521160357) (lf 16040714439) (lf 2040021)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (lf 62125695639569) (lf 1810525) (lf 3522845)) (node (lf 102815008776339) (lf 12819226783) (lf 1013431976714698912) (lf 3359063))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 1008894837821505680) (lf 1044949476249731208) (lf 7584194605)) (node (node (lf 26939175837705) (lf 16644333688) (lf 26939175837705) (lf 26939175837705)) (lf 1925293) (lf 53331750363153) (lf 25502253148)) (node (node (lf 47830836371463) (lf 125358687682646) (lf 47830836371463) (lf 47830836371463)) (lf 20669964308) (lf 123709890928797) (lf 3195179)) (node (lf 103914386137229) (lf 46734143692805) (lf 61029808136231) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88255274414894044026257412) (lf 1679437) (lf 132507192058063)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 132505178579089) (lf 141303956250849)) (node (node (lf 14429708439) (lf 136354743648356) (lf 14429708439) (lf 14429708439)) (lf 12752044182) (lf 12913153249393756520526) (lf 3350935)) (node (lf 52231030431767) (lf 8412670172896167502018) (lf 62129454243913) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (lf 87421577519247) (lf 1630279) (lf 66528037642341)) (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 125905424130181) (lf 6241755205) (lf 16040714415)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 12684992653) (lf 8855446076609906966728) (lf 3227907)) (node (node (lf 13745439023113) (lf 16107044971) (lf 13745439023113) (lf 13745439023113)) (lf 16711622825) (lf 123710025195679) (lf 3522881))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (lf 53328528793629) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 1155085) (lf 136350046027806) (lf 1155085) (lf 1155085)) (lf 8486285992611741450374) (lf 6376005711) (lf 141303419363537)) (node (node (lf 83418980840616371454885892) (lf 15436636262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 14899929238) (lf 3457297)) (node (lf 828750302635278472) (lf 103915929829532) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (lf 88521357631641) (lf 128106595147973) (lf 9150666052579047833768)) (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034123428) (lf 53331750412361) (lf 136354744402100)) (node (node (lf 7822122132367603810436) (lf 131954818023496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849681) (lf 6510321749) (lf 3227941)) (node (lf 981886983818403986) (lf 175926021586976) (lf 1876069) (lf 3211615))) (node (node (node (lf 22541129293831) (lf 15771828248) (lf 22541129293831) (lf 22541129293831)) (lf 1368227) (lf 12175328519692063703106) (lf 132507057823917)) (node (node (lf 82209907429036952849072136) (lf 116559507521576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925307) (lf 123709085573321) (lf 17248936127)) (node (node (lf 87421443301511) (lf 136353804124246) (lf 87421443301511) (lf 87421443301511)) (lf 12685090997) (lf 1008927827197264028) (lf 3178801)) (node (lf 8117288054694580748428) (lf 97926681115943859833552900) (lf 130857454854342) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 122608365592727) (lf 56630687899719) (lf 66527500738601)) (node (node (lf 110510650499205) (lf 98966650126366) (lf 110510650499205) (lf 110510650499205)) (lf 8412490009117514285188) (lf 14027432133) (lf 62129856716849)) (node (node (lf 29139004465171) (lf 136351522422836) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 51132995510293) (lf 3326211)) (node (node (lf 1261021641035644936) (lf 136355548954736) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614182553) (lf 15101321423) (lf 3211591))) (node (node (node (lf 10000375941) (lf 92368640737296) (lf 10000375941) (lf 10000375941)) (lf 2214846481) (lf 8486466157489704943750) (lf 136905372803301)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929636) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 1925315) (lf 99516339626131) (lf 99516339626131)) (lf 3288719377) (lf 1794139) (lf 3408153)) (node (lf 32437673631771) (lf 1432179320012783646) (lf 1585320401457250336) (lf 3342673))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (lf 123705863954585) (lf 128106595147913) (lf 909419)) (node (node (lf 96217938927759) (lf 15436374118) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034107016) (lf 53331750412305) (lf 205616728293462)) (node (node (lf 7822230220957885309060) (lf 125358553464916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030800529) (lf 6241820749) (lf 3260711)) (node (lf 10478164982626875817996) (lf 581699) (lf 1603340847951945796) (lf 3408225))) (node (node (node (lf 13745036271621) (lf 10940022812) (lf 13745036271621) (lf 13745036271621)) (lf 29139809902597) (lf 1925325) (lf 1080994218401956012)) (node (node (lf 6493974569610265067656) (lf 126455112319016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702989) (lf 123709085573265) (lf 17181819070)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 12819308695) (lf 53332690034775) (lf 3391797)) (node (lf 8117414157133615890572) (lf 125908377215173) (lf 130857387475110) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 8191210140627843104918) (lf 118211393167559) (lf 62129453998121)) (node (node (lf 92919001391241) (lf 116558836432926) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613383) (lf 15906480325) (lf 13577312605488510992464)) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 1531274456545656852) (lf 3514795)) (node (lf 84122774184073) (lf 12819341499) (lf 122610245099679) (lf 3457353))) (node (node (node (lf 13221666949) (lf 109960827043856) (lf 13221666949) (lf 13221666949)) (lf 53328528777241) (lf 57729796874309) (lf 128108474212521)) (node (node (lf 112710479126669) (lf 1597603) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222823) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (lf 7583703085) (lf 14832853147) (lf 3522841)) (node (lf 120407194837147) (lf 12819226783) (lf 141302345474257) (lf 3473749))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (lf 123705863938193) (lf 8560226109437932765320) (lf 7584194661)) (node (node (lf 113811198828687) (lf 16107044899) (lf 113811198828687) (lf 113811198828687)) (lf 1433773) (lf 62128917192781) (lf 17249018041)) (node (node (lf 17044108140551) (lf 131955623329876) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 123709890977949) (lf 3506473)) (node (lf 103914386186381) (lf 46734412161093) (lf 15638241477) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 13087506460) (lf 40133852274697) (lf 40133852274697)) (lf 55528894341157) (lf 1794243) (lf 62129856897071)) (node (node (lf 7674638256168252850312) (lf 136350717116456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234829) (lf 114912724066449) (lf 17249018097)) (node (node (lf 14429642899) (lf 15301697636) (lf 14429642899) (lf 14429642899)) (lf 12752191638) (lf 53332689936415) (lf 3522869)) (node (lf 52231030448159) (lf 117111747289221) (lf 57731273498697) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (lf 1318945) (lf 118210990497927) (lf 128108608659657)) (node (node (lf 7379382255801213173892) (lf 126454441230366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15503532199) (lf 15906480269) (lf 13577312604388730732592)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 52232641372183) (lf 3178761)) (node (lf 6789122479188201341064) (lf 103915996946589) (lf 14967038111) (lf 3195211))) (node (node (node (lf 1543577607) (lf 125353990062096) (lf 1543577607) (lf 1543577607)) (lf 2214797329) (lf 12101532526851584983048) (lf 136904835670185)) (node (node (lf 112711552966797) (lf 14228414548) (lf 112711552966797) (lf 112711552966797)) (lf 128105521225897) (lf 13893165199) (lf 2039989)) (node (node (lf 99516339626117) (lf 125357748158536) (lf 99516339626117) (lf 99516339626117)) (lf 7583703057) (lf 53332555817045) (lf 3359007)) (node (lf 120407194820755) (lf 175926021586976) (lf 1153045214564941984) (lf 3408215))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 1335331) (lf 630851) (lf 7315693645)) (node (node (lf 44531361882121) (lf 98967321215016) (lf 44531361882121) (lf 44531361882121)) (lf 1433763) (lf 62127843385361) (lf 3113068)) (node (node (lf 10256777031044682629126) (lf 126458199326806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 169328347742228) (lf 123709890863261) (lf 3244331)) (node (lf 121506572181645) (lf 55531042086981) (lf 131407277777095) (lf 3457381))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 99517413531813) (lf 5436448837) (lf 16175194319)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 132506252353737) (lf 141303889133792)) (node (node (lf 14429642887) (lf 15435915366) (lf 14429642887) (lf 14429642887)) (lf 12416622761) (lf 12913153249393756454942) (lf 3408193)) (node (lf 86440483642843358226989070) (lf 7822338331541218279556) (lf 62129454243881) (lf 3277175))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 105014032031895) (lf 47834058006599) (lf 62129454227529)) (node (node (lf 110512261111943) (lf 136349911810076) (lf 110512261111943) (lf 110512261111943)) (lf 99517413499013) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 15944596496403) (lf 12080472116) (lf 15944596496403) (lf 15944596496403)) (lf 15906349229) (lf 8265082710607389065360) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 16108052592) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711622809) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 10000343173) (lf 86871082516496) (lf 10000343173) (lf 10000343173)) (lf 18144022437905) (lf 8486466157489772093634) (lf 136904835915977)) (node (node (lf 15944059559941) (lf 11274616867) (lf 15944059559941) (lf 15944059559941)) (lf 1384489) (lf 7449747535) (lf 141303419363505)) (node (node (lf 86321931657363) (lf 876611) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 14430027926) (lf 3277077)) (node (lf 828750302635262088) (lf 1564735) (lf 1585320401457348688) (lf 3211601))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 88521357631633) (lf 110514274869385) (lf 9150666052578913616040)) (node (node (lf 9961593105863934074886) (lf 15301640227) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560081976655523119240) (lf 62127843434569) (lf 991335)) (node (node (lf 7822230220957885309074) (lf 136352864600136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318390276241) (lf 53332555767837) (lf 3309861)) (node (lf 981886983952621714) (lf 21475229728) (lf 59930430971973) (lf 3293535))) (node (node (node (lf 22541666164743) (lf 131951596797976) (lf 22541666164743) (lf 22541666164743)) (lf 1351717) (lf 1695949) (lf 132507057627309)) (node (node (lf 97316510998665) (lf 117659019165736) (lf 97316510998665) (lf 97316510998665)) (lf 1053944579064430754) (lf 132505178595529) (lf 17248805055)) (node (node (lf 10671562903) (lf 125359358771296) (lf 10671562903) (lf 10671562903)) (lf 12416622741) (lf 995415378645057692) (lf 3211569)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 130857454854310) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 122608365592719) (lf 47833655336967) (lf 57731139051561)) (node (node (lf 92919001325701) (lf 10603749406) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 14832771277) (lf 62129722695729)) (node (node (lf 46732801122323) (lf 13422362691) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 186923151433796) (lf 3350935)) (node (lf 1261025489527685128) (lf 1116994424494424216) (lf 123710025097375) (lf 3342663))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (lf 53328528793617) (lf 1646665) (lf 132506789388489)) (node (node (lf 95117487743109) (lf 548899) (lf 95117487743109) (lf 95117487743109)) (lf 10920940888539839889416) (lf 7449862223) (lf 9445818464107210014896)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 7583703087) (lf 6376104027) (lf 3424537)) (node (lf 50029859676187) (lf 12819325087) (lf 1585320401323032608) (lf 3375445))) (node (node (node (lf 10134560903) (lf 92369177608216) (lf 10134560903) (lf 10134560903)) (lf 123705863954577) (lf 114912455598217) (lf 1941739)) (node (node (lf 113810124972175) (lf 1925155) (lf 113810124972175) (lf 113810124972175)) (lf 483373) (lf 62127843434513) (lf 2039929)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 6241820701) (lf 3408169)) (node (lf 10478164982626875768844) (lf 1614019) (lf 1603340847951945764) (lf 3440993))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 55528894308389) (lf 1695939) (lf 1067481769849749676)) (node (node (lf 7674566190327676371080) (lf 11275165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 132505178595473) (lf 17181687998)) (node (node (lf 14429659287) (lf 131956428636256) (lf 14429659287) (lf 14429659287)) (lf 12416508055) (lf 53332690034719) (lf 3424565)) (node (lf 1302559) (lf 117111478853765) (lf 1908841) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 8191210140627843104910) (lf 127007486189767) (lf 66527500509225)) (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (lf 10847144907794593103878) (lf 13758931085) (lf 13577312605488510992432)) (node (node (lf 29138736029701) (lf 14362001475) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 1531274456545656852) (lf 3547567)) (node (lf 88520954929289) (lf 12685107355) (lf 14967070879) (lf 3490121))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (lf 2214830097) (lf 57729796874249) (lf 136905372803273)) (node (node (lf 112711552868493) (lf 13422362659) (lf 112711552868493) (lf 112711552868493)) (lf 128104984289447) (lf 14027448463) (lf 9445818463007429755056)) (node (node (lf 99516071190661) (lf 116561655005256) (lf 99516071190661) (lf 99516071190661)) (lf 3288670225) (lf 14967070875) (lf 3440925)) (node (lf 102814874558611) (lf 1564847) (lf 141302345474209) (lf 3490133))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (lf 123705863905425) (lf 1044945627757707400) (lf 62129722662957)) (node (node (lf 927837190414786694) (lf 16107462768) (lf 927837190414786694) (lf 927837190414786694)) (lf 1417379) (lf 53331750395921) (lf 16712016057)) (node (node (lf 47830836387863) (lf 136353669906516) (lf 47830836387863) (lf 47830836387863)) (lf 169328347742228) (lf 121510733455517) (lf 3522857)) (node (lf 121506572230797) (lf 55530505183301) (lf 1062977070777794724) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (lf 88253503491431971867082756) (lf 1925339) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 132506252353741) (lf 17249018081)) (node (node (lf 10671546503) (lf 15772450916) (lf 10671546503) (lf 10671546503)) (lf 12349390998) (lf 52232909938719) (lf 3211583)) (node (lf 34636696870935) (lf 125907840311429) (lf 57731273498665) (lf 3506545)))) (node (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 18144022470681) (lf 127007083520135) (lf 128108608659625)) (node (node (lf 7379454317793297612932) (lf 10604077086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127004935774343) (lf 8707854109071898083468) (lf 141303419363565)) (node (node (lf 46731190509573) (lf 15301640259) (lf 46731190509573) (lf 46731190509573)) (lf 11745419407) (lf 1540282755446259734) (lf 3178765)) (node (lf 720660063086346376) (lf 103916332548268) (lf 14966972575) (lf 3244363))) (node (node (node (lf 2617319431) (lf 126453501706256) (lf 2617319431) (lf 2617319431)) (lf 53328528744465) (lf 12101532530700077023240) (lf 9150666052579048063144)) (node (node (lf 918828892453707908) (lf 14362001443) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104984289417) (lf 16040714383) (lf 1876181)) (node (node (lf 117108525670533) (lf 126457259802696) (lf 117108525670533) (lf 117108525670533)) (lf 91882494582086001678942224) (lf 6510321755) (lf 3408159)) (node (lf 120409073901723) (lf 21475344432) (lf 9445746397716005126304) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 125354526933016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 303139) (lf 745549) (lf 7315693613)) (node (node (lf 44533509398541) (lf 11274838056) (lf 44533509398541) (lf 44533509398541)) (lf 1532079) (lf 62128917192721) (lf 3113052)) (node (node (lf 87421443301523) (lf 14362173526) (lf 87421443301523) (lf 87421443301523)) (lf 169328347742228) (lf 121510330736797) (lf 3260715)) (node (lf 121508719730837) (lf 55531042021381) (lf 131407277777063) (lf 3506533))) (node (node (node (lf 92918464454791) (lf 125354795368476) (lf 92918464454791) (lf 92918464454791)) (lf 95119098552453) (lf 6241787981) (lf 16175194287)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 123709085524113) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 15772467302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622745) (lf 12913148743045081579550) (lf 3440961)) (node (lf 86441664234464075638292494) (lf 8412634141899923931268) (lf 66527500755017) (lf 3309943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x263e39788070f9d 0x4f4143839d06d1 0x4f414183689323 0xbfc18081e29327) (w 0x1c4c40c86da932b 0x181c2e987db132f 0x5a4ccc65507b2 0x1f624cdc0850122)) (q (w 0x1eec28f47d9902e 0x26760c7872b0e36 0xd6a4cfc5730a3d 0x166429149a18236) (w 0x269641087ba9347 0x1f344d3c8171029 0x16a44d5c6db1353 0x125c24981ea935b))) (q (q (w 0x26be19380d683d7 0x7940f68397038d 0x163c2c284789363 0x26d60b485249367) (w 0x26de0d8812d03c5 0x26e60af8165002d 0x26ee2c384150a51 0xd6a4dec9a70fdd)) (q (w 0x55c4cf49bf8226 0x1d363f5874c933f 0x1df24e0c24d0349 0x20443ce49c3902e) (w 0x271e41087ca938b 0xe2e1c4838b11e9 0x14924e4c8070edd 0x23fc44689cb8b3a)))) (q (q (q (w 0x273e1dc8378939b 0x18f436c49d1853a 0x27561dc837493a7 0x1f344ebc8170f61) (w 0x271e4e387ba93b3 0x106c4edc29d0bd1 0x277e20d85e893bb 0x216c42b89dd109d)) (q (w 0x1f543e949e190c2 0x16b44f2c78313c7 0x27a64e1876c93cf 0x27821abc357077a) (w 0x218442b884f0c56 0x27ae20d852693c3 0x1cdc4f6c8070f65 0x149239bc1cf0a2a))) (q (q (w 0x205c3e649ef8b16 0x23741c6890c93e3 0x1074294438b8716 0x259a4fac58913e7) (w 0x18dc36c49f78be6 0x27ee1f3851893f3 0x170a4fec2450425 0x1c5439c49ff89fa)) (q (w 0x1d843e487a08e73 0xdda500c2d308ca 0x107400b4a038536 0x281e13e8368940b) (w 0x1d8e169870f0ec5 0xde2504c41d0a4d 0xe9c1e24a0b8536 0x283e2ce89b4941b))))) (q (q (q (q (w 0x28461bf838311b9 0x1162509c38310dd 0xb9a50ac457091a 0x205c3b64a1785ee) (w 0x236c49a80169433 0x1edc3ea8772926b 0x1ed250dc51306ba 0x16ba50ec7dd0fea)) (q (w 0x4bc28c4a1f93b2 0x217a510c3e70abe 0x17aa511c8670c0a 0xec41734a25853a) (w 0x28a64f483c6944f 0x2812515c7d50f6d 0x9941644a0587a2 0x201c4024a2d84c6))) (q (q (w 0x27ca518c77f145f 0x1d8416949f38b02 0x9342c885c08ec3 0x18ac14f82ca9467) (w 0x28de14e8376946b 0x12e4299849308f1 0x14e251cc5c10b86 0x224400b41b98372)) (q (w 0x5b40b188919112 0x26e444b4a3b82d2 0x28ee51d88c11232 0xdda51ec54b039d) (w 0x58400b4a3f84ca 0x105c49c4a4182d6 0x272440c4a438842 0x1b7c523c35b148b)))) (q (q (q (w 0x292e089854b1493 0x1b7a526c8071031 0x29461b08a4f948a 0x1b7a529c6550dc1) (w 0x157c4fd4a558a96 0x29664f4835a94af 0xd6252dc097033d 0x8741e34a5d949e)) (q (w 0xe044284a5f8652 0x49c00b4a61870e 0x270c40a4a638262 0x1d3a533c3c114cb) (w 0xab4534c76d102e 0x9bc19c860906b2 0x2916522835894d7 0x266c536c131034d))) (q (q (w 0x266a520c1611482 0x29040d281a1024e 0x1d44403877e9337 0x29be40787589483) (w 0x1c7a538ca59078d 0x29be05582d314de 0x1e4a539c2311091 0x29de3e78a75900e)) (q (w 0x10fa53cc5ad087e 0x208a53dc7130f26 0x1fec3824a7d80ee 0x2a06001875d14ff) (w 0x1e7a541c8070ea1 0x29fe232800314fe 0x1b7a542c6530db9 0x2a263888a87902a)))))) (q (q (q (q (q (w 0x16bc545c9a90dbd 0x1c4440a86dc951b 0x2a463fd879e951f 0x1ecc38988190dbd) (w 0xf6454ac50f1527 0x1ae442f8545152f 0x1ec440b87909533 0x1aec54c88589537)) (q (w 0x27664ec850e9533 0x1c3254ec26f0ba1 0x203c3cd470d8e1e 0x143a387c4650e3e) (w 0x1e4438fc7110f62 0x8c44ea8848953f 0x2a8628f85a9029e 0x2a842b983b91091))) (q (q (w 0x1c6c38887bb0f9a 0x1bcc36f8813102a 0x216c2f185450daa 0x216454c88570836) (w 0xab254cc4050d76 0x2a963048aa384de 0xf64553c6b910bd 0x2662554c857152a)) (q (w 0x217c4278aab84de 0x1af435c829d10a2 0x1bd443386bb10b2 0x1eec3e68aa0955b) (w 0x204c40a871b0e22 0x106c42d86d50dbe 0x15ac2028aad10ae 0x1aec42c85451532)))) (q (q (q (w 0x151c09085109533 0x27c64f8876c9543 0x143a556c9a90b5d 0x2064389c7130f66) (w 0x9bc30785d0955f 0x16a44f283c09563 0xe9c1dc88490462 0x151437586ed0ad6)) (q (w 0x2a6435d88590bc6 0x1c543b989a09533 0x2ad62888ab38f6e 0xd6a55bc11b0a8a) (w 0x2aee38a8ab98ee6 0x2afe2888abd8f6e 0x27c41ad4ac18236 0x299e53386de93e3))) (q (q (w 0x2b0e1ad89e90781 0x11e2562c4d90b5d 0x1ad435784b10cce 0x2a2c2d44ac787a2) (w 0x2b2e1b586ec9593 0x2b3635a82fd0d59 0x8ac4cf89c70b51 0x178456586d8959f)) (q (w 0x2b343374acb8bc6 0x299436e466f8d5a 0xd42569c3c715a3 0xce41584ad5856a) (w 0x10fc3cb87150eaa 0x1b7238ac61509b2 0xca41e347558cb6 0x1e5e3ea879695af))))) (q (q (q (q (w 0x63a39ac7170e69 0xf642874ad9829e 0x2b7608a887095b7 0x1b6c28b89ed1031) (w 0x2074515851095bf 0x2afa571c6df15c3 0x1c140014ae58a8a 0x1ae44ad47058e0e)) (q (w 0x2b9e307843c8e0f 0x1e43078a9f0879 0x2ba632986da953f 0x2512575c1b30429) (w 0x63a576c93d0caa 0x1e45734aef80e6 0x23ec1ec890295cf 0x2bce2a2850e95e3))) (q (q (w 0x2bc2243c4870db5 0x151456086b90d7a 0x1c5c3ab4af58836 0x151457a8a948eaf) (w 0x185421f4a959532 0x2bde03c8af589b2 0x1dd257cc11b06b9 0x2a041694afb8e2e)) (q (w 0x2bf656088dc9503 0x2bfe38887b10a21 0x2c0e2d78b018f9a 0xb4a582c4d90871) (w 0x265c3d9475d8eba 0x2b8657086da8f67 0x1e7c2324b078a8a 0xe741cd82e68f3f)))) (q (q (q (w 0x2c2653286e08737 0x1f443f9c7f50fe5 0x2c362d7869d1617 0x205638888150db5) (w 0x181c2d78a770871 0x14e253bc4d907b2 0x1492587c597036a 0x1840c84b11829e)) (q (w 0x2c561ec85129627 0x2c5e3b688170e59 0x1d3a58cc7d90f21 0x1c5c3fc4b1b8fb2) (w 0x27a38bc7850d3a 0x1fd43ca4b1d8052 0x2b7258fc7310f2b 0x2c7c0c84add8236))) (q (q (w 0x82610480ec9643 0x20b2591c77f0789 0x2bd2592c07900ea 0x16ba590c0791642) (w 0xdd2593c191131e 0xf4c2894b298702 0x2cb64eb872c9657 0x1bfe38086ff0005)) (q (w 0x1d4a380caff0e59 0x2cbe39887538fea 0x1eec598c14f0a3d 0x1f2c446871b13aa) (w 0x223238dc5a9159e 0x15cc37987bb8772 0x2adc120871b0ad6 0x1af42a285e3080a))))))) (q (q (q (q (q (q (w 0x2b0447f471b8daa 0x1c6e35e85450e36 0xf1c567ca890ef9 0x1444596818a9667) (w 0x2cde2cb86f2966b 0x2b2c54a871b1531 0x2a560da84788e37 0x1dfc397c8070e5d)) (q (w 0x62a59dc18b1673 0x270c3d84b3d820a 0x1c443b6835a9387 0xf1c59c818e8e23) (w 0x2cca59fc0790edb 0x1bd44aa4b418a96 0x2d1626c8a8c9687 0x19545a3c6b91299))) (q (q (w 0xce45694b498e36 0x1c6c14e88e50482 0x1bca54ccb491532 0x1b541ba4b498772) (w 0x2d3608b81909697 0x1c6c5658a991685 0x9bc30782ae8e37 0x1c6e35d871a9533)) (q (w 0x3ca5a1c1b103cd 0xe9c5614b4f8166 0x2aee55d873296a3 0x271c2d64b538316) (w 0x2c7c0c749c78a3e 0x2d561a580f2963f 0x40a5abc3f90a31 0x2d6e0978b598362)))) (q (q (q (w 0x2d7617383b30de5 0x3ba5afc9e50b5d 0x6d40f34b618112 0x151c50f8aa096c7) (w 0x2d9e0908a4896cb 0x2b2207fc0ff0425 0x8ec5334b698462 0x4845724a678a96)) (q (w 0x2dae2a28b6895cb 0x15145b6c57316d1 0x1b8434883c696df 0x266e1c3899a96e3) (w 0x116c1e98aaf16e1 0x137c49c8839012e 0x1f342d784c309b2 0x8c454388170efa))) (q (q (w 0x1c6c2f08b6f12c6 0x1f12543c5450dea 0x27162bf8465138a 0x69a5b8c31f01d9) (w 0x2b45b04b73870e 0xe5e1cb839e96eb 0x3cc0f681e505f2 0x39c56a81a696ef)) (q (w 0x1bca073c6f5062e 0x2aac4454ad58762 0xe7c0f381b11136 0x39c07a809515aa) (w 0x5c5bb80b30d72 0xd541328a6316ea 0x25438a886e81cf 0xbec5ae471580c2))))) (q (q (q (q (w 0x1c5407a80ef062e 0xa4c073886b062f 0x8ec10e854504ca 0xee40b382188e2b) (w 0x12f42b08715104e 0x119c23884b90962 0x1014217842908e6 0x142c2d1805d07a2)) (q (w 0x35a38ac243043a 0x26c0d34a63863e 0x266c41a4aab871a 0x1c6c1e88265104a) (w 0x2d76121823b043a 0x2dde1e882651335 0x25c5b98105157d 0x84a5b9c5450e36))) (q (q (w 0x2dd400b89b90362 0x84e25c84b1097a 0x2dcc214889310ee 0xf44132871516ba) (w 0x1c6c54385e300ba 0x84a38ac23b043a 0x2ddc214421387a2 0x228c42189b98426)) (q (w 0x8ec1218715110a 0x1741e88265043a 0x1c5654386f50e36 0x92c1288ae510d5) (w 0x2d925aec71b16e6 0x228c449886b09b2 0x228a5b9c24b04a2 0x224a5bbc8850426)))) (q (q (q (w 0xf44132821301ce 0x12f425884b900ba 0x21ac18b887681cf 0x2dcc5728b7701ce) (w 0x12e425884bd0ac2 0x10a4239846708e2 0x1014132829316ba 0x168c2f1805d07a2)) (q (w 0x1bd454385450a16 0xf0a073c7150e36 0x207436f4213867a 0x2d12572c7d5062f) (w 0x1e0c1e34b5d8a8a 0x2dce2d787d30faa 0x2d7441a833d09be 0x1ae44bc4b5d8a8a))) (q (q (w 0x205c3d8850f07b2 0x251426d85af0f9a 0x1ec62a28b5d1086 0x266a40bc337078d) (w 0x1edc5508885048a 0x99445183170faa 0x209a18bc54507a2 0x16bc2b584df1692)) (q (w 0x2b942a287d30b52 0x1c5407387b1062e 0x1bd454385450bc6 0x2a945a340e78e36) (w 0xf1c3bf88070ea2 0xc5e19c86bb0462 0x225438ac16713a9 0x255414e88e5062e)))))) (q (q (q (q (q (w 0x1b5438d82930d76 0x2d2a073c0e70dea 0x1b5629083178dce 0x1b543a8c16f0a49) (w 0x1ec61188a768dab 0x39e38d86d501cd 0x283c48187b11119 0x23ec37a890b0d72)) (q (w 0x298236ac5450d7a 0x101436a47b18302 0x1ede35d88fc8dab 0x1c6c20d86bd0daa) (w 0x26e441746d581ce 0x8ec121888d10e2 0xf44132821d0462 0x2074529499b80ba))) (q (q (w 0x1f4c35c87d51206 0x1bca3e9c5450b52 0x23f44cd87d30ad6 0x15cc44683b90d76) (w 0x1bd4485899b0fa6 0x1c6c35d88fd0bc6 0x1af407386d511fe 0xe8416c83a481cf)) (q (w 0xe961c386d88743 0x39e073871b0bc2 0x1b5629d821d0b7d 0x1b7238dcab30a25) (w 0x266e08d87d3948e 0x46c38d49b98caa 0x12f454a471b87b2 0xf444d98219042a)))) (q (q (q (w 0x2a1e2c585ba94ef 0x1b8254ac4b10b75 0x2a961ec8aa1955e 0x2402557cb3b078d) (w 0x1ae435e896714d6 0x2b2c37b86f512de 0xf1a535c29301ce 0x153c5b34ae58466)) (q (w 0x2d7632a8aa49677 0x153c32a83d915bd 0x195436e4b77822a 0x201c3ed85cc96f3) (w 0x1b745bec81916f7 0x2aae1228aaa96ff 0x23a23b7c9970edd 0x2b2c37b8a6b053a))) (q (q (w 0x59c1ba499781ce 0x1dd41ae4a6b870e 0x153c57147758f0e 0x1ad424886ae9597) (w 0x2e0e18f80d89703 0x18541588b2f0321 0x1e41584b8580f2 0x4c007817e970f)) (q (w 0x2e2e2a785109713 0x35410b4b8d822a 0x2e4606680f4971f 0x2e4e0d681af1401) (w 0x5fa5cacb2d0311 0x7b25cbc007000a 0x2a6c2204b998166 0x1b7452687da9537))))) (q (q (q (q (w 0x2e762c385229737 0x149a5cfc5810a45 0x5d449a4ba182ea 0x1e403988349747) (w 0x2e9e2c886ee974b 0x2b2a5d4c7010311 0x1741bb4bab822a 0x159c2dc4bad80b6)) (q (w 0x2ec640387f0975f 0x6925d9c31d0549 0x2eb45d94bb580a2 0x5bc293837706ea) (w 0x2ede090835e9767 0x1f6a5dcc4f10b85 0x18dc4c347db900e 0x28742e648079286))) (q (q (w 0x2ef60d781ca9777 0x23e448489b31119 0x2efe2c585c09367 0x2ecc5e0c16f147d) (w 0x13ac2c385c09767 0x13dc2ae85c29787 0x16042aa85bc978b 0x24dc31b8954978f)) (q (w 0x2f2e0488a6c9793 0x1baa5e6c4050bd9 0x1dc45db4bcf8ce2 0x149c2f08376976f) (w 0x1f725e8c16f0bc3 0x9c0d04bd38fea 0x14ec28c4bd5834a 0x1bec31086d897af)))) (q (q (q (w 0x1e4e5d8879297b3 0x2edc3fa87dd1561 0xdca3eec26f07b2 0x29344024bb78542) (w 0x2f6e0d98398949b 0x2f76013802906d1 0x2f7e30b8601127d 0x17a250bc319142d)) (q (w 0x34410c4be180a6 0x1b6c4de869c97c7 0x1c363868002937b 0x17a25f2c5890a51) (w 0x18344bc4be78c32 0xa8c1bb4be98c26 0x2fb6066821897d7 0xa925f7c0c901e9))) (q (q (w 0x1bb41b9867f0cf2 0x289e1db8a2697e3 0xdda190c32106e5 0x11625f9c375063a) (w 0x2ec44024bf5883e 0x2ec62c48524900b 0x210a4e1c9c30785 0x2b425fbc339066e)) (q (w 0x1e1c3c24bf98caa 0x1a725fdc3c30f0b 0x289c1ba4bfd89ba 0x3006206843c97ff) (w 0x145a601c0cf0981 0x1540764b95972a 0x4845c54c0580a2 0x195458483c2980f)))))))) (q (q (q (q (q (q (q (w 0x1d063c387409813 0xf12605c5dd0dd5 0xe9c3774c0d9462 0x11945488788981f) (w 0x184c4a243e387c6 0xecc3774a918c2e 0xc041464c1185ce 0x12fc4d7428d805e)) (q (w 0x2e0e02a8b82935f 0xa32531c05514c5 0xf44216428d84c6 0x1a1e3288686885b) (w 0x10aa213c3d1084d 0xf44214442b87a2 0xfee1e783fa8853 0xff2201c3cf0805))) (q (q (w 0xf3c1ff43fd879e 0x10061e7840087ff 0x19b2152c2650549 0x193c335466d8c9e) (w 0xa2e131828a8cd7 0xa42147c263051d 0xdfc38a429184c6 0x285e1318a169827)) (q (w 0x198260ac6fb13f1 0x98414b46618c96 0xf961e583e4852f 0x9da209c3cd0825) (w 0xf2c1f0427784be 0x19de326867687c3 0x9ea13cc25f04f1 0x21c51a427b84be)))) (q (q (q (w 0x2dd61288b74946b 0x2b1a51cc3cf1471 0x92453b4ac785b6 0x1c2e385800294ef) (w 0xa381c7030005 0x1c6402540038e12 0x1c263ac82d28097 0xb4a38cc75b05a5)) (q (w 0x1e6c23242d38ebe 0x1d6e3ce84648eb3 0x11923afc7a108c9 0x1efc29844658f46) (w 0x14c63e085308f37 0x1b323cec7fd0d99 0x208439e46cd8ffe 0x12e410804a8e7b))) (q (q (w 0x1c923cdc8210f35 0x1f5439947258fea 0x14c63ea85308e67 0x1c8a39dc7870e75) (w 0x203c3f34723901e 0x1c2640787088f0f 0x1c0a3acc80f0eb1 0x204438c47039022)) (q (w 0x1d6e408875a8e33 0x1d2a3a2c7fb0e89 0x1fec3c4474b8ff6 0xe3f580028f13) (w 0x1e2a169c7eb05a5 0x1f243d5478b8f92 0x1e8e3e487c68f43 0x1d7a385c7c90e15))))) (q (q (q (q (w 0x1dec390475f8f92 0x1da63bd87688e43 0x5a3bdc92d002d 0xf3c00b446f88de) (w 0x1eae4588016879f 0x5a3dfc92b002d 0xf4400b43c98792 0x11a6234801687a3)) (q (w 0x5a23ac475002d 0x248400b47c191c2 0x1f2648880168f8f 0x5a3eac915002d) (w 0x246400b47e79262 0x1fd649280168fd7 0x5a3fdc855002d 0x23e400b47fd923a))) (q (q (w 0x203e41980168fff 0x11e200bc875002d 0x22d423c4015802a 0x2e00584789023) (w 0x2042008c01108f1 0x234c3bd447991a6 0x1eae12e87aa8ef7 0xf223dfc8d10f7d)) (q (w 0x22a43e043c99166 0x1f1e46487c68f83 0x1f523e4c8b90f91 0x235c3f347d5917a) (w 0x1fae46087ea8fcf 0x1fea3fac8cd0fe9 0x23143fe47fb909a 0x1ffe45687fe8ffb)))) (q (q (q (w 0x5a407c82b101d 0x9bc1ae401790da 0x208613783589023 0x20ae30b860d1279) (w 0x24d2419ca191041 0x262c0058011002a 0x13f41f8845a90ab 0x5841e748758c5e)) (q (w 0x48453848b182d6 0x5ac0b08934916b 0x195452286dc91a3 0x13dc35648e184de) (w 0x163400848f98cc6 0xbdc14849118b06 0xa7c3158a350592 0x246651883c0922b))) (q (q (w 0x247619e865517f9 0x248648586051205 0x249644d860b1125 0x24ae30286111279) (w 0x24b64a6860512a9 0x24c62f986051301 0x28d62c684eb0b71 0x29c647d860b1205)) (q (w 0x29e1ef80a70e6d 0xb241b983b1142d 0x1cde14e86250596 0x1fbc5fec9a716f1) (w 0x1f0260cc91d182f 0x1ffa60dc16b02c2 0x179a60ec16b02c2 0x308633c8c1f853a)))))) (q (q (q (q (q (w 0x28a41ac4c238c62 0x30961208ac49453 0x309e19c8bf9078d 0x30a61b4828d03d9) (w 0x151e2a381150a21 0x1102615c1150a2d 0x2cb428b4c2d89b2 0x13542324c2f8322)) (q (w 0x15bc2d44c318996 0x30d619c83c69867 0x30de130825f0559 0x30e60d881730205) (w 0xc3944c3b825a 0x42c022815d82ba 0x6440c782b10232 0x1ca63ab8c370e6a))) (q (q (w 0x46408581550e19 0x1cd40c8818f0e52 0x1b443a988088e53 0x201640286d0987b) (w 0x30fe309860912f5 0x30ca620c59d0ddd 0x5440c54c438a7a 0x2c042d44c458216)) (q (w 0x311e2c988549603 0x1c9a624c1c703c5 0x10544d140038006 0x312e3c984408e4f) (w 0xf1a626c1070e15 0x31464068c4f8f0a 0x2b407b4c538da2 0x1e41ec844098ab)))) (q (q (q (w 0x2b404680f698af 0x2fbe0408bee98b3 0x63a62dc4d50b5d 0x63a62ec06702aa) (w 0x106c4404c5f80f2 0x19542e64c6190ee 0x31961e5891f18c7 0xc2a633c5450b5d)) (q (w 0x269c5294c69850e 0x313a636c54518d7 0x31be368880d0482 0xce4638c241078d) (w 0x30fc368880d0f0a 0x125c01883fe98e7 0x31645f78934892f 0xf141d386f097df))) (q (q (w 0x16a4338856b0dfa 0x1e143f989e30d2e 0x294c40f881b103a 0x195434485a30482) (w 0x5cc0bc893498eb 0x2e8e0be8ba298ef 0x31cc4bd8c3f18e9 0x1b0c4ab4c758672)) (q (w 0x31d463dc54518f3 0xf2c2874c7398e6 0x63c02282ae98eb 0x31f63ab873500ce) (w 0x14aa63fc3b90ddd 0x1c243b24c8182f6 0x1e963ac87a49907 0x106c2914c8589c2))))) (q (q (q (q (w 0x322633c86ea990f 0x173a645c0230321 0x1da42324c8d84ce 0x323e13882ae8ed3) (w 0x200a648c64b0db5 0x32563688c939512 0x49264bc65d0db5 0x4640c840038006)) (q (w 0x1bc645412580de 0x326639a880c9917 0xf82620c3b91881 0x19e435a43e188fa) (w 0x327603c82ae9937 0x179264fcc990da1 0x19e43118ca18836 0x32961d483c09947))) (q (q (w 0x329e62e87050eba 0x10fa645cc8b0ba1 0x192c2e74ca980f2 0x32b632f86dc9957) (w 0x22ea657c6c31225 0x1b0c44a4cb18d86 0x32d6292859d1967 0x3e400181550a8a)) (q (w 0x9040c78191029e 0x1cd41aa82a904e2 0x1b446578cb1101a 0x572138c5450a96) (w 0x14a2653c241194e 0xdc1e74cb780ba 0x329c0a88cb49973 0x32c465787350f0a)))) (q (q (q (w 0x200c3ec8cab0a8a 0x1b44406824118fa 0x1e40c84ca7829e 0x1cd46458ca69977) (w 0x203412088030fb2 0x5ec65a4c8b8da2 0x7fa653c5451966 0x28042ba85ad0952)) (q (w 0xc07d8ca7194a 0x322c0c7818b00de 0x1e1429f854906aa 0x32bc4f187410e6a) (w 0x15142a58cb11016 0x31f440187d91956 0xcc4368880d0482 0x9c664a82710656))) (q (q (w 0x2532254c4db0881 0x9c613885450d86 0x1f1a63ec10b0a21 0x322e00580150022) (w 0x3252653c2ef0dc1 0x19e437e427184e2 0x1bca657c6ef0de6 0x9c46294cb38cf2)) (q (w 0x32d6399818a84e3 0x32f60c88b2f0565 0x17aa65fc7971015 0x9041384cc18cf2) (w 0x32e61318cb884e3 0xdea518ca310da1 0x1c143d44cc382f6 0x1cc28884e10216))))))) (q (q (q (q (q (q (w 0x1b6a3d4cc7500ce 0x1ea4159850f0b96 0x200a2e5c4a5024a 0x1ea61ec86d10e3e) (w 0xf124e5c17b1395 0x1c843d64cc58756 0x1eb624180ab09c2 0x3ca663c67d0dd5)) (q (w 0xdea664c0cf09de 0x541e84ccb8526 0x333e24086da999b 0x310c62e8c4514fd) (w 0x31145404a7f824a 0x1cd4652812518ba 0x2a06198832b0f0a 0x2a04668c81f0dbd))) (q (q (w 0x19e42f24a818a8a 0x25cc20d8be919a7 0x18342f7882b0c02 0x263c0c7427184e2) (w 0x33561d386ec931f 0x179a66bc6c712b9 0x336e3118cd98cf2 0x337619583310ec1)) (q (w 0x325266fc2a10bcd 0x256c3068c958a8a 0x9c613886c31292 0x5400580110fd5) (w 0x3640784ce192c2 0x31ee1388c7a99c7 0x30ec5f7c24717dd 0x1b0c4ab8a81114a)))) (q (q (q (w 0x24cc4c488d90a02 0x2a0619b88450652 0x339636f8a651949 0x2c72673ca01138a) (w 0x2c7614680f7180a 0x215405986670615 0x3340678b1d05ce 0x8541bd82190366)) (q (w 0x22940bd83b9048e 0x1344673852d0ade 0xa9c0c08a81128e 0x262c4c488d911b6) (w 0x2594639898d1266 0xcc419583290ad6 0x130c1388337108a 0x5ec2924b1d894a))) (q (q (w 0x339c2b788a5180b 0x2594499898911b2 0x1e8c66e4ce98ad6 0x7340fc83930afe) (w 0x207c3c2873b0782 0x117c32e84830dc2 0x151c63c445f894a 0x1b7c40c89ed0aff)) (q (w 0x9c45468b1d110e 0x1cbc3bf83c6963b 0xeb253fc9c514fe 0x172c63c47798ef2) (w 0x269c3978a83192e 0xf1c3be877f13ae 0x31a22e5cb7311b2 0xb9c05686670696))))) (q (q (q (q (w 0x33c0d9893510aa 0x86410a80c9019a 0x5ec1dc82470a5a 0x236c45289c51876) (w 0x2594499898b1312 0x1ca43eb452d8ad6 0x15bc2328c7914fe 0x24cc4c488d90a5a)) (q (w 0x15fa296cb73094a 0x221c1e3877d13ae 0x134426d88450a5a 0x2c745b985cb00f2) (w 0x9c4639898d12f6 0x221c22f8ce88a5b 0x25944c488d91502 0x117e198832b094a))) (q (q (w 0x22940bd836513a9 0x251c2688ce70ade 0x2364195833108be 0x12944b289331312) (w 0x26342968b33151a 0x2b24138897b18e6 0x117e2b5852486cb 0x334a1b2cc7b06c9)) (q (w 0x17dc4c185ef0836 0xd944bd860f128e 0x9c4639898d12ca 0xd965d1852484e3) (w 0x1074296c17d0a4d 0x13cc1f384528aff 0x149c2c9804f10aa 0x172e20e87270a46)))) (q (q (q (w 0xf02394ca270ddd 0x1dfc1e04a7f8f0a 0x2ce40c84a818e5e 0x1cc43ca8440963b) (w 0x31ce5be86da98d3 0x31e627384f310a9 0x151a138c24104e1 0x91c077454793ae)) (q (w 0x11c406784ef0aca 0x143c2e386da98f7 0x339e4eb89a70b8f 0x9c2674c6f51911) (w 0x1c7c3be42718d7a 0xf12676c3c119d7 0x4943824cef963a 0x143a62ecc5d188a))) (q (q (w 0x2b22596c18f165a 0x2b441e04cf18a96 0x19ec52185ea99e7 0x33d652083bc9487) (w 0x224a67bc59d1129 0x27942d44cf98b3a 0x33f62ce888e99f7 0x63a67fc17b13a9)) (q (w 0x1a72597c2b1165e 0x12ec3794d018caa 0x34162a285a89a07 0x16a2683c4d70b5d) (w 0x19443754d098a96 0x53c202852a9a17 0x343e21285269a1b 0x1732688c5450e3d)))))) (q (q (q (q (q (w 0x10746664d138fb2 0x443f34ccd882a 0x116a68ac987002a 0xf1a68bc4f507d6) (w 0x346e32d8d199612 0x115a68ec08108b1 0x2c8a68fca150806 0x23468b4b238e5e)) (q (w 0x151e2a3877c9a2f 0x348622c802b08a1 0x1a1a691c40308a1 0x349637786eb064a) (w 0x1074693c17d0a51 0xb9c1d986ec9a53 0x19ba695c34b068a 0x2d40f6466f8cfa))) (q (q (w 0xd1406680f29a5b 0x19fc1dd86ec9a5f 0x34ce06480ec9a63 0x2662695cd2b0d69) (w 0x1e3c20949998a8a 0x1da63b4833e9a6b 0x3312254c0750951 0x19742e64d37865a)) (q (w 0x269c64b4d3987ae 0x320e641833e9a77 0x243a69ec061058d 0x34fe1e683cb0872) (w 0x9607a802501e5 0x2a826a0c333078d 0x15d42d64aa18cba 0x106c14e8cc09a87)))) (q (q (q (w 0x164c2914d458c76 0x35260fd85a89a8f 0x17926a5c2f304ed 0x30826a6c6790c46) (w 0x339c3684c218c4a 0x353e3e687cf145e 0x35461ef81190a2d 0x354e2f289970bcd)) (q (w 0x35562ee84bb0855 0x16c25c85210851 0x356608081c69aaf 0x158e2b4846b0ac5) (w 0x16b22b4c9e31015 0x17026adc23f09b6 0x77405f4d5d89ca 0x3d417d802d0936))) (q (q (w 0x12e421640bf81de 0x1374625891c83bb 0x312e515851485f7 0x1baa6afc5cd0fbe) (w 0xf6421e4d619aaa 0x3596029842a9ac7 0x175a6b3c16913dd 0x1445f04d698ca6)) (q (w 0xddc02881a297c3 0x35b632a8c729ad7 0x23ca6b7c5690b59 0x301a6b8c8eb0c0a) (w 0x15142d487cd13ae 0x35d604481a69ae7 0x1b626bbc16f0a4d 0x137c34e4d798dea))))) (q (q (q (q (w 0x1c8639080aa9af7 0x2c3619e84df1619 0x14946bec4b90855 0x2243e04d7f8a4e) (w 0x92c0b281a49b03 0x17fc4764d8380fa 0x13c0d34d8591c6 0x2ab43704d878342)) (q (w 0x362605980f6955b 0x26f26c5c61111e5 0x8ec5b24d8d8caa 0x49c09887c09b1f) (w 0x179407385e69b23 0x8c42b985ac9b27 0x4c4044819c9b2b 0xc8619283209b2f))) (q (q (w 0xa92615c3d91855 0x1aec4724d9980b2 0x367632a89aa9b37 0x11426cfc7450f3d) (w 0x13f435b4da18836 0x36965dd85129b47 0x173a6d3c3d90a2d 0x26ac5624da98be2)) (q (w 0xf1a6d5c5490cb2 0x13f42e04ca7994e 0x32d665a87729b5b 0x16ba536c08f14d9) (w 0x151463a4daf846a 0x36c6089818a98eb 0x16e2625cc4b1571 0x1b2448b4db389fa)))) (q (q (q (w 0x4fc1f785189b6b 0xf343088b049b6f 0x140c2df4b058796 0xf1c06f8a6e9b73) (w 0x8ec2d781cd194e 0x449388af0a96 0x105c2f2400188ba 0x18342e8445d8d02)) (q (w 0x2a562c38a9494df 0x10f26ddc0bb1361 0x16343784dbd997e 0x2c1e44dbf8cfa) (w 0x12dc10c4dc1802a 0x3716090835a9b87 0xf2c1e686170879 0xf2c1378a6e9b8f))) (q (q (w 0x372634085ec94df 0x371c6e5ccbf0da1 0x373603c8dc78c2e 0x1bc26e7c6c71245) (w 0x27ac4874dd18b22 0x34846914dd39246 0x375657d835a9a47 0x17026ebc3cb1539)) (q (w 0x2bec3f04dd989da 0x149425c85269bb7 0x377e1258a5a9bbb 0xd626f0c1211895) (w 0x9bc5588de39bb6 0x379e21089a29bcb 0x24ba6f4c6bb1265 0x8c42d44deb98ca))))))))) (q (q (q (q (q (q (q (q (w 0x37be19b83c49bdb 0x37c635c8b79123d 0x14926f9c24f0b81 0x26826fac52300b6) (w 0xd341634df795f6 0x10942f44df980c2 0x17a402c85269bf7 0x16246fa4dfd884a)) (q (w 0x380612985bc9bff 0x1514701c6550f65 0x1ae4489891f18ea 0x2f8468f4e058d76) (w 0x189c20f86bb0d72 0x9242de4e07800a 0xf2c08d85129c13 0x10e458c8c649c17))) (q (q (w 0xf2c1e6891f0c0e 0x383603a818e9633 0x372a707c10506b5 0x169a708cb050c22) (w 0x8cc1e04e138986 0x385e27885ba9c2b 0x386627883e908a5 0x27ce4dd89f30021)) (q (w 0x370270dc5890b71 0x21d26e0c9290022 0x38644f94e1d8122 0x27ce042816d083a) (w 0x62a70cc3090cd9 0x2af42894e1f8466 0x38862c18538957b 0x388e2ae82490b75)))) (q (q (q (w 0x1a6a6f9c5911be5 0xf22712c33d09ba 0x18e44974e278256 0x38ae19c869a9c53) (w 0x389a716c6cb1245 0x2d407b4e278272 0x22bc6414e2f89f6 0xa9c32148af924e)) (q (w 0x320e20b8458924f 0x67a718c23b0781 0x10ac2914e33810a 0x38de14f82c89c6b) (w 0x373a71cc3a706f5 0x1ae4499816f13d6 0xa741c183769c77 0x185c49188df1c7b))) (q (q (w 0x5bc5d84e3f8bfe 0x200c4eb8c749c83 0x391648d8e438da2 0x38fc35f89131c82) (w 0x243c35c893302de 0x371c46f4e3b9c76 0x372c21e4dc78706 0x391e1e583cd1b97)) (q (w 0x116a724ca3711bd 0x1b244994e4b89fa 0x36d2727c3871c9b 0xa741644e3b9c76) (w 0x248c729c2851ca3 0x395630b85ff11be 0x24ca72bc0850349 0x35aa71dce3b0d72))))) (q (q (q (q (w 0x1b2c48b4d6b82d6 0x396e19c8c4e9cb3 0x36d272ec2530341 0x38fc7214e5f82de) (w 0x95c082819c9cc3 0x398e4eb88310a26 0x373a58cc4d91631 0x38147264e65853a)) (q (w 0x248c3108d789c9b 0x1b2449986cb1ccf 0x39367278e4d125e 0x29bc3ec88030da1) (w 0x24cc46f8a6f8c1a 0xdfc1c3838311ee 0x33c42af88729c9f 0x684299821d1b82))) (q (q (w 0x12e42b58e4f0a32 0x245c0b785250a4e 0x370671d891f1c9a 0x149c6e08bad1c4d) (w 0x393448b8e4f02de 0x374a6e0ce3b123e 0x5bc721860b0be6 0x245c6e08dd39226)) (q (w 0x389e71d891f1c9a 0x116a734c16f06e9 0x18f404d87cd1c26 0x151421582a513ae) (w 0x12e45d680e718ea 0x5bc29285270ad6 0x389c4998e69063a 0x245c71d891f1c9e)))) (q (q (q (w 0x5bc1bb89131c9a 0x245c71d891f1c9e 0x144a6e0cdc11c9a 0x38a446f4e138796) (w 0x17bc48f8dd718ca 0x68412988729c4f 0xe1c70981050242 0x18421e890e9c27)) (q (w 0xf3412981a71796 0x153c28a4e298796 0x38a2726c3cb0242 0xf2472688730262) (w 0x28ac709816b02c2 0x17bc71387df0f2e 0x38ec1c38dc11236 0x1aec48986bd11ee))) (q (q (w 0x389e37b86d89c27 0x370448d83871c26 0x38a619b82b29c27 0x246c3648e41122d) (w 0x384c4998dc11c77 0xac01a81a29b83 0x39360298d769c27 0x149422286e70db1)) (q (w 0xe1c0b78ba106ea 0x243c582891a888b 0x1f7c4f587971762 0x1b1c63289171246) (w 0x37a448f86050d92 0x29bc6f44b058d7e 0x39a63128dce94df 0xb141d38329077d)))))) (q (q (q (q (q (w 0x17441338e6506f2 0x203440187850fb2 0x248a732c3cb0da2 0x39a473285f3146e) (w 0x29bc46f86bb1266 0x29be7278b05125e 0x29be53786c311ed 0x41409d835b11ed)) (q (w 0x20340308afb0346 0xfb448786d11c8e 0xfb44878e3f1b82 0x247c35d89331b82) (w 0x383c47b4b0594de 0x1b444068afb06fe 0x243c1c188df0c2e 0x3704537891f07da))) (q (q (w 0x393e58283871266 0xea467881f90001 0x246c439888f061e 0x94412583c1078e) (w 0x1cec3c2821d04ae 0x278c40189a7101a 0x67a000c6d11016 0x20c400080611c9e)) (q (w 0x237c30b8dc700ee 0x247c1f6890f0706 0xe1c4998dc114de 0x66f48e5f160a) (w 0x169448d86f70b71 0x147c2b5850f0a76 0x448983cb079a 0x1ae420041f98986)))) (q (q (q (w 0x46e083ed9c26 0x21ce63a891a9063 0x34fc0fc814f1061 0x237a0fcc7971456) (w 0x1b2c6eb89230e6e 0xac35e892f11ee 0x24a448f84011632 0x1ae448780011b82)) (q (w 0x37aa418c1f90fbe 0x248c447c6b917b2 0x1f7c418891b0d96 0x223c43941f983f2) (w 0x1f644eb80011226 0x7e60fc8e2d0f7a 0x7e448b816f07d9 0xf220fcc0011b82))) (q (q (w 0x5bc70984451412 0x39640fc83ed9b82 0x206c6f841f99cce 0x7e44978c6517a6) (w 0x1bdc48d41f98d72 0x7e42f786d91c0a 0x1114733892e888b 0x20c67098400888b)) (q (w 0x17d448783ed1cb1 0x7e435c891f088a 0x24cc20d8db483f3 0x398c40143ed83f2) (w 0x391c368806100ee 0x7e449983cb1c7e 0x36d2222c0011226 0x17a415183c91742))))) (q (q (q (q (w 0x24cc222890f07da 0x370445988b103f2 0x1b244f5891687db 0x24cc6e088b31162) (w 0x3984487487383f2 0x22c4000891310e6 0xfb448d8dc11166 0x22c472481f91266)) (q (w 0x243a1f6cdc11166 0x394446f83f1088a 0x37041f6802b006e 0x395400089131c8a) (w 0x7e449983f1121e 0x397c6e083ed0056 0x24ca1f6c1f91266 0x692439c1f90d8e))) (q (q (w 0xfb46e7488f8136 0x373a1f6c1f91266 0xfb40fc89330c3e 0x1114708891a9167) (w 0x24bc364891702de 0x248c30e8619121e 0xfb445988df10e6 0x20c21f6c1f91266)) (q (w 0xfb40008dc1085e 0x24cc364891702de 0x2f9448d444583f2 0x1114487841b1ba6) (w 0x1b1c48b892302de 0x7e449980010d92 0x24ca0fcc3ed123e 0xfb60fc83871c76)))) (q (q (q (w 0x7e41c38e431265 0x6000891307da 0xf22180c3010515 0x106c5f38ba10546) (w 0x18044918613125e 0x247c30b890f07e2 0xe0c46f80010c1a 0x37040fc83871266)) (q (w 0x7e41c389331b6a 0x7e61dc837a8003 0xf260008dcd10a5 0xfb620d862b0bd1) (w 0x111631580930591 0x25ca418c08d08a5 0x22ce4ad88738d96 0x1be423384eb0cdd))) (q (q (w 0x29be1d98bda8cdf 0xd2c1a282e70736 0xe8c1ca8372960b 0xe8e1b482f90736) (w 0x2c6609381310fa9 0x2f9e2ae80b503c9 0x116c25d80530859 0x14bc2324c7588a2)) (q (w 0xe144e94d3f8912 0x300e2748c029b6b 0x37061218231104d 0x1b42539c24114e5) (w 0x543fd4dc78c22 0x3736432800b0022 0x4207fc0fd01fd 0x26026e9c4e509e2))))))) (q (q (q (q (q (q (w 0x1bb26ebc5ff0c22 0xe541734de9944e 0x261c0058d14872b 0x36c610f8db09a2b) (w 0x37ae26d822f0b59 0x22c13f8347058d 0x38160b785289be3 0x1a1a716c61f13b5)) (q (w 0xe7a71dc327097e 0xd6271fc2d505be 0x5bc45f4e4384be 0x391e19c8c369c8b) (w 0x62a724c29d06e5 0xf4c2eb4a819502 0x1cc19b8cee9c9f 0x2f465e88bb299df))) (q (q (w 0x327612f82611939 0x232a501c17d1405 0x39661518e558d8e 0x236264ecc3d1939) (w 0x395272fc6bd0d92 0x30dc19c88d50c46 0x17bc368880d0eae 0x381261bc6bd11b2)) (q (w 0x18ac72a4e618b12 0x1af446c8c37114e 0x39163648e44986f 0x398e12f83d90ba1) (w 0x1f6473186c1118d 0x22dc2f786d11006 0x32c435e88d9186e 0xa6c0b58376986f)))) (q (q (q (w 0x4a409b87aa9963 0x395614e8e549ccb 0x1af446c837d06ee 0xa0c01382c89ccf) (w 0xb2413e8a269cd3 0xdc473487ab009e 0xdf461b88cf04ba 0x39541b94e6981fa)) (q (w 0x1af446c8e671cd2 0xa0c1624e6786fa 0xdcc0ba83190f56 0x280c61b829917e6) (w 0xe8c1624e6986fa 0xddc0ba87ab0506 0x399c61b88cf04ba 0x3954734837d1406))) (q (q (w 0x1af446c8e5f117e 0xe8e11183c084bb 0x53c3d5cc9f0315 0x1b2465188be919f) (w 0x185c45b86011196 0x974453861311aa 0x3d272ac6bd11b2 0x3992733c50304ae)) (q (w 0xddc35e88d91cb2 0x8741e04e5986fe 0xdd41d38e59033a 0x1d5c15780610f0a) (w 0x1af446c86d1101a 0x229c72a825f04c2 0x2364722837f04ba 0x13fc22d4e458d7a))))) (q (q (q (q (w 0x174446183d31cb3 0x397c36088c704e2 0x327403988b71052 0xabc0308e451096) (w 0x203440187570fb2 0x236412f82610da2 0x9744538c370d7a 0x1cc0c8425d9caa)) (q (w 0x9863098e4684bf 0x1442414c6790dd9 0x136c2d7484b8a8a 0x179c25d8428986f) (w 0x39163388694993b 0x391e12e8e431155 0x354a72ac27f0599 0x2bec7234e5f8cf2))) (q (q (w 0x316e2a18c5a9ccb 0x397a734c4b30b85 0x399440f4e5f8c42 0x1ae44638b791ccb) (w 0x1b2446c8e5f11aa 0x1bba735c6cb1196 0x39be36c8e6d86da 0x391a738c5891762)) (q (w 0x18dc45b8e631bb6 0x231c35d88bb0bde 0x183c7314e738d72 0x368c52f85c29cc7) (w 0x398c45b84fd14bf 0x230c36c8385114e 0x1b7429d85450ca6 0x2f4c3be881f0dbe)))) (q (q (q (w 0x390c3b88a1915f6 0x1ae446386bb1176 0x976739825d1156 0x230c2a28e650dbd) (w 0x1aec45d825d0df6 0x1ae45bc88c684bb 0x2bec40f825d11aa 0x2774465425d9c8e)) (q (w 0x22ee0b189ea9157 0x229a461c68319bd 0x183446a88b71a8a 0x39ac45f86050c16) (w 0x1702721c25d11b2 0x22da731c2570a06 0x308c65188a70c2e 0x1b1c4658e43118e))) (q (q (w 0x236473588bf0da2 0x391c50c880304ba 0x146435f8496918f 0x22ac45b449783da) (w 0x371c45386c70bde 0x1d4c40182610da2 0x22fc72387711432 0x236446388d51cd6)) (q (w 0x4429425d84ba 0x98624e8e188003 0x28d224ece0b0001 0x9545f348538df2) (w 0x22ae3258d3e914f 0x247245bc61f13b9 0x153469d48bf8c0e 0x232e0068d7e918f)))))) (q (q (q (q (q (w 0x19ba46ac22d1a6d 0x1448a466f88e6 0x24563078c5691b3 0x29a48ec23d19dd) (w 0x119c63d40a7823e 0x28d619a8d1a823f 0x28a17dc60705f5 0x532050c0a1000a)) (q (w 0x2362051c147000e 0x11fc64b4147810e 0x23662a68cce829b 0xd622b80351a3d) (w 0x2f9e300860d12e5 0x315e47a80991089 0x31ee47a80871269 0x44612e81111899))) (q (q (w 0x215a626cbdf1b09 0x1baa53ecba514fa 0x143a5d2c6810b1a 0x36e254dc3d91536) (w 0x1e843f24c978df2 0x346e6ed85d099df 0x34de26c86551559 0x1b2469dc6cb1305)) (q (w 0x322e4bb8c8a9a7f 0xb226c2c5891cc5 0x52a6dcc0830536 0x15f20a5c00d000a) (w 0x7122bec75b0f8a 0x1f1610c821b048a 0x143a705c5410a1d 0x269c4eb854d090e)))) (q (q (q (w 0x35d609b8d749c33 0x390e0b181290341 0x24ac4bc860b1289 0x399634185ea9c8f) (w 0x21aa735c6830de5 0x209211cc8270472 0x8e611c8225045e 0x16fa734ce690b79)) (q (w 0x3502739c4f70aba 0xeec5c74d41847a 0xc8c1828394971f 0x8544fe81e503ce) (w 0xe5602c8cb6860b 0x32de02780530a51 0x20c273ac41b173d 0x13b4005483187de))) (q (q (w 0x8a40c74e7789f2 0x16a273dc1571cf3 0x2e4a23fc5ad08fe 0x97437f4b9384ba) (w 0x1c0e12e87028dff 0x1c12386c25d0e19 0x974385470584ba 0x1d8612e87608e17)) (q (w 0x1d723b1c25d0ec5 0x974384475d84ba 0x1c6612e87188e13 0x572169c25d05a5) (w 0x974500415d84ba 0x337612e8cdc9403 0xa62ec25d18b9 0x14cc2d0400384ba))))) (q (q (q (q (w 0x39f62628a0084bb 0xa4273fc17b13dd 0x18cc4b94e81806e 0x4c449a4e838c52) (w 0x1afc4ad4e85824e 0x3a2630e8ca09d0f 0x80607c80fb0401 0xcce64283331401)) (q (w 0x25ca745c6bf12f5 0x187c2f34e8d8d72 0x9bc4734e8f853a 0xbdc3584e9192b6) (w 0x1bfc38e4e938606 0x1c2c3a3407b80f6 0x2540d2471d84f2 0x1a6a74bc2511d2b))) (q (q (w 0x14f45804e9989b2 0x443fe453d8ada 0x2c064b680150016 0x10e274dc70d08c9) (w 0x342274ec4c5080e 0x5d42924e9f8476 0x1ed45e98a9c9d43 0x21e2751cda707b2)) (q (w 0x7b2752c11b0226 0x2fca183c309060e 0x1f0c2a8430986fe 0x8438e45518eb2) (w 0x175a38ec35906b6 0xa7c6fd47c38512 0x15c42b6879e97e7 0x3a9e51386f29bf7)))) (q (q (q (w 0x1462754c5451bd9 0x114a755c3ef0272 0x3ab61f78519004e 0x2f324ccc26f1331) (w 0xa742f64bcd8526 0x1dd63ba880c9d5f 0x179a758c2930bd9 0x9bc1594eb38c32)) (q (w 0x179c02e85e49d6b 0x4cc4324eb78ca2 0x3aee0b783769d73 0x3af60d280fd034d) (w 0x357e2a786551abd 0x2802113c227031d 0x36641ba4ebf8cb6 0x4e40d34d9986e6))) (q (q (w 0xdec2028b309d83 0x1b244b04b318bda 0x1944650cca11d87 0x3b1e47089089d8b) (w 0x2ed2764c1310339 0x18ac1a84bb580b2 0x3b2e17082db0c46 0x3b360b1812b0345)) (q (w 0x25b437d85030d59 0x3b3e32786511b26 0x1ab2768c16f0349 0x193c32885030df2) (w 0xb6c1a783511da7 0x8c44504ed585c2 0xee44504ed7878a 0x19442b585730de6)))))))) (q (q (q (q (q (q (q (w 0x3b6e32885e49db3 0x3b3c76ec6c91315 0x4c409383d09dbf 0xf1a770c251033e) (w 0x5bc77088830476 0xac4030807910ca 0x1b4440687850eae 0x258420d89430c2e)) (q (w 0x179c75b82931dbe 0x262c76a896d1db6 0xca446986511d9e 0xb6c1a8834f11e2) (w 0x30343684eb785c2 0x25b41d3823b1d9f 0xca43288d850dda 0x262c35485ef069e))) (q (q (w 0xb6c1a88eb70c42 0x30f41594ed585c2 0xdfc76dc90904de 0x220c770806117a2) (w 0xca4469816f1daa 0x25dc2f7834f11e2 0xd44310898b0c32 0x109475b82e105b6)) (q (w 0xca41388eda91a7 0x16246854bd192ee 0x1e45e8896d1db7 0x17bc47888d310ca) (w 0x186476589430d52 0xd4475b86211316 0x234e28d82e105b6 0x34425e8c3d915e5)))) (q (q (q (w 0x2424361895307b2 0x200c3ab82ad04de 0x25dc19486d1101a 0x220c5c18b74855b) (w 0x2e8476a858b0ef6 0x1aac1a784731c0a 0xa4c156896d0546 0x262c32888d30bda)) (q (w 0x186476589430c42 0x17bc17082db06a2 0xac2156c8f11d6e 0xab44328079187a) (w 0x194446985ed0526 0x250c2f788f10652 0x3adc310898b1d96 0x3b0c17082db06a2))) (q (q (w 0xd4475b86211316 0x262a156c2e105b6 0x1aae2f786290da2 0x307a469cecf1315) (w 0x3ae44414c1f8ca2 0x1aac1d38c0c987b 0x228443282290de6 0xca4328817b02de)) (q (w 0xaf451b82ad183e 0x262c76182ad183e 0x1aae1568c1f0c52 0x258415686291db9) (w 0x194402e85e7084a 0x307c15e85e0981b 0x11cc6ab8c0d0852 0x3aba2f0c6ab055a))))) (q (q (q (q (w 0x307a355c2ad0ca2 0xab435585e11d96 0x17860b389c0855b 0xab4355c6c712fd) (w 0x30362ce86f29383 0x3abe32885890de5 0x228410e820b03cd 0x292475485a9020a)) (q (w 0x11b44a985610a8a 0x3a7c44185a308ee 0x1e0c4f186bb0ad6 0x24241cf83a7077e) (w 0xb6c35e86ed0dd6 0x82e19482e50ca2 0x2b0475bc6bd1211 0x262c35d89530a8a))) (q (q (w 0x3a0422d4eb99382 0x13644a186bd0d72 0x2dca740c2db0986 0x69a5b9c5450652) (w 0x1af44848a49020a 0xb247408b73043a 0x3ae4432838d012a 0xd4c35d89530a8a)) (q (w 0xb6c10586f5130e 0x82e4e0898b05c2 0x1bdc5b9c3850db1 0x27044c5820b12da) (w 0x3a0636589608417 0x116275cc9e9077d 0x9bc5144ecb812e 0x3b566fa8e349d9f)))) (q (q (q (w 0xca41d383b91dad 0x59c0b785a09daf 0x3b5a23bc47708e6 0x1bb42d387d70f0a) (w 0x151432886eb0ad6 0x1ab426186bb12a6 0x262c328864f0dea 0xd44769896d1382)) (q (w 0xb8416d820b069e 0xe1c23b83768417 0x11de2d186510dd6 0x2a0c159826f1d6d) (w 0x1e44bb83290efe 0xe9c1948241078a 0x168423b88648b43 0x17bc328862d0dda))) (q (q (w 0xb6c15383510416 0x9041e2447785c2 0x3ade363898a8b43 0x11de156897f08ee) (w 0x1a2423b88071d6d 0xb8416d82a706a2 0x11de10582ad12fe 0x1dea61ec23b1879)) (q (w 0x220c0ce8b75024e 0x17c120823b10ca 0x283c106820f084e 0x90411888651142) (w 0xaf415f82ad043a 0xd4c32886eb0dda 0x18e428282db05c2 0x262c31e85a308da)))))) (q (q (q (q (q (w 0x82c23b88f11382 0x1fcc680420d88e6 0x136410685ad0fa2 0x250c37589870ad6) (w 0x18cc31e863912ee 0x11dc47889c11316 0x82c2f783290ca2 0x18cc32a8976841b)) (q (w 0x11de31e8eb6884f 0x1aa41a882ad12fe 0xb8416d820b041a 0x17bc19488d29da7) (w 0x2fec3fc48d38416 0x234c213869d1daf 0xca4769894309b2 0x1aa41a889870bde))) (q (q (w 0xb8416d820b041a 0x360c536877a91a7 0x219445088831d7a 0x87412082310476) (w 0x1a74213898a9da7 0x1f4451787f30da2 0x17bc26c85ad0f9e 0x109c23b8942884f)) (q (w 0xca432886f30ad6 0xe9c4c382ad12fe 0xafc15e8ed311a6 0xb6c170835306a2) (w 0x82e105820d0d52 0xf84106c5410db5 0xafe2c886f2857b 0xab44bf86f71d6d)))) (q (q (q (w 0x3a021f0c20b12da 0x25b41f084279db6 0x82e156897f0416 0x33521f0c3b9174d) (w 0x1e415944778ca2 0x149c6b2819e8db7 0xa9402e852c91a7 0x1fb63b187ec99ab)) (q (w 0x28026b2c05d0855 0x1af44c546758cea 0x90461e4ed39382 0x3b7e740897e987b) (w 0x2d2c771c6e70a49 0x3b7c4e0898b02de 0x27044c586d9055a 0x3b7e10582b5056e))) (q (q (w 0xadc4e086d91315 0x25b215bc20b056a 0x254c55b8ee58dee 0x219415b86bb1dcf) (w 0x262c76989091dbe 0x335474042b79382 0x82c17082b712fe 0x266c432420b855a)) (q (w 0x195447088f1071a 0x1aec484897712a6 0x1abc4c386bd0d72 0x1b6432786510416) (w 0xf4c04d8456855b 0x2a946b688f11286 0x10b432a85f111c2 0x146c35c8d6b12ee))))) (q (q (q (q (w 0x2924082897f08e6 0xdd215bc6bb12a6 0x25840b782e19dc6 0x261c3288d93056e) (w 0x254c2a282ad0dea 0xe1c35e89090d76 0x242215bc2ad1dca 0xab435e86bb1dce)) (q (w 0x2192156c2b710ca 0x3a8c4b0811b1766 0x201c31c88f10d96 0x25fc15685ef130e) (w 0x21946bb8960856f 0x10ec48a8405081a 0x21043ef80770f2e 0x23c42618503153a))) (q (q (w 0x201c31c86b307b2 0x82c3278651130e 0x25b221dc2ad0bde 0x15142d34427884e) (w 0x34942b5880789b2 0x17343ef89e308e6 0x250c35d895307b2 0x18e44c386550c7a)) (q (w 0x18cc4bb86290bde 0x18a44bf8427055a 0x46c3884427855a 0x23c436984268fbf) (w 0xadc4844427855a 0x254c31085450d7a 0x261c31689770d76 0x10ec48442b7855a)))) (q (q (q (w 0x254c15b896d0d7a 0x25dc310897f0d76 0x1bd415689870c5a 0x33ec1e342b7930e) (w 0x1b4e58e83c68877 0x266e40c83d916f5 0x1ae44bb86bd1d8d 0xab436b8427056e)) (q (w 0xf1c52082b2855b 0x109e02b842a856f 0x3b6c21f840d12c1 0x11b4420850700ea) (w 0x11b64a184c308e6 0x11ce2e88d4b0b99 0x307a283c2ad1d6d 0x101465449c18c4a))) (q (q (w 0x194435885e50986 0x262c30b820b0c9e 0x2bec4104a41855a 0x33563688b7b901a) (w 0x33ee156898b0c2e 0x34141498c8f0005 0xee476c8b311d3e 0x9c473d81591142)) (q (w 0x18644bb8cfb1212 0x63c0c880f91482 0x1d5c4d2879713c6 0x2034400880b0e6a) (w 0x23c430b80790da2 0x904283897f1382 0x262c4c389290ca2 0x382a001c865055a))))))) (q (q (q (q (q (q (w 0x1c243f1490987b2 0x270666e83c692ef 0x9ae13583310565 0x25b23d2c7a509c5) (w 0xe4c380030df2 0x141c4bf8ca31d85 0x261c4a182ad1316 0x2cc60b88b5a9483)) (q (w 0x2102001c0031481 0x90411e896d0a06 0x141e283897e9483 0x194435789430c46) (w 0xf12647c20b0c9e 0x140c420833708ee 0x193c32886b31482 0x11de40687850416))) (q (q (w 0x14fc2a484ab0f3d 0x11dc4b685af0b5a 0x11c07c80230e0a 0x1e4220818f0322) (w 0x1e5c4f18c8f1952 0x1b44406880b0e6a 0xab44c589290c92 0x290426186af0bde)) (q (w 0x82c32786510d66 0x1e5c281846c81f3 0xab44c586d11016 0x18944bf863b0bde) (w 0x1abc35980f911e2 0x261c32786510416 0x16b42b58d0a81f3 0x202c4f180f912da)))) (q (q (q (w 0x17bc2618a410da2 0x194400186af0d66 0x21944c3820b0c9e 0x16ba001c2ad1316) (w 0x3e62688441090a 0x1c403487030ecd 0x31f40ae420b867e 0x11b603c844082bb)) (q (w 0x1a7223bc4ff0b75 0xce41df44858672 0xafe1dc82be8c93 0x2582327c2ad1db9) (w 0x25b41d3864f1d5e 0x8a415f88a08d5f 0x1e1432886af078a 0xc30986d1101a))) (q (q (w 0x23c44b682ad1316 0xc478833910ca 0x194437e86ec8ecf 0xab43b385a30d12) (w 0x1c32494c3a70006 0x16824c3c15302b2 0x1b4440687851252 0x1d9c478861310ca)) (q (w 0xce400182ad1316 0x25fa3b3c00311e2 0x24a62f785f9183e 0x1d9c00182ad1316) (w 0x31f61be83749483 0x10aa15fc651057d 0x24643684c8f946e 0xafc45082291233))))) (q (q (q (q (w 0xab44c5896d10ca 0x3b12357c6af1482 0x13644a185070c56 0x202c4f182410b5a) (w 0x1abc00187670da2 0x290443282ad1316 0x290612083c08d5f 0x16ba67dc40f0e09)) (q (w 0x3b0c4c545438a86 0x28c44c54d0b855a 0xafc4504d4b855a 0xe9c6a583c10452) (w 0x21944b68d0b1d5e 0x194437e86ea857f 0x168c357856b0d12 0x24a41568003057e))) (q (q (w 0xab44c580030ece 0xafe53182188007 0x2d5a357c02b0a31 0x111c2eb4767827e) (w 0x1d440014447889a 0x28c41df444d8b12 0x193c226896090cb 0x23c764444d92da)) (q (w 0x25b62a48d069253 0x1440448c3b0ef5 0x67445088831082 0x8c411d8243187a) (w 0x24642268003043a 0xdfc1ba8377074e 0xc0b782ad1316 0x68a028c64f12c2)))) (q (q (q (w 0x296c24b477b8272 0xcdc09a884104a2 0x314c29d888312a6 0x8c46f68e9f0a8a) (w 0x1bcc2ce88a1073e 0xb9432882db11e2 0x193c4b0800302de 0x1b4440589e3074e)) (q (w 0xab44c58051089a 0x1441c1837480a3 0x193c4b0800302de 0x16746574051874e) (w 0x11342d182ad05b7 0x228432789610a0e 0x14422689190462 0x22841dc82ad1316))) (q (q (w 0x262c22689190462 0x2ac2028c051055a 0x133450042e587b2 0x117c028444d91aa) (w 0x1c7a028c64f12c2 0x5bc028450787b2 0xe001864f12c2 0x185c4bf8ca11285)) (q (w 0x17bc32888f10c02 0x146156898b0006 0xc2f78c1f0d55 0xe02882ad1316) (w 0x1a6a028c1230e09 0xa92156c4af094a 0xee410c8055063e 0x21aa257c24903f2)))))) (q (q (q (q (q (w 0x1644257464f83f2 0x19462c88c96895f 0x1aae1dc86f90de1 0xa5a420c6790b22) (w 0xc3615782b3061a 0x1a72441c6951309 0x275444648a1867a 0x250e32586dc91e3)) (q (w 0x22624a9c6f90b79 0x13f422849619826 0x33741de497f8c46 0x28c631184509317) (w 0x3a6a558c37f06ed 0x17a25abc3db080e 0x1d241864c1f8546 0x1d261348360861b))) (q (q (w 0x30f627e862f08a1 0x334a650c0c900bd 0x94c4ff4cd38c32 0x15342a0879e9a0f) (w 0xea41d5875c9a17 0x15602a82a49a97 0x2d5e1ea840f16ad 0x364e10c84bf0de5)) (q (w 0xdca180c02f0601 0x19e47594e8184ca 0x103c035843c9d37 0x25864b0885c9d47) (w 0x240c4828e9b1215 0xb9e00182e69d5f 0xe6a51cc0031471 0xc53b439b8006)))) (q (q (q (w 0x285e0018a1694ef 0x3042513c003144d 0xc5ff4c118006 0x1cde001873697ff) (w 0x42005c0030015 0xc00a40118006 0x24460018910802b 0x3332695c0031a55)) (q (w 0xc3944ccd8006 0x27ce00189f28e53 0x2c126f4c0031bd1 0xc6e94b058006) (w 0x39de0018e769ba7 0x3a9a182c0030609 0xbcc13d40038006 0x235c74d88cc85e7))) (q (q (w 0x2402753c2651192 0x2c3ff496192c2 0x5400887f49d67 0x18ac2284eb78016) (w 0x3b163128cc09d87 0x12ae25584a50871 0x3aca5d4c0611751 0x175a763c0150022)) (q (w 0x3b4e31882810cca 0x3b6600580150f81 0xe2608cd311821 0x46c4804d31815a) (w 0x8f44124edb90ba 0x219c08d890a9dbb 0x211c09088509dbf 0x46c42f4add95ba))))) (q (q (q (q (w 0xeec7354ee39206 0x3b9e33886f09dcb 0x2f8a774c095034d 0x1bca5f1c2e70776) (w 0x19542e943238646 0x9945c483768ba7 0x289c1cd8a069713 0x8b44114a07876e)) (q (w 0x3bb614d8ab09dd7 0x1ff2505c16b1415 0xb9a777c1270262 0xb1c778c3430692) (w 0x55c6d84ef38c76 0xed41d782e69deb 0x3bde25d86ea875f 0xc1277cc42d0972))) (q (q (w 0x1be464443058362 0x28361948a0c9df7 0x3bf64498adb1135 0x3b6277fc6711c49) (w 0x18ac4ed4ed98022 0xa641734f018fea 0xc160af83049e07 0x3c1608581190e19)) (q (w 0xc12780cf010f91 0x163c76343058026 0x13ac2df4f078b0a 0xebc57582e69e13) (w 0x301c2a787b29e17 0x59c12681a08f67 0x22b435e88da9e1b 0x5dc0b889349e1f)))) (q (q (q (w 0x3c4e36589049e23 0x18a464ecc9d0bd1 0x3c5e14e8f129e2b 0x3c66443811510d1) (w 0xe6278dc6cb0fe9 0x9f449a82e70202 0xa6c1cd83691326 0x281c63e83730532)) (q (w 0x1b2478ec6bd0733 0x3c545d685e89e3f 0x146c2178f130c52 0x274c47d86ef06e2) (w 0x3c86364890d0dee 0x3c84791ca371e25 0x3c963648f0f1e3e 0x3c9e2eb82610071))) (q (q (w 0x22341dc8f1706e5 0x3c9478e89010ae6 0x3c762b586c91e1e 0xb0c794c2f9144d) (w 0xa7469f4f2b86e6 0xa0c1b48f2d9e56 0x34ea797c8d1011e 0x1b2478c8f2f146e)) (q (w 0xdda797c6bd020a 0x3c840d186d90572 0x1b2448681050dee 0x1c5444642b995ba) (w 0x2b7415c89010ae6 0x3c3c2b58f1d1e5e 0x365215cc6c9020a 0x15145644f2189b2)))))))))) (q (q (q (q (q (w 0x13c41f584529e63 0x3cd651b8d3e9e67 0x3cba79bc8d117fd 0x276a78fc1051e3e) (w 0x24346ab8f130c52 0x1bdc4e98f230d92 0x1b2448681051e4a 0x3ce672f890a9e5f)) (q (w 0x269c3658a53120a 0x59c4468ea90f9a 0x3c8c2a286b91206 0x3c8e48086c9121a) (w 0x10144ed4f3b9e5e 0x3cf6365851f120a 0x3cf40a7815711e1 0x26942878af10c7a))) (q (q (w 0x34143e687cb13ae 0x214412086b90a8a 0x243479789011e76 0x1b2478782b91e3e) (w 0x2a9432a890a91e3 0x274c36c88fb0c72 0x1ae437b854f1206 0x2b747918871121a)) (q (w 0x3c3c15c8f1f11e2 0x1d417d42b98d92 0x18ac69f48f187b2 0x263442288f1128e) (w 0xb0c4bd8ef1068e 0x289c13e86c10592 0xddc1b9804f0762 0x4f443489350536)))) (q (q (q (w 0x236c1cc8133025a 0xa0c79643998d92 0x1b2446d88d1011e 0xa0c79b4aa59e6a) (w 0xda2778c8db04fa 0x2a963648ef1154a 0x4a44688eed1269 0x2a963648aa5026e)) (q (w 0x9f4795854f1751 0x34fc14e8373144e 0x3cd436488db029e 0x3bc67248d3e9753) (w 0x2ea41b4827d144e 0x1b24443823311b6 0x2e5c1dc8ef09753 0x146c28580fd028a))) (q (q (w 0x2a944348ba91e6a 0x1af415c86c90732 0xe6637b89d2828b 0x2402552ce3b042d) (w 0x269479287cb1d52 0x18a42f38f3d0dd2 0xee444686cb120a 0x3c74364890d06e6)) (q (w 0x51478b814f028a 0xf44098817e8f97 0x241431489db175a 0x146c1b983b90d96) (w 0x3f4364890d115a 0x51478b87cb028a 0x1f2e0a28f1706ee 0xae43e58acb10e1))))) (q (q (q (w 0xdf44864145828a 0x5163648145070a 0xb2a15cc54f152d 0xa9c194833d18ae) (w 0x2b2e2aa88548f97 0x2e5e27684f910a9 0x2152537ca6f05cd 0x2ea62c685830aba)) (q (w 0x170a61bc243186d 0x163c42a4ef18a06 0x2b6c26c8a1e9e1f 0x302619e8c08943f) (w 0x1b6271bc62b1c6d 0x3c7631c8f178df6 0x3c7e099839b06d1 0x116a791c7051bf5))) (q (q (w 0x347c23384b10806 0x3c963c287f89a3f 0x2602796c6710bcd 0x3c142324f2f8d96) (w 0x3cee365893e9e6f 0x3afa71bc0871c6d 0x141484ebf8cb2 0xb2416582f71e2a)) (q (w 0x15542ae80148523 0x19545dd850e9e7b 0x2f2c75e87fe9777 0x1a5a7a0c2531e7f) (w 0x253c69d094e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,548888),(1,130856783282338),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,7674638256168252850309),(26,70126110207819738898407560),(37,124824173590529663033212935),(40,119989023840511190087385094),(42,1035923583082487951),(61,178283314408939000453610389508),(80,900812294652559497),(81,954862087519273109),(83,30528771529002511677661189),(95,66800826099900788803485832),(115,1121523314164293729),(124,871608923411475771952847912968),(127,8191075032088595030158),(136,14942159953224739758086),(143,596754806935844924858555269256),(146,10330559509787811454981),(162,92914571714612),(163,69823878703367138647023751),(165,954862087519248519),(166,208913987936333),(174,56494056015493839417948360825565659140),(220,999920078253432979),(238,1035950524204638342),(245,7564052382712138514580),(252,11141374102),(256,86441664369572614550757395),(260,552174456161016907438387986568),(261,152458630924802334858062705820768063848457),(262,208914457780309),(265,1441214007326539793),(275,10330316306611169271816),(284,711654512695975969),(302,8265145769249180598430),(303,10330361346455935025169),(304,16108069005),(309,10920940921525658525704),(312,8412530502476195242009),(315,10773132750418941878276),(316,10773348923201055662084),(317,10773348927599370608644),(325,810742502202318980),(326,125355601207437),(327,1026919682362613892),(328,338959789750933655956196196517401809174664),(331,1324114368627269638),(338,1035923583082487942),(342,13577312602189103489072),(347,3837138962656105070600),(348,55531042054173),(350,940932356833184385908892803076),(351,549707644132933932576710770832),(361,1806001728584532012),(365,9150625515233592459423),(368,141301674082454),(370,13134536690777708732457),(371,102266259734690),(377,10773389486384832880644),(381,4169419064357461041160),(384,98967322140813),(386,549711874266461908909560070291),(387,8744747577974843482260),(388,99517547618454),(390,970634455147771775115824529414),(395,141303956103318),(400,16040525999),(401,130856783306895),(409,152464114477142015958780081212700852887598),(427,2287634982310930284564),(434,1117014767808053368),(453,833250051756556328),(458,122060220457095),(459,103915929829531),(460,1121520015763767465),(461,851279847053607069),(464,12685050012),(465,175926021447709),(466,140754200363161),(471,105014904504479),(484,66525352976425),(487,887298196832829572),(488,896305396087570564),(496,17181712543),(497,2150183033198643116711202311913476),(498,11953940565911115702276),(502,1040449724912836774),(509,1026937276964864197),(510,954875284611965060),(511,1026932878649892996),(512,1026937276696404100),(513,1026937276964839556),(521,12027736550504854511622),(531,1035941177416278159),(532,963883583378350214),(533,1035941177416278150),(534,1035945575865442438),(541,436900847075852320),(546,69822882502617717389164677),(547,8707894637619850805385),(550,435579043897361968613270922093486078681105),(558,127558852665545),(559,14429634655),(562,15053020595190753755202),(564,923326993851793540),(566,99135754491495030840434713),(567,932334193106534532),(569,881501563393400291938766487556),(570,986377388634980484),(571,8302034753246343725201),(572,119860593524899),(575,1585320401457225760),(578,13577312604388730732585),(579,208913383923781),(587,66498779292603295183642772),(590,186922681524277),(595,13577312604388730724400),(596,99135754568056224505602065),(597,12101532538946816909380),(599,8486515676192200433814),(643,1878056576125411401),(662,14430027911),(664,1932095923363209242),(670,3579078225700204052500),(673,12986944723789992796192),(675,1445708812404367385),(680,2150173130585465956269840052797468),(689,123160135106716),(692,3088737),(702,262472306053458110236139733022),(703,14430052487),(720,1441205211233648665),(739,14021056777623704404053),(741,74962293115141568198664312),(745,13134590744420476813348),(752,1013411081899679880),(804,175929444253737),(807,747683310117044252),(808,8892344074401180016785),(816,13429734148748914294828),(821,131957302001836),(822,131957301805228),(823,1085495068847775951),(826,18777597050402363529304283675741339692),(827,1648378493358686254),(835,1080995317645164718),(853,1085498367181308063),(855,990909025943101573),(870,222109402710102),(873,216190375977713672),(874,9445746397715198877729),(877,89464347903039054343864345),(895,1751936540138848260),(896,154487558414356),(897,1769950938648330244),(898,1787965337157812228),(899,136903559774294),(900,1751958533056086060),(901,1823994134176776196),(902,1842008532686258180),(903,9924825742699498405954),(904,27984830484),(905,231453372358724),(906,12349333657),(907,11843318661460032880688),(908,1769972931565568044),(909,454910296507981849),(910,762601289780493547769079939078),(911,229254349103172),(912,15089778950056423038980),(913,3186959),(914,3481873),(915,14430101705),(916,140752387932322),(919,3449113),(921,3514649),(922,3547417),(923,1085494516138713224),(924,3514653),(925,3547421),(926,3383583),(928,3547423),(930,3252517),(932,1387137825308483604),(933,3252519),(934,3285287),(936,14899929241),(937,3481897),(938,25502294061),(939,3547433),(940,14352044320389790793794),(941,14499618272979467206722),(942,1783483730447679532),(943,14942340130748496445506),(944,1819512527466643500),(945,1842030525603495980),(947,1031445275242373253),(948,152464114477134587713712420648475194359824),(950,216190375977730056),(951,20737523804),(954,207261498900500),(956,1801474489457164318),(957,7859141721854412128389),(962,3547457),(963,3187055),(964,3252549),(965,3318085),(969,3023177),(970,3481929),(971,3514697),(973,1860038329325281306),(974,219910379454550),(975,14610298737421724516418),(976,3318097),(977,3318111),(978,2271892347914856037619194541916176),(980,4464580495730469937225),(981,4464580457792821968916),(982,277323052425788736680382013444),(984,136901614051380),(985,59379332587549),(987,136901277941812),(989,105015440474142),(991,80273342496875),(992,756685010740740136),(993,8707908163811694452869),(994,4503234731298638596562915014361230),(995,1026900988382969956),(996,900800198816596040),(997,5030612046639154280240317201260593),(1001,7248191508),(1002,954843394345042004),(1004,3416421),(1005,3449189),(1006,3726625148993387438109),(1007,229253879078937),(1011,1080944183911415920),(1013,963850593599782998),(1014,1652879341253935148),(1017,3481969),(1018,1035908187637710950),(1021,684627416702812184),(1022,1008886589873487968),(1023,810728206269186100),(1026,24764162152),(1027,12987016787982040080457),(1031,657604719426961424),(1032,1387164214124421140),(1034,27985281116),(1035,175924612169745),(1040,169331569106985),(1044,140753663484094),(1045,1026930674324283433),(1048,7859249834636969386117),(1049,229254952820777),(1056,132506655137951),(1061,186923486978068),(1065,132506252443855),(1066,1117012568181407864),(1074,66527433310256),(1081,126459138834519),(1082,8892362091551219843205),(1089,111230030337156604477898832),(1095,7416419872882147139734),(1096,711649014467035166),(1104,13577312604388730732561),(1107,8301958157414907936913),(1109,15053034108739421585474),(1111,277318820447446740839849852944),(1112,887298197302730884),(1113,126459139768420),(1114,382835108606115869),(1115,1040457422434017449),(1117,1040449724912705683),(1119,1657386792057905169),(1121,15571148975),(1123,229254953082957),(1125,1035946125218201747),(1127,5571461702991948750868),(1128,1116976830361927800),(1129,569517405435038579036746072212),(1130,175925014814737),(1132,208912914194509),(1136,62129185398825),(1144,4169419070954866417681),(1148,77380144857964065217847501),(1156,1531279404750774345),(1160,123710025072775),(1162,99135643833552435346219033),(1164,66527433310240),(1166,279245718563225617),(1168,8855464075059792781364),(1170,8412616104406569263134),(1171,9150634525732254580777),(1172,55616823422432118175875205),(1173,1026930674324349033),(1174,8855464092651978825812),(1176,1080990362527146085),(1178,1116972980930379896),(1185,3113067),(1193,1085491220154384544),(1200,1008859096579031064),(1206,1585320400316006417),(1211,1643872141999194156),(1215,8892371098750475092164),(1219,15089828501747556081668),(1221,122113314174700370012741664),(1223,1589788262325731336),(1224,828761848849604741),(1225,6936804533563372576901),(1226,6383316631413488566420),(1227,136904701436071),(1228,34155881083312061513375785),(1229,14056905430107817680969),(1230,28412966809682178847457288),(1231,12618009843414641926169),(1232,169330495365145),(1233,14430101702),(1234,3383639),(1235,3416445),(1236,3121505),(1237,23690313820),(1238,486442092378947616),(1239,131401304367238),(1240,544759509646406076895413289100),(1241,8302039248048467902494),(1242,122060220391577),(1243,56826191963905616159858828),(1244,508962288934756377),(1245,1013428127551529110),(1246,4169450606598893994032),(1247,169328347684889),(1248,14906410421716085186592),(1249,187470893678624),(1250,262472003637517751443241058334),(1251,29319919505397767626555414),(1252,3449141),(1253,1761439),(1254,810730402070560798),(1255,101166211129494),(1256,1040432680335040662),(1257,1153058407294894249),(1258,12349333654),(1259,3416405),(1260,194069977014340),(1261,127558852591785),(1262,1044962121573015721),(1263,1044962121573015718),(1264,5608269612853527642136),(1265,3514721),(1266,2892097),(1267,1445708813008764960),(1268,2629941),(1269,127008023060630),(1270,3449173),(1271,123709487833238),(1272,23689863188),(1273,8449622213886123122823),(1274,1013428127148458119),(1275,8412724170455587283040),(1276,1153058409979388088),(1277,990909029768831124),(1278,67101249760377172994998414),(1279,9445818456959310438560),(1280,262470492037476332793191841836),(1281,118209849401479),(1282,7933005284632488460420),(1283,57732997103662120366743700),(1284,118210990096519),(1285,855785095612801159),(1286,175934679687200),(1287,14429708441),(1288,101715093651496),(1289,833251703238492188),(1290,1044947826982305928),(1291,105015844151461),(1292,3416373),(1293,382843355278901268),(1294,2924885),(1295,34155881083315910609543200),(1296,959379434061930643),(1297,8855464059666629992472),(1298,1071984270166769833),(1299,12819202210),(1300,29140279656480),(1301,3514709),(1302,1044936279962443912),(1303,3449209),(1304,8892371089404626256068),(1305,1153045213624918169),(1306,62128581353504),(1307,127005942423702),(1308,9445746390018014355616),(1309,689133764974657566),(1310,10478187500625012621324),(1311,12349366422),(1312,175928370511897),(1313,72846340961476933524832328),(1314,25568911396),(1315,25568911380),(1316,6174449684),(1317,53329870954521),(1318,3121529),(1319,2531420),(1320,50581091942420),(1321,208914793406556),(1322,25502162973),(1323,959379434061930644),(1324,21542379540),(1325,7416311777694326096017),(1326,6174449700),(1327,6491004971315137190306890821271753),(1328,136901613223960),(1329,113260906021007),(1330,3121473),(1331,6510067741),(1332,2531625),(1333,136901949644953),(1334,6789163015433608175749),(1335,6936759492618826801309),(1336,8412616116501197168692),(1337,86871619936289),(1338,3449161),(1339,68009604521225754697244822),(1340,257520848090832965900962103304),(1341,15532626928410053623816),(1342,900803498021822473),(1343,29058646048),(1344,279240770760917012),(1345,3449129),(1346,3113197),(1347,8302025743298779676831),(1348,3416156),(1349,2891868),(1350,53332488618016),(1351,3416172),(1352,1080973869852729385),(1353,2793564),(1354,8302025743298712887456),(1355,55531511914569),(1356,89464237222577360865640456),(1357,31435797966661148203360264),(1358,13134550210372348321833),(1359,250091696365773245791533867033),(1360,454914145604182084),(1361,89464348029142593159110694),(1362,594283460661206683532781674650),(1363,136899399024664),(1364,9187379352201889226776),(1365,75263048623324056102576276),(1366,486442092244631584),(1367,216190375977730068),(1368,99516943638678),(1369,187472437223449),(1370,414377898519240724),(1371,53332018634777),(1372,28723027988),(1373,18858024980),(1374,46733808017428),(1375,50583239565332),(1376,50583239565337),(1377,34088417493012),(1378,12987016787981905764384),(1379,633898146676441616215547707565),(1380,53332622934048),(1381,74961702846348959168045176),(1382,9445818464106941382829),(1383,2629724),(1384,2629740),(1385,7248150560),(1386,15973728443),(1387,21476286496),(1388,1261090910939324424),(1389,1531279404817883209),(1390,810733705034899477),(1391,486439342995701780),(1392,59379802611732),(1393,6174711828),(1394,175925081907225),(1395,99135643779503741924089881),(1396,25503309916),(1397,67102393593621030745907350),(1398,1080989268317151304),(1399,10330361346455935041553),(1400,8412616116498780954676),(1401,186923486978116),(1402,99136086609449551411879944),(1403,99136086609449551411879961),(1404,1387155418031357977),(1405,3547445),(1406,6641584521856076283929),(1407,229254349103124),(1408,1008926177124515936),(1409,3579082728199984250900),(1410,72844459150362295791755409),(1411,59380138156052),(1412,21542830172),(1413,3023201),(1414,34156139369260889183354897),(1415,120960977199261),(1416,14899929111),(1417,1261083214357930004),(1418,1531279404348022804),(1419,2531609),(1420,7822126636516986896468),(1421,2924841),(1422,1445673074249859080),(1423,1481701871268839432),(1424,279803768023161506162335227924),(1425,154485544845344),(1426,756683907134595081),(1427,29319845686869884097691656),(1428,136901949825174),(1429,186930197864468),(1430,27808430103891370167156744),(1431,257506036793998641153001570312),(1432,117108659953811),(1433,6174408736),(1434,3394583733124747935764),(1435,130856582103199),(1436,2629913),(1437,5704687645),(1438,1261089811427696662),(1439,2693440830085844377622),(1440,53329535434781),(1441,66497856775239681491239059),(1442,508960090381426720),(1443,136903425556564),(1444,15973728415),(1445,141303955832982),(1446,10330415389651463372805),(1447,62870636653085369849487502),(1448,105006917484564),(1449,238708374114582548),(1450,72845455256526777146785932),(1451,2150158273491421285300415744196626),(1452,716158662482231443),(1453,959354142341644435),(1454,508962289404780617),(1455,1445708812874547232),(1456,62870046267194771252543621),(1457,66499000599473590939918484),(1458,3579051200252001648669),(1459,50583239565341),(1460,53332622934047),(1461,53332622876703),(1462,53332488675359),(1463,53332153114655),(1464,53199193175658590463164552),(1465,140754200363177),(1466,7674552683927042113669),(1467,4169419070954866450457),(1468,25502294117),(1469,207264720265257),(1470,1715930838636208196),(1471,59380608049220),(1472,9445818464106941358256),(1473,113260906135695),(1474,279796513545776008663348224020),(1475,89464347903039054343880729),(1476,963871486267080856),(1477,186922681212948),(1478,186922681212953),(1479,8191286710067912761498),(1480,62870636662092569238446216),(1481,2150128559605231334346751075393563),(1482,227806659411078104409348145160),(1483,9150598490336890331256),(1484,66497856833787026402869393),(1485,2924652),(1486,123709488226502),(1487,123709756727494),(1488,14430027923),(1489,1117010915222388856),(1490,140752992346319),(1491,140752589406367),(1492,9150598493086474805368),(1493,5704491033),(1494,13356171399),(1495,633893310382804293647429370012),(1496,15101255830),(1497,1035946124144607385),(1498,828754151395762311),(1499,127006345199791),(1500,9445746396615486808224),(1501,4169432590551117111364),(1502,85837127803393394319007764),(1503,9445746393866908729503),(1504,118209849352345),(1505,9445818456958974943392),(1506,9445818456958303469725),(1507,9445746396066401747101),(1508,9187528003976283455560),(1509,7416419867934143488133),(1510,130857386434599),(1511,17181687919),(1512,1531279405153427529),(1513,3481957),(1514,828750302635278469),(1515,117111142907997),(1516,1121528813870391480),(1517,855787295844065437),(1518,846777897163235461),(1519,1035937873579024425),(1520,127558852092039),(1521,549701598839730554779156529287),(1522,123709488152726),(1523,1035953266741813289),(1524,1080989263015518249),(1525,127005942268039),(1526,67102393539577835217404049),(1527,5030552625516973389041000359534712),(1528,77380144641764890730840198),(1529,1044962121572753543),(1530,8560329696077853819015),(1531,131951059410985),(1532,21542871141),(1533,238048428556320),(1534,27985322085),(1535,101166613807254),(1536,99135754595085519187116040),(1537,71939277553794800009076881),(1538,14899929247),(1539,186922681409565),(1540,4169419074802418974737),(1541,1153049613215449287),(1542,130856313667743),(1543,17181687871),(1544,9445818455306821451935),(1545,12148007065),(1546,1121528813467541688),(1547,24764096613),(1548,508963939276103697),(1549,756688860172288040),(1550,810732055700734004),(1551,127558852591751),(1552,16175128745),(1553,132506655170729),(1554,12987016787981905764377),(1555,62129185300512),(1556,4624934140076169162931527503552660),(1557,102762421323924269040902169),(1558,99136086640987943144554504),(1559,27808430103891370167140360),(1560,123314603042287727034376258),(1561,12986944727639021322271),(1562,175929444081696),(1563,1585320401322975249),(1564,968361341596369043),(1565,968373436358566035),(1566,8892362091551220351172),(1567,1117018059497611305),(1568,17181630623),(1569,12986944727088862855199),(1570,10330559504839942021139),(1571,9150589481488167305336),(1572,4422030815271789737242769252040844),(1573,414377899526103060),(1574,1035937876733272169),(1575,29058531360),(1576,25300434976),(1577,66527433195552),(1578,62870636594536924620849285),(1579,9150490359409638965264),(1580,62871559003799854209179781),(1581,12987016787981436035104),(1582,983009019136208714960300400665),(1583,10330505466592283009046),(1584,7932996253789706584092),(1585,1603343596731015236),(1586,1603406819253616707),(1587,1585320400853270560),(1588,10367538587771379154952),(1589,229255758520412),(1590,1878063173799256149),(1591,544992736026427417),(1592,175928370397209),(1593,486445941139406916),(1594,72241878047169870420320452),(1595,9150553421901131186296),(1596,9150670547930928717944),(1597,74960817064825511073480744),(1598,104465752727702),(1599,17181687967),(1600,122060220711071),(1601,8560329696078257004680),(1602,2271892346101135253292025345753104),(1603,127008492937417),(1604,140753663484126),(1605,1026940575633997924),(1606,1603372184301797477),(1607,62267059304100378577125510),(1608,25502244956),(1609,3088476),(1610,66527433597013),(1611,8892344075504718184593),(1612,3088665),(1613,9445818460808339390640),(1614,8560329699376321839238),(1615,18858582120),(1616,59847953106111429574983815),(1617,132506655056073),(1618,175925820129311),(1619,1711543786435616800),(1620,99135754491495030974652441),(1621,1603340298196131876),(1622,25502195757),(1623,1117019716215095486),(1624,101166412406919),(1625,132506655113406),(1626,1391629878721429524),(1627,122060220211335),(1628,108312969494662),(1629,10330505466592283009044),(1630,257506036793989633953746812936),(1631,3088713),(1632,1085495069048881318),(1633,118210252030111),(1634,1441178272192004127),(1635,140753663410383),(1636,72845418376549429549342860),(1637,12751912999),(1638,65894390187793823386845316),(1639,208913383956557),(1640,3539036),(1641,132506655170758),(1642,544992736294903849),(1643,126458199482454),(1644,132506722295974),(1645,132506654941350),(1646,1819512527466668073),(1647,130857454854319),(1648,981902380337037398),(1649,4219251282054889266484086431613062),(1650,50581494562847),(1651,1878058775752704085),(1652,136905372786910),(1653,176477790969924),(1654,414377899526176800),(1655,2990417),(1656,53332622442525),(1657,7248265248),(1658,163281637867552),(1659,1004420928631373854),(1660,1004420927825969182),(1661,119989097659022580941733892),(1662,122609975451678),(1663,14429913247),(1664,13577312602189506150448),(1665,122059683848382),(1666,1585320401457291296),(1667,77380144799410671112659097),(1668,1585320401456857117),(1669,14610298739071461736514),(1670,122060219670551),(1671,127008022642823),(1672,229254684647492),(1673,1878060425221546052),(1674,1080983771162443888),(1675,1044947826981871749),(1676,59379802308640),(1677,1391669466240679972),(1678,8560226109437932347527),(1679,70126110207823037634510980),(1680,1044949476249747589),(1681,70126110207823587592184006),(1682,1153053461439037646),(1683,122060220711047),(1684,122060220735623),(1685,633898146676441610715506401425),(1686,66498484090639526938181777),(1687,72845455265533977341075596),(1688,59243416400319521383055493),(1689,53198639737299335484866695),(1690,15053002578593220976646),(1691,4169419077553211645984),(1692,1603338648727167049),(1693,136354877866071),(1694,8560081976655523119113),(1695,16644882519),(1696,175924880547857),(1697,12986944721041146249247),(1698,1085494518219350185),(1699,14698602694),(1700,106389051208803469509255191),(1701,1783483730783207455),(1702,132506654941382),(1703,1589837195694014549),(1704,12544240884268098854917),(1705,136905171468519),(1706,1076488417469587590),(1707,122608969900183),(1708,981886983952621719),(1709,12986944728737324933137),(1710,9445746397715132653728),(1711,34155991781790901944426516),(1712,9445782426511681839238),(1713,99135754586077220420763656),(1714,1035941177416278183),(1715,123709487833241),(1716,1044961020786016365),(1717,101165338624135),(1718,508963939276259396),(1719,1697910392141512736),(1720,8855464068462723014696),(1721,3579091735397427052573),(1722,6789217058628868120709),(1723,14430027929),(1724,136905372795064),(1725,111225344855152483302244369),(1726,1035950523265114246),(1727,1035946125218201734),(1728,50780529785106249844572200),(1729,828749752879423623),(1730,9445818456958974501009),(1731,828750302635262087),(1732,62870636653085369849487496),(1733,8855193826645483528232),(1734,4169432590551117070384),(1735,436895898468261917),(1736,6198813158030546354216),(1737,8191286718314249969814),(1738,1585320400987488287),(1739,55616491367525793297211525),(1740,1035932380249309352),(1741,136900472635432),(1742,194071386431580),(1743,10810269458237556883522),(1744,8560329699926614810820),(1745,77380144848956865694474416),(1746,3984965149813551693844),(1747,12544240884268099248148),(1748,13134590746619634556964),(1749,508960089374793760),(1750,9445818456959444656288),(1751,12986944727638283100185),(1752,10330415389101976133654),(1753,9445818456959444811977),(1754,140754200109225),(1755,990909029500035205),(1756,8560118005452407775367),(1757,4462669916623847844076646281920645),(1758,13909313446075121041416),(1759,1153054010859184318),(1760,86871083065377),(1761,67103094659984316997820566),(1762,169330495365149),(1763,206716307120201),(1764,127007486165158),(1765,4464580480335830614024),(1766,981897982155882520),(1767,15436030019),(1768,1153052361591603359),(1769,1013429776953188487),(1770,29058572308),(1771,1080990362527146057),(1772,9445746397715132317841),(1773,2924853),(1774,14430101654),(1775,7416307274094698725521),(1776,414377899526103069),(1777,23958298660),(1778,454903699102670889),(1779,15503909071),(1780,140753461674146),(1781,12986944728737324982289),(1782,1585320401457348639),(1783,1441185968370745361),(1784,8560068465856640852101),(1785,1153045213624918161),(1786,14899929223),(1787,238049972101145),(1788,72846340682231216505757705),(1789,119687567288493311217205314),(1790,127558852731015),(1791,15101255815),(1792,9445746397716004708505),(1793,187474316664924),(1794,122060220711065),(1795,136904701452423),(1796,9445746397716004724893),(1797,186923084324932),(1798,10330505461644010897425),(1799,20670750773),(1800,544997683828957251),(1801,887310291930628229),(1802,175926021431321),(1803,8302034753246612496544),(1804,27985092685),(1805,1153045214430683344),(1806,8892362091551219982469),(1807,1261023840260243476),(1808,123709823869082),(1809,8302034746649542385821),(1810,13577312605488242302993),(1811,136904768757944),(1812,10920940888539705516040),(1813,13577312605488242360361),(1814,127008962560169),(1815,72845344589573134576918664),(1816,175928370511901),(1817,7416311777694326096007),(1818,8486502191234996043910),(1819,8523301086745326813319),(1820,11141300287),(1821,131957436235919),(1822,127004935659670),(1823,12685050031),(1824,15101255833),(1825,7932928713543084351635),(1826,13577880060690827116624),(1827,1080989268317249641),(1828,127006345199785),(1829,8892375602350102446216),(1830,118207768764551),(1831,1062977070777532485),(1832,8560329682881567031432),(1833,70126220964836027025916037),(1834,70124486732196270763475077),(1835,7416419867933875028103),(1836,8560302670631463428232),(1837,238051851051040),(1838,8301863581822666064020),(1839,16712081639),(1840,123709488152729),(1841,9445818456959444263057),(1842,1044962120431952038),(1843,72846082459332233862955144),(1844,1153045214430617760),(1845,127008492732591),(1846,140752388038807),(1847,1153058409375580311),(1848,1153058409375604951),(1849,77380144799411770892746909),(1850,1040455223679312073),(1851,1013429776952729733),(1852,1261024939771871240),(1853,1261055726500126728),(1854,17614238560735380151456110419145769004),(1855,15101255839),(1856,12752191651),(1857,1121524411662123108),(1858,9150292209824074612856),(1859,117662039179350),(1860,1071983720276877513),(1861,136353737015396),(1862,136904633532516),(1863,130857387729065),(1864,8412679160296561352741),(1865,8892402627796626940069),(1866,6789163015433339715729),(1867,6789163013784072274065),(1868,111225344864159682557190192),(1869,132506655170726),(1870,99135754568063921825587268),(1871,193520556818461),(1872,14899929235),(1873,99135754523020228232028167),(1874,954848886466486293),(1875,89617714692196),(1876,1585320401457291295),(1877,990909029500002437),(1878,8117526773515532419205),(1879,6641575525653079162932),(1880,130857387474983),(1881,65894058146388948185825332),(1882,89464348029142593159110664),(1883,1035947774888738918),(1884,20737146928),(1885,118209849376921),(1886,828750302635253896),(1887,279807396018195551250484248622),(1888,7859141725702904152197),(1889,8523332621290513662121),(1890,1085494517078237350),(1891,981897982156111924),(1892,55616491367525793297137797),(1893,8560226109437932413073),(1894,7933059319581075726472),(1895,454892702644117536),(1896,968375085693083784),(1897,1085493417432424617),(1898,1035949974515990728),(1899,202864056467488),(1900,981897982156013608),(1901,8264952076524132671509),(1902,702640708921819161),(1903,8855247886883912065045),(1904,492749102924242514252317917318),(1905,8412526029114077519893),(1906,127008492609695),(1907,140752388079727),(1908,6789163015433339699345),(1909,684626310412361752),(1910,815244451555491975),(1911,8264848494286016135264),(1912,9445818456959310102673),(1913,596747854320938922644857962632),(1914,10330568523584068886553),(1915,140752388219079),(1916,1153047962806968454),(1917,132506655138014),(1918,102767107283347884472967198),(1919,13577880060690558427153),(1920,59848063728020279710761032),(1921,837764100033667234),(1922,15089819494548301324294),(1923,8302039248048468779060),(1924,77380144799411771899764896),(1925,549697972062271710891632468118),(1926,1013411081899679892),(1927,74961702855362755492569208),(1928,1116980128896811128),(1929,126455917502516),(1930,75264155630653002701127814),(1931,1121528813937500344),(1932,9150287705672744869909),(1933,1035908187637710935),(1934,1121528813467402409),(1935,55617266207344130883035289),(1936,12987016787981570220063),(1937,2150175607069896720337864199553028),(1938,3023169),(1939,594281345004011761899538546821),(1940,105016045478050),(1941,57128534139809961117761672),(1942,127558852329583),(1943,131956831289431),(1944,53332622876704),(1945,8301958181607116439685),(1946,1116993874000265303),(1947,2150158272886700134584116373004294),(1948,1121523312888774708),(1949,126457259679816),(1950,1013431426018943123),(1951,4077219946676008323065723569094708),(1952,4564039868334647805547381726953524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39ea7a1c0b90071 0x2c8c0c74f458e6a 0x3d1e34286f29647 0x2b2a634cc69031d) (w 0x163442a4acb8aba 0x1d44174f498b06 0x87412a818f1e97 0x29b446881a49e9b)) (q (w 0x3d3e4a3809b04a6 0xf647a789a110d1 0x206457d87db0b9a 0x19543648b79103e) (w 0x19540a287b3110e 0x21a27a8c6c9131a 0x2de41c1881f1bee 0x25ec37c898d1ea2))) (q (q (w 0x10b27a9c1450d92 0x3d5622b845b0962 0x39746c381610f8d 0x3b8c43f825314da) (w 0x3b8e1aa81050242 0x35a27a9c6f71ea5 0x34ea6b4c6dd07a6 0x394a7abc6c90c3e)) (q (w 0x1b244688d3f011e 0x2fec3cc4e539eae 0x13741ba843f074e 0x254422822d067a) (w 0x38b4728840500c2 0x2ffc14086cb1306 0x236c4a38f571ca6 0x1be438a88a5131a)))) (q (q (q (w 0x352c1e14bfb8d92 0x9e419487451ca7 0x73c133801f059a 0x196c3c2873b06be) (w 0x1ecc11187b9149e 0x221c0908c070a9e 0x10bc04d86351e9e 0xa9c38a88a517f6)) (q (w 0x1be44c681450b8a 0x1a042144bfb8d92 0x34fc7168e8f00b6 0x38ec3794f4f8a36) (w 0x1b941bc4e3b8432 0x3d3c69f829d1d1e 0xa141f885d69eaf 0xab42be4f598c6a))) (q (q (w 0x1fcc557851f0452 0x1dc420287cb134a 0xd6c716829d0ed6 0x1b24499814f1a7e) (w 0x2b042a0854d0236 0x3d5c79a8635028a 0x1be44c68bfb10d2 0x15f63648f530b46)) (q (w 0xa7474786e506f5 0x1dae7a98f4f1a7e 0x3c423e5c1b11269 0x8a432988a51eb2) (w 0x1ccc40f818b0dba 0x53c1ad877315f6 0x2fee0a2811b0d92 0x34c00883e908a9))))) (q (q (q (q (w 0x34e49a8c7b00ae 0x19a42168ee51e15 0x3d6422a8a77097a 0x34c002809307e2) (w 0x86431a88db054e 0xee410a81b1036a 0x2152069c5910492 0x6d406984e509e2)) (q (w 0xee42c88249042a 0x55c1148b5281a7 0x2fec06988a514ef 0x2b042a788870ed6) (w 0x15f41c188690236 0x5143648f530a36 0x15f64e487f081a7 0x3d4a3b5c29d1e29))) (q (q (w 0x34fa069c0d30d72 0x234404787f18e6e 0x272655b88690706 0x5141aa850b0d89) (w 0x1e4460089468d8b 0xb3468880610136 0xd24769828107a6 0xe0c6118bff1306)) (q (w 0x272431886c911b6 0x25c455b88690d8a 0x34c0a286c90dfa 0x39443ed8c8c8d8b) (w 0x2de44b488190c52 0x25bc04786550d96 0x27261c689670ffa 0x2fee314863d127d)))) (q (q (q (w 0x2fec32a8c8d1ca1 0x1b7c40c87db152e 0x2274047889b1803 0x1b2c5b688a31122) (w 0x5ac0b089c90a8a 0x34c37a838d02ce 0x1b2c4b449c98d8a 0x3d3e1c68a37191b)) (q (w 0x22027a9c5731bd9 0x28dc49f889d1556 0x27444594aab871a 0x2aac21783d91dfa) (w 0x14442878f53020a 0x20744f689e3180e 0x151436586df1032 0xe340a2851b1e9e))) (q (q (w 0x2aae1218b0c93a3 0x1b1406989c913a1 0x207c5bc896e9393 0x259c1ad8afb0dea) (w 0x1b1406983551db6 0x208a069c9c9028a 0x300432a80991556 0x215c37a838510ce)) (q (w 0x217c3658a9710c2 0x27240698545156e 0xf42069c6c5028a 0x384c22d49c9975a) (w 0x27462168d1f0962 0x24a2586ca2706e5 0x1ae40694929848a 0x187c72840d38d8a)))))) (q (q (q (q (q (w 0x130c194869a8d8b 0x301e25e84529803 0x2eea68fc6551b49 0x25dc3304bbb87b2) (w 0x8fc26f85ae92ef 0xa143628d3a9b4b 0xe0c3f88f5112f6 0x25c436488d1011e)) (q (w 0x3cd23f8c6c910d2 0x1b2443487f10706 0xece1d98aea8fe3 0x2bae5b681671149) (w 0x2baa728c7051a95 0x2752575c6c90a8a 0x2bac5b788a50706 0x1fc636488690fe2))) (q (q (w 0x1d4369c33d0da5 0xed41bd4aeb847a 0x3bf63ef872c876b 0xf844524f358316) (w 0x46c069897114ee 0x2adc0a286c90fe2 0x170a3f8c1450fe2 0x13cc35b4a7789ee)) (q (w 0x3d461c28f1c9e9f 0xe3478e4f578fe2 0x55c1148f349e3b 0x1b2c4304f358236) (w 0x3d76114818a9eb7 0x146c45983d91579 0x22ce0a28f3b0236 0x1fd255ec15716a5)))) (q (q (q (w 0x94c5368e5d02c2 0x1b643148d6b1102 0x2df45bc4a6d870a 0x3d7e32a83d91e77) (w 0x3b8c536886710ae 0xe144e981050242 0xf6468f4a6d8d72 0x18a45fd8e831302)) (q (w 0x1b2c53686d917f7 0x34c3f88385028a 0x2f841484a6d9eae 0xa461c2829d0ed6) (w 0x146c3658bfb1166 0x29b408d8f5706aa 0xe144e986b9028a 0xa423b5c0d30fe2))) (q (q (w 0x164470442918c52 0x29b60da81e49167 0x29aa148c6b90521 0x18e45b94bfb8772) (w 0x2eea5b9c7f101a6 0x1b2c4b489810a8a 0x2dbc38a88929a3f 0xa4468f893b10ae)) (q (w 0xe140a283550a36 0x34c4e98b730fe2 0x21ca5b9c7f1070a 0x146c5b989d30522) (w 0x1ae41c2814506aa 0x21ce3b580d30fe2 0x24ea38dc71b0289 0xe14069871b13a6))))) (q (q (q (q (w 0x259c0a28ab70fe2 0x1fc435c8145156e 0xb12069c76b10e6 0xefa38dc26304ca) (w 0xd04173476b8e2e 0x10a42f647f1868e 0x274e197869690e7 0x28da5b9c33d1af5)) (q (w 0x55c7ae4d1f870a 0x1a5458585ac9af7 0x9bc1ec8a1a9617 0x3a0e02b84289c13) (w 0x3b8e310862d12e5 0xb9a577c23f15dd 0x2447644f5781a2 0x25ec303898c9d93))) (q (q (w 0x3d8604289349ebb 0x238a6b8cbe91ae1 0x26c5164f639522 0x3d96306885e945b) (w 0x3d9e481860d11b9 0x3da6485861311b9 0x5400580110f91 0x2c5e58b83609ed7)) (q (w 0x3db64bc85f912e5 0x3dbe3108623128d 0x21525c8c3451721 0x79c0f681b5017a) (w 0x3d860488f609ee3 0x23b27b9c23310f9 0x1b2c4404f758d96 0x1841498a989eef)))) (q (q (q (w 0x3de61d782189533 0x32f27bdc3af06e9 0xefa65ec073047a 0x165c76c4f7d8efa) (w 0x3e06033818e9eff 0x9445e58c1d0349 0x2c861208b209f07 0x29aa1dac2a10769)) (q (w 0x19cc33a4f85875e 0xee40b38e3a8ceb 0x3e2605a849e9f0f 0x90c4f3c9e7078d) (w 0x3e3613483589f17 0x71a75cceb906c1 0x1ac1584f8f8a6e 0x3e4e03e89349f23))) (q (q (w 0x354068832710e5 0x35609a8b1881a3 0x282a439c5930a55 0xdf451b4a0b8706) (w 0x36e61c18db89633 0x2e3a54ec5f71539 0x1be46c24b8f8b3e 0x194612786509b0b)) (q (w 0x29ba7cac25708ed 0xf2c1f14a6f8736 0xf361e68b568797 0x3afa1f1c37d140d) (w 0x193433a4a078c96 0x34618f80d08ceb 0xc1218fc1211abd 0x9440d34305824e))))))) (q (q (q (q (q (q (w 0x357e2f880d296af 0x3afe11e80750321 0x3c3a7cbc0ad1e21 0x2fb47854f0f8b0a) (w 0x13940054bed875e 0x322469d4f9989e2 0x167c3408c029f37 0x1fb63f686769f3b)) (q (w 0x35727cfc1b50429 0x9044234d5d8b1a 0x8f45914fa18476 0x20cc3a74b2380e6) (w 0x167c1dd8f469f47 0x3e96044819e9e8f 0x3e9e427811510dd 0x3aca7d4c1211101))) (q (q (w 0x16342c18911002a 0x218408a88809223 0xcd41978762822b 0x3eae41588e29d67) (w 0x3eb6445860d1135 0x23aa7b2cf65109d 0x3eae4158fab0c16 0x362e5488d8b1ec5)) (q (w 0x110e221848d07f9 0x3d8e47786131309 0x3ebe48185f31209 0x25a27d8c38317fd) (w 0x17cc43049f793ee 0x17cc43f4fb390be 0x23242f988cc9f6b 0x182c2f9893e9f6f)))) (q (q (q (w 0x24f42ff89729f73 0x544484fb99f72 0x3ef61328cd89f77 0x2c32498c9311ed9) (w 0x17e44824b0d853a 0xb3c38e4f6d9216 0x3efe129814a8e3b 0x3f064a285f9127d)) (q (w 0x3f0e46e860f1205 0xd760a98cb506b9 0x328201fc03f052d 0xa8c20f81770102) (w 0xce01985189943 0x185c65acc9f0321 0x28fc7bd4fc580f2 0x81473b80ee9ef7))) (q (q (w 0x33c10c4205836a 0x1de27e4c58f1f8f 0x13c422d42d385a6 0x276e1e889da8ef3) (w 0x81605682490409 0xdea7e5c48d07fd 0x4bc3ff4fcd944e 0x2d0e0978b429f9f)) (q (w 0xf1a7e8c12f1269 0xf3a7e9c36105d6 0xfcc23c8011002a 0x90448c43f987f2) (w 0x1a4207899c9fab 0xc36381830c881f 0x35ba381c21d031d 0x3e026b7cdc709b2))))) (q (q (q (q (w 0x5642074fd782b2 0x3f66115888c881f 0x38323b6c3390ed9 0x1b244b84fdb847a) (w 0x3f7e19a8d4a9fbb 0x1db27f0c1b90029 0x14742d64fe380f2 0x313c3cc87d715ee)) (q (w 0x136412083391fc6 0x313e3388b488a3b 0x3f8e6e385691849 0x21a27f2c6c91219) (w 0xce44f34fe78d92 0xcf441649e789b2 0x58451b4fe98672 0x4e43fe4feb8706))) (q (q (w 0x3240774fed8256 0x123425a80109fdf 0x3fce08285189fe3 0x29a61598a6906c1) (w 0x9e27fac167139d 0x44c5a94ff7803e 0x211403a89469ff3 0x44c58b81909ff7)) (q (w 0x2c7e58f843e962f 0xd827fece5f1199 0x160c6444ddb9bb6 0x39ee03c8e7a9fff) (w 0x375c7e05001928e 0x50e07e81429baf 0x2c5e119826f162d 0x11927e0cacd144d)))) (q (q (q (w 0x3372801c4d1098a 0x1dc71450058ebe 0xd161a282e69c53 0x116a803c09708a5) (w 0x184c6295009812e 0x1f40ce500b8672 0x39961508e64a01b 0x2d32807c06f130d)) (q (w 0x4d428c501180de 0x13d42748ed8a027 0x192c3268882a02b 0x220e19486b68c9b) (w 0x10fc21c801d07c9 0x40662b486d0a02f 0x1c32641c4e91905 0x219a80dc1170212))) (q (q (w 0x23ea80ec8610bf2 0x114280fc9050bfe 0xdea810c45b00a6 0x13cc005502382ee) (w 0x95423b44e789ce 0x408e151902288ef 0x409614e837d06e5 0x409e464860b1171)) (q (w 0xb0a4f4c9e91041 0xa0c78f834116e2 0x2541288009015a 0x35144af43418712) (w 0x23bc4be89851282 0x1b24363860d0c0a 0x40a60b789ea96e3 0x25d2815c5890a45)))))) (q (q (q (q (q (w 0x18443028941116e 0x25027b1c9851ec6 0x308c74488ef0c2e 0x2dc27b1cf630cf2) (w 0x2dc67b189750c16 0x1b44526ca4d1285 0x40b612a85be9ec7 0x40be3688a8f1005)) (q (w 0x1b345b8cb711ec5 0x25f2366c97d12be 0x19325b8c95f16e2 0x17aa326c98509b2) (w 0x80a7b1c52b0dd2 0x1cac0aa80430e7a 0x2c840c882970af6 0x106c4a08079170a))) (q (q (w 0x26142958339080a 0xb4423086790dd2 0x1d3436687a308c6 0xe9c68f88ef0f3a) (w 0xdec0fc889f0452 0x25f41bb838710c6 0x354c5b8898912be 0x218c35d89510236)) (q (w 0x26244be8377070e 0x1aec4a8404396e2 0x25d41378af90407 0xe1c1bb429791de) (w 0x1f8457d829710c6 0x186c4ba826f1956 0x262468f88ef0086 0x149a14bc97d16e2)))) (q (q (q (w 0x257c14b8461932e 0xa5e5b8898912fa 0x118e570854512d5 0x39ba2bdc64b0dee) (w 0x46c2bd84630b12 0x218c32586bb12a2 0x1cd473c446382de 0x1e41378cab0fc2)) (q (w 0x18a44ba894111de 0x218c231861b0c4e 0x53c0bd816f113e 0x26244be895f052e) (w 0x1af4483429796e2 0x2dc44c482970af7 0x118c2308042852f 0xa5c2f786bd120e))) (q (q (w 0x25f44af8b711312 0x1aec55b89508087 0x11862c48c86852f 0x1dea231cd6506f1) (w 0x39b45d8461b8122 0x10a366c6f70b12 0x3054343472b8d8e 0x37d41db84bb1aaa)) (q (w 0x1b6437786eb0a46 0x15ea39ec5890dee 0x262439e896b052e 0x10c2ec895f0e56) (w 0xe0414b89068af7 0x1cae3638988852f 0x218c2bd8043052e 0x25ac366872a852f))))) (q (q (q (q (w 0x257c431857b052e 0xe1c39542978086 0x176439e872a8af7 0x1cae2a282028d9b) (w 0x167444f82311359 0x1494395864b0ad6 0x25ac0b786c71312 0x10c14b857b0d9a)) (q (w 0xcdc629404392be 0x105429142978486 0x19ee33d85e48af7 0x62a18fc3d9063d) (w 0x15d42d546cd8236 0x163c6e185ba8e57 0x1e7630a8e988e9b 0xdea055c48b0155))) (q (q (w 0x1b2c4a4448b82de 0x218e12185ac8f47 0x58446587a3129d 0x26c04187d51fd6) (w 0x18e46bc489f811e 0x265e2a58d3692eb 0x1cf43d14ae1926e 0x1ae44a68ae11296)) (q (w 0x21e410e894f070a 0x6941bb829b01aa 0x25d44aa889f0346 0x265a570ce3d070a) (w 0x2be649b89978476 0xcf445f83a71dad 0x3a5c06a88371416 0x1f32505c3830346)))) (q (q (q (w 0x59c44a8d95151e 0x94c4a584d90caa 0x5ac4a480d5034e 0xe0c44f8a0b02de) (w 0x1b2c4a740d5929a 0x195430486969417 0x1dbe3b7835a9643 0x10aa34ccf250d31)) (q (w 0x1b244a44b719bea 0x63c686843e970b 0x203440587350f2e 0x5440aa870c9957) (w 0x8a44134d0d88ca 0x1741bd4dc3847a 0x39be36488c09cdb 0x238a2bdc5870af5))) (q (q (w 0x89a53ecb2514fa 0x33344bf422780e6 0x2c68a8eb7079e 0x3762592c011002a) (w 0x1e44c74dd98b0e 0x64400e8516931f 0x275c3eb87350232 0x155c587401d8f9a)) (q (w 0x1a0421085e49cf3 0x5f40ba83ce9d2f 0x90419882b69d6f 0xdec15a8374856f) (w 0x23ea15ac3af02f6 0x3a6a818c82f012e 0x321202eccd300ba 0x40a196c32d065e)))))))) (q (q (q (q (q (q (q (w 0xf44291503382ea 0x151436187d4a06b 0x40e64708954a06f 0x253435e88e111f9) (w 0x18844aa903b8d72 0x40e281ec62911ca 0x392447250399cbe 0x1b646a988e10dca)) (q (w 0x23f435c903d129a 0xe1c72f89550d7a 0xa4635e82909c93 0x239281ec8e11299) (w 0x39c1bb503ba076 0x5bc3d140e78a4e 0xaca3d1ce49129e 0x33d619b807719ea))) (q (q (w 0x2ed281fce491415 0xc741528d6b1f7e 0xe1c78e837506ee 0x39241c38bb29ad7) (w 0xe1c4ba903f1292 0xa6c4e880349f7f 0x1b9c292837715c2 0x392436c86b91696)) (q (w 0x27461c3889f0346 0x24dc06a8af910f1 0x2744319863d129a 0x69410e8fbf12aa) (w 0x2b8206ac387113e 0xe1c06a894b0732 0x1e8c7df89552076 0xe6607e817e81ab)))) (q (q (q (w 0x239435e903911f9 0x253c28d842f0522 0x205a148c94d0d96 0x23c4ed4633847a) (w 0xe0c14e82c91b72 0x9942f447a39fd6 0x3b1a44fc8c10836 0x23fa4e8c5990b26)) (q (w 0x155423c49db8d92 0x39cc5e185bd15c3 0x2d2e13285ec95f3 0x27e25e0c3871781) (w 0x1ae44644e498dea 0x3fae46b88e11f7f 0x40e65e086cb1181 0x236a7fec8db1ffa))) (q (q (w 0x28b281cc84d2072 0x3c78a838d0c52 0x3fac3e04a2d84ca 0x3ff481c88cd145a) (w 0x236c5e086bd0ffe 0x3c0048013109a 0x2f061d3848a945b 0x3a9a570c55d15c1)) (q (w 0x243e4860b0c22 0x22a27f5c013001e 0x38ac21f83291a7a 0x99413184d91d32) (w 0x20243f9880b0f2e 0x40e672088c49a7b 0x3c00487c91a7a 0x3ef446b8dc70026))))) (q (q (q (q (w 0x179c20286711fd6 0x243e482650bd2 0x39bc4668013001e 0x195434890169a7b) (w 0x405e11889189fd7 0x2450788912072 0x9945e0800f0026 0x40e636088ac9783)) (q (w 0x39ba81dc56b0ea1 0x2f0669e85ef1782 0x14a269ec2311add 0x994245816f0dd2) (w 0x2400986c90fd6 0x1b243f5841b001e 0x233400780090026 0x106c5a5503f9782))) (q (q (w 0x23345e0903f1cde 0x1d446be85269697 0x102421c4bc182de 0x40fe3638b4a9afb) (w 0x14270bc55d1c2d 0x40fc5164051821e 0x12c42154a2d909a 0x2ee62ac8bb8a07f)) (q (w 0x3a62820c5750b4d 0x19c43794e999dae 0x232276bc3a70ad6 0x151432a87d50d7e) (w 0x35bc26c8ed70d2a 0x20243f98fe30482 0x24d43088a2d0da2 0x3b5e00780130012)))) (q (q (q (w 0x410e3088fd51459 0x2902822c6bd1159 0x411e51687d70f0a 0x1514824c6bb0fa9) (w 0x410c46d9047158a 0x90400780090026 0x2adc8225043945a 0x3b5c51686bb117a)) (q (w 0x46c7044ed7a086 0x41165fe8802a087 0x2449a86050da2 0x1f52823c00f0026) (w 0x24009811b0d7e 0x411c4649039001e 0x1b1c3fa5039945a 0x1afc55b88bca08f))) (q (q (w 0x4c00486c10ffe 0x412e51688c9001e 0x53c1bd83a71481 0x20343c287350316) (w 0x28b413282410da2 0x24d481c904b0c0a 0x40e600780130012 0xb2438d809906a5)) (q (w 0xb74132826305ae 0x309c454863d070a 0x22e481c86b90f8e 0x2400986891dae) (w 0x98e5168241001e 0x14921a9c55b0a31 0x1b6438dc6ef06da 0x40e637b8e709daf)))))) (q (q (q (q (q (w 0x1ffa825c263118a 0x2400986bd11c2 0x18a4826c7c1001e 0x4c35c87c72096) (w 0x2312825c00f0012 0x1f1a827c2630dee 0x2400986b9209a 0x36d478a504d801e)) (q (w 0x994827904b209a 0xf845c44f15801e 0x22a437b83850e7a 0x231435e87ff11c2) (w 0x3c54516818104c6 0x3efc00780090026 0x11c42c08e349713 0x3c5636489349c6b))) (q (q (w 0x3c00980091712 0x412e32a8b7e9f7f 0x1f1a826c17b03f1 0x200c4d386c116f2) (w 0x245c489350da2 0xf1a827c00f0026 0x97a828c33d047a 0xfb4454425f847a)) (q (w 0x184430988cd1172 0x2e2449a82650bf2 0xfb600780130012 0x2e2449a8e6f209e) (w 0x413e00780130012 0x1b44829cdd51019 0x22f451690558236 0x413c3ff8b89126a)))) (q (q (q (w 0x247df87eb07da 0x125a45ec00f0026 0x156c12a85bb09fe 0x203c082811310da) (w 0x1e1457d905106b6 0x16241f686d1101a 0x24d45168263118a 0xb8c16b839f1712)) (q (w 0x1ffc7df87eb117a 0x4c004800f209e 0xb8e0bd8bec84c7 0x40d21cfcd771b99) (w 0x8a41cf43ed84c6 0x11d41f6858b1122 0x98c234846f07a2 0x98c1e88526873f))) (q (q (w 0x9041188dcd1476 0x11bc23a839f1602 0xe7e28d826308d2 0x40d21f6c5410dbd) (w 0x35da436c2630b12 0x1b0464548bd87a2 0x148c2b585a91b3a 0x2c041cf83d1206e)) (q (w 0x11d4234846f10da 0x18143d54a3b84c6 0x1afc08289350f8e 0x2b2429d85190d76) (w 0x2adc3ea8263079e 0x15ac0a7816f0ff6 0xe7c1e885230a4e 0x11a4237886d1602))))) (q (q (q (q (w 0x28ec3ff826308ea 0x42c08c870a873f 0x28ee05981e290db 0x33825c4c10517ad) (w 0x11bc1cf8bd78d92 0x3efe131847508d2 0x238481bc6b91915 0x11bc23a8fbf10aa)) (q (w 0x24d2827c26308d2 0x1b2c6704fbf9f7e 0x11a42378475073e 0x98c1e88f0104c6) (w 0x3492780d04f0f82 0x1af478a504f8c4e 0x11a4237839f19c2 0x3c043ff826308ea))) (q (q (w 0x238406987c09e03 0x11bc1cf8ce10f7e 0x181c131847508d2 0x40dc35e87ff1e02) (w 0x98c23a846908de 0x3c067df87bfa092 0x17b42f2829d0c8d 0x32c61c18cb09f7f)) (q (w 0x2d4a81bc5811be9 0x255c360890d0236 0x259411481570d7e 0x416630a898ca0af) (w 0x1faa82dc4f508a9 0x3bb282ec129026e 0x5ac3f54eed82d6 0x1f43f5505f82c2)))) (q (q (q (w 0x1bdc45950618112 0x345400587be9167 0x160c2788dd3002a 0x1bdc2de8e690b86) (w 0x34560408fee8f7f 0x30d26e9c11b1579 0x8cc532c6e114ca 0x189c20b8d22a0c7)) (q (w 0x205e1218816a0cb 0x419e19b822d078d 0x16ba1d6c30f0759 0x19ea834c4d10a92) (w 0x14ec544467b8842 0xce01b8032a0d7 0x12de07b84b701d9 0x205a836c5950a49))) (q (q (w 0x271a5afc4db16be 0x36a2837c571098a 0x1b826d4c6551bc6 0x1e46554de3903e) (w 0x157c2ab800aa0e3 0x2e762108b9ca0e7 0xcc2ac85530015 0x41d62c085248067)) (q (w 0x78a53bc55914ed 0xd7a83bc0fd0202 0x14d40e350798226 0x16a425284e0a0f7) (w 0x914182507d8b5e 0x7941cb81ec860b 0x41fe11b83c6872f 0x18b637d862d0db1))))))) (q (q (q (q (q (q (w 0x420627586fb0b71 0xd4a4bfc41b12fd 0xe1c0d04353826a 0x42164ca828aa107) (w 0x326a6f7c22d1bdd 0x302c2914c9b8df2 0x1b5c2c486f70e7a 0x1682605c6f71ce2)) (q (w 0x31743ae8d4b0656 0x1cd44d38ca5194e 0x22343eb87cd0f0a 0x23dc2b5859d1a0a) (w 0x39c62a28241120e 0xe1453088dd0e36 0x23f460589010db2 0x2a24396471b8d76))) (q (q (w 0x1b7a844c545210f 0x400a845c9a70a8a 0x422c3e685af1886 0x49462f81550e1a) (w 0x15141209089188a 0x16bc24389d8824b 0x240a243c54511b2 0x199c7a749d98d72)) (q (w 0x400e0b185269e9f 0x159623384710ac9 0x333666684150015 0x3b1a844cc8711f5) (w 0x12ce29984b3091e 0x3b1a4c7c98f0b59 0x17042de84eb0aa6 0x1bec1268a771e0e)))) (q (q (q (w 0x170c27b89b29e0f 0x3f0c54d49b38b7a 0x3c1c47e862d1206 0x7bc12689b30a76) (w 0x140c41780770986 0x3c7446e84fd11f6 0x2f64789462d870e 0x18b45df88ff0f62)) (q (w 0x2d74481462d849a 0xe9c19c876a9367 0x1ae44818655174e 0x51446e8a330986) (w 0x1b642f7862d1216 0x18b63db8d6711fe 0x26f23b5c8150fdd 0x1ec431648158986))) (q (q (w 0x13e42768ec68c5b 0x11ac2ae8dba8f63 0x2efe53086d89537 0xe926b3c131033d) (w 0xc9c06c43a58dee 0x1b5e36b83a4864f 0x3da6ddc6cb11fd 0x22428181a7005a)) (q (w 0x237419b882f04ae 0x23f2783c3291e3a 0x69c09c86e11336 0x2374417808f04ae) (w 0x242c32a8339067a 0x240c1d285ef1e0e 0x2bc456f499b8d72 0x2b7e082813911fa))))) (q (q (q (q (w 0x22441784dd1379 0x23ec36b899b034e 0x14ec481865515be 0x266e35c83a50bde) (w 0x95c417876b117d 0x1ae448186551336 0x41fa3b5c8fb0a76 0x148c47f499b9612)) (q (w 0x1437586cb1aaa 0x2f6448286fb074a 0x35562c48dba95bf 0x242c5ec890515be) (w 0x299236bc6d70ed6 0x18b4446476b843a 0x195453282230dee 0x3d0443886b91206))) (q (q (w 0x2374048853b000a 0x1b5c31b890b0c7a 0x1daa316c387074a 0x1b5e12988710a9e) (w 0x237447e86550f7e 0x18dc31e8eab1216 0x18b435c8903074a 0x137460b869c8ed7)) (q (w 0x1954044882f0676 0x2b7c53081a695bf 0x17bc35c89030302 0x94c3b588fb074a) (w 0x2df45294adf8262 0x1dac57883a50bde 0x153c35c89030caa 0x2b7c43886bb11fa)))) (q (q (q (w 0x16246b0902a95bf 0x1aec47e814511fe 0x1dac1d280050dee 0x1baa3b5cadf11ba) (w 0x24146aa85b90d42 0x1dac48586fb0c42 0x35aa1d2c3a50c5a 0xe943108c1d0d76)) (q (w 0x1bdc0c08bbf0c5b 0x2bc403b82fa8ed7 0x195436b87bf11f6 0x1ae448186bb11fa) (w 0x170a3b5c76b1216 0x23f256fc2570f62 0x23725bec6bb028a 0x2b7c4178b7d0ed6))) (q (q (w 0x29923b5c8ff0dee 0x240c4858adf8caa 0x18b443882210d72 0x18863108f128c5b) (w 0x114c07780570859 0x2d7447d90310c4e 0x18b441786211216 0x2efc47f86b91206)) (q (w 0x2372310c6f70302 0x126c47e8621028a 0x16c42ac855d0926 0x23fc3b5853b0966) (w 0x16242c6888d1d8e 0x3bc22d8c5910b06 0x153c4cd462184ae 0x20bc438833d0caa)))))) (q (q (q (q (q (w 0x240c2de825704a6 0x23f448585b10d72 0x21c419e899a8c5b 0x195412b8253105e) (w 0x26f23b5c6b91206 0x242c4818655067a 0x1ae441784c30bde 0x14ec3b585c10db2)) (q (w 0x266e31685b11216 0x23ec47e86b91365 0x1dac2e0899b09fe 0x16c4485862d0a76) (w 0xce440a85c08ed7 0x1dac1c586090dae 0x242c2d886cf0caa 0x14ec35c890311fa))) (q (q (w 0x1ffa1c5c6bb0c5a 0x14946fa862d82c6 0x24146dd85b1074a 0x604530838b17b2) (w 0xe960b6862c8717 0xe2a2d8c1271cb9 0x301c5ba438b8dee 0x3afa274c09109d2)) (q (w 0x5cc81a462d9e0a 0x3b1a0b9c52502f2 0x1ffa0bcc4eb09ee 0x418a36bc17d02ea) (w 0x2b44572476b8a9e 0x1e4c242481590e2 0x105420d8d248f27 0x266e37b85890a46)))) (q (q (q (w 0x14b24d9cd210ffd 0x17c42e64b75884a 0x169a603c655177f 0x23f260ec5451516) (w 0x397c7894d5598ce 0x3bc652989029ac3 0x41fa783c6270db1 0x24127a0c871159e)) (q (w 0xf9c4e84fc38d8e 0x3b0e20d8c871d86 0x2742815ceab0749 0x3d9c6438ec309e6) (w 0x1afc53889211f5e 0x3d9e11a8fc49d87 0xc9a5b8cb711a8d 0x1a43824327897e))) (q (q (w 0x13f47b644bf80e2 0x18444854f6da03e 0x1afc1ff4faf91f6 0x1464246844f203f) (w 0x406680c85ae889f 0x5ec446822b1519 0x214436488ff0a4a 0x2404259853b0986)) (q (w 0x185c61188dca11b 0x40a447d850514e2 0x1b1c364890511fe 0x123c2b08471211a) (w 0x334c02e8428a11b 0x139473a8ec6a11f 0x184477d890aa123 0x3db44ed909111f6))))) (q (q (q (q (w 0x3db624784b3211a 0x42364e385731119 0x3db67b68ec313b5 0x424e42882412031) (w 0x12cc3648c8711fd 0x425e2598c04a12b 0x276a84ccc251201 0x1afc4815097a12e)) (q (w 0x16bc2b08d9d2137 0x2404282822b08e2 0x242c247853b0986 0x425c446909510a2) (w 0x36745ce89da9b3b 0x23fc4678524a12b 0x21c456e86c9043e 0x3b1c2a9855511fa))) (q (q (w 0x425c4468d9d212a 0x3db424784b310a2 0x1b243a888fe919f 0x200a467c8cf0966) (w 0x16d46444d9d98d6 0x424a2dac8cf0966 0x12cc29d84c30ea2 0x276c2da89011eda)) (q (w 0x233e55286f28b6b 0x36322dac5b51f85 0xcf435c89030c0e 0x1394485882f11f6) (w 0x130c76381790f62 0x16d4486848f0a76 0x2a9656e8ae28f63 0x1ec42a9855511fa)))) (q (q (q (w 0x16d4486838b0a76 0x1eee0ab87ba8f63 0x268a3d8c7b11201 0x112438d4d8d8962) (w 0x11266a385b5121a 0x11242828ce9207d 0x123c2598df51a8e 0x243423887b10b46)) (q (w 0x90484644498b6a 0x21427b6ca610772 0x3db40a78ee10f76 0x112c70386bb0ac6) (w 0x177428285090db2 0x123c26188ad1cbe 0x1ec42d185b5121a 0x1bac2388f13080a))) (q (q (w 0x112447f84b30dde 0x189c1b585e88897 0x123c7898e5f0a0a 0x1bbc23887b10b46) (w 0x16d4486844b0966 0x1412224c44911fe 0x112e37586a1209e 0x11c422584490db1)) (q (w 0x16d448687b10b46 0x23fa224c4b3091e 0x1aec2b0444b9ac2 0x168c24784490d43) (w 0x11262da890d0f62 0x1ae406985c71205 0x14ec48386bb11fa 0x1eee32a84848b8f))))))))) (q (q (q (q (q (q (q (q (w 0x16d448684b319d1 0x16d435c890c99d3 0x240c30487ba9ac3 0x2414674890b1ac2) (w 0x275c2e388dd0d96 0x1f443f987cd134e 0x904261853b0b5e 0x171e2da890d0f62)) (q (w 0x1ec42d184710d41 0x1a862da890d091e 0x158a3ddc0971f05 0x141428487bb0d76) (w 0x24343d885a3091e 0x298435086f50b6a 0x16d448685c710a2 0x26d444645638892))) (q (q (w 0x171e120823110a2 0x20744f186bb1aa9 0x3bc22e3c90d0b8e 0x243437a890b0d72) (w 0x11242b188ff0b8e 0x14ec25985b50f62 0x1b1c48644498986 0x158e35d890c8967)) (q (w 0x3a522dac8fd0d8e 0x8cc3d545c784ae 0x4e409f885110e2 0xf4c5bf46a1820a) (w 0x11d435085190f63 0x149481b814f0202 0x14e464386550a0a 0x3b0c35f89d11206)))) (q (q (q (w 0x11ac2388449115a 0x16d448289db0d12 0x40c422945b591fa 0xf4c80c84c309be) (w 0x2a4c288850f15ba 0x10bc2a781c90476 0x1b2447f8fc30836 0x26d47308900936b)) (q (w 0x1b2447f8fc30836 0x26d60e4854f154a 0x153c0e48e411549 0x2a32552c6c911fe) (w 0x2a9448084d90476 0x26d62a789b511f6 0x2232552c9d11911 0x8c1e542b5856a))) (q (q (w 0xf2e66685288047 0x127a56ec4ff1be5 0x19ea674c3eb0176 0x1f47f7467b8c32) (w 0x5e60bc85b880fb 0x3152171c24705c5 0x187c5f94c558116 0x170422485bc97e7)) (q (w 0x35560ba83768893 0x149408185371999 0xf9c456902b2006 0x15fc47d45378a32) (w 0xe940ca86ae9ac3 0x8bc30b9018832b 0x20bc47d890d09b6 0x223435d853b11ba))))) (q (q (q (q (w 0x65404780890122 0x3d020cac3a502d2 0x14cc666855f066e 0x14dc29d87511742) (w 0x2443ff88dd0256 0x23ec6b090310136 0x15ac5b443a5915a 0x372a29bc53b0ea2)) (q (w 0x14641e98527080a 0x1843ff812b0a6e 0x149a29bc3a51d86 0x15ac53c46af80a6) (w 0x8bc2938525080a 0x14dc044882f09b6 0x3b0c03083a50d5e 0xe967208900845f))) (q (q (w 0x158c28d89cd045e 0x8bc0ca83a4845f 0x195468987ee832b 0x2802117c5f5117e) (w 0x89468443a58ade 0x37ac4178ee110e2 0x241420d842511f6 0x27340ca88ad0d8e)) (q (w 0x2ec448085270a36 0x278c0b785250ad6 0x3b0c36841959016 0x3f3a0cac563032a) (w 0x40423a4537827e 0x11d666683ef0a72 0x3832357c55714d9 0xf9c23a49cd847e)))) (q (q (q (w 0x358429185370a32 0x29b6456842f0a4a 0x35841f385370a31 0x152c4384a7991f6) (w 0x24044e8853b14f2 0x30844854d098b12 0x31c466e88dd1ade 0x278c2d684c50ebe)) (q (w 0x11ec684856b1016 0x3294483853f11ee 0x2744368880d0f0a 0x9042ce888d1d86) (w 0x1aec48685891202 0x24347e1819510a2 0x1be40bc4d098d76 0x14920bccd090a76))) (q (q (w 0xb540014d139a12 0x3dc12380d9064e 0x18405a834d01e2 0x317c0c7882f11ba) (w 0x119c689814f139a 0x29e4368880d0e6a 0x342435d890d1d86 0x240412088ad0a76)) (q (w 0x654428846b02f2 0x13ec7a58caa939b 0x240412089cd0986 0x29e4368846b02f2) (w 0x2434761819510a2 0x273629d8d090d76 0x13e434a86fd179d 0x39143754bcf8986)))))) (q (q (q (q (q (w 0x242c48086fd09b2 0x344e12a85ba9957 0x22fc4178bcf1956 0x1fcc4e6890b0caa) (w 0x3b0c53c86d11012 0x14ec68486bb121a 0x50a4e6c6bf1206 0x2dfc1e985190d42)) (q (w 0x5e40a7890b0caa 0x21c42a589011762 0x243423581951d86 0x1afc481853b0d76) (w 0x242c32a8caa94f3 0x29e46fa89cc979f 0x10947e149cd9a12 0x342469386bb121a))) (q (q (w 0x32ae2628d4294f3 0x12f406c83270645 0xd3462a80f1048e 0x2b9c21c88dd0986) (w 0x12a4015882f080a 0x148c1e983ff0062 0x273453c85370a32 0x2404368880b0f2e)) (q (w 0x6544288a6d11f6 0x342435d890d1d86 0xc684d85c50a76 0x1be46fa8aa51c69) (w 0x29b44e6803102f2 0x16ea018c53b1a12 0x203439a8b111e9a 0x21442da88fb1b8e)))) (q (q (q (w 0x1aec4868a6d032a 0x142c018890b0a76 0x2f3c48141799a12 0xc8e40487f30d7e) (w 0xc44858dc702f2 0x23ec35d890d1d86 0x5e629d8d0914da 0xc448583231b8d)) (q (w 0x243453688fb1d86 0xc8e29d8d090d76 0x148c54a814f1e99 0x5e476383231762) (w 0x371c4068735139a 0x6544288a6d11f6 0x1aec48680311216 0x2402018c53b1a12))) (q (q (w 0x5e601888710a96 0x2dfc57286911215 0x1e143cb86f90872 0x203440586ef07a6) (w 0x1a8436883a70a32 0x240c08087ff1232 0x243476186bf0a72 0x21c4119853b0d76)) (q (w 0x37d40ca88510062 0x148c2028bb1029e 0x3f0a191cd0902f2 0x24341918ec7173a) (w 0xc8e0bc89cd0d76 0x23ec23a8ff30f55 0x1aec4868ec30646 0x8cc4e688ad0a76))))) (q (q (q (q (w 0x654428803110e2 0x53c6848df50a46 0x1fba018c1791762 0x19543038695151e) (w 0xfbc75b89ea82f3 0x1c0988a9a8647 0x275c58a443984a6 0x200c4d3875488eb)) (q (w 0x1a4627a8d148b6b 0xac2350c6170da1 0x10f434684051d62 0x11b603c861508da) (w 0xac434b82931e59 0xac43388eb08d1b 0x6323aac3391c56 0x44c43d49cd94fa))) (q (q (w 0x3f9c42d4a6d90b6 0x29f611d8cf094f3 0x2a5621484b91a05 0x2a6e1fa80b1093d) (w 0x2a960a881551ca1 0x1cd41e3818f0662 0x1a8448c880d0f0a 0x1c12588c6170452)) (q (w 0x1c225e7c15102aa 0x307a62ac3ab0752 0x1b244524c1f883e 0x1f9e78087e69a07) (w 0x1e430b8dbd0d41 0x345613188d69a13 0x349e43490571149 0x24626b0c6c91319)))) (q (q (q (w 0x1b2447a4dbd8466 0x37ae364885a9b97 0x239a703c6c9112d 0x8a44354e0d8d92) (w 0x39160b58bea9c6b 0xf02728c17d17d5 0x398625f83c71fbe 0x3a56096813d0fcd)) (q (w 0x3ac641d822d1131 0x2cec43d42398472 0x2eb2778c94911fe 0x41644a34f2d870e) (w 0x239a7a0cd8b11ea 0x1e1436489630c92 0x36e27a5c6d1101a 0x36e630f8fb10502))) (q (q (w 0x221c08282532109 0x263419c8b3b1d72 0x3d2c133895711ea 0x276c4864eb99e82) (w 0xee42c887c49edb 0x3db471c8eb88f8b 0x107c02d84250546 0x1f140e386c10fce)) (q (w 0x16c6dc8f2d00ae 0x3a6202bcd150fce 0x25c445283390462 0x3d2c47a8947131a) (w 0x1f9c02d837b074e 0x179c33881f91e82 0x1094796841f0546 0x15c68a805b1b72))))))) (q (q (q (q (q (q (w 0x15e3f382d90d7e 0x151411885730875 0x25944b888a50672 0x16e44ab88f5131a) (w 0xe9c37486e51e96 0x110c249837b03f2 0x19a435f80570bae 0x36e47a084250022)) (q (w 0x16c20f8f2d1a2a 0x3f343f382a30bce 0x1f9c02d82a31a2a 0x16c68a8fcc80af) (w 0xdea221c7e70546 0x1f163f382a300b6 0x13e421f80771089 0x3a662ae849f0986))) (q (q (w 0x278c74c8f2112e1 0x1dfc3c180bd14ea 0xce459d83bf110e 0x251c4c68965114a) (w 0x3db47a5895711ea 0x101436086bf1e82 0x3cb468a8db9084a 0x19a43f3805b083e)) (q (w 0x1f141d383b90baa 0x1f9c00880570886 0x2eb435c838e80af 0x110e02b87e70d82) (w 0xbe40f586c91de1 0xa041638d270bae 0x289c1d881c70cd2 0x1afc0a4837b03f2)))) (q (q (q (w 0x15c221861f1a3e 0x1b04212805300b6 0x1f9c00882a31a2a 0xa8c2118dc880af) (w 0x154c2ac8ed88293 0x23d44f58e0c83d7 0x372c47344238d76 0x108e21188e48887)) (q (w 0x2d023e2c33720fd 0x221c4228971066e 0x874122824b049a 0x25ec470898c9683) (w 0x243460f861d1ede 0x347e35d842f0d92 0x349e09581391269 0xf9c6dcc4f308b5))) (q (q (w 0x27a64f4907e9b93 0x256c43d8839066e 0x377c3648dcb91fe 0x27ac35f812b16b6) (w 0x372a74cc1670d86 0x2446ef819f048a 0x307c3f54dcb8272 0x23844b186231b96)) (q (w 0x27ac36488ff12b6 0x372e74c81670d86 0x24d45ad89e9110d 0x67c4228091066e) (w 0x2d0468f8d271bbe 0x372c4b2890d12f6 0x1aec0b389eb0d7e 0x38f421149e98d86))))) (q (q (q (q (w 0x108e0b3850b13d2 0x3ef20b2c1652019 0x27a613188d70c46 0x23364f486c71199) (w 0x98c30585ff1d4d 0x27a6281902c8bff 0x5a5a0c255192d 0x8cc37c858915f2)) (q (w 0x29041e088c5043a 0x3c0048013074e 0x20343c2826311ae 0x39bc45c85ff0da2) (w 0x39f2466ca2d119a 0x11fc2d485ad0a7e 0x1d1c4368b1491af 0x323c5d0474780d2))) (q (q (w 0x241257cca0302ea 0x38ac20285db0eaa 0xce45c38079087e 0x11b42ed89048eab) (w 0xfb43ac446d8ce2 0x23dc48382f30e86 0x1d0c3c3867685e7 0xb8c438427b84f6)) (q (w 0x30d444682330b16 0xc4c13d82e91622 0x241c45682f30d2e 0x1e143678f6d11ee) (w 0x20243f98803134e 0x20343ab86db170e 0xf6c1ea8d630672 0x2bdc48084c7087a)))) (q (q (q (w 0x1e5c21f84dd105e 0x1e430886d11016 0x10c4236427b8d8e 0x1d52179c6970d3a) (w 0x3c1428943138d16 0x1b1c20943d58f1e 0x1a6c263843107aa 0x9ec02482f30626)) (q (w 0x275c3cb87f3170e 0x200c40588090eae 0x23dc19c86d1101a 0x9ee42886110d92) (w 0x2152179d0751ced 0x3a9a189c5530ab2 0x3ef468a426384c6 0x2d2c7fe8d1487ab))) (q (q (w 0x2ae17a80aa87b7 0x14da17ac16f20bd 0x93c7e444318282 0x14de3058d6288db) (w 0x4242345c59f1b25 0x91c5f646db89e2 0x11e623c8b248eab 0x41923c3c6051ebd)) (q (w 0x101c8374af788ce 0x2c9619b8cbc880f 0xd72591c3371645 0xb44196435d8212) (w 0xcb60c089cc85a3 0x2d7a469cddd11a5 0xb4419949cd8486 0xcce3478fea85a3)))))) (q (q (q (q (q (w 0x362588c0791621 0x2d2e07b80ef0636 0x17ce44e85f31135 0x2a225adc4fd1935) (w 0xbfc0f6450d8a1a 0xe5a17fc301072e 0x1bca130c261060e 0x324401143018d0e)) (q (w 0x334a011c50f0a22 0x54008800b07a2 0x2d7e37c8ffe860f 0x8a466c8cd144d) (w 0x182c6454bed9c32 0x13ac27b8f6b060e 0x17bc33c8b5f159a 0x1bba183c2d70df2))) (q (q (w 0xb1c166836b86d6 0xff4005802b0b06 0xa0435b84eb09ee 0x3ee41a486651da6) (w 0x1be42f78307189a 0x17fe2ff88b8860f 0x23ea45cc00b0fcd 0x1b0446e4c4d8d82)) (q (w 0x11e2626cc4d0c2e 0x25fc33d8e7507d2 0x28ca647c6890bb2 0x14bc36f4a338df2) (w 0x150e26885429923 0x32f605e8667093d 0xa175c2eb0b9d 0x1a1e16c82df0d0e)))) (q (q (q (w 0x347e003800d013d 0x349e0b1816d0ff9 0x1a424efc61d13bd 0x15547004691816a) (w 0xe1c5ec8d6a9ac7 0x13b42c385ba97b3 0x364e0be837a9ad7 0x6c40f18f29042d)) (q (w 0x9147cf40ff81fe 0x17026efc5971b97 0x95c7744e019b1a 0x39be3078eb49c7b) (w 0x359a3c9c7931229 0xe9c1ba4d678122 0x11442498d229cfb 0x3a6637b83e09a47))) (q (q (w 0x36da56ec6f715b9 0x155429c4ea78ab6 0x24c72a4eb5836a 0x3ae61f4905a9cab) (w 0x1bba467c1b5119d 0x9b43864ed38b2e 0x3ba6311842c84db 0x3b2a778c5951901)) (q (w 0x4a44e44f218836 0x5b472b4f2d826e 0x3d060b18bb09caf 0x28ac3ad881d0419) (w 0x176c2098b150f1a 0x2b9c26984c7008a 0x1a745c38697031a 0x1cb43a787910fde))))) (q (q (q (q (w 0x183c23a86550672 0x1e92022c07907b2 0x3c120c6c5410a9a 0x8f412f818f008e) (w 0x245425184650f4a 0x275c46387971212 0x1b4468488031016 0x1e1c03c83d90c1e)) (q (w 0x257c48b86bd12ca 0x171482188ff04e2 0x1ee458a44758e6a 0x342c56d45db88ea) (w 0x2b9c25180470e0a 0x11d43cc87b9122a 0x257c48b810b0232 0x34e479b478d87b2))) (q (q (w 0x3c1469a44118822 0x8f419b8b2e8f4b 0x1e9c2e6865509c6 0x1e940248d390eb6) (w 0x2b9c48484a30822 0x1e643dc87e1122a 0x176c3c6847504e2 0x245c03c904311fe)) (q (w 0xf6430785c512be 0x23ec65189048823 0xa9c7b486170c02 0x138e4868c9508eb) (w 0xc422fc45f0b51 0x202c4f184e311fa 0x243412084750da2 0x202c4f1845e88eb)))) (q (q (q (w 0x9044868ec30da2 0x1aec47e8031029e 0x333c633445f91fa 0x275c51587cd103a) (w 0x38643e644e38482 0x138c287847d18ce 0x3412271c8fd0482 0x1cd44f18fd71e46)) (q (w 0x46436f881f103a 0x23dc48385110216 0x138c47e88ff0482 0x403c0c844e39526) (w 0x158c47e45118316 0x243437a871a8bb7 0xcc432f8d188e37 0x242c31b871a8cbf))) (q (q (w 0x151428584e3121a 0x321c7e1471b91f6 0x202c4f185a90ad6 0xc42ed8ec30da2) (w 0x176e47d88fd0482 0x16a23adc4fd1465 0x1e362b5859d1fb2 0x21c48188e571e7d)) (q (w 0x23ec115822510a2 0x3da43684225843a 0x29dc48884488f33 0x1be46d944498df2) (w 0x1e9e19e907e8f4b 0x101428c83d31a11 0x321c291843111f6 0x21442c4855b1bfe)))))))) (q (q (q (q (q (q (q (w 0x1e348444431832a 0x10c448089ab1fc6 0xc4428906310e2 0x195447e89db032a) (w 0x327c1134431920a 0x954428888d105e 0x16ec0a782530492 0x24042c486db0a52)) (q (w 0x3db420d853b0a8a 0x3aa444642278d9e 0x89c6ce86d08f1b 0x26d4438878711f6) (w 0x89e48286090862 0x152c428838b1201 0x1db2218c871102a 0x89c2b1478782ae))) (q (q (w 0x8ec53247e191fa 0x107c68e481590e2 0x19543048f3a9213 0x318a488c5c515e2) (w 0x36824d5c6090fb2 0x151427149b58c4e 0x15ac60744e38a16 0x55c4ce8b230dee)) (q (w 0x92412a888d105e 0x101447f8851043a 0x261c3b64a3380c2 0x133e267823d08ca) (w 0x2343ff8f3d0f7d 0x18451984cf105e 0x2bdc228845b083e 0x26d447f84e31202)))) (q (q (q (w 0x241c4d583d307be 0x142c34485c511ee 0x214426189110c4e 0x269c0a68655041a) (w 0x24443138d52829b 0x2414113890d0fc2 0x1fbc19c8b210ce2 0x21443b58871029a)) (q (w 0x89c48687e10caa 0x380c287414d920a 0x137c818845b07a6 0x5341c589010a8a) (w 0x2444313842f0986 0x2414113890d0fc2 0x24042a289bc829b 0x195430483390716))) (q (q (w 0x133e1208c6687bf 0x26f24d5cc5d1ca5 0x26d632a86090672 0x1efa4decc5d1a95) (w 0x26d429d8c35043a 0xf7c42884cf1202 0x1fe43fb878513c6 0x1f84488814d0d3a)) (q (w 0x1a2419c8227121a 0x1b1c0a6c6550c12 0xce42188814844f 0x151480988fc87bf) (w 0x29843dd44318a76 0x2dcc417818107be 0x195424284d911f6 0x24341c589010c12))))) (q (q (q (q (w 0x152c40a43df844e 0x10c4529448590e2 0x1f642e683d3090a 0xe2c48086090caa) (w 0x1fbc4d38227121a 0x904613422787be 0x28043c582bc8717 0x53215ec47d0ec2)) (q (w 0x5342598c0b1b76 0x151401888fc829b 0x5341c5890087bf 0x1c0a0a6c22710a2) (w 0xe2e5d88449029e 0x27621fac3f50a31 0x51446e8431829a 0x3662224c6bb11fa))) (q (q (w 0xd2c1a2447d8642 0x3c4c2248f38868b 0x12162c48ed48893 0x11262248c0b11fd) (w 0x2802248c4910bad 0x6a408144b38aea 0xe340b489288353 0x8ec428888d10e2)) (q (w 0x112448082410462 0x11241ef89008e07 0x18e41c28d7887bf 0x11244808a1f1216) (w 0xf7c35c89030e06 0x2744291470391f6 0x1e2e049863d142a 0x1fc41658e551e05)))) (q (q (q (w 0x20bc68b89d10d0e 0x242c32a85f11556 0x24143c5841512ea 0x22b431e809313ba) (w 0x240c1c284491202 0x1eda3c5c3df0d72 0x3a82381c78b0e06 0x15fc3ff8175062e)) (q (w 0x2be218bc7031b6a 0x1ffc5d08ea10972 0xc5c38183851406 0x11247388900862f) (w 0x2eca381c8510f6e 0x5344858e5f14c2 0x23740c086b91206 0x2374381878b862e))) (q (q (w 0x25c7704703862e 0x1a2438d47bb883a 0x176c36784491202 0x214418b842f11ba) (w 0x176e22489010f16 0x23742ed84311215 0x101454f4431862e 0x53c59645298a52)) (q (w 0x1582294caf10a52 0x21422b0c46708e2 0x14a448145db8f16 0x23f403c824107be) (w 0x240436787030ac6 0x10c447d85db0892 0xc5e35c831711ba 0x240418b84e30f6d)))))) (q (q (q (q (q (w 0x2df447f43df8892 0xf7e1ef88dd062e 0x10c618b814511fd 0x276218bc3170895) (w 0x242c21888dd044e 0x1edc1ef8851062e 0x16bc72d87d6844f 0x231c3e68542862f)) (q (w 0x103c2d28b1e87bf 0x10c64c3870d097e 0x32a2222c27f0889 0x385443844498c2e) (w 0x138e0598b548897 0x14a636d8ba11365 0x158e21085871c09 0x1e8a2d2c2271fc9))) (q (q (w 0x3db22edc61f0502 0xac3e146db844e 0xd1c17e8447013a 0xa042ed82c50d8a) (w 0x38b430f805b161a 0x32647ed402b853a 0x111e485809d9b8e 0x176e113890d0692)) (q (w 0x176c1628625088d 0x23c0458851105e 0x53c14e8227121a 0x276a223c8fb146e) (w 0x20bc2ed885102de 0x53c14e82c3068e 0x176e113890d146e 0x1ffc362c17513b5)))) (q (q (q (w 0x176c02784470e07 0x89c4868a3711f6 0x24340278702888f 0x5f41cf45db844e) (w 0x1cdc48586db1aaa 0xa74223827f0bb6 0x111e4568b0d146e 0x51c58684450e05)) (q (w 0x22b451b802b088e 0xae14e8227121a 0x51e11386c51219 0x1b6c222c41b1ec5) (w 0x18ac14e814706f6 0x111e3158c1e828f 0x1954113902f1219 0x242c7ac89031242))) (q (q (w 0x24c1638ef305fa 0x51c22387ff04fe 0x18ac14e88ad05b2 0x23fa0a3c227121a) (w 0x106c2b584478a3e 0x1a0c7328003080a 0x101422345db915a 0xc512856b0a42)) (q (w 0xa74315837b029e 0x111e4568147144e 0x132c19a832f0579 0x240434b86950b9a) (w 0x106c48185290caa 0x19e448586db116e 0xb9c1c884470ce2 0x269c4d287f30bb6))))) (q (q (q (q (w 0x200c40088090fb2 0x10bc47b89070da2 0xdec0a78227121a 0x51c513829d0c56) (w 0xaf600c8005115a 0x89c4868d4513b5 0xe7c49082bc888f 0x23fc0be8175116e)) (q (w 0xdec223890b0b4a 0x24344568147144e 0x42620a3c29d044e 0x23f44388f4d0062) (w 0xbc436811101da 0xcd419782c70ec2 0x1cd447b89070652 0x371c40589e3101a))) (q (q (w 0x1a5a088c227121a 0xe4408882bd8caa 0x19c4341832705ce 0x1440487f3115a) (w 0x63c03480610f56 0x203439a888d0452 0x446113890d1b8e 0x4440018d571449)) (q (w 0xdec0a7809d105e 0x24344568a271986 0x2844428829d044e 0x51c47d802b054e) (w 0x37c4828882e8223 0x20343c2829d0222 0xa9c50888511b8e 0x23ec0158227121a)))) (q (q (q (w 0x1e148284111828e 0x30321c8cdc7101a 0x131c34e439f8772 0x352c1d586770cae) (w 0x8a45e783c50fd2 0x241c338839f111a 0x20343c285d911ee 0x21446e388090fe6)) (q (w 0x89c48682a71422 0xaf40a388fb0056 0x24346e388090fe6 0xaf60a388fb044e) (w 0x2f3c1cfcd4b1231 0x284442888f70452 0x241c113890d054e 0x240c00c82bd066a))) (q (q (w 0x7e4446890b0056 0x426215ec29d029e 0x11ca018c0311762 0x23f457884478e8e) (w 0x2234114818f0062 0x1cd414e88f703f2 0x200c3ec89d7101a 0x23ec6e3880b13c6)) (q (w 0xa9c5088851028e 0x242c00c8227121a 0x169615e802b1206 0x31a2edc335078d) (w 0x80419781fd0956 0x315437f83c501f6 0x9dc2e940c78e46 0x23dc48380c70e86))))))) (q (q (q (q (w 0x1eac40587970e82 0x1cd40c785db00d2 0x1e1440187d90452 0x89c4868dc7101a) (w 0x352c22540c79206 0x2b44388107097e 0x176c06383d30072 0x8a43d5818f020a)) (q (w 0xaf42d2817b111a 0x6408882bb0582 0x203439a878511ee 0x242c1c8882f1b8e) (w 0x21440a388fb1206 0x243401582a71422 0x104a063c907044e 0x10f4220878f0946))) (q (q (w 0x3ee0aa81851e0a 0x1e5c07d8447031d 0x2c5408c85d90a36 0x200c4eb87d915e2) (w 0x23f447b880d0e6a 0x278c06386d70062 0x23ec4818dc71016 0x89c486890b028e)) (q (w 0xac50888510452 0x7e44464031854e 0xa7406386d70062 0x1b5c1bd40319842) (w 0xf1425f8d4a818f 0xad4114818f188a 0xdec34b814f0cb6 0x37c404582c70652)))) (q (w 0x241c45680c7050a 0x1afc47e861f11ee 0x20bc40687350f0a 0x371c40487f31c4a) (w 0x24341538a1110a2 0x3a3c338802b044e 0xa7401885c51d5e 0x31e0a388fb0bb2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,548888),(1,130856783282338),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,13023815693936053395461),(17,7708157478840888916332879760949320),(18,7674638256168252850309),(21,1040432681073319988),(24,69823878766415333668225076),(25,1013427027972497541),(26,70126110207819738898407560),(31,1324114368627269641),(33,876630),(34,18777495625969806758875034782032666644),(37,124824173590529663033212935),(40,14647097636781151133702),(42,1035923583082487951),(43,594281042772655960527213838468),(46,132506655170695),(61,178283314408939000453610389508),(62,62870046294220767264604295),(78,4464621012729456672785),(80,900812294652559497),(81,954862087519273109),(83,30528771529002511677661189),(85,1207024624592855044),(95,66800826099900788803485832),(99,69823399038479426535620660),(104,8523359642336978264207),(105,761166618121920597),(106,136903425990740),(115,9187518998431128535137),(124,871608923411475771952847912968),(127,4503133211751977227388334988443788),(138,8486204919017993052181),(143,596754806935844924858555269256),(146,262472607915901564626158215193),(161,6641530511650326749316),(162,92914571714612),(163,1040442026922156084),(164,15503843463),(165,954862087519248519),(166,810710062112079913),(174,56494056015493839417948360825565659140),(178,55616491376532992417734791),(185,999917325649174660),(188,508967237811044425),(198,2271892347914966736099684710367248),(202,968391029953863732),(212,82473305399323),(220,999920078253432979),(238,1035950524204638342),(245,8302030245798761267240),(252,11141374102),(257,16710983764),(258,557121078272726585324201902213),(260,552174456161016907438387986568),(261,152458630924802334858062705820768063848457),(262,208914457780309),(265,1441214007326539793),(274,4361173681124807036386197106843664),(275,16711581748),(279,4169428086950214533137),(284,1008893188419747873),(302,8265145769249180598430),(303,1261030437329993745),(304,72544293924459573616550036),(305,10939580516),(309,10920940921525658525704),(310,123615100264526885496700934),(312,8412530502476195242009),(315,10773132750418941878276),(316,10773348923201055662084),(317,445704357788503274202071466025),(325,810742502202318980),(326,125355601207437),(327,1026919682362613892),(328,9187505485976468881481),(331,544992736026370065),(338,1035923583082487942),(342,13577312602189103489072),(347,31435650181015183831539720),(348,55531042054173),(351,549707644132933932576710770832),(360,18611342099260499994968271632409772081),(361,3910993502291873857566),(365,9150625515233592459423),(368,141301674082454),(369,67103315863271821324558481),(370,13134536690777708732457),(371,102266259734690),(373,13134568226422339805229),(377,8302003221998215504005),(378,84122774044758),(381,4169419064357461041160),(383,66497561663366597893660820),(384,8855473105354496655534),(386,8191345248066774179987),(387,72846082621487660850421865),(388,99517547618454),(390,49183545467200383874201322732220628996),(393,9150598491986426708088),(395,4169401060405117526048),(399,34155991781790902280167453),(400,16040525999),(401,8523364153085176357026),(403,131402243891334),(406,84632186827337429963423764),(409,6653432569299380998138330962509873),(416,6678482549341814923397),(418,1085469776657268881),(425,1013427027301343385),(427,2287634982310930284564),(430,3209972179399069605907),(434,1117014767808053368),(437,140752388038823),(453,5679671444131413684637998088658952),(456,544997682217951249),(458,122060220457095),(459,66497561681378247422673036),(460,7895918115861831000198),(461,851279847053607069),(463,119688120731352864066371615),(464,12685050012),(465,175926021447709),(466,17614238573113873849913672600012554271),(470,1432179320012808222),(471,105014904504479),(473,8191196629828961018006),(474,127005338362006),(484,66525352976425),(485,67103426737414140121596054),(486,262470492369558262365773406226),(487,887298196832829572),(488,896305396087570564),(490,15571148963),(493,10939998310),(495,3726679198787596525600),(496,17181712543),(497,7047471480609208246420),(498,11953940565911115702276),(502,25502113877),(506,990909029768396933),(508,1031444175731146949),(509,1026937276964864197),(510,954875284611965060),(511,1026932878649892996),(512,1026937276696404100),(513,1026937276964839556),(515,3579060206902842753046),(519,3468379739159299039239),(520,64681257979041852273532953),(529,1040448625401127065),(531,1035941177416278159),(532,963883583378350214),(533,1035941177416278150),(534,1035945575865442438),(536,37364062443766697590314098054029955729333051080708),(540,8301958157964865118341),(541,436900847075852320),(545,136353804517416),(546,70126220901794979568205974),(548,99136381680793537099407385),(550,435579043897361968613270922093486078681105),(551,8117526774061730963588),(558,127558852665545),(559,64986404069048200412209175),(560,127008694264009),(561,69520835587228885514125462),(562,15053020595190753755202),(564,923326993851793540),(566,8301967182756440096913),(567,932334193106534532),(569,881501563393400291938766487556),(570,614083245889856362477454172185),(571,8302034753246343700625),(572,557138912068617926376648736870),(574,1076486767530934440),(575,1585320401457225760),(578,1035951623783432392),(579,1711421190419619872),(581,118210252030105),(584,8560320689428623818916),(587,66498779292603295183642772),(590,186922681524277),(595,13577312604388730724400),(596,99135754568056224505602065),(599,8486515676192200433814),(601,17614238573117500627372516487536672799),(603,7637744768020833730696),(607,14647043593583743614985),(615,1585320400853270553),(625,72845455256526777952116878),(627,1085487370991116421),(628,62569327638966539927036037),(643,1878056576125411401),(646,229253879210005),(648,1012719580152844817852717539348),(654,4169401057655868694553),(660,4706091024355347742649740711477300),(662,14430027911),(664,1932095923363209242),(667,99136381775375726545518600),(670,3579078225700204052500),(673,12986944723789791436832),(675,1445708812404367385),(680,2150173130585465956269840052797468),(688,123160135106767),(689,1040455223410811033),(690,123160135065756),(692,3088737),(701,123709488226505),(702,3023157),(703,14430052487),(720,1441205211233648665),(728,8301863581822666064019),(730,25300967469),(739,8301863588419735830673),(741,74962293115141568198664312),(752,1013411081899679880),(761,8486529181490973843486),(767,109962102513769),(781,7859218300090709098629),(784,9445818456959310045329),(790,1012719580079089380498696445958),(793,175924612112401),(804,175929444253737),(806,13577884560991651110985),(807,747683310117044252),(808,1085491220019667089),(815,454914142919532576),(816,13429734148748914294828),(821,131957302001836),(822,131957301805228),(823,1085495068847775951),(826,279808000370424893023302664236),(829,1085494519158989007),(835,8855473105354496630946),(837,932349587209052310),(838,61150491973822808911970412143250317320),(840,61964864567030738534408327),(844,11843318662559812943920),(848,206716306792489),(853,1085498367181308063),(855,66196547657539709675143308),(870,10330559516384881221654),(873,4169108289591672184840),(874,9445746397715198877729),(875,968372886065676340),(877,14362771508),(895,1751936540138848260),(896,154487558414356),(898,1787965337157812228),(899,136903559774294),(900,1751958533056086060),(901,1823994134176776196),(903,9924825742699498405954),(904,27984830484),(905,231453372358724),(906,12349333657),(907,11843318661460032880688),(908,1769972931565568044),(910,762601289780520574314646487046),(911,229254349103172),(912,15089778950056423038980),(914,3481873),(915,14430101705),(916,140752387932322),(917,106389051208812818512216095),(919,3449113),(921,3514649),(922,3547417),(924,3514653),(925,3547421),(926,1121522766153703608),(930,3252517),(931,841887784256970507512711421961),(932,1387137825308483604),(933,3252519),(934,68010194853064910488985750),(936,14899929241),(937,3481897),(938,67101729398243836627697809),(939,3547433),(940,14352044320389790793794),(941,1085491218744598681),(942,1783483730447679532),(943,14942340130748496445506),(944,1819512527466643500),(945,1842030525603495980),(947,1031445275242373253),(948,152464114477134587713712420648475194359824),(949,4169450596150110560281),(950,4169148825836944801800),(951,59379802349588),(954,207261498900500),(956,8560302672830822645896),(957,7859141721854412128389),(962,3547457),(963,34155364322247278636245000),(964,3252549),(966,106392113665575976560140340),(969,2292179711696922335178619168825369),(970,3481929),(971,3514697),(972,13873032506307473514548),(973,1860038329325281306),(974,111225344864155832655675433),(975,14610298737421724516418),(976,3318097),(978,1085491220154384585),(979,175929443983377),(980,4464580495730469937225),(981,4464580457792821968916),(982,277323052425788736680382013444),(984,108309143945317),(985,59379332587549),(989,532374972757682964120619630737),(991,9187559536327749345440),(992,756685010740740136),(993,8707908163811694452869),(994,175924612145169),(995,1026900988382969956),(996,900800198816596040),(997,74959267587872811111186552),(1001,7248191508),(1002,954843394345042004),(1004,3416421),(1005,3449189),(1006,3726625148993387438109),(1007,229253879078937),(1011,131951194325124),(1013,963850593599782998),(1014,33551602663459632861003820),(1016,837766848812695697),(1017,3481969),(1018,1035908187637710950),(1021,684627416702812184),(1022,1008886589873487968),(1026,24764162152),(1027,12987016787982040080457),(1031,657604719426961424),(1032,1387164214124421140),(1035,175928370339857),(1040,169331569106985),(1044,140753663484094),(1045,1026930674324283433),(1048,7859249834636969386117),(1049,229254952820777),(1056,132506655137951),(1061,186923486978068),(1065,132506252443855),(1066,1117012568181407864),(1073,1585320401457250321),(1074,66527433310256),(1078,14942245541958624911366),(1081,120410953269398),(1082,8892362091551219843205),(1089,9445818463007429754929),(1095,7416419872882147139734),(1096,711649014467035166),(1103,1044962120633180246),(1104,13577312604388730732561),(1107,8301958157414907936913),(1109,15053034108739421585474),(1111,277318820447446740839849852944),(1112,887298197302730884),(1113,1121520017038631069),(1114,382835108606115869),(1116,8855419053362740609158),(1117,1040449724912705683),(1118,7932829618957179732100),(1119,1657386792057905169),(1121,15571148975),(1123,229254953082957),(1125,1035946125218201747),(1126,12819202169),(1127,594280740282951134638903648413),(1128,1116976830361927800),(1129,69521167628600769326006420),(1130,175925014814737),(1131,58488181990143065556479070402932736032),(1132,208912914194509),(1136,62129185398825),(1144,4169419070954866417681),(1148,77380144857964065217847501),(1156,8560329696077853892743),(1162,99135643833552435346219033),(1164,66527433310240),(1166,279245718563225617),(1170,8412616104406569263134),(1171,9150634525732254580777),(1173,1026930674324349033),(1174,8855464092651978825812),(1176,1080990369707925609),(1178,1116972980930379896),(1185,3113067),(1193,1085491220154384544),(1200,1008859096579031064),(1206,1585320400316006417),(1210,136905372401833),(1211,277331515939669825596911108140),(1215,8892371098751414640836),(1221,122113314174700370012741664),(1223,240188780329932554224498057238),(1224,828761848849604741),(1225,6936804533563372576901),(1226,6383316631413488566420),(1227,508962289740226589),(1228,34155881083312061513375785),(1229,1121528263711842505),(1230,28412966809682178847457288),(1231,12618009843414641926169),(1232,169330495365145),(1233,14430101702),(1234,3383639),(1235,3416445),(1236,3121505),(1237,435607954788799593031473819598297850175513),(1238,486442092378947616),(1239,131401304367238),(1240,544759509646406076895413289100),(1243,56826191963905616159858828),(1244,508962288934756377),(1245,1013428127551529110),(1246,46525129998359798907724407845826060313),(1247,169328347684889),(1248,14906410421716085186592),(1249,187470893678624),(1250,262472003637517751443241058334),(1251,29319919505397767626555414),(1252,896317491789316228),(1253,1761439),(1254,436899746289098769),(1255,101166211129494),(1257,13577312605488510992431),(1258,12349333654),(1259,3416405),(1261,117659824758836),(1263,1040457422434017446),(1264,5608269612853527642136),(1265,3514721),(1266,2892097),(1267,4169401061504159391776),(1268,77380144799411771899355281),(1269,127008023060630),(1270,3449173),(1271,123709487833238),(1272,23689863188),(1273,8449622213886123122823),(1274,1013428127148458119),(1275,8486529217774857560160),(1276,1153058409979388088),(1277,990909029768831124),(1278,67101249760377172994998414),(1279,9445818456959310438560),(1280,262470492037476332793191841836),(1282,7933005284632488460420),(1283,34156176199688194714189870),(1284,118210990096519),(1285,126458064986196),(1286,175934679687200),(1287,14429708441),(1288,101715093651496),(1289,833251703238492188),(1290,1044947826982305928),(1291,105015844151461),(1292,3416373),(1293,382843355278901268),(1294,2924885),(1296,959379434061930643),(1297,8855464059666629992472),(1299,12819202210),(1300,29140279656480),(1301,3514709),(1302,1335320),(1303,3449209),(1304,8892371089404626256068),(1306,62128581353504),(1308,9445746390018014355616),(1309,56825896815999337094086801),(1310,10478187500625012621324),(1311,12349366422),(1312,175928370511897),(1313,72846340961476933524832328),(1314,25568911396),(1315,25568911380),(1316,6174449684),(1317,53329870954521),(1318,3088491),(1319,2531420),(1320,50581091942420),(1321,208914793406556),(1322,25502162973),(1323,959379434061930644),(1324,21542379540),(1325,7416311777694326096017),(1326,6174449700),(1327,6491004971315137190306890821271753),(1329,113260906021007),(1330,508966137695117344),(1331,6510067741),(1332,31434026881047496273068040),(1333,136901949644953),(1334,7895909108658213396501),(1335,6678505075586893078685),(1336,8412616116501197168692),(1337,86871619936289),(1338,3449161),(1339,9445818456958840709280),(1340,136353804386328),(1341,15532626928410053623816),(1342,6510329885),(1343,29058646048),(1344,279240770760917012),(1345,3449129),(1346,3113197),(1347,8302025743298779676831),(1348,3416156),(1349,2891868),(1350,53332488618016),(1351,3416172),(1352,1080973869852729385),(1353,2793564),(1354,963880284776284294),(1355,55531511914569),(1356,89466672481051857104838697),(1357,71334740884036637108084869),(1358,13134545706772720951337),(1360,454914145604182084),(1361,89464348029142593159110694),(1362,262463237929012188375112933380),(1363,136899399024664),(1364,9187379352201889226776),(1366,486442092244631584),(1367,216190375977730068),(1368,99516943638678),(1369,187472437223449),(1370,414377898519240724),(1371,53332018634777),(1372,28723027988),(1373,18858024980),(1374,3209972177199979241492),(1375,50583239565332),(1376,50583239565337),(1377,34088417493012),(1378,12987016787981905764384),(1379,633898146676441616215547707565),(1380,53332622934048),(1381,9150598491985956544632),(1382,9445818464106941382829),(1383,2629724),(1384,2629740),(1385,7248150560),(1386,15973728443),(1387,21476286496),(1388,1261090910939324424),(1390,1121520015763562641),(1391,508962289404420128),(1392,1013431426018992285),(1393,6174711828),(1394,175925081907225),(1396,25503309916),(1397,508946891745165329),(1398,1080989268317151304),(1399,10330613552982870114321),(1401,186923486978116),(1402,99136086609449551411879944),(1405,3547445),(1406,6641584521856076283929),(1407,229254349103124),(1408,1008926177124515936),(1409,3579082728199984250900),(1410,72844459150362295791755409),(1411,59380138156052),(1412,21542830172),(1413,279807698323500492044639010848),(1415,120960977199261),(1416,299613528734803709077787713540),(1417,1261083214357930004),(1418,1531279404348022804),(1419,3726481016211514793992),(1420,127005741097110),(1421,2924841),(1422,1445673074249859080),(1424,13577312605488040771625),(1425,279245718563242001),(1426,3837107434709196111889),(1427,29319845686869884097691656),(1428,136901949825174),(1429,186930197864468),(1432,117108659953811),(1433,6174408736),(1434,3394583733124747935764),(1435,130856582103199),(1436,2629913),(1437,5704687645),(1438,1261089811427696662),(1439,2693440830085844377622),(1440,8892344075504718160017),(1441,66498779238544706425299091),(1442,508960090381426720),(1443,136903425556564),(1444,15973728415),(1445,515045321926098099812703469702),(1446,10330415389651463372805),(1447,62870636653085369849487502),(1448,105006917484564),(1449,238708374114582548),(1451,6789108968389184987272),(1452,716158662482231443),(1453,8892375605650247983280),(1454,508962289404780617),(1455,132506655138011),(1456,62870046267194771252543621),(1457,66499000599473590939918484),(1458,3579051200252001648669),(1459,50583239565341),(1460,53332622934047),(1461,53332622876703),(1462,53332488675359),(1463,53332153114655),(1464,8486502193434623328456),(1465,13577312604388730871825),(1466,15503908999),(1467,4169419070954866450457),(1468,25502294117),(1469,207264720265257),(1471,59380608049220),(1472,9445818464106941358256),(1473,113260906135695),(1474,117661972242516),(1476,117111142457365),(1477,186922681212948),(1478,186922681212953),(1479,932341340871843994),(1480,72845455265533977341075592),(1481,2150128559605231334346751075393563),(1482,227806659411078104409348145160),(1483,9150598490336890331256),(1484,66497856833787026402869393),(1485,2924652),(1486,127008694264015),(1487,123709756727494),(1488,14430027923),(1489,1117010915222388856),(1490,140752992346319),(1491,140752589406367),(1492,9150598493086474805368),(1493,5704491033),(1494,13356171399),(1495,633893310382804293647429370012),(1496,15101255830),(1497,1035946124144607385),(1498,828754151395762311),(1499,127006345199791),(1500,9445746392767196111008),(1501,4169432590551117111369),(1502,85837127803393394319007764),(1503,13134590746619634556996),(1504,1035946125218226310),(1505,9445818456958974943392),(1506,9445818456958303469725),(1507,9445746396066401747101),(1508,9187528003976283455560),(1509,7416419867934143488133),(1510,130857386434599),(1511,14647012049144898576388),(1512,1531279405153427529),(1513,3481957),(1514,828750302635278469),(1515,981902380337037433),(1516,75264524615080670601093270),(1517,855787295844065437),(1518,846777897163235461),(1519,1035937873579024425),(1520,127558852092039),(1521,549701598839730554779156529287),(1522,123709488152726),(1523,1035953266741813289),(1524,1080989263015518249),(1525,127005942268039),(1526,8458705741914987886233798327255112),(1527,5030552625516973389041000359534712),(1528,77380144641764890730840198),(1529,1040457422433755271),(1530,8560329696077853819015),(1531,131951059410985),(1532,21542871141),(1533,16711409817),(1534,27985322085),(1535,101166613807254),(1536,13577744987886713684072),(1537,71939277553794800009076881),(1538,14899929247),(1539,1603343596663906372),(1540,4169419074802418974737),(1541,16711950551),(1543,17181687871),(1544,9445818455306821451935),(1545,12148007065),(1546,1121528813467541688),(1547,24764096613),(1548,508963939276103697),(1549,756688860172288040),(1550,53332622876752),(1551,127558852616327),(1552,16175128745),(1553,132506655170729),(1554,12987016787981905764377),(1555,62129185300512),(1556,4624934140076169162931527503552660),(1557,102762421323924269040902169),(1558,99136086640987943144554504),(1559,27808430103891370167140360),(1560,123314603042287727034376258),(1561,12986944727639021322271),(1562,175929444081696),(1563,1585320401322975249),(1564,968361341596369043),(1565,968373436358566035),(1566,8892362091551220351172),(1567,1117018059497611305),(1568,17181630623),(1569,12986944727088862855199),(1571,9150589481488167305336),(1572,4422030815271789737242769252040844),(1573,414377899526103060),(1574,8449509598051546505268),(1575,14899470447),(1576,25300434976),(1577,66527433195552),(1578,1751958533391613983),(1579,9150490359409638965264),(1580,62871559003799854209179781),(1581,12987016787981436035104),(1582,983009019136208714960300400665),(1583,10330505466592283009046),(1584,7932996253789706584092),(1586,1603406819253616707),(1587,1585320400853270560),(1588,257515709381282286892631638024),(1589,229255758520412),(1590,1878063173799256149),(1591,544992736026427417),(1592,175928370397209),(1593,486445941139406916),(1594,72241878047169870420320452),(1595,9150553421901131186296),(1596,9150670547930928717944),(1597,74960817064825511073480744),(1598,104465752727702),(1599,17181687967),(1600,122060220711071),(1601,8560329695528098078856),(1602,2271892346101135253292025345753104),(1603,127008492937417),(1604,140753663484126),(1605,1026940575633997924),(1606,126458870366295),(1607,8892371100951109099721),(1608,25502146651),(1609,3088476),(1610,66527433597013),(1611,8892344075504718184593),(1612,3088665),(1613,8892375605650248040624),(1614,8560329699376321839238),(1616,1040442025512673415),(1617,132506655056073),(1618,175925820129311),(1619,1711543786435616800),(1621,12986944720490987782175),(1622,25502195757),(1623,1117019716215095486),(1624,11342651527),(1625,132506655113406),(1626,4464580457792821952520),(1627,122060220211335),(1628,108312969494662),(1629,10330505466592283009044),(1630,72845898136035275568423069),(1631,3088713),(1632,1085495069048881318),(1633,118210252030111),(1634,1441178272192004127),(1635,140753663410383),(1636,72845418376549429549342860),(1637,12751912999),(1638,8043748802220925706402),(1640,3539036),(1641,132506655170758),(1642,544992736294903849),(1643,126458199482454),(1644,132506722295974),(1645,132506654941350),(1646,1819512527466668073),(1647,130857454854319),(1648,981902380337037398),(1649,4219251282054889266484086431613062),(1650,50581494562847),(1651,1878058775752704085),(1652,71334740861516989435453573),(1653,176477790969924),(1654,414377899526176800),(1655,2990417),(1656,53332622442525),(1657,7248265248),(1658,31434764813860839438417937),(1659,1004420928631373854),(1660,1004420927825969182),(1661,119989097659022580941733892),(1662,122609975451678),(1663,14429913247),(1664,13577312602189506150448),(1665,136350045757470),(1666,1585320401457291296),(1667,77380144799410671112659097),(1668,4464440867097980248089),(1669,14610298739071461736514),(1670,2150158270771006118226982751887364),(1671,127008022642823),(1672,229254684647492),(1673,8302034753246813462673),(1674,1966243),(1675,1044947826981871749),(1677,1391669466240679972),(1679,900812294652584073),(1680,1044949476249747589),(1681,70126110248358183530209478),(1682,1153053461439037646),(1683,8265109703064537825376),(1684,122060220735623),(1685,633898146676441610715506401425),(1686,66498484090639526938181777),(1687,72845455265533977341075596),(1688,59243416400319521383055493),(1689,53198639737299335484866695),(1691,4169419077553211645984),(1693,136354877866071),(1694,4464621025928227135519),(1695,16644882519),(1696,175924880547857),(1697,12986944721041146249247),(1699,14698602694),(1700,106389051208803469509255191),(1701,1783483730783207455),(1702,132506654941382),(1703,1589837195694014549),(1704,12544240884268098854917),(1706,118209849376915),(1708,981886983952621719),(1709,12986944728737324933137),(1710,1153045213558153376),(1711,51081285320316933118812245),(1712,136355548889175),(1713,9445746397715937599641),(1714,1035941177416278183),(1715,7416311779893550694533),(1716,1711495417118883909),(1717,8302025743298712567953),(1718,508963939276259396),(1719,4464621025928227135520),(1720,1080989266169765993),(1721,3579091735397427052573),(1722,6789217058628868120709),(1723,14430027929),(1725,1261055726500126740),(1726,99135754595081671299113028),(1727,1035946125218201734),(1728,50780529785106249844572200),(1729,828749752879423623),(1730,1085491219684073617),(1731,828750302635262087),(1732,62870636653085369849487496),(1733,1080973873006977129),(1734,14430118095),(1735,436895898468261917),(1736,6198813158030546354216),(1737,118210252030087),(1738,1585320400987488287),(1739,55616491367525793297211525),(1741,136900472635432),(1743,10810269458237556883522),(1745,77380144848956865694474416),(1746,12987016787981905371153),(1747,12544240884268099248148),(1748,508963389520125988),(1749,508960089374793760),(1750,9445818456959444656288),(1751,12986944727638283100185),(1752,10330415389101976133654),(1753,9445818456959444811977),(1754,140754200109225),(1755,990909029500035205),(1756,8892375591354986168456),(1758,544992733677461529),(1759,1153054010859184318),(1760,86871083065377),(1761,86871082541081),(1762,169330495365149),(1763,206716307120201),(1764,8892375595753301155976),(1765,67103463518287554891948182),(1766,981897982155882520),(1767,15436030019),(1768,1153052361591603359),(1769,3210116303932994347033),(1770,29058572308),(1771,1080990367828877417),(1772,9445746393866841620625),(1773,196266382622740),(1774,14430101654),(1775,8080529675635695755414),(1776,414377899526103069),(1777,28991914076),(1778,454903699102670889),(1779,15503909071),(1780,140753461674146),(1781,117657945710616),(1782,1585320401457348639),(1783,1441185968370737169),(1785,1153045213624918161),(1786,14899929223),(1787,238049972101145),(1788,72846340682231216505757705),(1789,119687567288493311217205314),(1790,127558852731015),(1791,15101255815),(1792,9445746397715669573792),(1795,117658348363806),(1796,3726625148993387438100),(1797,186923084324932),(1798,117659019452456),(1799,20670750773),(1800,544997683828957251),(1801,887310291930628229),(1803,8302034745000006516893),(1805,1153045214430683344),(1806,8892362091551219982469),(1807,1261023840260243476),(1808,123709823869082),(1809,8302034746649542385821),(1810,13577312605488242302993),(1811,136904768757944),(1812,10920940906132227260433),(1813,13577312605488242360361),(1814,127008962560169),(1815,72845344589573134576918664),(1816,175928370511901),(1817,7416311777694326096007),(1818,711654505246326809),(1819,8523301086745326813319),(1820,11141300287),(1821,72544035679055238495723670),(1822,8301863588419735814289),(1823,12685050031),(1824,15101255833),(1825,7932928713543084351635),(1826,127005942292615),(1827,1080989268317249641),(1828,136905372541112),(1829,8892375602350102446216),(1830,118207768764551),(1831,1062977070777532485),(1832,127008022921351),(1835,7933005276386017091719),(1836,8560302670631463428232),(1838,8301863581822666064020),(1839,16712081639),(1840,53171412006147201214733123673506594825),(1841,9445818456959444263057),(1843,72846082459332233862955144),(1844,1153045214430617760),(1845,127008492732591),(1846,109414158876807),(1847,89464237222577361335427080),(1849,77380144799411770892746909),(1850,1040455223679312073),(1851,1013429776952729733),(1852,120410818732189),(1853,10330568534579856269337),(1854,12349259839),(1855,15101255839),(1856,12752191651),(1857,963883583378350223),(1858,9150292209824074612856),(1859,117662039179350),(1860,1071983720276877513),(1861,136353737015396),(1862,136904633532516),(1863,130857387729065),(1864,8412679160296561352741),(1865,8892402627796626940069),(1866,1080963426908545158),(1867,127558852731087),(1868,16711950495),(1869,132506655170726),(1870,99135754568063921825587268),(1871,193520556818461),(1872,14899929235),(1873,99135754523020228232028167),(1874,954848886466486293),(1875,1013427027636887685),(1876,1585320401457291295),(1877,990909029500002437),(1878,8117526773515532419205),(1880,1008893187614048289),(1881,1842034377115516977),(1882,1013431976647188637),(1883,968382232652865668),(1884,70126147069782688925884552),(1885,118209849376921),(1886,828750302635253896),(1887,1261048029516038161),(1888,7859141725702904152197),(1890,1085494517078237350),(1891,981897982156111924),(1892,60755311558116503454924933),(1893,8560226109437932413073),(1894,7933059319581075726472),(1895,454892702644117536),(1896,968375085693083784),(1897,140752186753183),(1898,1035949974515990728),(1899,1153058409375580375),(1900,981897982156013608),(1901,8264952076524132671509),(1902,702640708921819161),(1903,8855247886883912065045),(1905,1121528814003601508),(1906,127008492609695),(1907,140752388079727),(1908,72846377778403339872559238),(1909,684626310412361752),(1910,99517144965255),(1911,8264848494286016135264),(1912,120410953269407),(1914,10330568523584068886553),(1915,140752388219079),(1916,1153047962806968454),(1917,132506655138014),(1918,154487088390169),(1919,13577880060690558427153),(1920,80273342496881),(1922,15089819494548301324294),(1923,1153058409308299448),(1924,77380144799411771899764896),(1925,549697972062271710891632468118),(1926,1013411081899679892),(1927,9150598493085333971064),(1928,1116980128896811128),(1930,1116972980930379863),(1931,1121528813937500344),(1932,9150287705672744869909),(1933,1035908187637710935),(1934,1121528813467279513),(1935,55617266207344130883035289),(1936,70126220901798828529885329),(1937,2150175607069896720337864199553028),(1938,3023169),(1939,594281345004011761899538546821),(1940,105016045478050),(1941,57128534139809961117761672),(1942,7342632903184512917653),(1943,131956831289431),(1944,53332622876704),(1945,8301958181607116439685),(1946,391859900382437401),(1950,1013431426018943123),(1952,123709487784083),(1953,59243748473242993550229637),(1954,1950106469487812616),(1955,13892968607),(1956,1117016417612955768),(1959,77380144830927622167199917),(1960,136905372737705),(1961,1585320401323089951),(1962,70126184003803232857030790),(1963,6862963503626974257287),(1965,126454038454296),(1966,9150666049822886010953),(1968,9150490368207477612664),(1970,8412471985919958523928),(1971,36573585040478146920652820),(1972,8855247895680609230900),(1976,41210530509533317509903960959219826808),(1977,1008892084880678937),(1978,126455112196136),(1979,126454306889756),(1980,67101729398244386517729422),(1981,101166613782678),(1982,27917795376),(1983,8228175710559159967784),(1984,10330361346455935041543),(1986,1121490876088180889),(1987,8855473105351409393817),(1988,71334740861516989099909265),(1989,436900846270545937),(1990,169328347815977),(1991,1004404982089474194),(1992,89464347903039054343880711),(1993,74959046177398833338679416),(1994,8302034753246343667857),(1995,74959267587870612826202232),(1996,1013429776953188485),(1997,9445849990952928608343),(1998,8523328117690885988497),(1999,67103463518288104782012566),(2000,85772108308513),(2001,163284255154217),(2002,5903647236803349586053),(2003,6198808653876867432469),(2004,8486204891529061244949),(2005,1026930677478531177),(2006,8412471989218493407262),(2007,8855337974270226407476),(2009,8486529178192438960152),(2010,8412417925680926089244),(2011,1035953269560516713),(2012,1035953272043544681),(2013,65894058146376852752597022),(2015,74962256325246109626204358),(2016,77380144857964063808282786),(2017,126455917781044),(2018,4464440851152645595156),(2019,67103020796430335752716433),(2021,1026935627428962436),(2024,74961259836229473207877752),(2025,11807303344999421444116),(2026,544992736026542105),(2027,10330568516987066195975),(2029,1261048029516054545),(2030,136354475016279),(2031,14610330271414202277919),(2032,8191345273908451582099),(2036,92368641335345),(2038,8265100695865148883040),(2040,1076480171736342663),(2042,101166211129497),(2043,10773348923201055662093),(2044,238708374383042582),(2045,9150485859658302169097),(2048,693321382779867170222953979929),(2049,118210788794515),(2050,262470492037476332793191866409),(2051,7674750867053080682641),(2052,8560226109437798195345),(2053,66528037117984),(2056,10330415394599735599109),(2058,8043721778971679006760),(2059,544992736026542111),(2060,4464580493531446640672),(2061,15089733919008555704326),(2062,8855473066865884733464),(2063,959378884239335556),(2064,1044949476249731207),(2065,127006344994951),(2066,127006345175209),(2067,1026930677142986857),(2068,127008023060633),(2073,118207835963539),(2074,8191322731717166416004),(2075,123709756727431),(2076,136904768757975),(2077,14429659231),(2078,8412670122860602630185),(2079,1035942826683719814),(2080,12986944727638283509791),(2081,3726625148993387438105),(2082,25300967525),(2083,1035908187637710969),(2084,1121476580557750356),(2085,62129387118660),(2086,14429765791),(2088,175929443950609),(2089,25300475924),(2090,544992735221162009),(2094,7896021699202881994838),(2096,7895895594564756512854),(2099,175924612161553),(2100,1585320400316342304),(2101,3416285),(2102,120410952949910),(2104,7647018130937722546051923788955673),(2105,995412629462950021),(2106,123709756727446),(2107,6936696433976968110220),(2108,1387137824704405529),(2109,995397782834733202),(2110,7140240110045289796707033200984080),(2112,9187564039927511089359),(2113,1121484278414360724),(2115,2302044),(2117,27985190997),(2119,8892371100950370828488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c1b686e90a49 0xae0188e8f0056 0x24347d78e9b14e1 0xac4ed4031844e) (w 0x243414e81470062 0x152c6d7402b844e 0x90422f8c5e8063 0x1e4285838b1202)) (q (w 0x1a82063c19510a2 0x89c48680c71932 0x31c65188fa818f 0x1afc481814d1216) (w 0xdbc11240c791ba 0x3bc44399019111a 0x3ae422a8ec70986 0x21446d2882f011a))) (q (q (w 0x240422e83f113be 0x534481861d0a52 0x106c002802b11ba 0x15a4113890d11f6) (w 0x24042a290290f32 0x534481861d0a52 0x106c651890b1ed2 0x2374113890d11f6)) (q (w 0x3ee47e80050056 0x23f4113890d04f6 0x237448586db018e 0x178c37941078056) (w 0x8c444641118a56 0x1bcc2b5859d0b5a 0x278c3f98e2b0ce2 0x1364350880b1012)))) (q (q (q (w 0x242c06380fb0c2e 0x243401588dd0db6 0x2ec44804119844e 0x1b6c083816f0232) (w 0x15a435041079966 0x1674480888d1d52 0x3ec083856b0b12 0x89c48680c711fa)) (q (w 0x3ee36d802b11ba 0x16242ce878d1201 0x278c37981078ad6 0x328c47d86a11016) (w 0x1b6c01588dd0cf2 0x149208cc227121a 0x51e36d80fb0dae 0x1b4440589e3020d))) (q (q (w 0x4647b486db028e 0x41e0158227121a 0x2ec442884751201 0x1b5c08388fd032a) (w 0x237411386db01f6 0x31c4ed40fb8056 0x31e113890d11fa 0x329424384b31d51)) (q (w 0xf1419582311886 0x202c3c289a713c6 0x23dc483880d1006 0x23fa083c23105d2) (w 0x1b2447d8f691946 0x237408386a10da2 0x23341dc888d018e 0x243401580fb074e))))) (q (q (q (q (w 0x328c7b440c7844e 0x237435086d111f6 0x89c48686c911fe 0x162477d41078056) (w 0x243436488ff0233 0x51e0638901044e 0x1624114875110a1 0xee444686c911fe)) (q (w 0x240407d8227121a 0x51c48540c7818e 0x20343c283c50672 0x3ec1d388dd020e) (w 0x1d72015c0c70056 0x13142d640c78656 0x41e0988fa481f7 0x89c486802b1f85))) (q (q (w 0x51e46c8c848057 0x344a0a6cc7511f1 0x11c469241858ab6 0x7f625e8426832b) (w 0x3382100c58d1e11 0x2522112c5830b1a 0x15cc4c742278822 0x19e4355427b8456)) (q (w 0x32408187c6856b 0x5dc3e342bb8422 0x322a160cb31057b 0xaea1c5ce790b3e) (w 0x91c05681db0582 0x163c64541db83aa 0x165464542bb8b0a 0xebc0ed44138b36)))) (q (q (q (w 0x13020edc0b31192 0x2e3c64540e981d2 0xb020ebc55703ae 0x14c0744427815a) (w 0x17c25880f481d3 0xc74192831901d2 0x6d400884270432 0x75c5a181e70f8e)) (q (w 0x76c05680b5048e 0x155c5b1405f819a 0x17c05a838a81d3 0xebc2cf821680bf) (w 0x232402f82e70366 0x3a464580cf0166 0x17e05a824703b6 0x74c12382c10421))) (q (q (w 0x17c09787c70192 0x2cc46483af015a 0x1b2435e897a80bf 0x2adc01580e992b6) (w 0x2d415d89670826 0x25ea02fc05f129a 0x3e140e9c95b0d92 0x2d420980b31192)) (q (w 0x2f6a02fc05f10be 0xb9c3e381b903c2 0x33c06680c91916 0x2b405a80b31192) (w 0x6c415e41d780be 0x91c0eb82170432 0x2cc1d7805f015a 0x2adc4b3405f9192)))))) (q (q (q (q (q (w 0x74a0ebc85f1e7a 0x2adc42f903314d6 0x322c4b3855f129a 0x8540ef85331e7a) (w 0x3341cd802b019e 0x232412381b10422 0x2adc2c8896683a7 0x4bc093894d10be)) (q (w 0xe6c01581d303ca 0x5c410a8211019a 0x6c402f82471192 0x75c4a641d38772) (w 0xac0978127019e 0x7a44db81e30422 0x6c41dc81d320ee 0x3a20e9c05f048e))) (q (q (w 0x217c560802b196e 0x3bc15d853b00fa 0x157464580cf09da 0xaa074c2490aaa) (w 0x1b244bd86bd1582 0x1f1c044885f0a76 0x232415d80f301fe 0x33c12484ed01de)) (q (w 0x17c2aa855d1916 0x322c0bd846c83af 0x27ba0edc5550aba 0x76c79481e3040e) (w 0x1f1c01381d712b6 0x13b407980ff01de 0x155464580cf00be 0x2324124855d0576)))) (q (q (q (w 0x21fc41e805f01d2 0x311a02fc233047a 0x23481a40e98b32 0x13fc5d084531a52) (w 0xc8c22b40ff8836 0x76e68787e683af 0x343a0efc55907e9 0x164c0ca41e182da)) (q (w 0x4fc09787e6840f 0x7740298e4a8423 0x3ad20eec4fd1472 0x6e450242bb8b0a) (w 0x164c29242bd8b26 0xc662ac89fa8583 0x2eca18ec6c71301 0x223c5ea87e71176))) (q (q (w 0x116a191c16f1cae 0x3ab4013841b0c7e 0xfbc278855903be 0x5f40ba87e6864b) (w 0x104e2c487288717 0x3cca213c6c919ad 0x140488e4b1dd2 0x1dd2223c3eb08ce)) (q (w 0x1b2443d444b8236 0x117e3178da288ab 0x5d475b83d108a1 0x41d4666446d82fa) (w 0x36ca23ac1751742 0x188c44f44878b02 0x12ce364895c8957 0x12042708cef0cc1))))) (q (q (q (q (w 0x15142a588788903 0x138636489588983 0x8a294c6c912b5 0x15c432c89d7134e) (w 0x10ec532877d0ada 0x8e2a28339186a 0x2162299c699078d 0x2adc4aa456981aa)) (q (w 0x165c7cf458590ce 0xfde1fb800a8b1f 0x165668a88b106e9 0xdcc2f386e50db1) (w 0x165e14e83850c52 0x10c2148c291126d 0x10c608b810919f6 0x2adc2d2c6bd0055))) (q (q (w 0x176e2a28b5c8ba7 0x26b22f1c4f90b85 0x18243c946298ada 0x196e47085a48caf) (w 0x1b7233bca4716f1 0x1a6658a8a2b103a 0x238c41683d905f5 0x306c0308bcb0112)) (q (w 0x21bc1298e5d034e 0xe1c33b81050242 0x15a42cb88e1109e 0x3c0217dc5a50d76) (w 0xe1c5f58bd50b62 0x160c6b145b184a6 0x58478084390016 0x1c545d285b102d6)))) (q (q (q (w 0xe1c59d887f0dee 0x217c35d85690b4a 0x213a17dc6b905f6 0x195434c45b18cb6) (w 0x23844dc8d9a8d33 0x1b1611487868d57 0x1e436288b31135 0x1b143df893c8d8b)) (q (w 0x2e8478046c584aa 0x13fc20d89091a42 0xe2c5d846278c4e 0x5ec17985ba8daf) (w 0x2c7461a42f38b16 0x1b5c179889b0452 0x256c313893d00f2 0x253408d82550d8a))) (q (q (w 0x1cc36942f38d76 0x14ec5604627847a 0x189c41e82f30d8b 0x23ac35d894d0236) (w 0xbec2cb86b90d56 0x44c6ea42f38b4a 0x189c40f8b788c4f 0x2b92355c8eb10de)) (q (w 0x44c369c33914b2 0x238443f46d78056 0x1aac01586d70db7 0xbcc17d85970d72) (w 0x39ba179c6bd0056 0x210c19b82fb9f46 0x58403087e70112 0x94c72e8d87034e))))))) (q (q (q (q (q (q (w 0x1f7450d8885020a 0x410c1ec8867070e 0x25e4015826f128a 0x1bdc78346ab91e6) (w 0x2b7445146d7870e 0x1ccc12f8d7b1086 0x219c76f83610ee6 0x25544bc826f0dae)) (q (w 0x266c4b146d78056 0x23cc4aa86ab0dae 0x1ae417986bd0d76 0xedc5db42f38b2e) (w 0x1b5e35d85848d57 0x1af4015896f0302 0x20cc3e6470385e6 0x1c6e2b98ea90e1b))) (q (q (w 0xf1c198832b11ad 0x1aec06a4723994a 0x219c5fd88a30e36 0x23cc4b789790e06) (w 0x165c17986bd0056 0x8c439147038d72 0x10c428847238ae6 0x14fc262879f08ca)) (q (w 0x3c8c2d485ad08fe 0x3e67eb80f9169a 0x10c63b98a2b17a1 0x6820edc38b03b5) (w 0x414421888504a2 0x5bc52889cd1676 0x1aec4aa85850a8a 0x258c479897904de)))) (q (q (q (w 0x1af4015896f0e06 0x1cde35c859705e6 0x1aec20d8d770b09 0xac4b78737128a) (w 0x1c0c4b182f30d7a 0xe1c2c2802a8e07 0x1e443e680f88e6f 0x183c03c88330e5a)) (q (w 0x1cda07cc26f06ba 0x25bc35e87030d76 0x14744ad435d85e6 0xd7401588e1127a) (w 0x1c0e470885e8a3b 0x366a0c3cabb030d 0x1aec2b44737956e 0x1dd635c87028e83))) (q (q (w 0xe1c015884f06ba 0x24f23c3c5970702 0x2adc81e478b91c2 0x1ae439b86bb0f1b) (w 0xe04015835d0b2e 0x1cdc2d247878f0e 0x27ac2ed88e28e6f 0x213c35d856902de)) (q (w 0x165c35c88eb0e6e 0x1e1c073473786ba 0x1e3e2ed885e81cf 0x39c0b7865b10bd) (w 0x39e39b835d0d72 0x1e34138c2710055 0x39c1ae851b0d76 0x9ea073c7370d72))))) (q (q (q (q (w 0x39c28e427b82ae 0x1d0428ec6b906aa 0x5840448f008e6f 0x420c3c6c1a71b0e) (w 0x6823c9c13504a2 0x8c44f3478d8f1a 0x74c78047998ae6 0x226c0b381651b2e)) (q (w 0x41441e82510f32 0x21fc2a28a49139a 0x136442f895b1b1e 0x14743c587371332) (w 0x1ae41ae878701ce 0x226c118802282cb 0x1aec4a6842f17f6 0x8c560885e8047))) (q (q (w 0x256c35d894d0a8a 0xd74073816511c2 0xd5457e40238d72 0x3d4a0e9c54502cb) (w 0x2fec44586e11352 0x23942a281d3109e 0x23ac47386550d76 0xd742cb86b90046)) (q (w 0x259a011c5a501ce 0x165c1ae88e90cb6 0x8e01182f30d72 0x259a073d07b03c5) (w 0x1aec4a541d391c2 0x8e72f802285e7 0x2a148c2911291 0x20421aec55d0aaa)))) (q (q (q (w 0x194c52f451d949e 0x207c36f86dd0a76 0x13f450c8afb0efa 0x1cde1cd81ec8b2f) (w 0x9c23c3c8330e59 0x10c41ac478b956e 0x1e6635e8afc8863 0x27aa3d1ca1906b1)) (q (w 0xce459047b788da 0x1fa646c8a008fc3 0x1dba34cc11b0d31 0x41cc1fa476f8caa) (w 0xcf47c543f58016 0x17ac7f884588fef 0x1aec42c45eb88ae 0x1ffe0b687e68ff3))) (q (q (w 0x20063d38f25117d 0x149240ac6b912cd 0x1b0c01547ff8ffe 0x1ffc0b185248d87) (w 0x105e20b8f9c8fff 0x3da03ec24b00f9 0x2f845fa46a78d4e 0x2bec2a58de2905f)) (q (w 0x21c635c883c90a3 0x223647183d911c9 0x85e06683bb042d 0x85c537839b1475) (w 0x29ba1ddc12d0362 0x223e10b81e30166 0x22b61ae8f3d07a1 0x3482458cce908d1)))))) (q (q (q (q (q (w 0x2f8422b48b39f32 0x1642f548b7883e 0x4445c45eb809e 0x157479e85551173) (w 0x89e113895a9193 0x178a45cc0151171 0x13e468945e384aa 0x23de1ee8aa091bb)) (q (w 0x21ec4b1899712b5 0x16863c285a091f7 0x255247ecab71291 0x23f44ac48ffa07a) (w 0x240637d859691fb 0x259a481c4f11171 0x42425f49058d7e 0x1cb475f4907831e))) (q (q (w 0x12fc0c7490b8236 0x39a42c188b8921b 0x24e2488c5e30b7a 0x1ae481c893d1abe) (w 0x24dc011893f1282 0x36d47a889450d76 0x357446449218dee 0x24da3dfc6f70f7e)) (q (w 0x1cf435d893901a6 0x25042f78023070a 0x3b52069c9210c7a 0x162439ec5231dee) (w 0x119c25a8bae9243 0x1bae0ca8d250dd6 0x35b2494cbfd1279 0x8cc76e49878be2)))) (q (q (q (w 0x26661e98bbe932f 0x222a4d4c0231ee9 0x15742f149ad8452 0x37645e38ed90bc7) (w 0x91c0b38d969367 0x27461f78f54936b 0x190a4ecc2fd0f85 0x108456386b30cca)) (q (w 0x2ba435946438962 0x277609a8a5693b7 0xe2a4f7c32701d9 0x33324fdc5251b6e) (w 0x280e5d08a210582 0x15fc6db87c102ea 0x167c7bf4a1b9152 0x167e2cf8fc6943f))) (q (q (w 0x40fa512ce751165 0x2cc5a780ed00a6 0x1b1c476405383fa 0x23b401188f49467) (w 0x28e63118b5a946f 0x69c6c381631b01 0x1b2c4734a3b8342 0x23b431b903914bf)) (q (w 0x9544d94a618046 0x29ae2c390809367 0x1b6457e8387109d 0x151437a86370d7a) (w 0x1f342b58dec94e3 0x283c688873d1116 0x2bf4475884f111a 0x151401186bd0d72))))) (q (q (q (q (w 0x1bd44728a7111ca 0x2a7e6cf847294e3 0x1e62538c6bb14e1 0x1e323ccc8e50a8a) (w 0x10ec7f48251070e 0x283c445903b0462 0x2cec524886f020a 0x151447986bd0056)) (q (w 0x1e644278a7111ca 0x8c4768a5f0d76 0x1af625f8b4c8877 0xaa07dc57101f5) (w 0x275c42541338266 0x297e594802a8f33 0x74610d81d10431 0x2dc210dc24b1f49))) (q (q (w 0x642538c4710b26 0x2aae1208aa19576 0x2ab256dc53f1591 0x1cda26bc65d09ae) (w 0x4e40ef41418282 0x2b761dc8ed28e6f 0xb4a573c6c7129d 0x387c197839303ee)) (q (w 0x1e1451a8ae50782 0x8cc39d81cb0e6a 0x334439d81ce83ef 0xe740154ae98a9e) (w 0xa1e143802a873b 0xaa13ec27d0055 0xe0401549919322 0x4ee09d802a8703)))) (q (q (q (w 0xaa1b4c3690055 0x264c01549b7936e 0x4f609e802a9327 0xaa096c12d0055) (w 0x4dc01541298252 0x1b06360802a826f 0xaa1b3c3670055 0xa0c01543898712)) (q (w 0xdf61be802a8507 0xe3a1bfc37f0055 0xd54145438f86aa 0xa3e1aa828e8517) (w 0xaa1d0c3550741 0xe6c015436386c6 0x2bc65ee802a8737 0xaa57bcc130055))) (q (q (w 0x30a40154af99876 0x2c361aa8e3e95fb 0xaa582cb050055 0x35d40154b1d9c86) (w 0x52e1aa814a963f 0xaa051c3550145 0x31f401543098612 0x2ac6558802a9643)) (q (w 0xaa594c3551db5 0x29bc0154b199632 0xf8e1f1802a94df 0xaa596cf1f0055) (w 0xd040154b2fa04a 0x50e1aa81428683 0xaa1cbc355072d 0xd5417f4b439dda)))))))) (q (q (q (q (q (q (q (w 0x2d3674a802a85ff 0x2f62130c35504c1 0x3cb4015435586aa 0x2d6e82e802a96ab) (w 0xaa1ddc3bb0055 0x504015488f911e 0x50632987d28057 0x1f4e4ab8023129d)) (q (w 0x2d8e1588bcd087d 0x1faa5b8c1311a61 0x22e25bec17702e2 0x320a5c3c5570abe) (w 0x3eea5c7c0990c56 0x412a5d2c0110016 0x288e42f88671446 0x219c21780d30b61))) (q (q (w 0x16c643486b910be 0x2940e781130d85 0x30d447a4baf81de 0x260c4cc84529767) (w 0x26345d78b8f097a 0x21124ccc88712f6 0x1f6c5d989990f4e 0x207c40c87850e76)) (q (w 0x16ec29d83130dc2 0x8cc4c6897b0caa 0x1df43d34999910e 0x2ebe422888717fa) (w 0x24d40808e390745 0x242414e853907de 0x18ac189885508b6 0x2ff43be8bb3171e)))) (q (q (q (w 0x8cc4bd83191e92 0xd9469f89649213 0x2e3e189851907de 0x2e6e32a8b9b177d) (w 0x16dc20c84151df1 0x2e6c1e9851908a6 0x22944848983171e 0x16c44cc8baf049e)) (q (w 0x25ec18c8f49131a 0x2eca484c8870d7e 0x2ebc4bd809917f2 0x2666443823312f6) (w 0x266448484ff175d 0x263435f897b0b62 0x2ff43be90509213 0x156c23b88451333))) (q (q (w 0x16c448483191e92 0x24264c686bf12f6 0x24225c7ca591869 0x3a945c749098d76) (w 0x25540ab8b349737 0x240a5d7c9631146 0x8c375490389ca 0x374c47246eb8dee)) (q (w 0x2e6c5dbc88b11ce 0x1b6a5cdcea5175e 0x8a44514baf8466 0x25524d6c9ad175e) (w 0x2ebe4b188a31ba6 0x2ebc36d854f2079 0x16244d68b9b176e 0x34c2d286eb0b22))))) (q (q (q (q (w 0x1b6e2d88909085e 0x29a2375c11b171d 0x210c13785f700e6 0x2fdc37589791302) (w 0x266441649ad8236 0x26664d688f311d6 0x16944cc88ff11c9 0x1b6c3df821d04aa)) (q (w 0x16c4217802301a6 0x1df45d946db9212 0x301a47fc6db131a 0xc543f68a0107ba) (w 0x195454788fe862b 0x1fb636d898d12f6 0x23fe1cd8b9914dd 0x26344cccbfd12f5))) (q (q (w 0x23407749ad8db6 0x300c20c8935015a 0x1a444584419819e 0x85c33581b510aa) (w 0x106456588ff05aa 0x26b43f787e10ce2 0x21142c883bb09fe 0x874114823d114a)) (q (w 0x23843b588870fda 0x255c2d88d1511ea 0x26344bd86551212 0xf8c59743bb8db6) (w 0x40402c87e68833 0xdf459083731326 0x2b4a2d8cd1507c6 0x1bfa3f0c23d067a)))) (q (q (q (w 0x70a3f6c7430356 0x39d40ca45358a6a 0x16242e08dad1206 0x23fe65d89469163) (w 0x85e44782170735 0x223e229804f0a4d 0x2d024d6cdb71fa1 0x1bca534c5830aaa)) (q (w 0xdfc1ba4b9b8d02 0x2ece2c487a4975f 0x2ede6db812f08d1 0x3a825dfc2d519c5) (w 0x2efc3354bc78b12 0x9c0168a9b0fe2 0x1f9c19282590d0e 0x27ec3a885bb1a2a))) (q (q (w 0x1afc2c484611766 0x2f1c2bd857f1cfe 0xc9635d831909e2 0x96407886a90d0d) (w 0x1fc62dc85bb08b6 0x3643f884fd0d0d 0x9c01681c105be 0x2c28c85810a72)) (q (w 0x247538eab07de 0x2f1c2bd857f1cfe 0x22f43fd402d864a 0x2ecc3f341c1945a) (w 0xb65e3857f005a 0xb7e23c86891171 0xc9401685d91cea 0x1b1c16f402d8af6)))))) (q (q (q (q (q (w 0x156435d857b0626 0x39ca016c02d0aa6 0xe241b442df8492 0xbbc1754325826e) (w 0x1c1423f879e85d7 0x9c20c1c1170306 0x162470043898d82 0x14e622a888688f3)) (q (w 0x39a2073c0e703d9 0x160623384710ace 0x11a6098812708d1 0x1a1e37d88e112c5) (w 0x1b74330c4890cc1 0x305c45f47f18dbe 0x2ece71e883913f7 0x1ae44ad85fb063d))) (q (q (w 0x4e45ad887b1292 0x3c744b180050262 0xc7e011895d01a6 0x21ec35c880112b5) (w 0x69c71e82531072 0x3c741c68963063e 0x1f744a4431f81a6 0x30542d289390d76)) (q (w 0x94c43d865b12c6 0xe1c18f88e7034e 0x30544b1465b8e0e 0xe1c17288e11272) (w 0x256c408877117a6 0x4e45ad89490d72 0xc7c473865b020a 0xe9c5f8431f800a)))) (q (q (q (w 0x1a1c4b1822d19ea 0x169447088971d22 0x9c00288c11e1a 0x256c00390611072) (w 0x24449c86030d72 0x257418f808f11ce 0x258a18fc3870046 0xbd435d88e106aa)) (q (w 0xd564ad831f11ce 0x1fbc45f85c71071 0xbd45d981050e22 0x258c1c680d3063e) (w 0x25944ad83551e3a 0x259435c89650b4a 0xd562fd8bba863f 0x3af40d381390fd5))) (q (q (w 0x171e04a824b1b06 0xf4c4c3897512c5 0x32c44a48f550a8a 0x18f435d809b12b6) (w 0x8c4ae89390d72 0x25941c6831f12b2 0x25941c689748cb7 0x23062a283548d0f)) (q (w 0x16ac2b78ca50ce9 0x171c43d88970476 0x1a5413a88390f26 0x1fcc4f185cf117e) (w 0x206c40e87850fb6 0x1b841eb881f1032 0x17d41c689171ada 0x23044a484d90caa))))) (q (q (q (q (w 0x1ae44ad868712c6 0x257418f89590cb6 0x20e213ac9650046 0x152c43d87931832) (w 0x258c460894904ea 0xe3418f89590d0e 0x196c35c895b0bea 0x9d64b2802312ba)) (q (w 0x11c423585051695 0x4c44da80ad1362 0x14161288007000a 0x9d64b282750b49) (w 0x256a2b7cbd30ba1 0x10c449c45c78d82 0xe1c35d8e491292 0x258c4b2831f12b2))) (q (q (w 0x239c4ad8e9111c2 0x124c1cb427584ea 0x198c05a834b0bae 0x1434688431f9c5e) (w 0x9d2218c5451492 0x1b7a13ac9650d72 0x9d42d2465b9036 0x9bc330468792ca)) (q (w 0x2bec16783590dba 0xb3e40189a7101a 0x2182330c6c71101 0x230652587938d8e) (w 0x24d24bac6c712d1 0x16c73649b5a08e 0x304434f86f296b7 0x1a7e4458a1f075e)))) (q (q (q (w 0xf1a50fc6cb12c9 0xeb61208a41075a 0x406a5d9c1130e21 0x3eaa288c5111fae) (w 0x2efe0168bbb8d7e 0x62c196821d192d 0x14640ef8eb6865b 0xb4454832d020a)) (q (w 0x2d7c76c8589029e 0x203439a8b9d03d6 0x39044278bbf0da2 0x93c2dd41df9466) (w 0x77e0ef8bb083d7 0x269c35f8b7911d5 0x23cc5df86d11006 0x1be46df41df83be))) (q (q (w 0x77e0ef8e0c865b 0x23a2431c4db10c5 0x238a52ac1df14aa 0x14fc5008a1b1956) (w 0x1b7c177853b0a92 0xf1c1e0830f0dba 0x237c4778231194a 0x1b2447381df11d2)) (q (w 0x1f343be8a5510de 0x2efc4e5888a977f 0x23aa5dfc6c911ce 0xd6436e85c90d7e) (w 0x17265df8a190da2 0x238c4758cad11ad 0x164c76c8a570d7e 0xc3c3a8856b0b32))))))) (q (q (q (q (q (q (w 0x8c465283c70782 0x23bc50781351116 0x239c0ef88e911be 0xbbc36e4bbf8d92) (w 0x32ac45542ef878e 0x90436e86df075a 0x235c3b187190eee 0xf1c18788df11de)) (q (w 0x23a412082ef1482 0x329467f888a875b 0x1dde6438a328e33 0xcfa455c6c911ce) (w 0x11fc61882d1099a 0x22ac2b58adb0b5a 0x1d8c1d6876511c6 0xc3c17787190e12))) (q (q (w 0xe3c1208a41078e 0x1e144f18bbf109e 0x21bc2e4880d1016 0x1b3c46f88ef14aa) (w 0x1b2447381df11d2 0x157c69643ad8d86 0x1b4465f84a8899b 0xe9c2b58cae8953)) (q (w 0x1b1c5338a7d11da 0x77e0ef88e90d9e 0x106c8398ba10f81 0x3a5c5dd8a1b0afe) (w 0x1b1c47686d10bde 0x206451781df10de 0x77e36488e7075a 0x77e0ef86bb11e9)))) (q (q (q (w 0xeb603e8d8101ed 0x2b40598be30f81 0xc141d98345075a 0xc16454859d02d2) (w 0x1b1c1d6c6b911e9 0x1c6636388f48b93 0x23d2455c11b1d7d 0x286e36489a99352)) (q (w 0x371c52acdf71019 0x1b040ef88e51777 0x213c479802311ea 0x17244768bbf91c6) (w 0x2b409e81ec978f 0x2f4656086c0979b 0x2f660ef88e50a8a 0x2d7c37c88f91db1))) (q (q (w 0x239c33d86190cf2 0x19ee01188f50d92 0x213c5e38bd911d2 0x31325e3c5c911da) (w 0x136c3e690190862 0x23d4471824310c6 0x77c47285450046 0x239c261830497b3)) (q (w 0x169c36482511116 0x2cec3e6886f1d52 0x2f6441686c10862 0x23d433d88e90a8a) (w 0x23942e488ed0046 0x2372182cbc703be 0x41d44378ed90b12 0x2394360816f1676))))) (q (q (q (q (w 0x169e12b8d6b03be 0x202c4f1880711d2 0x239447188f31b8e 0x23d41828e0d178e) (w 0x77c2e488ed0046 0x162c15f8cc297b3 0xf1c1d3822d1116 0x94c2b1816f077e)) (q (w 0x20b47f487a710de 0x1e147068bc717b2 0x278c40388e9101a 0xc144798dc71016) (w 0x1724476802311ea 0xafe0ef88e511c6 0x11d2182c0230885 0x20bc22887c107d2))) (q (q (w 0x39d464789031166 0x110e20d861d1152 0x139c01484910a11 0x348422b9015096a) (w 0x3fc4417447587e2 0x2e8423a87c1116e 0x110c20d8e890c3a 0x172447682bf060a)) (q (w 0x21cc1b88cae88eb 0x106c22184750b26 0x8c15f830513be 0x148a15fc5c911da) (w 0xc1615f841b0ad6 0x200c36886791b15 0x8c47a86c10862 0x143a23ac1df11ca)))) (q (q (q (w 0xb9c4f686651c9e 0x1b7c56a82ff1032 0x1b444168d8b04a2 0x200c4378105186e) (w 0x2cec524884f0f9a 0x1b0466f8ab70862 0x238c15f856b1152 0x23942a2802311ea)) (q (w 0xbfe182847503be 0x2efa23ac4c70d29 0xafc2b587510cf6 0xbfe18282ff11d2) (w 0x1ffc5cf8e770b75 0xafc2b58bbf04ae 0x124617f8619060a 0x95c2128d911475))) (q (q (w 0x18641828bbf0922 0x1c54445442585fe 0x278c2679017109e 0x77c47286d11016) (w 0x23cc47484d911ea 0x177c1b944918046 0x109424883a70de6 0xc1447182bf0ad6)) (q (w 0x109617f86190bde 0x12460ef8dc511c9 0x21bc21285a7071d 0x1b444068afb0922) (w 0x8c47a82ff0bde 0xee444544258d82 0x1bf42d786ef0462 0x109447484d90a8a)))))) (q (q (q (q (q (w 0x186447982bf0ad6 0x17bc368880b13c6 0x23d418288e305fe 0x10960ef88e50046) (w 0x20b44558751109d 0xafc2b586c1084a 0x17bc368880d0e6a 0x239418288e305fe)) (q (w 0xafe01188f503be 0xbfe5cf90370855 0x23b2168c2d118e1 0x383415fc2bf0b92) (w 0xafe15f88e71352 0xbfe011847105fd 0x23920fbc1f719a1 0xafc29d81df15c6))) (q (q (w 0xc147208fa6860b 0x1ae447a86c911ce 0x23d2182c1df11ca 0x3b6423c86f71466) (w 0x94c15f855d0aaa 0x158c1828a1b11ce 0x155476c8a1b11ce 0xc1615f83050aba)) (q (w 0x239429d8bd1109d 0x14aa212c2bf03be 0xc14212447982ea 0x1264332869e860b) (w 0xf4c54685d70462 0x99c2f78d8b086a 0x27b41ac86d10a1e 0x207c40c8afb145e)))) (q (q (q (w 0x239447188a90dbe 0x23a421d88f503be 0x1b0415f853b060a 0x109621d88f4860b) (w 0x15ac2ce8b691115 0x213a15fc2bf0a76 0x1ddc182416582ca 0xafe1d68e0d057e)) (q (w 0x2fb2248c6c90759 0x28ca24cc9d7134e 0x23a424888e70886 0xafe1d68305057e) (w 0x5bc6b38f410f81 0x5b44fa430584a6 0x31b44014305860a 0x23cc1d6cd710da2))) (q (q (w 0x23a447a82bf11d6 0x328c0ef88e5060a 0x23a421d88f51466 0x328c5194305860a) (w 0x268a212c4250887 0x155476c8491999a 0x162437c85b90aba 0x22a421288e909fa)) (q (w 0x1efc0ec83ba884b 0x321c691863f0d9e 0x22a42ae8555199a 0x109418282bf03be) (w 0xc5434b45098b12 0xf146a0820d094e 0x1f644d387f3194a 0x203440188090f0a))))) (q (q (q (q (w 0x222c32a8d710da2 0x3fa410e824911ea 0x11dc2dd86f7105a 0x237c47785090b72) (w 0xafc47581df11ca 0x10944798305109e 0x201447a43058b12 0x17c437b86550d3a)) (q (w 0x3fa473a88ed032a 0xc1426184ff1206 0x23cc15f88eb0b12 0x10ec4744305884a) (w 0x23d2284c305062b 0xc144748509075a 0x77c47282bf11d6 0x28da182c42511e6))) (q (q (w 0xafc4758d710be2 0x195447543ad91e6 0x200c3ec85cd057e 0x181c0ef888d0da2) (w 0xafc475830511c6 0x14262d288f4884b 0x8bc41686f71365 0x23ac0ef888d11c6)) (q (w 0xc1415f802311da 0x23d418a842511ea 0x3444401422f884a 0x23d47d586d1062b) (w 0xafc475888d0876 0x10960ef88e5060a 0x4204129853b02c9 0xbfc76c85871786)))) (q (q (q (w 0xc140ef88e50df6 0x1094474822f11e6 0x2394244850682cb 0x23ac0ef830511c6) (w 0x23d43688803057e 0x1f642e6847b02ca 0x59447a86d11006 0x23ac0ef8305111a)) (q (w 0x28da0b2c47b057e 0xafc4758fab0bea 0x231c401448991c6 0x239401188f50da2) (w 0x141e15f88eb03be 0x141c47686c70a11 0x596182848902ca 0x1bec5e18bc51db1))) (q (q (w 0xc1417f822f11e6 0x242a283c42511d2 0x238c47285098fbe 0x94c42785a503be) (w 0x1bec4d9882d0a0e 0x1094474822f11e6 0x14da283c719060a 0x69a220c4410946)) (q (w 0x1d1c42782531422 0x22343ec88df08e6 0x41421288e90042 0x275c15f88eb162a) (w 0x239424486d11006 0x18418288e303be 0x141c476802311ea 0x158c2208a9e8ac7))))))))) (q (q (q (q (q (q (q (q (w 0x237c47780211c16 0x1e5c3ec8165111a 0xafc4758b151016 0x23d4368880313ae) (w 0x122428388ed0046 0xc1447181df11ca 0x38407183c682cb 0x22340b285d081c3)) (q (w 0x1f6415f88eb03be 0x8c47a86d11006 0xc14244850711da 0x94c2c4895281c7) (w 0x1f7c38f884f0a76 0x23ac0ef888d11ca 0x23a411788f3057e 0x23d43688803084a))) (q (q (w 0x122428388ed0046 0x239a071c0e3060a 0x3712071c0e31436 0x1b8440f85a515f6) (w 0x239415f88eb0caa 0x153c071886f03be 0x38c43781df11ca 0x4842d2416591e6)) (q (w 0x239462585a4845f 0xafc47581df111a 0x21bc0ef88e50a9e 0x77c472822f01c6) (w 0x23a2117c0e310de 0x594117843b14c2 0x286c22188e682cb 0x1c7a117c16511ea)))) (q (q (q (w 0x2234071886f0a9e 0x1b4440182bf11d6 0x59447a81df11ca 0x23aa117c22f0912) (w 0x8bc47982bf14a6 0x21bc0ef88e50a9e 0x1b4440189a701c6 0x8bc1d6816511ea)) (q (w 0x59630b8f9081c7 0xf642fa856f0f69 0x1fc49a41df9b4e 0xce407680e30116) (w 0x30d443340ed8652 0x219c638896e845f 0x217c3058856857f 0x1b44822885e860b))) (q (q (w 0x2cec5a78846875b 0x1014030843f0986 0xa045f982c7064e 0xa7430f8e8f1c5a) (w 0x192419480e313c2 0x1e143cb8823077e 0x2034405821d045a 0x1b2442d86d11232)) (q (w 0x109636085d91092 0x289c21286bf10b1 0xeb41d383b9109a 0x10c440143ad8f26) (w 0x184436489e0884b 0xeb61d686130bf2 0x3b1442b841b1bd5 0x217c7b2860b053a))))) (q (q (q (q (w 0x328c30b88568877 0x1b24611885b01c6 0xeb443387930876 0x110e29d89da8877) (w 0xe9646b8cab0749 0x216c80b811910b9 0x219c21d87930d92 0xe9c1dc8849075a)) (q (w 0x207c6b485128877 0xd6c3b98afb1456 0x137445044898236 0x126024843c8a0f) (w 0x1b422b1c25713fd 0x3f1a2b7c9390c16 0x139c22945878496 0xb3616680e289cf))) (q (q (w 0x169e72b8b1d1269 0xc222e4cb1f1089 0x5b449a45cd82de 0x3624537416d82c6) (w 0x1f9a2e8cb91160a 0xa66c381a70052 0x38a2b4c56912ad 0x58c46540838106)) (q (w 0x238407141638046 0x152c37045df81a6 0x181e33286b28bf3 0x2e02164c2c901c5) (w 0x2ffa33dc6ed141a 0x1f2a34ac16f06fe 0xf844ac46978192 0x1a7e1148241112e)))) (q (q (q (w 0x260a38ac241167d 0xe6a38cc5fb0c22 0xdf474083730532 0x218457b889c8e8f) (w 0x1b1c2d288a48eef 0x37aa3e0c77715ee 0x1f2e2d2886919fe 0x86416a80c90549)) (q (w 0x1ffe1dc859d05c6 0xee4516837b1bd6 0x5ec6f5480590d2 0x21a43e5837d100a) (w 0x29cc4118fa10b4a 0x87411882430f82 0x1f2e36388688f83 0xe74059907701cd))) (q (q (w 0x16943e540e785b2 0x3b4443d47cb90c2 0x20161bf8879028a 0x22540a28ed1112d) (w 0x1b0c59688050446 0xdfc10e82d504fa 0x1b2c44b4145812a 0x1a541118777100b)) (q (w 0x1f2c5168af7028a 0xd042d28538900f 0xd345c18e668683 0x2543f387fd08de) (w 0xdcc0b088070682 0x514513869517fe 0xdfc57b87c1145a 0x14e20a2c7cb1686)))))) (q (q (q (q (q (w 0x3cac0b783710e8e 0x23c192819d0b4a 0xdfc10e81370506 0x203c1168890864b) (w 0x58409481a08683 0x2bdc10e83250682 0x209a192cb4306fe 0x51419282370446)) (q (w 0x5163e58af7145a 0xa92192cd03112d 0xc261848ab1176a 0x5bc402434186fe) (w 0xd0657b87770682 0x1faa237c5c91269 0x11bc3648839163e 0x5ac0b7837f0b4a))) (q (q (w 0x5141a0822d02c2 0x51418487cb043a 0x51610e87cb06fe 0x86459080cd00a9) (w 0x21ac32785910772 0x8cc114821d132e 0x1b1c4524055828a 0x227415283b714be)) (q (w 0x1b2434f4309895e 0x2d321a0c6e70b12 0x3122237c1ed1682 0x3cc1a58b4d1a3e) (w 0x1726059839d01de 0x26ec2e484bd17c9 0x2e9427686c9112e 0xd0423785550aba)))) (q (q (q (w 0xec4452839d0166 0xddc1bd8381144e 0x370c0c0821d0612 0x8a402a84af1112) (w 0x175c44d4309828a 0x1694451864506aa 0xbf41a5889307fa 0x2fc0798081142e)) (q (w 0x22540f184ed0196 0x15742ad907b0022 0x3444e853b0aaa 0xff6059839d000a) (w 0x22943648df5112d 0x71c5a081950dee 0x2cc1fe81e91f1e 0x222451383b1073a))) (q (q (w 0xe520cac00d095e 0x229436488970b12 0xc240ca837b14be 0x8a410e84af1b86) (w 0x22420cac055028a 0xf8c14d8991025a 0x275451f837717fe 0x1540ca837d1642)) (q (w 0x25c202ac1450452 0x2c843ff819589c2 0x22641dc81f914be 0x15443e88c51076) (w 0x8a4120823d043a 0x256202ac1450466 0x71e44c817b191a 0x264c3f386f9174d))))) (q (q (q (q (w 0x7a61dc837d0e8e 0x27c364838117dd 0x2b842e8847d160a 0xcb432885031ba2) (w 0x203c3f387eb0df2 0x2a184c1e90772 0x1be419682df1da6 0x104449c43958b22)) (q (w 0x251c5ae898c873b 0x38c02f839d0d92 0x2b9c4ab405f8a76 0x1b0431f8d2300be) (w 0x12ec05c81ed0ab6 0x1bcc537839b096a 0xe5409e80091e8e 0xe202fc21d0b22))) (q (q (w 0x388c27c848d0142 0x2112050c0bb027a 0x2341fec8390d92 0xd8c05083eb0072) (w 0x2c1ae80bb03da 0x4f40f4838100be 0x5c41848395119e 0x71c2c8817b02ee)) (q (w 0x8f4120822900aa 0xee410e81450302 0xe423e8b488073 0xee40bb817103d2) (w 0x8a402a81c70b22 0x227201cc1450482 0x29c44d8405f900a 0x2b409e858908ee)))) (q (q (q (w 0x162434280028143 0xd4401240bb9112 0x78c37985b1064e 0x39dc19680bb0736) (w 0x289c050855506ba 0x224409e80ad01ce 0x17c2c4817502fa 0x71c01c8dc31112)) (q (w 0x514120822900aa 0x1b2c43d4025843a 0x94440886b02f6 0x514114823300aa) (w 0x8c1198538804b 0x940118a79004a 0x1d5c3f9868c8073 0x1e45bc881f1036))) (q (q (w 0xeec32a89470c8e 0x1b0419c86c912f6 0x2d3459780e30046 0xee48118591056a) (w 0x156c772802a80ab 0x17e0118d608057 0x30fc2c882b500aa 0x38c360802300be)) (q (w 0x164415a83b9165e 0x24e4015822680ab 0x2b410b8205011a 0x29e411e80551072) (w 0x1f9c0718039169a 0x5c415a8b2f1a2a 0x16441dc902302f6 0x1b04011821d02ce))))))) (q (q (q (q (q (q (w 0x8a4192402b804a 0x29e401580250046 0x2cb202ac0250046 0xdfc09986ab0052) (w 0x9410e8d1500aa 0x356416c8de88053 0x2cb41cd828d03c6 0xdfc1ed81330d56)) (q (w 0x17b202ac6c10bb2 0x1540bf805900b6 0xa433c8b5f0df2 0xa60158025043a) (w 0x1ba437288c90b79 0x272471b8fbf0292 0x289c09e8b4d04fa 0x2cbc6108d1507c6))) (q (q (w 0x8c10e802906fa 0xda2014c0250d82 0xedc513839b132a 0x1634379405586da) (w 0x1660f38f3d0d02 0x229c6e18eeb1091 0x1bcc2c1858d002a 0x15402c839b0d06)) (q (w 0x4c07e81610202 0xac012821d0052 0x8cc11188488053 0x15471a884680ab) (w 0x8c111853880ab 0x8c1928029004a 0xd72014c02b004a 0xe6a02ccbcd1736)))) (q (q (q (w 0x10ec02cc0591cd6 0x28b443487fb1046 0x8c10e8229045a 0x5f40ba8589004a) (w 0xac014816f00aa 0x39c513805880bf 0x22244488dc3027a 0x5f402a805f1092)) (q (w 0xa40b7858902ea 0xa6012821d0056 0x29cc44c822910b9 0x1660b7817b0057) (w 0x16401182410329 0x8c53c80250052 0x17e0148059004a 0x78c65783b120f5))) (q (q (w 0x2bf42b0828d04ba 0x10641cd86c3165a 0xf6c0b081330d56 0x87402f8af706fe) (w 0x9436085d90046 0x21aa02fc02900b2 0x21f2050c23b0462 0x2bdc05089610446)) (q (w 0x2ee02f80290302 0x3f67d08f7310b9 0xa6014805f0176 0x3f40148bb10071) (w 0x7b4345835c8073 0x2d340d887e70172 0xad410a8f0b0736 0xed40fc859104ca))))) (q (q (q (q (w 0x224a02fc3b92046 0x1b243d4889708c2 0x229429d855b112a 0x6dc44840b98046) (w 0x7b405982e7179a 0x2d341cd80b903ce 0x226c44482a30542 0x1b0401188a51f5a)) (q (w 0x225c07f88928173 0x1c36487a90806 0x15742ad907b112a 0x22240f181ed0a76) (w 0x8c4528fad1136 0xe6c05983670d82 0xec41db8a270682 0x2c6405c837706f6))) (q (q (w 0x8c45288891b86 0x8a410e802900be 0x190c5d240b9804a 0x328c739834b17ca) (w 0x222401185890826 0x381c37c8b5f0cf2 0x8a46e188a50172 0xa402f8b190046)) (q (w 0x216a02fc21d004a 0x8c43486c91762 0xe4012802900be 0x1b2416d885a80bf) (w 0x2e6015802310d2 0x1b24657859d0739 0x124c698894b011a 0x4f45e68287099a)))) (q (q (q (w 0x2cc58089b70ffa 0x20ec4b889670b3e 0xe6c05c823d0482 0x7e42c7826514de) (w 0xac1dc9023076a 0x8c10e803900be 0xa458c80e30d82 0x4cc0d04039804a)) (q (w 0xdfc0d0405f86fe 0x2e610e80290072 0x4a400b82231121 0x391402f80b9026e) (w 0xa401c8af706fe 0x3ac200bc21d004a 0x8a443440299b82 0x8cc4344039914a))) (q (q (w 0x4b40f3405f910e 0x1b1c44e40b98362 0x3f61e4890e8177 0x22e207fcc5d0eb9) (w 0x401a080c5930b32 0x12ac82341458a02 0xf3c28d81498fce 0x236c37d8e1a82eb)) (q (w 0xf3c201849302ea 0x5d63f384fd005a 0x1ae40bbc6c71269 0x12ac3fa817502ff) (w 0x5d628d83cf0fce 0x1f9c74d86b91369 0x11920cac3cf04ca 0x143c705818d0c5a)))))) (q (q (q (q (q (w 0x6de37c8e1a831b 0x3f2c20083ff0ab2 0x5d63f38175032a 0x1b240e3c6bb11b5) (w 0x79e1e781750fd6 0x1fac2e286cb04c5 0x11620f4c3cf02ea 0x10b42e1834f01d6)) (q (w 0x124c24a80d30d6e 0x10bc27e863708ce 0x1bec0f484010806 0x79c36488db0046) (w 0xb5c3f381750fd6 0x1ff2069c3cf05ba 0xf3c51680d30ba6 0x5241e740eb8faa))) (q (q (w 0x52607589350802 0x3ae0a480eb1e29 0x17bc813889f1f6d 0x38c6fc843c8293) (w 0x202c4078d090f2e 0x17a436884a9080a 0x99465c83d30fce 0x5d606987fd079e)) (q (w 0x38c3508b7b04e1 0x12ac3e481750c4a 0x34c3fe87c70fce 0x2b6a069c3cf0292) (w 0x34c82341759922 0x28b407583cf038e 0x3ae36480d3879e 0x236c0e3c0231e35)))) (q (q (q (w 0x65406983cf01d6 0x3ae31d80e281a7 0x8920cac4fd1205 0x5ec5be41e78b12) (w 0x41e128810683d3 0x802102c2470d21 0x5c45ac42018df2 0x89609f83f4842f)) (q (w 0x237212ecae11159 0x166464342658aba 0xa360448b70850f 0x2d52150c0231a49) (w 0x1be420942b586fe 0xb6e325897685af 0x244216ec023195d 0x46c59a430984aa))) (q (q (w 0xc9e29f8628864b 0x1b6a1a0c4df0fed 0x182c220434f8d9e 0xcce32c833286c7) (w 0x38a1b3ca3f17fd 0x18e40714381871a 0xd1e1a380e2871b 0x38a1a4c34901c5)) (q (w 0x9f4071427f84fe 0xe5631e80e284fb 0x38a1cec63101c5 0x18d407143bb8c3e) (w 0xf6e31280e2879f 0x38a1f1c62b01c5 0xd340714385870a 0xd0e1a180e2869b))))) (q (q (q (q (w 0x38a04ac09501c5 0x26c07140998132 0x23e04780e28137 0x38a045c08b01c5) (w 0x21c071407f80fe 0xa0e14180e2810f 0x38a1c1c38301c5 0xa64071437d86fa)) (q (w 0xa7e14f80e28533 0x38a14ec29d01c5 0xa1407142818502 0x24e04980e2850b) (w 0x38a14dc29b01c5 0xb0c07142c5858a 0xb2e16580e28587 0xa92071c2c701c5))) (q (q (w 0xa9c14542a5854e 0xa3e153828e8517 0x1902163c2a706a1 0xa9c31f4351854e) (w 0x27e153809e87eb 0x30ca153c2a7071d 0x334c3f3438f8a7e 0x1b421ffd04707a2)) (q (w 0x1ae449a4403884a 0xa742f443ff87fe 0x15146a78c668823 0x1b1c20887f48827) (w 0xf443e487e701d6 0x1f9c6a690468833 0x22f43f5444187a2 0x1afc3e3446f8d92)))) (q (q (q (w 0x11ba246c60d08fb 0x3c5a237c181145a 0x24d2254c381071a 0x24d2255c46f0b4a) (w 0x9d20e3c46f038e 0x28b425581c7117a 0x1ff20e3c18108de 0x1f9c31b8ab71202)) (q (w 0x5dc3e481c70ff6 0x46c137904306c2 0x1f1a0bbc1c70ff6 0xffa0bbc17702fe) (w 0x1b420bfc5c504c6 0x24d4137860d0896 0x1fec0bb87f50046 0x5fc3e34263838e))) (q (q (w 0x10620bbc17704c6 0x1f1c28d860b0292 0xa741ed8cd88293 0x1f9c36387f502ff) (w 0x179213ac17704c7 0x1f9c33c83d507a2 0x71c55b87fa87a3 0xffe1c286d887ab)) (q (w 0xe341ea87fd0df6 0x9d449a87e702ee 0x11f213ad04902ef 0x1b444068afb1042) (w 0x24d40bb87d5091a 0xf6c1e8417784ea 0x5dc13143d18fce 0x16940bbc275126a)))))))) (q (q (q (q (q (q (q (w 0x25fc8234275926a 0x9d406987e707ab 0x1a8436081488897 0x52613a81770da2) (w 0x1cd40c7814f1761 0x112c3e48149101a 0x9d20a4c1c70ff6 0x1fec0a4807904c6)) (q (w 0xf543e44149838e 0x9d406987e70292 0x34c0bb801681a7 0x1fd41c483d081a7) (w 0x5dc13a851b0d8e 0x34c3fe81c70ff6 0x1fac36482748293 0x35540a442638292))) (q (q (w 0x96a0a4c383011e 0x69c8398167069a 0x3aac30d82cb1c96 0xb221eac3ef0706) (w 0xb22225c3830136 0x1114466836d04fe 0xe0c75d44458126 0x11f614d826288df)) (q (w 0x26244438f1903ed 0x3c645de41f790d2 0xd0c173448d910e 0x12415743438692) (w 0x1263c8874f00d6 0x119c46d83cb128d 0x167471d42af88e2 0x35da1e5c24502d2)))) (q (q (q (w 0x5bc0d18e85083a 0x1caa233c3830136 0xfc479344ab8996 0x144e844af850a) (w 0x26c0758458896b 0x153c1ec8c7288b3 0x221c2a781f6899b 0x1586364896283ef)) (q (w 0x11d22c7c0c90549 0x13407944758ce6 0x5ac13140f381ee 0x9e22d8cebd034a) (w 0x49c13140218042 0x4be097826284f3 0x17262a985591b99 0x174e14d817d06f1))) (q (q (w 0x118e2938ddd08c5 0x9e22f2c0950349 0x5bc0d281a11c9a 0x4bc28c427997aa) (w 0x41cc6db412f8afe 0x351c2ab82bc8c3f 0x98a15ec7270c3e 0xa92312c16b02c2)) (q (w 0x22ec6aa8375076e 0x24404d808504c6 0x25d2042c16f0346 0xb02314c9591bce) (w 0x18a4580862b82de 0x24ea314c85d12b2 0x1afc4b386c31bca 0x4d42af851907a6))))) (q (q (q (q (w 0x18c614e846e8c5b 0x18a431686c712d2 0x18a64a5885d12b2 0xe1c2938bad0855) (w 0x10ae6ee802302de 0x4c40b783870345 0xe1c04240918122 0x149c580841d08d2)) (q (w 0x1c9c0488d270582 0x3bba048c971118a 0x323220ec1a31412 0xfcc28c44698046) (w 0x5bc23143f38abe 0x68404a825a88c7 0x23c3bd462d8346 0x4ec5a885d28c6b))) (q (q (w 0x5bc31681051fda 0xd34166413b8706 0xf8c20d81d68ba7 0x18b65028d7683af) (w 0x18e61f4862f1b71 0x359231dcec10b61 0x11bc6bb84b98972 0x18fe011863d8ea2)) (q (w 0x190609b828306d1 0x5222bec57d1c55 0x83c2714149853a 0x20c7f6420f875e) (w 0xb32321c1a1034a 0x3d5c13a46458692 0x85410c81b10366 0x11a62348fdc8367)))) (q (q (q (w 0xb2a323c0950339 0x1192325c29d07b6 0x9b632c835904da 0xdda1f2c78907c9) (w 0x3a6c4b3464f853a 0x1a8c35486ec8ca3 0xa741dd85e88cb3 0x1a0e03f8d328ce7)) (q (w 0xb12342c29b06ed 0x174a162c3731e52 0x1afc4fb45d38116 0x2e8425c8ea08d1b) (w 0x1a46363893e8973 0x1a8e002808b13dd 0xe7433283490d6d 0x7c38780aa873b))) (q (q (w 0x2ae0e581cf035e 0x6be70e89f304c5 0x392c1f5862b0acd 0x3ac22c809b140a) (w 0xfae1298f4109fa 0x249a22cc61911f1 0x13ac33e86b50c0e 0x4400582628acf)) (q (w 0x3c0bb400b802a 0x163a008c0130012 0x154c0ca4015819a 0x2a2c7c5c10b7a) (w 0x2ee42c7858d0b06 0x20c04781768b1f 0xbf418182cc8107 0x181e1dc8e3a85fb)))))) (q (q (q (q (q (w 0x19344a0462b8b3a 0xa6c0be83768c9b 0x2562354c37d02fb 0x3acc23246ab88d2) (w 0x1c4a36dcc710d6b 0x2a3449f8819086a 0x10d62a286c70dbe 0x41441f816f0c8d)) (q (w 0x151452486c7084e 0x1b0421a821d0486 0x10d664a8fb90706 0x1e4a323c37d19fd) (w 0x1b047dc46e9956e 0x10d621a8c950dd2 0x2b9a376c4c11925 0x13148204435886a))) (q (q (w 0x10d621a89748e1f 0x68a389c3831da1 0x20c509816f1c1e 0x94c389472b9e82) (w 0x203457d8b3b0e56 0x3d040418dd70da2 0x1d1e2c88f868e57 0x1cae21a872b084d)) (q (w 0x200c36387df10c1 0x375c39587778da2 0x2d406588b88e57 0x22e23bdc0f301ea) (w 0x1dee3bd84f909da 0x1c619a80711549 0x2ff436086c712e5 0xc746eb86d11006)))) (q (q (q (w 0x9343a3472b8e56 0x1cae3958ae68e8f 0x10d42c487510eed 0x1ddc18382d68eef) (w 0x109c008872b086a 0xcb4769800a8eef 0x33c005432d8df2 0x162437c86ee8f83)) (q (w 0x5c48c83a70f8f 0x1dde3bb872b086a 0x1ddc18385ff05ad 0x802183c72b086a) (w 0x2c275867d0886 0x1be412482df0576 0x3c06944358b12 0x109a069c0130012))) (q (q (w 0x18b2183cae7060e 0xe0c04281270262 0x441838dc50cc2 0x110e368880d15f6) (w 0xfc466690030881 0x110614085d707d2 0x3d3c74986e506e9 0xd2466682cd09e6)) (q (w 0xbf42208931006a 0x1a140428bff0582 0x110c2f7838302de 0x1106183809b0022) (w 0xf1a221c4cb1a85 0x110c1e083a90d6a 0x1274406878518b6 0x278c621880313ae))))) (q (q (q (q (w 0x23543b044eb9016 0x18b637e8c408bff 0x1b9622086e912e9 0xf3c0498e0f095d) (w 0x34a4750885f0832 0x44217886717fa 0x203457d858914aa 0x2a1a257c6d11006)) (q (w 0xd74423472b832a 0x3a842bd8b3b0382 0x36cc3688a551a52 0x70625785890df2) (w 0xfc414281410bad 0x10bc6948ea10832 0x24c42f785890022 0x506183901d0236))) (q (q (w 0x2b047d9839d05ad 0x36cc29d84fd0022 0x7040a085890df2 0x4618386e50882) (w 0x36cc27e83eb0b81 0x2b9a0a0c5890df2 0x8c427540118022 0x3b24093847c8383)) (q (w 0xee40b3819d06f2 0xfae122809b0706 0xe0c220cbcb0b61 0x2a23ec2530136) (w 0x12be1258ddf0b3e 0x3d405a80cf17ad 0x109a127c24f01ee 0x2eac43e40118022)))) (q (q (q (w 0x1b1c64a89688b63 0x21415a80348dcb 0x1d861be809b0d82 0x2182322c27d0c89) (w 0x1dde37286c71c82 0x83425387e90d39 0xc190839a841b 0xc865a6899106d2)) (q (w 0x3a8420c82830cc2 0x10bc5d586a906fa 0x1ddc34480d30b12 0x129e00886e5060e) (w 0x9623bbce4110cd 0x348c4e4825d0ba6 0xe7427e80eb0cde 0xb5c1be8ea104fa))) (q (q (w 0x36cc45886a90c8e 0x1ddc0a084fd0df2 0xc1c00880d30b12 0x106414183208eef) (w 0x2214354837d1d42 0x34c2c4842f1756 0x1554248800a8643 0x1be46d980d30aba)) (q (w 0x174c20c44918b12 0xdf4750825904fa 0x1624354864705ae 0x1be4458849101a6) (w 0x60419080eb01a7 0xc1c21784a70eee 0xc8621386e50022 0x1a2420cc6c11261))))))) (q (q (w 0x1e4a253c3210022 0x28b419085ef0ec2 0xb422aac011060e 0x339c3be8ca511ee) (w 0x104c6218ea9094a 0x1b1c49189731a9e 0x10c2f989f70a8a 0x10bc32380170d82)) (w 0x4419084a70a36 0x168c555060e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,548888),(1,130856783282338),(5,14631420108),(8,1035944470648365096),(10,8486254462465070981161),(11,426017),(14,13023815693936053395461),(16,10773348923201055662101),(17,2040039),(18,15435464737),(20,123155906691105),(21,123155906756641),(22,123709488275657),(24,1585320400517308441),(25,1013427027972497541),(26,70126110207819738898407560),(28,1116979579208007713),(31,1324114368627269641),(33,876630),(34,18777495625969806758875034782032666644),(36,125732122491488924701327367),(37,124824173590529663033212935),(40,14647097636781151133702),(41,569512871704852527901645709457),(42,86871888822305),(43,594281042772655960527213838468),(44,123159731953697),(46,132506655170695),(47,1116978479696379937),(56,18777495556639119118030821365003771913),(61,178283314408939000453610389508),(62,7674561691126296838279),(63,79723788034088),(65,689131016530862120),(66,968384433152532628),(67,110510113611816),(69,79723788017704),(71,84121834528808),(72,67707778903680775923630176),(73,110510113595432),(74,84122371432488),(76,110510650499112),(77,110511187370024),(78,4464621012729456672785),(79,7379382251952721133609),(80,86871888371745),(81,954848893111279669),(83,30528771529002511677661189),(85,25942869597531857995722190437812007971596433260560),(92,66497856775239681491230772),(93,126454441386014),(95,66800826099900788803485832),(99,14610298719827592052777),(104,8523359642336978264207),(105,40047699449186642716266684775875903528),(106,136903425990740),(112,175927296401417),(113,8560081975006121230376),(115,428375616455404435738861903924),(116,1117015317564457080),(117,132506789158952),(118,5030433766649328198130347639971889),(121,7674638256168252833927),(124,17614319707706768586150555212885262361),(125,12986944724889437282336),(126,109959283499049),(127,381133864946563471140994875046762207502361),(128,131956362371276),(131,707149264204210309),(136,8523395679381341134998),(138,8486204919017993052181),(140,132506655138007),(143,596754806935844924858555269256),(146,262472607915901564626158215193),(148,84122639949876),(150,86321663205428),(151,66498853138133534419165316),(153,86321931657268),(155,84122639835188),(157,4543792129815996656734347634999328),(158,86321663090740),(160,596755108945961440720356319272),(161,5756068781163868618805),(162,8892235975917911089297),(163,63140601692129605245771591876732272656),(164,8523364120095532040232),(165,954848892909838389),(166,348489191426502556861730810135410265104580),(174,56494056015493839417948360825565659140),(177,1121514518138265747),(178,89464975092337560468635655),(182,9150553418602596302968),(185,999917325649174660),(186,208913719582752),(187,80273342496821),(188,508967237811044425),(190,118209849122856),(191,16175128616),(193,32154218092820564943392167222132992806042644660230),(194,8302034749398522765457),(195,1955499000746660233224),(198,254443782554202897595715548803495865896117436720291846),(202,123709689569481),(212,82473305399323),(215,72846230253995293899169938),(217,36889930966756450204000665196936855672),(219,1085491220020125904),(220,999920078253432979),(224,113945427940274350594629663),(227,84122438516868),(232,67102393467518591308046478),(233,8412724166056936382505),(235,69823399142073762367733800),(237,1080990918591529092),(238,42540184500305487750577539494706733216),(239,31133566511757490439618580),(240,127008022667399),(243,123710025072726),(244,87421308928086),(245,8302034753246813479057),(251,9150287705672745099349),(252,11141374102),(254,126457260597391),(256,1085491220020060320),(257,16710983764),(258,7564070381167729320071),(259,1153053461439013079),(260,552174456161016907438387986568),(261,152458630924802334858062705820768063848457),(262,4237642502142462221483859180451749910788030508),(263,4888612898608763857641877938610321),(264,1080981019094589574),(265,1441214007326539793),(267,87421711712403),(269,5866753748655930482821),(274,981901830580838533),(275,68916667879307815548166169),(279,11806997154650317389848),(284,1008893188419747873),(295,37388959476645562440304785052983689337),(302,8302030241950000717958),(303,1261030437329993745),(304,72544293924448578298871861),(305,9798992004),(306,1013431975707648145),(309,10920940921525658525704),(310,419246653603081766213651790130564238032902),(312,8412152194057900466201),(314,80273342496888),(315,10773132750418941878276),(316,7932928701998010933398),(317,29319661219451688064376857),(318,95118829191208),(319,95118829854760),(320,125905692565544),(321,90718635196456),(322,125905155432488),(323,127008023109833),(325,774709854475821097),(326,7231862353554964619397),(327,1026911433608568873),(328,9187505487084370067540),(331,544992736026370065),(332,11745419304),(333,11208286248),(334,15503515688),(335,127004801294376),(336,1153058409912451278),(338,1035923583015108649),(339,1116994422614433833),(342,13577312602189103489072),(343,74961592138863465278144584),(346,896305396557455412),(347,31435650181015183831539720),(348,55531042054173),(349,123709756268701),(350,8080642295316146831517),(351,11806997194240185729072),(352,14698602646),(353,6789194543930004275240),(354,70124671235661956251926568),(355,1080961229026328617),(356,8560118003803140194344),(357,8560118009300832550952),(358,8560118009300698333224),(359,113954688232818749785677865),(360,69521499737576675662798888),(361,3910993502291873857566),(363,1085491219684229282),(365,33853944789819433645621292),(366,127008627212478),(367,77380144799411770892738717),(368,141301674082454),(369,67103315863271821324558481),(370,13134536690777708732457),(371,102266259734690),(373,1603338648726937645),(375,208928684482592),(377,136904230830164),(378,84122774044758),(381,3726571094802407170056),(382,8744801627218558124072),(383,1121520016971981000),(384,8855473105354496655534),(386,8412616101108034379800),(387,1035944475950522408),(388,9445813953359682707601),(390,49183545467200383874201322732220628996),(393,9150598491986426708088),(394,207264452091972),(395,4169401060405117526048),(396,1013427027905683604),(398,131956831363184),(399,328070753968841845563209134415500180258869),(400,8486457103554829787176),(401,8855405539813737365657),(402,3394583744670089814038),(403,486442092177580064),(406,1085491218946179231),(409,812186592932053344499106627633),(416,62128917299217),(417,1085469776657268776),(418,1085469776657268881),(419,97318390079528),(420,132503030833192),(422,132503030603816),(423,75264487735110470298960020),(424,8855486620552901754921),(425,1013427027301343385),(426,4169428086951489740873),(427,2287634982310930284564),(430,1013431426018943109),(433,812125239503877955159625072648),(434,1117014767808053368),(435,12349440150),(436,846777896022474804),(437,140752388038823),(446,12415565864),(447,12416393268),(448,136901614051368),(449,12416393256),(450,16711622696),(452,436896446344929305),(453,131955824976004),(454,136905372803112),(455,1585320401255530527),(456,544997682217951249),(458,136904835670056),(459,66497266479428222669914165),(460,7895918115861831000198),(461,851275997957562420),(462,9445818459157528158248),(463,119688120731352864066371615),(464,12684853301),(465,175926021447709),(466,479135186863207427197262271050928605102111),(470,860271099832573976),(471,105014904504479),(473,8191196629828961018006),(474,127005338362006),(477,128108608659496),(484,66525352976425),(485,72544035647530041037004953),(486,262470492369558262365773406226),(487,128108474212392),(488,1040411787265081384),(490,328070753644325778967646152742699225096232),(493,132506789404712),(495,3726679198787596525600),(496,17181712543),(497,128108608430120),(498,14647165200672710238212),(501,905310946813222952),(502,25502113877),(505,1031441426414805140),(506,9150666052579048063017),(507,1031444175261311109),(508,1031444175731146949),(509,1026937276964864197),(510,136353804320784),(511,140754200363048),(512,1026937276696404100),(513,544992736026730549),(515,3579060206902842753046),(519,3468379739159299039239),(520,127558852591656),(523,1040445326866243729),(524,1080990362527146036),(526,4543792126190178433085896259600480),(529,1040448625401127065),(530,207264452091957),(531,15436791929),(532,963883583378350214),(533,1121514518138265750),(534,1035945575865442438),(536,229254684647477),(538,114856845207461425071775901),(540,8301958157964865118341),(541,105013561991192),(544,7416419867934143488136),(545,12987016787981033013279),(546,4706091021332516639725512293294120),(547,72846082630497610763542661),(548,99136381680793537099407385),(549,8560194564996805632040),(550,435579043897361968613270922093486078681105),(551,8117526774061730963588),(554,117658214146076),(556,77380144857963515462033613),(558,127558852665545),(559,77380144848955216427032752),(560,127008694264009),(561,8486470657790193369241),(562,15053020595190753755202),(563,74961333821368550971867176),(564,15033172055),(566,70125630574459421524680836),(567,118208641310760),(569,881501563393400291938766487556),(570,111225344855152483705151561),(571,8302034753246343700625),(572,122060220711059),(574,1013420427614298152),(575,1585320401457225760),(576,277331515718223329419927584784),(578,1035951623783432392),(579,77380144799410672321093833),(580,8560320664681557958681),(581,118210252030105),(582,47192624274229454968167250124930809887),(584,1085491219684466845),(587,66498779292603295183642772),(588,126034206458020482819670088),(590,186922681524277),(596,1121528813467148328),(597,106389641527147772424486943),(599,61662227279252760223203473),(601,126458199482470),(602,70126184003809830262341765),(603,7637744768020833730696),(604,1035946125218341011),(607,14647043593583743614985),(608,116558702321757),(614,3984965149813551734813),(615,1585320400853270553),(619,3726679202635886886929),(624,123159664599136),(625,72845455256526777952116878),(627,72845824317529935047622789),(628,62569327638966539927036037),(629,933440945686727480071206207519),(642,39881383678052764526946196796031959173),(643,13577312604388730675217),(644,382846104057880593),(646,229253879210005),(648,1012719580152844824450391343129),(654,454914143456403476),(660,125358687854692),(662,14430027911),(664,1932095923363209242),(665,4169459615996366422048),(666,995397782834741403),(667,99136381775375726545518600),(668,136353804419100),(670,3579078225700204052500),(673,12986944723789791436832),(675,1445708812404367385),(680,2150173130585465956269840052797468),(688,131955757621360),(689,77380144799410671112626321),(690,123160135065756),(691,42540326499455634019335286781352714281),(692,116556286296088),(695,13872915423709123878998),(701,123709488226505),(702,11400596804790515269673),(703,14430052487),(704,9445746392217574178972),(706,8855392002071988019253),(707,67103020796429785594249361),(711,1153045213960806560),(714,8855324468973130686596),(715,11401240891563831992521),(719,7637807818416556523665),(720,1950111969126514713),(722,2039860),(723,5030569956677818536771427964485684),(728,1008892084881104921),(730,25300967469),(739,117654455762996),(740,8302030245798761136152),(741,74962293115141568198664312),(742,118209245290548),(744,4888575746503794659020376374313012),(745,72846340749784110129520680),(749,508962289740324937),(751,9187491920752700620853),(752,1013411081899679880),(753,1153045213423575185),(754,6789122479188201316392),(757,70126220915305778919956615),(764,208914457829405),(767,122113314174698170049880081),(771,8855473105351409393814),(781,7859218300090709098629),(783,959379983817744517),(784,9445818456959310045329),(786,10268893316),(787,238047824420889),(788,554657589683653722095584182296),(789,8855473101503118696598),(790,1117024664017363103),(792,127008022667304),(793,175924612112401),(794,7859141721854412103720),(796,1085493418036633736),(797,959367886438342792),(798,1035946125218226216),(799,1121514518138265640),(800,6936804518167793008680),(801,554661519688867321346561671208),(802,72846340749789057327202344),(804,175929444253737),(805,8892371076208808493096),(806,13577884612119143186529),(807,127005942267944),(808,8892371098198369665120),(811,279807093602250689957939453977),(812,132506789068977),(813,3473500),(815,454914142919532576),(816,126454307168284),(821,131957302001836),(822,131957301805228),(823,1085495068847775951),(825,127008962560040),(826,279808000370424893023302664236),(827,62129185398804),(829,96723511387634440917852192),(833,53198639737299335484858408),(834,101165137190952),(835,117658012811350),(837,932349587209052310),(838,8486511197329034125408),(840,126457259958344),(842,968368488757534772),(843,614066320079854074670892482680),(844,4169419070954866647065),(847,1153039158122651673),(848,206716306792489),(849,591788537418144567137638850600),(851,636374026791797746632246788232),(852,118206560108584),(853,15034138720),(855,66196547657539709675143308),(858,279806488733480985624857493553),(862,8052809881137044388154088483864581),(864,1876020),(865,1744948),(866,121501739556889),(870,10330559516384881221654),(873,4169202873980544032788),(874,9445746397715198877729),(875,9187559496188326322229),(877,53171412006154455655301717311235768345),(882,1035951067718549589),(884,8486186887576717795381),(885,4169346995766495019033),(886,207272170192993),(895,1751936540138848260),(896,154487558414356),(897,8412399906880879927320),(898,1787965337157812228),(899,136903559774294),(900,1751958533056086060),(901,1823994134176776196),(902,194070580731945),(903,12986944727638216351775),(904,27984830484),(905,968361891083649064),(906,3578997139463481794582),(907,11843318661460032880688),(908,1117019159009239113),(909,30528956005479586696863775),(910,762601289780520574314646487046),(911,229254349103172),(912,15089778950056423038980),(913,7140200494150643912596644860076063),(914,3481873),(915,14430101705),(916,140752387932322),(917,68010194902618253036880031),(919,3449113),(921,3514649),(922,3547417),(923,1013427027905290373),(924,3514653),(925,3547421),(926,1153047963343970504),(928,16710795288),(930,3252517),(931,1080990369506910361),(932,1387137825308483604),(933,3252519),(934,68010194853064910488985750),(936,14899929241),(937,3481897),(938,67101729398243836627697809),(939,3547433),(940,14352044320389790793794),(941,1085491218744598681),(942,1783483730447679532),(943,14942340130748496445506),(945,1842030525603495980),(947,1031445275242373253),(948,152464114477134587713712420648475194359824),(949,4169450596150110560281),(950,4169148825836944801800),(951,508962289404518420),(954,9187163157976681095192),(956,8560302672830822645896),(957,4868335443787030466444542472159367),(962,3547457),(963,154488162132009),(964,3252549),(965,8412152194060115058713),(966,6789122479188067098737),(967,68914380037192360573607960),(969,126454038732824),(970,3481929),(971,3514697),(972,229254684647444),(973,1860038329325281306),(974,111225344864155832655675433),(975,14610298737421724516418),(976,3318097),(977,27984830500),(978,1085491220154384585),(979,175929443983377),(980,4464580495730469937225),(981,4464580457792821968916),(982,277323052425788736680382013444),(984,108309143945317),(985,59379332587549),(987,70126220901798828529959044),(989,532374972757682964120619630737),(991,9187559536326473941149),(992,981896879624298639),(993,8707908163811694452869),(994,175924612145169),(995,132506252402878),(1001,116556286443604),(1004,3416421),(1005,3449189),(1006,3726625148993387438109),(1007,229253879078937),(1008,62129654931473),(1011,131951194325124),(1014,88556251396616849887117316),(1016,1711567977034055724),(1017,3481969),(1020,136899398893592),(1024,508962288129253393),(1032,1387164214124421140),(1034,136904230862944),(1035,175928370339857),(1040,169331569106985),(1044,140753663484094),(1045,1026930674324283433),(1048,7859249834636969386117),(1049,229254952820777),(1056,132506655137951),(1061,186923486978068),(1064,169881795043357),(1065,132506252443855),(1066,1117012568181407864),(1073,1585320401457192977),(1074,66527433310256),(1078,14942245541958624911366),(1080,136898862153744),(1081,120410953269398),(1082,8892362091551219843205),(1089,9445818463007429754929),(1095,7933036810931808010375),(1111,277318820447446740839849852944),(1112,1153045214095024288),(1114,382835108606115869),(1116,131956026753228),(1119,1657386792057905169),(1120,8486186887576717533213),(1121,15571148975),(1123,229254953082957),(1124,1080987620459790493),(1126,12819202169),(1128,1116976830361927800),(1129,69521167628600769326006420),(1132,208912914194509),(1136,62129185398825),(1144,4169419070954866417681),(1149,72543961856031450712424521),(1150,8265105231896140750873),(1151,693321382779867144933582512148),(1154,123159597318240),(1155,8052809881137044388154088483897365),(1156,72543851171088151530864760),(1158,983009018693486852242999001106),(1162,99135643833552435346219033),(1164,66527433310240),(1166,279245718563225617),(1168,1153047963545297096),(1170,8412616104406569263134),(1172,1878126402361761864),(1173,1026930674324349033),(1174,8855464092651978825812),(1176,1080990369707925609),(1185,3113067),(1206,1585320400316006417),(1210,126458870571104),(1219,508963389520445508),(1221,122113314174700370012741664),(1223,240188780329932554224498057238),(1224,828757449729155124),(1228,1878137399357145201),(1229,1121528263711842505),(1230,28412966809682178847457288),(1231,12618009843414641926169),(1232,169330495365145),(1234,3383639),(1235,3416445),(1237,435607954788799593031473819598297850175513),(1238,614084758264845706201608011896),(1239,131401304367238),(1243,56825417196149820548546612),(1244,508962288934756377),(1245,1013428127551529110),(1246,46525129998359798907724407845826060313),(1247,169328347684889),(1248,14906410421716085186592),(1249,187470893678624),(1250,262472003637517751443241058334),(1251,29319919505397767626555414),(1252,896317491789316228),(1253,1761439),(1254,436899746289098769),(1255,101166211129494),(1257,13577312605488510992431),(1258,12349333654),(1259,3416405),(1260,8560320682279919001733),(1262,959379434061930649),(1263,1040457422434017446),(1265,3514721),(1266,2892097),(1267,4169401061504159391776),(1268,77380144799411771899355281),(1269,127008023060630),(1270,3449173),(1272,23689863188),(1276,1153058409979388088),(1277,62129185562641),(1278,67101249760377172994998414),(1279,9445818456959310438560),(1280,262470492037476332793191841836),(1281,64987622022574314490085523),(1282,7933005284632488460420),(1283,34156176199688194714189870),(1285,126458064986196),(1287,14429708441),(1290,1044947826982305928),(1292,3416373),(1294,2924885),(1295,136353804124263),(1296,959379434061930643),(1297,8855464059666629689368),(1298,70126220946838673094656133),(1299,12819202210),(1300,29140279656480),(1301,3514709),(1304,8892371089404626256068),(1306,62128581353504),(1308,1085494518890438832),(1310,10478187500625012621324),(1312,175928370511897),(1313,72846340961476933524832328),(1314,25568911396),(1315,25568911380),(1316,6174449684),(1317,53329870954521),(1318,3088491),(1319,2531420),(1320,50581091942420),(1322,207263646523417),(1323,959379434061930644),(1324,21542379540),(1325,7416311777694326096017),(1326,6174449700),(1329,113260906021007),(1330,508966137695117344),(1331,6510067741),(1332,1085491219952541841),(1333,9187564039927376830671),(1334,7895909108658213396501),(1335,6420241645857945133108),(1336,126458535796936),(1338,3449161),(1339,9445818456958840709280),(1341,15532626928410053623816),(1342,6510329885),(1343,29058646048),(1344,279240770760917012),(1345,3449129),(1346,3113197),(1348,3416156),(1349,2891868),(1350,53332488618016),(1351,3416172),(1352,1080973869852729385),(1353,2793564),(1354,963880284776284294),(1355,55531511914569),(1356,89466672481051857104838697),(1357,71334740884036637108084869),(1358,13134545706772720951337),(1360,238708374114566152),(1361,89464348029142593159110694),(1362,262463237929012188375112933380),(1363,136899399024664),(1364,9187379352201889226776),(1365,436878302590959624),(1366,486442092244631584),(1367,216190375977730068),(1369,187472437223449),(1370,414377898519240724),(1371,53332018634777),(1372,28723027988),(1373,18858024980),(1374,3209972177199979241492),(1375,50583239565332),(1376,50583239565337),(1377,34088417493012),(1378,12987016787981905764384),(1379,633898146676441616215547707565),(1380,53332622934048),(1381,9150598491985956544632),(1382,9445818464106941382829),(1383,2629724),(1384,2629740),(1385,7248150560),(1387,21476286496),(1388,1261090910939324424),(1389,53332622925856),(1390,17181663391),(1391,508962289404420128),(1394,175925081907225),(1395,126458065264724),(1396,382823562458857484),(1397,508946891745165329),(1398,1080989268317151304),(1399,10330613552982870114321),(1400,846777894210412596),(1401,186923486978116),(1402,99136086609449551411879944),(1403,10671562804),(1404,968361341596360756),(1405,3547445),(1407,229254349103124),(1409,3579082728199984250900),(1411,59380138156052),(1412,21542830172),(1413,279807698323500492044639010848),(1414,12685008949),(1415,120960977199261),(1416,299613528734803709077787713540),(1417,1261083214357930004),(1418,1531279404348022804),(1419,3726481016211514793992),(1421,2924841),(1425,279245718563242001),(1426,3837107434709196111889),(1427,29319845686869884097691656),(1428,8264825944947502260245),(1429,186930197864468),(1432,117108659953811),(1433,6174408736),(1435,130856582103199),(1436,2629913),(1437,5704687645),(1438,1261089811427696662),(1440,8892344075504718160017),(1442,508960090381426720),(1443,136903425556564),(1444,15973728415),(1445,515045321926098099812703469702),(1447,62870636653085369849487502),(1449,238708374114582548),(1451,6789108968389184987272),(1453,13356220551),(1454,508962289404780617),(1455,132506655138011),(1456,62870046267194771252543621),(1457,54504352009753509686708428981869551624),(1458,3579051200252001648669),(1459,50583239565341),(1461,53332622876703),(1462,53332488675359),(1463,53332153114655),(1465,13577312604388730871825),(1466,15503908999),(1467,4169419070954866450457),(1468,25502294117),(1471,59380608049220),(1473,113260906135695),(1474,117661972242516),(1475,1080985420899664029),(1476,117111142457365),(1477,186922681212948),(1478,186922681212953),(1479,508935897702727700),(1481,2150128559605231334346751075393563),(1482,227806659411078104409348145160),(1483,9150598490336890331256),(1484,66497856833787026402869393),(1486,127008694264015),(1489,1117010915222388856),(1492,9150598493086474805368),(1493,5704491033),(1494,13356171399),(1495,104463873523764),(1496,15101255830),(1497,229251731398681),(1499,544758000149532182776164556934),(1501,4464621019329747918873),(1504,1035946125218226310),(1508,9187528003976283455560),(1511,14647012049144898576388),(1513,3481957),(1515,981902380337037433),(1519,1035937873579024425),(1522,123709488152726),(1523,1035953266741813289),(1524,1080989263015518249),(1527,5030552625516973389041000359534712),(1532,21542871141),(1534,27985322085),(1536,13577744987886713684072),(1538,14899929247),(1539,1603343596663906372),(1540,4169419074802418974737),(1541,16711950551),(1543,17181687871),(1546,1121528813467541688),(1550,53332622876752),(1551,127558852616327),(1554,12987016787981905764377),(1555,62129185300512),(1557,102762421323924269040902169),(1558,99136086640987943144554504),(1559,27808430103891370167140360),(1560,123314603042287727034376258),(1562,175929444081696),(1563,1585320401322975249),(1564,968361341596369043),(1566,8892362091551220351172),(1567,1117018059497611305),(1568,17181630623),(1569,12986944727088862855199),(1575,14899470447),(1576,25300434976),(1577,66527433195552),(1578,1751958533391613983),(1579,9150490359409638965264),(1580,62871559003799854209179781),(1581,12987016787981436035104),(1582,983009019136208714960300400665),(1583,10330505466592283009046),(1584,7932996253789706584092),(1586,1603406819253616707),(1587,1585320400853270560),(1588,257515709381282286892631638024),(1589,229255758520412),(1591,544992736026427417),(1592,175928370397209),(1593,486445941139406916),(1594,72241878047169870420320452),(1595,9150553421901131186296),(1596,9150670547930928717944),(1597,74960817064825511073480744),(1599,17181687967),(1600,122060220711071),(1601,8560329695528098078856),(1602,2271892346101135253292025345753104),(1603,127008492937417),(1604,140753663484126),(1609,3088476),(1610,66527433597013),(1611,8892344075504718184593),(1613,8892375605650248040624),(1614,8560329699376321839238),(1616,1040442025512673415),(1617,132506655056073),(1618,175925820129311),(1619,1711543786435616800),(1621,12986944720490987782175),(1626,4464580457792821952520),(1630,72845898136035275568423069),(1632,1085495069048881318),(1633,118210252030111),(1634,1441178272192004127),(1635,140753663410383),(1636,72845418376549429549342860),(1637,12751912999),(1638,8043748802220925706402),(1640,3539036),(1641,132506655170758),(1642,544992736294903849),(1645,132506654941350),(1646,1819512527466668073),(1649,4219251282054889266484086431613062),(1650,50581494562847),(1653,176477790969924),(1654,414377899526176800),(1656,53332622442525),(1657,7248265248),(1659,1004420928631373854),(1660,1004420927825969182),(1662,122609975451678),(1663,14429913247),(1664,13577312602189506150448),(1666,1585320401457291296),(1667,77380144799410671112659097),(1668,4464440867097980248089),(1669,14610298739071461736514),(1670,2150158270771006118226982751887364),(1672,229254684647492),(1674,1966243),(1675,1044947826981871749),(1677,1391669466240679972),(1682,1153053461439037646),(1684,122060220735623),(1685,633898146676441610715506401425),(1686,66498484090639526938181777),(1687,72845455265533977341075596),(1688,59243416400319521383055493),(1691,4169419077553211645984),(1693,136354877866071),(1694,4464621025928227135519),(1695,16644882519),(1696,175924880547857),(1699,14698602694),(1700,106389051208803469509255191),(1701,1783483730783207455),(1704,12544240884268098854917),(1706,118209849376915),(1709,12986944728737324933137),(1714,1035941177416278183),(1717,8302025743298712567953),(1719,4464621025928227135520),(1721,3579091735397427052573),(1725,1261055726500126740),(1726,99135754595081671299113028),(1727,1035946125218201734),(1730,1085491219684073617),(1734,14430118095),(1737,118210252030087),(1738,1585320400987488287),(1745,77380144848956865694474416),(1746,12987016787981905371153),(1747,12544240884268099248148),(1748,508963389520125988),(1749,508960089374793760),(1750,9445818456959444656288),(1752,10330415389101976133654),(1755,990909029500035205),(1756,8892375591354986168456),(1758,544992733677461529),(1762,169330495365149),(1763,206716307120201),(1764,8892375595753301155976),(1765,67103463518287554891948182),(1767,15436030019),(1769,3210116303932994347033),(1771,1080990367828877417),(1773,196266382622740),(1774,14430101654),(1775,8080529675635695755414),(1776,414377899526103069),(1780,140753461674146),(1781,117657945710616),(1783,1441185968370737169),(1785,1153045213624918161),(1786,14899929223),(1787,238049972101145),(1789,119687567288493311217205314),(1790,127558852731015),(1791,15101255815),(1796,3726625148993387438100),(1800,544997683828957251),(1801,887310291930628229),(1803,8302034745000006516893),(1806,8892362091551219982469),(1807,1261023840260243476),(1808,123709823869082),(1810,13577312605488242302993),(1811,136904768757944),(1812,10920940906132227260433),(1813,13577312605488242360361),(1815,72845344589573134576918664),(1816,175928370511901),(1817,7416311777694326096007),(1821,72544035679055238495723670),(1824,15101255833),(1827,1080989268317249641),(1828,136905372541112),(1829,8892375602350102446216),(1832,127008022921351),(1836,8560302670631463428232),(1840,53171412006147201214733123673506594825),(1841,9445818456959444263057),(1847,89464237222577361335427080),(1849,77380144799411770892746909),(1852,120410818732189),(1853,10330568534579856269337),(1854,12349259839),(1855,15101255839),(1857,963883583378350223),(1858,9150292209824074612856),(1859,117662039179350),(1861,136353737015396),(1862,136904633532516),(1867,127558852731087),(1868,16711950495),(1870,99135754568063921825587268),(1871,193520556818461),(1872,14899929235),(1873,99135754523020228232028167),(1876,1585320401457291295),(1877,990909029500002437),(1887,1261048029516038161),(1893,8560226109437932413073),(1894,7933059319581075726472),(1895,454892702644117536),(1899,1153058409375580375),(1905,1121528814003601508),(1906,127008492609695),(1907,140752388079727),(1908,72846377778403339872559238),(1911,8264848494286016135264),(1914,10330568523584068886553),(1917,132506655138014),(1918,154487088390169),(1919,13577880060690558427153),(1922,15089819494548301324294),(1925,549697972062271710891632468118),(1926,1013411081899679892),(1927,9150598493085333971064),(1928,1116980128896811128),(1932,9150287705672744869909),(1936,70126220901798828529885329),(1937,2150175607069896720337864199553028),(1939,594281345004011761899538546821),(1940,105016045478050),(1943,131956831289431),(1944,53332622876704),(1946,391859900382437401),(1952,123709487784083),(1953,59243748473242993550229637),(1954,1950106469487812616),(1956,1117016417612955768),(1959,77380144830927622167199917),(1961,1585320401323089951),(1965,126454038454296),(1966,9150666049822886010953),(1968,9150490368207477612664),(1971,36573585040478146920652820),(1976,41210530509533317509903960959219826808),(1979,126454306889756),(1980,67101729398244386517729422),(1981,101166613782678),(1982,27917795376),(1984,10330361346455935041543),(1987,8855473105351409393817),(1988,71334740861516989099909265),(1990,169328347815977),(1993,74959046177398833338679416),(1994,8302034753246343667857),(1995,74959267587870612826202232),(1997,9445849990952928608343),(2004,8486204891529061244949),(2009,8486529178192438960152),(2010,8412417925680926089244),(2012,1035953272043544681),(2016,77380144857964063808282786),(2018,4464440851152645595156),(2021,1026935627428962436),(2025,11807303344999421444116),(2026,544992736026542105),(2027,10330568516987066195975),(2029,1261048029516054545),(2031,14610330271414202277919),(2032,8191345273908451582099),(2042,101166211129497),(2043,10773348923201055662093),(2044,238708374383042582),(2045,9150485859658302169097),(2048,693321382779867170222953979929),(2050,262470492037476332793191866409),(2052,8560226109437798195345),(2053,66528037117984),(2056,10330415394599735599109),(2059,544992736026542111),(2060,4464580493531446640672),(2061,15089733919008555704326),(2063,959378884239335556),(2064,1044949476249731207),(2068,127008023060633),(2076,136904768757975),(2079,1035942826683719814),(2082,25300967525),(2086,14429765791),(2088,175929443950609),(2089,25300475924),(2090,544992735221162009),(2096,7895895594564756512854),(2099,175924612161553),(2100,1585320400316342304),(2101,3416285),(2102,120410952949910),(2104,7647018130937722546051923788955673),(2106,123709756727446),(2108,1387137824704405529),(2110,7140240110045289796707033200984080),(2115,2302044),(2117,27985190997),(2119,8892371100950370828488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c004800f04c5 0x10640a080d28013 0xc842f78011085e 0x109c16883070012) (w 0x28042a48c92801f 0x904637817505d6 0x1b4440189a70fb2 0xdc479482c28023)) (q (w 0x3e0078ae68027 0x215c43384251b8d 0x506007863101a7 0xa740a0846f10b9) (w 0x2eec4b74141801e 0x5060a08ab71276 0x16c1bb838301a5 0xa741dd85e9193a))) (q (q (w 0xe0c7fa889681a7 0x257c4b1885b0382 0x34c72386c90da2 0x1382069c29d0d56) (w 0x50406982d1956e 0x2ff443f40d3801e 0xbae14e837a8283 0x22c2dd8c0101c5)) (q (w 0x954175838b050a 0x9743f98e251046 0x371c30888471012 0x215c4338b3b0876) (w 0x3a5c2f486310b12 0xeec2f386711bfa 0x23341bd425d853a 0x122414282810716)))) (q (q (q (w 0x3c12e829d0776 0x20c0d2425d81a6 0x94c7a0816f0706 0x2cec5fe814110be) (w 0x1d4443386d11006 0x20346fb8e470b12 0x34c12e8e470da2 0xe0c52a885a81a7)) (q (w 0x17a464e805b06ee 0x371c007829d0776 0x506364893912c6 0x200c0a08bfd12b5) (w 0x34c49c89631b8e 0x285445c40d38d92 0xf8c04d8d47050e 0xf8c20841418836))) (q (q (w 0x97600780d30836 0xb2c17b88cd06e5 0xf8c04d83830896 0x9746f54287853a) (w 0xc1e00780d3050e 0x976183825d05a1 0xb46007828701a5 0x307c1e8817106f5)) (q (w 0xe9c44b83e3053a 0xf1c1df82850452 0xf4c329868f0bae 0x1df440f85130dba) (w 0x1dcc50c8afb1456 0x1b2452a86d106b6 0x46c00783e308c2 0x256c302905482e3))))) (q (q (q (q (w 0x258c168885b02e2 0x1b2400780d308c2 0xa742f340d384ba 0x5fc06941718cf2) (w 0xd0c32540d3801e 0xdcc0b083b10106 0x97614e838306ee 0x219a168c29d19b5)) (q (w 0x20a183c8570f1e 0x16c20afc1a702be 0x289c21d8991192a 0x1aa41b98e4707a2) (w 0xdf414e86c11aaa 0x34c00780090c62 0xdcc22283d08643 0xdf414e8d550d52))) (q (q (w 0x34c007832107c6 0xf42190c00f02fe 0x3da1d8c0870126 0x104e12380b3068e) (w 0xb241b480870731 0x289c1dc827d058a 0xa74143837706e6 0xc52043c3e306fa)) (q (w 0x24e44ad856f07b2 0x21c06986c10d92 0xc84069800f0012 0x1b02143c3210d56) (w 0x4114442431581a6 0x26445d586d110fe 0xdcc1e88a270876 0xa746aa86a90c62)))) (q (q (q (w 0xc542308e4706fa 0x24007828701a6 0x256c822856e850f 0x3c00486c1010e) (w 0xa1c4b186c901a6 0x21e007817f0d92 0x14bc2ba85490d69 0x35bc80c8c530752)) (q (w 0x8c426c8611202e 0x444f1844281a7 0x1b441d483ab1016 0x21644a6892d1faa) (w 0x34c49b814113be 0xa7462088950462 0x25544898951001e 0x252c36786fd010e))) (q (q (w 0x5fc0438b85010e 0x16c1bb4011801e 0xa741dd85e9193a 0x447208b848283) (w 0x2de40104287810e 0x352c3a2835906b6 0x184411482ef1232 0x269c4068afb0f0a)) (q (w 0x2252010cdc71006 0x118449b8021209a 0xa744aa801112a2 0x21c1438859001e) (w 0x2e12143c087170a 0x3c00882870232 0x36f443c4011810e 0x18c41c588591322)))))) (q (q (q (q (q (w 0xdcc1d386c1125a 0x289c5c2837d053a 0xdf414e837306ee 0x21c008800f0012) (w 0x314a007c00f02fe 0x24641d4801199ba 0x310c2a18cab0ebe 0x3f40e08231128a)) (q (w 0x21e368880b13c6 0xd6a0e0c29502c9 0xa1e6a5805180a2 0x8c430984eb0da1) (w 0x7bc01589aa862b 0x26043008c948643 0x184c20143d1862a 0x106462088a28833))) (q (q (w 0x1bf428d804307a2 0x25d400784270d9e 0x9240bd862a87a3 0x11161148fc48833) (w 0x2bec72089a110c1 0x260430986d1101a 0x109c1e8800f0d8e 0x1b842508a0687a3)) (q (w 0xff47ca853b1192 0x1b3c1d583a920ce 0x4441bd446f8c92 0x12261288d2c8223) (w 0x1b3c32486fd181d 0x184c368880d0f0a 0x13ae3098c94894f 0x131c035840b087d)))) (q (q (q (w 0x3bbc52d893b0817 0x352c50080510076 0x226443e83ab0752 0xfb410e802909d6) (w 0x1e142da8649186a 0x1e5c4d3880d15f6 0x200c4eb849d1016 0x146c02186130da2)) (q (w 0x164c005847b1676 0x5bc25385990b3a 0xc54007443f801e 0x35ba18ac51b0086) (w 0x18b442444a78056 0x10fc3678315156e 0xce43a48320862b 0xc8467f88988643))) (q (q (w 0x1cd43c286cf054e 0x275c24e880d15f6 0x3c30986d11006 0x2ca442e851b0086) (w 0x21a18ac43f062a 0xf4400790291522 0x21e18a896f130a 0x2bec3828fd3073d)) (q (w 0x5440aa806f0f0a 0x1b443d58cb5101a 0x18b4451406f8456 0x161418a86cf010e) (w 0x3904043c31512de 0x11dc2058856862b 0x14450384a11192 0x8a402a8823041a))))) (q (q (q (q (w 0xfb41d583a91a96 0xefc61a9067093a 0x275c4d387970fe6 0x20242da878515f6) (w 0x1b4440688031016 0x293419c81ef0c26 0x184c04385890da2 0x2122190c315001e)) (q (w 0x203457d8cff1342 0x184c36782a70da2 0xc861908315001e 0xe7e00784611521) (w 0xe7c18a905510cd 0x21e1e880870642 0x1b24043842512b1 0xc5600786130da2))) (q (q (w 0x25c0f380b51695 0x102c49c84ff08de 0x281c02884a10076 0xea46a583fd041a) (w 0xefc83383ed0756 0x269c3cb87f304a6 0x16d422a878515f6 0x2034401880b1012)) (q (w 0x184c36786d11676 0xc5419c895f122e 0x7bc043800f0d92 0xff4830824e80a3) (w 0x1b3c7158e250986 0x7b417c8c4f0c26 0x2f5c05e9053020a 0x1b4440487f31192)))) (q (q (q (w 0x8540d88dcb0c26 0x8640688f0b1272 0xf4459d84550772 0x1644126800902ce) (w 0x1b240288897062a 0x9343458087001e 0x225c1dc8167062a 0x34604386c900a2)) (q (w 0x187470b845d17ad 0x2cec22a8dcb01a2 0x16441e888e112b6 0xee40b38315049a) (w 0x3c3648051112e 0x415442d4051810e 0x3c30986c900a2 0x1460438561010e))) (q (q (w 0x14400b900b001d 0x27e04f8b4a810f 0x346077831b058d 0x2f92127c0171869) (w 0xe9c53f43158842 0x5bc3688375101a 0x1b044338be906fe 0x146c02880170712)) (q (w 0xc86007808712de 0x14dc1b180470319 0x1e41ec8915031e 0x6342308944831b) (w 0x1cd44eb88c70f2e 0x1b4440688031016 0xc74360839f12f2 0x168c4c2892f002e))))))) (q (q (q (q (q (q (w 0xc847208867001e 0x86a028c08700a2 0x21c2b0421b82d2 0x44471d405180a2) (w 0x8c41d3889519ee 0x252c8058649043a 0x184c368880d0f0a 0x5bc007805112aa)) (q (w 0x21c6378858810f 0x255430983391296 0xe92043c00f00a2 0x33fc44a4111a0d2) (w 0x1b3c1538c350452 0x25540438e4110b2 0x1e141278051001e 0x255430986d1101a))) (q (q (w 0x71a043c051001e 0xbdc0f18d310362 0x3bc18d82c705f2 0x1445c241e381ee) (w 0x32ac3af4051810e 0x24ea043cc430a86 0xec0e08eef14b6 0x39bc14986508383)) (q (w 0x296c49d806b02ca 0xec0e08eef12d2 0x21f40b78f8d050e 0x874118802b0052) (w 0x2bec4eb83c7093a 0x203440187850eae 0x3c59d80510da2 0x1ae28d804303de)))) (q (q (q (w 0x59611885451665 0x25a40e0cca31275 0x14403586010c2e 0x594355800f02ca) (w 0x2184507889c80d7 0x296c44941658c02 0xb72014c21d0052 0xa4424424f8b3a)) (q (w 0x185c0b28059049e 0x2adc03583a70806 0x15145998a49020a 0x99c5224029801e) (w 0x25c257831f0dbe 0x225c49c895b02ce 0x14441c885b10f6 0x18343648ab70a8a))) (q (q (w 0xa420185ef0c2e 0x414599821d0486 0x2cec1d385451492 0x25d2014c06b001e) (w 0x22642ce83a705ba 0xa4355802900d6 0x1661188c528053 0x20aa035c6c117cd)) (q (w 0x14403586c11946 0xa464a806b801e 0x16430685c682cb 0x2bdc42d40598d92) (w 0x1643648c6f112e 0x2bdc42f424f801e 0xe22163c6c11136 0x93c30682c70d92))))) (q (q (q (q (w 0xa4007816500b2 0x1834360896680b3 0x16400b8c510da2 0x2eba014c00f0052) (w 0xc4401f405982de 0xfe1378aa30566 0x1b7c36e854d05b5 0x24ec65186aa82cb)) (q (w 0xf1c36a86de849f 0x200c4d3880d0f0a 0x1443e38028858f 0x1a240b242dd874e) (w 0x1b4440189a700a2 0xb1a0b2c3ab0752 0x225c2c8832d09ee 0xe9c3688165058f))) (q (q (w 0xa402886f90d92 0xfc14a828682cb 0x1d2c1e380171546 0xb1c48b80431a96) (w 0x20343c2875715f6 0x14437c83a70da2 0x1b2416e8165001e 0x1be4414403f8052)) (q (w 0xa1e3e3805082cb 0x180414381650965 0xe5a143c051001e 0x1d242ae80b5020a) (w 0x88c00b83fd08aa 0x2bec1e39067043a 0x79c00786cf0f0a 0x1be43948591112e)))) (q (q (q (w 0xa1c01f82e90f8e 0x1441d380290d92 0xa1c368880d0012 0x2194014c3a70052) (w 0xa562188f7c807f 0xfc30089690052 0xb1e01f806b001e 0xb1c0e0829500d5)) (q (w 0x3c01f86170052 0x10c44ac406b80a2 0xa41df877d0d92 0xa436085288053) (w 0x3c01f860d00d6 0x96404688748053 0x34a475081af04c6 0x162424888b10772))) (q (q (w 0x18042598be717be 0xa1c02886f9001e 0x3f02035c029007e 0x4645af8939032a) (w 0x17bc004806b0cf2 0x14437c800f0c2e 0xa401f86c9050e 0x5bc3dd8eca8053)) (q (w 0x31640648262807f 0x2be412382e309c6 0x329407f406b8a02 0x1ba401f888081ff) (w 0x1ac44e403f9676 0x2c1c430811501fe 0x12942b584810ea2 0x1cb43e685af0b52)))))) (q (q (q (q (q (w 0x14434480090efa 0xcac491897d0652 0x3c19b883f0662 0xfc01285450052) (w 0x20fc280908b084e 0x18345ef8969066e 0x1b942f786010c2e 0xa4028800f0012)) (q (w 0x10f41548358807f 0x70420287110a1a 0x2bec4018cd30d82 0x4564058797101a) (w 0x4cc128839b1731 0x1aa0d7c5cd0d2a 0x3fc49d88990b3a 0x21f40d7885d031a))) (q (q (w 0xca4004853b0a9e 0xcc4195896b1236 0x1cd43c283371076 0x231c405879713ae) (w 0x4544b38833002e 0x1b44401880d0052 0xfc0288689001e 0x1ae3648c9512b2)) (q (w 0x259c03587a90381 0x1443688029022a 0x1b2464a8959007e 0x1404790406b801e) (w 0xe24415883d10be 0x146c19b8a5d0d82 0x18342f7803f00a2 0x3c014806b0556)))) (q (q (q (w 0x151452e41158a8a 0xa403582ab0d82 0x1ac3068529001e 0x185c1278115001e) (w 0x144007803f00d6 0x3cc1ae809e807f 0x9544f484350166 0x21dc035cd850a06)) (q (w 0x3c36788350ace 0x14437c80290652 0x220204fc03f0b12 0x159c363883f00d6) (w 0x14437c83290d9e 0x269c2c48029066e 0x3c01f86d11006 0x199422f406b9676))) (q (q (w 0x1ac248887f022b 0xca40048b3b05ae 0xfc02886f90052 0x20945d5882280d7) (w 0x27c5d58856835f 0x27e014800f066e 0x226a0e0c06b0d81 0x2eac07f887f086a)) (q (w 0x940e0891f10be 0x1cd44d3806b1c82 0x1b4440688030f0a 0xcc4195832900a2) (w 0x1b24021800f0052 0x2d04423406b807e 0x63429d854f1046 0x14434483c90f52))))) (q (q (q (q (w 0x1cd401483370b46 0x200c46389d7101a 0xfc368880b0f2e 0x23467140ff801e) (w 0x3a841318df3015e 0x13f4694857b035e 0xb5407f809f0922 0x20cc16b8e41004a)) (q (w 0x243688803134e 0xcdc02886f90652 0x10c2c48029001e 0x96035803f0d92) (w 0x940288119007d 0x25cc08a82d6804b 0x185c3068119127e 0x3c00480250c02))) (q (q (w 0xfc37c80290652 0x1ae213802580a2 0x19e404fca850d65 0x1b4440189a700d6) (w 0xff428186f90652 0x3c19b86cf004a 0x1ae028803f0052 0x17bc3008c9b0965)) (q (w 0x941fe850300d6 0x14400786cf066e 0x9601f80290652 0x2240bb402995ce) (w 0xd1406481b101ee 0x1d5410a80bd09f6 0x59c25783b30432 0x59c257403f848e)))) (q (q (q (w 0x3fe1d483a480d7 0x225467f803f054d 0x1b7c49b854901fe 0x314c1d3832b1946) (w 0x2436782ef1232 0x200c4d3891312a2 0x278c40b88370dda 0x252c02880291016)) (q (w 0x3c368880d0f0a 0xee401f4115804a 0x8c4120889510b2 0x2440b8837022a) (w 0x14440687850dda 0x94007894b0da2 0xe243a88858822b 0x3c4a58949022a))) (q (q (w 0x1ac208ac6c9004a 0x44449b8623150a 0x314c27d83ab0652 0x329400582ef1232) (w 0x33dc2cc85930462 0xa433c891312a2 0x278c40189a700a2 0x252c40b88371016)) (q (w 0x3c368880d0f0a 0x9408a8b85004a 0x39cc2b3800a822b 0x1be4248825514d2) (w 0xd2c04f418d8696 0x2e1204fc6790e52 0x20dc281809f0b12 0x20343c286f920ce)))))))) (q (q (q (q (q (q (q (w 0x3c3688803134e 0x4540148841112a 0xa6012800900a2 0x24dc0288ca31709) (w 0xa4300894f0c2e 0x2a007c025001e 0x19e437c8b5f08b2 0x32ac8348d0c804b)) (q (w 0xe3c406873518be 0xa640589e30456 0x14aa04fc3f31135 0x456202843315b2) (w 0x1f9a0d7c0750415 0x34920e0c07f0116 0xe3c36d420b8e4e 0x1d443c9424f994a))) (q (q (w 0xa561c18462850f 0xaa643384a710ad 0x15ac2ce86e7052a 0x27242964295850e) (w 0x2f041c1800d000a 0x15ac15480059a2a 0x217414a8c41050e 0x10c0104005800a)) (q (w 0x1a4405d851b001b 0x310418e800f0d86 0x1600286cf0dfa 0x33e214acca50db5) (w 0x35bc265890f049e 0x9042b585ad08fe 0x1b3c37e8d24849f 0x3b3450242a98e4e)))) (q (q (q (w 0x5bc04d861b0a4e 0x36dc09742ab8706 0x33c456488470a76 0x3182097c85d0056) (w 0x292c29382c78d8e 0x4145db818b029e 0x278c2d4853b0a32 0x1b44406880b0e6a)) (q (w 0xb761f3857f085e 0xb7217bc6bf1261 0x4bc17b82ab0056 0xaa42b58d150556) (w 0x81c36188b907ce 0x272c39386cf0dfa 0x164ba800f000a 0x22c0f281b102ed))) (q (q (w 0x38bc2af80b500fe 0x152c649407f869a 0x1d9c5fe883c825f 0x1982103c55b030a) (w 0x81c02a818b0226 0x1cd44018181013a 0x39fc0a786d1101a 0x41441038876813b)) (q (w 0x53c04e88931b62 0x203439a87851006 0x221204ece7f0da2 0x3f6c6d88843030a) (w 0xe2c04e89451146 0x1b4440687351cfe 0x2ec40a782871bae 0x3c24285230962))))) (q (q (q (q (w 0x27600786c3000a 0x274007802d0009 0xf3c14282cc813b 0x2de438e42078126) (w 0xaa635f8e46850f 0x1bf40698c411091 0x428d80430d9e 0xb7642b885d10ce)) (q (w 0xc463a8809d190e 0x319457680d31135 0x321c35f86dd16f2 0x1f6428d8043013a) (w 0x3c3688803134e 0xc6e36786fd1882 0xc3c65282ef0221 0xafc45182411482))) (q (q (w 0x321c18d892f128a 0x1e1428d8043013a 0x278c40189a7101a 0x1d4418886d11016) (w 0x44636786fd1882 0x25bc49d80211131 0x1b3c37e8c410222 0x146c021809d190e)) (q (w 0x1df456b41118622 0x1c4402a80e3057f 0x1464082813f004e 0x288c37983d30bba) (w 0xa7443385c9075a 0x9e00780330d7e 0x24a2019cbfd1135 0x1bca019c0330042)))) (q (q (q (w 0x9541d383290d46 0x210c1e083c7015a 0x228c4428fdb0452 0x2bec4df8033128a) (w 0x203440187850e6a 0x146c0218c870da2 0xe2c01386bf029e 0x148c5ce8e7f1762)) (q (w 0x3c04e87510222 0x3c04e8c870552 0x3332013c00f0d86 0x187c15e8a051442) (w 0x2202019c0090e4e 0x2760198a4b1f6a 0x3c35f85231f66 0xc3c07f80ba8223))) (q (q (w 0x1e141778c531232 0x41a440189a7101a 0x10c368880b13c6 0xac6e786910a36) (w 0x2ee60289750ea2 0x1cd428c8b3d108d 0x4064406853b0a96 0x130c00787510da2)) (q (w 0x116c280823912ea 0x5dc01983ef0126 0x37d42918ea1029e 0x2ec07585251396) (w 0x9c0bf800f004e 0x4fe33e8d648177 0x1a3408886bf1f71 0x5c405d800f0ea2)))))) (q (q (q (q (q (w 0x1b0c01380bb0bde 0x1be439e40bb801e 0x2ec088c02d0232 0xf92013c00f004e) (w 0x1314684879f1042 0x41c408a906902ea 0x3c28582412022 0x203457d87350c2e)) (q (w 0x202c4f18803134e 0x314a05dc0270d42 0x32948348115a00a 0x21240158cab071e) (w 0x3f428d804319fe 0x1e1430b86cf054e 0x1a8440589e3101a 0x10c05d8751004e))) (q (q (w 0x2ee01380fd0a36 0x1cd45e78f810e09 0xcc46a581170212 0x31bc7ea806f101a) (w 0x20aa037c2410da2 0x9c00781198d7e 0x1bc67f889282eb 0xa9c05d885702ea)) (q (w 0x3f428d80430d9e 0xb1a05dc0270ea2 0x148c0bac0331182 0x1d4405d842f190e) (w 0x404458840bb801e 0x25ac44c802b02ef 0x1a8440687351236 0x1d441538cff10ba)))) (q (q (q (w 0x8e605d80270d9e 0x8e449d8c8712e9 0x2ee00786c30176 0xe3c6528cab0229) (w 0x41a440687850c2e 0x456350880b13c6 0x1f1c43386bf0e05 0x10ec05d80270ea2)) (q (w 0x3c361800f0ea2 0x16ec2ad80548473 0x63c224821d0986 0x203440587350f2e) (w 0x9c11c80790d42 0x148c2028bb1029e 0x2ec0078e7f0ea2 0x238477d894480ab))) (q (q (w 0x1a4401686bf127a 0x2ec0168055004e 0x9e00786c3001e 0x71a02ac1350911) (w 0x34f443340bb8272 0x38ba09cc85d1092 0x35540ed41c784a2 0xe0c0b7829d0c6a)) (q (w 0x162400782dd000a 0x8e621781db804e 0x269c4f182ef0749 0x202c1d583a90f0a) (w 0x1b4480b880d1006 0xaa6154800e85bb 0x8ac6b7892f05b9 0xc4412788a28623))))) (q (q (q (q (w 0x2034405878513c6 0x16742b582a90da2 0x16642c9800b08f6 0x8e428d8043085e) (w 0x844b7424f804e 0x162411c824f1132 0x146c02180270b3a 0x93e01582dc8473)) (q (w 0x5f41c1843b1b25 0x9745e043118536 0x1afc182431b8012 0x3c188831b049e) (w 0x2c23d859d0b12 0x10bc01385990b26 0x411c851b0086 0xe0c0be831a849f))) (q (q (w 0x9c2ce824f1092 0x22ba0bec239085e 0x314c65282ef0756 0x20343c282dd202e) (w 0x93e3688803134e 0x2b6c18784c50ed1 0x3f5462982ef0b5a 0x16742c48cfd0056)) (q (w 0x16642c9800b08f6 0x8e4344851b0086 0x269c40687850302 0x202c4f18d5b1006) (w 0x5f4013856b0da2 0x4240aa818285bb 0x60e1158191031e 0x202c4f18d5b049d)))) (q (q (q (w 0x1fc2127c22b0da2 0x1ccc4d3878305de 0x1d640c187e30e5a 0x182c2d68cab086e) (w 0xb6a0c1c22b15b6 0x329417786dd0756 0x1f343c289a71482 0x247a182c22b0fae)) (q (w 0xc140c143118d7e 0x93c30583110c16 0x60e344800b08f6 0x60c16e86bf1249) (w 0x16742b5800f02fa 0x10bc01385990b26 0x5f611c851b0086 0x18a4321821d0275))) (q (q (w 0x146c42e838302de 0x16742c4800f0a16 0x45c5e7413b804e 0x1d9419f8ebf1fb6) (w 0xf1c1778d4b18aa 0xeac3c28735134e 0x1b4448c880d1006 0x182c48241838452)) (q (w 0x246c44c813b0306 0x16742c4800f02fa 0x146c021842f004e 0x3c36182390d12) (w 0x35bc08a88a28277 0x20243f9864d01fa 0x5f630b842f0da2 0x2844708135013d))))))) (q (q (q (q (q (q (w 0x3c0be82311146 0x164c005859d0ad6 0x27e09d80270b32 0x27c09c824102f9) (w 0x9c2ce85890ad6 0x1afc138409f8276 0x3c04f86c28273 0x1f8c1678010813f)) (q (w 0x11ec4a187590ebe 0x164c005809f0d12 0x200c4d380010b32 0x16a429f85ad098a) (w 0x185c368880b13c6 0x46013856b0276 0x8c441986bf1135 0x167436888030022))) (q (q (w 0x3c013813b0c2e 0x226a008c00f0d86 0x16744a180291042 0x269c57d842f01fa) (w 0x203439a90111006 0x185c00886d10d7e 0x4e400780270276 0x3c28d80110482)) (q (w 0x20cc48240118276 0x1b0c014c6d11006 0x4409d8617001e 0xcfa008c0270b12) (w 0x31543b187651862 0x113462989190756 0x20343c28ca505de 0x278c1c78803134e)))) (q (q (q (w 0x250c04fc6d11016 0x202c4d389e30b5a 0x11ec2b586d11006 0x9c2cc85930016) (w 0x2bb43d841398002 0x277435f8519127a 0x2c2af8011026a 0x3c01385990b26)) (q (w 0x295c2bf8bb68277 0x3c2af813b10ae 0x9c2cc85930016 0x104209dc0090022) (w 0x162400281db0836 0x4e609c85ef004e 0x4e467c82ab1091 0x44013859d001e))) (q (q (w 0x26c6e441398012 0x974348417d81d6 0x16642c9800b02fa 0x24008800f004e) (w 0x114420d879282fb 0x215c07583e709e6 0x2c007813902fa 0x4401385990b26)) (q (w 0x9bc68d88208273 0x146449e83d302fb 0x60e2af813507e6 0x15ac0c18cf110ed) (w 0x9c2cc85930016 0x3c08c800f0022 0x149c67882c68307 0x2774008856b02de))))) (q (q (q (q (w 0x16642c9800b0306 0x28c20c1c00f004e 0x152c54441db8836 0x4ec11788470efa) (w 0x1e4a09dc1390306 0x215c1f384f303b6 0x16642c9800b0022 0x4ea117c00f004e)) (q (w 0x60c11788670c26 0x8c467c41398272 0x4ec4ee802a8277 0x162400781390142) (w 0x16642c9800b0b3a 0x3c3618011004e 0x278c04f85ac8143 0x11ec2b586d11016))) (q (q (w 0x33e42cc85930016 0x444a0890f004e 0x4e614e8cc0813f 0x17bc15481710d21) (w 0x1204fc011013e 0x1844f5845b01d6 0x4143d58cb5029e 0x16b429d84c30a32)) (q (w 0x1b4440589e30b52 0xf9c2c480a10ad6 0x9c2cc85930016 0x2edc0a1413b801e) (w 0x17ac049848f089e 0x106c4f5845708a2 0x11420a1c00907ce 0xbdc27986bf013a)))) (q (q (q (w 0xf9c09d85ef0286 0x164c005800f013e 0x2840c080270b32 0x2504487806e813b) (w 0x2840088cf90232 0x149a037c00f004e 0x1eac0a789eb02ea 0x16a429d8519020a)) (q (w 0x15ac368880b13c6 0xf9c05081810022 0x164c005809d00de 0x27e00780270b32) (w 0x46600786bf17d1 0x13cc35f81db17cd 0x1bc1f3809f0232 0x164c005800f013a))) (q (q (w 0x223a037c0270b32 0xcc52b8bb709ea 0x21ac41383e70abe 0x8d411f822b19f2) (w 0x16642c9800b0b3a 0x1bc361409d8012 0x9c00780a1013a 0xaac49d406f8022)) (q (w 0x9c2c4800f0022 0x50a04ec00900de 0x2c04e800507c6 0x1bc49d85990b26) (w 0x3c01385890022 0x13cc0ed8974800b 0x44037893b07ce 0x16642c9800b0b12)))))) (q (q (q (q (q (w 0x16002800f004e 0x16240378029001d 0x18344824011804e 0x9c2c4800f0022) (w 0x3c361800500de 0x38bc3e080f4800b 0x9e1a68011848e 0x38bc00884ef0015)) (q (w 0xa142eb4029869a 0x138c2cd8f7880df 0x91c0bd84ef019e 0x5bc215409d8012) (w 0xe141c18868813f 0x33e14e89ce8143 0x46608d82411585 0x2f3c50c827306bd))) (q (q (w 0x28041e38aaf0efa 0x46c265879f0d6a 0x5a40d2413b8482 0x2cc1d781b28287) (w 0x50a0b8c009015a 0x50e1c08095048a 0x31e462b80271089 0x21640a18894804f)) (q (w 0x90c1208231106e 0x260c2f88e8a8287 0x2f045d6852c82eb 0x21a20c1c8690142) (w 0x60a0d9c00904ba 0x221c43481b308ce 0x6ce4838a808307 0x6cc0a886bd179d)))) (q (q (q (w 0x1cbc4f18cab0f3e 0x904520877f0f06 0x2d2409f904c8367 0x4fe2ce8c810b3a) (w 0x2e8c2938b5b1afd 0x76e5388599044a 0xd94112867d0de5 0x6cc53883a703b6)) (q (w 0x26244a3813f114a 0x221c29f85491266 0x15142a5818312ae 0x26b452b8854827f) (w 0x242e58727057a 0x60c0bf813e8307 0x221c2a289570a76 0x914469413f8a96))) (q (q (w 0x76e434813502d2 0x41b41128c3904c5 0x4d40b481e11bba 0x94438941e190d2) (w 0x1fbc5b98845012a 0x25ec7ae865517fa 0x8ae4c688690d7e 0x102423a87890665)) (q (w 0xf1c19a86b51a96 0x1f443c28a750fe6 0x8be1d487d70f9e 0x1ad42b58ee70a65) (w 0x8d622185ad140e 0x26244c18175045d 0x2e8a0bac9571266 0x1bbc2c9837b044a))))) (q (q (q (q (w 0x1ad42508175053a 0x8d43eb8785078e 0x6cc1d383ab0752 0x263426c89331312) (w 0x255c4a3822b0482 0x1afc0bc897a82eb 0x1df20bcc6f10ce2 0xe9c1e086bf1332)) (q (w 0x9044c684d902f2 0x22942ce89470456 0x149a0bac95702ea 0xce6db80331746) (w 0x221c09f86fd02ea 0x152c2a4853f12ae 0x4fe2d1853b0a8a 0x13640d9822f0b59))) (q (q (w 0x1c5c63841758bf6 0xeac1d486b5140e 0x13640ba81b30aea 0x14fc2a485690bf6) (w 0x151448989510fa6 0x22541c28cfe82eb 0x25540a1893702ea 0x4fc35d84c10a8a)) (q (w 0x14840498a148287 0xe1436c82e10716 0xc02080c101072a 0x99c164829906e2) (w 0x1c9c1c58da90126 0x1ae436c82e1129a 0x255401183850202 0x15143e98175872a)))) (q (q (q (w 0x50e0a1813f0d76 0x5e637a838d07fd 0x9b209fc13f0286 0x1a7415680470212) (w 0x1cbc3f98af50322 0x1dfc3c08a1914ea 0x1db461a89e70efa 0x1e430a833909b2)) (q (w 0x404455240478482 0x13142ba8735131e 0x90407f8a010fae 0x3fe0d983a90756) (w 0x3fc19882691451 0x50e12089331312 0x2292115c269056d 0x604153814319fe))) (q (q (w 0x2a640cf4143928e 0xf041d3816f0916 0x7840ed422f8462 0x2114128822f114a) (w 0x20cc3be874f102e 0x21a409a86bf12f6 0x221c01989470286 0x376c54e403392ae)) (q (w 0x8ac07f414384de 0x24dc44a860300f2 0x1aec3e989511226 0x8ae37a8c7e83b7) (w 0x11c2c281ef19ee 0x15144a88913126e 0x76c29f86bb0302 0x152c2a4853f0066))))))))) (q (q (q (q (q (q (q (q (w 0x76e29d813f0a8a 0x8d624a88831d9d 0x8e61bd867f0549 0x11445138de90a42) (w 0x2c2798235197a 0x1c9c2bf8ed70b26 0x23845e485850dea 0x2d1c004842f0046)) (q (w 0x1aec2a281810982 0xcc0ed82410a76 0x15142a585490a7e 0x15a20edc53b027e) (w 0x14fc01981db0d76 0x14ec2a2854b0a92 0xe1c13c4033827e 0xea409d413f82de))) (q (q (w 0x8aa08cc1190756 0x121c17f413b8b3a 0x13dc0db41db8df6 0x76e53581db0016) (w 0xa82115c6bb1296 0x1bdc2c485b91b1a 0x8ac35d894b047f 0x93e019853b0457)) (q (w 0x330a134cb390c65 0xa941318ea1041e 0x2d468b82051a5e 0x140404e82470016) (w 0x9a412f409d8012 0x5ec836809c841f 0x116a04ec6370046 0x1404399802b1626)))) (q (q (q (w 0x20ec3b9809d0c6e 0x2c941b083d31276 0x9bc2fb81431c12 0x2ca40118969102a) (w 0x2764b7817910ba 0xb9c1d780cd03a1 0x2412383b3072e 0x97e19482cc83a3)) (q (w 0x217404e89b91029 0x38a204ec033049e 0x9bc2fb82e51636 0x1ae404889671276) (w 0x25a409f82511076 0x26c20e40918046 0x2440b783810c7e 0x2461278033013a))) (q (q (w 0x2a04ec53b03b5 0x8fa09fc4ed09f2 0x246048853b013a 0x21f204ec1db047d) (w 0x165c40841db8a9e 0x8ac04e81da847f 0x24604880330a76 0x3a2a0edc8331d15)) (q (w 0x3b2115c98d11c2 0x2b458680ed81b2 0x125c58781b90d3a 0x35ac5cb84c31f96) (w 0x4144422818504aa 0x19545fe877d0fde 0x146435f897b1eba 0x37fc0888211131a))))) (q (q (q (q (w 0x255c01689470b12 0x21a401989710a76 0x11e40e0424f8122 0xb8c1a3841300a6) (w 0x2b413a42698012 0x70412a84b70ef6 0x3dc05a800a84db 0x70412a8b9704da)) (q (w 0x251c284884484db 0x1be416f800a84e7 0x33fa13cc2490402 0x9a2150c091054e) (w 0x251c5758845172e 0x263412488690236 0x9a62c482bb04f2 0x31dc1fb8a85093d))) (q (q (w 0x2cac2eb42a98016 0xaa40e882810cd2 0x1dcc57d8a2b103e 0x3a5c00580b51342) (w 0x2bac42283bb172e 0x1a644bd811b04d2 0x2634124872b128e 0x21a42c482bb04f2)) (q (w 0x25c4127853b0542 0x9ca0e8c0330122 0x162443484911682 0x9ce375898c84d3) (w 0xf1c0c580710321 0x1c443be872d0782 0x24cc4c4894700e3 0x1ba13cc8690236)))) (q (q (q (w 0x25ec32983cf07e2 0x211413a89b90fc2 0x9e423b8d291d42 0xe4134898d04e6) (w 0x93c2c481d1114a 0xcc4b8853b10d2 0xcc4b88e410122 0x4444ab406f8122)) (q (w 0x1bc2c488870a9e 0x746048803312e2 0x25ea127ce8b12ad 0x153c4ab86bf0cee) (w 0x21a408981d1131a 0x1be048806f110e 0x29c20e8c2570bc9 0x13f427b800b16be))) (q (q (w 0x1ba0dbc1b710a6 0xcc04889711c82 0x1be77e81908067 0x2460fe903f01dd) (w 0x3be33184fb1f11 0x9a63a9879516c5 0x25ec32a8a470bf1 0x2a139c1130d7e)) (q (w 0x2c9a13ac55f0aae 0x251c4228ffb09b6 0xa86664885484f3 0x1c9c15e855f0015) (w 0x139a0c1c0090306 0x24c1f78471082a 0x2d144a342a98c3e 0x25c44c682410066)))))) (q (q (q (q (q (w 0xab65458c248557 0x9ce4c6827310d1 0x44c1398ab512ad 0x82a139c8690066) (w 0x315c2d481d70ad6 0x2ab440e84df13c6 0x1bf44bd86550dc2 0x263412080330d7e)) (q (w 0x5720ebc00912e2 0x763e6801d13ae 0x211426184130ea9 0x18400e8da50b5e) (w 0x1c043668191007a 0x146c0f7817b0b3a 0x2408d89330066 0x16bc6218118803b))) (q (q (w 0x1f5a01ec24118b6 0x74452803d1bee 0x9cc44381d712ae 0x2624019898d0556) (w 0x25c443482411266 0x44c0198a48803b 0x255a01ec869110e 0x5c46644119956e)) (q (w 0x1fc045800b18ee 0xd3473c82470022 0x229420982e280ff 0x16bc0fd856b0986) (w 0x1f340308a410b52 0x1c440c581910efa 0xcc120908704f2 0x130c03f408b8012)))) (q (q (q (w 0xcc61b85af108a 0x9040198a8b0b3a 0x1e7c0fd890c80ff 0x41a4387838f0366) (w 0x57612090870b52 0xeac0d78aa5031d 0x269c52083c7194e 0x5743eb87cd0f0a)) (q (w 0x45c084807f114a 0xcc843808b020a 0x25c412089331312 0x25c408c89470d12) (w 0xf6434801d007a 0x3a203fc56b19e1 0x53c03085251b92 0x90455d8e1f0322))) (q (q (w 0x2afc4ab408b8226 0x3ac08980330116 0x2e8c50182628117 0x22c44382a90afe) (w 0x7401e81190012 0x8ac00ec97110d2 0xf64b888690232 0x25ec1378a4f20f1)) (q (w 0x21a401988870d7e 0x421c0c8408b803a 0xcc4a3807901d3 0x25c443481830482) (w 0x6be045803d003a 0x1c2c0d9cca51381 0x317c3eb81550f0a 0x229484381d782ba))))) (q (q (q (q (w 0x2624019894719fe 0xa9c0c182411266 0x22c0d781170212 0xf400e897110d2) (w 0x764b888690232 0x2a01ec113030d 0x19b2045c9bb20ea 0xf3c10385d713b2)) (q (w 0x60e00482e68233 0x289a0c3c0090735 0x2469541af8012 0xe004800283f7) (w 0x1d52103c00914dd 0x240b9420b8012 0x9ce004872882e7 0xad213cc0090689))) (q (q (w 0x2423642a98012 0xad600487b68557 0x174215bc00905ad 0x2434a42bd8012) (w 0x976004825c858f 0xd0a009c0090025 0x2416242cd8012 0x26004803e858b)) (q (w 0x1d743a28ff714a1 0x2b941e0832f0726 0x1ce43be81cb039e 0x171455c8711146a) (w 0x17c4c689890066 0xfe44388690226 0x44c01f876f12f5 0x26344348033110e)))) (q (q (q (w 0xb3e5608956807f 0x1a7458681d501d9 0x125c7f082bb1c42 0x614108800b0986) (w 0x35ac2c48dff04ca 0x1fcc828884504aa 0x1b8440f881b0f0a 0x1afc4bd8f5d0caa)) (q (w 0x263401f82cf0ab6 0x251c434801d0066 0x742c48110807f 0xfc4348033059e) (w 0x742ad81b6807f 0x53c01e40ed859e 0x74443805f1762 0x21a44a3803f00f2))) (q (q (w 0x238474582ce807b 0xfc4348033131a 0x21a4019803d01da 0xfe20d8a24807b) (w 0xb3a076c34b01e1 0x21a400e803d005a 0x4ac041401d8066 0x3c631e801c807b)) (q (w 0x72088c3830c9d 0xa042eb41858c62 0x166415741b785fa 0x9962628d7c83ab) (w 0xcc3a8856b1591 0x25c4443823b003a 0xa04720801c8503 0x14ac0fe89fc8503))))))) (q (q (q (q (q (q (w 0x20a0fec1690362 0x6860d281a1024e 0x7414083b90795 0x22941188316834b) (w 0x263426c80f1034a 0x3c64a389710066 0x5c443986830121 0x16741d982cd0052)) (q (w 0x136c1218a8c8053 0x7f40418029108a 0xcc12281690b3a 0xa600e89470502) (w 0x24611884db1519 0x38bc43984b710a9 0x25412880530166 0xd9c1a48091108a))) (q (q (w 0xa4452816f0706 0x744a382810066 0x2a243be81b28053 0x94446940538462) (w 0x2734082884502de 0x251c07880291492 0x25c4140801d0066 0x7423382808053)) (q (w 0x22941188b328123 0x26340488339141e 0x7401489710066 0x5c6507801c81e3) (w 0xf1c4228329038d 0x25ec419877d102e 0x2b3c83341a58c72 0xcc0d28097108a)))) (q (q (q (w 0x696118801d0502 0x6ce0ea82c110a9 0x5c445281a502de 0xa421780f10122) (w 0x1c42014c01d12e2 0x39040144091820a 0x3c60c28029803a 0x5ca0b8c18103c1)) (q (w 0x3074422856b020e 0x5a40b88957139a 0xa4140801d0066 0x5a64b8898d09b2) (w 0x229411884d9062d 0x251c019898d02d2 0x220b4c0f112e2 0x21142ce81718772))) (q (q (w 0xa0400e8033139a 0x5a40788971128e 0x1d3c128822e82d3 0x273441988450efa) (w 0xcc09a86bf12f6 0x25c44a38281003a 0x5ce0788169114a 0x14c21887cd010d)) (q (w 0x8c44a389891266 0x25c4019817312ae 0x39040b488a501e2 0x40a400e4053803a) (w 0x301a00ec02900a6 0xa61ec8517143a 0xab2029c6b90039 0x3c600e86d70066))))) (q (q (q (q (w 0x3c402983070ff1 0x2b0449b40f1803a 0x7442b80330d76 0x2ca46d340f181e2) (w 0x1aec00e41699296 0x259c594802882e7 0x1ae460589691296 0x2acc28b40298046)) (q (w 0x1ae408d897907b2 0x5cc014886712aa 0xa6078801d0066 0x740148c0b1275) (w 0x1564005402981e2 0x162437b873c81e3 0x8740828b0282e7 0x5bc06a87130346))) (q (q (w 0x13640b180830702 0x31cc39d80aa81ab 0xf7c44281df19a2 0x87412881051146) (w 0x5bc38981a313aa 0x1f341328c371086 0xf642fa8d110f22 0x26044c2895512f2)) (q (w 0x401186bb01aa 0x58c04186b90302 0xd5417940ab8702 0x2ac4b4896f12ce) (w 0x7435c80230066 0x7401181730052 0x21dc0828b568157 0x1aec49b8dc506b6)))) (q (q (q (w 0x2bec3f98b73106a 0x177c40f881b1276 0x24f42f88aed0dc2 0x20c055893f128a) (w 0x8c01986b90702 0x2ae014801d02c6 0x1ae41a882e10db1 0xa4011816f070e)) (q (w 0x3962014c0ab003a 0x2ae1e980998132 0x253a06ac851137d 0x8c55b86bb02ea) (w 0x58c56082f282c7 0x99c12f41639336 0x1fcc26185cf1a02 0x206440d845b0fb6))) (q (q (w 0x261c04986e107a6 0x217c3f385f10caa 0x40435c8d291d42 0x8c0b18861070a) (w 0x740148033072a 0x58c36b896e82c7 0x58e00e80291336 0x1bdc45881d90145)) (q (w 0x253204ec34f013a 0x1aec2c288e10f16 0x25ba051c6b90a36 0x259a0b9c02d03a6) (w 0x28c0b988e1013a 0xb404e41738d72 0x28c35c817312de 0x2743ba8866813b)))))) (q (q (q (q (q (w 0x27600e802902c6 0x2e3a051c1010ea1 0x2141918105043a 0x2942080c0a3070e) (w 0x9bc1c38085020a 0x14c08089790146 0x740198029013a 0x14e55b894e8053)) (q (w 0x57204ecab7126d 0x1c440c587cd02a2 0x75a051c241210e 0x28c84381170212) (w 0x25441208913112a 0x1ae404e878b0276 0xa435d851b02f2 0x248204ec033003a))) (q (q (w 0x5a2051c6f50046 0x252c4b3893b1566 0x27435c86bb0146 0x27600e80290066) (w 0x27435d8aa910b1 0x3b5a04ec01d0066 0x28e31b86f50b3a 0x19ec29083a70471)) (q (w 0x8d43be84511482 0x13cc3c5894d1066 0x15fc76b85930016 0x8c28d8241070a) (w 0x1bd436c86b90d76 0xa404e87270c6e 0x18dc81c4101803a 0x2c0308db88277)))) (q (q (q (w 0x50c2c9819107a6 0x2bfc1c28ed70e5a 0x20544a5802b0236 0x8c019810112d2) (w 0x18dc37a86d90d76 0x27409d80a30e4e 0xdea015c01d0052 0x19fc68b82a50556)) (q (w 0x19ec27983a71046 0x1df400583c120ce 0x15fc76b88330b26 0x217442f82310142) (w 0x28c09d802b1092 0x1bd435c86d90e4e 0x74011809d0c6e 0xe1c724402b8052))) (q (q (w 0x74014802b013e 0xdbc00a8218803b 0xa60178396802b 0x127a015cf0f03d5) (w 0x2292017c0bd0cd2 0xce2b5857318fe 0x101c232901b16a5 0xa1c169409d881e)) (q (w 0x29041e3830f066a 0x54c3c28afb134e 0x2743eb87cd02ae 0x11c019840f0b5a) (w 0x25944c489330a7e 0x26346d584d9003a 0x26344a38b450482 0x21a42d186fd0482))))) (q (q (q (q (w 0xce0198964808f 0x1f9c13084f51535 0x105c650824710aa 0xa5204ece791662) (w 0x19541208a8f0efa 0x271c2568b0a813f 0x1954120809f0996 0x1f5c0208f44813f)) (q (w 0x10612085ad138e 0x406c020869315a5 0x9045a9832708ca 0x1f5c03d8f448143) (w 0x28426584430082 0x42404e88a5013e 0x24cc5a98105022e 0x238421789831312))) (q (q (w 0x1afc4bd8655064e 0x21141208ab712ae 0x263400e89650682 0x3284108809c8083) (w 0x21140208157114a 0x152c44380330682 0x168c37e853b0a92 0x25944348ab712ae)) (q (w 0x260c023898d003a 0x22945988bee8067 0xf1c4438f530652 0x21143c2862713c6) (w 0x130c26f881f103a 0x19540198aad0dc2 0x255c02386bf12f6 0x744b2898d156e)))) (q (q (q (w 0x287a019c8690482 0xce0198041803a 0x2112023c0411305 0x2634194833d04da) (w 0x25ec470865515a6 0x221c5988e790d7e 0x215203dcb530226 0x82c3408f111536)) (q (w 0x9b41a3866b0006 0x4fc35f897b11c2 0x156c5988e79108a 0x2634434805f047a) (w 0x1ec01989710b22 0xcc4b88869131a 0xa741dd85e68007 0x12fc7a2881e80f7))) (q (q (w 0x2762a8879f0dc2 0x2a3c634877d1cc1 0x195404e84d307ae 0x42435f897b1eba) (w 0xcc2bb857900e2 0x262401c8ff90a16 0x251c00188a51266 0x744b28869131a)) (q (w 0x2b4c7ef8cf280e3 0x1c1435f897b0caa 0x2d4c20781170212 0xc452803900e2) (w 0x26344b289891266 0x251c4c1801d10d2 0x25ec47082ea8007 0x55c45283b90d7e)))))))) (q (q (q (q (w 0x26344b28003029e 0xe4c1801d10d2 0xc4c1f3802b1149 0x320c27f80991af6) (w 0xf8c4228c570e5a 0x238432a87e10e22 0x1afc484897b020a 0x26344b289830006)) (q (w 0xcc4b8801d10d2 0x2af44b240038082 0xee410a402b803a 0x2c3c5cb4041829e) (w 0x251c57585bb108a 0x164429d811b131a 0x2b042a788870492 0x25c4001895710d2))) (q (q (w 0x11dc42240718066 0x14ec08d8b53047a 0x2b042a788870b22 0x53c303409992e2) (w 0x21541f8802e813b 0x307c22e81830fce 0x82a04fc61d1186 0xec43f088450826)) (q (w 0x27c4bd88e10caa 0x6c40da8195013a 0x2640a780410766 0x26342c8824900e2) (w 0x221c29d803312e2 0x255c4348ac10a9e 0xe46e940338006 0xc4ab8033114a)))) (q (q (w 0xe434801d12ca 0x2d4a019c7a30e59 0x1060ab8113043e 0x1c6023817f0005) (w 0x904089854b01d1 0x1741dc8a948133 0x3e44bd800319a6 0x11c4b289890482)) (q (w 0x744b8894700e2 0x3fa02ec93310d2 0x1c5456d84d10662 0x22940ab857304f6) (w 0x25c4120807100ba 0x251c4b289891266 0x2ec869003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,548888),(1,1117024659184746549),(2,1761401),(4,596754201329020811092887216181),(5,14631420108),(6,299615644834634912390357180441),(7,1736825),(8,596752993067360545410701729928),(9,57733181584610906826932264),(10,4665503911648129385541190712172585),(11,426017),(14,14429388853),(16,299615645572504675338739245081),(17,2040039),(18,1085494519159070926),(19,5030634334698423294705001426124816),(20,544745607183956956596254318645),(21,74957828273393073641431060),(22,123709488275657),(23,69219120677191388044304541),(24,1585320400517308441),(25,18858024996),(26,70126110207819738898407560),(28,1116979579208007713),(30,7859002108066067292200),(31,8560329705424642711685),(32,391842306719981593),(33,876630),(34,18777495625969806758875034782032666644),(35,136354877866037),(36,125732122491488924701327367),(37,124824173590529663033212935),(40,16107864185),(41,8486457093108999299097),(42,66498779315121293119135889),(43,594281042772655960527213838468),(44,118210251923508),(46,9150593976837832900661),(47,1116978479696379937),(53,7527127353424409206929),(55,3136185200904738340872),(56,1116976278525091880),(61,130857387728936),(62,7674561691126296838279),(63,122602056319005),(65,689131016530862120),(66,968384433152532628),(67,8215247431306696700396243467370527),(69,1013428127350202518),(71,84121834528808),(72,27985616949),(73,110510113595432),(74,84122371432488),(76,436878302859436040),(77,110511187370024),(83,30528771529002511677661189),(85,8560302670628040253480),(92,66497856775239681491230772),(93,959350843269857414),(95,66800826099900788803485832),(99,14610298719827592052777),(103,1040432679663878184),(104,4868293341434057538506059779473449),(105,36574175484938082608234527),(106,486442089626968089),(112,175927296401417),(113,8560081975006121230376),(115,428375616455404435738861903924),(117,132506789158952),(118,72845455256518530608234632),(119,72846230231471797868667025),(120,1013431426824708302),(121,7674638256168252833927),(125,12986944724889437282336),(126,109959283499049),(131,707149264204210309),(136,127003861893160),(138,299613529620278963557804277791),(140,4868345343077026880183656298618920),(143,596754806935844924858555269256),(146,262472607915901564626158215193),(148,84122639949876),(150,86321663205428),(151,25300836381),(153,86321931657268),(155,84122639835188),(156,1085495069048881192),(158,86321663090740),(159,123709689569425),(160,8523427204029648142376),(162,8892235975917911089297),(163,63140601692129605245771591876732272656),(164,8523364120095532040232),(165,954848892909838389),(166,348489191426502556861730810135410265104580),(175,455610297356558275535551504424),(178,132506655137982),(182,9150553418602596302968),(184,72845971702308797500497973),(187,46525434286499451063672061040317947929),(190,468429891147571241),(191,16175128616),(193,12483674284),(195,103915527053364),(198,41210956499567300452541177266143633449),(208,55616491367525793296457768),(212,82473305399323),(215,1564844),(217,9150553446640075604040),(219,70126147029240944752918568),(220,999920078253432979),(224,1080944184649654312),(232,8301863579623441440808),(234,9150553448289343045704),(237,15385701567287395786793),(238,42540184500305487750577539494706733216),(241,21924844104272154409085332278013065510383644622889),(243,123710025072726),(244,87421308928086),(251,9150287705672745099349),(252,11141374102),(253,77380144857964063808020625),(256,1085491220020060320),(257,16710983764),(258,7564070381167729320071),(259,783720903834050612),(260,552174456161016907438387986568),(261,8191129075284660371601),(262,4237642502142462221483859180451749910788030508),(263,22541666254865),(265,1441214007326539793),(267,87421711712403),(269,7932816108158431928453),(274,981901830580838533),(275,68916667879307815548166169),(277,9150666041576548376617),(287,5192893615759762659583713134059540),(295,136347495727188),(302,1085494514057388072),(304,72544293924448578298871861),(305,9798992004),(308,8620613410829963137028705791320072),(309,10920940921525658525704),(312,8412152194057900466201),(313,17181687980),(314,121510330744989),(315,10773132750418941878276),(316,132503634845841),(318,95118829191208),(319,95118829854760),(321,90718635196456),(322,125905155432488),(325,774709854475821097),(326,7231862353554964619397),(327,1026911433608568873),(328,9187505487084370067540),(331,544992736026370065),(332,11745419304),(333,11208286248),(334,15503515688),(335,127004801294376),(336,41210956469850390951790913407226577016),(338,1035923583015108649),(339,1116994422614433833),(340,109411675840564),(346,8560329699926614810756),(347,132506252402860),(348,55531042054173),(350,596749968981847515467665702964),(351,27918737440),(353,6789194543930004275240),(354,8560140531697016143912),(355,118209043963956),(356,8560118003803140194344),(357,8560118009300832550952),(360,132506654941224),(361,3910993502291873857566),(365,33853944789819433645621292),(367,77380144799411770892738717),(378,84122774044758),(381,3726571094802407170056),(382,8744801627218558124072),(388,9445813953359682707601),(390,49183545467200383874201322732220628996),(393,9150598491986426708088),(394,1040455223410811030),(396,1013427027905683604),(399,328070753968841845563209134415500180258869),(402,3394583744670089814038),(406,1085491218946179231),(416,62128917299217),(419,97318390079528),(420,132503030833192),(422,132503030603816),(425,1013427027301343385),(427,2287634982310930284564),(430,1013431426018943109),(435,12349440150),(436,846777896022474804),(437,140752388038823),(446,12415565864),(447,12416393268),(448,136901614051368),(449,12416393256),(450,16711622696),(453,131955824976004),(454,136905372803112),(455,1585320401255530527),(456,544997682217951249),(458,136904835670056),(459,66497266479428222669914165),(460,7895918115861831000198),(462,9445818459157528158248),(464,12684853301),(465,175926021447709),(473,8191196629828961018006),(474,127005338362006),(486,262470492369558262365773406226),(487,128108474212392),(490,328070753644325778967646152742699225096232),(493,132506789404712),(495,3726679198787596525600),(496,17181712543),(497,128108608430120),(501,905310946813222952),(506,9150666052579048063017),(508,1031444175731146949),(509,1026937276964864197),(510,136353804320784),(512,1026937276696404100),(521,62870525909568882736169000),(524,8855473107004367823005),(529,1040448625401127065),(531,15436791929),(532,963883583378350214),(534,1035945575865442438),(536,229254684647477),(540,8301958157964865118341),(544,7416419867934143488136),(546,4464440851152578486292),(547,72846082630497610763542661),(549,8560194564996805632040),(550,435579043897361968613270922093486078681105),(558,127558852665545),(562,15053020595190753755202),(564,15033172055),(569,881501563393400291938766487556),(571,8302034753246343700625),(574,1013420427614298152),(582,47192624274229454968167250124930809887),(584,1085491219684466845),(588,126034206458020482819670088),(596,1121528813467148328),(597,106389641527147772424486943),(602,70126184003809830262341765),(604,1035946125218341011),(614,3984965149813551734813),(615,1585320400853270553),(619,3726679202635886886929),(624,123159664599136),(628,62569327638966539927036037),(642,39881383678052764526946196796031959173),(643,13577312604388730675217),(648,1012719580152844824450391343129),(654,454914143456403476),(660,125358687854692),(664,1932095923363209242),(666,995397782834741403),(668,136353804419100),(670,3579078225700204052500),(675,1445708812404367385),(688,131955757621360),(689,77380144799410671112626321),(690,123160135065756),(701,123709488226505),(702,11400596804790515269673),(704,9445746392217574178972),(707,67103020796429785594249361),(711,1153045213960806560),(714,8855324468973130686596),(719,7637807818416556523665),(720,1950111969126514713),(722,2039860),(723,5030569956677818536771427964485684),(745,72846340749784110129520680),(749,508962289740324937),(752,1013411081899679880),(753,1153045213423575185),(764,208914457829405),(767,122113314174698170049880081),(783,959379983817744517),(784,9445818456959310045329),(786,10268893316),(792,127008022667304),(793,175924612112401),(797,959367886438342792),(800,6936804518167793008680),(802,72846340749789057327202344),(804,175929444253737),(806,13577884612119143186529),(811,279807093602250689957939453977),(812,132506789068977),(813,3473500),(815,454914142919532576),(823,1085495068847775951),(825,127008962560040),(826,279808000370424893023302664236),(827,62129185398804),(834,101165137190952),(835,117658012811350),(837,932349587209052310),(843,614066320079854074670892482680),(844,4169419070954866647065),(847,1153039158122651673),(848,206716306792489),(851,636374026791797746632246788232),(852,118206560108584),(853,15034138720),(855,66196547657539709675143308),(858,279806488733480985624857493553),(864,1876020),(865,1744948),(866,121501739556889),(873,4169202873980544032788),(895,1751936540138848260),(898,1787965337157812228),(899,136903559774294),(900,1751958533056086060),(902,194070580731945),(904,27984830484),(908,1117019159009239113),(909,30528956005479586696863775),(911,229254349103172),(912,15089778950056423038980),(913,7140200494150643912596644860076063),(914,3481873),(919,3449113),(921,3514649),(922,3547417),(923,1013427027905290373),(924,3514653),(925,3547421),(928,16710795288),(930,3252517),(931,1080990369506910361),(934,68010194853064910488985750),(937,3481897),(940,14352044320389790793794),(941,1085491218744598681),(942,1783483730447679532),(943,14942340130748496445506),(945,1842030525603495980),(949,4169450596150110560281),(956,8560302672830822645896),(962,3547457),(963,154488162132009),(966,6789122479188067098737),(970,3481929),(971,3514697),(972,229254684647444),(973,1860038329325281306),(974,111225344864155832655675433),(976,3318097),(978,1085491220154384585),(979,175929443983377),(982,277323052425788736680382013444),(985,59379332587549),(991,9187559536326473941149),(993,8707908163811694452869),(994,175924612145169),(995,132506252402878),(1001,116556286443604),(1005,3449189),(1006,3726625148993387438109),(1007,229253879078937),(1008,62129654931473),(1014,88556251396616849887117316),(1016,1711567977034055724),(1017,3481969),(1024,508962288129253393),(1035,175928370339857),(1040,169331569106985),(1048,7859249834636969386117),(1049,229254952820777),(1056,132506655137951),(1061,186923486978068),(1066,1117012568181407864),(1073,1585320401457192977),(1078,14942245541958624911366),(1080,136898862153744),(1112,1153045214095024288),(1114,382835108606115869),(1119,1657386792057905169),(1124,1080987620459790493),(1128,1116976830361927800),(1132,208912914194509),(1136,62129185398825),(1144,4169419070954866417681),(1149,72543961856031450712424521),(1150,8265105231896140750873),(1151,693321382779867144933582512148),(1162,99135643833552435346219033),(1166,279245718563225617),(1173,1026930674324349033),(1176,1080990369707925609),(1185,3113067),(1206,1585320400316006417),(1221,122113314174700370012741664),(1230,28412966809682178847457288),(1231,12618009843414641926169),(1234,3383639),(1235,3416445),(1239,131401304367238),(1243,56825417196149820548546612),(1244,508962288934756377),(1246,46525129998359798907724407845826060313),(1249,187470893678624),(1250,262472003637517751443241058334),(1254,436899746289098769),(1255,101166211129494),(1257,13577312605488510992431),(1258,12349333654),(1259,3416405),(1265,3514721),(1266,2892097),(1267,4169401061504159391776),(1268,77380144799411771899355281),(1270,3449173),(1272,23689863188),(1276,1153058409979388088),(1277,62129185562641),(1279,9445818456959310438560),(1285,126458064986196),(1292,3416373),(1295,136353804124263),(1300,29140279656480),(1301,3514709),(1306,62128581353504),(1308,1085494518890438832),(1310,10478187500625012621324),(1313,72846340961476933524832328),(1316,6174449684),(1317,53329870954521),(1320,50581091942420),(1324,21542379540),(1326,6174449700),(1329,113260906021007),(1330,508966137695117344),(1331,6510067741),(1334,7895909108658213396501),(1338,3449161),(1339,9445818456958840709280),(1341,15532626928410053623816),(1342,6510329885),(1345,3449129),(1348,3416156),(1353,2793564),(1355,55531511914569),(1360,238708374114566152),(1363,136899399024664),(1365,436878302590959624),(1371,53332018634777),(1372,28723027988),(1373,18858024980),(1374,3209972177199979241492),(1376,50583239565337),(1378,12987016787981905764384),(1379,633898146676441616215547707565),(1380,53332622934048),(1381,9150598491985956544632),(1382,9445818464106941382829),(1384,2629740),(1389,53332622925856),(1390,17181663391),(1391,508962289404420128),(1394,175925081907225),(1396,382823562458857484),(1399,10330613552982870114321),(1400,846777894210412596),(1401,186923486978116),(1403,10671562804),(1405,3547445),(1412,21542830172),(1414,12685008949),(1416,299613528734803709077787713540),(1418,1531279404348022804),(1419,3726481016211514793992),(1425,279245718563242001),(1432,117108659953811),(1435,130856582103199),(1437,5704687645),(1440,8892344075504718160017),(1443,136903425556564),(1444,15973728415),(1445,515045321926098099812703469702),(1447,62870636653085369849487502),(1449,238708374114582548),(1454,508962289404780617),(1455,132506655138011),(1456,62870046267194771252543621),(1458,3579051200252001648669),(1459,50583239565341),(1461,53332622876703),(1462,53332488675359),(1463,53332153114655),(1466,15503908999),(1467,4169419070954866450457),(1468,25502294117),(1471,59380608049220),(1473,113260906135695),(1475,1080985420899664029),(1476,117111142457365),(1477,186922681212948),(1478,186922681212953),(1481,2150128559605231334346751075393563),(1482,227806659411078104409348145160),(1489,1117010915222388856),(1492,9150598493086474805368),(1496,15101255830),(1497,229251731398681),(1513,3481957),(1527,5030552625516973389041000359534712),(1532,21542871141),(1534,27985322085),(1540,4169419074802418974737),(1543,17181687871),(1546,1121528813467541688),(1550,53332622876752),(1555,62129185300512),(1557,102762421323924269040902169),(1558,99136086640987943144554504),(1559,27808430103891370167140360),(1560,123314603042287727034376258),(1562,175929444081696),(1566,8892362091551220351172),(1567,1117018059497611305),(1569,12986944727088862855199),(1575,14899470447),(1580,62871559003799854209179781),(1582,983009019136208714960300400665),(1583,10330505466592283009046),(1587,1585320400853270560),(1588,257515709381282286892631638024),(1589,229255758520412),(1593,486445941139406916),(1594,72241878047169870420320452),(1596,9150670547930928717944),(1597,74960817064825511073480744),(1602,2271892346101135253292025345753104),(1604,140753663484126),(1611,8892344075504718184593),(1614,8560329699376321839238),(1618,175925820129311),(1630,72845898136035275568423069),(1632,1085495069048881318),(1634,1441178272192004127),(1635,140753663410383),(1637,12751912999),(1640,3539036),(1641,132506655170758),(1642,544992736294903849),(1646,1819512527466668073),(1650,50581494562847),(1653,176477790969924),(1654,414377899526176800),(1663,14429913247),(1666,1585320401457291296),(1667,77380144799410671112659097),(1669,14610298739071461736514),(1684,122060220735623),(1687,72845455265533977341075596),(1691,4169419077553211645984),(1693,136354877866071),(1695,16644882519),(1696,175924880547857),(1700,106389051208803469509255191),(1701,1783483730783207455),(1704,12544240884268098854917),(1719,4464621025928227135520),(1721,3579091735397427052573),(1738,1585320400987488287),(1745,77380144848956865694474416),(1750,9445818456959444656288),(1763,206716307120201),(1775,8080529675635695755414),(1776,414377899526103069),(1781,117657945710616),(1783,1441185968370737169),(1785,1153045213624918161),(1789,119687567288493311217205314),(1796,3726625148993387438100),(1800,544997683828957251),(1801,887310291930628229),(1803,8302034745000006516893),(1806,8892362091551219982469),(1811,136904768757944),(1815,72845344589573134576918664),(1816,175928370511901),(1817,7416311777694326096007),(1824,15101255833),(1828,136905372541112),(1829,8892375602350102446216),(1832,127008022921351),(1841,9445818456959444263057),(1852,120410818732189),(1853,10330568534579856269337),(1854,12349259839),(1857,963883583378350223),(1858,9150292209824074612856),(1859,117662039179350),(1861,136353737015396),(1862,136904633532516),(1868,16711950495),(1870,99135754568063921825587268),(1871,193520556818461),(1872,14899929235),(1873,99135754523020228232028167),(1876,1585320401457291295),(1877,990909029500002437),(1905,1121528814003601508),(1906,127008492609695),(1907,140752388079727),(1908,72846377778403339872559238),(1914,10330568523584068886553),(1919,13577880060690558427153),(1922,15089819494548301324294),(1926,1013411081899679892),(1932,9150287705672744869909),(1937,2150175607069896720337864199553028),(1939,594281345004011761899538546821),(1943,131956831289431),(1944,53332622876704),(1946,391859900382437401),(1953,59243748473242993550229637),(1956,1117016417612955768),(1959,77380144830927622167199917),(1961,1585320401323089951),(1965,126454038454296),(1966,9150666049822886010953),(1968,9150490368207477612664),(1971,36573585040478146920652820),(1976,41210530509533317509903960959219826808),(1979,126454306889756),(1981,101166613782678),(1987,8855473105351409393817),(1990,169328347815977),(1993,74959046177398833338679416),(1994,8302034753246343667857),(1995,74959267587870612826202232),(1997,9445849990952928608343),(2004,8486204891529061244949),(2012,1035953272043544681),(2018,4464440851152645595156),(2027,10330568516987066195975),(2032,8191345273908451582099),(2045,9150485859658302169097),(2048,693321382779867170222953979929),(2052,8560226109437798195345),(2061,15089733919008555704326),(2063,959378884239335556),(2064,1044949476249731207),(2068,127008023060633),(2086,14429765791),(2089,25300475924),(2099,175924612161553),(2100,1585320400316342304),(2101,3416285),(2110,7140240110045289796707033200984080),(2119,8892371100950370828488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229204ecbb30e59 0xb7c196402b8056 0x330204fc6f90772 0xa7433c8b5f158e) (w 0xd24365898307b6 0x744b286f904e6 0x2862b5805d0006 0x17400186f907c1)) (q (w 0x2c5c5c5824e8147 0x1cb44eb80790226 0x22944a380a11cf6 0x744b280a310d2) (w 0xe40158868817b 0x303c1de402b8146 0x156c5a08845066e 0x221c015811b12ae))) (q (q (w 0x1ccc37c8783017a 0x28c45280391cf6 0xc4b2856b0142 0x174434801d128e) (w 0x44c04e81908057 0x276434888700be 0xc050c591013d 0x4e204ec09d00ba)) (q (w 0x1014206898307b6 0x229401c8157133a 0x251c0018965013a 0x28e0158869003a) (w 0x260c3c38cd312f5 0x39ec4ce8405081a 0x274452803902ae 0x251c00189650146)))) (q (q (q (w 0xae0158869003a 0x221c0208df31149 0x3fec281801d12ca 0xc37c88690056) (w 0x3d242e0409d80ba 0x27412a8e2f0147 0x1e4281834d0df2 0x17401580611ff6)) (q (w 0xae0018869128e 0xc407084831909 0x1ce44f1877d147a 0x15c404c8ab90e22) (w 0x19ba02ec1130ada 0x25ec1898b1701d6 0x2e344ab86bf0f4a 0xc0c8872d13ae))) (q (q (w 0x26643481130056 0xc0c17e836b01c5 0x9cc07583491b46 0x28e469d409d8df2) (w 0x27403988450696 0x2594139809900c2 0x1be4434802b003a 0x1744b880998006)) (q (w 0x2624499888700be 0xc344801d12ca 0x15ac015842f10d2 0x37ec4f8896c80bb) (w 0x9e2036c06d0e0a 0x21141238bef0766 0x53c0ac815300da 0x2cc455d81910316))))) (q (q (q (q (w 0x9042b589891266 0x2adc4ab8e7918f2 0x15cc452805d10d2 0xc015801d12ca) (w 0x11942a484d680db 0x63c0a789d4817b 0x1c4153826f0066 0x25942b988a50482)) (q (w 0x2adc4ab86bf12f6 0x2f2019c869003a 0x2a22031c0632036 0xf1c232877d0a92) (w 0x4403383292036 0x1840318845004e 0x25ec63c806d0066 0x22944ab86bf1cf2))) (q (q (w 0x15b42b88573156e 0x25944c489330482 0xc015805d10d2 0x6e463d4033803a) (w 0x3d3c0498acb10aa 0x2741ce83490cde 0x1be413984fd01d6 0x19e550886880c7)) (q (w 0x325a036c55b0f49 0x211419282550a76 0x18c452807302ae 0x21a408d8067013e) (w 0xcc4b8806d12ae 0xc015856b00ba 0x16fa031c01d12ca 0x1be427e821d0d8a)))) (q (q (q (w 0xcc4b8806d12ae 0xc015856b00ba 0x3a7a019c06310d2 0x221c089803313e2) (w 0x164404c405d90d2 0x744b28041114a 0x25c402f888710d2 0x3842d6404180ba)) (q (w 0x1dcc50c89e30efa 0xc0138aab06b6 0x2adc4ab8e790056 0x2d4c0ab88a50082) (w 0x744b280330482 0xa9c4ea402790d2 0x53c0ab88a5004e 0x744b2824116a6))) (q (q (w 0xe455e402790d2 0x744b280a1114a 0x25c402088690006 0x3e5c1cb4027804e) (w 0x2cc45f7834b1ef6 0x39e463c8105048e 0x2b2429d82a70082 0x9c08d895700e2)) (q (w 0x90401980030056 0xcdc514403990d2 0x1c41378039108a 0x46c4ab86bf12f6) (w 0xe64348241004e 0x267a02ec8330f79 0x1c342d6805d0946 0x15243c3851108ca)))))) (q (q (q (q (q (w 0xe445280711592 0x2624499824115b6 0x25ec019801d12ca 0x9c08d89570d7e) (w 0x3d24036403390d2 0x255c01989710632 0x10401381050236 0xe43480030056)) (q (w 0x672013c8d10339 0x41c34b402b8106 0x152019c219042a 0x107c4d74039970e) (w 0x117453185e70bd2 0x4ac05d40418c3a 0xaa02ec0c900ab 0xe0c0b382451662))) (q (q (w 0x279440b402b826a 0x2247c9406390c6 0x1b608f827480cf 0xe5c1a58e2f0541) (w 0x1b400181350d5e 0x3d840cf406d8b46 0x59c4ab8b31026a 0x6fc0c14071848a)) (q (w 0x86410a8855019a 0x34ea039c24b0b0e 0xe0c4e78099853a 0x313c3ce409d82ce) (w 0x30d419c87810fe6 0x1a9c5a4409f8476 0x9cc03980b109f6 0x2241dc81670496)))) (q (q (q (w 0x2b743528b3680e7 0x2bc0e280f70163 0x22403982d90696 0x59c1258215000e) (w 0xa3c18540078772 0x5405b8667211e 0x7e40c1827910aa 0x98c0dd81bd13aa)) (q (w 0x85406680c9000e 0x2114125859f0432 0x26341d0854b139a 0x59c1dc81c9013e) (w 0x25944a38003013a 0x1e11d807f003a 0x251c38c81411eb9 0x15cc53e4015931a))) (q (q (w 0x1fe12e8d3e80e7 0x259400380731149 0xbe41044007803a 0x157c01c81e5072e) (w 0xe605a8245026a 0x94404a8505004d 0x211429d81350706 0x176c45f8d3712ae)) (q (w 0x287c4c1814112f6 0x8c46ca87d10fe6 0xc1c1809d114a 0x221c2d1801d12ca) (w 0x251c4c684d9000e 0xee4773879c804f 0x15cc3c088a50fe6 0x251c4f38c350ad6))))) (q (q (q (q (w 0x19c01c40738672 0x255a01cc0031662 0x1bbc2b58039183a 0xee40b3806b0b3e) (w 0x90c1188845114a 0x9c37e8073043a 0x251c001898d09b2 0x221c2d1801d12ca)) (q (w 0xc03f8027800e 0x39201cc01d12ca 0x1e0410c87250182 0xcdc03188170ad6) (w 0x1b2031c07709b6 0x21140358067016a 0xee40b38b3100c6 0x9c4a38003048a))) (q (q (w 0x18e01c8007110e 0x3e3436e832b05b5 0x269c65283c71042 0x1f5c3e6878515f6) (w 0x20847c687f080db 0x1d7c50c89a70fca 0x1b439180fb0efa 0x15cc56d8ac90a92)) (q (w 0x24cc01c8063114a 0x744b289471312 0xa031c0270d12 0x5c4452406d80fe) (w 0x2114798856b0ae6 0x255c2a28039139a 0x25944a3800300c6 0x9c0038887003a)))) (q (q (q (w 0x67c10b80668073 0x2d427d807d1d0a 0x22941dc816700d6 0x8741218231108a) (w 0x1c44380270072 0xe0c4ea40078006 0x1bf4377402782ce 0x15ac2b988a50772)) (q (w 0xe600e89650b46 0x1e6a031c68500a9 0x1d8c26a8c311726 0x329425585ab0756) (w 0x20743c289e30746 0x17e451a881f1026 0x14ec58440738a96 0x234419e8eab078e))) (q (q (w 0x4d412881a3108a 0x26244998073110e 0x87401388a50072 0x195404d83830c76) (w 0x1afc4bd898d0006 0x1afc4bd88e1000e 0x8ec6b94027931a 0x8141f481e280e7)) (q (w 0x25c03580b509ea 0xd044bd8105108a 0xfac12288e11492 0x221c5b588a50772) (w 0x9c4ab854500e6 0x1c001898d0072 0x234403181a2804f 0x9741c180eb096a))))))) (q (q (q (q (q (q (w 0x1c013801d0136 0x17407a40398006 0x1760b3824b033e 0x20c42b28ee92011) (w 0x18e2808eab07de 0x1eb440f873b0399 0x1ce0ff80c30dbe 0x98c03988d10351)) (q (w 0x1c1401d815b00c6 0x1474082810d023a 0x22942b98d4b0b56 0xca404b850100ba) (w 0x1f1471883c7108a 0x2a243be873f0f9a 0x221c11d854b0cbe 0x25942d189891266))) (q (q (w 0xc344842f003a 0x1c35f897b0072 0x76c01c403b804e 0x3164468819e80bb) (w 0xca412880970a02 0x1df440b83c7108a 0x1c4452823100ba 0x142c01c803b026a)) (q (w 0xe601380070006 0x744b2806d004d 0x1df441984988077 0x15c40048845102e) (w 0x10bc001856b0ada 0x221c2a28027000e 0xe44ab803b1676 0x261dc801d12ca)))) (q (q (q (w 0x99c137831f12f5 0x1ac008865914ba 0x3cc41218845012e 0x9146ef8c790012) (w 0x1c00183b902ce 0x15145248105004e 0x255c01d8b3b110e 0x2dbc45240078072)) (q (w 0x259401c8957000e 0x153c6f04007803a 0x3c3401e863a8013 0x25ea008c383049a) (w 0x95c42286bf13f6 0x251c4c683830c76 0x1c4b8800312ae 0x1464235901e804f))) (q (q (w 0xd9c16c85350386 0x23c09581610206 0x441c180270106 0xc003897112ae) (w 0x18ec0b080828023 0x255c00882530342 0xc1c1800712e2 0x1d1a013cb3b0023)) (q (w 0xe61c18167019e 0xe0c0ce86851d09 0x1dfc2068a7a8077 0xe9c14e82131306) (w 0xdd41bb822d09ba 0xec0308095108a 0x94c00e89650706 0x251c001800712e2))))) (q (q (q (q (w 0x25940a08d3a8077 0x2b413f8396807b 0x141c29d8845051a 0x2ff432a8b5d0fde) (w 0x4c401e897b07f6 0x229401d88d10872 0x221c12980150072 0x251c008850b004e)) (q (w 0xe0c0038971003a 0xf0a008c98d0006 0xa6c1bc83a715a2 0x18ec10e81a300aa) (w 0x195419e83830136 0x16dc6078c08802b 0x1cdc7558f490a76 0x95c422801511a2))) (q (q (w 0x1afc31d897b043a 0x4404d898d0706 0x56001800712e2 0x1454013c3a71385) (w 0xe61e98e130b2a 0xde201dc3cf036d 0x25ec60483a70132 0x211419e80390076)) (q (w 0x4844c6836703a2 0x178445282230a9e 0x11f444383830136 0xc00389710022) (w 0x544ab801d12ca 0xa143bc81188073 0xdca01dc3cf07e2 0xe9c3658983053a)))) (q (q (q (w 0x2d8201ec2231812 0x114c12b8b4b097a 0xf4c01e884509fe 0x27b40e78515014a) (w 0x1b8440f88190e76 0x5ac01d897b0caa 0x2294111803911a2 0x255c090854f0bc2)) (q (w 0x26c23e8887002a 0x744b2898d0022 0xc1c1800712e2 0x4600e896500da) (w 0x35a00ac8c91ee1 0x4fa01cc04d1dca 0xee2de85c30b06 0xf64ab822b0021))) (q (q (w 0xd6a026ceff04d1 0x41402ec6710afa 0x3a0c531819f0bda 0x59c1dc82190072) (w 0x14ec134865a8073 0x137401c874d0d02 0x3e1c019884500ee 0x18540b385910772)) (q (w 0x2cec443833904a6 0xc0038971128e 0x4400e803d131a 0x1e043f9804c8067) (w 0x185403b84dd20ce 0x3cc06c40398672 0x2c3417c80b3169e 0x1bca026c1ed072e)))))) (q (q (q (q (q (w 0x2964324405d80ba 0x67c082805d074e 0x130c09f81b900ce 0x211412986150b76) (w 0xcc45280470072 0xf40018b3b110e 0x1c4b88947131a 0x15c2f6405d8022)) (q (w 0x13474281270546 0x160c2d986e3016a 0x41c02e8f490b1a 0xe4422830904a6) (w 0x229402388e112f6 0x221c4c680030066 0x251c01e80111676 0x3272026c00712e2))) (q (q (w 0xdbc1448f430baa 0x224056878d072e 0x134468816b0262 0x25ec01c884504a6) (w 0xcc452804711c2 0xf40018b3b110e 0x25c44a3898d003a 0x147a01cc011000e)) (q (w 0x7c40fa8531079a 0x30d4324850f03e6 0x20743c289a513da 0x1b7c40f88131032) (w 0xe429d8a49021e 0x263401e8033114a 0x4400e89651312 0xbec7454033928e)))) (q (q (q (w 0x4419b894700ee 0x29dc7a48e628073 0x322201ec2570df2 0xcc02386f90b1a) (w 0x255a026c00712e2 0x944bd87dd0072 0x1c4b88011009a 0x11c0198887128e)) (q (w 0x194c30c86ac8073 0x255c3ee87b312f6 0xe44228503007a 0x221c37c80470cf2) (w 0x1c4b880110006 0x34ea01cc033128e 0xcdc17d897b211e 0x251c008896500ee))) (q (q (w 0x94c0198201003a 0xc00389710072 0x11c3108844808f 0x25c401986f90006) (w 0x3d246634047800e 0x11c56586f90aba 0x1c4b880330072 0xe645a824e8067)) (q (w 0x263419d823711c2 0x11e44388450022 0x25ec35f8b6712ad 0x16447ca853b11c2) (w 0x11c443898d0022 0xc003803312e2 0x23841118038808f 0x221c02388a50672))))) (q (q (q (q (w 0x3e1a01cc98d0022 0x59c1dc82190082 0x442c888e112f6 0xe4129898d0066) (w 0x106001800712e2 0x211483380910ef9 0x11e02088a50022 0x17bc79387c30051)) (q (w 0xfc437986710d36 0x9840cf88d106da 0x3f847b08441008e 0x25ec2dd84c309ca) (w 0x1fcc4c6833b11c2 0x4442290670f02 0x94c70b8041114a 0x1c4b880030072))) (q (q (w 0x41ac3be40298066 0x332c158404da0ce 0x67c2eb80610bde 0x6bc145804704c2) (w 0x10e41f4802f11a2 0x1340148f4909e2 0x2294833877f1506 0x25ec422833b0082)) (q (w 0xe4129898d11c2 0xc00389710022 0x32c05f40298066 0xfc427440419d0a) (w 0x2324020819f11a2 0x10604b84ff04a6 0xfa401780d101ed 0x10423b8f49016a)))) (q (q (q (w 0x25ec01484ff012e 0x263401c825311c2 0x25c400180330022 0x9c3774029800e) (w 0x392c09083d30a2a 0x221c35f862f12ae 0x13f437c85b90a76 0x1c4b880330052)) (q (w 0x16e46638312804f 0x34fa017c4fd0df2 0x4841ab83a702ca 0x9bc017803992ae) (w 0x8844b2802712f6 0x1d6c4528011066e 0xcc014801d110e 0x9e00389710006))) (q (q (w 0x3d840cb81990205 0x16e416c8535004e 0x1d6c37c84fd04e6 0x25c400180330052) (w 0x39f41ab4027800e 0xe2017c1050336 0x2594137802f0632 0x3d2422388d10442)) (q (w 0x4419b801d004e 0xcc014875b114a 0xc443800712e2 0xfa4012814c805f) (w 0x1634017897b0c5e 0x13f400e80271e92 0x25c401486f90066 0x77461e4027800e)))))))) (q (q (q (q (q (q (q (w 0x36b42c6862f004a 0x17dc15940258df2 0x1c140b280651306 0xcdc1de8d4b074e) (w 0x73c0e580a90356 0x28643a987390efa 0x29c1b087710ee6 0x484012897b04de)) (q (w 0x3d2429d89570926 0x9c6d689ff0b1e 0x744c489330442 0x1d6c45286f90022) (w 0x25c400180330052 0x38ca008c887000e 0x2d2c0a2814b00b6 0x16047a4849b0926))) (q (q (w 0x95c01e85631cc6 0x13f40088845012e 0x1be400180330eb6 0x4600389710052) (w 0x94c6838ba91b59 0xcc01486f90022 0xe001800712e2 0x3cba003c0231eed)) (q (w 0x21ea008c0030046 0x1e001801d000e 0x1c1a012cf7710f5 0x1a1c42d80d50caa) (w 0x744b18003003a 0xa635f8972804f 0x30c400f82f10e41 0x2ba452884df09aa)))) (q (q (q (w 0x152c0908b650a7a 0xe4c10182d2803f 0x28f40e5830f05da 0x1cb439c8ae51dea) (w 0x1c4455c8a670efa 0xbe2a58113156e 0x7c515881d1285 0x43a081211096)) (q (w 0xc011802f1e5e 0x74012823b004e 0x7435580030046 0x96343885a803f) (w 0x9e4c086cb12c5 0x1aec4ad86991291 0x24e4001801d0d72 0x19dc4b9402f803a))) (q (q (w 0x44c36580230d72 0x74013802f0006 0x18ea017c0030046 0x1d02019c257012a) (w 0xbe01780031676 0x389a01cc6bb0005 0xbc01ec395070a 0x22d200fc01f0006)) (q (w 0x1a1c42d89490466 0x1b4c42d402f803a 0x10600e868714da 0x1b2c47080230051) (w 0xa600f80030082 0x1b2c020c0231d19 0xce44708029005e 0x740138003003e))))) (q (q (q (q (w 0x1e00380030046 0x7e122815f0341 0x74008c01112c5 0x940118f5a804f) (w 0x1b2c0124029803a 0x1b2c0298968805f 0xe447e80030046 0x8c5054047803a)) (q (w 0x13601280390006 0x7c44e4053803a 0x278c4258f53020a 0x1b8440c881d13da) (w 0xe0435c89730caa 0x3a3200fc5450046 0x8c430801f11c2 0x14c00180070d96))) (q (q (w 0x11c00e86ab004a 0x26e44ad401f804e 0x216c01c89490d72 0x9e001801d0d0e) (w 0xc00e86b90521 0x3a6444e40538072 0x15e36580231e6a 0x9c00f800300a6)) (q (w 0x22fc01d883e80bb 0x2ff45ae87ef0a76 0x94c37b86b912e6 0x1b2c0118861127e) (w 0x7c013805d00a6 0x1efa013c003000e 0x9a01dcaa704a6 0xf600f8003007a)))) (q (q (q (w 0x21c2020c0410005 0x14ec10786f70612 0x1c5a38ac10236 0xc01e88e10072) (w 0x2384013803b003e 0x7c0038003007a 0x2522003c01d0022 0x1ada008c01d0072)) (q (w 0x140c1a6836705fa 0x1d40c58839029e 0x1f7c037872d00c2 0xe3408d83850d3e) (w 0x4428588fd0df6 0x7e0038003003a 0x7c49c83851829 0x74001800711fa))) (q (q (w 0x89a00fc0110a16 0x44285801f0d72 0x256a013c01d0006 0x24e431b86b9047e) (w 0x7c47e86fb004e 0x74008850b0236 0x282a008c0070006 0xc00880230d76)) (q (w 0x7c02b8046803f 0x6ba008c0030022 0x44017401f959a 0x440264027803a) (w 0x44014402f803a 0x2a5c02040298006 0x94365802f0a8a 0x3d6a01cc01d0022)))))) (q (q (q (q (q (w 0x1aac01280230952 0xc00e80110072 0x184186403b800e 0x124129874f034e) (w 0x43c0918fa91066 0x38241ec826f020a 0xe1c36c85ef1dc6 0x1c37d80010046)) (q (w 0xc014802f0076 0x7400880390d56 0x7400880250d96 0x8c724893e8073) (w 0x1b2c01c80070006 0x9401480030702 0x10201dc01d0022 0x31d40fd403d804e))) (q (q (w 0x227441f86370a02 0x1b2c37a8023127e 0x1df4579881707a6 0xec38d84311526) (w 0xc2348545007a 0x44012802f000e 0x27e2008c039003a 0xe4011893f070e)) (q (w 0xa400180110df6 0x10b2001c027000e 0x3d9a003c4512042 0xa008c0030226) (w 0x7a40fc401d8d92 0xa7473c84a1044a 0x144ae887b138a 0x14436481ef0006)))) (q (q (q (w 0x20243f9864d1c22 0x41a45258611085e 0x278c562853f1ade 0x960018dc71016) (w 0x19340028021112d 0x10bc6e388090fe6 0x9436480030c22 0x142b082410006)) (q (w 0x2e2456240218006 0x30b41e982411f8a 0x278c3cb807900a2 0x8430b86a11016) (w 0xc00285610006 0x1382010c0030d8e 0x37ac0018021000a 0xdca010c003000a))) (q (q (w 0x414c6e340258532 0x2b40f440278006 0x704209820b072e 0xe4441c813f1662) (w 0x9240828591000a 0xc0288e790ab6 0xbe4708e868053 0x140138a6d0052)) (q (w 0x86010800300a2 0x1114006c00d0005 0x9e0018005112e 0x9c08b8b110019) (w 0x245c4af8021112e 0xc3648003000a 0x860028002801b 0x3600680030ac2))))) (q (q (q (q (w 0x34013c00510b5 0xa006c01d0006 0x144ae4029804e 0xee00288968073) (w 0xf6001817f0071 0x167a020c00512b1 0x317c8478247029e 0x44120895b10f6)) (q (w 0x21041dc89591066 0x10bc01d80211072 0x1e1431987350072 0xf4350880d1006) (w 0x5da008c003001a 0x269c4a180110452 0x1a8440688030e6a 0x34217803d01fa))) (q (q (w 0x1b1c00186c90006 0x1b2400180270006 0x144ad400d8006 0x9e1148cc48023) (w 0x24e201ec00512c5 0x2de47434047800a 0x18143688803134e 0xb4435f89630022)) (q (w 0x11c2d1802111fa 0x1b24001800d0072 0x12600186c70006 0x1360bd8e170115) (w 0x1e94337855301e1 0x20e2028c0eb0d7e 0x18143f08b7f0156 0x14e01680030caa)))) (q (q (q (w 0xf8c02986bf0021 0xf9c0f3405392c6 0x19bc028817f000e 0xb407584fd0d7e) (w 0x109c016800300a6 0x1040078003005a 0x34024801d008e 0x183466a40078006)) (q (w 0x3c00186bf0022 0xc36480070006 0xf52003c01d0052 0x258c17a81931486) (w 0x26c814863b06ee 0x3614e8383085e 0x18c449c860b12b5 0x3400ec0070006))) (q (q (w 0x3ee2014c5ef000e 0xa44b4895d005a 0xdc72540298006 0xddc355896305ea) (w 0x7404d90290896 0x1c1c185ef053a 0x22041e98008803b 0x260423e809b1c96)) (q (w 0x744b4894f1f72 0x17bc00380030052 0x5ac70e84288013 0x1aac4b1811105ea) (w 0x1ec33986310976 0xc0048039000e 0x24c4814895a8013 0x181434480071256))))))) (q (q (q (q (q (q (w 0x1afc007401d8006 0x2400e80298006 0x258c0bf895c8013 0xb63188006803b) (w 0x20e200ec0210039 0xe0c019887b0f4e 0x1df45bf83d306a6 0x256c003865517fa)) (q (w 0x243558003001e 0xb401c4009803a 0x1b2401480090006 0x97400340098006) (w 0xa7c02d85e8803b 0x40a421188968053 0xb2c5fe82be805b 0x441c1829d001a))) (q (q (w 0x26c001802d0462 0x68a006c00707c6 0x461c1816f0292 0x23ec069802b0075) (w 0xf400381810002 0x4200ec01d0006 0x11c00e8b7500aa 0x10c0038003001a)) (q (w 0x1b242ec80090d7e 0x109c001800f0006 0x1600180050006 0x12004c6bf0a51) (w 0x24e2006c003052e 0x1c0c08001022a 0x844af8003000a 0x13a430f40018462)))) (q (q (q (w 0x25c0cf82f507de 0x3ba008c251026a 0x39e4035827507f2 0x59c12883b90b3e) (w 0x20e40088001112e 0x8443d8963001a 0x20cc4ad4001800e 0x1436888030002)) (q (w 0xc00780210006 0x12000c0210d56 0x3c0008021005e 0x5f400240018006) (w 0x21ec1a983d31d0e 0x3c01080070002 0x4bc36840018006 0x20e2006c0010006))) (q (q (w 0x1be43e2853b0c42 0x9bc419877d14ba 0x144b186bf12b6 0x8400686ab0002) (w 0x84002802f000e 0xc3648003001e 0x183401080088003 0x3c00280030002)) (q (w 0xe36180018006 0x1b02002c0010b49 0x10bc0d940078002 0x412382bc8013) (w 0x2040468262801b 0x7600083688023 0x4a2010c001136d 0x409b402b8002))))) (q (q (q (q (w 0xbe0008276805b 0x2bc2019c001030d 0x457b40378002 0xee00082708073) (w 0x11ca01ec001040d 0x415440438002 0x126000812c808f 0x4ca028c00106fd)) (q (w 0x409e40538002 0x15e00085a680ab 0xa0a02dc00101cd 0x405c405d8002) (w 0x5e000801680c3 0xdf2031c001058d 0x413e40658002 0x1ae000864080cf))) (q (q (w 0x1aa2036c0010c89 0x402c406f8002 0x15602a82628003 0x25c202cc00f12ad) (w 0x3c4b240418082 0x1ce234804080e3 0x23fa03ac02d0435 0x31c1e240779e0a)) (q (w 0x1ee4de8c5d194a 0x1f5c26788d920f9 0x31743968735134e 0x151466e875d0f42) (w 0x49419b83310656 0x113203ec54519ca 0x1f5c267838f12da 0x1ee6a0807b0e6a)))) (q (q (q (w 0x1cbc4f18d4915dd 0x151403d877f0f06 0x12940a3407b8752 0x278c26785a9071e) (w 0xf1c3be8783134e 0x1ee2a2812500f6 0x1fe4d387f30419 0x2061dc80b118f1)) (q (w 0x68c015802d04c5 0x1bc032816f0136 0x12602480548107 0x13f4311803f0569) (w 0x1561ec8c2e807f 0x29d423284c91229 0x24743bf81551e0a 0x27a44228def1646))) (q (q (w 0x24cc29d85410a9a 0xf646758dee8113 0x3c642a780548117 0x156443818112ae) (w 0x136124858b0099 0x2e52046c16d0a49 0x255c78c854f07b2 0xba048c8870302)) (q (w 0x1eb2017c7090e86 0xbb406d801b094a 0x2b940c880310b52 0x151c0fb872d0f9a) (w 0x3c6402f879915d2 0x164443854f0302 0x1941db80248037 0x15141ec8cec804b)))))) (q (q (q (q (q (w 0x20c1d38073128e 0x5c43480011c82 0x1b1c001805912f6 0x2e8c1b34031800e) (w 0x17e032806700ba 0x12602480330039 0x37c0d686b51909 0x133c0e585750906)) (q (w 0x1cec1e18ea91886 0x3344574877d0f9a 0x102039c54f0f32 0x1ce21780731762) (w 0xddc1ba83a70972 0x262400b8ba304c6 0x3c6467f88a51266 0x12444380310302))) (q (q (w 0x1c4032806f00be 0x1b1c0018059004a 0x5c03940838bb2 0x33fc45289331312) (w 0xc40c080591e32 0x1bc02f8049110e 0xe9c012800300e2 0x1ce363806506ea)) (q (w 0x10240aa80690095 0x1d743ac86ff018a 0x6ac0d687430e8a 0x2f4c24681cb0086) (w 0x1ebc3da865d0e76 0xf6461584cd0f72 0xba403989470bea 0x5c1bb83670526)))) (q (q (q (w 0x22944bd89331312 0xc40c08f1919fe 0x17c02488870a9e 0x94038806500de) (w 0x64363800300b2 0x274a025c0070106 0x6b4178802f0cea 0x12340e581cf0b9e)) (q (w 0xf7439d87db0fe6 0x31cc40f88191036 0x26342f886550dc2 0x25ec4998989002e) (w 0x60478c8cff114a 0x124443854f0062 0x1c4032806f00be 0x1b1c0018059004a))) (q (q (w 0xbe00380830032 0x1f340c480dd18cd 0x1043cc8ae90e5a 0x174c0368845056e) (w 0x3c6400b809301d6 0x221c018818100b2 0x194037805f0092 0x1b1c012800300e2)) (q (w 0xbc025814f0106 0x72c3f68042805f 0x1ed4034873b17a6 0xf6461580910f72) (w 0x53c01789470bea 0x153c04180190096 0x17c02488871e32 0x1bc45280310302))))) (q (q (q (q (w 0x5c032807119fe 0xc02c80251266 0x1b2c00386c712f6 0xf401980148033) (w 0xc00740158492 0xb241628036805f 0xc614e806500ba 0x1894047801300d5)) (q (w 0x2ddc4a3401380ca 0xc401bc88707c6 0x1bc1c587d30092 0x2634012897b0006) (w 0x19c009886902fe 0xa741bb8373035e 0xc600380651306 0xd1c4a388f11089))) (q (q (w 0x13c01482c307c6 0x26344bd801d0732 0xc3e9886902fe 0x19c00983b90062) (w 0xa741bb8373035e 0x6401780651306 0xcc01b401d800e 0xc3e9801d058a)) (q (w 0x6bc033801310d2 0xa744c6837706e6 0x25ec4c1802502fe 0x1c00c8065005e) (w 0x440064013800a 0x1402c400d8a02 0x8c4b940198006 0x4c61f86090bfa)))) (q (q (q (w 0xec020401d800e 0x182011c013000e 0xca010c0210936 0x8605a80211a5e) (w 0x2dc27a80ed07e9 0x3d84728825b006a 0xac5c1826300ae 0x754029802d008e)) (q (w 0x18c04283770012 0x21a4028803902de 0x3c4a389650046 0x2600180070026) (w 0x3c01c8b6d1149 0x9600180190a8a 0x1f43eb807b0b41 0x4c00c85451ea6))) (q (q (w 0xae40b80128053 0x3600682470041 0x3f5c682810b1e45 0x1cbc4f1884b1aa2) (w 0x1df43bf878313ae 0x11ec00688450056 0x188c59b845d0016 0x24cc4c48d3f0cf2)) (q (w 0x151400b802510d2 0x22941dc808112f6 0xc0098019001e 0x5c3448029000e) (w 0x21a400d89891266 0x251c0048971004a 0x2632004c003001e 0x5c4bd800915be))))))))) (q (q (q (q (q (w 0x4c00789710a8a 0x2600380190006 0x21c0098ca51315 0x151438f877d0f9a) (w 0xf6400b89331312 0xe4452897112f6 0x8c4348001074e 0xc00c800f12ca)) (q (w 0x21a2000c009000e 0x15b401c846500ee 0x3a8c7a98d05114a 0x1cd43ca87cd1d3a) (w 0xf7c3dc87b513ae 0x26240008af30a8a 0xf6421780171266 0x25c4004897b0c1e))) (q (q (w 0xc0098019001e 0x440764001800e 0x413412c80d9015e 0x15ec16a88b1054a) (w 0xfc24882b70df2 0x3a841318e4109fa 0x4c00085891a52 0x1cb403f87308013)) (q (w 0x32940138d41137a 0x11dc4228bf90c92 0x24cc4c4857b06ba 0x34a47508263002e) (w 0x229419c801d0b12 0x19543b58887009a 0x3904434898d12f6 0x1c0098019001e)))) (q (q (q (w 0x251c00080090006 0x28a004c003001e 0xc00782550bc6 0x19e4311801e8017) (w 0x34fc37c84fd02ca 0x40048071128e 0x4a004c003001e 0x263400b897b184e)) (q (w 0x240018007001e 0x2624044808a8013 0x1c009801912f6 0x16c18a8aca801b) (w 0x41412a8c97031a 0x2240068c2f108a 0x28445287c7074e 0xadc434807900aa))) (q (q (w 0x262437c80171c82 0x3c4bd800907b2 0x6400980010b12 0x342a006c0070006) (w 0x1dfc635872f18ba 0x30d400980190efa 0xed400a40118026 0xee40bd84190d16)) (q (w 0x131c12a8011114a 0x11432b8845020a 0x5c720886911e2 0x449989890caa) (w 0x263428d897b0012 0x64009800f001a 0x2292008c0070006 0x2994111808d00ea))))) (q (q (q (w 0x19542a78869108a 0x244bd8b771002 0x344c680010b12 0x640078011110e) (w 0x3600380030026 0x46001800f1f35 0x10044688cbd06cd 0x3d2427b84390aba)) (q (w 0x10bc00780510022 0x1c00180a10df2 0xff443685fe8023 0x2c541358ea3194a) (w 0x1d4c3ca87830016 0x1cc439984c313ae 0x55c8008c690e5a 0x2294008886900f2))) (q (q (w 0x24cc4c486f90142 0x25ec30783d9085e 0x6400b8071001e 0x2e00380130006) (w 0x3c4bd8017184d 0x263400180070026 0x3400780010016 0x14e2000c0030012)) (w 0x2400680010572 0xc00c800f12f6 0x5000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,Z747,Z1762,Z2656⟩,⟨⟨Z174,Z3954,Z174,Z174⟩,Z922,(R u37 Z1908 37),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),Z2056,Z3318⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,(R u91 Z1424 91),Z2409,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,Z779,Z1808,Z2678⟩,⟨⟨Z192,Z3976,Z192,Z192⟩,(R u91 Z980 91),Z1958,Z2891⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,(R u85 Z1168 85),Z2214,Z3380⟩,⟨(R Z614 u108 108),(R (R Z1549 u96 96) u126 126),Z2430,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3913,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z796 32),(R Z1844 u44 44),Z2696⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,Z1035,Z2009,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,Z1214,(R u62 Z2335 62),Z3467⟩,⟨(R Z665 u69 69),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2486 u108 108),Z3739⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1880 37),Z2776⟩,⟨⟨Z371,Z4021,Z371,Z371⟩,(R u85 Z1068 85),Z2034,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4128,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2376 u126 126),Z3524⟩,⟨Z717,Z1734,Z2630,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,Z765,Z1771,Z2660⟩,⟨⟨Z178,Z3962,Z178,Z178⟩,Z928,(R u37 Z1913 37),Z2859⟩,⟨⟨Z462,Z4045,Z462,Z462⟩,(R u85 Z1112 85),Z2061,Z3323⟩,⟨⟨(R Z587 u44 44),Z4156,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1434,(R u127 Z2414 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z783 32),Z1813,Z2682⟩,⟨⟨Z261,Z3982,Z261,Z261⟩,Z1001,(R u37 Z1962 37),Z2903⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,Z1182,(R (R Z2221 u108 108) u123 123),Z3427⟩,⟨Z618,(R u32 Z1556 32),(R (R Z2458 u44 44) u64 64),Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3919,(R u1 Z104 1),(R u1 Z104 1)⟩,Z807,Z1850,Z2700⟩,⟨⟨Z331,Z4002,Z331,Z331⟩,Z1039,Z2018,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z509,Z4114,Z509,Z509⟩,Z1221,(R u62 Z2343 62),Z3500⟩,⟨Z671,Z1659,Z2554,Z3756⟩⟩,⟨⟨⟨Z150,Z3937,Z150,Z150⟩,Z894,(R u101 Z1890 101),Z2798⟩,⟨⟨Z392,Z4025,Z392,Z392⟩,Z1076,Z2044,(R u127 Z3257 127)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R Z1335 u89 89),(R Z2381 u126 126),Z3551⟩,⟨Z721,Z1750,(R (R Z2644 u113 113) u123 123),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z771,Z1775,Z2664⟩,⟨⟨Z182,Z3968,Z182,Z182⟩,Z934,(R u101 Z1934 101),Z2875⟩,⟨⟨Z470,Z4080,Z470,Z470⟩,(R u21 Z1140 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3331⟩,⟨(R (R Z591 u28 28) u44 44),Z1447,(R u127 Z2418 127),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z787 32),Z1819,Z2686⟩,⟨⟨Z286,Z3990,Z286,Z286⟩,(R Z1014 u28 28),(R u101 Z1985 101),Z2908⟩,⟨⟨Z496,Z4096,Z496,Z496⟩,(R u32 Z1193 32),(R (R Z2299 u41 41) u61 61),Z3436⟩,⟨Z645,(R u127 (R u91 Z1592 91) 127),Z2465,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,Z814,(R Z1865 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z343,Z4007,Z343,Z343⟩,(R u21 Z1052 21),Z2022,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,(R Z1230 u96 96),Z2351,Z3510⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u49 49) u58 58),Z3761⟩⟩,⟨⟨⟨Z156,Z3944,Z156,Z156⟩,Z899,(R u101 Z1895 101),Z2806⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,(R u21 Z1082 21),Z2048,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u91 Z550 91),Z4138,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1384 91),Z2387,Z3568⟩,⟨Z727,Z1754,Z2648,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z775,Z1798,Z2674⟩,⟨⟨Z186,Z3972,Z186,Z186⟩,(R u91 Z967 91),(R u101 Z1939 101),(R Z2883 u64 64)⟩,⟨⟨Z474,Z4084,Z474,Z474⟩,(R u85 Z1157 85),(R (R Z2165 u105 105) u108 108),Z3340⟩,⟨Z602,(R (R Z1496 u89 89) u125 125),(R u127 Z2425 127),Z3660⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,Z792,(R Z1839 u44 44),Z2691⟩,⟨⟨Z290,Z3994,Z290,Z290⟩,Z1025,(R u101 Z1995 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,(R u32 Z1200 32),(R (R Z2325 u105 105) u125 125),Z3456⟩,⟨Z651,(R u127 (R u91 Z1598 91) 127),(R Z2482 u108 108),Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z824 u96 96),(R Z1869 u108 108),(R u62 Z2767 62)⟩,⟨⟨(R Z352 u69 69),Z4011,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1062 85),Z2028,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2366,Z3517⟩,⟨Z710,Z1726,Z2594,Z3776⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z906,(R u101 (R Z1904 u69 69) 101),(R u127 Z2837 127)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1104 85),Z2052,(R u127 Z3298 127)⟩,⟨⟨Z556,Z4144,Z556,Z556⟩,(R (R u91 Z1392 91) u123 123),Z2400,Z3610⟩,⟨Z740,Z1758,Z2652,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z749,Z1763,Z2657⟩,⟨⟨Z175,Z3956,Z175,Z175⟩,Z923,(R u37 Z1909 37),(R u127 Z2850 127)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4042,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1109 85),Z2057,Z3319⟩,⟨⟨Z566,Z4151,Z566,Z566⟩,(R u91 Z1428 91),(R u127 Z2411 127),Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z780 32),Z1810,Z2679⟩,⟨⟨Z193,Z3977,Z193,Z193⟩,(R u91 Z982 91),(R u37 Z1959 37),Z2892⟩,⟨⟨Z479,Z4089,Z479,Z479⟩,(R u85 Z1169 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3382⟩,⟨(R Z615 u108 108),(R (R Z1550 u96 96) u126 126),Z2435,Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3914,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z797 32),Z1845,Z2697⟩,⟨⟨Z318,Z3999,Z318,Z318⟩,Z1036,Z2011,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z506,Z4109,Z506,Z506⟩,Z1215,Z2340,Z3488⟩,⟨(R Z668 u69 69),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2487 u108 108),Z3742⟩⟩,⟨⟨⟨Z146,Z3934,Z146,Z146⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),Z2791⟩,⟨⟨Z372,Z4022,Z372,Z372⟩,(R u85 Z1069 85),Z2035,(R u127 Z3245 127)⟩,⟨⟨Z542,Z4129,Z542,Z542⟩,Z1325,(R Z2378 u126 126),Z3525⟩,⟨Z718,Z1735,Z2639,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,Z766,Z1772,Z2661⟩,⟨⟨Z179,Z3963,Z179,Z179⟩,Z930,(R u37 Z1915 37),Z2862⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,Z1128,Z2117,Z3325⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4157,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1436,Z2415,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z784,Z1814,Z2683⟩,⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1002,(R u37 Z1969 37),Z2904⟩,⟨⟨Z489,Z4093,Z489,Z489⟩,(R u32 Z1187 32),(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨Z619,(R u32 Z1561 32),(R Z2459 u64 64),Z3694⟩⟩,⟨⟨⟨Z113,Z3920,Z113,Z113⟩,Z808,Z1851,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z4003,Z333,Z333⟩,Z1040,Z2019,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z510,Z4115,Z510,Z510⟩,Z1224,(R u62 Z2345 62),Z3501⟩,⟨(R Z694 u30 30),(R u37 (R u1 Z1666 1) 37),Z2560,Z3758⟩⟩,⟨⟨⟨Z151,Z3940,Z151,Z151⟩,Z896,(R u101 Z1891 101),(R Z2801 u126 126)⟩,⟨⟨Z396,Z4026,Z396,Z396⟩,(R u21 Z1077 21),Z2045,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z546 91),Z4135,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1372 91),Z2382,Z3563⟩,⟨Z722,Z1751,(R Z2645 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z772,Z1791,Z2665⟩,⟨⟨Z183,Z3969,Z183,Z183⟩,Z936,(R u101 Z1936 101),Z2878⟩,⟨⟨Z471,Z4081,Z471,Z471⟩,(R u21 Z1142 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3333⟩,⟨Z592,(R u21 Z1461 21),(R u127 Z2420 127),Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3905,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z789 32),Z1825,Z2688⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,(R Z1015 u28 28),(R u101 Z1986 101),Z2909⟩,⟨⟨Z497,Z4097,Z497,Z497⟩,(R u32 Z1196 32),(R u101 Z2304 101),Z3437⟩,⟨Z647,(R u127 Z1595 127),Z2469,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,Z816,(R Z1866 u108 108),Z2753⟩,⟨⟨Z344,Z4008,Z344,Z344⟩,(R u21 (R Z1059 u5 5) 21),Z2023,(R u122 Z3089 122)⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,(R Z1232 u96 96),Z2356,Z3512⟩,⟨Z702,Z1712,(R Z2567 u58 58),Z3762⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,Z900,(R u101 Z1896 101),Z2812⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,(R u21 Z1083 21),Z2049,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z551,Z4141,Z551,Z551⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2389,Z3569⟩,⟨Z730,Z1755,Z2649,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,Z776,Z1799,Z2675⟩,⟨⟨Z187,Z3973,Z187,Z187⟩,(R u91 Z970 91),(R u101 Z1940 101),(R Z2884 u64 64)⟩,⟨⟨Z475,Z4085,Z475,Z475⟩,(R u85 Z1158 85),Z2170,Z3341⟩,⟨Z603,Z1532,Z2426,Z3661⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,(R u32 Z793 32),Z1841,Z2692⟩,⟨⟨Z291,Z3995,Z291,Z291⟩,Z1030,(R u101 Z1996 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,Z1201,Z2329,Z3458⟩,⟨Z656,(R u127 Z1599 127),(R Z2483 u108 108),Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z827 u96 96),(R Z1870 u108 108),(R u62 Z2768 62)⟩,⟨⟨Z365,Z4012,Z365,Z365⟩,(R u85 Z1064 85),Z2029,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2368,Z3519⟩,⟨Z714,Z1727,Z2613,Z3778⟩⟩,⟨⟨⟨Z164,Z3951,Z164,Z164⟩,Z908,Z1905,Z2838⟩,⟨⟨(R u1 Z411 1),Z4038,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1105 85),Z2053,Z3307⟩,⟨⟨(R u91 Z557 91),Z4145,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2403 u63 63),Z3613⟩,⟨Z743,Z1759,Z2653,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,Z761,Z1765,Z2658⟩,⟨⟨Z176,Z3957,Z176,Z176⟩,Z925,(R u37 Z1910 37),(R u127 Z2852 127)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u85 Z1110 85),Z2058,Z3321⟩,⟨⟨Z567,Z4154,Z567,Z567⟩,(R u91 Z1429 91),Z2412,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,Z781,Z1811,Z2680⟩,⟨⟨Z247,Z3978,Z247,Z247⟩,Z985,(R u37 Z1960 37),Z2893⟩,⟨⟨Z484,Z4090,Z484,Z484⟩,(R u85 Z1170 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3395⟩,⟨(R Z616 u108 108),(R (R Z1552 u96 96) u126 126),Z2437,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z804,Z1847,Z2698⟩,⟨⟨Z320,Z4000,Z320,Z320⟩,Z1037,Z2016,(R (R u122 Z2998 122) u126 126)⟩,⟨⟨Z507,Z4110,Z507,Z507⟩,Z1218,(R u62 Z2341 62),Z3491⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2541,Z3752⟩⟩,⟨⟨⟨Z147,Z3935,Z147,Z147⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2792⟩,⟨⟨Z378,Z4023,Z378,Z378⟩,(R u85 Z1073 85),Z2042,(R u127 Z3246 127)⟩,⟨⟨Z543,Z4130,Z543,Z543⟩,(R u122 Z1327 122),(R Z2379 u126 126),Z3545⟩,⟨Z719,Z1737,(R (R Z2641 u113 113) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z769,Z1773,Z2662⟩,⟨⟨Z180,Z3964,Z180,Z180⟩,Z932,(R u101 Z1932 101),Z2869⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,(R u21 Z1130 21),Z2135,Z3327⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4162,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1440,(R u127 Z2416 127),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z785 32),Z1817,Z2684⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,(R Z1011 u28 28),(R u37 Z1970 37),Z2906⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,(R u32 Z1190 32),Z2276,Z3433⟩,⟨Z621,(R (R Z1579 u27 27) u63 63),(R (R Z2460 u44 44) u64 64),Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3921,(R u65 Z115 65),(R u65 Z115 65)⟩,Z810,Z1854,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,Z1041,Z2020,(R (R u59 (R Z3024 u27 27) 59) u63 63)⟩,⟨⟨Z511,Z4116,Z511,Z511⟩,Z1227,(R u62 Z2346 62),Z3503⟩,⟨(R Z695 u30 30),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u49 49) u58 58),Z3759⟩⟩,⟨⟨⟨Z152,Z3942,Z152,Z152⟩,Z897,(R u101 Z1892 101),(R Z2803 u126 126)⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,(R u21 Z1079 21),Z2046,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R u91 Z1373 91),Z2383,Z3564⟩,⟨Z723,Z1752,(R (R Z2646 u113 113) u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z773,Z1796,Z2666⟩,⟨⟨Z184,Z3970,Z184,Z184⟩,Z946,(R u101 Z1937 101),(R Z2880 u64 64)⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,(R u21 Z1144 21),(R (R Z2142 u41 41) u58 58),Z3337⟩,⟨Z593,(R u85 Z1475 85),Z2421,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,Z790,Z1830,Z2689⟩,⟨⟨Z288,Z3992,Z288,Z288⟩,Z1020,(R u101 Z1987 101),Z2910⟩,⟨⟨Z498,Z4098,Z498,Z498⟩,(R u32 Z1197 32),(R u101 Z2311 101),Z3439⟩,⟨Z648,(R u91 Z1596 91),Z2475,Z3712⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3927,(R u65 Z126 65),(R u65 Z126 65)⟩,Z818,Z1867,(R u62 Z2764 62)⟩,⟨⟨Z346,Z4009,Z346,Z346⟩,(R u85 Z1060 85),Z2025,(R u122 Z3091 122)⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1288,Z2359,Z3514⟩,⟨Z705,Z1723,(R u122 Z2581 122),Z3763⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,Z901,(R u101 Z1898 101),Z2813⟩,⟨⟨Z404,Z4031,Z404,Z404⟩,(R u21 Z1086 21),Z2050,(R u127 Z3295 127)⟩,⟨⟨(R u91 Z554 91),Z4142,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2391,Z3570⟩,⟨Z734,Z1756,Z2650,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,Z777,Z1800,Z2676⟩,⟨⟨Z189,Z3974,Z189,Z189⟩,(R u91 Z971 91),(R u101 Z1941 101),(R Z2885 u64 64)⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,(R u85 Z1166 85),Z2188,Z3351⟩,⟨Z612,Z1543,(R u127 Z2427 127),Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3910,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z794 32),(R Z1842 u44 44),Z2693⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,Z1033,(R u101 Z1997 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z502,Z4106,Z502,Z502⟩,(R u32 Z1202 32),Z2330,Z3460⟩,⟨Z657,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2484 u108 108),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,Z830,(R u37 Z1874 37),(R u62 Z2770 62)⟩,⟨⟨Z366,Z4017,Z366,Z366⟩,(R u85 Z1065 85),Z2030,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z538 u27 27),Z4126,(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2370,Z3521⟩,⟨Z715,Z1729,Z2626,Z3780⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,Z920,(R u37 Z1906 37),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1106 85),Z2054,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u91 Z558 91),Z4148,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1422 91),(R Z2406 u63 63),Z3615⟩,⟨Z745,Z1760,Z2654,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z762,Z1770,Z2659⟩,⟨⟨Z177,Z3958,Z177,Z177⟩,Z926,(R u37 Z1911 37),Z2855⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,(R u85 Z1111 85),Z2059,Z3322⟩,⟨⟨(R Z586 u28 28),Z4155,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u91 Z1430 91),Z2413,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,Z782,Z1812,Z2681⟩,⟨⟨Z258,Z3981,Z258,Z258⟩,Z989,(R u37 Z1961 37),Z2894⟩,⟨⟨Z486,Z4091,Z486,Z486⟩,(R u85 Z1171 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3417⟩,⟨(R Z617 u108 108),Z1553,(R (R Z2456 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,Z805,Z1848,Z2699⟩,⟨⟨(R Z323 u5 5),Z4001,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1038,Z2017,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z508,Z4111,Z508,Z508⟩,Z1220,Z2342,Z3495⟩,⟨(R Z670 u69 69),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2553,Z3755⟩⟩,⟨⟨⟨Z149,Z3936,Z149,Z149⟩,Z883,(R u101 Z1889 101),Z2795⟩,⟨⟨Z391,Z4024,Z391,Z391⟩,(R u85 (R Z1075 u69 69) 85),Z2043,(R u127 Z3247 127)⟩,⟨⟨(R u91 Z544 91),Z4133,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u122 Z1330 122),(R Z2380 u126 126),Z3546⟩,⟨Z720,Z1749,(R (R Z2642 u113 113) u123 123),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z770,Z1774,Z2663⟩,⟨⟨Z181,Z3967,Z181,Z181⟩,Z933,(R u101 Z1933 101),Z2872⟩,⟨⟨Z469,Z4079,Z469,Z469⟩,(R u21 Z1131 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3328⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1446 u96 96),Z2417,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,Z786,Z1818,Z2685⟩,⟨⟨Z285,Z3989,Z285,Z285⟩,(R Z1013 u28 28),(R u37 Z1972 37),Z2907⟩,⟨⟨Z492,Z4095,Z492,Z492⟩,(R u32 Z1191 32),(R u37 Z2278 37),Z3434⟩,⟨Z622,(R u91 Z1591 91),(R (R Z2461 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,Z812,Z1857,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z335,Z4006,Z335,Z335⟩,(R u21 Z1046 21),Z2021,Z3052⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R Z1229 u96 96),(R u62 Z2348 62),Z3509⟩,⟨(R Z697 u30 30),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u49 49) u58 58),Z3760⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,Z898,(R u101 Z1894 101),(R Z2804 u126 126)⟩,⟨⟨Z401,Z4028,Z401,Z401⟩,(R u21 Z1080 21),Z2047,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z548 91),Z4137,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1375 91),Z2386,Z3566⟩,⟨Z724,Z1753,Z2647,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z774,Z1797,Z2667⟩,⟨⟨Z185,Z3971,Z185,Z185⟩,(R Z962 u27 27),(R u101 Z1938 101),(R Z2881 u64 64)⟩,⟨⟨Z473,Z4083,Z473,Z473⟩,(R u85 Z1156 85),(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨Z596,(R u85 Z1481 85),(R u127 Z2424 127),Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z791 32),Z1837,Z2690⟩,⟨⟨Z289,Z3993,Z289,Z289⟩,Z1022,(R u101 Z1988 101),Z2911⟩,⟨⟨Z499,Z4103,Z499,Z499⟩,(R u32 Z1199 32),(R u101 Z2317 101),Z3454⟩,⟨Z650,(R u127 (R u91 Z1597 91) 127),Z2477,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z821,(R Z1868 u108 108),Z2766⟩,⟨⟨(R Z349 u69 69),Z4010,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1061 85),Z2026,(R u122 Z3093 122)⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2362,Z3515⟩,⟨Z706,Z1724,(R Z2590 u113 113),Z3764⟩⟩,⟨⟨⟨Z160,Z3949,Z160,Z160⟩,Z904,(R u101 Z1901 101),(R Z2832 u63 63)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,(R u85 Z1103 85),Z2051,(R u127 Z3296 127)⟩,⟨⟨(R u91 Z555 91),Z4143,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2395,Z3608⟩,⟨Z736,Z1757,Z2651,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,Z778,Z1801,Z2677⟩,⟨⟨Z191,Z3975,Z191,Z191⟩,Z972,Z1957,Z2887⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,(R u85 Z1167 85),(R (R Z2192 u41 41) u44 44),Z3372⟩,⟨(R Z613 u108 108),(R (R Z1548 u96 96) u126 126),(R u127 Z2428 127),Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,Z795,(R Z1843 u44 44),Z2695⟩,⟨⟨(R Z298 u69 69),Z3997,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1034,(R u101 Z2000 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,Z1205,(R u62 Z2332 62),Z3462⟩,⟨Z660,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2485,Z3733⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),(R u62 Z2771 62)⟩,⟨⟨Z369,Z4020,Z369,Z369⟩,(R u85 Z1066 85),Z2031,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z539,Z4127,Z539,Z539⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2373,Z3522⟩,⟨Z716,Z1732,Z2627,Z3782⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,Z921,(R u37 Z1907 37),(R u127 Z2841 127)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1107 85),Z2055,Z3317⟩,⟨⟨Z560,Z4149,Z560,Z560⟩,(R u91 Z1423 91),(R Z2408 u63 63),Z3616⟩,⟨Z746,Z1761,Z2655,Z3856⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
