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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353669906516) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 123709890928797) (lf 3277119)) (node (lf 92919001391241) (lf 12416524441) (lf 7449927719) (lf 3162479)) (node (lf 10256777031044682629126) (lf 8486430125394151096454) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 53328528793625) (lf 62127843434513) (lf 140754603065534) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 139653010145376) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 69825498701855) (lf 3342663)) (node (lf 87420906365063) (lf 12819226783) (lf 62129454243913) (lf 3506553)) (node (lf 14429642887) (lf 1044945627757707400) (lf 8855513644349823500462) (lf 1925276)) (node (lf 123705863938193) (lf 132505178595473) (lf 3252619) (lf 14228553812))) (node (node (node (lf 4764917767) (lf 17046683755) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 122610245099679) (lf 3342673)) (node (lf 10134659219) (lf 55530505183301) (lf 128108608659625) (lf 9663963152)) (node (lf 87421711769747) (lf 5436448837) (lf 9445818464107210014896) (lf 131951999451166)) (node (lf 99517145063557) (lf 51132995510293) (lf 3178773) (lf 15033172035))) (node (node (lf 40133852209157) (lf 132503030800529) (lf 1153045214564942032) (lf 3490145)) (node (lf 117108525703317) (lf 1630279) (lf 9150634525732254580904) (lf 10470227992)) (node (lf 52231030431767) (lf 7449731143) (lf 843863) (lf 15033172003)) (node (lf 15503515783) (lf 6376104027) (lf 3227941) (lf 117661166649416)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 876591) (lf 1008927827197329564) (lf 3440961)) (node (lf 7379454317793297612932) (lf 136901614182553) (lf 128108608413863) (lf 3408241)) (node (lf 87421443301511) (lf 12101532530700077023300) (lf 62129856897103) (lf 1277987)) (node (lf 2214797329) (lf 53331750395921) (lf 141304358969585) (lf 117659019165736))) (node (node (node (lf 10000343173) (lf 131956697071716) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 105784551419033653416149022) (lf 3490121)) (node (lf 927837191354310790) (lf 1144019321196232862) (lf 62129454227529) (lf 3391869)) (node (lf 1261025489527685140) (lf 876623) (lf 62129856946257) (lf 10940039198)) (node (lf 1335331) (lf 132506252353741) (lf 3326211) (lf 15436513382))) (node (node (node (lf 10134560903) (lf 139654620758136) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 140202699579551) (lf 3490133)) (node (lf 1220629) (lf 55531042021381) (lf 136904835915977) (lf 9664225296)) (node (lf 981886983952621714) (lf 14027432133) (lf 9445818463007429755056) (lf 11275624488)) (node (lf 8412490009117514285188) (lf 1531274456545656852) (lf 3227927) (lf 15435874371))) (node (node (lf 40134926082057) (lf 101167217803412) (lf 1153045214564843680) (lf 3424613)) (node (lf 99516339626117) (lf 56629748359175) (lf 893035) (lf 92369177608216)) (node (lf 122606352326811) (lf 14966989007) (lf 16712016057) (lf 15435874339)) (node (lf 10920688686960707141640) (lf 14967070875) (lf 3408169) (lf 13422649416)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 53332690034775) (lf 3547567)) (node (lf 95118293082253) (lf 1564735) (lf 127558852591782) (lf 3506545)) (node (lf 118207768879239) (lf 114912455614661) (lf 110620845065368920025317422) (lf 1278019)) (node (lf 88521357631641) (lf 62128917192721) (lf 141304291852528) (lf 11275165736))) (node (node (node (lf 11074117765) (lf 15772467302) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 123710025195679) (lf 3244363)) (node (lf 6493974569610265067656) (lf 175926021586976) (lf 57731139051561) (lf 3506557)) (node (lf 84122774184073) (lf 1794253) (lf 13577312605488510992432) (lf 109961766567966)) (node (lf 1368227) (lf 123709085524113) (lf 3514795) (lf 16644472952))) (node (node (lf 11208417415) (lf 62125695639569) (lf 1843297) (lf 3162463)) (node (lf 1243039678052057092) (lf 125907840344261) (lf 132506789388457) (lf 117657408552976)) (node (lf 720662262378037388) (lf 15906611405) (lf 1876181) (lf 1335363)) (node (lf 56628003282983) (lf 1540282755446259734) (lf 3408153) (lf 1925315))) (node (node (lf 110511187370119) (lf 12819161239) (lf 59930430971941) (lf 3359079)) (node (lf 7822230220957683957892) (lf 127007486189767) (lf 1941613) (lf 109961363914776)) (node (lf 122606218076303) (lf 13893165199) (lf 25502253148) (lf 1925283)) (node (lf 10920940892388331913224) (lf 6510321755) (lf 3522857) (lf 139651399532616)))) (node (node (node (node (lf 1597587) (lf 15033262176) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 69825498701911) (lf 3293509)) (node (lf 112710479093893) (lf 1432213954964602910) (lf 62129454243941) (lf 3408249)) (node (lf 14429642899) (lf 128106595147913) (lf 140203907735759) (lf 14362574934)) (node (lf 123705863954585) (lf 123709085573321) (lf 3162371) (lf 139649252048936))) (node (node (node (lf 7231862348606289805445) (lf 16107044971) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 140202833862863) (lf 3211601)) (node (lf 7674638256168252850312) (lf 1614019) (lf 66527500509225) (lf 3408255)) (node (lf 828746454143238280) (lf 1925327) (lf 141303419363505) (lf 125354929586206)) (node (lf 1315106069256880132) (lf 8265082710607389065360) (lf 3326221) (lf 14227767363))) (node (node (lf 22541666164743) (lf 132503030849681) (lf 1585320401457250336) (lf 3375457)) (node (lf 99516339626131) (lf 7822338331541218279556) (lf 136905372803241) (lf 15771762704)) (node (lf 990878240020267148) (lf 5436465223) (lf 991335) (lf 14227767331)) (node (lf 11342766215) (lf 14430027926) (lf 3522841) (lf 16644595832))) (node (node (lf 110510650499205) (lf 12752044182) (lf 1603338648727093284) (lf 3178861)) (node (lf 17044108140551) (lf 127008023109831) (lf 7315693645) (lf 125354526933016)) (node (lf 8191210140627843072142) (lf 62127843434569) (lf 141304358887615) (lf 16644333688)) (node (lf 128105521225897) (lf 6510321741) (lf 3260715) (lf 126458065109076))))) (node (node (node (node (node (lf 286725) (lf 139652204838996) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 123709890863261) (lf 3350935)) (node (lf 110511187435657) (lf 16711622825) (lf 61029808136231) (lf 3211631)) (node (lf 87421443301523) (lf 1646665) (lf 1067481769849749676) (lf 136349643374616)) (node (lf 2214846481) (lf 53331750395977) (lf 140754602934462) (lf 13087604776))) (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 69825364451359) (lf 3408201)) (node (lf 113809185431687) (lf 17114325167) (lf 66527500755017) (lf 3539321)) (node (lf 7895918115861830975622) (lf 1044949476249747592) (lf 9372026984762365821102) (lf 16107405424)) (node (lf 123705863905425) (lf 123709085556937) (lf 3260675) (lf 14362771542))) (node (node (node (lf 4765048839) (lf 17047576702) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 140202699612319) (lf 3391829)) (node (lf 10403094675) (lf 55531042054213) (lf 136905372803303) (lf 10939924496)) (node (lf 102815008792731) (lf 6241787981) (lf 8892402629997261095088) (lf 136350046027806)) (node (lf 125905424130181) (lf 186923151433796) (lf 3277077) (lf 15033983072))) (node (node (lf 22541666230281) (lf 797232803100295312) (lf 1013431976714698912) (lf 3514795)) (node (lf 99516071190661) (lf 47834058006599) (lf 9150666052579047833768) (lf 86871619387416)) (node (lf 86440483642843358226989070) (lf 7449862223) (lf 2039929) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 1558297154291458074) (lf 3309861) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 14362173526) (lf 1204357) (lf 1204357)) (lf 163834346455074) (lf 995415378645057692) (lf 3473729)) (node (lf 147339658502148) (lf 1116994424494424216) (lf 131407143297191) (lf 3441009)) (node (lf 10671562903) (lf 12101532526851584983048) (lf 62129856897071) (lf 1335452)) (node (lf 53328528744465) (lf 62128917192777) (lf 141304358969569) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 136354743648356) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 105785658223678075989245982) (lf 3539273)) (node (lf 82208726765350394861289480) (lf 516145) (lf 62129454227497) (lf 3416479)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 62129856716849) (lf 92369580261406)) (node (lf 303139) (lf 123709085556881) (lf 3350935) (lf 1474667))) (node (node (lf 11208302727) (lf 7583703087) (lf 140202699514015) (lf 3539285)) (node (lf 46730922074131) (lf 97926090784102505085681668) (lf 136904835915945) (lf 13087408144)) (node (lf 121506572230797) (lf 14832771277) (lf 2040037) (lf 1474595)) (node (lf 8412526040113556504708) (lf 120960574849172) (lf 3277079) (lf 15436636262))) (node (node (lf 84122371432583) (lf 12819308711) (lf 1153045214430625952) (lf 3457381)) (node (lf 117108525670533) (lf 98530627489893313900199942) (lf 909419) (lf 12080840728)) (node (lf 87421577519247) (lf 16040730831) (lf 141303956185273) (lf 15436374118)) (node (lf 10920940892388331929636) (lf 122060556427418) (lf 3424553) (lf 15772221512)))) (node (node (node (node (lf 1335431) (lf 139652339056726) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 69825498701915) (lf 3178821)) (node (lf 112710479126669) (lf 4228243487) (lf 1071984270166769830) (lf 3539313)) (node (lf 14429659287) (lf 110514274869385) (lf 110621361578709332567638062) (lf 1597596)) (node (lf 88521357631633) (lf 101553310987325458780586000) (lf 141304291852512) (lf 15771959336))) (node (node (node (lf 13221601413) (lf 131956831289446) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 123710025162959) (lf 3293515)) (node (lf 7674566190327676371080) (lf 1597507) (lf 66528037642313) (lf 3539325)) (node (lf 6789122479188201341064) (lf 1925325) (lf 13577312605488242360368) (lf 116558836432926)) (node (lf 1351717) (lf 132505178546321) (lf 3547567) (lf 17047126142))) (node (node (lf 13355901063) (lf 7583703057) (lf 1585320401457348688) (lf 3211615)) (node (lf 86321931657363) (lf 112713432342661) (lf 136904835899593) (lf 123154966773776)) (node (lf 8117288054694580748428) (lf 14832738445) (lf 1876149) (lf 1597603)) (node (lf 56627600613383) (lf 122609976533143) (lf 3424537) (lf 16107044931))) (node (node (lf 110512261111943) (lf 12752191654) (lf 59930162274341) (lf 3408231)) (node (lf 1237015) (lf 127008023060679) (lf 7584194661) (lf 116558433779736)) (node (lf 8191075032088930599054) (lf 16040714383) (lf 2089087) (lf 16107044899)) (node (lf 92919941079177) (lf 6241869909) (lf 3162411) (lf 117661971955796)))) (node (node (node (node (lf 873787397950718084) (lf 15772418144) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 53332690001951) (lf 3342661)) (node (lf 112711552966797) (lf 12819325087) (lf 66527500755045) (lf 3424633)) (node (lf 10671546503) (lf 1044949476249747652) (lf 140203773452495) (lf 15033663584)) (node (lf 123705863954577) (lf 114912858284177) (lf 3187075) (lf 1474627))) (node (node (node (lf 1105927) (lf 16108052592) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 123710025097375) (lf 3244369)) (node (lf 7674638256168252833928) (lf 1630403) (lf 132506789404901) (lf 83572547584016)) (node (lf 828750302635278472) (lf 1794243) (lf 141303419314353) (lf 126454441230366)) (node (lf 99517413531813) (lf 8855378520966094717072) (lf 3162383) (lf 14228676692))) (node (node (lf 40133852209159) (lf 97318390276241) (lf 1585320401323032608) (lf 3408225)) (node (lf 117108525670547) (lf 8412634141899923931268) (lf 132506789159081) (lf 131951059927056)) (node (lf 990879889489035404) (lf 6376005711) (lf 991319) (lf 14228414548)) (node (lf 15503532199) (lf 122060220711062) (lf 3293467) (lf 17046683715))) (node (node (lf 92919001325701) (lf 12416622761) (lf 13134568226422339960868) (lf 3244397)) (node (lf 47830836387863) (lf 127007486173319) (lf 13429734148749317144652) (lf 126454038577176)) (node (lf 1318945) (lf 44535523123217) (lf 141304358756543) (lf 17046683683)) (node (lf 128105521160329) (lf 6241820749) (lf 3309867) (lf 14227955796))))) (node (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (lf 8560118009301034123400) (lf 121510330736797) (lf 3375425)) (node (lf 110512261243017) (lf 16711622809) (lf 13208364209916567142438) (lf 3285391)) (node (lf 10268893331) (lf 44535120453701) (lf 1957999) (lf 139648178307096)) (node (lf 53328528793617) (lf 62127843418185) (lf 1153061708313116862) (lf 109962437656616))) (node (node (node (lf 4630683653) (lf 15301697636) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 69825364353055) (lf 3424585)) (node (lf 96217938927759) (lf 17114325151) (lf 66527500754985) (lf 3187075)) (node (lf 1253401) (lf 1044949476249731208) (lf 9372022478413690945710) (lf 16644276344)) (node (lf 725166411895472272) (lf 132505178579145) (lf 3293443) (lf 15033860192))) (node (node (node (lf 79187223900077411688054791) (lf 136355548954736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450033) (lf 140202699579599) (lf 3424597)) (node (lf 10403111059) (lf 46734143692805) (lf 132506789404873) (lf 92368640737296)) (node (lf 120407194837147) (lf 7315529805) (lf 9445818464107209818288) (lf 139648580960286)) (node (lf 99517413499013) (lf 186923151433748) (lf 3293461) (lf 15301640259))) (node (node (lf 40133852274697) (lf 1080961229026328744) (lf 1153045214564941984) (lf 3539297)) (node (lf 117108257235077) (lf 56630687899719) (lf 9150666052578913616040) (lf 10200834072)) (node (lf 86441664369572614550798358) (lf 7449731087) (lf 25233924200) (lf 15301640227)) (node (lf 1384489) (lf 14967087323) (lf 3326245) (lf 125357748158536)))) (node (node (node (node (lf 1335429) (lf 15772336214) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 1008927826794610844) (lf 3506497)) (node (lf 86321394720901) (lf 12819325083) (lf 130857454854342) (lf 3457393)) (node (lf 118208171548823) (lf 12101532530700077023240) (lf 69826572574767) (lf 11275567144)) (node (lf 6509830169) (lf 53331750363153) (lf 141304358904033) (lf 125355600674856))) (node (node (node (lf 13221568645) (lf 139653278580836) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 123710025195735) (lf 3162443)) (node (lf 82209907429036952849072136) (lf 516129) (lf 66527500738633) (lf 3441021)) (node (lf 1261025489527685128) (lf 1695949) (lf 62129722695761) (lf 12080889886)) (node (lf 319523) (lf 132505178579089) (lf 3416479) (lf 1925300))) (node (node (lf 13355786375) (lf 3288670225) (lf 8265145767599913156766) (lf 3359063)) (node (lf 46730922074117) (lf 97926681079912863791333380) (lf 128108608430249) (lf 109960827043856)) (node (lf 121506840682645) (lf 14832738501) (lf 2040021) (lf 1474723)) (node (lf 1368103) (lf 1761367) (lf 3293463) (lf 1925187))) (node (node (lf 110510650499207) (lf 12819308695) (lf 1876069) (lf 3506533)) (node (lf 117110136348821) (lf 98531217821735768159698950) (lf 1941739) (lf 10201096216)) (node (lf 105014032031895) (lf 14966972615) (lf 140754200363192) (lf 1925155)) (node (lf 10920940888539839889416) (lf 1810525) (lf 3457321) (lf 131954818023496)))) (node (node (node (node (lf 1597575) (lf 125359358771296) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 53332690034719) (lf 3195205)) (node (lf 112711552868493) (lf 8523341871) (lf 130857387475110) (lf 3252619)) (node (lf 10671546515) (lf 128107132035271) (lf 110621361574202983892762670) (lf 13423050824)) (node (lf 123705863954589) (lf 101553901283135817486237712) (lf 141304291786976) (lf 131952670539816))) (node (node (node (lf 13221666949) (lf 136354877866086) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 140202833862871) (lf 3342667)) (node (lf 7674638247921714299016) (lf 565315) (lf 66528037642281) (lf 3359103)) (node (lf 720660063086346376) (lf 1695939) (lf 13577312604388730732592) (lf 117658348077086)) (node (lf 55528088969221) (lf 132506252353681) (lf 3358983) (lf 13422362691))) (node (node (lf 13356032135) (lf 97318524493969) (lf 1585320401457348640) (lf 3318163)) (node (lf 99516071190675) (lf 117111478853765) (lf 128108474212521) (lf 125353990062096)) (node (lf 990879889489084564) (lf 15906480269) (lf 1745077) (lf 13422362659)) (node (lf 10847144907794593103878) (lf 14899929286) (lf 3473689) (lf 16107724912))) (node (node (lf 84122371432581) (lf 12752191638) (lf 1603340847951945796) (lf 3506535)) (node (lf 17044108140563) (lf 118210990497927) (lf 62129722662989) (lf 117657945423896)) (node (lf 8191210140627843104918) (lf 1712209) (lf 69826438225983) (lf 16107462768)) (node (lf 101716705222823) (lf 53332555767885) (lf 3195179) (lf 123159530176596)))) (node (node (node (node (lf 1089541) (lf 131956428636256) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 69825498701903) (lf 3162439)) (node (lf 918828892453707908) (lf 17114325179) (lf 57731273498665) (lf 3449251)) (node (lf 118208171532423) (lf 936859236700815496) (lf 140203773452463) (lf 15302099044)) (node (lf 88521223381137) (lf 132506252353743) (lf 3195139) (lf 1597620))) (node (node (node (lf 1543626759) (lf 16643981419) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 140202833862815) (lf 3260753)) (node (lf 1543675923) (lf 1613893) (lf 136904835916005) (lf 10470162448)) (node (lf 828750302635262088) (lf 1053962173398220994) (lf 141303419117745) (lf 10604077086)) (node (lf 95119098552453) (lf 8855446076609906966672) (lf 3457297) (lf 14362001475))) (node (node (lf 40134925950983) (lf 132503030833321) (lf 141302345490593) (lf 3440993)) (node (lf 86321931657349) (lf 8412670170696942895236) (lf 136904835670185) (lf 136349106503696)) (node (lf 1302559) (lf 7449747535) (lf 1040487) (lf 14362001443)) (node (lf 127004935774343) (lf 122060220711062) (lf 3522847) (lf 17047249022))) (node (node (lf 110511187370117) (lf 12416622745) (lf 1062977070777794724) (lf 3309933)) (node (lf 47830433718279) (lf 127008023044231) (lf 132507057823917) (lf 10201423896)) (node (lf 18144022437905) (lf 62128917192783) (lf 140203773386943) (lf 17046986878)) (node (lf 6789194545579406164104) (lf 123709890977949) (lf 3326251) (lf 15772319828))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 1008927827197329612) (lf 3408193)) (node (lf 7379382255801213173892) (lf 101716973658265) (lf 131407277777095) (lf 3342703)) (node (lf 118207768879251) (lf 44535120437257) (lf 69826572574823) (lf 10604478494)) (node (lf 6509830175) (lf 62128917192781) (lf 140203706269886) (lf 116559507521576))) (node (node (node (lf 9463472261) (lf 15772450916) (lf 9463472261) (lf 9463472261)) (lf 1062946280693858444) (lf 105785658228184424664186958) (lf 3457353)) (node (lf 113810124972175) (lf 140200551768223) (lf 66528037642341) (lf 3219847)) (node (lf 13745439023113) (lf 745549) (lf 1974385) (lf 17046929534)) (node (lf 1008894837821505680) (lf 114912724066449) (lf 3318163) (lf 15302295652))) (node (node (node (lf 9597689991) (lf 139654083887216) (lf 9597689991) (lf 9597689991)) (lf 3288719401) (lf 122609976598687) (lf 3473749)) (node (lf 84672462880915) (lf 55531042086981) (lf 132506789404841) (lf 12080775184)) (node (lf 102814874558611) (lf 7315497029) (lf 9445818464106941382832) (lf 11274616867)) (node (lf 125905692565637) (lf 186922681532436) (lf 3211543) (lf 15302418532))) (node (node (lf 40134926016521) (lf 12416622741) (lf 9445746397716005126304) (lf 3391845)) (node (lf 117110136316053) (lf 47833655336967) (lf 1925227) (lf 10939990040)) (node (lf 86441664369572614550765582) (lf 14027448519) (lf 17249018041) (lf 15302156388)) (node (lf 26940786647049) (lf 14832853147) (lf 3227943) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 131955757547606) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1826911) (lf 3522881)) (node (lf 95117487743109) (lf 12752216218) (lf 130857454854310) (lf 3482023)) (node (lf 10268893319) (lf 12101532530700077006856) (lf 69826438094895) (lf 1474716)) (node (lf 6509830161) (lf 62127843385361) (lf 141303956250849) (lf 126455112319016))) (node (node (node (lf 10000375941) (lf 15435915366) (lf 10000375941) (lf 10000375941)) (lf 4228243471) (lf 140202833862875) (lf 3195211)) (node (lf 97316511015053) (lf 401441) (lf 66527500738601) (lf 3473789)) (node (lf 1261025489527668744) (lf 1679555) (lf 13577312605488510992464) (lf 13087522846)) (node (lf 1351843) (lf 132506252353737) (lf 3449251) (lf 16107602032))) (node (node (lf 11208351879) (lf 7583703081) (lf 9371954918371161129118) (lf 3391835)) (node (lf 1243006692703223812) (lf 117111747322053) (lf 132506789388489) (lf 116557896908816)) (node (lf 121506572181645) (lf 15906480325) (lf 2039989) (lf 1597475)) (node (lf 25841275035655) (lf 52232641372183) (lf 3375385) (lf 1597547))) (node (node (lf 92919001325703) (lf 12416508055) (lf 59930430971973) (lf 3539301)) (node (lf 7822122132367603810436) (lf 118211393167559) (lf 1958123) (lf 13087473688)) (node (lf 105014032031887) (lf 16040714439) (lf 893021) (lf 1335403)) (node (lf 10920940892388331929608) (lf 53332555817045) (lf 3506473) (lf 136352864600136)))) (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 53332690001999) (lf 3227973)) (node (lf 95118293049477) (lf 8523341855) (lf 1908841) (lf 3375481)) (node (lf 118208171532435) (lf 114912455614601) (lf 140203907735783) (lf 14228357204)) (node (lf 88521357598865) (lf 101553901350691461298487312) (lf 141303889133792) (lf 136350717116456))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 123710025162911) (lf 3178833)) (node (lf 7674638256168252850316) (lf 581699) (lf 62129453998121) (lf 3383707)) (node (lf 828750302635278484) (lf 1794255) (lf 132507192074449) (lf 123155906297886)) (node (lf 1315073083908046852) (lf 8855446076609906966728) (lf 3383707) (lf 13423370312))) (node (node (lf 1122313) (lf 132503030849705) (lf 12986944728738600452128) (lf 3342687)) (node (lf 117108257235091) (lf 125907571875973) (lf 136905372803273) (lf 126453501706256)) (node (lf 990879889489084556) (lf 8707854109071898083468) (lf 1040505) (lf 13423108168)) (node (lf 11745435815) (lf 14899929238) (lf 3490073) (lf 16643981379))) (node (node (lf 92918464454789) (lf 12349390998) (lf 1603340847951945764) (lf 3539303)) (node (lf 47830433718291) (lf 127007083520135) (lf 7584194637) (lf 123155503644696)) (node (lf 8191210140627843104910) (lf 53331750412361) (lf 1720444884026638398) (lf 16643981347)) (node (lf 128105521160357) (lf 6510321749) (lf 3244331) (lf 125358553464916)))) (node (node (node (node (lf 1409359877) (lf 136354475212896) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 53332689936415) (lf 3211591)) (node (lf 9961593105863934074886) (lf 140200551866527) (lf 66528037642343) (lf 3473785)) (node (lf 14429708439) (lf 8560226109437932765320) (lf 140203773255855) (lf 15436316774)) (node (lf 123705863938201) (lf 123709085573265) (lf 3227907) (lf 13423247432))) (node (node (node (lf 2617434119) (lf 16644923512) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 140202699612375) (lf 3293521)) (node (lf 1812111379) (lf 46734412161093) (lf 128108608659657) (lf 86871082516496)) (node (lf 155033153003538) (lf 1679437) (lf 9445818464107210014928) (lf 15771877406)) (node (lf 125905692598437) (lf 1744981) (lf 3522833) (lf 14362894422))) (node (node (lf 22541666164741) (lf 132503030833297) (lf 141302345474257) (lf 3473761)) (node (lf 99516339658901) (lf 8412670172895966150788) (lf 9150666052579048063144) (lf 139647641436176)) (node (lf 34636696838159) (lf 6375989319) (lf 1040471) (lf 14362632278)) (node (lf 15503581351) (lf 1794139) (lf 3178789) (lf 116561655005256))) (node (node (lf 110512261111941) (lf 16711622837) (lf 1892455) (lf 3342701)) (node (lf 47830836371463) (lf 7896134315035445444742) (lf 132507057627309) (lf 15771828248)) (node (lf 2214846489) (lf 53331750412305) (lf 140754603065566) (lf 12080971816)) (node (lf 8560118009301034123428) (lf 123709890928845) (lf 3211583) (lf 131955623329876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e2e9869d0cb9 0x213607481c504d1 0x3a4427c1c104d1 0x214e111815090a3) (w 0x16be2d786ad0ae1 0x2156038807d0035 0xf42333c6ab0ccd 0x4b42e785b70c9a)) (q (w 0x216620d83d090af 0x193242dc44507a9 0x1aac354485d8d6e 0x21862b8865b10bf) (w 0x4341eb486388aa 0x219e35b86b490cb 0x21a60a080d902a1 0x40e08181090035))) (q (q (w 0x21ae21982ef07b5 0x2162436c85f0d11 0x1a9c317485981f6 0x21c635b865890df) (w 0x1ecc439c44907ad 0x15b243ac7a30e5a 0xa9413a487789ba 0x21ee355864290f3)) (q (w 0x21c4326487d8cb6 0x21fe0ed849090e3 0xbcc248488185e6 0x1bc444086e89107) (w 0x1982442c6fb0dea 0x133444248878cc6 0x221637d86f10dd2 0x1912444c2f307b1)))) (q (q (q (w 0x10dc1eb488b8d3a 0x223e17a83da911b 0x1adc3024891886a 0x225624d88149127) (w 0x1c5a44bc4d70ad9 0x173244cc70f01ce 0x195431945a78b4e 0x1736105832b0bf6)) (q (w 0x1e7a44dc1d904ed 0x6a44ec7ef0a9e 0x6ec134489f85ea 0x82c2d585fc9143) (w 0x228e14882b08bfb 0x1722452c44910c9 0x3843d045c98d2a 0x1dfa44cc89901be))) (q (q (w 0xc8a453c27d0502 0x86a1a4c3210692 0x1f6400d48a9843a 0x1a3c32347d98ef2) (w 0x21f422d48ab8cd6 0x22be0ed8492915b 0x1ad2458c29d0435 0x198c32446b59126)) (q (w 0x224e15d889e8c93 0x182444fc69d0d35 0x19c635b86709167 0x8122fdc5fb0415) (w 0x14fa45ac4cd03ba 0x76c13b434f869e 0x1ca4397801a916f 0x43408881070e5f))))) (q (q (q (q (w 0x1efc08187349173 0x9da45cc8b90ebe 0x41400d48bb8362 0x9fc37548bd821e) (w 0x34c00d48bf850a 0x37409e48c181ba 0x41445e88551187 0x4dc0698854917b)) (q (w 0x1b3a42ac8bd0276 0x1a7430448bd849a 0x61c37148c58bd6 0x232634e8624918f) (w 0x116418688cb8cba 0x233e03386ba919b 0x17dc468c6950b3d 0x1a742f548d3800e))) (q (q (w 0x1c46886308bd7 0x1a5431848d18656 0x235e2a786ea91ab 0x16a246cc87d0785) (w 0x190c1e145a98b56 0x236e31185ab8b5a 0x116a46ec18d08a9 0x13fc19e48df8716)) (q (w 0xaec2a3854106ce 0x238e135858091c3 0x23962a382210a7d 0x60442c887108a9) (w 0x1224471856c90b3 0x239428148e38916 0x93c0f748e78a7e 0x23ae331862891d3)))) (q (q (q (w 0x1e822ecc5b30bb1 0x23be2a788ed8a9a 0x13c427985410f5d 0x23ce16183c291e3) (w 0x1a445c88b0d59 0xc2a2cfc5a10b3e 0x236c18545a18962 0x23de03484b111eb)) (q (w 0x5d247cc4f10ae1 0x9140f748fb8286 0x1aa42f7857111e2 0x188c31485ad0b62) (w 0x1a425882c30616 0x153c2a5877f0f4e 0x122c24481cd05c2 0x235c47781db07ee))) (q (q (w 0x18a62af87a28b63 0x153c44e87b305e6 0x18c096489d8ac6 0x238c2d8889c91df) (w 0x168603485a08b63 0x188c3bf879f0f4e 0x22761e186430b5a 0x23c63cf82c30f4d)) (q (w 0x15c247ec3f70785 0x153c47848ff868e 0x17c2480c2f30a96 0xb8444e45b38b66) (w 0xfdc2a582f31202 0x17c646b854f03b6 0x82a44ec1430435 0x232c22d48d391a6)))))) (q (q (q (q (q (w 0x16b432183c49203 0xc22481c65b0c87 0x17dc10549058716 0x16be2d786448bef) (w 0xcaa322c4b11051 0x1a3c34646318c62 0x116c29a865f0d1b 0x16b43548570920f)) (q (w 0x116c46583088b5b 0x1aa61c582c30952 0x232e16184a90611 0xf1a484c0f307ad) (w 0x199c311490b8586 0x243e0158088921b 0x56a313c68f0c4d 0x18241584911811a))) (q (q (w 0x245613f82749227 0x1a48bc87b0ba1 0x5d22ccc59b0b32 0x190c2e8459b8282) (w 0x1a3c2f64643825e 0xf4248cc5d50bdb 0x21e4326891b81e6 0x216432c872d0b6e)) (q (w 0xa9439645b788aa 0x103c20d85870c9b 0x6342af87b30b6e 0x153c1fb848b05c2) (w 0x16de2a787a30ace 0x21661e289170251 0x235a48ec4430b0d 0x16c62d885f10b6e)))) (q (q (q (w 0x18242dbc69d0ba5 0x17c615881290ba7 0x177a46bc55f0f65 0x153c3d0491f8d4a) (w 0xa942c345b18b62 0x159e2b382749243 0x2da2d8c54d0b61 0x21c422c49238122)) (q (w 0x97c05b492587a2 0x24a60a080c6924f 0x2ca495c58911ad 0x51c154492d80ea) (w 0x64409b492f8282 0x30c0b948c19182 0x24c606483c48187 0x2152499c4f30ae1))) (q (q (w 0x21bc3294855850a 0x24d6215886f8656 0x2152496c08d1259 0x5ca42ac2bb0362) (w 0x24b400d81030282 0xaec1b6836706e2 0x40c42a82fe8207 0x5ce08588788207)) (q (w 0x1aa242ac11307ad 0x22943d3872d030e 0x1e7c2c487af0a96 0x22fa354c3f70a9e) (w 0x230438748a5824a 0x236422a48c1821a 0x23043968421030e 0x6c4452854b11e2))))) (q (q (q (q (w 0x1ecc1fb80550576 0x23b417086a90a9e 0x1aa62d882f30a9e 0x1cb438781030d8d) (w 0x6c40bd8187031e 0x24ca081c0550576 0x152c33187a70d62 0x19861fb84550cc2)) (q (w 0x103c2af85870f65 0x15343d081030cc2 0x106c39682a50f46 0x16243d781030cc2) (w 0x1e84245855f0f66 0x1aa43d185b10a9a 0xa142b641038a9e 0x40c2d884890cc3))) (q (q (w 0x16c621a857e8207 0x238c354c54f0f65 0x238e21b84629183 0x1e92496c36708c5) (w 0x2304354858b0a9e 0x16bc1e146a98206 0x230627982c30b5f 0x24de34e866908e9)) (q (w 0x8ec05449398d5a 0x24f603481ee9277 0x29405c493f896e 0x83410782a89283) (w 0x2516048815a9287 0x17ca4a3c43307a9 0x247e10581b9123e 0xf624a4c42d07a9)))) (q (q (q (w 0x4643ec494b8232 0x1a403186cc929b 0x254621e8582929f 0x185631c86a70c29) (w 0x254e029805504ed 0xc2a4aac1b304d1 0x1a743454957921a 0x256e11c81e292b3)) (q (w 0x256a4aec04b0275 0xf6413b827512a6 0x1a74334495b8226 0x1a7645584748cd3) (w 0x22ea455c8f1078d 0x256e4ad895f8226 0x25861ce843308d1 0x15fa4b1c07d1185))) (q (q (w 0x122413b49658a0a 0x259e089848987b2 0x4da335c68f0cd5 0x15b24b4c13b0052) (w 0x18924b5c58f0986 0xc3c29a862592b2 0xa3a4b6c067071e 0xac134496f8286)) (q (w 0x3244aa49718052 0x12e425287e692e7 0x8d611a88a892eb 0x14d2454c04d0921) (w 0x1a436c57110da 0x10d41ed45a98b52 0x25e6033830e92ef 0x25ee25a84af1051))))))) (q (q (q (q (q (q (w 0x9da4bec04b04ed 0x2940bc497f83c2 0x260e05080b89303 0x9ca458c2a31161) (w 0x8e413b4985847a 0x256434d498784ea 0x256621a83d68d37 0x1b6e127824d0db5)) (q (w 0x14d2307c6110c1d 0x22c413a4989871e 0x26361da80ba9317 0x2c24c7c21d04c9) (w 0xe24c8c04b009e 0x18442ee4993857a 0x2656243857e8bbb 0x160a4cbc8b30561))) (q (q (w 0x235430b49998522 0x1fb230bc2cd0656 0x72246ac4b9096a 0x24ea111c0310446) (w 0x6bc111493b809e 0x149627785248447 0xc02290c4ef0a41 0xaec17f43018576)) (q (w 0xb7e15c82de85ff 0xb6a16cc2b905b1 0xae416e42db8572 0x78e0d881e285bb) (w 0x1402291c4ef0a45 0x13b4281450189da 0x7260d781c88a07 0x5ca0e5c1af0395)))) (q (q (q (w 0x6bc11a417384fa 0x225e2c78896846b 0x75227dc4e909f5 0xad416641d5835a) (w 0xbae15b82ea859b 0x6da176c2b705d9 0x13ac28941b78356 0xb2e15a82ca8a27)) (q (w 0x144228ac4eb0a29 0x6ac0dc451189d6 0x22d603988b48373 0x25b2470c21111c1) (w 0x1694003425184a2 0x16762ce80068b4b 0x112003c5a3000d 0x17cc10540458b6a))) (q (q (w 0x16d62fa820a8b47 0xcaa105c5f90415 0x18bc19545f38c5a 0x17e6319832a8beb) (w 0xf8a195c6350655 0x1adc02243e38c9e 0xf8e35583e2808b 0x175a2dec68f0b79)) (q (w 0x18442df45d78cc6 0x16ee35285ba8b7f 0x1942308c6a50c39 0x1a94340461d8d4a) (w 0x168e35285a28c5b 0x16722f9c6a50be5 0x1a9c2da459d8d4e 0x17d635385f48b6b))))) (q (q (q (q (w 0x179a2f0c6950bc1 0x1a1431e45e78d2a 0x1e34280068c5f 0x1712105c6850415) (w 0x19542ed45c58caa 0x186632a86188bb7 0x1692319c6550c7d 0x19542fc45a58caa)) (q (w 0x179630185e48bf3 0x6a2dcc6030b71 0xcd400d46038fa2 0xae615c801a866b) (w 0x6a31ac74f0035 0xacc00d463d8f9e 0xaee15d801a8567 0x6a197c32f0035))) (q (q (w 0x1e0c00d433b8676 0x193e3e3801a8c7f 0x6a328c7b70035 0x1f7400d46558f76) (w 0x1a063ea801a8cc7 0x6a342c7bf0035 0x1bbc00d468f8f96 0x1a963e1801a8d2b)) (q (w 0x6a353c79d0035 0x1c4c00d46ab8d96 0x6600c833c8037 0xcf235bc7530679) (w 0x5419e400f801e 0xcf63b886b6802b 0x18d2301c7710c05 0x1dbc31e46358352)))) (q (q (q (w 0xace3a882b28c7b 0x193a31fc7490c7d 0x1d5c328464f8ece 0x19563ad86548ca3) (w 0x1a02331c77d0cc5 0x1d7c34246818eea 0x1a3e3b5868e8d0b 0x1a9234ac6e70d29)) (q (w 0x1d3435346a58ec6 0x1aae36186aa8d4f 0x94200dc70b0035 0x12bc3f24251896e) (w 0xac0e446b78972 0x5400c87d88393 0x11da361c83f001e 0x41415c46cb8cce))) (q (q (w 0x4143ec46ef821e 0x10e400a470b821e 0x8740e54713885e 0x77426688b50406) (w 0x94c27989888397 0x1ebc28387a88e9f 0x20b416187f08ea7 0x1ebc25387a68edf)) (q (w 0x20b425388468f07 0x129c25987e48f3b 0x126c25388328f6f 0x1e7c25687a68f77) (w 0x9cc14e82348f7f 0x76c26382050406 0x43c08286a68f87 0x1f2e0ed848e8f8f)))))) (q (q (q (q (q (w 0x1f4626887cf8a2e 0xf623eac18d11bd 0x88c0ad47dd81e6 0x245c1e448b584d2) (w 0xc3a4c4c12f12db 0x74c46949019202 0xe1c19541d183a2 0x105422a499b86fa)) (q (w 0x13a42758530933b 0x6b40d581ea933f 0x50408b80c69343 0x23432789a381b2) (w 0x40400385ca934b 0x334065803f0b97 0x1764097812d03de 0x16a24d3c5b31342))) (q (q (w 0x269c06680cb01f2 0x26a62ec812f025a 0x26ae2b285ed0d3d 0x15924d6c7771342) (w 0x12ac415469b8d36 0xfbc1e149af896a 0x26ce22485829363 0x4a21f7c3ef1339)) (q (w 0x11524dac0cb01ea 0x5240a849039206 0x1644da859e936f 0x18c44cd89a900be) (w 0xe1c1be85d907de 0x1e00385c29373 0x11d423b81b50595 0x26f62ab87269377)))) (q (q (q (w 0xc3a4dfc5571025 0x110436149c18c4a 0x157441a49c3888e 0x7c42398534938b) (w 0x271e034838b061e 0xc3a4e4c08d0175 0x2ea4e5c0690586 0x260a4e6c08d00f2)) (q (w 0xe1c22d498380da 0x122e24583dc939f 0x274602c80f90259 0x274e0d584770ec9) (w 0x198a4eac0690259 0x47444749d78242 0x27662798474911f 0x116a4edc2b50f8a))) (q (q (w 0x13cc36549dd87ee 0x7141a8822693bf 0x86c00780e902b6 0x5140a1864f134a) (w 0x5d405080a7014a 0x268c413876702f2 0x26960e2822686a3 0xcac299836308b1)) (q (w 0x24ca4f0c99f1336 0x27961fb89e390be 0x263c32780c91325 0x8dc05083c50786) (w 0x15c1a88179015e 0x269c4d1811f0326 0x149c0f289b90e72 0xe4436a8455081e))))) (q (q (q (q (w 0x116c2d989a10e3a 0x279430782b10522 0x221c43d83f7031a 0x1a6433389db0d42) (w 0x1a7c346899f0d46 0xfc44f040af8aca 0xe1c11885fd0ae2 0x63415885350a62)) (q (w 0x267c05787f709e6 0x16cc307824f1342 0x1a84443885f0d46 0x199c4ed869f0d1a) (w 0x2be4d785650d32 0x17cc4c7c6131375 0xdf41c3857107e2 0x199c27989c70a6a))) (q (q (w 0x1a84475869910be 0x1a344cf86a30b66 0x2ba1c3c5650d3e 0x27941c340af8aaa) (w 0x276c0578807049e 0x26bc2b286990cce 0x27344c187d8815f 0x15d42c28848870f)) (q (w 0x103c2cb82b10522 0x221c29884550a0a 0x1abc358860f0d1a 0x11440c689330d66) (w 0x25322bac4f30a4e 0x26bc2ba494d8242 0x15d612780af1056 0xfdc4c1c5551001)))) (q (q (q (w 0x2be05785751327 0x7b22bac2b50785 0x176402c812d007e 0x47c1ee49a78b66) (w 0x271e012847a9373 0xe544edc5f30c6d 0x279617983d493c3 0x4ba4f3c5170afd)) (q (w 0xad42d049e9804a 0x6d40f649eb856e 0x27be274857093db 0x27c60d681ab03d9) (w 0xe524f9c2c70b55 0xf0c2fd82c30c66 0x27d622d835b13de 0x1da428b84c50a85))) (q (q (w 0x18b41758513090a 0xe543aa86370c22 0x274c4f884f100d2 0x6b4002877b0ee6) (w 0x16cc122824713ea 0x19c4333887b0d46 0xd6c1ba885f0d2e 0x27cc350888708b6)) (q (w 0x1612685650d32 0x15c2000c0010201 0x406842eb89f2 0x4b42e680bd082a) (w 0xe5403489eb025e 0x17ec2e285a70c66 0x27bc47586a30bb2 0x221c22d82eb06b6)))))))) (q (q (q (q (q (q (q (w 0x159434c885f0d42 0xb2c30a83948003 0x6ac4f8847900d2 0x16cc12380010006) (w 0x116c175835b0d46 0x217c3508887031a 0xe2b286990cce 0xa003c00701a1)) (q (w 0x6342ab8005049a 0x1a8444388dd015e 0x33409740038aca 0x1142e7451380be) (w 0x169e02f89e8808b 0x26ca308c5d90d45 0xd041654615854a 0x18de28b85468c5b))) (q (q (w 0x271a338c06903d9 0x18442b248dd836a 0x271e179848c9367 0x11da4e9c517098a) (w 0x169c23c49e989e2 0x27c6034830c93d7 0x1ee223bc4e908ed 0x15543ac49f58aaa)) (q (w 0x10ac1ca84588eb3 0x27e62aa873293ef 0xfe44fb83290b45 0x18741fb875907e2) (w 0x18762aa87fa8653 0xca418683770be6 0x170c07c80410c5e 0x2f406880070b82)))) (q (q (q (w 0x934123812d025e 0xfe40f381b5031a 0x221c35185d907e2 0x23ac4fa87590aae) (w 0x79e1fb85650d42 0xf6a194c0bd000d 0xdc15c45c380aa 0xb2c2b7847a8c5f)) (q (w 0xfe423b85a30c26 0x199c165c3f70eb2 0x4ba23bc5650d32 0xca423b89f780d2) (w 0x1d644fa85d913d6 0x269c1fb86990cce 0x11de2b286a3031a 0x4b4034805f0595))) (q (q (w 0x1a6433385d908ee 0x91c2b286a3031a 0xe057800303ce 0x1fda0f3c38d061d) (w 0xc1fb82cb8aaa 0x27ee2ab882c88ef 0x269a4fec0cb0789 0x17dc2d285e10372)) (q (w 0x20944fe89a78bf6 0x176428987c50eca 0x21ec1658247031a 0xb2e2b286a30d32) (w 0x3c00c80150c9d 0xc23b82ca93fb 0x10740b082988007 0x11641bb89ba8597))))) (q (q (q (q (w 0x16d430985ff0596 0x1a6433385cd0b46 0x16cc4d086a1110e 0x1594351860f0562) (w 0x161c28b85968597 0x145c2c344778b06 0x21cc2aa88028bff 0xa5414989f90c27)) (q (w 0x183c15880f30596 0x263a165c5650d46 0x159434c86670b46 0x27e408f8612931f) (w 0x1a44c782950526 0x26842ec82cb025a 0x1a8c30782b10b66 0xfc42b7861d0aca))) (q (q (w 0x17c0f842cb87f2 0x27d41654613836a 0xca2165c00307ee 0x7bc096812f007e) (w 0x17b40f7498f9342 0x23ac35049bb8baa 0x27e628b849293eb 0x18ba165c18d0595)) (q (w 0x22cc2b2462f835e 0x27fe08f82789167 0x18ea500c11f0e65 0xf141ca80cb0b3e) (w 0x280e2ba805900c6 0x15c2502c3410b55 0x280c0f883c308e6 0x1154502835b0a26)))) (q (q (q (w 0x21ec42f888708b6 0x1a6435085d90b66 0x26b62b289ad0d46 0xb0c2b285ab0d31) (w 0x21ce08f88729407 0x103c1eb85551401 0x1594350888708aa 0xa4c1584a078596)) (q (w 0x18c50380011413 0x16cc4d0860f015e 0x221c22a80030d46 0x616585650d42) (w 0x8ac2fb85c90201 0x27bc4d0860f0562 0x2f42d981ef007e 0x17262ec812d025e))) (q (q (w 0x159434c885f0d46 0x281c0b082b0940f 0x1a8c2ec860f025a 0x1594350888708aa) (w 0x616580030002 0x26b2503c5190afd 0xc4d6c0af1406 0x2da000c0010596)) (q (w 0x2165c0a70742 0xa4c4d34001831a 0xe862ec8513136a 0xd444e6811d0c9d) (w 0x161a1a8c1931346 0x1b541a885830a72 0xe8439c85c900c6 0x115438e8375081e)))))) (q (q (q (q (q (w 0x1d9441283f708b6 0x221c34c885f0f8a 0x183c15882910d42 0x1fdc0c685650d46) (w 0x73413c43518aaa 0x176409681ef01e6 0xaea1d0c2910b66 0xd443f245398032)) (q (w 0x2bc41483a100d2 0x1594351860f0562 0xd460008003031a 0x17c0e6891f03d5) (w 0x1ce408f83a104f2 0xd444168297052a 0x183c2d982b10522 0xc0c685650d46))) (q (q (w 0x60008765104a 0x2342001c3450ae1 0x144c1f789d1136a 0x27444da88d280bf) (w 0xd1612385d90a26 0xfbc001835b0b99 0x1994359845b08aa 0xd161fb8247068a)) (q (w 0x27ec1a8c5170919 0x129441182f312f6 0xe8625784970d6e 0x27444da829311a5) (w 0x1764158851311a3 0xfdc22a86650c1e 0x61d0800091a7 0x16021d0c84b0259)))) (q (q (q (w 0x1564404491f8522 0x27ee28b848e934f 0x123a505c2470bf5 0x1422a4a0d83be) (w 0x2bc2b983f7135a 0x12bc2b286a1110e 0x42aa87f3100e 0x1a12000c001137e)) (q (w 0x203400c800f002a 0x60c68000800b 0x264a4d6c0a90169 0x64c1c34a0f8002) (w 0xd143a189a31423 0x1ddc1d985551002 0x1b7412287d7107a 0x2f40684a13849a))) (q (q (w 0x2404096812f0b4e 0x284c3f780691396 0x197446486650bb2 0x20f422d8a0b0b8a) (w 0x240639285a78eee 0x88c05d8991121d 0x24427f8226921f 0x29c487821b0d86)) (q (w 0x9e40bc8143014a 0x47c152819302ea 0x17341ef84150e86 0x49450987ef0706) (w 0x20f43bb877903ca 0x2bc42287d7107e 0x91420788491022 0x412686dd048e))))) (q (q (q (q (w 0xf5a487c35b06ea 0x243c3924991823e 0x2bc42288111202 0x2272480c0011056) (w 0xe1c0ba825f04b2 0x18c36e83b30326 0x1d0c2e489a3023e 0x217c408883f0ef2)) (q (w 0x1c9415882910cb6 0x1732487c6650c1e 0x105420f8a158526 0x155440089f3121e) (w 0x103c3eb883d0eee 0x1994307865b0562 0x1a44e5898e942f 0x23243098a170fde))) (q (q (w 0x199432e85d90b66 0xac250cc7d708b6 0x17c2db8609142a 0x16d431c405f926a) (w 0xa6250ac063072a 0x82c1588a1b8c02 0x28540f785ed0c16 0x5d412f889c8bdb)) (q (w 0x20fc3bc8193070e 0x227617983dc870f 0x32c2eb85cb0259 0x7bc32185ef019a) (w 0x78c36e803b00c6 0x1f5c3bb81e5070e 0x7344088743023e 0x190c11485ec8c87)))) (q (q (q (w 0xa9413c81cd113a 0x10543a189a3023e 0x1f5c41e877700be 0x28641ad8375081e) (w 0x15544008845142e 0x17b640887ef1092 0x194c1c382290b69 0x1d0c21589a3023e)) (q (w 0x103c408883d0eee 0xa44468835b06ea 0x181c2e882b10a26 0xc9c1c489f30dba) (w 0x1ddc2aa88010bda 0x211450c87d7107a 0x2692193c7250fde 0x86c04684ff04be))) (q (q (w 0x29c0a187d90d86 0x5e40ba80a1014a 0x47c152819307be 0x1de43a189351346) (w 0x20443eb883f107a 0x1992215c40f1092 0xcac4c1805f1352 0x20f43bb842b082a)) (q (w 0x1c9450c835b0fae 0x1a41c1838d0dba 0x20ac4808a19064e 0x17e00080af108a) (w 0x4fe05e813f07c5 0xd1406881b513d5 0x4bc2fc80bd027e 0xbac0348377025a))))))) (q (q (q (q (q (q (w 0x1c9450985a70fde 0x1ddc50585c50bb6 0x211440887d7107a 0x199c33285d9015e) (w 0x17c22a865b10be 0x243a09fc0011056 0x200446987430892 0x1f5c41e87770aaa)) (q (w 0x263a193c4551022 0x1fbc03485c911a6 0x217c09f8613064e 0x199432d85d90b66) (w 0x1ddc424805f08aa 0x2bc42287d7107a 0xf5a02fc0011056 0x23140f7413f881e))) (q (q (w 0x47c09f43278562 0xd1640884210e86 0xd841d989f10fdd 0x1414288854506ba) (w 0x17f42bb86870aba 0x93412382ab0dba 0x211441e8777048a 0x1f6407481508557)) (q (w 0x24c05980a102e2 0x243c1d981931386 0x1a403187ef0dba 0x1d0c2e489a300ae) (w 0x13c415582b1052e 0x219c46487250ae2 0x196432e860f10be 0xd1422a86650cb6)))) (q (q (q (w 0x283c02f85730b26 0x2bc422881108a2 0xbcc1a8405f8002 0x10844dc874282e3) (w 0xbcc20781711092 0x5c60b888488557 0x9342a483b30db9 0xd340ad4345848a)) (q (w 0xe1c0c9831f1386 0x3a436e83b3011a 0x7a43ec805700c6 0x9e40e681df03c2) (w 0xa5c3a1811f1346 0x1c941a282b10522 0x164c2b884f108e2 0x16cc42f81710ae6))) (q (q (w 0x1154332865b0c1e 0xbcc24b84510556 0x1fbc4c9849d106a 0x204402f882b0962) (w 0x600080af108a 0x17e17a812107b1 0x4ba057c8b10b05 0x219c2bb41718ba6)) (q (w 0xac435a85768557 0xd462ec8512868b 0xe1e2ea8627061d 0x13e41a089390ae1) (w 0x60c680008857 0x217c1e1846f0ae1 0x16244f3446f90f6 0x62a780008b4f))))) (q (q (q (q (w 0xac22e2c5ab0c0d 0x144c2cf417182e2 0xf0a2e4c9d1136a 0x17e22e9c12d122e) (w 0x160a209c41d0826 0xaac32c441d8b12 0x17b617087dc8bb7 0x1912321c11f10f1)) (q (w 0x24640964645896e 0xfdc22a465383de 0x1f761fb89028d6b 0x210a1c4c38908b5) (w 0xf72462c4ef0afe 0x16aa468c0f305c2 0x199c23a48d387ee 0xbbc17a85389203))) (q (q (w 0xe9c16983248a73 0x16b61fb85ac921f 0x24661a482df0641 0x243a489c5b71225) (w 0xb418d490f80f2 0xb7c18d49398646 0x15fc12085209307 0x4841ed498f8b06)) (q (w 0x239a4d2c2f51327 0x24c0ad49a98a32 0x274631082ec9387 0x28220f3c06503cd) (w 0x13e423a49eb8492 0x15d43dc42c18582 0xb3430c867c93e7 0x217c1754a0f89f6)))) (q (q (q (w 0x285602b82009427 0x285e05c8027016d 0x116227cc4f90b5d 0x76c4fc45af883e) (w 0xf5250cc4db05e6 0x58422a4a1d887e 0x145c262848c82c3 0x1f3e26387ce943f)) (q (w 0x197444f846f0ac9 0x3341e44a218cb6 0x1aa424743c98592 0xc02354c573091a) (w 0xbfa511c48706de 0x2896029836d07a6 0x1022513c0c50291 0x1a82204c40d0662))) (q (q (w 0xe64234440d910e 0xd4c0a7809c9453 0x2cc05c821f005e 0xe3c4e0874e813b) (w 0x2706161830a829f 0x22a2515c10d1119 0x12c09c48a98096 0x103422c4a2d84ee)) (q (w 0x1e342538794945f 0x28ce03a813c9463 0x15b251ac11307b1 0xe4429a4a378b12) (w 0x94c1c889069473 0x28f61b683009477 0x1ac0cb81090275 0xfbc2f2899a8213)))))) (q (q (q (q (q (w 0x65e16481b708b6 0x28fe09b80490279 0x21b2520c0910175 0x40c2474a4389e6) (w 0x1d40994a45891a 0x9044c24a4781ba 0x261602881e28483 0x18c2524c4f310c1)) (q (w 0xbcc18d4a4b8bc2 0x293e1d78548949b 0x4a2528c3af08d1 0x1ec461496d92da) (w 0x15d61fb85749187 0x1ef2529c3af08c1 0x12cc4824a558ab6 0x119a482c2b5056e))) (q (q (w 0xbc42464a57876a 0x10cc4964a598a36 0x296e04c815a925b 0x161252ec9f50615) (w 0xc2a52fc5190872 0x298615a82b70972 0x1592531c51b0929 0x12e45308a6593ea)) (q (w 0x15643e44a6180d2 0x29a621e858494cf 0x29ae3e488890f69 0x11a24c1c9391305) (w 0x61c22a4a6d873e 0x29c612682b094df 0x11a2539c54f0f35 0x14c1eb4a758336)))) (q (q (q (w 0x9841004a7787aa 0x10d453b4a7980ae 0x152c454891894f7 0x2426482f70a9a) (w 0x29f60ca84649153 0x299253fc0650259 0x114a482c9050966 0x60422a445386ea)) (q (w 0x223e21b888e9503 0x27ca541c3a308c5 0x31a4f9c3ed0802 0x118a542c10701aa) (w 0x29d2543c403032a 0xe3c2994a75887a 0x93c2994a8984a6 0x2a360f284e09517))) (q (q (w 0x80a547c30107a9 0x22245334a9183ba 0x2a4e2a587d70226 0x1e040ed828104ed) (w 0x2a5625184b90f92 0x1f6c54bc11312b1 0x152c3eb85571533 0x1a6443d85749537)) (q (w 0x2a7e3e08a9d8aca 0x2a542a887b91536 0x1ed42a587d70226 0x29941854a939526) (w 0xade15a82b714cb 0xc9254dc8b70f01 0x156c3eb4aa1875e 0x2a4e5498a549547))))) (q (q (q (q (w 0x70c552c1db0405 0x12e425187810f92 0x2aa6038813a954f 0x152c3eb4aab821e) (w 0x43c5164a939526 0x2ab60cf8136945b 0x9e2557c11314a9 0x2a5454e4ab19146)) (q (w 0x68c06481329567 0x2ad643d86c9078e 0x1e6a551ca731545 0x15543cd4ab784fa) (w 0x12b424d8a6a9573 0x29ae3dc8113153a 0x1f1455187bd1572 0x44c13a4a939526))) (q (q (w 0x196c2298324953b 0x78c43d84dd010a 0x40c2ba83f70602 0xf64207836d12a6) (w 0x2a7411c811307ae 0x1ef455b8a930fae 0x44c13b87b91546 0x2ae455187bd156e)) (q (w 0x155c54c87bc8207 0x1f5c08187c10ab6 0xd409c410394e6 0x2952229c2dd005a) (w 0x2a4e53987d705e6 0x15c0338ab50d31 0xad454a82b70aca 0x2ae43dc8a730fae)))) (q (q (q (w 0xacc4a58a54856f 0x1ed4549849103c2 0x1bbc53987d7056e 0x1ef2159c1030ea2) (w 0x1d44377855b1112 0x295653987d70206 0x1ee452a8ab30f69 0x40c3a886ef1572)) (q (w 0x29cc3eb82b30f82 0x40c3a886ef1536 0xb5c15b87b48567 0xb401b8aa50f02) (w 0x1ee454f81030566 0xb5c3da8aa71572 0xacc0168a730fae 0x29cc3eb8aaf0206))) (q (q (w 0x29cc2ac87d68567 0x1d46042813a8ddf 0x29cc3eb82b314cd 0x1f5c2608a668567) (w 0x1f0252ac2b314e6 0x1ef408982b7120a 0x12ec3da87d30ab6 0x1e0437787c9097e)) (q (w 0x29cc3eb82b314aa 0x40c18184528567 0x1ef408982b31572 0x40e53987d70ab6) (w 0xbcc53589770f81 0x1f2408981030f6a 0x155c2ac87bd0fb6 0x29cc3eb8ab90ab6))))))))) (q (q (q (q (q (q (q (q (w 0x752081c2b30f8a 0x2adc08141d58bce 0xace15282788207 0xade0818a610dd9) (w 0x114e17984cd0921 0x179e266807f0405 0x1634196839d1351 0xa7e14f896e8ddf)) (q (w 0x241612f82590436 0x21da4d4c3f710c5 0x6344634a558506 0x29862598564918f) (w 0x3c00a80190d29 0x3040614a6b8dfe 0xe641d180148187 0x128c259883294e7))) (q (q (w 0x2a5645885809527 0x2a661c6818508b1 0x1dc0de825b0401 0x2a7608983da9537) (w 0x148254fc4c110fd 0x1d72551c24306e6 0x1a0c2884aa78226 0x18c12681708a23)) (q (w 0x1a0e4b3895a82e3 0x19c60d581ad0ce1 0x1da244dc1211135 0x2abe0f089678ab2) (w 0x1dda338c9ab0ce1 0x259a4d5c54f0ab6 0x26841278773098a 0x125c2b286a30b66)))) (q (q (q (w 0x2a72559c54f0eee 0x13344b34a9d886a 0x153c3bb8ab30e8e 0x2a9e2ad8aa69567) (w 0x6ac55ac2c308f1 0x2adc2a98764956f 0x125c2b286990cce 0x153c3bb8ab30eaa)) (q (w 0x155c3bd47598eb2 0x76408782769567 0x3540718634956f 0x259e0ed89669573) (w 0x153c3bb827b04ee 0x70401482029577 0x6ec4588ab2957b 0x2af431a80490406))) (q (q (w 0x1ddc3b681a904e2 0x30413d87590a9e 0x6a44b382728353 0x9ec2a787771576) (w 0x46442786348353 0x9ec44d81a904ee 0x1ddc4d5875d12ce 0x26cc09441a98a9e)) (q (w 0x1dec4e9875c8c6b 0x12943b485570ab6 0x12d43b984b90eaa 0x153c3bb81a90e8e) (w 0xed40d180b88ebb 0x1ddc5578ab88173 0x1da613e82770a9e 0x1b02384c19d0e11))))) (q (q (q (q (w 0x1da40998709049a 0x16cc0f680571342 0x153c3bb85650d46 0x1d1c3ae81ab035a) (w 0x1ddc553827d0352 0xec419247098a9e 0x423c8761057a 0x1b044d585530eca)) (q (w 0x1b9433880630eaa 0x199c0f680570e12 0x159435186990b66 0x153c3bb81ab035a) (w 0x1d740d487470eb2 0x6ae031812e8353 0x17a20d6c5170b01 0xfdc1e241ed8d96))) (q (q (w 0x1b061c6845a8ce3 0x1b2e247836f05fd 0x1d2a372c5050a5d 0x6f410341a98352) (w 0x1d1e28b86a88e13 0x14061aa82250a01 0x11aa3a5c3f5139d 0x130c3a3475586d2)) (q (w 0x15b413685828e8f 0x22223acc43512b2 0x1474506475d820e 0x68c1da84688a3b) (w 0x40e08186ec8ec3 0x1d3a376c4c11101 0xfec509474f8952 0x1da60c189ea8ecb)))) (q (q (q (w 0x72a377c3390ddd 0x12c44e541cb8012 0x10ae1a1842a8edb 0x53a0b8c18902e1) (w 0x1cc0e5414f8952 0x1dce1a18a048397 0xa175c34305d5 0xd448c477787f6)) (q (w 0x12bc41140358642 0x233c378477b894a 0x14040ad484f929e 0x233e2c68a568a03) (w 0x156c4a7c5611069 0x268641389fc92cf 0x80a3b0c4350ec1 0x3c24d5c06f03b2))) (q (q (w 0x11d2078c0110012 0xfcc1e144f589ea 0xfec47f83c29397 0x33a4f5c85f10f6) (w 0x33e0d485990b82 0x4da4fec0e31465 0x1fb2502c10701aa 0x1ede3db8829095a)) (q (w 0x1192438c87107a1 0x100c23347558eaa 0x1442e14a0d8752 0x12402683da8b87) (w 0x28ce17989489427 0x295e1d5839f001d 0x2a9e07d817f0259 0xd0e22c834308a9)))))) (q (q (q (q (q (w 0x16620e8c1a903a1 0x6a42ce45998352 0x16a60d485a88b3b 0x16922cfc1a90b3d) (w 0x6a42fd45a58352 0x17f60d485fc8bf7 0x168a2fbc1a90bed 0x6a42da45a38352)) (q (w 0x82e0d4820a8b6b 0x17322e5c1a90b95 0x6a450545cd8352 0x17260d485c89417) (w 0xca2003c1a9000d 0xf9422641a98352 0x11361bb85cc8653 0x271a557c11f1119))) (q (q (w 0x2fc0b24ab3897e 0x13042474165817a 0xe2c2994ab983b6 0x3c00a86a49577) (w 0xc2255ec81b0032 0xf5a171c37705c6 0x5a40ad4abf8232 0x156441b415982b2)) (q (w 0x11d2560c55702d3 0x9f44c3495792ae 0x71e0e3847c930f 0x18c2067c0bd019d) (w 0x161a561c4170822 0xfdc5374ac59162 0xb5407283ca958f 0x2b260ed849481cb)))) (q (q (q (w 0x123a565c1cd0929 0x1542464acd8976 0x1bfa567c4ef091e 0x30409e4ad181be) (w 0x5f40964ad38276 0x9cc4c2827482fb 0x2b5603181ee930b 0x125413c82e11235)) (q (w 0x2b5e2ad880c9237 0x2b6e2778ad9938e 0x257256ec0dd0265 0x1334132495d80a2) (w 0x2b7e10b8211098a 0x206c2c783b50a7d 0x14fe27684ef148a 0x210a522c1130275))) (q (q (w 0x2b8e2c68ae18aae 0x106c2c382a50e7d 0x1232572c4ef081e 0x155c41f4ae789de) (w 0x2bae2ad883e95d3 0x34c15d4aed8a7e 0x2bbe0ce813501ba 0x1a437f81130e42)) (q (w 0x1a8c2d981ef00ae 0xbcc3f584b90aca 0x2b3c0e68aed101a 0x14fc41f8ae7091e) (w 0x1e4c122877109de 0x85c108826504c6 0x1a0c13e87ac84c7 0x43d6453f84c6))))) (q (q (q (q (w 0x1dc621a8ae08d07 0x206c3b885571189 0x1e4c29f86ff0d06 0x130c41f84bb0a76) (w 0x85c108826504c6 0xb0c469453b879a 0x20fc29d8ad68a7f 0x84413282630986)) (q (w 0x159441f4211842e 0x2ba210bc4970996 0x13bc3e542638996 0x14ee56887208987) (w 0x1a0e14b817f0561 0x98e10882630985 0x161c10b8291132d 0x1cfc37f884302fe))) (q (q (w 0x13bc08f811304c6 0x22dc10884c3048a 0x2b5c10884c303f2 0x84426184cb107e) (w 0x8442658aea842f 0x15424782fd101a 0x7e4244405589de 0x289402a82ff0986)) (q (w 0x15610b82110672 0x85e10884ef1591 0x85c02a8adf0985 0x156441840558422) (w 0x161a02ac0550423 0x209a10bc4ef086a 0x13bc2d842638aa6 0x12262a787ac85ff)))) (q (q (q (w 0xc8a02ac055107e 0x29dc54745b18106 0x265e0c682b08ee3 0x15c2564c559107d) (w 0x2b463168acf87e6 0x254256fc43d0b0d 0x13bc48f4ae7854a 0x2bb608683da923f)) (q (w 0x1a1a578c06903e1 0x142c2e646878bfa 0x14ee0c6853a95e7 0x236a57ac22b0b99) (w 0x243418448db8586 0xb0c49b490d88ea 0xc34172880c926f 0x1b641dc806505fe))) (q (q (w 0x1fac1ba83390666 0xcce0db847885ff 0x6a219cc48915d1 0x122456441a9804a) (w 0x2b2626384c28773 0x12341ba82e113e1 0x15427684ef0a86 0x150e244883f0972)) (q (w 0x1ad40e689ed000d 0x1cfc1528ae51236 0x1eb40008aa701fa 0x2f42a184bb104e) (w 0x23ac443812d025e 0x1a842ec85b310ba 0x1a42b286a30d2e 0x20c456487930972))))))) (q (q (q (q (q (q (w 0x11440c685930772 0x20fc41d87cd09de 0x272a003c6ff0912 0x168c33c45438586) (w 0x246e4ed83968cf3 0x20ec0038ae31035 0x2b5a003c489107e 0x164c1dc883113a6)) (q (w 0x1fac244883f08a2 0xce442145939076 0x164c40d858d13b7 0x1b62003c83b000e) (w 0x6340c4881b076a 0xee61dc88308b27 0x13bc2a087eb098a 0xac24f6c05509da))) (q (q (w 0x1b64421824d123e 0x15142c983b50672 0x183c02a84ed09de 0xd7c318491f8d46) (w 0x116c22c83f107f2 0x942cf891f1036 0x4b40978041017a 0x27b44f88069061e)) (q (w 0x1a842ec88eb110e 0x1f3427385650d46 0x150424b8489107e 0x13bc2a2859306ea) (w 0x276a3e6c05509da 0x1a8447583b505fe 0x125c244883f0aca 0x1e4c263883109b6)))) (q (q (q (w 0x1542a085450f9a 0xbfe41d84ed09de 0x116420783391189 0x1a8444382ff1036) (w 0x125c1ba85930aca 0x13bc00385410a8a 0x1bfc41d805509da 0x2b52003c489107e)) (q (w 0x18c1c940558456 0x13b6034830e85ff 0x14d22a0c3b108c5 0xa9456f4593849e) (w 0x20ee2448aea8f9b 0xa4441d82171019 0x231619c88431036 0xac40bf87cd0e7d))) (q (q (w 0x1a8c30784ef118a 0x20fc00384b50aca 0xce4421881b0912 0x1e4c12786ff0f26) (w 0xf842b848c5800e 0x13bc2cb858087c3 0x114419c88430a4e 0xa440038489118a)) (q (w 0x11641f8899a8b03 0x3f42d4491f88aa 0x16044cb49db81ee 0x1bfc2b286a30c1e) (w 0x20fc4628793096a 0x1e4c12780070912 0x130c4184581800e 0x20fc462c497093e))))) (q (q (q (q (w 0x27b62c080070912 0x1f324f8c27b04e9 0x22dc18047cd89de 0x226c55f86029593) (w 0x1eb4390827b10a2 0x16042ab8843086a 0x2034244883f1036 0x133456d4ad59076)) (q (w 0x11641c587eb0772 0x15943508887031a 0x20fc56a80070b02 0xee64f686ff0912) (w 0x20fa1fac3f508b5 0x98a4f6c48915ae 0x1c1dc83e109e6 0x20fc3e68ae084c7))) (q (q (w 0x1bfc0bf873f0912 0x13cc29746ff9036 0x109c413835b06c6 0x92c2fe86570aa6) (w 0x217c34682b104c6 0x1a8c34c869f0c1e 0x1c1dc84e70aca 0x1bfc1e68489107e)) (q (w 0x210c4f682170522 0x85e3d6881b0672 0xce442185970afd 0xee4207852709de) (w 0x1224003821708a2 0x20fc0038581118a 0xb41e540078912 0xc64189847c842f)))) (q (q (q (w 0x10d442a800684c7 0xce4421883b101a 0x1ec56e43139036 0xce61fc83888633) (w 0x12c03a89a30c05 0x4cc39f87210db2 0x5ec0c3818f0a76 0x11da1b1c313000e)) (q (w 0xd8c35a43898892 0x155413e87fd04ee 0x221c18980070226 0x1eb441d880d0d42) (w 0xc4e244883f0aca 0xd8e3b4837f0b99 0x20ec406813f0625 0xdfe0c78a708627))) (q (q (w 0x20ec40681130625 0x2b643f54007800e 0x1e4c25284b91062 0x20fc003849709de) (w 0x130c10843138912 0x122441f8007092e 0x8ec0f140078626 0xacc1528179009e)) (q (w 0xacc3834211832a 0x10f4108423b8e4e 0xc4e21e88ce8423 0xee6152858d0b09) (w 0x1eca213c517087a 0x1cda244c72d10f2 0xebc18d44c382e6 0x9f413b44e7898a)))))) (q (q (q (q (q (w 0x14ee0dc81ea89df 0x17da2c0c24f133d 0x784248460383aa 0x7c01181f08caf) (w 0xd641b0852e83e3 0xfec1f9863086c3 0x1bfe14985f68db3 0x161a027c04f03c5)) (q (w 0x31a390c17906e6 0xd1c29a473f925e 0x9ca3c9c99b0656 0x145c56647ad8362) (w 0xb9c02e830a8f9b 0x130e26186f685cf 0x1ecc3d487cd0f5d 0x1c10d47eb8f4e))) (q (q (w 0x1ff600388e68437 0x22c211ac0070469 0x1c4c5480d800e 0x1f0e00387c29037) (w 0x52007c007001d 0x1c00c4015800e 0x1c4e00387128033 0x2ba29cc0070a71)) (q (w 0x1c54a40af800e 0x20c60038904904f 0x295a41dc00714e5 0x1c562483f800e) (w 0x1dd43e6876a800f 0x210e0d887670efa 0x130e3d284c31041 0x33a458c00f0d4d)))) (q (q (q (w 0xc6a067c10301fe 0x131c4fc40ff899a 0xd7c1ad8308918b 0x239e00a88b086bf) (w 0x6431f49058032 0x23401c492f801e 0x27b60c486bc9317 0x11ea11fc23f0b0d)) (q (w 0x2284406447b89e6 0x95c12e821a9143 0x27e626d820104af 0xa6e150829b0435) (w 0x1b8406c80e90d29 0x29ce2c689e694af 0x86a497c015125d 0x3342d44a9583ae))) (q (q (w 0xe742334ac58196 0xa6c47d821a959b 0x1436286853091f7 0x2b560858199026d) (w 0x2b5e3a6854f0ef1 0x2b6608d81150fb1 0x124256dc5610f51 0x2b6a365c4cb0d96)) (q (w 0x15743d44add83b6 0x86c062828e95bf 0x9a442881bb0fb2 0x27c413981d703b2) (w 0x153c570c8491142 0x1242572c55b15c7 0x2b6c26586cb12a6 0x160c13883cd0606))))) (q (q (q (q (w 0x1ec42c588770f3e 0x22dc56d42718ab6 0x2b5c57287b304e2 0x2b7413942718ab6) (w 0x106c3d9872d054a 0x2b5c1388ae30f4a 0x1c92365c40f0ab6 0x1d1c3d748778ab6)) (q (w 0x1ea4170887e95c7 0x24ca572c56107a2 0x1940a7488b9116 0x13344b3414f8586) (w 0x211436e814f0fde 0x7f4415825704b6 0x20340dd85530406 0x9dc1398049053a))) (q (q (w 0x3a438187d903b2 0x1de457080df01b2 0x21dc2ad855f1092 0x2408780ee90ef) (w 0x153c43b40ef8182 0x2b86551817690ef 0x9c432c8ac70f49 0x123c572857d10ba)) (q (w 0x1cb42b087a90996 0x156c3d88273054a 0x21dc2af86cb0f66 0x9c643b8add01e6) (w 0x254c15d80dd0245 0x15843d484cb10fe 0x1d341e68273054a 0x1ecc060855b0f62)))) (q (q (q (w 0x2b7413888770abe 0x21dc56e827710ee 0x1ec2138c8770e1e 0x156c138828304f6) (w 0x1b2e1fe86c284e3 0x86a14fc29f0435 0x63c3604877828e 0x24a606c89288d83)) (q (w 0x1b0a56ec3b508d5 0xe2c4564ae58876 0x133454848ad91e6 0x13642c7856c9523) (w 0x2bae06f826895d3 0x23ca57bc59f1585 0x2b14195487d90fa 0x2a460398a9095f3))) (q (q (w 0x173257dc3f710b1 0x100c00c44f789ee 0x1a741e14afd87fa 0x2b4c353469d89e6) (w 0x2c060cf8aff92c6 0x2c0e29a835d0a61 0x4b2582c0970071 0x147c2c349139226)) (q (w 0xe1e1c3812c960f 0x1b0a365c4030d95 0x239a584c42f0872 0x1b1a473c3fd15fa) (w 0x6840968b0b80ca 0x92c2864b0d82f6 0x5e455185868a1b 0x70c16b847c9547)))))))) (q (q (q (q (q (q (q (w 0x5043ec44d589aa 0x2c462af8820961f 0x29ba589c561102d 0x63c51d4a6f8836) (w 0x254e4a982ba9477 0xc6258ac80d04e5 0x130455241918322 0xfec1f985cc8633)) (q (w 0x1a76161869c954b 0x116a33cc67909f5 0x9e258bc18b0722 0xea423542a18542) (w 0x2c6e1418ae89633 0x4a2574c28915d1 0x10f453e4b1d82fe 0x96c12a821a94fb))) (q (q (w 0x28e61298a3884ab 0x25e258ec0fb1639 0x62c4774979871a 0x2c7e03887d891df) (w 0x1be2518c97b1461 0x12bc3bf4b21895e 0x12d43bf4b238f4e 0x127c4114b258f5e)) (q (w 0x9644a04b279052 0x143e28783449283 0x56c0a2809b0d85 0x1f458f4b2982aa) (w 0x2436170890c963f 0x4ea1cdc39b0165 0x4b2595c2850216 0x1f1c09d4b2d80b2)))) (q (q (q (w 0xa824b1c19d12c6 0x75437f42a183be 0x142457941d58526 0x244606e891095e7) (w 0x7ba597c3e90291 0x10fc1ee405d80ba 0x2cce13d88b69663 0x1d824d5c2811355)) (q (w 0x66c18947618b1a 0x160625a85808627 0x185a067c0fb019d 0x9ec4504617856a) (w 0x13de27484f69143 0x1e4a275c4eb15e5 0x4ba15ac99f056a 0x2b923c9c18900ca))) (q (q (w 0x260447d4ae58862 0xe6400749818536 0x279c4a74af38746 0x14563438514929f) (w 0x28a2343c14502e9 0x6343704b358872 0x18c0c48912966f 0x112c1538b069227)) (q (w 0xe6e053839a960f 0x10bc38980191161 0x1adc3c247138872 0x1cac25787389163) (w 0x2c8659086e89673 0x1adc45884ad0f19 0x1e4425a88389163 0x1e9c24d87a89677))))) (q (q (q (q (w 0x225644a8816967b 0x2cfe3b3849b0ed5 0x2d06256849b0fcd 0x2d043f284a31045) (w 0x2d0e00c872e9683 0x2d160d889fb0ef9 0x2c523ddc7bb164d 0x127c3d44b1583b6)) (q (w 0x67c0784b278f5e 0x1fb424f87e681e3 0x1dfc25887a6968f 0x12e44d9812e9693) (w 0x282c1584b4b80d2 0x234075815a969b 0x5ac41f80b2969f 0x29c0bc416b828a))) (q (q (w 0x286a5a9c43b16a3 0xaec43f4a1b8416 0x2340ca816a90ff 0x2d56406827882d7) (w 0x4b206dc0db0d4d 0x73449e4b5782f6 0x29841c58a2e96b3 0x2cb607e8b2c945f)) (q (w 0x1f925adc1810e59 0x191632287ed0956 0x207a3f2c18914fd 0x10343ea4b5d8ab6) (w 0x156c3d84b5f94c2 0x2d8e2ad870296c3 0x1b1612782530d89 0x2d961408105116d)))) (q (q (q (w 0x23ba5b3c0a10165 0x1d1c3b54b698bb2 0x2db621789e696d7 0x2dbe3f78069154d) (w 0xcaa549ca93168d 0xac25a3c38306ee 0x86a14ac295048e 0x160441c425984b2)) (q (w 0x38607083ca8b03 0x1e7a5b8c40d0ac9 0x9e2251c7a90946 0x6842a04b738236) (w 0x2dce0f08b728a83 0x2dd60ed827b04e5 0x2dde3b384ad0ead 0x1e625bcc5571041))) (q (q (w 0x1af25bdc78f0aba 0x7045754b7d831e 0x28644054b7f850e 0x210441788390fd2) (w 0x155c25784a70f22 0x22225c0c55b0ab2 0x10d41ea4b838226 0x1fa43768824970b)) (q (w 0x20e459d84b3094e 0x1e4425c87e89677 0x2cec28b87d11566 0x20942568b809677) (w 0x29cc41748259676 0x119a59dc841086a 0x2cec2c044678342 0x2e062b2869f0d1a)))))) (q (q (q (q (q (w 0x76c0e0827b03f9 0x16044cf8791048a 0x4b459d80571072 0x1a8c34f85d90d1a) (w 0x9a259dc82f0aca 0x1fa25c3c1c104f6 0x1a400085171566 0x3245c387910b02)) (q (w 0x17643468129025a 0x20642b286a30d3e 0x18f40bf87ab1676 0x464090873d0dfa) (w 0x2094079811f0226 0x16064058841105e 0x217c4f783f70c39 0x2e0440c85650d32))) (q (q (w 0x202c4178b330f22 0xf742be84928c3b 0x160430e87aa87bb 0x20bc420880b104a) (w 0x16062a787aa8927 0x124e249861d907a 0x279231ec24f0a61 0x1564249473d886a)) (q (w 0x288c44b85208927 0xf5453b82a306de 0x162c2b685830afe 0x124c30e47e9886a) (w 0x16042ab883c8927 0x187617783d48b03 0x1232249c5810925 0x44c13c45818992)))) (q (q (q (w 0x225e1a384fa904b 0xf5c1ec84470601 0x28de26c8a369567 0x2cee27984ab0a61) (w 0xc325c0c55b0fe5 0x1764475812d11a2 0x16a2468c6a30d42 0x2e1e19580f501f2)) (q (w 0x2e260c4817f0d7d 0x11d25c5c55b0ebd 0x10cc30e4b8d8586 0x28a62198a288c3b) (w 0x29b20bec06302f9 0x1a41d04b8f8866 0x48408c82b88743 0x4b400f81289723))) (q (q (w 0x9e40fa8274803f 0x20e20fac29b023e 0x12f4246499f933e 0x1b1c041879e897b) (w 0x92412589e09727 0x2e5615d83d48493 0x2e5e1fb85550ca9 0x78c51680f112b9)) (q (w 0x2ba413a82770472 0x30409140f1850a 0x26ac03d887e8473 0x2d9414081db0406) (w 0xbcc0d884909357 0x10fc4824a2d8ebe 0x156c3d14b65888a 0xcf61fe833c9733))))) (q (q (q (q (w 0x257a5cdc1b10929 0x15843af495f850a 0x157c3be4b9d92be 0x257c3af8b9d16d6) (w 0x153c353475f8ef2 0x2dae2ab877c92bf 0x210a19ec4030679 0x194425684b30aae)) (q (w 0x2e7600b8013001a 0xc341228a150e91 0x6bc1c58abb1516 0x1a3435088eb0362) (w 0x2a5c3b14a158d3e 0x4c0068651142a 0x2d143ba8a61002e 0x14145ce85570cc6))) (q (q (w 0x6c4248848f05c2 0x5c009800d0ca2 0x1d3250acb8b0ed6 0x3432a8abb8aaa) (w 0x198a32ac013002e 0x5c00981b10566 0xf3400688b90e52 0x21bc2144b9d9716)) (q (w 0x21be2ab8b9c8853 0x2e763b385530e99 0x16341ba87751196 0x67c19e846508c6) (w 0x221c5638763086a 0x125c2b286a111d6 0x6c5cd82f905c2 0x2e7e009800d002e)))) (q (q (q (w 0x198c5cf840f10a9 0x2e2c32a886f0aae 0x4c00686510ed6 0x1d9a437ca15002e) (w 0x14bc3a484f30982 0x1dd43b1838b1516 0x155c3318517153a 0x5c2b2869f0d1a)) (q (w 0x141424b8013001a 0x288c00b800d0ca2 0x1dac50a886f0026 0x1a6c59d486f9716) (w 0x44c2be83da942b 0x156c34281b1104a 0x2dac009800d002e 0x5c2ad868505e6))) (q (q (w 0x21bc3b58013001a 0x2a761798b9a904b 0x1dac43788251716 0x215451e83d8904b) (w 0x1564412486f8226 0x2a0e2018a82947b 0x1b9c51eca3d15ad 0x2e7e1b3830096d7)) (q (w 0x1a625d0c54f0e99 0x15542b2875b0b5a 0x343ec84a70e9a 0x129e2798013002e) (w 0x2e722d6c3f10ae1 0x156434744a7894e 0x129e5d084a68eb7 0x2e762c1826d07ad))))))) (q (q (q (q (q (q (w 0x148a5d1c55d0d1d 0x84c54e82f3170a 0x10b45474a9d8c3a 0x1f625c2c337151f) (w 0x47c1594ba58ab6 0x6ae0c481aa974f 0x6c454e84e5091d 0x93c59d85050eb6)) (q (w 0x1d8c293827b0c7e 0x1a7c346864f094e 0x5c5d087d90aca 0x1cba247c013001a) (w 0x3cc08f812902fe 0x123c13480c91176 0x159435185d9035e 0x5c0068ba10fb2))) (q (q (w 0x1d220d7c5530026 0x12d43b5875708a6 0x1f640d8849f0966 0x4c00b800d1742) (w 0x1f645c58b6b035e 0x4c00b800d1742 0x5c00680130d4e 0x114e08f8980835f)) (q (w 0x29aa247c5570fb1 0x155c33144a7946a 0x2e2e0d78b94953b 0x10dc397817f094d) (w 0xcd415d833b1716 0x198a253c1af065e 0xaec1ec448f891e 0x61c53588b9035e)))) (q (q (q (w 0xcec2538abd031a 0xf340d7832f066a 0x22e62798b8c894f 0x2e2e0d784351729) (w 0x26825d0c2bb1469 0x2ea622a8a490aa6 0x159422d852d0ae1 0x183442f889f110e)) (q (w 0x2ea2296c6070c12 0xaec5cb83d5081e 0xcd45c58abd094e 0x1a9c0d7833b065e) (w 0x19443228b589717 0x17ac2c084bd092a 0xd14304868f0a0a 0x149c12782b10aba))) (q (q (w 0x21fa25ec1af0576 0x12f431f8ba30996 0x1cbc14b83d5081e 0x198c25381af0576) (w 0x47c1ec44a79716 0x129e0d782bb094e 0x129c3ec8b8b1539 0x129c5d08a6a894f)) (q (w 0x6bc19d8335065e 0x32c06685a4894f 0x123411e8522897b 0x2440a8423d8922) (w 0x129c2ad80048a47 0x6bc19d832f066a 0x13244c746458fb2 0x245e48b890a90ff))))) (q (q (q (q (w 0x1392322c95f0c89 0x139624a848d03b6 0x29da140c281156d 0x6a40974a6b885a) (w 0xe9c18f41a9825a 0x3540718684953b 0x4140878684956f 0x29f62c58a7c96b3)) (q (w 0x20ec00c800f12bd 0x1d54235842f0746 0x2d9a3aac58b08ca 0xbc44c1483b80da) (w 0xfe422d42f18992 0x16c01f812c92bf 0x275e08c89d69717 0xf5a4a3c2f9128d))) (q (q (w 0xffc58c4b97885a 0x304062815087ff 0x2e8e1f381489633 0x116c22a835b0729) (w 0x139e17984e6872b 0x18da538c18314e1 0x26541ea46378b1a 0x15a421a858b0fd2)) (q (w 0x265a3acc58b0eb2 0x17242fb86ff048e 0x1cb4332860f0bb2 0x1e6c20784490d6a) (w 0x2e744cac18d0f56 0x15b414188bf0efe 0x15343d087590f4a 0x17345058a08973b)))) (q (q (q (w 0xfbc1c183770bf2 0x1764306866508b6 0x15c25d4c3f70bae 0xddc318854309f6) (w 0x19ec1fb83830716 0xac233dc85f10f6 0x19943078bab8dfe 0xfdc505867b08b6)) (q (w 0x116c1f78b468cf7 0x16942d4867b0cb6 0x26d428989d501f2 0xfdc0c68ba90b92) (w 0x116c47f88d88b53 0x1e9a33dc3f70eee 0x104c2fd48ff8a96 0x41c1ec4413852a))) (q (q (w 0x2ea62ae87b2968f 0x14e629c82ef001d 0x8f4196836b05e1 0x27943cf423d8b02) (w 0xda41a589048b03 0x23043d3436987ca 0xeac1cf8904975b 0x2ec62018a5a975f)) (q (w 0x15b25d9c1130c51 0x2ecc3d9858b117e 0xf5c3144bb3824a 0x22942b6896908ba) (w 0x37409a445d9766 0x1ecc2c58660826b 0x90c054445d88ba 0x19862b4845c8487)))))) (q (q (q (q (q (w 0x2ea452c5610f45 0x1d41da813d005e 0x1dfc12686c70346 0x1c3a017c24515d2) (w 0x1dfc36381a31186 0xbc3d7824f04a6 0x68e06e870e805f 0x1d4363838f10d9)) (q (w 0x1e7c330802f027a 0xfb43d384f30346 0xbe2a5845d092e 0xbe017819f0e1d) (w 0x158451183d50f45 0x163c22e80090afe 0x2b7a22ec96b0f52 0x10d445248c392d6))) (q (q (w 0x1ea446187b308ba 0x198401787af12d6 0x24580870e805f 0xbe142802f00fa) (w 0x9e06e802702b5 0x49401388bf0279 0x1c3c06e819f005e 0xbe2a680f0804f)) (q (w 0x3c62a682710f41 0x1e7c47882510efd 0x1ac555806f0d8e 0x4ec06988990d4e) (w 0x22fc2a5819f155a 0x1c3c01387c7024a 0x1be2a587a709e6 0x22fc3e3896b005d)))) (q (q (q (w 0x9c092806f0f5e 0xbe08386a6804f 0xc02037c3d714ee 0xf544f38a770dde) (w 0x44401740d38ad2 0xa1656f87b2805f 0x1e4a180c11f0e59 0x45c5ca445d958a)) (q (w 0x6a208bc3d7023a 0x4bc49e83c11716 0x1bac034818d09da 0x93c1c584b70f36) (w 0x1a4c2d985d90efe 0x241208ec68b1192 0x1a9a0d4c39d0752 0x2eba2b4c1210232))) (q (q (w 0x1986232846b085a 0xff45c784031209 0x1c3c330c1a10cc2 0x1e840a787938d8e) (w 0x9c37587a70a9a 0x239c23247c78a96 0x10dc0ca8961141a 0x10d42a580d29133)) (q (w 0x4b42f6830a81a7 0x1e8446485b711e2 0x152c158854d0c12 0x1b1c03281890606) (w 0xa5c01386eb0cc2 0x1dfa2f6c8990e5a 0x1b1c2f6824d0506 0x1ebc06987b30cc2))))) (q (q (q (q (w 0x34e38783030f8e 0x8f22f6c6250b25 0xbcc264852708da 0x8f647f879f0a9a) (w 0x11d2312c9390d4d 0x2b7a44cc4f30932 0x7b430948c385e6 0x27743d041b5836a)) (q (w 0x239e1be893483db 0x16824b0c74715b5 0xb84179879f11e2 0x24cc3d34a238f4e) (w 0x2ba62ac87a89557 0x2d94580c5570f65 0x279407f82cf1717 0x39401740ff85e6))) (q (q (w 0x3fc1d28b8a81cb 0x1e0c59e8b2313ca 0x90a07fc5510f7e 0x16c2cf424386e6) (w 0xebc593406180c2 0x12cc3d743a58946 0x2dc422d44a38f3e 0x86c406828e9647)) (q (w 0x15c428e84f1038e 0x236442f87a7057a 0x60422d865b1442 0x47c08c872d0676) (w 0x1ea43d183d70242 0x155c2ac855b0f66 0xfb41ba874d0dd6 0x1e843d2849706d2)))) (q (q (q (w 0xa3e1a5840707ce 0x1efc25c87d10efd 0x1e8c5c1879f076e 0x15642ad87b30f52) (w 0x101c19b828f0aae 0x28cc482428f8696 0x29cc58043e78732 0xf9c3cf84b30f5e)) (q (w 0xda414783a51732 0x106c396428f8696 0x3fc5cc43a5924a 0x634591428f851e) (w 0x27943d1451d8dd6 0x2642492c3690ab6 0x1f543d24b2786d2 0x2c9e5938b98967b))) (q (q (w 0x29245b8c5510f4d 0x60419b845b080e 0xfb41ba87a5076e 0x249437587af0696) (w 0x2e62492cb270e5a 0x1c3a4a3c925128e 0x251c4828a4987fa 0x1e8a492c34b124a)) (q (w 0xda42ad894790aa 0x278c34c4925924a 0x117c4f38b00964f 0x147222fc92506d2) (w 0xda41f6837510aa 0xa3e22f87a5051e 0x2e6222fc36707a9 0x2b842c3428f851e)))))))))) (q (q (q (q (w 0xa3e1478ae88a3b 0x152c3d384a91485 0x1ebc363879f04a6 0x24140d48baf0732) (w 0x1ec41a583ed06ea 0x1932492ca49051e 0x24943d2464d81f6 0x1ec418a8b9c924b)) (q (w 0x2e7a18aca1d051e 0x287418a83b70b4e 0x11441a5836914ee 0xa3c3d88337124a) (w 0xa940c683a4862b 0x193437543a5917e 0x10241d280f315de 0x15b418b88a90a9a))) (q (q (w 0x1d1c24383b7077a 0x1ec41a583750e9a 0xb844928451051e 0x160c2bf833715b6) (w 0xc5e18a87a306d2 0xedc264826b0921 0x11441a58adb0e8e 0xda42c18337124a)) (q (w 0x1e8c14787b1062e 0x21fc1db426b862a 0x15b218ac57f0a6e 0x114419b831504d6) (w 0xd2c14787b1124a 0x25843d1426b86d2 0x16d427b8510862b 0x15741b282330ae2)))) (q (w 0x217c43381670aee 0x199432d86590bba 0x59e210829708ae 0x1e6c1eb80f30602) (w 0xda41f683750f56 0x63413587b307be 0x9ac3d98629124a 0x467))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,208913383956557),(2,981902380337037398),(3,1148548761762758818),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(15,1261025489527685125),(19,136904298627225),(23,968372886200049796),(26,70126110207819738898407560),(34,84929621543246900267909127),(39,1035923583082487951),(42,732891937652761055009616109585),(46,89464347903039054343880711),(47,14430052487),(48,14647043593583743614985),(55,999917326857085060),(78,66800826099900788803485832),(87,1153061707238965410),(92,72846082459332233862955144),(97,8191075032088595030158),(103,391830211555139588),(105,633900564048388920220565962825),(109,7859123709654858776708),(112,990909029164490905),(114,66498853138133533345390743),(119,954848893044170887),(120,136901278638167),(127,968391029953601641),(129,548888),(132,828749752879423623),(139,999917325649174660),(142,913654156853283919227102404681),(154,5903665252851260653701),(159,14429634655),(167,4169419070954866417681),(172,8228238736214193242252),(176,106389051208803469509255191),(178,86441664369572614550757395),(179,21103644608691702795402042815975514134),(180,139653412798585),(181,557121078272726585324201902213),(184,279245718563225617),(185,140199880548505),(190,10330361345906179227665),(200,55616823417928518548504709),(203,32154296157680088226234794372867031026136181375007),(209,98966315376773),(212,1085491219885858996),(213,1261030437329993745),(214,1153061708514517182),(215,1335409),(218,32644834507252272698957829),(219,160531382312964),(220,160535408844804),(227,8707908163811694452869),(228,1026915284316102793),(229,69823878703367138647023751),(232,32040334546326975309561860),(234,3911169145425650507782),(241,1035923583082487942),(243,99135754568056224505602065),(246,12987462689975083597856),(248,10920940892388331790341),(250,7932897183398494486687),(261,26911522862),(264,77077507516108802087952534),(267,990909025943101573),(269,102266259734690),(273,125355601207437),(281,9445728381667489775641),(282,105015844151461),(284,7895918115861831000198),(285,747683310117830686),(286,76775977064527383453638728),(287,1148548761762783375),(288,16040525999),(289,131402243891334),(292,2150158271677774314972788484874287),(296,4169450589554852831249),(298,837766848812695697),(299,1085469776657326242),(300,8892168410377017901201),(305,8707894637619850805385),(309,9445881505155003326644),(312,11342110805),(320,11342651527),(322,17047535796),(327,121510062096505),(330,1441221702901375008),(333,105014904504479),(335,9408623198495906717853),(336,127005338362006),(341,1860056472475123774),(345,140198873915542),(346,8276134276314787336632057165553712),(347,66525352976425),(348,887298196832829572),(349,896305396087570564),(352,1603338648727167049),(357,72845418376549429549342860),(358,11953940561512800755716),(364,954875284611965060),(365,1026932878649892996),(366,1026937276696404100),(367,1026937276964839556),(369,99135754568063921825587268),(371,99135754523020228232028167),(373,208913987936333),(374,12027736550504854511622),(376,616563963442872296830263722185),(383,6815127335798129937043953392230409),(393,9408924968811890991249),(394,1148554810352124084),(396,8523427187534893187208),(403,31434358922440823179313160),(404,8265145769249180598430),(405,15053020595190753755202),(407,923326993851793540),(409,107605171312670934074458116),(410,932334193106534532),(412,1585320400316006417),(413,986377388634980484),(414,1013431426018992285),(417,1585320401457225760),(418,4685968442362444513312),(420,1044947826982305928),(423,77380144857964063808397509),(424,15975263196342934249477),(431,12101532538946816909380),(432,13577312604388730724423),(433,6490633545776634940702779920080913),(436,122610379268276),(447,1441205211233591313),(451,257515709381282286892631638024),(452,77078171625947843479978143),(458,7140240110045289796707033200984080),(461,62569327476838052316414088),(464,13023730101353877544982),(476,9408924975959052632223),(484,12544240884268098854917),(494,631419546256445733528854118550),(496,208914457813083),(497,1878052727834763290),(499,69823768085966836679123124),(503,12986944727088862855199),(506,12986944723789992796192),(511,9445818456958840709280),(516,123160135106716),(518,3088737),(521,6490685541978626338274668043378720),(526,1148554810352189630),(531,1148550411634614431),(532,2150173131189928875084353894891550),(533,57181383303245),(550,262472608100405039659978604590),(553,549710363551922760840673206417),(558,1012719580079089380498696445958),(559,122060220801231),(563,77379554490089513994657937),(567,1878058775752704085),(571,9408956497308086419646),(573,13134590744420476813348),(580,828761297550032926),(581,8818584120807308714134),(583,1144050654592942212),(585,876630),(593,1080973873812283497),(595,968354193227153521),(606,14942245541958624911366),(609,1008875592206237720),(618,1062975419631083653),(626,74962256325246109626204358),(627,8892371098751414640836),(629,4169464116847886041154),(630,99135754491495030840434713),(631,99516943638678),(634,13134590744420476887108),(636,454914145604182084),(637,1639371844329701452),(640,72544293960510360868069524),(641,130307430383788),(646,13577375657532561621039),(647,38386863116468792336965664),(649,10330559509787811454981),(650,4649079464414407147566),(654,631421964071222995437049077914),(656,1080995317645164718),(657,6383294111765882896529),(658,1144045712428351662),(662,11843354693005361250336),(668,8043748802220925706402),(669,732948758679150144355389718532),(671,1878056576460955721),(672,8302034753246343700625),(673,1531279404750774345),(691,141303955832982),(692,118209580818564),(698,186923486978115),(704,1040453574143148104),(713,13577312604388730732585),(716,1751936540138848260),(717,67102393472023290916814995),(718,1769950938648330244),(719,1787965337157812228),(720,99135643779503741924089881),(721,26106216494),(722,1823994134176776196),(723,1148554810352263390),(724,262472607915901564626158215193),(725,229254349103172),(726,208914457829467),(727,12986944721041146249247),(728,8560226109437932413073),(729,3547433),(731,3449113),(732,3350797),(733,3186959),(734,3481873),(735,3547409),(737,122060220457095),(738,176477790969924),(740,983009019136208714960300400665),(741,25994340227052891329839108),(742,3911115110478942584878),(745,27808430103891370167156744),(747,3514649),(748,3547417),(749,1589840494832894014),(750,3547423),(752,3252517),(754,3350821),(755,69822882502617717389164677),(757,3449129),(758,12138466566639385706537),(760,2287612455515962130452),(761,14352044320389790793794),(762,14499618272979467206722),(763,26575978542),(764,14942340130748496445506),(765,27112849454),(766,27448393774),(767,1148550411634589886),(769,477437638681616390),(775,3547457),(776,3088665),(777,89464348029139843910148101),(778,140754602877087),(779,262473514794756239832910438404),(780,3318085),(782,123709488226505),(786,70125372288515544139841670),(787,3481929),(788,14362771583),(790,11953868506667541897220),(791,108312969494662),(792,14610298737421724516418),(793,3318097),(794,4464580457792821968916),(795,77077913376038260135559344),(798,13577312605488510992425),(799,756685010740740136),(801,140202162454687),(802,80273342496881),(804,3514709),(807,1026900988382969956),(808,900800198816596040),(809,257506036793998641153001570312),(810,1335380),(811,127558852591751),(816,9445746393865029656721),(817,1143994578694602878),(819,3416421),(820,3449189),(821,3481957),(824,186923486978068),(828,4132561623151150727214),(829,1711421190419619872),(832,1080944183911415920),(833,1441221702968401945),(834,963850593599782998),(835,67103463518288104782012566),(838,3481969),(839,1035908187637710950),(842,684627416702812184),(845,24764162152),(846,4169432590551117111369),(850,1008886589873487968),(851,98965845491844),(852,1148554810150944999),(853,657604719426961424),(858,1585320401457291296),(859,1026930674324283433),(864,1585320401322975249),(865,1117012568181407864),(866,92368641335345),(869,9150598491985956544632),(876,14610298739071461736514),(877,131951059410985),(882,13577880060690827116624),(886,1040457422434017449),(887,9408924972660719100111),(895,217710416355359),(900,70124486732196270763475077),(901,1116976830361927800),(905,1148541615004549300),(912,77077212287150924137488534),(919,711649014467035166),(926,1148544913673740489),(927,76773836985477766535348371),(931,140204444623079),(933,12987016787981436035104),(935,1657386792057905169),(936,7416419872882147139734),(937,1080990366486749295),(938,9408960997608910299296),(940,140204444491991),(941,1035908187637710969),(942,1040449724912705683),(943,132502091145336),(944,9408924968811555397777),(946,229254953082957),(948,175925014814737),(950,99135643833552435346219033),(951,9371972920119111884869),(952,1035949974515990728),(953,229253879308365),(955,208912914194509),(957,1035953266741813289),(961,1080989266975072361),(969,1153045214094852112),(974,9372026978707803414633),(982,12752191651),(987,1080989268317249641),(989,1080990369707925609),(991,1026930678283837545),(993,9408924972108010037384),(995,77380439947313100276768841),(997,130857454854313),(998,1148550411634647206),(999,140203907670185),(1000,1148550411634647209),(1002,12987016787981905764377),(1004,1116972980930379896),(1006,436900846605959188),(1010,1261048029516054545),(1012,9408961000358025027768),(1013,6641575533350331662436),(1022,77380144857964065150599372),(1030,140200551743650),(1037,1148519071593283734),(1042,89620466311270),(1043,1153061708312707234),(1048,77077913128302343049420945),(1053,62871558931741709610090631),(1055,1013429776952729733),(1057,734156016010969188),(1061,2892057),(1062,828761848849604741),(1063,900803498021822473),(1064,828761848581169285),(1065,6383316631413488566420),(1066,14899929241),(1067,28412966809682178847457288),(1068,3394583733124747935764),(1069,140202162643142),(1070,3383639),(1071,3416445),(1072,23690313820),(1073,486442092378947616),(1074,122060220391577),(1075,3383679),(1076,6678442018044948668556),(1077,1013428127551529110),(1078,4169450606598893994032),(1079,1035946125218226310),(1080,1589822351347335190),(1081,17114521759),(1082,810730404755193886),(1083,6420241645857810899091),(1084,140200081875094),(1085,3416405),(1086,1589826199973699657),(1088,1044962121573015721),(1089,1044962121573015718),(1090,5608269612853527642136),(1091,3514721),(1092,127008023060630),(1093,187474316664924),(1094,123709487833238),(1095,1013428127148531847),(1096,9408852905719019782279),(1097,7933005284632488460420),(1098,8486529217774857560160),(1099,1639371844329701445),(1100,1603343596663906372),(1101,118209849401479),(1102,1040453574143320214),(1103,3449209),(1104,9408699764637844127892),(1105,175934678630432),(1106,14362771559),(1107,12416393256),(1109,12544812900800778641428),(1110,34155881083315910609543200),(1111,1071984270166769833),(1112,1026930677478531177),(1113,21542936680),(1114,564567155623429272985993978004),(1115,127005942423702),(1116,13134590744420476952649),(1117,12349366422),(1118,954842291477291049),(1119,16711622680),(1120,508962289404780617),(1121,968384434159386751),(1122,9408924972108949561510),(1123,86871619936289),(1124,3449161),(1125,99136086627470547662479430),(1126,257520848090832965900962103304),(1127,77077913344508114605703313),(1128,7647018130937722546051923184918536),(1129,229254684647492),(1130,1080973869852729385),(1131,17047126103),(1132,194069977014340),(1133,1481739808916807753),(1134,107598382910851807147368453),(1135,12987016787981905764384),(1136,633898146676441616215547707565),(1137,8302025743298779676831),(1138,9445818464106941382829),(1139,171521090423769054592253014266890599022622),(1140,10920981455571303841800),(1141,3514697),(1142,16711581780),(1143,10330613552982870114321),(1144,1026930678283542597),(1145,1531279404817883209),(1146,31435465893736026298941448),(1147,250091696365773245791533867033),(1148,25503309916),(1149,549697972062271710891632468118),(1150,186923486978116),(1151,16711581796),(1152,1878060425221546052),(1153,3579091739247865233428),(1154,119860593524916),(1155,279807093712985204193264795680),(1156,14899929111),(1157,1531279404348022804),(1158,60148044490977614657822788),(1159,1044947826981871749),(1160,8117288054694513614981),(1161,2287612460463764455441),(1162,136901949825174),(1163,1265567026333163540),(1164,70126110207819738898301060),(1165,2271892347914856037619194541916176),(1166,1148548761561579679),(1167,1010265461698437987236542169120),(1168,140203706269855),(1169,62870636653085369849487502),(1170,121510062096480),(1171,72845455256526777146785932),(1172,815238954265788563),(1173,1157562009606586455),(1174,8302025743298712887456),(1175,981897982156013608),(1176,186926976696405),(1177,208914793406556),(1178,2555846082063747991168796903096350),(1179,15532644956004581810249),(1180,1044949476249747589),(1181,113260906135695),(1182,89464347903039054343880729),(1183,89464679944432381115809817),(1184,72845455265533977341075592),(1185,139650795937950),(1186,8117346603139205333137),(1187,122057871532118),(1188,123709756727494),(1189,14430027923),(1190,1117010915222388856),(1191,77380661411839072690700375),(1192,1153061707440439455),(1193,896317491789316228),(1194,101167217672229),(1195,32644834507266018540814344),(1196,140202833797270),(1197,1035946124144607385),(1198,828754151395762311),(1199,1585320400517701664),(1201,60755311648188496002293896),(1202,140754602934383),(1203,16644882519),(1204,828750302635278469),(1205,1121528813870391480),(1206,27808430103891370167156756),(1207,104466155298973),(1208,101167217582213),(1209,101167216762901),(1210,1035937873579024425),(1211,1148541614467629206),(1212,99135754568056224505733137),(1213,1080989263015518249),(1214,101165137207431),(1215,127005942268039),(1216,549697367230418014353709252753),(1217,70126110207823587592184006),(1218,1035932380249309352),(1219,99517547618454),(1220,27808430103891370167140360),(1221,59243416400319521383055493),(1222,72846082459336082153635976),(1223,9445881515601102094542),(1224,14899929247),(1225,122060220711047),(1226,631416825582898108735095644185),(1227,1441205211233648665),(1228,140754602934335),(1229,123314603042287727034376258),(1230,12986944727639021322271),(1231,1657456611449176112),(1232,1026940575633997924),(1233,968373436358566035),(1234,122060220735623),(1235,126458199482454),(1236,486442092378890272),(1237,8560329674634894262425),(1238,4219251282054889266484086431613062),(1239,1117018059497611305),(1240,1531277205727518788),(1241,18858582120),(1242,10330559504839942021139),(1243,539798078082707638762419142796),(1244,122060220711071),(1245,10367538570177045381128),(1246,17046929529),(1247,139652339015766),(1248,99135754586077220420763656),(1249,8117490718327281189009),(1250,136354877923448),(1251,1071984270166909129),(1252,62870636594536924620849285),(1253,186923084324932),(1254,62871559003799854209179781),(1255,12987016787981905797152),(1256,15053002578593220976646),(1257,1148550411634532553),(1258,10330505466592283009046),(1259,1144032512986611838),(1260,1603343596731015236),(1261,15089828501747556081668),(1262,1585320400853270560),(1263,1878063174000615460),(1264,2271892346101135253292025345753104),(1265,229255758520412),(1266,127008492937417),(1267,1153061708514517214),(1268,1603411766451937316),(1269,27985092685),(1270,85771570913305),(1271,25502244956),(1272,104465752727702),(1273,1531347583196438595),(1274,3088713),(1275,10330505466592283009044),(1276,596747854320938922644857962632),(1277,1148550411701772454),(1278,6789217058628868120709),(1279,118210252030111),(1280,968390478251327518),(1281,4464580495730469937225),(1282,7932928713543084351635),(1283,1153061708514443471),(1284,1441178272192004127),(1285,222108462751785),(1286,77380144799411770892746909),(1287,33853944789819434585333764),(1288,5030552625516973389041000359534712),(1289,122060220211335),(1290,36574175502956331287314473),(1291,7674638256168252850309),(1292,9408924972110090674345),(1293,567511831393189918),(1295,1148550411634417862),(1296,1589837195694014549),(1297,6653202347212602459042547480469529),(1298,122608969900183),(1299,981886983952621719),(1300,9445746393866841956512),(1301,123709487833241),(1302,1044962120633180246),(1303,4464621025928227135520),(1304,1080989266169765993),(1305,1040455223679312073),(1306,14430027929),(1307,1148554810351878313),(1308,13577312604388730871825),(1309,4169450606599229636625),(1310,1335449),(1311,828750302635262087),(1312,62870636653085369849487496),(1314,968375085693083784),(1315,55616491367525793297211525),(1317,10810269458237556883522),(1318,8560329699926614810820),(1319,77380144848956865694474416),(1320,9445818456959444656288),(1321,9445818456959444811977),(1322,140754200109225),(1323,815235105438089240),(1324,1148545463832142025),(1325,8117490718327281188997),(1326,13909313446075121041416),(1327,9445881516150522241214),(1328,206716307120201),(1329,1148544912465641638),(1330,4464580480335830614024),(1331,15436030019),(1332,9445881514501254660255),(1333,123709756727431),(1334,9445746397715132317841),(1335,1585320401323089951),(1336,1441185968370737169),(1337,1148550411634614494),(1338,9445881507353287975057),(1339,14899929223),(1340,72846340682231216505757705),(1341,140202833797255),(1342,9408960997608909955229),(1343,10330505461644010897425),(1344,12986944728738600050713),(1345,8302034745000006516893),(1346,968373436022988947),(1347,8302034746649542385821),(1348,13577312605488242302993),(1349,13577312605488242360361),(1350,9150634525732254580777),(1351,69521536649080876564021382),(1352,8523301086745326813319),(1353,1080990367828877417),(1354,837764100033667234),(1355,140202833797273),(1356,12986944728737324982289),(1357,8560068465856640852101),(1358,70125261608051102956265608),(1359,127008962560169),(1360,8892375602350102446216),(1361,631421964071222995437049077910),(1362,3911128625126249611310),(1363,1261055726500126728),(1364,7416419867933875028103),(1365,1711493214806876252),(1366,8301863581822666064020),(1367,15101255839),(1368,1441243150290386976),(1369,8486470657788112715910),(1370,13134550210373489336356),(1371,7896021699202881994838),(1372,130857387729065),(1373,1745059),(1374,1008926177124515936),(1375,14899929235),(1376,17047535737),(1377,119687567288493311217205314),(1378,15089819494548301324294),(1379,1585320401457291295),(1380,62267059304100378577125510),(1381,130857387474983),(1382,77380144799411771899764896),(1383,208914457780309),(1384,940932356833184385908892803076),(1385,828750302635253896),(1386,1013411081899679892),(1387,1335416),(1388,1116980128896811128),(1389,15436513367),(1390,9445818456959310102673),(1391,15436513407),(1393,1148554809680756848),(1394,9150598493085333971064),(1395,140754602959007),(1396,15436513401),(1397,828761848245624985),(1398,999917328065093785),(1399,492749102924242514252317917318),(1400,89464347903039054343864345),(1401,1013429776953188485),(1402,32039854985043497655459879),(1403,2150175607069896720337864199553028),(1404,2150158272886700134584116373004294),(1405,3579051173861843451924),(1406,1013431426018943123),(1407,497707513021973672249233834118),(1408,17047126137),(1409,13577312604388730724400),(1410,59243748473242993550229637),(1411,140201625510047),(1412,9408956494009484279928),(1413,810727102663041033),(1414,693314430718719309226593951766),(1415,74959267587872811111186552),(1416,139653009899607),(1417,126458870366295),(1418,9408879910272407773346),(1419,12987016787981905371153),(1420,720662262176702604),(1421,136905372737705),(1422,1261055726500126740),(1423,9150490368207477612664),(1424,8412471985919958523928),(1425,4464580493531446640672),(1426,1080962877890699369),(1427,207265525964892),(1428,5030582337588962836726142026809464),(1429,1121484278817038472),(1430,10330568516987066195975),(1431,1004404982089474194),(1432,1148538315932745878),(1433,127005741097110),(1434,9445881507353221210272),(1435,85772108308513),(1436,8412471989218493407262),(1437,13577312605488040771625),(1438,106393737078142450761539609),(1439,1035953269560516713),(1440,1035953272043544681),(1441,65894058146376852752597022),(1442,1085495069048594558),(1443,118210788794515),(1444,1026919682362122313),(1445,4464440851152645595156),(1446,14906410421716353622048),(1447,8117526747124300128389),(1448,67103020796430335752716433),(1449,68009715161141307633746065),(1450,1148512474120863894),(1451,1261096408027676680),(1452,963854443031330902),(1453,810734800855113753),(1454,136354475016279),(1455,4464621025928092917785),(1456,16644472919),(1457,136349643104280),(1458,1148540514956050612),(1459,62870046294216368882516103),(1460,15975317239537992908817),(1461,1335320),(1462,9445881516150925041883),(1463,693321382779867170222953979929),(1464,14295662692),(1465,127006344994951),(1466,127006345175209),(1467,1026930677142986857),(1468,139653010104416),(1469,139653413142568),(1470,85771571437601),(1471,815244451823952005),(1472,117661972242516),(1473,127008023060633),(1474,8486515704233505390726),(1475,2150158270771006118226982751887364),(1476,86871082541081),(1478,13134568226422340100169),(1480,968382232652865668),(1481,810732054760718352),(1482,8191322731717166416004),(1483,123709756727446),(1484,14362771577),(1485,130857387475107),(1486,9445881520549038579892),(1488,7932829618957179732100),(1489,995397782834733202),(1490,1116972980930379863),(1491,140202162307231),(1492,17047126119),(1493,14611262516536061198367),(1494,8412526007673063907401),(1495,1013429776953016465),(1496,8301958159064376705157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc375855f128d 0x8ce1b4826b0f66 0x8cc135c54d080d 0x1ec449284510696) (w 0x13cc2c94233851e 0xda42d388d68603 0x1ec218bc28f0f62 0xc021b2c28f0a96)) (q (w 0x1ebc1b287a70956 0x1dfc2b087a9062e 0x116c32f868d01e2 0x24940c6837507da) (w 0x9aa180c28f0f62 0xd2c4928451066e 0x258a135c28f0f62 0x153420443178106))) (q (q (w 0xd2c1db83bd062e 0xa3c3d8892508a2 0x1bac45f826b1256 0x8cc14787b10602) (w 0x1bac432872c84d7 0x1e8a180c18d030e 0xd961b4826b1322 0x1ac4443854d03d9)) (q (w 0x1dfa0f6c7b10602 0x152c55543a58b92 0x59c3d985890f5e 0x7b43d8879b0f56) (w 0xf5c07983650e5a 0x117c48283df0602 0x2494119826b0f46 0xfb41b4834b051e)))) (q (q (q (w 0x15643d8416786ea 0x8ce58087b083db 0x1564135c54d0f61 0x2d3c387428f8f42) (w 0x31419d870f0342 0xedc1dd83d714d6 0x1d345b283eb13ca 0x149c198833702ce)) (q (w 0xd9655386ea8697 0xa3c3d4834b1731 0x2d944f3428f8f42 0xda6220872c8697) (w 0x1ec21dbc9d31601 0x111c48243bb8aae 0x7d439643bd8882 0xf14012861683eb))) (q (q (w 0x14e41ed40258786 0x6043cd83a487bf 0x2641ab43a58dd6 0x271c3d4440985a6) (w 0xb1401183c688af 0x6a4230445f8372 0x121e43e84548353 0x2722229c19308a5)) (q (w 0x59c23244f780ee 0x46413b451188d2 0x9620880248a6f 0xf5c06383e90a71) (w 0xb3c3a680e5168e 0x17c3cf40e58796 0xbc098821687d3 0x155c54b87b28263))))) (q (q (q (q (w 0x61425c8b22842f 0x1b1c3cf87b1071a 0x1cb42a683ed0efe 0x4c403d807500fa) (w 0x1c3a017c02f021a 0xf9429c8131880a 0x35c07288551296 0x1e7c1f4807d0d4e)) (q (w 0x4c448240e58e9a 0x21544a582f907ca 0x4c6072830310de 0xaf41ec82e114c9) (w 0x1a9c06b81310796 0x35e07280ff00ae 0x2332098c04d07b1 0xf641eb82e1081e))) (q (q (w 0x1d4363838d030a 0x15c072813101ae 0x85c3d240d781fe 0x155c43a40d781ae) (w 0x35e13583cd01ae 0x1e942a682170f61 0x1a22017c0d7005e 0x10542e640d79202)) (q (w 0x1b1c577870e81cb 0xbcc17e879f1532 0xbc3a685590f52 0xf641e6857310ea) (w 0xf5c20789590f4a 0xbe35088870226 0x2c0401780ff0ac9 0x3ac06d402f84d6)))) (q (q (q (w 0x3ae2108a8081b7 0xb541f580c50675 0x15341dd41318a72 0x1360268b66830b) (w 0x85e21684331209 0x4c20c5c18b14fd 0xf5406d83cb059e 0x1d3418183d707d2)) (q (w 0xb3c06d83ca8263 0x1c3c167c79f07d2 0x6143d98b6507da 0xeee14985cc871b) (w 0x1f3c3d743d9932e 0xf64505877f145e 0x221c22c83770bf2 0xcfc1c6840f0d42))) (q (q (w 0x183c3d583f10f36 0x3fc5b285650d46 0x1e940c684490e5a 0x1ec40c287b3086a) (w 0x2ba401786eb0a9a 0x6a21c6c54d0f62 0xfb40c287b30b1a 0xe341eb41a9871a)) (q (w 0x90c106800687cb 0x2d405d81930152 0x1dfc02b809304c2 0x62c4ea812d0d8e) (w 0x6143d983e501e6 0x159435185d9065a 0x15343d880ff059e 0x6343a683ed071a)))))) (q (q (q (q (q (w 0x1bac19881a90f4a 0x2c2c468418b805e 0x6340c58375075a 0x159419881a90f4a) (w 0x3fc01786eb059e 0xfb41c6854d0f62 0x14bc2cb89648317 0x15fa198c3750756)) (q (w 0x1e942cb838b0dca 0x68423143e58f5e 0x1d3c363833107ca 0x1a340c587af09e6) (w 0x1ecc16785650d3e 0x15343d880ff030a 0x15443d383ed071a 0x1ebc27983e48317))) (q (q (w 0x1c3c53b818a859f 0xbf4574418b871a 0xe344c9854d0f62 0xcc61bb85ae85fb) (w 0xdc40548243047d 0x98427b80b50326 0x1684184877f06ea 0x79c01686c705c2)) (q (w 0xf5415e82db0066 0x1ecc17e80db0796 0x1a84475818b030a 0x4c43cf87a50aca) (w 0x1ec407f802f0dd6 0x11b41f6838d0a9a 0xd2c5c2403396e2 0xcc0d4858d14ee)))) (q (q (q (w 0x4c40c581850f66 0x118a019c3ed071a 0x1a8c2ec8909161a 0x1bac147879f14c2) (w 0x15343d88131005e 0xefc01987af07da 0x6a60c287b3071a 0x1a342a882cf0f4d)) (q (w 0x29840d4823f8d3e 0x1ec407f80330f5e 0x1e7c0c287b30a9a 0x6a61f6838d0262) (w 0xcc3d7823f14c1 0x1e7c0c287b301fe 0xe342a687b10262 0x3cc586423f87da))) (q (q (w 0x8fc4ac83d5125a 0x6143d981a9120a 0x298435185d90316 0xbc37581310f3e) (w 0x15343d880330f5e 0xce38783ed071a 0x35e24c80d70a61 0x12a454441318a0e)) (q (w 0x67c06e8bb08317 0x6a643d88aa81bb 0x159211fc87b1215 0x2b2c0f7428f8972) (w 0x13b4185852b05c2 0x2b2a167c069096e 0x93c54581ef0a0a 0xbf65b186f485b7))))) (q (q (q (q (w 0x167a1a5c11f116d 0x168a1c6c0f501f2 0xbdc32b43e58526 0x10564df881087d3) (w 0x1de2219c55b0e85 0x191434044b78aae 0x12e452e828e89db 0x6bc3ba44f780d2)) (q (w 0x14ae2ab87048a0f 0x26fa2d1c5570f31 0x156c3cb45b58ab6 0x19162ad86f48c2f) (w 0x203a326c55b0e69 0x1c0232bc78911d2 0x1c1a31ec6e90c7a 0x43c4bf465982fe))) (q (q (w 0x1b96090897e8d03 0x1d3e06c80e909d9 0x219642786db03dd 0x298a437cb990f61) (w 0x1e2217dc1e105f6 0x13145a246178c2e 0x1daa3c4c1af0eea 0x1e262b987890ab2)) (q (w 0x131c17084f70e91 0x2d1428b8b9b0586 0x1dd42b9876b1086 0xed423341af835e) (w 0x1dd60d088ce88cf 0x19543ab8559035d 0x11320d7cb6b0f12 0xd0c22a845907e2)))) (q (q (q (w 0x11362ab87448687 0x16c2f184bd1215 0x464564894a8cab 0xb6c3d447579136) (w 0xc3454582e10906 0xb6e127893d00d2 0x141416784830f51 0x17dc0e784bc859f)) (q (w 0x17842f983f3078a 0x1eac0dc85df0bc6 0x24f434c887b0f36 0x93c35185b315e2) (w 0xc2c16282bf1382 0x1a84475830d06f2 0xafe03484b30aca 0x14c429a8305059d))) (q (q (w 0xb3e29482da858b 0xb6e3108ac5078d 0xc1416d855905d9 0xb14167853306f2) (w 0x1a3449e82bf0086 0x1a7c2d9887b11d6 0x159435186990d42 0x12cc2ad879b049e)) (q (w 0x66459542bf8dd6 0x50e0a181768333 0x141a162cb450a0d 0x2d62167c8250ebe) (w 0x3b406d42db8226 0xc160ce891081b7 0x2702186c19b16a5 0x112c39043c7895a))))))) (q (q (q (q (q (q (w 0xf9e1d183e68a53 0xbc2299c1931301 0x93448942f1865a 0x173410482488bc3) (w 0x9264f785f68413 0x2ec05982370151 0x1cec24d8738846f 0x17ce1d786368937)) (q (w 0x2032390c58d16d9 0xd3c3fe475f835e 0x1e2600784ec869f 0x24da412c1450282) (w 0x163c56e4843895a 0xe0e1c183f490eb 0x26e04d84ff06ad 0x83c10a8521000d))) (q (q (w 0x2c0088088842b 0xfd625f888286af 0x30e061814102a1 0xe860c683a10fa9) (w 0x55227fc5ed0ed9 0x1f409a4521904a 0x17b61488274826b 0x1f5618d834d1305)) (q (w 0x21f603181890ca5 0xfaa43fca830a71 0x1c221f5c14507fa 0xd44325470980fe) (w 0xb4454e435193b6 0x14760a2851c85a3 0x160a441c24d064d 0x11044dc48a98886)))) (q (q (q (w 0x16c617985b09157 0x233607180d512a5 0x2aa2468c41f0bf1 0x41c4ac48e98222) (w 0x17d43588ace820f 0xbb4485861f0c92 0xe141bc803f0906 0x24f4298812b0b42)) (q (w 0x17a431186890a6a 0x8fc279824f0ba2 0x4ae03482c30962 0x120e1f983fb1235) (w 0x6ac09680411589 0xd64195891b0312 0x1d9447585430eda 0x13dc34c86a110f6))) (q (q (w 0x1a416184b10aca 0x153c4088a150c3f 0x282c2fb893d045a 0x202c3de84bd0b3e) (w 0x176423687a30002 0x33406584b10b66 0x149c02186569203 0x202c3de861f09ee)) (q (w 0x1a416184b103ca 0x176423687a30002 0x153c40846578b66 0x195e3d189010cae) (w 0xff4234843b0009 0x204443a858f0806 0x187c38c8735076a 0x5ec0bf86d1101e))))) (q (q (q (q (w 0x195c09781ab0256 0x2014034880b0f7a 0x176423687a30002 0x14325890a800b) (w 0x167c36c88f28c3f 0x1db42d083590082 0x334002862b0c96 0xb0c40587bd0196)) (q (w 0xba41608af88caf 0x21d656289d085d3 0xe5c0c4824d0ca5 0x17d431c847509e6) (w 0xba443a80430582 0x1db42d0854306b2 0x4315864b0cde 0x1e8c30f8657000a))) (q (q (w 0x11b440587bd00d2 0x2aa002c2c30962 0x1ea201ec03d0116 0x12e4252879f076e) (w 0x1222021c1e5164a 0x19ec1248413074a 0xac412383f70d6a 0x1764307879b0f56)) (q (w 0x221c34c885f0d46 0xa2c02185650d42 0x1ec40c681e5024a 0x794092828b0bda) (w 0x2ae09f84548117 0x221c04587a10066 0x63402185650d42 0x221c05540438f62)))) (q (q (q (w 0x1ec407f85650d42 0x1e8401980f3031a 0x2cb2045c7a10a9a 0x2b144ed8059008a) (w 0xd4457d4045819a 0x8ac1178045078a 0x17e42e68a0b132e 0x104420b818d0656)) (q (w 0x1ac400189dc808b 0x63443d86490cb6 0x27744f5865a8007 0x63400183c30682) (w 0x2cec57140038f42 0x117c0f440ab859a 0x1ea4055806911e6 0x1a342ad87b10ac2))) (q (q (w 0x1ecc118822b0cbe 0x2b0c14a899708aa 0x186c2f185fb1416 0x2cb456284bd0b3e) (w 0x1eac30785d90b66 0xf0c001818d0f36 0x1e841e280cd0196 0x2cec01240ab8f46)) (q (w 0x265c1d085cd0462 0x175c2d3860d0f5e 0x276c5058b2d0f52 0xcac2fc859f0ac2) (w 0x104456187b10f66 0x156c2078419082e 0x2ac33286930d6a 0xc0c6879b0f56)))))) (q (q (q (q (q (w 0x1e8c1e280cd0196 0x2b1409440258f42 0x105c20883cf0656 0x196c59686b5008a) (w 0x192c43d860f0bb2 0x1eac3d08003004a 0xe3d1818d0f36 0x2e72012c26b0f41)) (q (w 0x1ec414a87b30b12 0x16b44f04045831a 0x7a40f7803d08e2 0x2b1402c81cf025a) (w 0x1ad44ee835b078a 0x16dc2de88870792 0x21ec42f87650bd6 0x181c304860b0c1a))) (q (q (w 0x16e42fe8247008a 0x1ebc26b879b0f56 0x6341df80030f62 0x257a01ec79f07ee) (w 0x105c208832b1336 0x14b40124045923e 0x1143d187a10066 0x1e6c0c6860d110e)) (q (w 0x24cc16640458f56 0x1d2c46f899b1362 0x1141fb851313ba 0x186c0c6879b0f56) (w 0x16dc303885f10f6 0x11630688870c12 0x115420789e515d1 0x3fc2b286a1110e)))) (q (q (q (w 0x1e840c68033004a 0xd5428140ab8f3e 0x2d6c22a40ff844a 0x2bfa09fc40f0892) (w 0x1bac3878b9311d2 0x73e0bd879f0302 0x1442112cb250ac9 0x8be2c683ff0e26)) (q (w 0x13da124ca8f1209 0x1e7c17083cb057a 0x29ec4f283d501b6 0xbc37584350802) (w 0x2d7c09f858081b7 0x1c3c06d87a510c2 0x2e6401780330dd6 0x36e3d484f30f42))) (q (q (w 0x1e94182843500dd 0x9441f683f70d8e 0x13cc1618a03057e 0x12ac387856310de) (w 0x1b1c4d9817c80df 0x6540d086eb0e5a 0xf6c23180f3033e 0xfdc3d2843507ce)) (q (w 0x158c43782f307da 0xb36563872c827f 0x1e7c09f8b270ac9 0x12ac06d870f00de) (w 0x9ac037cb010f52 0x9c37540db8f42 0x14fc46487a50eda 0x12ac29a86890d16))))) (q (q (q (q (w 0x21dc353413f89e6 0xec04680910452 0x167c0aa815b0bfa 0x32c1f686d90656) (w 0x16ac2a180c911ba 0x1d3443d8667047e 0x13cc255879b0f56 0xc1655283c285d3)) (q (w 0x8b423a866d0c92 0x17a4344893d1676 0xd4612784f30956 0xd4438781a105d1) (w 0x1e9436380270dd6 0xe2c1c28379071e 0x1eac3cf88f1027e 0x4fe127846d0f36))) (q (q (w 0xba6255866713b1 0xa1a8c4c91499 0x2662001c3bf07ee 0x17842c58355881e) (w 0x157c07d87b310ae 0x6540d0872d0d8e 0xb843d186eb02f6 0x2bd42f0438580ae)) (q (w 0x62419589db0ca6 0x235a1c0c24f0702 0x1e43538afd0eaa 0x15c1c283810d8e) (w 0xbc418d832505ee 0xd443d180030f4a 0x1eac17482bd0592 0x13241df846d0f36)))) (q (q (q (w 0x2b3c3758375027e 0x12ac42f82eb09e6 0x1ecc11e862885d3 0x36c09f830305e3) (w 0x1aa43d4806f0f62 0x1ec406d813f0992 0x2cec28287a900de 0x1c3c1748689049e)) (q (w 0x1ea403787b101b6 0xaf444583c285d3 0xfdc1c88b93064a 0xdd417480270f4a) (w 0x36c09f84c90606 0xba63d4806f0f62 0x9c3d283f710d9 0xbde27984ab049e))) (q (q (w 0x2eaa1c0c18d13b9 0x93c43643858b92 0x1bfa1c8c4f30956 0x29f417843a18b92) (w 0x1eac15883a10e5a 0xe961f6824f0f36 0xe940bd875505e1 0xe043d2839107da)) (q (w 0x221c17b86eb0e1e 0x1a4c348860f0bb2 0x4fc18182e90a6a 0x93c03787b101b6) (w 0x1be3d484f30956 0x3843d040db8ab2 0xc5a070c3ed07ee 0x1b1c092870f117e)))))))) (q (q (q (q (q (q (q (w 0x164c1c5879f1472 0x9c3d284ab09e6 0x24ca09fc0db0f62 0x11d415e870f01c2) (w 0x1e9425584f30cce 0x217c06d87b1004e 0x229206dc13f0d12 0x1bc1fb87a10066)) (q (w 0x1ad431640e19266 0x16142fd840f0c32 0x2cec14882310a0a 0x221c4cb86130b26) (w 0x1ac430785b30d1a 0x63407086b30d5e 0x1bac27984ab0f56 0x4fe3d9824f01b6))) (q (q (w 0x5fc288843d0e59 0x186456842e982f6 0xbc61a085fb0b9a 0x1ba17bc3650f45) (w 0x1e943ac8317914a 0x1ba09fc7b3027e 0x4fe09f83418aba 0x164c15a83ef0c59)) (q (w 0x1abc358868d110e 0x38415ac18d049e 0x11430082b10532 0x17ec2fe820b0c32) (w 0x6d41a085090a16 0x1bc25584f3049e 0x1eac06d86eb031a 0x1a2442f80e08417)))) (q (q (q (w 0x1e9410580e19676 0xd043d9813f0b16 0x16b44cd413f849e 0x10ac1c9420b89e6) (w 0xac450d82f700c6 0x1e942c5875905d2 0x17ec2fe86330416 0x1ecc255879b0f56)) (q (w 0x164c12780db0dd6 0x183c2ec86890d5e 0x199c33585090a16 0x11d406b81310cde) (w 0x1bc27984ab027e 0x36c0f2828b049e 0x164c08e890681af 0x1bac0f2824f031a))) (q (q (w 0x13cc255811d8716 0x255a098c0db01ae 0x1e8c3d082e511e2 0xc0c23687590a9a) (w 0x12ac14583410f66 0x36c375806909e6 0x1e9403781e501ae 0x1fa418b40d78262)) (q (w 0xd043d980d708fe 0x35e03781ed00de 0x4c61fb80330f41 0x35c3d2824f01c1) (w 0x24cc1fc84ea81c3 0x286a09fc4f30b5a 0x1ab43348475056a 0x18642fe84f30956))))) (q (q (q (q (w 0x1144cb813f0bf6 0x384284850b0bfa 0x1e6c3d580d70f4a 0x36c375824f036a) (w 0xd0425584f300de 0x16cc240893e808b 0x36c375824f008a 0x298401240d780de)) (q (w 0x9633786a3171a 0x29843d187590f61 0x2cec345889f0ac2 0x4743d2802501ae) (w 0x93c1a087b3008a 0x12ac279806f01b6 0x163c069896a804b 0x8bc0798b56808b))) (q (q (w 0x1be0c287b312b2 0x1ebc26980250f4d 0x35e01288fe81a7 0x1e8413880e18efe) (w 0x9044c2411d8a9a 0x6d625e83c4827f 0x235a0f6c25f04b1 0x2b6c08e87af0e8e)) (q (w 0x19f44798896823b 0x12f41e185710f3e 0x3e443d885f10d6 0x17840b8860701e6) (w 0x9c375879b14e2 0xa5c08e87a30a4e 0x152c1b787fc8417 0x8be2c784d907aa)))) (q (q (q (w 0x1dfc1058a070f65 0x1e843968905045e 0x10040ca83fd0d8e 0x11841f685110cc2) (w 0x4743d1858f042e 0x1142a58b488417 0x2414535879f0492 0x1c3a117c11d0f46)) (q (w 0x10d45d4420b8416 0x2d2402287a90ee2 0x4743d1854b0f3e 0x11658d820b065a) (w 0x4743d18a710f25 0x14142ae84568483 0x90430288670aee 0x103c21b872d052e))) (q (q (w 0x692120c11d0f46 0x100c08f86a7121e 0x144423083d7157e 0x1d6402f87b30482) (w 0x2c6c3bf804509ae 0x4743d180270416 0x2c6c11740458b1e 0x1141d783a9073a)) (q (w 0x4743e387a2808b 0x1e7a105c0450f5e 0x1ebc070820b14aa 0x162c14240e1808a) (w 0x3240d4420b81c2 0x23446581530c46 0x25240a2811705c2 0x66c2318375175e)))))) (q (q (q (q (q (w 0x1e7c3d3874d086e 0x2ebc4868948822f 0x12a427988f106ea 0x152c3d3814f0d8e) (w 0x1e8401386eb0f3e 0x1e8c02287af030a 0x3842c587b3023a 0x6a4064815a828b)) (q (w 0x1d4c26587ca82a7 0x54c35c85770a0a 0x118c20782170126 0x6843968297028a) (w 0x2eb41f6870f022e 0x940a7877f0d8e 0x1bac3cf854b0f4e 0x1e8402287af004e))) (q (q (w 0x3842c587b3030a 0x82a013c11d0f46 0x1143d78303047a 0x3842c5811d0f46) (w 0x107c2e64027804e 0xc040c38368808b 0xa24086819081c3 0x61c375872d0e1e)) (q (w 0x43601387a5031a 0x45e01381310f49 0x4761a5811f1565 0x47439688d901d5) (w 0x1e942b685890f66 0x23c41418117004e 0x22b43d784d90a96 0x43400480270f4a)))) (q (q (q (w 0x1e7c08b854b0f4e 0x1ec0d1813881d7 0xa0c07586eb0226 0x165429e820681d7) (w 0xf541908b65006e 0x137401389390692 0x1c2454a403780fe 0x2d9410a8255040a)) (q (w 0x126451d86c7121e 0x1ecc51b87af09e6 0x1ea401b82ef0aba 0x137403f8a551102) (w 0xa0c01387a50e9a 0xde08b854b0f4e 0xde01b80eb11d9 0x2afc2b3857b1751))) (q (q (w 0x17c3d486a70232 0xdc26e8a551102 0x2afc1b6875680bf 0xa0c44d86a71296) (w 0x23c201bc05f006e 0x5642a5816706a2 0x1a9c2ae80990f52 0x32425e82bd0076)) (q (w 0x1cb41de89030786 0xa542fb85fb0b92 0x196c30785d910f6 0x1bac0c684550cca) (w 0x1e6c3d5870f146a 0x1dfc08b80270f4a 0x1e844a5840f006e 0x1e9201dc7b3030a))))) (q (q (q (q (w 0x1bac4768027132a 0xec01b877f00bf 0x22fc4ad403b946a 0x1e9c01287af0e8e) (w 0xdc3bf81250a96 0x17e01b877f00be 0x23fc2368a2315bd 0x63435a865d1192)) (q (w 0x1dfc01387a50dd6 0x1e8401d840f006e 0x26602f87b3030a 0x9c3d284870f3d) (w 0xec20788c3022e 0x17c3d981850f42 0xbd40418aee81d7 0x2bbc02b88f48107))) (q (q (w 0x12c402682e10e9a 0x24c041879f11e2 0x113c363870f075a 0x5ec070818f120a) (w 0x11b401287af01d6 0x45c01387a50e9a 0xf4c1b680370efe 0x1ecc0c287a10076)) (q (w 0xee47f809900be 0x221c1ca404d90aa 0x17e33986750eca 0x14143d985890ff9) (w 0x5f2041c4850aba 0x17e33b805f0bb2 0x32c02f81d10105 0x1e6c3d5896d019a)))) (q (q (q (w 0xf4320849d031a 0x9c3d285270f4e 0x47c39680f30ac6 0x1a9c16b82d307ae) (w 0x1dfc08b80ab157e 0x1bac01b83030076 0xaf401387a5009a 0x1ea418882f505c2)) (q (w 0x35c3d7405f85e6 0xdc3bf805f0107 0x1dfa02fc03b07aa 0x2da2041c0370106) (w 0x1b1c1eb866501e6 0xc941ba83b30702 0x2ac02f803b0efe 0x1e9401b83030106))) (q (q (w 0x17e02686eb004e 0x17843d982910839 0x199435a83950826 0x175c2ec87650c1a) (w 0x1e6c3d5812d0ba2 0xf43208117031a 0x9c3d285270156 0x15c48483030ac6)) (q (w 0x20c2a587a700be 0x1bac01b803b0efe 0x135c069403d809a 0xf601b877f007a) (w 0x17e1ed82e111ed 0x23c402f80f30ba5 0xcb419b840680bf 0x13602686ea8107))))))) (q (q (q (q (q (q (w 0x63408b805f0f4d 0xec13587a100d2 0x13401387a50ac6 0xdc3bf803d0f3e) (w 0xc47640378a96 0xe01387a5006e 0x1dfc01b80f10f45 0xdc31440038006)) (q (w 0xdc13887a2804f 0xde01b83148077 0xec3bf80db11fd 0x9c3d980370f5e) (w 0xe47680030dd6 0x9e20d887114dd 0xde3b2865b0705 0x19fc19584fb159d))) (q (q (w 0xf60de85e68077 0x18c2026c091124d 0x252c312405f8b92 0xc119409987ce) (w 0x34e0018b608157 0x35e26081bf1355 0x71a06dc00310dd 0x8841318087005a)) (q (w 0x35c0ff831904b6 0x13040298b15037e 0x1f92016c1db153e 0x1ebc043ca610c22) (w 0xc3d8825d01af 0x7fc26380d681c3 0x1dc37586c701c2 0x76c00187b100f6)))) (q (q (q (w 0x1ee3cf88b701e6 0x38437581131731 0x76c0fe825b0d8e 0xc3d888b701e6) (w 0x38608c8b9881af 0x12403d80eb8d4e 0x1ec445b879f01ae 0x124075407b8006)) (q (w 0x129a06bc0030f62 0x1ebc06d85370242 0x1ec0de80d70f86 0x2c5405588b703b6) (w 0x3aa03dc0ab0e9a 0x1ec0e58b15007a 0x1ec43a688b7005a 0xb60ed80ab0006))) (q (q (w 0xf600180e10f61 0x36c03dc2f307b9 0x76c055803d04f2 0x13341f4403d899a) (w 0xd7418287a081af 0x14d415e82d50462 0x1a3401c82b10a62 0x1a7c064860f10f6)) (q (w 0x159431a86a30d32 0xc3d8879b0f56 0x183c55840e18312 0x159407086a301e6) (w 0x13543d3878309e6 0x87c11087af0312 0x8044fc86c7048a 0x1a9c0de807f1536))))) (q (q (q (q (w 0x1d34107803d01ae 0xc3d884cd03b6 0x79401688a70dd6 0xb841e887a2807b) (w 0x1c457840f07a6 0x76c266827901e6 0x2ac3a6803d101a 0xdf412582f081af)) (q (w 0x1e94298852f08ea 0xbcc3d3809909e6 0x145c3d780db0dda 0x217434680d70a0a) (w 0x1a5c34f866710be 0x1e6c3d585650d32 0x133400187b10606 0x35e00e80090156))) (q (q (w 0xc3d88a191731 0x1e0c06b40e18156 0x48408c86ed094e 0x3843d780d30f46) (w 0x1d3401e880d04f2 0x76c05580030f62 0x2c340198b3c807b 0x12f405887a10e1e)) (q (w 0x92c10085fb0062 0x17643cd87ab048a 0x298435088870d46 0x14c2018c0030f62) (w 0x1414121803109e6 0x18d4004869f0d1a 0x5fc096805b00ae 0x298435185d90e5a)))) (q (q (q (w 0x22ba018c0030f62 0x1b1c0188007144a 0x27fc13c80f3010e 0xc3d8874d101a) (w 0x229c37581db0156 0xf43cf802d03ca 0x8c40af8a1a8063 0x6240c580ad0562)) (q (w 0xe3c043806504a6 0xc454d86c700cb 0x76c05585730f56 0x1a3435185bf0c1e) (w 0x229c3758a610d3e 0xb400187b103ca 0x192018c03d0f3e 0x1a3435185bf0c1e))) (q (q (w 0x2d52032ca610d3e 0x7e40ed874d044e 0x27a4055802d03ee 0x177c0db870f011a) (w 0x1e6c07c80f50b32 0x1b1c53086990cce 0x1bac01e879f00ca 0x2ac2b981e5114e)) (q (w 0xc43d580030f62 0xb43d3801d01e6 0x3cc159872d0f5e 0x2cf2043c1db0156) (w 0xcca019c03312b2 0x1e8447880ad8caa 0x1cb40bf812d0066 0x17640ed879b0566)))))) (q (q (q (q (q (w 0x1a64333887b0d46 0x1e7c53086a1110e 0x79445386eb007a 0x7400187b10156) (w 0x21c01687a70f5e 0x58c1af809e8163 0xac405f81650496 0x27e2dd83e50b32)) (q (w 0x27c2ef81b708f5 0x23ac2ee879b0f56 0x4b402d86350d42 0x1a64333817f0bb2) (w 0x1ec453086a30c1e 0x1c3a02dc7a70006 0x16c15e8039011a 0x1cb40bf86350192))) (q (q (w 0x7ec04380b1023e 0x1b1c00e803103ee 0x1e7c3d387af00ca 0x79445386eb007a) (w 0x1ec40558573005a 0xbb200ec7ab0006 0xc2c187862106b2 0xc607c8127158a)) (q (w 0x23ac01880ad0259 0x242c066847f079a 0x1a6443d866711e2 0x1e843cd86a30bb2) (w 0x221c00e85690066 0x2ac3d38a610d42 0x1ec43d7803d0f3e 0x229c375817f0006)))) (q (q (q (w 0x1cb2018c1e5005a 0x742b480310566 0x2ac3e781db0156 0xc62b48278803b) (w 0x26d415880610dfd 0x3cc0fa817f025a 0x1dc100824504f2 0x1d3401881c31536)) (q (w 0x1e84260879b0f56 0x1a8c2ec860f0aa2 0x1a7c3468a890d8e 0x79445386eb14c2) (w 0x141401680030f62 0x7423687eb1572 0x11fc0ed80ab0ae6 0xf5a018c03d0f3e))) (q (q (w 0xb4018826d0afa 0x76055801d1572 0x1ec425187cd0f7d 0x745cc402d8006) (w 0x1ec40ed803d005a 0x275200ec0ab0006 0x1bc3d2818d0116 0xbc3758069077e)) (q (w 0xb4308828e805b 0x1e7a016c0030f62 0x943d7802d13a6 0xb63bf85510f4e) (w 0x73a018c9d30155 0x2cc4591872d04de 0xc7c48283751156 0x2c5c363807905a2))))) (q (q (q (q (w 0x296416b83f50dd6 0x12fc04c87a50156 0x743bf80250f4e 0x1ec43cf82f30012) (w 0x2e0c112840d0006 0x12fc04c87a507ee 0x1ebc59280250f4e 0x1ec43cf82f30062)) (q (w 0x2400e877f0006 0x1ec415f80258f42 0x36c01687a10006 0x743bf87af0156) (w 0x11640c3872c8067 0x14142c3840f0892 0x1a7c443868d1516 0x12e41c5828f0d42))) (q (q (w 0x1ebc055802d004a 0x1ec400e877f01b6 0x25643d240398006 0x2ac01981130072) (w 0xce05585ff01b6 0x1cb4563840d051d 0x103c21a84490f4a 0xb43d080250066)) (q (w 0x1dfc05580030f62 0x1e92012c0db003a 0x103c21a8449059a 0x1a8444385870067) (w 0x145c018879f051e 0x36c00e877f0156 0xf5a01cc0030f62 0xf606d80250ad2)))) (q (q (q (w 0x159435088870065 0x2c9406d80ab007a 0x7400187b10072 0x1bac02187a48067) (w 0xcc3d0802f12b2 0xc06d80250ad2 0x9600e877f0156 0x1ec43d0802d1731)) (q (w 0x114563402d8006 0x91c0c383ef0cf6 0x183c42f88870562 0x1eac35186990d42) (w 0x1e8a017c1870f36 0x156c3cf8b250062 0x1dfc017828f0aca 0xa44152872d005a))) (q (q (w 0x1ec4055801d004a 0xc4592402d8006 0x1dfc14785650f3e 0xc3d8855b0f46) (w 0x10d4539402f803a 0x1ec42ad87a30063 0xb43d280ab0006 0x5fc42a86ea8067)) (q (w 0x1cb42ad87a3086a 0x9400187b1054a 0xb601687a50156 0xac412780330f5d) (w 0x1dfc01786a30c1e 0xb400e80250522 0x9612385f6803b 0x4bc09680f91589))))))))) (q (q (q (q (q (q (q (q (w 0x26d4195863100c2 0xb61f783830662 0xc3d8801d15d1 0x763bb89e08007) (w 0xb2017c2ff03dd 0xcdc4c7402d8302 0xe621c8acc8067 0xee201ec0050fe5)) (q (w 0x46c32740438a2e 0x10c421d89a0808b 0x111c22089a080b7 0x156c2a7882a80c3) (w 0x1840018065900e 0x25bc10d40618126 0x1be0488767014a 0x5dc0bc81410089))) (q (q (w 0x184046819300de 0x1163b380910536 0x16c0018a1300c9 0x2684053839f0166) (w 0x1860ca83fd0806 0x20ac032c54f0005 0xc32043c55b00df 0xff420189a1023e)) (q (w 0x5440b6888c8117 0xa404388070116 0xe7c06180b30c9e 0xff44d080a7008a) (w 0x1840ca840300b6 0x62438e86d5008a 0x269403c8b948053 0xbcc1d8894b063a)))) (q (q (q (w 0x16e21883ea808b 0x1862398347141d 0x20ca043c43f07ad 0x1d744ad408b8ab2) (w 0x23a43a8896909da 0x46427640998226 0x10d4057409f8242 0x2b62ad89a68157)) (q (w 0x293a058c55b0e31 0xaec18d40c3899e 0x34e09081191722 0x202206bc4c51459) (w 0x156c40240db8ab6 0x3ae2ad880681c3 0x2cea078c4430d0d 0xeac23540f58d12))) (q (q (w 0x45e2088862821b 0xa08ec4ab09fd 0x2e8c0a840018002 0x4c61158a1a824f) (w 0x51620183fd001d 0x2cea069c0d31111 0x1ddc2e64153849e 0x57e2aa800282b3)) (q (w 0x277a0b1c8db12f1 0xb0c3c3416592aa 0xa9c0bb41678f0a 0x148c14f416d814a) (w 0x2bf415d416d82da 0x2bcc49c4177828a 0x62e00a8788830b 0x6462018afd07fa))))) (q (q (q (q (w 0x62a01ec03d100d 0x684086418b8032 0xde41b08308821b 0x13e20cdc6890c46) (w 0x25cc23d41a3858e 0x12a41618667047e 0x6de30789968353 0x62a0dfc5db08a9)) (q (w 0x2cd40c841c38746 0x4320e3c58b0eaa 0x10b449741cb8806 0x28a423584650746) (w 0x7d60f68a16839f 0x23842a284fd09c1 0x15120fbc36705f2 0x112c5a841f991f2))) (q (q (w 0x616519818483f7 0x1e5a100c5590f1d 0x13142f9420b80ca 0x85e5258332842b) (w 0xa06fc0df0005 0x3b40ad421f922a 0x8962ac87f881db 0xa0e2c1c50005)) (q (w 0x213400141bb8376 0x8be13f8002844f 0xa073c0e70005 0x21a4001423384d2) (w 0x8fe4288002847b 0xa074c0e90005 0x35400140d981b2 0x38e071800281ab)))) (q (q (q (w 0xa120c5530005 0xa1c001424984ce 0x7060e080028497 0xa129c27b0005) (w 0x25c4001425584fa 0x5ce0b9800284b3 0xa131c9a30005 0x2a140014267916a)) (q (w 0x9ae502800284d3 0xa137c9fd0005 0x27c4001427b930e 0x9fe277800284fb) (w 0xa141ca570005 0x24a400142859666 0xa264508002850f 0xa145caeb0005))) (q (q (w 0x2dfc001429996ea 0xad63a78002854f 0xa15fc8cd0005 0x59400142cd956e) (w 0x6a60d4800282cb 0x2002001c0ed0005 0x3c5a140ed80ca 0x19438142d1802a)) (q (w 0x70e1cc81c285ab 0x286a16bc1b30465 0x8c4172c5f70b92 0x174434482b102a6) (w 0x1f5c41e85730c0e 0x20044158797049e 0xb540af8065108a 0xd7417585cc85d3)))))) (q (q (q (q (q (w 0x13cc0a985930462 0x1734163889885db 0x278a178c2310a2a 0xdcc0c842f7954a) (w 0x2440ad80b31242 0x15c03186dd0762 0x7bc0ca843d053e 0x8a4149822b0e86)) (q (w 0x1e5c12782d50a0e 0x17642d982e5108a 0x20f42b982ed0d26 0x1e5c39289af0fae) (w 0xba442f8acf05aa 0x20ac279815f1002 0xba172c065108a 0xbdc2fa822d0c72))) (q (q (w 0x54c2c9835d05d6 0x182430585eb0d1a 0xc0c22882e50562 0x26bc3eb883d05aa) (w 0x217c5678797049e 0x13cc0af880105d2 0xbe03288451056 0x14ca172c945053d)) (q (w 0x56c106808d15b2 0x1e456c42e985ca 0x52c0fd80a70166 0x5b415282e90322) (w 0x10f40bd87250a0e 0x1b741d8817f0e86 0x19416a802f0312 0x52e1448298805f)))) (q (q (q (w 0x8fc062805109d9 0xa24129827d04e6 0x28cc01942ff8a0e 0x10d42348a510386) (w 0xc164fb87ee8603 0x28405282b505c9 0x10f418681790322 0x1b7407987430342)) (q (w 0x20f40d581290742 0x4a614887790fae 0x4a2184c241005d 0xe8409841298192) (w 0x4a418487ef127e 0x15cc3eb883d0562 0x16cc2ec860f024a 0x1c943cb8845049e))) (q (q (w 0xfb42d580f48253 0x248417482c30a0a 0x1b7421e82411056 0x5ec0bf81890e86) (w 0x1e5c12787790252 0xc243f78725108a 0x1a4c0af8801024a 0x160c28285971676)) (q (w 0x1c0c12782a51242 0x3d642287971056 0x1dd2094c44915d9 0x161a098c42f07fa) (w 0x95413a42e98a36 0x2dac5d086948613 0xc560ca8a0c8623 0x92e071824b0465))))) (q (q (q (q (w 0x1c9218bc2410001 0x49c0ad43198162 0x15cc0328414824f 0xc76250869c8637) (w 0x20420d9c1b31569 0x904403431f80ca 0xc9606f813c8643 0x1bea1a0c5590e3d)) (q (w 0x156440b43478ab2 0xd2e3ad87d88693 0x270a1a8c58d14bd 0x27d40f3435f880a) (w 0x155c3cb41e78aca 0x234074815a86c3 0xd9e032861686cb 0x1ae03581110265))) (q (q (w 0x21aa104c20907b1 0x100c1fe892f0226 0x1d740838b7a86d3 0x67c08981350c7e) (w 0x1e642b58360826b 0x1c447488911232 0x4d400482f50222 0x57c0cf8369039e)) (q (w 0x65c4ef41118482 0x4d60c383f711a6 0x155c3cc81290e56 0x159434c86a1110e) (w 0x1e043c887951462 0x1e2c3cb82410f1a 0xbcc0af87870222 0x4444e985a28223)))) (q (q (q (w 0x1943cb82010f2e 0x1e644e982008223 0x216a094c20b0aae 0x53401741978a72) (w 0x1f5426f8563038e 0x100c1fe853913ca 0x444120815f0e92 0x14c2017c4350252)) (q (w 0xac45678b0305e2 0x183c333885f0d1a 0x159435186990d3e 0x5ec3cb84f31462) (w 0x1504231858b0d8a 0x1e043c8802f08c2 0x9043c6815f0f0e 0x10d42b981290f2a))) (q (q (w 0x14d434d8796805f 0xcc24c858b09e6 0x70c3628a330f1e 0x10d401783750762) (w 0x4a43ca82410f1a 0x4d42d688e6805f 0x217c27983810d6a 0x1a84443874b0d32)) (q (w 0x1e5c518818d0aca 0x15cc017878b00ca 0x9043c687810f22 0x1ba41e6815f0f0e) (w 0x168c09487950222 0x234c34c402f8416 0x1e5c45885650223 0x9043c6816700ca))))))) (q (q (q (q (q (q (w 0x4a60af8787005e 0x4d612088b10415 0x1e5c2b287650d31 0x1e340af878700ca) (w 0x53601781350482 0x70e1878359078d 0x1ba40cf88a70279 0x199c3c083330caa)) (q (w 0x4a43c5802302ce 0x9043c6890b0192 0x4d42b2869910f6 0xbc3c2815f0f0e) (w 0x4a6032879700ae 0x272c09481c3042d 0x59c3c087910046 0x1a844758667029a))) (q (q (w 0x21ec120878d1216 0x1943cb85650d32 0x1e140af8787026a 0x57c0b38479005e) (w 0x1a6433382410f1a 0x4d403287970aca 0x8e3868367005e 0xf6a017c4b900b9)) (q (w 0x57c379405d90fe 0xa1409082b48253 0xc1c23a41358512 0x8b431c81ef0726) (w 0xbac46385150bea 0x29c42c982b11606 0x4d4011863d049e 0x199c42f868d159e)))) (q (q (q (w 0x1a6434f860f0b66 0x1b9c37e81030d46 0x13cc370847f0a4e 0x1c1415286e30df2) (w 0x156c37a82910aae 0xd1c12085650252 0x12cc2ad88848253 0x4a609484b5093e)) (q (w 0x231437882f30c89 0x1be459084ad03b6 0x274c25c86f0826b 0x156c3e886f50046) (w 0x155c3828347026a 0x7e209ac1290e02 0x90c0ad814d87da 0x248c05d80470506))) (q (q (w 0x2441da81a10b1a 0xcc407241678dc2 0x1912072c2c10686 0x94c14482831136) (w 0x91c07241c78dce 0x183c33388870562 0x159435186990d42 0x13c442140e5830e)) (q (w 0x57c2a286ad0de6 0x1bdc1da858d02ce 0x40c0e3802301ca 0xa9437182910dfa) (w 0x1be428b8135101a 0xa740f683470482 0x4a438085570e0a 0x274c37840e58dce))))) (q (q (q (q (w 0x155c382834701ca 0x156c37a81290e02 0x19e033888281cb 0x40e0e681db0046) (w 0x7fa0b3c8b314e1 0x131c12b81bb04a6 0x1bc408181670046 0x39435d818313a6)) (q (w 0xa74148855b0dea 0x1c1440682a50dc6 0x4a438086e70aae 0x1c0a072c347026a) (w 0x12b42b241038a56 0x81c01141298fc2 0x23a413587d8826b 0x71e13786dc82cf))) (q (q (w 0x58a0e7c11304f5 0x11520b1c4b10586 0xa7a0fcc383126a 0x7fe4a088311482) (w 0x28fc09e802b09d9 0x81e27e85448403 0x206a101c2030045 0x2c3a105c11304aa)) (q (w 0x85e0bc81750142 0x63439a8ae71009 0x5cc39d425782fe 0x1943a1426b8df6) (w 0x9ac0b985590507 0x1c0c32186448583 0x2840f142eb80ca 0x11242298179041a)))) (q (q (q (w 0x9e432282f1854a 0xbd638182a516d6 0x94c17a811f0c89 0x2cdc032870305d6) (w 0x63c16088c70d76 0x1c0a0c7c17b030e 0x2c6409342c18ab2 0xb02093c20f0122)) (q (w 0x1c62160c6fb00ca 0x95438b8271148a 0x5ec0dd815f0516 0x1cd2138c08104aa) (w 0x19418c42eb8ac2 0x2e2153c2a705eb 0x1a9419a82611276 0x414153808109da))) (q (q (w 0x2034105881b04e6 0x5cc0c78b6b04e2 0x2e6160828104aa 0x1cba0c7c1c10495) (w 0x4da125c6ab0306 0x63c125810501aa 0xa0412a817302f6 0x1cd205cc2c10172)) (q (w 0x25740f1418f8866 0x954125c27b04fe 0x9c408982ea84e3 0x1f62135c17304d6) (w 0x9bc34241c7838e 0x1940e3855b0da2 0x414087811304aa 0x5ec05c826b0306)))))) (q (q (q (q (q (w 0x95405c824b0582 0x13a05cc17b0582 0xa940bc827d014a 0x27b4383823b087a) (w 0x2e40bf857302f6 0x87c2ac8742809f 0x84439d81e30546 0x10d42ad8256814b)) (q (w 0x1dd415a41798af6 0xd5c4db423b82b6 0x2cc05b825f056a 0xdc44bb40b38122) (w 0x156c39a886b0166 0xff420182d1073e 0x1d0c04881790476 0x9e4117880d053a))) (q (q (w 0x4940bd80a504ee 0x13c10887291712 0x1ce2052c0b902fe 0x1d04271831d08fa) (w 0x97c39882d900ca 0x2dc03682350442 0x5441cf80a3013a 0x10045d180150e66)) (q (w 0x1cec1f683fd0806 0x2604880090022 0x1d0c2ad8a770e69 0x5243ba80330b16) (w 0x2440048157165e 0x844394880d053a 0x10d42e140098022 0x87c3a1855b0e6a)))) (q (q (q (w 0x2e24052800904f2 0x2e40bf817b0422 0x3643974009809e 0x206c14481d9044e) (w 0x9f443c88bb04ee 0x5fc027800904a6 0x38440f40098172 0x87c13e82f10023)) (q (w 0x1b4c39b82a50566 0x5ec004871b0ec6 0x2e40bf818d0312 0x47c58988048013) (w 0x16344a840338e6e 0xa94129823f09da 0x156c1178a10809f 0x7fc09f88310112))) (q (q (w 0xc4c1da8a69067a 0x13b4342858d06a2 0x27602782a50d56 0xd4418a88a9001d) (w 0x1f82051c43d0b1a 0x23044224005800a 0xa4002855b0fde 0x2002014c3ed0046)) (q (w 0x137c3ea8029044a 0x25c0ad84010482 0x161c14f836b06de 0x28c074800d160e) (w 0x1b72014c17b087a 0x296a052c6d10ab6 0x8bc014800f028a 0x28c28e80e9009e))))) (q (q (q (q (w 0x47c08d8115013a 0x5fc0048033087a 0x2e40928189031a 0x2482014c2a502f6) (w 0x4540278029027e 0xcc21e82a50236 0x2e40c6817f0012 0x13e175873a8053)) (q (w 0x1ca421a851f000d 0x90c1328a16800f 0x1c0a8858705fe 0xff40a2883f06a2) (w 0x234093880d06ca 0x464090872f01d2 0x2e24394804f086a 0x5fc00480330052))) (q (q (w 0x1e0bd80b9031a 0x1c1c08f85610e31 0x5fc00480070e3e 0x156c07a40078172) (w 0xad414c80650482 0xa945b9843d0086 0xf420080028013 0x5b40b580790fc2)) (q (w 0x62400486d1011a 0x8c17a82b505fa 0x10c14c850709da 0xa945b9811f022a) (w 0x1940bd810b087a 0x63a001c0070482 0xbf4001806502fe 0x804145400980ca)))) (q (q (q (w 0x5ec004825501be 0x289c10788268013 0x37c145822302a2 0x90423f8255059e) (w 0x14402984948053 0x1c842c680290246 0x1c0bd80090a2e 0x64423240098006)) (q (w 0x139417d857d0af2 0xad40dd89531522 0x141c144880d01d2 0x2412982990f9e) (w 0x1c120806502f6 0x203442982328013 0x10e42c3402984da 0xa40aa8afd0a36))) (q (q (w 0x2400b80c1018a 0x1b82004c00702f6 0x2417a40298cb2 0xd9417481448013) (w 0x1a5435d80e50067 0x5ec0bf81830e06 0x46421a800700ca 0x2408980290242)) (q (w 0x2034019403d8006 0x1cbc5c480e9024e 0xa401e86e30e52 0x44c21a81190242) (w 0x1c0bd80030012 0x1cdc0bf86f68007 0x44c08f8009918e 0x1940c680108053)))))))) (q (q (q (q (q (w 0x19417e80030052 0x2e8a008c0030052 0xca40a88477053a 0xa2c13380830446) (w 0x41406f814b02be 0x440b98255059e 0x90423f806502f6 0x460018029000e)) (q (w 0x1c6c014c1870e0d 0xce008800302e6 0xcc01ecb370e35 0xbd2001c0030022) (w 0x4601e800312b2 0x25c0ad85290289 0x23ec15a814109da 0x10f40d8804302ea))) (q (q (w 0xa945b982a10566 0x1cd439e87308067 0x1004399855b1406 0xf6032874307da) (w 0x86c1b281470e5d 0xf40aa815b0122 0x1ca40f081df056a 0x1943a18b390e72)) (q (w 0x114398403d8482 0x156c50182df0e6a 0x10045d187330016 0x5440ad83ed0806) (w 0x1d0c59c87390e52 0x244124824100ca 0x9e414e880d02f2 0x2e24142803d04ee)))) (q (q (q (w 0xcc03287430e52 0x1c0bf817b0006 0x25dc0fb82d08017 0x2ac4e98a0d04be) (w 0x145c3948065086a 0x2c326858d0e42 0x1940bf8b890e86 0x1c0018033050a)) (q (w 0x256437a400b82f6 0x2c03287030ab6 0x1bd2005c0110006 0x194381855b0712) (w 0x1124002403d8012 0x1fd403c855b08ee 0x7141af834d1316 0x8f435280e906ca))) (q (q (w 0x20540fd8091157a 0x6240c686d3103e 0x3c40d8829f007a 0xa945b982a10566) (w 0x5ec008800b0012 0xa14011824100ca 0x4da002c0070006 0x4da005c25501be)) (q (w 0x5ec001800504aa 0x38c06a801a8023 0x1a040058011007b 0x1c001800504aa) (w 0x1d435e400382f6 0x41438381830036 0x5ec09b8a3f027a 0x3bc4ae8276800b))))) (q (q (q (q (w 0x5ec00280e7007a 0x42c4be400584aa 0xc62005c255000a 0x14515800b0332) (w 0xb342ad86c28017 0xcd4188833b00ca 0x2dac07180d5065e 0x140058ad5024a)) (q (w 0xc2da400584aa 0x37c12a8ad48017 0x7cc0e44011800a 0x9dc120828b1286) (w 0x14001825504ea 0x60c0e3403d8022 0xb6a021c17b0e86 0x60c32640458ab6))) (q (q (w 0x10c0228075014a 0x44c087810500ca 0x4f40088255007a 0x9540bd800501be) (w 0xc0c38b10800b 0xc7c0858283000a 0x61c5bc40118226 0x193400280110006)) (q (w 0x46089810b0022 0xac1458b7d0e35 0x5ec071813300ea 0xae008800504aa) (w 0x155c01ec065103d 0x1600280031042 0xa45be81090035 0xac12a80df01aa)))) (q (q (q (w 0x9540bd8005026e 0xc29540058022 0x1132008c17f000a 0x542008c0110006) (w 0x6e046825902d6 0x26e2014c04b16cd 0x9d414d822712a6 0x47c21b82631176)) (q (w 0x2de2005c0110016 0x47c13a80e5031a 0x1400580090006 0x14ac0c680e08023) (w 0x14001800b0022 0xf40c682d48017 0x6a008c0050016 0x19456c401b81d2))) (q (w 0x5fc381401b8036 0x6c032802b8e86 0x14005817b0022 0x2c00282d48023) (w 0x62403286dc8037 0x4600580110036 0xa6c11382870fb1 0x1ec2750ef2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026874047126118425),(1,2088993),(2,1253409),(3,17114644513),(4,123155906756641),(5,101165606838305),(7,119860593524869),(8,101165607084065),(10,119860593524871),(12,119860593524883),(13,101165606117400),(14,63140601692129605245771591876732272656),(15,1261025489527685125),(17,1376296),(18,217710416240681),(19,3579082729298824781846),(20,62870304553144697360580743),(21,1116979579208007713),(22,7140101458947501073167453675315225),(23,89464975092337560468635655),(24,1148550411634614487),(25,77077544409592551460544662),(26,70126110207819738898407560),(27,3726679198787596525600),(28,77380661380305079072579744),(29,8276163986573572531339342392164418),(30,74960189934084796428894328),(38,72845455256526777952116878),(42,732891937652761055009616109585),(45,123709756268701),(46,4564091872093458728491768161214614),(47,381133865048022566926482073413704879431705),(48,4132561604457372360708),(50,249),(51,31434764813860839572635665),(53,64986551926765506207555719),(55,15301804132),(61,631419546256445735178121560214),(67,140202431144086),(69,131956831363184),(76,8855405539813737365657),(77,72845898136035275568423069),(79,131955824976004),(82,136353804320784),(85,9445881507353757843618),(86,15436791929),(87,1153061707238965410),(88,14362574969),(97,77380144848955216427032752),(103,391830211555139588),(105,70126220901798828529959044),(106,10268876947),(107,1085494517279514710),(108,10537312403),(109,126458199482470),(110,1013422626637553797),(111,10537345173),(113,10268876933),(114,105013561991192),(116,10537312389),(117,125358687854692),(118,14228062292),(127,15906668685),(129,139654620971032),(131,1148541614467260563),(134,9445746396615486447761),(136,207264452091972),(139,3984933619668760584224),(142,279807093602250689957939453977),(147,52291945368091361784529041),(148,13872915423709123878998),(149,18777495625969806758875034782032666644),(152,9408924968811823866001),(154,8560118009300698333224),(161,67102393593621030745907342),(162,1013431426018943109),(166,114857398681853877800272048),(167,4169419070954866417681),(169,1657386792662114345),(172,940866469711905580367965863982),(175,213),(176,106389051208803469509255191),(177,30528956027997586175893521),(178,15385413301176646828133),(179,614083246664772770601980952696),(180,139653412798585),(184,279245718563225617),(185,17114063001),(187,68010231742054406217244806),(190,10330361345906179227665),(194,70126220946838673094656133),(197,131956026753228),(200,1080987620459790493),(203,77077064749236480282009762),(205,125732454690528032190963780),(209,55531511914573),(212,15385413281934387880009),(213,1261030437329993745),(214,1153061708514517182),(215,17114095737),(217,13134824931601100218441),(218,122416283436329225825755142),(219,1950111969126514713),(220,160535408844804),(221,11611218085),(223,38387453493361539474243616),(224,11342749829),(225,6652929962923052896213875816955912),(229,1153045213423575185),(231,14429839513),(232,32040334546326975309561860),(234,3911169145425650507782),(241,1035923583082487942),(243,36573843402999164714557457),(246,1085469776657268881),(248,10920940892388331790341),(250,596749969941091719748711989381),(252,32154441112523213959870322421505662471475392938014),(255,5172611198900231597103011526221960),(257,8560118003803140194344),(259,77380144857962414540718253),(260,435579043897361968613344754113475248381977),(261,1148536114023514265),(266,9408924972110761762992),(267,41210571034729980558852987841370161272),(269,102266259734690),(274,126458065264724),(275,101166680875141),(279,2039993),(281,12349374612),(283,515045321926098099812703469702),(284,7895918115861831000198),(286,720663362090983564),(288,229),(296,4169450589554852831249),(297,1515689),(298,1515673),(300,12349153413),(305,118208171581587),(308,118207836004499),(319,11141324950),(325,101166076895385),(327,206716306792489),(330,1441221702901375008),(333,105014904504479),(335,9408623198495906717853),(336,127005338362006),(341,1860056472475123774),(346,131951932645510),(347,66525352976425),(348,887298196832829572),(349,896305396087570564),(351,896317491789373589),(354,127558852305022),(357,72845418376549429549342860),(358,963854442897129558),(362,10201530392),(363,12349243429),(366,1026937276696404100),(367,1026937276964839556),(369,99135754568063921825587268),(370,5172559195142712144407117778026641),(371,99135754523020228232028167),(372,1148544913472348350),(374,63145794006324137027740258128525516841),(379,1032476148829575916463323627566),(384,9445881507353758081184),(386,693321382779867144933582512148),(388,12751937686),(390,8301967182756440096913),(394,77380144799411770892738717),(395,53332085645337),(396,16644751516),(397,14362337366),(399,14362280022),(400,14362116182),(402,828750302903738504),(403,31434358922440823179313160),(405,15053020595190753755202),(408,12986944720490987782175),(412,1585320400316006417),(414,1013431426018992285),(416,15436316793),(418,4685968442362444513312),(419,126454038732824),(420,126458870571104),(421,1117019161224069252),(423,77380144857964065150599365),(424,1148550411231813822),(426,140754601893951),(433,6490633545776634940702779920080913),(434,990879889489010821),(447,1441205211233591313),(448,1585320400853270553),(449,12986944723789791436832),(450,53174799168554637821224829844061413401),(451,257515709381282286892631638024),(454,14647012049144898576388),(458,7140240110045289796707033200984080),(461,62569327476838052316414088),(464,5679337158002905140101427258187801),(477,32039854985043497655459871),(483,99136381775375726545518600),(484,12544240884268098854917),(492,53171270007002193323556708664186495001),(495,67103426737414140121596054),(496,208914457813083),(497,1878052727834763290),(498,213862125658143),(503,12986944727088862855199),(516,71334740861516989435453573),(522,139654621478998),(531,1148550411634614431),(532,2150173131189928875084353894891550),(550,139648580919326),(553,67103315863271821324558481),(558,1012719580079089380498696445958),(563,77380144799411771899355281),(567,1878058775752704085),(571,9408956497308086419646),(577,2271892347914966736099684710367248),(581,8818584120807308714134),(583,1144050654592942212),(585,876630),(589,8486529181490973843486),(603,16644333695),(606,14942245541958624911366),(609,1008875592206237720),(627,8892371098751414640836),(629,4169464116847886041154),(630,131951194325124),(634,13134590744420476887108),(635,4464440867097980248089),(640,72544293960510360868069524),(643,1966243),(646,13577375657532561621039),(647,38386863116468792336965664),(649,10330559509787811454981),(656,4868323060760893171467134008721542),(658,1144045712428351662),(660,9408771827179080376470),(667,118209849376915),(669,732948758679150144355389718532),(671,1878056576460955721),(672,8302034753246343700625),(673,1531279404750774345),(698,186923486978115),(717,67102393472023290916814995),(718,1769950938648330244),(719,1787965337157812228),(722,1823994134176776196),(724,262472607915901564626158215193),(725,229254349103172),(727,12986944721041146249247),(728,70126220901798828529885329),(729,3547433),(730,17047404665),(731,3449113),(738,176477790969924),(740,983009019136208714960300400665),(741,25994340227052891329839108),(742,3911115110478942584878),(745,27808430103891370167156744),(747,3514649),(748,3547417),(752,279245718563242001),(754,3350821),(760,2287612455515962130452),(763,26575978542),(764,14942340130748496445506),(765,27112849454),(766,27448393774),(769,477437638681616390),(775,3547457),(778,140754602877087),(782,123709488226505),(787,3481929),(791,108312969494662),(793,3318097),(794,4464580457792821968916),(795,77077913376038260135559344),(801,140202162454687),(807,1026900988382969956),(808,900800198816596040),(817,1143994578694602878),(819,3416421),(824,186923486978068),(828,4132561623151150727214),(829,1711421190419619872),(833,1441221702968401945),(834,963850593599782998),(838,3481969),(839,1035908187637710950),(842,684627416702812184),(850,1008886589873487968),(853,657604719426961424),(858,1585320401457291296),(859,1026930674324283433),(864,1585320401322975249),(865,1117012568181407864),(869,9150598491985956544632),(876,14610298739071461736514),(877,131951059410985),(882,127008022921351),(887,9408924972660719100111),(895,217710416355359),(901,1116976830361927800),(926,1148544913673740489),(927,76773836985477766535348371),(933,12987016787981436035104),(941,1035908187637710969),(942,1040449724912705683),(943,140200551743609),(944,9408924968811555397777),(946,229254953082957),(948,175925014814737),(950,99135643833552435346219033),(951,9371972920119111884869),(953,229253879308365),(954,77077913344508114605678737),(955,208912914194509),(957,1035953266741813289),(974,9372026978707803414633),(982,12752191651),(987,1080989268317249641),(989,1080990369707925609),(998,1148550411634647206),(1002,70126110248358183530209478),(1004,1116972980930379896),(1006,436900846605959188),(1030,140200551743650),(1037,1148519071593283734),(1042,72543150154257864512987270),(1053,62871558931741709610090631),(1061,2892057),(1063,900803498021822473),(1066,14899929241),(1068,3394583733124747935764),(1071,3416445),(1073,486442092378947616),(1074,732933046185504256289761730598),(1077,1013428127551529110),(1081,17114521759),(1085,3416405),(1086,31433842382079911780335633),(1091,3514721),(1095,1013428127148531847),(1096,9408852905719019782279),(1097,7933005284632488460420),(1098,8486529217774857560160),(1102,1040453574143320214),(1105,175934678630432),(1107,12416393256),(1108,1153061707037786271),(1116,13134590744420476952649),(1117,12349366422),(1118,954842291477291049),(1120,508962289404780617),(1124,3449161),(1127,77077913344508114605703313),(1128,1002763471934474052088797610015),(1130,1080973869852729385),(1137,8302025743298779676831),(1138,9445818464106941382829),(1141,3514697),(1143,10330613552982870114321),(1145,1531279404817883209),(1150,186923486978116),(1155,279807093712985204193264795680),(1157,1531279404348022804),(1163,1265567026333163540),(1165,2271892347914856037619194541916176),(1166,1148548761561579679),(1176,186926976696405),(1177,208914793406556),(1178,2555846082063747991168796903096350),(1181,113260906135695),(1182,89464347903039054343880729),(1186,8117346603139205333137),(1190,1117010915222388856),(1191,77380661411839072690700375),(1193,896317491789316228),(1203,16644882519),(1210,1035937873579024425),(1211,1148541614467629206),(1212,99135754568056224505733137),(1213,1080989263015518249),(1215,127005942268039),(1217,70126110207823587592184006),(1220,27808430103891370167140360),(1222,72846082459336082153635976),(1229,123314603042287727034376258),(1230,12986944727639021322271),(1231,1657456611449176112),(1234,122060220735623),(1236,486442092378890272),(1238,4219251282054889266484086431613062),(1239,1117018059497611305),(1240,1531277205727518788),(1245,10367538570177045381128),(1246,17046929529),(1250,136354877923448),(1251,1071984270166909129),(1253,186923084324932),(1254,62871559003799854209179781),(1255,12987016787981905797152),(1257,1148550411634532553),(1259,1144032512986611838),(1262,1585320400853270560),(1265,229255758520412),(1266,127008492937417),(1269,27985092685),(1273,1531347583196438595),(1277,1148550411701772454),(1280,968390478251327518),(1281,4464580495730469937225),(1284,1441178272192004127),(1285,222108462751785),(1286,77380144799411770892746909),(1288,5030552625516973389041000359534712),(1293,567511831393189918),(1295,1148550411634417862),(1296,1589837195694014549),(1302,1044962120633180246),(1305,1040455223679312073),(1309,4169450606599229636625),(1310,1335449),(1315,55616491367525793297211525),(1321,9445818456959444811977),(1324,1148545463832142025),(1331,15436030019),(1334,9445746397715132317841),(1335,1585320401323089951),(1336,1441185968370737169),(1338,9445881507353287975057),(1340,72846340682231216505757705),(1345,8302034745000006516893),(1347,8302034746649542385821),(1350,9150634525732254580777),(1353,1080990367828877417),(1355,140202833797273),(1360,8892375602350102446216),(1361,631421964071222995437049077910),(1366,8301863581822666064020),(1367,15101255839),(1373,1745059),(1375,14899929235),(1376,17047535737),(1377,119687567288493311217205314),(1378,15089819494548301324294),(1379,1585320401457291295),(1383,208914457780309),(1385,828750302635253896),(1387,1335416),(1388,1116980128896811128),(1394,9150598493085333971064),(1403,2150175607069896720337864199553028),(1409,13577312604388730724400),(1410,59243748473242993550229637),(1412,9408956494009484279928),(1422,1261055726500126740),(1423,9150490368207477612664),(1425,4464580493531446640672),(1428,5030582337588962836726142026809464),(1430,10330568516987066195975),(1439,1035953269560516713),(1440,1035953272043544681),(1445,4464440851152645595156),(1446,14906410421716353622048),(1454,136354475016279),(1461,1335320),(1463,693321382779867170222953979929),(1465,127006344994951),(1467,1026930677142986857),(1468,139653010104416),(1472,117661972242516),(1475,2150158270771006118226982751887364),(1483,123709756727446),(1488,7932829618957179732100),(1490,1116972980930379863),(1491,140202162307231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212401e897f1389 0x6c0bf80650e86 0x2e001800b0022 0x26f2008c003137a) (w 0x194392401b8006 0x1c92005c00b0022 0x46005822f0036 0x8bc00280030205)) (q (w 0x12dc3be401b8016 0x1b7c2ab86dc807b 0x1161b282168087 0x24c1b280290fb1) (w 0xc34365804515ca 0x55a014c3b504f2 0x134165816f0d96 0xed414d809104be))) (q (q (w 0xd9456c8028808b 0x50c0fa4029808a 0x2b9418680a715b2 0x12e1da84030d96) (w 0x13e0a080d902a9 0x1b74022804b0052 0x8bc001817b0b6a 0x6c0c480110016)) (q (w 0x8bc001803d155e 0x10c423240298016 0xf4086818a807b 0x10ec536403d8322) (w 0x1644008817b007a 0x2c11780290006 0x2c11780030086 0x2de2008c01b0312)))) (q (q (q (w 0x8bc008881f0006 0x4600d818d0016 0xac00d817f0899 0x14005822f0022) (w 0x156439d40038006 0x1eb40d782a8800b 0xadc3da400b8426 0x6e2e485f68023)) (q (w 0xa627680d70eb5 0x149201ec2b9079a 0x135c1a78461086a 0xd3401e87790b1e) (w 0x35c10982df065a 0xebc0af82b9079a 0x15643ec403d89da 0x35c347803d0a96))) (q (q (w 0xf61e682b909da 0x123a021c54b0695 0x1f3402140458a96 0x11415c81b109da) (w 0x120c22e832a8087 0xae2022c3c31396 0xf402182dd1576 0x12e2a68778807b)) (q (w 0xf4342855b15ad 0xa415c403d8572 0xa603287d905ba 0xa4028c0651749) (w 0x2ddc5168b3e8053 0x29e41854075892e 0x1aac27b88eb0046 0x15940f382e10d42))))) (q (q (q (q (w 0x18bc15e84ed0922 0xf435282b90362 0x131c00080228107 0x13b406b86510106) (w 0xae403a803d0d4a 0xa415c804b0eb6 0x2b5c2ad82b916d6 0x8a014c0430572)) (q (w 0x674523403d89b6 0xe62c680388087 0x2792025c33d02ed 0x95415f4083888a) (w 0x24e2c680aa811b 0x2a04bc4e90cf1 0x19423b400b8432 0x28e1fb8482813b))) (q (q (w 0xb92053c3f1022d 0x12b40e140ab8326 0x2e645d881a8167 0x8a060c25b0045) (w 0x6f401140c584ba 0x3860dd802281af 0x8a073c4d10045 0x133401140ef898e)) (q (w 0x3d6130802281e3 0x8a040c0810045 0x1dc0114085810a 0x1ce039802280ef) (w 0x8a081c1c10045 0x75c011410984a6 0x4360ee80228217 0x8a08ac1db0045)))) (q (q (q (w 0x764011407f80fe 0x4660fe8022822f 0x78a011c2050045 0x79426f411b83ca) (w 0x2260f280888247 0x1242099c3f11339 0x28844ee4137822a 0x4dc347413d87ee)) (q (w 0x1944276803d0ab2 0x2e8434241378576 0x4fe0928b6b0ab6 0x5062ab84350cc5) (w 0x4fc0a1c0650fb1 0x12b403a8136827f 0x27ea03ac64f079a 0x1a3c0a4c11501de))) (q (q (w 0x13b42ab86630ab2 0xb1415d848c8297 0x3bc33184ed0a2e 0x139c3ad415589da) (w 0x50c01484ed02af 0x5060a0814282b7 0x1594147824100e9 0x5041eb40758286)) (q (w 0x1a8c2ec812d01e6 0x1a540ad865100ea 0x52c0a14075827e 0x4fc34a807500d2) (w 0x1d40ab865080eb 0xc0a1802909da 0x1a3c18b81548053 0x50c1e685570ab2)))))) (q (q (q (q (q (w 0xa4352813f0d2a 0x1d4028868480eb 0x1d60d0898c80a3 0x4fe45380850405) (w 0x1d7c13680d70405 0x1fba03dc07f00f6 0xcdc196877907be 0x21401e832280ff)) (q (w 0x5062ad880e81af 0x11e05d8047016d 0x2b4c09d810f00a1 0x43c0828050816f) (w 0x9d4151811a8177 0x1c4028875d0a6e 0x44c09c807d010a 0x31e0a380c680e3))) (q (q (w 0x46a082c113010d 0x3d409a413b934a 0x4d6081823281eb 0x1945ae414381c6) (w 0x1de03b80f4828f 0x152207ac5590fcd 0x31607384fd018a 0x2a8416981050815)) (q (w 0xf406b80851126 0x35e0cf8107075e 0x14642a382071519 0x3c02840e7873a) (w 0x2a8a007c019002a 0x1cea00ac449054a 0x1f9c3fc86fb005a 0x1fca00cc5590f92)))) (q (q (q (w 0xb63de87e1005a 0x42408b812104ed 0x41e0a38804820b 0x904070828b0e39) (w 0x14fc4538a3d0416 0x2040ce80b6822f 0x1b0408b86d10e32 0x229c1fb814301ea)) (q (w 0x159434c86a1110e 0x9045a040818ab6 0x190a040c081016f 0x190c00c41178212) (w 0x124c35185d90212 0x159435088870ab6 0x9042a188068033 0xe041fb835b03f2))) (q (q (w 0x1ef4016818d0d6a 0x6437a87e11016 0x1a842ec887b110e 0x156c2b286a30d32) (w 0x89405b80810ae6 0x65435f40198692 0x6a4411402d8342 0x1a642ac81090482)) (q (w 0x8ca040ca930aca 0x90415a88290366 0x20439181050212 0x2a4c2b286990cce) (w 0x20611280f5015a 0x16341a888a9001d 0x10d42c68582816f 0x89c06c802881eb))))) (q (q (q (q (w 0x3842ac871f0466 0x42408b800b0126 0x2e0408019020a 0xe7428c814d0071) (w 0x65418a805b001e 0xa200cc4350b1a 0xa600b800d0026 0x16ba005c00b0159)) (q (w 0x1da42fd403986fa 0xebc06b846880b7 0x20621a858d14a6 0x2bc07089310465) (w 0x141c1fb8455081e 0x221c34c887b0a4e 0x159400181090d42 0x156440b8597015f))) (q (q (w 0xd206bc5630a4e 0x2141208071011a 0xd6c10441218212 0x27ac44386b507de) (w 0x1a8c34c86a10c1e 0x1cec1fb85651646 0x48408b80030df6 0x20cc3e4876b007a)) (q (w 0xc0c06b8559102e 0x35e2ad84930016 0x2b20a3c2c709e9 0x56429a40d781ae) (w 0x8ca0a5cacf1606 0x40c1a08157856a 0x4140848abf026e 0x149c01484350606)))) (q (q (q (w 0x1c020acc0d70016 0x1dc0d2415b952e 0x1bbc3ea89530096 0x38406283af007a) (w 0x45c0498109157e 0x16345298301020a 0x10d40ad8081075e 0x55a062c00b0052)) (q (w 0x2afc09b81578206 0xc0c39181050212 0x3a0adc029086a 0xa420183fd032e) (w 0x5ae21a858d14a6 0x6940708077026d 0x45c0498109157e 0x5ac0148435020a))) (q (q (w 0xf4014c58d0602 0x564062812502b6 0xf606b800b0606 0x2b203bc19f0649) (w 0x9043dd403d807a 0x125c0908346818b 0x35e0058b6b007a 0x11bc30381a30411)) (q (w 0x4f41f78ac706b6 0x15643e488231442 0x124c24d889507ee 0xc0c08b80030482) (w 0x35c005803d079a 0x34009805081af 0x204014400d802e 0xf424b8303018a))))))) (q (q (q (q (q (q (w 0x2b406b800b001a 0x1d7c139400b844a 0x229c09f8023043a 0x4e08a80f1010a) (w 0x89c38d80af0e45 0x9cc3db8155101a 0x4541208537020a 0x2c00685730212)) (q (w 0x55200bc5630b2e 0x14dc082827300f6 0x5c0788109022a 0x2c0a4800b0ae6) (w 0x8cc0398238802f 0x203415280e10406 0x454009827704e6 0x442009c0f10212))) (q (q (w 0x1f8440381290586 0x3400982410ab6 0x5c08380170016 0x8e0d48698802f) (w 0x159438a871d0e46 0x9cc0aa880d044e 0x42408a8537020a 0x90439e87b70ae6)) (q (w 0x5e006800b002e 0x201c3f080230251 0x3408482410026 0x5c407855b0016) (w 0x4e00581490ab6 0x42404f82270e2d 0x9cc13b880d1702 0x2c0068109022a)))) (q (q (q (w 0x2e00581490026 0xe12009c1d3005d 0x52004c15d0012 0x5e0ca8015823e) (w 0x8e005873d11a9 0xc08988a304e9 0x2439b402984aa 0x93c3e086f7005f)) (q (w 0x1594351860f0bb2 0xfbc02f403d896a 0xf202fc74b0072 0x115201ec8190892) (w 0x183c12782b106aa 0x159435088870d46 0x165c00183f7096a 0xba039c00b0ac6))) (q (q (w 0x158c12785970c2a 0x183c37b88190f82 0xd22017c6a30bb2 0x122c2bf407b80e6) (w 0x954089859704ee 0x12d401785648103 0x158c04080730016 0x183c014402f80f6)) (q (w 0x12d412785650d46 0x206044823680f7 0x1cc017807b0079 0xf654b802f8016) (w 0x1ce127817f0709 0x183c1e68493068e 0x12d42b286a30bb2 0xf4005801100f7))))) (q (q (q (q (w 0x10d4043805c810b 0x1b244f9854080bb 0x21ec1a3807302fa 0x1a8c34c860f0bb2) (w 0x124c21a84b50aca 0x21402e80f3079a 0xf4017800b001a 0x13cc149814a80bb)) (q (w 0x90400186f90562 0x25da044c24f00e6 0x1a34044409f85f2 0x1a7c30785d910be) (w 0x442b286a30d32 0x124c01e800b096a 0x20c0c540af879a 0x2bc041ca831466))) (q (q (w 0x176017843500ba 0x1764307871100e5 0xd1c25a85650d46 0xf34249803d0016) (w 0x1cf4057405d80ba 0x1202ec02f00ba 0xbb2002c05d002a 0x5639887390a86)) (q (w 0x1ce2019c11f0065 0x90401987311172 0x12d42b286990cce 0xbc002805d0016) (w 0x1401784350106 0x24f40e68ba68067 0xc1588715002a 0x1a341208015849e)))) (q (q (q (w 0x183c2d9887b10be 0x159435186990d3e 0x2c25a80110dc2 0x1741e68493007a) (w 0xbc002873d0066 0x65404486e2800b 0x183c00886fd0dc2 0x1a6442f86a30bb2)) (q (w 0x12d42b2869f0d1a 0xf3403d81008067 0xfc2ce85c70022 0x213c096812f017a) (w 0x16cc00881a110ca 0x17640bd80330a26 0x17625a85650d46 0x32c2e5824f0025))) (q (q (w 0x1a45a5812d0e3e 0x176428985b30022 0x1c5425a85650d46 0x5ec1e6805d010a) (w 0xbc01e80050066 0x75415840138016 0xfc23f83cd0202 0x2f401f859d0b8e)) (q (w 0x213c4cf812d025e 0x183c0d088650db6 0x17640bd85130b66 0x9040398014807f) (w 0x183c00883cd0926 0x21ec35185b30bb2 0x1a7c346869910be 0x4c01f84b50aca)))))) (q (q (q (q (q (w 0x1a8c00880050066 0xf42b2869f0d1a 0x46005802f096a 0x4401e873d068d) (w 0x299c0394013805e 0x1594351860f0bb2 0x15450d4015896a 0x15cc1588015005a)) (q (w 0x1a8c2d9860f02f6 0x68436d84b50aca 0x141a083cd0926 0x2794005802f0026) (w 0x160178011086a 0x67404c853f0fd9 0x1b6c391870104aa 0x1a64148860f0562))) (q (q (w 0x44c2b282750d46 0x1c044bd882904aa 0xf3400183170482 0x460058005103a) (w 0xf1c05980410089 0x1a4161876d025a 0x4c39e87ec8027 0x176443d876511d6)) (q (w 0x159435186990d42 0x22c12080231052 0x114441c87d30006 0x4454b87010016) (w 0xb5c0f54005800a 0x9cc08781cd059a 0x178a008c25504ea 0x15bc02c81b9036a)))) (q (q (q (w 0x54c29881ef03d6 0x1cc50d82310456 0x4437a8513049e 0x21ec34682b10522) (w 0x1a7c30785d90b66 0x15cc2b286a30d32 0x93c40587bd096a 0x14005855b0006)) (q (w 0x1bca002c0050282 0x1a8c3078029062e 0x1fd41e684b50aca 0x1400587ff049e) (w 0x8e1fc89ce802b 0x1b3c4bb804b0a81 0x1f7c031889110d6 0x9e40e6893d03de))) (q (q (w 0xfb41f1402d886a 0x34436780bf0a82 0x1fec1f285c102fa 0x1f7c1f08a010e2e) (w 0x1fdc03484f305da 0x90400f812d0c6a 0xac4148802d01e6 0x1fec12787170006)) (q (w 0x16cc2ec84350f72 0x1a7c346869910be 0x1a8c3078a970de6 0x1ffc00a84b50aca) (w 0x2e0200ac0050016 0xac2002c015000a 0xcc42fc40158006 0x1f8a00fc3ef0706))))) (q (q (q (q (w 0x4cc468402d93a6 0x17ec2ba867b158e 0x1a8443d885f110e 0xbe0c385650d32) (w 0x1ada019c2410ef5 0x14019824113a6 0xa4c01780338016 0x14ea01ec3cd0926)) (q (w 0x286c01d822b0bca 0x1ad4236867b06b6 0x40c6851313ba 0x1a8c2d985d90926) (w 0x21ec2ba86a1110e 0xfe2b2869910be 0x2b3c010830700c1 0x24d40f581ef1362))) (q (q (w 0x115450d835b0456 0x15d40018b230cf6 0x16cc43d885f110e 0x159435186990d42) (w 0x2c00285270ae6 0xf41e6849307ee 0x12bc19040218066 0xa4c2ad8493005e)) (q (w 0x1cd40b986f4805f 0x149c2b9855b007e 0xf6005802f000a 0x90439c81730df1) (w 0xfc2ad8316807f 0x84017803d095e 0x2437b40218016 0x1f0430785d90052)))) (q (q (q (w 0x90440a402f9032 0xfe2b2803d895e 0x7b40c98091008d 0x2274369811b0766) (w 0x24f40f787e300c6 0xa7c10781cd0892 0x286c08f8ba70452 0x201401787370986)) (q (w 0x16cc38d803d0ab6 0x8440c803f0d46 0x14005800d0ae6 0xbe08983088043) (w 0xf63f189d3020d 0xa4400280f50041 0x442e486f4807f 0x1ef414886ff055a))) (q (q (w 0x1a8c2d985d90ab6 0x1c62008c00b0aca 0x1cd421e80b7062a 0x16342ad82910022) (w 0x124c01f8021000a 0x16340d640118ab6 0x11607a8004807f 0x1294022803f01b5)) (q (w 0x8400880050016 0x183c00a40118522 0x4600885650d46 0x90407540218066) (w 0x4425780210067 0x28402840118016 0x64c229804d139a 0xea010c3b304c6)))))))) (q (q (q (q (q (q (q (w 0x19ec22d839506ee 0x17ec2fe8633055e 0x217c43d857507ee 0x21cc00d87368077) (w 0xc1ca40458dee 0x1d9429f8a0b0c66 0x156c24983f70076 0x221c34c8247049a)) (q (w 0x11201dc5650d42 0x1a8c2ec8247005e 0x4400587c10aca 0x1ac08d4045800e) (w 0x37c12a819d04fe 0x1c6c00d86f70226 0x11415282a30e6e 0xec3e086d3000e))) (q (q (w 0x91c2b286a30bb2 0x14293800b049a 0x2b42ad84930022 0x27ac04b8570808b) (w 0x8439d404b90be 0x215437d871f0036 0x174432d8455081e 0x20bc1228005001a)) (q (w 0x93436b82470f92 0x1c1fb80110016 0x12e1fb804a809b 0x91c025804d0159) (w 0x12942578975102e 0x14293800b008a 0xec00540458022 0xee00880050a4e)))) (q (q (q (w 0x82c06f819d1289 0x1cdc22480208097 0x1bdc009801b0fc6 0x341f6871b0096) (w 0x91c40c87c1048a 0x21ec2ec824d0da6 0xc3b286a111d6 0x1a8c0088241102a)) (q (w 0x149c00585650d32 0x156c01d8805000a 0x84501802c8043 0x1140028241102a) (w 0x862ad803b100a 0x1b5437c83b30b61 0x93412083170d6e 0x125c0228005079a))) (q (q (w 0x2c0088021095e 0x842578032805b 0x12e401e802d0016 0x1400580450042) (w 0x11c0a280808043 0x68423380190122 0x39c38a8761076a 0x91400585630d9a)) (q (w 0x10d4002858d0022 0x13f4061402d8042 0x2c126802c8067 0x6439c402d8022) (w 0x1f1437c801b0e3a 0x217c54b80070482 0x159435186990bb2 0x441238245000a))))) (q (q (q (q (w 0x842ad84930016 0x1aec3ba86e08033 0xadc501801307da 0x93422880050a4e) (w 0x21ec35185d90022 0x1a8447586990eca 0x4e00580210aca 0x29d404780791359)) (q (w 0x187435e8abf00a2 0xb40b583af134a 0x2a5c003820d0026 0x159434c885f0126) (w 0x142c68245001a 0x10d4008800b049a 0x64010855b0926 0x140188020800f))) (q (q (w 0xcc0494007800e 0x12bc01887e71046 0x3400384a50972 0x163400882450016) (w 0x2b4003c0050042 0x173402b80b28027 0x2b3c03a87650586 0x13c407f88070162)) (q (w 0x18dc2a287e10976 0x23ac0098517042a 0x159434c86a110be 0x202c123858d048a) (w 0x2941da855b0f7a 0x2c1268563000e 0x4e00280210022 0x125c252863701b5)))) (q (q (q (w 0x1c05283b50026 0x140058563049a 0x1e0108011048a 0x21543794011844a) (w 0x2c3fa87f3062e 0x22f2009c55b000e 0xc5c37980290096 0x2c003800d0fe6)) (q (w 0xc22a83ed0ab6 0x221c38b8013081e 0x159435186a10c1e 0x3a009c0070fea) (w 0x6840988a0d01ce 0x6612f858d02d6 0x1dd200dc4351701 0x1c5c12283b5029a))) (q (q (w 0xa4453882b10d9e 0x1a8c307858d0b0a 0x2c2b2869910be 0x4421387330a2e) (w 0x1c00180050026 0x4600980070036 0x1f7c00289d31701 0x4425287f90972)) (q (w 0xf62002c0070016 0x4cc12780230072 0x8ac0e88602800f 0x93c49e82b103e2) (w 0x12005cb4b0972 0x194422401182be 0x6e1d788e28027 0x200a010c88700bd)))))) (q (q (q (q (q (w 0x2e5c007402387ee 0x3410d402990d6 0xc6006880c805b 0xa7a019c00d0535) (w 0x340464039801a 0xf600680d28077 0x2aa022c00d0125 0x340ff4047801a)) (q (w 0x36006820a8097 0x612026caaf0e85 0x97c05a405585e6 0x166222807e80af) (w 0x17602c80870d85 0x16341528315016d 0x2c24234405f887a 0x1ce56186b480c3))) (q (q (w 0xc203ac1911651 0x443a2407b91ca 0x206008882080ff 0x2822041cb870851) (w 0x443f8408582fe 0x2260088726810f 0xa2045c0051005 0x142014c11f1506)) (q (w 0x14c248408d8b36 0x42c1544053821a 0x24e29b80c704ea 0x12a02ec30300b9) (w 0x175c010404b8326 0x1e402840218302 0x212c004406d80da 0x1144010860d000e)))) (q (q (q (w 0x1e0c6824f024a 0x142010c18300cd 0x22c400406781d2 0x206040881e80f3) (w 0x22e40880051025 0x25e38180050e09 0x6aa04cc24f0d05 0xc12050c0631376)) (q (w 0x9415840ab958a 0xe52012c3a10b92 0x217c33283810eee 0x1724056c5d10bb2) (w 0xfdc50585f70c66 0x2be2d4824d048e 0xe04099833906c5 0x2c601285d90cca))) (q (q (w 0x16dc443816111dd 0xfdc05886090c1a 0x2432080ac8163 0x262d483f70bfa) (w 0x1154099835b0039 0x183442f88870702 0xa4c05880090c0e 0x52a004c3f70b52)) (q (w 0x15bc00ec85f0d1a 0x21642e885d50526 0x2b607d8b1d0be2 0x2c62ab815f1001) (w 0x8cc14680e10059 0x50c02880d504d2 0x227409d8276805b 0xca05ac255039e))))) (q (q (q (q (w 0x98c13a8051044e 0xce0828109023e 0x10c035873f00a1 0x44c12a80df033a) (w 0xb2021c1cf005e 0x73c0178255020a 0x2c7c09c402d8e06 0xfdc39f81630fde)) (q (w 0x20ac06f80430dba 0x73c017811304aa 0x1c94120802d0e06 0x271c3f7402d8ae6) (w 0x20d442288f301de 0x157428284f310f6 0xfdc0df89a90cb6 0x1d0c14b8421158e))) (q (q (w 0x90441580030066 0x207c01680010e4a 0x105412080b10aae 0x364033402d8ae6) (w 0xb6032802c80cf 0x181c012c5d10049 0xb62af802c80d7 0x1444c182ef0289)) (q (w 0x6541318a870036 0x6e120888f075e 0x1be120855700dd 0x1c94058c0df1559) (w 0x194016811304aa 0x2de2ab831f05aa 0xebc26280550079 0x25340498050807b)))) (q (q (q (w 0x15608280670212 0x4240828067026a 0xf44e240938ae6 0xdec3b640bd805a) (w 0x2b14464832b017f 0x17840b8860901f2 0xfec23386dd14e2 0x30e3eb83ed07e6)) (q (w 0x31616185c514e1 0x8b446480bf0b99 0x8453883450c12 0x8614b806f049a) (w 0x2fe3f789170609 0x8406684250105 0xb422885e102e2 0x17da010c297016e))) (q (q (w 0xd7415540c7871a 0x4b41c385cf0146 0x143a068c06f0586 0xe3406386d9048e) (w 0x31e14b806901a2 0x10940518083070d 0x8405f80cd018e 0xb422883f307f6)) (q (w 0xb0c05b80690fae 0x8603785570fde 0x282c193822d0689 0x3e41c685a50bee) (w 0x32c06685d3052e 0x181c14a40839312 0x28e1c685ab0bee 0xe1c2e887651235))))))) (q (q (q (q (q (q (w 0x109421180a3025a 0x262406280cd0106 0xb422882970042 0xb0c05b80690fae) (w 0x2f403785570fde 0x57c400802b0126 0x1d0c24980b7024a 0x1942ab87250aae)) (q (w 0x65421b80288043 0x84557802c8053 0x1fbc01e88348043 0x8404984b1093a) (w 0xae2ab802d00de 0x6c3f784b10065 0xb40af802b086e 0x155c010849700de))) (q (q (w 0xc7c03285570e4a 0x155c009401b8aae 0x152009c55f0036 0x414392803302ae) (w 0x4c29385730212 0x2004286814a8037 0x182c0af885f0d1a 0x26bc3eb80990c0e)) (q (w 0x20ac279801b049e 0x155c02682410026 0x19405b802d0926 0x2e2009c55f0636) (w 0x4240708103129a 0x8ca00dc0131092 0x6c010c72500ce 0x57c084808b020a)))) (q (q (q (w 0x6e2b080130ab2 0x65442480750071 0x4441b402b8026 0x50c05d402d8026) (w 0x9dc13980e50067 0x136084802d022a 0x42408182590405 0x275c2da4055822a)) (q (w 0x4c0a480ef00aa 0x40c064823280ab 0x42440989d70c6a 0x156c00980f30006) (w 0x45413b80550f3a 0x6c026802d0212 0x4600882410026 0x82016c1090065))) (q (q (w 0x212401880e1020a 0x42441a811504e6 0x53c36e40218026 0x46407880c10fde) (w 0x8cc11c804900a6 0x1c0c0a488451056 0xa94010815f01da 0x212401880e1005a)) (q (w 0x20d408a827704e6 0x4c00d80110212 0x12a008c0650482 0x21f200dc3b300da) (w 0x1e2010c011049a 0xb6009815f00ca 0x9040088065135d 0x4c00080808063))))) (q (q (q (q (w 0x1152000c0110482 0x44c05a840f0046 0x1a8444387050006 0x57c41684af0aca) (w 0x8e12080110026 0x25e436f80430e4d 0x23ac01187f10ede 0x20438285650d42)) (q (w 0x12bc2ad808b0002 0x57c0168849105a 0x8e12080110026 0x222019c03d1581) (w 0x4c12a81130162 0x8c424855b0116 0x21a021c15f0026 0x42019c0130066))) (q (q (w 0x5a2024c02d0742 0x47c21b83db05e6 0x93c158804900fe 0x21040438033108e) (w 0x1a8c2ec860f0fb6 0xc41684af0aca 0xce12080110026 0xe8431d8a71072d)) (q (w 0x1042e5859f0016 0xf1c09680b30196 0x1a41618b4b0ee6 0xc28980330eda) (w 0x183c2ec85b311d6 0x159435186990d42 0x8c2288043012e 0x2124257855b0116)))) (q (q (q (w 0x4442087db105a 0x904009815f005a 0x8f41a9804e8017 0xe9c02b81228047) (w 0x1b940d38035012a 0x24ec0288167163e 0x37c071803b01aa 0x1c413b805d00b2)) (q (w 0x9540b98113001a 0x1fbc40880010e06 0x904008800b000a 0x287c4b3400d82be) (w 0xb41fb802705c2 0x21ec47e82c9019e 0x106c53787dd0cb6 0x1441581730e86))) (q (q (w 0x90401683f70006 0x240db402782be 0xfdc53780af0cca 0x1ca004c011005a) (w 0x3342f7859f110e 0x2840f780f701fa 0xdfc50d822b0042 0x440168063049a)) (q (w 0x64c01140218026 0x32c57b401b8036 0x19c41e48b2d0d6a 0x183443d85b7110e) (w 0x84011c6070c12 0x3c19f801b0dba 0x145c262891d14b2 0x1c0c3eb883d12ce)))))) (q (q (q (q (q (w 0x20ac1fb8003004e 0xb40028743054a 0x86120815f0022 0x16cc431847103d1) (w 0x27420786b50cca 0xfdc1bf8a1b0456 0x6c36e824d00c6 0x247424b8a59001e)) (q (w 0x8424e88350a2e 0x149c0048743054a 0x1c9441e87d70006 0x20ac40f80270e06) (w 0x2c00287ef001a 0x57c009802d0022 0x3c19f80230482 0x20d428b8a59123a))) (q (q (w 0xa940108497093a 0x1c0c39280090e86 0x20ac41e8527004e 0xfdc3f780030fae) (w 0x2c002881f001a 0x9040af8011005a 0x196c06481648013 0x1d0c20d8a6f0fba)) (q (w 0x14415825502e6 0xb401883f70006 0x2092007c15f0482 0x8741cd8b05069a) (w 0x1b40288151008e 0x20ec11e80671422 0x17f411480390122 0x1c39287430326)))) (q (q (q (w 0xdd44cd800f0e06 0x28ec05389070dba 0x2114018824f09e6 0x20ac3eb883d0012) (w 0x341fb87ef0006 0x440058005103e 0x1e120802d02be 0x196c00f8b4d0021)) (q (w 0x20f41fb85ab0c0e 0x20ac16180030fae 0xa440b98743103e 0x20440008703005e) (w 0x9040af802d000a 0x1c0a000c00b000e 0x10440b9832b0156 0xb9c53786b50e86))) (q (q (w 0x1764313865b05c6 0xdc325864710f6 0x20f400088fd07ee 0xb0c18180030fae) (w 0x207c003882b0962 0x44016800b000a 0x15a000c24102be 0x694054808f00da)) (q (w 0x834180811b174e 0x5ac022858d0c3a 0x14454b83af007a 0x2c21a89a5157e) (w 0x54a003c0110002 0x1a340a38acf09d6 0x181c305866710be 0xb400884f30062))))) (q (q (q (q (w 0x174400e85d48013 0x2400a80850742 0xc3eb883d106a 0xa43a1824f0062) (w 0x211441584f30e4a 0xb40028a970e06 0x1cf40af82410022 0x143f78001000e)) (q (w 0x1482003c15f0016 0x2621e82e9028a 0x140d081cb00c1 0x131403d400d82be) (w 0x16341d7803f0a2e 0x1c04587ef12ce 0x57c00580050002 0x1f405d400f8026))) (q (q (w 0x5612a80770162 0x217c23a83c11265 0xb427980310cce 0xc400180ad00d6) (w 0x6e0168011049e 0x102200ecad90119 0x241d184030a02 0x259c5b98067003a)) (q (w 0x1d0c21e82a5032a 0x20f400a87030036 0x22c3f787d71056 0x57c1208005108a) (w 0x1c00783190026 0x312003c0010016 0xb4415883d0186 0x1b2a004c2410022)))) (q (q (q (w 0x233c00c8127013e 0x262436e80c90342 0x3d414880c30012 0x1a4392805f0e86) (w 0xc54b80450e06 0x1c161883d0b1a 0x421a80051056 0x57c01680110016)) (q (w 0x172436c40098482 0x181c30489e30b6e 0x92007c011005a 0x93c007808505ee) (w 0xaa007c02d0022 0x47c00b85290542 0x6840078743054a 0x47436e80c906f2))) (q (q (w 0x2a5c381814f0256 0x1f5c41e84f30006 0xf3441580070002 0x2c0028009108a) (w 0x9040af802d0022 0x57c00580050e4a 0x57c002894e8013 0x1c2c04d80b8802b)) (q (w 0xea406e840305ba 0x1412a80151612 0x9040af858d0606 0x29425e805a802b) (w 0x1834006890b05ce 0x175c1ba887b0c4e 0x2dbc1c385d10baa 0x54381806901f6))))))))) (q (q (q (w 0x20f42c6805f0e86 0x12c416183030fae 0xc04580051056 0x4c008815f005a) (w 0xeec158400d8482 0x6a43a186070336 0x1f5c41e825502e6 0x93c00184b10586)) (q (w 0x44002882b09e6 0x4e0af8241005a 0x118c007843d0e85 0x1c0c08e837506f2) (w 0xfcc05281a10026 0x230412883ed07f6 0xc006884509e6 0xb0c00087d7107a))) (q (w 0x2400580051056 0x57c0168011000e 0x19400483190482 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h44 h58 h59 h62 h64 h91 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4121,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,Z2368,Z3610⟩,⟨Z184,(R u91 Z1428 91),(R u59 Z2612 59),Z3818⟩,⟨(R Z538 u27 27),Z1814,Z2802,Z3936⟩,⟨Z784,Z2021,(R (R Z3259 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2392,Z3651⟩,⟨Z331,(R u91 Z1596 91),Z2653,Z3863⟩,⟨(R u91 Z558 91),(R Z1868 u108 108),Z2855,(R Z3956 u14 14)⟩,⟨Z818,Z2047,Z3322,(R Z4039 u26 26)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),Z2421,Z3696⟩,⟨(R u65 Z434 65),Z1724,Z2677,Z3898⟩,⟨Z645,(R u37 Z1906 37),Z2907,Z3977⟩,⟨Z923,Z2135,Z3412,Z4085⟩⟩,⟨⟨Z156,Z1227,(R Z2482 u108 108),Z3762⟩,⟨Z498,Z1765,Z2697,(R Z3918 u14 14)⟩,⟨Z743,(R u37 Z1970 37),(R u59 (R u57 Z3013 57) 59),Z3999⟩,⟨(R u91 Z982 91),(R u37 Z2278 37),Z3491,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R Z2378 u126 126),Z3616⟩,⟨Z191,Z1440,Z2630,Z3827⟩,⟨Z543,(R Z1839 u44 44),Z2812,(R Z3941 u14 14)⟩,⟨(R u32 Z794 32),Z2026,Z3295,Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4144,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2404,Z3658⟩,⟨(R Z352 u69 69),(R Z1603 u96 96),Z2659,Z3874⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1880 37),Z2862,Z3962⟩,⟨Z830,Z2051,Z3327,(R Z4043 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1190 32),Z2427,Z3713⟩,⟨Z459,Z1732,Z2681,Z3904⟩,⟨(R Z670 u69 69),(R u101 Z1932 101),Z2911,Z3982⟩,⟨Z932,(R (R Z2143 u44 44) u58 58),Z3425,Z4089⟩⟩,⟨⟨Z161,(R (R Z1335 u89 89) u94 94),(R Z2486 u108 108),Z3778⟩,⟨Z502,Z1775,(R u37 (R u21 Z2710 21) 37),Z3922⟩,⟨Z754,(R u101 Z1986 101),(R u122 Z3093 122),Z4003⟩,⟨(R Z1010 u28 28),(R u101 Z2317 101),Z3509,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),Z2383,Z3620⟩,⟨Z287,Z1553,(R (R Z2644 u113 113) u123 123),Z3831⟩,⟨Z547,Z1845,Z2829,(R Z3947 u14 14)⟩,⟨Z804,Z2031,(R (R Z3312 u96 96) u126 126),Z4028⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4149,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2412,Z3665⟩,⟨Z400,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2663,Z3878⟩,⟨Z593,(R u101 Z1891 101),(R Z2881 u64 64),Z3969⟩,⟨(R u85 (R u65 Z868 65) 85),Z2055,Z3337,(R Z4047 u26 26)⟩⟩,⟨⟨(R u65 Z128 65),Z1201,Z2435,Z3750⟩,⟨(R (R Z484 u14 14) u26 26),Z1750,Z2686,Z3908⟩,⟨(R Z718 u94 94),(R u101 Z1939 101),(R u122 (R u121 Z2980 121) 122),Z3991⟩,⟨Z943,(R (R Z2192 u41 41) u44 44),Z3433,Z4094⟩⟩,⟨⟨Z176,(R u91 Z1384 91),Z2554,Z3784⟩,⟨Z510,Z1797,Z2753,Z3928⟩,⟨Z765,(R u101 Z1997 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4008⟩,⟨(R Z1015 u28 28),(R u62 Z2332 62),Z3515,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),Z2388,Z3639⟩,⟨Z291,(R (R Z1579 u27 27) u29 29),Z2648,Z3859⟩,⟨(R u91 Z554 91),Z1854,Z2840,(R Z3951 u14 14)⟩,⟨Z810,Z2042,Z3317,Z4033⟩⟩,⟨⟨⟨Z87,Z4154,Z87,Z87⟩,(R u85 Z1166 85),Z2416,Z3690⟩,⟨Z404,(R u101 (R u65 Z1692 65) 101),Z2667,Z3882⟩,⟨(R Z615 u108 108),(R u101 Z1896 101),Z2894,Z3973⟩,⟨(R (R Z908 u22 22) u26 26),Z2059,Z3380,Z4081⟩⟩,⟨⟨Z149,Z1218,(R (R Z2460 u44 44) u64 64),Z3758⟩,⟨Z491,Z1760,Z2691,Z3913⟩,⟨(R Z722 u94 94),(R u37 Z1959 37),(R u59 (R u57 Z3001 57) 59),Z3995⟩,⟨(R u91 Z970 91),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3439,Z4098⟩⟩,⟨⟨Z180,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2565 u49 49) u58 58),Z3810⟩,⟨Z517,Z1808,(R u62 Z2770 62),Z3932⟩,⟨Z775,Z2017,Z3246,Z4012⟩,⟨Z1033,(R u62 Z2343 62),Z3522,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4123,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1039,Z2370,Z3613⟩,⟨Z185,(R u91 Z1429 91),Z2613,Z3820⟩,⟨Z539,Z1818,(R Z2804 u126 126),Z3937⟩,⟨(R u32 Z785 32),Z2022,(R (R Z3260 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2398,Z3653⟩,⟨Z333,(R u91 Z1597 91),Z2655,Z3864⟩,⟨Z560,(R Z1869 u108 108),Z2856,(R Z3957 u14 14)⟩,⟨Z821,Z2048,Z3323,(R Z4040 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4161,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),Z2424,Z3708⟩,⟨(R u65 Z437 65),Z1726,Z2678,Z3899⟩,⟨Z647,(R u37 Z1907 37),Z2908,Z3978⟩,⟨Z925,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3417,Z4086⟩⟩,⟨⟨Z158,(R Z1229 u96 96),(R Z2483 u108 108),Z3763⟩,⟨Z499,Z1770,Z2698,Z3919⟩,⟨Z745,(R u37 Z1972 37),Z3052,Z4000⟩,⟨Z985,(R (R Z2299 u41 41) u61 61),Z3495,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4127,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R Z2380 u126 126),Z3617⟩,⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z1446 u96 96),Z2639,Z3828⟩,⟨(R u91 Z544 91),(R Z1842 u44 44),Z2813,(R Z3942 u14 14)⟩,⟨Z795,Z2028,Z3296,Z4025⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4145,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2408,Z3660⟩,⟨Z374,(R u32 (R u30 Z1608 30) 32),Z2660,Z3875⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z2869,Z3963⟩,⟨(R u21 (R u1 Z836 1) 21),Z2052,Z3328,(R Z4044 u26 26)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1191 32),Z2428,Z3715⟩,⟨Z463,Z1734,Z2682,Z3905⟩,⟨Z706,(R u101 Z1933 101),(R u122 (R u121 Z2974 121) 122),(R Z3983 u26 26)⟩,⟨Z934,(R (R Z2165 u105 105) u108 108),Z3427,Z4090⟩⟩,⟨⟨Z172,(R u91 Z1372 91),(R Z2487 u108 108),Z3780⟩,⟨Z503,Z1787,(R u37 (R u21 Z2716 21) 37),(R Z3923 u26 26)⟩,⟨Z761,(R u101 Z1987 101),Z3096,Z4004⟩,⟨(R Z1011 u28 28),(R (R Z2325 u105 105) u125 125),Z3510,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),Z2385,Z3632⟩,⟨Z288,(R u32 Z1561 32),(R Z2645 u123 123),Z3832⟩,⟨(R u91 Z548 91),Z1848,Z2830,(R Z3948 u14 14)⟩,⟨Z805,Z2033,(R (R Z3313 u96 96) u126 126),Z4029⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4150,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),Z2413,Z3668⟩,⟨Z401,Z1659,Z2664,Z3879⟩,⟨Z612,(R u101 Z1892 101),(R Z2884 u64 64),Z3970⟩,⟨Z883,Z2056,Z3339,(R Z4049 u26 26)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1202 32),(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z486,Z1751,Z2687,Z3909⟩,⟨Z719,(R u101 Z1940 101),(R u122 (R u121 Z2981 121) 122),Z3992⟩,⟨Z946,Z2214,Z3434,Z4095⟩⟩,⟨⟨Z177,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2560,Z3786⟩,⟨Z512,Z1799,(R u62 Z2764 62),Z3929⟩,⟨Z772,(R u101 Z2000 101),Z3211,Z4009⟩,⟨Z1018,(R u62 Z2335 62),Z3517,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4136,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),Z2389,Z3641⟩,⟨Z293,(R u91 Z1591 91),Z2649,Z3860⟩,⟨(R u91 Z555 91),(R Z1865 u108 108),Z2849,(R Z3952 u14 14)⟩,⟨Z812,Z2044,Z3318,(R Z4036 u26 26)⟩⟩,⟨⟨⟨Z88,Z4155,Z88,Z88⟩,(R u85 Z1167 85),Z2417,Z3691⟩,⟨Z405,(R u101 (R u65 Z1698 65) 101),Z2674,Z3895⟩,⟨(R Z616 u108 108),(R u101 Z1898 101),Z2903,Z3974⟩,⟨Z920,Z2060,Z3382,Z4082⟩⟩,⟨⟨Z150,Z1220,(R (R Z2461 u44 44) u64 64),Z3759⟩,⟨Z492,Z1761,Z2692,Z3914⟩,⟨(R Z723 u94 94),(R u37 Z1960 37),(R u59 (R u57 Z3002 57) 59),Z3996⟩,⟨(R u91 Z971 91),(R (R Z2221 u108 108) u123 123),Z3447,Z4101⟩⟩,⟨⟨Z181,(R u91 Z1422 91),(R Z2567 u58 58),Z3813⟩,⟨Z519,Z1810,(R Z2776 u22 22),Z3933⟩,⟨Z777,Z2018,Z3247,Z4015⟩,⟨Z1035,(R u62 Z2346 62),Z3524,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1040,Z2373,Z3614⟩,⟨Z187,(R u91 Z1430 91),(R Z2617 u49 49),Z3823⟩,⟨(R u91 Z541 91),Z1819,Z2806,Z3939⟩,⟨Z786,Z2023,(R Z3262 u123 123),Z4022⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),Z2402,Z3654⟩,⟨Z334,(R u91 Z1598 91),Z2656,Z3866⟩,⟨Z565,(R Z1870 u108 108),Z2858,(R Z3958 u14 14)⟩,⟨(R Z824 u96 96),Z2049,Z3325,(R Z4041 u26 26)⟩⟩,⟨⟨⟨Z113,Z4162,Z113,Z113⟩,Z1182,Z2425,Z3710⟩,⟨(R u65 Z443 65),Z1727,Z2679,Z3900⟩,⟨Z648,(R u37 Z1908 37),Z2909,Z3980⟩,⟨Z926,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3418,Z4087⟩⟩,⟨⟨Z159,(R Z1230 u96 96),(R Z2484 u108 108),Z3764⟩,⟨Z500,Z1773,Z2699,Z3920⟩,⟨Z747,(R u37 Z1974 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4001⟩,⟨Z989,(R u101 Z2304 101),Z3496,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R Z2381 u126 126),Z3618⟩,⟨Z284,(R u85 Z1487 85),(R (R Z2641 u113 113) u123 123),Z3829⟩,⟨Z545,(R Z1843 u44 44),Z2815,(R Z3943 u14 14)⟩,⟨(R u32 Z796 32),Z2029,Z3298,Z4026⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2409,Z3661⟩,⟨Z378,(R u32 (R u30 Z1609 30) 32),Z2661,Z3876⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1889 101),Z2871,(R Z3964 u26 26)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2053,Z3331,(R Z4045 u26 26)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1199 32),Z2430,Z3716⟩,⟨Z474,Z1735,Z2683,Z3906⟩,⟨Z710,(R u101 Z1936 101),(R u122 (R u121 Z2975 121) 122),(R Z3984 u26 26)⟩,⟨Z936,Z2170,Z3428,Z4092⟩⟩,⟨⟨Z174,(R u91 Z1373 91),Z2541,Z3782⟩,⟨Z504,Z1791,(R u101 (R u85 Z2736 85) 101),Z3926⟩,⟨Z762,(R u101 Z1995 101),(R (R Z3103 u108 108) u123 123),Z4006⟩,⟨(R Z1013 u28 28),Z2329,Z3512,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2386,Z3633⟩,⟨Z289,(R u32 Z1562 32),(R (R Z2646 u113 113) u123 123),Z3854⟩,⟨(R u91 Z550 91),Z1850,Z2832,(R Z3949 u14 14)⟩,⟨Z807,Z2034,(R (R Z3314 u96 96) u126 126),Z4030⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4151,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),Z2414,Z3670⟩,⟨Z402,(R u37 (R u1 Z1666 1) 37),Z2665,Z3880⟩,⟨(R Z613 u108 108),(R u101 Z1894 101),(R Z2885 u64 64),Z3971⟩,⟨Z899,Z2057,Z3340,Z4079⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R (R Z2458 u44 44) u64 64),Z3756⟩,⟨Z488,Z1753,Z2689,Z3910⟩,⟨(R Z720 u94 94),(R u101 Z1941 101),(R u122 (R u121 Z2982 121) 122),Z3993⟩,⟨(R Z962 u27 27),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3436,Z4096⟩⟩,⟨⟨Z178,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2562 u49 49) u58 58),Z3791⟩,⟨Z513,Z1800,Z2765,Z3930⟩,⟨Z773,Z2011,Z3231,Z4010⟩,⟨Z1020,Z2340,Z3519,Z4115⟩⟩⟩,⟨⟨⟨⟨Z35,Z4137,Z35,Z35⟩,(R u85 Z1103 85),Z2390,Z3642⟩,⟨(R Z298 u69 69),(R u91 Z1592 91),Z2651,Z3861⟩,⟨Z556,(R Z1866 u108 108),Z2850,(R Z3953 u14 14)⟩,⟨Z814,Z2045,Z3319,(R Z4037 u26 26)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),Z2418,Z3692⟩,⟨(R u1 Z408 1),Z1712,Z2675,(R Z3896 u14 14)⟩,⟨(R Z617 u108 108),(R u101 (R Z1904 u69 69) 101),Z2905,Z3975⟩,⟨Z921,Z2061,Z3395,Z4083⟩⟩,⟨⟨Z151,Z1221,Z2471,Z3760⟩,⟨Z496,Z1762,Z2693,Z3915⟩,⟨Z724,(R u37 Z1961 37),(R u59 (R u57 Z3010 57) 59),Z3997⟩,⟨Z972,(R (R Z2222 u105 105) u123 123),Z3467,Z4102⟩⟩,⟨⟨Z182,(R u91 Z1423 91),(R Z2590 u113 113),Z3816⟩,⟨Z521,Z1811,Z2792,Z3934⟩,⟨Z782,Z2019,Z3257,Z4016⟩,⟨Z1036,Z2359,Z3525,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4125,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R Z2376 u126 126),Z3615⟩,⟨Z189,Z1434,Z2626,Z3825⟩,⟨Z542,Z1831,Z2811,(R Z3940 u14 14)⟩,⟨(R u32 Z787 32),Z2025,(R (R Z3263 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4143,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1128 u94 94),Z2403,Z3656⟩,⟨Z335,Z1599,Z2658,Z3868⟩,⟨Z567,(R u37 Z1875 37),Z2859,(R Z3960 u14 14)⟩,⟨(R Z827 u96 96),Z2050,Z3326,(R Z4042 u26 26)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1187 32),Z2426,Z3712⟩,⟨(R (R Z455 u89 89) u105 105),Z1729,Z2680,(R Z3901 u26 26)⟩,⟨Z650,(R u37 Z1911 37),Z2910,Z3981⟩,⟨Z928,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3424,Z4088⟩⟩,⟨⟨Z160,(R u122 Z1330 122),Z2485,Z3776⟩,⟨Z501,Z1774,Z2700,Z3921⟩,⟨Z749,(R u101 Z1985 101),(R u122 Z3091 122),Z4002⟩,⟨Z1001,(R u101 Z2311 101),Z3501,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),Z2382,Z3619⟩,⟨Z285,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2642 u113 113) u123 123),Z3830⟩,⟨(R u91 Z546 91),(R Z1844 u44 44),Z2826,(R (R Z3944 u14 14) u26 26)⟩,⟨(R u32 Z797 32),Z2030,Z3307,Z4027⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1143 21),Z2411,Z3663⟩,⟨Z382,(R u32 (R u30 Z1620 30) 32),Z2662,Z3877⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1890 101),(R Z2880 u64 64),Z3968⟩,⟨(R u85 (R u65 Z862 65) 85),Z2054,Z3333,(R Z4046 u26 26)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1200 32),Z2432,Z3735⟩,⟨(R (R Z480 u14 14) u26 26),Z1749,Z2685,Z3907⟩,⟨Z715,(R u101 Z1937 101),(R u122 (R u121 Z2976 121) 122),Z3990⟩,⟨Z942,Z2188,Z3432,Z4093⟩⟩,⟨⟨Z175,(R u91 Z1375 91),Z2553,Z3783⟩,⟨Z507,Z1796,(R u101 (R u85 Z2742 85) 101),Z3927⟩,⟨Z764,(R u101 Z1996 101),(R u62 (R u30 Z3178 30) 62),Z4007⟩,⟨(R Z1014 u28 28),Z2330,Z3514,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),Z2387,Z3635⟩,⟨Z290,(R u32 Z1563 32),Z2647,Z3858⟩,⟨Z551,Z1851,Z2837,(R Z3950 u14 14)⟩,⟨Z808,Z2035,(R (R Z3316 u96 96) u126 126),Z4031⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),Z2415,Z3689⟩,⟨Z403,(R u37 (R u1 Z1672 1) 37),Z2666,Z3881⟩,⟨(R Z614 u108 108),(R u101 Z1895 101),Z2891,Z3972⟩,⟨(R (R Z904 u22 22) u26 26),Z2058,Z3341,Z4080⟩⟩,⟨⟨Z141,Z1215,(R Z2459 u64 64),Z3757⟩,⟨Z489,Z1754,Z2690,Z3911⟩,⟨(R Z721 u94 94),Z1957,(R u59 (R u57 Z3000 57) 59),Z3994⟩,⟨(R u91 Z967 91),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3437,Z4097⟩⟩,⟨⟨Z179,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z2563 u49 49) u58 58),Z3792⟩,⟨Z516,Z1801,(R u62 Z2767 62),Z3931⟩,⟨Z774,Z2016,(R (R Z3235 u61 61) u64 64),Z4011⟩,⟨Z1030,(R u62 Z2341 62),Z3521,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),Z2391,Z3644⟩,⟨(R Z323 u5 5),Z1595,Z2652,Z3862⟩,⟨(R u91 Z557 91),Z1867,Z2852,(R Z3954 u14 14)⟩,⟨Z816,Z2046,Z3321,(R Z4038 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),Z2420,Z3694⟩,⟨(R u1 Z411 1),Z1723,Z2676,Z3897⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),Z1905,Z2906,Z3976⟩,⟨Z922,Z2117,Z3399,Z4084⟩⟩,⟨⟨Z155,Z1224,Z2475,Z3761⟩,⟨Z497,Z1763,Z2695,Z3917⟩,⟨Z741,(R u37 Z1969 37),(R u59 (R u57 Z3011 57) 59),Z3998⟩,⟨(R u91 Z980 91),Z2276,Z3488,Z4103⟩⟩,⟨⟨Z183,(R u91 Z1424 91),Z2594,Z3817⟩,⟨Z530,Z1813,Z2795,Z3935⟩,⟨(R u32 Z783 32),Z2020,(R (R Z3258 u123 123) u125 125),(R Z4017 u26 26)⟩,⟨Z1037,Z2366,Z3608,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
