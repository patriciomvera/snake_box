import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2753174 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 876579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 1794243) (lf 2089143)) (node (node (lf 11342585993) (lf 123159530176596) (lf 11342585993) (lf 11342585993)) (lf 4094042157) (lf 5839151127) (lf 3277079)) (node (lf 14295408773) (lf 1396149973036711974) (lf 123710025195735) (lf 3293521)) (node (lf 51131384602653) (lf 105015642808479) (lf 7047274597) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 11275165736) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 13758931085) (lf 1711436586065690684)) (node (node (lf 43432789811215) (lf 126458870415456) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 122060556427418) (lf 3227943)) (node (lf 10671546515) (lf 1116994424628740264) (lf 9371954918371161194654) (lf 3408225)) (node (lf 1302559) (lf 1614019) (lf 1007723) (lf 92369446043676))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 13893165199) (lf 1153061708313116862)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 68725718491165) (lf 3424565)) (node (lf 12416376969) (lf 8389107757) (lf 141302345375905) (lf 3342701)) (node (lf 18144022470673) (lf 1630279) (lf 1135037413930401964) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 123709085556881) (lf 3326211)) (node (lf 46732801122323) (lf 33538661720085) (lf 139103053717661) (lf 3522881)) (node (lf 102815008792731) (lf 1564735) (lf 129757943210148) (lf 3391869)) (node (lf 123705863938193) (lf 15637979273) (lf 1657385143260479536) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 6241787981) (lf 17249018089)) (node (node (lf 15944059559941) (lf 15772319828) (lf 15944059559941) (lf 15944059559941)) (lf 11879686309) (lf 52232641372183) (lf 3391773)) (node (lf 117110136348821) (lf 11437260579116744491030) (lf 140202833862871) (lf 3490133)) (node (lf 88521223397525) (lf 4228358177) (lf 15638257893) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 8707854109071898083468) (lf 141304224522429)) (node (node (lf 113810124972175) (lf 138553498501216) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 53332555816989) (lf 3424553)) (node (lf 12282224791) (lf 12685107355) (lf 6510338141) (lf 3539297)) (node (lf 88521357615255) (lf 46734412128261) (lf 8389501029) (lf 13087506460))) (node (node (node (lf 4764917767) (lf 116560447045686) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 1712209) (lf 141304224751841)) (node (node (lf 7674638256168252850312) (lf 16913358972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288670225) (lf 123709890977949) (lf 3359031)) (node (lf 87970997764232) (lf 68723570810909) (lf 1153045214564843680) (lf 3408241)) (node (lf 2214830097) (lf 14430101703) (lf 7449927727) (lf 13087522846))) (node (node (node (lf 1188959098322862084) (lf 15301640259) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 10994736881380318609442) (lf 6107603027) (lf 3514795)) (node (lf 46732801122309) (lf 1387141674136010772) (lf 53332690034775) (lf 3342661)) (node (lf 102815008776339) (lf 4228309039) (lf 1892455) (lf 3506557)) (node (lf 303139) (lf 1044949476048404616) (lf 1007715) (lf 1597475)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 5167947789) (lf 140754200363192)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 23086153812) (lf 3359007)) (node (lf 30238650327059) (lf 136901614297269) (lf 140202833862815) (lf 3539287)) (node (lf 121508719763613) (lf 1441185969645944864) (lf 16712016101) (lf 125353990062096))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 56628540137479) (lf 7449862223) (lf 139104060407996)) (node (node (lf 113811198828687) (lf 15772450916) (lf 113811198828687) (lf 113811198828687)) (lf 11745419407) (lf 68725987057749) (lf 3162411)) (node (lf 14429905047) (lf 4094124085) (lf 6510321745) (lf 3457381)) (node (lf 122606218076311) (lf 14295867589) (lf 8389500973) (lf 125354795368476))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 5436448785) (lf 141304157634784)) (node (node (lf 1812111379) (lf 17047683198) (lf 1812111379) (lf 1812111379)) (lf 97318457409704) (lf 123709890928845) (lf 3506487)) (node (lf 101165808386184) (lf 139100906021021) (lf 59930162274341) (lf 3539313)) (node (lf 10625756950164884652048) (lf 14430036103) (lf 69826438291503) (lf 125354929586206))) (node (node (node (lf 11342520455) (lf 1925187) (lf 11342520455) (lf 11342520455)) (lf 1925293) (lf 6241820693) (lf 3293449)) (node (lf 14295408787) (lf 103366442524836) (lf 53332690001951) (lf 3162443)) (node (lf 981886983952629915) (lf 8523341871) (lf 57731273252903) (lf 3408255)) (node (lf 1351843) (lf 647245) (lf 679987) (lf 14362001443)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 14832771277) (lf 8523833435)) (node (node (lf 112711552966797) (lf 16644751446) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 47830836371463) (lf 12416622761) (lf 140202699579599) (lf 3391835)) (node (lf 8117414157133615939732) (lf 565315) (lf 1117020816129425576) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196615) (lf 16040730831) (lf 1720444884832075870)) (node (node (lf 82209907429036952849072140) (lf 15435915366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189333009) (lf 68725987057693) (lf 3326251)) (node (lf 118208171532423) (lf 4094074925) (lf 141302345490653) (lf 3424615)) (node (lf 8191210140627843104910) (lf 15369543813) (lf 139104127590605) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 14027448465) (lf 3227907)) (node (lf 84672462880915) (lf 3557187603) (lf 123709890863261) (lf 3408193)) (node (lf 50029859676187) (lf 139100905906333) (lf 13134568226422339960868) (lf 3449251)) (node (lf 15100813471) (lf 15638077639) (lf 1144045712696787118) (lf 139648580960286))) (node (node (node (lf 9731907717) (lf 16913031292) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 14765695124) (lf 3244303)) (node (lf 10537312389) (lf 1499191) (lf 69825364418639) (lf 3293515)) (node (lf 51129237069845) (lf 69823216672815) (lf 13208364209916567142438) (lf 3539327)) (node (lf 55528357437477) (lf 1679555) (lf 2040023) (lf 15301640227))))) (node (node (node (node (node (lf 1106053) (lf 2031651) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 1053962173398220994) (lf 1892567)) (node (node (lf 1187977) (lf 125358553464916) (lf 1187977) (lf 1187977)) (lf 3020201997) (lf 6376054855) (lf 3162395)) (node (lf 14295670933) (lf 1396149973036711958) (lf 140202833862875) (lf 3375445)) (node (lf 51129237020685) (lf 140200551768223) (lf 57731273498665) (lf 92368640737296))) (node (node (node (lf 4630814725) (lf 15771959336) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 15906611405) (lf 1711436586065559612)) (node (node (lf 9961593105863934074886) (lf 15033262176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 1810525) (lf 3309863)) (node (lf 12282159251) (lf 4228358203) (lf 9371954918370892693662) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 1630403) (lf 1941739) (lf 98966515908636))) (node (node (node (lf 1543626759) (lf 139650057355316) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 16040845519) (lf 141304359002361)) (node (node (lf 7674566190327676371080) (lf 2031723) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 401453) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 12416458901) (lf 8389107741) (lf 1153045214564942032) (lf 3285391)) (node (lf 2214846493) (lf 56630687948871) (lf 1957999) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 15101206673) (lf 3350935)) (node (lf 29139004465157) (lf 1387141674136125476) (lf 139103053652125) (lf 3547567)) (node (lf 120407194837147) (lf 4228341815) (lf 1062977070777794724) (lf 3416479)) (node (lf 15100813457) (lf 15638077577) (lf 1657385143260282928) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 7315529805) (lf 17249018041)) (node (node (lf 24740957921293) (lf 16644735060) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 12617996332616565440534) (lf 3440925)) (node (lf 117110136283269) (lf 855785096552431766) (lf 123710025162911) (lf 3359063)) (node (lf 103914654638235) (lf 1441185969645944864) (lf 128108608659625) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 1695823) (lf 140754468831452)) (node (node (lf 113811198713999) (lf 139653010145376) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 68725718605909) (lf 3457321)) (node (lf 14429708439) (lf 12819325083) (lf 53332690051153) (lf 3375461)) (node (lf 105014166282395) (lf 55531042021381) (lf 7315693645) (lf 116558702215196))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 6510223439) (lf 141304291885304)) (node (node (lf 7674638256168252833928) (lf 17046683755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401425) (lf 139103053766869) (lf 3408183)) (node (lf 101165808402580) (lf 68723570745373) (lf 1153045214430625952) (lf 3441009)) (node (lf 53328528777233) (lf 15503843527) (lf 8523735119) (lf 116558836432926))) (node (node (node (lf 1188972292462395396) (lf 15302418532) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1433773) (lf 1744981) (lf 3547567)) (node (lf 10182981046450943836164) (lf 103916265447589) (lf 69825498701915) (lf 3227975)) (node (lf 120407194820755) (lf 4228309023) (lf 61029942616163) (lf 3539325)) (node (lf 319523) (lf 127556637982856) (lf 1007699) (lf 1335363)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 7315628109) (lf 8523849851)) (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 23086235732) (lf 3490079)) (node (lf 47830836371475) (lf 12416639145) (lf 140202699612375) (lf 3178841)) (node (lf 121506572181645) (lf 175926021586976) (lf 136904835899561) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 7449731087) (lf 1153060608667254972)) (node (node (lf 927837190414786694) (lf 16644866148) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 53332555767837) (lf 3195179)) (node (lf 100615985488019) (lf 4094124061) (lf 6510321697) (lf 3539301)) (node (lf 7010483411371519295630) (lf 15369609413) (lf 68726792429645) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 12214689846) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 6510223377) (lf 3162371)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 97318457409680) (lf 139103322218709) (lf 3522871)) (node (lf 1269787) (lf 103915996946589) (lf 13134568226422340206660) (lf 3359091)) (node (lf 10805829789) (lf 15503777927) (lf 110621361574202983892762670) (lf 126454441230366))) (node (node (node (lf 1122439) (lf 2031683) (lf 1122439) (lf 1122439)) (lf 1433763) (lf 5704818709) (lf 3326217)) (node (lf 99516339626131) (lf 103366442524820) (lf 69825498701903) (lf 3195211)) (node (lf 981886983818403986) (lf 8523341855) (lf 13208364209916567371846) (lf 3441023)) (node (lf 1368227) (lf 745551) (lf 1666398938913718322) (lf 14362632278)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 15906513101) (lf 8523833403)) (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 14967087323) (lf 3227941)) (node (lf 47832447049751) (lf 136901614280873) (lf 122609976598687) (lf 3277149)) (node (lf 8117414157133615939724) (lf 581699) (lf 893035) (lf 86871887822876))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 14027448463) (lf 1720444884832075838)) (node (node (lf 82209907429036952849055752) (lf 15772467302) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719401) (lf 68725718556749) (lf 3457325)) (node (lf 7896026205551422750854) (lf 4094074909) (lf 141302345490641) (lf 3457383)) (node (lf 8191210140627843072142) (lf 125908377247941) (lf 139104127590573) (lf 139648446742556))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 128105521225897) (lf 123709085573265) (lf 3252619)) (node (lf 1220629) (lf 3959873587) (lf 139103322218653) (lf 3440961)) (node (lf 10404224882845128286226) (lf 851282596235411612) (lf 130307766132933) (lf 3187075)) (node (lf 123705863954577) (lf 14027382921) (lf 7449976881) (lf 11274616867))) (node (node (node (lf 11342520453) (lf 17046683715) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 14295793812) (lf 3293455)) (node (lf 12147990677) (lf 30239992635415) (lf 52232641437727) (lf 3342667)) (node (lf 51131384569883) (lf 69823216672799) (lf 13208364209366475784230) (lf 85771570872336)) (node (lf 29139809902597) (lf 1794253) (lf 2039991) (lf 15302156388))))) (node (node (node (node (node (lf 1204357) (lf 2031779) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 1679437) (lf 1892535)) (node (node (lf 11342585993) (lf 126458065109076) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 6376054807) (lf 3293467)) (node (lf 99516339626117) (lf 1396146124410372118) (lf 123710025195679) (lf 3391829)) (node (lf 85837127663781805736280084) (lf 1144019321196298414) (lf 7047274537) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 16644374568) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 14832738445) (lf 1711436585126035516)) (node (node (lf 87420906365063) (lf 15772418144) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 53332555817045) (lf 3375401)) (node (lf 14429642899) (lf 4228341787) (lf 9371950412022486253726) (lf 3490145)) (node (lf 86441664369572614550798350) (lf 1613893) (lf 1958123) (lf 100066027552796))) (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (lf 8486322024707362447522) (lf 16040714383) (lf 141304359002337)) (node (node (lf 7674638247921714299016) (lf 2031851) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 123709890978005) (lf 3506485)) (node (lf 12416360585) (lf 33538661785629) (lf 1013431976714698912) (lf 3342703)) (node (lf 2214846481) (lf 56630687883271) (lf 8523735143) (lf 100066161770526))) (node (node (node (lf 22541129293831) (lf 15033172035) (lf 22541129293831) (lf 22541129293831)) (lf 8560118009301034123400) (lf 1008921229322190992) (lf 3416479)) (node (lf 46731190509573) (lf 1387141674136125460) (lf 9298167940976811278492) (lf 3178821)) (node (lf 120407060603027) (lf 4228341791) (lf 127558718357668) (lf 3441021)) (node (lf 1008894837821505680) (lf 127557309087940) (lf 1657385142991847472) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 6241755205) (lf 16712016057)) (node (node (lf 42333143965709) (lf 138552693194836) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 122060220711062) (lf 3490077)) (node (lf 7822230220957683957892) (lf 101717107974313) (lf 140202833862863) (lf 3424599)) (node (lf 121506572230805) (lf 175926021685296) (lf 16712016103) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 56627600613383) (lf 6376005711) (lf 140754468831420)) (node (node (lf 96217938911367) (lf 126459138850916) (lf 96217938911367) (lf 96217938911367)) (lf 11879702671) (lf 68725718605853) (lf 3506473)) (node (lf 12282159239) (lf 104466222637210) (lf 6510338129) (lf 3391845)) (node (lf 122608365609119) (lf 11953868503918561476612) (lf 7315693613) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 57727112241161) (lf 6510223437) (lf 141304291885280)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 121510733455517) (lf 3424567)) (node (lf 101165137297544) (lf 103916399665309) (lf 6913040483) (lf 3457393)) (node (lf 6509830173) (lf 13893165191) (lf 8523735087) (lf 117658348077086))) (node (node (node (lf 9731907719) (lf 15435874371) (lf 9731907719) (lf 9731907719)) (lf 1417379) (lf 5704933445) (lf 3383707)) (node (lf 10537312403) (lf 103915996881045) (lf 53332690001999) (lf 3293511)) (node (lf 837756402579759250) (lf 8523341879) (lf 57731273482279) (lf 3359103)) (node (lf 417827) (lf 127557309087880) (lf 1007667) (lf 14227767331)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 100344827939109294114897932) (lf 8389615707)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 1794139) (lf 3522847)) (node (lf 47832446984211) (lf 136901614297257) (lf 122610245099679) (lf 3227993)) (node (lf 6936696433977169445004) (lf 175925887369248) (lf 15638241449) (lf 16644177936))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 14027448519) (lf 2089087)) (node (node (lf 927837191354310790) (lf 138553766936676) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 68725987057741) (lf 3244331)) (node (lf 118208171532435) (lf 8389107771) (lf 6510223393) (lf 3359079)) (node (lf 8191075032088930599054) (lf 15369674949) (lf 68726792429613) (lf 15771861020))) (node (node (node (lf 10134610055) (lf 15772074038) (lf 10134610055) (lf 10134610055)) (lf 10920940888539839889416) (lf 12396644407632502292496) (lf 3187075)) (node (lf 10403094675) (lf 3691421747) (lf 123709890928797) (lf 3350935)) (node (lf 17044376608787) (lf 139100905971885) (lf 13134568226422340206628) (lf 3391859)) (node (lf 123705863954589) (lf 8486466157489704943750) (lf 140203773452495) (lf 16644292638))) (node (node (node (lf 11342520455) (lf 2031811) (lf 11342520455) (lf 11342520455)) (lf 1532079) (lf 12544200348022960848916) (lf 3293453)) (node (lf 117108525670547) (lf 101167217803412) (lf 69825498701855) (lf 3244363)) (node (lf 981886983952621714) (lf 69823216705591) (lf 13208364209916567371814) (lf 3473791)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2089209) (lf 15033172003)))) (node (node (node (node (lf 4630618117) (lf 125355600674856) (lf 4630618117) (lf 4630618117)) (lf 8412490009117514285188) (lf 14832738501) (lf 2072701)) (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 14832853147) (lf 3309861)) (node (lf 47832446984199) (lf 16711622837) (lf 140202699579551) (lf 3293533)) (node (lf 8117414155484147122316) (lf 680003) (lf 909419) (lf 10469269532))) (node (node (node (lf 1006706695) (lf 15772057652) (lf 1006706695) (lf 1006706695)) (lf 100616656707719) (lf 14966972615) (lf 1720444884831944766)) (node (node (lf 114908697059465) (lf 16644882534) (lf 114908697059465) (lf 114908697059465)) (lf 401455) (lf 51132995575837) (lf 3375413)) (node (lf 10134659209) (lf 8389107765) (lf 141302345474257) (lf 3539303)) (node (lf 8191210140077751713934) (lf 125908377182341) (lf 130307497500845) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 15101206733) (lf 3260675)) (node (lf 29139004465171) (lf 3691405331) (lf 139103053717709) (lf 3473729)) (node (lf 10404369013426366930962) (lf 1135011022429913260) (lf 128108474179749) (lf 3219847)) (node (lf 10805813393) (lf 15638077637) (lf 7315529777) (lf 11275624488))) (node (node (node (lf 1122437) (lf 17047249022) (lf 1122437) (lf 1122437)) (lf 1053944579064430754) (lf 120960574849172) (lf 3457297)) (node (lf 14295474325) (lf 34638307581975) (lf 69825364418591) (lf 3391821)) (node (lf 33537319477269) (lf 105015911309471) (lf 1071984270166769830) (lf 86871082516496)) (node (lf 55528894308389) (lf 1695939) (lf 2089191) (lf 15435874339))))) (node (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 5436448837) (lf 1761463)) (node (node (lf 1384585) (lf 14227955796) (lf 1384585) (lf 1384585)) (lf 90673421238059478307602444) (lf 5839052823) (lf 3326235)) (node (lf 117108525670533) (lf 1396149973036613654) (lf 123710025162959) (lf 3424597)) (node (lf 85837127663781805736230924) (lf 4228358193) (lf 7047258153) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 15906480269) (lf 141304224653501)) (node (node (lf 113809185431687) (lf 16644833376) (lf 113809185431687) (lf 113809185431687)) (lf 7449468943) (lf 68725987057755) (lf 3408169)) (node (lf 10671546503) (lf 12819341499) (lf 1843297) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 55531042086981) (lf 1941613) (lf 10469531676))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 8781650092566125265038) (lf 141304358969569)) (node (node (lf 7674638256168252850316) (lf 16912449643) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 401449) (lf 139103322218715) (lf 3522869)) (node (lf 828750302433935496) (lf 68723570810925) (lf 1153045214564941984) (lf 3375473)) (node (lf 6509830175) (lf 12027664488512300269574) (lf 7449927759) (lf 10603749406))) (node (node (node (lf 22541129293829) (lf 15033983072) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034107016) (lf 5839167571) (lf 3449251)) (node (lf 46732801187861) (lf 1387137825643986964) (lf 1826911) (lf 3227973)) (node (lf 120409073885339) (lf 8523341883) (lf 129757741613220) (lf 3473789)) (node (lf 1335331) (lf 114362498449544) (lf 1657384043480219696) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 7315497029) (lf 141303956185273)) (node (node (lf 9887797121270329483268) (lf 139652204838996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906250925) (lf 6510272597) (lf 3522845)) (node (lf 1237015) (lf 12416639157) (lf 123710025097375) (lf 3490135)) (node (lf 121508719730843) (lf 175926021685280) (lf 15638257833) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 7449747535) (lf 140754468700348)) (node (node (lf 113810124955783) (lf 15301697636) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 53332555767885) (lf 3522857)) (node (lf 14429642887) (lf 1548349) (lf 6510338081) (lf 3424613)) (node (lf 87421577519247) (lf 11953940561512599404548) (lf 8389501005) (lf 123155772080156))) (node (node (node (lf 10134560903) (lf 125356540198966) (lf 10134560903) (lf 10134560903)) (lf 57727649128485) (lf 53331750395921) (lf 141304291852512)) (node (node (lf 1543675923) (lf 16913465468) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 139103053766813) (lf 3473719)) (node (lf 101165808402568) (lf 139100906021045) (lf 1876069) (lf 3482023)) (node (lf 6509830161) (lf 15503909063) (lf 69826438291535) (lf 123155906297886))) (node (node (node (lf 9731907719) (lf 15436636262) (lf 9731907719) (lf 9731907719)) (lf 1532077) (lf 6241820741) (lf 3178761)) (node (lf 12147925139) (lf 846777897163456660) (lf 69825498701911) (lf 3342663)) (node (lf 981871590655615122) (lf 4228243487) (lf 61029942616103) (lf 3383707)) (node (lf 811043) (lf 127557309071496) (lf 811059) (lf 14228414548)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 14027432133) (lf 8389615675)) (node (node (lf 112710479093893) (lf 15772336214) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 6376104027) (lf 3293473)) (node (lf 30238650327047) (lf 16711622839) (lf 140202699612319) (lf 3293529)) (node (lf 8117288054694580748428) (lf 1597507) (lf 16712016041) (lf 138548129792016))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 14966989007) (lf 69826438225983)) (node (node (lf 44532435656717) (lf 139653278580836) (lf 44532435656717) (lf 44532435656717)) (lf 3288719401) (lf 53332555702301) (lf 3309867)) (node (lf 100615985488007) (lf 68723570860085) (lf 12986944728738600452128) (lf 3408231)) (node (lf 8191210140627843104918) (lf 14295801989) (lf 110016824868412175078228012) (lf 16644276252))) (node (node (node (lf 11208351879) (lf 16644489270) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 15101206735) (lf 3195139)) (node (lf 10403111059) (lf 3959857203) (lf 139103322218701) (lf 3375425)) (node (lf 32437673631771) (lf 139100905971869) (lf 13134550210374361710628) (lf 3252619)) (node (lf 10805829777) (lf 14027382981) (lf 131407143362735) (lf 138549069316126))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 1925295) (lf 14765695172) (lf 3211535)) (node (lf 117110136283283) (lf 103366241058964) (lf 69825364451415) (lf 3260747)) (node (lf 1286173) (lf 69823216705567) (lf 13208337187768711561254) (lf 3506559)) (node (lf 29140078370853) (lf 1695949) (lf 2040039) (lf 15033720928)))) (node (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 15906480325) (lf 1711436586065690716)) (node (node (lf 1171471) (lf 125359358771296) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 14967070875) (lf 3211559)) (node (lf 10256777031044682629126) (lf 16711622825) (lf 140202699514015) (lf 3318163)) (node (lf 8117414157133615890572) (lf 811075) (lf 876643) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 16644472884) (lf 2617319431) (lf 2617319431)) (lf 127005875314855) (lf 16040714439) (lf 1720444884026638398)) (node (node (lf 114910844690577) (lf 138553901154406) (lf 114910844690577) (lf 114910844690577)) (lf 3288703017) (lf 68725718556701) (lf 3391797)) (node (lf 12416458903) (lf 4094009373) (lf 141302345474209) (lf 3309933)) (node (lf 1318945) (lf 8412670172895966150788) (lf 1067481769849749676) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 14027432081) (lf 3293443)) (node (lf 46731190509587) (lf 1482805) (lf 121510330736797) (lf 3506497)) (node (lf 87421711769747) (lf 1135011022429847708) (lf 129757943210180) (lf 3375485)) (node (lf 15100813469) (lf 14027366537) (lf 1657385143260479568) (lf 12080021539))) (node (node (node (lf 11342520453) (lf 117661971955796) (lf 11342520453) (lf 11342520453)) (lf 3288703013) (lf 1761367) (lf 3178773)) (node (lf 12147925125) (lf 11437260579116744491030) (lf 69825364353055) (lf 3211601)) (node (lf 51129505521685) (lf 140200551866527) (lf 1908841) (lf 9663963152)) (node (lf 55528088969221) (lf 1794255) (lf 2089175) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23560e1836b071d 0x18f246bc20f05dd 0x236e1bd88d98c26 0xfa246ec5eb0c79) (w 0x1d8c39643e98b1e 0x26a46fc7490e5b 0x1dbc38548e18842 0x23963b786c891c7)) (q (w 0x18ea473c7630ec1 0x3540b648e98b8a 0xca40ba41898312 0xc0a475c197033e) (w 0x1b44476c63d0bda 0x1c3c33386690ee6 0x141420146678e1a 0xb5418148ef8a1e))) (q (q (w 0x1dbc3b648f18236 0x18f447ac75f11e7 0x23de30984fd0c46 0x23e609081270029) (w 0x23ee28383c90919 0x42c47ec3b708f5 0x2406473874891ff 0x15ca481c1d9029d)) (q (w 0x1d8c34449058a9a 0x24260818478920f 0x222c485c31d0c21 0x165c308490d9212) (w 0x1924488c31f121f 0x20d440789139082 0x1d643454915907e 0x1d8c36c49178d82)))) (q (q (q (w 0x1bca344c6891233 0x19de1fa86770eba 0x1bce33687530be5 0x165c3a9c6430c21) (w 0xc6418e88249237 0x19141aa862e923b 0x1b063ac86c0923f 0x206c454891b114d)) (q (w 0x239435e491b9156 0x204448788569243 0x1c163b187049247 0x1b7c392c7270e49) (w 0x249e48c86be924b 0x24a63bb87250a6d 0x24ae33286bf05cd 0x11d434587590e0d))) (q (q (w 0xec423b468b830e 0x203c18f883e8e0f 0x22c413e491d923a 0x24b60f8820b0422) (w 0x18f2497c3d10919 0xc6c487493186da 0x24d63b786d69267 0x1d7a49bc6450c5d)) (q (w 0x239436b49398ede 0x1b6c36082e89277 0xc7c3d0493d8716 0x40c3d5493f8f6e) (w 0xec423e49418f46 0x25160e981b49287 0x22724a3c6c90601 0x203a4a4c5f50bf2))))) (q (q (q (q (w 0x1d1a4a5c8170206 0x253e39a894d8ede 0x254641581031091 0x254e41f81031115) (w 0x1a324aac93b0725 0x40c42046698cd2 0x40c447468d911a 0x1c7c37c49579086)) (q (w 0x256613483f50d6e 0x524adc0f705e5 0x198c35c495d87a2 0x8f418546b984d2) (w 0x25862f7855692bf 0x20c24b1c3570c5d 0x25064a080fb01fa 0x1f024b2c4e108f1))) (q (q (w 0x105c1f6496783a6 0xa2413e496987d6 0x25b63b186be92d7 0x21d640288750029) (w 0x25be189831f10ad 0x1db24b8c35705e5 0x25d61c98973926a 0x1c224bbc9270729)) (q (w 0xe8c4ae47098e4e 0x77c0e987ce92bb 0x7c40f9826292f3 0x25f6280892e92f7) (w 0x12324bfc1df0291 0x1dbc39a49818a16 0x18f24c2c72b1307 0x1adc13449878c32)))) (q (q (q (w 0x76428885488d6f 0x206c18f88a69313 0x25364a6876c9317 0x18ea4c6c49d0a8d) (w 0x904132498f929a 0x59425049918b1e 0x1efc3e4801482cb 0x4ac09781250f7f)) (q (w 0x218c47c87cc8f93 0x61a3e4c7c90fe6 0x23e43e549938972 0x5247cc85f0fde) (w 0x21f442d812d0246 0x265e49d838e932b 0x1d92360c6c10ec9 0x1b0431149998eb2))) (q (q (w 0xb1c4bb82e89337 0x12e4311499d83fa 0x137e26f8942933f 0x5224d0c92705c9) (w 0xb1c1ca49a38106 0x269e0e58536934b 0xbfa4d4c8f50c41 0xbfe1b588d51276)) (q (w 0x20c24d5c8e50ebd 0xc7441549ad863a 0xdb418049af862e 0xdb44cb83009363) (w 0x246648c87609367 0x1d8c35349b5871e 0x161c17182530d7e 0xe524dbc1fd058e)))))) (q (q (q (q (q (w 0x3e40a849b98596 0x1aa43ac86da9377 0x26fe20f85c0937b 0x1b4c245866b0e21) (w 0x270e1da85649383 0x2716311866b0ed5 0x1c324e3c3430729 0x1d64366470d8eb2)) (q (w 0x18f418086cd8ee6 0x1ad43ab86589393 0xa542e049cb8002 0x99a4e6c55f0aca) (w 0x273e2e0828f052a 0x1aa24e8c35504f9 0xd3c4e846a98eb2 0x19943b08622869f))) (q (q (w 0x274e16a82e293a3 0x251a4eac5e90aa9 0x133c250466d8cda 0x16e42af494782c6) (w 0x27662f7830093af 0x9f24edc2d50601 0x155a1acc35106b2 0xcac1c249dd83fa)) (q (w 0x19824efc1bb036a 0xa3c4df46618cc6 0x8442b082670aca 0x1c9c38746638636) (w 0x26fe07982f28e1f 0x161c4f0c1fd04a5 0x27961b689da93c7 0x27224f3c36d1391)))) (q (q (q (w 0x27a630984f506f6 0x188a4f5c33d05c9 0x249c1c749ed936a 0x18824f8c2e513df) (w 0x16c431049f39232 0x18824fbc33d13eb 0x196400049f98bb6 0x103c30f46598cb6)) (q (w 0x1abe33586ae8cb7 0xc04369c66b0da5 0x27f611d827c93f7 0x9a24ffc66b0d8d) (w 0xc4417a49cb9396 0x1ad635a82688623 0xfd2500c5e90aa5 0xd3413e46f58dea))) (q (q (w 0x24643124a0386a6 0x1d363a7874c940b 0x58c2504a078e46 0xb1c4f14a098a2e) (w 0x179c33587509417 0xa44179466b8dc2 0x283e19789b2941b 0x1582508c091033d)) (q (w 0x17b431e4a138b76 0x250bc9b1142b 0x1af2329c6550ca6 0x1d3c355465591c6) (w 0x28661b583068d57 0x11e2385c9350e15 0xfba49ac0db0946 0xef42b24a1b8892))))) (q (q (q (q (w 0x27164e286e0877b 0x2876309836d13d9 0x276a50fc33d0c41 0x17b43114997932e) (w 0x1d84511c2e51443 0x1a0a332c6650d7e 0x13bc41446838eb6 0x57c06c46bf9032)) (q (w 0xb92512c0f50ec3 0x1b145114a278bda 0x1dc06147698ed2 0x28ae3b786a49453) (w 0x58c0cc46c98d92 0x28be1628796945b 0x1842518c31f104d 0x6fc0a54a33863e))) (q (q (w 0x28de1b589da946b 0x18f24f7c9ef05c5 0x16a430f4a3986e6 0x28a60488a289477) (w 0xc7c51ec08702a1 0x29061658390947f 0x1782521c2c50729 0xaec522c639129a)) (q (w 0x184c4984a478b9a 0xb92525c4ef1493 0x24ec18349219242 0xe9423e4a4d8726) (w 0x29463578252949f 0x28fa529c76f0e55 0x13f451c4a5583a6 0x295e2f785549473)))) (q (q (q (w 0x1b1c3978a5985ce 0x1dac3b286e30eb2 0x263e4c785e08d8f 0x18e252dc4fd0f89) (w 0x5644ac4a5d8b8a 0x294c3b64a5f82ae 0x294e4a685e48edb 0x1cba530c7590ee5)) (q (w 0x24e439a49999332 0x15342d485750c42 0x298e0fa82ee9273 0x17462e785d112b1) (w 0x1784532c94f0ae5 0x17843ac874a94cf 0x13dc4ac474b8e72 0x102c2d8837506f2))) (q (q (w 0x178431d8639085a 0x1d643a387730bca 0x15e439a87390ede 0x10b62e286130456) (w 0x53a3a5c74b0ae9 0x171449c4a6980a2 0x16a43a549398c26 0xbd2535c54d0b8a)) (q (w 0x29b607f81510052 0x1782537c4fd11b5 0x17a42b94a7191be 0x6cc282817294e7) (w 0x29de22e854a94eb 0x1d643974a7989ae 0x298653087388e5f 0x1f0a53dc4e70a91))))))) (q (q (q (q (q (q (w 0x23be417883d11de 0x151a39dc74f0e75 0x1cd253ec5010992 0x1f44dd47359456) (w 0x29fe2d486209457 0x226c46984fd0fad 0x1cc63a787309503 0x9e0a780270295)) (q (w 0xcb2541c0fb05dd 0xe941f3416182c2 0x2a162e28884865b 0x11ea4b5c2ab12d5) (w 0x24042f34a878206 0x109c04e4a898c3e 0x198633080009517 0x6140c3808b14bd))) (q (q (w 0x1404246408b8382 0x2a3e3098a88951b 0x23da548c2c90f31 0x12fc31148f786e6) (w 0x2a5610c82f49527 0xe4454bc9730c7d 0x15342ba4a998b8a 0x283650682f49537)) (q (w 0x4ee00280030275 0x1dde3bb870f0915 0x2a7627e83731531 0x298a54fc5c50bc1) (w 0x12fc47b4a63865e 0x27141c848f78686 0x1b8637186e0938b 0xe42550c7790722)))) (q (q (q (w 0xac40dd4aa386e6 0x67a158c3810616 0x184c3114aa5805e 0x2aa60548446954f) (w 0xbd423d83b50439 0x2ab616487929557 0x11e239cc7590e71 0xac23d475989a6)) (q (w 0x2ac60808151155f 0xe42559c08d0175 0x28e255ac5a9140a 0x2ade1b986131542) (w 0x236234ac6e30d29 0x4a40a549a99352 0x2aee309863a9573 0x1e9255ec6131471))) (q (q (w 0x1eca55fc8590686 0x2422560c8bf0686 0xdcc4ba4ac389a6 0x46c42c4ac5957a) (w 0x46c4284ac78fae 0xa4c10e4ac98fa6 0xc4470402f805e 0xbe0f8802e91c3)) (q (w 0xf52122c1f30489 0xe841df43d58746 0x90e0f98242877f 0x1762123c1f3048d) (w 0x168c2df45a58b4a 0x17062d185c08b7f 0x86a10ec1f10439 0x7c410f421b83e2))))) (q (q (q (q (w 0x8860f88220843f 0x16da2ecc1f112d5 0x7ac11945b78b36 0x8d60f582348467) (w 0xf1a1d7c399075d 0x7a410243c78736 0xeb61cc83ac840b 0x81a2e9c59d0ba5)) (q (w 0x7a4104420783d2 0x25ae03a89908413 0x28a24c8c80d1329 0x46c50c499583ba) (w 0x273e2d189ce9433 0x24e2514c58114d5 0x16742e849398b02 0x10b62c2842c8ba3))) (q (q (w 0x232fc65f0001 0x197400046578cae 0x197635882688003 0xa1a134c6b304d1) (w 0x1bc41fa42878d76 0x1ace37b83f48d63 0xfd235dc6f907e9 0x1bf420a43f58df6)) (q (w 0x126638c8498882b 0x1a422f9c7550be5 0x1d8c20a46918ede 0x12663b18498882b) (w 0x19f22f9c7630be5 0x1d3c143467d8e9e 0x1a4e3938692850f 0x1972347c6e30d1d)))) (q (q (q (w 0x1d6c358465d8eb6 0x195e3ae86568d63 0x1a6a134c75d04d1 0x1d5c350469b8eae) (w 0x1b8e3ab86e68d43 0x1c52373c7570dd5 0x1d0c00046eb8eae 0x1ace3a186b28003)) (q (w 0x19d2338c71f0ce1 0x1c7c33d46758e3e 0x1a1638f86848cf7 0x1bb234bc71f0d2d) (w 0x1c7c38046ed8e3e 0x1bde38f87168de3 0x197a37cc71f0e39 0x1c7c35d465f8e3e))) (q (q (w 0x1a1e36a86868d77 0x52339c6d50ce5 0xe8400a43fd87fa 0x1b563f480148743) (w 0x521cbc3970029 0xfe400a43a38746 0x1006200801487f3 0x5237dc8150029)) (q (w 0x217c00a46fd90d6 0x1c5643c80148e03 0x5238bc87d0029 0x211c00a471990c6) (w 0x1c7e43780148e3b 0x52393c8670029 0x1e2c00a4743905e 0x563d480148e9f)))))) (q (q (q (q (q (w 0x100a009c0130805 0x3c20140098012 0x79e0f386d4801f 0x1bea1cbc7eb072d) (w 0x1fec37e44038fba 0x1bee3f787008dab 0x1c5a37ec8090e29 0x1fcc38c4701901a)) (q (w 0x1c5e3f2871c8e2b 0x1c9a38cc7ff0e3d 0x1f843a1471d8fee 0x1c9e3c0874e8e3f) (w 0x198a00ac79f0029 0x7f452c46638b26 0x1d3e49d838a8e87 0x15623aac36b11e2))) (q (q (w 0x2584171455983fa 0xcf43dc475783fa 0xb5c4e5475b8676 0xb940fd875d85b2) (w 0xa410e476385d2 0x1d5a3b7c2f5141a 0x21d23abc96d0e5a 0x2314004800f0026)) (q (w 0x4b409183a08f03 0x1e7e33286d88f17 0x39c19d84bf072a 0x4b409188748f53) (w 0x1cbc52b82e28fbb 0x18843b5876513fe 0x1f960fe85870b52 0x1fa61b5811b0605)))) (q (q (q (w 0x29bc3bc86d30605 0x1fae08d82d506f6 0x1fbe2df82990c5d 0x68c53f817b0c3d) (w 0x1de43b8869511ce 0x184c27e837b14de 0xa24110417b8b52 0x163c4b5828984c6)) (q (w 0xdec47847f78482 0x20261d2847a8ff7 0x203607881010805 0x216a40ac5c51071) (w 0x1fa2417c37306d6 0xe8c1f5484785aa 0x1e2e091812d0f16 0x1e8a42fc20f05e9))) (q (q (w 0x18aa431c33d0686 0x11dc20f87ef8fde 0x1d52433c4d30c56 0x248447847558676) (w 0x1c7a435c36b05aa 0x2352437c12d0246 0x1cc42aa48798676 0xb8c2f4887d8d86)) (q (w 0x16a40fe85870fca 0x25864bb82e29243 0x24824bbc4a30a6d 0x24c23f2c7e50bda) (w 0xcc17849218c36 0x7fc37283ac94af 0x112c2aa85530d62 0x17a430a84b1096a))))) (q (q (q (q (w 0x1d3453f86250bce 0x1b6436e872d11ce 0xb1c2d48587072a 0x15542f4861e94b3) (w 0x962535c72d11ce 0xa542df4a6f8d5e 0x18b431782f10846 0x89c11689ca9597)) (q (w 0x17141158574959b 0x13ac4c34acf8a9a 0x112c22683f495a3 0x67c01782f695a7) (w 0x2b562d585de805f 0x178256bc22b1535 0x94a56cc59b0b3a 0x251a56dc1eb03d2))) (q (q (w 0x4d406c49478a2a 0x3ce0798add82be 0x22ca56fc2dd0605 0x108c2df4ae18b0e) (w 0x144e28987808847 0x1534571c22b0aed 0xdec27a863e95cb 0x2ba61e683e695cf)) (q (w 0x1e02575c4dd0e0d 0x15ca28ac51b0a2a 0xe52576c54d0b8a 0x17b41804aef8dc2) (w 0x2bce114830495e3 0x2334004800f0e01 0x24403c80ca95eb 0x2422c80ca95ef)))) (q (q (q (w 0x18f203cc09100f2 0x4e4497437786ee 0x2bee34a81a295f3 0x154a476c8f311d9) (w 0x21a443b8afd8b52 0x29fa57fc399073e 0x12c45354b018c26 0x146c2464a6b8b52)) (q (w 0x2c0e30b86228a37 0x4d609a813910e9 0x841d686610dd1 0x167c2aa41398732) (w 0x1ba6500861e8b3f 0x2a6a024c0490aed 0x122151c2a3053e 0x15342a94049808e))) (q (q (w 0x2c1e05181a6960b 0x167a584c5a70c55 0x2804310459f8b36 0x2c2e01b83a09403) (w 0x24009800f0da9 0x2c2e0f88b0a961b 0x2c3e1e084e70919 0x1392588c61b0c75)) (q (w 0xe8a589c47b083a 0x3c38a4b158026 0x2c5e44b80130012 0xe4c4dec9bd04ad) (w 0x2c6e36983069633 0x23fc07b8a0d1555 0x2c76370838e9557 0x1e0258fca970725)))))))) (q (q (q (q (q (q (q (w 0x18fa590c4e3099e 0x2c9656b8b2394c2 0x4d609a85150919 0x95a28ac8e511d9) (w 0x23cc31e48ed8e6a 0x26664cc8552964f 0x16ce2d984070c3e 0x1cf24dac9b5154d)) (q (w 0xd0c4f64b298da6 0x27cc1c749ed8972 0x13cc27586ba93e7 0x19b633686a489d7) (w 0x2bd6466801315e9 0x285e47288f3142d 0x153411588ed0aed 0xf4458a45778b06))) (q (q (w 0x239418148ed8792 0x281c29b4b158dae 0x2cae30a861e940f 0xe5250dc3a51435) (w 0x2cb61a085b1140a 0x1232597c9190729 0xefc1f54b31879e 0xdb428a4b3392d2)) (q (w 0xfb401583e48a2b 0x2cde1df83e4966b 0xdb428a86d70725 0x2cee1158a4c9673) (w 0xbca52cc32f14b1 0xdac5264a5794ae 0x2cfe5948306967b 0x155454d824b0bc1)))) (q (q (q (w 0x184c31c4b418e9a 0x42450182f29687 0x2d161b98b1e9407 0x10e42d24b4789ea) (w 0x2d2e05487809693 0xc025a6c04b078d 0xc125a7c369045e 0x115c2a44b518462)) (q (w 0x2ca5aac50f16a7 0x14140db81b50566 0x184c5224b5787fe 0x239c53f4a458b8a) (w 0x20c0a84b598ee2 0x5ee08d817a96b7 0xb421281930139 0x64e06180c9051a))) (q (q (w 0x10962d48613131d 0x53c07780730805 0x100a4c7ca6d0296 0x263c5aec121024e) (w 0x1fba4c7c80f14da 0x139c4984b5f8ab6 0x2d8e3a685e496c3 0xcf42d489990c49)) (q (w 0x184c4e887709333 0x12e41a488d913a3 0x2d9e03b815096cb 0x53a5b4c4530bcd) (w 0x1b40eb8b6b824e 0x2dbe2e2863e96db 0x100a5b8c37309ea 0x8725b9ca6d0242))))) (q (q (q (q (w 0x5425bac0370aba 0xf9a5bbc14b009e 0x1b941d74b7987aa 0x283410e43af8ca6) (w 0x2bf25bdc2f50dcb 0x25342ef4afd8a9a 0x2dd65068b74929b 0x18ea5bec3b508ed)) (q (w 0x16042aa4b7f94c2 0xedc23b4b818a9a 0x2e161b6887a9707 0x151a5c3c33d0fc9) (w 0x1ec4dd4b898c92 0x151c3238b849377 0x2e2e06a8396970b 0x2e3624e8b8308f2))) (q (q (w 0x18ea5c7c1430a8d 0x1dc43af838d13f2 0xcf42f986f30db2 0x184c1cf839d05aa) (w 0x123c43249f986da 0x2af427e87769723 0x2e4e1ce839b0236 0x23a25cac1d90a8d)) (q (w 0xd0c553875f11e6 0x58c3d38b97897e 0xdb43098b930f8e 0x2e663248b949727) (w 0x127424f848f10ca 0x2e265c488649737 0x1a540d181bf038e 0x46c27e848b0e22)))) (q (q (q (w 0x2e4c43b8b9b0f8e 0x127c0a9839d0736 0x21725c9c36d093a 0x21ec4368b93171a) (w 0x17e443085f50bee 0x4045c54b8d908a 0x2e4e07f83969717 0x41c5cdc3b708f9)) (q (w 0x2e7e10882f6973b 0x7845d0c4630a89 0xd0c25f89b49747 0x26d60df81df0f4e) (w 0x21ca5d2c3b7072d 0x2bec3884b8d971a 0x2bee22485448e23 0x1512475c09711d5))) (q (q (w 0x1c442454ba788ae 0xc82388c39d0736 0x2ea60a4814b010e 0x2eae0098009072d) (w 0x6ea5d6c3b508f5 0x39c1724baf8876 0x2ece043814c9763 0x2b8a5dac15f0f4d)) (q (w 0x2e4a5dbc39f0736 0x13843184b9381aa 0x35408383969773 0x2ed65da87c69777) (w 0x1c425dec4d31705 0x2e6a388c11b09e2 0x11ea5cdc10109c2 0x2e961cb8101174a)))))) (q (q (q (q (q (w 0x123c5dfc5f910c1 0x2f0e2c6886c9783 0x21ea528ca510e65 0x940a44bc58bea) (w 0x21ca012c0f9033e 0x2f1e24788610bf2 0x21725e4c07d0291 0x2e964398ba51782)) (q (w 0x2e642878a790011 0x5d40b981d509b6 0x2e6632488710652 0x19245e0c4db0c5d) (w 0x2d525e6cb991797 0x135c0048bcf83b2 0x2e645e6816f0c5e 0x21c45d288650c92))) (q (q (w 0x5be1cb8873171a 0x1cca5ccc45b0a91 0x2e4442e4ba593fe 0x18bc23c86491723) (w 0x135c26e8b90979b 0x75c4d14b91979a 0x165c04382629347 0x7d40fe8813063e)) (q (w 0x25b44ed82e30446 0xe3c36b86d911ca 0xbca5e8c2d50676 0xdb45e24bd3863a) (w 0x2f4c5e8882c97ab 0x1e9c1da81cd10d2 0x123c42e84e108f6 0x71c0e68bb497a3)))) (q (q (q (w 0x2f5406a8bd0976b 0x1e242878b9897a3 0x6fc0e181c90f8e 0xb9448b81848f13) (w 0x20b416a833b01ce 0x1e9c42e878917a6 0x219432484db09a6 0x3540a984a317a2)) (q (w 0x2e4400980d5179a 0x35443885f910c2 0x18a41f086108f13 0x123c42e847908f6) (w 0x52c0a681d910ca 0x21b21f0c0d701aa 0x26cc11589178bee 0x3543ac8865176a))) (q (q (w 0xb5418f8813065e 0x11d25c8c31d105a 0x18ac3848bcd8946 0x219417286490d8a) (w 0x2e4442e848f01ce 0xb541978399073a 0xa645e2831d105a 0x1e9c1f0831d06b6)) (q (w 0x2e221f0c32902be 0x1c3c24584e709e2 0x20b416a87e90da2 0x46c1ab818b031e) (w 0xe6c1f087c702e2 0x1e245df8329073a 0x21cc5c6884502de 0x11e420e847a82df))))) (q (q (q (q (w 0x2e2c589847882e3 0xe5c5dd88fc831f 0xe5e5c6816f031e 0x2ed41b58711177d) (w 0xe5c0af87c702a6 0x21cc5c68845031e 0xe3a0c7c86502de 0xf8619e8397962a)) (q (w 0x204a362c2c50725 0x2f1c42e4711863e 0x20b20c7c865031e 0x204a3c4c31d13f2) (w 0xd7c2c281df147e 0x2f4c506886d0652 0x27e44168b930bee 0x1e265e288770f12))) (q (q (w 0x15ca3d3c5f510e5 0x17144748b1394c2 0x245c5c4c39f0736 0x21ec309836d1717) (w 0x21dc0c787890f4e 0x5be422887302de 0x63e43b86131715 0x8643c4c3b90ac9)) (q (w 0x2e2e268847c8f4f 0x204c57f8985176d 0x24be097892e95ff 0x2bfa5c6c073029d) (w 0x71c1c94aff8b2e 0xdb45b74b9186d6 0x2ed62c28b889727 0x15ca349c6930da1)))) (q (q (q (w 0x21ec2e2836d1646 0x2eee1cf839b0c86 0x177a5e3c1df0a8d 0x151a5e8c55311be) (w 0xdb41814bd583aa 0x21a25ecc2d517af 0x204c2c080750cc6 0xdb44168bb51712)) (q (w 0x21ec43b861313f2 0x2f6e43886470c92 0x2f7639e86d31361 0x17145da857b0bda) (w 0xdb4115839f0736 0x2f86308871117bf 0x17dc436886517b6 0x204a5edc84502de))) (q (q (w 0x2f6c2cb8be397be 0x2f6e42285f710da 0x2bfe2bf859115fd 0x157a5edcbdb1789) (w 0x13bc5c94be5876a 0x6fc15a8b1e9727 0x88c17e814f04ca 0x1ce4245857b021e)) (q (w 0x17145c987730e1a 0xc7c1cf839d0736 0xb5417242fd89de 0x17d417e887a97cf) (w 0x2eda5f4c0730b2e 0x2f142c28b9314c2 0x21b45ed8be91026 0x21142fc88610bee))))))) (q (q (q (q (q (q (w 0x3f44b2416f82de 0x5be0b788729727 0x5225dbc3d307d5 0x3f423c4bdb80e6) (w 0x68c349830297d3 0x2fae16a85f28d27 0x15124c6c49f1319 0xecc1f34bed88ba)) (q (w 0x25f40074bef88ba 0x3c5d5497d91f6 0xc640a84bab90e2 0x25f25f8c0870206) (w 0x1cc09783d117de 0x2fbe14d85c092fb 0x15125f9c4c70941 0x14042504bf58a1e))) (q (q (w 0x10dc21c864097ef 0x2fe604383ec8873 0x1fee08d89c10ff5 0x2a1a4e0c41708ed) (w 0x27e442e882d0762 0x21dc3e3836b136a 0x191c32481d910f6 0xf5242ec5430a8a)) (q (w 0xfbc1f285f900e6 0xf962fb886d15fe 0x217420ec4d7083a 0xfdc20e485d87ee) (w 0x26d60ec8524883b 0xfec1fb854b0bf2 0xecc1f24aff8bea 0x17dc436858110d2)))) (q (q (q (w 0x21ec1b683f7031e 0x217457f86490bea 0x27e443b418f883a 0xf96323864910f6) (w 0x27d220ec2c71671 0x63c422485d8682 0x8ac388418f90e6 0x21ec43685c50af6)) (q (w 0xe7c1cd85f50bee 0x27d62fb88728e23 0x184c2f987370e21 0xe7e16a839f073a) (w 0x21b44398be11089 0x1c464398bc513ea 0x21ca4facbc510e5 0x21144fa8be3063e))) (q (q (w 0x2f7c487881295ff 0x21cc42289f515fe 0x21cc388c7111786 0x21ec3fd87c693eb) (w 0xe741cd85030a0a 0xa642e0439d89ce 0x8442b082f10533 0x160440988690636)) (q (w 0x184c5c48bb50afe 0xdb448b87c790ee 0x19241f2887b105a 0x21140c789f50c8e) (w 0x2f7c436418f90e6 0x21142fa85f710f6 0xe7441647fb90e6 0x131c43b439d8636))))) (q (q (q (q (w 0x20b45d5839f0942 0x21144998457121e 0x1fec409818f02de 0x5be43985f510f6) (w 0xf945c287c71059 0x5bc324853d0a82 0x17d443d818f108a 0x5be43985f710da)) (q (w 0x14ec5d5839d121d 0x17e4430816f086e 0x21cc42287fb1026 0x5be0c7845d031e) (w 0x18920c7c2c70bc9 0x21c17e439d867a 0x21b45dd85851026 0x18d432684ef0bee))) (q (q (w 0x2114388816f10ca 0xe7e3a685e285fb 0x15fc2c68bbb10d9 0x18d4277864d05fa) (w 0x2114388816f10ca 0xbf619e82e282df 0xc0a0b7c16f1789 0x5bc5df43e5821e)) (q (w 0x1c46043876e82df 0xfb23e3c0950195 0x7341c747fb8796 0xf9a434c361108b) (w 0x4bc2468073086e 0x5be0b7887290db 0x27c243dc24104c5 0x8fc1314917839a)))) (q (q (q (w 0x27d60788bac847f 0x21ca57fc12d1719 0x77c0a54b858bf6 0x2eae2e28b1e9713) (w 0x4a45dac0871205 0x2efe26984769777 0x1cca5e1c10305e9 0x2e140b74a6f94de)) (q (w 0x84407782f4970b 0x2f7e043814e978b 0x51a388c7110299 0xa4c10d4be183be) (w 0x2fee19e838e97c7 0x3c00480130df5 0x3fc37d4bfd9112 0x33c4e546fb81de))) (q (q (w 0xc045a7830506c6 0x300615785a497ff 0xfd2601c21105e1 0x86a602c413092e) (w 0x11645544c07806e 0x73c0e3877c9553 0x302e1ac86309813 0x303607080e90cc1)) (q (w 0x2fda06cc0f701b1 0xcac0b940f7898e 0x115c22e800e8657 0x303e193827c97ef) (w 0x6d23aec75d05c9 0xd244cf432b8656 0x1344383499f8c26 0x47457982068e0f)))))) (q (q (q (q (q (w 0x1adc35a865f0d36 0x9ac13a835c8d37 0x7a40f682fc86bb 0x1ef44f487e285fb) (w 0x7b40f5812b0262 0x30462fd87e293d3 0x522609c5f90fe1 0x9441c98063037e)) (q (w 0x1b3c47286ab0dae 0x1f8c16389b106da 0x7ac18f83170fb6 0x304260ac1e903da) (w 0x7b40f586d31362 0x11e43928976982f 0x1dfc12884530d5a 0x7ac04380830fb6))) (q (q (w 0x18c0a581bf03d2 0x1ab62778c15029a 0xb1c3bf80810fb5 0x1ab43f649778596) (w 0x30540a68977091e 0x1ab62fc87f101b6 0x1ab460cc5f51015 0x23a42fb87fc8d5b)) (q (w 0x305c1b987791837 0x30540a581d90f7a 0x191c403880b0c26 0x36c35687f50c92) (w 0x305636b838c8d5b 0xdb4369877911d1 0x1ff42fd87e31362 0x184c0f681eb0bee)))) (q (q (q (w 0x2b1260bc6471016 0x279c3f14c1d838e 0x13bc60e87bd0252 0x7ac30989e90fe2) (w 0x1aac12849e783da 0xc1403d86cf0fb6 0x4a409087e303ce 0x43c0f481ed03d6)) (q (w 0x2552128c04f00c6 0x79a4aaca1906d6 0x25543f1812300fa 0x1ef40e3804f03d6) (w 0x279c60c49e984a2 0x1f8a4f3cc170fea 0x2ce460bc7f10262 0x1fd427a81c713d2))) (q (q (w 0x201c32186491016 0x43c12887bd13ce 0x16343fe425192ee 0xf041db83eb0b8a) (w 0x18fc247848b0fda 0x25de1b684ef11ba 0x1dfc3ce82cb138d 0x5440df81d703a6)) (q (w 0x201c17e87df063a 0x25b44bb880b0c86 0x1b5c368870f0d96 0xc14369877911ca) (w 0x1f7a4bbc1ed03d6 0x201c0a882fd063a 0x25dc3fa864903b2 0x79c18286cb12da))))) (q (q (q (q (w 0x48409387e30fe2 0x7b40f581290256 0x10724bbc251021e 0x202c3fa84f5038e) (w 0xbf440386430c92 0xdac18386cb12da 0xc7c18b87db0fc6 0xb2c3bf441d83d6)) (q (w 0xe3c19d879d03ba 0xc1c47286d70726 0x30440df81eb06d6 0x1ef420e825102a2) (w 0x1f8a20ec10f12ee 0x7ac2fd8bd3141e 0x235c3ed49c783da 0x271a46bc2c7065e))) (q (q (w 0x192440587f5038e 0x1f7c4bb87bd0c86 0x235c1c949c7883a 0xc1c47286d7071e) (w 0x4943f181e706d6 0x43c0f58131025e 0x1f7c18e89770f7a 0xd0c3ce48d7883a)) (q (w 0x1b5c3bf838f03ba 0x28644aa88e50596 0x25560df81eb06d6 0x2f4c3fc8a590fb5) (w 0xc440f38219041e 0x25543f1812d0246 0x1fc40df88010fce 0x1f7c4bb87bd11ae)))) (q (q (q (w 0x6fc4e38807083a 0xbfc5628c1683cf 0x1e743bf83430596 0x191c0ef81e31016) (w 0x7ac0df81e70fea 0x25dc3de810f03da 0xc740a889c7100e 0x1ab4128841d0fbe)) (q (w 0xb1c56d41e781b6 0xbfe2cb826484a3 0x217a188c5c50ae9 0x200a20ec30d01fe) (w 0x21c13346ad8bf6 0x1ef616583928eff 0x15fc0f781eb0621 0x17dc40587fd17ba))) (q (q (w 0x7ac32485f50c22 0x200c35687e303da 0xc4418e88028623 0x1f9e10889c28623) (w 0x1f6c36786ab04a1 0x946485857f1266 0x7b40f589b11831 0x1ab43f182511003)) (q (w 0x1f9c3fc42519006 0x1ff424785810fda 0x200c2fc85f70fe2 0x1f9e2bf83110fea) (w 0x200c2fb85850ff9 0x15d23edc7e70fb6 0x171427787e79646 0x17dc2fc87fd0fe2))))))))) (q (q (q (q (q (q (q (q (w 0x1fd43ed81ef03d6 0x1ab43f1836d0622 0x94440186431016 0xdb4366863a83df) (w 0x1ab440087e284a3 0x184c1b68c1a8623 0x1b4c3bc85f51016 0x201c35687e30622)) (q (w 0xbf20f7c80303de 0xbf60f787df12da 0xc462fa89e51015 0x1b2a3edc8011005) (w 0x1f8a17ec7db05fa 0x16fa17ec2fd0d5a 0x1e72356c4270536 0xb8c073832f1782))) (q (q (w 0x1f7c0f481ed05ce 0x239418847db83de 0x17ec3f187db0d7a 0x7ac24787f50c92) (w 0x201c40181ef0fbe 0x13843ce431185fa 0xb8c197833b0c5e 0x202c4d886cb12da)) (q (w 0x7ac2fd85f50fc6 0x7bc3ef81e903da 0xbf440383110fda 0x1e7606d8a4e8623) (w 0x26c43edc92b0d95 0x1f7c0f481ed03d6 0x202c0f38c1103de 0xbf440383110c86)))) (q (q (q (w 0x7a6043814883cf 0x200a0f5c4370a95 0x1dac31141e783ce 0x79c60941ed8c26) (w 0xf742a141e79006 0x298452e41ef88ee 0xc460ef81e885fb 0x1bea1eec42717dd)) (q (w 0x10644e044278206 0x1f7e2cd8c048df7 0x2f0a3f1c3191789 0x161456747ed863a) (w 0x1fd62c08aec8fe3 0x2aaa3aac1c30ea9 0xc3fb47f98022 0x1ff632288668fef))) (q (q (w 0x16ca400c1cd13d9 0x71c5a345b38812 0x201e2c18b249007 0x148a405c2c31659) (w 0x2b5a290c52107fe 0x1d43fb45238b06 0xfac01a8b328fef 0x2094042879490bf)) (q (w 0x219e2a689dc810b 0x67a46bc4e112c5 0x1244e5492b8d5a 0xb8c1508323019e) (w 0x276c182825305ce 0xb5436986af13fe 0xb8a191c1e70456 0x27fc19182530502))))) (q (q (q (q (w 0xa0611582d50d5e 0xa8c152866d04a5 0xa8e291822b0b06 0x8402480cf0cbd) (w 0x23941738557060a 0x1a9c352896d0e5a 0x153417c816f05aa 0x79c115858303fa)) (q (w 0xa0400b82e68043 0xbe40b782d513fe 0x1ccc2ed8554802f 0x9541298017802e) (w 0x8ac2c186b70042 0x7f416a82a30a9a 0x860f385230b3a 0x94c291859d002d))) (q (q (w 0x1534115858304aa 0x12610182e6802f 0x1cfa140c1e7075d 0x2dd45e142a38de2) (w 0xa9618e8103150e 0x15d2191c4630a95 0x13f43e843af93b2 0x1bc64588b0c8cdb)) (q (w 0x43239fc41b0b7d 0x5ca4aac00b0006 0x5ce0dd81bd03a6 0x258e08a82dd0609) (w 0x52a4bbc0ff16cd 0x2f0a4e0c12501de 0x2272372c1030dca 0x1f624e3c4f509e2)))) (q (q (q (w 0x271e4e387cd09de 0x151a4e5c9d514fd 0x136c31841eb83d6 0x1d0e396874293ab) (w 0xb544eccb150719 0xa5c60749dd86da 0x25140cb81990566 0x11c08f42b3836e)) (q (w 0x123208fc3030602 0x12324f3c05b00be 0x18fa029c04f00a6 0x16b44ac49e994a6) (w 0x79c2ab8555081e 0x186427b863893db 0x13dc27c8958941f 0x1b841c64a5383ce))) (q (q (w 0x16ec3154a598ed6 0x79c52f4a618fde 0x22e0f3808a94bf 0x1742216c1e70859) (w 0x79c3b145d183ce 0x2aae0f38acc8ec7 0x2329c1e70ca5 0x79c32b400183ce)) (q (w 0x19860f386608caf 0x197a32cc1e70cb1 0x79c35b465f83ce 0x1ae60f386b88d6f) (w 0x197235ac1e70d69 0x79c134465d83ce 0x25660f3895884d3 0x2ffa09cc1e70271)))))) (q (q (q (q (q (w 0x79c3ae4acd83ce 0x2b3e0f38c0c8ebb 0x21420f3c1e70d35 0x2b5e2fd869b8bee) (w 0x2a6456dc58f1179 0x3b407c887495db 0x28540e389f0961b 0x22f258ac37309ea)) (q (w 0x2bb2591c6050b8a 0x2bb6131825d056a 0x5740d180430349 0x197c35b4b25959e) (w 0x124437586f4965b 0x3440d146eb889a 0x1a0c33f40d1819e 0x1ac20aec0eb02ba))) (q (q (w 0x10cc568859d089a 0xdcc31f81c7034e 0x113c051468389ea 0x11432c86790dea) (w 0x1a0c38984910916 0x10cc0ae81790a6e 0x23740d181a7054e 0x344471801f0b3a)) (q (w 0x18fc5688691038e 0xdcc27a863d0c36 0x113e2ce8ad2854f 0x5e437a84330349) (w 0x19842278537096e 0x18fc2ce81190cb2 0x34433f80eb15a2 0x7c1b984f5038e)))) (q (q (q (w 0x1baa219c7130922 0x5740bc8537085e 0x194c08c8043034a 0x7c2ce82a70866) (w 0x2b4434881c701a2 0x13d431e861b0c7e 0x1a1c592404386e6 0x14dc217844d07ea)) (q (w 0x1674021847101ce 0x18fc568863d0c36 0x13d40e3869101a2 0x1b7c3928b8506e6) (w 0xdcc0e3838f0dae 0x28540e389ef162a 0x1dfa021c37309ea 0x88c12e40d18b2e))) (q (q (w 0x57658e87788233 0x10e0e383730086 0x15342e285810fcd 0x696329866e82f3) (w 0x81e103865f0d39 0x8ce35a86a10465 0x1c72153c4ef0c7d 0x22940098009001e)) (q (w 0x10ce33083f4885f 0xb9a227c5ef0ae9 0x7cc4fe449183fa 0x7c10346798afa) (w 0x158a103c2e305ca 0x9d41ad4217842e 0xc34178426b84d6 0x13b427486f48d07))))) (q (q (q (q (w 0x12fc0738a228d0f 0x2a5234ec8e712da 0x2352350c0ff061e 0x1ac61b583031276) (w 0x18b2375c33b1761 0x40c17947138b46 0x53c06981508eff 0x27f611589da91bb)) (q (w 0x1092511c61311d1 0x16c44ac4b158b8a 0x2c962c88610963b 0xb8c1ba82850041) (w 0x23944b682d513fa 0x1cb42aa86a51306 0x160c2a681fd0d4e 0x29465288554850b))) (q (q (w 0x94a372c8ff0dc9 0x4040a84b39850a 0x23245dc87b4968f 0x1584603855e96cf) (w 0x52a138c5a304e2 0x16c5344b758242 0x3e407683a280b7 0x1582534c1dd0292)) (q (w 0x9ec13b88b1125a 0x4a448142778b46 0xcec19e8b6684f7 0xf522d1c5a3065e) (w 0x11242f3492d80ba 0x1226244830696cf 0xb60cd802d0331 0x2c525dcc9270719)))) (q (q (q (w 0x2b3c3ef4b158b02 0x188455382310b9e 0x276c31d893105ca 0x2394479896d11ce) (w 0xb541c686d70db2 0x173e19e861306da 0xbc417a80fb06bd 0x8ac0fe8b388fbf)) (q (w 0x20c1f64acf8b06 0xf1c33086ee9673 0x19861e08b38878f 0xb420d2c1a500d1) (w 0x3ec3da46ef8492 0x1854255861e978b 0x2ffe095848c97df 0x1222602caab04a5))) (q (q (w 0x1ae43a244898da6 0x301e2e489588e8b 0x1cd64f087351535 0x20f44fe85f71175) (w 0x278618f831d1046 0x303647282c71829 0xcbc18f89e11046 0x1c4c2fa88cd06da)) (q (w 0x1c4e2fd88551192 0x7f45c089850041 0x16a43f28347066e 0x208c41e82711162) (w 0xc7c2fb88bb063a 0x18442fd88550e26 0x168c3bf883c8e27 0x734370838f065e))))))) (q (q (q (q (q (q (w 0x2e4c31f87b50ef2 0x17142fd885506da 0x225c27785f71176 0x229432188cd0bf2) (w 0x22222d1c7130c92 0x22942fc8897091e 0x168e2d187130c92 0x20f41638acf1161)) (q (w 0xc7442a882304e2 0x23342d18317063e 0x1c4c2fb88bb0c86 0x168e163882284e3) (w 0x9c438985270c99 0x33c10346438bea 0xb544fe82e50606 0x279442e8a7f0462))) (q (q (w 0x27fc3698613067a 0x288c3b888e70ef2 0x9dc2d140cf86da 0x2f4a13bca7f071a) (w 0x20f41978343178a 0x22ec2fd8855019e 0x229432388cd0bee 0x1c4c13888c90c86)) (q (w 0x33c41e827710e2 0x1de43b886e111ce 0x22ec42a836d1446 0x184c43885f70bf6) (w 0x190c4528647119a 0x9c613888c90e26 0x2d0213bc22313c9 0x1d943b389830e5e)))) (q (q (q (w 0x23a22d1c54d0ebe 0x1dd453f85e1070e 0x260c39d88e70e8e 0x184c2e285a90e6e) (w 0x9c42cb8822870f 0x16b42d589588c87 0x1b84197838c8e27 0x20f439e88c91596)) (q (w 0xdb456787f1162a 0x18242fd88bb10aa 0x190c16382710bee 0x164445885f5119a) (w 0x7f4171464384e2 0x9c430686428f6b 0x183652c8a7e84e3 0x288c321c9730719))) (q (q (w 0x20f60998a249047 0x21560ff83ab0aad 0x2972438c2c70bcd 0x10432c48898c26) (w 0xdc41b386b6912f 0x22c653988e8914b 0x15d2015c02b02a1 0x171452e88bb8bd2)) (q (w 0x233625389589193 0x276a4c2c11d0cb1 0x5324f0c38d0496 0x43404a258202) (w 0x73c3624001823e 0x1a060748658823f 0x1ada138c2711189 0x29ce35d88c583f2))))) (q (q (q (q (w 0xe325a0c381036d 0xd0c549417d82fa 0x1acc38d84c2978b 0xfce1f984c28d67) (w 0x1882261c5b50c41 0xcec17445b58c2e 0x804174471b83fa 0xd042614c0f8672)) (q (w 0x92e1258a9a8987 0x25c2608c0730df9 0x16d24b8c0fb061e 0x89c4ac4c13866a) (w 0x78c3be4c158786 0xae435a4c1783b2 0x7dc19c82e88573 0xdde30d83769833))) (q (q (w 0x16da60dc5cd0c7d 0x12ac37a4c1d8826 0xb0415c4c1f8976 0x227c26d87b08573) (w 0xce41988c048583 0x213426d87a4980b 0xa7c0d282549843 0x2e1432c86b50572)) (q (w 0xd941b786b484ab 0xae61f883f2853f 0x2e14555825504a5 0xd962828af484ab) (w 0x2e60c1817f0171 0x1e6a1b7c5ed0c3d 0x103c2f343f383b2 0xba230fcad307ea)))) (q (q (q (w 0x9521a2c1f7068a 0x8ac2bc425585ae 0x2b4e09686fc85af 0x86a56fc11515bd) (w 0x9c413e4c238b76 0x198e138866284fb 0x27321acc27106b1 0x9c42ec49cd84e2)) (q (w 0xd3e138834e8bb3 0x3a004c2710011 0x9c4009400f84e2 0x1e613880788027) (w 0x23b2501c2711405 0x9c44be48ed84e2 0x2fde1388bf692fb 0xaca605c2711815))) (q (q (w 0x9c433c42b384e2 0x19e616d86f284e3 0x19e2379c1210df9 0x2438f46798c2e) (w 0x309e09b830a984b 0x16fa614c3690d6d 0x247c2a1862b08ba 0x4c38b4c2b8c8a)) (q (w 0x30be5fb8c2d8012 0x24618c0130df9 0x30ce22e845717ee 0x1c62462c65f1189) (w 0x30d60048013001e 0x4c612c00f1849 0x30e6087814a986f 0x30ee00480130805)))))) (q (q (q (q (q (w 0x9f261ec54d0aa9 0x82c2114c3f8706 0x2e7c177862d0c5e 0x2bc19581ba8847) (w 0x24401c432b824e 0x162e2c58564973f 0x30c6004800f1861 0xb8c103827f0719)) (q (w 0xcc419c86b69883 0x31161a187a09887 0xd3a623c1df1479 0x16b431686b7053a) (w 0xfcc3d74c498b4e 0x259c3d043f392f2 0xd6416680c092cf 0x2440cb819f035e))) (q (q (w 0x6be096895e832f 0x257e07680f90e39 0x1a0a4bccba10f05 0xdf413e46838422) (w 0x3b40a54c4b8702 0x8e40568060989b 0xace0af82b2989f 0x216224cc6150931)) (q (w 0x165439f4ad395a6 0x1cfe04383eb07ce 0x314619c820105c5 0x81e10383310d6d) (w 0x29e461dc00f1875 0x30b60078c2c98a7 0xaca62ac5c90bc9 0x2ddc5b942b38242)))) (q (q (q (w 0x136c1594b738296 0xaac12e42b383b2 0x143c61b4c57869e 0x17342f04c598a0a) (w 0xdf61be85d898b7 0x52a2ecc0fb188d 0x21d262ec12903b2 0x21ba099c1370266)) (q (w 0xe24ddc1df1376 0x315a62fc56307ba 0x1db45b74c5785da 0x153431885a70aaa) (w 0xe9c046868a8edb 0x191c48744bd897a 0x1db429f8aca8d17 0xbc434181f51166))) (q (q (w 0x21d40d7823d18ae 0x2f7c5d988bd01de 0x233c20e87dd0c0a 0x201427e837311ee) (w 0x1edc5dd87d5010e 0x180446841af8bb2 0x17ec45381af083b 0x26ec0a741af891e)) (q (w 0x210c47b87a303be 0x24545dd868b0f86 0x6bc41f8835010e 0x284a0d7c249091e) (w 0xc3441f476d841a 0x6be0d7830d862a 0x21d218ac90114fd 0x1e024ddc121024e))))) (q (q (q (q (w 0x11843c04c618992 0x29b44dd4c6388b6 0x1e02632cbb503b2 0x5ac5ab4c678a1e) (w 0x3fc195887482d7 0x2940c94b5781de 0x145e28b878098d3 0x2a0a635cb811179)) (q (w 0xb2c55a4a8386ae 0x28f40f1879518db 0x1f5442b836b18df 0x9740f1805a98e3) (w 0x2ad463682b50f2a 0x31c407780ff10ea 0x215c1a1836b0386 0x12fc63287d5010e))) (q (q (w 0x123c45385d90f6e 0x25ac3978c6a98e3 0x2ad431282b50eca 0x31bc07788750b52) (w 0x12fc1a1836b0386 0x7d410785d90f6e 0x31943ea885718e2 0xc2255ac48f114e)) (q (w 0x1b6447288e71442 0xdac0e183910dae 0x99c11182b50686 0x22cc108859504c6) (w 0x1edc04384bf156a 0x31943ea811b0bb2 0x288642b848f114e 0xcbc1a7823915d9)))) (q (q (q (w 0x163c43d4ab5900a 0x13f455a82f090f7 0x1cac471848a956b 0x169c39f85530782) (w 0x1fbc31584e7083e 0x2344322891f1856 0x119c251846f156a 0x17643db81c30a9e)) (q (w 0x21ec45e854d0faa 0xbd407780ff10ea 0x21c24788a718ca 0x1cfe0e18ab488df) (w 0x241c0d380a10115 0x1b6427384bd0d22 0xe4432087950dae 0x315c15a82af059a))) (q (q (w 0xd3c14e823904ba 0x36c0e18805065e 0x1cfc468864505e2 0x3bc07f887508de) (w 0x5bc233836b05ea 0x46c2ec87b7010e 0x123c4538c650faa 0x11be51088cf10ae)) (q (w 0x238c59983c10915 0xe4445e86d70b1e 0xcbc17944bd9532 0x78c3ca82cb097a) (w 0x1edc0e18087147a 0x1f5427e820f0bb2 0x2f7c02a80c88e7f 0xb2c3ca81e308c6)))))))) (q (q (q (q (q (q (q (w 0x217a02ac087056a 0x22f243dc58f07a6 0x21d402a887b1756 0x21c27e873f01de) (w 0x70c42b836b0236 0x153c3ea85d90f6e 0x11cc0454055841e 0x15345c085570b56)) (q (w 0x30ac2fe84a3117a 0x123c45384e709f6 0x2b6a27dc29d0a9e 0xf044f68b330a9a) (w 0x122c050815902ae 0x1cb427d81a70346 0x1b6434888e3120e 0xb2c14e83910dae))) (q (q (w 0x108c3ca832f069e 0x21c2338a3d03c6 0x1f542ec87b70386 0x229c2a7864518ca) (w 0x2862358805091e 0x24dc31684d70b7d 0x234432280a105da 0x7d4105820f00aa)) (q (w 0x119c235854f08de 0x233c1b5811b02de 0x31943ea88571442 0x300a02ac48f114e) (w 0x98c13382a9069e 0x8440abc5950143 0x288446780551166 0x15640281af010e)))) (q (q (q (w 0x55e108808702ad 0x240a176c1210e2d 0x1c02211c071024e 0x1c437e446f80e2) (w 0xefc1f744fb80f6 0x247e2ec864c8b7f 0xaa442f805f048d 0x165c068826305ea)) (q (w 0x16fa068c5f7010e 0x16fe59983f7086a 0x106c2a589b50a85 0x1fbc31583f707f6) (w 0x1c6421187d2926f 0x28863708750936b 0x282313c6270ac1 0x26d2050c21112f6))) (q (q (w 0x25ee45f87b311ee 0x155c39589830fe9 0x31b24bdc97b0a9a 0x1e6425f834306d6) (w 0x234c42d87bb0fb2 0x15041f783a512f6 0x243c2cb8bb503c6 0x25ee043814f037e)) (q (w 0x12fc1a1836d1389 0x213445587af0c26 0x53c0df897b1152 0x23dc3e8497b810e) (w 0x22dc44f87b1176a 0x99415a897b116a 0xf54005805f00ba 0x83c59985bf0782))))) (q (q (q (q (w 0x198c48f80d103ea 0x21c48785f50bee 0x123c23f846b0b2e 0x25ee1658a9c923f) (w 0xad42ab8a1b0bc9 0x260c132872d0e8e 0xf543fa805f0e6e 0x171459985bf0782)) (q (w 0x22840fa820f0a9a 0x1924068889f1156 0x21c2fb890f0142 0x123c48f85f50b2e) (w 0x1540d7847f08d6 0x34613f85e080ab 0xfa213fcbf70a89 0x30045a483f7077e))) (q (q (w 0x25ac1e9857d055e 0xa62157c0750482 0x15941f4c5610766 0x8442cb82f1123f) (w 0x1724117857492d7 0x27162d78b1c936b 0x1c7a50dc649121d 0x13640094ab58242)) (q (w 0xa241324adb8992 0x2bb62f489ec8513 0x77c51588dd0e3d 0x13f422489e8963b) (w 0x9943e183ed056a 0x2f7c02d812700ba 0x2d2604381df163a 0x2d243d188631525)))) (q (q (q (w 0x2054511877111ce 0x184c1b685f71072 0x24542cb868b1086 0x20fc415848f106a) (w 0x1560d7824900aa 0x2f520d7c2bd0725 0x247402a468b89b6 0x3bc43a40558492)) (q (w 0x2eae26c8c609693 0x3006281850d0f01 0x309228bc51f0a2d 0x30da601c4c915b6) (w 0x316a612c4c709ae 0x49c3794c2b857a 0xfbc21a83d48de7 0xee42b14c5787d6))) (q (q (w 0x21d262dc5950426 0x11743c04c6182be 0x1b844ff8c4098d7 0x3b4237814e9883) (w 0xc7c5c481df01f2 0xee411f8c5698df 0xc4c3ee812d0426 0x1eda638c0870b2a)) (q (w 0xc4606d80e70622 0x6340b1827f10e9 0x63606a81d901f2 0xbb213fc2130f11) (w 0x48438042ed824e 0x21ac3ec4789824e 0x31d65bf8a9a98e7 0x98c123c2a9048d)))))) (q (q (q (q (q (w 0x1b041ce42a984ce 0x179263bc4bf0dd6 0xf9a63cc449056a 0x12ac4ac44418882) (w 0x1a5c35b4c7b8976 0x2a9c47a8a4a8d2f 0x31fe281878098fb 0x2f52640c96d0dd5)) (q (w 0xf0c2194bd58a22 0x17a431e4433878a 0x320664086ca9907 0x321613288e504ed) (w 0x1e52643c4530bc9 0x2bde15a82cb15ee 0x117c0cb84cf00f1 0xad41658af70f2a))) (q (q (w 0x73c3de4079900a 0x133e335838c832f 0x2257bc0a90191 0x115c22e832f145a) (w 0x136c03c854513ba 0xc443db810f1376 0x76404380db01ce 0x32263a685e6945b)) (q (w 0x1e02645c2cb13b9 0x1e02646c4c709ae 0x29e42a38b55098e 0xd8c1b48b2c991f) (w 0x324653c88a6965b 0x1e0211fc58f047d 0x2da2649cb550a0a 0xd8c6144b698596)))) (q (q (q (w 0x229c0ec8c8e9853 0x32561b98b6e991f 0x324a54cc2cb1531 0x229c0ec8c8f1922) (w 0x9fe2ca827e991f 0x18aa577caef0ea1 0x17ec4284c938b72 0x326607387ba992f)) (q (w 0x5a64dc1bf16a9 0xb9c35e8c9d9306 0xa1616a81fd050a 0x327e369836d13f9) (w 0x175c221844513bd 0x11162c8884e8887 0x1ccc39586af1939 0x175e2a681fd0aaa))) (q (q (w 0x30ba4efc4630f0d 0x151c2a48b55098e 0x32762638c3a985f 0x1d8a650c5051859) (w 0x26345f94345868a 0x172c576498d8a0a 0xddc31f863d0b9a 0x157c611856495db)) (q (w 0x308e039887497e7 0x3fc07782af10e9 0xee4109858a855f 0x328e1e08b328b17) (w 0x1b3c355873b002d 0x10fc1f3401783fa 0x260c47988c8887f 0x61c046808a9193))))) (q (q (q (q (w 0x32961e5857c8117 0x275a653c4570f01 0x1d443d49d78766 0x21ee354825880eb) (w 0x9f2654c07d1845 0x5c4fe416182c2 0x160c61e401786da 0x32ae4b98a14987b)) (q (w 0x32b61b689b3071e 0x3272657c86b0fa9 0x174264ecb5514f2 0x174631e863906ce) (w 0x2f8a1bfc37f187d 0x2dba5f1c19f004a 0x178261fcc9f0ef2 0x136c49b4c9f8e92))) (q (q (w 0x29c65388b809963 0x29e40f585051875 0x1a2e26d81d50d16 0x32c06182ad05a1) (w 0x1c044c88c4c9967 0x264642d8a2b15fe 0x313618b8129029d 0x1af417382d904a9)) (q (w 0x1b244ed42558d4a 0x1b261b482251416 0xe3255cc3171571 0x58265ac7570db2) (w 0x58631885bb1896 0x32de2dc84e30c55 0xe1604d826f0709 0x30862fd8c210c5d)))) (q (q (q (w 0x21343e281d9185d 0x27a441787c4985f 0x152c61684490a0a 0x77c65b854703d6) (w 0x1e942c285c509b6 0xb1c31a884d0d36 0x213453c8c2e996f 0x28ac437814e985f)) (q (w 0x106c3f74cb983ba 0x32f60ef854a9977 0x1baa65dccbb0c55 0x1ecc64b8cbf85aa) (w 0xcec1b68bb89983 0x325e3d98c971982 0x310a46fc8df10e1 0x135c62c4cc1857a))) (q (q (w 0x764324854b0a92 0xb5c4a7818e9987 0x330c4158449129f 0x171c6034cc58bf6) (w 0x63c60a8a64980f 0xce41988c070e6a 0x10a2532c54d058e 0xecc271845f012a)) (q (w 0x31fc2a344e38b72 0x1e5426d832298ff 0x6fc0e181c50f6e 0x7dc1714323914e) (w 0xb861708c04998f 0xba2508c0f91421 0x2f044534c059772 0x32ae65589f09783))))))) (q (q (q (q (q (q (w 0x2f8c0418a1311c1 0x2772509c19f0292 0x20fc42b83211872 0x139c57d818e97c7) (w 0x1a9435788c90ea2 0xce419882e11556 0x63e2e28585058e 0xb92170c49f02e9)) (q (w 0x1b64479896d142a 0xb9224fc38d0dae 0x2bee16a836d1772 0x219a176c12905d9) (w 0xc642ec48678b06 0x2e860f18ba08bb3 0x2f7a5ddc3131775 0xe641404c39863e))) (q (q (w 0xe1e2c083868503 0x5aa0d2cb850349 0xc640ab416b8016 0x25ae50d896a82af) (w 0x3192195c00b0655 0x441594c658632 0x110e2ea84428567 0x1c4a4e2c59b1389)) (q (w 0xe6c21947138b36 0x301e2ce8c068867 0x175a39ac5830e69 0x160453845d78b06) (w 0x168e2c285a294e3 0x2d5a1cdc39b1829 0xe6430f4b5787fe 0x167e2cf89ec8733)))) (q (q (q (w 0x26fa30fc5851989 0x42417949ed86ae 0x2d7c3084c1586ae 0x134c3158477083e) (w 0xc6c4b54b5f8c92 0x1a761a4869c92d7 0xaca195c3ff0655 0x3ec5ab42b381da)) (q (w 0x5861ac816096af 0xbca1accad90731 0xd921ccc35701f6 0x18ac0f585470b72) (w 0x2b6639d82d686cb 0x542662c1c31539 0xd9c3894cc983ba 0x1de42f789fa9997))) (q (q (w 0x1f9e2e28b6f0fce 0x24da4fdc5fb1021 0x123c40d81d9193a 0xc7431a847f164a) (w 0x333622d8c3a993b 0x227a667c5fb1099 0x17d44554cd18b02 0x17ec2fa885a99a7)) (q (w 0x1eec19d89b699ab 0x230465882d50456 0x17d42a788291086 0x3354324847f0bee) (w 0xd941978c7299ab 0x192426d81df1796 0x2bd2639c5fb10b6 0xd945aa8a79098e))))) (q (q (q (q (w 0x1eec3aa87d903b2 0x216c45b82c718e6 0x19242fa88291086 0x164445b4c738bf6) (w 0x334c66a8c7299af 0x215412a4c73891e 0x7f43b888f30e5a 0x13f464a42558a9a)) (q (w 0xcec1b08c0499a7 0x18bc1d28bcc99ab 0x120c16b4bcd8aca 0x1cec2c285c5187e) (w 0x17dc45089fd0d9e 0x20d42fd884d06da 0x30d266cc48f1036 0x7645aa8a79131a))) (q (q (w 0x1af44728bd91592 0x1a6c0fe82d505ce 0x17dc2fd8649103e 0x30145078cca99b7) (w 0x16b419d842b04aa 0x1e94616822d044e 0x131c26b873514e2 0x24dc2e282c709b6)) (q (w 0x204442981fd0b06 0x153c31a8b8508fe 0x30b63248cdb0bf6 0x1f02629cb5518a5) (w 0xcec43589f11936 0x131c26b893f1876 0xb5400b893709b6 0x11fc66d8c2d06da)))) (q (q (q (w 0x1924308854f0c6a 0x13f466187c2927f 0x24dc61287e708ae 0x20e42c1836d0456) (w 0x184449f880f135e 0x153c324863508fe 0x24fe6398cd90bee 0x20e465882c7192d)) (q (w 0x17dc3248635103e 0x29e46508c2e985b 0x1f14617c1d916aa 0x16b4116825519a6) (w 0x17141638a710e6a 0x19240fe801710a6 0x131c49b4c9b8bf6 0x314e0ec8c529943))) (q (q (w 0x332e47886cd19a5 0x20441b68c530f82 0x153c65085fb1936 0x326e23f86350c92) (w 0x1f9c39e84851635 0xdb411585231637 0x326c407882b102a 0x17dc49f857f185a)) (q (w 0x17ec2a7848f08fe 0x2f2a49fcc7319b2 0xb1c64b8afb065e 0x325e2fd881f0d36) (w 0xb1c160833b15f5 0xb0631a884f126e 0x3086197833b1841 0x127a617c1a1185d)))))) (q (q (q (q (q (w 0x30bc3e2882f09fa 0x192431a82c71842 0xcbc5e64c218bf6 0x1c1417382e503ea) (w 0xb544fe86cb12da 0x11fc1608c2106da 0x17dc64b85fb08ce 0x2f2c3d042c18c92)) (q (w 0x314a5e6c32f0676 0x27c43e081bf131a 0xdb416a8bcd10d6 0x17ec24782c11022) (w 0x31cc66c8649127e 0x120c30f87c28583 0x20542c287e709fa 0x20ac41c836d0456))) (q (q (w 0x17dc2fd82c1101e 0x2b62160cc7319b2 0x30fc367861f8906 0x207441b89fd0b8a) (w 0x11142c8836d185a 0x17ec23f82c10afe 0xb066398cd9127e 0x111650c81c30e9d)) (q (w 0x160c1158b1b0fe1 0x2ca416b493f86da 0x1f9c2428483060e 0x17ec426822b06da) (w 0x17dc45085c50b0a 0x206c24785f51156 0xb1c6624ad9891e 0x1a6c61787a50f8a)))) (q (q (q (w 0x1a6e2fd864910b6 0x2f3c3ec882f0889 0x1eec57a822b058e 0x13f428a44459182) (w 0xe343e98ac90dae 0xdb461a82c7179e 0x2f3c33687e695eb 0x2bd4115893f0de2)) (q (w 0x123c34d844506da 0x18442bf85f70bf6 0x11fc49b84d71942 0x11163248b250bea) (w 0x1f04669897311a9 0x32744fd881f0f42 0x2b2c19784451052 0x17dc32485f5164a))) (q (q (w 0xe6618e8ad90732 0x120c36b898305ad 0xb061cc82c085af 0x295461c812712bd) (w 0xdb4665439983a6 0x9de13b8264888b 0x2bec35e82b51909 0xe643d7833b0dd6)) (q (w 0x333c16a84450f9e 0x246c4508597010e 0x92448a831f0bee 0x286c30e848f0582) (w 0x1521ccc2c1063e 0x228c45080a119a2 0xb7c50d8597010e 0xe64050c5f70636))))) (q (q (q (q (w 0x319a160c48f0582 0x26c0cd431b8a0a 0x15f421d85a48137 0x9040308c4f07da) (w 0x2bfc5a4439987a6 0x4a40ec8c5d004e 0xabc45e45a5861e 0x2f6c6308198855f)) (q (w 0x3ec26d8357004a 0xaac53a402583b2 0xa341688ba104ea 0x29406481930186) (w 0x118c07780ff10ea 0xa360ec80831346 0x58c04b8ba70011 0x67c0cc89bb0362))) (q (q (w 0x3ec26d8357004a 0x1754554402583b2 0xe0c0b941b18a3e 0xb462c2825282e7) (w 0x16041c1c5fd1179 0x147e40281571166 0x18c22e9c7450ba5 0x19b62e28a710b4e)) (q (w 0x19b434dc6051179 0xcbc19d87b709b6 0x209441f81fd058e 0x156400e80688cdb) (w 0x16b41438871016e 0x1a7c35182690ce2 0x278c12c8047046a 0x1aac398874d0fea)))) (q (q (q (w 0xdc435e86c31306 0x127c4ce82e906ce 0x19b42c381fd058e 0x215c412883f1186) (w 0x26410d8566816f 0x16e41d98429012e 0x8d626d853b0636 0xd84134c163036d)) (q (w 0x117422b89e90f02 0x161411a85450892 0x181426d88bd0b8a 0x8d60ec88d1104a) (w 0x23244b680470689 0xa1e2c286d70db2 0xca40d980a516f1 0x18c4135829704fa))) (q (q (w 0x143c2dc83b30852 0x201429c853b0636 0x131c26b8b4a8367 0x20c0d98ba10376) (w 0xa1c1ca81c90f2a 0xd841b88605117a 0x8d43db833b093e 0x76464780b71166)) (q (w 0x43c45388731186 0x209416388d1107e 0x7ec17340b790ae 0x15cc2bc85ef1556) (w 0x1de43b989ff0e72 0x22f42e28585192a 0x127c19883390c0a 0x2dc3ea83730226)))))))))) (q (q (q (q (w 0x21cc461847f10ae 0xb1c41f8485090e 0xb04412848f11a2 0x1cc586814a816f) (w 0xcec48181d90f6e 0x46c57d83210faa 0x20fc16380b705f2 0x2344412848f114e)) (q (w 0x167a05bc10f0582 0x44e2c38855118a 0xf4c3c0816b10e9 0x1e9c2be89d70796) (w 0x88c08988b30b12 0x17a430c861b0602 0x23cc3968931142a 0x1b5c36c88bd11ca))) (q (q (w 0x170c2e585cd0b8a 0x4740e48b1f0726 0x1edc3ca836d022a 0x764012828d10ae) (w 0x229c43988c30b4a 0x2dc242810f091e 0xb0441282c711a2 0x70c5918b1e84d7)) (q (w 0x215c143c9710f6e 0x9ac3ea83730236 0x209424280b7058e 0x122a05bc2c111a2) (w 0xb141e0838b0e16 0x78c01b879507ce 0x295c53682f5065e 0xc3c412807d01fe)))) (q (q (w 0x5e4116825484d7 0xce430288bd16de 0x161c16388c3093e 0x267226bc83f104a) (w 0x2a419d87950392 0x136c64681bb0f6e 0x1954245459f8a72 0x283c2f6839b05ce)) (q (w 0x16b42d5825514ba 0x171439a8a71045a 0x135c1b38605117a 0x234405b88c308ce) (w 0x20fc0fe8587058e 0xb0442b82c1104a 0x4ab 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,4685936921012873895977),(16,886396201694690895436865437737),(18,9335169517711827132573),(19,101165808402565),(21,887310292400373893),(22,8117414157133615939717),(23,564567155771003225575670390932),(33,572010483016966175),(36,11363649242107861958661),(41,122060220211335),(42,6235476935654773530676),(45,101166278246535),(58,8523422699328428482695),(60,344406964819982469307293031520442522837041),(66,136348636086288),(69,3166850113202627106908418604445470220431294481),(77,4462635249165255850931743800557700),(80,76473745384418450386640981),(91,76776124354682821485453332),(92,673467491848248150193405566990),(103,4686036001304925888565),(104,13577299093589848334373),(108,959366236768223379),(121,968373436358566035),(123,1139534415481462938),(137,32519593507598473157693331091469727328481048674310),(140,6789194545579271716903),(143,1441205211233591313),(153,1116993323573371012),(154,9150553446643297149060),(156,3099395315889445421062),(157,963870386419851397),(171,1139536611954204834),(174,210560637960224),(176,626466878998967003451604852893),(178,999920078253432979),(181,68010157747890537482051728),(183,1491011),(184,14295867540),(185,5172564160201938812958670295548046),(188,4685936921015491215398),(189,314474552636983693281715281949),(190,11806195456741503901717),(196,837758051981418645),(198,74961702850826717118029973),(199,20554820074739479129809042629821436383824267329540),(201,66800826099900788803485832),(203,175928370511889),(210,81073589989720068),(215,175926021578784),(216,9408879922918536241297),(217,12907272239039015471478018791143184507144002260745924597915784),(243,28317776298909169624835092882556359134184931999748),(244,92919471194260),(245,1153045214430617760),(246,1945624866401779772),(247,9445782428162425848021),(258,10773132750418941878276),(259,4505169775593531819311807749270850505491496966),(260,10773348927599370608644),(267,8707908163811694452869),(269,810742502202318980),(270,1026915284316102788),(271,1026919682362613892),(272,1026919682631049348),(281,262460819745340580137078677510),(282,192333435606424023448564921529383511822804897132953648),(287,8523224525001905701000),(289,819750800968704134),(290,1035927981531660455),(291,1035927981732978822),(293,886398317425758372751909134373),(296,1400689311288770615),(298,42208120761509995591139535296261439508),(308,67103463518288104782012566),(309,22655784495609168967417045541932524152419204202518),(312,71939646596761015184359593),(315,6288121436927327965241201230536757),(317,1013411083510341768),(318,102266259734690),(319,15369314437),(320,3689691126247949647876),(322,38387195256937462955843604),(323,5132063703298392706607806025170975),(324,574473093789347041394067308676),(326,614086268241379986082943385745),(332,138554371571901),(335,1783483730783207455),(337,2990417),(338,1121524414615560360),(339,14093884489946423287870),(340,574473698252265855907775185030),(343,42208019478225879401343743599802753126),(344,67102172214685994126139542),(345,9335065933269653758099),(348,12839492374438441771036),(352,1139547600761561108),(360,10920936388788704559140),(363,794790754518640229113389309993),(368,1004404982089474194),(374,87421308928054),(382,1616862093402497118),(383,9187307307807158878344),(390,101717107875892),(392,74961702612130984232394773),(394,1661896990164557884),(397,1117016417612955807),(401,9445872512790899728415),(405,8191286701821508419719),(406,114362497957957),(418,51177427936563469212387985891740778502),(423,1139514621721690274),(428,1010270297069634516180458315824),(430,138551150149807),(434,5192925808547792314552072535269502),(439,1711436585126035507),(443,1720444882952609823),(446,860288146021327007),(447,1148522919883980959),(449,17114792038),(450,628935202221249512693071716484),(451,1616862093603823717),(459,2287666511357552099350),(460,628943666177667785952968376455),(461,17614360255194815450199064448174727207),(462,1711436585126035509),(463,1914090322020401200),(464,887298196832829572),(465,896305396087570564),(470,1459212463857246212),(471,886458763938104537795170590758),(478,1044961021926867077),(479,1026937276964839556),(483,25994783133581884581265412),(490,1035945575865442438),(494,16913375373),(496,37781219506949421613187094),(498,1396198901773951026),(500,9298203974170467344548),(505,88517128732700),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,986377388634980484),(513,756685010740740136),(522,126034501605920164077404172),(526,16644497534),(529,1013411082570817671),(530,38388006954236044078727216),(531,99515802632276),(534,21104029996760417319555382555177254953),(535,1008926177124515936),(537,262474421489161483201370275844),(540,1153061706366836926),(543,1076474674043977864),(544,936862535101046920),(545,72241841050081336164081814),(546,4685936913316292501535),(551,13208364209916566986790),(567,9371707178055021658238),(580,130869725246509817381969958),(584,11363649242107862130708),(588,126035128804232467466305562),(591,38386863039906499495591956),(606,1520406205760878500513821623159776404137777055932696756246),(609,1711436586065633325),(615,3984965138267136032816),(623,117111746961556),(625,1139536613564719249),(629,122408425186410819356295234),(637,1135000024628928636),(649,9408956492909435797708),(650,1860056471401062422),(651,1148554259388268703),(653,968387732626989206),(655,9408979024649185992809),(656,1144037465621446814),(657,13208364209366676987945),(684,107598382910851808959569961),(699,31133566412661804285370376),(709,127008962322565),(719,23478191431492739253309486393306949159722200408084),(721,14056914439506230026281),(722,1117016414928412831),(729,37783433336941040001228877),(730,1711436585125773371),(731,13429788191944442740780),(735,8560316187478397616260),(736,138554371571884),(743,314474552710761668426156384304),(744,7748194942240954539450896461873196),(745,311994441502579288907440308268),(747,3984960646211910934569),(748,123707206213789),(761,1878068121400131634),(774,4612235513111425548336),(783,1052282282689999326292407148585),(787,9482765992151152566436),(801,210560637960240),(809,1751936540138848260),(811,1769950938648330244),(812,1787965337157812228),(813,14020088513049064480837),(814,1751958533056086060),(815,1823994134176776196),(816,127557308653639),(817,9298280535363058737288),(818,15385147558008749203476),(819,12655038443398636167190),(820,3514653),(821,1445714860993806384),(825,3350793),(826,3318029),(827,9998612718994336612418),(828,15237573608719084118071),(829,3318031),(830,3481873),(832,119989023840511190087385094),(833,1031427681043259561),(834,3318043),(835,119687567288493311217205314),(836,2629917),(837,77380587521239850021003304),(838,1134989028035821620),(839,3547421),(840,3383583),(841,232751467765222564116929134614),(842,3547423),(843,1301598570319036460),(845,16644497510),(846,1878069769794920477),(848,125906363785349),(852,3449129),(853,3481897),(854,15906668685),(855,3547433),(856,2213857014314522877974),(857,2515281263158786803703400460992540),(858,1783483730447679532),(859,1819512527466643500),(860,1842030525603495980),(861,14942340130748496445506),(863,9371909852130196578344),(864,3121461),(866,1441185968370745361),(867,115154169283443240294711316),(868,454893802491338793),(870,3137847),(873,3547447),(874,1026900988382969956),(880,3547457),(881,3252549),(882,1026937825378345128),(883,3252551),(884,940942028867007175288410570820),(885,1387155418031472669),(886,3318087),(887,97318457409577),(888,1026940575633997924),(889,1134994527406293116),(890,14610298737421724516418),(891,3318105),(892,3318109),(893,14295900365),(894,1134987379439861884),(896,1143994578694602878),(898,3416405),(899,15101239501),(900,3514709),(902,3449175),(903,3514711),(904,1026921882258161812),(905,32946955232168386186657838),(906,963850593599782998),(907,819735405523927094),(908,1035908187637710950),(909,11363649242107258052628),(910,1008886589873487968),(911,810728206269186100),(914,3514721),(915,657604719426961424),(918,3416421),(919,3449189),(920,3481957),(924,3449191),(925,3481959),(927,1520406206948828112209305474929193243169322325358443741206),(929,1032535084037082625523725967380),(933,33249445004553216239992870),(934,3481969),(935,1400653572999610400),(937,1148557009912398008),(938,3209981195945246973981),(939,126034354072493372836585513),(940,139103322153108),(941,138548934582325),(942,51177427936563469212387987540404125700),(944,716158662482231443),(945,51177427936563469212387987541813526534),(948,15790975927630359339028),(950,1139538264442904745),(951,8412544059460069523593),(955,14130629346660748673046),(959,117110606332085),(960,136354073264332),(964,1144001726661034110),(965,8560113498003617153156),(974,120960573808661),(975,11843372695856515293204),(979,127558718234757),(980,4612068853535994019869),(986,11363649245956354228265),(990,175926021455889),(991,711649014467035166),(995,62871706577752443885592712),(996,83021986971678),(1005,1400648624526098452),(1006,136351724003460),(1007,9297996783847522795684),(1009,125906229469331),(1010,563005482785480745),(1011,38387232159454250710523942),(1012,1396163716932059167),(1013,4686035992508094652447),(1014,136903493329060),(1015,1153060608130384076),(1016,13208440770560342286377),(1018,1612358492500041798),(1019,8523422683936004055175),(1020,959367887847751827),(1021,1044962121103302792),(1022,1148557008503054549),(1024,563017030140674077),(1025,572017632325533727),(1027,314470019239010186554421731369),(1028,14295400517),(1029,68725651120160),(1030,959359089606967336),(1034,1035926878865449012),(1041,4686036001304657494064),(1047,139650191056927),(1054,959367336615452819),(1058,1441205211233746973),(1059,1396163716932083743),(1070,208915598884909),(1071,8560316187477793742984),(1073,98966516506685),(1075,13134545706772720951337),(1076,1441256890629062685),(1077,3210003715043230998548),(1078,968387732627292295),(1079,824257697989820468),(1080,1657384043480219689),(1082,136349240836228),(1084,1441182120885346333),(1085,15532626910815719817224),(1086,11400574283493642354724),(1092,1720444885033345118),(1099,14647034586384019038212),(1106,1819524075560099884),(1112,945894393560854487196821405758),(1117,13208422760010325221414),(1124,15237582619218283315238),(1126,20771337609745775615891122542405337132),(1130,1441184869798633501),(1131,1153060607123431581),(1132,1720444885033271358),(1133,14093884498192558907423),(1134,101165808377992),(1135,1607844447579144233),(1136,108313439240333),(1137,3383639),(1138,3383607),(1139,3416445),(1140,1720444884832018494),(1141,4462669916623847844076646281920645),(1142,8043748802220791185540),(1143,8302039248048467902494),(1144,11437373172956055117855),(1145,3383679),(1146,3137917),(1147,4686035992510107738141),(1148,954846142989500446),(1149,123709488226454),(1150,14295400581),(1151,14295670917),(1152,3121521),(1153,1013411081899655304),(1154,13208364209916567396422),(1155,3416349),(1156,14765695157),(1157,140754200363189),(1158,1153049062721101908),(1159,140754199969961),(1160,17181909161),(1161,9187491957590903980084),(1162,810716109090488360),(1163,29318738792165015527071764),(1164,3121473),(1165,8264970076630870130728),(1166,12415565864),(1167,1135034664815665316),(1168,1720444882952609847),(1169,1153022671890858024),(1170,2892097),(1171,2629941),(1172,14130642861308592652320),(1173,71637267518359673010102420),(1174,1035945575865442455),(1175,14899929223),(1176,1720444884831944759),(1177,140754199945385),(1178,14294949909),(1180,4686036001307274739750),(1181,2629943),(1182,18740564052032768300023828),(1183,4685936921015021396009),(1184,81919253839900),(1185,120960574922900),(1186,8191070527389791600782),(1187,1139531116677685405),(1188,16711139414),(1189,756686656652083240),(1190,1724939137671037008),(1191,33249297426084380673499177),(1192,819737051435286580),(1193,136349441753140),(1194,954862087519248519),(1195,1143996227424780340),(1196,262470492037476332793191841836),(1197,959370087072440467),(1198,968383332164452484),(1200,2213848007116409045024),(1201,1396163716931960851),(1202,139102516387988),(1203,756693250768879644),(1204,127557107761288),(1205,1121522216397611177),(1206,3416373),(1207,12416524342),(1208,139100503318685),(1209,3137857),(1210,210560637861920),(1211,828761847977091205),(1212,68010268698575905854128144),(1213,38387195193889815542358033),(1214,125909182636167),(1215,1013396237888684168),(1216,1013428126947205270),(1217,3383655),(1218,119989097627488584571437060),(1219,1720444882952871998),(1220,1153061707440586911),(1221,123157718237224),(1222,9445872500154771439775),(1223,6789158511834114195496),(1224,9371774739747355738166),(1225,703187724824897537175839735820),(1226,936835043887792261),(1227,2287666511357753475104),(1228,37782769240641937905057845),(1229,1391681012522254396),(1230,3726512548006781517844),(1231,14020097521897922011165),(1232,1445688469291941908),(1233,87421241950353),(1234,175925887311904),(1235,106389051217826614903808017),(1236,38388007008281438160666684),(1237,3121463),(1238,1121512867863625780),(1239,136901613240372),(1240,1396185707164614694),(1241,4685743240939793858592),(1242,13208337187768711438383),(1243,3726512548007385571366),(1244,175925887238161),(1245,136350113390724),(1246,11843278096073809510408),(1247,846777897163399315),(1248,968375087102427283),(1249,127558718496932),(1250,37782953658532082238308398),(1251,1144031963700273247),(1252,38387896201690914952200230),(1253,940942028867007175288410308644),(1254,1135034664815788228),(1255,76171071437359852419358856),(1256,1724948484660625468),(1257,1387141674270367780),(1258,1139540463197847709),(1259,139103792046285),(1260,2287666511357552230422),(1261,1396149973036736550),(1262,4685743240939995267094),(1263,1013424827337719824),(1264,792375319181330021054232731685),(1266,1396185707164639270),(1267,122060220457095),(1268,38387453524886736060530736),(1269,1387177408264028180),(1270,1139511872942481555),(1271,2287666510258040504352),(1272,2287666510258040471572),(1273,4612235516959716245536),(1274,15369674899),(1275,1711436586065240109),(1276,572025876649533493),(1277,136900472389672),(1278,11437445230550093045801),(1279,3547445),(1280,940942028867007175288410374204),(1281,7859141737249185743005),(1282,1445724207111176252),(1283,13614134027244725207072),(1284,1148538865956675741),(1285,1333121018595975206),(1286,101167217877140),(1287,1720444884026613847),(1288,8117414157133615865989),(1289,2821360087704240455559584236036735032985043092),(1290,1720444882952634419),(1291,15237582613717973393446),(1292,1396163716931960863),(1293,1139547610023395497),(1294,4686035995257209282592),(1295,1711436586065690677),(1296,3023169),(1297,1720444885033345086),(1298,959367885767114885),(1299,1387176309222187028),(1300,4686036001307274641446),(1301,101165808459909),(1302,344406965955950914699046190307412751589397),(1303,1134986279256465449),(1304,1135044007711178792),(1305,140754200363177),(1306,101165137297441),(1307,1396146124611698719),(1308,1720444884831887391),(1309,1711436586065633372),(1310,101166412464276),(1311,136900540366996),(1312,1441185969645813777),(1313,1441184868859117585),(1314,38388006945228844958466096),(1315,38387896264764402096791593),(1316,1720444885033271351),(1317,14093884498192760496183),(1318,2287643989510319243286),(1319,120960574455877),(1320,267426484283635801780595769380),(1321,2576128491667288936085707345477676),(1323,103366442524805),(1324,209461126332464),(1325,6715326481396765745206),(1326,1720444884832018526),(1327,2150128559605231334346751075393563),(1328,1153060607593382061),(1329,828761847171096613),(1330,1182081070102621328858458674402818668460679209),(1331,33249445004553216240173104),(1332,60150036978055297937506438),(1333,126035128849273411945013284),(1334,101167217770629),(1335,13171443669380897210376),(1336,4058770141607484588068),(1337,17614319690372888063741565640026431525),(1339,1153045214430601376),(1340,1153060607928934560),(1341,1153045213624926303),(1342,9445746396066401747101),(1343,1711436586065633340),(1344,9372081014208897974367),(1345,1139511872942538909),(1346,1035944471051493460),(1347,14295793845),(1348,37783433354957087375491120),(1349,1067447680156934276),(1350,1013430327111630998),(1351,38388006945228844220153904),(1352,1143993478645424169),(1353,14020088513048594579485),(1354,1031425481885515909),(1355,1445725306757038142),(1356,38387195225416114324635665),(1357,13208364209916567396390),(1358,38387195193889816616108063),(1359,13577375654783514107952),(1360,1724912746170286112),(1361,11806488197315359408159),(1362,66497856797758229383905413),(1363,1711437685778513980),(1366,1035907085977919529),(1367,117107921592453),(1368,117110337699973),(1369,673463562728653939856134774792),(1370,6641544021898312056884),(1371,38388006850629059836379167),(1372,1121496923267915924),(1373,1720444885033402430),(1374,1720444885033213983),(1375,1135007172124975158),(1376,1135033560404377661),(1377,139103322153141),(1378,4686035992507624718367),(1379,9297978755151536250903),(1380,8486322015906839584791),(1381,9445872501801958703285),(1382,421967749342159458715783104809592705564676),(1383,38387195256937462955900969),(1384,1720444883154198590),(1385,9297839136966555172918),(1386,13577299091390624038989),(1387,16710942774),(1388,1121519463792566357),(1389,1013431426018943123),(1390,968361341596369043),(1391,1396163717401862163),(1392,136354743525417),(1393,108202698242201285109932073),(1394,108202698242202934377373737),(1395,14093884489946423025695),(1396,936862535100989575),(1397,16980287693),(1398,4259926916113489062430877611627308053745139743),(1399,202863922249760),(1400,1396183508611162150),(1401,11437229051169969717255),(1402,2854808482578446477381860072269849073977581609),(1403,62871780364728738858016904),(1404,122060220391559),(1405,4685743240939995267092),(1406,13134644787616139747396),(1407,101167351988359),(1408,1711437685778587708),(1409,1711436584052031547),(1410,13134568226422474448964),(1411,389327891109150983242244042177918649106438),(1412,140754468700269),(1413,108312969494662),(1414,136349979156614),(1415,118207567093831),(1416,1720444884026376251),(1417,14130701413602044952646),(1418,4686036001307274756144),(1419,981902380337037398),(1420,31434358922440823179313160),(1422,68008866565876269909590068),(1423,4685968442362444513312),(1424,1139547059999326365),(1426,140754200338616),(1427,1860056473280430142),(1428,2941239),(1429,1711436585126035547),(1430,262463237929061735117369688068),(1431,209460992016416),(1432,127008492937366),(1433,8560316187477793636484),(1434,127557309087877),(1435,70126110207823587592159364),(1436,127557309087889),(1437,31132127499066211769253910),(1438,2029358041783033126934),(1439,1616826354777767958),(1440,67102135285160803283714198),(1441,1720444885033402462),(1442,4685968442361504858143),(1443,959367886438203525),(1446,1468220762757849127),(1447,1396172513025081391),(1448,11437445226701466550279),(1449,1153045214564835488),(1450,1153045213557817503),(1451,74961592102820375279427733),(1452,1724947384947744828),(1453,101165808386193),(1454,756692158707171368),(1455,1139547610023633080),(1456,1720497661725851703),(1457,1914090321751965744),(1458,38388006895683748747452445),(1459,1657439569086054448),(1460,1657384043480358929),(1461,828750303037816967),(1462,101165741252743),(1463,1720444883556876350),(1464,1720444883556900895),(1465,55617266180320333894156328),(1466,828750303037915283),(1467,101165808386183),(1469,8412544059460069523588),(1470,15369732309),(1471,1616862093402554430),(1472,1603340847884836900),(1473,14765695109),(1474,67),(1475,68726255165481),(1476,1013411081765437588),(1477,1013427027905642644),(1478,101165808402567),(1479,9445746397716004937877),(1480,1441205210763886623),(1481,16980287645),(1482,1153045214564941983),(1483,38388007008278688777617437),(1484,9445746397715132317841),(1485,139102516387973),(1486,120960574529669),(1487,59243416400319521383055493),(1488,123709958094993),(1489,1013431976714281105),(1490,2924853),(1492,9150404814658904178836),(1493,1117016417478754461),(1494,15369674900),(1495,67103094659984316997820566),(1496,11363577188362316300317),(1497,101166412382356),(1498,1013411082570817686),(1499,1044962120297414791),(1500,169878707732528),(1501,123707340431519),(1502,139103322153093),(1503,139103322153156),(1504,9445872512797074759776),(1505,117110337872036),(1506,1711436586065502237),(1507,1153045214564941981),(1508,87970997764229),(1509,1139547610023428253),(1511,140752589545631),(1512,33249445004552116728627268),(1513,136901815607444),(1514,9445881507354093281437),(1515,1396185707164614678),(1516,1396185707164639254),(1517,87970997764231),(1518,1616862088905768998),(1519,101166412464278),(1520,8301863581822464721032),(1521,5030488246287774852883373634322480),(1522,129757943210197),(1523,1387141674270367764),(1524,14765695133),(1525,15385134050509878386741),(1526,1013431976714674336),(1527,1711436585126027349),(1528,117110136447136),(1529,76473118411307575420452996),(1530,8302025739450421870751),(1531,123709689569415),(1532,127557309087913),(1533,1441220604396478496),(1534,981901280825409620),(1535,122060220711071),(1536,1148554259522642124),(1537,68010231742057156204273716),(1538,2287666510257906286612),(1539,33551491928950896100589612),(1540,86871083065377),(1541,9335115471767049879709),(1542,170978219360297),(1543,1387164214124453908),(1544,1134987379641188476),(1545,208915598770235),(1546,1139527816062607517),(1547,123705862897680),(1548,1387137825308483604),(1549,1720444882952634415),(1550,13429788191944442880044),(1551,119688268305299409180672066),(1553,136349240860804),(1554,9335065932723052249140),(1555,7010591510957521100935),(1556,1819512527802261548),(1557,1657394489109315631),(1560,1135026966690889852),(1561,1135030815786934396),(1562,1035947774888738918),(1563,981897982156111924),(1564,136900540366998),(1565,981897982156013608),(1566,13134568225872583925796),(1567,38387195225416113989263401),(1568,71946493676245762537683182017566621702),(1569,1819512527668027438),(1570,756690507694317608),(1571,1013411082570801300),(1572,8194727381646625507598486161104954),(1573,860288145685758111),(1574,1121496923267915912),(1576,1387164214124494893),(1578,13577272069241694453807),(1579,8560325195776425787526),(1580,8302039248048468779060),(1581,129757741392005),(1582,1013411083510341780),(1583,623991905946860888497117528197),(1585,1117016417277452433),(1586,1117016414794096799),(1588,547232367410432300073654222983),(1589,1117016417277452494),(1590,37782658519625305644335121),(1591,76775977037480495378776190),(1592,9150616502534631923863),(1594,314473646274736963223181312038),(1595,4612172453919945277469),(1596,1657439573716615272),(1597,2535563671855448907461402672087084),(1598,38388006895682650913603639),(1599,633902378285713624794440237216),(1600,1400666216913584157),(1601,1720444883288440894),(1603,13577299091390355341329),(1604,1914089222240337968),(1605,4685743240939995054097),(1606,1139547060267884750),(1607,1153060609472061536),(1608,9445872512798215635040),(1609,1153060608197492941),(1610,1720444883556876319),(1612,9371648620261259255829),(1615,1873557925374263344),(1617,8560316187473632854087),(1618,1071984270166843558),(1619,1117016417277452492),(1620,16644194441),(1621,794795892084254042984733212692),(1622,4685896366076239069216),(1623,74959230379080457671581716),(1624,77380624540861776784965789),(1625,62870489056614781230874760),(1626,257522056057340816755981156393),(1627,348491185613294707409045518494775957069852),(1628,55617340021338174053744692),(1629,1153060608130384081),(1630,1153045214430625949),(1631,1387155418165714973),(1632,1819512527668027441),(1633,76473745582598280105418804),(1635,11363464594523139973161),(1636,828748653032251528),(1638,68010121075103512023670824),(1639,136904230830134),(1641,1720444883556818975),(1642,7046894953327994576916),(1643,1144051210187161700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753174,get4 s2753174 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753174 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5428a86bd05cd 0x7f446880b704aa 0x9561608825107e 0x136c2cf8cd50f6d) (w 0x135e41281fd058e 0x171453285ab14e1 0x21cc4618605117a 0x7f42c382c711a2)) (q (w 0x1b0a2cfc825107e 0x3014174863716c6 0x135c2a284490b3e 0x7f42c382c70252) (w 0x13dc2738825107e 0x234427e87d503b2 0xb543ed8bd889af 0x1f5464784d710ae))) (q (q (w 0x20fc0fe825509fa 0x234424788a7104a 0x44a12ac0b70582 0x5540ac80450bd2) (w 0x69c2458a3906ee 0x238c479872d0346 0x173436b86d90d22 0xdcc58f83930b96)) (q (w 0x1edc3ea81c309fa 0x230c23389710b4a 0x2dc24788a710e6 0xb0441282c711a2) (w 0x118c196404584aa 0x6043ca84750106 0x7143ca41558392 0x136c07d802e8303)))) (q (q (q (w 0xcbc0df81550f6e 0x122c1c683930782 0x145433386d70e06 0x2dc24788a708ce) (w 0x9542a78825058e 0x2344022885706da 0x114420a402f8582 0x294c38983a7011a)) (q (w 0x2c641c982250db2 0x5243ca80630392 0xb1c43988c3051a 0x13e41b688250b0e) (w 0x13f43ea81d909ee 0x2363db8333067e 0x1f41f3803705ed 0x1b6c0fa887a865b))) (q (q (w 0x234031838d05ee 0xf2c19689bb0292 0x18a429e8c8d16ae 0xdb42c382c70946) (w 0x11442b893f117a 0x323c0ec84e7104a 0xbc27e87d5004a 0x95424788a711a2)) (q (w 0xb6c389408d8582 0xc1c1818871044a 0x1b5c36e88e50e9a 0x1e5422481c90726) (w 0x1edc0468ba10a8a 0x13dc3ea81d9004a 0xbc27384fd09f2 0x954022885706da))))) (q (q (q (q (w 0x123c45388730b0e 0x209416388d1016e 0x1a240c2402f8582 0x2a43ca81c9072a) (w 0x32340db81bb02a6 0xd12022c4a30a72 0x1b64464896d045a 0x2e82046c5850dae)) (q (w 0x7243ca80830366 0x22f4022808d072a 0x127c1b083710c0a 0x4a411a87b70676) (w 0x21cc46181d9191e 0x209416388d1114e 0xa8c22a408d907e 0x17841e1840b0b6e))) (q (q (w 0x714386874d0916 0x2c7c4f487730eea 0xb1c2e28585192a 0x127c19c869b06e6) (w 0x11fc04687d506e6 0x2dc24784670c3a 0x22cc41282c711a2 0x236160883f005e)) (q (w 0x1e040b18b4102c1 0x136c2a2845d08ae 0x23a434d40a9900a 0x23cc4b686eb0bda) (w 0x23441c686d70db2 0x20fc19d8825058e 0x72457785e482c3 0x15142c287950892)))) (q (q (q (w 0x181402288bd1742 0xcec0b083610c6e 0x323c09480a90f6e 0x139c27e87d503b2) (w 0x234424788a7011a 0xbc4598825058e 0x284a022c2c1107e 0x2c3443a819901ae)) (q (w 0x16242be8bf300b6 0x18fc45e83c10b86 0x23444128c3f0916 0x53a046ca2b107e) (w 0x1f544dd82b31846 0x28ac04684e709fa 0x1c3c3bc84db03be 0xcec36886d30f6e))) (q (q (w 0xdb457d8bd9065e 0x20fc02288570642 0x2dc24788a708ce 0x22cc41282c711a2) (w 0x552022c2c1005e 0x122c1c683930782 0x145433386d70e06 0x9442b87b706da)) (q (w 0x123c45384670b4a 0xa1a0aac2c111a2 0x302a0b0c8d106e6 0x35c170855b04ea) (w 0x6640a483e707da 0x3ec04184631742 0x7143db879509b6 0xf0419781bf0386)))))) (q (q (q (q (q (w 0x1b5c245838d0726 0x58442b85150cce 0x119c0aa87d506e6 0x234424788a7100a) (w 0xea432f41558582 0x89423a8a530d6e 0x239438283070452 0xe4c06686d70db2)) (q (w 0x1e5403e81c910ea 0x230c233828d0292 0x76441282c710e6 0x1f542d2885706da) (w 0x1edc199833f09fa 0x26ec10c82f6819b 0x32341958b57019a 0x940ec84e70946))) (q (q (w 0x123c45384fd0faa 0x294a066c32f0582 0x21c4112824d1566 0x19f43a685a7060e) (w 0x1b5c36e863111ca 0x1e5422481c90726 0xccc0668ba10a8a 0x21cc461832f067e)) (q (w 0x7642738825058e 0x215c1b680250f6e 0x229c27e87d50b4a 0x1002066c2c1091e) (w 0xf4c146878102d6 0x275c2be89bb0796 0x18ec2c485c30f4e 0x88c11585ed117a)))) (q (q (q (w 0x239447983070606 0xdb4066838d0dae 0x16940ec802510ae 0x1140aa84fd0faa) (w 0x2dc163802f1166 0x123c4538825100a 0x1eda017c2c111a2 0x116197833b1782)) (q (w 0x2d4a05bc1eb18fd 0x2dc64680cd8a1a 0x2de45386451922 0x1d540aac60110ad) (w 0x191464787d5107e 0x1e5416281df0f6e 0x229c01780b703c6 0x5861608825091e))) (q (q (w 0x7d4178814305ed 0x15342c18a510367 0x169c2fe88bd0456 0x1e5416286450c5a) (w 0x8ac1c1424d83c6 0xe2c36b88e51432 0x94a143c32f04ab 0x286436786ab0366)) (q (w 0x17f445e822b0b0a 0x78c3ca82c50faa 0xa1c0d9c60110ae 0x584300885706d6) (w 0x6fc0f18795058a 0x191464787d5016e 0x123c4538825005e 0x32ac1c7402f8582))))) (q (q (q (q (w 0x5e415a811882c3 0xcec11f88bd153a 0x8fe54e869a8233 0x70c08c42878596) (w 0x2c3408687b70066 0x21c57f815111ba 0xdcc27e8313107e 0xa1a08ccbbb0faa)) (q (w 0x78c3db87950676 0x1f5408c81bf03be 0xfba08cc83f1776 0xc40b18097194e) (w 0x7a40cf81991376 0x1d45864097810e 0x1fd203ac58f012e 0x1b4c39c8bd9090e))) (q (q (w 0x2f62143c7790ee6 0x120c24285731652 0x17142c0828716de 0x7a2143c36d0a9a) (w 0xf0442f8b330276 0x13f408d86670916 0x119c235847f0faa 0x7a642b88d1010e)) (q (w 0xcec3db84db00e9 0xc41df4075865e 0x118c1f780cb0842 0x2bec15a82cb0f2a) (w 0x229c23581e900ea 0x23441b68087091e 0xb04017858f10ae 0x27c419d87b68063)))) (q (q (q (w 0x22f401881bf03be 0x215c16a836d050e 0x229c235854f0232 0x20fc468802f091e) (w 0x31c45ef40318582 0x11465741198626 0xe645864045991e 0xa3604380971376)) (q (w 0x1e0412081650801 0x170c22b853b0afa 0x1de41e0863f07da 0x1fa433386d30916) (w 0xa343ea84fd0236 0x21c402858b13ae 0x46442b836d0b2a 0x59626d88d108fe))) (q (q (w 0x10245f5861912b1 0xae42f085e30ada 0x1d0415a8475183a 0x7d413086f90046) (w 0x88c103865f0d72 0x279456f8b4f05ce 0x1b4c4ff87050e9a 0x119c3bc87710eea)) (q (w 0x17141b682d50492 0x16e42dd809a840f 0x139c4ea8ba1031a 0x3e401d820716de) (w 0x11143ea8097161a 0x1edc26d8165117a 0xcbc19883390676 0x21cc46184670c3a))))))) (q (q (q (q (q (q (w 0xdb416a8595010e 0x46442b804511a2 0xc4459847f005e 0xb0424788a7107e) (w 0x2741498260808b 0x43c1dc83b314d2 0xfb406580a50446 0x3244f28bd907de)) (q (w 0x1af43ca88e508c6 0xb943ea82b50596 0x2014022886b15f6 0xb542ca88d1010e) (w 0xc4459811910ae 0x11fc24788a7005e 0x22f2018c2c1107e 0x215c022c6051532))) (q (q (w 0x13f41b9833b10d6 0x78c3ea87b70f2a 0xc40df81d903be 0x234424788a7107e) (w 0x1cfc17a40318582 0x215c08d837308ce 0x55c18c8c650faa 0x123c453803108d6)) (q (w 0xb04468802f100a 0x25c2c082ae812f 0x55c459831908d6 0xb7c02a857f100a) (w 0xc416088c3005e 0x18142c088bc812f 0x55c02a88b3012e 0x2014461803105be)))) (q (q (q (w 0x552018c02f0582 0x1f5441f833b10d6 0x77c3db8645191e 0x123c4538031016e) (w 0x147c02a40978582 0xbc018809705be 0x1fc2017c2c11186 0x1f9a018c22b167e)) (q (w 0x5f41c940978b0a 0x2b6424788a68137 0x5962fa88a68233 0x53410e81d90275) (w 0x1dbc17a8a0d02a2 0x32c20bec31d0bf6 0x1e92103c64908fe 0x210a120c82b01ce))) (q (q (w 0x39c3d9428d9932 0x39c3d842a39072 0x24fc12042af906e 0xabc2fb82a30bf6) (w 0x1e840738914855f 0x81c14682af0567 0x464293802f0c3a 0x36c23f817d0bea)) (q (w 0x216a0bec02f0232 0x2b244ee4207996e 0x20e457a8aad0a0a 0x7143a742af9182) (w 0x1e643ec882f1432 0x17ec32483651522 0x139c1b680968573 0xabc11582b90456))))) (q (q (q (q (w 0x17ec0bb8527040e 0x118c2a384e70bee 0xcbc0ef8a79197a 0x25e32484db1796) (w 0x245434584450f81 0x25c4148811103e 0x19242fb85270c3a 0xdb461f40978bf6)) (q (w 0x1b3c2c285c50c3e 0x1f9a103c22b13ca 0x1614163809b05ae 0xdb410387a3102a) (w 0x90415982a30456 0x187404b828d0bf6 0x5f42fb802f0a4e 0x2c9204bc5f50232))) (q (q (w 0x19240be8097063a 0x320c2ab40978232 0x1a9c352872d11e6 0x81e2e68b1e82fb) (w 0x69432c81c50d6a 0x5f45058259007e 0xdcc65a83310672 0x5f616381fd09fa)) (q (w 0x22f40318a6f10cd 0x7f409486050292 0x2b840ef88b3107e 0x52a0d2c825058e) (w 0x9061908a2b1376 0x2b840be87d5034a 0x77c23980b711a2 0x39c07080e90f6e)))) (q (q (q (w 0x149c01780db107e 0x209443988c30232 0x27520bec0971166 0x77c1ab84db1256) (w 0x5f408c802f01b6 0x874087826a834b 0xc3c17a8a0d0e22 0x13f442b81c306e6)) (q (w 0x197c624855284d7 0x1fa411485ef05b6 0x1b64472872d1432 0xdac197838b0dae) (w 0x180405b8857049a 0x22cc40288731186 0x2b842938c8f0faa 0x154a126c825058e))) (q (q (w 0xddc2f486190e26 0x1734479872d0c7a 0x2c7c36b86d90b96 0x234427e83730726) (w 0x70c57082c7049a 0x149c2398c8f0faa 0x22cc41288730232 0x1edc06f80e502fa)) (q (w 0x3960178097034a 0x186c2e585cd0225 0x18fc08e85e90c32 0x23cc1b685150c7a) (w 0x8a41128112849b 0xc0c18385ef05b6 0x93424284f909ee 0x1b5c36c88e50e5a)))))) (q (q (q (q (q (w 0xb1c06f836d0136 0x44e2a0815081bf 0xc3c3ea876f04d6 0x234406f88570b4a) (w 0x6943db80e50c8a 0x36c23388b302fa 0x21cc4618119005e 0x323a06fc097104a)) (q (w 0x39604b81190a4e 0xb1c0e2804517c5 0xcbc468879506e6 0x2f0405b846309ce) (w 0x136c0ef854b0a8e 0x36c41f80e70f6e 0x209408c8527005e 0x11604b80e50faa))) (q (q (w 0xcbc162836b04a9 0x6fc0f181b30f2a 0x149c30080b710ae 0x181442b417d8faa) (w 0x23cc50a87e9034b 0x171436b88bd11ca 0xb1c58f83930367 0x13f4293832306e6)) (q (w 0x1f54022817d11a2 0x25c412811901ca 0x8d427380a8808b 0x209416386450252) (w 0x2a60ef824103be 0xb1c669818f0c85 0x1b3404640e586e6 0x46c478832f0cce)))) (q (q (q (w 0x181442b832117c6 0x13f41b980e5117a 0x136c0ef80a90faa 0x39c07080e90f6e) (w 0xbc06d8467107e 0x234406f88731186 0x11441282c70c8a 0x90a046c0970232)) (q (w 0xf2c223857d0162 0x5ac00984570886 0xc6c4d18bdb10ea 0x16243d389d71376) (w 0x23a2054c5a503b2 0x17142c2822b1176 0x260c47980a9117a 0x215c1b6809b0dae))) (q (q (w 0x209416380db0b4a 0xbda012c0250f6e 0x20c1f683e70aba 0xf040e2879508c6) (w 0x199c36b848b0726 0xd5c42b811b0a2a 0x1f541b984fd12e2 0x26c0d98b1e8153)) (q (w 0xdcc05487b70386 0x23401287d509fa 0x11432288d1058e 0x46404b882501be) (w 0x9601780db08ce 0x28fc667844507e5 0x2444324891b1142 0x123c2fb891501ce))))) (q (q (q (q (w 0xbc06d861d063e 0x2cca022c0250492 0x282046c5bf125a 0x1160128045091e) (w 0x277204bc4e71459 0x7a44dd807500f2 0xc4c04380db08d6 0xdb407387b7021e)) (q (w 0xc4409f80b711a2 0x123c01788a7123a 0x114012896f0492 0x2dbc04b87d480eb) (w 0x1b4c3bc836d088a 0x4fc05b88d117b2 0x229c188810f12de 0x11448e802f091e))) (q (q (w 0x67a03cc0250492 0x9c4231835111c2 0xf042e183eb07da 0x1f5427e848b0c7e) (w 0x1d42c589bb0eda 0x1de403c88bd0b1e 0xdb436886d30e1e 0x136c05b88d117b2)) (q (w 0xc443db810f027e 0x119c4b7891d01ce 0x229c124802f01b6 0x940228087091e) (w 0x11ac27e84bc80eb 0x17f4468407988ce 0xbcc1978079012f 0x1741ea82cb06d6)))) (q (q (q (w 0x1f742df8b3310ae 0x55c17a857f041e 0x1f54073883f00aa 0x76408787b70f2a) (w 0x2ecc0df81df03c6 0x229c0438075147a 0x1144618805091e 0x11fc01780db004a)) (q (w 0xe24513402588d6 0x11622b8bf4805f 0x2ad203ac3d30745 0x43c5ec4079824e) (w 0x229410386b68137 0x1d72050c3310672 0x2a660782e90406 0x1d0a050ccc10141))) (q (q (w 0x2c62c38c9f12da 0x1ada06fc0f512c9 0x16244e140e58cea 0x132c26e87808233) (w 0x63e155827c82fb 0xef20d9c45d07dd 0xcfc35b41e98426 0x118c1f742078666)) (q (w 0x7ac37d8c36844b 0x7f40fb81e68453 0x79e17c816f05aa 0x2e14329867f01d5) (w 0x7de25b895881d7 0x8d616382cb0f05 0x1f52120c0a50185 0xcec35842438eaa)))))))) (q (q (q (q (q (q (q (w 0x95608e8af2849b 0x9ae3ab879d05d1 0x82138cbb90f69 0xa9430840219306) (w 0x1260718048851b 0x4e617482d90271 0x1e92152c4cb08ed 0xc7414642ab8676)) (q (w 0xabe5d282e8851b 0xc2159c4570a85 0x20c1f7403186f6 0xe3c1618c288573) (w 0x4e43ab42c1872a 0x241209cc1fd0f6a 0x11f216bc5c70786 0x1714507430781fa))) (q (q (w 0x81c1b481ae8623 0x81e35d81af8582 0xed4043859507dd 0xcb609387c28647) (w 0x1fea08ac1151309 0x116457b435188b2 0xed403a83ea86cb 0x1d60f4808713ea)) (q (w 0x7a620d84170abd 0x1d608c81f100e9 0x10d41ea8aeb001d 0x21c19182a507d6) (w 0x4545a84119876a 0xd8c61486b50cbe 0x13f408d851486ef 0xe66078846e8713)))) (q (q (q (w 0xea646085d7116d 0xef619d81cd13dd 0xefe2c188df1701 0xc74179862908f1) (w 0xdb40d243d38206 0x73c3bd41a591a2 0x249c3da43d5839a 0x10260e6833b072a)) (q (w 0x2042205c98715d9 0x52a20ac82906da 0x168450f4417862e 0x161453344218b36) (w 0x12b40754443858e 0x2e1432c86f5183e 0x18ec2ed8a1e888f 0x1af44ff88f30ed6))) (q (q (w 0x184c16a82e515f6 0x143c5d7854488df 0x10261638408895b 0x158225bc8e70c49) (w 0x12f6355825303ea 0x135e2d485870bc1 0xde61bc822f18e9 0x35c194818b02d9)) (q (w 0x32ea0b6c62f0352 0x6a644584c716fa 0xe4c28fca210bc5 0x212c2e282cb06da) (w 0x17ec4a4878d112a 0x169c22485f70bf2 0x131c5ca45578c56 0xd6c175814c8ab7))))) (q (q (q (q (w 0x298419485650312 0xf641ed862f1976 0x3dc0b6848d07ae 0x77c2a1855b07f6) (w 0x155a07bc4c70a8e 0x22620b6c463037e 0x150c2a3816d01ee 0x2f6207bc4c7004a)) (q (w 0x5b642b82d51902 0x6a42c8890d06b5 0xfec5308cbb0c5e 0x1284194818b098e) (w 0x18bc2a180f70a8e 0x39404740f7898e 0x20c40128832811f 0x62628382b281cb))) (q (q (w 0x12420c5c72d1609 0x141c5a941a990fa 0x2c5c0128bfc8567 0xca62838b9885d7) (w 0x18fa1adc50101ed 0x28221ebc4f30b96 0xcd452943db899a 0x30a44ec44918682)) (q (w 0x1ce41258554898f 0x29143b887730e5a 0x16a42a688890b8a 0x155e04187848497) (w 0x1f43be81210e4d 0x5440a58b770106 0xd1e1a38cc68ab7 0x18320b4c16906bd)))) (q (q (q (w 0x21221afc36d0c26 0x2b522aec84b004a 0x2504179455f889a 0x15f616f832f0686) (w 0x10a2c5cb270dad 0xd243f2459f8676 0x16de19e80428b43 0x16e630b86151389)) (q (w 0x2d122ddc33d0719 0xb1c41145bf858e 0x175e37386b48b87 0x9e40f8826d0fbd) (w 0x23a42c288ba84f3 0x1b3c369873b0ef2 0xb4a2edc22b13fa 0x9b412f82a90102))) (q (q (w 0x9cc0f981f1001a 0x97e2fd871683e7 0x9b600680070022 0xbd413c8025084d) (w 0x1fcc0f8800d063a 0x165c0f941f18bf2 0x9b417c8569063e 0x176c20141f3900a)) (q (w 0x1714136836d03e6 0x1c00681f10e3e 0x1c020f8c8050022 0x4440281f10bea) (w 0x1ffa003c00d000e 0x1e40280070bee 0x1892006c2c706bd 0xe942a8847d0946)))))) (q (q (q (q (q (w 0x7c626c8bec8023 0xb5407080e90001 0x7ce07086808003 0x542136c4d114ed) (w 0x160c125427381b6 0xb4e2d48c8884f3 0x200a1bac3751621 0x2d342b9447d8b8a)) (q (w 0x129c59545518aea 0x184c18a85e0894f 0xc562d485810b8a 0x26022edc4c50a8d) (w 0x12ac311460d8256 0xf8616a83e08c37 0xff41fc85f90f01 0x273230fc0070802))) (q (q (w 0x2e1c378862d8b22 0xff41d084010f02 0x18be30e800707f2 0xbaa31bcb870da9) (w 0xe8431786fd177e 0x10041fc83fd0c3e 0xb242f3462f800e 0x18b431b463d88a6)) (q (w 0x187c1d082eb0dfa 0x1c20083f907fa 0xdbc2f481a88c6f 0x161c0fe86c71476) (w 0x187431686d50b52 0x128c23d80db07f2 0x18dc00383a108ee 0x97e16a825e8353)))) (q (q (q (w 0x1024378859117e5 0x1bf4270801504be 0xe8431b84770352 0x18bc217824905be) (w 0x1c20083f907fa 0x21c1f541a990ea 0x100c3c0859704bf 0x10041d183a10352)) (q (w 0x6a600383f907fa 0x165c1d183a104bd 0x1fc212fc875000e 0x17d438c8701070e) (w 0x97c20187170bee 0xfe430e862d0daa 0x21d42fd80070742 0x1bf454382ea84bf))) (q (q (w 0x100430f83a104be 0x1c7c00383f907fa 0x76419541a98352 0x714562425f8a1e) (w 0xcae32280f685d7 0xdbe4528c1b0d6d 0x16a451d89010bc5 0xfe6080847a8747)) (q (w 0x100607780ff0e29 0x100e091812d0e29 0x1c52217c0fb17c1 0x6a230fc07100f6) (w 0x2fdc009862f8012 0x152c281863788ba 0x7ae323854703d6 0x2692037c06f0481))))) (q (q (q (q (w 0x290a120c6251232 0x7141ca4643839e 0xf4c4994655858a 0x19641e9828c8cb3) (w 0x19b629f864c87a7 0xf4c18e8b7b14da 0x19c623c8bad051a 0x28cc484866d1479)) (q (w 0xf4c3388597063a 0xf4e421888f12ae 0x2942336c54f19ad 0x2342338c22b0a9a) (w 0xdc23d43d387a6 0x19b410f46758202 0xa545f282df0cea 0xb7c33a821f0436))) (q (q (w 0x87e16382d08437 0x16ea14ac33d13dd 0x86c46842d1858e 0x23941f28c6e8437) (w 0x274c0e186bd0f76 0xb5419e882f052a 0xe640a543e590b6 0x5421ccc789029e)) (q (w 0x7641cc81010052 0x234c2fd83e48733 0xe643ec831f16be 0x243a1ccc31f03ea) (w 0xf9630e831f0c9a 0x2e4c08d824d0f75 0x1f6442d82d51292 0xe641f288d30bf6)))) (q (q (q (w 0x1e22126c21b11a2 0xde0a6847b006e 0xba44b686d91371 0x2db43cc83d50676) (w 0x40438080fd0f76 0x7d401b80db01e2 0xe644558087063e 0xf4c10d88d1049a)) (q (w 0x35c0ca4037911e 0x12740ba40d781a6 0xd2c2d886248437 0xd0c0e48394849b) (w 0xe661db83f88697 0x15121e9c4cd08f1 0x11744e743e589aa 0xfe61dc8c5b07de))) (q (q (w 0x111c52484310c75 0x7c06e804711e6 0x27c41cb84c10dae 0x26cc50e838f052a) (w 0xd0c1b6861305aa 0x13062fa888e8863 0x17d44558b5f11a5 0x14fc01544cd8982)) (q (w 0x2c7a015cb8308f6 0x17dc45f85c50596 0x78c540879706da 0x2d7c2fa81bf03b2) (w 0x11fc293846b099a 0x17dc4fe88be8b63 0x19d636b866d91ca 0x1d6c16281c90716))))))) (q (q (q (q (q (q (w 0x209c3cb87b906da 0x3f437e84fb00da 0x52c01380f10d1a 0x13345af85b1029e) (w 0x1f5a1c5c52708d6 0xb2c0e1879716da 0xdb416a8afb13e2 0x40407886fd01b6)) (q (w 0x1d6c29384cd0f72 0x2d7c07e846b0d1a 0xb1c33a838c8b63 0x76427d81508ceb) (w 0xe2c22287d70242 0x149c23584cd0b62 0xe2e5af85f7117e 0xe2c27dc5f91135))) (q (q (w 0x135423c438b96be 0x209c3ad86748cff 0x16c41b6838b0cfe 0x2d7c293846b099a) (w 0x16c62fb88be8717 0xe2c33ac5fb10b1 0x14fc499438b96be 0x1a344208479147e)) (q (w 0x1a062358b5f0716 0xdb41c684bd0db9 0xa645bd822b0b0a 0xac45f8859065e) (w 0x17ec179860902e2 0x11ac34684cd0bee 0xe2c420828d058e 0x2d7c34088270a4e)))) (q (q (q (w 0x1d6c073849e8057 0x36c38d41718f72 0xe2e0e286c48533 0x26ba266c8630481) (w 0x10dc232460985f2 0x23b41e4800888cb 0x10dc20c8c368013 0x17ec41546818936)) (q (w 0xeee1dd8b8a8d13 0x210a345c36d1045 0xb1c345868d8bea 0x247443185f71072) (w 0x330c4c682288d23 0x8a60ec864909a6 0x292234fc8f51445 0x26bc351c86313a2))) (q (q (w 0x20dc12588388d8b 0x139c42185910b1a 0x203c0ec85491312 0x20ec308857f00aa) (w 0x17e441980251082 0x205416483a28d8f 0x118c2c688370f0a 0x203c30984490b22)) (q (w 0x20ec308857f00aa 0x17e441980251082 0x1a7a1d1c68d0d8e 0x184c41b8a3b06da) (w 0x20ac4218839164a 0x17ec2fa802b0bee 0xe8e1d188310d3f 0x13541dd8c590a8d))))) (q (q (q (q (w 0x26bc0ec869101fa 0x32f21ddc2291082 0x2a3c431844909aa 0x1d22348c5a906be) (w 0x13544388863096e 0x14444c485470892 0x16a42c386911086 0x8a442083bb106e)) (q (w 0x247416389af03b2 0x2d9c4c443bb8746 0xd7c3b388430e9a 0x30da25bc5a90c4a) (w 0x13642648c5916a6 0x2a3c421469183b2 0x1a4465e8bd50892 0x16a42c384b710c6))) (q (q (w 0x247416389af106e 0x116c61b43a38746 0x164c51944b788c2 0x17e401580e48d23) (w 0x12243bc46c79082 0xb1c51187e7085a 0x8ac41d882d0b0a 0x17dc41c8691101e)) (q (w 0x210c1b685f91066 0x10b62fd882b0bea 0x16143e184fd0fcd 0x10b442080e50452) (w 0x17e4421883306da 0x20ac407822b0bea 0x17dc2fd86911072 0x161422789b08453)))) (q (q (q (w 0x18b2216c5c50456 0x20c4227c707076a 0x17e4419883b00aa 0x1dcc39c842d101e) (w 0xdb451187790da6 0x191c42186491082 0xcb458e44898452 0x6fc43184fd1872)) (q (w 0xbec1c988230916 0x15b413285f3056a 0x1b843b886130446 0x203c043891d0e1a) (w 0x1b4c3b98739085a 0x21041b68a230ef2 0xbee32388430c92 0x43c08d89030f85))) (q (q (w 0x9f414e89c4865b 0xb2c0b3820d0bc6 0x12542508561021a 0x273c51e88dd0f0a) (w 0x14f422b8463186e 0x25a4224853b0a82 0x15ec1e083c307da 0x1f8418485ef05b6)) (q (w 0x1dd43a685c5105a 0x10b44078087065a 0x1de436987730e72 0x59e420836d1446) (w 0x119c0b3857105f5 0x122413f844f1062 0x24742c985f91066 0x1b4c39c842d101e)))))) (q (q (q (q (q (w 0xdb451187790ee6 0x192442086471086 0x23aa0b3c6890452 0x20e2114c3fb09b2) (w 0x59e0b382fb8bee 0x542184c0f91791 0x99c3c2803303c6 0xcb603d82b50596)) (q (w 0x2054244cb7f0a45 0x20dc48e89af06da 0x184c2fb883902ce 0x1a2224ac5f51086) (w 0x16041c38a9b0456 0x29c22b0c167106e 0x1ec196826303ea 0x2a6c1118561101e))) (q (q (w 0x20542d48581070e 0x20dc2fa8843092a 0xcb62fb883902ce 0x21042fc8bbd01c9) (w 0x23ea196c32d092b 0x300a2b0c2b3027e 0x15b600280f90452 0x28ea2b8ca050695)) (q (w 0x15ee30988db11ea 0x1f0a316c1bf0999 0x210c0e186470746 0xb1c43183150482) (w 0x1e8c0b388370b52 0x128c0018b1d0d23 0x20e42cb880f00fa 0x1b5624a832d0b1a)))) (q (q (q (w 0x15b40a485610275 0x1a441d181df01f2 0x20e436a83170c1e 0x165c2c6807d101e) (w 0x125419681670946 0x1e8c25f862c8adb 0x183c515462d83be 0x139c25f85470f46)) (q (w 0x20542d1824b1476 0x18b40f588430c26 0x203c41c88310b52 0x15fc2cb858d1706) (w 0x59c41b8495065a 0x17b41cb432d8ada 0x12dc2a5449593e6 0x163441c44b783c6))) (q (q (w 0x154420880f0496 0x11fc41d883101ca 0x70c0bd424b8afe 0x21043d188ef1056) (w 0x134c26a84d10bf6 0x139c0b388370496 0x10f459b424b8d1a 0x1b1429284d909aa)) (q (w 0x139c19681670746 0x126c34084a30c6a 0x92c308868d08fe 0x134c072424b8a72) (w 0x92e23f824b1082 0x92c1d1c5f91065 0x10f657f871e8497 0x1a3427386a30d11))))) (q (q (q (q (w 0x1d7c4798b608a4b 0x20dc34686131476 0x3b421e456d82ce 0x26bc437843d9712) (w 0x14940ef856d1056 0x77c21e4525865a 0xcb4415886f135e 0x29244318b58887b)) (q (w 0x139c0b388370c26 0x2fa22b6c6890d1a 0x31ea307c56d0496 0xd7c2e583350682) (w 0xb1c523836d084a 0x184c48e86818b0e 0x172c63d46918b52 0x16a430986808d47))) (q (q (w 0x1494344860f1062 0x59c41b84e70d1a 0x1f1a340c82d1076 0xb2c22487850aae) (w 0x172c2f085df056a 0x2174615833518f6 0x1dd4473874d14fe 0x1f0c61b88db0ee2)) (q (w 0x20cc283850b0a02 0x139c41d882d00aa 0x177e0ef85a90c26 0x20e404387f71639) (w 0x1a0440785df0b02 0x15b430788310d22 0x20dc41d882d0d12 0x149434684e702ce)))) (q (q (q (w 0x15b616282ea8a4b 0x1d640a18cbb0a95 0x1b1c12581670287 0x177e29288410c92) (w 0x2484205861914e5 0x172c479872d1262 0x2c7c36b86d90b9a 0x10143c281c50716)) (q (w 0x142c61b84b70f86 0x177c072835b0a0e 0x24741b682c70b0e 0x19242fd86c71056) (w 0x1a3412585251082 0x20dc41d882d09ce 0x59c65d424b82ce 0x15c2202c24b0a86))) (q (q (w 0x21042d48863097e 0x1e143d182cb080a 0x20dc2a381e303be 0x1016418824b02ce) (w 0x1e8c43182cb0ae1 0x16a40f181df0f0a 0x1a32205c167106e 0x16a416584b7951e)) (q (w 0x1e14224857f106e 0x102c2a4861102ce 0x118c202824b0946 0x1014251840b0a92) (w 0x12da205c8410496 0x18b416385490892 0x16a4205891d0b0e 0x20dc418824b1082))))))))) (q (q (q (q (q (q (q (q (w 0x102e20284a302ce 0x309407285610d8d 0x1016202840b0c3a 0x102e2698b8f0eb1) (w 0x1f0c431836b099d 0x150c0ec81df0892 0x70c3e144b78a8e 0x13541dd87a3099a)) (q (w 0x21042d484b70946 0x24742c382c70816 0x20ac1258167106e 0x1a7c1ddc4050bf6) (w 0x128c0f7440b880a 0x10141dd86110816 0x49438f41ef8496 0xe1c3fa43bb825e))) (q (q (w 0x180c1e08839080b 0x26ba1ddc3bb091a 0x25ea205c91d0fe2 0x77c3e1878510c6) (w 0x53c48181bf03c6 0xc5421e8862896f 0x21c40782350fe2 0x210441c83870106)) (q (w 0x7bc32388430c92 0xbfa21ec167106e 0x8ac58a880f056a 0x12dc437882b06da) (w 0x2a6c111840b087a 0x20e440a8581070e 0x192442083bb1066 0x59c41b832d0496)))) (q (q (q (w 0x59e0f786471086 0xd2a0f7c0ed1711 0x17dc0b3424b846a 0x1164220899482cf) (w 0xb3c11042ff80fa 0x88c0f2826504c6 0xdb41db817900f2 0x165c415847b1726)) (q (w 0x59c0438a3d0bf6 0x210c2a785f71072 0x68a03cc8410bea 0xdb4403422194be) (w 0x20d427785fb1056 0x17d442185c502ce 0x203c03c8bb2859f 0x17d442184ef059e))) (q (q (w 0x5e203cc167106a 0x210c27782cf86da 0x24744d7822b0bea 0xbec0b3883500f2) (w 0x11ac2fc80e480f3 0x2bc424440e59082 0x148c39e86d30456 0xeee0b38834865b)) (q (w 0x16143f384ef0745 0x8ac0b3883506da 0x203c2fa88431072 0x1f9a205c5f7135e) (w 0x10f62c2836d0456 0x17dc41c84ef0d12 0x21042058b5f106a 0x210c40780e51062))))) (q (q (q (q (w 0x1b5a1d1c3a30bea 0x2df43f7440b8a2a 0x244c1d1444195d6 0x12de124891c8913) (w 0x1e411181010511 0x21c08c8837059e 0x122441a84ef096e 0x17e441985f71072)) (q (w 0xe8c2fd85971056 0x210c42080e51062 0x1ce41d740798bea 0x18ec3bc87730da6) (w 0x6e60b181b881cb 0x2362144c58d0c21 0xdb431d43a39542 0x210c525882a875f))) (q (q (w 0x122603c85f50bf6 0x22c225bc0831971 0x133e2e2898311e6 0x268a291c453134d) (w 0x1e441f45258256 0xa5e14b809c8ac3 0x2aba2bdc4fd0af5 0x62c3a445df8202)) (q (w 0x183e07e897e8317 0x1d2a30cc36d023d 0xdb42e280e50bd2 0x3240ee809c8c5b) (w 0x239c500409d818a 0x62c2f040c58e5a 0x8a20c5c5c50b02 0x160ef800501f2)))) (q (q (q (w 0x1aea114c12f17b5 0x188c27c88a50826 0x283c5a1863b0c42 0x1af44ff88f30ed6) (w 0xa2c0c745e18c26 0x117c037418f864e 0x6e00d83ac80df 0x2c7a145c1050071)) (q (w 0x9440c432789fa 0x7143e743ad902e 0x9444c46218f1e 0x12ac24c46819116) (w 0x92c3c1446988d2 0x3c408083fc8497 0x13142688c3a87fb 0x12ae162834a8933))) (q (q (w 0x6a2344cb871165 0x1e02348c0f10202 0x2a9a34fc4c509a2 0xdb41a1838d1232) (w 0x100e09884028d8b 0x55a195c5030655 0x7745084157800e 0x1d62ca80748d8f)) (q (w 0x462067c9f9019d 0x160c338407580ea 0x15c61a185708233 0x22a03fc07f07f1) (w 0x25b409c408b8382 0x65c280008273 0x32c06182ad0169 0x58c0af862e816b)))))) (q (q (q (q (q (w 0x19c65258ad687f3 0x43c0818bd91071 0x19c236acc39147e 0xcbc25188bf13a2) (w 0xc7c3bf89090cb2 0x22fa32cc5f9112a 0xcec19e87b31726 0xad40fa893c8ce3)) (q (w 0x2ecc132826301b6 0xe5c656810f0446 0x196441c82d50ce2 0x214418f836d09de) (w 0x17e444a80870bf6 0x1f4c0bd88ac8cb3 0x7640158b7d0f66 0x1964450853f03be))) (q (q (w 0xc7c2fd8851037e 0x1f4a32cc5f9112a 0x1ecc41c86d710f2 0x3f408188e5024e) (w 0x28fc55886d50e32 0x214432c8c3911ba 0x244418f80870bf6 0xd5c0cf46598b2e)) (q (w 0x184c51d467189b6 0x1be04a806e8dab 0x392373c4c9178d 0x2e4c44246f186da) (w 0x30d237cc895004a 0x136c65e41898312 0x11740c446fb8c92 0x19241ad84db0df6)))) (q (q (q (w 0xc9a0c4c8bd0df2 0x74c134432786e6 0x234c19d8c8a84d3 0x14142ed435b8c8e) (w 0x209c00b88be8bb7 0x16442cb858d116a 0x39c3ad89f08b1b 0xb540df81df0f72)) (q (w 0x315c09882a88df3 0x17437e80350066 0xce09e80d310be 0x2b1a09ecbb5104d) (w 0x4f644d813d0bf6 0x2fe466983c10eed 0x2ed42a087d71502 0x223423385971872))) (q (q (w 0x17d4469813d0056 0x226c41385f7117e 0x209a09ec827121e 0x108c37e46fb921e) (w 0x111437c87d711ba 0x165c4b5807f1082 0xac446808706da 0x28fc37c80548847)) (q (w 0x108c45a80330b02 0x165c463802b111a 0x17ec42c836d117e 0x1bec32388d30bee) (w 0xce413889b027a 0xca02ac2d513e1 0x13545d140338bf2 0xce5188032827b))))) (q (q (q (q (w 0x1ee4375866d0d79 0x30cc618854b09b2 0xc7442082d50066 0x234c18b885906da) (w 0x39c57d44238bea 0x1ee43ad8463145e 0x108c28286e70a92 0x21642fa88d30066)) (q (w 0x2d5418e8841062e 0x13442a5442383b2 0x22342ed8c331862 0x108e0ec8b550846) (w 0x49c03c8a6d0df9 0x22fc46e8903159e 0xa2451783e3116a 0x108c2318611164a))) (q (q (w 0x7642fa88d30066 0x2f605e80b287c7 0x22fa1f1c3e30ce9 0x2c9414488b5050a) (w 0x39c2fa88d30066 0x1ee4268888d1082 0x14142878c3109b2 0x7641f1854b0a92)) (q (w 0x1dba142c5fb10b2 0x1cc37e8b2501de 0x76453680330492 0x49c37e43e3850a) (w 0x29b41f188dd1206 0xa1621181d9050a 0x22fc018811b09f5 0x2c9414488b50cea)))) (q (q (q (w 0x1f5c2fa88d30066 0x325445f4031850a 0x1b4c3bc8a810bee 0xc74420889b11e2) (w 0x1f5c2fa88d306f6 0xc418b8859050a 0xe2c3cb40318bf2 0xcbc3ad86c70dae)) (q (w 0x2f644ee86fd11ca 0xa16087812f024a 0x19d2144c0270df9 0x1e5c1c586d70712) (w 0x17e444d803308c6 0xdee018864711a6 0x117407c83f90331 0x2774197875b08ae))) (q (q (w 0x49c09088590dfa 0x191c469810f0252 0x150429e8033058e 0x2bfc14441998062) (w 0x2b41c24289862e 0x9a419789450336 0x36c4aa8afb02c6 0xb7c46986fd17b6)) (q (w 0x9a056c85902d6 0x5ac14480ad0c16 0x191c619845d08c6 0x14ec29e8033058e) (w 0x1f5c0cc80310a82 0x2f2056c46b06f6 0xc2c0dd84ad00b6 0x4a418b8c4d0562))))))) (q (q (q (q (q (q (w 0xdb41b988590fae 0x14f432388d306c2 0x2f601885410a76 0x52c01380ef1821) (w 0x66603c831d029e 0x2b4c540843d0b61 0x2c0018127025e 0xc432388d30066)) (q (w 0x494540843c8017 0x17dc37e88bf0242 0x191c469803314da 0x19d418e800b0062) (w 0x2b403c81990017 0x2b60188541017a 0x16c2005c00b00f1 0x1b5c4c188e5085a))) (q (q (w 0x191c46983730716 0x1e5c33a80330062 0x2f60ec81e30fae 0x4c4540400b8016) (w 0xd6c1b9885902e2 0x78c3dc87d70f2e 0x191c46981df03b2 0x43c0198031058e)) (q (w 0x19843cb41718016 0x1f5c540838b0916 0x1c4c2ac42699136 0x13e445a86c90b0e) (w 0x122c1d283b909ee 0x2cd403e83c107de 0x9a409381210dfa 0x21dc44d84670b1a)))) (q (q (q (w 0x2774198836d015a 0x1b2c3968033058e 0x239436b86d10e1e 0x2c2fd885917b2) (w 0xc4087864711a6 0x654137817484d3 0x132403b80911966 0xe2c14280f90f2e)) (q (w 0x4bc09287d70dfa 0x1d6c36b82690256 0x2f644ee88e5065e 0x5c42fd885906da) (w 0x234c124810f0016 0xcc01882c70c8e 0x169c25e400b815a 0x161411582c70c5a))) (q (q (w 0x27f400b86cf116a 0xdb42c685f7117e 0xc432388d30066 0x2f40cc40178cea) (w 0x19fa005c00b002e 0x182c015401781fa 0x2e018800b111a 0x2a7a015c5c50659)) (q (w 0x13545ce40318b0a 0x58c26484a08067 0x2b62628b7c8123 0x2f636986e113c1) (w 0x22a20b1c00b119d 0xdda0b8c163091e 0x1f46084175969e 0x9a60918ad28333))))) (q (q (q (q (w 0x243c142c5f50c99 0x233c18c800b0513 0x9a613488588563 0x1fe45368b770df9) (w 0x4bc09286fc8633 0xdac1638a4c86b7 0xdde15888270386 0x8ac45f85f7119d)) (q (w 0x1bcc3eb810f06ee 0x9a613482b1104e 0x1bca1bbc31d119d 0x1314484437b91fe) (w 0x58e0b188a8870b 0xddc5f881030631 0x2ecc3fc81988633 0xddc0ccc103029a))) (q (q (w 0x2f0c585847a8713 0x40c42c8123025a 0x4fe18c8389027e 0xe2454383b706b5) (w 0x1e5c1628a4c86b7 0x1ee445f81dd0456 0xd6c09d82690bee 0x1f5c0df836b119e)) (q (w 0xbe418c8389021e 0xdec1588827027e 0x233a09fc3770332 0x22340b8889b0bf2) (w 0x4bc5c6413f827e 0x9a6165834a8333 0xcd41b38a590b69 0x1e8c25c83ba8563)))) (q (q (q (w 0xbee17d883e8633 0xd2e3d181cd0999 0xd6426b85c90d71 0xd6630b86150b0e) (w 0x20c218cc3190695 0xc1e25184b1060e 0xd6e41589af096d 0x153439d831915c6)) (q (w 0xf9c1e0878505f6 0x11245b48557074a 0x161c2b085a910e2 0xc6641f8167106a) (w 0xd2e3d184b90695 0x28ac46e805d0351 0xd041ac4377829e 0x1d9c1838a3b0c4a))) (q (q (w 0xbec41d83a50632 0x21c4225834b058e 0x20d42c385610b52 0x1a218cc83f02ce) (w 0x2b8c12b81ff0082 0xd6c2a6822b0232 0x1d9c25383f50ce6 0x1cac39886af1306)) (q (w 0x1e1418c8b050e66 0x21c45b4844b089a 0xbec2c3882d1076 0x59c41a834b058e) (w 0x1062b085a9107e 0xd2c18386d50d19 0x239c41f8167106a 0x1d243968b05074a)))))) (q (q (q (q (q (w 0x15842d482fb0082 0x89c2ba40418b0e 0x10441b40698b92 0xcd416d83968083) (w 0xbee25f86c485b7 0x29a2183c1d31871 0x186218cc3d10106 0x12321a5c7790dc2)) (q (w 0x71c59e43598632 0x2cbc261435b8456 0x33221bdc341057e 0x292a1c4c7a31282) (w 0x2eb4020434b8696 0x247424788311282 0x17e44198167106a 0x155c24783888083))) (q (q (w 0x17ec415834b0f0a 0x210c0b3883500f2 0x17e441980410bea 0xd2c144880e8697) (w 0x10403c81670c3a 0xa261b688448083 0x1de441588430dc2 0x20cc24485fb0bea)) (q (w 0x1e402083430bf2 0x2a2a020c167106a 0x10441f40798536 0x39c1a48be68083) (w 0xa6e206865a82cf 0x271c61c81d70f19 0xc0c448810f032e 0x2dbc44d85ed0c92)))) (q (q (q (w 0x1b3c3ba8a2311d2 0xd2e1b686350dba 0xf041328c7907d9 0x1d342ba87f50446) (w 0x243c2cb834b0e76 0xdb41968819010e 0xcb62a685810b8a 0x7c088811701d5)) (q (w 0xb5414a89f1072e 0x2f44e940eb86d6 0x146428940bd93fe 0x45e1878bc28223) (w 0x6a214ac07316d5 0xe2614a834b8242 0x26a2083c10711f9 0x1414048438b8c26))) (q (q (w 0x3d607a8adc8123 0x2be407a81070351 0x52403981a881eb 0x12fc4cd41078612) (w 0x13444a143bb8692 0x27040cc81a887c7 0x13c18543f594da 0x147c1ca404f80a2)) (q (w 0x10362f68a1e80a3 0x2242211c00b1151 0x11842a5442d804a 0x103620682e4888b) (w 0x9ae0fe896d04d5 0x2ddc09180770351 0x3f40ee841702a2 0x1cb447389ca882f))))) (q (q (q (q (w 0x86c0ca447b8b52 0x86e24788aa832b 0x1022244c2d513d5 0x239c374440985aa) (w 0xb6a253c5a90e5a 0xd2c0a542db86c6 0x47400f865e895b 0xb8c1728c511852)) (q (w 0x27fc4ed830512c6 0xb5417c816f0da6 0x12de3238a32803f 0x245a237c36d08dd) (w 0x225ec0e70676 0xb541818301008e 0x10b621688808003 0x130e1b683690ba5))) (q (q (w 0x6c2266c12b0a35 0x4423d41b18796 0x4647385a9018a 0x1892062cbd30081) (w 0x95459643cb8ed6 0xbe40b786d3017a 0x25dc256447b85aa 0x1892256c1d716da)) (q (w 0x16a44738a6b14c6 0x113453944d78962 0x1c4c2f485e70aaa 0x1d3456889311242) (w 0x17342e588f30e5a 0x1b5c36c86dd0b3a 0xbe40b78393163e 0xdba27dc36d058e)))) (q (q (q (w 0x11c479865f1242 0x80c10080dd0dae 0x5841c789b3072e 0x11e0e6833b077a) (w 0x18ba1decc45104d 0x2b6c2648505801e 0x4c28244c989b2 0x11160f084448027)) (q (w 0x111453e83290025 0x944181432983c2 0x11161b685f10bd6 0x4a26cc2b51499) (w 0x2f62282c4cb09ba 0x179a128c61304a2 0x11ba203c559080e 0xdac1f0446f867a))) (q (q (w 0x140e28180128a1f 0x191c0f580cd0991 0x12de2cb84b68a27 0x128c25f8b7d1091) (w 0x29743b888e70c46 0x1e94155885b0c26 0x25ac2fd804110a2 0x23d458045198bee)) (q (w 0x1e9228fc8890a37 0xddc5fc453b8bf6 0x17640204557810e 0x11241d28bd08ab3) (w 0xf040438bf907d6 0x15342d48581080a 0x15d62e285970ac3 0x104484853f17e1)))))))) (q (q (q (q (q (q (w 0x17ec4278911019e 0x113c2fb86590aea 0x1924519444f8c3a 0x149c22784230a7f) (w 0x17142b0444f8b2e 0x15d62fd884e8ac3 0x13f43c381c51531 0x155c3e2846306e6)) (q (w 0x30e446e810d05da 0x21c18f8597147e 0x76452d85188aaf 0x17e4425855703be) (w 0x15842ba85fb00fe 0x2c2cb82df067a 0x15842ba407f863e 0x165c03f804112d6))) (q (q (w 0x2f143d8407f8016 0x25ac47385611106 0xebc02085590ee2 0x12dc2e2807f019e) (w 0x1fe00586130b2e 0x240c0ec8a6d0711 0x1ecc44a88f70fa6 0x17dc02085590bf2)) (q (w 0xa8a28cc087063e 0x2252151c0db188e 0x17e43e9885110d6 0x28ac61c83890f16) (w 0xa8c043859703be 0x17dc18f888505be 0x21443038c568547 0x43c0868bd9006a)))) (q (q (q (w 0x28fc61c88dd12aa 0x21c18f85970bee 0xb2c551410d85be 0x7643c987d30aaf) (w 0x1b4c08681bf03c6 0x12fc553876b0dc2 0x146419e82a30f66 0x14fc005807f110a)) (q (w 0x165c00385f7089e 0x17c2a08bf880ff 0xdc13182a900b6 0x165c2fb846b0bf6) (w 0x16e4888087063e 0x239402088471139 0x22dc36b896b0bf2 0x216c4178c6d0722))) (q (q (w 0x4361658a1b0016 0xa8e2a685811331 0xd0c25f85fb0219 0x7643cc87bb0fb2) (w 0x2c0df81e303be 0x16c447831f1436 0xd601a8c56821b 0x1040e2833d00a9)) (q (w 0x20bc231896b0f32 0x1743ec8bf910be 0x16c2cb87010f12 0x237461c8a1b0016) (w 0x28fc06d831f010e 0xd202ac85b021a 0x17e42fd80550006 0x1fc043810d147e))))) (q (q (q (q (w 0xd62cb84b70bee 0x27c202ac64901ed 0x29c202dc2d506da 0x1fe16185ad0402) (w 0x1574012831f0659 0x244432685f90bf6 0x87a07bc635006a 0x17d4414410d8456)) (q (w 0x7ac0668498843f 0x21a40de40cd8c8e 0x1b6424d849d1036 0x1f044b6800f0932) (w 0x106421a805d00b2 0xfbc1f5886b05ca 0xcf416a84770f42 0x20344a580fd00e6))) (q (q (w 0xed44088bad01b6 0x17640b85910bf6 0x315a0dec4630495 0xa3c10b41eb876e) (w 0x92e1fd87ee842f 0x2bf2146c28d0081 0x132c125428f8b02 0xaa607e84de8497)) (q (w 0x13321c8ca570081 0xf2443643fb8792 0x16b406885548793 0x207c2fb882481a3) (w 0x12661e98ccc889f 0x10224ec9090081 0xef419e81098212 0x17e441244b78c3a)))) (q (q (q (w 0x123c26fc819099b 0x17dc40f4519902e 0x14fe414864b0b8a 0x2a44ff85a90795) (w 0xf2e24788188153 0x2a207dc0fb0081 0x1b641c783950542 0x207425c81cd0cca)) (q (w 0x3f402e803b0f42 0x205c4a584b7101a 0x209c4108813091e 0x17e440c40a981b6) (w 0x1b92054c0a90543 0x205c020891d00ba 0x16dc10f4541891e 0x11e22a0c7c10a82))) (q (q (w 0x12c440b84a30152 0x17e41e54559904e 0x52c2ef8b5c8797 0x26622b0c91d02a2) (w 0x20742a685811012 0x207c4b3856100ba 0x5dc0d088190bee 0x20642a083cb102e)) (q (w 0x156441380a90bf2 0x222447a899e8797 0x20722c6c8290d7e 0x163202ec5a900ba) (w 0x17e41e587a10bea 0x163641385f7103e 0x1e0c11a805d0ae1 0x206448e848f095a)))))) (q (w 0xf2c3d0858d0082 0x17e440c85410ab2 0x10202ec8270152 0x82c02040a986a6) (w 0xc7618e80408417 0x102178c2f10081 0xbcc02042f585ea 0x40e081804085e7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,767548819398283230912360726549),(2,1013422626704695429),(3,163),(4,981902929958592674),(5,138555177050236),(6,4686036000205011607593),(7,119860593524871),(8,126038375674401963039825980),(9,14631420108),(10,702641815212294172),(11,15101239453),(13,1459212463857246217),(15,1072088114281993254781722206246),(16,1022569606016082725675769102377),(18,16979255381),(19,101165808402565),(21,4685936921013343674409),(22,8117414157133615939717),(23,11363748326797423681556),(24,13577375654783446548521),(25,123709353599109),(26,16711950505),(27,139649050722388),(32,1474612),(33,572010483016966175),(34,1013430876330262687),(35,172881056715544448323342363025822066294813),(36,11363649242107862032389),(39,855785096552194183),(40,4058770128960349405216),(41,122060220211335),(42,1139547610023706843),(45,4685743240939995136020),(46,1135044006570106920),(52,13208337187768711372841),(55,7563885733583007129735),(58,9335097462319027495081),(60,130302598029444),(63,495452590638014509),(66,136348636086288),(69,386578382959305066761281567924922548912145),(70,574473699875723473220919165060),(71,262466260059102798556430442500),(72,123709756268701),(75,16644890750),(77,1396198906136027189),(78,515044718053547153251739172996),(80,122106193731505510513287200),(84,103915459944500),(86,125909182669013),(88,33249444991014926211686420),(90,515045321926098099812703469702),(91,1148557009844699232),(92,673467491848248150193405566990),(94,15975159623998408925225),(98,136901815337012),(102,77078208492408342666543144),(103,572025879065452597),(104,111234309981779505667915821),(107,6936696433976968110220),(108,959366236768223379),(111,139102516387987),(114,314473646274736963220564008998),(117,309510399477413991901307330588),(121,968373436358566035),(122,999917329071726749),(123,75263454451676081902362709),(125,10537312308),(129,14295408692),(131,720662262109601938),(132,117108525670452),(134,1333122118241820708),(136,1148554259388358860),(137,9482639878714182238344),(138,14647106643980540108804),(139,117110270763172),(140,32644797613767974040444964),(143,1441205211233591313),(153,1116993323573371012),(154,9150553446643297149060),(156,8458022326779394266463513256206342),(157,963870386419851397),(158,1013431976244519057),(159,16912916604),(161,77380587534781989078606009),(170,17114791990),(171,139103590326441),(174,210560637960224),(176,38386863039906499495460884),(177,16912449632),(178,17114595424),(179,11363757346091440709661),(180,76169300279688057769386131),(181,68010157747890537482051728),(182,74960116002953724585811990),(183,1491011),(184,138546787311701),(185,5172564160201938812958670295548046),(186,421967749342211455522458759613479662010372),(188,4685936921015491215398),(189,314474552636983693281715281949),(190,1139547059999383758),(192,136349105791007),(196,1139537164662710374),(197,4685959440113609506864),(198,74961702850826717118029973),(199,105016045478050),(201,66800826099900788803485832),(202,4482878044082744748514611005898892),(203,175928370511889),(204,118209849327751),(210,139654621618239),(212,9798992004),(215,14906410421715883786269),(216,1148544912465322129),(217,1044958822367002760),(220,67103463518288104782012558),(222,96722367545348192760823837),(243,421967749017621098016838501415330152333316),(244,127558718464205),(245,70126184003809825900249221),(246,1945624866401779772),(247,1013411081765437587),(248,1013431975707672733),(249,14647097636781151133702),(251,17614238568165740544017971682778382365),(258,10773132750418941878276),(259,6490633543660572011995913401925661),(260,10773348927599370608644),(261,95119098552372),(267,8560320682279919001733),(269,1144037459110846549),(270,1026915284316102788),(271,136900472979496),(272,26125523834744543262775689672621798926481331822614),(274,1044958821762605192),(276,118208238616711),(281,262460819745340580137078677510),(282,11275468849),(287,614073572527660826513086087199),(288,4612172457768705663008),(289,74959230379077708758253597),(290,1035927981531660455),(291,1035927981732978822),(293,1153060608130375893),(294,1711436584051908637),(296,4686036005152478371862),(298,11437373169107428777991),(303,1013423726283423879),(308,175930249289745),(309,1032508491542867359161358131241),(310,1153045213960839328),(312,30527664611779644701933609),(313,101165808287765),(315,6288121436927327965241201230536757),(316,4686036001307275018281),(317,1013411083510341768),(318,102266259734690),(319,15369314437),(320,3689691126247949647876),(322,141304157642976),(323,4685936921015021396021),(324,11806488217657130016797),(325,59244043621148172366184581),(326,1153058408100069428),(327,1603350193733673028),(330,101165808476295),(331,918838238302544004),(332,11363865441278456307741),(333,1711436586065436741),(335,1783483730783207455),(336,136900472651816),(337,4612149944720518840373),(338,139102919499972),(339,14093884489946423287870),(340,14295867549),(341,819740898182479925),(343,1607818055877165076),(344,572025879401029680),(345,1153045214095073440),(348,127557309071505),(352,14906410421716219519008),(359,4685936921015491158054),(360,1441220604396478505),(361,15680295469787923480624),(363,13208337187768913027151),(365,562982392705581078),(368,1004404982089474194),(373,4686035992507624710161),(374,87421308928054),(376,103366442385460),(377,103366442254388),(378,101166076821556),(381,4686035991408582983709),(382,1616862093402497118),(383,932352885542494341),(387,1121489226619396246),(388,87971467542661),(390,101717107875892),(392,1720444883556851799),(394,4686036001307274739760),(396,7932996257091933094033),(397,1117016417612955807),(398,16711622708),(401,125908377272489),(403,4685968438513214160927),(404,9445746396616157536401),(405,140204712927451),(406,616558823884442592470029221943),(418,51177427936563469212387985891740778502),(419,11363757328498919055401),(421,87421308944516),(423,1139514621721690274),(424,1044962121035686024),(428,8191322731717904744593),(429,31133418771151371437858838),(430,138551150149807),(431,4686036000205011607600),(434,7637744768021773295752),(439,122115601665565293843791916),(442,1720444884026351671),(443,896317491655188616),(444,314473646274736963223181254703),(445,4612235513110284541984),(446,860288146021327007),(447,1148522919883980959),(449,17114792038),(450,123709756711093),(451,1616862093603823717),(452,828750303037939844),(453,4686036004055584063548),(456,103366442131508),(459,2287666511357552099350),(460,1745029),(461,17614360255194815450199064448174727207),(462,1711436585126035509),(463,1914090322020401200),(464,887298196832829572),(465,38388006882155357545037856),(468,628943061603883831368224251945),(470,1139528367697362984),(471,1720444884832075831),(477,11400650854581838192669),(478,1134999475543580712),(479,3984960646213588557860),(483,25994783133581884581265412),(484,118211393126535),(489,120410818715796),(490,85771571437601),(491,1720444883154100286),(493,1148538315798208669),(494,16913375373),(496,4611965271844411670550),(497,123709353992340),(498,8302034749398522790045),(500,9298203974170467344548),(505,88517128732700),(506,118209849499808),(508,7600977380114030616710),(509,14430101663),(510,959380530956247174),(512,963869836059918422),(513,100615448461398),(514,572025879065829446),(515,7464808180096620414036533072756777),(516,3726679182293311234077),(517,1445725305682976790),(518,114859316620748507757060116),(522,1144014372185038888),(523,9187437916595338584209),(526,16644497534),(528,208915598762037),(529,138555176222816),(530,38388006954236044078727216),(531,99515802632276),(534,1139533865390080096),(535,8301863595017074032776),(536,38388006936194704312893469),(537,262474421489161483201370275844),(540,1153061706366836926),(542,572013783833567273),(543,1076474674043977864),(544,140754468700373),(545,4058770141607283441705),(546,572017631386066966),(547,2535563671855190644012429787316228),(551,11275124776),(562,1008928926104912016),(564,15385147559110341468186),(567,572025875844210708),(573,71946615422696261450314445896686911492),(574,572013784034836511),(580,1387177408398270484),(584,2576175536713622981926657091674158),(586,37782916638933248909770774),(588,4564069586452262520522745436053544),(590,14765695028),(591,38386863039906499495591956),(595,15385147564608570753092),(597,1441220602986995729),(598,828761847910006929),(603,7859069662059672608808),(606,3579051190356397146141),(608,136903425769556),(609,274854729019061315146927759404),(611,1000287590490664064107285938198),(612,123709890871453),(614,14429782056),(615,15237582619218283118654),(619,8458220421366557723542089651462229),(620,6530426655509198405654),(623,11274993704),(625,1139536613564719249),(629,122408425186410819356295234),(637,314468205776475773916842106912),(641,1148541615004565708),(642,139103053717710),(647,4611933745546099154966),(649,1148554809277939869),(650,1860056471401062422),(651,1148554259388268703),(652,116559507628072),(653,1724948484660699196),(655,4686036001307275018300),(656,1144037465621446814),(657,12986944728738600034321),(658,118208171507857),(669,136899667083292),(671,9482770506741801934888),(680,886463599641382996314285588558),(683,11806488197314285658129),(685,828750302298750992),(686,1139528367697477686),(687,13577299091390624178253),(688,64381498721151131448672296),(694,4686035992507154948113),(696,4612172457767900258321),(698,136904499298358),(699,31133566412661804285370376),(701,38388006913697049423044639),(702,828761845627781181),(709,1445725307562344510),(719,572010482547023901),(720,563005482315620381),(721,14056914439506230026281),(722,1117016414928412831),(729,37783433336941040001228877),(731,572025878662783007),(732,4612240021110173220910),(733,1441220604396478512),(735,4685968442361035096095),(736,138554371571884),(737,4686036001304657494057),(743,314474552710761668426156384304),(744,7748194942240954539450896461873196),(747,1472735356159115308),(749,9445746396066267529375),(752,6267579042081335271672296522612780),(761,1878068121400131634),(772,136901614297140),(774,123709488152735),(775,1013427024684040328),(780,11806488217656794357777),(781,14020088513048997437500),(783,963863238788849750),(784,1008893187614048289),(787,9482765992151152566436),(795,123709689569486),(798,13577290084191100542993),(801,1441205211099373585),(809,1751936540138848260),(810,1441184868859109393),(811,1769950938648330244),(814,1751958533056086060),(815,1823994134176776196),(816,127557308653639),(817,9298280535363058737288),(818,15385147558008749203476),(819,12655038443398636167190),(820,3514653),(821,1445714860993806384),(824,76472859940697968619978892),(827,9998612718994336612418),(828,15237573608719084118071),(829,3318031),(830,3481873),(832,139104865665236),(833,1031427681043259561),(834,3318043),(835,119687567288493311217205314),(836,1117018060302491689),(837,4686036001304523235376),(839,3547421),(840,14295408774),(841,232751467765222564116929134614),(842,3547423),(843,1301598570319036460),(845,16644497510),(846,1878069769794920477),(847,1117016417478811854),(848,125906363785349),(849,21104030009140724628202379155176013868),(852,3449129),(853,3481897),(854,15906668685),(855,3547433),(856,2213857014314522877974),(857,2515281263158786803703400460992540),(858,1783483730447679532),(859,1819512527466643500),(861,14942340130748496445506),(863,9371909852130196578344),(864,3121461),(870,3137847),(873,3547447),(874,1711437685778587740),(880,3547457),(881,3252549),(885,1387155418031472669),(886,3318087),(887,97318457409577),(888,38387896273771601955577894),(890,14610298737421724516418),(891,3318105),(898,3416405),(899,15101239501),(900,3514709),(904,1026921882258161812),(910,1008886589873487968),(914,3514721),(918,3416421),(919,3449189),(924,3449191),(925,3481959),(933,33249445004553216239992870),(934,3481969),(937,1148557009912398008),(940,139103322153108),(944,716158662482231443),(945,51177427936563469212387987541813526534),(948,15790975927630359339028),(959,117110606332085),(960,136354073264332),(964,1144001726661034110),(975,11843372695856515293204),(980,4612068853535994019869),(986,11363649245956354228265),(990,175926021455889),(991,711649014467035166),(995,62871706577752443885592712),(996,83021986971678),(1006,136351724003460),(1009,125906229469331),(1010,563005482785480745),(1013,4686035992508094652447),(1014,136903493329060),(1018,1612358492500041798),(1022,1148557008503054549),(1024,563017030140674077),(1025,572017632325533727),(1029,68725651120160),(1041,4686036001304657494064),(1054,959367336615452819),(1058,1441205211233746973),(1059,1396163716932083743),(1070,208915598884909),(1075,13134545706772720951337),(1077,3210003715043230998548),(1082,136349240836228),(1092,1720444885033345118),(1099,14647034586384019038212),(1106,1819524075560099884),(1117,13208422760010325221414),(1124,15237582619218283315238),(1126,20771337609745775615891122542405337132),(1130,1441184869798633501),(1131,1153060607123431581),(1132,1720444885033271358),(1134,101165808377992),(1138,3383607),(1139,3416445),(1145,3383679),(1146,3137917),(1147,4686035992510107738141),(1148,954846142989500446),(1149,123709488226454),(1153,1013411081899655304),(1155,3416349),(1157,140754200363189),(1160,17181909161),(1164,3121473),(1166,12415565864),(1167,1135034664815665316),(1168,1720444882952609847),(1169,1153022671890858024),(1170,2892097),(1172,14130642861308592652320),(1175,14899929223),(1178,14294949909),(1180,4686036001307274739750),(1181,2629943),(1187,1139531116677685405),(1188,16711139414),(1190,1724939137671037008),(1191,33249297426084380673499177),(1192,819737051435286580),(1193,136349441753140),(1195,1143996227424780340),(1196,262470492037476332793191841836),(1197,959370087072440467),(1198,968383332164452484),(1200,2213848007116409045024),(1201,1396163716931960851),(1204,127557107761288),(1206,3416373),(1208,139100503318685),(1209,3137857),(1210,210560637861920),(1211,828761847977091205),(1212,68010268698575905854128144),(1214,125909182636167),(1217,3383655),(1221,123157718237224),(1223,6789158511834114195496),(1224,9371774739747355738166),(1225,703187724824897537175839735820),(1227,2287666511357753475104),(1230,3726512548006781517844),(1231,14020097521897922011165),(1232,1445688469291941908),(1233,87421241950353),(1234,175925887311904),(1237,3121463),(1238,1121512867863625780),(1239,136901613240372),(1240,1396185707164614694),(1242,13208337187768711438383),(1243,3726512548007385571366),(1245,136350113390724),(1246,11843278096073809510408),(1247,846777897163399315),(1248,968375087102427283),(1250,37782953658532082238308398),(1252,38387896201690914952200230),(1254,1135034664815788228),(1257,1387141674270367780),(1262,4685743240939995267094),(1263,1013424827337719824),(1266,1396185707164639270),(1267,122060220457095),(1270,1139511872942481555),(1272,2287666510258040471572),(1274,15369674899),(1275,1711436586065240109),(1277,136900472389672),(1278,11437445230550093045801),(1279,3547445),(1281,7859141737249185743005),(1283,13614134027244725207072),(1285,1333121018595975206),(1286,101167217877140),(1291,15237582613717973393446),(1292,1396163716931960863),(1294,4686035995257209282592),(1296,3023169),(1297,1720444885033345086),(1298,959367885767114885),(1300,4686036001307274641446),(1301,101165808459909),(1306,101165137297441),(1307,1396146124611698719),(1312,1441185969645813777),(1314,38388006945228844958466096),(1316,1720444885033271351),(1318,2287643989510319243286),(1319,120960574455877),(1321,2576128491667288936085707345477676),(1326,1720444884832018526),(1334,101167217770629),(1341,1153045213624926303),(1342,9445746396066401747101),(1345,1139511872942538909),(1346,1035944471051493460),(1347,14295793845),(1348,37783433354957087375491120),(1350,1013430327111630998),(1353,14020088513048594579485),(1354,1031425481885515909),(1355,1445725306757038142),(1356,38387195225416114324635665),(1358,38387195193889816616108063),(1362,66497856797758229383905413),(1363,1711437685778513980),(1371,38388006850629059836379167),(1372,1121496923267915924),(1373,1720444885033402430),(1374,1720444885033213983),(1375,1135007172124975158),(1376,1135033560404377661),(1377,139103322153141),(1378,4686035992507624718367),(1381,9445872501801958703285),(1382,421967749342159458715783104809592705564676),(1391,1396163717401862163),(1392,136354743525417),(1393,108202698242201285109932073),(1394,108202698242202934377373737),(1395,14093884489946423025695),(1396,936862535100989575),(1397,16980287693),(1405,4685743240939995267092),(1407,101167351988359),(1408,1711437685778587708),(1409,1711436584052031547),(1411,389327891109150983242244042177918649106438),(1412,140754468700269),(1414,136349979156614),(1415,118207567093831),(1417,14130701413602044952646),(1418,4686036001307274756144),(1420,31434358922440823179313160),(1423,4685968442362444513312),(1424,1139547059999326365),(1426,140754200338616),(1432,127008492937366),(1433,8560316187477793636484),(1436,127557309087889),(1437,31132127499066211769253910),(1441,1720444885033402462),(1443,959367886438203525),(1447,1396172513025081391),(1453,101165808386193),(1455,1139547610023633080),(1458,38388006895683748747452445),(1460,1657384043480358929),(1462,101165741252743),(1463,1720444883556876350),(1464,1720444883556900895),(1465,55617266180320333894156328),(1466,828750303037915283),(1467,101165808386183),(1470,15369732309),(1472,1603340847884836900),(1473,14765695109),(1474,67),(1475,68726255165481),(1476,1013411081765437588),(1480,1441205210763886623),(1481,16980287645),(1483,38388007008278688777617437),(1485,139102516387973),(1487,59243416400319521383055493),(1488,123709958094993),(1489,1013431976714281105),(1492,9150404814658904178836),(1493,1117016417478754461),(1494,15369674900),(1496,11363577188362316300317),(1499,1044962120297414791),(1506,1711436586065502237),(1511,140752589545631),(1515,1396185707164614678),(1516,1396185707164639254),(1518,1616862088905768998),(1523,1387141674270367764),(1524,14765695133),(1527,1711436585126027349),(1531,123709689569415),(1533,1441220604396478496),(1535,122060220711071),(1536,1148554259522642124),(1539,33551491928950896100589612),(1540,86871083065377),(1542,170978219360297),(1545,208915598770235),(1546,1139527816062607517),(1547,123705862897680),(1548,1387137825308483604),(1555,7010591510957521100935),(1556,1819512527802261548),(1566,13134568225872583925796),(1568,71946493676245762537683182017566621702),(1569,1819512527668027438),(1573,860288145685758111),(1576,1387164214124494893),(1578,13577272069241694453807),(1582,1013411083510341780),(1583,623991905946860888497117528197),(1585,1117016417277452433),(1588,547232367410432300073654222983),(1589,1117016417277452494),(1590,37782658519625305644335121),(1595,4612172453919945277469),(1597,2535563671855448907461402672087084),(1598,38388006895682650913603639),(1603,13577299091390355341329),(1606,1139547060267884750),(1609,1153060608197492941),(1610,1720444883556876319),(1617,8560316187473632854087),(1618,1071984270166843558),(1620,16644194441),(1622,4685896366076239069216),(1631,1387155418165714973),(1639,136904230830134),(1641,1720444883556818975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753174 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10217bc2f70081 0x41402042ef85de 0x3be0778040820b 0x10207fc0ff0081) (w 0x83c020410b8216 0xc3e1878040841f 0x1021a6c34d0081 0x85402042118422)) (q (w 0x86610c8040842b 0x102190c2df0641 0xd54020435386ae 0xd5e331804086ab) (w 0x1021e5ca870081 0xd3c0204541941a 0x15665368040869f 0x1022c6ca950081))) (q (q (w 0x2b2c02040f381e6 0x16d650180408b63 0x1022e9cac30081 0x1c440204427884e) (w 0xd7616f835c8bb3 0x10206cc0d90081 0x1fb402045df8fc6 0x17a64e080408bcf)) (q (w 0x102305c9770081 0x1a84020461791ae 0x18be4b880408c5b 0x10232cc6830081) (w 0x2a0c020415782ae 0x198e4df80408cb7 0x102336cc150081 0x27b402045a58b4a)))) (q (q (q (w 0x19d648580408ce7 0x2ea22bec57d0081 0x10bc02042df85be 0x19fe3bf8040885f) (w 0x102341c95b0081 0xe14020428b8516 0x19c63388040870b 0x10209fc13f0081)) (q (w 0xfd40204117822e 0x1006200804087eb 0x102256c4ad0081 0x2dcc02044d789ae) (w 0x222c2fb88848083 0x143e08d850e8d1b 0x1002350c2d51761 0x10060a5814f00e6))) (q (q (w 0x15462a685c50aa1 0x90235cc0f9173d 0x9444a46c58686 0x9a43ca46c78d1a) (w 0x1b463cf89a48d93 0x129a22bc4570c6d 0x2fbc63d8959074e 0xbda253c5a911ce)) (q (w 0x31ac2a5434d869a 0xace1598bab14fa 0xe8e1b982cb0745 0x159a31bc4ef1191) (w 0xe601c83dd87ba 0x10364b688e70819 0xf4447d8a8d001d 0x11dc1d0812f0acf))))) (q (q (q (q (w 0x1c1c5c180f1000e 0x3442eb43a188f2 0x1cbc3a6855106ea 0x1d943b3898311e6) (w 0x160436a83790ebe 0x34630985c50a9a 0x2eb41f3805307f9 0x233c06888b3076a)) (q (w 0x11fc461885711a2 0x22f42ff842b000e 0x17e428386030c0e 0x1c00984570012) (w 0x134426284d30946 0x109c0a540538742 0x3462ac82950712 0x182a0b8c02502e1))) (q (q (w 0xd24549437583c6 0xe862e5844686f3 0xe5a0cac195033d 0x2eb21fec2d50676) (w 0xdb4015442781fa 0x111e18e82f48057 0x20622ebc5fb1095 0x17dc44a80350056)) (q (w 0x175c2fa889d1126 0x146c51146e59132 0x17b45ee88ba8a37 0x1ba61b680e50dcf) (w 0x1b3c072873b1175 0x3961b689e50b8a 0x206411585851292 0x2c9418e85f7112a)))) (q (q (q (w 0x1bc2379c5fb1096 0x17142eb86f18456 0x226c44e86130b0a 0x206437986490c8e) (w 0x226437285f7112a 0x177c30f83568de7 0x212c324889b019e 0x164c2fd889d0c22)) (q (w 0x1b94379831f0bea 0xd5e44c85f7112a 0x244431a861d0c9a 0x252444c45df9132) (w 0x224a2efc5df0c3f 0x17d444e80f702ae 0x11ac44c85f7112a 0x1f343e4830682af))) (q (q (w 0xad43698276860f 0xc1c57388030ef2 0x12f444987ad04fe 0x25241b685c501ee) (w 0x17dc44a8597010e 0x22442358899063e 0x226c0ab82d506ae 0x18a433f40f78bbe)) (q (w 0xcb44494157893a 0x17d444e859700ea 0x177c44d80f710fe 0x226418f85f7112a) (w 0x1b5a07bc8990bae 0xd5c4488619142e 0x225407b88190456 0x16fa13bc8990bee)))))) (q (q (q (q (q (w 0x171407b881909ea 0x224444c85f7112a 0x22644a481bf06ae 0xc1e60388ba84ff) (w 0x2262196c33d132d 0x161444a44bd8bf6 0x3dc40c88990bee 0xb741e38ae28b7f)) (q (w 0x26c403280670bde 0x23944c185bf1632 0x186413b86d709e6 0x12f4425822b06da) (w 0x22442fb889510c2 0x1e3416281bf06ae 0x1f3407b881903ae 0x22642fa889d04fe))) (q (q (w 0x8ac072861e80cf 0x17dc44a84bd1096 0x161407b88191132 0x206444c85f7112a) (w 0xd6c425427781ee 0x156408784030f92 0x19c2fb88950802 0x224444c8277063a)) (q (w 0x3dc40c82c706ae 0x3de07d815080cf 0x139213bc1cd0da1 0xd2413b427f8832) (w 0xaec62a42778972 0x7de25481f68577 0x17142778a070bc9 0x1edc0e582c905bb)))) (q (q (q (w 0x209445388bd0f2a 0x46c526435780ce 0x2ba4009435b8456 0xed405684d117ee) (w 0x27d40d4807316fa 0x16245db40ad8732 0x141424d827e878f 0xf441e4848d07ce)) (q (w 0x273213fc073025e 0x165403a83230832 0x27d40d480ad04fe 0xed42138b7d0732) (w 0x10d428289cc80eb 0x2df420c83b507b2 0x141413b88ce8647 0x9de41287b7114e))) (q (q (w 0x1804122827502e5 0xaec19d808a82e7 0x1ca4391868f0e9a 0x72c46184f10a6e) (w 0x26ec0b980608117 0xd5c468808b0faa 0x116421b843b0f2a 0x209413b83ff0856)) (q (w 0x164445388bd0f6e 0x112419183eb0afe 0x2eb406d83cb170a 0x19c03983c70946) (w 0x27d40d480ad04fe 0xed42138b7d0732 0xf3413b408b80ea 0x22c1f783e70b22))))) (q (q (q (q (w 0x6a403980ad00ea 0x109c1da83cb13ea 0x2df45d680db0732 0x22e37084aa80eb) (w 0x27fc11682270689 0x188c39b876b0af2 0xd242e286130cca 0x72e2fa882482e7)) (q (w 0xcec48e81d701a1 0x10540cb838f0f06 0x3460e6846b0396 0x19fa122c5fb1049) (w 0xdcc304838f065e 0x7342fa88290b3e 0xf145834277904a 0x1de424586950786))) (q (q (w 0x17146698667088a 0x19ec10f836b0236 0xcfc16582bd0d6e 0x204446a8b910666) (w 0x20843e084f104ee 0x20940e685f7103e 0x76e0ed854484ef 0x207210ac21505ed)) (q (w 0x2e4c3d0427f80ea 0xc8e4948c948577 0x27fc2f0876b13ed 0x40c2b043338c26) (w 0x17ec0ec8811019e 0xd1641285f7103e 0xd1441481d90199 0x115c2a140cd904a)))) (q (q (q (w 0x19242698055068b 0x15641280cd0016 0x3361b5811b07f9 0x12740ef87a113f6) (w 0x20942668819037e 0x12621abc0550f82 0x8d425b83bd08c2 0x1b841b98327071e)) (q (w 0x133440c8abd0ef2 0x7144bc43b5904e 0x191c29f8829076a 0xd5c2a285470c92) (w 0xd5e02a87c1104a 0x57655e837302b9 0x5741dac1cb1051 0x209c0e184cd1032))) (q (q (w 0x134c26a87a1077a 0x15602a87c106ae 0x1de437080d104ed 0x20642fb881f16de) (w 0x206c26686bf1052 0x72c122841500aa 0x206c02e82bb104a 0x50a02ac82500aa)) (q (w 0x20945af864909a6 0x40c25640d180ea 0x65c19d8783063a 0x2e4c37087a1108a) (w 0xdb42908b6f0ef2 0x13342fb881f0c6a 0x2044412805509ce 0x209410f80d11036))))))) (q (q (q (q (q (q (w 0x2f62068c8250bf6 0x1dc436985f30902 0x105430988d90ef2 0x139c26688191052) (w 0x17dc40f854d00aa 0xb540688827104a 0x17ec14685f51022 0x31020a1c81d104a)) (q (w 0x1de411886d315be 0xcf416a8a491392 0x17ec1468811082a 0x207c40988290c26) (w 0x133440c88250bee 0x344413805509ce 0x20942fa81430a9e 0xa3c25b8a4e8287))) (q (q (w 0x1dc439685390a3e 0x191c414853f1686 0x139c02e881b0286 0x207c068882700aa) (w 0x15613f88250bee 0x247407d8b5b0469 0x77c40880cf0d16 0x1e84258881b0bf6)) (q (w 0x1dc44738aa7097e 0x34602a88171112 0xcf448e80fb05e5 0x3440a1c32f077a) (w 0x8ca068c61d104a 0x5c426f404b8096 0xed402a881701a2 0x3ec02040d1889e)))) (q (q (q (w 0x17ec40880cf123a 0x207c40b817103aa 0x209402e881b0bee 0x13f43e08055075a) (w 0x133440c81cb1052 0x6f42a2404181a2 0x188c3b586e103b2 0x1043d083bd097e)) (q (w 0x20a427e86130f82 0x209402e881b0396 0x133440c83ad02e2 0x15440b80d109ce) (w 0x17647b81708083 0x1462030c0af00c1 0x50c55340af80aa 0x128c52e877111ce))) (q (q (w 0x17dc40f80250082 0x5c4412821f0c26 0x263a020c055102e 0x17ec40880cf123a) (w 0x10427e87c103b2 0x87c2fb881f02e2 0x206c02a8817104a 0x10641282a1015e)) (q (w 0xaf41618335094d 0xeec37540558ee2 0x1c2423a85f10bd6 0x12fc55340af8ed2) (w 0x1914195834481a3 0x14043c041438a12 0xa5c03c8630837b 0x1e606480c108c2))))) (q (q (q (q (w 0x1762060c1c30199 0x1fd2066c103061e 0x2e4c34041cb85fa 0x23d455e41d58256) (w 0x24d4311421f9602 0x91632c8040846b 0x227213bc6150c35 0x18ea13fc88f004a)) (q (w 0x39c057428d929a 0x58619d8160815f 0xf9a133c2670081 0x10214bc41f0836) (w 0x3bc17a42118422 0x49409788748543 0xbf605288748577 0x2ddc0a880290351))) (q (q (w 0xd1603a88b28657 0x1021abc5590711 0x184c1bc407180e2 0x239c11a8be686f3) (w 0x1d4427423592da 0xd43f28040875b 0xd2425c8624806b 0x98e1318040876b)) (q (w 0x3e26e84cb001d 0x6521ddc5f71129 0x9bc054809301ae 0x7240e1877c8127) (w 0x1c740e6801481af 0x7340e3879a832b 0xf1e07d814a877b 0x3bc00a81c30f7d)))) (q (q (q (w 0x1dc3be43c981fe 0xf2e3cd87bf0392 0x71400a80770ef5 0x54409183cb0386) (w 0x560df814b16ee 0x1b42fd80d70f6d 0x541e4812d029e 0x2bfa00ac30f037e)) (q (w 0x6a2036c30f037e 0x1b462e80ff01de 0x312a00ac30f002a 0x28d2036c04f0a82) (w 0x5600a80fb061e 0x48c18785590351 0x560df8015025a 0x1efa06bc4671101))) (q (q (w 0x18821e4c71d038e 0xf2430583cb9812 0x6fc094812d0246 0xbd21e4c015061e) (w 0x6fc07f81470052 0x1c721e8c3c9061e 0x3ec0a3806d0ec2 0x52a036c007061e)) (q (w 0x51e0df83c9061e 0x3bc0cacb6d0329 0x1ebc0e4878f028e 0xc3c0df87cf00da) (w 0x1b61e883c9002a 0x3bc1de819507a9 0xf4400a830f01f6 0xc3c1e4806d146a)))))) (q (q (q (q (q (w 0x71c1e387ae80db 0x541e4806d0386 0x1ba00ac1bf061e 0x160416b406d83ba) (w 0x1de03b86b880df 0x105a034c58500d1 0x17dc0d24147862e 0x69619e857c832b)) (q (w 0x103216bc59d0985 0x7142ab43bd867a 0x33603a80cc878f 0x79a1d1c1c50745) (w 0x16ac20341e783f6 0xf462c085508793 0x131a057c349015d 0xc7c02043d585aa))) (q (q (w 0x1021ecc611063f 0x164c020420b8416 0x10062cb804087ff 0x102201c5950081) (w 0xb3402044078b1e 0x96e12d8040859b 0x102040c0810081 0x1ec0204087810e)) (q (w 0x83e107804080f7 0x102189c3130081 0x8dc020430d861a 0x8e611c8040846f) (w 0x10211dc23b0081 0x84c020420d841a 0x8f611e80408427 0x10212ec25d0081)))) (q (q (q (w 0x984020426584ca 0x876124821c8083 0xc82130c2490b31 0x16140b942498492) (w 0xc8604383ea82e7 0xfae46185f71171 0xd62206c4b10739 0x43c46884e30222)) (q (w 0xc0c5b888cf0f2a 0x1b4c4798bfb032e 0x20143a887470dc2 0x10561b582d5038e) (w 0x1ad40fa81f305cd 0xcc411182310082 0x2d3c51b82b50586 0x1b4c4ff8b91071e))) (q (q (w 0xdac16a81c70dc2 0x84c1dc807683e7 0x138c08883590576 0x10345b888cf11a2) (w 0x100c0f9876b0ef2 0x21cc4618805010e 0x27f449d8b9080ef 0x28da088c36b058e)) (q (w 0x178c36b856f11ca 0x114c1658b69032e 0x105408880770f2a 0x17fc340407786d6) (w 0x7ce467811188d6 0x317a160c9a10581 0x7aa1acc2130772 0x141c0de40038006))))) (q (q (q (q (w 0x234454e87d4837b 0x9743008133056a 0x13e11e804f0616 0x136065804d018d) (w 0x23740a7812d0351 0x7ae03881a8818f 0x48e09681230351 0x7aa096c1270695)) (q (w 0x11c4151434b80f6 0x4541ea42a388e6 0x16bc1eac6f50d76 0xcf431186250c2a) (w 0x79e1b181e6881b 0x8ac1b58c0d1431 0x2d3c0f3810c882b 0x2394355830112c6))) (q (q (w 0x8ac16a86bd0d86 0xc0615a804083cf 0x79220bc20f022d 0x10660a6814b0102) (w 0x133a20dc07b1449 0x107e4798b6f161e 0x229c2fb85811141 0x220447380d0884f)) (q (w 0x57408186d907e6 0x22ac1b6805b071e 0x3460df80db02ca 0xcf41a180fb0f5d) (w 0x53c2fc889101a2 0x229c2fd884d029a 0x52406d848881a3 0xcb436581bf12da)))) (q (q (q (w 0xc7c18e822b13fa 0xdb42fb88a101a2 0x22ac45385fb109a 0x93c4e940d182ca) (w 0xcf436589dd12da 0xdb418f831d13fa 0x8d406b85f2849f 0x2f6412886cb0ad6)) (q (w 0x22ac30982d5067a 0x3fc2c640d782ca 0x32b42098a52846b 0x287415f8495056e) (w 0xcbc59d82db0456 0xbd417981bf0422 0x1f3a128c36d02a2 0x1ebc440812700ba))) (q (q (w 0x34c07d81030352 0x224406b823504a2 0x344087824f0bf2 0x59445588a310ca) (w 0x17ec42685f71142 0x3464538427113e 0x34e03a85f90859 0x109c44f80d11152)) (q (w 0x2d1c06340d1914e 0x227c0158cce81af 0x22840b288ab01a6 0x34e45488a70bee) (w 0x55a11ac10f17ad 0x10b403a889f050e 0x184442685f91122 0x34c4c584010bf6)))))))) (q (q (q (q (q (q (q (w 0x22840b288ab1152 0xf62069c8a70bee 0x187432681578802 0x93e06988a702ca) (w 0x1bc2128c5fb114d 0x94442682b78b8a 0x3440698613049e 0x22ac45385f71142)) (q (w 0x83c17740d182ca 0x7d402040d381fe 0x25d431d424f8446 0xb6e20f86d6857f) (w 0x2dd21ecc5f9114d 0x1ebc1f9831d01f6 0xbac17d85cf0f9e 0x22043c7884d058a))) (q (q (w 0x20c03e85fb0e3a 0x22ac432807300ea 0x228444880d102ca 0x227c1ec88a70bee) (w 0x22a403a842c80e7 0x1ce1ec889f00e6 0x120c24385150d49 0x8ac2c1857704ae)) (q (w 0xb14041878e85d7 0x229c2fb88a105d6 0x22ac0398251109a 0x2244068806302ca) (w 0x1ce068808707b2 0x98a068c07b02a1 0xcca0b2c267048e 0x1a5c0e842478b8a)))) (q (q (q (w 0x3920e8c343066a 0x115a072c5850456 0x4a128c547098a 0x9442a442eb8a1a) (w 0x944286850284a3 0x82c178425184da 0x4a105c30d06aa 0x1340648095014e)) (q (w 0x118422d8012861b 0x321a186c30d0667 0x28ac06343d98596 0x31e0ef80870626) (w 0x3da1acc40306b1 0x21c48e80f783be 0x7641ab890287e7 0x98c02f816486af))) (q (q (w 0x109e4b4801280bf 0xd2a216c3090351 0xbda090c1510242 0x1bba082c105154a) (w 0x2a410a42ad855a 0x85615680c28153 0xe4a156c22b060d 0xd1a168c2d1002a)) (q (w 0xcdc581430785aa 0x2f619e80bc866f 0x1ec201821304cd 0x18e4017863e886b) (w 0x10de2ff88d0805f 0x172c4a6443b8bf2 0x18cc35d85a707ae 0x14a402d832f0142))))) (q (q (q (q (w 0x129425184710a62 0x11161b688c3095e 0x14943c0806d1619 0x1e543ea894707f6) (w 0x193c22281cf038e 0x10ec31a85f910ae 0x1b6303816f0a4e 0x10c1c7893b0001)) (q (w 0x93c173400186da 0xad436989ff13ca 0x6000805a849f 0x215a173c6031179) (w 0x11c4127443b8c0e 0xf5c2e58779163e 0x1294621895909d6 0xce41b682d5095e))) (q (q (w 0x14ac1cf424f8662 0x17341c98b1f0dba 0x21c2d3824f057a 0xdb4000832f0c66) (w 0x10ec43988c30946 0x11fc08888d10c9e 0x446036857f0a4e 0xc644a383fb084d)) (q (w 0x2143ca87d503aa 0x15fc08881cf038e 0x1b62fc800700da 0x17e40368b931115) (w 0x92c004813480db 0x1f545c1807515d6 0x10dc31a859f0c9e 0x1c44587b70a4e)))) (q (q (q (w 0x22f42c083448013 0x1edc25980088223 0x262fc806d0946 0x10da036c33d01d5) (w 0x147c45e40eb8086 0x139c28e860311a2 0x22cc07587d501ea 0xcf444587b700ea)) (q (w 0x2446784b10972 0x1d434440098bf2 0xabc43340eb9116 0x71c03640f583fa) (w 0x12c42fc80ea80db 0x3d41a240eb8012 0x2e4c3db833b074a 0x36c30188bd119e))) (q (q (w 0x128c445847908ee 0x2da207ac0eb0012 0x3d209ac7950e92 0x8a421641d588e2) (w 0xb9c23e84368453 0x2c2127c009058e 0x324c45940b19612 0x193c00985c50162)) (q (w 0x251c0f983fb11a2 0xb1c0ea824f0faa 0x233c00485270946 0x3d425987b701d6) (w 0x17ec424400985ce 0x262fc80088163 0x22d2075c5f5116d 0x62445040f580ea)))))) (q (q (q (q (q (w 0x239404d841e8313 0x104c359409b86da 0x7ce2c5838e83ab 0x170c34583730f89) (w 0x23740d4424f858e 0x21c5158199055f 0xc6607287a48333 0x1f1a19cc0531115)) (q (w 0xb2c042879503c2 0x6f458f8457056a 0x115a042c4e70a02 0x77c28585450122) (w 0x139c238849e83c3 0x78446887d506e6 0xca43258b931116 0x2445385090946))) (q (q (w 0x132194c5f9058e 0x2c3413782750dde 0x66c0cf80d505c2 0x7840ef8329065e) (w 0x2542808c630946 0x17e400488a7037a 0x96c02c8b38809b 0x53c06580c3016a)) (q (w 0x318c04a804d0102 0xaec280850703be 0x128c0f081bd000a 0x1362fc8009114e) (w 0xb2c58f85c505cd 0xdcc0268795038a 0x139c25181e10faa 0x24453850911a2)))) (q (q (q (w 0x13fc0ea404d8bf2 0x171464a85e3092e 0x16459888bc80b3 0x23cc3a68bd9021e) (w 0xe4c36b86dd11ca 0x2e8c3ca81c50596 0x18d41b9864b0c3a 0x1f540bb88731186)) (q (w 0x1514224854703c2 0x181c42b84a3009a 0x17e400488a703be 0xce2026c5f9086e) (w 0x5b202cc8cf097e 0x58205ac10f0262 0x1f541b981c309ce 0x1d6444540c38a16))) (q (q (w 0x10ea06ac0db01ce 0x1e52098c33b00b6 0x6fc0e4854508c6 0x128c06a80c30262) (w 0x17e4453804d0f6e 0x1343db80590012 0x35600485f9114e 0x354468814300b1)) (q (w 0x17e4453804d0f6e 0xa32004c4a30012 0x1734351404d8b8a 0x35603d82ba80b3) (w 0x24647d80910f01 0x10d42b182170b81 0x1ec1ac41318806 0x586003827c8287))))) (q (q (q (q (w 0x16d20b6c007069d 0x1c625419b800e 0x756003837e833f 0x25720c7c007031d) (w 0x10440474007800e 0x6140c38325003a 0xaf436c8669071e 0x2bc34e87690596)) (q (w 0xcec461880b0f52 0x3c41a5401d919e 0x13d45ff87d4811f 0x16bc156418589ce) (w 0xcdc311862504ee 0x27fc39b876b049a 0x21cc42b86a10d3a 0xa220f0c5850692))) (q (q (w 0x10dc19d809b0dae 0x10da04dc8bd0222 0x11fc04d888b0002 0x229c21d833b039a) (w 0x32fc44540018f6e 0x22cc36c807512da 0xcec0e68409134a 0x630180008137)) (q (w 0x30c6468ba10f29 0x16c46788fb0392 0x222c07380cf016a 0x421b833b00a6) (w 0x23543ea405b8f6e 0x16c45e83cf0c1a 0x222c65f896d0db2 0x1edc000833b00a6)))) (q (q (q (w 0x13d419140018876 0x3b41a5405b838e 0x18aa05ac14f0296 0x1e040768007052e) (w 0x251c0a483091642 0x30e0e9812b07f6 0x1ce403b83d11165 0x1dcc22585dd0dda)) (q (w 0x2dc402d88030142 0x1f540e384f50086 0x233c5c9888b0186 0x21c3038857019e) (w 0x4461800908fe 0x39421d40098b8a 0x234432780090087 0x2645e85ff114e))) (q (q (w 0x4ac28581f10121 0xc343ca405b83be 0x25a4042825b038a 0x1c2b3892f151a) (w 0xc2416f80ed161a 0xdac0ef8199010e 0x16c3ea80c710ae 0x22f42e280010012)) (q (w 0x1e540e287bc80ef 0x23940de86d71742 0x43c15d8bd7000a 0x234432584db00ee) (w 0xdac16a81df0566 0x16c3ea80c710ae 0x62ff80010012 0x445e804311a1))))))) (q (q (q (q (q (q (w 0x16e2000c6030bfe 0x2f40f640058856 0xe4a004c36d067a 0x1b040b3404385b6) (w 0x204112405b86f2 0x21602f832080ef 0x13ea000c5f90001 0x82048c4f5038e)) (q (w 0x26dc010c6a50662 0x8ac45b85ad1416 0x28616a80e50752 0x152c2a381e90635) (w 0xf0c27c81ca817b 0xc6c0ed40c38c26 0x2642de842881db 0x44633583948133))) (q (q (w 0xbf2030c3cd00c1 0x268c0dd80f10202 0xdb416a80468203 0x11c5c987b6808f) (w 0x230c43980751166 0x233c34088d109de 0x7ca0b3c0011132 0xcf43098c7d0a66)) (q (w 0x2344277836d02ce 0xb420b3c0011132 0x66630982c70b16 0x20f407e8ca90291) (w 0x6f60e981291116 0x3c57584a10f01 0x6b40d58b65119e 0x8f4030830b06c2)))) (q (q (q (w 0x5340a780f110ea 0x13bc18980870836 0x444c848f1116 0x23442cf87d50252) (w 0x4e2007c16710ae 0x30f4129840f045a 0x1cb40fe858310ce 0x1b6436d86a90d36)) (q (w 0x215c19d82c50c86 0x1d4459800f02ce 0x444c848f1116 0x268c06d899c80c3) (w 0x4a400780610f2a 0x73419d859f0faa 0x22cc0b3885711a2 0x2264247888b00ea))) (q (q (w 0x2e4c467400f8002 0x6f43ea85b700c3 0x123c445800f0f6e 0x2264468816710ae) (w 0x3144614400f8002 0x1b6408a896d07fa 0x73410386870d76 0x3c627684e905aa)) (q (w 0x3c435d80e30581 0x13b4274833b05aa 0x3c620388bc81c7 0x7d406e804102ea) (w 0x8042c082d68083 0xb544b0811100a2 0xe644dd405186c6 0x1e540eb8101022b))))) (q (q (q (q (w 0xff41b080510596 0x38c242852d0b56 0x230c43984e709da 0x22cc00088571132) (w 0x1aa028c33b00ea 0x2ec01e86530cde 0x14dc06e80b90306 0x25b433e872505ca)) (q (w 0x1b6436e86df0406 0xb2c229839512c2 0x145a01ec33b05aa 0xd8406481bb08be) (w 0x36c34889f1014a 0x5f45c184791376 0x75c16a800f06ca 0x5f41a8800280d7))) (q (q (w 0x156c23c89bb04b6 0x25b417280db1346 0x1ac15a83950db2 0x21c0d082d50002) (w 0x102035c79503ae 0xb940248223056a 0x7c422839513a6 0x1dac37086d313fe)) (q (w 0x12e42d4880b076a 0x14401e806b119e 0x226446188730676 0x22cc42b82d50002) (w 0x10fa00fc08700ea 0xedc1b086410872 0x1e0408789bb07c2 0xb7c46786510a2e)))) (q (q (q (w 0x2e4c15481d307b6 0x21c00f87b701fa 0x7e42b800f0a4e 0x26c5c380610f6d) (w 0x1d44598857003e 0x18c4356819c803f 0x3f4197815309c2 0x1edc1cb8693119e)) (q (w 0x3041b5811b0a1e 0x226400f87d509e2 0x1d442b82d50002 0x2db43488150803f) (w 0x26ec1db82fe8083 0xaa41ed82df0f02 0x1e543db87d501fa 0x6fc0e781cd038e))) (q (q (w 0x103200fc00f003e 0x12619e83951232 0x7c028c48f1115 0x3a00fc0011132) (w 0x4e2007c01f0c02 0xf245058259007e 0x1b7439686a90e9a 0xcec4d286d90db6)) (q (w 0x7f42c382c7039a 0x2f3c1368780803f 0x1e201fc1d90bb6 0xad41658795014a) (w 0x2e0c06d869115f6 0xfc32584d308f2 0x3043ea81d90676 0x229c00088990f6e)))))) (q (q (q (q (q (w 0x5c201fc8d1001e 0x21c01f888b00b6 0x215c000889911a2 0xef436c40618f6e) (w 0x1e5416f826901b6 0x7645c18ba11376 0x226442b80c10faa 0x2b445985a90002)) (q (w 0xfba035c00f114e 0x1e541db836504b6 0xb7c0a882691376 0x97c3b586910dc2) (w 0x128c34f853d073a 0x2b445985a900d6 0x233c043851104a2 0x3043ea81d9016e))) (q (q (w 0x444c88570f6e 0x1ae0078061114e 0x22cc3ca840300ed 0x742d483a50392) (w 0x39c25f8c77015e 0x2dc467806b1116 0x3043ea81d900c2 0x3c45388990f6e)) (q (w 0x76000885705aa 0x143a030c2cb0b75 0x3004467813d0302 0x77c0008899016e) (w 0x1ae00788a70552 0x124c49086f706dd 0x314403588d109fa 0x1b2c369896d0ef2)))) (q (q (q (w 0x22cc4dd87d5108e 0x222c05680330c1e 0x3c45388991186 0x50a019c00105aa) (w 0x834180406b81f2 0xd840ea80570b76 0x14440c681b7036a 0x25b436c846f11a2)) (q (w 0xb7c06d8b0d0912 0x77c201806b1376 0x5c4012800f114e 0x215c00e80870066) (w 0x1e5202bc0011132 0x6dc5d1836100c2 0x14441ce818d0946 0x27fc46886d90ed6))) (q (q (w 0x36c244846f077a 0x229c0ef885705be 0x26ac5eb4061801e 0xd74059406b9602) (w 0x1e041fc81b9005a 0x77c0f880451746 0xe72016c00f114e 0x11647383bd08e2)) (q (w 0x22f420385d51949 0x1dac4ff84890546 0xb425184c9073a 0xc14181822306c2) (w 0x234428880450d96 0x43c4dd812700d6 0x15c45985a900c2 0x9416a800f114e))))) (q (q (q (q (w 0x21c0198171067a 0x444c8857003a 0xe740028622805b 0x30045d184a30992) (w 0xaf446880cb012a 0x16ec55e8463056a 0x239c36b87790f2a 0x1b2c47286d3038a)) (q (w 0x1f54423836b0a1e 0xcc0b8833d005a 0x21cc00e81df010e 0x3c45380011132) (w 0x12fc057400590ae 0x317404780d6803b 0x1f52016c31303b2 0x1e5416581bf047e))) (q (q (w 0x1ff2019c0d703c6 0xcc20e4045815a 0x444c802d0676 0x31c3db80870626) (w 0xb6002800f114e 0x9ec3ea805d0839 0x31c3db8313010e 0x2264002800f114e)) (q (w 0x16016888b0002 0xee410981b30261 0x70c0ae402d8806 0x15e26986808067) (w 0x1861c689731575 0x1ae45980ad1115 0x229c00285a100b6 0xf7c01f4077801e)))) (q (q (q (w 0x1dc4678681054a 0x40ec854508ae 0x1edc468800f114e 0x1edc00088990486) (w 0x267405688b2807f 0x36c19d81c90d02 0x5ac65481490c96 0x4a42a3854508ae)) (q (w 0x229c002800103b2 0x22ca03bc795001e 0x222c2f680ad04e2 0xcec02e837303e6) (w 0x1f5427e80798382 0x229c01f885700ee 0x444c88d1001e 0x1edc00287950592))) (q (q (w 0x25b414c88b2807f 0x1a0436c80ad07c6 0x192c19d81c9072a 0x76418d845d0a96) (w 0xb2400788a70002 0x1f5203bc0050f2a 0xfc273807700f2 0x2264468800f114e)) (q (w 0x143ca82c90002 0x22c3b5403f8f6e 0x233c1a486130c46 0x1edc01f84a300ae) (w 0x3c45380050002 0xb7a01fc79511a2 0xa545158b0d1376 0x229c0ef80050492))))))))) (q (q (q (q (q (q (q (q (w 0x5c3404077801e 0x3c4538001119e 0x1fac03b87d480f3 0x2264468885700f2) (w 0x117418d408b8002 0x2f3c26485470a96 0x77c0de80250c96 0x3f43ee8106811f)) (q (w 0x26e3408b9b01be 0x1f5404d856d119d 0xfc0ef808b011e 0x229c00280011132) (w 0xfe3ca88d1001e 0x70c3ea8aeb01d9 0xcec13586d9134a 0x15c05688b315c2))) (q (q (w 0x118c00280010d02 0x1edc00788a7007e 0x16240b988bc80af 0xe941f383ef0782) (w 0x12fc3b4870908ea 0x2b4445846701ce 0x233c1a487e51166 0x230c43987b700ae)) (q (w 0x444c88d1000a 0x20c00788a708c6 0x23c045403f807e 0x3c45380011132) (w 0xdcc0cc4057807e 0x1f5427e87eb10ae 0x1401f807900ae 0xfe000889911a2)))) (q (q (q (w 0x2e1c02bc7a900d5 0x2dc46781c900d7 0xfc00788a703b2 0x1a02045c0050592) (w 0x229a022c8a7008a 0x11446781c100d6 0x14164808b0faa 0x1e54000800f007e)) (q (w 0x18040f040458f6e 0xe941f78589117a 0x22cc056888b003a 0x14445d084a3170e) (w 0x20c23187b7000a 0x1140f180b7119e 0x76007803f114e 0xb1c5c381c300ad))) (q (q (w 0x2dc467801d0faa 0x143db804503c6 0x7601f800f114e 0x7401f860100ed) (w 0x7142878154808b 0x1f5403c88990f2a 0x7401f8001008a 0x924139886a80af)) (q (w 0x14000889910ae 0x740ef8079067a 0x15c041800f114e 0x64a022c0450faa) (w 0xbfa035cb0d014e 0x1ac0a487dd0772 0x20c23181df0992 0x26410a80ca80d7))))) (q (q (q (q (w 0x2e8c60080950766 0x118c041804500d6 0x1e45c388b300ae 0x229c002801d03be) (w 0x102002c03f001e 0x3e0eb8081063e 0x44200ec00100cd 0x11342d58267056a)) (q (w 0x38c18f8401010e 0x22dc050833b0b02 0x216c447803700ea 0x5c427788c11196) (w 0x22b201fc5f702de 0x1b1c4608075008e 0x17dc0b780011172 0x3c3cc4041800a))) (q (q (w 0x223a007c88f0fb2 0x17dc07280a100ea 0x17dc02088be808b 0x2a5c1444041800a) (w 0x22da023c5c506da 0x223c0078075007a 0x1419d80c1008e 0x104022816f003a)) (q (w 0x74002803f02e2 0x1d1c1198636801f 0x2a641ec836706e2 0x1a440eb803b0f0e) (w 0xc176814d029e 0x1f14200831f010e 0x160403f859f003e 0x21242e283ad0556)))) (q (q (q (w 0x3c429885b10a2 0xfc0b885f70002 0x3e0e68005003a 0x3c00fc5f50009) (w 0xf603a88ac801f 0x3c01fc5fb0009 0x223c5d688b6801f 0x36c36c88e7133e)) (q (w 0xd243688b87134a 0x55c16387a90972 0x3c00f861d0c9a 0x1eea007c1cd000a) (w 0x1d43d885f5050e 0x43d681710f56 0x7e00285f70f66 0x1ecc06785f50f75))) (q (q (w 0x14ec002801f0bee 0x3e039800f000a 0x10c200fc4f91389 0x106004846f02fe) (w 0x14022c64902ad 0x1924269844080af 0x1de2fa827e80d7 0x1574363807981ca)) (q (w 0x17dc000805700d6 0x1400785270846 0x33c45b4057807e 0xf4056806b909e) (w 0x3c2fb85f5006a 0x1fe02b80050692 0x22142fa805b1181 0x1e2202dc5f710a2)))))) (q (q (q (q (q (w 0xc7c0438903005a 0x187406780c10fb2 0xbb4481408b8bea 0x21c016805d0f8a) (w 0x22c42d8849063e 0xb602d861d0bea 0x1ac045c64702ad 0x7401a805b005a)) (q (w 0xd24007800500fe 0x2302016c03f00ae 0xd645c88510082 0x223c46581e7197d) (w 0x1dc4017403f819e 0x17140b982470906 0x39c25f869d0f52 0xfc429884910b6))) (q (q (w 0xb1c0b78349006a 0x142fb801d0bea 0x17ec016805700fe 0x1b8c00d402d800a) (w 0x33c04587ba8037 0x1429d85f70f66 0x3e016800f00ae 0x17d43dd85fb0631)) (q (w 0x17dc01687b3001e 0x1164009400f800a 0x2f5c36682a6805b 0xbe2e282d506da) (w 0x2d201acb93001d 0x55a01fc1d30242 0x1060028035050a 0xa7a02bc1d31571)))) (q (q (q (w 0x47c12c88670036 0x1c8437086af0e5a 0x1f5c27885370e52 0x16b45f484a300ae) (w 0x73c22983bf0b56 0x19c0b881470f2e 0x161446382c70002 0x1407e85f7117e)) (q (w 0x3144010401b83fa 0xb540f3810d0f6a 0x3d40fe801b10b2 0x1cc01a88bf118e) (w 0x19c00785f70082 0x1da00dc001000a 0x22342fb86c7005e 0x403381710162))) (q (q (w 0x74c05a4021800a 0x84087811b0f96 0x5c4058800f063e 0x1e4002800100ce) (w 0x223436388810162 0x19c0b885f70036 0x1d6200dc001000a 0x9fa010c00b01fa)) (q (w 0x77c02280e50a26 0x2c0c480210162 0x19c0b8801b0a4e 0x3c00285f70002) (w 0x8609b81a88037 0x1dac36982551599 0x12d4466402f881a 0xcb4024836306d2))))) (q (q (q (q (w 0xd4299802e806b 0xc1c24489d303f6 0xcf416a822b03ce 0x15c3e8402f858e) (w 0x3c07e8075075a 0x10400d8b87000a 0x4033807309e2 0xbc2cd8240806b)) (q (w 0x13b401a85290a5e 0x40338073170a 0x6c5c3803d067a 0xd600285f70082) (w 0x22bc009842b005d 0x3f403a82a907a6 0xf40398b85001e 0x17dc020801b170e))) (q (q (w 0xf60008067000a 0x114c32a89250a6d 0x1e4425187d10796 0x1d40a38be900ae) (w 0xd401e83ad01fa 0x14020833d170e 0x5c039801b001e 0x28ac47c4035801e)) (q (w 0x1f2c0e9831f016a 0x171c1e1894e807b 0xf42c2802f0896 0x221c2fd884900da) (w 0x5dc00285f7110a 0x2e1400d8035001e 0x19c247800100ce 0xbb2017c00100e6)))) (q (q (q (w 0xc7c05a803f01f2 0x11ba01ec7c503be 0x21c428815101b6 0x17dc0ef80c7063e) (w 0xe8c4ef83ec807f 0xc7c04384fd06ee 0x100419e803d03be 0xf6063803f019e)) (q (w 0x36c3ec886b1321 0x28ac28981510712 0x77c18f8087016a 0x3c002801d007a) (w 0x7600d833d005e 0x17dc44280cf0161 0x18408e83a0807b 0x277425d80e101d2))) (q (q (w 0x2144004846f06da 0xcf42fb88b90bf6 0x10cc5894009858e 0xb6452985d103f6) (w 0xb9460c82e90bde 0x17142c28613048e 0xb1c411836706e2 0x294c234403f867a)) (q (w 0x56c2d78737007e 0xf1434284430ae6 0x17bc16c8763114a 0x17142c282e51832) (w 0x208c1b3837106e6 0xfe19e8247058e 0x2224188801f0061 0x1d7c3b388f30e9a))))))) (q (q (q (q (q (q (w 0x1084238803e803f 0xdc41b3801f154e 0xcf401e80091046 0x15e2004cb85058e) (w 0x7e21983d50b8e 0x7c1f884bb0819 0x11ec39e876b04ee 0xb8c24481fb01c2)) (q (w 0xb5411581e7068e 0x17ec465858510b6 0x13040ef85131182 0xb1c5c280670012) (w 0x17dc000833d003a 0x6c0078177000a 0x7ba000c02f006a 0x2bfc51581a90246))) (q (q (w 0x22aa002c1df062e 0xb2004c8910bfe 0xdf4132400f88be 0x93a00dc30b04c6) (w 0x448e401d957e 0x6a403d8164803f 0xbe05f8464805b 0x98c11c816d05e1)) (q (w 0x5b2018c00100e2 0x1ec06982630476 0xa8401881a9005a 0x25a401740318002) (w 0x98c02f89e707da 0x21c1fa802d04ce 0x84415086030806 0x19c00f85270002)))) (q (q (q (w 0xd60e687b2805f 0x1b9a01ec585056d 0x171401e822b0b0a 0x10630188bd007f) (w 0x226442b802f086e 0xbc03a8050805f 0x1262478066805f 0x7745bb860b0351)) (q (w 0xbc202bc00101f6 0x13bc21e82110c4e 0x17e43a9806704fe 0x403a85910cea) (w 0x26b409f80750d1a 0x2c9202dc00100ea 0x130429386350c9a 0x16c30e8075135a))) (q (q (w 0x2c9202dc001005e 0x17e4024405f850a 0xcaa024c02f00b6 0x16e000865b01f6) (w 0x1d42fc855d00bd 0x12401789af0a4e 0x5c4033402f8002 0x17e00082f48093)) (q (w 0xbda030c00105e5 0x4177406b8002 0x1de000810880db 0x3fa03cc00101dd) (w 0x4085407b8002 0x22e000820480ff 0x862047c0010411 0x41a940958002))))) (q (q (q (q (w 0x26e00083548133 0x2542050c0010939 0x44a940a58002 0x2b600089ae814f) (w 0x5b2057c0010a81 0x407940b38002 0x2de00085b0816b 0x156205cc0010335)) (q (w 0x41c840bb8002 0x30600080c4817f 0x362062c0010bb1 0x42f340c78002) (w 0x33e00085e88197 0xbc2069c0010c2d 0x431640d78002 0x376000862e81b3))) (q (q (w 0x169206fc0010cc5 0x433940e18002 0x396000867481c7 0x10ba073c00112ad) (w 0x433f40e98002 0x3be000868281db 0x40a079c0010515 0x433840f58002)) (q (w 0x3f6000813e81f3 0xfd207fc001022d 0x433641018002 0x42600085d28207) (w 0xe12085c00109ad 0x418741178002 0x47e000831c823b 0x3ea093c0010959)))) (q (q (q (w 0x41ba40fb8002 0x4c600084468253 0x84209bc0010699 0x404941398002) (w 0x4f6000820e8127 0x33200ac0010029 0x415040cd8002 0x50e0008244827f)) (q (w 0x3da0a3c00107e5 0x410540f78002 0x556000835682a7 0x2a20adc001082d) (w 0x408240a98002 0x100c4be802c8003 0xb609c801f027e 0x6da082c02f00e5))) (q (q (w 0x247c06b415d83aa 0x59600f813907fe 0x4b40d480790295 0x76405dc2950176) (w 0x58614e816082cf 0x12fc1a181c31439 0x180c016810482d7 0x239411a841e805b)) (q (w 0x17e4020416d86da 0x19241f44041805a 0xc7c308856501ae 0x4e403a888b0806) (w 0x7c043815481af 0x5ac3db41738faa 0x5c40b28173028e 0x35c0208067004a)))))) (q (q (q (q (q (w 0xfc34640d7820a 0xeec44c403f80ea 0x122c231866082eb 0x15b427e87950cce) (w 0x2f20bbc36d0236 0x5dc3ea8bcf1756 0x22f43db858903be 0xbec30e86350c96)) (q (w 0xf40ba8467058e 0x35c01f80490c26 0x1e4a05ec1050082 0x3dc3e980830ada) (w 0x17dc08f81df0176 0xbec05e85f70f66 0x184c01e8175058e 0x41406b803f0092))) (q (q (w 0xf4346403f8082 0xb60168066807b 0x1b642f688e71789 0x70c11184d88083) (w 0x1edc131826706d6 0x7c0a380870236 0x229c09c840302e6 0x52a016c02d005e)) (q (w 0x3ec0ef80f701aa 0x72452040bd803e 0x17d413f816481ab 0xfc01680750bf2) (w 0xdac0e18392805b 0xe61dc803881af 0x41644c803f086d 0x1a6404981610cb9)))) (q (q (q (w 0x640478149026e 0x43412b808303ea 0xd040e286ab0f2a 0x105459d86cf066a) (w 0x1f5408d836b1432 0x8ac16388c30a9e 0x23e0ef80fb0b0a 0x41c0af80a902b9)) (q (w 0xf74079409381f6 0x4b40a080950772 0x23c28880bb0126 0x26f4134408f83be) (w 0x268c0a4879500c6 0xa02031c1d9058e 0x258c0c384750112 0x16bc47289070e0a))) (q (q (w 0x7242b886d70db2 0xd0c25f846704d2 0x31a45d0408982e2 0xec044879508c6) (w 0x36c03c81450352 0x5c42a7812d00c6 0xee0ec80bb058e 0x1ec04a807d0071)) (q (w 0x10543ea85110076 0x161404787b70686 0xe601281710456 0x46c46a80410d61) (w 0xe0a01dc1710686 0x41444588d10072 0x1d4017803f00e6 0x1062fc8039805a))))) (q (q (q (q (w 0xcbc3dd80fb0181 0x17dc46084150076 0x18c0b387d880c7 0xfc08f8075111e) (w 0x104039803900ce 0xe42fa802d005e 0xe62fc8856805b 0x15740b2403f805a)) (q (w 0xb403a803f10ae 0xcbc06f80568083 0x15b412787a50f0e 0x2b42fa885b00ba) (w 0x214442480491096 0x1d401f88570bee 0xfe01687c50082 0x213442b80ad02cd))) (q (q (w 0xb601f802f005a 0x4e406c813f0351 0xb2017c02d0626 0x123c039403f8c0e) (w 0x13c0c7825c8083 0x3640178071047a 0x50c19783130272 0xb430288bd002a)) (q (w 0xb42fd803f1132 0xc9c0b88a84805f 0x543028075158a 0xb1c016803f00ce) (w 0x1074016402f805e 0xbe01685fb005e 0x1f5201fc03f00cd 0x13e247807301c2)))) (q (q (q (w 0x222a02bc11d02cd 0x13c016406380ea 0x17ec01f8063005e 0x4ac062402d805a) (w 0x6a2017c02d01ea 0x17a01fc0ef017e 0xfa027c07f027a 0xc2c11b823d0166)) (q (w 0xfe1898153033e 0x182031c01f0831 0x34203ac14b0322 0x49403081a90322) (w 0x28407a8075025e 0xe6415d4075803e 0x7c03a802f00c6 0xac173402f81ea))) (q (q (w 0xb44598857005e 0x226430388991116 0x2d407d8228805f 0x71c3db87d50256) (w 0x65a03ac1bf039a 0x5343ca810f0816 0x2261b680fb03ba 0x23e016801f016d)) (q (w 0x23c197804705cd 0x2243db816b01fa 0x24400f80870202 0x229c45987d509ea) (w 0x11e01686350c9e 0xb2c599804301e1 0x1e403d8795000e 0x21c05d814d03ae)))))))) (q (q (q (q (q (q (w 0x1e016812b003e 0x13ec45e83cf0309 0x11ac02380070056 0x229c03a836d1166) (w 0x16041734007805a 0xb44598857000e 0x1e44c8607005e 0x6a403f813d00d9)) (q (w 0x17e4033402f81de 0x171411586e88087 0x19c2fc8006808f 0x1e601688b2800f) (w 0xfe091803f00c5 0xc4c11b83810615 0xc4c11e8c2680ff 0x18431480a08113))) (q (q (w 0x2c2047c40101ca 0xe6410e4091891e 0x56433b40938522 0x1f540d381a30146) (w 0x157c1ec8795024e 0x1a5439c874d00de 0x8bc3bc87730eea 0x17140bc8b6f0462)) (q (w 0xbe40b784ef0b02 0x1be0e688c306da 0xd4415c83b10025 0x4f44dd81e5001e) (w 0x1bc45e84070062 0x21c0a8814d021e 0x92c07a807905f2 0x40c3db86350c9e)))) (q (q (q (w 0xb400380fd003e 0x1edc0e684fa801f 0x1e400780d30b0e 0x193c00384ef01fa) (w 0x1c0b8888b0c6a 0x3d406e803e801f 0x215c189804f01fa 0x9840014031801e)) (q (w 0x1a6c016847f0ad2 0x474057821d0052 0xc401680f501fe 0x222c003800f10ae) (w 0xe2a007c00702e2 0x13bc1b68029834a 0x1e400f85a908d6 0x332018c00f000e))) (q (q (w 0xc442b815b0246 0x1dd429a82d28063 0x13bc52482c709f6 0x1c03c802d15c2) (w 0xa201fc031001e 0x215c45e811d032a 0x9e42d4846b0c6a 0xc401f84ef00f2)) (q (w 0x1c028800f000e 0x3d421e808e801f 0xb42fb88ad023e 0xc7c07a808e8053) (w 0x100404383ec8063 0x1be018800e807f 0x161c015803509f5 0x3f45c9802900de))))) (q (q (q (q (w 0x3c2fb800709de 0xd601685748053 0xcfc11386950441 0x2dc454e81790ef2) (w 0x5343e2810f06e6 0x114c3c38083024e 0x141416e842b089a 0xb1c0e684790946)) (q (w 0x17ec42988510f4a 0x2e4c2fb84ef01ea 0xd40568b850b0e 0x1c01480fd0062) (w 0x24c0304029801e 0x55c08f80f50262 0x1874326800f005a 0x1fd2014c6350052))) (q (q (w 0x98c39c813d1946 0x2dbc04382230ee6 0x220c277836d059e 0x1243468401063e) (w 0xa4003847f001e 0x3c02480b1005a 0xc6014800708fe 0x1a34018843d0161)) (q (w 0x1c277847f0092 0x3a018c029001e 0xc430e864d02ae 0x123c01e40358c6a) (w 0xc43098029000e 0x3c0148091006a 0x52a003c073000e 0x8403f400f8242)))) (q (q (q (w 0x8602780b9107a 0x7aa014c1df00b5 0x33c013c14f004e 0xc600f81d90256) (w 0x28201ac2bb0299 0x70c4458a1d0946 0x1f543db816b0686 0xf60038031017a)) (q (w 0x1a02dc0fb1711 0x3d4007406f828e 0x1dc3db400f83b2 0x186197834300c2) (w 0x6e11e80710035 0x6a40578169018d 0xbe027802f0d22 0x1eda038c2930439))) (q (q (w 0x5c03087d50066 0xce08e800700ae 0x84099801b005d 0x1c4035401b809e) (w 0x3ec0ef80f90002 0x1c26d8099003e 0x212a000c02d01fa 0xa400340398072)) (q (w 0x1edc07e800101c6 0xa617380668003 0x7c5708039008e 0x17b40b64039805a) (w 0xb2c06b82bf0dae 0x19c08081e30f2a 0x17140e18373000e 0xa442b80790b02)))))) (q (q (q (q (w 0x63ea80010072 0x1c45e83cf0c19 0x7c570804700ce 0x1c00081d90176) (w 0xaca000c857005a 0x192c00387b703be 0xf2014c6350c3a 0xa41a188b3001a)) (q (w 0x215c0008067005a 0x430380668003 0x213c02388ac8003 0x2b041af400d805a) (w 0x2014c2c7008e 0x1ec06840018086 0x9e06780270576 0x22b4441836d172d))) (q (q (w 0xb4309884f0f62 0x1b5460980588073 0x23cc4738abb10ba 0x16a430986d70db2) (w 0x2124023868c807b 0x197434c808a808f 0x22b42c2800c80af 0x3601688b30bee)) (q (w 0x78c19980810191 0x69c15a8791013e 0x70c08d8ab7078e 0x1ec43e8834309fa) (w 0x400b8117001e 0x288c3bc86950dc2 0x1c18f8b5f0016 0xdb445985f7115a)))) (q (q (q (w 0xb4427800d005a 0x1c608480068017 0x155437f80230cad 0x1cb422a8adf051e) (w 0x1dc416585b30da6 0xebc58a804d0ef2 0x184c003852706da 0x15342e280c30b52)) (q (w 0x8e0008405078a 0x2940438113007d 0xf0401188571246 0x2c235816f080a) (w 0x1c293807102c6 0x87c3e9403f803e 0x17dc00b800f1582 0x1c29381630002))) (w 0x4d803e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040470),(1,8560325195777566638213),(2,136904298651805),(3,1835135),(4,123153758814294),(5,117110203211876),(6,100064081772585),(7,1013427026496053288),(8,126038375674401963039825980),(9,14631420108),(10,1499169),(11,15101239453),(13,623996741760896383647204237352),(14,5111617878052846656209499451736105),(15,1515560),(16,7859141738347690696744),(17,38388006927213896558723127),(18,16979255381),(19,1117010917437210664),(20,5111736719691085222733555765272617),(21,572013784303329321),(22,229),(23,623986161888844114790553010216),(24,123709487833128),(25,9150544427894405308503),(26,9150553435644825239684),(27,139649050722388),(28,69521056867069333007736932),(29,391859900516655133),(30,794795893228150356480465846334),(31,7859132700358418948136),(32,15033098325),(33,2039894),(34,139104932864040),(35,7822239212210999689257),(36,14362312789),(37,262464748901864310168371920935),(38,76171514073606891827404840),(39,117110337478696),(40,136353669718103),(41,15101255893),(42,63639325861878028000508506797528031281),(43,32038674249289998237212676),(44,2576175538225186111841110736715820),(45,123707407442070),(46,572004987136368669),(47,12349374612),(48,1117009817925296189),(49,8264852999534978170920),(51,1753174),(52,1612345298024521769),(53,12617810068),(54,103366442385556),(55,10537132072),(56,16980287615),(57,1835104),(58,136353871044641),(60,2031716),(64,9731907624),(66,574473698694996728022884745256),(67,1122344),(68,855784545185751080),(70,574473699875723473220919165060),(75,16644890750),(77,16980091053),(78,515044718053547153251739172996),(80,1802453),(83,16644218964),(89,16980091054),(94,1117016417075699752),(97,4686036001307274960975),(101,16711852196),(106,1441185969645789201),(107,1441182120549802013),(115,139647976980564),(116,1013411081765437576),(117,136904499511396),(118,14295728312),(122,1745045),(123,123707407442056),(125,1286293),(126,2064508),(127,14295687332),(129,139102516609181),(132,16980386005),(133,1032497608812508675160738111573),(134,1333122118241820708),(136,3984965138267001716768),(138,136353737334935),(139,15101288661),(140,32644797613767974040444964),(142,1515703),(143,2039993),(145,12282159236),(148,123707407343749),(150,10671546500),(153,1116993323573371012),(154,15348808041206020636769),(157,963870386419851397),(163,15100780584),(170,123707407458440),(171,17181909032),(177,16912449632),(179,15101001887),(183,1491011),(184,8322211925),(185,136354541666334),(189,314474552636983693281715281949),(190,1139547059999383758),(197,4685959440113609506864),(203,175928370511889),(215,14906410421715883786269),(216,1148544912465322129),(232,2535563672761257684329552113025040),(251,2150175606465101724096830399414301),(269,1144037459110846549),(271,4686036000206823587871),(304,1117020816129425449),(308,175930249289745),(316,4686036001307275018281),(327,1603350193733673028),(333,1711436586065436741),(343,828750301494296708),(344,572025879401029680),(358,97318524297256),(373,1148541615004664012),(393,12416639016),(394,4686036001307274739760),(399,16711622696),(429,255041944517008944324290019359),(431,4686036000205011607600),(445,4612235513110284541984),(449,17114792038),(451,1616862093603823717),(460,1745029),(461,17614360255194815450199064448174727207),(498,8302034749398522790045),(501,876646),(512,16712015912),(514,572025879065829446),(515,15638257704),(522,3800421125340789022751),(526,16644497534),(530,38388006954236044078727216),(539,16644759678),(555,15101280465),(584,2576175536713622981926657091674158),(586,37782916638933248909770774),(595,567611759361752436411184634296069907660844),(608,136903425769556),(653,4686036001307274756156),(655,4686036001307275018300),(657,12986944728738600034321),(698,136904499298358),(701,38388006913697049423044639),(721,14056914439506230026281),(798,13577290084191100542993),(815,1823994134176776196),(828,15237573608719084118071),(839,3547421),(845,16644497510),(855,3547433),(856,2213857014314522877974),(858,1783483730447679532),(866,4612172457767430520861),(868,1441288229865103389),(873,3547447),(880,3547457),(899,15101239501),(918,3416421),(919,3449189),(933,33249445004553216239992870),(940,139103322153108),(1024,563017030140674077),(1099,14647034586384019038212),(1180,4686036001307274739750),(1201,1396163716931960851),(1217,3383655),(1225,703187724824897537175839735820),(1233,87421241950353),(1234,175925887311904),(1242,13208337187768711438383),(1296,3023169),(1300,4686036001307274641446),(1314,38388006945228844958466096),(1316,1720444885033271351),(1326,1720444884832018526),(1341,1153045213624926303),(1348,37783433354957087375491120),(1375,1135007172124975158),(1376,1135033560404377661),(1392,136354743525417),(1394,108202698242202934377373737),(1437,31132127499066211769253910),(1455,1139547610023633080),(1460,1657384043480358929),(1462,101165741252743),(1472,1603340847884836900),(1481,16980287645),(1545,208915598770235),(1547,123705862897680),(1590,37782658519625305644335121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753174 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1edc0e1817b10ad 0x400780170faa 0x149c03881630016 0xfa03bc01f000e) (w 0x2c03b804d0b02 0x5c003403f80e2 0x8e2c08022809b 0xd7c1a180170f6d)) (q (w 0x149c42b807102c6 0xfc16380070016 0x59c00e885080e3 0x2d7c0b1804d0052) (w 0x149c03885f7023e 0x2c01f8587000e 0x1a414d84908017 0x62c13c83150b46))) (q (q (w 0x21442e2854d070e 0x114445401d90a6 0x1c293817102c6 0x1740b940298002) (w 0x1c445806f0f6e 0xaba01fc00b0002 0x305c040812916da 0x17406a87d30f26)) (q (w 0x22143d98ac1007a 0x1c1b6802307d6 0xa430e801f0002 0xb0c02540238bee) (w 0xc5449c837106ce 0x214455f84050a36 0x1bc01c802310a6 0xa430e803f0bee)))) (q (q (q (w 0x2922011c00b02de 0x2a243b8844914f6 0x172c02c81bf094e 0x10941c983410b9a) (w 0x192c1b6835f007a 0x5bc31a88c310ae 0x1c1588613004a 0x11c0b885a9058e)) (q (w 0x34000800b0b0e 0x5bc00e40298046 0x5c42d48613058e 0x40058587008e) (w 0xa42fb8023001a 0x124422881d0803b 0x2a241c987711492 0x16401e84a70af6))) (q (q (w 0xfac1a085cd0b96 0xdb4015835f084a 0x184c2d482b1003a 0x342c3804702e2) (w 0x149c0058023058e 0x2e0b78001000e 0x58c0b881091115 0x3600080070a4e)) (q (w 0x22f404483610a35 0x840998407005e 0x18410f87d50036 0x3430e88b30002) (w 0xb40058313009e 0x297402a8a448037 0x21cc46184fd0a3e 0x406185a90c26))))) (q (q (q (q (w 0xb44598581001a 0x6c445800702e6 0x2003c00b0d36 0x6e006800b0066) (w 0x62c27b83a70735 0x413c84051452 0xdec00d888b1186 0xac4309800b002a)) (q (w 0x342d48007058e 0x2c34d802d1166 0x3b2000c00b0bf6 0x10dc0334007803e) (w 0x5f4050400b8002 0x1164055809c801b 0x26c166800d07ee 0x79409d80070166))) (q (q (w 0x11fc043815100c6 0x40c005846b014e 0x3f40538759003e 0x4540a6400788d6) (w 0x11ac053801f010e 0x122003c0070037 0x4003888b086e 0x3d41cc8034800f)) (q (w 0x7740858134803b 0x15a010c5a901f6 0x11cc33c89930506 0xa3c5c083ab08da) (w 0x1a3c4c1872f136a 0x18943b5875f0eca 0x153401087b70686 0x16a425888571186)))) (q (q (q (w 0x222c2c08079000e 0x21c03a8027003a 0x7644c801f00f2 0x14c44584bf18d9) (w 0x70c42b836b0686 0x2f43db80310faa 0x2401381e30f2a 0x1c00f8899003a)) (q (w 0x2002004c00100f2 0x28840cb401d8bda 0x1e542c085a916d2 0xdac003807903ba) (w 0x8642b801b0faa 0x1edc1a1801d0d61 0x54408d836b0042 0x3d400d80870faa))) (q (q (w 0x215c004800700a2 0x16a424a401b803e 0x1f5408d836b0386 0xd0c00f8857001e) (w 0x6c03981470f6e 0x1e00380790012 0x1c445803b02e5 0x6c03981470f6e)) (q (w 0x420e88570012 0xdc073805e800f 0x22f2004c001003e 0x1e0008007012e) (w 0x423580370195 0x6e0218006801f 0x7600080e70299 0x7e00080e90435)))))) (q (q (q (q (q (w 0x100418f85f70109 0x154c2aa83a503ea 0xd0c31287650e5e 0x16a400f87bb097e) (w 0x153418f801d0092 0x1c2fb88c10b02 0x400d847f116e 0x3c447401d805a)) (q (w 0x55409d808c801f 0x9420081570c9a 0xc7c00e800908d6 0x6c23f80070bee) (w 0x1c2fa8087005a 0x1b2003c0070bf6 0x445c0832f03ea 0x197a004c5a90e5a))) (q (q (w 0xdac1ad401b80ca 0xbac1f2401d800e 0x77c08b870708ae 0x223c01b80fe803f) (w 0x400740218002 0x4b2007c00111a2 0x71c00e40038006 0x95c00c801a803b)) (q (w 0x1abc0d78963021a 0x8ac16386e10da6 0xd8c0fb4019800e 0x121c2d685231676) (w 0x2b944da863d0906 0x64394873d0ea2 0x1c0e6854d058e 0x20c00189a28033)))) (q (q (q (w 0x643ca400381ea 0x1f545c987b70006 0xb1c45e8261003a 0x10ac45988c315c2) (w 0x17f40168007001a 0x444197806a801b 0xc3ca8453039e 0x7408c87d503ea)) (q (w 0x3d416388bd04c2 0x1c45985a915c2 0x3407e85fd005a 0x362fa806700e6) (w 0x5bc00685f510ad 0x22b2006c00f0bfe 0x2b842c385850bee 0x82007c02d000e))) (q (q (w 0x222a006c00d0c02 0x400680198982 0x1f6436c80d6801b 0x5c0b380090f76) (w 0x17dc08f80fd1182 0x216c07388d10eb2 0xb1c00788b70042 0x26003802d0002)) (q (w 0x1b2200bc10901f9 0x443ea86d90006 0x98442b8343082a 0x7c30088b30f6e) (w 0x14c00780f50bea 0x5c01680070ad2 0x3402980670012 0x1e540d887d48007))))) (q (q (q (q (w 0x1b644d282690386 0x22f400983430022 0x1c1c00f88b30f6e 0x3c07a81170bea) (w 0x5c001802d000e 0x400c800d0012 0x2600088d08007 0xc453848f0015)) (q (w 0x362ff80088017 0x258c12b889715c9 0x1ad436586a70e6e 0x4640fc81ff094e) (w 0x8ac3a585c90b8e 0x1c00785a90a9a 0x19e43af400f8006 0x119c2a6800f1826))) (q (q (w 0xc00385a9058e 0x21cc42b8383001f 0x12401688c31166 0x48a008c0031132) (w 0x47407b805b00fa 0x12fc36240138022 0x16a400987b7002f 0x340248011002a)) (q (w 0x1c00580091166 0x17e4004c02d0006 0x2c02080668017 0x10c004400d8006) (w 0xb407580088023 0x232c00740138002 0x5bc00580110092 0xc000801305f2)))) (q (q (w 0x2302007c0090bea 0x242fb800f0bea 0x15d4004400f8002 0x5c0244011805a) (w 0x1e00180070016 0x5400380050f75 0x2c024885b0b52 0x3c004800d0022)) (w 0x242fa80030002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h60 h64 h76 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753174 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,(R u101 Z1898 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u76 Z184 76),Z4115,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1078 21),(R u44 Z2174 44),Z3427⟩,⟨(R u76 Z500 76),(R (R Z1363 u28 28) u59 59),Z2409,Z3694⟩,⟨Z687,Z1596,(R u56 Z2648 56),Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z934,(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z309,Z4134,Z309,Z309⟩,(R u21 Z1131 21),(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨(R u76 Z539 76),(R Z1442 u96 96),Z2431,Z3759⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3943⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,(R u101 Z1997 101),(R Z3261 u125 125)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1194,Z2349,Z3566⟩,⟨(R u76 Z599 76),(R u32 Z1515 32),Z2481,Z3817⟩,⟨Z779,Z1765,(R Z2803 u120 120),Z3963⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,Z1038,Z2052,Z3327⟩,⟨Z469,Z1305,Z2374,Z3619⟩,⟨Z647,Z1553,(R (R Z2589 u113 113) u122 122),Z3874⟩,⟨Z818,(R u100 Z1860 100),(R (R u56 Z2881 56) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,(R u37 Z1907 37),(R u123 Z3083 123)⟩,⟨⟨Z258,Z4119,Z258,Z258⟩,(R u85 Z1103 85),Z2188,Z3452⟩,⟨Z504,(R Z1367 u59 59),Z2414,Z3713⟩,⟨Z698,(R u32 Z1609 32),(R u100 Z2676 100),Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1957,Z3200⟩,⟨⟨Z335,Z4139,Z335,Z335⟩,(R u85 Z1156 85),Z2333,Z3510⟩,⟨(R u76 Z544 76),(R u85 Z1481 85),(R u44 Z2436 44),Z3764⟩,⟨Z751,Z1730,(R u56 Z2764 56),Z3948⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,Z2011,Z3302⟩,⟨⟨Z404,Z4159,Z404,Z404⟩,(R u56 Z1201 56),Z2359,Z3572⟩,⟨(R (R u76 Z613 76) u108 108),Z1519,(R Z2486 u108 108),Z3827⟩,⟨(R u32 Z791 32),(R u100 Z1796 100),(R u56 Z2813 56),Z3968⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4087,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),Z3337⟩,⟨Z479,(R (R Z1314 u28 28) u58 58),Z2383,Z3641⟩,⟨Z656,(R u32 Z1558 32),Z2594,Z3878⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1867 100),(R u57 Z2923 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u37 Z1912 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z284,Z4124,Z284,Z284⟩,(R u85 Z1107 85),(R (R u44 (R (R Z2247 u12 12) u36 36) 44) u60 60),Z3460⟩,⟨Z524,Z1424,Z2418,Z3724⟩,⟨Z713,(R (R u32 Z1630 32) u64 64),(R u100 Z2687 100),Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,(R u37 Z1972 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z346,Z4143,Z346,Z346⟩,(R u85 Z1167 85),Z2341,Z3517⟩,⟨(R u76 Z548 76),(R u32 Z1501 32),(R u44 Z2446 44),Z3780⟩,⟨Z763,(R u100 Z1749 100),(R u56 Z2768 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),(R u56 Z2027 56),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u1 Z411 1),(R Z4166 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1230 u96 96) u120 120),Z2366,Z3578⟩,⟨(R (R u76 Z617 76) u108 108),Z1536,Z2560,Z3832⟩,⟨(R Z799 u12 12),(R u100 Z1800 100),Z2824,Z3973⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4092,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1064 85),(R u44 Z2130 44),Z3357⟩,⟨(R u76 Z489 76),(R (R Z1336 u89 89) u122 122),Z2389,Z3661⟩,⟨(R Z668 u69 69),(R u32 Z1562 32),Z2604,Z3882⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),(R u57 Z2928 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨Z293,(R Z4130 u60 60),Z293,Z293⟩,(R u85 Z1111 85),Z2299,Z3488⟩,⟨Z530,(R u76 Z1434 76),Z2425,Z3735⟩,⟨Z720,(R u37 (R u1 Z1666 1) 37),(R Z2695 u120 120),Z3917⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z968,(R u101 Z1987 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z377,Z4148,Z377,Z377⟩,Z1188,Z2345,Z3525⟩,⟨Z556,(R u32 Z1511 32),Z2464,Z3787⟩,⟨Z774,(R u100 Z1754 100),Z2796,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),(R u100 Z2044 100),Z3321⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1245 57),Z2370,Z3615⟩,⟨Z622,Z1546,(R Z2567 u58 58),Z3861⟩,⟨(R u76 Z810 76),(R u100 Z1850 100),(R Z2856 u120 120),Z3980⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4100,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1069 85),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3385⟩,⟨(R u76 Z496 76),Z1341,Z2399,Z3668⟩,⟨Z678,Z1571,(R Z2619 u59 59),Z3886⟩,⟨Z896,(R u101 Z1890 101),(R u123 (R u121 Z3028 121) 123),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4116,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1082 21),(R u44 Z2175 44),Z3441⟩,⟨(R u76 Z501 76),(R (R Z1364 u28 28) u59 59),Z2411,Z3707⟩,⟨Z689,Z1599,Z2651,Z3900⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4135,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),Z2329,Z3505⟩,⟨(R u76 Z541 76),(R u21 Z1449 21),Z2433,Z3761⟩,⟨Z747,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3944⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4049,(R u1 Z99 1),(R u1 Z99 1)⟩,Z983,(R u101 Z1998 101),Z3291⟩,⟨⟨Z401,(R Z4156 u60 60),Z401,Z401⟩,(R u56 (R u32 Z1197 32) 56),Z2353,Z3568⟩,⟨(R u76 Z603 76),(R u32 Z1516 32),(R Z2482 u108 108),Z3823⟩,⟨(R u32 Z780 32),Z1782,Z2806,Z3964⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1039,(R u100 Z2055 100),Z3328⟩,⟨Z476,(R (R Z1310 u28 28) u58 58),Z2375,Z3620⟩,⟨Z648,(R u32 Z1554 32),(R Z2590 u113 113),Z3875⟩,⟨(R u76 Z821 76),(R u100 Z1863 100),(R (R u56 Z2883 56) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R u37 Z1908 37),(R u123 Z3085 123)⟩,⟨⟨Z261,(R Z4121 u60 60),Z261,Z261⟩,(R u85 Z1104 85),(R Z2196 u59 59),Z3454⟩,⟨Z505,(R Z1388 u89 89),Z2415,Z3716⟩,⟨Z700,(R u32 (R Z1627 u28 28) 32),Z2677,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z1958,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z336,Z4140,Z336,Z336⟩,(R u85 Z1157 85),Z2335,Z3512⟩,⟨(R u76 Z545 76),(R u85 Z1487 85),Z2437,Z3775⟩,⟨Z753,Z1732,(R u56 Z2765 56),Z3950⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R u56 Z2019 56),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z405,Z4160,Z405,Z405⟩,(R u56 (R u32 Z1202 32) 56),Z2361,Z3574⟩,⟨(R (R u76 Z614 76) u108 108),Z1520,(R Z2487 u108 108),Z3828⟩,⟨Z792,(R u100 Z1797 100),(R u56 Z2814 56),Z3970⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4088,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u85 Z1060 85),Z2117,Z3339⟩,⟨(R Z481 u12 12),Z1325,Z2385,Z3645⟩,⟨Z657,(R u32 Z1559 32),Z2595,Z3879⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1868 100) u108 108),(R u57 Z2924 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R u37 Z1913 37),(R u57 Z3106 57)⟩,⟨⟨Z287,Z4125,Z287,Z287⟩,(R u85 Z1108 85),(R (R u44 (R (R Z2249 u12 12) u36 36) 44) u60 60),Z3465⟩,⟨Z525,(R u76 Z1428 76),Z2420,Z3725⟩,⟨Z715,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2688,Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,Z957,(R u37 Z1974 37),(R Z3210 u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4145 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2342,Z3519⟩,⟨Z550,(R u32 Z1503 32),(R u44 Z2448 44),Z3783⟩,⟨Z771,(R u100 Z1750 100),Z2770,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),(R u56 Z2031 56),Z3317⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1232 u96 96) u120 120),Z2367,Z3579⟩,⟨Z618,Z1543,(R Z2562 u58 58),Z3833⟩,⟨(R u76 Z804 76),(R u100 Z1801 100),Z2832,Z3974⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4097 u60 60),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1065 85),(R u44 Z2132 44),Z3359⟩,⟨Z491,(R (R Z1337 u89 89) u122 122),Z2390,Z3663⟩,⟨(R Z669 u69 69),(R u32 Z1563 32),(R Z2615 u59 59),Z3883⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z930,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),(R u101 Z2304 101),Z3491⟩,⟨Z531,Z1435,Z2426,Z3746⟩,⟨Z721,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3940⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z969,(R u101 Z1988 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z379,Z4149,Z379,Z379⟩,(R u56 Z1189 56),Z2346,Z3531⟩,⟨Z564,(R u32 Z1512 32),Z2469,Z3789⟩,⟨Z775,Z1755,Z2797,Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1033,Z2046,Z3322⟩,⟨Z459,(R u57 Z1248 57),Z2371,Z3616⟩,⟨(R Z639 u5 5),(R Z1547 u96 96),Z2579,Z3866⟩,⟨Z812,(R u100 Z1851 100),(R u56 Z2863 56),Z3981⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4101,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1073 85),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3388⟩,⟨(R u76 Z497 76),Z1355,Z2400,Z3670⟩,⟨Z681,Z1572,(R Z2620 u59 59),Z3896⟩,⟨Z897,(R u101 Z1891 101),(R u123 (R u121 Z3029 121) 123),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,Z1905,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u100 Z186 100),Z4117,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1085 21),(R u44 Z2177 44),Z3447⟩,⟨Z502,(R (R Z1365 u28 28) u59 59),Z2412,Z3708⟩,⟨Z694,(R Z1601 u96 96),(R u56 Z2654 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4031 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,(R u101 Z1940 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z331,Z4136,Z331,Z331⟩,(R u21 Z1144 21),Z2330,Z3508⟩,⟨(R u76 Z542 76),(R u21 Z1461 21),Z2434,Z3762⟩,⟨Z748,Z1712,(R u101 (R u85 Z2742 85) 101),Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4051,(R u1 Z101 1),(R u1 Z101 1)⟩,Z984,(R u101 Z2000 101),Z3293⟩,⟨⟨Z402,(R Z4157 u60 60),Z402,Z402⟩,(R u32 Z1199 32),Z2356,Z3569⟩,⟨(R u76 Z605 76),Z1517,(R Z2483 u108 108),Z3825⟩,⟨(R u32 Z785 32),Z1785,(R u56 Z2811 56),Z3965⟩⟩,⟨⟨⟨Z147,Z4085,Z147,Z147⟩,Z1040,(R Z2061 u120 120),Z3331⟩,⟨Z477,(R (R Z1311 u28 28) u58 58),Z2379,Z3632⟩,⟨Z651,(R u32 Z1556 32),(R (R Z2591 u113 113) u122 122),Z3876⟩,⟨(R Z827 u96 96),(R (R u100 Z1865 100) u108 108),(R (R u56 Z2884 56) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u37 Z1910 37),(R u123 Z3087 123)⟩,⟨⟨Z262,Z4122,Z262,Z262⟩,(R u85 Z1105 85),(R (R Z2218 u105 105) u108 108),Z3456⟩,⟨Z510,Z1422,Z2416,Z3719⟩,⟨Z704,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u100 Z2681 100),Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z946,(R u37 Z1960 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z343,Z4141,Z343,Z343⟩,(R u85 Z1158 85),Z2339,Z3514⟩,⟨(R u76 Z546 76),(R (R Z1496 u89 89) u125 125),(R u44 Z2440 44),Z3776⟩,⟨Z760,(R Z1734 u36 36),(R u56 Z2766 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,Z999,(R u56 Z2025 56),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,Z1214,Z2362,Z3575⟩,⟨(R (R u76 Z615 76) u108 108),Z1532,(R u57 Z2490 57),Z3829⟩,⟨(R u32 Z793 32),(R u100 Z1798 100),(R u56 Z2815 56),Z3971⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4089,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1061 85),(R u44 Z2119 44),Z3341⟩,⟨(R u76 Z486 76),Z1331,Z2387,Z3649⟩,⟨(R Z665 u69 69),(R u32 Z1560 32),Z2598,Z3880⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1869 100) u108 108),(R u57 Z2925 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z927,Z1931,(R u57 Z3111 57)⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,(R u85 Z1109 85),Z2276,Z3467⟩,⟨Z528,Z1429,Z2421,Z3727⟩,⟨Z718,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u100 Z2689 100),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z962,(R u101 Z1985 101),Z3211⟩,⟨⟨(R Z352 u69 69),Z4146,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,Z2343,Z3521⟩,⟨Z551,(R u32 Z1504 32),(R u44 Z2453 44),Z3784⟩,⟨Z772,(R u100 Z1752 100),Z2771,Z3956⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1013 u28 28),(R Z2033 u36 36),Z3318⟩,⟨(R u65 Z437 65),(R u57 Z1239 57),Z2368,Z3613⟩,⟨Z619,Z1544,(R Z2563 u58 58),Z3835⟩,⟨Z807,Z1817,Z2849,(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4098 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1066 85),(R Z2142 u58 58),Z3378⟩,⟨Z492,(R (R Z1338 u89 89) u122 122),Z2392,Z3665⟩,⟨(R Z670 u69 69),Z1566,(R Z2616 u59 59),Z3884⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3026 121) 123),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R u101 Z1936 101),Z3158⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u101 Z2311 101),Z3495⟩,⟨Z532,(R u76 Z1436 76),Z2427,Z3747⟩,⟨Z722,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3941⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4045,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u101 Z1995 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z386,(R Z4151 u60 60),Z386,Z386⟩,(R u56 (R u32 Z1191 32) 56),Z2347,Z3563⟩,⟨(R u76 Z593 76),(R u32 Z1513 32),Z2475,Z3792⟩,⟨Z776,Z1758,Z2798,Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u100 Z2048 100),Z3323⟩,⟨Z465,(R u57 Z1251 57),Z2372,Z3617⟩,⟨(R Z643 u5 5),(R Z1548 u96 96),Z2583,Z3868⟩,⟨(R u76 Z814 76),(R u100 Z1856 100),(R u56 Z2875 56),Z3982⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4102,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2169 u108 108) u122 122),Z3395⟩,⟨(R u76 Z498 76),Z1358,Z2401,Z3672⟩,⟨Z683,Z1591,(R Z2643 u113 113),Z3897⟩,⟨Z898,(R u101 Z1894 101),(R u123 (R u121 Z3036 121) 123),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u37 Z1906 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4118,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1102,(R u44 Z2179 44),Z3449⟩,⟨Z503,(R (R Z1366 u28 28) u59 59),Z2413,Z3710⟩,⟨Z697,(R u32 Z1608 32),(R u56 Z2660 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,(R u101 Z1941 101),Z3199⟩,⟨⟨Z333,(R Z4138 u60 60),Z333,Z333⟩,(R u21 Z1145 21),Z2332,Z3509⟩,⟨(R u76 Z543 76),(R u85 Z1475 85),Z2435,Z3763⟩,⟨Z749,Z1729,Z2753,Z3947⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,Z2009,Z3296⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,(R u56 (R u32 Z1200 32) 56),Z2358,Z3570⟩,⟨(R u76 Z612 76),Z1518,(R Z2484 u108 108),Z3826⟩,⟨(R u32 Z787 32),(R Z1787 u36 36),(R u56 Z2812 56),Z3967⟩⟩,⟨⟨⟨Z153,Z4086,Z153,Z153⟩,Z1041,(R u57 Z2067 57),Z3333⟩,⟨Z478,(R (R Z1312 u28 28) u58 58),Z2382,Z3635⟩,⟨Z654,(R u32 Z1557 32),(R (R Z2592 u113 113) u122 122),Z3877⟩,⟨Z830,(R (R u100 Z1866 100) u108 108),(R (R u56 Z2885 56) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,(R u37 Z1911 37),Z3096⟩,⟨⟨(R Z270 u5 5),Z4123,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1106 85),(R u44 Z2224 44),Z3458⟩,⟨Z512,(R u76 Z1423 76),Z2417,Z3722⟩,⟨Z707,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u100 Z2683 100),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u37 Z1961 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z344,Z4142,Z344,Z344⟩,(R u85 Z1159 85),Z2340,Z3515⟩,⟨(R u76 Z547 76),Z1500,(R u44 Z2442 44),Z3778⟩,⟨Z761,(R Z1735 u36 36),(R u56 Z2767 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1002,Z2026,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z4165 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,Z2365,Z3577⟩,⟨(R (R u76 Z616 76) u108 108),Z1533,Z2541,Z3830⟩,⟨(R u32 Z797 32),(R u100 Z1799 100),Z2823,Z3972⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4090,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1062 85),(R u44 Z2128 44),Z3351⟩,⟨(R u76 Z488 76),(R Z1335 u89 89),Z2388,Z3651⟩,⟨(R Z666 u69 69),(R u32 Z1561 32),Z2601,Z3881⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1870 100) u108 108),(R u57 Z2927 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,(R u85 Z1110 85),(R u37 Z2278 37),Z3473⟩,⟨Z529,(R u76 Z1430 76),Z2424,Z3730⟩,⟨Z719,Z1659,(R u100 Z2693 100),Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,(R u101 Z1986 101),Z3231⟩,⟨⟨Z368,Z4147,Z368,Z368⟩,(R u32 Z1187 32),Z2344,Z3524⟩,⟨Z555,Z1507,(R Z2459 u64 64),Z3786⟩,⟨Z773,(R u100 Z1753 100),Z2778,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),(R u100 Z2042 100),Z3319⟩,⟨(R u65 Z443 65),(R u57 Z1242 57),Z2369,Z3614⟩,⟨Z621,Z1545,(R Z2565 u58 58),Z3854⟩,⟨(R u76 Z808 76),(R u100 Z1845 100),Z2851,Z3979⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4099,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1068 85),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3384⟩,⟨Z495,(R (R Z1339 u89 89) u122 122),Z2394,Z3666⟩,⟨Z671,Z1569,(R Z2618 u59 59),Z3885⟩,⟨Z894,(R u101 Z1889 101),(R u123 (R u121 Z3027 121) 123),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,Z933,(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z300,Z4133,Z300,Z300⟩,(R u21 Z1130 21),(R u101 Z2317 101),Z3500⟩,⟨(R Z534 u12 12),(R u76 Z1440 76),Z2428,Z3756⟩,⟨Z723,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3942⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4047 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z971,(R u101 Z1996 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z399,Z4152,Z399,Z399⟩,(R u32 Z1193 32),Z2348,Z3564⟩,⟨(R u76 Z597 76),(R u32 Z1514 32),Z2477,Z3816⟩,⟨Z777,Z1763,(R Z2802 u120 120),Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u100 Z2050 100),Z3325⟩,⟨Z466,Z1288,Z2373,Z3618⟩,⟨Z645,(R Z1550 u96 96),(R (R Z2588 u113 113) u122 122),Z3873⟩,⟨(R u76 Z816 76),(R u100 Z1857 100),(R (R u56 Z2880 56) u64 64),Z3983⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4114,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1077 21),Z2170,Z3412⟩,⟨(R u76 Z499 76),(R Z1362 u28 28),Z2402,Z3690⟩,⟨Z684,Z1595,Z2647,Z3898⟩,⟨Z899,(R u101 Z1895 101),(R u123 (R u121 Z3037 121) 123),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
