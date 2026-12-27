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
private def s2744923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913358972) (lf 57349) (lf 57349)) (lf 128104447402149) (lf 6241820693) (lf 3391797)) (node (lf 86321394720901) (lf 97318457409680) (lf 69825364451359) (lf 3342703)) (node (lf 10671546503) (lf 4228309039) (lf 860261) (lf 139648446742556)) (node (lf 10805829777) (lf 127557309087880) (lf 8389615675) (lf 126455917625396))) (node (node (lf 4630618117) (lf 1925295) (lf 712789) (lf 3440961)) (node (lf 82208726765350394861289480) (lf 103366442524820) (lf 140202699612319) (lf 3187075)) (node (lf 101165808402580) (lf 4228358193) (lf 1941613) (lf 139648580960286)) (node (lf 29140078370853) (lf 6241787981) (lf 140754468700348) (lf 14227767363))) (node (node (lf 2617319431) (lf 15906218149) (lf 68725987057749) (lf 3293515)) (node (lf 29139004465171) (lf 1531963) (lf 1153045214564941984) (lf 85771570872336)) (node (lf 51129505521685) (lf 1613893) (lf 7449927759) (lf 15033720928)) (node (lf 125906229502117) (lf 1695823) (lf 3260675) (lf 17047249022))) (node (node (lf 22541129293831) (lf 11745419407) (lf 139103322218701) (lf 3342687)) (node (lf 14295408773) (lf 8389107741) (lf 1062977070777794724) (lf 139647641436176)) (node (lf 122606352326799) (lf 12027736546106338197510) (lf 1657385142991847472) (lf 116559507521576)) (node (lf 100617059377319) (lf 5436465169) (lf 3178789) (lf 125359358771296)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 14765695172) (lf 3522869)) (node (lf 918828892453707908) (lf 3959873587) (lf 69825364353055) (lf 3457393)) (node (lf 14429642887) (lf 8523341871) (lf 15638257893) (lf 98966650126366)) (node (lf 15100813469) (lf 1695949) (lf 2072701) (lf 139650057355316))) (node (node (lf 9463472261) (lf 3288703013) (lf 6376104027) (lf 3547567)) (node (lf 7674638247921714299016) (lf 11437260579116744491030) (lf 9371950412022486253726) (lf 3391869)) (node (lf 87421711769747) (lf 175926021685296) (lf 8389501005) (lf 12080930868)) (node (lf 55528088969221) (lf 7315628109) (lf 1720444884832075870) (lf 15033172035))) (node (node (lf 4765048839) (lf 3288719399) (lf 68725718556701) (lf 3293521)) (node (lf 46732801122309) (lf 12819325083) (lf 106993846205060452603936802) (lf 92368640737296)) (node (lf 121506572230805) (lf 14295867589) (lf 69826438291535) (lf 15436374118)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 3416479) (lf 126458065109076))) (node (node (lf 9731907719) (lf 3288719401) (lf 121510330736797) (lf 3391845)) (node (lf 117110136348821) (lf 68723570745373) (lf 61029942616103) (lf 92369446043676)) (node (lf 8191210140627843072142) (lf 15503909063) (lf 811059) (lf 126455112319016)) (node (lf 127005875314855) (lf 15101206735) (lf 3227943) (lf 138553498501216)))) (node (node (node (lf 1597575) (lf 8560118009301034107016) (lf 120960574849172) (lf 3473719)) (node (lf 113810124972175) (lf 1387141674136125476) (lf 123710025195679) (lf 3252619)) (node (lf 118208171532423) (lf 69823216705567) (lf 128108541542568) (lf 116558836432926)) (node (lf 1335331) (lf 1695939) (lf 1711436586065690684) (lf 117659958689846))) (node (node (lf 10000375941) (lf 7315234853) (lf 14967087323) (lf 3211591)) (node (lf 1204243) (lf 1396149973036613654) (lf 12986944728738600452128) (lf 3539325)) (node (lf 120407194820755) (lf 175925887369248) (lf 110016824868412175078228012) (lf 1597475)) (node (lf 88255274378863047984037892) (lf 14027432077) (lf 1153061708313116862) (lf 15435874371))) (node (node (lf 10134610055) (lf 3154436111) (lf 139103322218715) (lf 3359063)) (node (lf 14295408787) (lf 8389107771) (lf 59930162274341) (lf 13087408144)) (node (lf 8117414157133615939732) (lf 15369543813) (lf 140203773255855) (lf 16912449571)) (node (lf 30239321546759) (lf 14966989007) (lf 3383707) (lf 139652204838996))) (node (node (lf 9731907717) (lf 3288702993) (lf 9298154428528259072156) (lf 3539301)) (node (lf 47832446984211) (lf 139100905971869) (lf 1071984270166769830) (lf 13087506460)) (node (lf 2214846481) (lf 8486466157489704943750) (lf 2089175) (lf 139649252048936)) (node (lf 26940786663461) (lf 14027432081) (lf 3162411) (lf 15772450916)))) (node (node (node (lf 1089541) (lf 1532077) (lf 6376054807) (lf 3277117)) (node (lf 927837191354310790) (lf 1387141674136010772) (lf 140202833862863) (lf 3449251)) (node (lf 10805764233) (lf 105015911309471) (lf 876643) (lf 126454441230366)) (node (lf 811043) (lf 1925339) (lf 141304224653501) (lf 12214689846))) (node (node (lf 13221666949) (lf 11879686285) (lf 1810525) (lf 3162443)) (node (lf 10403094675) (lf 12416639157) (lf 141302345474257) (lf 3441023)) (node (lf 981886983818403986) (lf 680003) (lf 1067481769849749676) (lf 14228414548)) (node (lf 125905692598437) (lf 15906611405) (lf 3162371) (lf 1925315))) (node (node (lf 13355901063) (lf 91277957943850287122137102) (lf 139103053766813) (lf 3440987)) (node (lf 10537312389) (lf 4094074909) (lf 13134568226422339960868) (lf 125353990062096)) (node (lf 52229017165851) (lf 1630279) (lf 7449944113) (lf 98967321215016)) (node (lf 56628540137479) (lf 14966972559) (lf 3522833) (lf 14362173526))) (node (node (lf 11342585993) (lf 3288670225) (lf 69825498701903) (lf 3539303)) (node (lf 10256777031044682629126) (lf 1135011022429847708) (lf 57731273498665) (lf 125354795368476)) (node (lf 6509830161) (lf 127557309087940) (lf 1761463) (lf 116560312827956)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 3309867) (lf 15772467302))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683755) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222821) (lf 51132995510293) (lf 3424565)) (node (lf 112710479126669) (lf 3691421747) (lf 69825364418639) (lf 3375473)) (node (lf 12282224791) (lf 4228309023) (lf 7047258153) (lf 10603487262)) (node (lf 15100813471) (lf 127557309071496) (lf 8523833435) (lf 12080472116))) (node (node (lf 2483200005) (lf 1532067) (lf 794711) (lf 3473729)) (node (lf 114910844690577) (lf 101167217803412) (lf 122609976598687) (lf 3219847)) (node (lf 101165137297544) (lf 4228358177) (lf 8389501029) (lf 11274616867)) (node (lf 55528357437477) (lf 7315529805) (lf 139104060407996) (lf 14228676692))) (node (node (lf 4764803079) (lf 12684992653) (lf 68725987057741) (lf 3342667)) (node (lf 46732801122323) (lf 4228358203) (lf 1153045214564843680) (lf 86871082516496)) (node (lf 51131384602653) (lf 55531042086981) (lf 7449927727) (lf 15301640227)) (node (lf 125906229436549) (lf 5436465223) (lf 3293443) (lf 117661971955796))) (node (node (lf 22541129293829) (lf 16040452239) (lf 123709890863261) (lf 3490145)) (node (lf 14295670933) (lf 33538661785629) (lf 127558718357668) (lf 86871887822876)) (node (lf 122606218076311) (lf 14430101703) (lf 1657384043480219696) (lf 117659019165736)) (node (lf 96218610196615) (lf 6510223437) (lf 3227941) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 8560081976655523119240) (lf 14765695124) (lf 3359031)) (node (lf 9961593105864873598982) (lf 3691405331) (lf 105784551419033653416149022) (lf 3482023)) (node (lf 14429905047) (lf 8523341855) (lf 128108608659625) (lf 100066161770526)) (node (lf 123705863938193) (lf 1679555) (lf 68727732019261) (lf 12214362166))) (node (node (lf 10000343173) (lf 4094042157) (lf 6376087635) (lf 3178821)) (node (lf 7674638256168252850316) (lf 1396149973036711974) (lf 1843297) (lf 3416479)) (node (lf 120407194837147) (lf 175926021685280) (lf 8389500973) (lf 12214255651)) (node (lf 55528894341157) (lf 14027432133) (lf 1720444884832075838) (lf 15033983072))) (node (node (lf 10134560903) (lf 4228259887) (lf 68725718491165) (lf 3342673)) (node (lf 10182981046450943836164) (lf 1548349) (lf 1876069) (lf 98965710602256)) (node (lf 121508719763613) (lf 15369609413) (lf 69826438291503) (lf 1925155)) (node (lf 1368103) (lf 7449731143) (lf 3449251) (lf 14227955796))) (node (node (lf 11342520455) (lf 3288719377) (lf 139103053717661) (lf 3424613)) (node (lf 117110136283269) (lf 95509714816837451367415836) (lf 13208364209916567371846) (lf 98966515908636)) (node (lf 1318945) (lf 14430036103) (lf 679987) (lf 11275165736)) (node (lf 127004935774343) (lf 14027448465) (lf 3309863) (lf 139653010145376)))) (node (node (node (lf 1335443) (lf 10994736881380318609442) (lf 1761367) (lf 3506487)) (node (lf 96217938911367) (lf 1387141674136125460) (lf 123710025162959) (lf 3375481)) (node (lf 10805764245) (lf 34638307647519) (lf 1925227) (lf 117658348077086)) (node (lf 303139) (lf 1794255) (lf 1711436586065559612) (lf 123157516910646))) (node (node (lf 11074117765) (lf 7315365933) (lf 14832853147) (lf 3227975)) (node (lf 1543675923) (lf 12416639127) (lf 141302345490641) (lf 3359103)) (node (lf 120409073868947) (lf 1597507) (lf 139104127590605) (lf 1335363)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 141304359002337) (lf 15436636262))) (node (node (lf 11208351879) (lf 7449468967) (lf 123709890977949) (lf 3424599)) (node (lf 99516339626131) (lf 68723570860085) (lf 13134568226422340206660) (lf 116557896908816)) (node (lf 8117414155484147122316) (lf 125908377247941) (lf 1144045712696787118) (lf 16912769148)) (node (lf 56628540153895) (lf 16040730831) (lf 3178761) (lf 123159664394326))) (node (node (lf 9731907717) (lf 401453) (lf 1826911) (lf 3359079)) (node (lf 30238650327047) (lf 139100905906333) (lf 1908841) (lf 116558702215196)) (node (lf 6509830175) (lf 14027382981) (lf 2089143) (lf 100067638165556)) (node (lf 22542605918217) (lf 123709085556881) (lf 3195179) (lf 138553766936676)))) (node (node (node (lf 1409359877) (lf 1925293) (lf 52232641372183) (lf 3350935)) (node (lf 1187857) (lf 103916265447589) (lf 123710025097375) (lf 3473785)) (node (lf 10805747849) (lf 105015642808479) (lf 1007723) (lf 10604077086)) (node (lf 1351843) (lf 1053962173398220994) (lf 139104127525053) (lf 15772074038))) (node (node (lf 13221798021) (lf 15906250925) (lf 68725987057755) (lf 3195211)) (node (lf 10403111059) (lf 12416639145) (lf 123709890896033) (lf 3473791)) (node (lf 981886983952621714) (lf 811075) (lf 1135037413930401964) (lf 14362001443)) (node (lf 99517145063557) (lf 14832738445) (lf 3187075) (lf 16912449603))) (node (node (lf 13356032135) (lf 11879702695) (lf 123709890928845) (lf 3178845)) (node (lf 12147990677) (lf 8389107765) (lf 130307497435301) (lf 126453501706256)) (node (lf 52229017165847) (lf 56630687948871) (lf 7315529777) (lf 100066832859176)) (node (lf 88858040197222780681601030) (lf 16040714383) (lf 3178773) (lf 15772336214))) (node (node (lf 1187977) (lf 401425) (lf 69825498701855) (lf 3309933)) (node (lf 10671546515) (lf 1564735) (lf 860263) (lf 126454307012636)) (node (lf 10625756950164884652048) (lf 114362498449544) (lf 3080296) (lf 117659824472116)) (node (lf 10920940892388331929608) (lf 6107619411) (lf 3326251) (lf 138553901154406))))) (node (node (node (node (node (lf 1106053) (lf 17047576702) (lf 1106053) (lf 1106053)) (lf 101716168319113) (lf 12544200348022960848916) (lf 3473717)) (node (lf 112710479093893) (lf 3959857203) (lf 52232641437727) (lf 3408241)) (node (lf 14429708439) (lf 8523341879) (lf 7047258153) (lf 10940039198)) (node (lf 123705863954577) (lf 745539) (lf 8523833403) (lf 15772057652))) (node (node (lf 4630683653) (lf 1925307) (lf 794709) (lf 3506497)) (node (lf 6493974569610265067656) (lf 103366241058964) (lf 140202699579551) (lf 3277179)) (node (lf 101165808402568) (lf 4228259873) (lf 7315693645) (lf 11275624488)) (node (lf 29139809902597) (lf 6241755205) (lf 1153060608667254972) (lf 14362001475))) (node (node (lf 2617434119) (lf 15906349229) (lf 68725987057693) (lf 3178833)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 1153045214430625952) (lf 9663963152)) (node (lf 88521223397525) (lf 55531042021381) (lf 8523735119) (lf 15302156388)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 3326211) (lf 123159530176596))) (node (node (lf 1188959098322862084) (lf 1450033) (lf 139103322218653) (lf 3514795)) (node (lf 99516339626117) (lf 68723570810925) (lf 129757741613220) (lf 10469269532)) (node (lf 8191075032088930599054) (lf 15503843527) (lf 1007715) (lf 123156577386536)) (node (lf 127005338443943) (lf 5436448785) (lf 3309861) (lf 15033262176)))) (node (node (node (lf 1204359) (lf 8560118005452542083208) (lf 14295793812) (lf 3408183)) (node (lf 87420906365063) (lf 1482805) (lf 123710025195735) (lf 3359091)) (node (lf 100615985488019) (lf 34638576148511) (lf 15638257833) (lf 10603749406)) (node (lf 15100813457) (lf 1794253) (lf 68726792364093) (lf 13087719478))) (node (node (lf 11074084997) (lf 7315267629) (lf 8255168603) (lf 3293509)) (node (lf 7674638256168252850312) (lf 1396149973036711958) (lf 6510338081) (lf 3441021)) (node (lf 120407060603027) (lf 1441185969645944864) (lf 68726792429645) (lf 12215148598)) (node (lf 55528894275589) (lf 14832771277) (lf 1720444884831944766) (lf 15301640259))) (node (node (lf 11208302727) (lf 7449485359) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 10537312403) (lf 4094124085) (lf 59930162520101) (lf 100065222246416)) (node (lf 121506572181645) (lf 15369674949) (lf 110621361574202983892762670) (lf 1335403)) (node (lf 30239724216359) (lf 7449862223) (lf 3514795) (lf 15772319828))) (node (node (lf 1122439) (lf 401455) (lf 139103053652125) (lf 3457381)) (node (lf 1237015) (lf 139100906021045) (lf 13208364209916567371814) (lf 100066027552796)) (node (lf 18144022470673) (lf 15503777927) (lf 1666398938913718322) (lf 15771959336)) (node (lf 8486322024707295297670) (lf 123709085573265) (lf 3457321) (lf 126459138850916)))) (node (node (node (lf 1597587) (lf 1433773) (lf 5839151127) (lf 3522871)) (node (lf 113810124955783) (lf 1387137825643986964) (lf 140202833862871) (lf 3408249)) (node (lf 10134659209) (lf 69823216672815) (lf 893035) (lf 123155906297886)) (node (lf 319523) (lf 1925327) (lf 1711436585126035516) (lf 125356540198966))) (node (node (lf 13221601413) (lf 11879686309) (lf 14967070875) (lf 3293511)) (node (lf 5570207763) (lf 855785096552431766) (lf 123710025113761) (lf 3383707)) (node (lf 837756402579759250) (lf 565315) (lf 139104127590573) (lf 1597603)) (node (lf 99517413531813) (lf 15906480325) (lf 17249059068) (lf 876611))) (node (node (lf 13355835527) (lf 4228243471) (lf 139103053766869) (lf 3490135)) (node (lf 117108525670547) (lf 68723570860061) (lf 13134568226422340206628) (lf 117657408552976)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 7449976881) (lf 17046683683)) (node (lf 56627600613383) (lf 14027448463) (lf 3326217) (lf 125358687682646))) (node (node (lf 11342520453) (lf 3288670225) (lf 69825498701915) (lf 3424615)) (node (lf 47832447049751) (lf 851282596235411612) (lf 7047274597) (lf 117658213859356)) (node (lf 2214830097) (lf 15638077639) (lf 1892567) (lf 12080144436)) (node (lf 57727112241189) (lf 15101206673) (lf 3244331) (lf 139653278580836)))) (node (node (node (lf 2483101701) (lf 1433763) (lf 12617996332616565440534) (lf 3375425)) (node (lf 44532435656713) (lf 846777897163456660) (lf 140202833862815) (lf 3506553)) (node (lf 828750302433935496) (lf 140200551768223) (lf 1941739) (lf 15771877406)) (node (lf 1368227) (lf 1679437) (lf 140754468831452) (lf 138550679928886))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 68725718605909) (lf 3244363)) (node (lf 84672462880915) (lf 12416622761) (lf 1153045214564942032) (lf 3506559)) (node (lf 1286173) (lf 1614019) (lf 1957999) (lf 14362632278)) (node (lf 125906229469349) (lf 15906480269) (lf 3227907) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 139103322218709) (lf 3211615)) (node (lf 14295474325) (lf 4094009373) (lf 129757943210180) (lf 15771762704)) (node (lf 88521357615255) (lf 56630687883271) (lf 1657385143260479568) (lf 11274838056)) (node (lf 88859811084653856798556166) (lf 8781650092566125265038) (lf 3277079) (lf 138552827412566))) (node (node (lf 11342585993) (lf 97318524493969) (lf 69825364451415) (lf 3342701)) (node (lf 12282159251) (lf 4228341815) (lf 7047274537) (lf 15771861020)) (node (lf 10805829789) (lf 1044949476048404616) (lf 8523849851) (lf 123157382692916)) (node (lf 10920940892388331913224) (lf 102157552558725185994768402) (lf 3457327) (lf 139653412798566))))) (node (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (lf 128105521160357) (lf 121510330671253) (lf 3506485)) (node (lf 918828891648401540) (lf 3557187603) (lf 69825364418591) (lf 3441009)) (node (lf 12282159239) (lf 4228243487) (lf 860201) (lf 92369580261406)) (node (lf 10805813393) (lf 12175328519692063703106) (lf 114248139091603012690067514) (lf 138550545711156))) (node (node (lf 4630814725) (lf 1053944579064430754) (lf 1794139) (lf 3522881)) (node (lf 7674566190327676371080) (lf 1499191) (lf 140202699514015) (lf 3375485)) (node (lf 101165808386184) (lf 4094042145) (lf 7315693613) (lf 12080021539)) (node (lf 55528894308389) (lf 7315497029) (lf 2089087) (lf 14362894422))) (node (node (lf 4764917767) (lf 15906218125) (lf 68725718556749) (lf 3211601)) (node (lf 46732801187861) (lf 12685107355) (lf 6913040483) (lf 10939924496)) (node (lf 103914654638235) (lf 11953868503918561476612) (lf 8523735087) (lf 15435874339)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 3350935) (lf 125358553464916))) (node (node (lf 9731907719) (lf 3288719401) (lf 139103053717709) (lf 3342691)) (node (lf 117108525670533) (lf 68723570810909) (lf 1892455) (lf 10940022812)) (node (lf 8191210140627843104918) (lf 13893165191) (lf 1007667) (lf 125355600674856)) (node (lf 100616656707719) (lf 12396644407632502292496) (lf 3211559) (lf 15772418144)))) (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 120960574849172) (lf 3424567)) (node (lf 113809185431687) (lf 33538661834789) (lf 140202833862875) (lf 3391859)) (node (lf 118208171532435) (lf 69823216705591) (lf 15638241449) (lf 13087522846)) (node (lf 1008894837821505680) (lf 1925325) (lf 1711436586065690716) (lf 116560447045686))) (node (node (lf 13221568645) (lf 4094009381) (lf 104576584825608357357961242) (lf 3342661)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 6510321697) (lf 3473789)) (node (lf 120409073885339) (lf 175926021586976) (lf 68726792429613) (lf 548899)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 1720444884026638398) (lf 15302418532))) (node (node (lf 13355786375) (lf 4228243495) (lf 123709890978005) (lf 3490133)) (node (lf 12147925139) (lf 4094124061) (lf 59930430971941) (lf 9664225296)) (node (lf 8117288054694580748428) (lf 14295801989) (lf 140203773452495) (lf 1925283)) (node (lf 56628003282983) (lf 14027448519) (lf 3547567) (lf 138552693194836))) (node (node (lf 11342520455) (lf 3288703017) (lf 9298167940976811278492) (lf 3506533)) (node (lf 30238650327059) (lf 139100905971885) (lf 13208337187768711561254) (lf 10469531676)) (node (lf 2214846493) (lf 118211393151111) (lf 2089191) (lf 138549740404776)) (node (lf 1384489) (lf 15101206733) (lf 3522857) (lf 15301697636)))) (node (node (node (lf 873787397950718084) (lf 1417379) (lf 6376054855) (lf 3522875)) (node (lf 927837190414786694) (lf 11363464594523139899412) (lf 123710025162911) (lf 3424633)) (node (lf 12416376981) (lf 69823216672799) (lf 909419) (lf 125354929586206)) (node (lf 417827) (lf 1794243) (lf 141304224653533) (lf 126456051843126))) (node (node (lf 11074183301) (lf 12685025453) (lf 122060556427418) (lf 3342663)) (node (lf 10134659219) (lf 101717107974313) (lf 141302345490593) (lf 3408255)) (node (lf 981871590655615122) (lf 581699) (lf 130307497500845) (lf 14227767331)) (node (lf 95119098552453) (lf 13758931085) (lf 17249059040) (lf 1925187))) (node (node (lf 11208417415) (lf 7449600047) (lf 121510733455517) (lf 3539287)) (node (lf 117110136283283) (lf 4094074925) (lf 13134550210374361710628) (lf 123154966773776)) (node (lf 1302559) (lf 8412670172895966150788) (lf 7449944145) (lf 17046986878)) (node (lf 56628540203047) (lf 13893165199) (lf 3293455) (lf 126458199326806))) (node (node (lf 1122437) (lf 401449) (lf 69825498701911) (lf 3457383)) (node (lf 47832446984199) (lf 1135011022429913260) (lf 7047274597) (lf 123155772080156)) (node (lf 6509830173) (lf 14027382921) (lf 1892535) (lf 13087703092)) (node (lf 10920940892388331929636) (lf 1008921229322190992) (lf 3260715) (lf 15435915366)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 122060220711062) (lf 3408193)) (node (lf 44533509398537) (lf 103366442524836) (lf 122610245099679) (lf 3539321)) (node (lf 87970997764232) (lf 1144019321196298414) (lf 1958123) (lf 138549069316126)) (node (lf 1351717) (lf 5436448837) (lf 140754468831420) (lf 139650191573046))) (node (node (lf 1105927) (lf 11611185293) (lf 68725718605853) (lf 3260747)) (node (lf 1220629) (lf 101717040857256) (lf 1013431976714698912) (lf 3539327)) (node (lf 33537319477275) (lf 1630403) (lf 8523735143) (lf 15033172003)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 3252619) (lf 17046683715))) (node (node (lf 1122313) (lf 16040468655) (lf 123709890928797) (lf 3318163)) (node (lf 12147925125) (lf 8389107757) (lf 129757943210148) (lf 138548129792016)) (node (lf 122606352326807) (lf 12027664488512300269574) (lf 1657385143260479536) (lf 13087604776)) (node (lf 88859811120685952352403462) (lf 1712209) (lf 3293473) (lf 139652339056726))) (node (node (lf 1384585) (lf 97318457409704) (lf 52232909938719) (lf 3285391)) (node (lf 14429642899) (lf 8523341883) (lf 7047274537) (lf 138548935098396)) (node (lf 123705863954589) (lf 127556637982856) (lf 8389615707) (lf 125356405981236)) (node (lf 101716168335525) (lf 1744981) (lf 3375413) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa2c3c51b0b0d 0x202e0b788098606 0x20363c884230f25 0x1f12407c4fb0f2d) (w 0x1f4a408c7c30846 0x2044409c4250842 0x20562be85ac9023 0x1aac3344817862e)) (q (w 0x21a40cc6850cd3 0x1ad432843b7876e 0x206e35a860a8ca3 0x1aa240ec47b102d) (w 0x734155481f8d56 0x17d40d88213062a 0x16f42dd85bf0bc2 0x16aa410c0030b72))) (q (q (w 0x2e409a48238a7e 0xb1c09d4145828a 0xab2412c14f02aa 0x184c413c5ad0ace) (w 0x19542e585cd0d72 0xa0c15645cb8ca6 0x1aca309c0f50b9b 0x20a635386538d6a)) (q (w 0x15f424385930b5a 0x3ec08080169057 0x124c1b1841e905b 0x3ac1a7840c905f) (w 0x20ce40f86849063 0x49241ac55d0b1e 0x131c27548378306 0x1acc35a86929073)))) (q (q (q (w 0x20f6071840a9077 0x18ea41fc6ab0c3d 0x1a342b648418d46 0xbbc2d0468d8ba2) (w 0x1a6430148438b66 0x211627d85608c07 0x17fa423c36b00b9 0x17442ff48499036)) (q (w 0x198e33286628ba3 0x1022425c83f0c01 0xdac20f484d8692 0x214618285ac909f) (w 0x1872429c495109d 0x16cc2d048558d6a 0x216627b87e090af 0x1bca42dc81b0c39))) (q (q (w 0xaaa42ec6eb01c6 0x1042128c25504a2 0xa0c14a42558692 0x1d84071875890bf) (w 0x218e35a868290c3 0x21963c480e30fa1 0x2112433c8190ac5 0x197c32048698a7e)) (q (w 0x21ae10983870bf2 0x17ea436c0d70541 0x1a522fdc2130b8e 0xad2437c6010d56) (w 0x15a426b487183ce 0x21d617885a090e7 0x21de3b182bd0ef5 0x1de243cc17d023d))))) (q (q (q (q (w 0x217642e80db01ba 0x1c1a43dc46b0815 0xaec3b9487d82fa 0xae43ad487f8eb2) (w 0xe0243fc87f057a 0x18021d5c37f0756 0x199430348818d56 0x215435946078c9e)) (q (w 0xcc2441c32f10ab 0x199432748859096 0x107c25a83808c9f 0x6240be8714896b) (w 0x66c0ce820c910f 0x222e29085a49113 0x1884446c6990d2d 0xcbc448c57b111f))) (q (q (w 0x2256246884e9127 0x225e0c1845d0981 0x107a44cc189023d 0x1ad4339489b892e) (w 0x22762c185ac8ce7 0x130a2fcc5f90425 0x1aca44fc183093a 0x143425a486390c6)) (q (w 0x119443a44b586d2 0xab42e4860c9143 0x228e42f82830c02 0x1c3e382870f002d) (w 0x2296082810901fe 0x1cf43d3882d0e25 0x20b438848a7914a 0x1cb2416c7a30e72)))) (q (q (q (w 0x3f400b48a98af2 0x22ae3e0879f020e 0x1ab2456c85b0655 0x1a6435648af8c06) (w 0x22ce45785929163 0x69c13b88850531 0x22de2228592916b 0x47a45cc46904a9)) (q (w 0x9dc19848bb80f6 0x22fe0b58330917b 0xaa2460c8290b21 0xaa6181880b10b6) (w 0x1a9c19584af0b25 0xaac30586b50c3a 0xaaa257c57d060a 0x22b4155460b860a))) (q (q (w 0x20fc35446b5860a 0x12ba456c32b107f 0x9ec19844af85b6 0x231606c81269187) (w 0x185420e85cf0cad 0x231e1a684e28caf 0x23260b9830b065d 0x183e35c86990c1d)) (q (w 0xc2fa86910b79 0x138c120853a9197 0xbbc11348cd89ba 0xa0c14842ed85da) (w 0x23462b284d4919f 0x234e0958459086d 0xaaa46ac53309b9 0xa0c15548d78ad2)))))) (q (q (q (q (q (w 0x236e0d384d691b3 0x5a40b282c9063d 0x17162e385c482cb 0xa822e3c6650ca9) (w 0x69c0fb465581a6 0x15f42c746658a06 0x237e18288d891bb 0x1e52470c2db0525)) (q (w 0x22b42c948e38a46 0x239e425832a91cb 0x20fc2c848e98526 0x23b6295859091d7) (w 0x15542c848ef85b6 0x16fc2de800291e3 0x16fe1d3858e8b7b 0x18522f7c5cf0bdd))) (q (q (w 0x173c30446158b9e 0x182646582128b9f 0x134a2fac5f50425 0x18f41c348cb8aca) (w 0x1a2634586888c7b 0x1286250812b086d 0xa82479c2770cc9 0x2040aa48f5847a)) (q (w 0x23e629a84de91ef 0x182c47dc5670b59 0x16ec2dc800291fb 0x16ee34585ec8b73) (w 0xaba2f6c3030561 0xd5427148ff8506 0x15f418288e49203 0x241616d85909207)))) (q (q (q (w 0x164a483c12902a1 0x242e14989098ace 0x17262e486010d52 0x354300c1290179) (w 0x24362b382928d53 0x482487c071014d 0xc0c46c491182d6 0x239e47382909227)) (q (w 0x163a48ac30b0b59 0x210432e49178a46 0x204487465d870e 0x243e16382f69083) (w 0xcc248cc07f024d 0x218c2af491b84ea 0x15f4428491d8b52 0xa4a23bc477123f))) (q (q (w 0x216c15848499092 0x125c25f4921865e 0x24961a084109247 0x135248ac4871229) (w 0x24a614a89278ad2 0x16a2130c2610131 0x1a6435c492b8a7e 0x24be458866a925b)) (q (w 0x8fc0aa49318b22 0x15242a5886a9267 0x24de0268124926b 0x37c093802d0545) (w 0x24ee24388169273 0x13aa49ec8190abd 0xfbc262493f8aca 0x19aa4a1c4611283))))) (q (q (q (q (w 0x1744359466b8d32 0x1ace49686748ba3 0x130a33bc68b0ced 0x1dc462492d892e) (w 0x251e2918590928b 0x19b2303c6070809 0xac090466d8d16 0x10e42084949824a)) (q (w 0x253606d829c9297 0xdea34bc8b10d2d 0x14fc3e448b18682 0x2546071840c929f) (w 0x20ce2c788330ac5 0xa4a9c3af0989 0x123420f45c58b8a 0x42c21087da92ab))) (q (q (w 0x2566224859292af 0x16524adc21f05f1 0x70c151495d8892 0x25861ef84c292bf) (w 0x13b242ac8550b5d 0x23d41514963898e 0x1af42e3841c91eb 0x72c17d82b48b8f)) (q (w 0x259629f855e8d7b 0x189a4b3c4b70249 0xc2c19646278c52 0x25ae019815492d3) (w 0x164a4b6c4c709dd 0x2441ee496f8afa 0x10341a681c692e3 0x1a6433a49738546)))) (q (q (q (w 0x1a6615388a88ceb 0x1302454c45d0815 0xbc206497588e6 0x2306460881492ef) (w 0x24524bcc57d0b55 0xb84376497b8afa 0xb8437d497d8f3a 0x117441e497f8ff6)) (q (w 0x25ec18588829303 0x260e28e859c9107 0xeda4c2c4871029 0x14c13043b7806a) (w 0x98619f837080a7 0x7b21abc33d06ad 0x147c2a941ed833a 0x147e28e853886e3))) (q (q (w 0x71a29cc51d0a75 0x66c0e241c78336 0x7260cd81c8838b 0x76a298c5150a61) (w 0x6540ef41db832a 0x7760ca81dc83bf 0xd7a1fec33907f9 0xcdc1b0435f866e)) (q (w 0x6be0c981ae86c3 0x15321a3c335068d 0x1464264453b8a2e 0x6c60c981b08993) (w 0x22aa0d9c1930365 0x61c420454d8eae 0x17b607a85ec8aa7 0x2082420c5171269))))))) (q (q (q (q (q (q (w 0x170c00148218326 0xe2e080028b87 0x84a2e0c5f10425 0x17dc10945f18be6) (w 0x9662fe82588427 0xe1a162c6170589 0x18ec1c345f38c72 0x17f631f83868bef)) (q (w 0xe1a30bc641070d 0x19341fe43878c86 0x10be32c842e87fb 0x15b2264c6670991) (w 0x1a942c3456d8d1e 0x15b6355856c8b0f 0x176212cc68b04b1 0x18a416245d98c52))) (q (q (w 0x170635085c0858b 0x17c22f9c6a10be5 0x1a8c2fb45f18d46 0x178e34885e28bef) (w 0x18ca2f4c6910bd1 0x19fc00146298d22 0x84e33f82128007 0x175a2fec67f0bf9)) (q (w 0x197c2ef45d78cbe 0x18b632f862c8bbf 0x1922319c65f0c69 0x197c2e146358cbe) (w 0x185e32f86168b87 0x5a2eac61b0ba9 0xe4400b461b8f72 0xcf619e80168723)))) (q (q (q (w 0x5a31cc731002d 0xcfc00b43338666 0xe2e1c58016867f 0x5a1cbc397002d) (w 0x1ebc00b463b8ebe 0x19063d180168c7f 0x5a321c7bd002d 0x1e9c00b46498f82)) (q (w 0x19663c680168c9b 0x5a32fc7b3002d 0x1ddc00b46678f56 0x1a2e36880168cff) (w 0xe6a00bc6f1002d 0x1cd41cd4015802a 0x2e005839a8d1f 0x1a3a008c0110735))) (q (q (w 0x1d3c30d439b8e9e 0x6460c886388c37 0x1322199c7330665 0x1c9431d44c98332) (w 0x18ee3a2863e8c73 0x190a31fc7390c81 0x1d5c32446418ea6 0x192639e864c8c87)) (q (w 0x197a326c72d0cb1 0x1d0433346598e92 0x199e394867e8cbf 0x5a33fc6c70d15) (w 0x69c49440178dce 0x1a3e44883308d17 0xa42348c1a709b1 0x224a350c1a710e6))))) (q (q (q (q (w 0xb6c37f46a38616 0xa1430446a585b2 0xa4c0d286ab850e 0xb40e346c78532) (w 0x1a82368c2a311ea 0xcf2350c8810cd2 0xa42378c10701fa 0x1ab42e7866b124e)) (q (w 0x140c29185910d62 0x3d4156472d834e 0x185415647318606 0xa0c18b893b0d7e) (w 0x1264008473581ea 0x9142d0474f891e 0x184a3bbc51f0ebf 0x21bc149478d862e))) (q (q (w 0x10323d1c2830af6 0x223c19547a78682 0x1ebe16c868e8f57 0xc2c3d5c7ab0af5) (w 0x34407086388f67 0x121423f86168f73 0x1ef629f878088ff 0x1f0618583030f3d)) (q (w 0x224a437c2830e61 0x2244405487384f6 0x1bc419f837e9157 0xa8a494c0fd020e) (w 0x14043bf49358376 0x262628087f4930f 0x1fca4c5c5010f29 0x14043e3498d8a02)))) (q (q (q (w 0xb6c17086ea931f 0x1dde3bb859c9323 0x11742ce8409076a 0xa0c42486129327) (w 0x3f431c48498606 0x3f43334995820e 0xb644054997820e 0x181433684d49333)) (q (w 0x140c39682910aca 0xa424cdc523034e 0x159c4cd4885910a 0x1614428472d8e5a) (w 0x267601b829e9337 0x163a315c62b068d 0x19a440f84d50aca 0xee4120851e933f))) (q (q (w 0x26862cf85a1053e 0x268e0e781d50c11 0x258a23ac4751139 0x145c2af49a583a6) (w 0x64c0fb49a78a2a 0x127c46949a9832a 0x4a408780bc91a7 0x19ec29840d381a6)) (q (w 0xa2c156467b8c2e 0x26b62dd869a9357 0xa924d7c3b90a3d 0x24405549b1833e) (w 0xbac10986189367 0x18660e984ee85d7 0xd9c1bd49b5898e 0x26e6074840a936f)))))) (q (q (q (q (q (w 0x13aa4ddc4671099 0x26fe26389bd8a7e 0xaba4e0c5670555 0x4432149c383a2) (w 0x2ba4e2c8050016 0x16b2040c08100e6 0x44442749c78622 0x272e32988269393)) (q (w 0x1eec4e6c52309a5 0x273e19a833b0f5a 0x107a4e8c57d128d 0x16042c949d38946) (w 0x16aa4ebc2d513ab 0x27044ecc24b049a 0x18ba4edc24b0492 0xcd401283470b8a))) (q (q (w 0x277628c84d4804b 0x27524efc56909dd 0x232c2c749d585a2 0x278e296839f13c3) (w 0x258a023c04709dd 0x1a6a4f2c24d0492 0x11402349e78cda 0x27a61cf8346808f)) (q (w 0x13624f5c4c709a5 0x16b24f6c3a50752 0x11a4f7c2ff0b0a 0x14842ce49f1898e) (w 0x277628a89dc93e7 0xcf2465c8cb0b21 0x8c0fc49f58076 0x26b64d681fc93ef)))) (q (q (q (w 0x107a4fac19b13e9 0x2824fcc35908e6 0xc1c197408b8116 0xc1e2c285aa8143) (w 0x27ee20683b308dd 0x17e24fec015067d 0x19224ffc26704de 0x1f6c00a800b0022)) (q (w 0x35c47a89729403 0x189c19549739062 0x2816310832a9407 0x272a42ac855065d) (w 0xf2c27749cb9036 0x74c26384f9134a 0x3b41ac841e940f 0x22b6456896e9413))) (q (q (w 0x2392505c01113e9 0xcaa472c44505c2 0x544e248eb91d6 0x194c47e49c5900a) (w 0x28360cd829e91fb 0x27f61b1836b13f9 0x283e30e881b0559 0xe02508c57f0b1d)) (q (w 0xd5c1bf4a1380d2 0xc144e54a158756 0xe0401783789397 0x28661ab8378942f) (w 0x7da4cec99d0541 0x7c42af4a1b83a6 0x287634484d512c6 0x29250fc57d0b51))))) (q (q (q (q (w 0xc2c42a4a21846a 0x9ac0504a2388f6 0x28964f2832e8143 0xd7a513c3030559) (w 0x75c1554a298092 0x7641574a2b8602 0xf1c1e184ea945b 0x28c61a681c6945f)) (q (w 0x222519c0f703b9 0x28d605580ad0052 0x126c51bc3e90985 0x14fc2be88349473) (w 0x28f62b686b69477 0x247629f857d1239 0xc41dd814d0111 0xc605380ad0472))) (q (q (w 0xeee07d81010c71 0x232a51fc45d0821 0x193c2024a418a46 0xb6c52044058cde) (w 0x19be28087668c9f 0x364520c071024d 0x291608081249487 0x16ba523c0670302)) (q (w 0xc2c23d8a498a7e 0x48402581269497 0x28c61a78a30949b 0x18e2527c8f5038d) (w 0x1042528c0cd01b2 0x131c4e64a539462 0x24ac431855c939b 0xd3420448638a7e)))) (q (q (q (w 0x1ace35985aa94ab 0x295e26384f509a9 0x57e0af8163029d 0x102252cc81b0d25) (w 0xb6c3964a5b869e 0x231603a88c48e5b 0x2976377812b0e19 0x172e24385cb0839)) (q (w 0x102c52fc0b90665 0x298e2198a6194b6 0xca4478c8f10b55 0x1a3430f86b70d4e) (w 0xce414182db0ada 0x2996182857d0676 0x3d44bd84870b8d 0x13022e3c339066e))) (q (q (w 0x38452f4a678306 0x29a61a7841094bf 0x10943d040e781ce 0x29862198a6114d7) (w 0xbf411482130b0d 0xa441988301060a 0x1cbc16c81770656 0x173c31383850f6a)) (q (w 0x279c26942138506 0xcd428083858af6 0x37c15245878676 0xccc16c81bf0eea) (w 0x4be09781330dde 0x2e4099c1bd0549 0x4f416c81350eea 0x29be1fa84be94db)))))))) (q (q (q (q (q (q (q (w 0x10cc21a8a718316 0x29b40c28a6e94e7 0x1d740978a730dde 0x21cc19786cf04ee) (w 0x215c3df83050656 0x29843d48433086a 0x1c32097c6270f76 0x9ec18186cf030a)) (q (w 0x1664347832b0982 0x10cc21a812f0596 0x1ea429085870f5a 0x4be31387bb14c2) (w 0x1e8421085750f49 0x166627d87b114aa 0x16642bd812f0d3d 0x10cc29085870f5a))) (q (q (w 0x14042cc87ac825f 0xcac310888d0af6 0xb2c2d987bf060a 0x10cc09785a30b3a) (w 0x4be3dd8a610f52 0x16660b8817514b9 0x1b3c219843514dd 0x1ea4097816b0b32)) (q (w 0x15ea097c78b14c2 0x148c2c34a6d89f6 0x21ca53ac7ad14e7 0x10843d04a7789f6) (w 0xb8422488ac94f3 0x29ee0b581890dde 0xc1453d85b50981 0x10843d285710f7e)))) (q (q (q (w 0x10cc21a8a630f42 0x4be097878b0b12 0x1ea2531c4230f49 0x135a097c12f14c2) (w 0x19cc4df4a618a0a 0x13dc53dc57b0d26 0x15d43d84a7d866e 0xd343d68a7d14ff)) (q (w 0x15c43df8a5f081a 0x108c3d284250f42 0x2144124a7d8f52 0xccc09b800b010b) (w 0x60c09b48258f6e 0xfbc0054a818312 0x41424b882f097e 0x124c1f484be9507))) (q (q (w 0x4dc06c8824950b 0x2a143db83331506 0x2a0e27f8a7e904b 0x9d438681710d46) (w 0x12fc3ae86cf092e 0xfbc3df807f00f6 0x2ec00a8571023e 0x1edc54288250172)) (q (w 0x2a1e2c387ac904b 0xc0c2ba8a770f61 0x6340c186cf0e1a 0x172a412c82502d6) (w 0x172e07a8339066e 0x29de21082550f41 0x2e4210840b0f41 0x2a2641287a51502))))) (q (q (q (q (w 0x2a2e208802f023d 0x47c090807f057d 0xccc41e80bb151b 0x2a2452f8411069e) (w 0x29e43c5812f14fa 0x1e2c09788250f4a 0x2c199482594fa 0x181c1494a89802a)) (q (w 0xa0c06382d90c0f 0x1e92547c3350672 0xd8c50b4a918842 0x15ec21084f30f4a) (w 0x25ba549c6690d2a 0x118c3dd86ef05c2 0x1e94417801508c2 0x10e43db881f0842))) (q (q (w 0x1fc25a811e952b 0x13ec3d2875d0f62 0x12d62bd84210a0e 0x1efc21085710f49) (w 0x2ec25a8695152a 0x2a561a8837a896b 0x29cc1f483630f5a 0x119423187bb0016)) (q (w 0x1dc08f8105026e 0x2a043db84210f4a 0x49a25ac4b50666 0xd342064a97857e) (w 0x29cc54dc7ad1533 0x1e8422e8a9d8f76 0x4bc53e8825096a 0x37c5478774825f)))) (q (q (q (w 0x297c19986ef0f42 0x10e409780b90292 0x1e9205cc78b104a 0xa4a097c421105e) (w 0x279c26b4149818e 0xcd40d38a60896b 0x2a0c3ae48258676 0x297e34a857a93cf)) (q (w 0x48a530c5070eb9 0xcdc30c4a7d80fe 0x129c2d84a838676 0x2a8623585a2953f) (w 0x15ea50cca171431 0x117452d44b5896a 0x3842358a689547 0x554014811e954b))) (q (q (w 0x1dc08f402981b2 0x2aa60c18a38954f 0x19c2555c3ed0985 0x60445d4aad8b9e) (w 0x60403c811c955f 0xce406386069563 0xecc2064607866a 0x27ec2054ab38816)) (q (w 0x2ad6507832a93f7 0x9d41974ab785b6 0x3d432b86129573 0x125438687a50606) (w 0x11cc19c8337093a 0x15f451e891e9577 0xce42398abb0f7e 0x251a55ec2830676)))))) (q (q (q (q (q (w 0x5ac4b04abf85b6 0xf7c21c84be92c3 0x2b0e1a884e29583 0x1b40924ac58386) (w 0x2b261da851e958f 0x4441b7c36f083d 0xc0c0b9832e8223 0x162e2c584d29597)) (q (w 0x1572566c1890981 0x130240cc4d31032 0xc141564acf82fe 0x5a2569c28315a3) (w 0x2b560068a810202 0xa4a56bc34d09b9 0x2fc2064ad98506 0x2fc1494adb8526))) (q (q (w 0x2b7e16c829295bb 0x21ea570c4a30021 0x2b8409b4ae381ba 0xdac4dd841f086a) (w 0x2b860848ae3001a 0x2b963d884f70f59 0x1dd427b80e31535 0x15b444682830af6)) (q (w 0x15f448f86b70d72 0x1ec423985710f7e 0x2b842ba841f0f76 0xcec19c87b706d6) (w 0x1e2c05c8a6b0212 0x20f417a4a9b94c6 0x16842ce82c7048a 0xdb41bf424588ba)))) (q (q (q (w 0x1eb43d8834d15c3 0x1e8c279850109f6 0x2fc071877505b2 0x60c080806d023e) (w 0x1efc18285cb0e1a 0x1e2c05c82450b66 0x29e454d87a90dde 0x172e036811e848b)) (q (w 0x1e84573c0dd0815 0x1ea412284650842 0x125c09b42459536 0x14cc5434ae9886a) (w 0x254e4a985a4950f 0xb1c2d18521150d 0x2ba409d801108ca 0x1edc21a84970926))) (q (q (w 0xb643d14a87801a 0x424543884e95d7 0x1ea405c82450f4a 0x42444a42459536) (w 0xc0c1708a5c909f 0x166413d832f0662 0x10d425f83f50d9e 0x216c39844358866)) (q (w 0x62438686ef1016 0x2fc54c45998306 0x29cc14987ad14bb 0x166421a861f1102) (w 0x20f43ba828305b6 0x10cc3dd84210f42 0x1dd2219c84f0f4a 0x107c55e8ae901b6))))) (q (q (q (q (w 0x34084836b023e 0x13cc1d5443580da 0x1a4c3df857b0e9e 0x107438686510b8e) (w 0xcdc07680590202 0x11cc03683390f6e 0x47c0718a788b8f 0x1b455e87750b8e)) (q (w 0x2541d580108b8f 0xb242798ad500aa 0x4dc09c89910f46 0x1e8407180dd0eea) (w 0x1b43db80bf0842 0x2a0421a87a50b8e 0x13cc1054095801a 0xca42bd819f04ca))) (q (q (w 0x220430e86930522 0x184c15f860d1036 0xc0c146828305b6 0x117c52982a48593) (w 0x1dd415e84210f42 0x4ec10c82c70592 0x15c080870d026e 0x1e9404a8127023e)) (q (w 0x1eec540806d086a 0x1ea41228433001a 0x363c580b91536 0xdea04ac3ef097d) (w 0x104205cc3ef0696 0x4ee0718137869a 0x8661c1807f13cd 0x19cc122c6930af5)))) (q (q (q (w 0x1ec43ae8a830593 0x3fc06780bc8867 0x20bc44a8010886b 0x1edc0088a888b8f) (w 0x38c15e81268c27 0x4241b7484f80fe 0x22561f7837a86df 0x4241b580b90b8d)) (q (w 0x1edc54880b980da 0x184c1f489b694f3 0x4ec227845b069a 0x29e60368a790f42) (w 0x254229cc2470a71 0x143c2194a81869a 0x10ce3c584f30a12 0x10d419981c309c5))) (q (q (w 0x2a442198a79001a 0x2a42219ca810f42 0xd4421ac333086a 0x3454087a10866) (w 0x126c25f443394f2 0x22a453987ba94f3 0x123421b4a878f5a 0x10cc0718a869513)) (q (w 0x12fc089841e950f 0xaf44b3859c8227 0x42450a85750a22 0xed41b5811300da) (w 0xe41ab83b307de 0xcca089c433150e 0x44e01c8113019e 0x4241b588950b8d))))))) (q (q (q (q (q (q (w 0x37c067833300da 0x10843d281130f6e 0x1012089ca870f42 0x44c3dd89cf0892) (w 0xce405f80db0dde 0x10cc3d68501066a 0xbaa089ca870f42 0xcbc0e6828902de)) (q (w 0xc0c15882ad0652 0x2a42202c7b50e5e 0x9dc202870d020a 0x47c15e80ed0eba) (w 0x21ca202c28d024e 0x63438686cf0606 0x171e280816b0306 0x101403680770869))) (q (q (w 0x1a7c29386270c2a 0x1404006857b0b0e 0x171c3c58a730f42 0x2a1c21987ad0f16) (w 0x17c08f41138226 0x124c309440581da 0xc141944433891a 0xf441e985b0886b)) (q (w 0xb9c52e87a287a7 0x29cc3d6845f0dde 0xde22e3c45d0f76 0x1ec41a6872f86ca) (w 0x1eb42e384f309f6 0x184c22e87bb14e6 0x1bba2e3c45b089e 0x22560c487b5951e)))) (q (q (q (w 0x1bbc303c2e70c0d 0x10e423084630f76 0xdec1a889ce92cf 0x2a4c50b807709e6) (w 0xd8c08480ff0666 0x1bbc2298613025e 0x10843d287bb0c0e 0x171c3d089670872)) (q (w 0x11943da49678506 0x10e42e387a112ce 0x1ed61f486128b8f 0x184a4b3c3ad08a2) (w 0x181c37783e908a6 0x259c3dd83ad0872 0x1e8422787b48c0f 0xa0c2e383ad0c0e))) (q (q (w 0xd8c03f83808b8f 0x22ac3d284f314c2 0x1bbc38682d90b32 0x1dd414181890306) (w 0x1dd42e383e9097e 0x3d432b878c8b33 0x1c343df87a50c0f 0x11cc24d84990926)) (q (w 0x1dd419c83370b32 0xce419b86068b33 0x195e2798aea8c0f 0x1bbc199806d0706) (w 0x2fc07080dd01a2 0x184c53b83ef0692 0x16643ba85c70922 0x1efa3dac78b0226))))) (q (q (q (q (w 0x1ed438686071576 0x11cc3c581130eea 0x15f451e88168c0f 0x1eea3dac33b0672) (w 0x1efc30987b51376 0x125c24a848d0e1a 0xa0c23986070f4a 0x1e2c08985990eea)) (q (w 0x10dc42686128c0f 0x1dd42e385990c0e 0x1666006878b0226 0x1dd42e3800d086d) (w 0xe02303c78b0226 0x46420086ef0cae 0xd8c54288950312 0x181c309812f07d2))) (q (q (w 0x1e2c08987750b8e 0x16643d084210f4a 0x1e8421087a50866 0x1dc1bd41198b32) (w 0x16bc29f8a7e825f 0xc5c2bd86930ca6 0x1efc23984970e1a 0x1e8421087a5092a)) (q (w 0x2b92219c78b0b32 0x8641c0834b06d2 0x10843d2843309e6 0x16643d0811907de) (w 0x1ec43398a828433 0x279c2bd85750d26 0x1e2c10c807f0eba 0x16643d084210f4a)))) (q (q (q (w 0xc0c16c88e88433 0x624200870d0dde 0x12fc0b588950306 0x1e8408c83ef0432) (w 0x1dd414185c70b32 0x12a2089c78b0226 0xb7c47641198306 0x10ce0bf84be8433)) (q (w 0x102c254c0d10665 0x15822ccc44f14b6 0xb6c2ca45c784ee 0x195e16d82908c0f) (w 0x1b42254c0e10951 0xd941c047b580fe 0x23b60bb832a912b 0x1a4c33989bf14fd))) (q (q (w 0xcdc54c857b0f5a 0xdea4b3c4f30f4a 0x42420f806d07a2 0x344203839113cf) (w 0xe4250bc36301c2 0xf441c080bd00da 0xcca52ec363083e 0xd3c52e810901fe)) (q (w 0x1efc50b840d12ce 0x184c21187a50ae2 0x34399845508ce 0x2a74006c1130f52) (w 0x1e8c279837e92cf 0x1bbc173806d06d6 0x37420387750666 0x2fc07180e101a2)))))) (q (q (q (q (q (w 0x1e9400687bb0f16 0x259c08987a90846 0x3608987a914d6 0x29d24b3c1eb0419) (w 0x1e840068409069a 0x44c3d487bb084a 0x297607682ae942f 0x29aa539c4f70af5)) (q (w 0x15b410986ef15c6 0x14042bd869f0d2a 0x1ea419d83390506 0x285c2c4878b0226) (w 0x1dd441e8a6a8427 0x44c3d487ad0426 0x29543d04213801a 0x3408987a9084a))) (q (q (w 0x5c4351400d8426 0x84e2bc800c8227 0x138a3c5c1770f5d 0x1a7c2e78299033e) (w 0x29842bd4a1785b2 0x37405f86ef142e 0xaec21087a1081a 0x1e9400682b90eea)) (q (w 0xfa41c14a178426 0x298a535c4230f52 0x4542064a638426 0x29fe53187a8822b) (w 0x12ec1c1811b1531 0x3441c8411b94aa 0x45403b806d0242 0x46c50b873314d6)))) (q (q (q (w 0x84c3d284210f42 0x34454c411594fe 0x29ae0838ac68977 0x184c070845b14ed) (w 0x12ec53585990666 0x10843d0811b022a 0x84c3d2800d14fe 0x9dc1944115942e)) (q (w 0x168c29085628237 0x14fc2b987be8b33 0x15ec349867309d6 0xcec19b85090f62) (w 0x456006811509e6 0x108c309c5790f49 0x29de03f8836942f 0x1fc1c14a7f8206))) (q (q (w 0x45428087ac9507 0x17bc13a81fc950f 0x1b3c41281a70ce2 0x17c03f807b0eba) (w 0x29d2547c1150f5a 0xb643d94a75822a 0x5ac0c486ef1523 0x2a3a549ca630f52)) (q (w 0x11742044a8f950e 0x11742d9859c9537 0x2a4c3d087bf153b 0x49441b870d0842) (w 0x134c3ae85210576 0x15ec34a8669104a 0x3419d8335151e 0x4543d68a630f52))))) (q (q (q (q (w 0x1e945438a750f76 0x2a8c3d04a8f8426 0x41c07e83330842 0x3410987a5151e) (w 0x29d43dd8a630f52 0x29d607182a294c7 0x34309c4210c25 0x29d40cf84b4951f)) (q (w 0xae45438a8f0f42 0x4543d68a630eea 0x456006833b066a 0x1e9421c882b0f75) (w 0x15e4185883d1152 0x15cc0c187bf0e1a 0xec16586f10242 0x1ccc0718a750542))) (q (q (w 0x1e8219ac00d022a 0xcd600683350c26 0x1efc3d884f70f65 0xb6400685730aee) (w 0x5ac0c4870d0dde 0x1eb40368a6b106e 0x341a786f1069a 0x1eba25ac1150e66)) (q (w 0x2984377861384ea 0x5ac0c486cf0eba 0x48c090807b00fe 0xd3c37884b50952) (w 0x84c3d284210f42 0x3439983350eea 0x19a44124335822a 0xd342bd87ad0d2a)))) (q (q (q (w 0x84c3d284210f42 0x1dd415d875d022a 0x141c00683350572 0x3419a82bb0eba) (w 0x45450b87a8822b 0x33c1514115801a 0x1fc0924213837a 0x12a63da8122866b)) (q (w 0x12d619d83371379 0x712367c5e903bd 0x6f415146ef847e 0xb6c195470d856e) (w 0x1ce039837a8f5b 0x4400580150c7d 0x37c31f47b58f9a 0x36431f47bf819e))) (q (q (w 0x97c1b84825819a 0x26f60de829e9057 0x285e1d48429070d 0x76a530c03b0389) (w 0x298e27584ef04a6 0x1b0a4b8c3eb12e1 0x1712543c17902e6 0x2a22547c0c30192)) (q (w 0xfbc0084a8988a2 0x1aac1494a9387d2 0x21e608088788d57 0x22de2be82e7116d) (w 0x107a551c2e50b25 0x116c4264abb8216 0x3dc4e181b0909b 0x17e42fa85c30bc6))))))))) (q (q (q (q (q (q (q (q (w 0xa441188594957b 0x2b5640f888105ca 0x195a572c3c306c1 0x47a32bc193032e) (w 0x156c2584ae982d6 0x26a613b89a88ab7 0x3f40c84aed8bde 0x2bc629f84ec95df)) (q (w 0x1eaa075c0eb1269 0x1a7a579c2e102de 0x15ea576c57b15da 0x2aea2ddc5bb0d36) (w 0x13cc2bd4af5892a 0x2be606f893495ef 0x1cda577c10715dd 0x2bf60718afb8842))) (q (q (w 0x12a257fc5790e76 0x1c3615b8aff0e1a 0xadc3868af915dd 0x33c06f81908e1b) (w 0x2be60b7832a95df 0x29d447a8a3112a1 0x1cdc57fc2b901c6 0x1c342bc873b0842)) (q (w 0x2c0613d832e8e1b 0x9124d4c5071351 0x19dc2764b039036 0x182c29f84fb0c22) (w 0x15c42ba87550e8e 0x1cac0cc8197032a 0x6545784b058e1a 0x260457d4af18332)))) (q (q (q (w 0x1c0a57dcb050e76 0x2c1e07680f5106e 0x1ac0c18aef0241 0x3b407a8b070e06) (w 0x225a577c70d0e56 0x70447c4897893a 0x108c2b8873a8383 0x2c1e3aa8afb0e7e)) (q (w 0x108c584c5750e75 0x182a585cafb0e7e 0x135a586c197032a 0x2a641a0874309ee) (w 0x109439b80e312a2 0x1d1c586860d0cd2 0x6640c98b071616 0x2bec39f870d0e56))) (q (q (w 0x148416585a28333 0xff62fe83fc95f7 0x17f6182860f0b55 0xaa2307c2bd1561) (w 0x62438186e505c2 0xaf457789190306 0x6643a88197032a 0x1cfc57e870d0e56)) (q (w 0x141c2bd41998846 0x1c360cc87230553 0x1c3434f85ef1351 0x1cea0ccc1990e46) (w 0x195a0ccc199160a 0x195e0cc87271102 0x1c361a685010e85 0xe0a4d4c4230e7d))))) (q (q (q (q (w 0x1fc46684dd075e 0x14043918743069a 0x1d2c2bd82a909e6 0x195c34a87370b12) (w 0xb2c44546578842 0x1d2e05f89248e87 0x1d5421188970e7d 0x1cdc32b875111be)) (q (w 0x1c0c0cc87270842 0x65c0ca82af01ea 0x222e03f811e8e07 0x237c3aa85b31351) (w 0x195c3a881950e06 0x28fa0cac1990e4e 0x15ec211873f0e1a 0x108439b86570ea2))) (q (q (w 0x2204349885f017e 0x64c0ca860d1036 0x13120cac1990e4e 0xc2c195465787a2) (w 0x38406881908e07 0x64615d891914d6 0x1cda386c50715d9 0x22120c8c4210322)) (q (w 0x1b9436282d904f6 0x6440b58189031a 0x64c0cb870d0e46 0x65439581990e4e) (w 0x1d409341919352 0x6560c88b088327 0x1a4c3aa867315e1 0x64439d857b0ae2)))) (q (q (q (w 0x6460ca874709f6 0x222a0cac46112a5 0xfd404041978312 0xcec26441998316) (w 0xef61de85388677 0x25b2264c0e30f7d 0x13dc4b1453989ee 0x1b9627b89f08d8b)) (q (w 0x84a386c515142d 0x13d44df4213857a 0x1c9e00989728e47 0x264a050c1710141) (w 0x145433d472b8b66 0x1cde0bb88e48cf7 0x269239dc1731445 0xe844f1473f89f2))) (q (q (w 0xdfc01c8a148e8f 0x13fc28287ec8ea3 0x1efe26388da8eab 0x21d2442c0151415) (w 0x11c304487588d6 0xa4412582c30166 0x236415781f7052a 0xa0c30a85ef0b9e)) (q (w 0xa42304c19103a6 0x173c30481f70456 0x18260e982830bde 0x173c304801b0529) (w 0x1826153800d0506 0x135a44bc1ad0529 0x13b246dc295155a 0x93412588d791ae)))))) (q (q (q (q (q (w 0x1f8c39f87648497 0x14143b8424d8f26 0x3c414582ae91cb 0x254e2f081b2924b) (w 0x4824b6c0df1481 0x29d24b9c0ff019e 0x251a4c9c0e3149e 0x269629188d191a2)) (q (w 0x1302257c283095d 0x11942d146578cae 0x92412985609353 0x278e334868a937f) (w 0xc141418a0f0651 0xaac02280f893e3 0x16c20f4a0b855a 0x13c20f4a0f80ae))) (q (q (w 0x20ec2bd4a178096 0x21aa520c8171447 0x135c26a83a70a4e 0xd3c0394a4f8322) (w 0x160c23e85a880e7 0x11f4241886a955b 0x189c1944ab18322 0x9cc577c6b115db)) (q (w 0x14d42ce4af18432 0x6444204afd8eee 0x1b1e0c886c69083 0x16e24d1c1911345) (w 0x64400145b98322 0x17160c885c48007 0x170a2dec1910b79 0x6442fc45c38322)))) (q (q (q (w 0x17ee0c885fa8bf3 0x17022fac1910be9 0x6442f845c18322 0x21ae0c8886a8be3) (w 0xbaa4ffc19113fd 0x64401242eb8322 0x1aae0c886aa804b 0x2af2547c191151d)) (q (w 0x2b8c37d41918322 0x23ec0b988e8957b 0x772582c30b08f6 0x13a42f5c5c30bd6) (w 0x237c05980f304a6 0x2c1e40d847b1396 0xaec584c40b0f1d 0x1e5427b87969617))) (q (q (w 0x10e42ab84b0961b 0x2042585c4251616 0x2224085892914d2 0x10e4584807f0246) (w 0x109425585570962 0x15ec5838b0b09e6 0x2fc23d85af022a 0x223430e802303de)) (q (w 0xcac31286630c42 0x12c60b9830b160a 0x23ec25886030521 0x5cc502830b08f6) (w 0x15e43ad44b18616 0x15ec2118b070ec6 0x231c3ea4557822a 0x15dc3e446038af2))))) (q (q (q (q (w 0x1e52301c603084a 0x180a312c78f1532 0x2364212862509e6 0x15ec21184ff03ea) (w 0x16bc2ab81a7033e 0x206c05f830b08f6 0x8c310888d0c3a 0xcac30f88810522)) (q (w 0x11ec47d81730962 0x17e20facb050616 0x280c35f44b18b86 0x5cc18581f50aaf) (w 0x174e2dc85d283eb 0x17960d885c30bc9 0x76e2fa85e903b5 0x197a301c4830b5d))) (q (q (w 0x1f9c00a800b0022 0xcc417e89fe8c4b 0x69c14a49298656 0x42450b811e9407) (w 0x17cc32d844c940b 0xa4c01185e4889b 0xf142ae45e58522 0x1a4c32985450b52)) (q (w 0xbd232dc69b0d12 0xa7a10fc215043e 0x31c4854a69856e 0x242e40f88810892) (w 0x2c1606f82b912bd 0x52242dc85b1015 0x142456b414985b2 0x2c2605f885e960f)))) (q (q (q (w 0x236407681f3023a 0x2c2e02f8283055a 0x49a587c0e30541 0x186a05bc125016e) (w 0x2362588c0fd020e 0x15f44114b1383a6 0x2b5e28e8ad6962b 0x2dc09281090c35)) (q (w 0x2c66295886a962f 0xa6258dc1d303f5 0x11743e64b1d834e 0x2c862878ad6963f) (w 0x1bf2591c0e1024d 0x1372550c8011542 0x1e8a530c4df14c2 0x37c30d4b25817e))) (q (q (w 0x33c09c4b27819e 0x15c49b4b2981b6 0x2cae2ba87da926f 0x15ea596c16f0d45) (w 0x1540b24b2f911a 0xae44c9405580b2 0x1a4c30a88fc80b3 0x15bc40248fd8d3e)) (q (w 0x40c41b4993860a 0xb6416d8aa09663 0x186a550c51d0596 0xe0a599c10901fe) (w 0x15c44024b3580fa 0x1ac4b9861a966f 0x2cde1828b369673 0x2b5e27b8ad70fe1))))))) (q (q (q (q (q (q (w 0x2cee310888d14d9 0x2cf616682d70bf5 0x832425c84b0651 0xe0259fc0750376) (w 0xa1c4d14b4180f6 0x277c3054b43850a 0x19cc34f861503a6 0x10843e649df8d26)) (q (w 0x2d1e21187da968b 0x1925a4c1a70fe1 0xb8437e45d38ba6 0x2d362f185f49697) (w 0x2d3e2bf843d0b1d 0x41420f49e993d2 0x2d4e21287cc96a3 0x15ea5aac9df0af5))) (q (q (w 0x38c5a24b5791fa 0x2a84185832896b3 0x168a5adc7cd0e3a 0x2d7622e80dd05ea) (w 0x1a025afc5710fb5 0x150c43546818bf6 0x2d8e2be859096c3 0x17925b2c24f10d5)) (q (w 0x2c4c14982ad0166 0x8644a381d90506 0x18542be82db11be 0x1adc40f86bf0b9e) (w 0x28725b3c305162a 0x1ab435786730cd6 0x1b7250ec4c70d4e 0x3742374b6980f2)))) (q (q (q (w 0x149c292886a96d7 0x2dbe1a0894a96db 0x251a5b8c1a70521 0xa241554b7395de) (w 0x13be4d184ee96eb 0x14e2086c10d0d51 0xc1a354c1d506ba 0xbc44d44b7785fe)) (q (w 0x1bf43c28b798a3a 0x17d40e885bc96f7 0x2dfe13b856296fb 0x2e062bf84290b1d) (w 0x2e0e2c082d30b21 0x2dee16b82dd16f5 0x21aa4c1c45d1305 0x15f44954b858456))) (q (q (w 0x2e265118814970f 0xb7c5c5c2730651 0x2e3e28e84e4971b 0x158a5c8c5f10bcd) (w 0xe842ae4b938742 0x1a5440f85290b1e 0x7725cac69b0d12 0x2e5e2a38b919722)) (q (w 0x2e6618482ff0bf1 0x48249fc93f1045 0x12a25cdc7cd01c6 0x38c09d8a5b1622) (w 0xae421087cd08ba 0x2e7e2bc87da973b 0x108458f4b9d973a 0x147419482cb0b46))))) (q (q (q (q (w 0x1e415e8836963f 0x2c9c49a861a9743 0xaf45d080fb0202 0x9dc13d876d0dba) (w 0x2c7e4008627163e 0x9125d0c69f0af5 0x1c7424380f51396 0x1e6c1828ba1163e)) (q (w 0x2d1258fc801173a 0x22ec04b49839306 0x107c09c8055019e 0x60c24b816502ce) (w 0x2de41cc8395020a 0x884112831f1002 0xaf44b68b1680ab 0x1b743b6818d00f2))) (q (q (w 0x5bc197887304ee 0x1a7c31380550e3a 0xc1458f87db0af6 0x1bf42d38b9d0f36) (w 0x2e6a02ac80116f2 0x1c7408181830842 0x15ec349865312f6 0x4e65cf82b900aa)) (q (w 0x2ac42948b930b1d 0x1edc289832905a2 0x1a6c344869f0c4e 0x151c34a881f0432) (w 0x1a4c329857d0b56 0x10e42604b178af6 0x16d458b85550b1e 0x1a5440f85890b4e)))) (q (q (q (w 0x1a4c329857d0b56 0x1c740c184730af6 0x1a4c329891f1276 0x4e43cd83050af6) (w 0x1ac04b4b1780aa 0xe54110860f023a 0x5940b38b29057a 0x884112831f0732)) (q (w 0x5962ba87f8812f 0x1db4110c35913be 0x4140c18097083e 0x1e6c48f84730b4e) (w 0x15ec34986530272 0x25e58b87db00aa 0x247c2398221083d 0x4e43cd8b170fb6))) (q (q (w 0x1542bd86930ca6 0x4944a48b388443 0x1f6c110876d057a 0xb7c5784221962e) (w 0x144c0e885bd0bea 0xa2c144857d0f6e 0x3b41588253055a 0x3fc30d8019060a)) (q (w 0xaf40c9431f8212 0x2c9c30d831f0eda 0x1854110810901fe 0x1e6c18285ab0d3e) (w 0x1a4c329857d0272 0x2c5c3ed80550af6 0x6245a587028273 0x25c38e813902d6)))))) (q (q (q (q (q (w 0x1542bd869f0c4e 0x6940d089a280ab 0x1edc28981fd03f6 0x4e60688b44812f) (w 0x1fe404b805f023e 0x9dc3c280b10aee 0xb6458e87f08327 0xdc01c86fd171e)) (q (w 0x2d2201cc0bf01b2 0xb401781fd171e 0x186c01c811f00be 0x17bc3c282770326) (w 0xaec3b6869f0b9e 0x86c5ae8b448073 0x1f9c02a851d044a 0xbfc01c85cb1002))) (q (q (w 0xe63f380550af6 0xca40c9caa11689 0xaec3b682770072 0x1e142bd869f0c4e) (w 0x186a01cc7e700aa 0x4e64a481210272 0x255c081827716b5 0x189c15d80390eda)) (q (w 0x1543c2857b0d3e 0x29ac09c40398fce 0x104401781268273 0x2c443e6845d01c2) (w 0x200401c813912ae 0x9ec35140398fce 0x63438e86dd0273 0x241a110c16b0306)))) (q (q (q (w 0x2da408f431f819a 0x1e8c21a80bf04f6 0xc1415680ed0c4e 0xa0c2bd869f0c2a) (w 0x1e141108193072b 0x20820c9c7e700aa 0x2dec16681a5034e 0x9dc585843503fa)) (q (w 0x3c40c9876d057e 0xa0c18282ad01ee 0x144c11080390f36 0x17bc30a86270f6e) (w 0x1e142bd869f0b9e 0xe640087e700aa 0x1bf20c9cb970b5d 0xe5416582d91352))) (q (q (w 0x88402a87850a3a 0x1db458981648443 0x1a7c30a83050442 0x1e142bc879b0af6) (w 0x200401c87db00aa 0x21c0aa40398fce 0x1bf448587cc82cb 0x1fe2110c0cd01a2)) (q (w 0xca417f80970aee 0x15ec34f85ef0c4e 0x9d455786dc812f 0x88408f805f012e) (w 0x1a5416d861b0162 0x25ec38e81830206 0x1e142bd86930ca6 0x1b1a04bc76d00aa))))) (q (q (q (q (w 0x1edc28982990342 0x1bf40338164872b 0xe5405f8141023e 0x86c19883290612) (w 0x59601f8439071e 0x1b7405f8067023d 0x9bc4ec82750d8e 0x144c04b803f02ca)) (q (w 0x1a7c2e786270f6e 0x207c16d896f0afa 0x1c740c181030d2a 0x15ec349865312f6) (w 0xaec3b680550f0a 0x1f340708a8a871f 0xe3c01486fd1216 0x207c16d896f0872))) (q (q (w 0x1c740c181030d2a 0x15ec349865312f6 0xe52014c0550f0a 0x2fc01f816513b2) (w 0x1db44a48121012e 0x60c4b7857d0b9e 0x25ec38e81030052 0x207c349865305b6)) (q (w 0x15ec34f86270d2a 0x8942c482f70f0a 0x1f9c01c80550436 0x1ac110861a812f) (w 0x25c09289490242 0x1c7408181830052 0x1a4c329869512f6 0xbdc3c282db0af6)))) (q (q (q (w 0x86c11280390b12 0xa65cf87e700aa 0x1140a08a8f0899 0xcac1e684290e1a) (w 0x247c3d182ad0b56 0x1e6c141830511be 0x16444b783a90052 0x194c01c857d05b6)) (q (w 0x1a4c3138615103e 0x144c2bd869f0d2a 0x1f9c02a87850f6e 0x186c03388788053) (w 0x5540948035076e 0x117c06e841102a2 0x5d443940398436 0x25e2d9898280ab))) (q (q (w 0x7e20b2cb1b0ff1 0x117c0e982f91362 0x17c2b7840b0ff2 0x17bc5ac82250436) (w 0x1e6c04b857b0d3e 0x202a110c76d0ae6 0x62438e86fd05c2 0x8843e6438f8306)) (q (w 0xe3c5ac8421023e 0x1a7c31385730f36 0x88604b88010af6 0x1bf415782e11211) (w 0x1fe421c845f03a6 0x10843e6856f0816 0x2d643b6822101da 0x1a5440f869f0c2a)))))))) (q (q (q (q (q (q (q (w 0x1e6c04b88010af6 0x1f9c01488050ae6 0x88415e89188443 0x189c2b9879b071e) (w 0x20042bd8b590d3e 0xa440287e7012e 0x17c4c981648443 0xafc13b81270652)) (q (w 0x1e6c3d180bf0eda 0x2b042b141658f0a 0xe561188ad50452 0x17942fa8581128d) (w 0x207c3db8513072a 0x92402285bd0522 0x1edc19488d9055a 0x1a6c34486150d2a))) (q (q (w 0xa440118627071e 0xa0c2bd869f0b9e 0x193a1ccc2db0f46 0xbf418081910f4e) (w 0x1edc28983950732 0x1a5440f8669017e 0x189c1c7869b0d12 0x1e8c2e782910046)) (q (w 0x1cc438e849d05b6 0x20042bd869f0c2a 0x1bf40608283012e 0x7bc21087cd0072) (w 0xe3c398871d02ca 0x1a7c31386150bde 0xbdc16d857b0f46 0x1e6c14180971002)))) (q (q (q (w 0x1f9c112821b0ae6 0x8843c28029100a 0x25e44883288073 0xa4402803916bd) (w 0xa201cc5070053 0x2c845a2416589f6 0xe43b685010fe2 0x5943fc8b2b0052)) (q (w 0xe6368811c8053 0x24ac0b2c56509d9 0x3dc2de42218a7e 0xca40f888d8844b) (w 0xe3e211802885ef 0xe56127825709d9 0x48a1ccc38f173d 0xc2ee43b781c2))) (q (q (w 0x37455745139416 0x1c7437e86dd020a 0xcac0b9817702f2 0x1f342bd869f0c4e) (w 0xe643cd8b37084a 0xe661c787db0052 0x147601480e316a5 0x1f344a88a310549)) (q (w 0x1474014821b084a 0x86e3c283990596 0xa740dd8b3314f9 0xb2c1c787db0a3a) (w 0x1e1410d82bd0732 0x86c5508b528437 0x7e210dc3990052 0x7e60d384c70c12))))) (q (q (q (q (w 0xa21c7c1791571 0x3242de4399884a 0x15d45a380288a3b 0xe643e68ad70ff2) (w 0x17e2014c21b09e6 0x158210dc6170346 0x25621ccc3cd078a 0xb2c347460985c2)) (q (w 0x185e2c085908c1f 0x186e2bb85730ff9 0x1b460d382d90531 0x1b7616b81ab0531) (w 0x190237ec1f112c5 0xb4430b470d80da 0x1db613b89a68e3b 0x1e161ad81cf10d5))) (q (q (w 0x2922367c6cf0be9 0x6c4fb46bd8d7a 0x1e6e15c879c8037 0x1e9e0c1818d0d85) (w 0xf0e1e183cb0ab9 0x1ede0d082d70531 0x7f22c2c585138d 0x151c2d747cd845a)) (q (w 0xa0c0d088208fb7 0x23402e47e7834e 0x111c21e863c8fe3 0x20062b3858e8ff3) (w 0x1bba402c1830dc5 0xb8c14c46ef8066 0x5d434742e38342 0x242e08386409043)))) (q (q (q (w 0x255e3ce8573100d 0x7124c1c0f11355 0xa411349938a6a 0x233601488cc844f) (w 0x2a176c02905d9 0xa4008400b8052 0x5601480148023 0x27f23a7c0290e9d)) (q (w 0xa405c49a38052 0x269e0148a928173 0x6ca014c0291109 0x3ec32042318462) (w 0x26ae5268121110b 0x17e24d8c00b0ccd 0x5432049c78602 0x54008865893ef))) (q (q (w 0x14341bc49fd8016 0x5400889b09417 0x2c00a86389463 0x2a3e26384d49517) (w 0x138a549c5670521 0x444fb4aa18a16 0x8a419449f78016 0x17e22f2c2910bca)) (q (w 0x1ba256bc2cd05ae 0x62448c4af185c2 0x2a4e54985929617 0x16c2588c4c709ad) (w 0x14f42d8431d863a 0x221c40286f68b63 0x221e03c8126900b 0x6240c688730d81)))))) (q (q (q (q (q (w 0x21f43744b1782d6 0x136629184d890fb 0x130258ec0bb02a1 0x41c4384b1f8b66) (w 0x33406c865e90e3 0x2c9e2f081b09643 0x29a2594ca6f0d91 0xc641134a69837a)) (q (w 0x24c02e42278636 0x4400b409383c6 0x16920f1c00b002a 0x27941964319847a) (w 0xcb6485879c8637 0x169616b81ab0521 0x242e0c4818d0d81 0x1eba4f2c0111515))) (q (q (w 0x151c2d54a8b84f6 0x2bc11f81c89657 0xca2040c20b0102 0x202599c5ab0aaa) (w 0xca2040c07d07ea 0x151c2af4b3793b2 0x2c2e06d8b0a9673 0x2d1608181830241)) (q (w 0xf627083bd0079 0x259a1dec2f11299 0xbb44de44e18a1a 0x2536106821104b6) (w 0x259e0de807f0a1e 0x12f24dec06b0c85 0xe341d784c50232 0x4663bb859d0712)))) (q (q (q (w 0x25360de88891299 0x16aa5a3c9d91671 0x194c5a4c2ad0ace 0x1bc2704b4b8c2a) (w 0x150c0eb84ec80df 0x2c662948b1889c3 0x2d4e22984630029 0x157a5acc565149d)) (q (w 0x28c25adc563078e 0x2cda5aec45108c2 0x9b459c4b378612 0x2216080888496bf) (w 0xdfc1c183cf04c1 0x189c2e785e496d3 0x40407d864296f3 0x2e3e359896296f7))) (q (q (w 0xaba0f6c25b03d9 0xf5c1bd425b8396 0x111c21e886a9727 0x2e6e02f8124972f) (w 0x18ea5cec5df0bf1 0x2e7e09280b7020e 0x2c02258c1d90961 0xbf44e34b0182f2)) (q (w 0x2e861858a48938f 0x2c4a3f3c1a50fcd 0xb8c3634ba3860a 0xa643a1868a974b) (w 0x151c2a28b588d17 0x1d0e2c285af0b5a 0x264e26e899309c5 0x2d663b285050fc1))))) (q (q (q (q (w 0x1fd2337c5070cdd 0x141c3b848e591ca 0x2ea628087e0974f 0x1d62444c07f1111) (w 0x141c3b44bab8a0e 0xd440df8aa0975b 0x19cc32982209543 0x2ebe27d87ec8443)) (q (w 0x2a3a46ac34b11a9 0x5e40324a8f89f2 0x116622c85a280cb 0x16b42d482ff1081) (w 0x24f649e8a568b53 0x16725d8c5c315ad 0x2ba25d9c53308da 0xe8c33d4ae981da))) (q (q (w 0x2ede1d78776976b 0x16725dcc1890989 0xc6447c4bb7976e 0xa0c0a443198a6a) (w 0x2eee0c4897491f3 0xefa5b0c54116c1 0xd2c23683f10106 0x68414843bf8a66)) (q (w 0x14ce06c88f688db 0x2bb247bc68916fd 0x212c1494aed85f6 0x20925dec283060a) (w 0xaec438482581ba 0x1efe27c87be90e3 0x1db259fc2bd167d 0xaf4585476d8a0e)))) (q (q (q (w 0x2efe0c68a6e9617 0x259253fc2bb14fd 0x13fc58d4bc189f6 0x174e08a85d29637) (w 0x2c624b3c2bd12cd 0x14545b64b198a2a 0x2d8628b8b6096db 0x24f2125c1d70495)) (q (w 0x13f450e493d89ea 0xcde19b8784943b 0x293a040c18b0101 0xbc432a478593ba) (w 0xbc407482a08cab 0x25d60b58974949f 0x4625e1c4871741 0xf541b8411988a2))) (q (q (w 0x174049838109e2 0xe02049c36d03d6 0x13f40fb43d580da 0x14ee340853a978b) (w 0xe2340c5210b45 0x208a01cc2b90206 0x544d84bc782ca 0x26c624c848f0e9e)) (q (w 0x145c28c8a3d0b55 0xbb415045198a36 0x1d9c27b8768947b 0x141c3b247558eaa) (w 0x2efc0b18aae9793 0x11940a88155010e 0x21e0c180db05e2 0xcfa53cc3e914f1))))))) (q (q (q (q (q (q (w 0x13dc3fe4bcb86da 0x21643f14bcd8fea 0x1d1427b874890b3 0x2ebe2808bae979f) (w 0x1d125e8c5010df1 0x13ec3c04bd38a02 0x2f5e0768ad297ab 0x69c44086690d15)) (q (w 0xa640d686aa8d17 0x22044f146dd8dba 0x77e02081de93c7 0xb5c12785f10bce) (w 0x9dc45a832f059a 0x264c01b8a3e916b 0x28fe284834d118e 0x27925ecc3ed097d))) (q (q (w 0x21ea5edc45508ce 0xdc2084bdd81aa 0x1d7e3af859c97bf 0x2caa4f1c50513c5) (w 0x28fc37c4be18612 0x126c0488168947f 0x114423087b497c7 0x2f9e28488c697cb)) (q (w 0x1bca480c1bf1201 0x2ac25f4c45d08ca 0x2cac26b84d5074e 0x159c2b4828f11f6) (w 0xa3e14c8295050a 0x23ee16782dd0bf1 0x11f41fd8583085d 0xb2c193859887f7)))) (q (q (q (w 0x10be1428292864f 0x16661a683f50705 0x1ed206ac0d5120d 0x8a4198490787da) (w 0x21aa5f5c2d70532 0x9cc5de4bed873a 0x27bc0c94bef85ae 0x2b4c46f80f70832)) (q (w 0x28cc46f4193860a 0x5419e4a3395a6 0xd541a9839b0022 0x69c0d0819086a7) (w 0x646153800d0506 0x2441b283eb07b9 0x11542338a3097e3 0xd401780a697e7))) (q (q (w 0x9dc13685ea805f 0x2b4c21a88df01ee 0x28ca5fac6150c4e 0x32a519c5f50bd2) (w 0x32e08a85b90bb6 0x16e618a81cd11b1 0x2c5a2edc2770f15 0x1ac438812505f6)) (q (w 0x2dfa3c5c1070576 0x1674262852107be 0x2fde2b38be0962f 0x1b225fcc293174a) (w 0x170a5fdc27704f6 0xf6c02e4bfd8182 0x344070865e87b7 0x5c16c8ad897ff))))) (q (q (q (q (w 0x2340534c018c9a 0x24e28680929807 0x5ac3d38a8b1009 0x2b6416c86f68f4f) (w 0x2fd2602c0bf01ba 0x173c16c8ad9018a 0x2fd630a8ad301e2 0x2dc24e1c0f71385)) (q (w 0x301e0d38927924e 0x3026345874b0d41 0x1d2e350874b0531 0x1d943f08b59034e) (w 0x22d4191828e96b3 0x7f402f811f017e 0xb5c08a81a70cca 0x212c5b8428f84ee))) (q (q (w 0x22d61418b709097 0x225a605c0d10815 0xa1c0124897818a 0x1022606c299050f) (w 0xb643764c0f88aa 0x115423386249823 0x30561f484bc9827 0x27742f781d303f1)) (q (w 0x23ec49441f9834e 0x24a6133832e91f7 0xe260bc8fb0602 0x249a01cc0e30302) (w 0x16842ce82cb0a42 0x7c43624927834e 0xc2449441f1951e 0x2ac1218a348d8b)))) (q (q (q (w 0x77e0ef81f68157 0x19a45e0853f03e1 0x1a2434986730d2a 0x249406542438d36) (w 0x6c14189c303a6 0x9fa494c1d30f46 0x129c2d8427f846e 0x270e03d83828b63)) (q (w 0xc72506ca0d0e51 0x103a18ec2ed0aa2 0x16743be83b501c6 0x103e3f089270eee) (w 0x15bc38a85b10499 0x304c37b816f0ae6 0xca417d840f08d6 0x189c2e786690ce6))) (q (q (w 0x15ec34f86950d26 0x1d943f082770d1e 0x93616584231792 0xca414883010321) (w 0x1a7c31386150b9e 0xb042bd80c1018a 0x1df417a82830f46 0x4ec09e82cb0fca)) (q (w 0x1d9413b85730f26 0x1fac126875f1792 0x24a43c9424d8846 0x17bc2b785730fc6) (w 0x1df42bd869f0c2a 0x108412686f710ea 0x1d943f582cb1792 0x2bb41e9424d8846)))))) (q (q (q (q (q (w 0x9fc2bd80ab0d3e 0x9dc1658bc9043e 0x244253831d0eca 0x5d40b786d70e2a) (w 0x11ac2338c130dee 0x9dc307816b049a 0x2f243b287410fd6 0x27cc5e0424d8846)) (q (w 0xc7634d86890583 0xf4e52d81c517cd 0x30406281d50b89 0x19ec0d082e303ee) (w 0x2ab42b083a3070e 0x173c2f7853f1782 0x1a2434986530d3e 0x29820eac57b0d36))) (q (q (w 0x30243be440f8a12 0x189c21a87930072 0x1a7c34a86d70e2a 0x1a3c2bd817502de) (w 0x129e3b282770fc2 0xc6218ec31d0af5 0xc743f183d30a12 0x934253876504ee)) (q (w 0x4ec2118bc90596 0x9341658bc9094e 0xb043f143198846 0x1a2460487e107a6) (w 0x1df42bd86950d36 0xc6437b887505e6 0x9dc12682cb1792 0x2aa160c4230eca)))) (q (q (q (w 0x5a410f83d104fe 0x1e4c17d81030072 0x189c04884350652 0x5bc34f86d70e2a) (w 0x1a3c2bd816b02ea 0x1d9413b82cb1792 0x8f45f340398dee 0x1df40ea87e3081e)) (q (w 0x2f243f287a90b12 0x1bdc2cd876504ee 0x304c01c84cb0782 0x934160846b08ce) (w 0xae409040398846 0x5ac38a80e30206 0xca419887930616 0x9dc01c8891086a))) (q (q (w 0x2f243b282cb049a 0x2a7c38a40398846 0xca40b7853d05f6 0x9dc16c87af0abe) (w 0x1a7c34d86270d12 0x14845e487650af6 0x11ac37b8c130b3e 0x108c01c87eb0b42)) (q (w 0x1b5c4d987148157 0x5a60b5817502de 0x147c12080e30549 0xe42d0859f0772) (w 0x1df454084230efa 0xa1a055c4230156 0x2dc435082990a4a 0x19a42e78421180e))))) (q (q (q (q (w 0x7f433280410d2a 0x69c2bd869f0bde 0x1bdc23585a0843f 0x9dc01c821f05b2) (w 0x87e2118bc90eca 0x5a2126c0390b41 0x2dfc11d824707be 0xcbc2cf85210a3e)) (q (w 0x1bdc3b28277060a 0xae414f416990ea 0x1e4c2cf851f0482 0x9342338c1302d2) (w 0x189c344821f0efa 0x1f842bd869f0d36 0x108c05580391792 0xd34284872e82d3))) (q (q (w 0x2dfc5e083df0fc6 0x2cbc343421f84ee 0x167c290821f0477 0xe45e485a11826) (w 0x5a421187650156 0xcac13989c68073 0x303435040ab8662 0x20e20b4c1a716e2)) (q (w 0xcc210fc54106b6 0x264a123c2dd04de 0x9361a6813b14b6 0x1e8a13fc0dd0821) (w 0x2ab2143c1430282 0x296c5cf42c18a7e 0xc66068864285e7 0xd6e20886f10245)))) (q (q (q (w 0xee616c80c50f45 0xd3403f850f0705 0x3c6078822487a7 0x89628a85170ab9) (w 0x2532207c3eb1129 0x23432144a78a1e 0xd345e5837e8a3f 0x1506480807f0976)) (q (w 0xe0c1b68c0b0679 0x2f4c03f8a5b0702 0x66c2a0455189e6 0x3ec19f454197ce) (w 0x9f4278818f06da 0x79459f820f04be 0x24645278a3d0246 0x79607182bd00fe))) (q (q (w 0xf3c13089bb0021 0x1fc1e98c0f06fe 0x13cc5d7825f869a 0x1ba44cc870684fb) (w 0xb2c45f459b8eb2 0x16c613b8857162e 0x17163b387230ee1 0xa4a19bcb77066d)) (q (w 0xb64307c6dd17ee 0x1ba405f88610ccb 0x17141ae8ae30816 0x19cc329872b0ee2) (w 0x15ec34f86930b9e 0x1d7427d84210ece 0x108c3b2845d0ed6 0x108c3b2845d14aa)))))))))) (q (q (q (w 0x2d6457d8a8e8b8b 0x1a1e33487e1034e 0x173c343883d0ef9 0x13ec2bd86950d3e) (w 0x5a2343c4230b8a 0x1efc16c8a8f074e 0x23ea1d3c669034e 0x742e985c302ea)) (q (w 0x2c6c270892503ee 0x1df457f879303a6 0x1a1c23586f7074e 0x173c33986a904ee) (w 0x1a4c31386150bde 0x131c2bd869f0d2a 0x1ea427d84210fc2 0xe9e21185c50fca))) (q (q (w 0x120c51785651255 0x194c33981d50ac2 0x15ec34d86890d26 0x15a41ca41d58a7e) (w 0xb641498329174a 0x189c2e7867304ee 0xfc2bd869f0d26 0x197c3be80bf0dee)) (w 0x296c09d813704fe 0x12ec21187e50f52 0x13b869a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,1491011),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940888539839766533),(18,3099395315889445421062),(20,981897982156251301),(23,7674732831760427630725),(24,66800826099900788803485832),(28,9445872499604613038167),(30,623991905946860888497117528197),(35,13208337187768711176199),(41,113260906135695),(42,57178765631505),(44,8412674664949647474820),(50,9740317738225044078596),(55,1040432680335081607),(57,959381083127947397),(64,4706083596713820645676997105918097),(66,4462669916623847844076646281920645),(67,626465669482842570164756783236),(69,370272078236985594391291418254612587675654),(73,76775312702486764674154631),(74,1013431976714674336),(75,57178765885488),(80,175925014814737),(85,14906410421716219519008),(91,101165808377992),(92,125909182636167),(101,3099179116718851145732),(105,968373436358566035),(106,66498779238544706425299091),(115,120960574529669),(117,959367887847760005),(120,14647106643980540108804),(134,959367336615452819),(136,999917328669073543),(137,572014330502176785),(138,67),(140,77380624540861776785006806),(141,175926021685289),(151,114362498449541),(153,1031427680908943508),(155,125908847075476),(156,572014329428434961),(157,567044245956129301471932637225),(162,837758051981418645),(164,1387155418031472669),(175,67405731727066671241920652),(178,13208422760010325221414),(180,69292256519968721237301196279978991622),(200,421967749017621098016838501415330152333316),(201,63476924660175675225222222718249041960),(202,9445872500153832145056),(203,1013402835428229268),(204,1013406683718885509),(215,10773132750418941878276),(216,10773348923201055662084),(217,10773348927599370608644),(224,1139538264442970285),(226,810742502202318980),(227,1026915284316102788),(228,1026919682631049348),(234,1416266117775067924760185482127429075246325789),(237,262460819745340580137078677510),(238,10847144907794660253702),(239,49187399129987718660769329979488239625),(241,981897982155915292),(242,626467786099344753071570100386),(246,1035927981732978822),(248,886472666585048120431806390313),(250,572010483016966175),(252,8783169831047536958241606363160617),(265,125906229469331),(268,208915598884909),(269,17614319690372888063741565640026431525),(271,13208337187768913027151),(272,15237582619218283315238),(274,202317321011280),(275,860288145685758111),(280,10773389486384832880644),(285,3022952),(289,13909417048110218911785),(290,3375208),(291,1441176622521909277),(293,108210298305266000844955695),(294,9335097462319430148264),(296,1396146124410445839),(298,120960574922900),(300,128452426897000134244352014),(301,1396207697397170198),(303,76473118415829319271751849),(304,1035945575865442438),(318,9335088446873368076393),(319,120960574849181),(323,3837341632337058996253),(327,157163564371742350602717788455887745504176343478984935778749423657),(340,3080233),(352,1720444883556851799),(354,130870721258093759498174490),(356,2941032),(369,11363433064927097757716),(373,307041168527758110209454997532),(374,1139514621721690274),(377,564567156693353948306367119460),(379,792375319181330021054232731685),(387,1720444884026376251),(396,9371905338087692075134),(397,7261894951168312449306245361688608),(398,77380587498699308204351536),(399,8117414157133750182035),(403,111230510447896279101448225),(406,9297839136966555172918),(409,80273342496835),(410,101166412464278),(411,4259615214640779989276194047674145091793264679),(413,224307217989731),(414,887298196832829572),(415,896305396087570564),(419,1459212463857246212),(425,1031444175731146949),(427,1026937276964839556),(429,544757999374687866886466633860),(431,1468220762757849094),(432,1468229558850871302),(439,122060220784775),(440,139654017433774),(450,486445941139456068),(451,15053020595190753755202),(453,923326993851793540),(455,1441205211233591313),(456,932334193106534532),(458,13208337187768711503919),(459,986377388634980484),(460,1657381843852976176),(461,119860593524899),(467,76472970814846332650184791),(469,127557107761288),(475,959367885767114885),(476,468404601373302789),(477,756692158707171368),(478,1139511872942538909),(479,1139536613564719249),(481,1657384043480211527),(489,125908377272489),(490,127557309087879),(493,72240955565824604694970503),(509,15495837029652341907482),(510,2150158273189152981948456065581074),(514,87970862522377),(519,1044962121035686024),(535,1387141674538803220),(537,8302034753246813479069),(538,1441221703773904944),(550,2150173130585465956269840052797468),(556,1139540462795194525),(566,11363464594523139973161),(570,1720444883154198590),(571,14093884498192760496183),(575,122407650373614628820762655),(592,1148538865956675741),(595,9335083926778918805640),(596,1026921882258161812),(599,4686035998005652791334),(600,17614360195764928077432756408097587204),(602,1612358492567167043),(605,15369674899),(612,99515802632276),(620,13134644787616005259300),(624,13208337187768711438383),(631,3991977687542609296293890848450006720660520964),(649,51509329287318229683920250671667920900),(652,572015982051573810),(654,119989023840511190087385094),(655,76772656267749662018011262),(664,13429788191944442740780),(665,8117414157133615865989),(668,1612345298226036774),(669,311994441502579288907440308268),(672,1044962122512638121),(678,1143997327339405366),(680,69823878788951476364714089),(681,936835043887792261),(683,210560637960224),(685,106389493953196283132256288),(694,1878068121400131634),(706,1720444882952609823),(707,7248584771),(709,881451091441421184915596673085),(716,8560320698225253294216),(717,96720707153728478701346856),(722,1387164214124494893),(724,7748194942240954539450896461873196),(728,7464719093149618793736798512939049),(732,11437553313092724973609),(733,2433128),(734,1787965337157812228),(735,14020088513049064480837),(736,1751958533056086060),(737,1823994134176776196),(738,9335011860383552692264),(739,1657385142991847465),(740,15385147558008749203476),(741,87970997764231),(742,1396149973036736534),(743,3547445),(744,3137845),(746,3350793),(747,3318031),(748,3547409),(749,468427691117584413),(751,3318049),(753,3252517),(754,435612606965043339685143058709363996901382),(756,3252519),(757,252559716987521837668862312452),(758,1396163716931960863),(759,3547433),(760,1769972931565568044),(761,14352044320389790793794),(762,1783483730447679532),(763,14499618272979467206722),(764,1819512527466643500),(765,1842030525603495980),(766,1400689311288770615),(768,716158662482231443),(769,14093884489945752133694),(771,1711436585126035509),(772,1711436586065502237),(773,1396185707164614694),(775,63476884095356467884893313832931459078),(777,3837161480653973463057),(778,3547447),(779,1711436585125773371),(780,108202698242201285109932073),(781,12281954406),(786,1008926177124515936),(787,3547457),(788,3252551),(789,1747442840008957956),(790,3318085),(793,3318087),(794,3318097),(796,756685010740740136),(797,1026900988382969956),(798,14610298737421724516418),(799,954843394345042004),(800,1134987379439861884),(801,1143994578694602878),(804,963850593599782998),(806,819735405523927094),(807,114861087508177387602346037),(808,3383639),(809,3383679),(810,1139511872942481555),(811,1153045214430617760),(812,1035908187637710950),(813,13909417055807135875151),(814,12950091770787864870978),(815,1008886589873487968),(817,3514721),(818,63476884095356467884893309983030149126),(819,810728206269186100),(820,3416421),(821,3449189),(822,3481957),(823,15302197353),(825,3383655),(826,3449191),(827,3481959),(829,307042076661112988414421516332),(831,657604719426961424),(832,139102986403949),(836,3481969),(837,8458398706495535807934369781587988),(838,1860053722890649650),(839,57178631569440),(840,107598382910851808959569961),(843,3121529),(844,14429905059),(848,126034354072493372836585513),(849,572014330502184991),(850,138548934582325),(853,51177427936563469212387987540404125700),(857,1616862093402554430),(858,4685743240939793858592),(862,945841807353916743712670203943),(866,1441221702901375008),(867,51177427936563469212387987541813526534),(871,262474118076966323544475885574),(872,11363649242107258052628),(882,1612345298225651719),(887,98967322140813),(888,887309742778802308),(894,886398317425758372751909134373),(897,1441221703773716511),(902,1134987379641188476),(903,711649014467035166),(910,208915598770235),(913,1612358492500041798),(915,959367887847751827),(917,1148557008503054549),(918,68726255165481),(920,1396163716932059167),(922,4686035992508094652447),(923,563017030140674077),(925,572017632325533727),(927,13208364209366676987945),(929,4259926916113489062430877611627308053745139743),(931,114861087508177387602452557),(933,69292256807204661012440982612533911588),(935,1148541615004549255),(936,8560316187477793742984),(938,126459139391593),(950,24696938537),(955,1153060608130384076),(962,59152755433121046056936128967443071012),(965,8301859084818900123676),(966,11437553330685045284895),(973,1135008823070654518),(977,468407350286786580),(979,8301759969890352406558),(981,57178765885472),(982,1441220604396478496),(983,468403501526155293),(985,572014331307491359),(986,981901280825409620),(987,1387137825308483604),(988,959359089606967336),(990,1035926878865449012),(991,13134545706772720951337),(992,139650191056927),(998,89464532510089730620424200),(1005,1720444882952634415),(1011,421971238626495623837783361260723659489286),(1016,59847953106111429574983815),(1020,119688268305299409180672066),(1024,1711436585126035507),(1026,88517128732700),(1028,1441184869798641695),(1029,1441184869798633501),(1030,123159665098806),(1031,126456051867702),(1032,15034138836),(1033,15034138709),(1034,1720444885033271358),(1035,14093884498192558907423),(1036,33249445004552116728627268),(1037,3383607),(1038,14093884498192760234015),(1039,3416445),(1040,468407349816827921),(1041,1720444884832018494),(1042,86321663098964),(1043,115463853326531619990200342),(1044,3137917),(1045,139654017433777),(1046,954846142989500446),(1047,123709488226454),(1048,14295670917),(1049,37783433354957087375491120),(1050,37783433363966486458892368),(1051,1013411081899655304),(1052,13208364209916567396422),(1053,3137913),(1054,14765695157),(1055,3121473),(1056,314470321470415540720478142508),(1057,9408979012007419617453),(1058,1657385142924738608),(1059,7932847631706153353351),(1060,3210003715043230998548),(1061,30527664611779644701933609),(1062,15101239501),(1063,117110136447136),(1064,1720444884831944759),(1065,1148541614467235975),(1066,4685968442362444513312),(1068,1035953273654026336),(1069,1400652473152299037),(1070,81919253839900),(1071,1387138925356941332),(1072,756686656652083240),(1073,38387896264764402701156432),(1074,1143996227424780340),(1075,1607844447579144240),(1076,1657394488773574704),(1077,262470492037476332793191841836),(1078,959370087072440467),(1079,1396163716932083743),(1080,104465886945415),(1081,57178765656081),(1082,1153060607123431581),(1083,963872030854643752),(1084,716158662347915399),(1085,139102516387988),(1086,756693250768879644),(1087,101708449873960),(1088,3416373),(1089,4686035992507624718367),(1090,1134994527406293116),(1091,828755250907349137),(1092,127555698237603),(1093,92919471194260),(1094,3449209),(1095,3088705),(1096,2629736),(1097,57178765787168),(1098,1044962121103302792),(1099,11363649242107862032389),(1100,1013396237888684168),(1101,1013428126947205270),(1102,1720444882952871998),(1103,1153061707440586911),(1104,1153060607928737949),(1105,2287643992258964013076),(1106,118207634505758),(1107,83021986971678),(1108,139103322153108),(1109,468407350286606365),(1110,4686035995257343541280),(1111,3121461),(1112,114362497957957),(1113,1391681012522254396),(1114,11363649245956488470569),(1115,14020097521897922011165),(1116,117111746961556),(1117,87970997764241),(1118,175925887311904),(1120,38388007008281438160666684),(1121,175925887238161),(1122,828755250907422853),(1123,127558718496932),(1124,1441221706256875551),(1125,940942028867007175288410374204),(1126,1135034664815788228),(1127,1387141674270367780),(1128,940942028867007175288410308644),(1129,1139531116677685405),(1130,139103792046285),(1131,886458763938104537795170590758),(1132,1396149973036736550),(1133,257522057164172478927826354196),(1134,1711437685778645084),(1135,1396185707164639270),(1136,1387177408264028180),(1137,1026920778988101686),(1138,1144039660952993897),(1139,2287666510258040504352),(1140,2287666510258040471572),(1141,4612235516959716245536),(1142,1441205211233746973),(1143,1711436586065240109),(1144,945901042652929931544545951793),(1145,1333121018595975206),(1146,101167217877140),(1147,1914089222240337961),(1148,1387155418165714973),(1150,13909417040410885677094),(1151,1396146124611698710),(1153,4686035995257209282592),(1154,1711436586065690677),(1155,68010121088617062100770900),(1156,1711436584052031539),(1157,123705862881296),(1158,1387176309222187028),(1159,1135011022027194523),(1160,101165137297441),(1161,1396146124611698719),(1162,1720444884831887391),(1163,1711436586065633372),(1165,1441184868859117585),(1166,38388006945228844958466096),(1167,1720444885033271351),(1168,2287643989510319243286),(1169,8302025743298779676831),(1170,1396163716931960851),(1173,1720444884832018526),(1174,9445746393866908729503),(1175,3121509),(1176,1607853794636169276),(1177,66497856833789775383339156),(1178,828761848581095557),(1179,101166278246535),(1180,101167217770629),(1181,14093884498192089145375),(1182,4058770141607484588068),(1183,945894393560854487196821405758),(1184,1153045214430601376),(1185,1153060607928934560),(1186,101165808459909),(1187,1711436586065633340),(1188,101165808402565),(1189,117111142907997),(1191,1035944471051493460),(1192,14295793845),(1193,14315123789751604518916),(1194,1013430327111630998),(1195,138546921832502),(1196,14020088513048594579485),(1197,1135011021691650204),(1198,14020088505352013185053),(1199,1031425481885515909),(1200,1153045214563803169),(1201,13208364209916567396390),(1202,13577375654783514107952),(1203,1139536611954204834),(1204,11806488197315359408159),(1205,66497856797758229383905413),(1206,828761847977091205),(1207,1711437685778513980),(1208,8781650092015765151889),(1209,968375087102427283),(1210,1153045214429700129),(1211,117107921592453),(1212,1720444885033402430),(1213,1720444885033213983),(1214,1135007172124975158),(1215,1135033560404377661),(1216,139103322153141),(1217,1396163717401862163),(1218,14093884498192089202719),(1219,125356406022196),(1220,139653278580841),(1221,125356540239926),(1222,138553766936681),(1223,125358553505876),(1224,98966516506685),(1226,824251100920053800),(1227,824257697989820468),(1229,1720444882952609847),(1230,103366442524805),(1231,126035128867289459990429732),(1232,9445872501801958703285),(1233,8043748802220791185540),(1234,114861087508177387602280484),(1235,123709689569415),(1236,1139540463197847709),(1237,76169115758204124608364668),(1238,13909313432329279275016),(1239,130307430523052),(1240,9408852910117267865652),(1242,108202698242202934377373737),(1243,936862535100989575),(1244,120960574726301),(1245,16980287693),(1246,9371707178055021658238),(1247,1657381842846081063),(1248,1396183508611162150),(1249,127557309071505),(1250,1144034165945630846),(1251,1819512527802261548),(1252,122060220391559),(1253,1860056471401062422),(1254,13134644787616139747396),(1255,1603420021110669379),(1256,1711437685778587708),(1257,968387732626989206),(1258,208915598639163),(1259,1711436584052023325),(1260,1720444884831576111),(1261,14094708658021262041135),(1262,1603340298196131876),(1263,113945944440104512735600681),(1264,940942028867007175288410570820),(1265,15385071001762416369684),(1266,981897982156013608),(1267,968387732627292295),(1268,940932357460450251106844975108),(1269,13134568226422474448964),(1270,13134550210374026240036),(1271,210015244501051),(1272,4685743240939995267094),(1274,108312969494662),(1275,1135026966690889852),(1276,118207567093831),(1277,9298167939327207899284),(1278,1035947774888738918),(1279,1819512527466668073),(1280,981902380337037398),(1281,11363649242107862130708),(1282,999917325514866823),(1283,13208332683068297371689),(1284,122060219670551),(1285,1040445876421034153),(1286,103366442377268),(1287,122060220457095),(1288,1711436585126035547),(1289,1044949476047986823),(1290,8560316187477793636484),(1291,122060220211335),(1292,8560316187478465282246),(1293,89464348038150891925479460),(1294,14056914439506230026281),(1295,1720444885033402462),(1296,52292129844532700460974216),(1297,3137640),(1298,886461786031288140784453672992),(1299,1396146124410314774),(1300,1468220762757849127),(1301,1396172513025081391),(1302,11437445226701466550279),(1304,981897982156111924),(1305,421971238626584764285434790324817099063336),(1307,1153045214564835488),(1308,1153045213557817503),(1309,38388006945228844958449744),(1311,5132021626031958939984251690188828),(1312,4686036001856560750623),(1313,828750302903672965),(1314,828750303037816967),(1315,101165741252743),(1316,1720444883556876350),(1317,1720444883556900895),(1318,101165808386183),(1319,1139527816062607517),(1320,756691059061342248),(1321,8117526753722108256404),(1322,15369732309),(1323,1603340847884836900),(1324,3088695),(1325,14765695109),(1326,1396198901304148006),(1327,3407976),(1329,7261830578286269596025549368918022),(1330,572025876649533493),(1331,1153045214564941983),(1332,1031427681043259561),(1333,101167351988359),(1334,3080295),(1335,1013431976714305681),(1336,1013431976714281105),(1337,25233776741),(1338,117110337872036),(1339,1013411082570817686),(1340,1013430876330262687),(1341,572014334193737798),(1342,101166412382356),(1343,123707340431519),(1345,127557309071529),(1346,1013430876867518624),(1347,86871083065377),(1348,1139534415481462938),(1349,468403500452388881),(1350,819754098966577300),(1351,13134568225872583925796),(1352,4685941398222678515741),(1353,114859316620739711664037924),(1354,1031438677165801605),(1355,6715425583132918841480),(1356,15369674900),(1357,139103322153156),(1358,1148557009039925461),(1360,127008962322565),(1361,14020088513049064284205),(1362,139102516387973),(1363,87970997764229),(1364,140752589545631),(1365,9445746397715132317841),(1366,1720444884026613847),(1367,87421241950353),(1368,2576128491667288936085707345477676),(1369,14295867540),(1370,2287666511357552099350),(1371,37781219506949421613187094),(1372,1441185968370745361),(1373,122060220711095),(1374,1139537163856953372),(1375,1711436586065633333),(1376,1013431972687224913),(1377,127558718095493),(1378,127558718234757),(1379,101165808402567),(1380,130307430326444),(1381,1441205210763886623),(1382,1153045214564941981),(1383,9445746397716004724893),(1384,1396185707164614678),(1385,1396185707164639254),(1386,15385147558008279416877),(1387,1819512527668027438),(1388,1387141674270367764),(1389,11364153723881880199218),(1390,1387190602873348146),(1391,1387137825643929620),(1392,1044962120297414791),(1393,16980287645),(1394,1468229559052197894),(1395,14765695133),(1396,81372987531287),(1397,468404601373302804),(1399,209461126332464),(1400,756690507694317608),(1401,563007132186959901),(1402,1148541614467629239),(1403,3080425),(1404,1441185969645805597),(1406,1153060607593382061),(1408,175928370511889),(1409,2547816),(1410,125906363785349),(1411,129757876101333),(1412,1387190602537803812),(1413,123707206213789),(1414,1035953270835454006),(1415,117110606332085),(1416,13134550211474074664996),(1417,11437445230550093045801),(1418,1720444885033345086),(1420,37782953658532082238308398),(1421,10920936392637465042952),(1422,66497856775238581576958099),(1423,9408979012007554154656),(1424,1008892638194090080),(1425,959367886438203525),(1426,671093523109830709),(1427,14315123785353289572356),(1428,68010268698575905854128144),(1429,1720444884831682607),(1430,572014330502176797),(1431,3448936),(1432,1013411083510341768),(1433,115464222261428490498195516),(1434,1044949475913965713),(1435,14094753694022032130095),(1436,13577375654783513657391),(1437,2629735),(1438,1842030525804879918),(1440,127557309087889),(1441,2150190453584401461496005454520324),(1442,1013411083510341780),(1443,115465993148859566548385839),(1444,115463853326540416083222550),(1445,130881457555906122228359190),(1446,1319612968828518444),(1447,1711436585126027349),(1448,122060220711071),(1449,1013431426018943123),(1450,4685941425713019543593),(1451,4685941420764680347686),(1453,1657384043480211504),(1454,9335065932723052249140),(1455,1657394489109315631),(1456,33551491928950896100589612),(1457,1711437685778645052),(1458,2150158270771006118244577152696359),(1459,4686036001304925888565),(1460,8560325195776425787526),(1461,76170591772482038597779605),(1462,32946955232168386186657838),(1463,117107921231941),(1464,11363649245956354228265),(1465,4612235513111425548336),(1466,1396149973305188390),(1467,210015244632123),(1468,71946493676245762537683182017566621702),(1469,1144001726661034110),(1470,17613609726801645310645872814238875652),(1471,1657384043480219689),(1472,1711436585126060123),(1473,1711436585125765173),(1474,2150158270771006118243477641109550),(1475,1720444885033345118),(1476,572025879132880958),(1477,175926021685293),(1478,175930249560109),(1479,314473646274736963223181312038),(1480,262474118076930293647676858374),(1481,936862535101046920),(1482,13909408048608015351885),(1483,2535563671855448907461402672087084),(1484,1819524075560099884),(1485,101165808402441),(1486,1301598570319036460),(1488,1720444883556876319),(1489,11437553339481138307113),(1490,51177427936563469212387985891740778502),(1491,139649252049001),(1492,125359358812256),(1493,98967321649204),(1494,126455112343654),(1495,15436906601),(1496,262463237855265752722788368388),(1497,1153060608197370013),(1498,307042076661112990063823175724),(1499,1153060608130384081),(1500,1153045214430625949),(1501,1153045214430208095),(1502,4685743240939995267092),(1503,123709958094993),(1504,1657394489109307440),(1505,1720444883556818975),(1506,10920936388788704559140),(1507,945894393560854487196821340198),(1510,1144040764491153513),(1511,126459139350633),(1512,125354795409436),(1514,126455917649972),(1515,1396198906136027189),(1516,8302034753246746378385),(1517,9335047913926496157736),(1518,139102516387987),(1519,990909029164556421),(1520,210015244730415),(1521,68009715161141307633746065),(1522,9335065932723455115348),(1523,127008962683044),(1524,1139534415614607388),(1525,11807303344999421444116),(1526,507587455961990950708201242668),(1527,571987392802955284),(1528,8781690632659352674449),(1529,9335047913926496256052),(1530,1072094461179439723030843400221),(1532,520002634509160174334723712830690862202886),(1533,11275468849),(1534,122406174444905658178387972),(1535,1008923424519667808),(1536,762626076080628465184423714836),(1537,62870046294216368882516103),(1538,93095553211020109020586037),(1543,139102919499972),(1544,819740898182479925),(1545,9335061429123894853728),(1546,1153045214564942031),(1547,122113314174696520581120029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744923,get4 s2744923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac2b98031152d 0x1c5436b809100f6 0x1ebc0b5816f02ea 0x9dc2db89510efa) (w 0x4ec2358c130dee 0x171427d83a7069a 0xf52018c4230072 0x1c8c3338359134e)) (q (w 0x260443280d10232 0x1174210841314b6 0x19cc34485b11152 0x1a4c34d86270d16) (w 0x2fc2bd869f0d2a 0x1fd208cc45d1152 0x9dc08c872b063a 0xc4288845d09f6))) (q (q (w 0x269c13041198b8a 0x303c1c1837f07d2 0x1efc0fe834100be 0x149419b413b834e) (w 0x1c8c4b18aad0a4e 0x9dc3c487bd1782 0x1a2409d89810eda 0x17bc33486730ca6)) (q (w 0x1a7c34a86930d36 0x16cc27d84130af6 0x4ee2e282770062 0x9dc0ea8ae70df1) (w 0x20f43bf41d58fde 0x4ec3fa81d504c3 0x162408a81190b66 0xc422e85c509f6)))) (q (q (q (w 0x13c1bc41198a22 0x117452a413b8706 0xc608c803103ab 0x1bec36880e30f01) (w 0x173c45480bf01ba 0x2eb43f6857b0d3e 0x108c01887e30ed2 0x108c01887e303aa)) (q (w 0x46616c8af88063 0xd0426b819f14e9 0x3c4516431d92a2 0xbf44e385f50b86) (w 0xab4574832a81e3 0xee43d180c101e2 0x169457186f705b2 0x108c3f28c050506))) (q (q (w 0x1a7c2e786150c4e 0xaf418e43378af6 0x19cc27083370efa 0x15ec34a86930cd2) (w 0x1fc21187e1098e 0x105c08186bc863b 0x14fc391871512c6 0x194c2b987eb1786)) (q (w 0x108c2bd86930ce6 0x1f8418e87930576 0x454018842310b2 0x2fc5758700863b) (w 0x213a19bc40b15c6 0xc0c3c487210306 0x21cc37043a7860a 0x1e24427816b031a))))) (q (q (q (q (w 0x117419b83a687ab 0xe9c19b83d4874f 0x1064524433788ba 0x1a4c30a865315a6) (w 0xe9e182857b0d3e 0xf5624380f51395 0x194c39184171491 0x105e2bd86930ce6)) (q (w 0xcdc1d38261060a 0xc7422e80310e56 0x296c18c88a884c3 0x2f7446286428633) (w 0x464380878b0312 0x20f43c444838576 0x3444de44e188ba 0x2d144a481250b8b))) (q (q (w 0xaec39087a70206 0xbec43883188ba7 0x15ec34f86270906 0x1cac3cf84e10ba6) (w 0xc7422e80310846 0x8a45e0431984c2 0xd745b6878503b6 0x1c8c10f8963155a)) (q (w 0x19a426387990a7e 0x1a4c32986730d2a 0xd6a1aec69b0d12 0x29fc382870f01a2) (w 0x296c1ae82bb10e2 0xbfc184830b00fe 0x11742bd81ef05f6 0x2a2c3bf435d882e)))) (q (q (q (w 0x63407186f90db2 0xbcc1ad816b0312 0xaec3a2807f14b6 0xbce22e835d0f2a) (w 0xc621aec2731781 0x454018826105e6 0x97a130cbaf063a 0x98420982f38a1e)) (q (w 0x3842a642618062 0x1e40c68127024a 0x1ff218cc79f0576 0x98421187e30e56) (w 0x2f744628658863b 0xaec37d878b0312 0x1ec45fa8abc882f 0xc2c08c448384c2))) (q (q (w 0x1e5c53f84170e32 0x15ec34f86270906 0xc421187e3063a 0x20f43c0431d84c2) (w 0x9843f1845d063a 0x104c01882f30846 0xc4209827c84c3 0x1fac2b7803184c2)) (q (w 0x169c2db42618846 0x304a130c03904c2 0x5d420586d7081e 0x82c07b825a84fb) (w 0x1ebc05582650b86 0x1ea4286807f04fa 0x301430a82610fca 0x1e8c06083b90062)))))) (q (q (q (q (q (w 0xa0c148819f0c4e 0xb642bd869f0b9e 0x1e4a12dc4230efa 0x108c018825b0aee) (w 0x96c57186f684b7 0x14340f2425b8846 0x96c21187410062 0x7962118ba904c2)) (q (w 0x227c06e85b10b35 0x11742d98bb71152 0x217c05f840a84b7 0x1dc43fa8789034e) (w 0x9862bd869f0b9e 0x34406e806d1801 0x3b40908125017e 0x9f61538ad30f4e))) (q (q (w 0x5d43338a470d95 0x102c19786eb01a2 0x1d64384827715c6 0xc141ea8a5b04fa) (w 0xa9c15f825b04c2 0x189c349845d0846 0x1a2434f85cf0c2a 0x96e0f2857b0d36)) (q (w 0x2fc06e86d10e01 0x1dc43fa87891152 0x1cac2bd869f0b9e 0x1ba401f866484c3) (w 0x4543b587670f72 0xa3a13ec0dd017e 0x1bb448a81070f4e 0x1b4414c8567002e)))) (q (q (q (w 0x17bc31381a71406 0x1a54334869f0b9e 0x1a243b686930ca6 0xca2147c57b0d36) (w 0xb645d282f38612 0x18ec51f8277007e 0x37413e876d051e 0x108c45480bf01a2)) (q (w 0x194c313811509ce 0x96c130869b0d12 0x1a7c2e7869314b6 0xc40f2845d0af6) (w 0x9842bb877284c3 0x79212dc03104b6 0xb5c51942618e56 0x16bc05f82530f46))) (q (q (w 0x106408f851913de 0x237c3d380ed082a 0x1a7c30a828315a6 0x1a4c1ea83050ca6) (w 0x404049427d8af6 0x1c2420580d10cce 0x98419b83d504fa 0x15ec349807f14b6)) (q (w 0xc422e84e70846 0x24e12d81ef03ca 0x183a12dc5770f3d 0x1e543268c11007e) (w 0x1a4c2e786530f32 0x15dc3b9857b0d3e 0x22a405f80d101ba 0x24c52d826104b6))))) (q (q (q (q (w 0x79422e8031022a 0x21aa049c1e51302 0x140436c425b87f6 0x2f4416c88e902ea) (w 0x15dc4c583050506 0x261c39583f51312 0x22a405f80dd0aa2 0x24c22e80310cde)) (q (w 0x24e0f2898103ca 0xe2059c0b30195 0x13740ea824d0b2e 0xc42848541069a) (w 0x5e436040318126 0x22743a1403982ee 0x1dc4182875a8127 0x17c4166829083ab))) (q (q (w 0x7742f585e7035a 0x260c15680f70b4a 0xa0c30a85cf11b2 0x77603b83b681ef) (w 0x7963cc85790fb1 0x1f62126c6970af5 0x2412130c8030ae2 0x2df213ec5150a36)) (q (w 0x10fc065428f839a 0x4542de863d0ff2 0x16ac2aa89048197 0x17fc2e786530d62) (w 0x15f41418293177a 0xcde24d8bd8863b 0xede29185030abd 0x2e3a1dcc57d1209)))) (q (q (q (w 0x4d21fdc31503ae 0x57405d82c7028e 0x29545db415d8b42 0x1144533441588a2) (w 0xbd414d8122882f 0x2bf416384e3028a 0xdd41bb85a1176e 0x2a240ae841f06e6)) (q (w 0x62425e8417071a 0x1a3a0a2c4510982 0xbd410987630a0e 0x2bf416582c7026a) (w 0x11441c685a1176e 0x10dc210818902d6 0x105c260814504f6 0x1b5209ac451097a))) (q (q (w 0x12f41fa8135028a 0x23da09ac42108a2 0xcc43b086230a0e 0x5ac17a827b12ce) (w 0x51c16587390da6 0xf7c2608437058e 0x2edc09a83f5082a 0x168425e838d15fa)) (q (w 0x4d6228859d0a42 0x1e7a0a2c1750c25 0x1dea0a3c7211012 0x18fa0aec7790842) (w 0x305214dc0310842 0x124c51b42c78926 0x280421087b485eb 0x10562498aaa86ef))))))) (q (q (q (q (q (q (w 0x128220bc48d0269 0xb44558448388ae 0x1a943c344a185be 0x1352270c68f1322) (w 0x1ae433486750dfa 0x2e1c29f891d0d6e 0x1b2a271c523098e 0x116c204451980f6)) (q (w 0x11b21a9c3530aa3 0x15f45b9446d85ca 0x22ac3874555860a 0x9d433f45978c9a) (w 0x5dc283868f1176 0x166e08282cb002e 0x25bc2cec5710c85 0x18fa2d8c6410872))) (q (q (w 0x1414212863b1532 0x16c4356888d0af6 0x166e165859b05e2 0x16c6310888d0551) (w 0x18e418181730656 0x141c13a868e8ba7 0x166c0b581810cfe 0x109431f459b8596)) (q (w 0x174c387859b107a 0x193431c86490596 0x1e44210878e8b37 0x17ec33e85308ba7) (w 0xb8442e82a08a63 0x7d22f5c28d0596 0xb6c0fa460f85b2 0x16042bf8b188c27)))) (q (q (q (w 0x18f616d83288b03 0x199621080310f89 0x19f62c9843914a9 0x1a1e3bd803102b9) (w 0x68c547822d03ed 0x1a54334869f0bde 0x15f451185aa8347 0x1ca442e82a48d17)) (q (w 0x66c16582db05c2 0x197632e848a8d53 0x4c18285770c99 0x155235ec00f0012) (w 0x18ec31c86a904ee 0x1d4c284850d0842 0x24009800f0536 0x1b764a3863a8aab))) (q (q (w 0x1aa434a8be7103e 0x66c210857b0c7e 0xa6c3a9857d0e92 0x1bf60048013001e) (w 0x194c0c184770e81 0x3b405f861d023e 0x27c45de83290e0a 0x99433382db0e6a)) (q (w 0x1fc444820b057a 0xa6c3a9819d0336 0x11de0048013001e 0x2f9c397c4210e71) (w 0x11dc31c85050e8a 0x1cf40cd85550dfa 0x24009800f0aea 0x15dc32687490d7a))))) (q (q (q (q (w 0x1d2400780090026 0x104421c859488ef 0x11dc2b786428aab 0x3c00480130e92) (w 0x159c33e86dc88ef 0x2fc07186670526 0x1af600780090026 0x164c21c81370db9)) (q (w 0x1b7600780090026 0x47c13a805f1635 0x3b4557817d0cfe 0x74c39882af0e0a) (w 0xae417c86390c9a 0x85c53a82a5057a 0xa6c23b82230336 0x1bf60048013001e))) (q (q (w 0x148c3278b6f0b29 0x1bf43338a990c76 0x207c35e86dd0ace 0x18542f785cf0cd2) (w 0x18fc354869f0d2a 0x1d4c27984210af6 0x3c00480130536 0x1bf45b886668d7b)) (q (w 0x10e431c85930ace 0x104c5b4841100fe 0x185431d83ff0d52 0x207c34f85cf0bde) (w 0x231c5e7857b0d2a 0x1d4c23b84e70336 0x24009800f0536 0x193415d88888dbb)))) (q (q (q (w 0x4c0d382830e4a 0x273237ec00f0012 0x1a5433486dd0682 0x231c31d8bcf0af6) (w 0x1d4c23b84e70336 0x3c00480130536 0xa6236ec72f0d7a 0x1a7c2e782930dfa)) (q (w 0x199c31d8bcf0af6 0x18fc35484c9118e 0x1af436e80bf0842 0x1d4c23b84e70336) (w 0x3c00480130536 0x66c15e8a748d7b 0xd0426885548dbb 0x18fc467864f09a3))) (q (q (w 0x19a434f85cf0d52 0x13dc2bd8695103e 0x155600780130012 0x19242aa85790c99) (w 0x155600780130012 0x4c3d186990c99 0x1552327c00f0012 0x1924354864f017e)) (q (w 0x13dc00780130012 0x1c1445389d28aab 0x15c41b187570c1e 0x22a422a87410736) (w 0x2b8c00b89bb0816 0x24009800f0c92 0x1aa405f864e8d53 0x1d4c571801705b2)))))) (q (q (q (q (q (w 0x18fc23b84f70aaa 0x3c00980090c92 0x66c27988c68aab 0xb640608b788c9f) (w 0x173c39980171802 0x3c004864d0506 0xee43a946a98026 0x1140e986a915c6)) (q (w 0x1d5c569860b060a 0x1a7c30a85210ae2 0x193c2bd8695103e 0x2432682830e8a) (w 0x13942bc8013001e 0x66c2aa8745069a 0x4c324863f08ee 0xbe21dcc00f0012))) (q (q (w 0x166c3a0845d08be 0x20f436e82a50572 0xee439484c914ea 0x88c0cd82170c7e) (w 0x85e00780090026 0x1674111c4ff16a9 0x41424b841f06b2 0x11dc27f864d0b2e)) (q (w 0x24009800f002e 0xee6212874085f3 0x192217cc2cb05f2 0x3c00980090ae2) (w 0x9bc144886a89cb 0xf34214844704ce 0x25bc21a860b0d16 0x13943ab8305123e)))) (q (q (q (w 0x189c30a881f0ca6 0x15ec34f86950d26 0x74c17c82f10ea6 0xb2c15e863909fe) (w 0x1ccc0cd82a50546 0x85c32484770e9a 0x2432687290d7a 0x23f22aac013001e)) (q (w 0xc14111857b13f2 0x1394321422383a6 0xbe450681170446 0x193410b864908ee) (w 0x36c009800f0012 0x22ac45342238e52 0x4c00780090c9a 0x109453b874085f3))) (q (q (w 0x193417c88ab0e0a 0x3c0048013042e 0x1c9415e8a0d0596 0x1ca406d80170446) (w 0x88e0048013001e 0x13fc39282bd1111 0x11dc394822309e6 0x192434c86bd0aaa)) (q (w 0x3c00980090d7a 0x242bc86488447 0x167217cc00f0026 0x1a7c30a84e591be) (w 0x3c00980090c92 0xbe4326857b03a6 0x13fc009800f0012 0x3c004863908ee))))) (q (q (q (q (w 0x118c04a45558026 0x30c0648512812b 0xf2443545978506 0x15942c184eb0b37) (w 0xc14411853f1492 0xb5c2ce874d0e66 0x19cc1ce87a3059a 0x185451586930ca6)) (q (w 0xa0c27d857b0d3e 0x4c00780090c9a 0x170c0ec84e48c9f 0x3c004801315ae) (w 0xaba272c74d0e66 0x16f40d881d90dca 0x1d3439985f50bc6 0x5ac453888a8363))) (q (q (w 0x2419483310606 0x2640ab85968b7b 0x20c46c80a503b2 0x19fc17e818700f2) (w 0x994114827b0362 0x7bc1c48733043a 0x1b9c27288cf0aaa 0x193c06180c90292)) (q (w 0x1a4c33982831456 0x15ec34f85cf0c2a 0x85c324847709f6 0x1af411182f90c9a) (w 0x16f4009800f0012 0x139405f86270aaa 0x28ac32780c30192 0x15ec34f86150506)))) (q (q (q (w 0xbe432684fb042e 0x11dc35e86490446 0x6c600780090026 0x2432484350b39) (w 0x1672272c00f0026 0x3c0048013060a 0x1c9403f820a8aab 0x2fc3d184f309fe)) (q (w 0x1554195816b151a 0x19240ce819b114e 0x19342728265051a 0x11dc35e822305f2) (w 0x66e00780090026 0xd5c093850f057d 0x2a145a0837b029a 0x2bc056809907ae))) (q (q (w 0x3c00483f500f6 0x1d0404cc67f043a 0x1b9c0b5817302e2 0x55c181880b0656) (w 0x192427282650336 0x1934146821707fe 0x3c00486bd05f2 0x2be0d882230026)) (q (w 0x65c0768a27114d 0x13fc21287250e82 0x2b642bd86e7017e 0x206c440888d0292) (w 0x2bc30e861f0c42 0x1934141821708ee 0x3c00486bd05f2 0x262057c2230026)))))))) (q (q (q (q (q (q (q (w 0x1a24422826504f6 0x14fc27d857b0d36 0x12fc2d983df0eae 0xe6c469848d082e) (w 0x4c007800908ee 0x624542818908ca 0x26614683ff08ca 0xee20a6c0c30a39)) (q (w 0xb643a986e70132 0xbe40d880af05b6 0x1af432482170446 0x2600780090026) (w 0x138a007c45b1281 0xc3c183401389f2 0x2be29f873a8133 0x66e2768a2909d5))) (q (q (w 0x10420cec43b1421 0x113c26041b188be 0xc144788434842f 0xfd4491421d8afa) (w 0xbe6082889a8447 0x1a2a187ca231741 0x190a1abc4fb0a7e 0x15e42b8864d060a)) (q (w 0xee621e85928737 0x29221ebc283156d 0x196427d84779446 0x15c432184730aea) (w 0xab4076841e89c7 0x208c34f85670c2a 0xcfc27d8a2314da 0x15c432184e30012)))) (q (q (q (w 0x15e42ba864d0cb2 0x18a40cd439b8736 0xb9c486867c89c7 0x2a6405f8825002e) (w 0x2fc4a544e58c7e 0x148c0d389e3133e 0x173c40f84e50c76 0x108434f86950c7e)) (q (w 0x280419e85070552 0xe5c1c583910736 0x2a6c1bb44e58012 0xe6c19e84e50c82) (w 0x241cb838b0722 0x1394211862489cb 0xe441cb839b1402 0x2d82272c0090716))) (q (q (w 0x15740d5857f0896 0x295c5c189470b2a 0x1a6c334881f0d12 0x15ec17385230d2a) (w 0x2419e84088a3b 0x280414d8b6a8aab 0xe2c1c883970736 0x18ea14dc5550012)) (q (w 0xf7c279850f0a3a 0x5c03f837b06fe 0xa6c54d845f0c82 0xcfc19e8333081a) (w 0x242aa84e50c72 0x143403f837e8537 0xcfc19e829b0cb2 0xa6e27286390012))))) (q (q (q (q (w 0xe5c1cd84211401 0x18fc004838b0722 0x254431f429b8536 0x280414d86670842) (w 0xcf41c8838b0736 0x24ca14dc009072e 0x2d1c4354333847a 0x112c21f82d505d2)) (q (w 0xcfe0b8888285ab 0xdf209ac5b30269 0x9041d781c5005a 0x287a120c8cd09ba) (w 0xcba1bec3990a8a 0x384206438b938e 0x196c16a8946875f 0x207c291857d11ba))) (q (q (w 0x1a2434986530d2a 0x37c32442d58d36 0x41c32444e5819e 0x1d4324451d81fa) (w 0xe5418d455580d6 0x19cc34f8627098e 0xe54512431b8d26 0x2c14d459d898e)) (q (w 0xfbc4d380150b7b 0x1a60348c028bc7 0x18962ca883f1179 0x2dc2314c81f1525) (w 0x18ee440881f1212 0x18a2324c1791235 0xfcc4e246299102 0x74c47f464d87da)))) (q (q (q (w 0xee01d8bde8c9f 0x147a32cc2771789 0x60408f80a501a2 0x147e16d88e6814b) (w 0x48231ec2770c79 0x17165bd81250b8a 0x1714070802d024d 0xa0c28f45c58306)) (q (w 0x251a33ec79f0f82 0x26244d2467f8ace 0x15ea34cc8070fea 0xaa43b846a99312) (w 0x18a434a86a9037e 0x18a60cf803b0872 0x1b41b58af706fd 0xdc1a684bb0c86))) (q (q (w 0x1e7a01bc7d11532 0x21941bfc85f0af2 0x1f4454c80bf033e 0xdfe05f837e8d7b) (w 0xdc34f85cf0d79 0x11a422b800a806f 0x1b7615e8a7c8d7b 0x1a542ba8bcd0af5)) (q (w 0x2f3426384d70cd2 0x1fd40cf85750ffa 0x98c1b844d78682 0xdc601b84d684c7) (w 0x1a7c2e7837f10c9 0x26240cf840d0af6 0xde3e8803706e2 0xba6174852b0b29)))))) (q (q (q (q (q (w 0x1b821b8c45f14a5 0x219218cc3191186 0xdfe0cf80bf0532 0x48c2a681bf0d51) (w 0x1884440888d06fe 0x1e7c15d83190c3e 0x1a6218cc07f0fa2 0x1e24334881f037a)) (q (w 0x1c840a3867d0c3e 0xc440382e1033e 0x9ec3704147854e 0x1ac419886990b32) (w 0x22042e7866d0c3e 0xaf43c488cf0c0a 0xc640a385c5040e 0x67c21187eb00fe))) (q (q (w 0x1f7c018880705c2 0x1a3a0a3c7d1006e 0x1dc45d3831984ee 0x135e036864286ff) (w 0xdfa2a6c4230fd5 0x51c018880705c2 0x51e3e880370fbe 0x135a1bfc9ad0af5)) (q (w 0x9d41bf88e50976 0x1b8403f805f0ee2 0x135e0cf802d00f6 0x1c8453e82bb0cf9) (w 0x8fc0a981290176 0x20f43c481c9047a 0x2ee25d80dd033e 0x2ec0a9c45f0a99)))) (q (q (q (w 0x2ee3ef8031100e 0x1e2211ec1530fbd 0x65c58586f10cfa 0x21e439084230fd6) (w 0xc4403875704fe 0x2ec321823d01ba 0x2ee26b87df033e 0x6ec3c482db0c51)) (q (w 0x1f7c01888070176 0x51c38087d1006e 0xdc40c483328177 0x37421187eb08be) (w 0x51c38080bb047b 0x2ee3e880370fbe 0x1f4401b823d0fbd 0x8d40198088828f))) (q (q (w 0x193404880ad014e 0x8d622d844f138a 0x1bbc0e2808d1441 0x47c06880e30c86) (w 0x1ec11a803b16f6 0x5dc37087210fd6 0x51c380817502de 0x23605d816b0fa2)) (q (w 0x2240e483b107a5 0xaf45bd80a5047e 0x8d42e2803b0406 0x1b8439087eb00f2) (w 0x1c040ba816f02ee 0x5c4370403b82d6 0x2dec09b80810e42 0x81c0ff8203057a))))) (q (q (q (q (w 0x108c093811f0fd6 0x20601d80dd02d6 0x6dc0a7890f02a9 0xc404080330376) (w 0x54c01d80dd02d6 0x171439040338076 0x1b840bc81710fd6 0x234019820500f2)) (q (w 0xdc3ef87d10176 0x7cc52e811e8067 0x5d4198403780be 0x19fc14b403b85c2) (w 0x19c433685cf0d5e 0xeba040c52314ae 0x2b8c403408d869e 0x29616d82d90e02))) (q (q (w 0x6c205dc5650b15 0x117c25f413781ba 0x35e06b840a828f 0x32c48f83cd0b55) (w 0x8c06080450ca6 0x23a455a844b0c3a 0x1ad4481832b0a3e 0xb84182857d0506)) (q (w 0x53e22f840a8197 0x18920a9c1711571 0xe4c23741799322 0xf441fb41b18712) (w 0x268c1b1800a836f 0x7fe2ba8bd48393 0x10c41e883ad1461 0x111442e840a8407)))) (q (q (q (w 0x212102c3ff0872 0x2a9a042c38d08c6 0x1acc39f420781b2 0x8f618588ac846b) (w 0x15f440b8829122d 0x11240b58178852f 0x2e5a0bcc1890dd6 0x3fc33343338a8a)) (q (w 0x2fec01d43718212 0xfac5c98552875f 0x138c2fa43b180ee 0x74c4e0823487a3) (w 0x8d639f86790c2a 0x135e30a867511ad 0x149c5e0822914ad 0x110452d877889c7))) (q (q (w 0x1dcc23d82970872 0x4141b8810b0e12 0x153627a89ea852f 0xd641b487230f01) (w 0x162e24c8a308aa7 0x16ac35f84d70d71 0x17160cf837e89af 0x181637589911041)) (q (w 0xe5a1a9c3531461 0x93446e462581c2 0x193604683708c53 0x1df4212841f0ef2) (w 0xf3c343820307d2 0x1de4212877c879f 0xf3e1e78bf316ba 0x2f54338c57502b9))))))) (q (q (q (q (q (q (w 0x113c1f48a308cf3 0x19e633c867d875a 0x19e434cc4230ef9 0x233233cc1ff0ef6) (w 0x13cc4c386a9869a 0x28c41f486988d67 0x1b962ba877b075a 0x1dec372844f0d31)) (q (w 0x1dfa34cc6710aea 0x107c3c48a99052e 0x11bc0e4857101ba 0x1e1c1d682030e52) (w 0x264445542978956 0x103406886248dcb 0xa5c394836b06e6 0x193420f4297879e))) (q (q (w 0x10943bd8779052e 0x1a2a101c2030846 0x1c243c483170f7a 0x80c33e877c852f) (w 0x15c417c82968c4b 0x1dfa14bc5790ee6 0x1e24466857b05aa 0xa5c1b983750ae2)) (q (w 0xfa451884530dd6 0x18943bc84210ef6 0x1e0c3ba82030efa 0x19e41e78787075a) (w 0xc142d542038d32 0xdce52a877e852f 0xdd63bc82030a46 0x108c1e7c5710ef5)))) (q (q (q (w 0x193611d85628c4b 0x1df41fa86cb04f6 0x13ec51d87890c4a 0xdca1bac37507be) (w 0x1c745b0437389ea 0x1abc2b1855d04e6 0x27ac334866d0d0a 0xd043bf852309ea)) (q (w 0x1df42218409069a 0x109c10183df0eea 0x27ac13d88668887 0xfd43bf86cb0a46) (w 0xd0410183df14aa 0x110c1b982030812 0xdce3bc83750406 0x44a1bac4230ef5))) (q (q (w 0x194c49f444384f6 0x914312c53f0ce6 0x107c3b98359060a 0x15c43c483710af2) (w 0x19b634384fb091a 0x29543bb85710b6d 0xe341018a5b0cda 0x1de41b987870d0e)) (q (w 0xe36126896e86e7 0x1e221e7c421079d 0x112417083cf071a 0x19b62b88788879f) (w 0x19e617081ff071a 0x1dfc2b882d50f11 0x1dd433c843914aa 0x19e60ff857b0f06))))) (q (q (q (q (w 0x15d41a089eb0f01 0x2374336427f84fe 0x1dfc291827f0872 0x19e4375885d1532) (w 0x1a5440f866907fe 0x2cb213fc1ff0af6 0x11c516466d84ca 0x7fe0ff8686808f)) (q (w 0x2aba33cc5750f79 0x2a8414d467d820a 0x1abe2b886868d33 0x1a1c33c86e78f12) (w 0x1bf61ac84ea8ddf 0x1a1c08982f90e11 0x1abc3c481ff06c6 0x2a52382c27b0d0e))) (q (q (w 0x20bc38283710a32 0x1466343836307d2 0x11cc24b830f0e11 0x1e240ff86cb177e) (w 0x1abc2ba878116ba 0x60c491430f8d0e 0x1c1408987088e0b 0x1a1c357878903fe)) (q (w 0x1abe187827b16ba 0x1abc1ef823b0ac1 0x7fc28c830f04f6 0x1b41bd423b8dde) (w 0x80c07081c90536 0x26ec1a684550976 0x10943bc8a551532 0x1a1c394823b0efa)))) (q (q (q (w 0xc3e55d86868477 0xc3c3b983051691 0x107c076881b0ca6 0x11cc0ff82450d0e) (w 0xc3c1648552861f 0x8ec3bf81ff0d0e 0xb262bc86868477 0xc142bd883b0b5d)) (q (w 0x7fc11d82c90ee6 0x7fe37386870cf2 0x8ee26182030981 0x2d621580b507f9) (w 0x25da164c6e50dd5 0x7fc3c3430f81c2 0xff606e889883ff 0x28c213fc27f03fd))) (q (q (w 0x62c25f442b88b6 0x10ae227842a8a33 0x2222a9c305071d 0x2a605480ad030e) (w 0x19e6334881f1195 0x18fa2e5c1090b95 0x11b231fc10701fa 0x1a7c2e782190ace)) (q (w 0x1a2236c695103e 0x7c1a343f187e2 0xc2c1818956803f 0x9dc448832f0d5f) (w 0x1e82372c0310ede 0x1bca373c7bb0062 0x25ec3b846ef85c2 0x1c7623385a28e0b)))))) (q (q (q (q (q (w 0x1d8a394c48710a9 0x1cce3b0872f8842 0x1ce636b81710e29 0x16ac19485590af5) (w 0x2204329861f0d2a 0x1cee16d857d0bfe 0x194c34f86271665 0xb6c2be89050d26)) (q (w 0x1b2239ec695103e 0x3841c843af875e 0x116c4f2473f81a2 0x108c3b24741889e) (w 0x344070829a8e87 0x159c581860a8e8b 0x15ec52c82b08e9b 0xca411685908ea7))) (q (q (w 0x13ec5d6475785be 0x1dde22e8be48ebf 0x4d228ec10b0a39 0x244b34135891e) (w 0x14ce0c385328f0b 0x15023c5c18517c5 0x61411145418a1e 0x1e9e5328b668447)) (q (w 0x212298c5150a61 0x150412f4007800e 0x68e27c81a2810b 0xb520fcc4f903f1) (w 0x22040b4425f8a02 0xb5608a859682d3 0x1e42049c9dd0125 0x1c5a27cc7df086a)))) (q (q (q (w 0x1fca2cbc71909ee 0x1a623dfc7fb09ee 0x141c3b7469980de 0x1fe627d87fa8fdf) (w 0x20262558805097d 0x205e3f985050edd 0x55210ac21512b5 0x245a410c46505e2)) (q (w 0x142456148238afa 0x3fc084865e9053 0xfc604183f0907f 0x135a42bc4531599) (w 0x125458f4867860a 0x220e2da865690e3 0x27f2444c1751571 0xc43e4488b87e6))) (q (q (w 0xd244fe48998842 0x29ba44dc7c91536 0x1f5c44d889d891a 0x226e232818b1132) (w 0x10843eb84651139 0xfb4445489d8316 0x9cc1f3864c9117 0x17dc4358b6d0c8e)) (q (w 0x16bc2c185470a8a 0x1fdc3d889ef0b5a 0x1c64185809b0956 0x1fb45d78a230ffa) (w 0x125c4fe839d077e 0x222c25f84730926 0x62c2328871113a 0x12fa04dc4210fae))))) (q (q (q (q (w 0x119444d83ed0926 0x1f5a2d6c09b0316 0x26c3e485ad0062 0x108457187c88137) (w 0xfa44fe45ad8fae 0xb1e16389fc8bef 0x1eaa0cac1890329 0xb2c0b8830b175e)) (q (w 0x125438c87fd032a 0x16b404d86db092e 0xb1c2328acd1766 0x6562d68465082e) (w 0x173406c80ed032d 0x1e1440d83970f02 0x2ebc3af861d0172 0x15e43cb86a3065e))) (q (q (w 0x1ff4185827b0e92 0x26c36d81710b66 0x27f42d68a89025a 0x11940c484bf07d2) (w 0x17dc25f4197832a 0x65c38c817f11a6 0x27f20cbc5ad08ca 0x16b40cb8493091a)) (q (w 0x1d7c1a58a82832f 0x5c435184f3175e 0x16b425984970e32 0x65413d85b30ffa) (w 0x26e0cb809b0db6 0x26c0cb81890129 0x65618587288137 0x65e3b780310ec1)))) (q (q (q (w 0x221a10bc491042d 0x117c56742c7831a 0x105e06e814e872f 0x286211ac53f0469) (w 0x25921bcc3790766 0x117c07343b389fa 0x12ce15b893481cf 0x4ae0958453086d)) (q (w 0xa0221bc44f14a9 0xa7410a8209046e 0xac210ac0df0376 0xa740e582cb10b6) (w 0x1bfc06f81bb042a 0x22aa10ac79d0606 0xa74165895f102e 0x70c40b8872846f))) (q (q (w 0x1e741818215046e 0x3b421087dd0216 0x1c7c0c686df02d6 0x49c0c486ff0306) (w 0x60c093421581be 0x15ec447838e846f 0x185431382f68503 0x109441887ce85ef)) (q (w 0x37c0678640871f 0x3c651580f08b5b 0xcb22fbc0770e19 0x12ce3ce84b301fa) (w 0x1f3c45582cb161d 0x1fe2323c2bd0842 0x1c7c323898d0a82 0x29f425980eb110a))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc15e84210f9e 0x12ce16587aa81d7 0x1902187c30f1109 0x15063938939149a) (w 0x1fa2323c4250f9d 0xd34120464d884a 0x3fc320424197ce 0x1fbc372470d8212)) (q (w 0xb2c2e282a48e53 0x2cbc3108175117a 0x60c08f805f04ee 0xaf43b787ef01c6) (w 0x17140a786fe8b8b 0x2abc36f414f81c6 0x22120a7c0e3029e 0x53e0a785c59062))) (q (q (w 0x952310c44f1079 0x1ca23a4c45b01c6 0x53c38f816f057a 0x1fa441e845f0dfe) (w 0x107c07687528e53 0x74c4038b5506b2 0x15d424987fb0ae2 0x1c7c18187290fba)) (q (w 0xaf40a7876f0fde 0x18843a489f70f36 0x9dc449414f8fd2 0x1ca63f7876f0606) (w 0x1e742bc86e50fb9 0x1fbc37f816f0e52 0x1b963f4883d08be 0x60c11b830f0241)))) (q (q (q (w 0x8de0a787e901c6 0xc3e11b86e50e3d 0x54a2a0c0e30a81 0x1ca618586e59122) (w 0x1d263fd8b3b0e05 0x15d43a48571100d 0x1bfc16386df02da 0xa8416580eb0fba)) (q (w 0x53c11b871f061e 0x38c3f4883d08be 0x53e427854081d7 0x2f4098812913f5) (w 0x12ac071811f0bee 0xe3c44240bd81d6 0x1b7a05ec0eb017a 0x20c438682811176))) (q (q (w 0x1c7c18184230fba 0x53c3cd87ef017a 0x3ac071884f0ede 0x3cc0d485c2817b) (w 0xac45888c1701de 0x189c30a86690dfe 0x1b7c34f8695030e 0x1e740e982810af6)) (q (w 0x1643fd876f0d5e 0x15d436e83410fe6 0x1eec3ff89511532 0x1660b580eb01c6) (w 0x48c53e87270bed 0x1fbc02c413181c6 0x3ac21187dd1062 0x1c7c05e8131057a))))) (q (q (q (q (w 0x3ac1c7870c80b3 0x53c21187dc829f 0x171402cc0eb00b2 0x3aa098c131029f) (w 0x1fbc5aa416d8846 0x1fec09882bd0ede 0x107c2ba879d06b2 0x27ec40384310af2)) (q (w 0x5b43ee883d0ae2 0x2f402c817d029e 0x16607584ab01c6 0x5ac34740bd8c8e) (w 0x74c2ba87fa81d7 0x1a7c30a82b10263 0x2c2c3b787ef0af6 0xc0c07684250fd2))) (q (q (w 0x10843ee81050e3e 0xa3a0a7c0590f9e 0x185415882ad0516 0x22ac34f8247059e) (w 0x1dbc3f7857b1122 0x5bc18187bb0ffe 0x85610a864c82db 0x53c37f816d057a)) (q (w 0x1c3438f801900ee 0x10843ee80ed020a 0x1b7a0a7c0590f9e 0x214c0c688070272) (w 0x10940b087e90e3e 0x6f43a88201108e 0x107c19a816b00fe 0xaf4067864106d6)))) (q (q (q (w 0x1f3c21087dd0e1a 0xa7c09cc0df00b2 0x6ec3864161857a 0x1f740b086dd053a) (w 0xaf402c87cf0842 0x1b7410a870c82c3 0x1f3c21087dd057a 0x1bfa0b6c07f00b2)) (q (w 0x15e43ce80db1156 0x10843ee81610596 0x19320b0c0590f9e 0x1fe40b0871f0306) (w 0x37c38682bd066a 0x1643e784210fba 0x33c32082bd00de 0x13cc3a8406f81be))) (q (q (w 0xdac03781bd0272 0x1fc06f80cf0c82 0x1643e784210fba 0x424563406f82da) (w 0x1f3c21087dd0273 0x277c3fd416180b2 0x4c609888fc82db 0x15ec1b5841f08e6)) (q (w 0x4240b0879b060a 0x1f3c3b784210fba 0x201c03787ef00b2 0xd641b4816c82c3) (w 0x53c0988473083e 0x1fbc2bd84210fba 0x1643e7806f0ede 0x209a098c807060a)))))) (q (q (q (q (q (w 0x42c090414f862e 0x16b4098879d0f36 0x1f3c21087dd02c2 0x10843ee857100b2) (w 0x1932098c0590f9e 0x1a8c13a86df031a 0x58638f816b100e 0x5820b6c3030dc9)) (q (w 0x2f43f481830ae2 0x1643e784210fba 0x1bc3f781310ede 0x1be5bb83d080b3) (w 0x2f627b84c70709 0x10943bc827f06e9 0x158412b83288263 0x1a6c1f386270d12))) (q (q (w 0x1d6415486050d3e 0x17cc13683d30c8a 0x148c29485810efe 0x1e0c2c985950afe) (w 0x10ac1e0824d0eea 0x1de409e84390406 0x13820b0c77d079e 0x5ac1fa86cb04f6)) (q (w 0xea100c23b097a 0x2efc365403b84f6 0x15ec34f86270076 0xbfc57786168407) (w 0x93410c421585a2 0x1df211bc57d0a06 0x17cc31542478262 0x6a42bf80bb0503)))) (q (q (q (w 0x140c4cf89170b2a 0x2ee40f86690a46 0x15fc12b821b09a9 0x185c4a383290aca) (w 0xedc1e3869f0c4e 0x1a245bf874704ee 0x19a440f85230d36 0x12fa0d4c5030d2a)) (q (w 0x21740c488b90b16 0x2ec21c844d084e 0x1df43a383c707be 0x1a241db8b7f0262) (w 0x19a440f82770d36 0x6a44c882e10d2a 0x140c29187790af6 0x2ee0ff87830eea))) (q (q (w 0x5e41b882bf1289 0x7bc24a841f15ea 0xffc0ae83690a46 0x140c0ff83cf0dd6) (w 0x2ee3c080bb048e 0xc2c384817f0989 0x10ec5c0877d1712 0x10e41ef874710d6)) (q (w 0x1bac4118b7f1672 0x196c334881f0d12 0xaa434a869b04be 0x16d42be8237042a) (w 0x1dd43c180bb0f12 0x7fc29185890a06 0xdb450940bb84ee 0x148c0f883b682f3))))) (q (q (q (q (w 0x1de409b877c83e3 0x1d1c5b08b4f033a 0xb4416f8b7f03e2 0x207c33986891322) (w 0x1a6c0d483410cd2 0xaa405e86950d26 0x148c28187750f06 0x27a205dc1ff0176)) (q (w 0xe7c2fc886b0c5a 0x150c0e784ec833b 0x7c605d877e8353 0x23b210ac4491205) (w 0x10e41c64237860a 0xffc2bc815c84af 0x8ee0bf823a84bf 0x8ec4c882570401))) (q (q (w 0x1de413f86870f0e 0x11cc511892a8403 0x1e1c2be87810402 0x9fc34385b517aa) (w 0x2e22100c5a70ef2 0x804384830b090e 0x1dec5ea81310efa 0x1de413f86870f0e)) (q (w 0x582098c25f0aee 0x80622f86eb1322 0x199c101884d0e9d 0x21fc53e885d01a2) (w 0x265c3bf80bb0eb2 0x1e241538a5b14aa 0x1a1c3c382470262 0x2f5412f877904fe)))) (q (q (q (w 0x15dc5ea82010aee 0x1a1c3c382470956 0x2ee12f877904fe 0x902098c3010b81) (w 0x282415842018a12 0xc140e984ff13be 0x91a120c69f0c2a 0xfa4123425f9362)) (q (w 0xdcc2b7878084ff 0x1dec210827f1462 0x146213fc24707de 0x4dc16442c788be) (w 0x10843bc80bb0ee6 0x1a1c3c382470ef6 0x13cc59a8baa8593 0x97c38483490592))) (q (q (w 0x10843bc827f093a 0x166212fc2470ef6 0x13cc5d5898700fa 0x584101407d848e) (w 0xb1c375899100fa 0x10843bc84ab04be 0x1a1c3c382470ef6 0x5fc0a3407d84fe)) (q (w 0x5c44394161893a 0x127421942038606 0x1bac22f82030e12 0x15ec34f86270076) (w 0x10843bc80bb0ee6 0x1a1c3c382470ef6 0x1f603e86cb04fe 0x261c359834d0aa1))))))) (q (q (q (q (q (q (w 0x1dec21087790d0e 0x15c43c4807d048e 0x8040f8407d8f12 0xfbc1a48a0b0eb2) (w 0x1acc0ff8589048e 0x7c633881ff0b12 0x7fc3de8bd50d15 0x1f405d8773060a)) (q (w 0x264411d87088403 0x194c3bd821d1276 0x15d42398627103e 0x2e2434f86950d26) (w 0x16d410081f10af6 0x1dcc0ff8589060a 0x1f42d382470176 0x16d41cb899083e3))) (q (q (w 0x16242d38247043a 0x1a5440f869f0c4e 0x1dcc2bd86930ca6 0x1c240ae807d0176) (w 0x1a4c329877b130a 0x1f45c484730af6 0x1dcc18281f106d2 0xd4a03ec07d0176)) (q (w 0x1dec2108779086e 0x91c4c3836906ca 0x1f60ff807d03e2 0x1a6c344827b1089) (w 0x1f603e82008177 0x2b620aec4250fa5 0x7fe06381f185ce 0x2802100c3c909d5)))) (q (q (q (w 0x16fa11dc45108c2 0x12645004247874a 0x1d3426b425f891e 0x1f1a13fc30503a6) (w 0xafa164c0310842 0xc3e08f812100f2 0x2eba19ac4230fc1 0xbdc46743498aee)) (q (w 0xae453a42f78b9e 0xdc60368a4486a7 0xdc41b9c0fb0535 0x1f7421087ce86eb) (w 0xe3e2be88c0870b 0x962095c4910255 0x9442a581d70496 0x276c12c424b862a))) (q (q (w 0xc54128854b03ae 0xabc12784b084a3 0xa6a127c2830b9a 0x966103811f00da) (w 0x7fc17384491165 0xe5e066829a862b 0xa6a12ac45b04a9 0xf1e49c89730272)) (q (w 0xf72126c24d16c5 0x9321e7c3630926 0x10843e843d185ce 0x1bca215c7df07bb) (w 0xad2219c6f50842 0x1f22025c04d0096 0xe42026c7d70842 0x22643eb402b8056))))) (q (q (q (q (w 0x113633287d28877 0x2412164c2c90fa9 0xfcc26244b18ace 0x146616f85fa89c3) (w 0x1be2258c4b10525 0xfcc4f245418e5a 0x69c440874a8aa3 0x160421c863a8b03)) (q (w 0xb3417f884a8b03 0x207c468458b850a 0x25ba2ccc5230cd2 0x9dc1db45ad915e) (w 0x16fe14188e0876f 0x148c334881f13c1 0x17ce12480f68b8b 0xb5218ec3050639))) (q (q (w 0x185456982d5808a 0x12bc0fa896f0d62 0xaaa0fac2db060a 0xb5614182ad05aa) (w 0x14ea2fbc92f1045 0xdda302c3050602 0x2c00880150736 0x1542005c46108ba)) (q (w 0x13042628657091e 0x4144e9439b831a 0x19e42688598898b 0x1ba2268c81f0a46) (w 0x154c369455181ba 0x13541f1821a8aa7 0x266c5b685650ac6 0x19a4344847510a2)))) (q (q (q (w 0x145c2a385450ca6 0x215430e861f0c46 0x9dc153800d065e 0x11ac37a421b860a) (w 0x1666578876e87c7 0x22230bc2e10de9 0x22605680a70472 0x114c053c0110b79)) (q (w 0x29a056c46316a6 0x62c27040a7802a 0x13862a28b188473 0x2e422decb910c15) (w 0x119c0534623859a 0x17f4569462d88aa 0xe7c2b145fd8afa 0xb6c18e463b8d22))) (q (q (w 0xf5e18183d6863b 0x195c320c48f014d 0xa4a11cc2390982 0xa0c065896f0282) (w 0x6b40ce40cb85c2 0x218c2a68b830786 0x148c3918a5707f6 0x19a429f82a7001a)) (q (w 0x1aec34486b90cea 0x1adc40f857d11de 0x16520a0c4f5170e 0x207c33c82930806) (w 0xe845b0419d9102 0x11c21d0c55f0ac6 0xe2425e84c30312 0x9ec4b443c38726)))))) (q (q (q (q (q (w 0x207c33f819c87f7 0xc14474419d8a46 0x6ac49e44038506 0x1962238c2730a4e) (w 0xbf4098454d83a6 0x19361fa83ae8263 0x273232bc3591161 0x6b446d465989ea)) (q (w 0x3b42e641ad868a 0x199e06e88b8868b 0x1f2338c6bd14b5 0x10dc4f24675933a) (w 0xfbe33783ef07d2 0x71233fc3630989 0x14dc22d863901ae 0xe0c26e88cd005a))) (q (q (w 0x1d7c1f7834d17ce 0x107a06bc4f30cde 0xd8c4f3410f821e 0x65e2108196838b) (w 0x14842918b070ecd 0x14de2688a5e86c7 0x1a4a343c83d00f9 0x1a46182869f1696)) (q (w 0x15ea357c7550af5 0x166410a46b38ebe 0x22aa10ac5890dd2 0x4e235bc6e90b32) (w 0x29441538189057e 0xc543b287630dd2 0xa342be84250842 0x1ba40b78214862b)))) (q (q (q (w 0x218416d8402842b 0x5bc2a846b9817e 0x1f235cc7610d72 0x1ae410a80db062a) (w 0xc562b88762842b 0x1ae610a87710842 0x218416d88490629 0x1ae410a8771017e)) (q (w 0x3a6074807c842b 0x1ae62c4859905b6 0x1dc235dc4250ec1 0x15cc3ad46bd8ae2) (w 0x36e06d807c8d97 0x158236ec4a313c9 0x1f2a2b0c54713b2 0x241a372c7ff0062))) (q (q (w 0x57c55743f387e6 0x29c0418069104a 0x61409e8be9066e 0x2fa4537849107e6) (w 0x1f2034c13d030a 0xa7c03e4083836a 0x616151807c82bf 0x1f20dac2a100f9)) (q (w 0xa9403e40e381c6 0xa7614e807c853f 0x1f2072c0e500f9 0x37c03e40cf819e) (w 0xa8615e807c81bf 0x1f20ddc1bb00f9 0xae403e42a3856e 0x6f60de807c854b))))) (q (q (q (q (w 0xafa0e1c1c300f9 0xbc403e42b7851a 0xaf6177807c8573 0x1f215fc84300f9) (w 0x23d403e42ef92a2 0xbb6176807c85e3 0x1f21f9c93900f9 0x34c03e46eb92be)) (q (w 0x1c264d0807c81a7 0x1f2386c8a100f9 0x260403e41338266 0x1326264807c8e4f) (w 0x1f2254c4a900f9 0x25cc03e42138426 0x1d2e4b6807c8e93 0x1f23a6c87500f9))) (q (q (w 0x29a403e474f960a 0xef61de807c8ea3 0x1f23a9ca4f00f9 0x195403e41c18382) (w 0x1d66562807c8cab 0x1f2043c08700f9 0x17ac03e44a7894e 0x1dce1468a8c8bd7)) (q (w 0x1f23bacb0f00f9 0x188403e477990da 0x1dee410807c8c43 0x1f202cc05900f9) (w 0xf1c03e435386a6 0x1396272807c878f 0x1f2146c28d061d 0x3d41eb407d9372)))) (q (q (q (w 0x49403684e4861f 0x9e41bf43d78242 0x13fc5c442798a0e 0x20541e6865c8efb) (w 0xdf232ec57d0b56 0x1a6c34486930ca6 0xc3418985f886fb 0xc2e185dd01f2)) (q (w 0x115c23480a68007 0x140435487d481f3 0x27645c2430d89e6 0x196c2af8b810586) (w 0x1a2434a881f049a 0x194c50f868b0d36 0x15f42bd8b950d26 0xc421087108587))) (q (q (w 0x1c4421087128627 0x11a601d86d888af 0x17122eec3e90bc5 0x2d3c5cb886b0686) (w 0x14621a1c523103e 0x12945a8451985a2 0x14ac5a68230894b 0x207c25842318a46)) (q (w 0x133c28f44b19102 0x15f4182828311d6 0x1a442bd451f85b6 0x201c29180bc8bc7) (w 0x20bc4aa80108d53 0x102419e810906d6 0x213452d80d10012 0x1a943d140118816)))))))) (q (q (q (q (q (q (w 0x15ec2e48694867b 0x148c5d786288eff 0x1e063fd87fd0fda 0x1962354c6a90fe9) (w 0x1e7c3ca879d0bee 0x5407f882e8bef 0x56008845b089e 0xae1bd8a170055)) (q (w 0xaa3c1c34d1532 0x178c354402b880e 0x1e0c2b88baf0bee 0x1e0420683410012) (w 0xa6c02883cf0a7a 0x1e0c015840d069e 0x124c2ba80ed0af2 0x17740e48571105e))) (q (q (w 0x117421c8009014e 0x54008845b089e 0x114423081c88023 0x29245568b64802b) (w 0x194c110821f13de 0x15ec23886930ce6 0x29fc3c7402b89ea 0x1f2c00981410ec2)) (q (w 0x11cc01587c28027 0x17741ce84bf1246 0x29e43d087cb014e 0x146273894f0306) (w 0xf7c36980bb0af5 0x253c0c184bf177e 0x157205dc4f509ce 0x1a6c05e8689073e)))) (q (q (q (w 0x1f0c015857b0a4a 0x253c3d087cb0cfe 0x2ea015c4f509ce 0xac3bb80510922) (w 0x174a009c0130f9e 0xde4569851114fe 0x19cc41c83590836 0x15ec34f86930c2a)) (q (w 0x1ddc1f4867f0f86 0x13d4273894f0176 0xae3e3801308e6 0x20e432c807f0cad) (w 0xf7c339866b0ec2 0x20d435386ad143a 0x13d4273894f1046 0xa02028c5230afa))) (q (q (w 0x295c41c80270792 0x1a0c1d286690ce6 0xf7c2ae88190d0a 0x14421c8429097e) (w 0x11cc01587cf0a46 0x1f1c26384f50026 0x253c0c187a10f96 0x15a430c401389ce)) (q (w 0x1d2a013c6730556 0xb9c4ac402b831a 0x2ee1f483c280a3 0x5060e880f3055d) (w 0x2ad2110c1a10f99 0x2a62140c28305b2 0xf8c3ee42af81ba 0x8d21cfc2db05b2))))) (q (q (q (q (w 0x74c2574235860a 0xf3e16c86f48787 0x184426b867702c9 0xf8e18288df0a7e) (w 0x219a203c43912e9 0x16b4149442983a6 0x110414182db03ea 0x1106181871283eb)) (q (w 0x482238c131164d 0x2d840b244d7914e 0x178e3a7851c8b5b 0x1bd22fbc1770de9) (w 0x7c605f80dd03e2 0x1a8a308c0e31531 0x1bd43ef816f04ee 0x1f5c06d84ff0ae6))) (q (q (w 0x18661658577036a 0x49a32bc5b1065d 0x1bd403d865981b6 0x5ac0b8816f0daa) (w 0x195c18187908cd7 0x1f7230cc66b0c32 0x155425380db0c2e 0x4ce16581330426)) (q (w 0x4cc3b182770c31 0x129e41b88108267 0x37c45387130c22 0x6d4272806d0266) (w 0x229c25341338596 0x84c2aa861101be 0x129e0de818502ae 0x5bc08e80db0de9)))) (q (q (q (w 0x13ec3eb461982d6 0x6f4099868f0d32 0x155425387130c32 0x15cc3c846578426) (w 0x1eac3ef83030cef 0x99410884f30f66 0x6f409986190cae 0x129c38982130aaa)) (q (w 0x195e27281848c33 0x9942798303012d 0x41c104820d0f22 0x1c4c30c865700ae) (w 0x6f41098555094e 0x16c408d40978266 0x195c00288a70606 0x25c3b181330f22))) (q (q (w 0xc0c335832a8427 0x4cc10981c3114e 0x1d8c2d885e30f22 0x6041eb4213812e) (w 0x9d418186d50e26 0x1d8c09983310656 0xf5a253c213012e 0x84c25383d782d6)) (q (w 0x129e04b87630b62 0x189c13a83d70661 0x4821ebc57b0d3e 0xf5c36a806709ca) (w 0x1e442bb87d709fe 0x25c3b18213094e 0xfb404445558266 0x155409245b18712)))))) (q (q (q (q (q (w 0x6340ae45558426 0x13fc1eb86d50aaa 0x129c3c885770fae 0x4cc04b87630426) (w 0xe3204bc6110f86 0x1d8c3b8819705b6 0x1a9422f87e88267 0x159c2c8415d85b6)) (q (w 0xf5e1d6846e8427 0xa4c36385690351 0x1a4c2e7867305c6 0x1f9415482e70d3e) (w 0xb8e3b287e30dee 0x6942b481a90d55 0x68614c82930342 0x6a617384450b91))) (q (q (w 0x10ec3b1839f0341 0x8941fb81b10062 0x1a7c2e783df075a 0x1a6c34486930ce6) (w 0x6a43ee41a18af6 0x1fa20d4c7d30dea 0x18b40d4842305c6 0x6841bd83670353)) (q (w 0x6862bd8695007e 0x116c4d389b7014d 0x1b452a834d086e 0x6c604684bb0536) (w 0x1a540d483eb136d 0x2fc08a81a10af6 0x2b820d0c06d007e 0x10c41eb41a98a12)))) (q (q (q (w 0x71420f837b0c5a 0x716036810906d6 0x6860e2875f0341 0x2141e983ad1199) (w 0x2a6417781a10a1e 0x6c40e2806d0352 0x295404684bb0536 0x1132042c34d055e)) (q (w 0x2d0c14a41a188ba 0x23c04441b183e6 0x63406e80e100ce 0xfb41c487250e7e) (w 0x270c1b285108113 0x16c4017808500e6 0x1c1a039c18d07da 0x26541dd875b0d6e))) (q (q (w 0x1ce03d8072811f 0x48443f85730265 0x1c1c35b875b011e 0x49a047c7630062) (w 0x23c038811f0566 0x1c1c21c86b70eb6 0x1cc1ec8091097e 0xfb400887630062)) (q (w 0x1c1a039c18d0112 0xb1c19b84990e0a 0x194c0c6807308be 0x1d8c0cb857b0d26) (w 0x1ba2039c3ed0022 0x15ec34f86270076 0x1b240088763032e 0x5fc441407380e6))))) (q (q (q (w 0x169c2be89150e0e 0x6242ee84be8113 0x117c04487710932 0x15ec349865300e6) (w 0x443b181970062 0xd3409d40738726 0xc406b866f07de 0x22627980110ec6)) (q (w 0xe6c5fd407380e6 0x29c12a86b90d1e 0x1d8c0cb848f096e 0x22403987410022) (w 0xebc374408f82d6 0x102a06bc189177e 0x23c06b40e18e82 0x15ec34f86270e82))) (q (w 0x1d8c0cb80730112 0x854365408f8022 0x23c25f849d0e0e 0x65c03980e10e82) (w 0x47c0110ec6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614015394803177156301048845757890564),(3,68009641239055924328562821),(4,163),(5,1139534415615705294),(6,1491011),(7,1153045213960839328),(8,15101255893),(9,564568667813622357664580927541),(10,9335065932723656384674),(11,702641815212294172),(13,10920940888539839766533),(15,1459212463857246217),(18,3099395315889445421062),(19,8377402720568368475406257415856166),(20,981897982156251301),(21,1013411080959991860),(23,7674732831760427630725),(24,16980287575),(25,139649050722388),(27,767571186850204326892520382473),(28,85771571437601),(29,175930249289745),(30,623991905946860888497117528197),(35,886458763716739102561779728391),(37,855785096552194183),(38,126458200227942),(40,14020088513048594522141),(41,113260906135695),(42,57178765631505),(44,16912449588),(50,9740317738225044078596),(52,76472860080309007312625748),(55,4259929638372505564529667108889528488354496556),(57,1013427028039630888),(62,120960574529588),(64,37782732347132897147518996),(65,95119098552372),(66,1876181),(67,626465669482802030621150445620),(68,1013427025421869096),(69,370272078236985594391291418254612587675654),(70,1745029),(71,9408852904619978063912),(73,63477857651016838702289960075111202847),(74,1013431975707672733),(75,1031441974760751156),(76,1720444884026351671),(77,1139537164662710374),(80,175925014814737),(82,1144031411796680757),(83,14631420108),(84,515044718053547153251739172996),(85,14906410421716219519008),(86,123709890871453),(87,572013784034836511),(89,3099179117818564100100),(90,2150170652589545835751205056823317),(91,101165808377992),(92,125909182636167),(93,9445867996555345821903),(94,59380540940356),(101,940927521831035338323241902109),(103,10000425012),(105,968361341596360756),(106,66498779238544706425299091),(109,10537312308),(111,10000310324),(112,8301994213150901305384),(113,14295408692),(114,86321663090740),(115,123709353599109),(116,117108525670452),(117,88517665849392),(120,421967749342211455522458759613479662010372),(123,589386673847065438610858651662851745628200),(124,121510330744989),(134,959367336615452819),(135,999917328065093779),(136,999917328669073543),(137,572014330502176785),(138,67),(140,1441185969176043549),(141,175926021685289),(149,123709756268701),(151,114362498449541),(152,1751958533391704108),(154,140204712927451),(155,123709353918621),(156,118209849327751),(157,127557309071495),(160,11437229051169969790983),(162,468403501056368657),(163,8302034749398522790045),(164,1387155418031472669),(166,14647097636781151133702),(167,115463853326531619520241686),(169,1441185968370737169),(174,9298154425771694202933),(175,103366442385460),(176,9408852904619977990301),(178,13208422760010325221414),(180,8458022326779394266463513256206342),(182,468404600568012817),(188,1044962121102794887),(194,101166076821556),(200,421967749017621098016838501415330152333316),(201,63476924660175675225222222718249041960),(202,4685968438513214160927),(203,92367298945064),(204,1013406683718885509),(205,886463599641382996314285588558),(206,126035128849273411139502133),(208,1139532216122646624),(209,13909308957866978517030),(212,1040457421158416519),(214,257522057164249040121491521541),(215,10773132750418941878276),(216,419245490406791950403391823703690264518660),(217,10773348927599370608644),(218,103366442254388),(219,1008928926104912016),(221,92919806599220),(222,125905424130100),(224,1139538264442904628),(225,125905155432500),(227,1026915284316102788),(228,981902929958592674),(234,1144014372185038888),(237,262460819745340580137078677510),(238,117110337618053),(239,49187399129987718660769329979488239625),(241,981897982155915292),(242,7181353014),(246,1035927981732978822),(248,762635749590127712468703043637),(250,38388006895679352244461621),(252,1072164286016540534145626316841),(255,11363757346091440709661),(256,108202919607636519910367311),(257,57178295885841),(258,959335446616973364),(259,87971467542661),(265,1711436585125773363),(267,9445746396066267529375),(268,208915598884909),(269,314468205776475773916842106912),(270,115466436739914813579690039),(271,13208337187768913027151),(272,89464532510094128935411720),(273,1013430876867125393),(275,860288145685758111),(280,309517956960900548364993863684),(282,572013784303329321),(283,11806488217657130016797),(284,77380661308244732228640913),(285,9335065932723589333078),(286,4686035995257209094175),(288,113949449821391272542658601),(289,13909417048110218911785),(290,3375208),(291,1711436586065436741),(293,8620910540316525224013882622099503),(294,572025879401398332),(295,421967749342159459622661977496996930535428),(296,1052364497245899770231578312751),(298,123709353992340),(299,995365345026703420),(300,720662262109601938),(301,4683329372747963837720755194552199719877443610),(303,9408852910117939150934),(304,8456593494),(305,139654017433743),(316,22542404427784),(318,208915598762037),(319,4685968447862754172969),(320,2287643992258695634966),(323,3837341632337058996253),(326,6715335501243961450549),(327,2150098843603716459575852614696964),(331,1720444884832075831),(333,9798992004),(334,846777896022474804),(335,103365100077108),(336,12416524340),(337,101717107875892),(338,12416639028),(340,3080233),(347,101717040758837),(348,139100905775156),(350,139100905906228),(351,9408979012007419551796),(352,1720444883556851799),(353,38388006954238243437871170),(354,130870721258093759498174490),(356,139103523487844),(362,767548819398283230912360726549),(372,1711436584051908637),(373,307041168527758110209454997532),(374,1139514621251829812),(375,14295793716),(376,101166680801332),(377,1441221703773847599),(378,1153045214095073440),(379,15975159623998408925225),(380,123709488152735),(387,1720444884026376251),(390,9298122900581550727254),(391,4612077861835095932959),(393,139098824826910),(394,140199007535144),(396,57178631512096),(397,113945095885372422286073888),(398,572025875844210708),(399,8117414157133750182035),(403,111230510447896279101448225),(406,9297839136966555172918),(409,21104030009140724628202379155176013868),(410,125359358771287),(413,224307217989731),(414,9297861631869779877908),(415,4686035992507624710161),(417,567611759361752436411184634296069907660844),(418,1396198901773951029),(419,1459212463857246212),(420,15302320233),(425,117110270623796),(427,69827377815614),(429,544757999374687866886466633860),(430,1657394489109307437),(431,1468220762757849094),(432,1468229558850871302),(433,8523355121141808996392),(439,122060220784775),(440,101165808476295),(441,87421308944516),(442,828750303037939844),(443,981902380739707084),(444,8560316192426536075462),(446,13909417057456134676528),(447,468400752277356552),(450,138552828133500),(451,15053020595190753755202),(453,122113314174696521050980384),(454,572025879132864572),(455,4686036004055584063548),(456,932334193106534532),(458,13208337187768711503919),(459,86321663099012),(460,1657381843852976176),(463,8154424768003639320629),(464,61146678563865985976694842920517632044),(467,4685941425714160394293),(469,127557107761288),(472,932352885542494341),(473,13577375654783446548521),(475,1657393389731881001),(476,14020088513048997437500),(478,1139511871801630772),(479,1139536613564719249),(481,38388006922706995309355049),(483,118209849327668),(487,963856087936114741),(488,4686036004056255078429),(490,1860056470931300383),(493,72240955565824604694970503),(494,139652204838999),(497,4685941425712012894246),(504,7563885733583007129735),(505,101165808263220),(509,11806488197314285658129),(510,1013427024684040328),(513,4685743240939995136020),(514,87970862522377),(515,1153045206041075745),(519,1044962121035686024),(522,9445746393866841620625),(523,15101239453),(532,38387896273771601955577897),(533,139652339761278),(535,1387141674538803220),(537,117661972529180),(538,1441221703773904944),(541,139103657705574),(544,963857187447758903),(545,69825967939601),(550,139103255052384),(555,117661972545566),(556,1139540462795194525),(564,11806943107062380134429),(566,1697925782552551465),(568,262473513798528459466831339524),(570,1720444883154198590),(571,572014334193680446),(575,122407650373614628820762655),(577,1148538315798208669),(592,2576175536713622981926657091674158),(594,140202162569375),(596,1026921880177770548),(599,4686035998005652791334),(600,15385147566804842225684),(601,103910828654624),(602,1612358492567167043),(610,118211393142943),(612,81922609545268),(616,126038375674401963039825980),(619,6789122476438213804062),(620,13134644787616005259300),(624,314474553006017673191443873838),(625,13578406989543475290157),(626,963852242866847796),(631,3991977687542609296293890848450006720660520964),(636,96723437479030160015982640),(649,51509329287318229683920250671667920900),(652,1842040974185308206),(654,100615448461398),(655,38388006931716393587351584),(664,37480722248663321169739820),(665,990895282651799685),(667,7858979576871576707132),(668,1612345298226036774),(669,311994441502579288907440308268),(672,8412417927876459175964),(678,1333122118241820708),(680,959359089606197276),(681,792345703524317254994677391401),(683,210560637960224),(685,106389493953196283132256288),(688,115465993148859566279753775),(694,1878068121400131634),(704,1032506372676056076587421311017),(706,1720444882952609823),(707,7248584771),(709,4685927890723740713001),(715,1035953269224841246),(716,1134999475543580712),(717,2150170653798176453410861072367660),(718,108210667240147478122979360),(722,1387164214124494893),(724,7748194942240954539450896461873196),(726,59485447805278895799877928466895962150),(728,557135585493246925617446846596),(732,11437553313092724973609),(733,2433128),(734,421971238626584755520611895132466763333638),(735,1387177408398270484),(736,1751958533056086060),(737,1823994134176776196),(738,15385147564608570753092),(739,1657385142991847465),(741,118208238616711),(742,1396149973036736534),(743,3547445),(744,3137845),(745,117661972742198),(746,3350793),(747,3318031),(748,3547409),(749,468427691117584413),(750,15101280465),(751,3318049),(754,435612606965043339685143058709363996901382),(756,3252519),(757,828731056550551604),(758,1396163716931960863),(759,3547433),(760,1769972931565568044),(761,4828255632155160073100154074422081500387541031),(762,1783483730447679532),(763,963856088674517025),(764,1819512527466643500),(765,1842030525603495980),(766,4686036005152478371862),(768,716158662482231443),(769,14093884489945752133694),(770,274854729019061315146927759404),(771,1711436585126035509),(772,1711436586065502237),(773,1396185707164614694),(775,572010482547023901),(777,572025878662783007),(778,3547447),(779,963856090553565245),(781,12281954406),(784,123709756710964),(785,2150187976193165593699170983927814),(786,15237582619218283118654),(787,3547457),(788,572025879401398364),(789,1747442840008957956),(790,139103053717710),(793,3318087),(794,3318097),(796,756685010740740136),(797,7464808180096620414036533072756777),(798,1441220604396478505),(799,954863736451006548),(800,1148541615004565708),(801,1143994578694602878),(803,138552693194849),(804,1441205211099373585),(806,96722367545348192760823837),(807,11437445226701668032534),(808,3383639),(809,3383679),(810,1139511871331786804),(812,828750302903599156),(813,13909417055807135875151),(814,519972560685190730473846523740230540312606),(815,1008886589873487968),(817,3514721),(818,139103254085719),(819,14295867549),(820,3416421),(822,797206960012517405),(823,15302197353),(824,117111814070405),(825,3383655),(826,103366442131508),(827,140202094542902),(828,126035128867289459990233148),(829,307042076661112988414421516332),(830,118208171507857),(831,14430101663),(832,139102986403949),(835,14765695028),(836,3481969),(837,572025879535616062),(838,1860053722890649650),(839,57178631569440),(840,1697926885889466390),(843,3121529),(848,126034354072493372836585513),(849,572014330502184991),(850,138548934582325),(855,206723622928552),(857,25234817192),(858,4685743240939793858592),(860,7859069662059672608808),(861,116559507628072),(862,118208775307304),(866,1441221702901375008),(867,51177427936563469212387987541813526534),(871,262474118076966323544475885574),(872,11363649242107258052628),(878,67405658192317795200655400),(882,68176902283348),(883,68175560081475),(885,1031425479670800436),(887,954848891298807869),(888,887309742778802308),(894,13208765033582005379170),(897,1441221703773716511),(900,9445872501801958703156),(902,1153060607928541236),(903,711649014467035166),(910,1139540462392680636),(913,1612358492500041798),(915,139103322153012),(916,572014330032414737),(917,1148557008503054549),(918,68726255165481),(919,117659019157544),(920,1396163716932059167),(921,117661972627496),(922,4686035992508094652447),(923,563017030140674077),(924,1008893187614048289),(925,1391682112234962997),(926,1697926886896156725),(928,8302030245798761267240),(929,123156577312808),(930,14295408774),(931,114861087508177387602452557),(932,968375085693034548),(933,828750302098268212),(934,1153060607123234868),(935,125906363392052),(936,1031427681043161140),(937,1139527816062410804),(938,126459139391593),(939,14020966716627682312237),(940,127558717841460),(943,15436415081),(950,24696938537),(953,819743103179194421),(954,117110606331956),(955,1139534415615606868),(956,959370087072161844),(957,76472859846120726573711412),(958,4686036001306804994089),(959,4612154443370196279316),(965,8301967182756440096913),(966,11437553330685045284895),(977,468407350286786580),(979,572025879065452597),(981,57178765885472),(982,1441220604396478496),(983,468403501526155293),(985,572014331307491359),(986,981901280825409620),(987,1387137825308483604),(988,959359089606967336),(991,1135033565236396137),(992,139650191056927),(1005,1720444882952634415),(1011,421971238626495623837783361260723659489286),(1016,59847953106111429574983815),(1024,1711436585126035507),(1026,88517128732700),(1028,8302034753246812422172),(1029,1441184869798633501),(1030,123159665098806),(1031,126456051867702),(1032,15034138836),(1033,15034138709),(1034,1720444885033271358),(1037,3383607),(1038,14093884498192760234015),(1039,3416445),(1041,1711437685778587740),(1042,86321663098964),(1044,127008962281605),(1045,139654017433777),(1046,954846142989500446),(1047,123709488226454),(1049,37783433354957087375491120),(1051,1013411081899655304),(1052,13208364209916567396422),(1053,3137913),(1055,1008924524165496928),(1056,314470321470415540720478142508),(1058,1657385142924738608),(1062,15101239501),(1064,1720444884831944759),(1067,1153045214564933789),(1068,1035953273654026336),(1070,81919253839900),(1071,1387138925356941332),(1074,1143996227424780340),(1076,1657394488773574704),(1077,262470492037476332793191841836),(1079,1396163716932083743),(1081,57178765656081),(1083,963872030854643752),(1084,716158662347915399),(1085,139102516387988),(1086,756693250768879644),(1088,3416373),(1092,1441185968370720785),(1094,3449209),(1096,2629736),(1097,57178765787168),(1098,1044962121103302792),(1099,11363649242107862032389),(1103,1153061707440586911),(1105,2287643992258964013076),(1106,118207634505758),(1107,83021986971678),(1108,139103322153108),(1109,468407350286606365),(1111,3121461),(1114,11363649245956488470569),(1115,14020097521897922011165),(1117,87970997764241),(1118,175925887311904),(1124,1441221706256875551),(1127,1387141674270367780),(1129,1139531116677685405),(1130,139103792046285),(1131,886458763938104537795170590758),(1132,1396149973036736550),(1135,1396185707164639270),(1137,1026920778988101686),(1142,1441205211233746973),(1145,1333121018595975206),(1148,1387155418165714973),(1150,13909417040410885677094),(1151,1396146124611698710),(1154,1711436586065690677),(1157,123705862881296),(1158,1387176309222187028),(1160,101165137297441),(1161,1396146124611698719),(1167,1720444885033271351),(1168,2287643989510319243286),(1169,8302025743298779676831),(1170,1396163716931960851),(1174,9445746393866908729503),(1176,1607853794636169276),(1179,101166278246535),(1185,1153060607928934560),(1186,101165808459909),(1187,1711436586065633340),(1188,101165808402565),(1191,1035944471051493460),(1193,14315123789751604518916),(1198,14020088505352013185053),(1200,1153045214563803169),(1205,66497856797758229383905413),(1207,1711437685778513980),(1208,8781650092015765151889),(1211,117107921592453),(1212,1720444885033402430),(1213,1720444885033213983),(1214,1135007172124975158),(1215,1135033560404377661),(1217,1396163717401862163),(1220,139653278580841),(1221,125356540239926),(1222,138553766936681),(1223,125358553505876),(1231,126035128867289459990429732),(1236,1139540463197847709),(1237,76169115758204124608364668),(1239,130307430523052),(1242,108202698242202934377373737),(1245,16980287693),(1247,1657381842846081063),(1251,1819512527802261548),(1252,122060220391559),(1255,1603420021110669379),(1256,1711437685778587708),(1258,208915598639163),(1259,1711436584052023325),(1260,1720444884831576111),(1262,1603340298196131876),(1266,981897982156013608),(1270,13134550210374026240036),(1274,108312969494662),(1276,118207567093831),(1279,1819512527466668073),(1281,11363649242107862130708),(1282,999917325514866823),(1283,13208332683068297371689),(1287,122060220457095),(1290,8560316187477793636484),(1293,89464348038150891925479460),(1295,1720444885033402462),(1300,1468220762757849127),(1301,1396172513025081391),(1308,1153045213557817503),(1312,4686036001856560750623),(1313,828750302903672965),(1315,101165741252743),(1316,1720444883556876350),(1317,1720444883556900895),(1318,101165808386183),(1320,756691059061342248),(1325,14765695109),(1327,3407976),(1329,7261830578286269596025549368918022),(1333,101167351988359),(1334,3080295),(1336,1013431976714281105),(1337,25233776741),(1340,1013430876330262687),(1341,572014334193737798),(1346,1013430876867518624),(1347,86871083065377),(1349,468403500452388881),(1352,4685941398222678515741),(1356,15369674900),(1358,1148557009039925461),(1361,14020088513049064284205),(1362,139102516387973),(1364,140752589545631),(1367,87421241950353),(1368,2576128491667288936085707345477676),(1369,14295867540),(1374,1139537163856953372),(1375,1711436586065633333),(1376,1013431972687224913),(1380,130307430326444),(1381,1441205210763886623),(1384,1396185707164614678),(1385,1396185707164639254),(1386,15385147558008279416877),(1387,1819512527668027438),(1388,1387141674270367764),(1389,11364153723881880199218),(1390,1387190602873348146),(1391,1387137825643929620),(1393,16980287645),(1394,1468229559052197894),(1395,14765695133),(1401,563007132186959901),(1408,175928370511889),(1409,2547816),(1412,1387190602537803812),(1414,1035953270835454006),(1417,11437445230550093045801),(1418,1720444885033345086),(1420,37782953658532082238308398),(1421,10920936392637465042952),(1422,66497856775238581576958099),(1424,1008892638194090080),(1425,959367886438203525),(1426,671093523109830709),(1428,68010268698575905854128144),(1429,1720444884831682607),(1430,572014330502176797),(1432,1013411083510341768),(1435,14094753694022032130095),(1436,13577375654783513657391),(1438,1842030525804879918),(1442,1013411083510341780),(1443,115465993148859566548385839),(1450,4685941425713019543593),(1451,4685941420764680347686),(1453,1657384043480211504),(1455,1657394489109315631),(1462,32946955232168386186657838),(1466,1396149973305188390),(1467,210015244632123),(1468,71946493676245762537683182017566621702),(1471,1657384043480219689),(1475,1720444885033345118),(1476,572025879132880958),(1477,175926021685293),(1478,175930249560109),(1480,262474118076930293647676858374),(1482,13909408048608015351885),(1484,1819524075560099884),(1485,101165808402441),(1486,1301598570319036460),(1488,1720444883556876319),(1489,11437553339481138307113),(1492,125359358812256),(1495,15436906601),(1496,262463237855265752722788368388),(1498,307042076661112990063823175724),(1499,1153060608130384081),(1500,1153045214430625949),(1501,1153045214430208095),(1502,4685743240939995267092),(1503,123709958094993),(1504,1657394489109307440),(1507,945894393560854487196821340198),(1512,125354795409436),(1515,1396198906136027189),(1517,9335047913926496157736),(1518,139102516387987),(1520,210015244730415),(1523,127008962683044),(1524,1139534415614607388),(1525,11807303344999421444116),(1526,507587455961990950708201242668),(1527,571987392802955284),(1528,8781690632659352674449),(1532,520002634509160174334723712830690862202886),(1533,11275468849),(1534,122406174444905658178387972),(1535,1008923424519667808),(1544,819740898182479925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c2398b870ed1 0x1dc42da824d097a 0x194c3a08031011e 0x15ec07086b90d26) (w 0x1d8c0cb80730112 0x19342a8408f8022 0x189c03980e1011e 0x65c044857b0d3e)) (q (w 0x1d0c039c0110ec6 0x1dc4047c3150113 0x38624f86dc81af 0x1dca099c47b0b09) (w 0x1c1c43e81050af2 0x22dc37480dd0c26 0x1d8c039876501ae 0x34c4fa40d78112))) (q (q (w 0x20742398707140a 0x1a4c14f865310a2 0x15f44b786b30596 0x65e2ba85710ee2) (w 0x21f4359883b1039 0x15d42b881970ee2 0xbbc09e85790eb6 0x38c0398765040a)) (q (w 0x65e06b80890ec6 0x65c2cc896f0d79 0x1d9406b82050b12 0x35e044876300e6) (w 0x2234042866f0af5 0x2f6a06bc0d70d5a 0x1d8c06b876f0cfe 0x198c2ad41978112)))) (q (q (q (w 0xd0405e869d0d46 0xbbc3b486af0eaa 0x1c1c307847b0aea 0x1dc40428767032e) (w 0x11ac374857102ee 0x1d8c03987650872 0x2f606b876f0112 0x1cc3b2860f0d0d)) (q (w 0x2b8c3744073817a 0x1dc406b876f00e6 0x27243dc4073811e 0x102c039870701c2) (w 0x35c3b789bb017a 0x130a039c0890ec6 0x3d414040898306 0xc2c2ab408f8606))) (q (q (w 0x15e40ea40bd92f6 0x1a4c32985af01af 0x38629f85a714da 0x10ba024c04903b5) (w 0x8cc1944197859a 0x1d8a0e2c2730abe 0x1cc3b0842101c2 0x1cc3b0872f0d7a)) (q (w 0x76e18487da83ab 0x1c1a0f9c229119d 0x1cc399420585f2 0x7543b482158aea) (w 0x15844df816483ab 0x1a4c32986730a7e 0xe1a112c69b0d12 0x2c52119c4810912))))) (q (q (q (q (w 0x1a4c32985a701ae 0xa562ba87690af6 0x18943188a2902c9 0xc841e285f10b56) (w 0x2f042ae8b5f06ba 0x1dac5bb85a30a42 0x1a4c32986730826 0xb2c2bd869b0d12)) (q (w 0x18c40cd42af8a7e 0xc1c2d585f10aca 0x276412481648337 0x1da415781d482cb) (w 0xabe14a876f0aea 0x104c3b580d70335 0x1a4c32986730b4e 0x2fea06bc53f0af6))) (q (q (w 0x11e41cc87650446 0x15ec34d868901ae 0x3ac49140d78e0e 0x21141ef84250eca) (w 0x1a2429f8707045a 0x1cc3b0857b0d36 0x15ec34d868906ba 0x10b418485aa845b)) (q (w 0xf145e083a30cf6 0x8b406b822502ca 0x194c339875d0a7e 0x15ec34d86890d26) (w 0x1da40ea84cb055e 0x2d7a06bc2950aea 0x7140cd8225176a 0x19cc34f86270616)))) (q (q (q (w 0x1a6c34486930ca6 0x35c24084890a7e 0x1d743b5857b052a 0x1da420981d50996) (w 0x1af42ba875f0aea 0x173206bc0730e66 0x2b520b2c8d9008a 0x1cc35d41d58ace)) (q (w 0x1cc2108760844b 0x118c22989e4845b 0xa56112876501ae 0x10e44b786970d65) (w 0x8b43b1857501ae 0x1dbc11687630d7a 0xd4409742af8b32 0xfa441780ff0c72))) (q (q (w 0x114400a89e5025f 0x2e406b872508c2 0x8b43b182250eca 0x72409742af855e) (w 0xabc2318453052a 0x1d9411687630172 0x35e39280d7044a 0xd042bd85c50d29)) (q (w 0x13cc31c807706f6 0x124c1b7837901fe 0x27940e483e9105e 0x119423184530ede) (w 0x1d9c03987250872 0x13d4101412f81ae 0x2ca43b480d70ece 0x1c4f2848d0aea)))))) (q (q (q (q (q (w 0x42c38386390eb6 0x4bc542810501fe 0x29ea003ca510312 0x35c3b383590eaa) (w 0x194c524412f8ed2 0x1d6c35983170d26 0x107c2bc870708e6 0x1da43b8812f05f2)) (q (w 0x1e00385750ae2 0x1b450a85750a21 0x1cc003800506d6 0x8943b2400781ae) (w 0x35c3374007800e 0x27404f8330825f 0x1d84003872e813b 0xf24037400780e6))) (q (q (w 0x138c2ce87230a7e 0x1d9c3b584c701c2 0x4bc116876301ae 0x1a54334869f0c4e) (w 0x1a2434986530ce6 0x5bc102406f8d36 0x1da4391806f06b2 0x15ec3498673042a)) (q (w 0x1c37480d70ece 0x1d94097822d0ec6 0x8b43b186bd044a 0x2e228800a800f) (w 0x5ac0c18441065d 0x3414185e480df 0x5bc0474073854e 0x167c4d785a0811f)))) (q (q (q (w 0x2ddc1848ab0813f 0x14fc58a8b87172a 0x207c10c86930ca6 0x2f1a06bc57d0d2a) (w 0x38629f86730ca6 0x1a097c2db0339 0x15fc1dc419d8ea2 0x856182873c840b)) (q (w 0x86636984210da9 0x89604b82a50f21 0x1a116ca730875 0x15d43f142118422) (w 0x6f60de8006852b 0x6d2157c0cf0309 0xb414d42b3819e 0xdd2163ca4d024e))) (q (q (w 0x1ac00342e387e6 0x1462be805080d7 0x1a177c0850f29 0x173c42f420d841a) (w 0x18542f988d8860f 0xcde27d8294862b 0x2ca0efc1df06fd 0x5bc36140b38046)) (q (w 0x4dc31f434182ea 0x3f408380170de2 0x197c0bb8016826f 0x5dc0b986e2869b) (w 0xd8e06d812086bb 0x33c00b816f0e1d 0x1c4361436781be 0xdae371870f02ea))))) (q (q (q (q (w 0x5c400b80710d81 0x49c07e836b02de 0x5e0b58121149a 0x15e403383410865) (w 0x38c1b38107024a 0x5e152816b002e 0x19e152816b14d5 0x2d1406f80cf0535)) (q (w 0x5e152801700ce 0x12e02582f1044d 0x5c06d82a51221 0xa941f9829a802f) (w 0x1474210813680cf 0x41c07e806680e3 0x1c3a00bc16b002e 0x1ce2033c65f02e6))) (q (q (w 0x3f4033874b150e 0xa940b58103020e 0xb40c24067802e 0xa940b580df023a) (w 0x180432f402d80ce 0xa9406d811d0096 0xa94090404b8012 0xd3209bc16b00ce)) (q (w 0x4dc0678341948e 0x12c37b81750dae 0x5c152816b0e2a 0xe2025c02d00ce) (w 0x36c067835d0682 0x24440168017054a 0xb615280670096 0x5bc0b983630ded)))) (q (q (q (w 0xa9400b8067005a 0xc4219401782d6 0xc42e9402d8dea 0x61c1f840398f22) (w 0x19e21086e68097 0x97a09bc4210dc9 0x128c0884175892a 0x87e27a821e8223)) (q (w 0x17aa12fc5170a75 0xce405a434185b6 0xce628b8604816b 0x6b20c5c18b0471) (w 0x5bc54840c98192 0x8e62a384e0835b 0xfea1a6c2db0961 0x1454118436382e2))) (q (q (w 0xd9e27f827e8463 0x6421b5c57d166d 0x149431d4191834a 0xe08a800286df) (w 0x1a041c083000d 0x143c00343758a16 0xe1e286800686f3 0x1a03cc079000d)) (q (w 0x1d4003407f80fe 0x6ee0dd800680eb 0x1a15dc2bb000d 0x78400342a38546) (w 0x7ae0f5800683c3 0x1a0f4c1e9000d 0x6fc00341b98372 0x79e0f38006837f))))))) (q (q (q (q (q (q (w 0x1a150c2a1000d 0x83c00342098412 0x1e1058006841f 0x14420e3c1ef038d) (w 0x7bc15b420b83de 0xade2b9803283df 0x15ec34a82db0b01 0xe4e15287748713)) (q (w 0x71a1ccc3170b99 0x97415a42f185e2 0xd4401e425d83c2 0x9343ef403d837e) (w 0x17c1fe43518fba 0xe8e21f8b188737 0x2dc09281070535 0xeb6035829a816f))) (q (q (w 0xebe01c897b0f39 0x11cc2b286fd083d 0x173423b85ab01da 0x19cc34f8615062e) (w 0x14fc2bd86930ca6 0xeee16b8b8a8773 0x1e4a1e2c0790249 0x2c0c076810b0732)) (q (w 0x40608083728733 0x14da1b9c4d10d29 0x1f8406e82db1752 0xf2622687e9010a) (w 0xf221c4c5050711 0x67c14f43c98ae2 0xb2c291899f07a7 0x10e403e43d789a2)))) (q (q (q (w 0x2ea42bd869507ae 0x15c422687e90792 0xf2604280dd0fc2 0xf241ebc5711021) (w 0xf6603a83ac8793 0x1fa404283890fc1 0x14da1f5c571089a 0x21417087e10a0a)) (q (w 0x38c2b8844d0fd2 0xfae1e486f707d6 0x1dfa18cc2d90631 0xfb616c80c70892) (w 0xf5a1f5c3eb07ad 0x243407143ef87fe 0x207c2688947017e 0x1a7c34a85cf07e3))) (q (q (w 0x1f841fbc2e10af6 0x1bdc22680850fd2 0xfbc3e285710792 0x7ac27843fb89f6) (w 0xda425243fd86da 0xfdc3f4442d9022 0x21422687e11752 0xfec3f1842d0ae2)) (q (w 0xfde1e486f70e2a 0x1ebc0cf82650411 0x2ffc071808103ce 0x2143f0807f017e) (w 0xd4a040c2bb05c2 0x20429b43fb8376 0x1f8c42c88ab0f26 0x11343f482e10ade))))) (q (q (q (q (w 0x2143f086f702de 0x1e40c740818ae2 0x2020c7c1230242 0xf5c1e483f707d6) (w 0x15ec05f83728103 0x148c12643738f46 0x1fac33287e905b6 0xf263f08ba90102)) (q (w 0xf261e485790fa5 0xfae07185791021 0x41c40883fb0535 0xfac091810b01fa) (w 0x25ec3f44107854a 0x40c3e9844d0e2a 0x42e04087eb0216 0x194c08583eb0245))) (q (q (w 0x41c282857b0d26 0x41e3f083c9054a 0x2042085c4fb0359 0x41c2bc83c9810a) (w 0x201416c87aa820f 0x2b7c37b43eb82d6 0xcde19b83c887ef 0x194c52489f90c49)) (q (w 0x15ec3498295085b 0x1e4c1828337052b 0xf2404087eb020e 0x74c15086ea885f) (w 0x20a430a87e30562 0x37c0e1857b0d3e 0x2043f583050732 0x41438a883f01da)))) (q (q (q (w 0x1e4c21783370792 0xcde5d481c3820e 0x47c09281ef01bd 0xa740b584b28733) (w 0x37c0dd82a1024e 0x2fc59083f681bf 0xfde0778bb08377 0x47c0b583eb0f56)) (q (w 0x59412580ed0376 0x1f943d4828315a6 0x173c30a869b060a 0x15ec34986730d3e) (w 0x2043f581070f26 0x90423988fc8377 0x6ec06f824b83a6 0x1400c85750fc6))) (q (q (w 0x1e4c19b857b060a 0x1604087eb020e 0x1441f83370529 0x1fac0838793060a) (w 0x91c26940058102 0xa241298ab10a5a 0x2b4415887570ad2 0x189c30a8669103e)) (q (w 0x1a2c34f86950832 0x15f4182857b1712 0x11343f48ba901bf 0x70c3f080050fa6) (w 0x1f943d481070f26 0x2da002c0810fd6 0x14fc21441079646 0x13fc2dd8b1a8377)))))) (q (q (q (q (q (w 0x1ec36b827500be 0x142ba87e300fe 0x70c2bc87928387 0x94e3f083c90387) (w 0xd4a144c1c30899 0x1dc07182a505e2 0x70c00288110712 0xa243f482530996)) (q (w 0x1e4c28280de852b 0x94c14487e9052a 0x2043f587e50f52 0x1403f81c30fa6) (w 0x20603a8126800b 0x37e10881ed0419 0x260c51583150bc9 0xa0c17b81650652))) (q (q (w 0x173c30a86270602 0x7b612f8b948387 0x2dd20adc15b0f55 0x94e13789ff138e) (w 0xb841688b9d02f5 0xc242a5897884df 0x287c1ca859a8513 0x131c42085ab1072)) (q (w 0x6ac26a42958afa 0xb9429789310a5e 0xb9604287be8357 0x1a7c30a81d311ad) (w 0x2c6a178c6930ce6 0xc5c589427584ea 0x201c3fd879d0e3e 0x85c24d80a6862b)))) (q (q (q (w 0x130422785dc842f 0xcde24c80a6862f 0x137a18bc3170985 0x57a0dcc5350372) (w 0xa8e15182bd0106 0x1ca15ec27d0ffd 0x1ce489830303b2 0x62a1cac09b0df5)) (q (w 0x25a0c5c5b308ca 0x3b412740978542 0xaec4a280b6849f 0x1cc45340b780fe) (w 0x2b74061803d023e 0xf262e982830f46 0x86205bc189016d 0x23e410184330316))) (q (q (w 0x227c38985730ba6 0x1a7c2e781350bba 0x62e2d984210af6 0x62405b83790791) (w 0xfb409784330faa 0x1fc0c5838505b6 0x189c34a8421009a 0x15ec34f85cf0c2a)) (q (w 0x15c41eb804d09f6 0x225c5fe89c68317 0xf2616c88ed15be 0x1c4443785730f1d) (w 0x16cc09a85dd113e 0x15ec34f86150f86 0x3040cc86f287d7 0x99413d85c30da6))))) (q (q (q (q (w 0x1e843e5868f0156 0x173c46780230c4e 0xe82055c57b0d3e 0x148c4a386070afe) (w 0x66617e82db08e2 0x1f1c214c3790079 0x2ac19281990b4a 0x20b42e688ff03b2)) (q (w 0x8c0c1877301da 0x21bc46780bf0e22 0x1e3c16d82830b7e 0x1fc1f585730f9e) (w 0x173c40f868907ae 0x1a7c34a869b0c2a 0x1f243d087cb0af6 0x13ec0c585710f86))) (q (q (w 0x37a055c18b0f92 0xde42b981bd0172 0xe820c5c2a100fe 0x1c220ccc43d0b1a) (w 0x227c389880b0596 0x1c342e985dd0866 0xa842d98573026a 0x185c4ae4325812e)) (q (w 0x62432c43a18866 0xe1429183a087d7 0x108404b87d5064a 0x189c03f82a107d6) (w 0x15ec34a881f0d3e 0xc9605583ef0ae2 0xc94055818b175d 0x13ec21d418b87de)))) (q (q (q (w 0x13dc04b87d4885f 0xc940c58421009a 0xa841f5418b8156 0x2ac1eb832580fe) (w 0x1c44101821887d7 0x15c49b8837031a 0xde40de820d01be 0x1fc3e484fb0ae2)) (q (w 0x62c3c780ab0542 0x60c171883680af 0x16cc041809e85c7 0x2bcc16587cf02be) (w 0x1e3c02b83031156 0xfac37987c909f6 0xa841eb82e30e22 0x15cc0c580ab00fe))) (q (q (w 0x83402d80de80af 0x594115862280b7 0xc0c56582490656 0x20a2041c91302e6) (w 0x15bc02b409f837e 0x49c07d83d88157 0x4c41d2862a81f7 0x185440f85cd0c0e)) (q (w 0x169434f86950cf2 0x1f1c4c7857b0a46 0x47c076882d007a 0x16fc46780bf0046) (w 0xb6c03f82830f96 0x15cc2e9403d8f9e 0x3b45cd415f8ae2 0x193c58d806f03de)))))))) (q (q (q (q (q (q (q (w 0x18542f7815f054e 0x9dc2bd869f0c4e 0xfbc2b8804d09fe 0xbda0c5c0ab0842) (w 0xc0c0e685cd07ee 0xa0c30a81411226 0x1bb452186cc837f 0x142446a422b83de)) (q (w 0x62e2b7818a8493 0xa7a195cb5b07cd 0x19da072c0e512d6 0x1a321d2c5710842) (w 0x130a145c28b07f2 0x4d44a185dd02ea 0x8c440043eb8b66 0x2c6c0cc801d006e))) (q (q (w 0x17bc30a82770a9a 0x1a2434a881f0d3e 0xb7c283857b0d36 0x15bc3eb419985a2) (w 0xc0406d819907ef 0x1e94347832f0c2e 0x189c03783eb070a 0x9dc283857b0d3e)) (q (w 0x84a1fcc0ab0842 0x2c6c00e80370462 0xbf4180804d0a9a 0x17bc30a811b0ade) (w 0xfac1c28695103e 0x15ec34f862700de 0x2ac21082770a0e 0x150c0cc403781b6)))) (q (q (q (w 0xfdc283857b05e2 0x1e9406d80370646 0x189c03783eb070a 0x9dc283857b0d3e) (w 0xe94055842107f2 0xde0c5857107de 0x2aba0ccc1d30b59 0x1d640bc88a709ca)) (q (w 0xfd40cc87d70a12 0x275c10c87130faa 0x81429485230a56 0x1124304803b02de) (w 0xdc37a86170742 0x1bc1f5838507f2 0x108413b87a50316 0x207c34f86270ae2))) (q (q (w 0x15ec34986730d2a 0x2ac1f78507074a 0x1be1e585c6806f 0x5f406d80d304b1) (w 0x69400d885e8317 0x193c0e980ef0006 0x5042e785ef1626 0x1f22001c6150506)) (q (w 0x2fa45dc401b8aea 0xc0c44941418de6 0x5040b785730f1e 0x4d42ee889f0e22) (w 0x141c3e785b304ee 0x50605583d7006e 0x6660e9856f0f91 0x11b416f80171179))))) (q (q (q (q (w 0x20b2102c69f0c4e 0x2fc3b9812700ee 0x84e15385bf03de 0x1be572806f06c1) (w 0x2d6c2b1874707cd 0x170c11881b300c2 0x24940fb81fb003a 0x271c2f086450332)) (q (w 0x12ac3d087cb0262 0x1652030c30105fa 0x14ac16f85631582 0x12740c1821300c2) (w 0x185428383030e22 0x19a434f85cf0bde 0x1a6c3448695103e 0x2ac1eb81410552))) (q (q (w 0x57c01b85710f86 0x12140f6847e80c3 0x17e431b806f083a 0x7340e981d10a32) (w 0x1cc42f685670ad6 0x194434f861501ea 0xb4434d86890d26 0x18c1e9827880df)) (q (w 0x1f2c0e6828f04de 0x36c16882cb0f42 0x10140fd41998dde 0x36c03781990562) (w 0xcbc194816b0dde 0x1e843e58b8d0c7a 0x260c2f786270a0e 0x184154869f0c2a)))) (q (q (q (w 0xf5c0a084ab0b4e 0xdc2b887c30156 0xde055827702be 0xaaa030c13112a5) (w 0x94c1c540ab9002 0x50616d82f68263 0xed456c82cb0e39 0x119c5598409017e)) (q (w 0x1e7416d83f082bf 0x364321419985de 0xa5c0f241b3819a 0xf620f6c51b0a2e) (w 0x2faa094c1670252 0x3220b3c6270b9e 0x37437d40c9898e 0x7ee06e86f883ef))) (q (q (w 0x1fca109c1871175 0x26c3f14231810a 0x94e00880048137 0xc1440d8bd70859) (w 0x12fc09585dc84df 0x6341e2428f892e 0x19cc32982948557 0xbc62a38332852b)) (q (w 0x10a2191c4b90705 0x24176432980ea 0xcce004839085db 0x89a0e4c0090391) (w 0x241ad42278012 0x56004801486b7 0xf62004c00900e1 0xa0c501407181a2)))))) (q (q (q (q (q (w 0x304062851286c3 0x16d449640c58506 0x2de407982ac8717 0xa0c4b786b10c2a) (w 0x1221c8c2db0606 0x44419943a196ee 0x8de16c82368667 0x14602888af03fd)) (q (w 0x7fe23d81730435 0x2be3cf80af0e15 0x1fea10dc6130e15 0xe963fe87c903ea) (w 0x4720b0c5dd02c1 0x40c0be810d07b2 0xd6a086c0dd0576 0x47623580dd154a))) (q (q (w 0xca2094c129023d 0x1c4083432981b2 0xd6e15d8183168a 0x2f21dac0fd07b1) (w 0x58c12c43c582de 0x19ec1348b3882c7 0x63403c810684d3 0xf2e042854080f3)) (q (w 0x1fd21e9c473177d 0x5945c843d7810a 0xfbe21d87fa87d7 0xfde37f80310de9) (w 0x1bcc38880690da5 0x9a6134886a80d3 0x161418881590589 0x194c34f82d3050a)))) (q (q (q (w 0x13b20acc57d0d26 0x201a162c4eb0092 0xb4e209842b0062 0xc463c885710f3d) (w 0xfe63fe85710fad 0x101640385710fb9 0x102638985710e41 0x10763e985710fd5)) (q (w 0x1a201cc0390f39 0x8bc18340698062 0x8be2bd87a30d3e 0x2b4c428815b05a9) (w 0x194c34f8615060a 0x10d20adc57b0d26 0x2ca0f9c2d703e6 0x16fc467816502b6))) (q (q (w 0x15f41828ad30196 0x131c0d540cb85b6 0x1b542ba86da82b7 0x14c419585628357) (w 0x1fec04d86fa860f 0xa44266856c8137 0xcae34f85cf0d2a 0x10a6380887b0fa1)) (q (w 0x10c63f68a990f91 0xfae18283eb11bd 0x10de3fa85710fa9 0x1e3a220c37509bd) (w 0x120c0b044458aee 0x67c5f387f282c3 0x1f62227c8cf116a 0xdc2154451826e))))) (q (q (q (q (w 0x73c1848bc688a7 0x8020e7c4ff0a96 0xa5c0cd85af0aca 0xd7a0cdc30503da) (w 0x18cc1628a630a92 0x8062f885e70bf2 0x15c43f580110fa1 0x12f44268174852f)) (q (w 0x1f7c09a85b30bba 0x114c22680310342 0x3c10b4135852e 0x12c14d400f862e) (w 0x1c042b886f48097 0x68601b87d082eb 0x75640f81d51545 0x95453c812b014d))) (q (q (w 0x443c7421788be 0x12d406b40118f22 0x207c13e86930ce6 0x85a12ac4fb0d2a) (w 0xbfc14a417f82fe 0x56c21f844b0d26 0x13dc1c6857b0f56 0x1be20adc57d05b6)) (q (w 0xa6a10bc71702fe 0x7242518111021e 0x103422a862d069e 0x7cc0cd410f8816) (w 0x134405f834c8223 0x1f520e4c2db0a46 0x15e43eb42958aea 0xe4445343098aee)))) (q (q (q (w 0x140414a4317823e 0x6241948316852b 0x1bd405f84010186 0x4542c48051063a) (w 0xdc21587c300fe 0x2641f54051810a 0x206c329826d0ab2 0xb642ff8bef177a)) (q (w 0xe0204cc8f9018e 0x172136c36507d2 0xa6c1b683fd04c6 0x3b41038773019a) (w 0x1fc46f8ad30396 0xfd402980a880bb 0x99410c8829000e 0x233c27c8363033e))) (q (q (w 0xdc215807f0f22 0x21422b81b90492 0x334096815080a7 0x20ac26d80068153) (w 0x1e0f583fd0352 0x2a4003809f0535 0x187402982cb08b2 0x174306881b1102)) (q (w 0x119413680a70256 0x92404c86f50312 0x1f0c21580510fba 0x1e44042807f006e) (w 0xc2427987d9000a 0xe42028c2950a02 0x45418e84010186 0x1462ba805080a7))))))) (q (q (q (q (q (q (w 0x62405f88a70ee5 0x1bec18e80530652 0x1fdc04c809b072a 0xc243cb83f90fc6) (w 0x14043f680850f92 0x6b4389405180a2 0x6b40628ade80a7 0x59414185cf022a)) (q (w 0x15ec34f8615060a 0x2a613280ea8133 0x1e5c06580990135 0x18542e7881f0af2) (w 0x1442bd869f0d2a 0x2afa075c3f90fee 0x9b402e412b8afa 0x1fc1c3818900bb))) (q (q (w 0x15dc3c880990dea 0x169c2bd869f0c2a 0x72452f412d800a 0x6a439587dc8353) (w 0x4b43ef80370faa 0x4b602887d7000a 0x4b4075c57501d5 0x169c03f805c825b)) (q (w 0xdd404c86f50312 0x1442bd869f0c2a 0x4b43eb85770f22 0x1f7c042803680a3) (w 0x14075812d00a2 0x1ac40e180f680a3 0x1c5c38d84cf120a 0x3a02ec2db022a)))) (q (q (q (w 0x3ae0c185a70b6a 0x1b6438b827b067d 0x140415d807906b6 0xd6c38b412d9316) (w 0x1cf429188e30616 0xb6c096857b049a 0x1c7a096c051000a 0x1e41ad86df0886)) (q (w 0x4b44c6879d0576 0x4b602880050062 0x1cec2bd805d119d 0x1cd410a82db01d6) (w 0x14401880050afa 0x11cc044405d860a 0x26fc0ed871f07be 0x194c1ea868911be))) (q (q (w 0x1a4c34d861501ee 0x1fcc09b857b0d3e 0x4b4182805d131a 0xc42d381150b6a) (w 0x10ca02ec051000a 0x2dc10787110cda 0x1fc15d81e91662 0x10640ed4089870e)) (q (w 0xe41828ad301ee 0x207c329812b0112 0x1a7c34a86930c2a 0x1f2c20981150af6) (w 0x263c02880050842 0x144210805d0f8e 0x296c1a7832280bb 0x1e544c581a88113))))) (q (q (q (q (w 0x2a2075c4130072 0x2dc083820f0d4a 0x7a415d807f070e 0x10840d080310692) (w 0x1fc430f84688153 0x2b640f5836d1102 0x40408f80bf0e8a 0x5840078bd10112)) (q (w 0xb6c28084f30306 0x103c32040f780fe 0x117c33386d9177e 0x23c1878bd102e2) (w 0x262403f80f70e2e 0xc4279898d0a02 0x10840d080a901d6 0x1a94592811e81ef))) (q (q (w 0x16d404481610202 0x60c03f8387001e 0x2fc06e833c801f 0x3ac07b800e8113) (w 0x1740d080310152 0x3e02880050842 0x3c38b81c90e3d 0x1a7c34a86150e62)) (q (w 0x3ac14180f70af6 0x1740d080310152 0x3e02880050842 0x1c4092405d810a) (w 0x23c38840718242 0x104c0c481830866 0x1cec01e40a98842 0xc141ba83850e6a)))) (q (q (q (w 0x111405480370fa2 0x1742098421001e 0x64a01ec051000a 0x1a07bc81b0ca6) (w 0x7ac1fe836d07b6 0x10cc0cf88250882 0x3dc2ff8adf10be 0xdd43b980bf17de)) (q (w 0xa0c15387cb0fa2 0x104c00784450152 0xdc002807f0842 0x2092003c05100ba) (w 0x67c219820d03d6 0x2fc08b88a315be 0x183444083050506 0xdc3e880ed15a6))) (q (q (w 0xa6c1658b1c81ef 0x14f42ac83fd086a 0x23c2d7843317d2 0x3dc04f882d090e) (w 0x187434986bf0af6 0x3b4569881b0c2a 0xdd403f803d000e 0x2a401b87d1060a)) (q (w 0x174209800f088a 0x1e02880050842 0x5ac5d7827b0d1d 0xaec03c81070db6) (w 0xfbc16d8005009a 0x1fc0288413000e 0x1e5c5d78372801f 0xfbc16d804d001e)))))) (q (q (q (q (q (w 0x1c3f680510826 0x104c003804d010a 0x15dc3c8400780a2 0x604146400f8aea) (w 0x108c007403d8d9a 0x1a007c4e7000e 0x20c003405d8846 0xa4405982928107)) (q (w 0x133c256838e811f 0x15bc3ef409f8a3e 0x139c00384230aea 0x11440d80c48153) (w 0xa0435a84030c3a 0x5dc16c860f046e 0x1161828283022a 0x1f74059cae307ed))) (q (q (w 0xa4404f857a818b 0x31416d873d0e76 0x139c00387d5008a 0xc142ba80850506) (w 0x1c211800f0152 0x12ac408400f89ce 0x3e00784e7000e 0x3a04fc4250fa1)) (q (w 0x10943c7400f8aea 0xf6443c829a8153 0x55406a8411006a 0x60c165815d0d4a) (w 0x2141f88216806b 0x7544ea824e818b 0x4540b582870ee6 0x1e8c060881f054e)))) (q (q (q (w 0x8a407840d585b6 0x30406a868f0f5a 0x233c15e8023018a 0x18542e7881f10de) (w 0x1e8c34f86950c4e 0xa0c08a857b0112 0x2ebc018805d05b6 0x2140078423000a)) (q (w 0x30407885cc8047 0x1bfc3d180ed112e 0x60c0b080350ee6 0x169438f8423000a) (w 0x1a7c30a85cf10de 0x201c118857b0112 0x17401182e508a2 0xa0c153800f022a))) (q (q (w 0x13dc0d440358062 0xd41fc8085086e 0x4541e4405d801e 0x2cc062c2830b4a) (w 0xffc02e87dd026a 0x11c2e786270fb2 0x19cc263869f0c2a 0x10dc27b857b0d26)) (q (w 0xd41fc8283010a 0xed40384035801e 0xd4075405d820e 0x9ec4854071810a) (w 0x3540e4846881ab 0x1a3c34f86950c4e 0x5ac16d80850af6 0x1415d807900ba))))) (q (q (q (q (w 0x3c5d780710846 0x2a2c36f4071810a 0x1405b80790dfe 0xaec02e816b0846) (w 0x3c03882e50072 0x1f7a038c031006a 0x1c43c880d58ae6 0x8c0754035806a)) (q (w 0x60c3b94023810a 0x2b4c21180ed000a 0x18543c6871f0112 0xc401c857b0d3e) (w 0xd4007802305ca 0x194c2d440238062 0x1a4c296843f1562 0xe34135827105fe))) (q (q (w 0x1a3c3d5857b049a 0x1c5c2cb857d022a 0x2f438d86e30d86 0x2dc03c835b05b6) (w 0x5ac2118007000a 0xd4007808500ba 0x1c7a038c0230576 0x2dc1ad86ff035a)) (q (w 0x8c01a8423000a 0xc4007807105ca 0xcac1e680b48047 0x1e8c5c4868b0a5a) (w 0x1f5427b857b049a 0xffc1418305010a 0x1c616d857d0fb2 0x1ecc389810d0de9)))) (q (q (q (w 0x1f540b584f702b6 0x1e4415d808500ba 0xd408a82db00e2 0x3c01187d70fb2) (w 0x7cc29f819a80e3 0x19cc2e7862709ee 0x194c34f861504a2 0x1f5c01a82830d26)) (q (w 0x2143ea822d0d36 0x3c01180710fba 0x79c068829a80f3 0x40c15a81dd0246) (w 0x6b43d5871305f6 0x47437a803505b2 0x1740b5807f0fba 0x1c403c80390576))) (q (q (w 0x1f5c04287d509ee 0xf72011c00f0046 0xd6007802300ae 0x174a02ec2150f2d) (w 0x8c21180070f4e 0x106c3124007806a 0x13ec1d3407188ee 0x3c00383ef0072)) (q (w 0x10940024007806a 0x10cc1e2871080f3 0xb6c03f80b71662 0x8c21180050842) (w 0x2d601a80070576 0x2cc4219810b08ad 0x108c226807f016e 0x3c05a838507de))))))))) (q (q (q (q (q (q (q (q (w 0xd400382bb0046 0x1f7c3d387d6800f 0x1c011800f00ae 0x5643ab85fa806b) (w 0x45418587b30466 0x1a7c31382db0afa 0x8f205ac695103e 0x10cc389844902de)) (q (w 0x1f4c03f80b71662 0x1f7c3e182db084a 0xaec007802300ae 0xd600380350f22) (w 0x173c33986530221 0x75c34f86930c4e 0x10bc29f83e30af6 0x1c3eb80570fbe))) (q (q (w 0x8c01a8385001e 0x2cc40298432817b 0x204403f80b7085e 0x1f7c05e80390576) (w 0xe14003800f00ae 0x10a2003c023006a 0x7240238405018a 0x104c0428437098e)) (q (w 0x2fc141880307fe 0xa5c2b880a515b2 0x1a5420987fd0622 0x1a7c2e786150c4e) (w 0x15c42bd86930ce6 0x8e00383ff001e 0x1bfc01ac17d0ee5 0x104c04c80890e3e)))) (q (q (q (w 0x1a7c30a8ad301da 0x11e01180070af6 0x59c13880bf0079 0x1d1401f8200807b) (w 0x1624065819880a7 0x207c34f85cf0c2a 0x1a4c32981ed0d2a 0x1c20980230af6)) (q (w 0x1d1424f89c880af 0x1b8c33f810f03c6 0x173c0238ae302be 0x1a7c209809900ae) (w 0x11e003857b0046 0x11c041c3b90105 0x7b434f86150c4e 0x8c2bd86930ca6))) (q (q (w 0x43a023c0070826 0x229417f803d00a6 0x23b418d83310e16 0x1bb460881770c1e) (w 0x2b8c4dd808d098e 0x11c3cb879d05de 0x189c20981ed00ae 0x1a4c32986730d3e)) (q (w 0x8c003800f0af6 0xc2c05a8b888047 0x241416d85930752 0xf634a881f0afa) (w 0x8e003802304a5 0x189c20981ed0105 0x1a4c329869f0c2a 0x2102023c0070af6))))) (q (q (q (q (w 0xb3433f87b5073a 0x1bcc047871111a6 0x9440888425022a 0x26414186730d36) (w 0x173c31381f30826 0x1a7c30a816515a6 0x1a4c329830508ea 0x1f22029c0070af6)) (q (w 0x11c3238053084a 0x8c054800f0046 0x8c0038571013e 0x1094065878e808f) (w 0x104c023827d013e 0x207c34f85cf0c2a 0x1c2b8857b0d2a 0x9bc34940478046))) (q (q (w 0x104c02380510af6 0x2843664053800e 0x2ddc239804914e2 0x2e8431280e10776) (w 0xc2c37684650a7e 0x7b434f8627035a 0x104c2bd86930ca6 0x9ec4344049800e)) (q (w 0x2efc25f86cd07be 0xbe40c18497002a 0x1a6c34480490e16 0x1e4c20980510af6) (w 0x11c029879d000e 0x10dc06485c28093 0x6cc3d180b915ae 0x200c08a8773017e)))) (q (q (q (w 0x104c18882830ae2 0x59407680ef0312 0xa0c5158303055a 0x23e40ba861500a2) (w 0x1a7c2e780230fa2 0x107418885710af6 0x1c2098049008e 0x14c147840880a7)) (q (w 0x23e40ba84650312 0x1f441888405083a 0x15ec34f85cf0092 0x104c02380230ae2) (w 0xa3c3764049800e 0xfb421c870b100a 0x1e3c3c9838d007a 0x185406582db0512))) (q (q (w 0x1a5440f869f0b9e 0x1442bd86930ca6 0x11c01180070826 0x1a5440f804904fa) (w 0x4bc03940538af6 0x185416d86950c4e 0x1a7c2e785bf0186 0xbec09440578af6)) (q (w 0x102416a8105092e 0x5d405f818900ae 0xc4420e88f90b7e 0x14402480530fa2) (w 0x18542e78023008e 0x15c4209857b0d3e 0x2af43e44023800e 0x3c21284fb0ff6)))))) (q (q (q (q (q (w 0x8c0038413008a 0x81c1cb8772808f 0x14627d80508093 0x11c00384130046) (w 0x1c2098050808f 0x3c023880e80a3 0x174404740478046 0x76427485fd12f2)) (q (w 0x14e182828305b6 0x1bec0fb81050069 0x11402983a50e32 0x104c0fa84af0c26) (w 0x8c00780070ae2 0x8c02880470b12 0xd6011800f101e 0x8c01a84fb0ff9))) (q (q (w 0x15e40038571001e 0x2e8c37d4007800e 0xbba007c0070dda 0xb643d18299034e) (w 0x173c30a80dd001e 0x2fc003857b0d3e 0x10942a9878e8047 0x7bc0928187006b)) (q (w 0x8dc3c74045800e 0x8c022800f084a 0x15ec34f86150c4e 0x8e00381ef0246) (w 0x2b7c204817d02e9 0xc44141822f0006 0x104c01187fd1006 0x15c42bd869f0b9e)))) (q (q (q (w 0x7bc09180bf024a 0xc52001c575000e 0x184c3c786ed154a 0x2b4c3858425035a) (w 0x15c42bd869f0c2a 0xa6c08280ed000e 0xc42011c0ff0212 0x104c01187fd0c9e)) (q (w 0x15c42bd869f0c2a 0x1022011c0ed000e 0x1164018311037e 0xe00185750045) (w 0xc5402e83c30435 0x15c4003817d17ba 0x1dcc2ba869f0c2a 0x1b32011c0ff01a2))) (q (q (w 0x1c11b82d90c92 0x18543138023001e 0x189c01a85750d3e 0x1ec003857b0d3e) (w 0xc03b806d0536 0xc4413a86e08047 0x1ec2ba80230ffa 0x17bc209800300be)) (q (w 0x1c2b8857b0d3e 0xbca001c579000a 0x1b1c011c00704ce 0xd600387b7022a) (w 0x2b4c11587290e15 0xa6c00c8045000e 0x3b407f81050c2a 0x15ec0908a4d0d3e))))) (q (q (q (q (w 0x104c003811503de 0xc0c4813d0ae2 0x15e40f740198af2 0xa6c0c480070272) (w 0x6406680d90006 0x69458481208033 0x1bb40a981bf1216 0x189c08a81ad0616)) (q (w 0x1c2bd869f0b9e 0x1b8c04c870a808b 0x1141a286ec808f 0x7bc02381ad0616) (w 0x194c0f6869f0c2a 0x116003857b0d26 0x112023c145000d 0x6400184130af2))) (q (q (w 0x5bc18c8006808b 0x1140ba84130812 0x13ba022c0190826 0x1e5c05880010ad2) (w 0xd40cb87b715be 0x2fc16c80990536 0x4844a4800f009e 0x4540f78575106e)) (q (w 0xd640c181050032 0x189c001804505f2 0x19cc34f85cf0c2a 0x15ec349865303da) (w 0x3e2bc8413000e 0x7bc1888b250241 0x5d416c8579000e 0x1140828183001e)))) (q (q (q (w 0x141c00184130032 0x7e43f94003800e 0x19a434f80070ff6 0x3e34986730d2a) (w 0x1c7a00cc9bb021d 0xd600187130062 0x3c1f781f90591 0x19a434f8003000e)) (q (w 0x3e34986730d2a 0x4641cf8ae707ed 0x189c18182f70e62 0x1c2bd869f0c2a) (w 0x22d2022c2830006 0x1f743ea8ae3079e 0x13e0428003000e 0x1a940be89451355))) (q (q (w 0x13c018844f0112 0x173c0038085001e 0x7bc02280350d3e 0xc01c80070af6) (w 0x173c30a80ca801f 0x1a5440f827d0d3e 0x11604287d4806b 0x1c00182db116a)) (q (w 0x15ec211869f0b9e 0xc255880d001e 0x60c1aa84d6809f 0xc0c3ea840915b6) (w 0xd40a082db0712 0x1a7c2e7800303e2 0xd614180070af6 0x293409389770535))))))) (q (q (q (q (q (q (w 0x64405880c1100a 0x22418082fd119e 0x50439882db0b7e 0x15ec34f85cf0c2a) (w 0xd41418589000e 0x1a5440f827d03de 0x1400780070af6 0xe241774035809e)) (q (w 0x3e0078007006a 0x85a01ac0850e2d 0x2042027c08503f6 0x9a2028c003001e) (w 0x160c19383e507c2 0xcec0df828b02f6 0x217c1b081a50fce 0x11942fa85df029a))) (q (q (w 0x10cc1668b3d15ae 0xe140e882f7065e 0x237c18282770132 0x1f0c06581f31746) (w 0x189c34981150fb2 0x1a2434a881f0b9e 0x10ac2dc84ab0d36 0x3c2e9803700a2)) (q (w 0xc2bd869f0c2a 0x1242194053800e 0x3b417b837105b2 0x1c569830503de) (w 0x18543c687110306 0x108400180370856 0x3c2e9805100a6 0x3e001857b0d3e)))) (q (q (q (w 0xc3ee80b30f85 0x12600380050bb6 0xc3e18ae30fb9 0x1d1401f8bf880a3) (w 0x173c32988a9017e 0x4542bd869f0d26 0x1f0c3ee87d9000e 0x12402886f505b2)) (q (w 0xc00780d50006 0x1260018813007f 0x11cc5d085770875 0x11940018453177e) (w 0x3c089821900a3 0x15ec349865308a6 0xffc219800704ee 0xc3ee8049007e))) (q (q (w 0x1a2434083b280a7 0x1c13b857b0d36 0x884298405788ca 0x171c16583e5013a) (w 0x14fc1d9805716ee 0x3c2bb804d039e 0x1a7c2f7862708a6 0x1a2434986530ce6)) (q (w 0x9dc001857b0d36 0xdda02bc4cb000e 0x2efc1df8a790922 0xffc23281890006) (w 0x14c22b80570432 0x1f7401f83ff0866 0x862029c0490006 0xc2c089809307a6))))) (q (q (q (q (w 0x1a4c3298453022a 0x1a54334843308ca 0xffc2bd8277034e 0x1b3a02ec0070006) (w 0x280c0d8856717c2 0x18c08f80bf0f6e 0x194c2e782a7022a 0x162c21981890d26)) (q (w 0x7f4020805f08a6 0x17bc4798277034e 0x40c003857b0d3e 0x14c164805d08ae) (w 0xfc1ff87d90092 0x18e00780030fba 0x1244066804b06ed 0x2efc5578a79040e))) (q (q (w 0x86423281890006 0x17422b810300c6 0x3c21980530592 0xfc1ff80030fba) (w 0xe741bb404b8092 0x1a245df83070922 0x864255857b0d36 0x18d411d80538006)) (q (w 0xbec5cc81030f16 0x46c01184570432 0x11c14286d10f6e 0x52406382d9035a) (w 0x173c02482770096 0x114c2bd869f0c4e 0x1c3ee803f07fe 0xfe00187d9001e)))) (q (q (q (w 0x1261a783b10ce1 0x112025c4250f85 0xc01f80070e5a 0xc002804b008b) (w 0x9dc1be8b188097 0xdac01e865d05fe 0x1a7c34986270ca6 0xe342bd843d088e)) (q (w 0xdc3e1842b06a2 0x12c25582db008a 0xc3ec8007022a 0xcb201ec03f0b12) (w 0x1ec08f80fd0092 0xfe0c380dd054e 0xf4022c4230009 0x241cd82788093))) (q (q (w 0x1c11880e7034e 0xfdc01e8031001e 0xfc36f40098006 0xc1fb80490012) (w 0x2601e8031001e 0x241e584170091 0x3040124009800e 0x1a841b7837f0082)) (q (w 0xb6413b88f30da2 0x1a7c2e785ef0842 0x1a6c34486950cd2 0x1c0d3803d0af6) (w 0x2401e80310462 0xdf417f83a2804b 0x4541e8838d06d6 0x18f417386930ca6)))))) (q (q (q (q (q (w 0x9dc2bd869f0c4e 0x15cc1eb403f800e 0xb9c2c0800f007e 0x15ec34a8009004a) (w 0x15c3e74009800e 0x12401e84210012 0x8640288068804b 0x194c007802d004a)) (q (w 0x1f3c001857b0d26 0x12401e84210012 0x17e431a8052804b 0x1e2c05f800b0f6e) (w 0xbec17f8103155e 0x864011811b08ae 0x9402382d9035a 0x173c313800f0006))) (q (q (w 0xdc3e8857b0d3e 0x108400487cf0f96 0x1240038277007a 0x159c501400b8996) (w 0x47c36780bf17c2 0x3c15381030026 0x1a4c329869f0b9e 0xdc3e880070af6)) (q (w 0xf421087c70f96 0xc2c04940138012 0x1a543348115090e 0x1f442bd86930ca6) (w 0x2c3e381a7006e 0x1c004803d0842 0x5a416b80128047 0x19a434d868906de)))) (q (q (q (w 0xdc3e8858b0d2a 0x69c1bf804100be 0x2c3e388f304ee 0x1c2bd869f0bde) (w 0xc01184570306 0x12401e84210012 0x9542bb804c8017 0x15ec00780030016)) (q (w 0x108400480370fa2 0xe0038507007a 0x2d5a003c4730481 0xd64262803508f6) (w 0x10c418281d316aa 0x18b407183ff05de 0x2600180590d0e 0x16dc197874d0bed))) (q (q (w 0xc25585a7060a 0x1a44076842c8017 0x3e29f83050d26 0x2e01882770015) (w 0x1052009c003012d 0x15c42da86e1031a 0x2e34037811a8047 0x189c153800d0606)) (q (w 0x206c01340258d3e 0xb61828356804f 0xc44343897d04ad 0x89201ac0030b12) (w 0x2c645bf403d8006 0x34c19980f8807f 0xa82020c00300fa 0x1d406f40478006))))) (q (q (q (q (w 0x28c0db40498536 0x16c50783810756 0xf1c0248211041a 0xabc2ba837900fe) (w 0x11c2558003037a 0x1c5c4404b8026 0x1e18284ff0af6 0x1c42026c4ff1435)) (q (w 0x11cc23d841f020a 0x74c5aa835916ae 0x1f443e4830509fe 0x14e182824a80a3) (w 0x62a028c42500a1 0x14202bc003020a 0x12c04280370aea 0x2a425580851022))) (q (q (w 0x13f40dd404b810a 0x12e211804a80a3 0x16e18281d301c1 0xc1de80db058d) (w 0x18e001818480bb 0xa7a034c0030369 0xc14e406d8006 0x1ce00180e880df)) (q (w 0x6ba03ac003019d 0xc15c40778006 0x20e001885c80fb 0xafa044c0030d0d) (w 0xc43b408f8006 0x25e00182ec8127 0xbaa04cc00301a5 0xc1f9409d8006)))) (q (q (q (w 0x2860018674813f 0x1d22051c0030951 0xc3a740a58006 0x2c600181c08153) (w 0x1d62059c0030ca9 0xc04340b58006 0x2de0018864810f 0x1de205ec0030ee9)) (q (w 0xc07140bf8006 0x30e001877a8183 0xd4a02cc00300b1 0xc1e340c58006) (w 0x32600184e4818f 0x1c9a065c0030ea5 0xc31040cd8006 0x34600184c8819f))) (q (q (w 0x36a069c0030549 0xc01540d98006 0x36e00181bc8057 0x5a06ec0030565) (w 0xc15740178006 0x38e001819c81bf 0xc92073c0030725 0xc15140e98006)) (q (w 0x3be00182e281d7 0x392078c00307f5 0xc03040e58006 0xde405c80488007) (w 0x12606d804701be 0xc1421a8143065d 0x13fc029857a80c3 0x3de025800480a7)))))))) (q (q (q (q (q (w 0x84c204816d0dc1 0x3fc03a84130132 0xac418184088133 0x3e620980ed020a) (w 0x482013c1d3004d 0x27c080829b00ea 0x3f60c1809f86e2 0x1262ba804901ed)) (q (w 0x4063e4894f06cd 0x9dc0298b2d0135 0x40e024804b0a0e 0x5444482230355) (w 0x1c6434f82f90c4e 0xc14029857b0136 0x12428384130096 0x14e08180f700b2))) (q (q (w 0x73459585670c15 0x40e329881b060a 0x29a029c57500a5 0x15d44bf82f5012a) (w 0x8e421384730b6a 0xb440b5896116fe 0x189c344811b065e 0x2e2434f869b08e6)) (q (w 0x141c154868b0b6a 0x162407b85a7001a 0x1240288277060a 0x20ca028c0530afa) (w 0x130411c83df0872 0x247c23984810986 0x14e182857d12f2 0x72c07a816f1241)))) (q (q (q (w 0x844106871104ca 0x1fc182843301de 0x1f0c06d804701d2 0x4a04ac08506f2) (w 0x3dc04a80f58842 0x1fc077409580a2 0x5e406840ef808e 0x862068c3f5155e)) (q (w 0x21c21980d100aa 0x9141ea8711105a 0x92428480b1016a 0x3dc1c283050202) (w 0x1443e180950a0e 0x215c1bb40d1810a 0x1bbc23980bb073a 0x46c48f85b50942))) (q (q (w 0x189c3298103060a 0x1624154869f0d26 0x2143e587c301a2 0x14407b85a7001a) (w 0x136c03640bb812a 0x1ec06c89a90706 0x2cb410c843307ea 0x346284808502da)) (q (w 0xfd40bc80c9155d 0x21c21988890432 0x189c0688713114e 0xb2c182857b0d3e) (w 0xe140588249016a 0x189c08d8509010a 0x1f5c13b83050d3e 0x141c2bd869300b6))))) (q (q (q (q (w 0x3dc05d8421012a 0x28e4389408780a2 0x8cc213834b0052 0x14a458c84dd09be) (w 0x16d4178858f0a42 0xdf45c682d10a32 0x16242be868b1712 0x1f5c0b58509010e)) (q (w 0x16c081811b065e 0x1a543498627103e 0x15ec18282770d3e 0x141c05d84210fb2) (w 0x14407b85a7001a 0x126c5f84029812a 0x4e024801280a3 0x68202dc0370fbd))) (q (q (w 0x21401480878842 0x26412c40138026 0xcba04ac0d90312 0xa6a058c30302de) (w 0x60c1cc811f00ea 0x2540ba80b10e42 0x74c58d80f900be 0xfe431386150bde)) (q (w 0x15ec2ba80b90d3e 0x21401480370a0e 0x8a009c01304ee 0x12011c0ad08ca) (w 0xa402d804b0026 0x2140148087010a 0x7140e7809c8027 0xc2c59683570236)))) (q (q (q (w 0xa629f850704ee 0x60c49180150715 0xf7c014870b05f2 0x194c3448b770b8e) (w 0x1a6c29f86270ce6 0x15ec3cb869f0d26 0xdc18885070aea 0x1242098799010a)) (q (w 0x12602580130f26 0xa629f8b770051 0x1a2401485750f2d 0x1a6c31386730ca6) (w 0x1e642bd869f0d26 0xe8407040298f3e 0x12e329853f0c4a 0x4c04280490ba5))) (q (q (w 0x2a406f829a8027 0x12600982bb01b6 0x82203ac5790025 0x12431f806b04ba) (w 0xaec06d80850152 0x38c04b801303c2 0x35c2bd40498026 0x1e843e581a109f6)) (q (w 0x15dc3e480750f86 0x21402487cf0026 0x12403a80f48093 0x654210894e8093) (w 0xf400b8577010a 0x9dc00982a700ea 0x498092 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32040223852359431087235076),(2,1835104),(3,7932671977574172647465),(4,38219666124298584001521562633898827817),(5,792358097596899801324556050473),(6,1491011),(7,13909813375322855104567),(8,1013409977488539702),(9,1876150),(10,1139534415615680711),(11,1499169),(12,1139528917520212116),(13,118211727900756),(15,1459212463857246217),(17,8302030246894984216592),(18,7646780419249422706780370142306335),(19,124825428261887042562482217),(20,76774722465192958111326239),(21,123707407343749),(22,69827377815607),(23,7674732831760427630725),(24,16980287575),(25,139649050722388),(26,64382015211952102156451894),(27,2089172),(28,117659959001142),(29,175930249289745),(30,125908443381814),(31,61147023364825318566508913366994894889),(32,968391028544610436),(34,1835095),(35,1515560),(36,15368970271),(37,68623971410890669900922011476008730664),(38,10920936392637465042980),(39,1013427020857851932),(40,8781690634308620116113),(41,4259790819450858942481804625930836091490140191),(42,57178765631505),(43,14429708445),(44,2064508),(45,117661972283478),(46,1139511871533195410),(48,11806488215457771159581),(49,12349374612),(50,9740317738225044078596),(51,8322211907),(52,12617973908),(54,12617810068),(55,103366442385556),(56,124826276816636176448864279),(57,14295474325),(58,1876183),(59,1315075283132653572),(60,1835093),(62,16980091037),(63,1122344),(64,828750302299594792),(65,9999908892),(66,1876181),(67,14228111447),(68,1802453),(69,370272078236985594391291418254612587675654),(70,1745029),(71,1148557008301686957),(73,117660160016424),(75,16980091054),(76,628938525512717203533130555433),(77,1035896090862026780),(79,12349341855),(80,12617973893),(81,125356674826388),(82,118209849327763),(83,14631420108),(85,940928126220081600453214134310),(87,76773504871997155354001456),(88,1441182120549802013),(89,139100570230931),(91,139647976980564),(94,14295728312),(95,117110606332051),(96,1745045),(97,9335065899184659005580),(98,14295687332),(99,14429913248),(101,139102516609181),(102,16980386005),(103,15101288661),(105,1515703),(106,117660026126422),(107,933445177628112948919643332674),(108,1286293),(110,12617973907),(114,990895282853224581),(115,14295728311),(116,15100780584),(117,139100503253032),(119,15100796968),(120,117110270369832),(125,6789122482486803333160),(126,15101001887),(129,1860056468783751209),(138,67),(141,175926021685289),(152,8194885855196079472250183936688160),(153,1720444883153936415),(155,8322375767),(157,127557309071495),(163,8302034749398522790045),(167,115463853326531619520241686),(177,67403518117777826364162194),(186,85770363387932),(188,1044962121102794887),(191,1013427024818315412),(199,67706635011892871997587496),(208,14228111444),(209,13909308957866978517030),(227,1026915284114505769),(237,210015244501039),(239,6004321182859828938082193601011748),(240,100617059360808),(242,7181353014),(243,100616522227752),(255,38387232150448700253347871),(257,57178295885841),(258,1697957673221595177),(261,128108541542441),(268,117661972430864),(270,115466436739914813579690039),(271,1612345298226176079),(273,1013430876867125393),(275,105015642783903),(282,572013784303329321),(285,9335065932723589333078),(289,13909417048110218911785),(291,1711436586065436741),(294,572025879401398332),(301,4683329372747963837720755194552199719877443610),(303,38085258954455229361668140),(304,8456593494),(319,4685968447862754172969),(331,118205956489300),(333,9798992004),(340,3080233),(341,1013411081295634472),(347,100616387936340),(349,12416639016),(352,1720444883556851799),(353,38388006954238243437871170),(354,487302628465918862921508967378575197306920),(356,139103523487844),(361,139646433460311),(372,1711436584051908637),(380,123709488152735),(390,9298122900581550727254),(392,100064014549046),(393,139098824826910),(399,8117414157133750182035),(410,125359358771287),(411,1148541615004664012),(412,33551454981412405790564396),(416,101163459051581),(417,567611759361752436411184634296069907660844),(419,1459212463857246212),(424,76776087668371803073069116),(430,86871888371745),(431,1468220762757849094),(446,13909417057456134676528),(451,15638257704),(454,572025879132864572),(470,80273543823400),(471,115460311799385590881239071),(475,1657393389731881001),(482,4686035992508430016541),(490,1860056470931300383),(503,126458199507046),(504,126041880848509943633715260),(508,126452293746774),(515,1153045206041075745),(516,86869875015710),(523,15101239453),(526,123153758814294),(537,117661972529180),(539,125352782102614),(553,14363033726),(556,1139540462795194525),(592,2576175536713622981926657091674158),(616,126038375674401963039825980),(620,13134644787616005259300),(625,13578406989543475290157),(636,96723437479030160015982640),(652,1842040974185308206),(654,100615448461398),(665,990895282651799685),(668,1612345298226036774),(678,1333122118241820708),(707,7248584771),(718,108210667240147478122979360),(728,557135585493246925617446846596),(734,421971238626584755520611895132466763333638),(736,1751958533056086060),(741,118208238616711),(743,3547445),(745,117661972742198),(746,3350793),(747,3318031),(748,3547409),(750,15101280465),(756,3252519),(759,3547433),(762,1783483730447679532),(764,1819512527466643500),(769,14093884489945752133694),(778,3547447),(779,963856090553565245),(781,12281954406),(787,3547457),(788,572025879401398364),(793,3318087),(809,3383679),(813,13909417055807135875151),(819,14295867549),(820,3416421),(825,3383655),(830,118208171507857),(836,3481969),(837,572025879535616062),(839,57178631569440),(840,1697926885889466390),(849,572014330502184991),(866,1441221702901375008),(897,1441221703773716511),(913,1612358492500041798),(923,563017030140674077),(930,14295408774),(950,24696938537),(955,1139534415615606868),(958,4686036001306804994089),(981,57178765885472),(985,572014331307491359),(992,139650191056927),(1028,8302034753246812422172),(1032,15034138836),(1034,1720444885033271358),(1039,3416445),(1041,1711437685778587740),(1062,15101239501),(1064,1720444884831944759),(1081,57178765656081),(1092,1441185968370720785),(1094,3449209),(1096,2629736),(1098,1044962121103302792),(1107,83021986971678),(1108,139103322153108),(1109,468407350286606365),(1118,175925887311904),(1124,1441221706256875551),(1137,1026920778988101686),(1157,123705862881296),(1188,101165808402565),(1200,1153045214563803169),(1208,8781650092015765151889),(1213,1720444885033213983),(1214,1135007172124975158),(1221,125356540239926),(1223,125358553505876),(1242,108202698242202934377373737),(1255,1603420021110669379),(1256,1711437685778587708),(1262,1603340298196131876),(1270,13134550210374026240036),(1283,13208332683068297371689),(1312,4686036001856560750623),(1317,1720444883556900895),(1340,1013430876330262687),(1358,1148557009039925461),(1364,140752589545631),(1368,2576128491667288936085707345477676),(1380,130307430326444),(1381,1441205210763886623),(1393,16980287645),(1401,563007132186959901),(1408,175928370511889),(1414,1035953270835454006),(1421,10920936392637465042952),(1432,1013411083510341768),(1443,115465993148859566548385839),(1451,4685941420764680347686),(1462,32946955232168386186657838),(1467,210015244632123),(1471,1657384043480219689),(1476,572025879132880958),(1480,262474118076930293647676858374),(1495,15436906601),(1499,1153060608130384081),(1501,1153045214430208095),(1526,507587455961990950708201242668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744923 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d401e8085010d 0x1260248013054e 0x4c15380750079 0x21403a8810807b) (w 0x1ac06980fc80d7 0x12400980850e22 0x1df2009c03d0842 0xf62d387c108f6)) (q (w 0x1e01e80070e15 0x1c64282847b1481 0x4c00387ed0f2e 0x15d402086fa800f) (w 0x30400c403d811a 0x30408280a28033 0x23402040498026 0x2fc050829a8083))) (q (q (w 0xad40f081e7012e 0x1ae15d80eb044e 0xa6a03ac047031d 0x1d408480ff011a) (w 0x12602380490182 0x1d6090814b00d1 0x1a414d814b0101 0x30403a810901fe)) (q (w 0x12602480470112 0x2b8c38c835d0d45 0x1c0048059046a 0x1e5a003c2770a0e) (w 0x169c2ba8007015e 0xf2003c04904ee 0x1642be8737005a 0x162004c3050032)))) (q (q (q (w 0x240208019006a 0x1e0248507000e 0x76c13980f31721 0x53c0998a4b16ae) (w 0xc1423d81ff1192 0x194c34f86150c4e 0x6a004c57b0d26 0x1e3c4c7857b001e)) (q (w 0x1f72003c0070026 0x24c21c800b1046 0x3043ea809f0816 0x2438981810026) (w 0x1b5434a881f0fb2 0x15ec34f86271602 0x4c18287d50a02 0x1400387910f86))) (q (q (w 0x1aa004c579000f 0x3c402c87130a3a 0xb2c45e89d10e06 0x1a7c313801701ce) (w 0x14042bd8695103e 0x243e180130faa 0x9fa003c079000e 0x108c00340098a7e)) (q (w 0x4c16487f2800f 0x1e00380048017 0x1c5c0c180fb0241 0x105c37c82e1078a) (w 0x4c0608007008e 0xd60c4805c8037 0x29409289490759 0xf60238183020a))))) (q (q (q (q (w 0x22a2020c0fd0e25 0xebc38540498e8a 0x8fc0e3405d8826 0x62406180e500da) (w 0x119403e804701b2 0x1a60098059000e 0xa62d380290f21 0x1a40598035000d)) (q (w 0x15d404d403580b2 0x1bb4280857b001e 0x12ac01a86f90dea 0x2c201ac013000e) (w 0x141c13b80291122 0x1a601a80470053 0x1f5427d800f0af5 0x3b4155406b8026))) (q (q (w 0x21cc00786910daa 0x13d429f80070af6 0x1ae035816f0616 0x4c3ea85750fd9) (w 0x63443986da80db 0x1d600380c70aea 0xfd406e81790535 0xe1c36a82cb0056)) (q (w 0x1d43eb88730f66 0x1b428080070616 0x21cc0c686cc8057 0x1ac3c88b0d018e) (w 0xc2c003802b09ce 0x1a4014801302de 0x15d438c4029806a 0x1c2c280857b001e)))) (q (q (q (w 0x4c01487170e26 0xa61b482f8801f 0x5411180550db5 0x5600382f90052) (w 0x29c2c1854517d9 0x11cc24888510b5e 0xc1400384bf14f2 0xdec01785b080ab)) (q (w 0x15411d83650122 0xb3c36a807b07ea 0x40c27c888905ba 0x1a7c34986270ca6) (w 0x543ec87d70af6 0x11c28382770012 0x4542d38183013e 0xd409e800f00b2))) (q (q (w 0x1e5a004c007060a 0x1a4c33987230052 0x140417c857b06b2 0x3c00487950f22) (w 0x1bea004c013000e 0x122a007c0e90aea 0x130c02985dd084e 0x3c13b832f02d6)) (q (w 0x87416885190cc2 0x11cc313881f0ca6 0x151434f86950d26 0x15ec5c485170a8e) (w 0xc14255802d0d16 0x141c0074015800e 0x16d4003802d002a 0x1eaa007c5a70b12)))))) (q (q (q (q (q (w 0x1c5c4838d080e 0x542ba8bae802b 0x16d400782e10026 0x3e18285a70b12) (w 0x2e2430b84391775 0x148c28083510c52 0x454182800f0faa 0x169c00485890b6a)) (q (w 0xd0a007c013000e 0x151434a82d105be 0xb0c2bd824d0a8e 0x1e5447180110a02) (w 0x3c009800703ca 0x12a004c009022a 0xc2c01584e30b3a 0x5c03f8b310e26))) (q (q (w 0x2406982a703ca 0x19a434f8627000e 0x1a2434986730d2a 0x1f54280857b0d36) (w 0x1a8c020400f8026 0x1f54280800f04ee 0x34c00b80070af2 0xb12004c0130012)) (q (w 0x131c2ce84e316ee 0x19cc34a86690a7e 0x1a6c34486930ca6 0x178403b400f8af6) (w 0x1c434940118b82 0x242bd8691060a 0x104c005853f0a02 0x2db412140158012)))) (q (q (q (w 0x3c10f82c116ee 0x189c33986530b3a 0x5c2bd869f0d26 0x2c280813700ce) (w 0x104c00a80390a7e 0x58c0a8400f8012 0x119406c831f1012 0x560038183027a)) (q (w 0x86402a80510eed 0x10cc44482dd059e 0x157c1ef853d002a 0xfbc09b806716fe) (w 0x1a6c3448653001e 0xb2c08182770062 0x108404f80470236 0xf5402c83130306))) (q (q (w 0x1a7c31380070d26 0x104c00585010af6 0x1772015c3050012 0x56003801508b2) (w 0xbe00485450c05 0x1c02c80ef0625 0x15ec34983d50012 0x24209800b0a02)) (q (w 0xb3c09f825a806b 0x149400a843300c2 0xc418985210a4e 0xcbc02c802b0596) (w 0xd413b81030236 0x189c32983d5005e 0x15ec34f8693111a 0x140409b8067060a))))) (q (q (q (q (w 0x5600484130016 0xfbc00a85770071 0x3e0048413001e 0x24210801b0f8d) (w 0x16f200ac013001e 0x134c00885690002 0x19a440f824713da 0x145c2a38ab10c2a)) (q (w 0xb4416f869f0d2a 0x9342bd868b1712 0x2429185010c52 0xc14007802d0afa) (w 0x258401f4011802a 0x1a2408d832f05a2 0x151c239847d0c4e 0x2e2434f869b06fa))) (q (q (w 0x141c15482770d16 0x2400383050022 0x169c00785890b6a 0x1cc0bf805c8023) (w 0x934349897d0ca6 0x262c47185d30af6 0x104c003800d0022 0x4c00785890012)) (q (w 0x46041806e801b 0x7c00080210115 0xc842b183e7068e 0x18bc32585d7102a) (w 0x27b428c85f90942 0x108425584d913ba 0x25ec16f82d1000e 0x3c291857d168e)))) (q (q (q (w 0x42000c5010012 0x194c3448001033e 0xb2c17085d90cd2 0x1a54349869b0cb6) (w 0x161c2bd824d0d3e 0x5429185010c52 0x15f400484210576 0x60068017001e)) (q (w 0x77c0cf80d30021 0x1db406b85f50bd2 0xb8416886c5139e 0x17bc33486890596) (w 0x1a6c102868f0c4e 0xaa413b869f0d2a 0xa9c00b80010a0e 0x16240048421001a))) (q (q (w 0x1be2000c013001e 0x108c57987e1082e 0x10dc3fa80370606 0xcd2003c0010026) (w 0x2ebc003871701fa 0x15c400584e7008e 0x400984370fea 0x2f2003c0130f2a)) (q (w 0x22ac004c2cb008e 0xc4420481750017 0x11c065800709ea 0x3602c80310002) (w 0x1fc091808d114d 0x11c0ab800f8182 0x3602c800d0062 0x1b84063818d00f1))))))) (q (q (q (q (q (w 0xdc02384530406 0x13dc0d084210622 0x46000800d000e 0x44390803d00f1) (w 0x340d08453006e 0x243d5400d8002 0x11c007830302e6 0x682004c0010622)) (q (w 0x1c27b8009084a 0x3f420440098002 0x3a40ba82e11156 0x2420e8001008e) (w 0x1c00684f70622 0xd041f840098002 0x173c34a8421008e 0x13dc008c57b0d3e))) (q (q (w 0x2421081a1001a 0x1342003c001000e 0x15e406a400992fa 0xadc062400d8002) (w 0x34043800107fe 0x1ff2003c001000e 0x43ef80070aea 0xcc05b8062801b)) (q (w 0x342108001008e 0x3c280800a801b 0x5d421b85710f22 0x402380370196) (w 0x1b52005c00d0026 0x199c0c3830d0406 0x5d42808af2802b 0x1fc1818127002a)))) (q (q (q (w 0x1f740608437001e 0x11c00580130002 0x342b880370f22 0x1fb45d780108017) (w 0x3e009803100b2 0x177400783871129 0x1fc42680cf014e 0x2c01b8007008a)) (q (w 0x4003861b001a 0x177419b8146800f 0x2e0c480cf109a 0x43e880330189) (w 0x16401d86e0801b 0x15c00c867d0e02 0x108c3ef400f8002 0x1a7c31380b7001e))) (q (q (w 0x1c843fa85030af6 0x2b2c00980070002 0x9dc2bd869f0c4e 0x1c00087f50a06) (w 0x43f5879f0026 0x17540328130801f 0x10c1af86370c66 0x2c6c4da8a07003a)) (q (w 0x9840e9804d0346 0x1a7c2f786150c4e 0x10dc2bd86930ce6 0x460098001000e) (w 0xc44008856f07f1 0x4003850704ee 0x1600780050846 0x39a007c507000d))))) (q (q (q (q (w 0x32008c68f0596 0x40d080050ae6 0x16d45548720800b 0xb4c0188025014e) (w 0x1f7c2bd80cf109a 0x3c401800d0f3e 0x400284ab052e 0x2b2409d400d800e)) (q (w 0x2a74024808f176e 0x5600985b308ba 0x304005861709a1 0x4009800f086e) (w 0x13c17480028033 0x22429c80270872 0x17c00e838106b2 0x74c58d854d004a))) (q (q (w 0x139c1058277001e 0x1a5440f869f0bde 0x1a243b686930ce6 0x33c2ee82a90d36) (w 0xe0098001000e 0x2c00180090f29 0x82c00a800f0182 0x4c154869509ce)) (q (w 0xaa434a8019000e 0x139c105801500b2 0x342b98013000e 0x400284ab052e) (w 0x1c5c4b886d88007 0x941b2854f0076 0x3c3ca87ed0df2 0x1c009869f0c4e)))) (q (q (q (w 0x10e405540098002 0xce412f8809039a 0xb7c16882e1004a 0xfc429183b712fa) (w 0x29c1e084990012 0x33c426800b0bba 0x1a7c2e78615001e 0x1a6c3448695103e)) (q (w 0x1a243b68001000e 0xaa434a869b0032 0x2600380cd00b2 0x3c00480170021) (w 0x14255829704ee 0x1c000800d0006 0xffc001c0010342 0x2603c8002800b))) (q (q (w 0xa41ac89b50ff9 0x400387f505f2 0x14cc14d400b8026 0x36404c80230b96) (w 0x1b8448581750596 0x1f0410180b10236 0x16c13b800b0e42 0x1a7c31384210622)) (q (w 0x14142bd86930ce6 0x4c00380010fea 0x16c2bc80050006 0x1400080090842) (w 0x280370006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h60 h64 h76 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2744923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4159,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1019,(R u44 Z2130 44),Z3564⟩,⟨Z284,(R (R Z1232 u96 96) u120 120),Z2398,Z3825⟩,⟨(R u76 Z543 76),(R u32 Z1558 32),(R u60 (R u56 Z2658 56) 60),Z3960⟩,⟨(R u76 Z808 76),(R (R u100 Z1869 100) u108 108),(R u57 Z3112 57),Z4043⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1068 85),(R u60 (R u44 Z2226 44) 60),Z3616⟩,⟨Z374,(R (R Z1337 u89 89) u122 122),Z2424,Z3866⟩,⟨(R (R u76 Z614 76) u108 108),(R u32 Z1608 32),Z2753,Z3980⟩,⟨Z894,(R u37 Z1907 37),(R (R Z3207 u122 122) u125 125),Z4081⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),Z2341,Z3668⟩,⟨Z465,Z1447,(R Z2484 u108 108),Z3896⟩,⟨Z684,Z1712,(R u56 Z2812 56),Z4000⟩,⟨Z927,Z1958,Z3323,Z4102⟩⟩,⟨⟨Z147,(R u85 Z1167 85),Z2369,Z3757⟩,⟨(R u76 Z500 76),(R u32 Z1516 32),(R Z2590 u113 113),Z3917⟩,⟨Z759,(R Z1788 u36 36),(R (R u56 Z2884 56) u64 64),Z4023⟩,⟨Z967,(R u56 Z2021 56),Z3488,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1036,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3570⟩,⟨(R Z298 u69 69),(R u57 Z1248 57),Z2402,Z3829⟩,⟨(R u76 Z547 76),(R u32 Z1562 32),(R u100 Z2676 100),Z3964⟩,⟨(R u76 Z816 76),(R u101 Z1889 101),Z3158,Z4049⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1077 21),(R u37 Z2278 37),Z3620⟩,⟨Z402,(R Z1362 u28 28),Z2434,Z3874⟩,⟨Z645,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2767 56),Z3984⟩,⟨Z899,(R u37 Z1913 37),(R (R Z3232 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),Z2348,Z3694⟩,⟨Z479,(R u85 Z1487 85),Z2511,Z3900⟩,⟨Z704,(R u100 Z1749 100),Z2823,Z4004⟩,⟨Z934,(R u37 Z1969 37),Z3331,Z4117⟩⟩,⟨⟨(R u100 Z174 100),(R u56 Z1189 56),Z2373,Z3776⟩,⟨Z504,Z1520,Z2601,Z3943⟩,⟨Z775,(R u100 Z1799 100),(R u57 Z2927 57),Z4027⟩,⟨Z971,(R u100 Z2042 100),Z3501,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1041,(R (R Z2169 u108 108) u122 122),Z3577⟩,⟨Z335,(R (R Z1310 u28 28) u58 58),Z2412,Z3854⟩,⟨Z556,Z1569,(R (R Z2695 u120 120) u124 124),Z3970⟩,⟨Z830,(R u101 Z1894 101),(R (R Z3180 u58 58) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1083 21),(R u101 Z2304 101),Z3644⟩,⟨Z406,(R (R Z1366 u28 28) u59 59),(R Z2459 u64 64),Z3879⟩,⟨Z657,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2778,Z3990⟩,⟨Z906,(R u101 Z1935 101),(R Z3261 u125 125),Z4089⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1141 21),Z2358,Z3716⟩,⟨(R u76 Z489 76),(R u32 Z1504 32),Z2560,Z3905⟩,⟨Z720,(R u100 Z1754 100),Z2852,Z4013⟩,⟨Z944,(R u101 Z1986 101),Z3341,Z4123⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1196 32),Z2380,Z3783⟩,⟨Z528,Z1545,(R Z2643 u113 113),Z3948⟩,⟨(R u32 Z785 32),Z1817,(R u123 (R u121 Z3037 121) 123),Z4033⟩,⟨Z990,(R u100 Z2050 100),Z3517,Z4143⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1062 85),(R u44 Z2177 44),Z3602⟩,⟨(R Z352 u69 69),(R (R Z1314 u28 28) u58 58),Z2416,Z3861⟩,⟨(R u76 Z596 76),Z1591,(R u37 (R u21 Z2719 21) 37),Z3974⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z3199,Z4059⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1105 85),Z2329,Z3661⟩,⟨(R u65 Z437 65),(R u76 Z1423 76),Z2475,Z3883⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1677 1) 37),(R Z2802 u120 120),Z3996⟩,⟨Z922,(R u101 Z1939 101),Z3317,Z4094⟩⟩,⟨⟨(R u65 Z129 65),Z1154,Z2365,Z3737⟩,⟨(R u76 Z496 76),(R u32 Z1512 32),(R Z2567 u58 58),Z3910⟩,⟨Z728,Z1765,(R u56 Z2866 56),Z4017⟩,⟨Z956,(R u101 Z1999 101),Z3399,Z4127⟩⟩,⟨⟨(R u76 Z184 76),(R u56 Z1201 56),Z2390,Z3792⟩,⟨(R Z534 u12 12),(R Z1550 u96 96),Z2651,Z3953⟩,⟨(R u32 Z797 32),(R (R u100 Z1865 100) u108 108),(R u123 (R u121 Z3041 121) 123),Z4039⟩,⟨(R Z1013 u28 28),(R u57 Z2074 57),Z3524,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1026,Z2135,Z3566⟩,⟨Z288,(R u57 Z1239 57),Z2399,Z3826⟩,⟨(R u76 Z544 76),(R u32 Z1559 32),(R u56 Z2660 56),Z3961⟩,⟨(R u76 Z810 76),(R (R u100 Z1870 100) u108 108),(R u57 Z3117 57),Z4044⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1069 85),(R u60 (R u44 Z2229 44) 60),Z3617⟩,⟨Z399,(R (R Z1338 u89 89) u122 122),Z2426,Z3868⟩,⟨(R (R u76 Z615 76) u108 108),(R u32 Z1609 32),(R u56 Z2764 56),Z3981⟩,⟨Z896,(R u37 Z1908 37),(R (R Z3209 u122 122) u125 125),Z4082⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1110 85),Z2343,Z3670⟩,⟨Z469,(R u21 Z1449 21),(R Z2486 u108 108),Z3897⟩,⟨Z687,Z1729,(R u56 Z2813 56),Z4001⟩,⟨Z929,(R u37 Z1959 37),Z3325,Z4114⟩⟩,⟨⟨Z153,(R u85 Z1171 85),Z2370,Z3762⟩,⟨(R u76 Z501 76),Z1517,(R (R Z2591 u113 113) u122 122),Z3940⟩,⟨Z763,(R u100 Z1796 100),(R (R u56 Z2885 56) u64 64),Z4024⟩,⟨Z968,(R u56 Z2025 56),Z3491,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1038,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3572⟩,⟨(R Z326 u5 5),(R u57 Z1251 57),Z2404,Z3830⟩,⟨(R u76 Z548 76),(R u32 Z1563 32),Z2677,Z3965⟩,⟨Z818,(R u101 Z1890 101),Z3167,Z4051⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1078 21),(R u37 Z2287 37),Z3632⟩,⟨Z403,(R (R Z1363 u28 28) u59 59),Z2435,Z3875⟩,⟨Z648,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u56 Z2768 56),Z3985⟩,⟨Z901,(R u101 Z1932 101),(R (R Z3233 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),Z2349,Z3696⟩,⟨(R Z481 u12 12),Z1500,Z2541,Z3901⟩,⟨Z713,(R u100 Z1750 100),Z2824,Z4006⟩,⟨Z936,(R u37 Z1970 37),Z3333,Z4118⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1190 32),Z2374,Z3778⟩,⟨Z505,Z1525,(R Z2615 u59 59),Z3944⟩,⟨Z777,(R u100 Z1800 100),(R u57 Z2928 57),Z4028⟩,⟨Z972,(R u100 Z2044 100),Z3505,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 (R Z1059 u5 5) 21),Z2170,Z3578⟩,⟨Z343,(R (R Z1311 u28 28) u58 58),Z2413,Z3858⟩,⟨(R u76 Z592 76),Z1570,Z2700,Z3971⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1085 21),(R u101 Z2311 101),Z3645⟩,⟨(R u1 Z408 1),(R u123 Z1377 123),Z2469,Z3880⟩,⟨Z663,Z1659,Z2796,Z3991⟩,⟨Z908,(R u101 Z1936 101),Z3293,Z4090⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),Z2359,Z3719⟩,⟨Z491,Z1507,(R Z2562 u58 58),Z3907⟩,⟨Z722,Z1755,(R Z2856 u120 120),Z4014⟩,⟨Z945,(R u101 Z1987 101),Z3351,Z4124⟩⟩,⟨⟨(R u100 Z180 100),(R u56 (R u32 Z1197 32) 56),Z2382,Z3784⟩,⟨Z529,Z1546,Z2647,Z3950⟩,⟨(R u32 Z787 32),(R u100 Z1845 100),(R u123 (R u121 Z3038 121) 123),Z4034⟩,⟨Z992,Z2052,Z3519,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1064 85),Z2188,Z3613⟩,⟨Z353,Z1325,Z2417,Z3862⟩,⟨(R u76 Z602 76),Z1596,(R u37 (R u21 Z2720 21) 37),Z3975⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),Z3204,Z4060⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),Z2332,Z3663⟩,⟨(R u65 Z443 65),(R u76 Z1428 76),Z2476,Z3884⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1678 1) 37),(R Z2803 u120 120),Z3997⟩,⟨Z923,(R u101 Z1940 101),Z3318,Z4099⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2366,Z3742⟩,⟨(R u76 Z497 76),(R u32 Z1513 32),Z2586,Z3911⟩,⟨Z731,Z1782,(R u56 Z2875 56),Z4018⟩,⟨Z957,(R u101 Z2000 101),Z3412,Z4128⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u56 (R u32 Z1202 32) 56),Z2392,Z3816⟩,⟨(R u76 Z539 76),Z1553,(R u60 (R u56 Z2652 56) 60),Z3954⟩,⟨(R Z799 u12 12),(R (R u100 Z1866 100) u108 108),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4040⟩,⟨(R Z1014 u28 28),(R u57 Z2076 57),Z3525,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1029,(R Z2142 u58 58),Z3568⟩,⟨Z291,(R u57 Z1242 57),Z2400,Z3827⟩,⟨(R u76 Z545 76),(R u32 Z1560 32),(R u60 Z2662 60),Z3962⟩,⟨Z812,(R u37 Z1882 37),(R u57 Z3118 57),Z4045⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1073 85),(R u60 (R u44 Z2235 44) 60),Z3618⟩,⟨Z400,(R (R Z1339 u89 89) u122 122),Z2427,Z3870⟩,⟨(R (R u76 Z616 76) u108 108),(R u32 Z1614 32),(R u56 Z2765 56),Z3982⟩,⟨Z897,(R u37 Z1910 37),(R Z3210 u122 122),Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),Z2345,Z3689⟩,⟨Z476,Z1470,(R Z2487 u108 108),Z3898⟩,⟨Z698,Z1732,(R u56 Z2814 56),Z4002⟩,⟨Z930,(R u37 Z1960 37),Z3327,Z4115⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1182,Z2371,Z3763⟩,⟨Z502,Z1518,(R (R Z2592 u113 113) u122 122),Z3941⟩,⟨Z772,(R u100 Z1797 100),(R u57 Z2923 57),Z4025⟩,⟨Z969,(R u56 Z2027 56),Z3495,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1039,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3574⟩,⟨Z331,Z1288,Z2409,Z3833⟩,⟨Z550,Z1565,(R u100 Z2683 100),Z3967⟩,⟨(R u76 Z821 76),(R u101 Z1891 101),Z3178,Z4052⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1080 21),(R u37 Z2290 37),Z3639⟩,⟨Z404,(R (R Z1364 u28 28) u59 59),(R u44 Z2442 44),Z3876⟩,⟨Z651,(R (R u32 Z1630 32) u64 64),Z2770,Z3986⟩,⟨Z903,(R u101 Z1933 101),(R (R Z3234 u59 59) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),Z2351,Z3703⟩,⟨(R u76 Z486 76),(R u32 Z1501 32),Z2548,Z3902⟩,⟨Z715,(R u100 Z1752 100),Z2832,Z4007⟩,⟨Z941,(R u37 Z1972 37),Z3337,Z4119⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u56 (R u32 Z1191 32) 56),Z2375,Z3780⟩,⟨Z512,Z1533,(R Z2616 u59 59),Z3945⟩,⟨Z779,(R u100 Z1801 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4029⟩,⟨Z988,Z2046,Z3512,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1060 85),(R u44 Z2174 44),Z3579⟩,⟨Z344,(R (R Z1312 u28 28) u58 58),Z2414,Z3859⟩,⟨(R u76 Z593 76),Z1571,(R u37 (R u21 Z2710 21) 37),Z3972⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),(R u101 Z2317 101),Z3649⟩,⟨(R u1 Z415 1),(R Z1388 u89 89),Z2470,Z3881⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1666 1) 37),Z2797,Z3992⟩,⟨Z920,(R u101 Z1937 101),(R (R (R Z3312 u96 96) u120 120) u124 124),Z4091⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1143 21),Z2361,Z3722⟩,⟨Z492,Z1510,(R Z2563 u58 58),Z3908⟩,⟨Z723,Z1758,(R u56 Z2863 56),Z4015⟩,⟨Z946,(R u101 Z1988 101),Z3359,Z4125⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1199 32),Z2385,Z3787⟩,⟨Z531,(R Z1547 u96 96),(R u56 Z2648 56),Z3951⟩,⟨(R u32 Z791 32),(R u100 Z1850 100),(R u123 (R u121 Z3039 121) 123),Z4036⟩,⟨Z993,(R u100 Z2055 100),Z3521,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1065 85),(R Z2196 u59 59),Z3614⟩,⟨Z371,(R Z1335 u89 89),Z2418,Z3863⟩,⟨(R u76 Z612 76),Z1599,(R u101 (R u85 Z2736 85) 101),Z3976⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R (R Z3205 u122 122) u125 125),Z4063⟩⟩,⟨⟨Z87,(R u85 Z1107 85),Z2335,Z3665⟩,⟨(R (R Z455 u89 89) u105 105),(R u76 Z1434 76),(R Z2482 u108 108),Z3885⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),Z2806,Z3998⟩,⟨Z924,(R u101 Z1941 101),Z3321,Z4100⟩⟩,⟨⟨Z139,(R u85 Z1157 85),Z2367,Z3752⟩,⟨(R u76 Z498 76),(R u32 Z1514 32),(R (R Z2588 u113 113) u122 122),Z3913⟩,⟨Z751,Z1785,(R (R u56 Z2880 56) u64 64),Z4020⟩,⟨Z959,Z2009,Z3427,Z4131⟩⟩,⟨⟨(R u100 Z186 100),Z1214,Z2394,Z3817⟩,⟨(R u76 Z541 76),(R u32 Z1554 32),(R u56 Z2654 56),Z3956⟩,⟨(R u76 Z804 76),(R u100 Z1867 100),(R u57 Z3106 57),Z4041⟩,⟨(R Z1015 u28 28),Z2086,Z3540,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4167,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1030,Z2161,Z3569⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),Z2401,Z3828⟩,⟨(R u76 Z546 76),(R u32 Z1561 32),(R u60 (R u56 Z2665 56) 60),Z3963⟩,⟨(R u76 Z814 76),(R u37 (R Z1888 u5 5) 37),Z3129,Z4048⟩⟩,⟨⟨(R u1 Z45 1),(R u85 (R Z1075 u69 69) 85),Z2276,Z3619⟩,⟨Z401,Z1341,Z2428,Z3873⟩,⟨(R (R u76 Z617 76) u108 108),(R u32 Z1620 32),(R u56 Z2766 56),Z3983⟩,⟨Z898,(R u37 Z1911 37),Z3211,Z4084⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),Z2346,Z3690⟩,⟨Z478,(R u85 Z1481 85),(R u57 Z2490 57),Z3899⟩,⟨Z700,(R Z1734 u36 36),(R u56 Z2815 56),Z4003⟩,⟨Z932,(R u37 Z1961 37),Z3328,Z4116⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1187 32),Z2372,Z3774⟩,⟨Z503,Z1519,Z2594,Z3942⟩,⟨Z773,(R u100 Z1798 100),(R u57 Z2925 57),Z4026⟩,⟨Z970,(R Z2033 u36 36),Z3500,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1040,(R (R Z2168 u105 105) u122 122),Z3575⟩,⟨Z333,Z1293,Z2411,Z3835⟩,⟨Z551,Z1566,(R u100 Z2689 100),Z3968⟩,⟨(R Z827 u96 96),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1081 21),Z2299,Z3641⟩,⟨Z405,(R (R Z1365 u28 28) u59 59),(R u44 Z2448 44),Z3877⟩,⟨Z654,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2771,Z3989⟩,⟨Z904,(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),Z2356,Z3713⟩,⟨(R u76 Z488 76),(R u32 Z1503 32),Z2554,Z3904⟩,⟨Z719,(R u100 Z1753 100),Z2849,Z4008⟩,⟨Z943,(R u101 Z1985 101),Z3339,Z4122⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1193 32),Z2379,Z3782⟩,⟨Z524,Z1544,(R Z2618 u59 59),Z3947⟩,⟨(R u32 Z780 32),Z1809,(R u123 (R u121 Z3036 121) 123),Z4032⟩,⟨Z989,(R u100 Z2048 100),Z3515,Z4142⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1061 85),(R u44 Z2175 44),Z3596⟩,⟨(R Z349 u69 69),(R Z1313 u58 58),Z2415,Z3860⟩,⟨(R u76 Z594 76),Z1572,(R u37 (R u21 Z2716 21) 37),Z3973⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z3198,Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨(R u65 Z434 65),Z1422,Z2471,Z3882⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1672 1) 37),Z2798,Z3995⟩,⟨Z921,(R u101 Z1938 101),(R (R (R Z3315 u96 96) u120 120) u124 124),Z4092⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),Z2362,Z3724⟩,⟨Z495,(R u32 Z1511 32),(R Z2565 u58 58),Z3909⟩,⟨Z724,Z1763,(R u56 Z2865 56),Z4016⟩,⟨Z954,(R u101 Z1997 101),Z3388,Z4126⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u56 (R u32 Z1200 32) 56),Z2388,Z3789⟩,⟨Z532,(R Z1548 u96 96),(R u60 Z2649 60),Z3952⟩,⟨(R u32 Z793 32),(R u100 Z1851 100),(R u123 (R u121 Z3040 121) 123),Z4037⟩,⟨(R Z1011 u28 28),(R Z2061 u120 120),Z3522,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),(R (R Z2218 u105 105) u108 108),Z3615⟩,⟨Z372,(R (R Z1336 u89 89) u122 122),Z2421,Z3864⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1601 u96 96),(R u101 (R u85 Z2742 85) 101),Z3979⟩,⟨Z883,(R u37 Z1906 37),(R (R Z3206 u122 122) u125 125),Z4064⟩⟩,⟨⟨Z88,(R u85 Z1108 85),Z2339,Z3666⟩,⟨Z459,(R (R Z1442 u96 96) u124 124),(R Z2483 u108 108),Z3886⟩,⟨Z674,(R u101 (R u65 Z1698 65) 101),(R u56 Z2811 56),Z3999⟩,⟨Z925,Z1957,Z3322,Z4101⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2368,Z3756⟩,⟨(R u76 Z499 76),(R u32 Z1515 32),(R (R Z2589 u113 113) u122 122),Z3916⟩,⟨Z757,(R Z1787 u36 36),(R (R u56 Z2881 56) u64 64),Z4021⟩,⟨Z962,Z2011,Z3473,Z4132⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z1230 u96 96) u120 120),Z2395,Z3823⟩,⟨(R u76 Z542 76),(R u32 Z1557 32),(R u60 Z2656 60),Z3959⟩,⟨Z807,(R (R u100 Z1868 100) u108 108),(R u57 Z3111 57),Z4042⟩,⟨Z1017,Z2117,Z3563,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
