import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 1153027620231053472) (lf 4353927054535982366758)) (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 6241755149) (lf 679987)) (node (lf 14295474325) (lf 103915996881045) (lf 423386199232135190) (lf 68727732019293)) (node (lf 2214780943) (lf 103916399665309) (lf 1826911) (lf 3277077))) (node (node (node (lf 2508919334607006007301) (lf 3219847) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005875298439) (lf 125907840311429) (lf 7047274569)) (node (node (lf 26939175854089) (lf 125357211287616) (lf 26939175854089) (lf 26939175854089)) (lf 12819226791) (lf 5302181903) (lf 1728691)) (node (lf 12282159251) (lf 100617327796375) (lf 1843401) (lf 9445872513900345131196)) (node (lf 2214830097) (lf 35738356244535) (lf 140202833862863) (lf 3309863))) (node (node (node (lf 4764917767) (lf 92369446043676) (lf 4764917767) (lf 4764917767)) (lf 128104447402121) (lf 127007083520135) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 53331750412361) (lf 16443547829)) (node (lf 1319049) (lf 8254873627) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 12953329809) (lf 96114251527134608856891438) (lf 9445746397716005126304) (lf 3244349))) (node (node (node (lf 9740205138888510980100) (lf 109962437656616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12483674284) (lf 647245) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 1867876) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 14295916691) (lf 16577781943)) (node (lf 33537319477269) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 95119098552453) (lf 35738289143856) (lf 130307497435301) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 55530505183301) (lf 131407143526599)) (node (node (lf 918828891648401540) (lf 116560447045686) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 14832738501) (lf 2007267)) (node (lf 99516339626117) (lf 1098977826827436180) (lf 14430134471) (lf 68726792364093)) (node (lf 6375858209) (lf 106115557138589) (lf 53332690001999) (lf 3326235))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 1026937276964839556) (lf 7047258153)) (node (node (lf 44533509398537) (lf 139650862661696) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 4058707078566841466894) (lf 958549)) (node (lf 14429905047) (lf 1107989974220161174) (lf 6241869907) (lf 9445872510601273245884)) (node (lf 6509830161) (lf 4362592311) (lf 1843297) (lf 3244331))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 963883583378350214) (lf 139104127590605)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 12396644407632502292552) (lf 974935)) (node (lf 6107144219) (lf 16845873339) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 1351717) (lf 140200686117047) (lf 15504023779) (lf 3244351))) (node (node (node (lf 9731907717) (lf 126455112319016) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 1695949) (lf 1007733)) (node (node (lf 46731190509573) (lf 138553901154406) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 1744981) (lf 8389615707)) (node (lf 51129237020685) (lf 68723839311917) (lf 139103053766869) (lf 3350935)) (node (lf 125905424130181) (lf 35738154827808) (lf 9003056068993060733092) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 55531042086981) (lf 8781695141208057757862)) (node (node (lf 3154255887) (lf 126456051843126) (lf 3154255887) (lf 3154255887)) (lf 3154436111) (lf 14832738445) (lf 2023651)) (node (lf 1237015) (lf 34638307680279) (lf 122609976533143) (lf 563017030879117372)) (node (lf 4228046863) (lf 139101174472861) (lf 6510338127) (lf 3195173))) (node (node (node (lf 13221666949) (lf 116557896908816) (lf 13221666949) (lf 13221666949)) (lf 468400752277372964) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 2951695242168969052172) (lf 125357748158536) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 26941189333009) (lf 14027448463) (lf 8389566517)) (node (lf 10805764245) (lf 4228358203) (lf 8255168603) (lf 572024230805094462)) (node (lf 53330676293661) (lf 8523358271) (lf 53332622934096) (lf 3178801))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 1044931881915941000) (lf 40136939708425) (lf 138554371571884)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1466419) (lf 941365585509941392) (lf 8523800631)) (node (lf 102265051635858) (lf 9224227824150620029082) (lf 68725987057749) (lf 141304224555201)) (node (lf 55528894308389) (lf 864796144299327662) (lf 59930162520101) (lf 3260741))) (node (node (node (lf 110512261111941) (lf 100067638165556) (lf 110512261111941) (lf 110512261111941)) (lf 3984766962290204639244) (lf 1679437) (lf 1007735)) (node (node (lf 10182981046450943836164) (lf 139654889193596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538661834773) (lf 522468140014780436) (lf 8255135803)) (node (lf 3394471143134332141580) (lf 68723570810909) (lf 139103322218653) (lf 3293449)) (node (lf 125906229436549) (lf 141300197744817) (lf 61029942616135) (lf 3293521)))) (node (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 11953940565911115702276) (lf 1908841)) (node (node (lf 113811198713999) (lf 109964048269376) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 6376005711) (lf 2056403)) (node (lf 3691175943) (lf 531458844581576742) (lf 1843415) (lf 141304224653533)) (node (lf 279240770828025870) (lf 139100905906333) (lf 69825364418639) (lf 3326245))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 468400752277356552) (lf 56630687883271) (lf 128108541313192)) (node (node (lf 7674566190327676371080) (lf 139651399532616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 16040845519) (lf 16980549861)) (node (lf 1237129) (lf 4228341811) (lf 14832853147) (lf 141304358887615)) (node (lf 12953329821) (lf 4228309039) (lf 53332488618016) (lf 3309875))) (node (node (node (lf 40134925950983) (lf 139648446742556) (lf 40134925950983) (lf 40134925950983)) (lf 163831125229612) (lf 468418346611163144) (lf 1648386740300070990)) (node (node (lf 14161207443) (lf 1835104) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 5704933395) (lf 17114783975)) (node (lf 1286173) (lf 68723839311931) (lf 68725987057693) (lf 3162371)) (node (lf 10773132750418941878276) (lf 35738356260897) (lf 4280131071041755430980) (lf 3211591))) (node (node (node (lf 7379454313395251101828) (lf 123157382692916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 6241755205) (lf 1007699)) (node (lf 99516339626131) (lf 522450545680990244) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 9298167940976811344076) (lf 3293455)) (node (lf 1368103) (lf 869299194305052832) (lf 61029808136231) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 1153027620096835744) (lf 131407277777095)) (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 14832771277) (lf 4501537042519412064306)) (node (lf 12147925125) (lf 846776247694688404) (lf 531476438915366934) (lf 68727732019261)) (node (lf 4228128791) (lf 139100906021045) (lf 53332690034775) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3277179) (lf 9463472261) (lf 9463472261)) (lf 1035923583082487942) (lf 125908377182341) (lf 7047274537)) (node (node (lf 44533509398543) (lf 126456722931776) (lf 44533509398543) (lf 44533509398543)) (lf 11745419407) (lf 7449862223) (lf 9224480056518695862450)) (node (lf 14429642899) (lf 105015642742935) (lf 123159665344712) (lf 9445872513900345000124)) (node (lf 4362346525) (lf 4362592315) (lf 140202699612375) (lf 3326247))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 127008023109831) (lf 1639378441399468108)) (node (node (lf 1204243) (lf 1736788) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 53331750412305) (lf 16443416757)) (node (lf 87970997764232) (lf 4501284810151336230938) (lf 1810525) (lf 9445881521099733975230)) (node (lf 15100813457) (lf 106115691405495) (lf 1859683) (lf 3277117))) (node (node (node (lf 9731907719) (lf 117659019165736) (lf 9731907719) (lf 9731907719)) (lf 1417261) (lf 745549) (lf 140203773255855)) (node (node (lf 46731190509587) (lf 138553766936676) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 14698602707) (lf 16577650871)) (node (lf 51129505521685) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 125905692598437) (lf 35738289143840) (lf 9003074085041039229124) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 10846928735012546469894) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 918828892453732493) (lf 117659958689846) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719375) (lf 15906480325) (lf 2007251)) (node (lf 117110136348821) (lf 9002857884217955877012) (lf 14967038151) (lf 563017031416119388)) (node (lf 1812127759) (lf 139101174472885) (lf 69825498701911) (lf 3244321))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1630279) (lf 57731139051561)) (node (node (lf 44533509529617) (lf 116561655005256) (lf 44533509529617) (lf 44533509529617)) (lf 16040452239) (lf 14027448519) (lf 958517)) (node (lf 118209782145171) (lf 1107986125593821334) (lf 8255152219) (lf 2089087)) (node (lf 6510092321) (lf 69823350956087) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 1035941177416278150) (lf 139104127590573)) (node (node (lf 5570207763) (lf 125358687682646) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 12396576851988690042896) (lf 974903)) (node (lf 6107389979) (lf 12819325083) (lf 68725718605909) (lf 141304359002337)) (node (lf 29140078370853) (lf 140200686117039) (lf 15436906723) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 1376296) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 1794253) (lf 958563)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 51132995624981) (lf 8389615675)) (node (lf 51131384569877) (lf 68723839311901) (lf 139103053766813) (lf 3178761)) (node (lf 99517413499013) (lf 106115691421873) (lf 9003074083391570215076) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 55531042021381) (lf 9076843046387410583718)) (node (node (lf 3154239495) (lf 1490998) (lf 3154239495) (lf 3154239495)) (lf 7449468967) (lf 15906480269) (lf 2023635)) (node (lf 3691175955) (lf 30239992635415) (lf 9076798001593970114710) (lf 4612235521360850026556)) (node (lf 6375530511) (lf 103915996946589) (lf 8523620447) (lf 3227941))) (node (node (node (lf 13221798021) (lf 117657408552976) (lf 13221798021) (lf 13221798021)) (lf 3837138962656239321096) (lf 47833655336967) (lf 128108608430249)) (node (node (lf 2951695242168969035784) (lf 126457259802696) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622097) (lf 14966972615) (lf 7852564565)) (node (lf 1237141) (lf 4094124083) (lf 8255135771) (lf 572024230804963390)) (node (lf 53330676293649) (lf 4228341815) (lf 436900847076114464) (lf 3244337))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 44535120453641) (lf 1957999)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1728595) (lf 7986798679)) (node (lf 119857237680274) (lf 1548349) (lf 53332555767837) (lf 141304291885280)) (node (lf 55528088969221) (lf 1144019871287689390) (lf 55531981545509) (lf 3293509))) (node (node (node (lf 11342585993) (lf 105565196386356) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 5436448837) (lf 974931)) (node (lf 10537312403) (lf 29140480991253) (lf 522464291522641940) (lf 13946306041455445753914)) (node (lf 6936696433977169445004) (lf 68723570745373) (lf 139103053717709) (lf 3326217)) (node (lf 810742502202318980) (lf 141300197744801) (lf 57731273252903) (lf 3342673)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 125907840344261) (lf 7047274597)) (node (node (lf 113261375774854) (lf 116561118134336) (lf 113261375774854) (lf 113261375774854)) (lf 12819243183) (lf 7449747535) (lf 2056371)) (node (lf 5838659591) (lf 531458844581576726) (lf 1761481) (lf 141304224653501)) (node (lf 423372451980984334) (lf 9298023808194401632412) (lf 6376054863) (lf 3162407))) (node (node (node (lf 4764803079) (lf 1179664) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 12027736546106405347334) (lf 128108407095464)) (node (node (lf 7674638247921714299016) (lf 117661971955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 14966972559) (lf 16980549845)) (node (lf 10805747849) (lf 4228341787) (lf 14967070875) (lf 141304358756543)) (node (lf 15100813469) (lf 69823216672815) (lf 15101321437) (lf 3326259))) (node (node (node (lf 40134925950981) (lf 98967321215016) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 468418346611146760) (lf 1648378493358686254)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 6107619411) (lf 17114783959)) (node (lf 33537051025429) (lf 33539064504349) (lf 68725718556749) (lf 3187075)) (node (lf 10773348923201055662084) (lf 35738356162593) (lf 4280131071041755430948) (lf 3227975))) (node (node (node (lf 9887797121271134789636) (lf 125356405981236) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 7315497029) (lf 1007667)) (node (lf 117110136283283) (lf 522450545680990228) (lf 1761367) (lf 17114816731)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 8265136760400524181660) (lf 3326223)) (node (lf 30239724216359) (lf 1153027620231151792) (lf 4353927054535982596166) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 1613893) (lf 131407277777063)) (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 15906513101) (lf 2023669)) (node (lf 14295408773) (lf 1098981675319574692) (lf 531472590289027094) (lf 68727731888189)) (node (lf 6375612439) (lf 139100906021021) (lf 69825498701915) (lf 3326229))) (node (node (node (lf 10000343173) (lf 3309947) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 954875284611965060) (lf 57731273269289)) (node (node (lf 18143082815497) (lf 1572928) (lf 18143082815497) (lf 18143082815497)) (lf 16040452263) (lf 6375989263) (lf 1024117)) (node (lf 12282159239) (lf 855784546461073558) (lf 1794139) (lf 9445872513899808129212)) (node (lf 6509830173) (lf 69823350956091) (lf 140202699579599) (lf 3162411))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (lf 128104984289445) (lf 118211393151111) (lf 1639370194458083372)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 53331750395977) (lf 1040503)) (node (lf 1946378259) (lf 12819341499) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 15101075617) (lf 140200686117051) (lf 6913040483) (lf 3309885))) (node (node (node (lf 11342520455) (lf 123156577386536) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 745551) (lf 131407076245678)) (node (node (lf 46732801122323) (lf 139653278580836) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 14430134419) (lf 2056315)) (node (lf 51131384602653) (lf 68723839311925) (lf 139103322218715) (lf 3293443)) (node (lf 99517145063557) (lf 292768064666468384) (lf 9003074085041039229092) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 10847144907794660253702) (lf 46734143692805) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 13758931085) (lf 2007219)) (node (lf 117110136283269) (lf 1098981675319459988) (lf 14967038103) (lf 563017031416119356)) (node (lf 4228079639) (lf 106115557073053) (lf 6510338135) (lf 3326241))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 47834058006599) (lf 7047028777)) (node (node (lf 2951623176328392572936) (lf 117661166649416) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1450033) (lf 14966989007) (lf 8389566565)) (node (lf 118209782145159) (lf 1107989974220062870) (lf 6241869851) (lf 69827243532351)) (node (lf 35736342732817) (lf 4362592303) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 1044928033423917192) (lf 1646665) (lf 139104127393965)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 12396644407632502292496) (lf 8523800679)) (node (lf 10404369013426366930962) (lf 16845889723) (lf 51133398294557) (lf 141304359002305)) (node (lf 55528357437477) (lf 140200551866551) (lf 1876069) (lf 3178821))) (node (node (node (lf 11342520453) (lf 138549740404776) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 1794255) (lf 958547)) (node (node (lf 46732801122309) (lf 2064508) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 51132995510293) (lf 8523833435)) (node (lf 51131384569869) (lf 33538661785629) (lf 139103322218701) (lf 3211529)) (node (lf 125906229502117) (lf 106115691421857) (lf 9003074085041038983332) (lf 3178833)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 11953868503918762827780) (lf 9076870068535266164902)) (node (node (lf 9961593105863934074886) (lf 138550679928886) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449600047) (lf 1695823) (lf 2023603)) (node (lf 5838659603) (lf 34638307581975) (lf 1761493) (lf 563013732344234044)) (node (lf 6375858199) (lf 139100905971885) (lf 69825364451415) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468396903785332744) (lf 56629748359175) (lf 128108474212521)) (node (node (lf 97316510998665) (lf 1638472) (lf 97316510998665) (lf 97316510998665)) (lf 35737416605737) (lf 16040714439) (lf 7852564533)) (node (lf 10805764233) (lf 4094124059) (lf 4501428942933745877018) (lf 572024230268092478)) (node (lf 10625756967207516209168) (lf 69823216705591) (lf 53332622934048) (lf 3326257))) (node (node (node (lf 7305658333200028598407) (lf 1277980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 468418346611163204) (lf 69826438291535)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 5839167571) (lf 7986798647)) (node (lf 119859250954395) (lf 35738222026805) (lf 68725987057741) (lf 141304291655872)) (node (lf 55528894341157) (lf 1581121) (lf 59930430971973) (lf 3342661))) (node (node (node (lf 13490069641) (lf 109963242962996) (lf 13490069641) (lf 13490069641)) (lf 12685025453) (lf 6241787981) (lf 974899)) (node (lf 12147925139) (lf 33538661720085) (lf 522468140014665748) (lf 17114833147)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 139103053717661) (lf 3244301)) (node (lf 1026915284316102788) (lf 106115557105825) (lf 61029808365639) (lf 3178845)))) (node (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 6375989319) (lf 1859795)) (node (lf 5838921751) (lf 531454995955236886) (lf 1843413) (lf 141304224522429)) (node (lf 423372451980951566) (lf 9298010295745849426076) (lf 8523604055) (lf 3211559))) (node (node (node (lf 4764852231) (lf 138548129792016) (lf 4764852231) (lf 4764852231)) (lf 92919941079177) (lf 12027736550504854511622) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 16040714383) (lf 16980549813)) (node (lf 1319061) (lf 8254906427) (lf 14698569883) (lf 140204578824383)) (node (lf 106113677893777) (lf 8523341879) (lf 17248821469) (lf 3178813))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 13490495625) (lf 1648386740299874350)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 5839151123) (lf 17114783927)) (node (lf 51129237069845) (lf 68723570860085) (lf 51132995575837) (lf 3195139)) (node (lf 10773348927599370608644) (lf 35738221944865) (lf 4280113054993776934948) (lf 3293511))) (node (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 5167947789) (lf 811091)) (node (lf 10537312389) (lf 522446697188851732) (lf 52232641372183) (lf 17114816699)) (node (lf 2214813719) (lf 106115557187741) (lf 9298167940976811344028) (lf 3178773)) (node (lf 25841275035655) (lf 1153027620231151776) (lf 4353927054535982596134) (lf 3293533))))) (node (node (node (node (node (lf 141838207991812) (lf 3228003) (lf 141838207991812) (lf 141838207991812)) (lf 56628540203047) (lf 46734412161093) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 14027432077) (lf 2056437)) (node (lf 14295670933) (lf 1098981675319574676) (lf 531476438915268630) (lf 68727329366109)) (node (lf 6375612431) (lf 106115557138605) (lf 6510338139) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3342715) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1026932878649892996) (lf 7047258185)) (node (node (lf 26940249612297) (lf 138551351017536) (lf 26940249612297) (lf 26940249612297)) (lf 12819226767) (lf 7449731087) (lf 958565)) (node (lf 14429642887) (lf 1107989974220161190) (lf 6376104027) (lf 9335178535360133824700)) (node (lf 4362346513) (lf 35738356211759) (lf 1008928926708973774) (lf 3195179))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 128104447385737) (lf 127008023044231) (lf 1639378441399271468)) (node (node (lf 1812111379) (lf 139652204838996) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 53331750363153) (lf 974951)) (node (lf 3959660571) (lf 12685107355) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 1008911880453062800) (lf 106115691372719) (lf 194620404039779) (lf 3326269))) (node (node (node (lf 110512261111943) (lf 125355600674856) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 181425459019852) (lf 139654017433774)) (node (node (lf 29139004465157) (lf 1884262) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 981902380739747986) (lf 8523849851)) (node (lf 33537050976269) (lf 35738221912093) (lf 123709890977949) (lf 3326211)) (node (lf 125906229469349) (lf 35738289045536) (lf 8707908163813707907236) (lf 3260747)))) (node (node (node (node (lf 9798992004) (lf 3195245) (lf 9798992004) (lf 9798992004)) (lf 10847144912193109417990) (lf 55530236715013) (lf 9076870068535266394278)) (node (node (lf 1171471) (lf 125356540198966) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 15906611405) (lf 2056439)) (node (lf 7822230220957683957892) (lf 1499191) (lf 16577650887) (lf 563017031415988284)) (node (lf 6375858203) (lf 139101174472877) (lf 69825498701903) (lf 3178789))) (node (node (node (lf 11074183301) (lf 109960827043856) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 56630151028807) (lf 128108608659657)) (node (node (lf 2951695233922430500872) (lf 123158724870216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416622121) (lf 16040730831) (lf 8389566549)) (node (lf 963870385950048390) (lf 9076653868811560468630) (lf 6376087635) (lf 572024230805094494)) (node (lf 53328528777233) (lf 69823350956079) (lf 53332555735073) (lf 3326251))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957384) (lf 44535120453701) (lf 130307430383788)) (node (node (lf 3422740499) (lf 1753174) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 1008921229322191048) (lf 8523800663)) (node (lf 102814874558611) (lf 16845856923) (lf 53332555767885) (lf 141304358772929)) (node (lf 29139809902597) (lf 140200551833775) (lf 59930162520133) (lf 3227973))) (node (node (node (lf 13490004101) (lf 139649252048936) (lf 13490004101) (lf 13490004101)) (lf 7315365933) (lf 14631420108) (lf 958515)) (node (node (lf 10182836931262867980292) (lf 2080894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661834789) (lf 522468140014780484) (lf 8523833403)) (node (lf 2213753419977885646860) (lf 68723570810925) (lf 123709890863261) (lf 3227913)) (node (lf 125905692565637) (lf 141300197744829) (lf 1892455) (lf 3211601)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 11953940561512800755716) (lf 9076870067985174806694)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 4058562945784431820814) (lf 5436465223) (lf 2056419)) (node (lf 47832446984211) (lf 279253416822489110) (lf 15101255881) (lf 141304224768189)) (node (lf 6375858191) (lf 139100905971869) (lf 6376087639) (lf 3309861))) (node (node (node (lf 1105927) (lf 125353990062096) (lf 1105927) (lf 1105927)) (lf 468400752277372936) (lf 56630687948871) (lf 128108541542600)) (node (node (lf 6493974569610265067656) (lf 138551887888456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 13893165199) (lf 7852433461)) (node (lf 1319063) (lf 8254890043) (lf 14967087323) (lf 572022031244836926)) (node (lf 10805813393) (lf 8523341883) (lf 53332622835744) (lf 3227955))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 483375) (lf 468414498119122952) (lf 69826438291503)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 6107603027) (lf 7986667575)) (node (lf 119859250946194) (lf 35738222026781) (lf 53332555702301) (lf 141304157438144)) (node (lf 55528894275589) (lf 35738356260913) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 13490266249) (lf 116560312827956) (lf 13490266249) (lf 13490266249)) (lf 15906250925) (lf 7315529805) (lf 1007715)) (node (lf 14295408787) (lf 270245118056103956) (lf 14832804037) (lf 16980599003)) (node (lf 8117414157133615939732) (lf 95509714830349899919622172) (lf 139103053652125) (lf 3244303)) (node (lf 1026919682631049348) (lf 141300197728433) (lf 56631493189671) (lf 3195229)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 125907571875973) (lf 57731273498665)) (node (node (lf 9346855575561) (lf 123158187999296) (lf 9346855575561) (lf 9346855575561)) (lf 16040468655) (lf 7449731143) (lf 1859763)) (node (lf 47832446984199) (lf 531458844581478422) (lf 1745097) (lf 9445872513900345131228)) (node (lf 1318945) (lf 1564735) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 2617434119) (lf 139647641436176) (lf 2617434119) (lf 2617434119)) (lf 128104447402149) (lf 127007486189767) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 125358553464916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215908654132681342992) (lf 1712209) (lf 16443547861)) (node (lf 1220745) (lf 3959840795) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 123708011454621) (lf 8523341871) (lf 17248821457) (lf 3195197))) (node (node (node (lf 9740061023700435124228) (lf 105564391079976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532079) (lf 8560226109437932765320) (lf 140203773452495)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 11289668611578937106450) (lf 14698586323) (lf 16577781975)) (node (lf 51131384569883) (lf 68723570860061) (lf 68725718556701) (lf 3227907)) (node (lf 99517413531813) (lf 292768064666468384) (lf 4280131071041755185188) (lf 3342663))) (node (node (node (lf 95117487743109) (lf 1474612) (lf 95117487743109) (lf 95117487743109)) (lf 15906349229) (lf 7315628109) (lf 811059)) (node (lf 12147990677) (lf 522450545680875540) (lf 531476438915366982) (lf 2072701)) (node (lf 4228128795) (lf 139101174472891) (lf 9298167940976408625308) (lf 3227925)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 4353900032388126785574) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce0d183a907c5 0x13fa47ac43109fd 0xcb247bc4370b12 0xc32192c3250d2a) (w 0xe4c181c3030d1a 0xca2196c10903d6 0x79418148f985c2 0x1b9c39948fb8212)) (q (w 0x23fe36883bd11fb 0x5ca480c4d50a05 0x13ba481c27904f6 0x982482c70b0cf2) (w 0x1cca1e2c3c50796 0x117a483c6730cf2 0x19cc28049098c66 0x1a1c39245018a0e))) (q (q (w 0xe2418345078e52 0x17fc33f831c8e4b 0x242e21885008e53 0xcba486c59311fd) (w 0x9841e78741054a 0x243e28383850732 0x179e2f386890bd9 0x9641dd81fb0631)) (q (w 0x1d843c787a903b6 0x1c3ac875f0eb6 0x1a7c30745ed8da2 0x1b741e849118d2a) (w 0x55a489c73f0e8a 0xd1e0ba817b068e 0x140a48ac67b0635 0xc6a48bc6750d02)))) (q (q (q (w 0x246e08e891985a6 0x247635d86f50e3d 0x1c3a48fc4d509e1 0x47428249218dce) (w 0x17ea491c4d50dae 0x1d3439149258b8a 0x20843f149278dea 0x24ae37a87229253)) (q (w 0x24b61c586bd124d 0x1d2c37a83950e45 0x22bc28f88bc925f 0x148428e88aa9263) (w 0x146c46449319262 0x14844564933915e 0x1772499c9330a32 0x147c44d49358cfa))) (q (q (w 0x1b9c39749379132 0x24ee16982fc9273 0x13fc49ec6790e5d 0x13d635484f4927f) (w 0x148444f49418aa6 0x148446e49439132 0x1bd439049459172 0x24ae3a5892a928f)) (q (w 0x9824a4c6c50e61 0x41c425494b83be 0x1a54183494d9086 0x25461638260929f) (w 0xf9a49dc6ab1275 0x14844274953873e 0x19bc17b49559092 0x1b1439942f785fe))))) (q (q (q (q (w 0x21fc08388c285ff 0x1eb440087e88cdf 0xc1a4abc25908ce 0x129c49f495985ca) (w 0x77c18144a78942 0x25761cf832892b7 0x1af44afc38b0e45 0x9643b487ae92c3)) (q (w 0x258e36e83288f5f 0x13ca4b2c2170649 0xf141fd496789aa 0x25ae1c581df12d3) (w 0x1c8a4b6c67f0bb9 0x9824b7c3970d7a 0x40443b49718df2 0x98243bc94d01fe))) (q (q (w 0xba4007494d84e6 0x25d61cb830692e7 0x9824bbc2110649 0x7144394979879a) (w 0x17142ee497b90f2 0x6ec0dc889e92fb 0x260631e850692ff 0x1cca4b3c6a912cd)) (q (w 0x1a8419549838dda 0x1b7419549858d26 0x262634084f2930f 0x93a3d6c7ad04b1) (w 0x25ba4c5c6330436 0x25cc195498d8ae2 0x243c346871e931f 0xb1c0ef8250921f)))) (q (q (q (w 0x264e48385029323 0x25d24cac6e30655 0x3a4bac2e10d7a 0x266609289978242) (w 0xe44201499b912e 0xdc4387499d8372 0x2686358899f8ab2 0xfe24d1c3ab0631)) (q (w 0x268a4d2c2a10532 0x1a0417d49a38da2 0x119c4948814934f 0xec41f349298cb6) (w 0x26ae37a873e9353 0x1ea44d6c81d0ebd 0x9f432849af800e 0x9824d8c5e30bd2))) (q (q (w 0x1f924d9c383072a 0x26b62338007135a 0x1f924dac2d305f1 0x19dc2ed49b7903a) (w 0x1b3c2c584fe9373 0x26f632485e29377 0xc624dfc6490bc9 0xe6413049c185a6)) (q (w 0x1da43b349c3870a 0x13bc33e85d88ecf 0x271617386a28ed3 0x25d24acc0f912b1) (w 0x74411849c781f2 0x272e17382609393 0x1c2a4e6c10912e9 0x3ac27849cf8dce)))))) (q (q (q (q (q (w 0x17724e8c6b70aa6 0x22624e9c1d10c56 0x246a4eac8a10816 0x1bf4130491b8dae) (w 0x27661b283e893af 0x1a4edc40b09dd 0x1c3a3afc7610ebe 0x102c43d47618d5e)) (q (w 0xd943b049dd90ea 0x277e3d7881a8ec3 0x2786447840b110d 0xca24f1c47b0e15) (w 0xc124f2c21d1396 0x85413049e785c2 0x26be4d7825893d3 0xbea4f5c1ed13cd))) (q (q (w 0x1abc3b083650cf6 0x1ea63d482588ec3 0x1c2a4f6c67f0631 0x17624f7c4f10cf2) (w 0x1f9423349f18cee 0x27ce1bd82608fcb 0xe061c9838104c1 0x19e438749f5908e)) (q (w 0xbf24fcc4ef13ef 0xc1a4fdc6b71312 0x192c2f249fd84f2 0x280633d873293ff) (w 0x1a501c54f09dd 0x16d23acc75b0eb2 0x444280475b8aa6 0x281e20284ee940b)))) (q (q (q (w 0x282636b83a9063d 0xc5a505c6f50e81 0x277a18bc31f0cea 0x1ccc14a865b074a) (w 0x20405e431f8e5e 0x283e33d870e941b 0xb441944a1185f6 0x218c2c5886e9427)) (q (w 0x138417486a290c7 0x1adc2a9891e89c3 0x121c2674a1581d6 0x2702243c0bf016e) (w 0x6942da44cf8752 0x28664ea84ee942f 0x13fa50dc2a3016d 0xe1c4f94a1d8cf2))) (q (q (w 0x9e613c839a93e7 0xe6e2ce83b10e65 0xbf450fc67f0bb5 0xa8e151809a9443) (w 0x288e282867d0bf5 0x1c8434d82730609 0x157c2784a2584ee 0x51c0a48956944f)) (q (w 0x96c12e83d28293 0x28ae33082609453 0xff413a837d04c1 0x9cc1814a2d8802) (w 0xe341304a2f8806 0x1acc2794a3186fa 0x28d645089d51467 0x1c3a51bc5c50bf9))))) (q (q (q (q (w 0x28e635786e70abe 0x97417181f50609 0x144029832a9477 0x28fe25a8666947b) (w 0x290632a865712ad 0x183a521c67d0bfd 0x167447f4a458b92 0x100c1e38a3091ff)) (q (w 0x27742794a478802 0x88a524c44d09aa 0xc9c1948299024a 0x194c21586169497) (w 0x23442ce88f0949b 0xc1c1a28278949f 0x3fc18142798612 0x294e028861694a3))) (q (q (w 0xc1a52ac2990801 0x150c06f87230d36 0xc9a52bc4ef09e6 0x10c42ff4a59843a) (w 0x1a944904a5b8b8a 0x297e521850494bb 0x982530c42b0bfd 0x1b1447e4a638786)) (q (w 0xc9a533c59d14cb 0xc0a534c6dd0792 0x1832012c025004e 0x290c27f4a6b8ca6) (w 0x1a942784a6d8862 0x22ca537c55f09aa 0x22d2538c62d0c46 0x1412539c8cf0862)))) (q (q (q (w 0xa6c4a64a758862 0x29de0248612929b 0xc1c18682e31299 0x1aa4513430d8806) (w 0x29ee364890094f3 0x29ea53ec1510a81 0x1a5c3a04a7f8b3a 0xc12540c6d90c2e)) (q (w 0x184a541c6890d3e 0x1a7c1844a858db2 0xa7c2004a878d12 0x2a2e14f87409513) (w 0x1a546c3c50802 0x9dc2f547678ece 0x2a4602e845a951f 0x29561e38a55064d))) (q (q (w 0xcaa549c62911c1 0x29ec4684a958442 0x293e0888129149e 0xe6a54bc11d1125) (w 0xd141e94a998d9e 0x25e61e7897887a7 0x2a6e36081f10611 0x1d0454ec2a5064d)) (q (w 0x2a7e36e86f5079e 0xb8447c82a10655 0x29663708a588543 0x13fa550c6e111f1) (w 0xf4a551c0550856 0xc22552c8f90542 0x2409749fd93fa 0xe7c1924aa78016))))))) (q (q (q (q (q (q (w 0xaec41d4aa983f2 0x2ab621888a29557 0x23e2557c2990649 0x17142ff4ab192f2) (w 0x1b3c373839a9567 0xb8455283068737 0x2ac636e8ab0954b 0x23e252dc6d314b5)) (q (w 0x26ca55ac3c90dba 0x2da55bc2e1153e 0x98255cc0470096 0x29aa55dc38f06fe) (w 0x3ac5134a6b8856 0x97c1ce4a278d6e 0xa7c505439d84b6 0x1a6c3a04abd9576))) (q (q (w 0xf1c5578400957f 0x2b063298616955f 0x105c23389b70f9d 0x2b0e31688b4936f) (w 0xff2562c11d1129 0x1d1a186c38b061a 0x238a3a2c7450d1e 0x7d23a3c8b70816)) (q (w 0xa8a563c02b04f6 0x3fc392404b8096 0x1c9635e892e8547 0x26fa497c0671315) (w 0x1ae44ff498b8d72 0x27fe30e8a5a937f 0x23da47ac6d311e9 0x1ad44e948f78da6)))) (q (q (q (w 0x282608e8a0893a7 0x2792512c3951449 0x166425349e58dc2 0x296e3688732894f) (w 0x2af2564c559142d 0x1bd44874abd87ee 0x295e35e8a56921f 0x1a53ac6d314e9)) (q (w 0x1d7400347658eca 0x1e3b180068ebb 0x9623b1c7a504b1 0x1eac12c47a58f4e) (w 0x1e9e3db82de84b3 0xb7a3d5c7b905bd 0x1f8423342df8f76 0x1ee63f184668f6f))) (q (q (w 0x119a3ddc7e708cd 0x1fac23347e18fd2 0x1f8e40385c688cf 0x171a3f3c80b0b8d) (w 0x20242e347e9900a 0x171e40185c68fd7 0x1bca401c8230de5 0x20943794805904e)) (q (w 0x1e6e40f879a8de7 0x1d8a3ebc81f0fad 0x207c3db4763903e 0x171e40f85c68f6f) (w 0x1efa3c8c8210f21 0x20843fb47bf9042 0x201e410880e8fef 0x1e923aec8210eb9))))) (q (q (q (q (w 0x20843dc47a59042 0x1fa641087e88f73 0x1dfa3b7c81d0edd 0x20743c9477f903a) (w 0x1e7e40e879e8f27 0x1f6a3e7c81d0f9d 0x20743d347db903a 0x1f8e40e87e28f4f)) (q (w 0x1f423cac8170f29 0x205c00347d1902e 0x96640b8258800f 0x1dc23ddc8170f75) (w 0x20043bc47719002 0x1e0e40087828ef3 0x1f723e9c8010fa5 0x20043f847dd9002))) (q (q (w 0x1ff640087fc8fe3 0x1f823b2c8010ec9 0x1f2c3bd47e19002 0x1e663e587988ef7) (w 0x1e8a3c4c7cb0f11 0x1f2c3b947a38f96 0x1e163e587848ee7 0x1e323e3c7cb0f8d)) (q (w 0x1f2c3da478d8f96 0xb7e3e582de8f6b 0xc923e5c6bd1449 0x1b3c253480193ca) (w 0xfae1f58abc894f 0xbf2404c6dd121d 0x744510480b8cfe 0x1c5431e85ea901f)))) (q (q (q (w 0x20761d4891a902f 0xbe240fc1d10bbd 0x26ba410c1d112da 0xbec0e782d705aa) (w 0x9c0fa482385ee 0x208635a8820904b 0xc6a413c36307d1 0x27961d4890f823a)) (q (w 0x864510c6e10c25 0x193c13f8722944b 0x93413981f6957b 0x2b2e10d8633125e) (w 0xbea566c3bd1235 0x25e44b14acf85a6 0x2b4e1d883e295a3 0x3a56ac12512c5))) (q (q (w 0x2b4a07bc0f7020a 0x10c443e410586c6 0xaa41e84ad790ea 0xf4637a89ab0e86) (w 0x140426e84330ebd 0x165c3f04ad98a06 0x102c45c4adb8b36 0x4940074add91ca)) (q (w 0x2b860f2830895bf 0x221a571c6bd05c2 0x239a572c88f0c4e 0x85c0074ae78c36) (w 0x2af655e871e95d3 0x2bae35386ab10f5 0xbe2576c36b11e5 0x1002577c1d10d6a)))))) (q (q (q (q (q (w 0xfae55d83eb0796 0xff416282cb14c5 0xf1c2004a638806 0x2bce20284f895e3) (w 0x2da1f5c3eb07f9 0xc1257ac29b054e 0x28ec1718af7805e 0x1f2c14d82611477)) (q (w 0x2be6186840307fa 0x2bee1818ac702f5 0x1ab42ed86770e15 0x136426b89ac95fb) (w 0xc0c0e485dc95ff 0x13d427780df0cfa 0x9f43274b018d66 0x1c8c1828b03891e))) (q (q (w 0x2c1634786950e42 0xbea583c5810a25 0x9dc4b849899312 0x26ba4b8c5070e46) (w 0x1d0a584c1ff040a 0x1af457c4b0b8dea 0x9f40fa4af98716 0x1a6c1828307005e)) (q (w 0xc1a586c5070e46 0x98251dc2e31476 0x260a587c2cb058a 0x80c51b4b118b0a) (w 0x2c562c385b49627 0x1a0a58bc2db0635 0x37c2794b198b9e 0x2c762a28b149637)))) (q (q (q (w 0x16d258fc54509dd 0x83c1184b218b0a 0x2c9636d8b0a9647 0x1f0a593c5431301) (w 0x1524590425984b2 0x2ca61b383e89643 0x1cda595c2030bfd 0x1c8a596c3bd0b26)) (q (w 0x80418e4b2f891e 0x2cce3a68b0a9663 0x164c1dbc3b70e65 0x55c0bc4b358dde) (w 0xfe41e4875282f3 0x16442db4b378806 0x123401684269673 0x2cf616c86829677))) (q (q (w 0x1c3a59fc3ad07cd 0x2d0e1af8b418dd6 0x1cc25a2c6db0e91 0x1cda5a3c289051a) (w 0x251a5a4c289051a 0x20343234b4b8e9a 0x9a423b8b4d8f6e 0x2d461348b4c969f)) (q (w 0x2d4e15f87630f61 0x1fb25aac01d0bbd 0x2d662658b578f6e 0xc1a5adc2690c8d) (w 0x19fc2ff4b5d85c2 0xa24143831696bf 0x2d8e2e2868296c3 0x1da25b2c2670e29))))) (q (q (q (q (w 0x2d025b3c63f0822 0x1042ff4b6986b2 0xa341438a3696d7 0x1a9c2e285da96db) (w 0x13d42088afe96df 0x128c2fd4b7189e2 0xe2442b4b73893a 0xe2c5ae4b758716)) (q (w 0xfc5b54b778d7a 0x2de6239841496d7 0x17625bdc39f0631 0x5340cd4b7d8b8a) (w 0x2d560e98b5496ff 0x279a5c0c4c10fc9 0x177a5c1c6bd0716 0x1c8a5c2c47908fe))) (q (q (w 0x204a5c3c30b0d36 0x1bbc17f4b898f5e 0x1d344524b8b874a 0x2e3e4768b8d91de) (w 0x2e1a5c8c47f0bb1 0xd5c0b74b878d7a 0x2ace3638ab29727 0x1cba5cac6410bbd)) (q (w 0x2e5e2c785b70936 0x2e6632082670e19 0x174638085d10d05 0xf8a4f8c9f10e19) (w 0x2dfa5cdc3590746 0xa2c0cc4b7f8516 0x26e45cc4b9d8512 0x6c11a49b98c82)))) (q (q (q (w 0x2d961348b649733 0x29925cfc7570e85 0x1b8c47c4ba18b26 0x2e961cf87329747) (w 0x1da25d3c1c90bbd 0x24123b4c47308ee 0x19125d4c47308ee 0x196a5d5c7e11022)) (q (w 0xc8c2894bad9036 0x15442da4baf8e92 0x2ece374870e9763 0x2ed615782b50f59) (w 0x14d25dbc1f90469 0x135c2774bb982b6 0x1cdc33887349777 0x1cde40c865a8e6b))) (q (q (w 0x187c589849f0bfd 0x2c4e10186d50b8a 0x16d25dec2690bb5 0x29842894bbf8ab2) (w 0x163c2c287e094c3 0x2c7e26b8b1e8b0b 0x194c39a4bc18fc2 0x2cae36a8b2a9787)) (q (w 0x1d225e2c5430b69 0x1a6c1844bc7896a 0x2f2e0de84029793 0x2f36088842b0a25) (w 0x27e25e7c5511129 0xfa25e8cb0106a6 0x2bdc1834bd386d2 0x2f5613e872695ef)))))))) (q (q (q (q (q (q (q (w 0x5ea5ebc2a90cc9 0xe041834bd98106 0x12bc3334bdb8216 0x115424e85b697bb) (w 0xacc59f4bdf8982 0x2cfe5b683e68567 0x1ab4204863f0bb1 0x2ce62608b3897c3)) (q (w 0x20425b9cb730b6d 0x2f8e32284170fa6 0x2f96278826f003a 0x1ab431f84111209) (w 0xe9c1038318920b 0x82418e4be78daa 0x126c24b85fa97d3 0xc225b9cb7317d7))) (q (q (w 0xeb459f4bed8392 0x2f463568bd0967f 0x7625f7c211064d 0xd9438641d984da) (w 0x180c25a844a97e3 0x12cc288844897e7 0x16342da451180a2 0x15fc235857c97eb)) (q (w 0x2fc011808c8afb 0x6c43ad408d817a 0x2fde33c88f48aff 0x2fe60fc81110649) (w 0x28ba5fdc0ff060d 0x28be3a783c5070e 0x1d44186c6bd0619 0x2ffe2ce890097fb)))) (q (q (q (w 0xfaa600c6cf1201 0x2f421f5c3c90dba 0x1b8454a4bd18816 0x27c635689f0952b) (w 0x1d3c1e48aaf1459 0x300e2058456945b 0x140a53bc04714ed 0x164c5644c058222)) (q (w 0xfae3a683ea9593 0x1992603c74d1415 0x2a3451846038c06 0xb940074a8d871a) (w 0x302e2c68a7a9813 0x21a2606c11d14f5 0x1d6a607c8610c42 0x2a1c2f44c118b26))) (q (q (w 0x305636485029827 0x105a60bc11114f5 0x7d260cc7590f9a 0x37c48f41f593fa) (w 0x307604080c09837 0x10ea60dc6a91835 0x30140a14c1f893e 0x30860cf85b4980b)) (q (w 0x1cca611c64b0e4d 0xb2c1fc4c258dde 0x30a62c685b0984f 0xfe2615c6c3060d) (w 0x290c47a4c2d871a 0xe7c088832503f2 0x18843648a651216 0x154452e4a438862))))) (q (q (q (q (w 0x30c60318088985f 0x30ce0d5858d0b6d 0x2f424edc6b313b5 0x1e142334bd18c4e) (w 0x1a40a14c358982 0x1b3c47e4c3781fa 0x2a761548a9c9873 0x27fa61dc6d31201)) (q (w 0x29a261ec32703f2 0x2afe10e8661157e 0x12a2027c04f0445 0x2a744eb44a7894e) (w 0x12a64bc87450e86 0x27f261fc92d10d9 0xe4c4f54c4181be 0x31160848a9a9887))) (q (q (w 0xfa2623c40b09e9 0x2522624c36916ca 0x14bc27849498dce 0xd2c4a6452f8a4e) (w 0xc6a625c40307fa 0x15fa626c2d30d96 0x163450b4c4f8b16 0x1832629c55918a3)) (q (w 0x10fe36c865f087e 0xd1a62ac1e70605 0xd8c17d4085810a 0xe442834c5781d6) (w 0x1ae41c8872298b3 0x312c1814c5b8e9a 0x31762f084f89897 0x317e35d85750e4d)))) (q (q (q (w 0x1ae437a838f0e41 0x1cc0a14c618c96 0x31960d585b498c7 0x1d0a633c2bb07cd) (w 0x193a1a7c34f0696 0x6ac1f34c698916 0x2f5c3a14c6b8752 0x1ac417d4bd78e7e)) (q (w 0x1941274c6d85a6 0x2456365891498df 0x3724f2c6cb13c9 0x48c07a82e509ca) (w 0x31ce140865098e3 0x257a63ac5c90bd1 0x1bec2a0495f8ea2 0x12bc3a245418b3e))) (q (q (w 0x9fc3284c77895a 0x31e613989be8ca3 0x179a63dc36505f1 0x3fc0bb4c7d8392) (w 0x86c1264c7f8372 0x320e2a884ee9903 0x13fa642c1ab07c5 0x8641264c878b1a)) (q (w 0x322e0d983e89913 0xc92646c0df0285 0x7e42ff4c8f974a 0x324e1e483249923) (w 0xc2264ac2190655 0x41264bc1070d86 0x1b2427f41058346 0x326e0838b769933)))))) (q (q (q (q (q (w 0xc2264ec5430e4d 0xc2264fc2e10d82 0x328636081e701ea 0x83a651c33d07c1) (w 0x1fc43d04ca58f3e 0x79c64f4ca7899a 0x32ae0a783509953 0x3a656c9170639)) (q (w 0x3a657c0f50206 0x199a658c0f301fa 0xb8c1824cb3853e 0xb044a84cb583ce) (w 0x32de370832692a3 0x183265cc4d50a09 0x149c2334cbb8db2 0x1b844e24cbd88fe))) (q (q (w 0xed41dd8956938b 0xce01981f2997f 0x82a660c397108d 0x82e2fd85ff0526) (w 0x1d9a661c5c91449 0x27e2662c0e501da 0x18844734cc78aa2 0x1b5c48b831a9993)) (q (w 0x9fc1a282609997 0x267a666c7230e3e 0xdbc387499f8dce 0x131c0d485b6999f) (w 0x334e08189fc99a3 0x76a661c6311985 0x1d943c9811f1662 0x1c5266ac7ad0f52)))) (q (q (q (w 0x12f43324cd784da 0x335c17c42ab8556 0x1a6c52a4cd786de 0x1d3c1fe8a31151a) (w 0x1412546c6dd0792 0x336608f831d0086 0x1bca66dc4970875 0x135453a4cdd8fc2)) (q (w 0x33860818a9a99bf 0x13c2671c2750491 0x4345704c419882 0x27f45584ae18d86) (w 0x339e0d88bbe99cb 0x2b8a674c95312c5 0x8745224ae38206 0x247e354891e948b))) (q (q (w 0x285a675c553142d 0x33be2a98ced8b26 0x1c9a49ec93d0a05 0xd4c4794cf1978a) (w 0x33d6350830899e7 0x1c8267bc11d0639 0x26fa67cc56d0c9e 0x245452d4cfb83da)) (q (w 0x18242894915877a 0x11ec22a46098d46 0x33f60ef824a94b7 0x144a67fc48b0849) (w 0x1cba680c7490d32 0x1c32681c6e70b16 0xdec65a4d058c8a 0x113c2d84d078d82))))) (q (q (q (q (w 0x183c25a84489a13 0x343603281429a17 0x342c5124d0f824a 0x86c22086129a17) (w 0x344e17383269a23 0x260268ac42b1985 0xa043274d1786a6 0x5ec35c8d198926)) (q (w 0x148a68dc7230a0e 0x1f0a68ec14300ee 0x1f0e1bb84170fa2 0x1a0a68fc1c10801) (w 0x11d42b14d218dda 0x125c33c89ba9a47 0x1b845224b97972e 0x1b741e48c06948b))) (q (q (w 0x349e13b864e9a4b 0x2c9a559c61b1565 0x1b2c18e4b2786a6 0x34ae36589c09a53) (w 0x116a696c2ad1339 0x124c6394d2f88f6 0x31863a68c6098e7 0x257a621c6c11885)) (q (w 0xe2463f495f8d7a 0x32d63608cb498ff 0x207a596c6d11659 0x186c5b7481f8d6a) (w 0x24162ad890496df 0x267a159c1a70565 0x1d344b5499f8d62 0x2b2e0048aca92d7)))) (q (q (q (w 0x2c124c4c6b71311 0x1abc4fc4b058d0a 0x2d9e3578b6693f3 0x2f6a3b4c6b30ed1) (w 0x19b44fb4bdb8d86 0x27de35e8b0c8cdb 0x288a55fc6e1157d 0x6e45464a238da6)) (q (w 0x2c363648cb8951b 0x203a65cc6d719b1 0x1abc5d4480f8d6a 0x26e613289b89753) (w 0x2eba2e8c7070ba1 0x6fc51647078dc6 0x12a636e84a8945b 0x24f25d7c6d71959))) (q (q (w 0x1b7c304493d8d9e 0x2e7e36c8b9e8c13 0x184630886910c29 0x340a30ac2e51941) (w 0x19c5654ca18d9e 0x2b3e3558ace9597 0x1da25b3c55b16cd 0xf3c55f476988ea)) (q (w 0x2ea62ad8ba8957f 0x24ea4dcc6ad1371 0x77c5c14cad83a2 0x15142a7846699b3) (w 0x74435a85dc9a07 0x1a6462e4d318b8a 0x15d43918507170e 0x13e262ec10b072e))))))) (q (q (q (q (q (q (w 0x141c34c827d18d2 0x42c1cb896f170e 0x303a699c6bb0aea 0x2c9c40f4c0f94e2) (w 0x34d6313882113b6 0x141c68ccd1902f5 0x197c2d0873e9a6f 0xbea69cc6870d0a)) (q (w 0x2db41184d3b8d56 0x34fe3f386829a7b 0x10c408b83110ece 0x13fc2818c390866) (w 0x75c17e4d418da2 0x35163a589aa9a87 0x211a6a3c2030639 0x33146814d498ae2))) (q (q (w 0x352e35b89db09e6 0xc626a6c1031331 0x17f26a7c3310666 0x27b6146828913da) (w 0x17ea6a8c065001d 0x35562e28d538862 0x13fc22a84d315e5 0x1bd436e86a29aaf)) (q (w 0x19f433584f09ab3 0x19ae335880a9ab7 0x1bc40a581910685 0x19410b824c8297) (w 0x35762a185b89017 0x357e36d84e30a25 0x3586233854b09dd 0x358e08b82db0639)))) (q (q (q (w 0x278e2ad89e309dd 0x35963ac877d01dd 0x13326b3c26503b9 0x7d464b4d69856e) (w 0x22a0fac1070d86 0x22e27b80350922 0x108c4f982150c6d 0x924128808b09f2)) (q (w 0x1b436181c107ea 0x7941818389070e 0x2b84350851f020e 0xfd64ff88528117) (w 0x156426381af0b71 0x35ae152824889ef 0x50c57082e1154d 0x41c03685150116))) (q (q (w 0x35b621384f88117 0x234a6b7ca6511dd 0x23b26b8c5930b1a 0x16344674d6f9ade) (w 0x21540d285590b6a 0x238431388b49ae7 0x14546b988ec9aeb 0x35b26b9c3890716)) (q (w 0x35b62d3846b0a6e 0x35de36486cb1115 0xc1c1728c6f001d 0x35e616081070d86) (w 0xc1c1728213001d 0x1d226bdc6c3020e 0x16046b88d7d8cc2 0x35fe2da8d71078a))))) (q (q (q (q (w 0xfe409782a914a5 0x35f43a9412f8286 0x122c23487271ada 0x35fc2a184f9084e) (w 0x18dc097819f07e6 0xb046bd8d79048e 0x315428a851f0116 0x1a7c34d869516ba)) (q (w 0x1b0c18382e50d42 0x41c6b9830303be 0x77c18382e304c2 0x1b0c0838d730606) (w 0x4be4a884028117 0x16d42a189611add 0xfec1cf83c51ae2 0x1a6c097819f12a2))) (q (q (w 0xc0c0ef830705c6 0x145436181071ae6 0x35c42da408b8116 0x16741de8992825f) (w 0x22c46c4247823a 0x6940d488288117 0x1b64515861687e7 0x264e26388b4884f)) (q (w 0x294e08b811f1ac9 0x1cba6b6c3690e1d 0x10ea6b7c6ed0b2a 0x192c38f4d738fbe) (w 0x16dc23a85b49af3 0x35f629b85a69af7 0x28026bfc4c112ad 0x85c12746758cea)))) (q (q (q (w 0x1e841064a0180ca 0x1eec3fd4d818eca 0x3212691cd231b07 0xae44ab4d858762) (w 0x361e2db8d7b16b2 0x140a6c4c0950335 0x18c43074d8b8236 0x119a6c6c5c90432)) (q (w 0x11ec3234d8f998a 0x1ad42e28d310bb6 0x1d643b54d9183a2 0x76c3b287969b27) (w 0x1eb43c38b7e9b2b 0x1cd25bfc7650ebe 0x14ac66e4d978b32 0x1cd25b8c68316e2))) (q (q (w 0x337634188030b16 0x2ed26ccc4971359 0x366e1f183e90742 0x367618e867f0bf9) (w 0x367e12780270495 0x1a7c34a86330c1d 0xa0413f817a9b43 0x36964f486109b47)) (q (w 0x1a8434981290651 0xbec00d8d949b4f 0x1fc05b4da985f2 0x13fa6d5c069161e) (w 0x36b63628599085a 0x10c42198cc50fcd 0x86c22386129b5f 0x3146b24db18dbe)))))) (q (q (q (q (q (w 0x16242c187e49b67 0x36de3678b109b6b 0x272a6dcc28d0cb5 0x272e1928ad10422) (w 0x28462af80eb1421 0x315a6ddc9790e91 0x101c4d64c578d6e 0x32563708c949b7b)) (q (w 0x13d26dfc55118c9 0x7e43074dc181d6 0x37163708d8c9b87 0x18326e3c55109e1) (w 0x10ea6e4c60f00a6 0xcaa6e5c7e50fb6 0x80c18c4dcd8252 0x374610182369b9f))) (q (q (w 0x1b1c6e7c2d31b9d 0x37562a985b89ba7 0x13c1944dd7835e 0x1b24123404f864e) (w 0x35ce3b38d72848f 0x2816197842b1409 0xce2f280330bc5 0x140a6ecc0fd0285)) (q (w 0x1b646034ddb822e 0xb8435e83089bbb 0x378608e85009bbf 0x7d26f1c0f3001d) (w 0x19d418c41f585c2 0x379e17a84f49bcb 0x1d9a6f4c3a712ad 0x37b62338deb822a)))) (q (q (q (w 0xc5a6f7c2e1064d 0xb444f244fd89fa 0x9ac13785da9be3 0x37d609483249be7) (w 0x37de1aa83610f5d 0x1b341018b5f1345 0x2d7e3b387de9347 0x8e26fcc40b1a61)) (q (w 0x364c0304dfb839e 0x10e408f8a5e9b27 0x1ba42a5870a94bf 0x37fe58482309bfb) (w 0x1b344d184fd1bc9 0x112a27ec2030756 0x1b9c38649a380a6 0x380e0e482f69c03))) (q (q (w 0x2f42026c04d0895 0x162c5214e058aa2 0x17740ec85d89487 0x381e16a82f883b3) (w 0x1cba704c2d90631 0x2eea705c58f0caa 0x8d2706c40b0a96 0xad411c4e0f8bf2)) (q (w 0x2d5c2664e11839a 0x74c20985dc96af 0x81421c8ab29c27 0x385e00d85dc9c2b) (w 0x1d7a70cc3311291 0x2eba70dc7a90402 0x149c3854e1d8406 0xd743864e1f8dd2))))) (q (q (q (q (w 0xb541a14e218dd6 0x38962a785b89c47 0x1e72713c0430ecd 0x127422a4e298f4a) (w 0x38a41064e2b8932 0xebc1d287ac9c53 0x38b626a89e2874b 0x127c2334e2f8d4a)) (q (w 0x1d442b88c589c63 0x38ce07f8d1c98b3 0x17f271ac40b1041 0x126c4ab4e378cee) (w 0x38ee0368dd89c73 0x279271ec2011ac9 0x38fe2c6811d122e 0x2eba605c11d1815))) (q (q (w 0xa542fe4baf823a 0x8a417c4e41851e 0xb4c1f08e439382 0x102c33589d29c8b) (w 0x102c49a466b83a2 0x274e3508512926b 0x2742633c1b318cd 0x8da723cc570d02)) (q (w 0x392621d803b0086 0x392e1f483670749 0x13fc726c0411b65 0x393e26a86c914f6) (w 0x3bc72480c51619 0x119c3f287850fb6 0x4c0e982389ca3 0xf9c0b083e09ca7)))) (q (q (q (w 0x2d7e5af8cda9cab 0x365a72bc11f0ecd 0x105c4db87d3074a 0xce419983e09cb3) (w 0x2e442774e5b8f56 0x127c32e4b918822 0x2dbc1148a371566 0x2db4409881b16b6)) (q (w 0x1f5420b8d6096db 0x397629586829ac3 0x28dc11881cd1481 0x1eec3fd85609cbf) (w 0x398e23285609cc3 0x2eca732ccdb09fd 0x1f925d9c6a90a96 0x35ec2da84970a8a))) (q (q (w 0x135436485b709fe 0x119c706843a9ccf 0x39ae3b38e698fbe 0x26b2736c41109dd) (w 0x3302737c2031ac6 0x2ad44234cc18716 0x1eaa738c859108a 0xa1c1074e738672)) (q (w 0x11ba73ac2350472 0xff22b3c5670ade 0x12743db456f8e9e 0x39e602182349cef) (w 0x39ee1c5875113ed 0x158273ec6c91add 0x9543d54e7f8fea 0x1b943974e8183ba))))))))) (q (q (q (q (q (q (q (q (w 0x1bac6824e838e4e 0x1edc4ab880d1d0b 0x1bac3864e878a96 0x8dc129820e9d13) (w 0x3a2e73a8d6703ba 0x119c746c7a31ce9 0x2232747c5f9093e 0x3a1c73f4e918e9e)) (q (w 0xd647424e938f6e 0xf8c19a81989d0b 0xabc5da80950746 0x3a5e37986829d2b) (w 0x1d943ce87971d15 0x359c11a4e998eba 0x35cc3cb82031ba2 0x24b444b4e9b8eca))) (q (q (w 0xf242b74e9d912a 0x23544728389037e 0x8da2b7c851111e 0x306274fc2351ace) (w 0x23aa750c01708a2 0x3a8e19586e10dba 0x392e5da8e4b07cd 0xd8c17b4ea59716)) (q (w 0x96612c83769d4f 0x17e439a4ea984ce 0x3ab62fc8e749d57 0x3abe49c849f12ad) (w 0x1eaa758c43712ad 0x38b42334eb38eca 0x3ad62ca85990dce 0x128c3ce85fb1ce9)))) (q (q (q (w 0x8e414389570f4a 0x75417b4eb7846a 0x14ac7184eb986c2 0x38c61d282ff0e6a) (w 0xa547574ebb8eca 0xdda757c93914ca 0x2a644a14ebd84a6 0xe9275fc40b0a56)) (q (w 0x59403083e11c22 0x1dcc5da8ea5035a 0x3b065c584670fc2 0x1b8447c839f1b2d) (w 0x10dc451849f110a 0x3b0e26a86c909fe 0x1eb40e68bbd0461 0x19dc37783150776))) (q (q (w 0x127c761872f1b2e 0x4543b2876708ce 0x13fc02081110d52 0x2ef620984d50d92) (w 0x39fe3db8ec11cfd 0x83c760c1cd0461 0x2e2c3d08e31176a 0x127c1d88d969c63)) (q (w 0x11e45de8e7f9cfe 0x135436484ff0082 0x2ef6205841314f6 0x1f6c0678b630875) (w 0x127c23387e50ece 0x3b0e02089390dce 0x3b0c5de8e7f10e5 0x10427884791d7e))))) (q (q (q (q (w 0x104c53d86c909fe 0x1aa426a84f30816 0x1d9c5b68e5a977b 0x171434180cf0eca) (w 0x39fe1bc83e09cb7 0x83c12b8253051e 0x39d403082bb0462 0x1efc3d187730ba6)) (q (w 0x33c3ec87df0d06 0x10472d8d730876 0x11e436484ff1cb7 0x8c40e68e7e9d7f) (w 0x1a0c18882d9176a 0x35cc3e285c50406 0x250c75f81170eca 0x39fe36484ff0082))) (q (q (w 0x3afe43c852113b9 0x14ac2a6854b1cfd 0x29ec26a86a908ca 0x28da73fc40b0826) (w 0x2d4432e8b6f0452 0x13c423c8dec96a3 0x135427984130082 0x1c945584ec58d52)) (q (w 0x229c44288a91d8f 0x1c9455888929d93 0x2ed41ef4ecb91de 0x68c0cd814702be) (w 0x1d641cf87f50ac2 0x1b6408a88f90eca 0x3b2c47488f1112a 0x11e42a181111d92)))) (q (q (q (w 0x135436484ff0082 0x303473f841314f6 0x39fc76284370942 0x2ef435484f109e6) (w 0x135436484ff14f6 0x3b3607a800e9d97 0x3a8c66989fd0442 0x235c46e82e11562)) (q (w 0x3b3e606888c99a7 0x3b2c46d86bd19a6 0x29ec0888ec5086e 0x2ef473f86c909fe) (w 0x135435484f109e6 0xe4c57d4cd390fe 0x2ac40dd80ff1cff 0x23bc29088871092))) (q (q (w 0x102c2e685430222 0x236443f8a7b181a 0x13c45de8cd314de 0x2ef635484d509e6) (w 0x39ec669c5210e8d 0x21fc2e688d91d8b 0x3fc1c48afa9d97 0x3b446068e709da3)) (q (w 0x3b42769c3d5038a 0xf54769884f12fe 0x152c7618ebf1da7 0x4445de8ecb14de) (w 0x150c36484ff14f6 0x104c2e684f108f2 0x1aa426a84f30816 0x10ec2fa8682977b)))))) (q (q (q (q (q (w 0x3afe232852b1ade 0x3a9474581ad00c1 0x3afc4db8561086e 0x1f5c3cc87730ff2) (w 0x1f543e987cf0f36 0x306420b80cf0f9a 0x1b2427f804108f2 0x1e3c3cf8e8a835b)) (q (w 0x30623ebc7b70fca 0x45c74547f9822a 0x119c3cc87a30ece 0x10b422884311d87) (w 0x10c46a08e8a9d97 0x1e6437389b708a2 0x372a6a0c4670f46 0x103400b801f1c1e))) (q (q (w 0x152c49c849f1a82 0x3b5e07f89749dab 0x3b6634183131d3d 0x1d9c3b287e70f2e) (w 0x211c76b8885022e 0x21cc26a852b0a9a 0x10b422884311d86 0x10423c88a70ff2)) (q (w 0x1e3c3d18e8a9d87 0x6b276dc5c70fce 0x10423c8c19022e 0x14ac76586c909fe) (w 0x13fc02084791532 0x29ec3548ec30d92 0x6b626a86c909fe 0xe7c3708eab1145)))) (q (q (q (w 0x7e417083250656 0x18bc5e186109d87 0x221418a82031146 0x21cc45088991d86) (w 0x1b2427f842b0222 0x3ac25e1c1f909aa 0x1ea43d3820f1d7e 0x1cd23d3c7a50f3a)) (q (w 0x1e9c1d584fd183e 0x2e2c15a8bb50fba 0x8e411a82871786 0xc2068017003e) (w 0x10423c86a9035a 0x29ec26a86c909fe 0x10423c86a91daa 0x29ec26a86c909fe))) (q (q (w 0x10423c87f8835b 0x1a0c29587d68f4f 0x1f5e74c80cf1db6 0x1f9c3cb852b1db1) (w 0x1d9c3b284671787 0x114421887d7022e 0x11e426a87a7085a 0x4747644c1f8082)) (q (w 0x3ac60888873113e 0xb4447789871125 0x66a75fc52b0d06 0x2540d181490746) (w 0x255c3fa877b0ac2 0x1f9a761c7b708ce 0x3a3611a85f71d1a 0x68c1d181470335))))) (q (q (q (q (w 0x1e743fb87a50ac2 0x3b0c25084371cea 0x44426a8e8d1d7e 0x8d40fc82870082) (w 0x51e11c82b50576 0x10ec34187dd0fd5 0x51a3fbc4650a56 0x5c00f8eb1181a)) (q (w 0x150c53d86a9183e 0x135436484ff08f2 0xb846724147835a 0x39c444286c101fe) (w 0x307e43988a11152 0x152c4ab83591d25 0x3a4e1ac8e8899cb 0x1e744038e850f49))) (q (q (w 0xad467284371cea 0x7c11c8235050e 0x1f5a3d2c479002e 0x1e9c21684510862) (w 0x1b243548c1f0f4a 0x10423c811109aa 0x306400f82348f4b 0x1e9e75084310406)) (q (w 0x201e206842d1359 0x51c5378c0d0f49 0x1aa427884f3035a 0x29ec26a86c909fe) (w 0x17dc74f4147977a 0x14ac3ea86830f32 0x30644db8417019e 0x22520d6c04108f2)))) (q (q (q (w 0x100c1c589f3155e 0x1e943a888ec8f4b 0xab443f88d9038a 0x6b43d2c01f0472) (w 0x10c453d81110d52 0x135436484ff086e 0x1a0c2fa8e7c835b 0x3a844db80cf0a56)) (q (w 0x10c421b81ad002e 0x13fc02084790d52 0x6b653d84d50d92 0x1f543cd87991d15) (w 0x1e963d284170f9a 0x1e94206842d0fad 0x44426a86c90d52 0x3a823d2c04108f2))) (q (q (w 0x6b43d28e7d822a 0x1b2427f804108f2 0x365a0d6ca7b09aa 0xc4c3fb8dcb093e) (w 0x306400f8235062a 0x45c3d38ea10d92 0x2f0a3d2c4790082 0x103440387670eca)) (q (w 0x45c3d38ea109aa 0x1e943fbc4790082 0x1b2427f86a9035a 0x257a0d6ca7b09aa) (w 0xcac46e88f10d1e 0x1e9674e82e1156a 0x1e944418c9310e1 0x1e3c08a87588f4b))))))) (q (q (q (q (q (q (w 0x8dc11a801f1ace 0x1e940fc8e7d0082 0x10423c85430222 0xe2c3a8840292bf) (w 0x6b4606895e9787 0x29ec26a86c909fe 0x7c707843a835b 0x1f946a087db081a)) (q (w 0x1043548939093e 0x29ec26a86c909fe 0x2d74748889692bf 0x31fc1c486c11896) (w 0x39c42b7897f01fe 0x28b4421456f87aa 0x15bc43c888310e2 0x18bc2e48a848adf))) (q (q (w 0x257c606856e945b 0x29ec23c85430222 0x15ba4afc1ad0a96 0x26dc08b849f1272) (w 0x257c00b84511d42 0x51c0d68a6f0a96 0x13cc23c85430222 0x13fc02086a909e2)) (q (w 0x2ef453d84d50d92 0x6b63b38eba828f 0x229c4238ed71109 0x16dc1ed8d9692bf) (w 0xabc4ab8497093e 0x7fc4ab4a859716 0x32943d44bbd886e 0x372c24f8d97075e)))) (q (q (q (w 0x38445428237177a 0x8d2652c95f1716 0xed418a87ad039a 0x340c24f8d970776) (w 0x329408b87670eca 0x135436484ff0082 0x154c2a8854514f6 0x2a1615a8a84994b)) (q (w 0x1dcc6f98c8b00c1 0x10dc72f8d03177a 0x151436486a90b8a 0x1dcc3b88e309917) (w 0x365c0d983af00c2 0x372c24b849f0b6e 0x257c5c58a851916 0x135436484ff0082))) (q (q (w 0x154c2a8854514f6 0x3b043d441b3994a 0x29c1dd83b5062a 0x125c24f85b71b2e) (w 0x364c3b3875f1a06 0x10465281b3022e 0x29ec26a86c909fe 0x102c209847910fe)) (q (w 0x372c40c8b508367 0x225a3b8c2af0fc2 0x30ca3b9c8591dae 0x1b243b88a85892e) (w 0x1bcc19b8ca28ee3 0x1dc454287e11cb6 0x1bce02086c912be 0x1bca3b8c3370d05))))) (q (q (q (q (w 0x13fc23c86a9181a 0x151453d84d50d92 0x102c20985530aa2 0x1f5a0d9c87f0366) (w 0x103421684510fee 0x10423c84d511ea 0x8d418a8d968de7 0x30646e5801f093e)) (q (w 0x10408b87a71d42 0x1fde4af88728faf 0x30cc11c82bb0995 0x26dc3f68017003e) (w 0x2d462a284790f6e 0x28b44734c8b950a 0x2292516c8e1116a 0x1aa40d986f31916))) (q (q (w 0x29ec26a86c909fe 0x1046f58d028367 0x211455088529917 0x365c0cf839f1da2) (w 0x23dc24b849f0b6e 0x135427f81111916 0x328e2e685530a86 0xfe43d482ad1d81)) (q (w 0xe7c1da83bb062a 0x127c2db8d97033e 0x1d9c3af8d03092e 0x1045ba8ca3022e) (w 0x154c2a884d509fe 0x1a3413b8e829947 0xe7c19483f91002 0x127c43e8d970dc2)))) (q (q (q (w 0x4444388c8b11ee 0x6e42a184d509fe 0x22042a988430722 0x1b246518c0d0aa2) (w 0x6e47684c8b94f6 0x32961e483289947 0x328c42b892d10b1 0x329460688709a83)) (q (w 0xe4439186850d1a 0x220c42186f50e9a 0x104c6458d411102 0x29ec2a181110b9a) (w 0x322e0d985530aa2 0x1fe627f80410ff1 0xfe419281b91089 0x127c2fc8dca9bd7))) (q (q (w 0x7e46f5839f0e6a 0x7c11c8235055a 0x4445ba87f9002e 0x21fc27f80410fae) (w 0xb8415147d78d92 0x30341ea8e711d3a 0x150c0888d410d82 0x1fe62a9855114f6)) (q (w 0x21ec42186f518b5 0x1f5c3fc88811106 0x1aa40d98c8b0de6 0x135436484ff14f6) (w 0x15442a284790a86 0x13c427981470aa6 0x257a0a3c4d50d52 0x2ad444a41b39a82)))))) (q (q (q (q (q (w 0x88430946f391e2 0x1b945d283288faf 0xf1c13047f98d1e 0x316e1948ba58786) (w 0x141c5c3863d174d 0x15342ae89ac970f 0x4c5cc4ba781d2 0x322e60688849733)) (q (w 0x37ae009801b0471 0x37ac15a89df1b71 0x127c1498ba71c9e 0x13f41d587351bca) (w 0x135427f8041018a 0x13f65c586c914f6 0x2e9c37084371145 0x37c442895f154a))) (q (q (w 0x44460686bd0dfe 0x13fc0208147018a 0x1cac53d84d50d92 0x1e8418a8eac92bf) (w 0x4c00d87e1046a 0x24e45328e4f093e 0x229c2af855b0a96 0x13fc020814712be)) (q (w 0x257e53d84d50d92 0x1e7c73a83b11d55 0x8d415782b50f52 0x104009801b1bd6) (w 0x58c0b58ad293bf 0x2e2c27e89df1b66 0x13fc020814712be 0x13f653d84d50d92)))) (q (q (q (w 0x261c009801b176d 0x22142af82e11c9e 0x29ec08885431d92 0x257e44f8c0d1152) (w 0x2234422874b1319 0xb844c34bb78dea 0x38463b98bb71c1f 0x38c644a8e0f11e1)) (q (w 0x10dc2fb8e1319c9 0x156c0fc82e11d46 0x10b45ab845a9cb7 0x38c472d88929cbf) (w 0xabc15a81f91c22 0x4c00d8deb046a 0x29ec08886a91c9e 0x384626a86c909fe))) (q (q (w 0x2ed411b80b100c1 0x66c1d683a3041e 0x125c250842d086e 0x1d943b6879d174e) (w 0x58c0b4815d0eba 0x1040628e1101d2 0x29ec26a86c909fe 0x13f44af8c0d02bb)) (q (w 0x383c4494169828e 0x44471881110ee6 0x21143a8899c89fb 0x2b0446b4e11911a) (w 0x1d4434a869f0e6a 0xc541018a57060e 0x1af41c58b771c22 0x1b2427f842b0d52))))) (q (q (q (q (w 0x2d72560c1f909aa 0x22546518e118d82 0x24e25bacb7510ae 0x2dd42ad854b1d1e) (w 0x8d4020854301be 0x51c72780130036 0x29ec26a84ff05da 0xab45608c0d0d92)) (q (w 0x4c00d8deb046a 0x51c27680df1c9e 0x2b06176816914f6 0xe2c52b875111b1) (w 0x295e26a84ed0d52 0x10b472dc521116d 0x157c52b88db174e 0x31427f80411582))) (q (q (w 0x13543648a7b02d2 0x3a920b4c2ed028e 0x10c44a14a578346 0x221455286e11146) (w 0x44452b86bd0e56 0x1b2427f80410eca 0x13bc22889429583 0x135436484ff0d52)) (q (w 0x3a0e20384669cfb 0x31406f8c0d1581 0x5a4277801d1b66 0x29ec26a84ff0082) (w 0x1aa436482ed028e 0x3a1614a87a89583 0x24e45328b4306e6 0x295c4538e8f9472)))) (q (q (q (w 0x1043b2875f0d52 0x29ec26a86c909fe 0x13bc00e8db31582 0x51c06286a902d2) (w 0x1b2427f804105da 0x2ff2560ca7b09aa 0x3a465bb888d038a 0x3a42752c2b10f51)) (q (w 0xbb40a380df181a 0x24e445b4eab9582 0x8a473a84310bf2 0x273c3a34ead8d92) (w 0x8d474f85cd0bae 0x50c29080571d5a 0x1aa42778111038a 0x135436484ff0082))) (q (q (w 0x2d947424ead94f6 0x3a1649c8a651686 0x1b243548ead11b6 0x2b1464f87469d5b) (w 0x72418183531472 0x50c29080570472 0x236a758c111038a 0x3ab47588e8f9d1e)) (q (w 0x1e7435484ef05da 0x1d7c3b287970eba 0x135436484ff0082 0xc544c14ead94f6) (w 0x102c2038e9f100e 0x13fc02087650f2e 0x3ac653d84d50d92 0x13bc7588e85116d)))))))) (q (q (q (q (q (q (q (w 0x13fc020875f0d52 0x3a1653d84d50d92 0x22dc11b831514c9 0x148402b8eb11d0a) (w 0x29ec08881c50286 0x3a3c35484d509de 0x1d7c5608eab1d5a 0x13fc00e80411b66)) (q (w 0x1aa453d80c509de 0x51c06f84d50d92 0xbda0b4c16905da 0x19d2560c1cb06c2) (w 0xbf417b823907ae 0x1ea2742c017003e 0xbd41b082310526 0x2ed41d883e10e6a))) (q (q (w 0x3b4072875f0eca 0x11e474281ac9d1f 0x6b635484f31582 0x277c6d9876514ad) (w 0x30345c580c50082 0x13fc0b4814710e6 0x277e53d84d50d92 0x295e0e5826705ed)) (q (w 0x1ea21dbc6ef076d 0x119a742ca571692 0x1cd4399849f0dda 0x19fc6f98ea09d57) (w 0x72c17e82f70472 0x3a1475583bf0f52 0x9a411c4e85876e 0x13cc23c8e849d5b)))) (q (q (q (w 0x1d9c3af86a909e2 0x135436484ff0082 0x1ebc7554e8594f6 0x398275dc2af07ae) (w 0xbfc39a86ed093e 0x10c410782369d7f 0x1f4c3cf841708a2 0x3afc1d783a50f52)) (q (w 0xebe5c58c571d76 0x3aee53d81151d09 0x17b440383b51305 0x24ec0e881cb1832) (w 0x13fc02082d3022e 0x13cc23c8a7b0d92 0x260e26a86a909e2 0x3aec00181ad1149))) (q (q (w 0x13fc02086a909e2 0x3b063648a7b09aa 0x177c410826f06ed 0x22945c58e8e9d87) (w 0x135436484ff0082 0x3482760cec114f6 0x102c20388071b5e 0x277a690c0e509aa)) (q (w 0x102c74c4ec19d82 0x34b46f54ecb803a 0x13bc5d38e4f1086 0x21d421684311d96) (w 0x1aa40a1852100ae 0x1b2427f80410222 0x29ec06280df09aa 0x11447584d2d8ea2))))) (q (q (q (q (w 0x3ac626a86c909fe 0x21e44bd8c0d1a59 0x3b041ea8169028e 0x3b4613786469a5b) (w 0x3b560e8880f05ee 0x260e49d81cf1305 0x224c347869b18b5 0x238435c864b0e46)) (q (w 0xd4c76cc7510a0e 0x3aec0e7841305ee 0x150c2798a7b0222 0x260c26a86a909e2) (w 0x3b760e281429db7 0x10dc2fc8d6f08cd 0x3b7402b8e75046a 0x20826b7c6c90822))) (q (q (w 0x2c9e277881f164e 0x135435481d11ade 0x15c476c4d6f8ea2 0x3ac76cc8550722) (w 0x3b43ae879d1ade 0x10406f8cc501ca 0x44426a86c909fe 0x10c473a4d6f94f6)) (q (w 0x3b6a770c4511dbf 0x2c46c94d6f9ade 0x34d62058d349db7 0x17b2771c3b51849) (w 0x35ba2f6c2d30396 0x34b66968ec1181a 0x104c17e82d71d09 0x1aa426a84f303a2)))) (q (q (q (w 0x17b60e885ec9adf 0x3a62696cd2d11b1 0x8d4218801b1cd6 0x148402b81f910ea) (w 0x37c4388143064a 0x39ac3f34ec1838a 0x1a0c2fa8b990ece 0x127c76083150622)) (q (w 0x299449c89e3073e 0x220406289df0dce 0x5a4354814710f2 0x1b2427f80410222) (w 0x5a66968a7b09aa 0x13fc02083af114d 0x13c4279847914f6 0x1aa417d86c909aa))) (q (q (w 0x152c1ae8eae875f 0x3a1416b82fb075e 0x13fc0e781d10396 0x1aa427884f308f2) (w 0x3aba1d7c6c909aa 0x6b4453854b06de 0xbf417b82d705aa 0x1b2427f8041075e)) (q (w 0x13c4279847914f6 0xdda1d7c4d50d52 0x17e45de89390a9a 0x1d8c3cf87bd1cea) (w 0xb541438a570f52 0xbf417b82350472 0x13fc02081cf002e 0x13cc23c8a7b0d92)))))) (q (q (q (q (q (w 0x277e26a86a909e2 0xebe1d783d51d76 0x127c3f2854b0a69 0x299449c89e3031a) (w 0x3a3c4538e6b8dce 0x3943af86a9076e 0x1f92747c04101da 0x116c34184750dda)) (q (w 0x10b46908daf09de 0x50c2908057116e 0x37c26a88db038a 0x3aee07680e50ebe) (w 0x2ecc1db89e31d5d 0xbcc17a8ebb0dce 0x44435481d10396 0x13fc1d78e8f0082))) (q (q (w 0x278e36484d514f6 0x148402b8edf116d 0x39ac46d81c50286 0x1d743ce8e8f13c6) (w 0x37c07680e50ebe 0x10408886a9075e 0x1b2453d84d509fe 0xdbc1dd87a8875f)) (q (w 0x30341d749e394ca 0x1f820b4cd2d02d2 0x19d43978e73093e 0x1e7c73a43af8cf6) (w 0x34b611a87a9177a 0x1cd4735c1830b6d 0x23dc47a85f916b2 0x3aac24b8e6a9ce7)))) (q (q (q (w 0x1e743d187b91cd7 0x34b415b8e731cea 0x2c7c5a4854f076e 0x6c6f5823509de) (w 0x33ac7278013003a 0x1b2435484ff0082 0x132a739ca7b09aa 0x6bc758849708e6)) (q (w 0x1d6c3f984ef0b62 0x1046d987670aa6 0x135436486a909fe 0x3a3e7398a7b018a) (w 0x127c3f088191b71 0xc54101854f0e6a 0x37ac11a84ef163e 0x3a3c009801d0036))) (q (q (w 0x13fc53d81471ce6 0x5a436486a909aa 0x23dc47a89b69ce7 0x1bbc19887329d1f) (w 0xe9414987349d5f 0x11445a48377046e 0x372c3f089570f8e 0x15442a785451a06)) (q (w 0x39643e14eb19d5e 0x3abc758849f085a 0x3a1416b82fb1d1e 0x13fc02081cf0396) (w 0x151427989d114f6 0x13c42a88d6f0a9e 0x1f0e36486a909aa 0xb5c0d689df1d09))))) (q (q (q (q (w 0x10427887c305fa 0x135436486a909fe 0x39ac68141ad94f6 0x11cc75547c38a9e) (w 0x13bc2da85b10306 0x1040d68cc50f86 0x135436486a909fe 0x99c11841ad94f6)) (q (w 0xc561d5831506ee 0x1cd40fd849f0cb5 0x278c18a8dcf1382 0x1f0477185ed05f2) (w 0x3b4662875f1036 0x6b416981171306 0x13fc0208e7313a2 0x29ec26a86c90d52))) (q (q (w 0x2dd4440416982d2 0x270c49588d8835b 0x238435c88ef10aa 0x2ed41d683e0862b) (w 0x1a0c16a82ef0f52 0x10c440387eb0a56 0x7443af87651832 0x10423c84d5039e)) (q (w 0x3b846c982389307 0x1ea43ce8bb50566 0x1043af875d0eca 0x11942968d8893bf) (w 0xf5c1ee8d2d0ef2 0x8e41438bb50576 0xb544ef8017046a 0x2b044c182fd05ee)))) (q (q (q (w 0x32921ebc04108f2 0x225445383dd8dba 0x1ea4142831511e2 0x152c34182d105aa) (w 0x201c3f5852b0a9a 0x1d7c3b28c190862 0x13540e781d10396 0x191a18ac4790a86)) (q (w 0x30644078df30e12 0x1d74409879d1dc2 0x13c427984790ece 0x135436484ff0082) (w 0xbf433f82f714f6 0x152c1bb44658d52 0x1d8c69687bd0a9a 0x8d411c8a57050e))) (q (q (w 0xbdc16a8465002e 0x4441eb831505fa 0x1aa427884f308f2 0x135436484ff0082) (w 0x10b420b431594f6 0x1fd43fd87b70fa2 0x1faa232c4790ac2 0x1de621684310fc2)) (q (w 0x26dc3e684370b8d 0x1c143418779082e 0x2c23dec47908ca 0x260e11b80610992) (w 0x10b43bc87e11d2d 0x29ec08a831493c7 0xf7a18ac169028e 0x8dc1d68d93034e))))))) (q (q (q (q (q (q (w 0x1d943af8bb50f52 0x2dd41d1834296eb 0x1a0c6d787eb0bee 0x1d9426a852b0a5a) (w 0x72c0e880ed01ca 0x2dd26b7c2f505e6 0x14ac4024b759612 0x373e17c868306aa)) (q (w 0x221272cc6dd065d 0x1f92735c8450722 0x3962739c55b0a96 0xadc7524e8592f2) (w 0x23642b88854856f 0x2ed41388b749d2f 0x3a963b282d505e2 0x22826a4cd49113d))) (q (q (w 0x223c46a8851151a 0x3aee0da8d889d63 0x396672c83c91cf9 0x39f64468edd1109) (w 0x1aa417c82d11cb1 0x7e411c8a7b0222 0x364c11a4e598462 0x1d7c3d482b7050e)) (q (w 0x381e1ae8e069d83 0x95c19b8b63041d 0x3b766c98e7496c7 0x3b7e1d183ad0f51) (w 0x2441488d93046d 0xd5c0ad87a90336 0x1d7c76f81a307be 0x3b9e4bc83249dcb)))) (q (q (q (w 0x3b2e21884511d95 0x1c4a4afc95f10e5 0xc1a1afc6eb06be 0x224a774c2e1156e) (w 0x3bae452887f156a 0xf8423a822f08b5 0xbd46b78edf0ac2 0x33143ff80eb0396)) (q (w 0xeb41074eed89da 0xbc45da823107c2 0x3bb46e78eef85aa 0x36bc2188cc509aa) (w 0x197471b83429b9f 0x2ed40be8d731ddb 0xf8c2308229055e 0x35bc76f856107c2))) (q (q (w 0x1d7c0e582f305ea 0x206c06280ed0eca 0x3ac0208cc50ffe 0x398e2308e629adf) (w 0x69c34182f107d1 0x8e41188d930bee 0x3b7c1aa8e229de3 0x14b477882b5176a)) (q (w 0x388e3b2875f0a56 0xd841aa8bb51bfd 0x120423f8ea505f2 0x35cc3b28e230ac2) (w 0x13546e78d6f1cc6 0x1d7c07586c90d52 0x1e7466287ff0eca 0x31402080ed0eba))))) (q (q (q (q (w 0xf847448bb49adf 0xbe26e7cedf0c8a 0x10dc6e781cb1dde 0xd945d9855b08ce) (w 0x1d943af86a91ade 0x1d743ce8cc51026 0x35be062804101da 0x2e141b283610c8d)) (q (w 0x35bc0e8881f1042 0x331440986a909da 0x2ed41f04d6f8082 0x1a0c4038edf0de2) (w 0x3b840e582f305ea 0x1d7c26a8daf080e 0x3b43ae879d0eca 0x8a40be8eec9b9f))) (q (q (w 0x2dd41f083e304ae 0x72c17982f51dbe 0x277a5bac0c50ebe 0xbe44efc36106aa) (w 0x11f46b98b751d4a 0x373c60c846108f6 0x331440d80c501da 0x2ed47784b758082)) (q (w 0xbe433d82d51dde 0x2dd40e889db13be 0x1aa426a8d6f09de 0x1d743ce87650d92) (w 0x277e062804101da 0x11d422d805d1d75 0xd042b08257067a 0x2dd63ff852b100a)))) (q (q (q (w 0x35be14782910335 0x8c414582890335 0xf046c44dcf9ade 0x14b40a64d899b9e) (w 0x39d402e81b51b12 0x2dd434182d505e6 0x10b42188daf1ce6 0x1f2466284d509fe)) (q (w 0x1d7c3c587870eee 0x3ac076875d0f3a 0x60c14b4b7589da 0x8dc6c980911306) (w 0x66a6ffc75d0eda 0xadc1458289036a 0x1e2c3d48dff0517 0x37fe3af877500f6))) (q (q (w 0x8bc26480ad057d 0x52c1a181831306 0x17dc2fa8dff04ae 0x1ec295852d0d06) (w 0x1d7c3d987750ac2 0x398c6b9875d0eda 0x60c058414b8082 0x8dc6c98091052e)) (q (w 0x1a0c2fa828b0123 0x201458487a9029a 0x1043af878b0f0e 0x260e76d82368993) (w 0xd0c2fb818b02fa 0x2ba6ffc0410d06 0x252057c1b50302 0x8ac057819b0166)))))) (q (q (q (q (q (w 0x37fc33b83410bfa 0x35cc3af878b0eee 0x8da059c2570082 0x2c43418d930bee) (w 0x2cc0c18191067a 0x95c0208d730cba 0x95c32e85fc8167 0x60c0be83428303)) (q (w 0x6440c5834282fb 0x19dc15f817d015a 0x2cc114822f0302 0x11d4056c4c904ae) (w 0xbd40a584630902 0x206c3f981cb05e6 0x398c6b9875f0f66 0x2ce06280410ffe))) (q (q (w 0x52e5848ec10461 0x2940bec64304e1 0x66c04f817c814b 0x27e11c8d93014a) (w 0x29615b81b51b11 0x52c12983c1013e 0x1ddc3e482d505e2 0x27e6b9875f0f16)) (q (w 0x28415b83310335 0x17dc6c98231014e 0x27c17c86831d1a 0x1d7c2b0852b0a5a) (w 0x9c204fce631ae6 0xbc40a6814b014a 0x1e1c3bb87c905aa 0x8c2052c75f0f16)))) (q (q (q (w 0x201413386830bee 0x2840cd417d86ee 0x364c11880a1814e 0xcd43418e8d0bee) (w 0x5f40c0c3370662 0x120423f80a505f2 0x35cc059809f08c6 0x1f0440987ff1cc6)) (q (w 0x27e02080c50ebe 0x8ac057c0af1add 0x2463af878b0122 0xadc14481b516fd) (w 0x1bac0a687a90122 0x72c179807b0d06 0x1d7c3c587870eea 0x7e45164091818a))) (q (q (w 0x1d7c21582b70462 0x1e7473a8d93128a 0x1b2427f80410eba 0x2447038a7b09aa) (w 0x125c24f84370fd6 0x27c2ad854b1ce6 0x1d943af8cc516ea 0x277c02080c501da)) (q (w 0x135436486a909fe 0x8da048c0eb14f6 0x1bc43d4828b015e 0xbcc03d86830a66) (w 0x101c77088070396 0x1354228844f1b5e 0x1d7c3c5877501d6 0x104076875d0f3a))))) (q (q (q (q (w 0x1c54056407b818a 0x206c0e582f305ea 0x1046b9875f0f66 0xdbc0be409f818a) (w 0x6043af87c10296 0x35cc04f80a505f2 0x118c239847b08fa 0x13bc03d8c1908c2)) (q (w 0x1040768cc50122 0x1aa427f89df018a 0x3ac53d84d50d92 0x95c1988eba80f7) (w 0x1584761805d0a5a 0x38d47398e75170a 0x10b4218840b13b6 0x1f043c5877709aa))) (q (q (w 0x1c24731409183a2 0x207c69888211ae6 0x1ffc07680eb09da 0x3af4107409f998a) (w 0x39f415b82311cb2 0x1f0473a80571b26 0x37c088894503a2 0x1e744ef8091013e)) (q (w 0x1d7c66287ff0eba 0x5a403d80eb01da 0x29ec06284ff0082 0x1aa426a86c9062a) (w 0x396402b8e7c814b 0x52c13782690472 0x4444a281d116de 0x277c048809f01be)))) (q (q (w 0x33143ff875d0f3a 0x1ec07580ed0ebe 0x31427f804102d2 0x1354364831514f6) (w 0x1c0c34140ad8d52 0xadc2e78e5905e2 0x15c6c98afd1cfa 0x7440568e75014a)) (q (w 0x13bc06f8111128a 0x1e744ef8091013e 0x1d7c66287ff0eba 0x5a403d80eb01da) (w 0x29ec06284ff0082 0x1aa426a86c9062a 0x13f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,103366240837765),(25,604186074354943536044875022504),(37,13825794191),(38,1035941177416278159),(39,74357424264358147099312296),(61,171519594920576862757565264293170348630037),(66,544759511306622050728527675525),(69,1008923427472842921),(70,515044718053547161499015979150),(72,1334660533684898052153385642343709273935795428006913471393268200865798),(79,27915897519794913614374302029508419625),(80,3468267135974072524809),(123,14295408774),(130,69823350874141),(151,1144031959606591520),(163,415979288739577498482359214100),(164,2878034374362090676251),(165,17282053211673979174780475922614108164),(174,16534642360826763973273707099429727339525668413461),(180,50779570365235191695974441),(188,544759510679549847462585974924),(214,5111711972074376083171205223710748),(217,4624934137959958435073392537681948),(236,5922750837791199965689772211765252),(250,8412674664949647474820),(261,5963320608758734235036160794886150),(291,8523538487),(300,37479061866046405432672284),(316,623995531359238162279860240532),(336,1107986125795221654),(337,1098984424098644125),(341,16040902799),(345,4362461201),(347,1783457341564592145),(367,15089697890763104739346),(379,32988905898004),(383,69827176415294),(385,103366241058964),(390,9445872482560035258516),(394,3407702333959340040817175272169492),(395,34088551759894),(399,314473646569875856253933592620),(402,104465886920854),(406,99517413433477),(419,66498963579883003948712076),(423,9445881518899099820187),(431,4612208495363965280285),(448,103915996954781),(461,69827377684545),(462,1135011022027219100),(466,1819524072808636460),(471,21103887990178701400275668162767642642),(475,69826907979835),(482,140200686117036),(488,633902378470275642222282490038),(489,1144019871287713966),(491,5926295193966614957309585251533031279789699710780594691670034),(494,1148524020133937302),(501,1148557006153900192),(505,85771571437601),(506,69518990466903570945196060),(531,77077544414117043620905126),(543,9408884439714182586569),(562,20605062413339159585956242541011763204),(563,224306412503116),(579,554659404659050867546205044872),(595,38387453479846891496267846),(596,9445881505702342967468),(615,531460493849042982),(624,75566940623001156706558099),(634,50583239688212),(635,563003284634443793),(638,54710018224116168120303639),(640,51682885550102),(643,1153060608667254972),(648,122608969900183),(663,522469789684899860),(672,9408852908469007302810),(691,123709890871453),(695,4462608002997898915522418122850332),(702,1135030266232471708),(703,436900846606229533),(706,1824027674583752780),(739,213861857525859),(744,309520677154868823049275588645),(755,1062977070777794724),(758,2576009637333004807194080471728132),(769,1076488417872240814),(772,5071206587893929989214439466221718),(776,1071984270166769830),(778,125906229469331),(808,138554371571901),(821,3726625148993387438100),(822,68725651431484),(823,9999908916),(826,69825297104947),(889,76169447894168094276288566),(899,5172633490890096238072543470608551),(914,9408979012007419617453),(916,35667149065308140458000406),(922,69826371108926),(923,1819515279198765102),(930,1153061708313116862),(931,9298185943824139460677),(940,213856219611140),(941,436900846605959197),(942,216055242866692),(943,218254266122244),(944,4612100396326712680468),(945,213858904293420),(946,222652312633348),(947,224851335888900),(948,468429892288651341),(951,3252489),(952,35667591764654508822978610),(953,9372085499664435429404),(956,30226798351064124178899015),(957,3350799),(959,3252501),(961,3318037),(962,3350805),(964,3350811),(966,3350817),(968,3219749),(969,3252517),(970,3285285),(972,3350821),(973,3186983),(975,3252519),(977,3350823),(978,4462608007834487754805459173163060),(979,141574580478012516496840492885108947304454),(980,217707194990636),(981,14905230450026009223186),(982,222105241501740),(983,224854020571180),(986,3350833),(987,213861052039244),(988,216060075294796),(989,220458121805900),(990,88308679923022423561880680305508105000717638728646660),(991,3219773),(993,8275537590726750789931661177446423),(995,3350845),(997,1153060604975915181),(999,3252549),(1000,3285317),(1001,3318085),(1003,74357498236005667501957255),(1005,3252551),(1006,3318087),(1008,222657145061452),(1009,218259904036963),(1010,217709342736460),(1011,224307217989731),(1012,216060880781411),(1013,222108194734179),(1016,3318097),(1019,7084108205846258155548),(1020,75866847490872163976527966),(1022,3318109),(1024,1040435979809554582),(1025,14757962780698666025018),(1026,15053110685878018850874),(1027,1825632291587963895034968969199622),(1028,633902378470230605125892939926),(1029,1044935730206638215),(1031,3984965149811403989012),(1035,4949474988140540958171541778694204),(1038,47833118335029),(1039,3984965149812410720297),(1040,3837377668281373466665),(1041,287220224957064504802296365062),(1042,1026915284316102793),(1043,292763116058705949),(1073,9371909852130196578344),(1083,81919253839900),(1145,35738154885149),(1146,463922444504809545),(1147,463924093772251215),(1148,1107989974220185750),(1149,846776247090651269),(1150,572025880072405054),(1151,69827377684535),(1152,531476438915391510),(1153,6383316631413488566420),(1154,68726255427661),(1155,69825297276990),(1156,69823140833611887920095368),(1157,463922444504735766),(1158,69827377766455),(1159,531472588946726962),(1160,1071984270166614182),(1161,633902378359559148983006216366),(1162,69825297047574),(1163,51682885394454),(1164,531458844581601302),(1165,47832917008437),(1166,9445881522748330311893),(1167,50583374045204),(1168,572025879938170940),(1169,47834460635191),(1170,4353927054535982620742),(1171,9408979022452780179644),(1172,4095636601008770613294),(1173,9408979022453115945148),(1174,1148557007965921461),(1175,1040442026653720711),(1176,6443139144),(1177,6443155528),(1178,35062686146501874832449572),(1179,105558754000960),(1180,572025880072536158),(1181,30240126828564),(1182,572017632124526614),(1183,4686004479957704302662),(1184,436895897662758932),(1185,105559559307328),(1186,139646433230920),(1187,9445881522748867313852),(1188,69827377872958),(1189,837769048171552933),(1190,105015844151461),(1191,1112523260997050516),(1192,106115355779241),(1193,105007722922016),(1194,85768350007324),(1195,3320765255823988736044),(1196,1098981675319402643),(1197,846776247359185044),(1198,1107986125593690175),(1199,2141043058653779263859709524160420826518462485),(1200,9445872513898734166197),(1201,1148522370866495638),(1202,855784545856962695),(1203,47834460618772),(1204,9445881489759759892652),(1205,77078355922228152618000549),(1206,4280113054991763529764),(1207,9445872513898734067869),(1208,77380587606836832189685934),(1209,100617327526020),(1210,1139511323186667668),(1211,855784546259771542),(1212,140200551833772),(1213,810736450055700532),(1214,4280113056093489889316),(1215,88521222914112),(1216,1153060607593250925),(1217,1159747652645032722915952963726920701702094852),(1218,116010759012502),(1219,1148518522240155798),(1220,382843355748802580),(1221,9335097462319832735908),(1222,9445872513899069612189),(1223,9076622334266440728708),(1224,8560158544446727987336),(1225,109957673000977),(1226,968374537145335958),(1227,100615448477828),(1228,12282159236),(1229,1143997327339405366),(1230,1153060605781213341),(1231,572025878662783005),(1232,563017030140600349),(1233,1035941177416278183),(1234,869298093920936096),(1235,522463190534496276),(1236,69823350833184),(1237,9445881522749001547998),(1238,3320765255821304053764),(1239,2140029502323630850052),(1240,76171329691790631067287748),(1241,139100905971886),(1242,522450545815232548),(1243,30226466255621554296102916),(1244,563007134804353069),(1245,572010484829143110),(1246,76473561146694288360972484),(1247,9335097462319832473764),(1248,531458844581601318),(1249,139100905914525),(1250,75566866777478066511241399),(1251,1139511323186667667),(1252,3837377660034230853670),(1253,9408695262137929769110),(1254,1139511323186667653),(1255,572025879938302044),(1256,436895898602479645),(1257,9076798001593164652694),(1258,8412616123095850721344),(1259,140204578291884),(1260,562985691106377760),(1261,454914145604223049),(1262,8412616116498780954676),(1263,1405088520924569097843326695318866027310407701),(1264,8412616117598292582454),(1265,11510708200815722400574445176444148692561007427634),(1266,47833118335026),(1267,1098981675453816996),(1268,1040433780048076967),(1269,9003042535651304448173),(1270,35667149065299893718212646),(1271,4612208495363965493268),(1272,4612172464368527114300),(1273,106115557138606),(1274,7084401004151520624668),(1275,77380587534779238151790760),(1276,563000536661000252),(1277,382843355278901268),(1278,1098977826827509908),(1279,463926292795432998),(1280,1044935730676441223),(1281,4280081520999218651204),(1282,609126650398519927660924878935),(1283,887272904441110610),(1284,47833118335014),(1285,9445881522749001547966),(1286,62870636653085369849487502),(1287,563013731270230067),(1288,4612208482717434028061),(1289,1107989974219931699),(1290,436896998315434013),(1291,53332622934045),(1292,564561111289186329257218555968),(1293,53199193175658590463164552),(1294,554007631661555782),(1295,4280131071041755045924),(1296,8560329705973257527462),(1297,4058752127208035762198),(1298,8560329705973257527465),(1299,562996688168853533),(1300,139650863194285),(1301,1148549312122667180),(1302,9408731281584401711176),(1303,77077322904565522776719508),(1304,106115557081245),(1305,454910297112084500),(1306,68916151280401209981665300),(1307,4353927054535982620710),(1308,572025877857533981),(1309,9003038032051945513128),(1310,1107994922022486151),(1311,139654017376430),(1312,38387490413869084560539692),(1313,55313042283370591749333065),(1314,8781695141208258961583),(1315,9445602261084499345565),(1316,564555063856052548669203185684),(1317,74357424264358147099336872),(1318,9076838540034976899143),(1319,9372080997165997981781),(1320,103366241058973),(1321,26296165952668867930267652),(1322,77380329122715877623849120),(1323,238717721305751572),(1324,1040435979809603759),(1325,4021858626415561875526),(1326,69827377725500),(1327,35667149065317486306836487),(1328,40878264097695864795424173682114445350),(1329,9445602263833748177041),(1330,69827377741886),(1331,69827377684542),(1332,1148524020133937318),(1333,9076843046387409870919),(1334,35667149065321336745304102),(1335,562997787881611284),(1336,126457259827241),(1337,117661166788679),(1338,463918595878494230),(1339,9076843046387410083975),(1340,562996688168656916),(1341,51682885672982),(1342,619037123143232545580559597714),(1343,69824827531286),(1344,77380661366797577248817318),(1345,124807187701924),(1346,436896997912928321),(1347,124806717800596),(1348,9445809432165856174240),(1349,77380661420849018577494191),(1350,1148541612991111325),(1351,73752924623199418436657316),(1352,3837283095438514528273),(1353,15301681193),(1354,1040432131183132807),(1355,12214525975),(1356,69827176357953),(1357,1031423832416747653),(1358,1108016912255041711),(1359,9445881522744773197999),(1360,1040435979809628310),(1361,3367251419139847623215925340856402),(1362,628947897897755379059177734292),(1363,117659959222405),(1364,100615380787239),(1365,79169199677481),(1366,8486367012868504215616),(1367,9445602261084432236694),(1368,1148518522441531542),(1369,56631627399206),(1370,1148524020133961878),(1371,9445881522745175892149),(1372,6494006103054195196039),(1373,139101174472878),(1374,77380587633871626778149068),(1375,9445881510650816422063),(1376,292763115857453076),(1377,13422633001),(1378,1135007169977704471),(1379,125355601207437),(1380,69827377766429),(1381,8523422693281852891271),(1382,69824827285557),(1383,32989040254996),(1384,1148518522240204950),(1385,69823350931488),(1386,1148522370866495623),(1387,8486403092793753395252),(1388,119990241451739539671531524),(1389,222657480679500),(1390,9371972920119111884869),(1391,100615448576132),(1392,959366238378991749),(1393,1139511323186765957),(1394,1026930678417924150),(1395,15435898981),(1396,824251651749724292),(1397,15302295669),(1398,68723839262749),(1399,454896551270432809),(1400,9445602261084499468448),(1401,9003002017000365129797),(1402,7047444454062500708488),(1403,1098981675319574661),(1404,77380587534764394274947232),(1405,564567155771003225575670390932),(1406,4612172464368527310884),(1407,3136320334185749331972),(1408,56826191711672146827321412),(1409,130307430523045),(1410,9445872512250003554485),(1411,9076766473646993752159),(1413,9445881522749001416894),(1414,47834460635158),(1415,106115355779217),(1416,572022030372397118),(1417,463926292258414633),(1418,53332488708128),(1419,531458844581347347),(1420,302093037177446991626880196658),(1421,671100121857540164),(1422,53332421550112),(1423,522470889196527684),(1424,572010485097168925),(1425,5963285945831363328468749115490310),(1426,9445881522747390746814),(1427,42540427601980556717682442660882063401),(1428,292760367078309917),(1429,3837386691973973729321),(1430,69826371133495),(1431,77380587633871627382005948),(1432,4353679326865501896711),(1433,9408979023552426025150),(1434,69826908004411),(1435,76170591646364754343493792),(1436,53331616145440),(1437,125357748953229),(1438,36876591452319023630868535),(1439,35667149065325183559393312),(1440,563013731270230075),(1441,563013731270221853),(1442,9408965508355497582782),(1443,572024230804594735),(1444,572022030170726447),(1445,9408979022453853921468),(1446,4575283472122610548780),(1447,4575283472122811891761),(1448,141574081956681726947967120564956850298921),(1449,2361444477154332344336),(1450,35062833733974056664997893),(1451,3542180230654153293840),(1452,3320778767723590647824),(1453,1639378441399271473),(1454,1098981675453816980),(1455,30830597097011191943839748),(1456,30239858483222),(1457,400191671964971063238813356106268155371526),(1458,563013731270139949),(1459,563007134804648013),(1460,563013731270271035),(1461,4353900032388126400519),(1462,67793183675685566520407210787240026153),(1463,59380540940324),(1464,772470551192227005004362618336166545201447568618559684612),(1465,35667149065323536439697440),(1467,1139516820879220884),(1468,11953868506667541897220),(1469,860252403705200678),(1470,4280131071041889673284),(1472,14610258205025279508553),(1473,1139516820879220900),(1474,4280113054993441464356),(1475,42540427859497475283016244316735316036),(1476,200664764760108),(1477,69825297129531),(1478,141304223744064),(1479,141295700901952),(1480,35062686146509021792321613),(1481,19647221428669554555518988),(1482,37783211976012153473048612),(1483,38387748641262869798314016),(1484,468396903785209861),(1485,68723839295520),(1486,220702222412103702),(1487,631425591586592153365460287678),(1488,69827377766462),(1489,968378385771700374),(1490,106115691372716),(1491,28110661603829374198628358),(1492,68725181653069),(1493,4021840617514677665836),(1494,1837529677708247086),(1495,51682885427238),(1496,563003286044188704),(1497,68725584339004),(1498,1819489987478298665),(1499,77078355872688551347273756),(1500,302085782737004513073710735381),(1501,522468140417458244),(1502,2089311044680134223620899460161575),(1503,563003286043754525),(1504,122408019317502202889207876),(1505,9335065917328211706016),(1506,121502545199136),(1507,77078245480477032680317118),(1508,1130537659036631188),(1509,9445602263833278390417),(1510,9076798001593969074199),(1511,9297978721614351212598),(1512,6678284360167790911561),(1513,562985690770808864),(1514,76473782561661418051313829),(1515,77380661420849021262217422),(1516,66498484090639526938181777),(1517,959366238379032733),(1518,139654017458350),(1519,3837359659931050475552),(1520,4612154448320548937801),(1521,32946918275626545650696196),(1522,19276016969143894476424433561640673341),(1523,463906499438460975),(1524,4353895502396998729735),(1525,4353900032388126875727),(1526,1098977826827304997),(1527,9076653868811560542377),(1528,4612235521360849805365),(1529,1076488417469587590),(1530,53332488675360),(1531,553999385324347465),(1532,104465885880343),(1533,1098981675319574685),(1534,9335065917328211574932),(1535,572022029701259286),(1536,572008835561725974),(1537,3837377677628094857224),(1538,48362493633385411832897618),(1539,9408979023553499766974),(1540,99517815898244),(1541,53332153114679),(1542,51682885673015),(1543,126457260343401),(1544,572010484694515741),(1545,73753035317174659844440212),(1546,51682885648406),(1547,83019436843093),(1548,30225949719762040749342724),(1549,81919790997589),(1550,62870636653085369849487496),(1551,475414314452851475880855633948),(1552,88517196365916),(1553,76473782561666368001245357),(1554,572022030170832955),(1555,7121298999746791473297),(1556,53332488675408),(1557,959370086871089300),(1558,7121298993149721706653),(1559,572025878663045180),(1560,7527046278734169563268),(1561,53332153073729),(1562,10219933115482406223945),(1563,720662262109577349),(1564,572025878461734974),(1565,463922444504834070),(1566,609123930057148818479163039817),(1567,77077138437119287250354216),(1568,604169449632423212874912669778),(1569,1031424932129906845),(1570,1031423832416821381),(1571,454914145604149268),(1572,4612208486566060204064),(1573,77378373745324965554774164),(1574,34088551882774),(1575,4685909891720541642781),(1576,53332488675357),(1577,68725987008541),(1578,1031427680908943508),(1579,382841706011574301),(1580,1139540463197888669),(1581,9076667379610442629270),(1582,77380587606841781669765277),(1583,9335178530960543547549),(1584,1148557008569901229),(1585,761196308023378065),(1586,53332622934081),(1587,436884902143926289),(1588,130307430326444),(1589,53330676473904),(1590,562982942461566996),(1591,1044931881915957383),(1592,118209647952019),(1593,16913375373),(1594,9003056070092773687460),(1595,1153061706366836926),(1596,9335097462319832506541),(1597,4612208471721847963684),(1598,1062977070777794597),(1599,990898033041580186),(1600,8560329674634894049415),(1601,4612208489316181753924),(1602,53330676531260),(1603,531478088182808646),(1604,8560329682331811217544),(1605,7084369431119534923840),(1606,87970997665813),(1607,55314481242011527596130398),(1608,6161744002556537618502),(1609,1148524020133838998),(1610,1040432131183288470),(1611,117110136520868),(1612,51682885648454),(1613,1139527816666603701),(1614,9335178535360133562461),(1615,1031424932129833108),(1616,572025879535558743),(1617,8412706195644597207197),(1618,9408947469215358926998),(1619,10884011393588319059984),(1620,1031424932129874068),(1621,75564874335441879278264467),(1622,454893802491289620),(1623,12147925126),(1624,10537312390),(1625,139654017433777),(1626,1031427681311695017),(1627,1040435979809603750),(1628,391858251249369095),(1629,9408911461862038323398),(1630,1837528577726980174),(1631,38386715538020300621275180),(1632,1139514621720789020),(1633,1040457421293019305),(1634,1842018980395655174),(1635,4612208489316181639228),(1636,15435898953),(1637,423386197889835030),(1638,77380587633871626241040558),(1639,4612235521359775965229),(1640,53332622778385),(1641,9298185957568034807877),(1642,160629894301343519389951444589643965808644),(1643,4612208486565254938669),(1644,9334921796642577686697),(1645,12027736547755672788998),(1646,36538923740107435077656454036465512214335140085810),(1647,463918596079820822),(1648,125906229543045),(1649,6973648475517619568776),(1650,1393954482543712550708968228298584932986748956),(1651,563003286044024861),(1652,77075773310486788989911072),(1653,53332622876701),(1654,69825498677277),(1655,69825498619933),(1656,626473226745202394265299959840),(1657,103908211351581),(1658,1098994319703179412),(1659,531472588476923942),(1660,5192923331761572794916313897599148),(1661,9335097462319832539309),(1662,8560104498502420471974),(1663,1067469673342738564),(1664,631423777755100336306609701014),(1665,1837521980522930254),(1666,901258132033147823810859728940),(1667,1031430430090764457),(1668,3579091739247060246597),(1669,40878466961410820634091620507504132230),(1670,761196308023378055),(1671,824251651279978631),(1672,74357498236005667703169159),(1673,1107989974488637606),(1674,1040457420286271559),(1675,1153060607592603709),(1676,71637267518359673010102420),(1677,633901773896568258181280800916),(1678,67707742059738821945376916),(1679,1153027620231053457),(1680,1416257952659451971430942870031014231900594182),(1681,307037240588872628475169177628),(1682,1148557009173881015),(1683,130307430383793),(1684,30239925518358),(1685,34088551882790),(1686,9500764294615695641006561732046626002703617163270),(1687,4021858626415561875464),(1689,9445872501803636400285),(1690,633901768398830479986183807017),(1691,633901773084911518938060529812),(1692,9445881518349948297423),(1693,32988906012692),(1694,292185285143143893822542757924),(1695,1010195948648322625541547638834),(1696,564567155955470666310483935260),(1697,4280099517803394138117),(1698,9408979023553500029150),(1699,4353895502396998885398),(1700,9335047902374241239068),(1701,2048763556029139360751868812107782),(1702,100617461883029),(1703,531458295094239270),(1704,92918531563652),(1705,35667370430758769427931209),(1706,35667370430758769629257801),(1707,332152148205239737023341769194789487059014),(1708,77078356151936474907336882),(1709,54432000286740),(1710,121502545084448),(1711,9408839397120100843670),(1712,67793163373463481372911573572795301892),(1713,531472588476825619),(1714,1918587496001439842308),(1715,10773348927599706152964),(1716,831924723608170158329017245737),(1717,8818336396986193051784),(1718,4612235521359776063533),(1720,139652338819167),(1721,30830486416546749686530052),(1722,15302459497),(1723,14362787959),(1724,77380587633871626845257901),(1725,53332622811168),(1726,1008928926910300366),(1727,240187571441019956135555612716),(1728,30829305680793252013326340),(1729,191870819483724),(1730,69825498456124),(1731,16118796218247631997453358877349625888),(1733,531476438915366919),(1734,9076870067985376010409),(1735,27203967239144242988359686),(1736,901257829137551587253078556713),(1737,2656412220204165152772),(1738,30224768984008543076139012),(1739,572017631654699070),(1740,27203819656181702929203204),(1741,14905261978522136944672),(1742,35667370430758766541848598),(1743,1044931881915957381),(1744,8781690621112601616550),(1745,8744747577974843482260),(1746,71939646596761015184359593),(1747,118211661512887),(1748,2353007120167293719528285115924486),(1749,58337533764411983830040709),(1750,572004986935435337),(1751,247617931981227831982626873365),(1752,8560329705974398263431),(1753,1918587497101152796676),(1754,1783478785128718412),(1755,572010485097619518),(1756,1648378493358686257),(1757,77078245480485829779841196),(1758,222854899623056136557652131844),(1759,563003286044188737),(1760,414377899526103069),(1761,9076870068535266394151),(1762,1071983720276615337),(1763,4612208489316181753876),(1764,9076870068535266394247),(1765,30830929165428868883472390),(1766,1108003718115508390),(1767,31435539509557940829028378),(1768,3837386668332997222408),(1769,463904850171043881),(1770,436895898468089885),(1771,436895898468065297),(1772,720662262109503621),(1773,4353854987594686193683),(1774,9408979019154983493822),(1775,1139511323186725012),(1776,51682885550135),(1777,86321663099012),(1778,4686004471159463534630),(1779,3394583752918373408805),(1780,222852783929048802568889098284),(1781,468400752277233669),(1782,27204041026120535813177348),(1783,1107989974220185766),(1784,98412129689655),(1785,4280113054993776877613),(1786,118210252169382),(1787,1842007985816510510),(1788,31435871794169839217975337),(1789,3837161484502867968005),(1790,563013732344225877),(1792,572025879938302012),(1793,90713736257556),(1794,6678284360168126455881),(1795,563013729055580196),(1796,531458844850053158),(1797,4686022498754864357455),(1798,4612208491515607687241),(1799,1148518522441482390),(1800,1031427681043259540),(1801,35062686146509021791985669),(1802,463926292795170823),(1803,35062686146509020650971141),(1804,572025879535263803),(1805,143617668984422448746939432964),(1806,3800452665381587591190),(1807,563013732344258651),(1808,563013732343963701),(1810,436895898468458528),(1811,1842011282874712068),(1812,30829748429675369062522886),(1813,468426593351049284),(1814,4612235521359440683085),(1815,563017029469773901),(1816,76169005104756330836492342),(1817,554661822953434477520529629334),(1819,4538430527368699109414),(1820,33551012273072582468943916),(1821,761196308493156485),(1822,136189121869855490242397749252),(1823,53332152950839),(1824,4353900032388126728239),(1825,2393611554060575379292269522067497),(1826,292188910518474554870438731817),(1827,436895897461628957),(1828,807168341448865030987638505513),(1829,122106193546838133239447581),(1830,2619671861042086060036),(1831,28412966877247168575610884),(1832,77831357261185869416809557770142315871913926390358020),(1833,3837377657284981858309),(1834,292768063861006357),(1835,15089828495700107870212),(1837,138553565610056),(1838,35667591764660558150385714),(1839,17281911279381360920289159400036368392),(1840,37480242601799905253621788),(1841,12839492374438441771036),(1842,6612357715470792687868834457649158),(1843,14610258207224705490976),(1844,67793163373464086426130702044970409990),(1845,9334903781686459678748),(1846,4280099539246220197965),(1847,19608202248872189333364267682101248004),(1848,54709649397322185169092636),(1849,1783494178157273166),(1850,727940178934492589958258294790),(1851,1751952487889862727),(1852,3837242545447534395399),(1853,76472970819353782246613160),(1855,564567155512712779746717704340),(1856,8194816467083355486296141260275716),(1857,15052948534847936733253),(1858,9408663734191759081622),(1859,20771540441269452626571073393193762860),(1860,563013732343971899),(1861,400220582430492951235215441899464352120836),(1863,17115838926879937729609419262651834372),(1864,9334921795540850835510),(1865,563013732344012859),(1866,67131490230869530513710367312277798918),(1867,139103052759068),(1868,17282032998587809092419628023616159748),(1869,1159774876231794246943745608293071878906494980),(1870,66498041341771702936240182),(1871,722988418703555085364703068164),(1872,30225949715258441121996806),(1873,6752310062980900307046),(1875,292763115253374996),(1876,37479061866046405634015260),(1877,123315119605163336223219774),(1878,4021858607171692167176),(1879,572022030170824763),(1880,77077433166142965033648156),(1881,17531416866987303042596868),(1882,123315119636700629517918293),(1883,88307583774492318557949226395483902369995284593836038),(1884,454899300049461268),(1887,2576173057811192995662985037332508),(1888,17281424422311224789912552945005674500),(1890,4624946529148300615044634247864389),(1891,77078356066364781640458390),(1892,4564086912474029151175192057741366),(1893,1159757182711809136869281867479920290063073286),(1894,99515802632324),(1895,8264961052936927633493),(1896,1639378441399271485),(1897,2542584433186678394425468606022757731531399196),(1898,901257829137542566309928443924),(1899,139100503318685),(1900,76472859994735662764310556),(1902,400189345531952896199415125784769471758340),(1903,217707664891948),(1905,572022030170808375),(1906,1159766708457925113766143261917826547709952004),(1907,1148518521837502614),(1908,77380661434358717478248596),(1909,1148500372646969396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272411a80a11b25 0xbe45b18331066a 0x744048809f05aa 0x1ffc3ce89df00f6) (w 0x3b4662875f0eba 0xc54062816901d6 0x1b2435484ff0082 0x329a03dca7b09aa)) (q (w 0x116c73a82bb08ea 0x393c009801b1bd6 0x10c476584ef174e 0x24626a86a9085a) (w 0x3b7c5da835707c5 0x68c3b2875f1dca 0x28615a8b28813f 0x31472781a3013e))) (q (q (w 0x135436484ff0082 0x148443a409f94f6 0x13bc0ae8879014b 0x5a4048809f003a) (w 0x13fc0208315018a 0x29ec26a86c90d52 0x2e9c277409180f6 0x27e26a842d1d96)) (q (w 0x27c4a281111dd5 0x13fc02080c51c9e 0x29ec26a86c90d52 0x119c3d1820e813f) (w 0x21fa056c42d0862 0x257c2b785cd1da6 0x3a400e84ef0a86 0x44418a8169013e)))) (q (q (q (w 0x1ec53d84d50d52 0x1fac72e407b8122 0x13cc0e88479100e 0x1354169893b09e2) (w 0x24621886a90d92 0x27e4e0822b08b5 0x2be11881fb0f51 0x13c427984791831)) (q (w 0x14ac19b88048167 0x3b40e7893a82bb 0x32b404880b282fb 0x5f43b284d50d52) (w 0x11d419e809e8303 0x13b42958561100a 0x8da04fc0eb0ffe 0x33540fd89c10512))) (q (q (w 0x114420384670de2 0x13540e5809f09de 0x8e204fc42d05a6 0x13bc133818b88a2) (w 0xbe419b815d06ee 0x3ac16984d5013e 0x64674184ee813f 0x1a0c04f8e730dd2)) (q (w 0x1f0426a82d31b5e 0x11ec38a409f885a 0xa2e14487a884e3 0x237443c892d11b5) (w 0xc6419d8170862b 0x29c15b82d91a9e 0x35cc74d82031b26 0x13b460c846108fa))))) (q (q (q (q (w 0x1ba45dc40a78ebe 0x5c62af84d51766 0xc6419ac67b0e15 0x1ee606807a8677) (w 0xbea1e0cd0909dd 0x201c16b89e30ee2 0x13cc240c4d50ef2 0x15142a78d03198a)) (q (w 0xf04264c42d09aa 0x1b2427f80410d52 0xf02296c4d514f6 0x13fc354852d0aa2) (w 0x33721e0c4d50d92 0x1f441aa83d90b8e 0x105c17d85b70f9a 0xb5c47b8497093e))) (q (q (w 0x1aa41eb8b510006 0x29ec26a86c909fe 0xf5e276854f0a8a 0xf5c02081170301) (w 0x135436484ff14f6 0x37ea0c0c4ed0782 0x1faa1ebcc191d42 0xddc19b86831d1e)) (q (w 0x1f543e981cb0f8e 0xb5c20b82fb05fa 0xa1c696452d8006 0x295c17e823505aa) (w 0x3a841eb81cf02fa 0x13b40c0852d1832 0x13fc02089d10d52 0xf0453d84d50d92)))) (q (q (q (w 0x399a0c0c54f0a8a 0x314076875f0356 0x135436484ff0082 0x6042798a7b07af) (w 0x83a296c6a909aa 0xbcc0a682311b9e 0xcf40cd453385aa 0x14cc34188050682)) (q (w 0xbcc12b8cdc8a67 0x364c11b8239041e 0x1c29981830352 0x1d743ce875f0f0e) (w 0x12843f5811d018a 0x3143b288f7093e 0x14ce36484ff0082 0xb5417982b71db9))) (q (q (w 0x171e3ae879d0ebe 0x95c0cd81a9057d 0x20141a0833d04aa 0x1d7c3d985c70d06) (w 0xd0606287650fd6 0x20140ae833d1c85 0x1fac1a082d30d06 0x340c47b84a10a66)) (q (w 0x3b466287650a5a 0x15140c084f3018a 0x13fc02089d10d52 0xf0453d84d50d92) (w 0x306423985b08303 0x13c427780c501da 0x13fc02086a90302 0xf0453d84d50d92)))))) (q (q (q (q (q (w 0x35820c0c16900f6 0x3b4662849708e6 0x154427884ef0b62 0x13fc02083c10302) (w 0x135436486a914f6 0x366a0c0c07b02d2 0x1f842d78683066e 0x10b422d89e30ef2)) (q (w 0xcdc51688ee866f 0x21fc27e83130406 0x8d427f81f90856 0x29ec72780130036) (w 0x5a426a86c90d52 0x154c2a8854f0a8a 0x6040a384ed00f6 0xcde49687728627))) (q (q (w 0x21c443d8c611dcd 0x1fdc0d683371106 0x6c11a81f9023a 0x29ec72781110026) (w 0xc4c0c0814701be 0x1ec2a985510a86 0x11cc2d941ad82d2 0x3147658c19034a)) (q (w 0x364a189c041003a 0x11cc74d85b3035e 0xc4c6848c1908c2 0x13fc00e80411c9e) (w 0x1aa453d80c509de 0x51c03d84d50d92 0x210a0c0c1ad0302 0x7472641ad9ce2)))) (q (q (q (w 0x1aa453d84ef09fe 0x225a189c4d50d92 0xc4a19bc88316ee 0x204c76a433d99d6) (w 0xd0620982d70ece 0x13cc17e854f0aa2 0xf0635481d109e2 0x13b440f8ed11041)) (q (w 0xf0466288130a9e 0x1b2427f8a7b0082 0x2db473a44a189aa 0x3a1444944fd8472) (w 0x7e417c82d111de 0x36444e4826304de 0x16cc66d80a916de 0x44427e8d930352))) (q (q (w 0x1e7440987df03a2 0x5a408e80410eba 0xf0407680e5198a 0x1b2427f8a7b0082) (w 0x1284277841113b6 0x60435484d500f6 0x119c1ae8bb28153 0x190424b8cdb0296)) (q (w 0x241457e89db0b62 0x3943ef80a90aa2 0x1041e080ed198a 0x1b240e88a7b09fe) (w 0x2a60c0807b09aa 0x20343cd811d041d 0x1714143804116b6 0x394c7098b55046a))))) (q (q (q (q (w 0x154c72780130036 0x60403d86a90a9e 0x13fc53d80a9028e 0xc0a0b4c4d50d92) (w 0x33ac72743c193e6 0x1aa40b484ef0826 0x2a40a3818100f6 0x5c46cc416989aa)) (q (w 0x13bc18985b10826 0x1040b48551120a 0x1aa453d80c509fe 0x60403d84d50d92) (w 0x23c203dc0a9028e 0x3a9c2b040a9866e 0x1eec3b387fb039e 0x166c08a811b08ce))) (q (q (w 0x1b744bc8b0a828f 0x1bd438f88930c96 0x1d2c46c41698d72 0x2ed20c0c16902e3) (w 0x315c0d183df05aa 0x2c2c2b0839f06c6 0x1f843dd86dd0ff6 0x60446a888f0e96)) (q (w 0x10cc24041818a86 0x12740c088ec866f 0x160436481470a0a 0x13cc27884790a5e) (w 0x51e2c686a909aa 0x23ba0c0c459082d 0x10cc4034147828e 0x3a5c0b443df880e)))) (q (q (q (w 0x3ac2c0817111c2 0x46c66244818b1a 0x101c1ef84670a0a 0x166c2cb80e509aa) (w 0x51c24088ec8943 0x398a0a3c8ef00f6 0xd8c40885890ffa 0xbdc5c28647169a)) (q (w 0x13c4407852f1582 0x39e2240c1d109aa 0x13f608d85050076 0x166c2cb8467198a) (w 0x2c9c208852d89aa 0x16340e884d502e2 0x14ce47686c90d52 0x23bc354807b0902))) (q (q (w 0x167403d4147828e 0x2e147364147828e 0x5a4477448188ce 0x13c42a188ed11c2) (w 0x16ce5c7858109aa 0x22944498a8d10a9 0x3ac2e3c8ef11b2 0x16ce2ce85b30b1a)) (q (w 0x13cc17e8b850681 0x23ba1a0c1d109e2 0x74427e83410a66 0x1b2403d81470b66) (w 0x1202299c6a909aa 0x331429985950b32 0x16cc0e884fd0682 0x135436486a9028e))))))) (q (q (q (q (q (q (w 0xf24599414780f6 0x46c28243418dba 0x14ce3a888dc8903 0x225446d8a8d10ad) (w 0x23922d9c8f1114e 0x1d2c44f45fd9d62 0x14cc45446438e9a 0x16422c45338c86)) (q (w 0x72c1b682f68c8f 0x1c0e16b87668de3 0x203c17e8413197a 0x166c0e884f109e6) (w 0x45c3ac477189aa 0x158423287f50a0a 0x45c068477588f2 0x128c30087ea8eef))) (q (q (w 0x24423381fb0d06 0x1d9c2f68cd51006 0x1ddc00387650166 0x1b240be835b02be) (w 0xb4c17d852f1972 0x1aa427884f308f2 0x1e49d81cb09aa 0x1d7c19b81170a09)) (q (w 0x16242c58db5136e 0x14bc23c80070eea 0x1b240be84f109e6 0x13541698cb90d52) (w 0x2461018d72800f 0x166c2508505063a 0x39416984d5023a 0xc7404f8090866f)))) (q (q (q (w 0xb4c26a811d0a0a 0x246072875f198a 0xc6c101872d1a7d 0x1674048409f863a) (w 0x207419b84ef1cc6 0x1ffc07586a90d92 0x5f403d8007198a 0x51c26a82d31972)) (q (w 0x1582003c07b0b1a 0x13ba048cb850a4e 0x13540488337866e 0x33143ff80eb03a2) (w 0x36d46818e6c8123 0x33143af80910b12 0x1c0e8893b01ca 0x51c169817d1972))) (q (q (w 0x1ec26a86c90d52 0x2462cd8466800f 0x11620a3c2d70ece 0x1f9c20b86010456) (w 0x8ac14b472d8faa 0x166c6f6422f845e 0x51c17d87bd0a0a 0x156c2a88a270d92)) (q (w 0x1354279852f09e2 0xac426641478d52 0x1fbc0fe8459046e 0x1ee44ab843300b2) (w 0x20446824297936e 0xe422c84170fa6 0xa5c24e84990a0a 0x72c33d82d505de))))) (q (q (q (q (w 0x1faa177c6c909fa 0x116430084170fa6 0x12642518039007e 0x1ef414b86830a0a) (w 0xbbc17d835d0e0a 0x1b240a384fd0396 0x13c42ad8551144e 0x1aa426a84f30a5e)) (q (w 0xa1c6968eb6828f 0x8e433f82d506de 0x5c17e82f7046a 0x156c0a38001039e) (w 0x1aa427884f30a5e 0x14b20a3c4d50d92 0x19ec276871308f6 0x14b214bc2f305e2))) (q (q (w 0xa5c27782ef8ab6 0x135436486a905e6 0xf243a14297828e 0xbd438a42f18dba) (w 0xa440c280b085e7 0x10ec11880610a0a 0x1eb40a58ec11cea 0xbcc17c835d06de)) (q (w 0x1d643b587650d92 0x11ec23e875d0f3a 0x128420b846108e6 0x3b466287d50fbe) (w 0x1b2426a829701ca 0x52e0a384ed0d52 0xbce07684a1136d 0x1f4c40886450e29)))) (q (q (q (w 0x141401c8459082e 0x3b4179849d0932 0x13f417a81cb09da 0xbd45d9827109aa) (w 0x1354276814b09fa 0x1c0a386a90d92 0x3314048414b80f6 0x10cc02c84568123)) (q (w 0x156c1578e8684e3 0xf840c483e888c3 0x11863548461099b 0x6d40cc476b8b36) (w 0x255c0a682b10512 0x8dc3f186830dd6 0xec0218439007a 0x1e343c4811b0a0a))) (q (q (w 0x1b2426a8e7308ce 0x156c29385510d52 0xbd4048876b0b36 0x149c2ad82ef0396) (w 0x39414b814b09de 0x1ec36486a9028e 0x51e26a8007144e 0x2d9c27e852d0ee1)) (q (w 0x1b24354814703a2 0x51e003807b09aa 0x126425187670e59 0x1a0c2828ded022e) (w 0x15442ad87050f7a 0x13cc49d852f05f6 0x1b240be8a2709e2 0x13541698cb90d52)))))) (q (q (q (q (q (w 0xa5e10186008297 0x1d7c158c59b1ce5 0x32e40a580e505df 0xcdc0be84d505a6) (w 0x5f4003807b0296 0xb4c65c86a90d92 0x27020a5c14709aa 0x1eb40fd89c90512)) (q (w 0x3941ae836f0eca 0x52c0e8893b05f2 0x51c169817d1972 0x135436486a9000e) (w 0x29d42288e8a800f 0x1d9c06781478a0a 0x26644c3414b882e 0x21c219bc8851152))) (q (q (w 0x1e944cd8a691d3a 0x68c2ce8337866e 0x1fec2a1856102de 0x163411a81f90f76) (w 0x643d5833f0666 0x44001801f002e 0x1e5c3d087cd0296 0x1b243f087b708ce)) (q (w 0x13cc23c852f05a2 0x166c26a86a909e2 0xcfe3cb8e8082df 0x105c24e84990c8d) (w 0x13f419f87d30fc2 0x11e40b780050002 0x1aa427884f30a5e 0x21e20b7c4d50d92)))) (q (q (q (w 0x236c446889f1706 0x1c0b7807a867f 0x51408a80d082df 0x2ed40a48b9281a3) (w 0x8d411c81ff056a 0x7c00b80191cea 0x1e840d180d10ece 0x11e43f084671cc2)) (q (w 0x1ec297816f0b36 0x135435484f109e6 0x51621984808033 0x1e5a0a4c001136e) (w 0x116474f84170fa6 0x12642828039007e 0x1412240c001093a 0x10cc02c8e9f007e))) (q (q (w 0x12043f089b70f2e 0xf2458540598002 0x1206441887110e6 0x120417089611109) (w 0x120634d86950a66 0x120444082e11129 0x5c11a81f9066e 0x3443b38011003e)) (q (w 0x119c730859d0b02 0x11e402c80190a86 0x5bc279852f09e2 0x135403d80070d52) (w 0x163403d859b0d92 0x10e4724401980f6 0x9c408d8d670a0a 0x38c0748ba709fa))))) (q (q (q (q (w 0x1ee473087970fb2 0x5be27684d50fc2 0x27f419bc9991561 0x23c436082e11536) (w 0x10e644088e3112a 0x165c2cd80591359 0x1e5c3d081468903 0x2b6c02c89b7018a)) (q (w 0x165c2cd801d0902 0x14b635e8ee8828f 0x10e4477889302e2 0xbc20b8c87f01be) (w 0x220c43888730dea 0x191e0e484fc8ac3 0x2e9a396c6970bc5 0x2fb427e476b81c6))) (q (q (w 0x1ec2ce81708ee3 0x158200cc019000e 0x5c644188730e9a 0x6603d858d0031) (w 0x80c16d88071b95 0x166c50489e50a0a 0x3423bac4d5023a 0x1dd2068c48105b6)) (q (w 0x14bc3648a090402 0x1aa427884f308f2 0x1e9c21d478789aa 0x3443ec8003081a) (w 0x141402c8e610f72 0x14bc364811d0b36 0x1aa427884f308f2 0x19846a240d189aa)))) (q (q (q (w 0x2c5a3c5c9b30db2 0x1e2c451479b822e 0x1e2e35e892d1256 0x1e9600e83df1ae5) (w 0x28b43d5c01308b5 0x1dac23a88ef1aca 0x80c3d284ef02de 0x28243cd81f90402)) (q (w 0x141421586a90752 0x1ece26a86c9023a 0x210c43a80e307bd 0x1c8c1c887bb8a42) (w 0x1f042b887ba8f83 0x15741c888428f77 0x13bc2a1816f0e46 0x21cc35c86f50f76))) (q (q (w 0x135443c887b1106 0x714186416f8a66 0x1eee29988dd1152 0x1f060e28a2f07f9) (w 0x14cc452838b11b2 0x474282816f0f76 0x1ecc35486c909aa 0x37c2ce859b0b2e)) (q (w 0x3a7a0b7c8ed01a2 0x1f2610087b38076 0x47c10087b30a09 0x7ca3c8c7910eba) (w 0x5bc00c47b38c96 0x1f4603d80070f9b 0x2d4a3ddc7bb1105 0x1e4c5b082b704ca)))))))) (q (q (q (q (q (q (q (w 0x13f43e48e4905b2 0x1f643d283df1972 0x1e4600e84d50f22 0x1f423d5c4750f55) (w 0x3ba3e4c2270dfe 0x1f223e8cd631732 0x1f26113807b0b1a 0x94c5b2826b1645)) (q (w 0x1f7c3df87a306ea 0x36cc282843b0fb2 0x1efe3548c8284a7 0x1fce113858d00f5) (w 0x141401f80391d3d 0x56c0b081988feb 0x1d8c144871502b7 0x9943c180ef06be))) (q (q (w 0x3a7c11b878f0f2e 0x141401d803d0086 0xf600284fd0236 0xd7c6c982b70161) (w 0x64c6d98e990ebe 0x1c52058c0c5030a 0x1fa434186eb04a6 0x10ec07180c90fb2)) (q (w 0xf405885050f4a 0x11cc203847b08fa 0x742cd8597028e 0x1b2435484d509da) (w 0x89c003801900f6 0x1e5424e87f4807b 0x3bc3be87810f6e 0x2662058c0050002)))) (q (q (q (w 0x211c1708c1f188a 0x16742e34193910a 0x6401e84ef0abe 0x89c03d86a909aa) (w 0xa7c4f9403d8fe6 0x1d3c0e287c10802 0x1d3c15bc74504a7 0x21fc3c0c8ef11b2)) (q (w 0x12043cd839f114a 0x167400e80df0b02 0x89c03d80070fe6 0x1e5626a86c9007a) (w 0x1b042e4862f1361 0x21cc45088a31132 0x1e6c1cf87808f4b 0x16742c087910f03))) (q (q (w 0x101c3d285970b36 0x37c03d879508e2 0x1b2401e811d0a0a 0x1f243f9840509aa) (w 0x1c43f8227000e 0x37c3c04791844e 0x1e563758b3c8f03 0x4c6f58d6908b5)) (q (w 0x21fc3c088a48f4b 0x1e543d687a501de 0x1f4410081fb1b96 0x1edc3bf87e30fda) (w 0x157c2ad8e7315b6 0x16742cd816f0a0a 0x160400386c9023a 0x1e4427785270fe6))))) (q (q (q (q (w 0x1ec35484d5007a 0x314077403d844e 0x119c4db878514ea 0x64c450416f803a) (w 0x9e44cc89628327 0x22a417086c119c2 0x13a3c0c8851142 0xb8436e83c914aa)) (q (w 0x23640e2874f1126 0x101c43f8781128a 0x1ec00386c9028e 0x17bc06f87c9044e) (w 0x13bc0ac87f3007a 0x167435484d50abe 0x2d723c0c22700f6 0x225c42c87918712))) (q (q (w 0x6e40e2884e8f4b 0x22343c8884e8fa3 0xade51782b68f23 0x1e943c8874f0fa2) (w 0x64e2fe81930d82 0xbc4200869b1495 0x220c3a786dd0792 0x21e4438887312f6)) (q (w 0x1c3c0859d0326 0x37c113807b0b02 0x1e063f9803d0bde 0x6240cb80a71305) (w 0x29d4282847308fa 0x135408e8481062e 0x1c5cc8d6500f6 0x80c6b18a5f044e)))) (q (q (q (w 0x35942af84ef0d92 0x80c6b18a5f1732 0x1b2435484d50f02 0x1f3401e8227000e) (w 0x89c003807b0fe6 0x29e2a8891e807b 0xb8453782a3109d 0x235443c888d0d82)) (q (w 0x29c4528227000e 0x2b7c4224197807a 0x15bc07f810301ea 0x2a3442141938326) (w 0x150c0c988711106 0x13540cb84f114de 0x1ec2c080070d52 0xf405388a5044e))) (q (q (w 0x1ddc0c7879a8327 0x1e9c6e5418f85b6 0x1b2426a805907be 0x63c113800700f6) (w 0x1b2408e859b0a0a 0x89c03d852f09e6 0x1aa40c984f10ab6 0x3420c7c03d09aa)) (q (w 0x1ec0c780190b1a 0x6601e8227000e 0x6201ec6c10545 0x66113807b0b3a) (w 0x13bc38a847b028d 0x1aa426a855f06d6 0x89c003807b0d92 0x46c6d940d18032)))))) (q (q (q (q (q (w 0x2354708888c831f 0x65e29088868327 0xb6e360830705c2 0xb6c23ec5211161) (w 0xd4c43f80df0326 0x51c203847b0e2a 0x1fcc003807b0d92 0x1aa426a822709de)) (q (w 0x9e456a800e828f 0x216417086c119c2 0x133213cc84510a2 0x1faa16dc461056a) (w 0x77434182310bee 0xd641b48705176a 0x39cc3f0879305b6 0x36cc0648505093a))) (q (q (w 0x1b2435484d51aca 0x1ec2938019000e 0x33920eec55b044e 0x118615782b50b36) (w 0x2c40ee84cd9bd6 0x13540a385270ab6 0x1c03d86c90d52 0x3443f98019044e)) (q (w 0x2c457680188163 0x28243cd8e3c81a3 0x1354277801d0752 0x6400386c90d52) (w 0x51e06880b1044e 0x640ee82011411 0x13340a380d10162 0x1aa406881470ab6)))) (q (q (q (w 0x1fcc00c822700f6 0x52c3de85048163 0x1e5c3d081150f9e 0x2b6c24087e508ce) (w 0x16636480590b36 0x1c02c859b05b5 0x29c03d852f09e6 0x2c4278855b14de)) (q (w 0x89c00c84d50d52 0x5c230823880b3 0x13cc53780a7003e 0x1aa405884f10ab6) (w 0x1354113807b0032 0xe9c3d6405980b2 0x2c43c3805881a3 0x66113801900f6))) (q (q (w 0x6600c87c911d9 0x16611b80390a09 0x56c28282891c91 0x1d7c0498e150236) (w 0x1b243f289570fb6 0x13f475986828127 0x14c470f85d70b9e 0x175c04987148163)) (q (w 0x1f943af84fd039a 0x2c42cd86c91686 0x38c113807b000e 0x644ed8b6701d2) (w 0x1b245a184d509de 0x37cc1ba40938d52 0x2ef469e89568163 0x52e5de8d3c828f))))) (q (q (q (q (w 0x141424e81471b95 0x175c32084fd1b66 0x2ecc38787150dd6 0x2d9c113800700f6) (w 0x1b24277841313b6 0x51e00c86a909aa 0x171434186eb0161 0x3bc00280c91b96)) (q (w 0x63c3bf87c70a0a 0x35920adc7e508ce 0x173c27e86830192 0x7762988e1f0bae) (w 0x51c0ee859b02b5 0x24c113807b000e 0x13bc20989db16ce 0x6435484d50d92))) (q (q (w 0xa3c0cc4093923e 0x56e5ce82310522 0x6d40ad82bf1645 0x171473a8dcb00ba) (w 0x32406386830ba2 0x1ed428280ef000a 0x63c3bf879f0f1a 0x1c0429387e508ce)) (q (w 0x1e820adc59b0c82 0x384c2e28e7515b6 0x56c00080130036 0x1b2435484d513e2) (w 0x15442af855b00f6 0x13b411380070032 0x2540cc415b8126 0x2ac0cc4095836a)))) (q (q (q (w 0x2a4402e82370146 0x95c1988b63012a 0x1e8c3e3878d06ea 0x12747348dcb0ef6) (w 0x1406280c70a0a 0x1ec29386c909aa 0x17642e2867f0ab6 0x13b438485df039a)) (q (w 0x1c04985510abe 0x25600c86a9044e 0x3bc3be859b0f6d 0x56c3848b55012a) (w 0x156c03d85270d52 0x89c00380190abe 0xa3c4a440958126 0x1b9c5a382310526))) (q (q (w 0x384c2e28e748157 0x3bc00080130036 0xb740a587ac82b7 0x176c38086410d06) (w 0x1c0458c414b8b8a 0x15442af85c6831f 0x175c0a541998126 0x33c05885050e1a)) (q (w 0x2c62e2868305ba 0x26e46dc8e190f59 0x174c055820f0462 0x33c0c786830e1a) (w 0x140588dcb0a0a 0x1f8440c86e70d92 0x1c3419982de8157 0x13f42e985d70d06))))))) (q (q (q (q (q (q (w 0x1e8c3e380ab0ece 0x6642cc86e71d6a 0x25427984130816 0x24c293855f0ab6) (w 0x1ec36486a909aa 0x24e00c8227000e 0x8dc14a8c6700c1 0x1ebc00281ff146e)) (q (w 0x2ed41b480ef1ca2 0x104c0a3876f0efe 0x119c3f089db16d2 0x15443df80a71b6a) (w 0x1aa426a85890b06 0x2d9c003807b0d92 0x8da04ac2270032 0x1dbc5da82b300c2))) (q (q (w 0x2ef43f287e112ae 0x141424e80619b96 0x162055c005018a 0x1d8c5da849d03fa) (w 0x35943be87830f6e 0xda40ee80ab01de 0x13bc5b481470826 0x1aa426a891f13b6)) (q (w 0x2d9c003807b0d92 0x36ea02cc2270032 0xe4c1c080ab953a 0x3fc18483030d0e) (w 0x223442786dd05c2 0x182058c87911ba 0x52c0e685d71d26 0x1f8408a85051b96)))) (q (q (q (w 0x13542cd80050a4e 0x2d9c03d86c90d52 0x104c0498059044e 0x2ed2030c0190816) (w 0x14142eb8e491d26 0x1d7c08d8e1509fa 0x1b243f287e10fb6 0x104c20580610b36)) (q (w 0x645b386a909aa 0x1ec04980590a4e 0x17442ec4061844e 0x2b2067c5c50296) (w 0x51e11883e1051e 0x3a545da81890685 0x1c04384805d028e 0x1e7c3f085df1cea))) (q (q (w 0x372c233877b0fca 0x8ba0a3c527093a 0xf9c0c38e5f0cb2 0x255c5da83ad0566) (w 0x7342e889f106b2 0x20640678dcb028e 0x31c282849d0fc2 0x1b2400280c50192)) (q (w 0x1e7c0ad40c78a4e 0x13cc06382b10efe 0x1c35484d500c2 0x16404a801916ce) (w 0x1674113807b0126 0x1ea202cc22700f6 0x1d7c72a8231051e 0x175c32084fd1d82))))) (q (q (q (q (w 0x13bc38a80e301d2 0xdac5a18a6f13b6 0x1aa426a80590abe 0x16604980190d92) (w 0x80c030c5971b95 0x2d9c36480051ac6 0x135400c805913b6 0x24e113807b093a)) (q (w 0xc5c0e6828b046d 0x80427e803b05b2 0x3bc6b2877f1972 0x104c52985050126) (w 0x1aa426a84f109de 0x16411380070d92 0xecc4ab40938032 0x2540e68b94812b))) (q (q (w 0x80c24e8dcb0816 0x358c3cd850503f6 0x1aa426a8005022e 0x6402c8b670d92) (w 0x31e113807b0a4e 0x1b2426a84fd05dd 0x24c063822700f6 0x1ea067c0190826)) (q (w 0x24c063822705de 0x2520a3c0190826 0x141418b849d0772 0x7340a3811f0402) (w 0x2d9c36484d5019e 0x24c293801900b2 0x243a067c22700f6 0x1645b386c9012a)))) (q (q (q (w 0x2e640fd859b0032 0x13f4320867f1aca 0x1c36485df0bba 0x31c113807b0a4e) (w 0x135406784f30126 0x51e354801900b2 0x3bc2828e770ef9 0x13cc0a3801b14a6)) (q (w 0x24c29380c7019e 0x1ec36486a909aa 0x1645b38227000e 0x3b0405740938032) (w 0x173c3208795015f 0x1d7c05740c78ebe 0x19dc1b98712815f 0x31c1af85db015e))) (q (q (w 0x1f92057c6c909fa 0x1ec5b385d71c3e 0x38c07480af0ebe 0x157c4ed84ef14f2) (w 0x135435482270126 0x1c52063c0590032 0xcea067c6a90abe 0x5840b389830512)) (q (w 0x31c24c84a5019e 0x1ec3af87a903f6 0x1b242e98795039a 0x38c07480af0bae) (w 0x13bc11389db14f2 0x164049855f09aa 0x32e2063c6a90032 0x2bc2eb80c7066a)))))) (q (q (q (q (q (w 0x276c27780e301d2 0x1354049855f14f2 0x16600c80590d52 0x5c2049c67f13c9) (w 0x16743fb85b31d22 0x13c406f80e30b1a 0x160400386a909aa 0x2be02c822700f6)) (q (w 0xf0444a8abf11d1 0x158444040c79d22 0xcfc054874f018e 0x229c6ef88848153) (w 0x38540e480a910e6 0x165c3f2875f09fa 0x1b242c685810b36 0x1044057859d0153))) (q (q (w 0x89c003807b0826 0x13c406f80590032 0x135427784d50d52 0x127403040af8d52) (w 0x45c6b185050406 0x18636484d5000a 0x10442cd85970fc9 0xa242cb8094818f)) (q (w 0xc5c0e6849d1c92 0x80427e8e150a0a 0x31c3ed875f023e 0x104420980610d92) (w 0x135435489db09de 0x1ec05780618032 0xc5444f40af844e 0x33e0b88880818f)))) (q (q (q (w 0x22a42998ab713ed 0x2a20a3c8a7110a 0x13cc06f80e301d2 0x51c0d98ec50aba) (w 0x1aa426a80c7019e 0x2bc2c685430b02 0x1c00c85cd00b2 0x1ec2ce822700f6)) (q (w 0x1dac27940a9844e 0x22dc3a38433019f 0x4742cd85050a42 0x1aa426a8d411cf6) (w 0x2a403d85cd0d92 0x150c3f980c70032 0x89c0038059015e 0x210c1c88d36828f))) (q (q (w 0x29242cd80df0ed6 0x148443a89dd04e2 0x7140a388810a66 0x642e6807b0d52) (w 0x2bc2a187f3018e 0x51e113800700b2 0x38545c88e131cdd 0x1aa426a85c51626)) (q (w 0x22a20a5c0190d92 0x51c43988a70f16 0x1642c08007018e 0x2a40a587f30a86) (w 0x89c03d80af0a4e 0x2a6113807b0b3a 0x1c9c2498da30c9d 0x16447640af82f6))))) (q (q (q (q (w 0x36ec54e89b2818f 0x1b7437a89fd060e 0x1af444688dd05c2 0x13544ed8196828f) (w 0x27f4254414b8032 0x16043a5814b05c2 0x1aa427880df00f6 0x52e35e822709aa)) (q (w 0x38c18486470ebd 0x52c44b877305c2 0x166c2cb87e5028e 0x1ec2c086c90d7a) (w 0x104c27880df0fe6 0x135411384ef0822 0x21fc06380190d52 0x1ec2ce8227000e))) (q (q (w 0x14844f0414b844e 0x22442e285d902b7 0xe0c31e83d10db2 0x1d2c37a892b0e3e) (w 0x17342c086a9112e 0x58635e854307aa 0x14140888ec711dd 0x12a20b3c6c9093a)) (q (w 0x5c6170874b0e4a 0x135406f87710ed5 0x102c4a241878d92 0x5c43b9818709e6) (w 0x23640b082e102ce 0x1aa426a80c70d7a 0x52c2a180a90032 0x89c03d85810fe6)))) (q (q (q (w 0x1674113800710fe 0x2e42003c22700f6 0x1aa426a8e610126 0x1fcc05480590032) (w 0x89c03d8527000e 0x1bd435e80ae8033 0x18403d4059872e 0x13ca030c007044e)) (q (w 0x8042ae8ba70eea 0xea450480190f36 0x1b2435484d50b36 0x18429380070152) (w 0x32e2003c22700f6 0x186662801985a6 0xada03dc1c511b1 0xf12049c74f038a))) (q (q (w 0x2a62008403070e 0x27cc057c3c507f9 0x2a605482c1058e 0x1004201838d0789) (w 0x13544ed88b4818f 0x52e2c688d90a42 0xf120b0c6c11825 0x59e1fe8403058e)) (q (w 0x205a0c3c00710d5 0x2a1c1a984ef080a 0x236c0f386c118aa 0x1aa426a858d11aa) (w 0x24e2c080df0126 0x148445a84a109dd 0x21fc2c6819991b2 0x6ce36486a909aa))))))))) (q (q (q (q (q (q (q (q (w 0x25ec0dac0eb0fa1 0x61c04981b2839b 0x13ec6b840938296 0x2a1c1a988168367) (w 0x7760f386c118aa 0x22e40ee84a11105 0x10142c688dd0a42 0x24c47888e509de)) (q (w 0x1b2435484d501be 0x24e48f81870296 0x22620feca751145 0x21cc44f85210942) (w 0x1354277840503ba 0x229c45080df0d92 0x1634354800710be 0x24e48f814b0126))) (q (q (w 0xc1c4b582e312a1 0x83e35e838b0606 0x276c117c52110c1 0x95e00384d510ca) (w 0xa2e1e289510801 0x1d340b3838f06fe 0x83c0e6c1cd0523 0x181412442b181be)) (q (w 0xb1c0ef89910cca 0x2c14327873f04b6 0x71409d857b08da 0x2d2c07f8167091e) (w 0x1af41c5892d041e 0xa4209dc74d0dea 0xac427842b7838a 0x1aa426a858d04ae)))) (q (q (q (w 0x15c449342578126 0x216c07588410722 0x1d1427880df04a6 0x219435c8c61078a) (w 0x1c35484d510ce 0x25444b442538e9a 0xe2c09d8d0718c2 0x734278413b8e9a)) (q (w 0x95c2c682530276 0x160435484d509d2 0xd2c4a841cd8126 0x15c44ce83fd02ee) (w 0x1eec07588590722 0x23740e2853301be 0x341c37c8cf884a7 0xb043e5895112e2))) (q (q (w 0x95e35e838b1786 0x100c1fe83c312a1 0x2aec4a88af08563 0x13c215fc2b106fe) (w 0x73443781b304a6 0x24c00386a909aa 0x1a5417183d08367 0x94e66f8942839b)) (q (w 0xe0c1e886d91146 0x160408e81cd060e 0xb6e29688850d7a 0x14b435e81cd060d) (w 0xb6e06f82da85bb 0x7f216fc6f51a35 0x22141e8811d0db2 0x1b744bc874283fb))))) (q (q (q (q (w 0xb7c1c2839903fa 0x211c6a4897f1286 0x37c16d887301d6 0x7f637a858109aa) (w 0x12bc0998c950cc9 0x7f448f41338b82 0x163404985331152 0x1a144a740938366)) (q (w 0x18626a80608367 0x7f65b48c490f59 0x76a105cb6b0415 0xa241f142db8bae) (w 0x1c520fec1fd07d2 0x21c444a82ef86ca 0x22540ee888e862b 0x79c31a816083bb))) (q (q (w 0xbe20b0c8e3116e 0x1e6c07743358cf6 0x119c1d48aed0f0a 0x1cc417433b8d92) (w 0x1d8c1d38316867f 0x3bc6b2877d0086 0x17dc3d787e68687 0x358c34183a70b9e)) (q (w 0x14141a180c90f36 0x2ecc6b6836b14a6 0x166c19d85311c3e 0x24c5b488930193) (w 0x1b24277801d05da 0xcee48f86a909aa 0x28243cd8e270a09 0x165c23383a9023a)))) (q (q (q (w 0xcec44a83438b36 0x1b24277801d0126 0xcee48f86a909aa 0x1aa4716867b13c9) (w 0x37c0ee816106bf 0x13bc2038411080a 0x21720b0c6a909aa 0xcec0b0886d06be)) (q (w 0x58648f8093000e 0x22420eec63118e9 0x128c2f385fb0c62 0x175c179888f093a) (w 0x19ec33b82f90392 0xd9431e870f1766 0x1c42e8871062a 0x584277840509e2))) (q (q (w 0x1aa426a86c90126 0xbe42eb8da88677 0xb4c177836519ae 0x13bc27880e50032) (w 0xcec06486a909aa 0x13c4277801d000e 0x1aa43648b6909aa 0xd7c18a40c98126)) (q (w 0x58427780c908f6 0x32635484d50126 0x1eb218ac5f70419 0x220219dc35506c2) (w 0x5840648895103a 0x148445a40c98126 0xc9c196897882c3 0x237c6878219001e)))))) (q (q (q (q (q (w 0x38c13c816f0376 0x1f940a4875f0186 0x239446a86dd0b36 0xf540c38ca90296) (w 0x7406f830f0b1a 0x1aa426a86c909de 0xb841768093123e 0x1b0423e414b8192)) (q (w 0x1c541a98193060e 0x52c208840708f6 0x247c06f830f0b1a 0xb8435484d509de) (w 0x1c3a0a5c5970192 0xd942eb8193866a 0x9e6354887f05de 0x21a4317845910c1))) (q (q (w 0x14142fd85e70072 0x127424c84a30392 0x19ec33b82f305f2 0x11ec3878bb30122) (w 0x219c17783650c7a 0x52c13c840510b6 0x1b2435484d509de 0xd7e0038093123e)) (q (w 0x5bc2828d1510f9 0x5243af80e3018a 0x7436484d50fca 0x101c052414990f6) (w 0x21e42cd85970292 0x1354277814b04f2 0x24c2c6891f0d52 0x6020a4c0c906be)))) (q (q (q (w 0x14143cb80390fa6 0xbe424e849903b6 0x24433d82f319ae 0xd9423d870f1766) (w 0x52c13c814905de 0x135448f84ef003a 0x24c00386c90d52 0x173466984ee8073)) (q (w 0xe446d86a909aa 0x306c65441498b1a 0x21b4064814911c6 0x22da064c0070072) (w 0x13c427785210942 0xe446d80c91102 0x1b2435484d50b1a 0x32621985048073))) (q (q (w 0x51a0a4c39718a9 0x37c1a1814b82b6 0x24c2c086c909aa 0x1044209858d0072) (w 0x1354277891f0b9a 0x734184415b8d52 0x306c0b7c1e70d7a 0x2174446888f0e96)) (q (w 0x6061ea8007112e 0x5bc543871b0bd5 0x9e635e81e718aa 0x263416e8cf310a1) (w 0x1bd413c88d50e96 0x37c418442dd87aa 0x61c16e88e503ce 0x101406f86bd0b02))))) (q (q (q (q (w 0x56c0c084f109de 0x160435484d50b1a 0x2aa049c0390126 0x12a2055c6f50dba) (w 0x21bc432874b1882 0x1af400386a909aa 0x1d2c296415b85c2 0x51e60d830f028e)) (q (w 0x32a447289db1289 0x56c0a38c1b09aa 0xe42c080930b1a 0x204041864e8073) (w 0x2152049c17b0e4e 0x664278415b8376 0x1b2435484d510fe 0x26ca01cc0390b1a))) (q (q (w 0x85c19340ab8156 0x77c4bc8181801e 0xe5c4e389cd13ce 0x66635e86dd05c2) (w 0x16216ece5b11b5 0x1d3c62541498292 0xbce07f8c7f0712 0x3a1afcd1d10c9)) (q (w 0x30fc42f437380de 0xacc1b487ac86eb 0x69c2ad8adb07c6 0x11862c688d88823) (w 0x104423ec35907c5 0x70c42388290752 0x157c0cf81c50376 0x1b040f381dc8903)))) (q (q (q (w 0x129620289d50943 0x12a62a182f31149 0x10344b380131cbd 0x2c3401c855b0a4e) (w 0xb6420888b5099b 0x12a41d489e50686 0x47436484d50a42 0x156c44984810b1a)) (q (w 0x2a2254c03908c2 0x13344aa452f8e9e 0x27941a182d90822 0x12a429788470752) (w 0x224c08e81870902 0x1b2426a855f0ab6 0x1046230858d0072 0x924237829b18ed))) (q (q (w 0x12062a08213090a 0x223c0a581c912f9 0x2174354816f0612 0x1b6444881cd000e) (w 0x1af4495838307a2 0x1d2c2c080390a86 0x170403284808297 0xc0409e800f02a2)) (q (w 0x1a4c0a580f50206 0x1c7c1c189b307a2 0x2edc3a5892b02b2 0x225474e86f50d7a) (w 0x150c2c0800710ba 0x1044230858d0072 0xd4c47988408297 0x1af43a5892b12de))))))) (q (q (q (q (q (q (w 0x1c43683750dea 0x1e2a0a8c0390a86 0x7140b7c8a704a6 0x255c1b388f2839b) (w 0x13cc1ef8dcb040e 0x141402182d901d2 0x28244f2879b0686 0x15740e682538752)) (q (w 0x1aa426a81bb10aa 0x149c2a185810d92 0x73608e859b0072 0x3fc1798149114d) (w 0x215c49688468293 0x9e445841498292 0x148422d8425116e 0x37c0098b910022))) (q (q (w 0x1414021867f1aca 0x28244f2879b09e6 0x11e40a483d50752 0x13a4730847108ea) (w 0x150c36486a909aa 0x14bc0b74149823a 0x7340a4855d04a6 0x10440a5811d02a2)) (q (w 0x1aa426a859b08c2 0x149c2a185810d92 0xcda0a4c58d0072 0x2aa0a5c1df03ca) (w 0x236c35e89e7072a 0x21940a580b10abe 0x163401c8581000e 0x2ae0a482e1061e)))) (q (q (q (w 0x2c32058cc431cfd 0x25e45f741518222 0x1b74170839313ea 0x25e406b818082df) (w 0x5dc181827b1562 0x23ec36e82e102f6 0x25e41c0895a82ef 0x5bc0bb4181879e)) (q (w 0xe0447d800e82df 0x23e419381210422 0x3fc36e82e10302 0x5de07f81bb1a1e) (w 0x77c0e6cce30605 0x261c193813512f2 0x255209ac6dd05c2 0x8644298ab30862))) (q (q (w 0x32a4428813503f2 0x9e610b898684a7 0x3d40818131001e 0x94e170825305e7) (w 0x3c0ef806d0399 0x261c193812112f2 0xfd20e6c6dd05c2 0x21240e681f90432)) (q (w 0x32a42908d0f10a2 0x3c0928278866f 0xcdc1a1c0f50206 0x157c0c3817704a6) (w 0x524170858d0072 0x5c443642538156 0x27fc45b4337800e 0x7e410c88e90a42))))) (q (q (q (q (w 0xbcc1878439026a 0x94c0b8833705c2 0x160401c85430156 0x27fc47441358292) (w 0x734179c1f90432 0xc3c21c8d0f05ba 0xcdc0b881350686 0x52417080ab04a6)) (q (w 0xe42a185810b1a 0xdf41c6828a8157 0x5263a7813582ce 0x5c63a589c305bd) (w 0x922055c0ab10fd 0x14844ee81e3151e 0xcac4bc868d0d3e 0x101410b8065064a))) (q (q (w 0x3f42798999001e 0x73636e80df01e6 0x1a346a2813302e1 0x1bd43a183cf199a) (w 0x255a099c6dd0e96 0xdbc04a42538746 0x18448d8acf0772 0x4944b2409588ce)) (q (w 0xbec1aa8b708517 0x104c2e2875f05ae 0xeb44ab42dd89e6 0xfa41f182d504ca) (w 0xd8c0758c5705ee 0x52444242df8346 0x217a19bc85d108a 0xcda1a1c841151a)))) (q (q (q (w 0xcde2d4884512fe 0xdd60e281bb108d 0x148408d80c91131 0x32636484d5198a) (w 0x27542188cc31145 0x16a42158943089a 0x250c206875e87eb 0xfd428281150236)) (q (w 0x13540a480c912ce 0xcdc1a185a90d92 0x275a064c375000e 0xbc4200839d058e) (w 0xe763a783c90562 0x1f9423380c9108e 0xe429386ff0ab6 0x16042cd80ab05da))) (q (q (w 0xdd400383370686 0x4cc42340c988c2 0xdd406485b30682 0x160400383370686) (w 0x11842d480390a86 0xbec20687028193 0x13540a2809109e6 0x166c23386c90d52)) (q (w 0x156c1b281610123 0x2ac23080c90a4e 0xf3c0b844118072 0x1b74436874b1616) (w 0x120609988b682e3 0x35142e084af09a1 0x17c04e88ed0e96 0x51422d875d0eda)))))) (q (q (q (q (q (w 0x3940b885210902 0x11e427980df01da 0x166c730847108ea 0x135444986dd0822) (w 0x160400386c90d52 0x56c2d485270a86 0x51601c80ab08c2 0x156c1b2809112a9)) (q (w 0x1342048c5a90a4e 0x214c10c82490592 0x2e146aa80570392 0x11c423c885108b6) (w 0x166c6668e610d72 0x25e42908955097e 0x170432984af079e 0x1bd43a58d451616))) (q (q (w 0x210436e809110ae 0x3240ad8145108a 0x160400386c90d52 0x2ac01c85270a86) (w 0x250a048c4610b52 0x28d2064c1c50b52 0x333435c80c9089a 0x1d2c36e8743079e)) (q (w 0x135445388850dea 0x2ac07585430b02 0x71401c80910abe 0x166c16f40c988c2) (w 0x2ac29380c9028b 0x32601c80910aba 0x5c644282911129 0x21b442e834110bd)))) (q (q (q (w 0xe761ce88a685bf 0x148466686b91469 0x1d2c1a08b0b079e 0x5c436e839d0dea) (w 0x160400384d505be 0x56423082ed0a86 0x2442af80ab01d6 0x15740a280c90072)) (q (w 0x2ac01c85270122 0x149c2cd80948123 0x2ac04880390ab6 0x1e7418a8682812b) (w 0x394030875d100a 0xecc23c84f301da 0x398418e85050772 0x2542cd811d1236))) (q (q (w 0xe429380070d92 0x135400c84610b52 0x2ac354809105a6 0x1a0c2e981da80c3) (w 0x1d9c3ac88050f1e 0xd6c0af836d0eee 0x24ec17d84f3003e 0xb4c03080eb0abe)) (q (w 0x135405580910032 0x149c00386c90d52 0x79c4f340398072 0xe447740618d82) (w 0x6fc1c882b08073 0x1c9c24980888123 0xc0c34d81df0126 0x24e5fd8c5502f6))))) (q (q (q (q (w 0x132204ac2c71859 0x2ae36486a90816 0x217c53d81111569 0x326003885b10ba) (w 0x229c442852d10e5 0x57e19e891e828b 0x6b63fb81b90359 0x6b414886f31101)) (q (w 0x154c3fb8a7b0222 0x57e064815f0aa2 0x50c02383730a45 0x274406f88410372) (w 0x329419282e909e2 0x217442f86dd0792 0x1aa426a84fb09d2 0x34720d6c0070b52))) (q (q (w 0x37c2da81bf833e 0x16a427d84e9123e 0x282c25c85a685bf 0x25e44e543159616) (w 0x44416f81ac867b 0x6e41f541ad94f6 0x217442f886d1082 0xcf40dc809486e7)) (q (w 0x25644a88570792 0x25414881b910a9 0x1c1b98a7b0222 0x6b42a88553114a) (w 0x25601c8c0d02be 0x57e53d811105bd 0x1d9c2e9815d0d05 0x10b40558d4a82bb)))) (q (q (q (w 0x1b2435484d50992 0x350c0ae40ab8aa2 0x57627982fd05f6 0x3fc0d6c18111f1) (w 0x225442b88810dba 0x3b5c42d42df90da 0x224a1cec85d1082 0x279a0ccc87f0332)) (q (w 0x2ac435e839503be 0x6644228843072b 0x47408882df073a 0x154c2a88a7b000e) (w 0x66601c809518ca 0x372c31a82dd11c1 0x399c25f849708be 0x1b2427f842b0b6e))) (q (q (w 0x1aa426a84f3080a 0xf5c45a80770356 0x135436484ff0082 0x2ac2a785510a8a) (w 0x1b2427f8a7b0082 0x254632819909aa 0x235204ac1870072 0x14ba055c8791952)) (q (w 0x22344428871038a 0x8440a583c08333 0x28620a5c2e114d2 0x247c06f8ca90a42) (w 0x2ad416ec6a909aa 0x29ec0888ab5113e 0xcf216fc0c90332 0xf2420082c7182e)))))))) (q (q (q (q (w 0x25ec43988790e9e 0x2a2208c0c90332 0x4c655a814b0262 0x5644bf80ff02dd) (w 0x5146a68ec88297 0x227c0a588470abe 0x4c62a181990262 0x52c453855f108d)) (q (w 0x14cc53d8111156a 0x104416f85430262 0x2ab2064c0c90332 0x13bc27f8131894a) (w 0x113436486a909aa 0x25460680c8828b 0x1b740d640c98072 0x5be37485348297))) (q (q (w 0x3a43b281a303f9 0x1354278836b018a 0x10427883130d52 0x135436486a909fe) (w 0x52c446419994f6 0x219442780ff181a 0x212421888528297 0x5de1708177192a)) (q (w 0x2c20d6c5211126 0x210455881fd8376 0x150c06f81ad10ba 0x6b608880070abe) (w 0x210455880ff03f9 0x18c430641fd90ba 0x2a1c1c086d90cc2 0x10c40f38c551122)))) (w 0x5dc44389e1108a 0x1c0fe842b0a42 0x2ef 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,57180443811881),(12,391858251249393671),(18,103366240837765),(25,604186074354943536044875022504),(28,567510734029381717),(30,1031430429688086685),(37,13825794191),(38,1035941177416278159),(39,74357424264358147099312296),(44,631425893006340754539971584148),(48,1031427681043259561),(61,12953329760),(66,544759511306622050728527675525),(69,1008923427472842921),(70,515044718053547161499015979150),(72,77380587521253595527061661),(73,42041784819391698965738100928856359044),(74,9408406988326034923605),(79,555361926703016223458371766580423472521238),(80,292758717542432797),(82,123707138310196),(83,563003285574426644),(84,9445881489759290073248),(85,67706598167939919077179444),(86,1825632288867770111421064421892102),(87,9445881489759759859872),(88,544748932320315260028465684628),(89,2353007127724150102341988797956100),(99,9445881489758954455197),(100,77073670048361380401643572),(103,287230199775830094490494017542),(104,14905261980171605827628),(123,14295408774),(130,69823350874141),(151,1144031959606591520),(152,33234594565452172490619266906098016320),(153,5172640914601323059109800831090845),(154,9445881489758484693149),(157,77078356052849585382924457),(162,3894670829275926310040325935669312),(163,42374274364974609798671181059604537429),(164,9408852893622244475037),(165,42373686073575043904725270689925627932),(168,83018967064646),(173,15100813340),(174,11510708200815722420864281815868517995403829985286),(175,6235436397760904618069),(176,1843272),(179,9445881489759759835296),(180,77380661434350473758605366),(183,4612109407376003186714),(184,77075736376471746442166326),(187,23295191478274659670533033593775999188778174824476),(188,544759510679549847462585974924),(190,382836208453361669),(192,77076068480927015890034836),(195,92365956767829),(197,31434764854408630052921380),(199,2535593389368600766685292511404082),(200,1010194134300245408827520434249),(201,4612208486565724725284),(203,123707272527926),(204,37782400265222019283951668),(214,2843651297019202258516738106942433966061445141),(217,135802303979668),(218,7121168344774156394517),(223,67707742059738821274271777),(230,347125402508865350456874771092633918521396),(236,5922750837791199965689772211765252),(238,9003051565391419875492),(250,8412674664949647474820),(254,5172571588446452936076745544892444),(261,5963320608758734235036160794886167),(263,9408978994412616229012),(279,123706333003816),(291,8523538487),(297,27203708975713965157236780),(299,77380587521253595392843936),(300,37479061866046405432672284),(312,3837314620635906121735),(316,9408663734191557623943),(325,104465886945415),(328,1148557006153785504),(331,35667370430758767548620841),(336,1107986125795221654),(337,1098984424098644125),(341,16040902799),(344,9445602263833748250784),(345,4362461201),(347,1148557008301465769),(351,9445872482560169549984),(365,88255606532848564664836100),(366,4564017585111746161296580803207232),(375,4612208495363965329461),(376,9445881521098123124919),(377,623977094391830694062000365641),(379,32988905898004),(383,69827176415294),(385,103366241058964),(390,9445872482560035258516),(394,633902378470275643323539177662),(395,34088551759894),(399,314473646569875856253933592620),(402,104465886920854),(406,99517413433477),(410,554006529867948068),(411,77077322854956099363471388),(413,1819489987679658030),(414,1148518521837527190),(415,900812843401150480),(416,1148557008100139191),(417,77077322859516874266574876),(419,66498963579883003948712076),(423,9445881518899099820187),(431,554661822953339891482188578856),(441,77075219664922918087098396),(442,123705863176220),(448,103915996954781),(458,9408978988915058090134),(461,69827377684545),(462,9334809135724735299612),(466,1819524072808636460),(471,21103887990178701400275668162767642642),(475,69826907979835),(480,869294245563105428),(482,140200686117036),(488,633902378470275642222282490038),(489,1144019871287713966),(491,240188780588241027647509028885),(494,1148524020133937302),(495,27204041057644087159070738),(501,1148557006153900192),(505,85771571437601),(506,4564017585111303070139792965017664),(531,77077544414117043620905126),(540,76167787439489185514700852),(543,9408884439714182586569),(562,20605062413339159585956242541011763204),(563,224306412503116),(574,562985691710447648),(579,554659404659050867546205044872),(592,1040457421158785193),(595,38387453479846891496267846),(615,531460493849042982),(624,75566940623001156706558099),(634,50583239688212),(635,563003284634443793),(638,35667148993257142550298631),(640,51682885550102),(643,1153060608667254972),(648,122608969900183),(662,9445881522744773222548),(691,123709890871453),(702,1135030266232471708),(703,436900846606229533),(706,1824027674583752780),(729,76166975773727347460980764),(755,1062977070777794724),(758,2576009637333004807194080471728132),(766,68913420747953181355851804),(769,1076488417872240814),(772,5071206587893929989214439466221718),(776,1071984270166769830),(778,125906229469331),(801,1157565308946088000),(808,138554371571901),(821,3726625148993387438100),(822,68725651431484),(823,9999908916),(826,69825297104947),(888,238715522013962260),(899,5172633490890096238072543470608551),(914,9408979012007419617453),(916,35667149065308140458000406),(918,9261364533069216522436),(922,69826371108926),(923,1819515279198765102),(930,1153061708313116862),(931,9298185943824139460677),(940,213856219611140),(941,436900846605959197),(942,216055242866692),(943,218254266122244),(944,4612100396326712680468),(945,213858904293420),(946,222652312633348),(947,224851335888900),(948,468429892288651341),(949,3431477246561202905094),(956,30226798351064124178899015),(964,3350811),(969,3252517),(972,3350821),(973,531472588946726931),(975,3252519),(977,3350823),(980,217707194990636),(981,31435502751195376564477957),(982,222105241501740),(983,224854020571180),(985,76473302878739515617616004),(988,216060075294796),(990,88308679923022423561880680305508105000717638728646660),(992,77380661308229890700910740),(993,8275537590726750789931661177446423),(995,3350845),(999,3252549),(1000,106113677393948),(1001,3318085),(1003,74357498236005667501957255),(1005,3252551),(1006,3318087),(1008,222657145061452),(1010,217709342736460),(1013,222108194734179),(1016,3318097),(1019,7084108205846258155548),(1020,75866847490872163976527966),(1024,1040435979809554582),(1028,633902378470230605125892939926),(1029,1044935730206638215),(1031,3984965149811403989012),(1038,47833118335029),(1039,3984965149812410720297),(1040,3837377668281373466665),(1041,287220224957064504802296365062),(1042,1026915284316102793),(1043,292763116058705949),(1073,9371909852130196578344),(1083,81919253839900),(1146,463922444504809545),(1147,463924093772251215),(1148,1107989974220185750),(1149,846776247090651269),(1150,572025880072405054),(1151,69827377684535),(1152,531476438915391510),(1153,6383316631413488566420),(1154,68726255427661),(1155,69825297276990),(1156,69823140833611887920095368),(1157,463922444504735766),(1158,69827377766455),(1160,1071984270166614182),(1161,633902378359559148983006216366),(1162,69825297047574),(1163,51682885394454),(1164,531458844581601302),(1165,47832917008437),(1166,9445881522748330311893),(1167,50583374045204),(1168,572025879938170940),(1169,47834460635191),(1170,4353927054535982620742),(1171,9408979022452780179644),(1172,4095636601008770613294),(1173,9408979022453115945148),(1174,1148557007965921461),(1175,1040442026653720711),(1176,6443139144),(1177,6443155528),(1178,35062686146501874832449572),(1179,105558754000960),(1180,572025880072536158),(1181,30240126828564),(1182,572017632124526614),(1183,4686004479957704302662),(1184,436895897662758932),(1185,105559559307328),(1187,9445881522748867313852),(1189,837769048171552933),(1190,105015844151461),(1192,106115355779241),(1193,105007722922016),(1194,85768350007324),(1195,3320765255823988736044),(1196,1098981675319402643),(1198,1107986125593690175),(1201,1148522370866495638),(1203,47834460618772),(1206,4280113054991763529764),(1208,77380587606836832189685934),(1209,100617327526020),(1210,1139511323186667668),(1211,855784546259771542),(1212,140200551833772),(1215,88521222914112),(1216,1153060607593250925),(1218,116010759012502),(1220,382843355748802580),(1221,9335097462319832735908),(1223,9076622334266440728708),(1224,8560158544446727987336),(1225,109957673000977),(1226,968374537145335958),(1227,100615448477828),(1228,12282159236),(1230,1153060605781213341),(1231,572025878662783005),(1232,563017030140600349),(1233,1035941177416278183),(1234,869298093920936096),(1235,522463190534496276),(1236,69823350833184),(1237,9445881522749001547998),(1239,2140029502323630850052),(1240,76171329691790631067287748),(1241,139100905971886),(1242,522450545815232548),(1243,30226466255621554296102916),(1245,572010484829143110),(1246,76473561146694288360972484),(1247,9335097462319832473764),(1248,531458844581601318),(1249,139100905914525),(1250,75566866777478066511241399),(1255,572025879938302044),(1256,436895898602479645),(1257,9076798001593164652694),(1259,140204578291884),(1260,562985691106377760),(1261,454914145604223049),(1262,8412616116498780954676),(1264,8412616117598292582454),(1266,47833118335026),(1267,1098981675453816996),(1268,1040433780048076967),(1269,9003042535651304448173),(1270,35667149065299893718212646),(1271,4612208495363965493268),(1273,106115557138606),(1276,563000536661000252),(1277,382843355278901268),(1278,1098977826827509908),(1280,1044935730676441223),(1281,4280081520999218651204),(1282,609126650398519927660924878935),(1283,887272904441110610),(1284,47833118335014),(1285,9445881522749001547966),(1286,62870636653085369849487502),(1287,563013731270230067),(1288,4612208482717434028061),(1289,1107989974219931699),(1290,436896998315434013),(1291,53332622934045),(1293,53199193175658590463164552),(1294,554007631661555782),(1295,4280131071041755045924),(1296,8560329705973257527462),(1297,4058752127208035762198),(1298,8560329705973257527465),(1299,562996688168853533),(1300,139650863194285),(1301,1148549312122667180),(1304,106115557081245),(1305,454910297112084500),(1306,68916151280401209981665300),(1308,572025877857533981),(1309,9003038032051945513128),(1310,1107994922022486151),(1311,139654017376430),(1312,38387490413869084560539692),(1313,55313042283370591749333065),(1314,8781695141208258961583),(1315,9445602261084499345565),(1317,74357424264358147099336872),(1318,9076838540034976899143),(1319,9372080997165997981781),(1320,103366241058973),(1321,26296165952668867930267652),(1324,1040435979809603759),(1325,4021858626415561875526),(1326,69827377725500),(1328,40878264097695864795424173682114445350),(1329,9445602263833748177041),(1330,69827377741886),(1331,69827377684542),(1332,1148524020133937318),(1333,9076843046387409870919),(1334,35667149065321336745304102),(1335,562997787881611284),(1336,126457259827241),(1337,117661166788679),(1338,463918595878494230),(1339,9076843046387410083975),(1340,562996688168656916),(1341,51682885672982),(1342,619037123143232545580559597714),(1343,69824827531286),(1344,77380661366797577248817318),(1345,124807187701924),(1346,436896997912928321),(1347,124806717800596),(1348,9445809432165856174240),(1349,77380661420849018577494191),(1350,1148541612991111325),(1352,3837283095438514528273),(1353,15301681193),(1354,1040432131183132807),(1355,12214525975),(1356,69827176357953),(1358,1108016912255041711),(1359,9445881522744773197999),(1360,1040435979809628310),(1361,3367251419139847623215925340856402),(1362,628947897897755379059177734292),(1363,117659959222405),(1364,100615380787239),(1365,79169199677481),(1367,9445602261084432236694),(1368,1148518522441531542),(1369,56631627399206),(1370,1148524020133961878),(1371,9445881522745175892149),(1372,6494006103054195196039),(1373,139101174472878),(1374,77380587633871626778149068),(1377,13422633001),(1378,1135007169977704471),(1379,125355601207437),(1380,69827377766429),(1381,8523422693281852891271),(1382,69824827285557),(1383,32989040254996),(1384,1148518522240204950),(1385,69823350931488),(1387,8486403092793753395252),(1388,119990241451739539671531524),(1390,9371972920119111884869),(1391,100615448576132),(1392,959366238378991749),(1393,1139511323186765957),(1394,1026930678417924150),(1395,15435898981),(1396,824251651749724292),(1397,15302295669),(1399,454896551270432809),(1401,9003002017000365129797),(1402,7047444454062500708488),(1403,1098981675319574661),(1404,77380587534764394274947232),(1405,564567155771003225575670390932),(1407,3136320334185749331972),(1408,56826191711672146827321412),(1409,130307430523045),(1411,9076766473646993752159),(1413,9445881522749001416894),(1414,47834460635158),(1415,106115355779217),(1416,572022030372397118),(1418,53332488708128),(1421,671100121857540164),(1422,53332421550112),(1423,522470889196527684),(1424,572010485097168925),(1426,9445881522747390746814),(1429,3837386691973973729321),(1430,69826371133495),(1431,77380587633871627382005948),(1432,4353679326865501896711),(1433,9408979023552426025150),(1434,69826908004411),(1435,76170591646364754343493792),(1436,53331616145440),(1437,125357748953229),(1439,35667149065325183559393312),(1440,563013731270230075),(1441,563013731270221853),(1442,9408965508355497582782),(1443,572024230804594735),(1444,572022030170726447),(1445,9408979022453853921468),(1446,4575283472122610548780),(1447,4575283472122811891761),(1449,2361444477154332344336),(1451,3542180230654153293840),(1452,3320778767723590647824),(1454,1098981675453816980),(1455,30830597097011191943839748),(1458,563013731270139949),(1460,563013731270271035),(1461,4353900032388126400519),(1465,35667149065323536439697440),(1467,1139516820879220884),(1468,11953868506667541897220),(1469,860252403705200678),(1470,4280131071041889673284),(1472,14610258205025279508553),(1474,4280113054993441464356),(1475,42540427859497475283016244316735316036),(1476,200664764760108),(1477,69825297129531),(1478,141304223744064),(1479,141295700901952),(1480,35062686146509021792321613),(1483,38387748641262869798314016),(1485,68723839295520),(1487,631425591586592153365460287678),(1488,69827377766462),(1489,968378385771700374),(1490,106115691372716),(1492,68725181653069),(1493,4021840617514677665836),(1494,1837529677708247086),(1495,51682885427238),(1496,563003286044188704),(1497,68725584339004),(1498,1819489987478298665),(1499,77078355872688551347273756),(1501,522468140417458244),(1503,563003286043754525),(1504,122408019317502202889207876),(1506,121502545199136),(1507,77078245480477032680317118),(1508,1130537659036631188),(1509,9445602263833278390417),(1510,9076798001593969074199),(1511,9297978721614351212598),(1512,6678284360167790911561),(1513,562985690770808864),(1514,76473782561661418051313829),(1515,77380661420849021262217422),(1516,66498484090639526938181777),(1517,959366238379032733),(1518,139654017458350),(1519,3837359659931050475552),(1520,4612154448320548937801),(1521,32946918275626545650696196),(1522,19276016969143894476424433561640673341),(1523,463906499438460975),(1524,4353895502396998729735),(1525,4353900032388126875727),(1528,4612235521360849805365),(1529,1076488417469587590),(1530,53332488675360),(1531,553999385324347465),(1532,104465885880343),(1533,1098981675319574685),(1534,9335065917328211574932),(1535,572022029701259286),(1536,572008835561725974),(1537,3837377677628094857224),(1538,48362493633385411832897618),(1539,9408979023553499766974),(1540,99517815898244),(1541,53332153114679),(1542,51682885673015),(1543,126457260343401),(1544,572010484694515741),(1546,51682885648406),(1547,83019436843093),(1548,30225949719762040749342724),(1549,81919790997589),(1550,62870636653085369849487496),(1552,88517196365916),(1553,76473782561666368001245357),(1554,572022030170832955),(1555,7121298999746791473297),(1556,53332488675408),(1557,959370086871089300),(1559,572025878663045180),(1560,7527046278734169563268),(1561,53332153073729),(1562,10219933115482406223945),(1563,720662262109577349),(1564,572025878461734974),(1565,463922444504834070),(1566,609123930057148818479163039817),(1571,454914145604149268),(1572,4612208486566060204064),(1573,77378373745324965554774164),(1574,34088551882774),(1575,4685909891720541642781),(1576,53332488675357),(1577,68725987008541),(1578,1031427680908943508),(1579,382841706011574301),(1580,1139540463197888669),(1581,9076667379610442629270),(1582,77380587606841781669765277),(1583,9335178530960543547549),(1584,1148557008569901229),(1585,761196308023378065),(1586,53332622934081),(1587,436884902143926289),(1588,130307430326444),(1589,53330676473904),(1590,562982942461566996),(1591,1044931881915957383),(1592,118209647952019),(1593,16913375373),(1596,9335097462319832506541),(1597,4612208471721847963684),(1598,1062977070777794597),(1599,990898033041580186),(1600,8560329674634894049415),(1601,4612208489316181753924),(1602,53330676531260),(1603,531478088182808646),(1604,8560329682331811217544),(1605,7084369431119534923840),(1606,87970997665813),(1607,55314481242011527596130398),(1608,6161744002556537618502),(1609,1148524020133838998),(1610,1040432131183288470),(1611,117110136520868),(1612,51682885648454),(1613,1139527816666603701),(1614,9335178535360133562461),(1615,1031424932129833108),(1616,572025879535558743),(1617,8412706195644597207197),(1620,1031424932129874068),(1621,75564874335441879278264467),(1622,454893802491289620),(1623,12147925126),(1624,10537312390),(1625,139654017433777),(1626,1031427681311695017),(1627,1040435979809603750),(1628,391858251249369095),(1629,9408911461862038323398),(1631,38386715538020300621275180),(1632,1139514621720789020),(1633,1040457421293019305),(1634,1842018980395655174),(1635,4612208489316181639228),(1636,15435898953),(1637,423386197889835030),(1638,77380587633871626241040558),(1639,4612235521359775965229),(1640,53332622778385),(1642,160629894301343519389951444589643965808644),(1643,4612208486565254938669),(1644,9334921796642577686697),(1645,12027736547755672788998),(1648,125906229543045),(1651,563003286044024861),(1652,77075773310486788989911072),(1653,53332622876701),(1654,69825498677277),(1655,69825498619933),(1656,626473226745202394265299959840),(1658,1098994319703179412),(1659,531472588476923942),(1661,9335097462319832539309),(1662,8560104498502420471974),(1663,1067469673342738564),(1664,631423777755100336306609701014),(1665,1837521980522930254),(1667,1031430430090764457),(1669,40878466961410820634091620507504132230),(1670,761196308023378055),(1671,824251651279978631),(1672,74357498236005667703169159),(1673,1107989974488637606),(1675,1153060607592603709),(1676,71637267518359673010102420),(1678,67707742059738821945376916),(1679,1153027620231053457),(1680,1416257952659451971430942870031014231900594182),(1681,307037240588872628475169177628),(1682,1148557009173881015),(1683,130307430383793),(1684,30239925518358),(1685,34088551882790),(1687,4021858626415561875464),(1689,9445872501803636400285),(1690,633901768398830479986183807017),(1691,633901773084911518938060529812),(1692,9445881518349948297423),(1693,32988906012692),(1697,4280099517803394138117),(1699,4353895502396998885398),(1700,9335047902374241239068),(1703,531458295094239270),(1704,92918531563652),(1705,35667370430758769427931209),(1707,332152148205239737023341769194789487059014),(1708,77078356151936474907336882),(1709,54432000286740),(1710,121502545084448),(1711,9408839397120100843670),(1713,531472588476825619),(1714,1918587496001439842308),(1717,8818336396986193051784),(1720,139652338819167),(1721,30830486416546749686530052),(1722,15302459497),(1723,14362787959),(1724,77380587633871626845257901),(1725,53332622811168),(1726,1008928926910300366),(1727,240187571441019956135555612716),(1728,30829305680793252013326340),(1729,191870819483724),(1730,69825498456124),(1731,16118796218247631997453358877349625888),(1733,531476438915366919),(1734,9076870067985376010409),(1735,27203967239144242988359686),(1736,901257829137551587253078556713),(1738,30224768984008543076139012),(1739,572017631654699070),(1741,14905261978522136944672),(1742,35667370430758766541848598),(1743,1044931881915957381),(1744,8781690621112601616550),(1745,8744747577974843482260),(1746,71939646596761015184359593),(1747,118211661512887),(1748,2353007120167293719528285115924486),(1749,58337533764411983830040709),(1750,572004986935435337),(1752,8560329705974398263431),(1753,1918587497101152796676),(1754,1783478785128718412),(1755,572010485097619518),(1757,77078245480485829779841196),(1758,222854899623056136557652131844),(1759,563003286044188737),(1760,414377899526103069),(1761,9076870068535266394151),(1762,1071983720276615337),(1763,4612208489316181753876),(1764,9076870068535266394247),(1765,30830929165428868883472390),(1766,1108003718115508390),(1768,3837386668332997222408),(1769,463904850171043881),(1770,436895898468089885),(1771,436895898468065297),(1772,720662262109503621),(1773,4353854987594686193683),(1774,9408979019154983493822),(1776,51682885550135),(1777,86321663099012),(1778,4686004471159463534630),(1779,3394583752918373408805),(1780,222852783929048802568889098284),(1781,468400752277233669),(1783,1107989974220185766),(1785,4280113054993776877613),(1786,118210252169382),(1787,1842007985816510510),(1788,31435871794169839217975337),(1790,563013732344225877),(1792,572025879938302012),(1793,90713736257556),(1794,6678284360168126455881),(1795,563013729055580196),(1796,531458844850053158),(1797,4686022498754864357455),(1798,4612208491515607687241),(1799,1148518522441482390),(1801,35062686146509021791985669),(1803,35062686146509020650971141),(1805,143617668984422448746939432964),(1806,3800452665381587591190),(1807,563013732344258651),(1808,563013732343963701),(1810,436895898468458528),(1812,30829748429675369062522886),(1813,468426593351049284),(1814,4612235521359440683085),(1815,563017029469773901),(1816,76169005104756330836492342),(1817,554661822953434477520529629334),(1819,4538430527368699109414),(1820,33551012273072582468943916),(1821,761196308493156485),(1823,53332152950839),(1824,4353900032388126728239),(1826,292188910518474554870438731817),(1827,436895897461628957),(1828,807168341448865030987638505513),(1829,122106193546838133239447581),(1835,15089828495700107870212),(1837,138553565610056),(1840,37480242601799905253621788),(1842,6612357715470792687868834457649158),(1845,9334903781686459678748),(1849,1783494178157273166),(1850,727940178934492589958258294790),(1860,563013732343971899),(1873,6752310062980900307046),(1876,37479061866046405634015260),(1877,123315119605163336223219774),(1878,4021858607171692167176),(1879,572022030170824763),(1884,454899300049461268),(1887,2576173057811192995662985037332508),(1894,99515802632324),(1895,8264961052936927633493),(1898,901257829137542566309928443924),(1899,139100503318685),(1900,76472859994735662764310556),(1903,217707664891948),(1905,572022030170808375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c13cc2e104f1 0x3fc07a8103108a 0x6b427981fd02ee 0x44400386a909aa) (w 0x254a0bbc55f0a86 0x4740bb41ad855a 0x13fc08880070296 0x157c53d84d50d92)) (q (w 0x25cc64a414b8332 0x14840a18ad700da 0x135443881cd1a1e 0x4740bbc1bb10b6) (w 0x157c0a588791086 0x29ec08884ff0332 0x1c36486a909aa 0xe5408e888c8297))) (q (q (w 0x219446d8a7b0222 0x15b42374199800e 0x51c39285a10b3e 0x1c42e886d1562) (w 0x2a1c31885e8828f 0x1af421881e71122 0x1014562888713c2 0x27f435e8746839b)) (q (w 0x7341708ab11952 0x1aa426a84ef09fe 0x306c29081110d92 0x47453d8111028e) (w 0x3240a5819914f6 0x13fa0a3c039012a 0x192c2f585c915ae 0x10144ee81e30d72)))) (q (q (q (w 0x1b2435484d509de 0xcf4440800710b6 0x444290800710b6 0x303443c887114f6) (w 0x254064814b028e 0x333447c41478072 0x1af43a581110542 0x21b453d86dd0dea)) (q (w 0x22da0fec00710ba 0x225421c8e3105e6 0x10b40e680ce85bf 0x2edc443811b09fe) (w 0x148416f874b0a5a 0x7f436486a909aa 0x66453d81110a86 0x254064814b028e))) (q (q (w 0x2ba471841cd8072 0xa7455142df912a 0x3c03282130492 0x1af449583011366) (w 0x73407a810305be 0x13540fe8a7b0222 0x51c0cc85430d92 0xe404a80c90296)) (q (w 0x33a064c039181a 0x1aa426a842d07be 0x210c05280cf8a9a 0x1aa426a84ff02ee) (w 0x46c08a80070d92 0x32453d811110f2 0x47401c8095028e 0x2ca052c03914f6))))) (q (q (q (q (w 0x330c46a40c9803e 0x32c468e414791ae 0x1ef20a5c7d1109e 0x1c142a586830ba6) (w 0x13c427984ff003e 0x5de49d82fb144e 0x2ca0cccedf07c5 0x7c1ef870d0bae)) (q (w 0xbdc279867b05ae 0x2ecc35484d505f6 0xbf40ae80c8839b 0x23620fec4f309e2) (w 0x330c47442df812a 0x52444c42f38e8e 0x2a3442943139092 0x276c2fe8cc31146))) (q (q (w 0x10b4219875f1ce6 0x13fc26a842b0862 0xcdc1a185210626 0xe400386c909aa) (w 0xdd407680e5012a 0x303416f80a501d6 0x2144cc43138072 0x368c19e40858242)) (q (w 0x167c23780851012 0x352442381330b42 0xcdc2d983eb0c86 0xc4c606837506e6) (w 0xe400380df01d6 0x21616f80a5012a 0x135427983f509fd 0xd0c0a486c90d52)))) (q (q (q (w 0x10020a4c375066e 0xc4e3a783c9058e 0xcf41898149108d 0xdd419b8343182e) (w 0xb7c01c8a6f000e 0xb4c0bb4149810a 0x1b2435484d50292 0x21405280950072)) (q (w 0x21b40e283ea8293 0x35e20bbc85f10ba 0x13c451a85430d72 0x305c19e8521066f) (w 0x221445386f50c86 0x5dc35484d5038a 0x113419b4343800e 0x229c4a186f50c86))) (q (q (w 0x29ec088833d0626 0x13540bb834302e2 0x36520b8c0070d52 0x13cc00f826b02ba) (w 0x45c49d82fb09e2 0x5c4169801914f6 0x1aa426a80850292 0x25401c80070d92)) (q (w 0x13ba042c2df014a 0x135421683df1ce6 0xae476f41498d52 0x5c60d383e907c6) (w 0x5de0dd81c31051 0x5dc2908c63105d 0x37c0888171045e 0x394076875f0292)))))) (q (q (q (q (q (w 0x289c1b28bb3039a 0x526020800709aa 0x5c6159833b02e1 0x24ac30982151385) (w 0x15c435c86310b92 0xa9c05f41c38db2 0x27a433082c31502 0x34dc1c289c30732)) (q (w 0x20b4039845b097e 0x70c4f0817100be 0x1d2c2b884311122 0x1c44a8845110e) (w 0x1d9407580df0856 0x3b43ae876d0ebe 0x368c40441cd81ca 0x20f2153c74b0ae2))) (q (q (w 0x325442942b982e2 0x2124007843105d2 0x1b403982b9054e 0x734687833d0286) (w 0x1c435815b0a42 0x3ac06f81490222 0x104076875f0eca 0x1b2427f811d01ca)) (q (w 0x21401c8a7b09aa 0x6620e6c0a505be 0x7c3af80b31d72 0x153416b82f707be) (w 0x67c0ad8c5706c6 0x135427984f10082 0x3cc0bc40b38d52 0xa9c1cc82810b3e)))) (q (q (q (w 0xca41e688090266 0x1d2c08a81fd05a2 0x1484443833d0dba 0x135427885431cb6) (w 0x4ce29088490222 0x22420adc2f31129 0x237a0bcc9e10386 0x2a7c64a8ccd0d72)) (q (w 0x66637a86dd0652 0xb440cc81791089 0x4543b287eb0d06 0x3984295815b0e96) (w 0x10c4216840b081a 0x10ac0888133089a 0x13c423c85430082 0x22ca099c4d509e6))) (q (q (w 0x1f944438437192a 0xf7c00f875f0a42 0x153416882d705ee 0x61c0998c5706c6) (w 0x52402081110166 0xe453d86c909fe 0x13c423c809505be 0x21426a81cd09e6)) (q (w 0x365204ac6a9014a 0xbec0ae801f06c2 0x25416981171276 0x5240e684f109e6) (w 0x21453d84ff0082 0x1aa426a80a505be 0xe601c80070d92 0x2162042c55102bd))))) (q (q (q (q (w 0xe447740958aa6 0xac45578aba8073 0x2ce1708c94814b 0x18cc64a869f1449) (w 0x526147820c8267 0xe20aecd630f36 0x1af404941798b3a 0x1d4412b409391f6)) (q (w 0x22345bb88da8333 0x7360cc88948387 0x7f642b8b771089 0x1faa12bc11d14fd) (w 0xce40c786830bea 0x1b9c3978eaf1d12 0x1a0c2fa8dca831f 0x4541d782a787be))) (q (q (w 0x1cbc24f80410d52 0xae626a86c909fe 0xae408b8311054d 0x13fc3978041093e) (w 0x29ec2ad854b09e6 0x13543738a65123e 0xa9e01c86c90d52 0x642048c7510121)) (q (w 0x1a0a0c8c76b0ece 0x254412842b98ef2 0xb7e0f38d070c6a 0xc0c18381e51811) (w 0x3a4071819085e7 0x154c60681fc81c7 0x6460dc815f010a 0xd4c08881b311f1)))) (q (q (q (w 0x23fc53f839f1126 0x70a0feca651472 0x6443e881fd04ae 0x154c42a4191838a) (w 0xc4e0dc815f0623 0x3b3c66c8ba50515 0xc4c00788db066f 0x37c07a8103054e)) (q (w 0x61c01c81c50322 0x38cc42a419182f2 0x57c53d85530222 0xc4e27d84e90b52) (w 0xce6181824307f1 0x25542a584311251 0xd4c1c48a3914ba 0x24e424f82950672))) (q (q (w 0x444716814309fe 0x1b9c5328a7b073e 0xe436486a909aa 0x61c0bc81910626) (w 0x343c4cb8c5a8673 0x70c0e682e10687 0xc0c0f281df0366 0x13a460b835e8387)) (q (w 0x29ea0e6c00709f6 0x7340cc835f958a 0x25da0e1c1c3061e 0x27cc1af83c7149e) (w 0x1cac19c81c30716 0x5e40c883130072 0xcdc00741c3830e 0x73618988db0626))))))) (q (q (q (q (q (q (w 0xf7c218811702b5 0x215c2a68521116e 0x247c27984ff0856 0x1b2435484d514f6) (w 0x9220adc1cd0332 0x56a0e6c21300ca 0x3fc07a8103054e 0x61c0c881c301be)) (q (w 0x7f4423415b82f2 0x214153897f01be 0x56c0bc81870072 0x1af45ae8c8a8323) (w 0x7f62a9815e8387 0x13fc44c80cf05b9 0x45408d8521110a 0x1b2426a8a7b023a))) (q (q (w 0xa9e66081fd113e 0x644453813d0386 0x6460ad8179030e 0x303404281fd0fed) (w 0xa5439b41c3913e 0x36b449c87e10862 0x514716854b09fe 0x1aa426a86e714ca)) (q (w 0x70c29088990d92 0x56c0c3803902f2 0x19460b8142828b 0x229c15386bd05e6) (w 0x5e40ad8191028a 0x11340984145830e 0x13544a184f309fe 0x51406f86c90d52)))) (q (q (q (w 0x61c0ad81c30b52 0x305c68e413182f2 0x4c6098887e828b 0x36f20adc6e10541) (w 0x1e8c1064187881a 0x379475585f90526 0x21b41ce83ab0e6a 0x313c632854f0aa2)) (q (w 0x135427f8041000e 0xe40988a7b0d92 0x21a4218822e8323 0x21b435e8aa50dc2) (w 0xf54395885d0736 0x8343d18bac8387 0x379424f85f90526 0x10400383ab0e6a))) (q (q (w 0x29ec36484d509fe 0xd9c52041fd8072 0xf7c1f1849f1b96 0xec408a81a30e6a) (w 0x13cc420854d08f2 0x70c06f80ff123e 0x1040c8886503fa 0x2e2c53d84ff0222)) (q (w 0x4c400384d502f2 0x64636486a90072 0x70e471897510a1 0xc2a106c26507d1) (w 0x148446a422f8702 0xe6c01c42a79162 0x36cc3d58ebe85bb 0x1bb40c380e309de))))) (q (q (q (q (w 0x13fc0208a990762 0x36b453d80c505ba 0xe436486a909aa 0x148a071c13102f2) (w 0x13ec27480e30b52 0x152c15c40e3889a 0x1b2435484d50dce 0x2ae055888c8573)) (q (w 0xec408a80cf1d7d 0x16da16ec0410736 0x113c16e85a9037e 0x38c48f84f308f2) (w 0x135427f84fb09d2 0x29ec08886c90d52 0x64401c813102f2 0x29ec16e84fe81c7))) (q (q (w 0x1b2426a84f308f2 0xe406f891f0d52 0x37c279844f1866 0x13540bc84ff01c6) (w 0x38e36486a90262 0xa9c0558ca9032d 0x1d9c00e8e168157 0x127c0558b9108ce)) (q (w 0xec433b86ed0e6a 0x13fc02081911532 0x38c36486a909aa 0x4c40bc8a7b018a) (w 0x70c44741bf8072 0x70e1f2835318aa 0x19dc0cd85dd0146 0x2a641d8814d0996)))) (q (q (q (w 0x340c3dc87890fde 0x67c00d85b7092e 0x151468e8db309da 0x313c63280850a9e) (w 0x13a406281bf0b52 0x1040888b8b09f6 0x1b2435484d509fe 0xe4098817914f6)) (q (w 0x3aaa051c0e30322 0x104c1d881150ece 0x1b2427f80410156 0xf92055c47909aa) (w 0x195c5208d871be6 0x70a0dfc5c50e6a 0x1cd40df86571b0e 0x16dc24b8dcb0762))) (q (q (w 0x2142a28d1d033e 0x11e405585a9189e 0x13a4051891f09e6 0x1040888b8b09f6) (w 0x1b2435484d509fe 0xe4098817914f6 0x29ca042c0e30322 0x18d450040a38a42)) (q (w 0x223445788d5001e 0xd9c1f282ad0146 0x1d9c6e584131482 0x3afc755849f0346) (w 0xec408a86ed0e6a 0x2e2c27d839b1532 0x1b2426a84ff0082 0x28e23c803914f6)))))) (q (q (q (q (q (w 0x13cc0518c4f10a9 0x3fc07a8103123e 0x644071808501be 0xe409884d502f2) (w 0x4c40bc81fd0d52 0x330c51f8d8c810b 0x21443f40a38dc2 0x2ae13682f8810b)) (q (w 0x102c1ef82d70571 0x9b400f82da81c7 0x4c61b2870d05ee 0x394076875f1ce5) (w 0x3720c8c4f309de 0x3c42480f3029e 0x52c13086930a42 0x52e14589770652))) (q (q (w 0x52e0a581971119 0x1d9c1688011114a 0x17d413181150d06 0x63c21d81310f5a) (w 0x119c07187930fb6 0x152c73985510fc2 0xe7c27d84e909da 0x289c3738e2d0222)) (q (w 0x24e424f8191052a 0x1aa436484ff0082 0x3b44d740e389aa 0x13c46678eaf01ca) (w 0x10414a80e314ba 0x299453d84ff1272 0x1b2435484d50dce 0x5e40428039000e)))) (q (q (q (w 0x50c22d833e81c7 0x3aac02f817708ea 0x17e29083b102e2 0x214c451809111d1) (w 0x52c44c40918432 0x98417380910862 0xc944bb87a904c6 0x16a427d839f077e)) (q (w 0x396c76c88988263 0x19dc23a8b9108b6 0x1b409887331d56 0x17c1ba814300ae) (w 0x1d7c3b383b70eda 0x104290875d0eca 0x37c07280eb01da 0x29ec08884f309fe))) (q (q (w 0x1b2435484d509d2 0x5e40428039000e 0x2944a1413181c6 0x20d2052c5a91cb6) (w 0x213c4bf81b702e2 0x1d943af87670f86 0x3ac07680411a3a 0x13cc27f80df01ca)) (q (w 0x13ec2748a7b0222 0xe436486a909aa 0x4c60988179010a 0x5ec2498da30111) (w 0x1cc4428e6b18b2 0x150c0a1805f00da 0x1d9c3b688450376 0x1043ae87650ebe))))) (q (q (q (q (w 0x37c07280eb01da 0x29ec08884f309fe 0x1c36486a909aa 0x22540bc80850072) (w 0x347202fc0e30262 0xf5c06f88850372 0x29ec422811109e6 0x4c402f888d0aa6)) (q (w 0x1aa426a84fb09d2 0x3afa02fc179010a 0x16a423c81050762 0x4c626a86c909fe) (w 0x119404886ed191d 0x45406740918b52 0x103420584310122 0x24602081110d92))) (q (q (w 0x396c05287511285 0x71445240a58b52 0x13fc0988091014a 0x1b2426a8a7b0222) (w 0x38c0bc80850072 0x16dc46b409180be 0x151408a83de819f 0x17c2058431028e)) (q (w 0x1b2427f842b0122 0x4c60bc8a7b09aa 0x51e1d28a410e69 0x1f840a383611b09) (w 0x2a620a3c4791cc2 0x10dc0a3414b8dda 0xf6410c80ce828f 0x19ec1cf82fb064a)))) (q (q (q (w 0x125c24f872f0e6a 0x4140a581471b96 0x13b436486a91716 0x33e020811108f2) (w 0x41645a813311cd 0x1cd413082631481 0xe7c1e183c7076e 0x3f4079800f0516)) (q (w 0x4ce42a81b91a3a 0x2294099854511b1 0x1b2427d84e9020a 0x2362082c42b08f2) (w 0x1354082813393a2 0x13fc09880cf0222 0xe436484d514f6 0x17c0718179010a))) (q (q (w 0x9f4130405f8122 0x33e3cf87e48123 0x14d202fc05f1125 0x61c755867b031a) (w 0x13bc2038dad1a42 0x13fc0208cc501ca 0x135435484f10d92 0x50c0b8833e820b)) (q (w 0x41442481bb014a 0x13fc020875f0eca 0xe453d81110a42 0x37c36480e302f2) (w 0x13c407680eb01ca 0x21402f84d50d52 0x1d7c3b28170814b 0x6dc4bf8041106a)))))))) (q (q (q (q (q (q (q (w 0x3b468e884f09fe 0x44406f80e501d6 0x13a453d891f02be 0x1354364808509f6) (w 0x17c0bc80a501c7 0x221c29080e2814b 0x5e401c8a7b020a 0x21ac042805f014a)) (q (w 0x11d422a4007800e 0x1ea41dd8eaa80bf 0x7c13587670ebe 0xbf417d84791d5e) (w 0xe200fc2d309e6 0x1e0038085159a 0xac452382c11461 0x28fc30740398372))) (q (q (w 0x92413a8978810b 0x26fa052c6dd064e 0x163463240e383c6 0x4c608e8bfe820b) (w 0x9820a3c39714a1 0x18cc640414b937e 0x5c60e2819882bf 0x26cc65a8a830295)) (q (w 0x52e12682510532 0x5de0f380770c6a 0x35420bcc1bd07f1 0x33fc2f2418d80da) (w 0xe04181418f8bd2 0xe2c1e8419181fe 0xc2434a83030706 0x666659860c832f)))) (q (q (q (w 0x35ca0a5c1e70295 0xc467f41bb8086 0x2422018c5e90bca 0x32cc5ee84690852) (w 0x24bc2208611053e 0x252a033c0670436 0x6fe183830305c6 0x21ca0e1c6af09dd)) (q (w 0x15ea0fec8430722 0xae624782a78a6e 0xe2c107813d02cd 0x83e329861082cf) (w 0x6ea16dc65f0891 0x1414480831d093a 0x28f400741bb89aa 0xbce1d08de885bb))) (q (q (w 0x255a112c2990449 0x347214cc55b0a96 0x2e24322431381be 0xce673285b0866f) (w 0x100a19fc1210655 0x36d21afc1b91462 0x6e409a43738f3e 0x83e215820e826b)) (q (w 0xdd614583f11401 0x32dc1738a2b1221 0x3461d080d0870b 0x26741c882c112e1) (w 0x262406482f6872b 0x9ac12c40c98d6e 0xe760e785ec84b3 0x2a421d7c29b12e1))))) (q (q (q (q (w 0x31841e243d1898e 0x2c2a1ecc74307af 0xf7e37a87410972 0x208a1f2c2a50649) (w 0x345c40743f58de2 0x9dc1e2440185ee 0x6e44ce894707fa 0x1b4c6a9440d8722)) (q (w 0xac38c817a8823 0x2e92209c5e90bc6 0x3fc186442998f2 0x10a4201442d8372) (w 0x2a24522442987fa 0x10a41c78abb174a 0x1bc6ec44298b92 0x107c07e841280df))) (q (q (w 0x87c30944138d72 0x17a210fc2610882 0x10e635c85e30f66 0x17a2227c45d0285) (w 0xfea22ec41f03e2 0x11860518ba50582 0x13c419c8cc50fbd 0xce635486c909aa)) (q (w 0xffc34286890331 0xe7c372819f0e46 0x125c6cb872f0b6e 0x15146e58495093e) (w 0x10419c85430a9e 0x162c4dd8a7b0856 0x66639586c909aa 0x224a232ca9310d5)))) (q (q (q (w 0x2b0c43041318262 0x714214813088eb 0x1b2430c819911b2 0x17a2098c00708ca) (w 0x3ac4b384051c06 0x4c41a9839110aa 0x186423286b90b92 0x18640cc4131800e)) (q (w 0x120612b88928333 0x4c40cc807b0562 0x2544127407b800e 0x95c21488868333) (w 0x212450a88af038a 0x27a40cc80771aea 0x1ec1c7837f0722 0x239c00386190262))) (q (q (w 0xf7c29b846e80f7 0x251c24783d71616 0x1ae447786d9124e 0x19846ee413188ca) (w 0x23bc1eb8abb090b 0x2152098c13108ca 0x2364249c4d513a2 0x23bc09a8291038a)) (q (w 0x2c2c29b8314894b 0x1ae436c83d7124e 0x23bc15b88d88953 0xa440e284a8856f) (w 0x1336330860e8993 0x1ec47384a50261 0x2a5c600407b800e 0x154c2c58c210852)))))) (q (q (q (q (q (w 0x10b442a84650c32 0x7142148480894b 0x119430c84a511b2 0x10a603d800710fe) (w 0x92a252c38b10fd 0x79c071895113d2 0x2152268c5c91a0e 0x10b446c858b19d6)) (q (w 0x10a403d887f02e2 0x21d403b81988853 0xe3c1bf838b13d2 0x10a621488e689e7) (w 0x225a098c13111cd 0xae44a3452b9816 0x10b4477892d0276 0x13a443f86bd02e2))) (q (q (w 0x5dc57388de8277 0x4ea0b8c8b310fa 0x10a4098817109e6 0x1ee003861900f6) (w 0x38c12b84611125 0x1cac30c8d750b92 0x35d426488ee8263 0x21ac66484fb0262)) (q (w 0x2002098c44d0c5a 0xada09dcba50242 0x4ec449825713a2 0x25446cf8c6f001e) (w 0x13544f4885510fe 0xe2c1c8837f071e 0x18b443581311992 0x1ee003861900f6)))) (q (q (q (w 0x10e42028b1b089d 0x215408881b90826 0x23642c589d114f6 0x1aa4176875109aa) (w 0x23bc23284750c32 0x87c00741318e9a 0xa8c4ac869505c6 0x3a40208b5e82e3)) (q (w 0x26ec53d85b1018a 0x162c35484d509e2 0x23640b888550aa6 0x33ec3a688ef0ea2) (w 0x1ae42e4847508ba 0x4c443f861908ca 0xca074c4650b92 0x3a41c7838b0e36))) (q (q (w 0x119435c88e70b92 0xce03d80070c32 0x3a620f81e903b9 0x3cc68e81210901) (w 0x38ea098c4fb09d2 0x4c40b8c00f182e 0x124c46c858b0372 0xc4c00f413191b2)) (q (w 0x29ec19c8111022e 0x13a41698cb91376 0x1aa436484d509f6 0x2b2c098401f8b16) (w 0x4ec00741319aea 0x1784678413b86ea 0x1a3c416845f0352 0x184c16682c117ba))))) (q (q (q (q (w 0x110410d892f0c22 0x172435c874d02be 0x3cc0a2415f80ee 0x3a0a2c4fb09d2) (w 0x57e35c80e902be 0x5140af8375001d 0x1ae407487510b16 0x4ec44641458372)) (q (w 0x51409d884482bf 0x3a412b815f142a 0x172407186b90ea2 0x13a409885230c32) (w 0x3a643f875109f6 0x4c627d8d711819 0x3a63a680e911dd 0x2bdc18380671d99))) (q (q (w 0x662033cd750c32 0x264403382e313d2 0x1af42688d7500ee 0x1ec3a684e901d2) (w 0x19e00386190066 0x5c407981211a39 0x7c448837501d3 0x21f450a88530372)) (q (w 0x1dc46f858b05be 0x22cc57388d711d6 0x7e30c84fb09d2 0x22bc43a8a151091) (w 0xe2c4f4824f00ee 0xe3c1fb837f0722 0x1864019801f00ce 0x1ec3a68751000e)))) (q (q (q (w 0x7c2268522803f 0x13ec274807b0ea2 0xce14f8664803f 0xe40e2813310a9) (w 0x21fc12b8893057e 0x135445a88e102ee 0x14dc1788a968073 0x249c247857b14f6)) (q (w 0x1ae42d4858d128e 0x238415b86f5026a 0x13a4435803911de 0x21540dc80e88073) (w 0x95c449837513a2 0x23640bb858b10fe 0x2e3c45a886b11c2 0x188c30d80390ea2))) (q (q (w 0x13ec27480070c32 0xe600f86ff09aa 0x1dc0cc82110901 0xdfc55d88b510d6) (w 0x188c01c80070c32 0x29ea033c01f000e 0x664108858d152e 0x22d44358077056e)) (q (w 0x188c30c837f1576 0x7c01c8067000e 0xe431080068073 0x214309401f803e) (w 0xe3c1e284848073 0x7c45240679576 0x9844f484cc803f 0x106c4de407b8db2))))))) (q (q (q (q (q (q (w 0x1bdc2b58726810b 0x4ce0fc820e81d3 0x16da09ac6651415 0x1d9419d413b8986) (w 0x19242bb871e828b 0x5c61ce82f882bf 0x4d20bbc2d512ad 0x1934283413587be)) (q (w 0x29120ccc9c304c2 0x72c17c41dd8cc2 0x95e29d8156843f 0xd4406d853d09cd) (w 0x357a151c2e7138a 0xb8457042b78b46 0xafe1708ce08573 0x358a16fc6c118b9))) (q (q (w 0x1b1449c42f18dae 0xdd635289ce8627 0x57a209c6d70f35 0x1ac4667415f8d72) (w 0x107e35a8d428837 0x36ea214c6231ba1 0x18ac6fc442d8dba 0xa5e36a82968873)) (q (w 0x382a227c6b31c25 0x1acc706445d8d9a 0x11863588bf088bf 0x331a177c6b105dd) (w 0x1ac466b44758d5e 0x124e3698a6c890b 0x3792264c6b11421 0x1d3c3e044cd8da2)))) (q (q (q (w 0x10363a6840c89a3 0x27b2273c6a50e1d 0x1acc2ee44f3840e 0x14be30f8d908a5b) (w 0x24a298c69b0ff1 0x140ae4093872e 0x2b621980ac800b 0x25620aec6d719a9)) (q (w 0x31a2299c6bd072e 0x1a8427c85e104fa 0x15d4183869b0e4e 0xe5c08583030d7a) (w 0xb7e16f8d328a6b 0x132229bc1c11b55 0x1b5427944c986e2 0x1636b800489e7))) (q (q (w 0x6ea0b3c74d02cd 0x102c51941bb8dae 0xe5c07f81b28a77 0x1c8469384028a7b) (w 0x1536028833c8a83 0x150c202872d0e4d 0x158659789468abb 0xc144a38a3b0121)) (q (w 0x1ea048ca9f156e 0x2fec0ef869f05c6 0x15b635e8397028e 0x24635e82e10121) (w 0x28ea2b7ca6b0e69 0x10b21c1c6bd0706 0x18bc19786170a22 0x9840ee821d0cc2))))) (q (q (q (q (w 0x25e436e85c90546 0x6fe4d981be8547 0x13c2288c2e70545 0x186426a89670aba) (w 0x21aa2aec6a9000e 0x26cc15145718c46 0x1af447786f503ba 0x239c2e48cfb05c2)) (q (w 0xa8e30c84650ae2 0x26ea2cbcac310d5 0x372a2d0c4d5150a 0x10419c854f0a8a) (w 0xce636484d50a06 0x13542c589bb0b42 0x133409987348b43 0x2a62099c58b1376))) (q (q (w 0xec439a45b38dca 0x162c4dd85f10b83 0x9822e3c00709aa 0x3a423745118a22) (w 0x1ae44e185110c96 0x5a2074c1dd0dea 0x1d2c237859f0aca 0x3a442a8a1511b2)) (q (w 0x21427484fb087e 0x1ae430c85970b92 0x15c4473830f08ca 0x2822042c00710fe) (w 0x2c34215861303f2 0x1b6408e80070c32 0x15c447385c911de 0x3a6449801f08ca)))) (q (q (q (w 0xca2099c3ab0265 0x224a0b4c6910d3e 0x21fc04281dd903a 0x5444004085803e) (w 0x291430982a90856 0x1c30c86e1043a 0x15bc27f41518b92 0x135437083b10b3a)) (q (w 0x23bc3648619087f 0x15c447385c9010a 0x1204003801f08ca 0x3a2042c08511de) (w 0x13ec27480850546 0x172421f4085800e 0x1864232857111ce 0x7c3648085000e))) (q (q (w 0xce2042c0850902 0x189c61984ff092e 0x13ec47288831ae2 0x3a600386c909aa) (w 0xa8e472861b11d5 0x194c197839f0e69 0x44430986110d3e 0x1b844dd85030856)) (q (w 0x150c08243398b16 0x12062f884fe887f 0x23820dfc6bd037d 0xb4465b451195ce) (w 0x1684074897905fa 0x2362074c5ef0d52 0x21fc07485658a42 0x9cc0e4844d003e)))))) (q (q (q (q (q (w 0x1dc30c8c89049e 0x1c28882191aea 0x2b8c4cc40e9810a 0x144404280e90166) (w 0x207443f40e9800e 0x7c074856f9126 0x15b418884f08b3f 0x1aa426a813311de)) (q (w 0x3a444985110c32 0x1c042859f003e 0x3a60038d750aca 0x32dc34f82e700f5) (w 0x1592099c21912f2 0x9cc09988ef0b42 0x186410c824d049e 0x1dc28885ef089a))) (q (q (w 0x774003887f1aea 0x77643f801f010a 0x10ac65b89231125 0x253414f8da51b42) (w 0x97c10a824d049e 0x37c0ee81bf04b6 0x35d4288807701d2 0x3a604280070c32)) (q (w 0x321a0eec2a90145 0x330c21586c909aa 0x23aa2b2c0e9010a 0x171c477456d8b42) (w 0x15b60038cc90ada 0x167e088858d1875 0xd4c2ae864b067a 0x26dc00180010192)))) (q (q (q (w 0x332435c88e711ee 0x259c23c8085000e 0x1aa426a84f10a8a 0x7c07485cd0ada) (w 0x28a001c56510fe 0x1c30c81510266 0x1c30c85c901c6 0x942051c08501d2)) (q (w 0x78c0cf8169035a 0x167c19e8d1d01c6 0x13ec47388b500ee 0x332400f80e909d2) (w 0x15b404280070c32 0x28c43f800301be 0x224a001c8d9003e 0x32600f80031c7e))) (q (q (w 0x21fc064881d1119 0x33240b0801f0006 0x7c2b780070146 0x18540c6814a8007) (w 0x3a404280070c32 0x74420040038006 0x336c29484fe803f 0x11ba042c7dd0fc2)) (q (w 0xf7a051c5690ae6 0x19c49340c98792 0xffc162897081d3 0x52e1aa8bb48267) (w 0xf8c17d839f1425 0x63610e826082a3 0x17720d6c1cf0ec9 0x100a1ffc67f082a))))) (q (q (q (q (w 0x9821d7c3fd075e 0x1b84685429b8536 0x244450244018432 0x1cbc1cf86530c22) (w 0x162c19c8679120e 0x7746e243398dc2 0xd5c1b387ac83bb 0xd6c1b687ac86af)) (q (w 0x107c207896c86cf 0xb5417d41d783ae 0x185c34f8cb6882b 0x241c2158653073e) (w 0x1b842818501127a 0xd8410682f6883f 0xc740218500841b 0x24fa294c6d7023e))) (q (q (w 0x330c6e2842b0ca6 0x86419c455d8d9e 0x44455443398d9e 0xce631983388acb) (w 0xb4c0e881cb02b9 0x15b619d83e882bb 0x11ae234846b0b4d 0x3c22b7c4db0a05)) (q (w 0x2b62078c7590efa 0xbe208dc75f0236 0x13746ed459f8036 0x16dc5908b808b43) (w 0x7ec4e045a79af6 0x293427f45c78776 0x174628e88d88b9f 0x173e48385cf0e69)))) (q (q (q (w 0x168404f828f0f5d 0x137408b82f10826 0xb4c3558cad073a 0x27e49d8acf04d6) (w 0x27c08fc11f1661 0x16cc391409f85a6 0x74450f8aee8b67 0x178606f8af28ba7)) (q (w 0x17b635d801f1042 0x20022f8c7af1759 0x39c3b245f5974a 0x174446145f781c2) (w 0x17de2fb83668bf3 0x2af2064c6dd0191 0xf2423583150ad2 0x1bd435d86dd0682))) (q (q (w 0x224c54b8e1c8bfb 0x163454b85008c0b 0x14a41dc8e288c23 0x187e1698d468c2b) (w 0x18421cac5750729 0x4dc19e88e714e6 0x147c1c784fb0522 0x11bc0648610826f)) (q (w 0x147c27d88e714e6 0x4dc49385690ae6 0x131c45941378d76 0xf245fc46119072) (w 0x163430284930a02 0x239c45a8a7310d6 0x147c607860589f6 0x246c4494137826e))))))))) (q (q (q (q (q (q (q (q (w 0x12a418a85fd073e 0x1b6407480670ad2 0x16a435d84fb026e 0x12a62f0881e826f) (w 0x171c49d811f0bed 0x332a2f0c6cf05a6 0xc1a321c11d077a 0x2bcc5c34647820e)) (q (w 0x23d433e84108c9f 0x1aec09e84f88823 0x174c47044df89be 0x332445a45d390d6) (w 0x2ed427e87648cb3 0x1a0416a82d7003a 0x744577882105ee 0x37aa341c6c90c52))) (q (q (w 0x1684347c0f11d52 0x162c2e385e11d5e 0x178636482d3023e 0x1a4607080e70235) (w 0x6c41b18683104d 0x103c02d80208d27 0xd5c6cd402183a6 0x13142ab85b88d6b)) (q (w 0xe9c15783e68aaf 0x1f8472546b58d6a 0x23d418f46f39642 0x8e218fc4db0dda) (w 0x16c2ef845b169e 0x1024138876503a6 0x67c57c44098fc2 0x1bde3648b968ddb)))) (q (q (q (w 0x216237cc1a3109d 0xed40b84701834a 0x5c6169811f0b42 0xbe408f8c250739) (w 0x5c616985a102e2 0x174a1dac1a5108d 0x21fc31e846506a6 0x17b447045d395d6)) (q (w 0x21ac43f846506a6 0x174c35d871f0d32 0x174c1c588a48ba7 0x17b62c08a168ba7) (w 0x1c0e1e586630e8a 0x20ac58780990119 0x16c40cf81af097e 0x2aec38188630b6a))) (q (q (w 0x28c420837f071e 0x15d42a184fb10be 0x198c3a240a38ae6 0x1c0e1c78abb078a) (w 0x12ec1f98b0f0119 0xe3c1bf819f0e06 0x245a046c46f0e02 0x238457786750306)) (q (w 0x12fc1da808d10fe 0xd4c2c685b50b62 0x2346288cc0811b 0x15d42b485730146) (w 0x4ca046c5d30a86 0x12a400f40a38382 0x191c441401f8d76 0x18f434c869b003e))))) (q (q (q (q (w 0x249c283872311ca 0x1bd42a041338d76 0x16d4380819f0d76 0x15cc2ba85430b1a) (w 0x4ce232886b0266 0x211a1bfc6ed0b69 0x150c2ba84a998a2 0x4cc45486f50e46)) (q (w 0x7c43f41338d76 0x1a64283863d11c2 0x15a635d872308ca 0x15a22b9c2471125) (w 0x1aec391869b0c8e 0xff22b4c08d10d6 0x74443f45d3833e 0x1c8431e88e10bb6))) (q (q (w 0x162c39986e50cee 0x191c1cf85d28c8f 0x162c3648aeb0b6a 0x1aec2b4854306fe) (w 0x4cc2c5886b08ca 0x41c327437f811a 0x18f434c801f10e6 0x1a9c35d85070e46)) (q (w 0xed42da45699142 0xdfc2b485430aea 0x23443581330b16 0x1a0c43f408d88ca) (w 0xfa4435813391c2 0x1684260840886ff 0x147c44988b51b36 0x152447086ff0122)))) (q (q (q (w 0x238447788550d4e 0x1b242da85b710d6 0xd4c1bf82df08ca 0x2340d5858d011a) (w 0xdfe16f88548123 0x1bdc43581330de6 0x2e2c1f485b71af6 0xd4c04881ab0b16)) (q (w 0x10fc3914091811a 0x102635d88ef0dea 0x7c379837f10fd 0x18f434c846511c2) (w 0x150c37b85070e46 0x1aec2da85b71af6 0x10242c58b8b10d6 0x7e04680910356))) (q (q (w 0x11bc302841d09bd 0x247432480c907d6 0x80c54b831c811b 0x1b24473889305a6) (w 0x3246be808c8123 0x239c2b880910682 0x23bc1c5806710fe 0x7e00f84fb114a)) (q (w 0x21aa046ccc103f9 0x694046401f803e 0x2460d28854811b 0x1c8c2ba854317ea) (w 0x23bc00f86bb0dea 0x1a046c5875e803f 0x1bc417c80e701c2 0xa143f289570396)))))) (q (q (q (q (q (w 0xd4c42a8abb1642 0xedc2c58d7b0722 0x162c2db86f70d56 0xe2c435887f0d92) (w 0x2e941628d1e83fb 0xe440d283f31cd6 0x1aac0b88abb071e 0x2341a9858b0d92)) (q (w 0x229400f81fd10d6 0x20ec28f8992811b 0x1b94399839f0146 0x16d42db85430e46) (w 0x2342c586c90d76 0x326c44940a3803e 0x88465b41fd90fe 0x27c1ce85e086ff))) (q (q (w 0xb4c29485a11d5e 0x1b24355858b02e2 0x298c2ba83f2813f 0x5c60cf86bb075e) (w 0x5c41cec6431125 0x69442241718b16 0x2340b8801e87d7 0xbe200fc8a50146)) (q (w 0x16841698529035a 0x23635586c901a2 0x1304051c51f1169 0x14941d1895702e3) (w 0x23444986dd062a 0xf8c2db8d7b073e 0x13ec1f482af056a 0x15242608252811b)))) (q (q (q (w 0xad42da85b71af6 0xa1445a83e907c6 0xb7c4d9851f10aa 0xd4c00f808d10fe) (w 0x6ac477858d10d6 0xc7c265408d803e 0xe9437b87f10fc2 0xaec1f185b71af6)) (q (w 0x162c36483e9056a 0x2340d5886b06a6 0x150c2d9408d803e 0x10242c586bb0b6a) (w 0x7c0d5801f011a 0x147c59d401f91b2 0x5ec62f869909f2 0x1aec08081b91a32))) (q (q (w 0x162046c3910aea 0x3b5202cc5750216 0x20443f286290d22 0x35ec2db86f70fc2) (w 0x42e3648b210b16 0x45656c81150235 0x2de2008c1f50022 0x46e76a882101ce)) (q (w 0x46a0d6cd830ac5 0x326c2b9410b8216 0x5ac085411b90fe 0x20443e7811b1daa) (w 0x2e3c37b87e10fca 0x152400186ff11c2 0x35ec43585a9003e 0x229423285b70b6a))))) (q (q (q (q (w 0x18c0a1410b834a 0x42e2c6810a83eb 0x317a129c08d10a9 0x94c45242df9a32) (w 0x15d416f410b8216 0xb7e2d08e5684a7 0x1d9c16f89170a51 0x16da18ac6c90b42)) (q (w 0x5b4010431f8dee 0x16d46cd831502d6 0x4444940218362 0x1f84349887f0042) (w 0x16d42a484670fca 0x28c36481b11af6 0x6c42db886b02e2 0x62c41040118216))) (q (q (w 0x21fc09988b503a2 0x94c02c851f06a6 0x1bd431488550202 0x16602c887e8043) (w 0x1ebc04288130a5d 0x21fc1aa833b06c2 0xacc76b83e919a2 0x6dc54b8aab1076)) (q (w 0x13fc28180210082 0x1bfc2d78d2309b6 0x215461986c90006 0x7c1ea8755020a) (w 0x21ac08580110b52 0x67c40f80588043 0x35ec23b847310aa 0x21ac3148c330042)))) (q (q (q (w 0x42c1ea87550022 0x30ca008c5a9003e 0x1634085801102e2 0x862c5831e8023) (w 0xfd2008c01111c1 0x13741b3875f0b3e 0x242c0ff803f0d02 0x106355849311ea)) (q (w 0x241c39782950cb5 0x73c08a40598cf2 0x13fc21984531cea 0xc04f804100b2) (w 0x46c37f8b8f0d92 0x28c37f8b8f114a 0x1f943f0879d102a 0x1bfc5c7831f0f72))) (q (q (w 0x1062db85b50a92 0x10202cc51f1171 0x200444940418b1a 0x4040bd8081048e) (w 0x16a43958755037a 0x20ec473839110aa 0x150c26388f510aa 0x36dc1cf872b0eaa)) (q (w 0x348c26d85030222 0x16dc2da8b8d063e 0x16a400f886b0082 0x28c36486ff0006) (w 0x16346bd40418b1a 0x147c2cb40418082 0x20ea020c041010b 0xfe41e88143016a))))))) (q (q (q (q (q (q (w 0xe7c20284231332 0x2d6269890709f2 0x3c32586491861 0x50c27087270046) (w 0x4442e486e10a62 0x2d447a850311ce 0x5ec43f809f1126 0x15d41c881010a6a)) (q (w 0x1bfc5c781a510aa 0x1b240cf86bb0006 0x179c2e486388047 0x8c008409f8bd6) (w 0x16a400f886b0082 0x7c27d874d1ae2 0x21405188a50b52 0x17ec0ff865c8047))) (q (q (w 0x23d421884930cfa 0x21fc3378c9e8083 0x10473a81c9039e 0x206408a800100b6) (w 0x21ac3f087e50f42 0x1634001872b1126 0x30cc2a484c10eaa 0x16a43648e3f020a)) (q (w 0x1402020c55707aa 0x23d4218867d0416 0x16a4020801e80b7 0x16d2020c0230022) (w 0x22d205ac5830a92 0x152020c51f0082 0x11bc03180970442 0xd1c03e8083001e)))) (q (q (q (w 0x6dc0808a9709c2 0x239c2e486d90222 0x326447a85030856 0x348c41d852509b6) (w 0x16dc6bd84c70982 0x1aec00186ff0b6a 0x15d445a86f50d92 0x104008858d10aa)) (q (w 0x7c01183d50eaa 0x23d2008c51f0b52 0x6ac008401f920e 0x23ba008c0850046) (w 0x16a4045887f026e 0x58c56740238022 0x2e3c011404182ca 0x75a011c3d50dfe))) (q (q (w 0x190c011408581ce 0xbe407383fe8217 0x1f3c1b381d505ee 0x2c843f287e112ae) (w 0x224c2fe88ee8237 0x13ec37f8b8f0b52 0xefc39a413387aa 0xedc473811b0cae)) (q (w 0x238444988b50672 0x169a08dc8551af6 0x238442a8085022a 0x1b242d4808b15d6) (w 0x2bac364831f0236 0xc04885a90116 0x42c099808d0022 0x1f92046c10b03fa))))) (q (q (q (q (w 0x1f92042c085022a 0x19e426d879f08ba 0xd5a048c8f500b6 0x42e56989a91692) (w 0x45643f866f037d 0x46e0468e3f1149 0x1a9c36480b50109 0x6dc26d8c04810b)) (q (w 0x4ce42a81ad0202 0x84447783cf196d 0x21fc08a810b05c2 0x1f843648003010a) (w 0x16dc2608d7b016a 0x1f943cf805b11ce 0x20ec0398133016a 0x131c47088a51126))) (q (q (w 0x1b2400186ff0982 0x35ec0468011044e 0x28c08d85b50b6e 0x2340d588a4810b) (w 0x8c4524085810a 0x23ba011ce3f0c86 0x2e3c1ca408d8522 0x1aec37f8855114a)) (q (w 0x38c2a688ee8217 0x18c42ae8cc30802 0x1e8c02d88e70b92 0x13042a4889308ce) (w 0x13ec2db85b51af6 0x69422682270d92 0x16e01180850022 0x10c404884c51aad)))) (q (q (q (w 0x20ec03981328123 0x16d46bd84c1098e 0x239a08ac6c90b6e 0x15d4080855d0122) (w 0x1aec44988550216 0x21400882270d92 0x4540d5805b0046 0x4400186ff00b6)) (q (w 0x5c20c40238146 0x36d200bc45908aa 0x8a02dc0170f9e 0x1f743d040238b1a) (w 0x2462698c14810b 0x42e01186210145 0x1aec4738bc501d1 0x23ba085c58d0216))) (q (q (w 0x35c408588930c86 0x38fc45284fb0216 0x147c6ba410b9126 0x186c45041158046) (w 0x147c32c411b9146 0x162c1ce41338046 0x67c00888a5011a 0x23608581ab0216)) (q (w 0x1124145897903b9 0x172425a80e30a3e 0x4cc08a8dc51986 0x440118619011a) (w 0x16745fb401189f6 0x4446c40239532 0x1b846f740118a3a 0x314078408d8432)))))) (q (q (q (q (q (w 0x38e25a8664818b 0x6441618a1b0491 0x1cc0db807d03ca 0x45629c85788217) (w 0x139a099c40b0a59 0x269c27841378aa2 0x5960fd8e1a82c7 0x2fac24c867d09fd)) (q (w 0x226c008889c82d7 0x5c61c7850682db 0x230a0c5c519119d 0x62c0d6c0030022) (w 0x75e2058b7c837f 0x185a0eec6c511a5 0x233a0c6c5c9031a 0xb4c69441fd8006))) (q (q (w 0xa2e0758ace84a7 0xa4638886690e29 0xb0e32f84431975 0x83e49c820f09fd) (w 0xa4210fc36f043d 0x151c23343158c7a 0xce61d48c84863f 0xcee44580031111)) (q (w 0x36121a3c0071139 0x165447a436786ca 0x4445e438f89b6 0x1a9463d43958006) (w 0xefe2d1846e873b 0x149c64c43f58b4a 0x11e402f43ff89b6 0x10261b28c2e80bf)))) (q (q (q (w 0x15dc39386491a31 0x10ce24e8956883b 0x1b6c25b84bd1a01 0x114e26c84f0887f) (w 0x6262d881890b71 0x112a22cc44b0a25 0x19b4278445d8956 0x12ae2c885b088f3)) (q (w 0x12f63a48bf30a25 0x11e2265c6a513dd 0x26042ec44798d52 0x137627a867d0a86) (w 0x137e1fe894d0805 0x138669d867b09cd 0x185c30682190c75 0x136c70f84fe89f3))) (q (q (w 0xbec07681da8a0f 0x76e1aa82d505f2 0x30aa13cc12504f1 0x283c577452d820e) (w 0x141b985a08a5f 0xc2a888f0800b 0x1a6c38b830686e7 0x24d427745498d7a)) (q (w 0x15542dc454d8d66 0x12c405b455d898a 0xb1451845638182 0x15ce0d285b88ad3) (w 0x15d6137826907d1 0x5ca2cac5c91441 0x55a2cfc0d301ae 0x169e0bd81578a72))))) (q (q (q (q (w 0xfea2d9c18514c9 0x31a019c7410066 0x15a453140c78372 0xfcc2da4569948e) (w 0x176617580dc8ba7 0x2fa22f0c7cf002d 0x164c2e045fb96d6 0x17f600e89b68b83)) (q (w 0xf7e36d83d707bd 0xf663a686db07b1 0x144a1efc74d07bd 0x2002190c6a10642) (w 0x101c5014605984e 0x191e24f84548c87 0x193e2c784c10e5e 0x163c32dc4c10b61))) (q (q (w 0xba4095832a8b1f 0x161c4ab465d8dc6 0x19d672087308cd3 0x3802341c26707cd) (w 0x1bec5eb46918d4a 0x142c28787488d27 0xaa615486668a17 0x2ac407a81ed193d)) (q (w 0xb424684248a1f 0x21d407f8848805b 0x1d2434d8326891b 0x125c0b546678dba) (w 0xd1413a829a82d7 0x77636481dc8537 0x140427f867d0415 0x13fe00888ec8417)))) (q (q (q (w 0x112622484b3178d 0x12ce1d683a30ec5 0x110637084410fad 0x7b42f2827f13cd) (w 0x63c31786c10b92 0x63e36085c903da 0x2a821a2c34516b9 0x1b0406a834501b2)) (q (w 0x2d740698aa081b3 0x3643518349069a 0x1b0417085c90dc2 0xc2c07d818e81b3) (w 0x9840f685e504fe 0x1b0417085c9043a 0xaa2005c0d90016 0x35419786a30e7a))) (q (q (w 0x12d436082e101a6 0x1724005860f1442 0x9fc18540d58dc2 0x63e36081ed0bca) (w 0x3540c78a9d04c1 0x1b8406c800b0c1e 0x2882005c2e10b92 0x17243708221147a)) (q (w 0xafc005800f05c2 0x1b8422387d68017 0xafc19f82dc81ab 0x1b84005860705c2) (w 0x36654e818c8017 0x2d744fe837b13e6 0x2c36082e10dc2 0x2e944f989ea831b)))))))) (q (q (q (q (q (q (w 0x49454a418f8d82 0x3a197c2e104ff 0x63a197c32f057e 0x185c170837f153a) (w 0x2c2e486e10442 0x2a84150818e867f 0xe1c06c43458dc2 0x3c57b837b13e6)) (q (w 0x63419f834501a6 0x2c36082e10dc2 0x4842878aa48017 0xcbc00586c10dc2) (w 0x27f45688aa48017 0x3d419740d385c2 0x424007400b8016 0xf241fc40d981f2))) (q (q (w 0x4260d3883481f3 0x18c419e81e31015 0x135c2a5816e831b 0x128c293892882df) (w 0xf8417f8731051a 0x1b9c230847f0d8a 0xbfe35283651242 0x255a197c2e71299)) (q (w 0xf8c38a828908ee 0xcf66248b6907d2 0x21621d80850291 0x1ea0a4c64d02e1) (w 0x35fa0b8c6970dfa 0x35ec2da85b70a8e 0xdd423b8a5a867f 0xa5449c405f80be)))) (q (q (q (w 0x15c447343459872 0x3263a680c88693 0x16821a6c25d0a6d 0x1ac4710437f8dae) (w 0x10ee25d843e87c3 0x63a21fc6d11dc5 0x1abc6fe418f878e 0x6662bb81988947)) (q (w 0x300a08fc6d7023d 0x1acc0eb44b58c4e 0x87e358821e83af 0xb7a021c0430109) (w 0x1bd420e40858dae 0x5ae369816a85bf 0x15320c9c6b10325 0x1af40cb441d8816))) (q (q (w 0x12ee36a8d9c832f 0x14ba27cc6e109f1 0x1b542fd450f8d5a 0x76e35b81da8a5f) (w 0x26a20fc6cf083d 0x2e606080b9053a 0xa7645b862111d1 0xf0c5d2895119f9)) (q (w 0x22421e1c219011a 0x306229bc8870c42 0x18f463e454d88f6 0x101427682ef0326) (w 0x17f4278457186ca 0x2f945dd45a189de 0x118c2a58bb30946 0x2212231c6a909aa))))) (q (q (q (q (w 0x120449c45fb8736 0x17f64bc8d128903 0x2eea303c2471129 0x152c25184630baa) (w 0x1282231c6a9000e 0x165c264887f140e 0x12862af86591aea 0x330c20080510319)) (q (w 0x10ac491418d8b92 0x35d432c818d1126 0x148427d86190b2e 0x364117454b800e) (w 0xb4c43f86c103ce 0x33dc6ba859705a2 0x184c0fc821b042a 0x21540c688930a96))) (q (q (w 0x172436c88ed0942 0x13ec2cb8d750cb2 0x135435480030d92 0x36629080070c32) (w 0x13ec20088ff1125 0x35d42e486190b2e 0x1c00188ed0cb2 0x86c2ce820e831b)) (q (w 0x196447688ef031a 0x135400186c90b2e 0x148406c80070c32 0x1ba4293870e81b3) (w 0x83e00188be831b 0xc9a117c4c51c49 0x36444e42d1974a 0x126c2f844019136)))) (q (q (q (w 0xc4c2d88a41052a 0xcc418d44a194ca 0x40c18143338666 0x6ee2f981ba8a4f) (w 0x233400180111181 0x127424f83128a97 0x126c24c8312893b 0x165e2c58bb0893f)) (q (w 0xa3e14782950c01 0x26d222bc18708ad 0x190c00246278d56 0x104c58685f30086) (w 0x1b2426a811705e2 0x15942804005800e 0x10c42c5801f0926 0x40c07a82dc803f))) (q (q (w 0x1a1c5e4404385c2 0xb763458cf4822f 0x13c426b84d9030d 0xb844ca42f189ea) (w 0x2f842278afe8827 0x276a227c62b0cfa 0x156e5f0855b0cfa 0xd122b2c2b517a5)) (q (w 0x11b42bc43458b16 0x15543f0446988d2 0x18be26085b68be7 0x204c23386450945) (w 0x193635c8c228947 0x1a5e13089d71389 0x182e289860b0e91 0xa1c1468e370e15)))))) (q (q (q (q (q (w 0xeb459f83e70c8a 0x1b1c5cd8c4912ae 0x119a34cc7e11022 0xcf42dc46a782d6) (w 0x1ab62ac836b067b 0x180234cc6a50d31 0xa3c1f38287051a 0x11dc385428f8d8e)) (q (w 0x3342300c5550b62 0x2f342ff46bb8b26 0x1a04269867d063a 0x1b962aa8c288daf) (w 0x1a4a356c1b10d59 0x12dc026469388da 0xdb424d8cbe809b 0x11cc56789070e5e))) (q (q (w 0x274427a867909ae 0x154c2d886c501d6 0x16dc1338e3886db 0x2d2458883b71af6) (w 0x6ac1f38ad30b82 0x27cc43f42678762 0x126e683887e876f 0x12ea25bc447084d)) (q (w 0x1bec3a144bb8406 0x1bb62a988c48b83 0x325a107c011041d 0x168c34946f385c2) (w 0x1bde00388c28d27 0x1c0e1ae86eb09cd 0x1c1628984d31b8d 0x2f8a388c247119d)))) (q (q (q (w 0x147c461447b88f6 0x6b428d88ce8e27 0x236460588ce8e2b 0x230a0b0c1610e2f) (w 0x5860b080a38146 0x58438cc51b1169 0x1c7e3ad88c282c3 0x2d2c4968b030605)) (q (w 0x14b438f438b8716 0x23e447783ed0b26 0x67c09486e307ba 0x6e442a887f05c2) (w 0x16345df88ec87db 0x67c1f688cf035a 0x23ba1f6c1b910aa 0xfb4449471f8b26))) (q (q (w 0x230a1f6c8d902c2 0x1c54476851f0992 0xfb445a81b910aa 0x6a42cb871287db) (w 0x2b2442a85691076 0x23b446c872b0ea6 0x165e28d88cf035a 0x44428f89011185)) (q (w 0x146c467858d0d92 0x85c11083488e2b 0x274442a806f001e 0x146c467800709aa) (w 0xf7464982e90e26 0x22d42cb88ef0e2a 0xfb446c81611126 0x63c549800680df))))) (q (q (q (q (w 0xac41fe88c310d6 0x1d4c55789f30a5a 0xb8428d88cf035a 0xf0c288418f956a) (w 0x1bda158c61908ca 0x3c15f82b10a3e 0x146c0928121119e 0xfb4037887f031e)) (q (w 0x1be0b08893116a 0x1c4a0b0c1ad11d9 0x1bc28d88cf01b2 0x1b1c466418f916a) (w 0x36446342b18d92 0x364425434991a6 0x36446043c3909a 0x304445c43ed919a))) (q (q (w 0x12840bf816e8b2f 0x299475785b50c02 0xdd413786e70b26 0x5be2a886c50d52) (w 0xe340bfc5a702e5 0x7ae0f585268943 0x169e2a885591095 0x232237bc76916b1)) (q (w 0x83c4654395872a 0x1086210846e841f 0x266400782e912c5 0xda61b487ae8e27) (w 0xcfa38ac3cf14b1 0x2e6c1f482b5055e 0x5ca390c58d0356 0x15dc237472382ae)))) (q (w 0x29c476456b8ad6 0x4540b940a78006 0x15be2c1856e822b 0x22722c1cb0110fd) (w 0x26aa392c89b0006 0x32fc65f0b4a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,287231408775450196212516716563),(3,6980034645),(5,127008962437301),(8,16980287575),(11,802216581217963559589350285382),(12,391858251249393671),(15,55313042188794999574552649),(16,572010484829118496),(17,572013783363952705),(18,103366240837765),(22,116561655931021),(24,604184865318429938479321612437),(25,5192928283521803732410460347547836),(28,76775866388575340004229286),(30,1031430429688086685),(32,418865005472260125),(33,1107994922022510741),(37,13825794191),(38,126457260597391),(39,74357424264358147099312296),(44,139652271947848),(45,17281992426353354334483322461829537862),(47,4686036001855420047430),(48,1031427681043259561),(51,1148557008704118973),(55,15033966664),(61,77077581330138582339649705),(66,15089860038491833032708),(69,1008923427472842921),(70,1040435979809628329),(72,116004785676310),(73,76472675473262179528188052),(74,9371648620262064889941),(79,73753182891129449550774436),(80,292758717542432797),(81,688200),(82,631406548532830796058300022920),(83,53332153114644),(84,9445881489759290073248),(85,4280135550448905371693),(86,222855504012178968679329153063),(87,9445881489759759859872),(88,544748932320315260028465684628),(89,1040432131384615062),(90,436899197472735261),(92,62871743399174749788635270),(98,3099179117818564100100),(99,1153061705292841117),(100,1148557007093506231),(103,162184005533772),(104,1819489987813892140),(105,74357940782199410422628500),(106,8560329705974398378119),(108,15100207189),(113,131407076188334),(116,9408979022453518598337),(120,3099179116718851145732),(123,14295408774),(124,9408708775686329204896),(130,53332488675393),(132,1008885487811174433),(133,815244451823886469),(138,41875225674209645930340890209701494924),(139,138000857333908),(141,1035953271506542656),(143,391843407506776071),(151,1144031959606591520),(152,1143967637505220663),(153,3837377684775725768740),(154,77380661434359820144066734),(155,563017030140862524),(157,436900846203306001),(162,19647295310230786880356356),(163,139100368961693),(164,9445872497405053116589),(165,14905261979071758606377),(168,4989925893891687546412296248229908),(171,121508518387858),(173,1040432131384664214),(174,1764713253186938012756388855562244),(175,9445872513899338244253),(176,1015895),(177,4280059002999605207060),(178,17531453724441157293981700),(179,1148557006153883817),(180,124807321936022),(181,468430991934496847),(182,1139528366354497600),(183,572025878663045181),(184,9408970008657193697449),(187,27203708975707367282163756),(188,7121298999746992775313),(190,382836208453361669),(191,56826376431345253139759244),(192,77076068480927015890034836),(195,27203967239142594794635270),(196,53332488618047),(197,1843286),(198,563013731471810620),(199,1581128),(200,99517480599709),(201,563000534983155748),(203,633902378470167533840254664852),(204,9445872489157440684189),(214,2072663),(217,135802303979668),(218,7121168344774156394517),(221,142933051185431416751246910027424254279684),(223,2072801),(225,563000536661114948),(230,792729753027379335),(235,3984965150914137202761),(236,5922750837791199965689772211765252),(237,722987209224391705216009207848),(238,17047404663),(245,103366241132677),(250,720658413684662407),(254,16980295765),(261,5963320608758734217031109208096808),(262,292763115857379348),(263,139103523487844),(271,562979093835259945),(274,1035927981732978822),(279,436895898267099168),(291,8523538487),(297,30240126844950),(299,122608030015634),(300,37479061866046405432614940),(307,572022030372421697),(312,3837314620635906121735),(316,1148518522441506951),(319,127005875388551),(325,382838957366747165),(327,3837386676580475330592),(328,68726725247036),(331,4058752127206894788649),(332,37782363340203724858834988),(333,12819341489),(334,1135033563357347945),(336,1107986125795221654),(337,1144040764491153513),(339,8265145769249046364316),(340,139654017433791),(341,16040902799),(344,15436791927),(345,4362461201),(347,1148538315932745878),(348,959367338091946117),(351,125906363785349),(353,9408884439714182652111),(360,9076667379610442629286),(365,77077839584549018143350918),(366,116010624778388),(367,631425893596569014752557375636),(375,563009333223759925),(376,35062243352582662803062790),(377,27203708975713965157310508),(379,32988905898004),(383,4686036000755103023157),(385,103366241058964),(390,9445872482560035258516),(392,85768417288277),(393,69827377872990),(394,130300517253180),(395,34088551759894),(399,15053106167432971141196),(400,74357129229051205103542439),(402,104465886920854),(406,99517413433477),(407,860288146155643045),(409,531458295094239254),(410,554006529867948068),(411,4021840609816753848364),(412,53330676514871),(413,1139528367697477686),(414,2535588431865418743148354831089696),(415,309514329740787404001386004512),(416,1148557008100139191),(417,4989950662668399144048715600396420),(418,4686036009553343733807),(419,963875880353570880),(420,1144038014773264510),(422,869289845570257029),(423,9445881518899099820187),(427,1819489987679600669),(431,1153027619291512989),(435,572025878662881333),(436,15089999637986056552494),(438,38386973864499873858363421),(441,9371513496330056687701),(442,69827377856604),(447,51682885427219),(448,103915996954781),(449,1139536062601142440),(450,77077581330118790929023142),(453,77078356151937573278097556),(455,572013783632502857),(458,139103255052384),(461,69827377684545),(462,562985691106394148),(466,1819524072808636460),(471,77380587606836832525320352),(474,864776896872185889),(475,106115557081140),(479,1148540514956067020),(480,869294245563105428),(481,1013427578130890780),(482,140200686117036),(488,3837359656632179826705),(489,1144019871287713966),(491,1148557008569901247),(492,77078356178959722744570049),(494,1148524020133937302),(495,9408979014206107541697),(496,68726724976693),(498,1076464776828543126),(501,819740900598399009),(502,1035951623716372582),(505,85771571437601),(506,140202699579596),(511,51133398310982),(512,1013427578131185728),(516,4686035998007666155573),(518,1148557009576534173),(520,4058752127208505663561),(521,968374537346662550),(522,522450546083667988),(525,563017029805056045),(526,3837377681477190885412),(527,69822218338743175975985174),(528,1031444175261311109),(531,77077544414117043620905126),(532,463901001410486280),(534,9408965508355497320620),(537,28715308972093318854197292),(540,3800484189480675614761),(541,9408807865323961368719),(543,69825297080375),(544,8560329705973458854023),(548,631424986976031819071848169606),(551,309515538334610672296990679046),(553,522468140014272531),(555,2109593453679396780227621541707782),(556,4990042282019698233650276585357446),(558,1035942826683719814),(559,563005484866117705),(560,563017030878896181),(561,562999987039543368),(562,15302197353),(563,224306412503116),(564,1135030266232471759),(565,123160269340877),(570,563003285440069692),(572,563000536660934676),(573,4021840607618468773892),(574,562985691710447648),(576,314474553264254082973572980818),(578,563000534513369133),(579,554659404659050867546205044872),(582,900801843922632732),(585,3837386689776091471910),(589,1031430430090666036),(590,69827377619015),(591,69827377635407),(592,477901076598062978133166014604),(593,123315045737117300424278060),(594,139101174472756),(595,38387453479846891496267846),(596,7084252339178826293312),(597,53332488618063),(601,213859374194732),(602,454910296508121096),(603,631419243840523382536120090759),(605,4058752127205888040982),(606,347129557624275221013604289479664110583942),(612,68725181423645),(613,563009333223923732),(614,572008833883758630),(615,531460493849042982),(616,9408852893623519715476),(622,42540427780247549262988569820449505300),(623,9445602263833949544608),(624,563000534983155732),(627,68727664771132),(633,468430989786751023),(634,50583239688212),(635,563003284634443793),(636,71939609689777462985670839),(638,35667148993257142550298631),(639,14295203927),(640,51682885550102),(643,37783285817035493674246214),(645,9408965508355027689662),(647,4612140932571314167849),(648,15436906601),(659,103366241058949),(660,423386197420032007),(661,9371765713852376473685),(662,117110606307506),(663,3837386691972967055367),(664,9261089766205899587678),(665,139100368904339),(666,139102516584605),(667,1035937877672665142),(669,454910297112125460),(670,139104798285981),(672,5192923331761572794904767146459296),(676,1157564209300938900),(677,139103657705574),(678,32946918257610494450909188),(683,436891499951816733),(685,4612154448319676522569),(686,563003284903239712),(688,77380661434362020106969276),(689,7637744768020833730696),(690,562985690569449504),(691,123709890871453),(692,9445602261083425579153),(693,139103053660317),(694,14905261974673376526368),(695,531478088451285014),(696,574473393843658247406673633301),(697,53332488618013),(698,59927746158624),(702,1135030266232471708),(703,436900846606229533),(705,56823350899569048402034740),(706,1824027674583752780),(711,572010485164662857),(714,8560329707622524969126),(715,76774168680054334345707549),(719,6936696433976968110220),(720,2353007129840065493153653249900616),(723,954848891298914397),(729,572025876313808919),(736,9445881518899100082366),(739,4686004449718382747689),(743,4990044759106894469259077324824638),(744,1744992),(745,702640713217327196),(748,7748474768760792842387),(752,982955826953629079724622422086),(755,1062977070777794724),(758,122602056810525),(760,4095636594410358423596),(761,14942425702990713929806),(762,1040437629076996246),(763,2250741493063529701382),(764,786516),(765,7084369449264026935350),(766,9408947465916823994534),(768,4612235521360111845453),(769,1076488417872240814),(770,571986635831251618216702820497),(771,1135007170179334231),(772,5071206587893929989214439466221718),(773,42374213577181429352227435052864430230),(776,8486403073003550941265),(778,16949563708181030193928527322701692967),(783,4353895502397200211990),(787,32989040255012),(791,436900846203641888),(801,4280081520999218651209),(803,4095645602710534299716),(806,9335178527112722612397),(807,314473646569884865102522949700),(808,138554371571901),(812,15436677225),(813,436900847076106313),(814,118209782268051),(815,77380661434359820211380431),(819,9408911456361728368806),(820,29319956358351318570876972),(821,3726625148993387438100),(822,68725651431484),(823,9999908916),(826,314473646569911890550188687407),(833,292768064733552672),(839,1382787773731729926178481583623920207272230918),(840,69827377856572),(841,9445881518899636953303),(843,631423173033954123608812273836),(844,2535558723117864623443701752406048),(851,123314270987379752888311884),(854,37783211944480909438754845),(858,14905261975772418277405),(861,69825498521617),(875,4990022472859870337451784288002086),(882,563003285574385741),(886,9298113844446847803421),(888,238715522013962260),(889,117110270763172),(891,257522056869101150337180958736),(892,1008892084880941089),(896,1144000075715584033),(897,68725651234869),(898,40878264097692238017996861588648927252),(899,5172633490890096238072543470608551),(904,14362337335),(905,1148522370866135172),(906,1148544910854865071),(907,123159664304183),(908,1761352),(911,17046446175),(912,37782510923160765480796201),(913,547226323740569426758552666252),(914,1139528367697559616),(916,35667149065308140458000406),(922,69826371108926),(943,218254266122244),(944,4612100396326712680468),(945,213858904293420),(946,222652312633348),(947,224851335888900),(964,3350811),(972,3350821),(977,3350823),(980,217707194990636),(982,222105241501740),(983,224854020571180),(988,216060075294796),(995,3350845),(999,3252549),(1001,3318085),(1005,3252551),(1006,3318087),(1008,222657145061452),(1010,217709342736460),(1024,1040435979809554582),(1040,3837377668281373466665),(1042,1026915284316102793),(1043,292763116058705949),(1083,81919253839900),(1146,463922444504809545),(1147,463924093772251215),(1148,1107989974220185750),(1150,572025880072405054),(1151,69827377684535),(1153,6383316631413488566420),(1154,68726255427661),(1155,69825297276990),(1157,463922444504735766),(1158,69827377766455),(1161,633902378359559148983006216366),(1162,69825297047574),(1164,531458844581601302),(1165,47832917008437),(1170,4353927054535982620742),(1172,4095636601008770613294),(1174,1148557007965921461),(1176,6443139144),(1177,6443155528),(1179,105558754000960),(1180,572025880072536158),(1181,30240126828564),(1184,436895897662758932),(1190,105015844151461),(1192,106115355779241),(1195,3320765255823988736044),(1198,1107986125593690175),(1201,1148522370866495638),(1209,100617327526020),(1212,140200551833772),(1218,116010759012502),(1221,9335097462319832735908),(1223,9076622334266440728708),(1224,8560158544446727987336),(1225,109957673000977),(1228,12282159236),(1231,572025878662783005),(1232,563017030140600349),(1233,1035941177416278183),(1234,869298093920936096),(1240,76171329691790631067287748),(1241,139100905971886),(1243,30226466255621554296102916),(1245,572010484829143110),(1248,531458844581601318),(1256,436895898602479645),(1257,9076798001593164652694),(1259,140204578291884),(1260,562985691106377760),(1261,454914145604223049),(1266,47833118335026),(1267,1098981675453816996),(1276,563000536661000252),(1277,382843355278901268),(1278,1098977826827509908),(1286,62870636653085369849487502),(1293,53199193175658590463164552),(1294,554007631661555782),(1297,4058752127208035762198),(1300,139650863194285),(1304,106115557081245),(1312,38387490413869084560539692),(1313,55313042283370591749333065),(1315,9445602261084499345565),(1317,74357424264358147099336872),(1321,26296165952668867930267652),(1324,1040435979809603759),(1326,69827377725500),(1328,40878264097695864795424173682114445350),(1330,69827377741886),(1331,69827377684542),(1332,1148524020133937318),(1336,126457259827241),(1338,463918595878494230),(1339,9076843046387410083975),(1340,562996688168656916),(1341,51682885672982),(1342,619037123143232545580559597714),(1349,77380661420849018577494191),(1353,15301681193),(1360,1040435979809628310),(1362,628947897897755379059177734292),(1363,117659959222405),(1368,1148518522441531542),(1369,56631627399206),(1372,6494006103054195196039),(1377,13422633001),(1379,125355601207437),(1382,69824827285557),(1383,32989040254996),(1384,1148518522240204950),(1390,9371972920119111884869),(1391,100615448576132),(1394,1026930678417924150),(1399,454896551270432809),(1402,7047444454062500708488),(1405,564567155771003225575670390932),(1411,9076766473646993752159),(1414,47834460635158),(1415,106115355779217),(1416,572022030372397118),(1418,53332488708128),(1422,53332421550112),(1423,522470889196527684),(1426,9445881522747390746814),(1429,3837386691973973729321),(1430,69826371133495),(1433,9408979023552426025150),(1434,69826908004411),(1435,76170591646364754343493792),(1436,53331616145440),(1440,563013731270230075),(1441,563013731270221853),(1442,9408965508355497582782),(1443,572024230804594735),(1445,9408979022453853921468),(1446,4575283472122610548780),(1449,2361444477154332344336),(1451,3542180230654153293840),(1454,1098981675453816980),(1458,563013731270139949),(1465,35667149065323536439697440),(1467,1139516820879220884),(1469,860252403705200678),(1474,4280113054993441464356),(1479,141295700901952),(1485,68723839295520),(1487,631425591586592153365460287678),(1488,69827377766462),(1489,968378385771700374),(1490,106115691372716),(1492,68725181653069),(1493,4021840617514677665836),(1495,51682885427238),(1496,563003286044188704),(1497,68725584339004),(1498,1819489987478298665),(1504,122408019317502202889207876),(1509,9445602263833278390417),(1511,9297978721614351212598),(1512,6678284360167790911561),(1514,76473782561661418051313829),(1516,66498484090639526938181777),(1517,959366238379032733),(1519,3837359659931050475552),(1520,4612154448320548937801),(1523,463906499438460975),(1534,9335065917328211574932),(1539,9408979023553499766974),(1541,53332153114679),(1543,126457260343401),(1550,62870636653085369849487496),(1556,53332488675408),(1561,53332153073729),(1562,10219933115482406223945),(1563,720662262109577349),(1566,609123930057148818479163039817),(1571,454914145604149268),(1573,77378373745324965554774164),(1574,34088551882774),(1576,53332488675357),(1577,68725987008541),(1581,9076667379610442629270),(1586,53332622934081),(1587,436884902143926289),(1589,53330676473904),(1590,562982942461566996),(1592,118209647952019),(1593,16913375373),(1599,990898033041580186),(1601,4612208489316181753924),(1606,87970997665813),(1608,6161744002556537618502),(1609,1148524020133838998),(1611,117110136520868),(1614,9335178535360133562461),(1616,572025879535558743),(1617,8412706195644597207197),(1621,75564874335441879278264467),(1623,12147925126),(1624,10537312390),(1625,139654017433777),(1627,1040435979809603750),(1628,391858251249369095),(1634,1842018980395655174),(1640,53332622778385),(1651,563003286044024861),(1652,77075773310486788989911072),(1653,53332622876701),(1654,69825498677277),(1655,69825498619933),(1665,1837521980522930254),(1670,761196308023378055),(1672,74357498236005667703169159),(1682,1148557009173881015),(1685,34088551882790),(1687,4021858626415561875464),(1690,633901768398830479986183807017),(1691,633901773084911518938060529812),(1692,9445881518349948297423),(1703,531458295094239270),(1707,332152148205239737023341769194789487059014),(1708,77078356151936474907336882),(1709,54432000286740),(1710,121502545084448),(1714,1918587496001439842308),(1717,8818336396986193051784),(1722,15302459497),(1723,14362787959),(1725,53332622811168),(1726,1008928926910300366),(1728,30829305680793252013326340),(1735,27203967239144242988359686),(1747,118211661512887),(1748,2353007120167293719528285115924486),(1752,8560329705974398263431),(1759,563003286044188737),(1760,414377899526103069),(1761,9076870068535266394151),(1764,9076870068535266394247),(1766,1108003718115508390),(1769,463904850171043881),(1770,436895898468089885),(1771,436895898468065297),(1772,720662262109503621),(1776,51682885550135),(1777,86321663099012),(1779,3394583752918373408805),(1781,468400752277233669),(1786,118210252169382),(1787,1842007985816510510),(1794,6678284360168126455881),(1795,563013729055580196),(1796,531458844850053158),(1799,1148518522441482390),(1812,30829748429675369062522886),(1813,468426593351049284),(1815,563017029469773901),(1819,4538430527368699109414),(1823,53332152950839),(1824,4353900032388126728239),(1826,292188910518474554870438731817),(1827,436895897461628957),(1828,807168341448865030987638505513),(1873,6752310062980900307046),(1878,4021858607171692167176),(1899,139100503318685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38a2396c9931075 0xb345e5472f86aa 0x1cf61b28c6c8e6f 0x1ac41b780ab0e19) (w 0x120636684808157 0x21fa386c4d51905 0xe1c18243898712 0x18fc3f2474183da)) (q (w 0x39c65c875f1b52 0xa4433c86e901c2 0xdc424284e7159e 0x287231fc6a505a6) (w 0xdc431f84e7092e 0x160467547438d96 0x6240c289188e8b 0x17542d041858b72))) (q (q (w 0x62626a8e2f0e16 0x62433d81bb0639 0x29c0028b0d003a 0x1b2c2a880070e1a) (w 0xba41ee40058d4a 0x15440b78a5c8313 0x1b142c9826682df 0x99e2c4862e8377)) (q (w 0x21fa07fc0ff10fd 0x5dc17d42e585ca 0xf8c1f48289041a 0x8362a385b482ef) (w 0x212a055c6810155 0x91c44445a1834a 0x118413283348bab 0xd84355857507d2)))) (q (q (q (w 0xcd61c9887e84cb 0x21fa0efc1df10fd 0xc2443f4305860a 0xcb6196887e8613) (w 0x21fa1b0c8f910fd 0xdec43f4307860e 0xe1e1c3887e86f7 0x21fa083c10710fd)) (q (w 0xc0c43f430b8616 0x43e176810e8607 0x21fa07ac0f510fd 0x40c43f40fb81f6) (w 0x436086887e8207 0x21fa1c9c6bd10fd 0x1b0443f44618d86 0x7960f2887e8aeb))) (q (q (w 0x21fa170c2e110fd 0x79c43f42e385c6 0x7b60f6887e83cf 0x7ca0f8c1f110fd) (w 0xbb40fb41f385da 0xbb6180887e83ef 0x21fa180c39710fd 0x279c43f43979322)) (q (w 0xe061c0887e8c5f 0x21fa012c02510fd 0x26cc43f46bd93fa 0x1b0e552887e8d83) (w 0x21fa3a3cab110fd 0x2e8c43f430d861a 0x1d3e5bb887e8e97 0x21fa3a8cb5d10fd))))) (q (q (q (q (w 0x2f6c43f4755925a 0x1d6e57d887e8eb3 0x21fa3aecc4b10fd 0x32bc43f476998e2) (w 0x1db664b887e8ed7 0x21fa3b7cc7f10fd 0x2f4443f408b8116 0xae615c887e8ee3)) (q (w 0x21fa150c2a110fd 0x381443f42bf857e 0x1dd676b887e8ee7 0x21fa268c4d110fd) (w 0x383c43f47779946 0x1dee550887e8ef3 0x21fa01ec03d10fd 0x56c43f40b38166))) (q (q (w 0xf061e0887e82b7 0x21fa030c06110fd 0x2ff443f40a98152 0x24e049887e8efb) (w 0x21fa058c0b110fd 0x6cc43f41818302 0x59e0b3887e8367 0x21fa0c8c19110fd)) (q (w 0x51c43f4197832e 0x14d629a887e828f 0x21fa29ec53d10fd 0xe0c43f45338a66) (w 0x14b6296887e8707 0x21fa046c08d10fd 0x9e443f410b8216 0x15262a4887e84f3)))) (q (q (q (w 0x21fa069c0d310fd 0x104c43f400b8016 0x45e08b887e8827 0x21fa16ec2dd10fd) (w 0x10c43f45278a4e 0x1bce379887e8087 0x21fa0f5c1eb10fd 0x1d0443f438b8716)) (q (w 0xecc1dc87ac8e83 0x60c2d9477f8eca 0x18fe2ac863e8b67 0x18fc2c487430b61) (w 0xb8c351463f8ab2 0x60404646a38dfa 0x19c63388e368e87 0x63a1acc35906d1))) (q (q (w 0x63c4524369889a 0x17562ea88c68f03 0x1cfa3c1c3710325 0x1cfe36d86fb0b46) (w 0xdbc11882690d21 0xc47642698396 0x1a1434a83088f0b 0xc64297877e8d0b)) (q (w 0x107226cc68109b2 0x974250452f8c56 0x58e35b81628943 0x80610081190639) (w 0x2220e5c1cb1d59 0x11fc322431d8056 0xb140e083f888ff 0x13142c387e0858b)))))) (q (q (q (q (q (w 0x11d2315c5b90b6a 0x15443b083650ae2 0xc0407f83068ae3 0x136633e84d88d6f) (w 0x1b2c14982951381 0x1dfe17283068ec3 0x381c1f081d108fd 0xa0401a447f84aa)) (q (w 0x138201ac1ef0bd6 0x233a0f7c3710ab2 0xc542f342818022 0x1386352870a862b) (w 0xaf22f3c03b0ecd 0xa243d889570986 0x35ec1068b9b0966 0x30cc13289d907c6))) (q (q (w 0xaf62c683650356 0x161458882950625 0x20344088bab0ec6 0x1b1438486450b1e) (w 0x1ab424c8ce6852b 0x156438786e90b72 0xcc413782948967 0x4dc2a883750c02)) (q (w 0xa5635486e711fa 0x255c14c86e909cd 0x18c09381428533 0x130e34183e28663) (w 0x1b345a382870ce1 0x16160d5869889cf 0xfe4e0803f1231 0x452322c67b0909)))) (q (q (q (w 0x4562be802d0912 0x12262c385910b09 0xbbc23a85d70325 0x196a0c9c55106ca) (w 0x379c20e457d9c56 0x2d3433b864e8b0b 0x12d22c3c5df0bba 0x7640008015087a)) (q (w 0x119c3dc87990fb2 0x19f409984d70d66 0x116c24b84b48003 0x29ec2c48004802b) (w 0x163c280a714a6 0xc0a099c51d1185 0xecc48d41d983ca 0x12b42578912892f))) (q (q (w 0x1782256c25d04b6 0x129a257c7e516ae 0x129e24f86550b32 0x18aa030c06110d5) (w 0x2ce433444b59672 0x18740eb45d7867e 0x115400985e683af 0xec6b245dd88b6)) (q (w 0x4e22d84550026 0x1ec0b882eb1955 0x2f3c444403b878a 0x169c376885680f7) (w 0x231c00188d282e3 0x183c16d861285d7 0x11566e0885485b7 0x138208ac11502f5))))) (q (q (q (q (w 0x222a22dc1c30cf2 0x1386446888901b2 0xe2a2f0c515119d 0x94443545e78726) (w 0x13bc00a844e8c3b 0x18b43578add11ca 0x233c28c88d8802b 0xe4c2528306889f)) (q (w 0x170636d85c08c57 0x12943aa848f1695 0x1a7c183465b8726 0x79c43546698d12) (w 0x20fc27b885883cf 0xe242d38a5d1172 0x19c6012806906a6 0xedc5a1828516a5))) (q (q (w 0x15d401e830710b2 0x15443b98b6511ca 0x3c46388b905ca 0x2434142c6a507aa) (w 0x19c409f8079013a 0x1a544e946718a2a 0x21642d8803d0b02 0x154427b84c7002a)) (q (w 0x243446388b9107e 0x19c401b80630092 0x21ac02b85150272 0xd4c09f8302802b) (w 0xc640e4867b0e1e 0x15c1438289046a 0x2d0c27b8b528ce3 0x1a945b283d510aa)))) (q (q (q (w 0x1b2c35288b50ce2 0x19c428a81708ce3 0x3422c46718dfe 0x36c0fc860f08d2) (w 0x8d431d87770942 0x4e40f6827b1206 0x1cec39c81c90a2a 0x19a41fc8303078a)) (q (w 0x19c407f8389018e 0x16a400a86db0282 0xab443580570dfe 0x3622788cf0a36) (w 0x37ac0e98479117d 0xa44375826d02ca 0xe242ba85a70e1e 0x1454181830906a6))) (q (q (w 0x1a9406180f505ca 0xa6446140158392 0x1bac136849908ee 0x1c3c14885b50b72) (w 0xe2428a85a707e6 0x1a94012806906a6 0x30c00a800e8187 0x15c11c823703f6)) (q (w 0x4fc16e401590d6 0x18442c086df0a26 0x18c09385b90b6a 0xe2418140c38092) (w 0xfcc06140db81fe 0x5428a80630b4e 0x72406d84290a36 0x3402b886b0472))))))) (q (q (q (q (q (q (w 0x1e02006c44f119e 0x21ac1ea800d0c5a 0x56316818e801b 0x7241198ba10509) (w 0x3a00ac0150782 0x1e404e801501ea 0xe7c1c380250a5a 0x2e941e383c903f2)) (q (w 0xb8409484130e96 0x5602b886b1126 0x2764438771111d 0x16c40d986a1160d) (w 0x13dc42280ff007a 0xe2442240c3898e 0x20b404e80c309ee 0x104c443807b1112))) (q (q (w 0x145403180470092 0x146c37f8015024e 0x3622788cf001a 0x1ba00ac38703d5) (w 0x18e227844d0b52 0x21da03dc1a50919 0x3fc08385a70bda 0x13045d5409d889e)) (q (w 0x135c03d80c3988e 0x132c23b826f09e2 0x16042d885b50d4a 0x30a03dc0df08f2) (w 0x272061c5b108ee 0x41c2d3806300f6 0x1c1203dc44f01fe 0x37c35286e30086)))) (q (q (q (w 0x13042b94043824e 0x10c42286a505e2 0x169c06f88cf006e 0x221c22780ff020e) (w 0x113c467876b0086 0x111c59588b28087 0x22e436d85130856 0x30c2c882f0813b)) (q (w 0x134c01b8127013a 0x9bc27884d70cfa 0x1c3c467816f001e 0x132c35284f10cf2) (w 0x37c0218ac3089e 0x41c2d380f50206 0x1ec337844f01fe 0x3a021c06310d6))) (q (q (w 0x230a03dc12701ae 0x18f404f409d8a2a 0xd4c4fc8291080a 0x23842ba81f10606) (w 0x1bc00787730aa2 0x16a40a18123024e 0x1cb42dc409f813a 0x35e0cf81c10187)) (q (w 0x27e04e8551013e 0x7040a181291125 0x5bc45c413f8e5a 0x18c021809e834b) (w 0x3622788cf001a 0x160c1e885531051 0x33bc42840438816 0x165c424406391ca))))) (q (q (q (q (w 0x21ac1f980630086 0x113c00688ed094a 0x21246eb882e8087 0x1ddc563872280c7) (w 0x3fc0dc8533028e 0x23b425283830086 0x19240444043801a 0x16c42a1872702f6)) (q (w 0x50c02485130b02 0x7b4396800f024e 0xc342a486a103e2 0x14cc35b81470a7a) (w 0x12941c980ff0372 0x160418885b0813f 0x49c0a180490a26 0x1a8417281f1001e))) (q (q (w 0x129431583030366 0x20fa024c72d013e 0x16e417881af0b1e 0x1aa403188550aa6) (w 0x3d400780370e5a 0x10c04f80df0206 0x113c467800d11da 0x67c6ea885480c7)) (q (w 0x27c39680630092 0x113c00688ed0086 0x33b44774043919e 0xebc2a1804990aa) (w 0x18e0e084a50726 0x27e5c78ced10a9 0x23b4021806307aa 0x18aa031c44f001a)))) (q (q (q (w 0x18a0bdc0f505ca 0x982031c44f0622 0x5401583f915ea 0xb8c0078b0f004a) (w 0x3fc35b81470662 0x233c02181c100c6 0x23b40bd84a50726 0x2744674025801a)) (q (w 0x18e22687808087 0x10c1b48ac30049 0x4f42a0402590d6 0x103415383d90bce) (w 0x1d343aa86f50cb6 0xe4c2528515004a 0x16a4467800d11da 0x1ec0a1400d889e))) (q (q (w 0x90c17186fd06a2 0x77c1e283f912a2 0xe240dc80db03b2 0x35ac3a4402581fe) (w 0x45c28683b707ee 0x79403681d9078a 0x48c093800f002a 0x112a021c0a90db6)) (q (w 0x1d2428986610cc6 0x16042e9407b8db6 0x1ec29f8154813b 0xdec1db83ef013a) (w 0x146c007876909ca 0x90c1e283f880f7 0x1cc03d830303be 0x10c0a1806500da)))))) (q (q (q (q (q (w 0x59c47680250b4e 0x10e2d4808b0152 0x1b6c35186090b95 0x15203dc6fd05c6) (w 0x1a742848db10556 0x1bf436d874900f6 0x1ee2d1815280ab 0xc1411d824500a9)) (q (w 0x111c332405585c6 0x1543458513088a 0x1bf41a8807b0e92 0x2544160849b05c6) (w 0x1d0202ac6db07f2 0x18dc28985750d42 0xe5c124821b00a6 0xf1439d83f103be))) (q (q (w 0xfdc0e640538db6 0x14c02a83b705da 0x3d4007812700ca 0x146c05480430206) (w 0x67c0614043804a 0x169c02181c10a36 0x22c0b388ed004a 0x113c00688cf0b52)) (q (w 0x10e0d288aa804b 0xe240dc875d0edd 0x16a43a9817101fe 0x3fc04940538a86) (w 0x3c0938d0c80ab 0x1ee0bd84a503b2 0x2122049c3111185 0x24a04ec8ab0aa6)))) (q (q (q (w 0x22c029854300aa 0x22c04940538b52 0x14e02981b90b52 0x30a02ac51b01ae) (w 0x100a049c0ff07e6 0xf5404982cd013e 0x1ec07f84a50dfe 0x156029851b00aa)) (q (w 0x230c3b8816f11c9 0x14c4a8849b0086 0x16a4045805511da 0x1ee06b84028087) (w 0x1ec1a98a5d11dd 0x16a43a980530086 0x94031805511da 0x113c46783d5001a))) (q (q (w 0xff4171894c801b 0x6e406d803d0806 0x10e07a877e804b 0x1e12029c1290541) (w 0x1a6c18340558e1a 0x5c462840638d0e 0x3a03dc8d910aa 0x77c0ec803b1a22)) (q (w 0x18642888d7508ca 0x1ba01dc8bf000e 0xec46c88c30ee6 0xc0c26886690366) (w 0x15d431588ed0a5a 0x3403d800d060e 0xee315852d09a2 0xf141308a8b07f5))))) (q (q (q (q (w 0x2364629885480df 0x22e268800d00f7 0x5cc4818b0f0639 0x1cec235825707f2) (w 0x9ec250409389be 0x6e40498749078a 0x18c0d9800d09f6 0xb94171830309a2)) (q (w 0xf5c60340938076 0x24c045409f8716 0xec346809f11da 0x6e403d408b8366) (w 0x1d34049c3f911da 0x6cc130806f053e 0xb8c00684d100c6 0x24a037c08b0076))) (q (q (w 0x1bc0f682730bce 0x1be18184d1001a 0xd7c2f3807b11d9 0xf2c4a6873903da) (w 0xb8c045806f078a 0xc0c00684d10076 0x23b40d6800c8077 0x21542ac804880df)) (q (w 0x12601d806f11b2 0x2b1c24887370111 0x9743b781730056 0xc0c01284df0eba) (w 0xec3a940258372 0x1752037c049004a 0x1bc001874f0a6a 0x12601d800d0092)))) (q (q (q (w 0xd24037c8ff09c1 0x22600685a909f6 0x147404482e10685 0x6cc045c1df03b2) (w 0xc0c3be88ed0076 0xf2049c049038a 0x14743ad808905c2 0x1df4476803b0b7a)) (q (w 0x1240498025038a 0x2e42368152804b 0x16fc13082cf06a2 0xb441fe83f9134a) (w 0x4840078015174a 0xb840e281250272 0x554236809a802b 0x1e406e85bf017a))) (q (q (w 0x9cc023800f09be 0xa84195802704ba 0x2b1c00a814318b6 0xb843a8868b0aea) (w 0x6cc28e85210112 0x1df4476803b00c6 0x9402481c50606 0x7143be88ed0116)) (q (w 0xec18181b30092 0x3406c88c2802b 0xe2403d40258a3a 0x9400a84a511da) (w 0x68441a4015801a 0x140a012c3f3109e 0x127c6ab40278b36 0x29e4427403b8b32)))))))) (q (q (q (q (q (q (q (w 0x5407f80df014e 0x3406c84d50f0a 0xf6032886a801b 0x3600a800d0cdd) (w 0xd3406084b10135 0x1a40e0825b0596 0x12628f8886802b 0x1961b885590521)) (q (w 0x21aa03cca6511d9 0x1614410407b849a 0x34d4205866b09d6 0x22e09487468113) (w 0xe02049c01b0189 0x26e17083270422 0xcd4040859f02fd 0x1464426409f84ba))) (q (q (w 0x68c425884f000e 0x9443b681910c32 0xb8412d82c903be 0xf0c42740a980e6) (w 0x68c00782b90216 0x2a404587470242 0x92054c2790356 0x4a4191809b0786)) (q (w 0x1b42938143014a 0xb8408181e50572 0x148a04dc6dd033e 0x1dc0c084610786) (w 0x1b741b0814301a6 0x29428c8024814b 0x4841b080f50302 0x67c1ea809b001e)))) (q (q (q (w 0x2a40d182790dba 0x26e09488ce804b 0xcb445f89791879 0x3644988999057e) (w 0xf0c36e82e107da 0x68c04d81290a3a 0x286c027409b8356 0x1a44bc8a4b064e)) (q (w 0x3c07f807d013e 0x48404d884f106a 0x69c36e82e1024a 0x67c0d580250346) (w 0x213c28c83c2809f 0x11c0a180ff020e 0x13c15087790446 0x67c0d580250346))) (q (q (w 0x16f41a740258dba 0x1d6c0b982610b76 0x6441c0832d0056 0x9fc07f8715001e) (w 0x2c36e819f05c2 0x3fc0c0402b804a 0x484012802b011a 0x68c28e83c28057)) (q (w 0x55a015c1290056 0x35f40b98b9f079a 0x18c3ad8469158e 0x1d0c1c087590322) (w 0x4843ba80ff0e2a 0x2c0cf83d505c2 0x11e0158129004a 0xac027c1ab0df1))))) (q (q (q (q (w 0x6ac084402b808e 0x15e42418a0d008f 0x240c23485390096 0x1d640c880b1129a) (w 0xb84027877501fe 0x1de40ad80b3033e 0xac3a3825d0ef6 0x34e42b3404f804a)) (q (w 0x3fc05880d30b7a 0x18e3a380b30dba 0x1a628c81a30785 0x18c36e80d308c2) (w 0x67c012802b009e 0x9413f876b07aa 0x1474034402585c2 0x20cc06c88308057))) (q (q (w 0x28a411e8824809f 0xd8419585750322 0x3fc17086c30542 0x233c533834880c7) (w 0x13a034c5190a3a 0x146428e8073034e 0xf6c6078238809f 0x724027886b00d2)) (q (w 0x148403186e10d0a 0x23b407f802507aa 0x4e402b802b0eea 0xd241cd88ce809f) (w 0x4a43ba88ed004a 0x67c027851d0286 0x1e2015c02b01fe 0x23241ca859d0762)))) (q (q (q (w 0x4a401281ab11ba 0x8c464404f8056 0x1b8437188af11ae 0x3fc0a1806300ea) (w 0x6ac023884f11ba 0xf54015804f0346 0x1582012c025033e 0x4419d402b8dea)) (q (w 0x1e640ed404f9116 0x15142a78d0312ae 0x1a60c6820c80c7 0x171a03ac1b50019) (w 0x1a5419040798da2 0x26e0db8c36811b 0x381a04fc6db0d25 0x1b6432f40a58d62))) (q (q (w 0x2c61c986b68153 0x15a2059cbb10f09 0x1bd41ec40b9837a 0x31636783448187) (w 0x5201fc6cb007d 0x118c3c240098012 0x35e36a8728802b 0xb6a06dc28d09cd)) (q (w 0xf142e040dd8db2 0x42e36c860a8213 0x57208bc437094d 0x1b4c1054127839e) (w 0x4f633986d68273 0x21aa0a9c2c710d5 0x78443541578592 0x5760ef886a82b7)))))) (q (q (q (q (q (w 0x21aa0b3c2c110d5 0x18c44354171859a 0x5fe31a886a82f7 0x21aa0c0c63310d5) (w 0x1dc435407380e6 0x1b6036886a80ef 0x21aa035c06b10d5 0x90443541a183ca)) (q (w 0x696108886a8347 0x21aa0d3c21310d5 0x86443541af842a 0x6d60f1886a8367) (w 0x21aa0dec1e910d5 0x8fc435407180e2 0x73610b886a838b 0x21aa0ecc24b10d5))) (q (q (w 0x93c43541db8492 0x786113822283bf 0x18e20f1c22703e5 0x1b2401d41e5844e) (w 0x6541dc833e8077 0x94c10f81830766 0x65610182d31ba6 0x72e1b781cb0d21)) (q (w 0x78a0f4c5471629 0x78e2f485e304fa 0x19d20f5c1b30c25 0x23ba0f8c6c50cae) (w 0x73400741f38dba 0x19b42ac80f08417 0xb84296420d8196 0x3bc61a80128423)))) (q (q (q (w 0x11d40e980cb06d6 0x107422f8c4713b6 0x4e48285510816 0x107423a82f5188d) (w 0x7aa065c40b0aa2 0x1afc2f540ef8dc2 0x12640c6833c83a7 0x7ae2da818d8b72)) (q (w 0x4e2109c6a908a5 0x197400742158862 0x1dc03d421780da 0x32dc0ad8ba48433) (w 0x1b8c6e6421b80f6 0x55c03580c08447 0x1a6c085406b80fe 0x42e6d38c9307ba))) (q (q (w 0x263a113c55105dd 0x68e036803d0346 0x2f2119c1b314d1 0x173a022c0c1008a) (w 0xc94195839f0d3e 0x1b840d9841f0222 0x8ee0de81d8817b 0xbfa11ec15b03b5)) (q (w 0x4b4192423f8762 0x3b46c04241839a 0x53e0a785d88487 0x2d12122c1b30445) (w 0x2cac329867f16f6 0x92610186d5052e 0x92e09281cd1925 0x7dc13082e70435))))) (q (q (q (q (w 0x77c03d815302ce 0x51210dc1810366 0x684181424d8226 0x6cc10b424f8206) (w 0x1874112807a842f 0xcac19781de844b 0x6941304251864a 0x2b444bc82e7064a)) (q (w 0x1e8c2ce821484db 0x1fc004427988ce 0x54c036823c8013 0x1a841748697001e) (w 0x92c0d9868d0d3e 0xd74093407f8466 0x105211ec93b18da 0x604224427f86ba))) (q (q (w 0x1a6c34f84270c1e 0x6cc12d825f0cc2 0x1b6403f82330496 0x4840c4407f8792) (w 0x8ce36e85fc8313 0xad45da80d11c11 0xa16128807a84bf 0xa36193829b03b1)) (q (w 0x249449c8e410865 0x1b342e28a410e62 0x7542ed42918dce 0x34da0eac6b10c82) (w 0x3ac03a884f0ad6 0x137429d407581be 0x1d646a840b00ea 0xa5e2258123056d)))) (q (q (q (w 0x76a14cc0eb1281 0xf24120429f8392 0x1bec14b8a7c854f 0xa5e23684e30b46) (w 0x100c301814103bd 0x2240888153056e 0x224c69581f9189a 0xd040848661073e)) (q (w 0x168c39f8067164a 0x35d4470800d013e 0x150c22a4109889a 0x96c0a4815306be) (w 0xa6442a4149801a 0x5241e283fd0372 0x226205800d0112 0x21542a980eb188d))) (q (q (w 0x42423780890722 0x3422688e11aea 0x17415d84288113 0x1c9c1a981508213) (w 0x52635585b90a86 0x1c1a0a8c72d008e 0xaac02684e50b4a 0x1ac05f800f0096)) (q (w 0x522026c1cd02ae 0x76c02684bf0356 0x1bd436d815102ae 0x37c46c88a504da) (w 0x68c0a1864b036a 0x1b6c449812904da 0x1363ab86370d72 0x4a403082a10d81))))))) (q (q (q (q (q (q (w 0x1b6c31b804d1126 0x7e4530404d8eae 0x170c0b482230e76 0x1b1c36d869f0d3a) (w 0x6d42f2406b8252 0x35620a4c6b90c96 0x3a0d1c2e909ca 0x187214cc03d00da)) (q (w 0x54413bc27704fa 0x68c14c814301be 0x4a413686f50db6 0x125403188be82a3) (w 0x268c0fc8ab3051e 0x1a3428982230856 0x16dc2c081510d16 0x98c36d80470b72))) (q (q (w 0x1964094826d0292 0x2da023c8a50e5a 0x77c13d85630096 0x12e03981570c3a) (w 0x9b4025804711b1 0x1964035804d0252 0x11e47388930eae 0x71c2dc83991939)) (q (w 0x192c35c819f0e5a 0x23422e80ba8097 0x10844b185a50876 0x3c1f18297073e) (w 0xa0c0e683530e3a 0x12c0ab81b703b6 0x5040cf825d0dea 0x9b40da87570c96)))) (q (q (q (w 0x2364452802d0252 0x192c0da81a30bd6 0x9b43ab86370d72 0x13632c806b0252) (w 0x18e128815b0415 0x55c393872d1ab9 0x68c031861d04ea 0x9b413b86db0dea)) (q (w 0x10ac55988e080c7 0xca40fc873b0a26 0x18c345868d0446 0x4a413681490db6) (w 0x23643ab865900d6 0x239c0a0819f009a 0x11e2918893008e 0x1d1c360815d0c5d))) (q (q (w 0xe4c36d81290542 0x48407a80d2809b 0x1de4081820a80c7 0x1ae36e806301a6) (w 0x11c449804d0a45 0x4b420940478eae 0x1cc60e40b7839a 0xacc237883b095a)) (q (w 0x2ce442a89570332 0x97412d86f5163a 0x20da05dc22f04c6 0x6dc0eb82b30096) (w 0x21544738b4d12ae 0x8bc58e8b390176 0x98c04f86f50dfe 0xab41f183551c8e))))) (q (q (q (q (w 0x96c09a839f07ce 0x6ac46188b50db6 0x224c094826d114a 0x12e29188d9008e) (w 0x2ecc2a88b390679 0x22d435588ed06ca 0x12c45288c30356 0xd1c44d404b91b2)) (q (w 0x93c13a861c8177 0x5543b4800f00da 0x5742ba81910c6e 0x14c05b806b04ba) (w 0x224c36d81290116 0x11e0258047013e 0x12e44480071115 0x230c035c007119d))) (q (q (w 0x119a023c659008e 0xce458e8b391bee 0x239c11782d317ce 0x22e46181ab116a) (w 0x40e07284ed0bb9 0x22e023808b1149 0x2362090c6cb0309 0x79c31b408b8116)) (q (w 0x13ba096c1db03be 0x1a041bc81870aa6 0xc5c18c8d4f0226 0xdc01e812d03f2) (w 0x93c02187c5001e 0x130c15683530fc2 0xea41178b1d1672 0x1b2c0d58c6b0672)))) (q (q (q (w 0xf647683930d52 0x36fc117848911cd 0xf4021c5510356 0x2dcc4ab403d8cb2) (w 0x230c01e88b4825b 0x236445280470116 0xd942a881ea807b 0x37c08a40478d52)) (q (w 0xb423a84f506a6 0x12aa016c551080a 0x4842d8408b8982 0x48606c818a822b) (w 0x25c237403d807a 0x11602280bf0106 0x2ba01ec03d1185 0x31c1c881b902a6))) (q (q (w 0xa946fa40978e9a 0x32469283c90cca 0x12f2063c893015f 0x2441e8cd10b02) (w 0x56c0a9869b0c3a 0x3c14c826d12c6 0xa9c0c481291b4e 0x31c46d88950792)) (q (w 0x221a004c03d0db6 0xf400488b7015e 0x2be0fc81d88013 0xf1431b8d2b02a6) (w 0x1b6c59980c3073e 0xf5c03a40c7801a 0x16042d28ceb0066 0x24ec1a981c9018e)))))) (q (q (q (q (q (w 0x1b6c42a80eb0516 0x1d3400686590d52 0xf543c080970dea 0x26476803d0012) (w 0x4a400782991bb1 0x6e415381890067 0x34264889310aa 0x46410480d680eb)) (q (w 0x81c26c40c7886a 0x128c1ae87ad0c86 0x3b46628da90eca 0x22c24282f101ca) (w 0xb4c46c85510196 0x3436586a9018e 0x63c47380750cb2 0x2628c803d0012))) (q (q (w 0x230a01ec6531689 0x196403540098012 0x146c004c8c30012 0x233c2b8878480eb) (w 0x1864288808b91b2 0x15440c640c780d6 0x31a059c7850166 0x36446740c780ea)) (q (w 0x31e03a80c70193 0x744db8ba91851 0x5402a80a711ee 0x154426a86ab089a) (w 0x227444f861b11da 0x228c20080bb0e4a 0x230c03a8009018e 0x23b40268892818f)))) (q (q (q (w 0x1c03a88ce809b 0xa340d2838081af 0xb840bf81e700c2 0x1ec0d3822480c3) (w 0x79c30c80770322 0x1b74030407b8a22 0x1ee288807b00c3 0xdac4fc84050629)) (q (w 0x23b403d88550abe 0x2428881e703fa 0x1d406b8619018e 0x29c00e800480f7) (w 0x16354801500aa 0x11340ac8061110a 0x229c08d85510952 0x1ec392889d113e))) (q (q (w 0x1d406b80c70012 0x18646180750192 0x76a03ac1b10169 0x2203dc3230536) (w 0x11ba004c06106d2 0x1bd41ef809f02be 0x5c40bc40618e9a 0x1b1c3658890813f)) (q (w 0xfc261872e816b 0xea46358339050e 0x229436584cf0356 0x236400488930bde) (w 0x1ae6ba806a818f 0x6cc09482170509 0x3260bd85c901aa 0xa7c2ef40d78db2))))) (q (q (q (q (w 0x8bc1f38b4d055a 0x102c0d58b1f1672 0x98c45a88e10326 0xc941368299073e) (w 0x35d435481290cba 0x236400481b301ae 0xa1206bc0c7114a 0x165406e8a7700a2)) (q (w 0x6cc36c85c902f6 0x2406380d700d6 0x364467851900a3 0x31e28d805180a2) (w 0x14400481810115 0x3b42a6408b818e 0x154113801901ca 0x232c3c284d5014e))) (q (q (w 0x58446740198d52 0x224c00c819301af 0x14422688d90116 0x25e41c24019818e) (w 0x1dc10c81df04e6 0x64045c1b30302 0x221200cc00900a2 0x227c44e808b1816)) (q (w 0x2402880c70032 0x14428b88ce8033 0x37d200cc01901b2 0x2444983c90366) (w 0x275c28540518032 0x6bc51883f902a6 0x6e436c860f0c1a 0x23b40548088818f)))) (q (q (q (w 0x2261ea872b171e 0x376061874510a9 0x244768089012e 0x15ac2bd40978032) (w 0x30c074802b0b46 0x1d3405480670d72 0x19e04b88b48057 0x28c404f872d0229)) (q (w 0x2ba04bc0c70cc2 0xf146958153036a 0x25e2e48097073e 0x154406588e102f6) (w 0x35d2054c4c910aa 0x21540548619012e 0x14426480190012 0x236445a80670aa2))) (q (q (w 0x1e1446740518a36 0x25e03f889280cf 0x1c5c02880190012 0x3a00cc12100a2) (w 0xb8c0ae81c5096e 0x14cc0a3824f0cd2 0x14618080ff0162 0x1794018871b0605)) (q (w 0x2a61c985c903ce 0x3c13086611b91 0x93c33482e302ba 0x3fc0588533028e) (w 0x132057c6d90602 0x1dcc447404d8032 0x912061c88d110e 0x194418140c785c2))))))))) (q (q (q (q (q (q (q (q (w 0x17942f480310916 0x17240bd81e70aea 0x2437f80c70186 0x116a026c04d0032) (w 0x17942f4863d080a 0x30e2e481e70aea 0x65a026c51b0099 0xb0c018898b077e)) (q (w 0x17240bd81e70152 0x2f7c00040318726 0x154c0d8855709de 0x1aa445a88550816) (w 0x35d427d85ef11c2 0xc6187851b0062 0x644768051009a 0x14646c88a50012))) (q (q (w 0x2400c80af0061 0x23b402888d9114a 0x5ec0614031809a 0x102c2be8000809b) (w 0x22d4470855b13b6 0x146c2a884fb1aea 0x6400485ef009a 0x646c80310aa2)) (q (w 0x134035403180ce 0xdac059404d8aa2 0x1aa446780050362 0x22c44988a5089a) (w 0x640048031009a 0x12a000c8d90002 0x34000400595ca 0x233c28c80018032)))) (q (q (q (w 0x6461800101b2 0xf240d98df500fd 0xf3c1f2842c8033 0x52c1f1403184b6) (w 0x2ed42b6404d87ce 0x1f8402683a3075a 0x22d458e822f1672 0x38c046404d8356)) (q (w 0x1461928963168a 0x19e000804d11b1 0x19a018c03100a1 0xc46780518a36) (w 0x6ac02388ec80cf 0x372023c8d900ce 0x1e0421c88e100c2 0xc46788e7114a))) (q (q (w 0x84a030c0470002 0xbc0ba406781ca 0x95c0f18c73091e 0x178c01885e91362) (w 0x1a6c34682e7005a 0x6241ee81b902d2 0x229444983c90252 0x132442a844d03ca)) (q (w 0x32c4708007119e 0x239c311806111da 0x65402387810002 0x184473878111da) (w 0xb646c80470002 0xb406c88cf0a32 0xbe0db8bd8805b 0xc609483c90215))))) (q (q (q (q (w 0x11e1ae86eb026d 0x19c3af87030f51 0x2294015808880c3 0x428d88b5009a) (w 0xae47688d9005a 0x7ec626824d1c89 0xb4c10084cf0752 0x32c40b9406b8d96)) (q (w 0x8842378257010e 0x16942d182e7071a 0xf740dc85f51926 0x14445280310312) (w 0x132442a802d0252 0xee4695402d8056 0x804033806102ca 0xb4c0be8047090a))) (q (q (w 0x401688930d96 0x146446c802b0aa2 0x2a4c2b887808057 0x1e1446c86190c5a) (w 0xac46780d9000e 0x4a4674402b8002 0xf2016c2e1004a 0x80c18b84bb073e)) (q (w 0x2c41ab88548063 0x2ce411788ed0fc2 0x9458e82e10086 0xabc1cf83e30e32) (w 0x1b6c094802d06c2 0xac449802511b2 0x229400088e70c46 0x23b400988b4805b)))) (q (q (q (w 0x1bda009c7750a36 0xd5c2dc8499096a 0x4c42a85530afe 0x319c1f18b1d055e) (w 0x4a43bd839f07ce 0xb40058a9311c2 0x23640158893004a 0x2f02009c001114a)) (q (w 0x8c411a825f08a2 0x144c350830b0392 0x190c088842b085e 0xfd409e80310492) (w 0x42441d81b705be 0x1aa436588d90db6 0x1bd407f82030c46 0xb638c83010726))) (q (q (w 0x188c46c80431169 0x146c473802d11da 0x2c743f0402d914a 0x126409e84ef08e6) (w 0x15fc35a85b90b02 0xb442a85530362 0x1b6c47386230406 0xb645286a911b2)) (q (w 0x8b4089843d08ad 0xb646a783330402 0x8bc3f289570fb6 0xce459c82af056a) (w 0x1b2c63581ab163a 0x229446c84fb116a 0x4009802d0bde 0x428d8ac30056)))))) (q (q (q (q (q (w 0x4e28c802b001a 0x162401380850fa9 0x7423889b7082e 0x70c20280a71362) (w 0x17240058893002a 0x2a4c2a888e70aea 0x1864311862d0c52 0x1e1426a800311b2)) (q (w 0x233c36480d9000e 0x230c000802b0026 0x4e09483608003 0x2d0200ac2d3043d) (w 0x1aa4035401d86ba 0xe8c2eb402782fa 0xb61b28e448057 0x12ca018c5150001))) (q (q (w 0x6f430e403d86d6 0xf2021c07102fe 0x11e355803d8362 0x14612a8bab07c1) (w 0xd62030c3a90059 0x2ed41f483e7075a 0x2e6c59c84670fc2 0xed2035c55d03d2)) (q (w 0x6ec47740718356 0x21e01888a5010b 0x1a3414c8bd503b5 0x66c066814c8113) (w 0x121c1cf808f033a 0x1e240398171013e 0x8bc2db84670e5a 0x1b142c98b351672)))) (q (q (q (w 0x230c47688ef0722 0x149423685a90062 0x21e04381b902b2 0x21c461816f11dd) (w 0x25446340878062 0x23bc67788548117 0x23e01888c3011b 0x12e430b4087810e)) (q (w 0x88c4c2869f0a26 0x110c36f81290366 0x2a6018871e812b 0x139409180f3029d) (w 0x204130807d001e 0x11405f80c10132 0x6dc0dd88a502e2 0x16dc25f872d00e6))) (q (q (w 0x11601888ef0152 0x23a03ec03111dd 0x116043846f008a 0x21e424809d19d9) (w 0x2292022c0451169 0x3040b880998376 0x1cb40398083036e 0x23bc05485b7097e)) (q (w 0x11604780450062 0x2b3a041c1290285 0x20a047c93b04b2 0x2a6039809b1bc6) (w 0x90419482e90065 0x2a441c40338dc6 0x3a054c1b3039a 0x3cc07e82f1006e))))) (q (q (q (q (w 0x11201bc6ab01be 0x197404440af8356 0x290459b80a90446 0x2e941318153071a) (w 0x150c2d481a9114a 0x1cd4298854f0a8a 0xcc1cf87330dde 0x1b142d6819f0252)) (q (w 0x1f405780451126 0x24ec13583768067 0x2263e38103159e 0x4440398c8d011d) (w 0x2cb448a883b0ec2 0x16b421f819f0352 0x1cd2054c1590aa2 0xca058c3bb0ec2))) (q (q (w 0x11403e80af0152 0x44c121808e8067 0x1d8432a84cd007e 0x10fc59683bd122a) (w 0x22621f80891a06 0x1cb44528073027d 0x163c01b85930b62 0xfc6c7403780fa)) (q (w 0x5bc1de808f1622 0x2ce26280a98d8a 0x164c2d8843f0162 0xdc03e858f02b2) (w 0x2262019c0af0066 0x1140d58037831e 0x1c02019c8c30066 0xcc2c980bf8062)))) (q (q (q (w 0xba44ae40c3808a 0xa4278810f120e 0x1cc04180c101be 0x1c40b886e30252) (w 0x16c425f819f07e6 0x30c1f583110d56 0xa60228033017e 0x16bc2d685a70111)) (q (w 0x2fc057809d0082 0x10602280330052 0x16c442484c10165 0x30c1b6843f0162) (w 0xa405780bf0082 0xcc2d080450066 0x3246ba4029808a 0xa444986e30cb2))) (q (q (w 0x194c6e184cc8067 0x17242c98b2d077a 0x186432c8d750dbe 0xa6019802900fa) (w 0xfc40408ab903c1 0x5a462d832b078e 0x6ec03e40338d3e 0x72406f89fa8083)) (q (w 0x10942bb898b005e 0xcc35c81e3080a 0x4a40db80b90136 0x20ea017c6e30722) (w 0x2294449802f0d76 0x10403e802903ca 0x1f40b788ed116a 0x239c21c88e0805f))))))) (q (q (q (q (q (q (w 0xbe014802f116a 0xd6c20381f112ad 0x13d46ad867909ae 0x1bc44e8858f02c6) (w 0x2154473855301d6 0xa401788b511de 0xa1c11a402f8062 0x72402b85f10472)) (q (w 0xa0c2b187350b1e 0x2041cf85430ad6 0x98c325864d0596 0x6e42fa86050a62) (w 0x3344452883b0722 0x17bc2c9804d166a 0xce01481290d8a 0xcc020c16f11d9))) (q (q (w 0x22d403e802f1126 0x20841378586805f 0x14bc5c285df163e 0x238406581d10816) (w 0x1f436280290d56 0x232017c8b5005e 0x22e2017c02f0062 0x9c0174033810e)) (q (w 0x130432340458052 0x2cd404780a909da 0x153c2a886cb165a 0xa403e804d80f2) (w 0x1160228159005e 0x1b2c59a80b30229 0x1f403c80578b1e 0xa4022802702b2)))) (q (q (q (w 0xfc0a24045805e 0x1b2c35583ab1c8a 0x11445a403f80f2 0x154c013804c808b) (w 0xa401780310116 0x33b402b4027808a 0x5f4033803f00f2 0xbc018802711de)) (q (w 0xc402280330052 0x1f4c20c864e804f 0x2bbc40881cf1756 0xf841ae847f014a) (w 0x1554373825505aa 0x32cc11d402f8a8e 0x19743078443001e 0x17240d980ef01aa))) (q (q (w 0x2e92019c17b0dc6 0x8da01fca4702a6 0x25ca022c1ff01b6 0xf1c0b38a590086) (w 0x6042e484410072 0x7da01cc6e10366 0x6bc0ed81df02f6 0x5c404f8a31071a)) (q (w 0x13631284928087 0xfe3a9803f07f9 0x15e17c85f705f9 0xbca02dc5ab00b5) (w 0x22da033c31b0ade 0x9c46140718a3e 0x2062a588e880f3 0x2342041c1bf1189))))) (q (q (q (q (w 0x9c4694087837e 0x22600088c711ba 0x22e4458031112d 0x23645480311139) (w 0x23e464803111b9 0x229a027c04f1129 0x17140ea409b82da 0x1b9c05589ba813b)) (q (w 0x1b14017801c813f 0x1402017c62d0d56 0xcfc2f8849d0b66 0x3142c58ca1005e) (w 0x1eb2054c62d000e 0x18b400380c5005e 0x1740228956805f 0x18b402f84af00a2))) (q (q (w 0x7440528290808b 0x17c3f0802f008a 0x18b4003838f022e 0x141c353402f8862) (w 0x1c3648337002e 0x1ebc3ea84310d56 0x5c26286e4802f 0x81424940178c5a)) (q (w 0x15542ac805b0126 0x1c13f801d014a 0x116218862d0d56 0x72c04f805d095d) (w 0x45c02f802f013a 0x10c43168007071e 0x14604388c8805f 0x232a02dc0831179)))) (q (q (q (w 0x233a02ec8e50062 0x44041407d80fa 0x1461ca805101b2 0x20e45680311171) (w 0xc7a043c001118d 0x5ac2db409d8aaa 0x191420d40a58b12 0x2be26a84808157)) (q (w 0x16345d786151235 0x56c00740b185a6 0x54c27c81db088e 0x17d434f82a90532) (w 0x2541118df50cba 0xc40d981290a36 0x236406c85f88063 0x23fc0404095889e))) (q (q (w 0x1f2059c89109f6 0x22d205cc0950376 0x9941f182890056 0x23b40d5836513b2) (w 0x2540d5858d1af6 0xae28f80b90022 0x3c205cc4ff00f9 0xbe400d852906fe)) (q (w 0x6e35582d305f6 0x2fe04a863f0b1a 0xd741b780b10129 0x17bc274807d017e) (w 0xac45240b18172 0x25e27d80968173 0x6e404b803f112d 0x4404a80b10b52)))))) (q (q (q (q (q (w 0x1fc42c403f8172 0x2a9c0a14097908a 0x334441680730086 0x1fc1e588870b1a) (w 0x6e4080809509f6 0x225c3a98a468087 0xfc51881670086 0x2c404a85a90372)) (q (w 0x4ba01fc0b90022 0x1564449807f0e02 0x2c405c803f012e 0xfe28f809509f6) (w 0x23c444a807f114d 0xac27d8011007e 0xcc018403f8162 0x22c046801911a6))) (q (q (w 0x6601580b1007e 0x2f44494031848e 0x25400c858b0d8a 0x243404a40198062) (w 0x145400c88ce8063 0xce11f889c8033 0xfe4638c0b11a5 0xc400c80950002)) (q (w 0x146c014403181ae 0x6404a80310087 0x221420488888063 0x40ee8031017a) (w 0x1ce04a858b0032 0x41203fc1bb0e49 0x231c45488d306e6 0x23600c80950002)))) (q (q (q (w 0xcc046807311d9 0x1fc04685ef11da 0xce00c8095011a 0x23ba01cc0390435) (w 0xa52039c0190002 0x222400288870b9a 0x40ee8031017a 0x23b404a80730b16)) (q (w 0x6446140058032 0x1fc001800480ff 0x6400080388007 0x104444400580ee) (w 0xc00280398676 0xcc0188019012a 0x14291400380e6 0x16a401980031116))) (q (q (w 0x10c0188019012a 0x239c001c0950032 0x10c42c68de0800b 0x1f404a88b5000a) (w 0xaf445240198a3e 0x99c06740318ba2 0x6ac10a8d7b07fe 0x1744218858d020a)) (q (w 0xa7404088a7116e 0x4400c80030062 0x6600c88928063 0x199a018c51f0061) (w 0x160433e86531922 0x10c44858a751446 0x141e48111116a 0x18dc21180348067))))) (q (q (q (q (w 0x1a340a9815b0c3a 0xcc1ee826d02d2 0xf2407b8299001e 0x23bc001824b0312) (w 0xc400c80030562 0x1f428f80030cb2 0x1e741c787b88033 0x10c432a805f0272)) (q (w 0x224429b88870626 0x254001858b048e 0x4400c86070032 0x17ec47f80188063) (w 0xc4226818f0032 0xc4566804e8063 0xe6c45240318032 0x290c0c740338032))) (q (q (w 0xcc28e88d9000a 0x233c27f80310032 0x225c09888d8800b 0x1400488c70692) (w 0xc05940198006 0x2bc02540318032 0x162c01882471112 0x140378019000a)) (q (w 0x91c02740318032 0x23ba00cc0190062 0x2600180050012 0x2ea018c16f1181) (w 0xd9c2c5889b015e 0x2400280030062 0x23641cd84008067 0xce00480050066)))) (q (q (q (w 0x2200fc621003d 0xcc47687250376 0x8c4554035800a 0x1e1400180810012) (w 0x1401988ed0e4a 0x23b401a83950a42 0xc404a40238066 0xc600480050006)) (q (w 0x17c08b838f04f1 0x6418786210862 0x8c0c780310012 0x16c00f818e8063) (w 0x8c01880810f0a 0xc00280190012 0x160b788d88007 0x234a001c003119d))) (q (q (w 0xa446c400982de 0xc28c85150a36 0x9c0dd889a8007 0x13ec28a851b0112) (w 0x20a00cc51911b2 0x13ec28d89330376 0x229400180190c5a 0x1e200cc44d031e)) (q (w 0x146446c80190a2a 0x6600180191586 0x6446740238136 0x8c16989e5004f) (w 0x8e00c804f09d2 0x189c49d80570d1d 0x16341dc837f024e 0xc355891b092e)))))))) (q (q (q (q (q (q (w 0x6410088cf05a6 0xf5416984e90006 0x646bb804f0046 0x8c02888ec8047) (w 0x18444e40238032 0xa600180190d56 0xbbc23b8d2f1c91 0x19c114822b0a0a)) (q (w 0x187c129820d013a 0x73c3d787dd0b12 0xe84068801b0126 0x1cf41ce8047074e) (w 0x47c00a802d06ca 0x229400186ab05a6 0x35dc27480230052 0x13f4078401b8032))) (q (q (w 0xbdc34082d7081e 0xc0e88aef1042 0xd9439080488053 0x6400d888b110a) (w 0x6e2e880230006 0x2d4c4ab81a90275 0x19e411e8deb0c02 0x15bc281837f02ca)) (q (w 0x125c2c683b904a6 0x1aac00a891b023a 0x5601383d50006 0x1742016cacd004d) (w 0x35dc011801b002a 0x151c05640158032 0x2a404f82690836 0x3143738003005e)))) (q (q (q (w 0x1a0410f80168037 0x8e0268293008a 0x12a00ac0151125 0x6447682eb0e22) (w 0xfa017c0150002 0xbc0008019121a 0x6400a804b11b2 0xbc0168348805f)) (q (w 0x6400a804b0002 0x2600488ba802b 0x13fc013402d8002 0xc628f8036805f) (w 0x9c2c68cd11075 0x162c300801a8067 0x1aac00a830f0dce 0xcc018401b804e))) (q (q (w 0xd646c80338056 0x242c47a80230821 0x1a5a011c0270006 0xb1416581110122) (w 0xf2401380f90c0a 0x11242134037802a 0x1c5410e81250d36 0xe34518837d1002)) (q (w 0x1b741e485c9006e 0x8c47788a511ce 0x173400a80190036 0xd4018858d036e) (w 0x23640158027005e 0x8ca011c6bf0a3e 0x2c3c165823103f2 0xa41a98b37055a))))) (q (q (q (q (w 0x6c47088ef03a2 0x6dc3c080b9005e 0x4400380150066 0x1b2401188d90056) (w 0x147442a8003004e 0x1aac01e80708037 0x1e04013801b0022 0x1064138401191b2)) (q (w 0x38416a876715de 0x5dc4ab87cf01ce 0x99c15784670fca 0x6c441385570142) (w 0x1aac003807506c6 0x9c46c801b0006 0x7fc2ff40238022 0x229200bc431002e))) (q (q (w 0x1b2400b40238046 0x1c4a00bc003004e 0x74c211899903ea 0x23bc2e481c10792) (w 0x5c47388e11076 0x13dc4cf80150046 0x2ac1b8850f0022 0x18f40f780df003a)) (q (w 0x268433b86ab00ca 0x23642ac87830392 0x147400d8003005e 0x4601380071186) (w 0xc008851f1585 0x23b40d68026802b 0x6400a802c802f 0x5447f80388037)))) (q (q (q (w 0x7600b801b0032 0x6c00e852b118d 0x6e00b80150002 0x13841a488ff119d) (w 0x6400b801b11b2 0x5a00dc0150002 0x6400a80010012 0x24a40c180208013)) (q (w 0x10ac4dd850109b6 0x23f430086530c1a 0x31465085c90dc2 0x231c46086e70b16) (w 0x4431186190d56 0x77400180170036 0x2400c80150002 0x11ec1ba88ee8037))) (q (q (w 0x29c02a80ab01da 0x1aac004801b0aa2 0xc00886290c5a 0x2600b80150002) (w 0x1004000823f0691 0x236400b862d031e 0x188c00c80150012 0x12004c0110006)) (q (w 0x232c47288ed01b2 0x400488bf041e 0x640088629002a 0xa0447640038006) (w 0x91c2f040058a2a 0x4624e803a8013 0x24a200ac0030019 0x38fc03e40118022)))))) (q (q (q (q (q (w 0xc00688a50012 0x1bcc44940098ba2 0x1aa00bc00303ce 0x2444940198356) (w 0xe942f9833c8037 0x29403483e300b2 0x9456883530aca 0x8444598a7103da)) (q (w 0x1bcc49b82bf1332 0x2c274800d0a3e 0xc00286a505c2 0x151c008400b802e) (w 0x7c52e86010a86 0x1b9c65080c50b16 0xd4c083862d0d4a 0x2b7a008c0030422))) (q (q (w 0x23bc36e8ad100c6 0x1bcc15f81ed0022 0xb840028575001a 0x5c46c800b0006) (w 0x14742f080090036 0x2400080848013 0x3600688a48017 0x32005c0030016)) (q (w 0x24461400d8006 0x4600183088013 0x3d200bc0030605 0xc07d401b8006) (w 0x7e001810c803b 0xb82010c00308c1 0xc35e40238006 0x9e0018768804b)))) (q (q (q (w 0x41a014c00301a5 0xc0d0402b8006 0xbe001815c805b 0x93a018c00300a5) (w 0xc05b40338006 0xe0018012806b 0x24090800b11b1 0x2e00088d28013)) (q (w 0x42009c09911b1 0x46010801f005a 0x3c00e812b0051 0x8401180350022) (w 0xbc130401d8dc6 0x6c01380170696 0x4a007c033001e 0x4e4678519002a))) (q (q (w 0xc01883d3001d 0xe00a80350dc6 0x34009839b02c1 0x3e016807a801b) (w 0x471f851d11a9 0x34004805d11ca 0x1f2009c009111e 0x1e1403e4017801a)) (q (w 0x160068005010e 0x1544482848918c9 0x186c002851f010e 0x4b200dc00d0026) (w 0x7a423e84c309e6 0x2f841d48c6b0356 0x142e2801b0106 0x186c2f780b50116))))) (q (q (q (w 0x2a002c00d0026 0x14047851d0a32 0x38fc46c4005801a 0x186c00380870a3a) (w 0x224c00680050026 0x234c4cc826c800b 0x740158011004a 0x4e00680230042)) (q (w 0x4c00080030015 0xa2001c00d07aa 0x44015899903e6 0x2e00680230042) (w 0x21c00082a3000d 0x17bc1ea80030016 0xe0068009000a 0x5a002c00d11dd))) (q (q (w 0x1400085d11c7e 0x2c00040079126 0xca004c00d11d6 0x32dc4cc806d001e) (w 0x8c00481b31d46 0x1c1ea8003001a 0x582001c015114a 0x5c00a88a50032)) (w 0x4cc05188d90006 0x389d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089172),(1,213),(2,254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (w 0x180010009 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R Z1657 u92 92),(R Z2619 u179 179)⟩,⟨⟨Z287,Z4048,Z287,Z287⟩,(R u85 Z1112 85),(R u37 Z1914 37),(R u57 Z2928 57)⟩,⟨(R u76 Z498 76),Z1331,(R (R Z2192 u44 44) u171 171),Z3166⟩,⟨(R u15 Z729 15),Z1532,Z2382,Z3417⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3868,(R Z61 u130 130),(R Z61 u130 130)⟩,Z982,Z1757,(R u60 Z2655 60)⟩,⟨⟨Z359,Z4071,Z359,Z359⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨(R u76 Z541 76),Z1381,(R u108 (R u76 Z2267 76) 108),Z3206⟩,⟨(R u15 Z779 15),Z1554,Z2416,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z1801,Z2771⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,Z1213,Z2016,(R u121 Z2981 121)⟩,⟨(R u108 (R u76 Z609 76) 108),(R u21 Z1467 21),Z2325,Z3259⟩,⟨(R u76 Z820 76),Z1575,Z2485,Z3601⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4022,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),Z2850⟩,⟨⟨Z465,(R (R Z4144 u56 56) u120 120),Z465,Z465⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨Z683,Z1511,Z2353,Z3322⟩,⟨Z921,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,Z1724,Z2632⟩,⟨⟨(R Z296 u69 69),Z4054,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨Z502,(R Z1338 u92 92),(R u108 Z2198 108),Z3178⟩,⟨(R u15 Z734 15),Z1538,Z2387,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,Z990,(R Z1763 u97 97),(R u60 Z2662 60)⟩,⟨⟨Z372,Z4078,Z372,Z372⟩,(R u85 Z1170 85),(R Z1983 u167 167),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u76 Z548 76),(R Z1390 u92 92),(R u37 Z2281 37),Z3210⟩,⟨(R u15 Z786 15),(R u15 Z1559 15),Z2435,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R Z1813 u97 97),Z2796⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1220,(R Z2032 u56 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u15 Z622 15),(R u85 Z1482 85),Z2333,Z3263⟩,⟨Z883,Z1586,(R u121 Z2516 121),Z3609⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4027,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R u57 Z2915 57)⟩,⟨⟨Z477,Z4152,Z477,Z477⟩,(R u121 Z1277 121),Z2117,(R u57 Z3111 57)⟩,⟨Z689,Z1515,Z2361,Z3328⟩,⟨Z925,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2591,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z967,Z1729,Z2643⟩,⟨⟨(R u15 Z308 15),Z4058,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨Z512,Z1353,Z2214,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z741 15),Z1542,(R u15 Z2391 15),Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1011 u28 28) u148 148),Z1773,Z2677⟩,⟨⟨(R Z377 u136 136),Z4106,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1188,(R u101 Z1988 101),(R u57 Z2953 57)⟩,⟨(R u76 Z592 76),(R u21 Z1449 21),(R u37 Z2290 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z793,(R u15 Z1563 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1041 u92 92),Z1822,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z429 u137 137),Z4131,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1235,(R Z2060 u120 120),(R u57 Z3012 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1496,Z2341,Z3306⟩,⟨Z898,(R Z1600 u79 79),Z2548,Z3637⟩⟩,⟨⟨⟨Z183,Z4034,Z183,Z183⟩,(R Z1102 u150 150),Z1905,(R u57 Z2919 57)⟩,⟨⟨(R Z481 u12 12),Z4167,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1294,(R (R Z2140 u44 44) u170 170),(R u57 Z3124 57)⟩,⟨(R Z695 u142 142),Z1519,Z2371,Z3357⟩,⟨Z929,Z1641,Z2600,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R Z1737 u33 33),Z2647⟩,⟨⟨Z336,Z4067,Z336,Z336⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨(R u15 Z529 15),(R (R Z1363 u28 28) u155 155),(R u108 (R u76 Z2256 76) 108),Z3198⟩,⟨(R (R u15 Z745 15) u143 143),Z1546,Z2399,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u148 148),Z1785,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,Z1196,(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u21 Z1458 21),(R u101 Z2311 101),Z3246⟩,⟨(R u76 Z815 76),(R u15 Z1570 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨Z151,Z3960,Z151,Z151⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1843 u44 44) u164 164),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u65 Z447 65),(R (R Z4137 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1248 57),(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨Z671,Z1504,Z2345,Z3317⟩,⟨(R Z904 u17 17),Z1609,(R Z2562 u178 178),Z3644⟩⟩,⟨⟨⟨Z190,Z4041,Z190,Z190⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨Z491,(R (R Z1310 u28 28) u154 154),Z2168,(R u121 Z3138 121)⟩,⟨Z721,Z1525,Z2376,Z3388⟩,⟨Z936,(R Z1653 u92 92),Z2613,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R Z1658 u92 92),Z2626⟩,⟨⟨Z288,Z4049,Z288,Z288⟩,Z1128,(R u101 Z1933 101),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u76 Z499 76),(R Z1335 u92 92),(R (R Z2193 u44 44) u171 171),Z3167⟩,⟨(R u15 Z730 15),Z1533,Z2383,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3870,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u81 81),Z1758,(R u60 Z2656 60)⟩,⟨⟨Z363,Z4072,Z363,Z363⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨(R u76 Z542 76),Z1384,(R (R u108 Z2270 108) u124 124),Z3207⟩,⟨(R u15 Z780 15),(R u15 Z1556 15),Z2420,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z1808,(R (R Z2774 u53 53) u56 56)⟩,⟨⟨Z406,(R (R Z4120 u56 56) u120 120),Z406,Z406⟩,Z1214,Z2020,(R u121 Z2982 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R Z1470 u157 157),Z2329,Z3260⟩,⟨(R u76 Z821 76),Z1580,Z2488,Z3602⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4024,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1076,(R u37 Z1875 37),Z2852⟩,⟨⟨Z466,Z4146,Z466,Z466⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨Z684,Z1512,Z2354,Z3323⟩,⟨Z922,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2588,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z957 u17 17),Z1726,Z2639⟩,⟨⟨(R Z297 u69 69),Z4055,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u121 Z2933 121)⟩,⟨Z504,Z1339,(R u108 Z2201 108),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z735 15),Z1539,Z2388,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,Z1765,Z2663⟩,⟨⟨Z373,Z4103,Z373,Z373⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z554,(R Z1391 u92 92),(R u37 Z2284 37),Z3211⟩,⟨(R u15 Z787 15),Z1560,Z2437,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),(R Z1814 u97 97),Z2797⟩,⟨⟨(R u1 Z415 1),Z4125,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R Z2034 u56 56),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u15 Z634 15),(R u85 Z1487 85),Z2335,Z3293⟩,⟨Z894,Z1588,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3613⟩⟩,⟨⟨⟨Z179,(R (R Z4030 u56 56) u120 120),Z179,Z179⟩,(R u21 Z1081 21),(R u101 Z1891 101),(R u57 Z2916 57)⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,(R u121 Z1280 121),Z2124,(R u57 Z3112 57)⟩,⟨Z690,Z1516,Z2365,Z3351⟩,⟨Z926,Z1634,Z2592,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,Z1732,Z2644⟩,⟨⟨(R u15 Z317 15),(R (R Z4061 u56 56) u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨(R u15 Z524 15),Z1355,Z2222,(R Z3183 u190 190)⟩,⟨(R u15 Z742 15),Z1543,(R u15 Z2392 15),Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1012 u148 148),Z1774,Z2683⟩,⟨⟨(R Z379 u136 136),Z4107,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1190,(R u101 Z1995 101),(R u57 Z2954 57)⟩,⟨(R u108 (R u76 Z595 76) 108),(R u21 Z1452 21),(R u37 Z2296 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z797,(R u15 Z1565 15),(R (R Z2457 u44 44) u176 176),Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z1825,Z2806⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),Z2064,(R u57 Z3013 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1500,Z2342,(R (R Z3311 u120 120) u124 124)⟩,⟨Z899,(R Z1603 u79 79),Z2551,Z3639⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4035,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨(R u76 Z486 76),Z1296,(R (R Z2141 u44 44) u170 170),(R Z3129 u53 53)⟩,⟨Z718,Z1520,Z2372,Z3359⟩,⟨(R Z930 u81 81),Z1642,Z2604,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,Z1750,(R u60 Z2649 60)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4068,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨(R u15 Z530 15),(R (R Z1364 u28 28) u155 155),(R u108 (R u76 Z2258 76) 108),Z3199⟩,⟨(R (R u15 Z748 15) u143 143),Z1550,(R u15 Z2400 15),Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3914 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R Z1788 u33 33),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,Z1199,(R u101 Z1999 101),(R u121 Z2978 121)⟩,⟨(R u76 Z602 76),(R u21 Z1461 21),(R u101 Z2317 101),Z3247⟩,⟨(R u76 Z816 76),Z1571,(R u108 Z2462 108),Z3561⟩⟩,⟨⟨⟨Z157,Z4017,Z157,Z157⟩,(R u85 Z1060 85),(R (R Z1844 u44 44) u164 164),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1251 57),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨Z677,Z1506,Z2346,Z3318⟩,⟨(R Z906 u17 17),Z1614,(R Z2563 u178 178),Z3645⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4042,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨Z495,(R (R Z1311 u28 28) u154 154),Z2170,(R u121 Z3143 121)⟩,⟨Z723,Z1527,Z2377,Z3390⟩,⟨Z941,(R Z1654 u92 92),(R Z2615 u179 179),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,Z1712,Z2627⟩,⟨⟨Z291,Z4050,Z291,Z291⟩,Z1129,(R u101 Z1934 101),(R u121 Z2930 121)⟩,⟨(R u76 Z500 76),(R Z1336 u92 92),(R (R Z2194 u44 44) u171 171),Z3168⟩,⟨(R u15 Z731 15),Z1536,Z2385,Z3420⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3871,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R Z1760 u97 97),Z2657⟩,⟨⟨Z364,(R (R Z4075 u56 56) u120 120),Z364,Z364⟩,(R u85 Z1168 85),(R u37 Z1973 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u76 Z546 76),(R Z1388 u92 92),Z2276,Z3208⟩,⟨(R u15 Z781 15),Z1557,Z2425,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3945,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1028,Z1809,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2022,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u15 Z619 15),(R u85 Z1475 85),Z2330,Z3261⟩,⟨(R u76 Z822 76),Z1583,(R u57 Z2490 57),Z3603⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4025,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3105⟩,⟨Z687,Z1513,Z2358,Z3325⟩,⟨Z923,(R (R Z1630 u64 64) u160 160),Z2589,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u17 17),Z1727,Z2641⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨Z505,(R Z1340 u92 92),(R u108 Z2203 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u15 Z736 15),Z1540,(R u15 Z2389 15),Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,Z1770,(R u60 Z2667 60)⟩,⟨⟨(R Z375 u136 136),Z4104,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1182,(R u101 Z1986 101),(R u57 Z2951 57)⟩,⟨Z558,(R Z1392 u92 92),(R u37 Z2285 37),Z3227⟩,⟨Z791,(R u15 Z1561 15),Z2439,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1039 u92 92),Z1818,Z2799⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,(R Z2035 u56 56),(R u57 Z3010 57)⟩,⟨(R Z643 u5 5),(R u85 Z1488 85),Z2336,Z3294⟩,⟨Z896,Z1592,Z2541,Z3632⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4032,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u57 Z2917 57)⟩,⟨⟨Z479,(R (R Z4163 u56 56) u120 120),Z479,Z479⟩,Z1288,Z2135,(R u57 Z3117 57)⟩,⟨Z691,Z1517,Z2369,Z3352⟩,⟨Z927,Z1635,Z2593,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R Z1734 u33 33),Z2645⟩,⟨⟨(R Z323 u5 5),Z4063,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1144 21),Z1958,(R u121 Z2938 121)⟩,⟨(R u15 Z525 15),Z1358,(R u108 (R u76 Z2253 76) 108),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 Z743 15),Z1544,Z2394,Z3493⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,(R (R Z1013 u28 28) u148 148),Z1775,Z2689⟩,⟨⟨Z391,(R (R Z4110 u56 56) u120 120),Z391,Z391⟩,Z1193,(R u101 Z1996 101),(R u57 Z2955 57)⟩,⟨(R u76 Z596 76),(R u21 Z1455 21),(R Z2299 u173 173),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z803 u12 12),Z1566,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨Z139,(R (R Z3957 u56 56) u120 120),Z139,Z139⟩,(R u21 Z1046 21),(R (R Z1839 u44 44) u164 164),Z2823⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R u57 Z3014 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1501,Z2343,(R (R Z3315 u120 120) u124 124)⟩,⟨Z901,Z1606,Z2553,Z3641⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4038,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨(R u76 Z488 76),Z1305,(R (R Z2143 u44 44) u170 170),(R u121 Z3132 121)⟩,⟨Z719,Z1521,Z2374,Z3375⟩,⟨(R Z932 u81 81),Z1646,Z2606,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,Z1752,Z2650⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,(R u85 Z1158 85),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨(R u15 Z531 15),(R (R Z1365 u28 28) u155 155),(R u108 (R u76 Z2262 76) 108),Z3200⟩,⟨(R (R u15 Z749 15) u143 143),Z1551,(R u15 Z2401 15),Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3916,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1018,(R Z1791 u33 33),Z2753⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,(R Z1205 u56 56),(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨(R u108 (R u76 Z604 76) 108),(R u21 Z1462 21),(R u101 Z2320 101),Z3252⟩,⟨Z817,(R u15 Z1572 15),(R u108 Z2473 108),Z3598⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,(R u85 Z1062 85),(R u108 Z1859 108),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R u57 Z1254 57),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨Z678,Z1507,Z2347,Z3319⟩,⟨(R Z908 u17 17),Z1620,(R Z2565 u178 178),Z3649⟩⟩,⟨⟨⟨Z284,Z4043,Z284,Z284⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨(R u76 Z496 76),(R (R Z1312 u28 28) u154 154),Z2188,(R u121 Z3144 121)⟩,⟨(R u15 Z725 15),Z1529,Z2378,Z3412⟩,⟨Z942,(R Z1655 u92 92),(R Z2616 u179 179),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3769,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z954,Z1723,Z2630⟩,⟨⟨Z293,Z4053,Z293,Z293⟩,(R u21 Z1130 21),(R u101 Z1935 101),(R u121 Z2931 121)⟩,⟨(R u76 Z501 76),(R Z1337 u92 92),(R (R Z2195 u44 44) u171 171),Z3175⟩,⟨(R u15 Z733 15),Z1537,(R u15 Z2386 15),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3872,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R Z1761 u97 97),(R u60 Z2661 60)⟩,⟨⟨Z370,Z4077,Z370,Z370⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u76 Z547 76),(R Z1389 u92 92),(R u37 Z2278 37),Z3209⟩,⟨(R u15 Z785 15),Z1558,(R Z2430 u79 79),Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1031,Z1811,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1219,Z2029,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u15 Z621 15),(R u85 Z1481 85),Z2332,Z3262⟩,⟨(R Z827 u79 79),Z1584,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3604⟩⟩,⟨⟨⟨Z177,Z4026,Z177,Z177⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z476,(R (R Z4150 u56 56) u120 120),Z476,Z476⟩,(R u121 Z1274 121),(R Z2112 u97 97),(R u57 Z3106 57)⟩,⟨Z688,Z1514,Z2359,Z3327⟩,⟨Z924,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3811,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z962 u17 17),Z1728,Z2642⟩,⟨⟨Z300,Z4057,Z300,Z300⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨Z510,Z1341,(R u108 Z2204 108),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u15 Z740 15),Z1541,Z2390,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,Z1771,Z2676⟩,⟨⟨(R Z376 u136 136),Z4105,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1187,(R u101 Z1987 101),(R u57 Z2952 57)⟩,⟨(R Z564 u79 79),Z1393,(R u37 Z2287 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z792,Z1562,Z2450,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1040 u92 92),Z1819,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u1 Z420 1),(R (R Z4129 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1231 u120 120),(R Z2058 u120 120),(R u57 Z3011 57)⟩,⟨Z650,(R u85 Z1493 85),Z2340,Z3300⟩,⟨Z897,Z1597,Z2547,Z3635⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4033,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2918 57)⟩,⟨⟨(R Z480 u12 12),(R (R Z4164 u56 56) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1293,(R (R Z2138 u44 44) u170 170),(R u57 Z3118 57)⟩,⟨(R Z692 u142 142),Z1518,Z2370,Z3353⟩,⟨Z928,Z1636,Z2594,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R Z1735 u33 33),Z2646⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,(R Z1154 u151 151),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨Z528,(R (R Z1362 u28 28) u155 155),(R u108 Z2254 108),Z3188⟩,⟨(R u15 Z744 15),Z1545,(R u15 Z2395 15),Z3495⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R (R Z1014 u28 28) u148 148),Z1782,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,Z1194,(R u101 Z1997 101),(R u57 Z2956 57)⟩,⟨(R u108 (R u76 Z598 76) 108),(R u21 Z1456 21),(R u101 Z2304 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u76 Z814 76),(R u15 Z1569 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3557⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,(R u21 Z1050 21),(R (R Z1842 u44 44) u164 164),Z2824⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R u57 Z3015 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1503,Z2344,(R (R Z3316 u120 120) u124 124)⟩,⟨Z903,Z1608,Z2560,Z3642⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4039,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨(R u76 Z489 76),(R (R Z1309 u28 28) u154 154),(R u108 Z2154 108),(R u121 Z3137 121)⟩,⟨Z720,Z1524,Z2375,Z3385⟩,⟨(R Z934 u81 81),Z1647,Z2610,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,Z1754,Z2651⟩,⟨⟨Z354,Z4070,Z354,Z354⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨Z532,(R (R Z1366 u28 28) u155 155),(R u108 (R u76 Z2264 76) 108),Z3205⟩,⟨Z777,Z1553,Z2411,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3917,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1019,Z1797,Z2770⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,(R Z1206 u56 56),Z2011,(R u121 Z2980 121)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u21 Z1464 21),(R u101 Z2322 101),Z3258⟩,⟨Z819,(R u15 Z1573 15),(R u108 Z2478 108),Z3599⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4019,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1066 85),Z1867,Z2849⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R Z1256 u17 17),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨Z681,Z1510,Z2348,Z3321⟩,⟨Z920,(R (R Z1627 u28 28) u160 160),(R Z2567 u178 178),Z3651⟩⟩,⟨⟨⟨Z285,(R (R Z4046 u56 56) u120 120),Z285,Z285⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨(R u76 Z497 76),(R (R Z1314 u28 28) u154 154),(R (R Z2191 u44 44) u171 171),Z3158⟩,⟨(R u15 Z727 15),Z1530,Z2381,Z3415⟩,⟨Z943,Z1656,(R Z2618 u179 179),Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
