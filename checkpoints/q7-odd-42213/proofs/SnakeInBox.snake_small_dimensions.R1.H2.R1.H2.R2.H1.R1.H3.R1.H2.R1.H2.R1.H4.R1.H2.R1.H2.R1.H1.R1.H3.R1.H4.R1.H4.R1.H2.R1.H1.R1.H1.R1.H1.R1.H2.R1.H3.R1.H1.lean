import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1970121 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 131956697071716) (lf 35736342732817) (lf 35736342732817)) (lf 35738356146207) (lf 68725718556749)) (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 88858040197222780681601030) (lf 47834058006599) (lf 9003074085041039229092)) (node (node (lf 46730922074117) (lf 10603642910) (lf 46730922074117) (lf 46730922074117)) (lf 11611185293) (lf 5436448837) (lf 62129856897071)) (node (node (lf 88520954912905) (lf 16912449590) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834789) (lf 14698586323) (lf 8255135803))) (node (node (node (lf 4630814725) (lf 3309875) (lf 4630814725) (lf 4630814725)) (lf 123705863954585) (lf 35738221944865) (lf 139103053717709)) (node (node (lf 918828891648401540) (lf 13087408144) (lf 918828891648401540) (lf 918828891648401540)) (lf 26391030841380) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 99516339658901) (lf 12885426211) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 14832738445) (lf 508967238280806448)) (node (node (lf 10404369013426366930962) (lf 14228676692) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307680279) (lf 9003002018649834406036) (lf 563017030879117372))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (lf 1351717) (lf 565315) (lf 14698602655)) (node (node (lf 2951623176328392572936) (lf 13087473688) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 128105521160329) (lf 119310502125765) (lf 893035)) (node (node (lf 47830836387863) (lf 123156577386536) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 53331750412361) (lf 811091)) (node (node (lf 3394345040695296950284) (lf 117661166649416) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 4228358203) (lf 119311441764505) (lf 794689))) (node (node (node (lf 40133852209157) (lf 3342685) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (lf 1925293) (lf 745551) (lf 110016824868412175078228012)) (node (node (lf 118208171532435) (lf 126455917625396) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607889) (lf 123709085556881) (lf 1859795)) (node (node (lf 12819095695) (lf 123159664394326) (lf 12819095695) (lf 12819095695)) (lf 68723570860061) (lf 8255135771) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 11732417495893935505438) (lf 123709890978005)) (node (node (lf 110511187435657) (lf 3309947) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 56629748359175) (lf 9003074085041038983332)) (node (node (lf 46732801187861) (lf 116558836432926) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 6241755205) (lf 16175194343)) (node (node (lf 119309428007049) (lf 116561118134336) (lf 119309428007049) (lf 119309428007049)) (lf 32988906012708) (lf 1744981) (lf 16980598971))) (node (node (node (lf 13221568645) (lf 3309885) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 292768064666468384) (lf 8265136760400524181660)) (node (node (lf 9961593105863934074886) (lf 123154966773776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318121824421) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 117110136316053) (lf 15033172003) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 5436465223) (lf 132507192074417)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 34088551858198) (lf 1761367) (lf 139105000128732))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (lf 55528894308389) (lf 1614019) (lf 1695903)) (node (node (lf 2951695242168969035784) (lf 123155503644696) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8560118005452542083208) (lf 128107668906121) (lf 1941739)) (node (node (lf 30238650327059) (lf 15771959336) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783081) (lf 53331750363153) (lf 2023669)) (node (node (lf 990879889489084564) (lf 13422649416) (lf 990879889489084564) (lf 990879889489084564)) (lf 4228341787) (lf 123709622493385) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (lf 810742502202318980) (lf 125907840344261) (lf 1876069)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1417261) (lf 12175328519692063703106) (lf 139104396091597)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 132505178546321) (lf 16980549861)) (node (node (lf 18144022470673) (lf 15772336214) (lf 18144022470673) (lf 18144022470673)) (lf 33538661785629) (lf 1794259) (lf 3211543)))) (node (node (node (node (lf 106662426886276) (lf 3260715) (lf 106662426886276) (lf 106662426886276)) (node (lf 87046201075363972919820304) (lf 16912449643) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575599) (lf 121510733455517)) (node (node (lf 7379454317793297612932) (lf 3342721) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 126455515512999) (lf 98531217785703672605851654) (lf 61029808136231)) (node (node (lf 83418980840616371454885892) (lf 126454441230366) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449485359) (lf 14027432133) (lf 132507191861423)) (node (node (lf 7969822186296669536392) (lf 126456722931776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 50583239802900) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3244351) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 106115288670369) (lf 15101288607)) (node (node (lf 113809185431687) (lf 138548129792016) (lf 113809185431687) (lf 113809185431687)) (lf 101716168335497) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 117110136283269) (lf 16912449571) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 14027448519) (lf 1085498367919587536)) (node (node (lf 1286173) (lf 1925187) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 5839044630) (lf 2023615))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88253503491431971867082756) (lf 1613893) (lf 53332488618016)) (node (node (lf 7674638256168252833928) (lf 15771828248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 483373) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 101553901350691461298487312) (lf 2007219)) (node (node (lf 18144022454295) (lf 117661971955796) (lf 18144022454295) (lf 18144022454295)) (lf 4501284810151336230938) (lf 1008925627905638600) (lf 3260675))) (node (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1368103) (lf 125907571875973) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 126454307012636) (lf 46730922074131) (lf 46730922074131)) (lf 4094009381) (lf 1925325) (lf 139104127590573)) (node (node (lf 18143619751945) (lf 14227767350) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 8855446076609906966672) (lf 16443547829)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899919622172) (lf 53332555816989) (lf 3277083)))) (node (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (lf 106113677910173) (lf 864796144299262110) (lf 123709890928797)) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 113812943986823) (lf 60480052314150)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 4228243471) (lf 14832738501) (lf 1974385)) (node (node (lf 17044376608787) (lf 138551351017536) (lf 17044376608787) (lf 17044376608787)) (lf 1098979476296319124) (lf 121510599237781) (lf 8389501021))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (lf 303139) (lf 106115624206496) (lf 1843407)) (node (node (lf 927837191354310790) (lf 92369177608216) (lf 927837191354310790) (lf 927837191354310790)) (lf 128105521160357) (lf 43985364631620) (lf 1080992019110461608)) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (lf 35737416622097) (lf 1958095) (lf 1085497268139327664)) (node (node (lf 51129505521685) (lf 16107724912) (lf 51129505521685) (lf 51129505521685)) (lf 105565532881064) (lf 14430036119) (lf 1024097))) (node (node (node (lf 40133852209159) (lf 3342673) (lf 40133852209159) (lf 40133852209159)) (lf 95119098552453) (lf 46734143692805) (lf 123709890961569)) (node (node (lf 1812127763) (lf 10469269532) (lf 1812127763) (lf 1812127763)) (lf 876603) (lf 630851) (lf 68727060930605)) (node (node (lf 87421443301523) (lf 116560312827956) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 123709085556937) (lf 2023603)) (node (node (lf 34636696838159) (lf 14227955796) (lf 34636696838159) (lf 34636696838159)) (lf 35738222026805) (lf 1008925627771322520) (lf 3178761))) (node (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (lf 56628540153895) (lf 7822338331541218279556) (lf 59380406452260)) (node (node (lf 15944596496389) (lf 138548935098396) (lf 15944596496389) (lf 15944596496389)) (lf 7315365933) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 17593863929864) (lf 15435874358) (lf 17593863929864) (lf 17593863929864)) (lf 12550840499) (lf 5704933395) (lf 16577781975)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 68725987057749) (lf 3178789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 34638576148511) (lf 51132995575837)) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 8707908163813707907236)) (node (node (lf 46732801155093) (lf 105563719991326) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 6241787981) (lf 13503521126143666995278)) (node (node (lf 119307817394325) (lf 12885450816) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 14295916691) (lf 13946297033705294348346))) (node (node (node (lf 9463472261) (lf 3178813) (lf 9463472261) (lf 9463472261)) (lf 106113677910161) (lf 4362575921) (lf 121510330736797)) (node (node (lf 918828892453707908) (lf 109960827043856) (lf 918828892453707908) (lf 918828892453707908)) (lf 22542538801160) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 117108525703317) (lf 1597475) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 15906480269) (lf 132507192107241)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 30239992635415) (lf 9002984002601856041108) (lf 139104664527069))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (lf 29140078370853) (lf 581699) (lf 1794207)) (node (node (lf 2951695233922430500872) (lf 109961363914776) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 6789194545579406164104) (lf 128107668906183) (lf 909419)) (node (node (lf 30238247673863) (lf 125355600674856) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446953) (lf 53331750412305) (lf 811059)) (node (node (lf 3394471143134332141580) (lf 123158724870216) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 4094124083) (lf 123709622509769) (lf 7584096321))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 99517413499013) (lf 97926681079912863791333380) (lf 106993846205060452603936802)) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (lf 1925295) (lf 876623) (lf 139104396091621)) (node (node (lf 118208171532423) (lf 12080472116) (lf 118208171532423) (lf 118208171532423)) (lf 7084346957107568115856) (lf 132505178579089) (lf 1859763)) (node (node (lf 7010483411371519295630) (lf 125358687682646) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738221977645) (lf 549489738181656602) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405471) (lf 139103322218715)) (node (node (lf 110512261177481) (lf 3342715) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774343) (lf 56630687948871) (lf 1892455)) (node (node (lf 46732801122309) (lf 117658348077086) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 7315497029) (lf 132507192058063)) (node (node (lf 6789122479188201341064) (lf 117660629778496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32988906012692) (lf 51132995624981) (lf 2056411))) (node (node (node (lf 11074117765) (lf 3326269) (lf 11074117765) (lf 11074117765)) (lf 106113677893777) (lf 106115691389105) (lf 9298167940976811278492)) (node (node (lf 9961593105864873598982) (lf 126453501706256) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 92919941079177) (lf 8486430125394151096454) (lf 132506789404873)) (node (node (lf 99516339626117) (lf 15301640227) (lf 99516339626117) (lf 99516339626117)) (lf 12819226767) (lf 7449747535) (lf 132507191877809)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239925518358) (lf 5839142982) (lf 139105000063196))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (lf 55528088969221) (lf 1630403) (lf 1008926177661403294)) (node (node (lf 7674638247921714299016) (lf 125354526933016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 1958123)) (node (node (lf 47830836371475) (lf 131952670539816) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783057) (lf 62127843385361) (lf 2056437)) (node (node (lf 990878240020267148) (lf 15772221512) (lf 990878240020267148) (lf 990878240020267148)) (lf 8254906427) (lf 123709622493337) (lf 3195139))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (lf 1026919682631073957) (lf 112713432342661) (lf 59930162520133)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (lf 3288703013) (lf 1695949) (lf 139104396091565)) (node (node (lf 18143619768341) (lf 12885426230) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 132506252353681) (lf 16980549845)) (node (node (lf 35736342749213) (lf 131955757547606) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810925) (lf 1794203) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972785569808) (lf 16913358972) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 12953575583) (lf 139103053766813)) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (lf 126455112851590) (lf 98531217821735768159698950) (lf 60480052543558)) (node (node (lf 86321931657363) (lf 10604077086) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 14832771277) (lf 16040911055)) (node (node (lf 7969822190145161576584) (lf 12885778496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 134702322458773) (lf 46734747664404) (lf 8389615709))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 869299194036617376) (lf 15101255887)) (node (node (lf 96217938927759) (lf 85772107743256) (lf 96217938927759) (lf 96217938927759)) (lf 97318121808009) (lf 40136939708425) (lf 132506789388457)) (node (node (lf 6641530511650192507012) (lf 98967321215016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416622121) (lf 1712335) (lf 1085498367919587504)) (node (node (lf 33537051025429) (lf 1597547) (lf 33537051025429) (lf 33537051025429)) (lf 106115288703129) (lf 14564384967) (lf 1958079))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 46734412161093) (lf 15101305049)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (lf 876589) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 47832446984199) (lf 12080144436) (lf 47832446984199) (lf 47832446984199)) (lf 132503030833321) (lf 123709085573321) (lf 2056439)) (node (node (lf 34636831121431) (lf 123159530176596) (lf 34636831121431) (lf 34636831121431)) (lf 12819325083) (lf 1008925627905638552) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3309933) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 125908377247941) (lf 59380406698052)) (node (node (lf 29139004465171) (lf 10469859356) (lf 29139004465171) (lf 29139004465171)) (lf 3020201997) (lf 1695939) (lf 130307497500845)) (node (node (lf 17593863946260) (lf 14362001462) (lf 17593863946260) (lf 17593863946260)) (lf 3691405331) (lf 1728595) (lf 16443416757)) (node (node (lf 53328528793625) (lf 15033262176) (lf 53328528793625) (lf 53328528793625)) (lf 95509714816837451367415836) (lf 68725718605909) (lf 3326235)))) (node (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (lf 123705863954589) (lf 1581121) (lf 139103322218701)) (node (node (lf 112709673787525) (lf 98965710602256) (lf 112709673787525) (lf 112709673787525)) (lf 22542605918217) (lf 127008023060679) (lf 9076870068535266394310)) (node (node (lf 117108525670547) (lf 11274616867) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 15906480325) (lf 7584210993)) (node (node (lf 32437673631771) (lf 13422362691) (lf 32437673631771) (lf 32437673631771)) (lf 9002839869819446395028) (lf 121510330671253) (lf 8389500989))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (lf 319523) (lf 869299194036617376) (lf 15101190303)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 128104447385737) (lf 40136872591368) (lf 1049465172316979368)) (node (node (lf 30238247673875) (lf 109962437656616) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 1695887) (lf 1007715)) (node (node (lf 51131384602653) (lf 16912449603) (lf 51131384602653) (lf 51131384602653)) (lf 101716906541208) (lf 9076770979996205891734) (lf 1024065))) (node (node (node (lf 40134925950983) (lf 3178845) (lf 40134925950983) (lf 40134925950983)) (lf 125905692598437) (lf 55530236715013) (lf 123709890896033)) (node (node (lf 3422740499) (lf 92369446043676) (lf 3422740499) (lf 3422740499)) (lf 10994736881380318609442) (lf 745549) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 117659824472116) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 132505178579145) (lf 2056419)) (node (node (lf 144132232251097102) (lf 15772319828) (lf 144132232251097102) (lf 144132232251097102)) (lf 35738222026781) (lf 1794139) (lf 3211529))) (node (node (node (lf 110511187370119) (lf 3244399) (lf 110511187370119) (lf 110511187370119)) (lf 56627600613383) (lf 8412634141899923931268) (lf 130307497681061)) (node (node (lf 29139004497941) (lf 10603487262) (lf 29139004497941) (lf 29139004497941)) (lf 3984766962290204639244) (lf 1925339) (lf 9298226494919463764140)) (node (node (lf 88520954929289) (lf 876598) (lf 88520954929289) (lf 88520954929289)) (lf 12148170899) (lf 6107619411) (lf 2056315)) (node (node (lf 18143888220177) (lf 126459138850916) (lf 18143888220177) (lf 18143888220177)) (lf 35738356244511) (lf 53332555767837) (lf 3227941))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 15435915366) (lf 35736342700049) (lf 35736342700049)) (lf 34638307647519) (lf 68725718556701)) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 9003056068993060733092)) (node (node (lf 29139004465157) (lf 13087522846) (lf 29139004465157) (lf 29139004465157)) (lf 15906218125) (lf 7315529805) (lf 13503521126143666798638)) (node (node (lf 119307817394313) (lf 13087801408) (lf 119307817394313) (lf 119307817394313)) (lf 29140480991253) (lf 14698602707) (lf 2072827))) (node (node (node (lf 10000343173) (lf 3244349) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 4362575905) (lf 139103053717661)) (node (node (lf 1171471) (lf 116557896908816) (lf 1171471) (lf 1171471)) (lf 26391030841352) (lf 127007486173319) (lf 132506789404901)) (node (node (lf 99516071190661) (lf 14227767331) (lf 99516071190661) (lf 99516071190661)) (lf 16040468655) (lf 8707854109071898083468) (lf 132507192107217)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 9003002017000365523092) (lf 1139548161054703836))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (lf 55528357437477) (lf 680003) (lf 1761487)) (node (node (lf 2951695242168969052172) (lf 116558433779736) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8560118009301034123428) (lf 128107132035269) (lf 876643)) (node (node (lf 47830433718279) (lf 126455112319016) (lf 47830433718279) (lf 47830433718279)) (lf 62125695639569) (lf 53331750395977) (lf 679987)) (node (node (lf 121506840682645) (lf 125357748158536) (lf 121506840682645) (lf 121506840682645)) (lf 8254890043) (lf 123709622509721) (lf 1729450434148171840))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (lf 125906229502117) (lf 97926681115943859833552900) (lf 15504023779)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 1925307) (lf 745539) (lf 132507057823949)) (node (node (lf 711652314142883974) (lf 15772057652) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827497320616) (lf 132506252353737) (lf 1728691)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 1810651) (lf 3178773)))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 16107044971) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953575611) (lf 123709890977949)) (node (node (lf 110512261243017) (lf 3178881) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427527) (lf 56630687883271) (lf 61029808365639)) (node (node (lf 83417800140907063963435012) (lf 123155906297886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 5167947789) (lf 16175194319)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140413874196) (lf 51132995510293) (lf 2056379))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 106115691389089) (lf 9298154428528259072156)) (node (node (lf 87420906365063) (lf 15771762704) (lf 87420906365063) (lf 87420906365063)) (lf 97318121824393) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 117108525670533) (lf 1925155) (lf 117108525670533) (lf 117108525670533)) (lf 16040452239) (lf 7449731143) (lf 132507057856689)) (node (node (lf 981886983952629915) (lf 15302418532) (lf 981886983952629915) (lf 981886983952629915)) (lf 34088551759894) (lf 5839142934) (lf 1139548161054703836))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (lf 55528894341157) (lf 1728707) (lf 1843297)) (node (node (lf 7674638256168252850316) (lf 126454038577176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 1925347)) (node (node (lf 47832446984211) (lf 138549740404776) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 62128917192721) (lf 2007267)) (node (node (lf 990879889489035404) (lf 131954818023496) (lf 990879889489035404) (lf 990879889489035404)) (lf 3959840795) (lf 119311307448473) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3178861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1026915284316102788) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (lf 4094042157) (lf 1679555) (lf 132507057627309)) (node (node (lf 13745439023113) (lf 1597494) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 8265082710607389065360) (lf 16980549813)) (node (node (lf 53328528793629) (lf 138552827412566) (lf 53328528793629) (lf 53328528793629)) (lf 68723570810909) (lf 1810525) (lf 3162395)))) (node (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 138554572243056) (lf 88521357631641) (lf 88521357631641)) (lf 12819325087) (lf 123709890928845)) (node (node (lf 9887797121270329483268) (lf 86871082516496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 126455515504774) (lf 118211393167559) (lf 60480052543526)) (node (node (lf 99516071190675) (lf 15771877406) (lf 99516071190675) (lf 99516071190675)) (lf 3154436111) (lf 15906513101) (lf 16040911023)) (node (node (lf 7969822190145161560200) (lf 15772155968) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 50583239688212) (lf 8389615677))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (lf 123708011454609) (lf 106115624272048) (lf 1843415)) (node (node (lf 927837190414786694) (lf 86871619387416) (lf 927837190414786694) (lf 927837190414786694)) (lf 128104984289445) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 7822122132367603810436) (lf 11274731560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 26941189333009) (lf 1695943) (lf 1085498367919390896)) (node (node (lf 51129237069845) (lf 1925315) (lf 51129237069845) (lf 51129237069845)) (lf 101716973658265) (lf 14564384919) (lf 137455464202430))) (node (node (node (lf 22541129293831) (lf 3211601) (lf 22541129293831) (lf 22541129293831)) (lf 88255274414894044026257412) (lf 55530505183301) (lf 15101304993)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 385059) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 84022336846697872777953286) (lf 13087703092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766673) (lf 132505178595529) (lf 2023651)) (node (node (lf 17044242358287) (lf 125358553464916) (lf 17044242358287) (lf 17044242358287)) (lf 16845889723) (lf 977398781112287384) (lf 3326211))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (lf 56628003282983) (lf 117111747289221) (lf 59380406698020)) (node (node (lf 46731190509587) (lf 15771861020) (lf 46731190509587) (lf 46731190509587)) (lf 7315234853) (lf 1794255) (lf 139104127393965)) (node (node (lf 13745371906056) (lf 15033172022) (lf 13745371906056) (lf 13745371906056)) (lf 3959840787) (lf 5839167571) (lf 2023655)) (node (node (lf 35736342749201) (lf 15772418144) (lf 35736342749201) (lf 35736342749201)) (lf 95509714830349899516968988) (lf 51133398294557) (lf 3211553)))) (node (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (lf 88521357598865) (lf 4362592317) (lf 123709890863261)) (node (node (lf 95118293082253) (lf 9664118800) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 118210990497927) (lf 9076870068535266394278)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 7449468943) (lf 13758931085) (lf 7584194609)) (node (node (lf 50029859676187) (lf 13423370312) (lf 50029859676187) (lf 50029859676187)) (lf 1098977826827436180) (lf 9003002018649834406084) (lf 8389369917))) (node (node (node (lf 2617434119) (lf 3260741) (lf 2617434119) (lf 2617434119)) (lf 417827) (lf 106115221553312) (lf 1843359)) (node (node (lf 44531361898505) (lf 10200989720) (lf 44531361898505) (lf 44531361898505)) (lf 101716705222793) (lf 43985364631560) (lf 1080992018976014504)) (node (node (lf 47830433718291) (lf 116559507521576) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 16040714383) (lf 1007699)) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (lf 105565532782744) (lf 123709622509781) (lf 925793))) (node (node (node (lf 13745036271621) (lf 3277149) (lf 13745036271621) (lf 13745036271621)) (lf 99517145063557) (lf 55531042086981) (lf 1013430876934635680)) (node (node (lf 3025491222364862709779) (lf 98966515908636) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433773) (lf 876621) (lf 68726792429613)) (node (node (lf 87421443301511) (lf 123157382692916) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607913) (lf 114912724066449) (lf 2056403)) (node (node (lf 279240771163602958) (lf 131955623329876) (lf 279240771163602958) (lf 279240771163602958)) (lf 33539064504349) (lf 8255152219) (lf 3178765))) (node (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (lf 56628540203047) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 92369580261406) (lf 46731190542357) (lf 46731190542357)) (lf 11879686309) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 101715631349911) (lf 1925174) (lf 101715631349911) (lf 101715631349911)) (lf 12550824083) (lf 5839151123) (lf 8389615707)) (node (node (lf 35736342732825) (lf 15301697636) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 53332555702301) (lf 3309861))))) (node (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 15772467302) (lf 53328528744465) (lf 53328528744465)) (lf 11732417495893935570990) (lf 105181121531399715726917660)) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 47833655336967) (lf 9003074083391570215076)) (node (node (lf 46731190509573) (lf 109961766567966) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693858444) (lf 5436448781) (lf 13503516619794991923246)) (node (node (lf 119309428072601) (lf 109964048269376) (lf 119309428072601) (lf 119309428072601)) (lf 33538661720085) (lf 14430134419) (lf 16980599003))) (node (node (node (lf 11074084997) (lf 3277117) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 4362477601) (lf 139103053652125)) (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (lf 26391030824968) (lf 127008023044231) (lf 128108608659657)) (node (node (lf 117108257235077) (lf 14362001443) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 1695823) (lf 132507192107185)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 34088551858214) (lf 9003002018649834291348) (lf 139105000128748))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (lf 29139809902597) (lf 811075) (lf 1761439)) (node (node (lf 2951695242168969052168) (lf 117657945423896) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 8560081976655523119240) (lf 119311039013001) (lf 1007723)) (node (node (lf 47832447000599) (lf 11275165736) (lf 47832447000599) (lf 47832447000599)) (lf 91882494649641645491191824) (lf 53331750395921) (lf 67076786634802)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228341811) (lf 119311441666201) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436549) (lf 117111747322053) (lf 1053968771944571074)) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (lf 128655344124076) (lf 876635) (lf 132507057823917)) (node (node (lf 963857191810515078) (lf 131953475846196) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855234388183685070992) (lf 123709085524113) (lf 9224480056518695862450)) (node (node (lf 18144022470681) (lf 14362173526) (lf 18144022470681) (lf 18144022470681)) (lf 35738221912093) (lf 16846135515) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820312) (lf 16108052592) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 106115691307167) (lf 139103053766869)) (node (node (lf 6198790635083801870468) (lf 3211649) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 95668787273862) (lf 98530627489893313900199942) (lf 56631493189671)) (node (node (lf 83418980732527781374738436) (lf 125354929586206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719375) (lf 7315628109) (lf 16175194287)) (node (node (lf 7969822190145161576596) (lf 125357211287616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32988905898004) (lf 50583239802948) (lf 16846119099))) (node (node (node (lf 11074183301) (lf 3211583) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 106115691323553) (lf 1843419)) (node (node (lf 96216999387271) (lf 131951059927056) (lf 96216999387271) (lf 96216999387271)) (lf 128104984289447) (lf 1646665) (lf 128108608430249)) (node (node (lf 117110136348821) (lf 16107044899) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715618958) (lf 5302181903) (lf 132507057660081)) (node (node (lf 981886983952621714) (lf 15436636262) (lf 981886983952621714) (lf 981886983952621714)) (lf 279253416822489110) (lf 47834259308566) (lf 139104597410012))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (lf 55528894275589) (lf 1859779) (lf 6510321697)) (node (node (lf 7674638256168252850312) (lf 10201423896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 385069) (lf 8560226109437932765320) (lf 2056427)) (node (node (lf 30238650327047) (lf 12080037940) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 101553901283135817486237712) (lf 2007251)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 8254873627) (lf 123709622395033) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1026919682362613892) (lf 117111478853765) (lf 55531981545509)) (node (node (lf 29138736029715) (lf 125354795368476) (lf 29138736029715) (lf 29138736029715)) (lf 7315267629) (lf 1794253) (lf 139104127590605)) (node (node (lf 18143619768329) (lf 13422362678) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 8855378520966094717072) (lf 16443547861)) (node (node (lf 18144022437905) (lf 125359358771296) (lf 18144022437905) (lf 18144022437905)) (lf 68723570745373) (lf 53332555817045) (lf 3244315)))) (node (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (lf 88521357631633) (lf 12819226783) (lf 139103322218709)) (node (node (lf 9887797121271134789636) (lf 9663963152) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1384489) (lf 127007486189767) (lf 56631426072614)) (node (node (lf 117108257235091) (lf 131951999451166) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 14027432077) (lf 8855513644349823500462)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 1098979476296319140) (lf 121510330785941) (lf 68727731888189))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (lf 8264866511433774596240) (lf 106115624272032) (lf 15101255839)) (node (node (lf 927837191354318991) (lf 10200834072) (lf 927837191354318991) (lf 927837191354318991)) (lf 101716168319113) (lf 44535120437257) (lf 132506789159081)) (node (node (lf 7822230220957683957892) (lf 105564391079976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695688745) (lf 16040714439) (lf 1085498367650955440)) (node (node (lf 51131384569883) (lf 16107044931) (lf 51131384569883) (lf 51131384569883)) (lf 106115288604825) (lf 14430134471) (lf 1024113))) (node (node (node (lf 22541666164743) (lf 3293521) (lf 22541666164743) (lf 22541666164743)) (lf 99517413531813) (lf 55531042054213) (lf 15101272225)) (node (node (lf 5570207763) (lf 86871887822876) (lf 5570207763) (lf 5570207763)) (lf 483375) (lf 647245) (lf 62129722662957)) (node (node (lf 84023517438318590189256710) (lf 109963242962996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 132506252353743) (lf 2023635)) (node (node (lf 34636696870935) (lf 126458065109076) (lf 34636696870935) (lf 34636696870935)) (lf 1126004372998078618) (lf 1008925627905540248) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 3162479) (lf 110510650499207) (lf 110510650499207)) (lf 30239321546759) (lf 125908377182341) (lf 55531914428452)) (node (node (lf 46732801122323) (lf 131951865233436) (lf 46732801122323) (lf 46732801122323)) (lf 4094009357) (lf 1925327) (lf 8855504637150434525356)) (node (node (lf 17593863946248) (lf 15301640246) (lf 17593863946248) (lf 17593863946248)) (lf 92484965266054652776169490) (lf 6107603027) (lf 2023639)) (node (node (lf 53328528793617) (lf 131956428636256) (lf 53328528793617) (lf 53328528793617)) (lf 1564735) (lf 53332555767885) (lf 3244321)))) (node (node (node (node (lf 4630683653) (lf 3277107) (lf 4630683653) (lf 4630683653)) (lf 106113677910169) (lf 4362592305) (lf 139103322218653)) (node (node (lf 112710479126669) (lf 105562780467216) (lf 112710479126669) (lf 112710479126669)) (lf 26940786647049) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 86321931657349) (lf 442403) (lf 86321931657349) (lf 86321931657349)) (lf 4058562945784431820814) (lf 15906611405) (lf 62129722499121)) (node (node (lf 10404368998033204142098) (lf 14227767363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1098979476296204436) (lf 8117540287063797563540) (lf 68726792364093))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (lf 811043) (lf 1597507) (lf 1794263)) (node (node (lf 44533509529617) (lf 105563317338136) (lf 44533509529617) (lf 44533509529617)) (lf 128105521225897) (lf 43985364615176) (lf 1925227)) (node (node (lf 30238650343447) (lf 117659019165736) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672361) (lf 1712209) (lf 1007667)) (node (node (lf 51131384569877) (lf 116561655005256) (lf 51131384569877) (lf 51131384569877)) (lf 1531963) (lf 119311441764553) (lf 925761))) (node (node (node (lf 22541666164741) (lf 3293533) (lf 22541666164741) (lf 22541666164741)) (lf 125906229469349) (lf 55531042021381) (lf 1859683)) (node (node (lf 10134659219) (lf 10469425180) (lf 10134659219) (lf 10134659219)) (lf 1532077) (lf 647235) (lf 110016824881924623630434348)) (node (node (lf 118207768879239) (lf 125356405981236) (lf 118207768879239) (lf 118207768879239)) (lf 132503030800529) (lf 132506252353741) (lf 2056371)) (node (node (lf 279240771163570190) (lf 138552693194836) (lf 279240771163570190) (lf 279240771163570190)) (lf 68723570860085) (lf 6241869851) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (lf 56628540137479) (lf 1630279) (lf 9003074085041039229124)) (node (node (lf 29138736029701) (lf 98966650126366) (lf 29138736029701) (lf 29138736029701)) (lf 15906250925) (lf 1679437) (lf 62129856897103)) (node (node (lf 119307817394327) (lf 16107044918) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 14430150867) (lf 8389615675)) (node (node (lf 53328528777241) (lf 15772450916) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211743) (lf 68725987057693) (lf 3326245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16aa3c1c6c70f05 0x122c2d54a17890a 0xe543a8839e9433 0x4ac50dc25d072b) (w 0x287e2ba85ac943b 0x2886206841105cd 0x1eae3d7874b0f55 0x1ebe1b581030715)) (q (w 0xeaa511c3b30731 0x16c2512c6970e86 0x1d343444a27890a 0x51c0b946838d06) (w 0x28c05880ca8d13 0xc423d40b189fa 0x1e942ce85a10dc6 0x28a62c0876b0f0e))) (q (q (w 0x167a515c7450b59 0xea22cfc5a70e9e 0x28b60a885a786d6 0x28be3b587850f49) (w 0x15d4518c1510b5d 0x4c423785a29467 0x28de07d838a946b 0x5042d84a3987ca)) (q (w 0x25a4371895e9477 0x1b8c4ea4a3d92ce 0x1e9251fc9dd13be 0x89448c4a418ea6) (w 0x64a521c9f91332 0xecc49b4a458442 0x103c1734a47876a 0x1984349440b8816)))) (q (q (q (w 0x255c2e68958881f 0x292e3c287a89493 0x16aa526c1290b41 0x87c4864a4f8aea) (w 0x104c0f14a518466 0x24f42e5894094a7 0x295e3b68a4a94ab 0x29664e185cd13a5)) (q (w 0x29642e785cb137d 0x296e32388fe94b3 0x29764e185c713c1 0x29742e285cf1381) (w 0x297e24e805094bb 0x263a530c7410ced 0x298e49b89870d6a 0x2622532c6e30cfd))) (q (q (w 0x19fa533c9870b9a 0xedc49a4a698d6a 0x29b645e8a6b92d6 0x68a537c49b0d3d) (w 0x16ea2f0c5e1079e 0x87c5294a718936 0x29ce2fd859494a7 0x291c45c83b1117d)) (q (w 0x29de233859c94eb 0x29e64c385cf1319 0x29ee48385cf1219 0x293253ec7850f4d) (w 0x27fc1734a4d8ee6 0x25c253fc25704be 0x235a540c96f0b9a 0x1fa40aa4a83844e))))) (q (q (q (q (w 0x78e10a81e28fd3 0xb9a542c7590731 0x276c5104a8786a2 0xc6418a83a69513) (w 0x2a2e233859e8633 0x1972546c35d0879 0xdac1c64a8f8aca 0x2a4e37187aa9523)) (q (w 0x2a563a8875f0f4d 0x2a5e4ef812912d1 0x291c4a883b71265 0x1db43b589589533) (w 0x259c09489dc9537 0x204c431884e953b 0xe6254fc2db09d2 0x10d2550c11d06f6))) (q (q (w 0x12740084aa386ba 0x2a9e12b8394954b 0x1ea2554c76b0f51 0x104c21d4aab8eda) (w 0x1f5c40a4aad843e 0x4844a8481585b6 0x1ddc2dd4aaf844e 0x1d3c2dd4ab1893a)) (q (w 0x2ad62bf85a09567 0x2abc46e8a5711f1 0x2ade5108434955f 0x1d0c33b4ab984ae) (w 0x2af63c482e69577 0x2afe312876b0b41 0x2b064a783b51269 0x2b0e268851109a5)))) (q (q (q (w 0x1eaa562c2fd05cd 0x2b263138ac78dd2 0x2542565c62514ad 0x2a92566c95d0466) (w 0x8cc4c54aa58896 0x89c4c64acf93c2 0x8544864ad18452 0x1b443d54ad38452)) (q (w 0x2b5e3a2859295ab 0x292a409c81305b5 0x2aaa56cc76b0c2e 0x146c3984adb8c3e) (w 0x179428c84fc95bb 0xb3256fc65d0a6a 0x652570c35104ae 0x42571c2270242))) (q (q (w 0xd741654905920a 0x89c21e4ae58d6e 0x2ba63118a8a95cf 0x652575c0890319) (w 0x11b43424aed823e 0x1e3e3c7876695df 0x22d2578c7450715 0x220c3e64af382a2)) (q (w 0x2bde001880f15eb 0x19fc34283030df1 0x2bee18182cc95f3 0x13a40018af51099) (w 0x2bf61b5838895eb 0xe9a57fc8831099 0x1f5c3ea4b0186d6 0x163c3a086728fab)))))) (q (q (q (q (q (w 0x2c0e12482a08faf 0x2c162fd81090b21 0x2c1e4c78457130d 0x2c2639b82ff0e61) (w 0xb9a585c7310df6 0x86421e4b0d8f1a 0x2c4622b858e961f 0xa589c0fd11b9)) (q (w 0x239a3e6c7cf0f9a 0x16423e7c8ef08ae 0x1bea58ac38d0e8a 0x2c5e39987370a2a) (w 0x1e3a58cc06502ed 0x1ac25d478f8b0a 0x255c22b895e9637 0x25dc22b896e963b))) (q (q (w 0x2c860818a90963f 0xb6a591c35b01a1 0x203c16d4af795ee 0x2c963a183a6901f) (w 0x2c0a426c84d09d1 0x40c1c64b278686 0x2c4e0818b129653 0xeb2595c3690739)) (q (w 0x7fc4704b2d827e 0x1f1c0014b2f8412 0x17ec2c847c78f92 0x51c2d747c991f2) (w 0x2c363678b0c9663 0x2cce11c823d1651 0x5da59ac065114d 0x88c2194b378286)))) (q (q (q (w 0x2cee3c287b49673 0xeaa59ec1411201 0x1d141d54b3f86d6 0x1a125a1c5af1683) (w 0x3fc0bc4b4588ee 0x2d2612482a2968f 0x1fb25a5c09d0199 0x11dc2cf47ed910a)) (q (w 0x2d260358b48969b 0x6525a7c6250b41 0x11442cf4b51811a 0x2d562bf85a296a7) (w 0xe345abc7430ce9 0x1cdc28a873296b3 0x10f41aa8a2096b7 0xbf41cb4b5d886e))) (q (q (w 0x2d7e17f87a70ebe 0xb9a5b0c6050b21 0x29842c94b638e2a 0xbf41ca4b6588ae) (w 0x221c41c4b67887a 0xde413683969073 0x8b421e4b6985be 0x2db63a0869696d7)) (q (w 0x4940ca80270735 0x2dc62ac865c96df 0x1b743d04b738c36 0x10f41ab840a8dbb) (w 0xfbc36e4b75886e 0x2bb60418aec8dbb 0x2dde0c98025031d 0x10dc21e83550815))))) (q (q (q (q (w 0x1ea43af839896f3 0x163c2c985ed01d6 0x2df65b685ae96f7 0x2dfe11a8355019d) (w 0xe525c0c4510ced 0x234a5c1c025004e 0x12c1474b858f6e 0x1b8c3d34b87864e)) (q (w 0x2e2e3d38a129713 0x2e364f584851399 0xe525c7c4850b5d 0xc8c5624b9181d6) (w 0xe7c1bc843d158b 0x12434f439f8732 0x2e56119843a9727 0x25fa5cbc1290b45))) (q (q (w 0x1d6c3da4b998f6e 0xe5a5cdc7750d46 0x1a7a5cec74d0ec6 0x114425f4b9f8eea) (w 0x152e2a584be9743 0x2e8e3a687630735 0x2e963b9857f172d 0x19725d3c3250f69)) (q (w 0x159439b4ba98a2a 0x1f540014bab8d62 0x2eb603484be8fab 0x2ebe4bf8151122d) (w 0x1a525d8c0ad019d 0x127c2694bb38cc2 0x1c0028166976b 0xd0c1a088ae976f)))) (q (q (q (w 0x2eee33086969773 0xc0c3d54bbd890a 0x2f0658687b4977f 0x2f0e45883451429) (w 0x4d600580050269 0x259a5e2c57516c1 0x4245b04bc78f6e 0x2f2e332869a9793)) (q (w 0x13f25e6c0290b45 0x2bfc41d4bcf935e 0x285257fc46309d2 0x26025e8c7bb0f7e) (w 0x10f25e9c91902a2 0x1d6c3434bd586ae 0x1b243d34bd78f4a 0x10dc1cc839f0ebe))) (q (q (w 0x24440a88978873f 0x273c22b8a0297b3 0x59e1bd816697b7 0x2f76015830104d9) (w 0x1c5a256c44b0959 0x112c25547178d96 0x199e22786668957 0x11f2254c44b0951)) (q (w 0x112423c447d8892 0x11ee224847a88f3 0x1be237bc6c90ded 0x1b2437d46f98d92) (w 0x2e962e08ba48df7 0x1b825efc1211445 0x1b0436f46e18d82 0xa0611d82808dbf))))))) (q (q (q (q (q (q (w 0xa0a142c23b0509 0x8f41bb42838476 0x1196220846486ef 0x123a231c44108c5) (w 0x110c249448f8886 0x124622184908927 0x1c12128c23904a1 0x110423047058d86)) (q (w 0x1c1e361870688c3 0x198a381c6c30e05 0x8e412946638d8a 0x95611c825484a7) (w 0x2b82571c3b315c5 0x1dbc5774ae18762 0x2d163b78b4495df 0x2f5a5cbc773172d))) (q (q (w 0x112456f4bd78ed2 0x2f860a3896a95bf 0x28a25bcc22316f1 0x340584a2989f2) (w 0x2dee3b68b7a8163 0xa3e9c7d30005 0x1f4400147cb8f96 0x1f4640582da8007)) (q (w 0xb6a405c80d05b5 0x207c1bb42db9022 0xdde4108376901b 0x13a2408c84909d1) (w 0x213c274481f9096 0x13a642884e89043 0x198a424c8670cc5 0x21a4331484b90d6)))) (q (q (q (w 0x198e4328662909f 0x1e0a428c88b0f05 0x221441647839112 0x20064428800905b) (w 0x1f42432c88510ed 0x221440847d1910a 0x198e44286629023 0x1f2a433c88710dd)) (q (w 0x221c40547cb910e 0x207e443881e9017 0x20123fdc8830ff5 0x220c41d48059106) (w 0x211644188449077 0x20f2424c8831091 0x21f4001483d90fa 0xb6e43e82da8007))) (q (q (w 0x215a41fc863107d 0x218c42f485790c6 0x1f4e43187d290bf 0x1ffa410c8631041) (w 0x20d43f947ff906a 0x202641a88088fe7 0x2072415c8351055 0x26d4008481d906a)) (q (w 0x13ce2798010906b 0x42226c44d0021 0x248c00844498892 0x21a64d9801090c7) (w 0x4221fc43f0021 0x113c008444b8896 0x13b62768010889f 0x4227cc4f90021))))) (q (q (q (q (w 0x26b4008486b9272 0x21de4ce801090df 0x4243ec9a10021 0x26f40084883930a) (w 0x221e4dc8010910b 0x42444c9a50021 0x26bc008488b92da 0x230646080109247)) (q (w 0x4249cc9a90021 0x2284008495592aa 0x4647280109143 0x13f2007c00f09f9) (w 0x3427e40098012 0x13f611f884a801b 0x198a425c23f109d 0x8fc4244663847e))) (q (q (w 0x213e3b68b5e9093 0x2ae2472c4ef1451 0x14058496d8762 0x26161248b588163) (w 0x19e24cec3ff1459 0x2aec1c449a18492 0x11b426a49a58492 0xea24d4c5650d62)) (q (w 0x324d6c3ff02a2 0xe6a4d7c62f0c72 0x134a4d9c25f06f6 0x25824dac5650d6e) (w 0x1cca4dcc957090a 0x1f324dec6ad0e12 0x16b42d8857d090e 0x1b9c1448b0c9453)))) (q (q (q (w 0x1c244de87b50d3a 0xa2635986650eea 0xde455cc02f072d 0x2f740e64abb96d2) (w 0x2bd25afc39516b3 0xea25b4c5790aee 0x3f40bc4b5796ae 0xe54120867697c7)) (q (w 0x16542c780eb0e82 0x147c18186f697cb 0x1e9c3d4839717cf 0xe2a5f4c7530eb2) (w 0xbfc55e4ad795ae 0x2bda55ec7ab0f52 0x9b25f5c27504f6 0xe5c1cc802f0606))) (q (q (w 0x2fb63d587a90ebe 0x2aee1bc8abb0731 0xd2e1aa834b05cd 0x2f74153805301a1) (w 0x1f321aac2970482 0x3640cf4bef8276 0x2fc63ae85ba81b3 0xa925f9c2791765)) (q (w 0x2bda5fac177074a 0x8e41504bf786e2 0x5840744bf98476 0x4640d2837b0b0e) (w 0x6962f784e882c3 0x2fee44e822b11bd 0x1f525fec49b0d45 0x5dc08080f10286)))))) (q (q (q (q (q (w 0x3c40b94bff82f2 0x15c3ea4c018276 0x2ffe6008bff00be 0x300e09d83730751) (w 0x2b52602c5ef0b1d 0x1b4453e4c078bda 0x111c4d586731813 0x104c4804c0b8882)) (q (w 0x303e09f8172981b 0x1122608c7890f51 0xc3f34c13815a 0x28e28e80a28fcf) (w 0x118260ac13f02ed 0x305e33986750496 0x85e44f821711c1 0x146c1ce803308f5))) (q (q (w 0x16842d2875f0b7e 0x189409787a90f56 0x5ca60cc57f0eda 0x1a5a60dc13b01da) (w 0x12642664c1d84f2 0x308628f87a8983f 0x1f4a611c62114ed 0x3c4414c2581da)) (q (w 0xa8a613c009001a 0x8f411c83ab02de 0x115c25f416f8476 0xeaa615c06b1853) (w 0x1fc0684c2d84ee 0x1dc5d84c2f8132 0x30ce2f685909863 0x24aa61ac4130871)))) (q (q (q (w 0x8fe11c823f0cea 0x5da495c14317dd 0x86444a4bef80d6 0x4fc1d44c378456) (w 0x40407887cc9873 0x30f605688849877 0xf0420482db1065 0x126c2078a0a9067)) (q (w 0xfdc21c4c3f88fe 0x1474016847a9883 0x4bc0e685a51887 0x16fc2d04c458ee6) (w 0x261c624c12f188f 0x312e2bf877311c2 0x18aa51ac7731469 0x11042c74c4d8bca))) (q (q (w 0x30c44424c4f888a 0x30c60b08569185e 0x2884628c6eb14f9 0x31561de839498a7) (w 0x15c0bb803d0545 0x246461888b098af 0x7fc0f9820711f2 0x86461a4c3183ca)) (q (w 0x1b7c433881898b3 0x316e1778505068e 0x3176408886d0dbd 0x317e36082ef0a0a) (w 0x242262ec6c118b9 0x102c21c4c619832 0x7845a54c638dd6 0x10e445289db0816))))) (q (q (q (q (w 0x205a0f0cc611832 0x19e25a5c3470fa2 0x20444294c19803e 0x207c2238c1690a7) (w 0x31962a788551072 0x19e43a18299074d 0xbbc36f4c678ce6 0x11843ea884098d3)) (q (w 0x3022635c441003e 0x1b1460b4c6d8eda 0x20e44338c6918ca 0xeaa632c54f10aa) (w 0x5e2637c177053a 0x17c33c8c71803e 0x4ec0a187cb0496 0x8fc60b874318de))) (q (q (w 0x139441c886718d2 0x13962a78c6510aa 0x20e622184411635 0x19d2433c2411655) (w 0x1d0c34b4c658d8a 0x31d661a890098e7 0x31de186830b0759 0xa8a63cc30d074d)) (q (w 0x1f5a63dc23b0472 0x30d263ec6db08ba 0x1f9c0884c7f8446 0x1f9e32389028223) (w 0x2eca640c03f0d2d 0x31ba641c3110616 0x20641b887cb0286 0xe72642c3471696)))) (q (q (q (w 0x4040bc4c878eda 0x198433a4c8980be 0x165422e8b689917 0x31c2646cc4f0b22) (w 0x3543ea4c7180be 0xa7c125817902ee 0x320601e8c80991f 0x111c4dd8c6d0ce5)) (q (w 0x191c4804c918882 0x246463088d69927 0x2d02630c4390826 0xa760ba8591053a) (w 0xbbc175840916ad 0x20c440d834705a2 0x30ec14e4b4198ee 0x2cbc565898896af))) (q (q (w 0x7fc0f28c611332 0x102441688169877 0xeac1758371068e 0x5c413b83ad0546) (w 0x31dc5a0829d16ae 0x31e41a34171989e 0x31a433a82eb0532 0x11743e6881b10e2)) (q (w 0x16543a2874108be 0x5ac0a1813b0b22 0x5bc61d8c4f02e2 0x19d20b7c331040e) (w 0x31dc14f874318b6 0x19d20b8c17718de 0xa7c3a0850118d2 0xa760bc85910b2a)))))))) (q (q (q (q (q (q (q (w 0x244451087091675 0x246440bc917122a 0xbac64587770c8e 0x1f9c62d834705d2) (w 0x2d063238918905b 0xda4120839d0eda 0xc3418583a70546 0xa74075816d105a)) (q (w 0x2ffc3e588751032 0x4ec0a18c89189e 0x1404230429d82e2 0x19e42828c689033) (w 0x1f5443888411032 0x1364272482d8f9a 0x17c14f882d09be 0x2cac1d3482d80d6))) (q (q (w 0x1f3440d8347061a 0x90417582990496 0x1ddc32388169657 0x31c43628c8505d2) (w 0x9e462d86790cea 0x1db459582a30616 0x4ec0a187e71682 0x3ac3e087b902e2)) (q (w 0x20e4272481782f2 0x20b440b84df09b2 0x5c409d8143053a 0xa763e087b902de) (w 0xa7416a8c5b047d 0x1cda11fc7b90f82 0x2444355829d8e12 0x2fcc3238907122e)))) (q (q (q (w 0x313c5ff88810e0a 0x19ca16acc7b0662 0xf242f144d98cc2 0x1f34274880f09bf) (w 0x323c39d87410d8a 0x19e463386730496 0x31ac5a08c9118da 0x31ec0a1813b05aa)) (q (w 0x150c2a3817702f2 0x19419e83350a92 0x5bc328853f047e 0x5be3dc87c11926) (w 0x266211fc24b1831 0x1db460542d5990e 0x1db453e44e59376 0x138426d854e902f))) (q (q (w 0x34007888a905b 0x179428f86450012 0x25f43b68a4b14fa 0x1940b84b2b9302) (w 0x4fc0bb865102e3 0x1ee40b781f31656 0x19e20b7c7bd0f82 0x311a5abc5090a1e)) (q (w 0x318c3d54c0b8afe 0xe743af87a89833 0x2b543394c3b8eda 0x31a440a8874988f) (w 0x295c5084c5b8d82 0x318e2c68c6a98c3 0x2622633c64f02dd 0x295c4cc4c4b9896))))) (q (q (q (q (w 0x31c6287867298db 0x3ac642cc3b1681 0x2cac0bb8179027e 0x323e2f68241053e) (w 0x302a648c77313bd 0x273c4ef8c938ee6 0x1ac6318676992b 0x5dc0b9874306e6)) (q (w 0x315e5ab8c5718de 0x4fc2f68a571681 0x319c6478b2b18ae 0x295c4984c5782de) (w 0x5bc2f68c5718cf 0x315e24d869a82df 0x1692637c7090d56 0x1ac25e4c8f8afe))) (q (q (w 0x31963608c64992f 0x31263b9857f1891 0x20e44cf88e31336 0x266e06a81109073) (w 0x19e264cc0330891 0x312446b4c9b8f3e 0x25ba624c9071212 0x12fa649c9711926)) (q (w 0x1ee40b74c9d8a92 0x327e375826c82df 0xa8a59bc057166d 0x344374ca1803a) (w 0x18fc651c009001e 0x1bac5108b3b0a72 0x1db43bb8a7d0dd2 0x32964ff87b91406)))) (q (q (q (w 0x5bc50087c1131e 0x1144647416f8f7a 0x92c02f82a6994f 0x15a435584ce9953) (w 0x273c4588a0b187e 0xf44cd4c3f942a 0x2fe4152817702f2 0x25c40978c92807b)) (q (w 0x1db46484c9391be 0x32ae09888849923 0x3ac0b94cad93be 0x32c63dc8b2a995f) (w 0x16fc451822b1889 0x1a82659c57f0b42 0x11f265ac7770e12 0x73461784cf0a3a))) (q (q (w 0x15a41b086ab0936 0x26fc45289d70456 0xeac13c8cb313ba 0x5cc075811106e6) (w 0x21f265bcb3706fe 0x32ca65cc161015a 0xd840f04cb3825e 0x26fc45289df0ad2)) (q (w 0x312410c8cb313ba 0x7866488cb7027e 0x1e1c08e80b10891 0x308c2d0859d0dd6) (w 0x15fc3d587a9146a 0x23e42df856906c2 0x23dc473889311d2 0x19462581e111ea)))))) (q (q (q (q (q (w 0x20e401e805300d6 0x32446548bf906fe 0x4fc3208902807b 0x4742248173001a) (w 0x308c2d0859d01d6 0x15fc4ca85bf146a 0x12fc0758ca683c3 0x261c035854102f2)) (q (w 0x1f34426852703c2 0x26644c189931312 0x32520f0cc91166e 0x325664888399496) (w 0x2ec2653ca4b139d 0x24642b483610446 0x292c50a88b1195a 0x325408e8c91194e))) (q (q (w 0x32540758173027e 0x111c62389ba9763 0x292c4ef4cad8882 0x2ec265dcc91196f) (w 0x32ec029806b00ca 0x150424941e183c2 0x114425f84bb1763 0x3ac13c8c8f192a)) (q (w 0x32ec0f08179054a 0x306c65687cb1086 0x324401e85f10bfa 0x2cdc5fc8ca90f72) (w 0x17b40b787bd1962 0x17b4636403d8f82 0xb9a2f8c5f903c3 0x1bac06784390656)))) (q (q (q (w 0x1eac2b483610f12 0x25bc44e8bfb1556 0x1944be897f1302 0x2602195c05300d6) (w 0x9041534bfb9876 0xcac0bc80eb17f6 0x5bc3de85f10bda 0xf42fd85f90f82)) (q (w 0xb9c05788848be3 0x2be509837906f6 0x221409f80ad1231 0xe74075811902e6) (w 0x33c068809d015e 0x15a41b08c2f06aa 0x285447c88b10456 0xb9a057c06500a6))) (q (q (w 0x292c0574119869a 0x323e0358355994e 0x68261ec1611879 0x4fc0ed81df0792) (w 0x33c0528c3d1232 0x8ac2b48361185e 0x285447c89cf1162 0x1ac0328c8f0eda)) (q (w 0x300400187f100a6 0x29659b8c8917f2 0x1cec36283d1101d 0x67c1fa86df0ce6) (w 0x163412282730746 0x5e415382a5027e 0x21c40528bf502ee 0xc3e687f1104e))))) (q (q (q (q (w 0x30045fc81e1195a 0x17bc2f88b371912 0xf42fc85f70bf6 0x5bc3de837f0f82) (w 0x32e4067403d8bda 0x26fc2b48361185e 0x32cc4ee88a5014b 0x33c08e8c12833f)) (q (w 0x15fc51a85a10b3a 0x23a42df856906c2 0x67c47b88e71126 0x229405288e8833f) (w 0x2960cf877313ba 0x67e029806b1892 0x26fc03b807f10f9 0x76e6598161114a))) (q (q (w 0x15fc2d0811d0021 0x23a42df807f00ee 0x1fe0ed88e71126 0x26fc4eb86ab14dd) (w 0x1d243a6877313ba 0x294649827900fe 0x315203fc2711892 0xc8455e40a596b2)) (q (w 0x1dc2b48a5f019e 0x4ac44180ad02c6 0x261c0b0876d014a 0x2654481889f1332) (w 0x7940b48b2f132e 0x29610381f30412 0x228c48383611831 0x4ae4e789cd1396)))) (q (q (q (w 0x285445883611861 0x193c01e4161840e 0x58e3e08988807b 0x309a0edc0950385) (w 0x1ee464841df932a 0x292c558888483c3 0x4e42bf8ca70b7e 0x47409880eb02e6)) (q (w 0x32da2f8c7b91072 0x32122f8c5f10f72 0x2cac153813f0482 0x1fc60bc817701d6) (w 0x5bc2f8806b0f72 0x14143eb41e183c2 0x292c4cc45f18a02 0x266241cc7c10f72))) (q (q (w 0x1db4558c7c10f72 0xd5419548399072 0x1a4c5258c3e8657 0x1d04295852908a2) (w 0x3f42c88c8d0b2a 0x3184633832b0ca2 0x19402b80531912 0x274510432b8fe2)) (q (w 0x23e411580d10872 0x4fc59543559426 0x15a41b083548fe3 0x14c03280fd1162) (w 0x1fc41aac17702e6 0x1db44e78a151682 0x5bc3de87b90656 0xcae41c81e1007a))))))) (q (q (q (q (q (q (w 0x12ec42382791761 0x2cdc5ff82a51856 0x1ee461d8bfb1376 0xa9c07582410472) (w 0xcac035845702f2 0xa920f0c16f03c2 0x1fe625819f00fe 0x277c47c857f1889)) (q (w 0x12bc3dc8c911496 0x7940b787bd00fe 0x81c0f9820903fe 0x1ee4052407f83c2) (w 0x10457a40a5852e 0x15dc2bc85f10a82 0xa942c78c2b0976 0x92c0cfc45700d6))) (q (q (w 0x264c052806b054e 0x29610489831242 0x1ee40958a5702c1 0x29410381f303ca) (w 0x313c360819e814b 0x92c095c4570fae 0x29403582a70472 0x5bc3de81e100fe)) (q (w 0x1b14339407f807a 0x4fc1d540a58d82 0x67e3e087e682c3 0x235a0f0c0af139d) (w 0x78432389090c4a 0x68a0f0cb2b1922 0xe9c0b681c10792 0x305c0e0c7430756)))) (q (q (q (w 0xa8412280950dbe 0x138426b806500be 0xa6c60486788657 0x1f746488b410656) (w 0x20643e687ef10da 0x15c60d87c7106e 0x702195c05f17f2 0x141c33c86730536)) (q (w 0xcac2a7882d0a0a 0x215441b87ef1032 0x306c3e587c70f9a 0x2fe4272865103c2) (w 0x17c02b80651656 0x2400689048383 0x1b2428f86470c8a 0xe743af837b0f4e))) (q (q (w 0x3ac12085e51682 0x67c0e08179054e 0x77a0cfc7b91922 0x2624310860f0c8a) (w 0x5820e0c7c11562 0x18aa0f0c2a110ce 0x6c4195c5a30a32 0x273c057857f0b7e)) (q (w 0x32d2057cc9113be 0x221c491844b0d56 0x24006800f10ee 0x29f432286c90a3e) (w 0x78413882790bca 0x3ac2f280af0793 0x2cac09f817702e6 0x3244326819f0382))))) (q (q (q (q (w 0x1c2435140af8f72 0x16cc32389171222 0x124c58d84510b46 0x179432886290a82) (w 0x1d8c3b287a70a3e 0x2d041ce87590ebe 0x9e43e581b11086 0x3ac4cd824104e2)) (q (w 0xa9c1528c0309ca 0x5dc0bc8bf91952 0x19345958bf5166e 0x67e0358c9106fe) (w 0x1ac0cf87f102ed 0x5bc3de87b9015e 0x3142057c07f007a 0x147c53e419f8eda))) (q (q (w 0x179432281df0383 0x1fc3e08ab10eda 0x3400789048927 0x191c364851f0012) (w 0x1db453e85e50c8a 0xd5450a44e59682 0x1db41e44355939e 0x4fc0b980eb06aa)) (q (w 0x32245fc812b09ca 0x2bc24987b91656 0x1fc01e816f0f7a 0x1fc3dc84e4807b) (w 0x263a01ec03d03e6 0x21ba03fc03d0f82 0x329403f40af8012 0xf63de803d1402)))) (q (q (q (w 0x1fe199833b1025 0x4ae01e87c11315 0x17b452b87b913d9 0x24006888882df) (w 0x5da1aac9e9001e 0x1924485813f02e2 0x25cc2f2865106aa 0x29f428f816f0836)) (q (w 0x5be4f68a570eda 0x4fc0b980eb03c1 0x1dd44f2897304f2 0x1924386890b0f6a) (w 0x147c0b785e506aa 0x1e140cf8a7d1442 0x1ee44f6876d14ae 0x4ac4f189e913d6))) (q (q (w 0x3162095c03d0f7a 0x262c48588a706c2 0x8240f9820711d6 0xf44f5812b03fe) (w 0x1dcc550403d8f7a 0x5be0d985e28257 0x1e820b8c5770b1d 0xbac17686750e76)) (q (w 0x28845e041e185de 0x12ea104c357069a 0x198433b43c988b6 0x139613c82a28927) (w 0x19845f9852d0d2d 0x1c245ad450584f2 0x1c2410485078d56 0x1b0600580b88be3)))))) (q (q (q (q (q (w 0x16842d1851908f5 0x20b6003811d0fe3 0x21da41cc7890f4d 0x266e004800d001e) (w 0xb9c550c6eb0f4d 0x2d660068c989657 0x168c28c800908f5 0x15dc602447b8b42)) (q (w 0x27fc00680ae9763 0x4661ab8118815f 0x10d25e0c19f1441 0xd8421e4bf58232) (w 0x3c006888697f7 0x14043394bff941e 0x301608e844a9803 0x2b0e561847d09a1))) (q (q (w 0x1a7c34d8329051d 0x199e36686668653 0x304e26980290995 0xe6260bc11d0b45) (w 0x1c345854ab99572 0x306e04f81cc9833 0x28ba613c70f0f69 0x1ed2617c6e90c42)) (q (w 0xe72618c70f082e 0x4fc4854c3d86f6 0x2fd655d8bf4987f 0x1e9c55c8c9f072d) (w 0x3272622c7530eb2 0x1b6c3394c4980ce 0x14c16346db88aa 0xff413e83a69897)))) (q (q (q (w 0x315613f83aa98a3 0x204c40787d31256 0x14ac294869298c3 0x319e43c87048a57) (w 0x31ba128c2f504a1 0x4042ca4c6f8eee 0x1fac0aa4c8588be 0x14d425641558006)) (q (w 0x20c0928194991f 0x2d9e5b38a209927 0x25321cfc76d073d 0x1b8c3d24c958f76) (w 0x1dd43848208993b 0x329622b84ba993f 0x11c5c94ca7890a 0x32b637287389727))) (q (q (w 0x2532658c00910d5 0x1c9c53e4cb38f72 0x113265acb3b086a 0x14d42554cb780f6) (w 0x1bfc24186929973 0x3c0068cb08dff 0x2f5451084369963 0x32f60a88a1e9977)) (q (w 0x9b25f4cc4517d1 0x65233ec0330cfa 0x118a022c18f008a 0x1692622c7c7106e) (w 0x89c21b4cbf8b02 0x330e3b983989983 0x16ea5b6cb6d142d 0x14e438b4cc58afe))))) (q (q (q (q (w 0x32d65e08cb4998f 0x3172664c6251495 0x5143ea4ccb85ea 0x21342748a29027a) (w 0x333e3db894c999b 0x33462e4846d0b39 0x1eaa669c5bd1569 0x159439c4cd58c2e)) (q (w 0x336622b859499af 0xea4601827d17ed 0x8f41d34bf7875a 0xec45464cdb8476) (w 0x10dc1e98ac4951b 0x7bc60a4cdd887a 0x19943b34cdf80ca 0x167401885a099c3))) (q (q (w 0x2f8e0ff8be299c7 0xe541cc837b1931 0x339e07d817299cb 0x2932674cce50b49) (w 0x11bc2cf4ceb8b96 0x125c34d4ced825a 0x33c63ba871319df 0x16aa679c77918ad)) (q (w 0x18d44d184450886 0x33de154869c99eb 0x33e60078009087d 0xe2a66eccdd0729) (w 0x1dc44d94cfb8212 0x33f62d589a29367 0x26ea67fc2490925 0x29f2680c9a70f72)))) (q (q (q (w 0x87c0d54d038dc6 0xc0c1344d05844e 0x34261ae8ae69a0f 0x642685c35d1559) (w 0x1de45384d0d811a 0x343e3b487a894e3 0x34463de8d03136d 0x5ca689c46d0b45)) (q (w 0x1dac6644d1581fa 0x34661f6838a9a2f 0x29f2688c7691a21 0xfdc1d44d1b8ed2) (w 0x346e3788d1a9a3b 0x63268fc78515b5 0x8e08f81cd0046 0x63a690c5350b75))) (q (q (w 0x8745754d238466 0x34961b58c3895d7 0x87610e80870315 0x349e2d085190b45) (w 0x16ea195c32b0b41 0xf941c54d298096 0x344e3b78d129a57 0x15fc2df876b1845)) (q (w 0x1dac0918b4e9847 0x34b62058432969f 0x135265ac76d1969 0x1da464e4d2f8aaa) (w 0x2ea65d487aa993b 0x3462698c36b0715 0xecc09b4d1986d6 0x1ce209bc193031a))))))))) (q (q (q (q (q (q (q (q (w 0x1940bc4d3386ba 0x4a4236859e9a6b 0xdec2c380e89a6f 0x1682074c15b022a) (w 0x3467c4d398b06 0x20e6371883899f3 0x63267cc9b119f1 0x160c6894d3b81d6)) (q (w 0x146c28c87a49a7b 0xecc119839e9a7f 0x2e263b48b889a83 0x14542ce875d0f49) (w 0x1a826a1c76b0a22 0x2e226a2c7790936 0x27c0684d478f0a 0x2cec3bb8cfc9a93))) (q (q (w 0x1bac67c8a210e1a 0x292c53e86210c1e 0x1dac22289b10886 0x33f62aa873699f3) (w 0x132a6a5c36b146d 0x12542aa86b108da 0x353e14b86ba9a9b 0x354603d85330999)) (q (w 0x1cd26a9cd271899 0x33e44dd4d558a66 0x1ef43dc8983136e 0x33e667a89a70f82) (w 0x17b467c858f133d 0x72267cc441088a 0x34da6abc2270242 0x33d46804d378b9a)))) (q (q (q (w 0x111c22086729a03 0x1eaa6adc6d11ab3 0x33e66ad8d0119f2 0x2ad609485c11569) (w 0x269a4d5ccf91355 0x26ac6808cf51a22 0x33d613882a49357 0x19fa67cc7610cfd)) (q (w 0x1d3c3b086851a0e 0x341e2b284d49a03 0x64a688c1171a79 0xc5c3824d3d80f6) (w 0x185c3b5859c9ab7 0x4a43b9839a9abb 0x97c08a839a9abf 0x2340c9439b8ee2))) (q (q (w 0x1b9c1a98cd69ac3 0x359618082689ac7 0x132c609851b08f9 0x13ac2ab8c189acf) (w 0x35a651583aa9833 0x34004800f10f9 0x35457b4d6b93b6 0xe9c62883ab07f2)) (q (w 0x35be1bc83969adb 0xd245434d7184be 0x14dc02484ac950f 0x11f26b9c4cb09aa) (w 0x1a6a2cdc0310b36 0x1dd43504d758eea 0xa026bbc7090d43 0x35e63498697062e))))) (q (q (q (q (w 0x7e610581f91129 0x1f52105c2251869 0x23026bdc0f70216 0x2344004800d001e) (w 0x154c2ac800c9afb 0x360651583a89aff 0x18944ee4d83828e 0x361607d810311ee)) (q (w 0x2ffe507800917fd 0x6526c3c1e719cd 0x5526c4c08d0b9a 0xe3c1b5836f0042) (w 0x1a1a0aac58d0716 0x185453b46f38de6 0x362e3b0874d14ef 0x1fec0a98c2d04a5))) (q (q (w 0x3636409880f0fa6 0x54c1d580410b5d 0x364629484909b1f 0x2e3a6c9c8210f05) (w 0x11fc2d84d958aea 0x366622b86769b2f 0x24ba6cdc7c11241 0x4944314d9d8f7a)) (q (w 0x173451a4d9f822a 0x15ac11880ce9b43 0x3c00488629b47 0x186c3058639135e) (w 0x1eec494893114ae 0x24a26d2c92d0f82 0x36a63dc8da78c6a 0x2fe26d5c6e914f9)))) (q (q (q (w 0x1de41944dad8686 0x54452288fa9b5f 0x8ec1d54db18272 0x14c63d4db3847a) (w 0x249c48d8db31b62 0x63a6dac91f0c6a 0x23ec03c82211b3e 0x247c09c81511b62)) (q (w 0x367c6d9891e9b3f 0x367e31a89271b6a 0x36c630d86f70f4d 0x24006800f10c5) (w 0x14ec29085e510c7 0x15ac6d180d10cba 0xcc41a088970462 0x31ec5fc892f00a6))) (q (q (w 0x246c490892d1b5a 0x225e6cf83b50766 0x36cc0a8863d11f5 0x225c2e28927123e) (w 0xeac0a38926912f 0x22dc11e823b0c6a 0x10da44bc91f112e 0x340c4974c7b843e)) (q (w 0x24a43b6803d0f7a 0x366a6cfc8b7112e 0x24a46cf891b0762 0x16fc6894d9f912e) (w 0x191c47d4da38afe 0x36b611e823b02c2 0x22dc6cf81470755 0x367e11e823b123e)))))) (q (q (q (q (q (w 0x36d638487751675 0x24a46cf83b31b35 0xd745fa4d9f912e 0x1db449684351712) (w 0x1e144968bc11b3e 0x367444b89291b36 0x36ca44bc8971252 0x199462b4bf5828e)) (q (w 0x8761da821c98af 0x366e44b87b71261 0x36225facbf5123d 0x2c5a6c4c2330252) (w 0x87c6964b178e12 0xec43b88d709a5b 0x36761fb8cda9ae3 0x247c5fa8dad124d))) (q (q (w 0x24a41198cba97eb 0x24b46cd892f0f72 0x22dc1d988971262 0x225e6d2892117ea) (w 0x2fd63b7846d0b49 0x172430c822d0cb9 0x1c3467e4d9b8aca 0x367e28a867e99fb)) (q (w 0x23ec3dc863d1251 0x8f411d83ab02a2 0x2ccc48e4929923e 0x367448f4b33912e) (w 0x248446c82270872 0xe3419884230212 0x8f411c8bf90712 0x2ccc45b8897123a)))) (q (q (q (w 0x247c20e8b009b3b 0x247411d83b71242 0x33044904da5912e 0x247a20ec3f7083a) (w 0x23646d2841d19b6 0x8f41c4838d0212 0x107644b891d0472 0x246a547c5cf151d)) (q (w 0x2ccc45b8d9d083a 0x148c18286f6883b 0x2d462e78b509667 0x63c0c5808d0ba1) (w 0x147464e847c9983 0x163c2f681cd005a 0x236228ec58908a2 0x16926cec7a90c4a))) (q (q (w 0x3ac5a94da58eba 0x36b610f843896a7 0x107c4904db387ee 0x31ea6d9c3311b66) (w 0x332446c4c7b876e 0xe2463d892107ca 0x8e46d98bf91236 0x24c420e89250ed6)) (q (w 0xfdc44b891d1252 0xeac0a888fb19b6 0x63211dc23d0476 0x8ec45b48fb811a) (w 0x14cc32e423b923e 0x197248dc233116f 0x367248fc5650b92 0x8ec3c2838d01f6))))) (q (q (q (q (w 0x24943b58239047a 0x24744948931083a 0x24b4431423b912e 0x249c3de8da6883b) (w 0x36d2431c92f0476 0x3ac548492987ee 0x18fc6d5841c925f 0x8ec4938b3b0e1a)) (q (w 0x1f04490877718a6 0x248611d8927125a 0x2b9a23cc03308f1 0x171c538492d8662) (w 0x2ea630d8ba897f3 0x8e411e81090719 0x1dac4928897123a 0x107456488d91242))) (q (q (w 0x8ec493863f0c8a 0x249c6d3893110c6 0x1dbc62142398476 0x8f62d081cd0b3e) (w 0x8ec4938da90471 0x8ee223884a8473 0x13f220ec4471091 0x111c33144fd888e)) (q (w 0x166e28c859a888f 0x2ad2331c5cd1a21 0x17246c548498ee6 0x218e2e489a89097) (w 0x334244bc36118fd 0x144c6a148d98ede 0x20e63b48838923b 0xe6a490c5bf1a99)))) (q (q (q (w 0x183c472439b876a 0x20b63b9882c91cb 0x3062492c71f18bd 0x1dd42f8492789ee) (w 0x24c63a48be88be3 0x33a24d4c76d17d9 0x1db45954ab58ee6 0xe6e1bd839a9657)) (q (w 0x17c2416c5831059 0x180463e45f189e2 0x13440188ac297d3 0x35ec0d2858e8063) (w 0x15142a0805b16d2 0x8e408584b90976 0x17bc2fb84e8834b 0x8e407c8c248a83))) (q (q (w 0x15160078b5881f3 0x2d665888c071341 0x2fb63d58b330399 0xf0406a8c8115ed) (w 0xa841c68389061a 0x9e41b58b010756 0xbb41c44af78472 0x9e41b58af70542)) (q (w 0x2bdc00a838c95ef 0xa8c57bc9ab06d6 0x3066124866104f2 0x2bda612cbf30d86) (w 0x9e41518bf30d86 0x13f43a34af78cc2 0x314e127838c9887 0x317e13d80570545))))))) (q (q (q (q (q (q (w 0x6ba622c2391889 0x72c0e680070436 0x2aaa0e5cbdd04da 0x1eaa10dc7870c26) (w 0x159c32e4c7d8a36 0x164c6bd854098ff 0x16ba664c2391622 0x3346242857d027a)) (q (w 0x336e1e083c3074d 0xc441868b250d29 0x1a4e2428692964b 0x25d44f88bf31281) (w 0x1a4e330869299d3 0x328a688c14702e9 0x1bac3d54ca393fe 0x27bc30f8bec9a87))) (q (q (w 0x1edc3de8ad11406 0xa026a6c7190f7e 0x3546354d8b8072 0x367611c817902ee) (w 0x2bd26d3c13d0b59 0x287c2d5813d0916 0x1b543394af58472 0x301222ac74108aa)) (q (w 0x13042d04c058262 0x163a6d4cc050b4a 0x31146d9c4e90be6 0xeaa6dbc2390faa) (w 0x1c1a6dcc14d06e6 0x1f940864dbb862e 0x952086c2390f8e 0xcf42a84dbd85d6)))) (q (q (q (w 0x4540c74dbf867e 0x51c6b44dc182b6 0x37160948cc29b87 0x371e2e582330329) (w 0x28526e4c7b91425 0x1ef45074dcb8f7a 0x372a6e7c35d1b9b 0x284c65d4dcb8f72)) (q (w 0xb8c1a48ab69ba3 0xecc094839504ae 0x374c6e682e69ba7 0x95c3b9839906f2) (w 0x374e1d98129072a 0x2e2e36487b91715 0x4a41d983990ebe 0x374c1ae8ab70ee6))) (q (q (w 0xecc094839504ae 0x10d44fa8a20956f 0xe541bc8257150e 0xecc09487730732) (w 0x27da55bcab713ea 0x4a41ca4dd38f6e 0x80c46b4dd58766 0x7dc4494dd7912a)) (q (w 0x2d8a6ebcdd703da 0x2d8e3ba86a30d96 0x15362a685491399 0x34004800f1141) (w 0x16f46ae4dd9915a 0x376e31783549abb 0x278452e823316e6 0x40c4c24ddd9382))))) (q (q (q (q (w 0x4744d9882c9bbf 0x26ce0a085ac905b 0x16926f0c8470921 0x5da6f1c74d0ec2) (w 0x2faa6f2c14103e2 0x8e43e34beb8472 0xe11c80028f8f 0x2da23e5c2390f95)) (q (w 0x8e43ea4b698472 0x1f3611c87cc8fab 0x204a3e9c2390fa5 0x8e440a48138472) (w 0x203e11c880e902b 0x202a3e8c2390fa1 0x8e416d480b8472 0x28a611c8a2885b7))) (q (q (w 0x2a7a646c2391919 0x8e403f4a9f8472 0x2d2e11c8b4a80ff 0x442631c23918c5) (w 0x8e463541118472 0x316e11c8c5a98d7 0x24aa419c2391065 0x8e4630492b8472)) (q (w 0x2fde11c8bf698c3 0x35b2666c2391999 0x8e40aa4d6d8472 0x35ee11c8d7a82ab) (w 0x192a11cc2391b19 0x201c1414d8d8bca 0x1a9c62b4de78fa6 0x37a63e9881298af)))) (q (q (q (w 0x24fa054c0a903b9 0xb0a6f5c9e30492 0x15244584ded84e2 0x142c36f4def939e) (w 0x9243308cff0cea 0x1f663e387d89be3 0x1f4c3fe406f80de 0x2014140425384a6)) (q (w 0x17746c94df3901e 0x24e26c9c747191a 0x27d40078009001a 0x1ba42ad87309beb) (w 0x37e63ea84e89bef 0x106c45c8a751545 0x206640c86509bf7 0x323432a88371192))) (q (q (w 0x1a5c5de848d0f8e 0x231c0758db90a0a 0x26ac3ac8777073a 0x19842f6876d119e) (w 0x35f26fec27903ca 0x147c59d85e50a72 0x2f043b68a7d14ae 0x16642654dff91a2)) (q (w 0x3234396872f118a 0x11fc24688c30872 0x141434b8bbd1bfa 0xe74075859b0ce6) (w 0x9e464582410496 0x1d643bb88bd118e 0x37ec46686611bfe 0x233c4688bc11b6a)))))) (q (q (q (q (q (w 0x29f43688a570bda 0x234a2cdc8cb0eda 0x2e242cd4dfb8f7a 0x8ac21c459b8f0a) (w 0xeac3a186949bfb 0x2322700c2791bff 0x17946be86390f7a 0x1db453e8a570a3e)) (q (w 0x16422cdc59b11a6 0x28b445a4e0381d6 0x38161fb8413117a 0xe3263ec51918f9) (w 0x3ec4744e078492 0x732705c1031c13 0xecc6494e0d860a 0x121c6bd84fc9c1f))) (q (q (w 0x1f2c3f44e11890a 0x1ea430f89f68fd3 0x3540864e138f82 0x33ee1f28cfa821b) (w 0x38563df87b71331 0x3d470bc4531bf1 0x15d45e2858f020e 0xea270cc4870902)) (q (w 0x38761b58e1b828e 0x23d470fc1090b29 0x1eac2f68e218c3e 0x283a711c4570d92) (w 0x389e1b08e258f6e 0xcc41538069115a 0x388c5098e298492 0x1edc7108a129c57)))) (q (q (q (w 0x15bc507865d0bda 0x38ac4a4835b06ba 0x13dc27884af08ae 0x15d42c8456f885e) (w 0x1b2c3578cf313d2 0x92458a4e218d9a 0x38b671089491c57 0x22407280a1038d)) (q (w 0x1140ca818f106a 0x42446888f515da 0x13c417080eb0206 0xdac13883ae81cb) (w 0x25f434e89e902a2 0x104c3d88635122a 0x159c2b283670d5e 0xb8471685ed0cba))) (q (q (w 0xfdc36682e30d96 0x10bc2b789cb01ca 0x30cc32e456f8856 0x10ac21780e50ace) (w 0x1b2c2b2873095db 0x1d2434e4c338d92 0x1144341867f0552 0x2bb461983670b26)) (q (w 0x39467989e90aea 0xb8c36582e10d4e 0x10bc21586cd0d92 0x1e9a154c56f13fe) (w 0xd9e36486cf0ed2 0x1b343658cf50d39 0x19fc23c868095db 0x1a4576874908f3))))) (q (q (q (q (w 0x3894352835d1292 0x13dc27883311bb2 0x162436686c909f6 0xd9c50982a91396) (w 0x11e2154c56f13fe 0x11e636686c909e2 0xaa267ac2710d45 0x27fc1b38a131c4e)) (q (w 0x30a465142a98ade 0x152403487310d4a 0x37341b08dd90ada 0x37d436486cb1292) (w 0x272c27d84f109ee 0x13c427b8df51b9e 0xd9c6e4456f89f6 0x1eac5094c2993fe))) (q (q (w 0x372636485ed0bf2 0x3946e48e2d1851 0x13c41548df50ade 0x10bc21584fb09ee) (w 0x1b3c3b587a68553 0x1ee46fa4c298d92 0x13ec27b84f11b93 0x276c6148a131b9b)) (q (w 0x28b44f442a98552 0x104c48a897d0c6a 0x27fa154c3f70552 0xa8412082490d06) (w 0x1a7434d82710982 0x1dd436686c90d96 0x3ac0c588d08983 0x1a8c7168103170e)))) (q (q (q (w 0x1dac2f6874913b6 0x1edc50987ab0f4e 0x130c2648ca3141e 0x252426086a70d56) (w 0x13dc27886cb0d9e 0x130636686c909f6 0x62c1b58139075d 0x9c415688d112fa)) (q (w 0x388434e810301d6 0x1dac2f6874913b6 0x1b2436787ab0f4e 0xebe36586cd0d5e) (w 0xebc261c7b71425 0xcc4260835d141e 0xaa4217842b07ee 0x13061ae8e24875f))) (q (q (w 0x1dac4ed86530add 0x130450987ab0f4e 0xebc15486c90d9e 0x328c711856e970f) (w 0x1e9c3b5836713b6 0x13ec27b84f10d9e 0x15be1d789cb0d92 0x11e4034874915d9)) (q (w 0xcc41b086a51bb2 0x272c27d84f709e2 0x162471489ff1c4a 0x2e1c4a483af1396) (w 0x1a721d7c56f1426 0x38744be44798d4a 0x16f42e589e91afa 0x372427d84f709e2)))))))) (q (q (q (q (q (q (q (w 0x15bc50983af13b6 0x13ec27b84f10552 0x173446842a987ee 0xebe03480651396) (w 0xe5c1b48e1b12f9 0x35f415382410adf 0x37342de85cb13d2 0xd746ec8949075e)) (q (w 0x13dc278833106c2 0x1dcc21583f709f6 0x30a450982a912ca 0xebe6148a131c4a) (w 0x3394576c765172d 0x1dcc09480450732 0x1b2c15a8cf6970f 0x13c34d4cf78d9a))) (q (q (w 0x33dc33e8dcf8d3a 0x1d941bd85a31932 0xb841ca83990eb2 0x19f63b986cd0d96) (w 0x326636686cb1b9d 0x38861fb8271074d 0x15be253856f13d1 0xe442b78e210d45)) (q (w 0x1b34365875906d2 0x1a94712456f87ee 0xb8467b8c9904da 0x1dcc2b783970eea) (w 0x2e1c6be8c291426 0x13c427b84fb085e 0x19f408e8131106a 0xaa44b2842b075e)))) (q (q (q (w 0x1aac712413192fa 0x164c22b89cb075f 0x1db40758ca31426 0x9041cb83950ee2) (w 0x25241d382a10e8a 0x13c41988271055e 0x25f44b284fb09ee 0x129c52789e88adf)) (q (w 0x32642b786a308fe 0x276c1fb86cd0d96 0x1ee431a89f48adf 0x284c27b84a90cfb) (w 0x1db450983af0eda 0x1d9c0718834875f 0x1b343678ab90732 0x1a8c157828e81c7))) (q (q (w 0x1b3417186cb075e 0x1a74260828e855f 0x1b3417186cb055e 0xaa44b2876d1426) (w 0x10ac098856f01c6 0x1242071c2a912ca 0x38a154c84d108a 0x19f450940e38eea)) (q (w 0xabc65e89e8855f 0x4c44ed8413122a 0x1b3c3a887a712fa 0x3722071c0e30d92) (w 0x13c46ca89cb0b9e 0x2ef2098c4fb09ee 0x272c4be82af84f2 0x328c12e89490b9a))))) (q (q (q (q (w 0x13dc27884fb04ce 0x276a1d7c125072a 0xd52098c3af0262 0x284c09c81310b6a) (w 0x4941cf818b032a 0x13ec27b84f11706 0x1b3c3b687a68263 0x17146e443af8d92)) (q (w 0x284c27d84f709e2 0x2f1447a44c1875e 0x3ac094812113b6 0x16d665e89148adf) (w 0x272c48a84851461 0x1ee44fa85cf0826 0x38c503897d0aea 0xebc50984c113d2))) (q (q (w 0x276c2e58dc88983 0x13ec27b84f10982 0x192a260c3af1426 0x19f627d84f70826) (w 0xe540ca82b304d9 0x284c09882e10ade 0x13040718a07075e 0x20d2518c42b085e)) (q (w 0x1140c7839901ce 0x4c451887710ade 0x10bc26083af1426 0x39e0718a070856) (w 0x25242b7c2790549 0x64c029807912fa 0xd546e0883502be 0xcc409884c101ce)))) (q (q (q (w 0x10ac27d84f709e2 0x39e0718a07085e 0x4c61b58279074d 0x28c61fb84c192fa) (w 0x25f255ccc291425 0x1e40c981390b4e 0x10ac1fb8a311292 0x25940718a07085e)) (q (w 0x3944e54c9981ce 0x3962ba8b110b22 0x64c2dd808d0955 0x328c072835502b6) (w 0x17b43a4874f13b6 0x1eac3d3876b06ce 0x13ec27b84f10d9e 0xd7450784c30d92))) (q (q (w 0x2594071842f0856 0x39664c883501ce 0x37e0c980df0329 0xfdc07284c11291) (w 0x39c4b280e3140e 0x2ddc09c8d1c81cb 0xdac072842b085e 0x3964be80e712ca)) (q (w 0x104c48a8a3312f9 0x27d42e289e9090a 0x1ef46fa44c18f7a 0x172c6e48a129467) (w 0x13ec27b84f11852 0x173c2e3867c96ef 0x25245188a068cfb 0x25940718a0f06ba)))))) (q (q (q (q (q (w 0x13044e540e781ce 0x39c5bb867d13b6 0x3960718a0701ca 0xd9c2f68e2b1945) (w 0x13ec27b84f10f56 0x9e459640e78d92 0xe540f78cae86cf 0x25241ad82b51bb2)) (q (w 0xfdc692836712ca 0x4fc0718a070856 0x35f4209891512fa 0x13c427b84fb01ca) (w 0x25f40f78c0e856b 0xd6c6ec8413122a 0x259408180e71292 0x1e9c3b583af13b6))) (q (q (w 0x3946be86c90d9e 0x130627884f709f6 0x90453f86d90ce9 0x14c02e82c917ee) (w 0x376450781ef02ee 0x9c413f835b06ba 0xeb44b287431292 0x4fc6928c3906ce)) (q (w 0xb8c209891512fa 0xfdc4d886bf05ca 0x13ec0728d7d0856 0x38c50384f109ee) (w 0x1762608a13056a 0xd846ec8bad1395 0x114427884fb09ee 0x1cc429f86cd0cfe)))) (q (q (q (w 0x37d2071c6cb0d92 0x1b3c0718c331716 0x13c427d84f71292 0x3960f7817681c7) (w 0x1a4152827912f9 0xcc407186b11396 0x13dc1b08dd91292 0x1ed2071c4f109f6)) (q (w 0x38c3a486cb0d9e 0x57c41a40e380ba 0x25f215ac0df0326 0x1ddc31e89e90b6a) (w 0x13063658b3b0857 0x1b2c367842b0f69 0x27d426084c28857 0x283c02e89db0f7a))) (q (q (w 0x27d2260c9ff01c6 0x1edc3de8a1319aa 0x38c50784c10d92 0xecc1cb40e393fe) (w 0xa84120824912ca 0x9e46e188d10662 0x1d643bb89e912fa 0x1744a487b50e92)) (q (w 0x38e07186cf0d96 0xad2260c2791b85 0x39a15ac195024e 0xebc4ed89650206) (w 0x371a2dac6c919aa 0x1d243d3467d824e 0x1743648b3b0db3 0x283c26186cf0d96))))) (q (q (q (q (w 0x284a071c0e306ba 0x362455b43af875e 0x28c611a865c8987 0x2e8253fc7750f69) (w 0xf44b24b2d80d6 0x2e863ea8de096ef 0x2cc61d587451661 0x17436586cf14fd)) (q (w 0x16b202ec0e3140e 0x45c0c840e3829a 0x1eec509411782b6 0x32663e089f497ef) (w 0x17467bc7c11329 0x106431e89f49b13 0x1b2c3678a7f0f82 0xb8c02e899505ca))) (q (q (w 0x1b3c3b587a49b2b 0x15fc6ae4dc98d92 0x37863df8a0e9abb 0x19d2710c3870b29) (w 0x276a711c2f105f2 0x27a46e48e25949e 0x185c7124e278c6a 0x18d44f484851c4e)) (q (w 0x27d45078c331396 0x1eec3e087bf1426 0x3654503805d132a 0x123c3ea88469867) (w 0x389e12382a69c4b 0x1b25b6c48516d9 0x54c5be47d98fb2 0x9e45b64b7d891a)))) (q (q (q (w 0x1ddc4f4897d16db 0x38a636586cf0f6a 0x1744ca86b31bc1 0x18f448a4de19866) (w 0x38b60a88a269c57 0x27a431e897d122a 0x31cc1d34e2f8c6a 0x38bc5034c7384f2)) (q (w 0xd9435889cb1b2a 0x17417182e11bc2 0x37866c489f51866 0x1b24717ccd517ed) (w 0x25f2718c05d132a 0x27a46ca8a070982 0x4e469d4e338c6a 0x34ee2ba8a1f0b22))) (q (q (w 0x17b469d8e2f13b5 0x8c42e78089151e 0x26543648e3311a2 0x1aec31a89e900ba) (w 0xb844a4836306ca 0x22602e8d9505c6 0x1adc4e58485149d 0x38c44ed87bf141e)) (q (w 0x30cc02e89950112 0x36244fa863513d2 0x1766f08d95140e 0x2263a48759072d) (w 0xa821b1c06b054d 0x13c694436597d6 0x1c1440a88809867 0x35e43e988069a53))))))) (q (q (q (q (q (q (w 0x35e6091818e900f 0xe22039c0730325 0x7c0884d898492 0x30ac25f827703ce) (w 0x34941d6817702ea 0x25f448a813f1806 0x272c1fb841300d6 0x1aac53f894913fe)) (q (w 0x26c436789bd0d4a 0x1b2c39a853f0e66 0x164a088c05d0d92 0x37860818d9588ae) (w 0x17b44ed810319b1 0xebc4b287ab1852 0x30a64e586c91426 0x22b424280670979))) (q (q (w 0x373431a856b13d2 0x27fc61489cb0a7e 0x44450386b70d66 0x1b2436587350e66) (w 0x12144f44c2980ba 0x15b40338635097a 0x14fc27b84f1115a 0x51c5bb4dcd9396)) (q (w 0x81c15181770492 0x15a44ff88ad00ca 0xd9c48a4b778d62 0x272c71483f70826) (w 0x174399873516ee 0x252413c86c90d96 0x444503897d1852 0x15942b58dcc96ef)))) (q (q (q (w 0x4445038b7713ea 0x17436486cb0e6a 0x2dde0778c608223 0x2652614c02f04d1) (w 0x4464688a0f0222 0x19ca6e6c13b02e5 0xe22128c67704a2 0x115c56b4e2986da)) (q (w 0x17cc0b84e2f8206 0x2fac34b417188ae 0x91419d82a69c63 0x214e42985509c67) (w 0x38d609e80f102e9 0x38de125845f0ced 0x9ee13d848d1775 0x284a71cc7bb0221))) (q (q (w 0x23444a48e390b6a 0x302a2dac1111932 0x35744f44c0b8ed6 0x114422b848513b6) (w 0x22b403384bf097a 0x27fc64c853f0ad6 0x1ab435989cb140e 0x16d439987350d6e)) (q (w 0x283c0888e391426 0x234402e86c90d96 0x203c13b87cc8223 0x22b613c8d688b6b) (w 0x326609e81450fa9 0x287a6e4c6171b91 0x25f44f48e39828e 0x284c6e489db0c6a))))) (q (q (q (q (w 0x4443db89f511a2 0x1b3c3bb87b491a3 0x1ef44684e3b8d96 0x187c3d541118222) (w 0x2d360968b4c91a3 0x276c215863d0831 0x2fdc17282e31b92 0x10f2171c99513ea)) (q (w 0x10ae11984198766 0x27d4088805d05c6 0x104c516891485c7 0x15ac39a4bf787ee) (w 0xdac4d68e2a9b93 0x25944fa899512fa 0x5441d54e2b85c6 0x18f4503891504f2))) (q (q (w 0x1b2c3678bf714fe 0x10ea71ec97d06d6 0x38f44a483b717ee 0x2594715823312fa) (w 0x27d4088805d05c6 0xb8c31a89e885c7 0x1cec34a42e393ea 0xe946cb8b6293eb)) (q (w 0x1b3417282e104e2 0xb9667b82e285c3 0xea413c82e1140d 0xb860a88d691456) (w 0x1f321d7c7b9075d 0x87c61a4bf782a6 0x2454088805d19ef 0xb864be894905c2)))) (q (q (q (w 0xb9248ac7c105c5 0x17440c942e185c2 0x13dc556864a9b2f 0x1934088805d09f6) (w 0x24544ca83b705c6 0xb8617085a90222 0x1a5248ac27f16f9 0xe224cac3130636)) (q (w 0x38ea5becb010532 0x38ae17089e907ee 0x27fa686c5c71a19 0xebc1714e3d8d4a) (w 0x281c1248e3c875f 0x1ccc1b581310712 0x1b2c3de8a0f12fa 0x38ac171805d0d92))) (q (q (w 0x38f64a483af12ca 0x9c471fc2410585 0x15b40438b010712 0x1cd4399836b0d6e) (w 0xedc3de8a0f12fa 0x38ac1d789651c7a 0x13dc27886cb05ca 0x1934088805d0d92)) (q (w 0x1de45fe408785c6 0x1b2c1388279140e 0x11fc0d244f78d9a 0x281c4e586a308ae) (w 0x4c44ff827109ee 0x1d243b480e71602 0x38ec5c58a1307ee 0x1b2c367897d0f72)))))) (q (q (q (q (q (w 0xb8c4d886cd0d7e 0xebc4b282e113d2 0x276c3dc8ab881cf 0x39e4a482e301ce) (w 0x1eaa0d2c5c71ac1 0x10f450982270c52 0x13ec27885890f72 0xb8c326805d0d92)) (q (w 0xb9408880e7076e 0xb8e1138d7880bb 0x13c647a83ed1571 0x1744ed85c105c6) (w 0x259404382e113d2 0x44407383b7075e 0x89c27842e385ca 0x1744ed85c1056a))) (q (q (w 0x57c0ad88350102 0x259407383b705c6 0x44404382e5075e 0x298202ec2e113d2) (w 0x9c4580408788ae 0x42c3e640e787ee 0xec02082a48223 0xfc08642b58922)) (q (w 0x26ac2ba8a1f0b56 0x5412582a685c3 0xb960a0817285c7 0x31142c741f183e2) (w 0x1f5424685ae875f 0xf342f144f19932 0x19cc3a38c63079b 0x198457a86df0f02)))) (q (q (q (w 0x3c408084f110ea 0x31c42c744f78aea 0x13dc5f544fb88ba 0x287c0b68e33054a) (w 0x1d1a27bc0f10202 0xb6636382d9101a 0x27dc47b8d1f17a1 0x2eec29687048d7f)) (q (w 0x31a464582991766 0x1b2664188751102 0x313c6ac8c071375 0x1b2c27886c88d97) (w 0x198427d80f10202 0x187c61d46cd8aea 0x21042318db28d9f 0x20d631e8918901b))) (q (q (w 0x1c1467488f594ae 0x17743a3837705ae 0x2184440860709c2 0x17b41bf84f10fa6) (w 0x4f450f49498cc2 0x142422081f11292 0x15d42c9845f0b22 0x25962ee87469293)) (q (w 0x1b0c632829b1765 0x252613d894892fb 0x26c600182d915e9 0x7f42fa8173027a) (w 0x198413d87bb1292 0x1644284844106fe 0x25262ba859308be 0x86c564863b179d))))) (q (q (q (q (w 0x1eec50549cb80ba 0x18f448849cb9396 0x276e0f8894913e2 0x86c564863b1961) (w 0x18f447e49e980ba 0x276c4a081f113ff 0x26c62ba89b093b7 0x133a4a4c7191291)) (q (w 0x19423f88af0ace 0x15d409e8e350b5e 0x26c42fa86be8b5f 0x14c2d74a0786fe) (w 0x1efc4fb8a071c6a 0x198413d89490d72 0x142422084510cd2 0x15d42c9845f0b22))) (q (q (w 0x1ae438c89da8b5f 0x11fc2d546b98cd2 0x5e402984cf1293 0x15944e588f103fa) (w 0x24442ba859308a2 0x1efc50449cb83e2 0x16bc4f886b91396 0x133c2b285d28b5f)) (q (w 0x25264a486b989a2 0x11440b485a90b12 0x272e35585750b26 0xad44edc4e10c0d) (w 0x7f44238861149e 0x14c0ba81791932 0x164c28484411396 0x1eec34585750b22)))) (q (q (w 0x15d42c9845f08ae 0x272e3df86be856b 0x1efc4fb863d122d 0xad60f882b5140f) (w 0x109c0bc80531291 0x252635581690b52 0x218430384e10921 0x51464c81fd108e)) (w 0x1ae4029817502f2 0x283e0b485a908fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(17,66498889792906709446082693),(24,574473094970082794893888102536),(30,8412530502476195242009),(34,7969822190145161560199),(46,235),(55,178283314408939000453610389508),(57,65288783381669163635449991),(63,14905446628855839596585),(67,454910297179234340),(68,135802035544228),(81,887303695062114436),(82,7181475908),(84,5476443730372126982402407848345606),(87,8412697195593711370340),(88,38884340957047103400135936313234882695),(108,10404368998033204142103),(111,7969822190145161552008),(113,47834259185683),(114,139625333820366856),(115,105014568083509),(116,968373436022988947),(124,14942159953224739758086),(134,163423802254450953630540414980),(136,119989023840511190087385094),(139,65289927318509556509859976),(140,1085496166010273969),(149,117110337872019),(152,463904850171043881),(154,954848893111279751),(155,35893456234921920675547322936431018116),(170,15453999626671632325746908029262159878),(176,247725469846462489),(177,116561118240852),(179,7896021713497137275014),(183,36875632109028402547367957),(184,563005484866117705),(207,139104395632813),(210,64987179224159200287596694),(224,139104597287117),(229,37887561966790434609303714521077227668),(237,44531004028663239178086170507977293828),(239,981897982156210240),(240,563005484932931629),(241,57429843203460139597349006),(248,391848903789715476),(252,711647912471830561),(260,9076883582632884445361),(261,123708011577503),(267,7084274891259944075280),(269,139102919237789),(270,54710129053215347442876561),(284,1182075622925584638699248678375628351238979588),(285,222108194734179),(286,544758907139085352214967066772),(287,486444287844851717),(296,88255311515560969450618884),(297,247607956756593339174915981316),(298,10773348927599370608644),(317,463926292795170823),(320,10846928735012546469894),(321,10847144907794660253702),(322,10847144912193109417990),(324,8892371100948759969961),(334,1085495069048963248),(340,2150187984958800258232302042628102),(343,3800484190580187258921),(346,314454305937102317005099167121878366232596),(362,58035117864587786802135104),(364,120896530006092538398015506),(365,1806001728584532012),(368,26297272757313290570473476),(369,454889953395122181),(370,391830761847857172),(396,30239925592079),(404,74357498236005667501834374),(405,5111771402567281864138860839272596),(421,1053948428160475281),(426,981902380337037398),(433,328789163828871193),(434,17614360195764927819169330527440355332),(435,3800308532600386084889),(443,14905230450026009223186),(458,101167217803412),(461,1031423831812808851),(463,9334921797192333394068),(471,16617216139469576827022732693669462020),(484,454903699236519941),(486,4501419935184131153971),(517,1053948428495978655),(519,60480052568134),(524,869294245697290393),(526,218259904036963),(533,1013416031178588313),(543,80273342496835),(547,213861857525859),(548,108311694327940),(549,109411205955716),(550,116008275722372),(551,124804368744580),(554,508962288800735305),(560,11953868503918762827780),(561,11953940561512800755716),(562,11953940565911115702276),(572,74357830308926942525276326),(573,40546200519853740955700543665076764820),(574,1026937276964839556),(583,12027664488512367419398),(584,12027736546106405347334),(585,56631627382820),(596,963883583378350214),(597,1035941177416278150),(598,1035945575865442438),(608,463918594066292761),(609,64382716354892530093203609),(620,59380540940356),(623,4501419935184131186747),(626,463901000940683272),(628,15053020595190753755202),(630,112709740839044),(632,1012666085185398941849200246788),(633,113809252466820),(635,6227571558833921640252793425650539746339556009365257372999686),(636,120406322233476),(637,454917444139106381),(638,224307217989731),(642,463926292258414633),(643,1085494517548261552),(654,5132068672588564677004815451725906),(661,56631426162767),(672,123314344747336099095494722),(674,8634058124478226407589),(677,508946894630821896),(678,1080973868241920017),(695,463901001410486280),(717,1139516820744765464),(719,990910679573102740),(723,34088551882774),(727,21011327507916531264235705344431487002584983740436),(730,17613609726801645310645872814238875652),(752,1270082716897075218),(760,1085494517548261569),(817,1031441426146336915),(819,15436906723),(830,68009936535594184767242373),(833,1062977070777794724),(836,391843406298685460),(841,495452590638293065),(848,1071984270166769830),(860,4888635183343634662821144357437576),(863,8855252368492232974364),(864,927837191354343567),(868,1010196552889812956625097859113),(869,68176499613763),(870,20605305819587981696946399276945317909),(871,9335065910730000933012),(876,139105000153324),(877,563005485335814217),(878,4612235513113438691357),(879,13429788193594314162220),(880,13429788191944442740780),(889,73752924623204367514050724),(891,1080994217999302828),(892,1135039063399170220),(893,1135037413527748780),(895,508963389319012425),(897,1648379043718676558),(898,1648379043718479918),(899,1648378493358686254),(907,1080995317645164718),(961,1819522427433730106),(967,74357940935341591244529842),(981,16980476124),(983,382838957366747161),(995,1751936540138848260),(996,76168082578372321199407124),(997,1769950938648330244),(998,1787965337157812228),(999,8412616103304641421340),(1000,1751958533056086060),(1001,1823994134176776196),(1002,1842008532686258180),(1003,486444291267928132),(1004,178283313818643190094904737796),(1011,118210385412126),(1012,163424406791147737239764647940),(1014,3186971),(1016,604183655912936430039030988932),(1017,3350811),(1021,3252517),(1023,3350821),(1024,3186983),(1026,3252519),(1027,2089330846582459044890558647549956),(1028,3350823),(1029,1769972931565568044),(1030,555361594152588743370374906468866600747012),(1031,1783483730447679532),(1032,14352044320389790793794),(1033,1819512527466643500),(1034,1842030525603495980),(1035,16980476085),(1036,802214465302631324410425114628),(1038,3350833),(1039,14499618272979467206722),(1040,14942340130748496445506),(1045,3350845),(1046,65289853472986468395065491),(1049,32038895686789422668677150),(1050,138553565610014),(1052,139104396026043),(1053,3252549),(1054,3285317),(1055,3318085),(1058,3252551),(1060,990910129817165977),(1061,1022440824767094985),(1062,14610298737421724516418),(1063,1139511872942645421),(1064,1837536825943212090),(1065,2271892347914856037619194541916176),(1067,3318097),(1071,3318109),(1073,8892362091552025682056),(1074,3187055),(1075,1098977824813244453),(1076,80273342496875),(1077,756685010740740136),(1079,1026900988382969956),(1083,900800198816596040),(1086,954843394345042004),(1089,864771401797632064),(1090,1134987379439861884),(1091,1080944183911415920),(1092,963850593599782998),(1093,80273342496822),(1099,132504104460433),(1104,657604719426961424),(1110,463918594066292758),(1115,1013430876934627488),(1120,684627416702812184),(1128,139104060448925),(1132,8449622216635707965641),(1138,9335137989218249908424),(1146,1013430874585137182),(1149,65289410611503914898604180),(1154,711649014467035166),(1162,56630687752199),(1165,8302025743848468652185),(1166,1139529467276435661),(1167,8892344074404737130656),(1168,8892362086054467592393),(1169,1035908187637710950),(1170,37480722203630075017445425),(1171,9298244508218461790415),(1172,139104396042303),(1173,14647012062339038109700),(1174,869295893689606193),(1175,81917307691044),(1176,9335165015761668710568),(1180,1008886589873487968),(1188,328070587470531515335045335656978754773012),(1194,810728206269186100),(1202,441403896880578610),(1206,8633945520741767520421),(1214,481941791755804681),(1218,486444288650321940),(1226,56631426015279),(1229,8634058124478226432072),(1230,391848905400557599),(1232,486444289657053225),(1234,454900949786730537),(1236,9335079442970702160040),(1237,67),(1238,391848905400533023),(1239,128657961615495),(1240,9409509649348524706655167313370989325534730698756),(1241,47834258989081),(1242,72846082639502610793832584),(1244,8486403092793753395252),(1246,1085497268071956649),(1253,1080963422814216220),(1261,105181121531399714988720156),(1268,626470505960884277578233520168),(1274,67627347927078),(1279,123706332741662),(1283,131947838316574),(1287,812263843259434470071395652405446826334527367005992029362644857290756),(1291,56630687973449),(1292,56630687973455),(1293,828761848581095557),(1294,828761848581169285),(1295,5839167510),(1296,128655814025388),(1297,9002880402216092639380),(1298,463909248217432086),(1299,56630687899670),(1300,14647106647829568995332),(1301,5838888982),(1302,391847256133115935),(1303,139104060408021),(1304,8302025743848535761041),(1305,1008926177124515953),(1306,7969952822025367494789),(1307,270245118056046617),(1308,292763116192899097),(1309,47833453682713),(1310,8744567407048492089396),(1311,8744711522236567945300),(1312,1139546511787262172),(1313,9297884160865784561694),(1314,68010047175512486482985096),(1315,833265447134036008),(1316,8006697660041149349940),(1317,16980541660),(1318,8117540287063797440665),(1320,869283249036984350),(1321,7121159369465303056526),(1322,8006643616846426308648),(1323,16980345013),(1324,977365238222061640),(1325,118209580007454),(1326,977365238222078024),(1327,64987179143083960426365063),(1329,8597047484457519939624),(1330,76473561187228334476247236),(1331,8006751703236677795904),(1332,73753182891143743537709225),(1333,833250047998476328),(1334,833201119059836952),(1335,74357498236005668642955430),(1336,8523368657784919367830),(1337,436895897662758932),(1338,833265441161150488),(1339,73752777004220180550230217),(1340,8006751703237483102272),(1341,8006598580850152505374),(1342,16980541676),(1343,137454927274174),(1344,977365237416656950),(1345,7121168378863580069916),(1346,1112523260728615060),(1347,1053948428160475305),(1348,954869236693827668),(1349,8117540287063462060180),(1350,1085473625216458912),(1351,8892344074403931488409),(1352,30240126828564),(1353,139104396026076),(1354,16980476083),(1355,9297848145814540156980),(1356,833250047998459944),(1357,139104663273524),(1358,8855126288044705611828),(1359,262470492037476332793191841836),(1360,1139548161054744749),(1361,1085473625820561577),(1362,968384434159108228),(1363,828761848849703060),(1364,139104999932117),(1365,139104999932085),(1366,869295894964723865),(1367,544742282195181600853513895964),(1368,16913006689),(1369,9076901584935490994326),(1370,66498779337637093843304582),(1371,8265100717857529208985),(1373,9003038031501988372648),(1374,9335151508263737368750),(1375,9335025395928627650708),(1376,833250047327371304),(1377,574473094970082794893887996036),(1378,1053947328648847525),(1379,139104395952333),(1380,139104395829405),(1381,139102516584605),(1382,6641553030194527731764),(1383,7895931627206777421888),(1384,725165861937872960),(1385,725165861937872926),(1386,16980344941),(1387,382843355748802580),(1388,16980386005),(1389,1139548159779184797),(1390,8892402627796627202245),(1391,70730462455180858096132256),(1392,8560158544446727987336),(1393,7969862734086948462728),(1394,72845197092194933510815880),(1395,869295894964707481),(1396,7969952819276588228756),(1397,65289410566464070132859025),(1398,7969952814327443906713),(1399,8560320698775009566884),(1400,45633759518740),(1401,5829855722268025618455),(1402,144296839210555930888519739538871465066500),(1403,3800484172986658922532),(1404,5111771407403575510474127448834244),(1405,71637414930176079903924360),(1406,32989040255012),(1407,2150183033198643116711202311913476),(1408,34088551882790),(1409,454892702644117542),(1410,436895898602479645),(1411,8412616123095850721344),(1412,1085498367650955437),(1413,623994626362167588914137268428),(1414,16845750444),(1415,869295894964723869),(1416,454914145604223049),(1417,810733700538114069),(1418,414377898519330836),(1419,623994626214584628575450038444),(1420,184665178586136593),(1421,328801260268757017),(1422,8412616116498780954676),(1423,1026930671908069430),(1424,382836208453320729),(1425,62871263824369476659413128),(1426,463901001477644326),(1427,4169419059958408093734),(1428,382835108740366361),(1429,76473782548158315616444590),(1430,887253111956381721),(1431,864776896871931929),(1432,3210048751038498021398),(1433,131957302001805),(1434,7895855029175781105673),(1435,247720521641435143),(1436,7121298997547969536145),(1437,139104731644094),(1438,711616573504430103),(1439,30240126844950),(1440,138552894521374),(1441,391851654179504150),(1442,8560320698775009263749),(1443,238708374114467845),(1444,3726571094801937383449),(1445,277330607695589446404865884176),(1446,8449599696438547423365),(1447,9335025395928627650713),(1448,68009493773195773224362132),(1449,990910679572062229),(1450,9002984003701568995476),(1451,55531578957860),(1452,626428188391663516322424594473),(1453,1085498367650930864),(1454,1053948428026118289),(1455,564567155623429272985993978004),(1456,562996688168656916),(1457,8523413684433733386406),(1458,454910296507842580),(1459,70729281750956954652770452),(1460,262468981064678267941168398340),(1461,1013416031379914909),(1462,463918595274367017),(1463,604180027954741832651149353093),(1464,8302025743848334500000),(1465,9335065929974206242976),(1466,8892384591956029997215),(1467,1182079702824601934320332160512943456423944196),(1468,1053948428026110097),(1469,9334881263139976527940),(1470,18740564061042717273497641),(1471,68009752068147399820951688),(1472,108308674134052),(1473,101167217582213),(1474,131951596904472),(1475,7969952807730373984409),(1476,139105000104165),(1478,8855401035659521876039),(1479,463918595878494230),(1480,101167217803285),(1481,9076843046387410083975),(1482,8301904132363334844569),(1483,7969952822025031950489),(1484,16107151414),(1485,1071983718196297894),(1486,124806919266468),(1487,1044962122311188646),(1488,252563344724350999821138575364),(1489,1022418282630906004),(1490,968391031027835033),(1491,1126035159524974767),(1492,1139534415280054432),(1493,8892402626148500578480),(1494,360328106927792145),(1495,1080950779504418839),(1496,53332421550148),(1497,60480052568102),(1498,70126220906302428157116551),(1499,117658348609669),(1500,1080943079768596521),(1501,56631627399206),(1502,463926292795432998),(1503,139102986281125),(1504,9335137997463043432629),(1505,9298239956233342033961),(1506,562997787881611284),(1507,131953475952692),(1508,562996688168853533),(1509,9076870068535266418886),(1510,73752444949314401467441285),(1512,16913399873),(1513,1134993975838171159),(1514,1085473625417818272),(1515,9335115476717939490980),(1516,1035914782559625239),(1517,9298185943824139460677),(1518,125355601207437),(1519,9002880402216092672153),(1520,864738961506115607),(1521,436895895045480456),(1522,6789217026189180969028),(1523,1080994217999442085),(1524,68726255427661),(1525,2150190453584585897409895756611588),(1526,76473413554722347943174292),(1527,328785314934104086),(1528,9261373529272213880982),(1529,495452590638030889),(1530,8449599694789079015572),(1531,119989097627488584571437060),(1532,8523364151435908554902),(1533,1085473625417711761),(1535,1080983771162443888),(1536,486444291670548557),(1537,34088551653395),(1538,959376134184804486),(1540,16980541549),(1541,9335043411426850447508),(1542,106115690315806),(1543,247715573772001300),(1544,139104597278907),(1545,8560262142083443769477),(1546,247715573772001288),(1547,73752444949314404689027219),(1548,3911173669917072728105),(1549,8117490718327281189009),(1550,463924642386993193),(1551,65289669037080275546341511),(1552,1139548161054712013),(1553,1139528917520589001),(1554,463926290647785513),(1555,1126035162947633327),(1556,810742502202318997),(1557,3726625152843020312601),(1558,247725470047715335),(1559,139104395894989),(1560,1126035162947510431),(1561,9076770979996205637767),(1562,106114684551327),(1563,869283249304879120),(1564,279253416822431769),(1565,1139531664151838868),(1566,1098977825887781011),(1567,7895918079571503816727),(1568,106114684551231),(1569,15053092659383337893938),(1570,247610980104290664207699984388),(1571,1139531658782588996),(1572,436889300592959505),(1573,8560081976655523119113),(1574,1135030266232406172),(1576,463906499438460975),(1577,454892702778163205),(1578,463901001544548359),(1579,9076870067985376272585),(1580,106114684543133),(1581,307042983687456031321362907180),(1582,307042983687519092713074475052),(1583,463893304023654407),(1584,144296838723706290810476723457673614475268),(1586,7181475876),(1587,1765472634030112814),(1588,13429788193594314162225),(1589,25390246441303524251942918),(1590,990897483285495872),(1591,1085494518957662409),(1592,454917444675936324),(1593,463909248687333417),(1594,869291495843610654),(1595,30239858483222),(1596,247725470584791078),(1597,869299193029845145),(1598,16980222149),(1599,8302025743848065728657),(1600,56631425687559),(1601,56631627227183),(1602,454914145603756037),(1603,1139510223473770644),(1604,382828510462550021),(1605,59380540940324),(1606,262473817100029646078455365636),(1607,126458200121478),(1608,134702322122836),(1609,65289410679069454651039877),(1610,138549739921448),(1611,360328107062009881),(1612,15089828501747556081668),(1613,4612140933121606918180),(1614,1139548160853319900),(1615,1085496168560468145),(1616,184668476852469765),(1617,1026940575633997924),(1618,454910296508121096),(1619,3800484190580992712712),(1620,454889953395154949),(1621,76170185763930494244798588),(1622,8892375604549595537584),(1623,81915763957782),(1625,138549740183592),(1626,76473634974205726409818293),(1627,7785431306752970793092),(1628,126457260597382),(1629,1085496166010257568),(1630,47834460512287),(1631,9003002020299101733012),(1632,4543789653634645920312620712378516),(1633,959367887847833748),(1634,9076770979996407218326),(1635,131957436235950),(1636,144296507045528899218114112860379381407750),(1637,307042983687519092713074475045),(1638,2150158273491163044395282002550788),(1639,138549740314664),(1640,463918595274121235),(1641,9003024538847128756372),(1642,139104060448981),(1643,8892393620598513279152),(1644,454914145604149268),(1645,33539064520742),(1646,70729281719430106584408212),(1647,247720521574326289),(1648,75566940623003906559590578),(1649,9003002018649834406021),(1650,9002898418264070848646),(1651,238708374383042582),(1652,8486511172589284270176),(1653,8302025742199402438809),(1654,8117540287063193264261),(1655,74357719601440902302261449),(1656,1044962122311262409),(1657,8781695141208057897161),(1658,9076870067985174806567),(1659,106114684543129),(1660,9003074085041039106244),(1661,382841706011574301),(1662,1085495067438293168),(1663,463926291520200745),(1664,70126147096801536703266948),(1665,139104597450981),(1666,8043649699386536173714),(1667,72846340934460285912645768),(1668,8892199939422498824345),(1669,8892199939422498840729),(1670,64987179224159199817810068),(1671,139105000005852),(1672,391843405828882440),(1673,8449581680390569533588),(1674,382823562458898454),(1675,16980287645),(1676,562980193548083220),(1677,16980418733),(1678,105007051849750),(1679,139103321890973),(1680,9076770979996205965462),(1681,68010047216058627024666772),(1682,279253417023758361),(1683,9002984002601856114836),(1684,33854018603818425759678508),(1685,292763116192899092),(1686,70729281719427358610677913),(1687,72846340893922941463986312),(1688,32989040254996),(1689,8892393620597372362921),(1690,184665178586120209),(1691,8449599694788474871961),(1692,9003002018649833898131),(1693,65287897906419078443753557),(1694,65289410679057909309161607),(1695,1139548161054449861),(1696,9335065917328211517588),(1697,139104395952301),(1698,8781695141207319584934),(1699,16980517093),(1700,62871706577752443885592712),(1701,270246217769000985),(1702,8412422446875625267300),(1703,1049465172316979241),(1704,65289632116568881095712903),(1705,5111771402567392544603303096582292),(1706,1085498367919382704),(1707,8117436686676624883865),(1709,1648379043718479911),(1710,1139534415213011140),(1711,7859141737249454194841),(1713,72846340952479632224264361),(1714,810740302977540228),(1715,586853704731496090487578239174),(1716,47832447107094),(1717,981901280825409620),(1718,144296838723723621971026709771024144056324),(1719,1098981125765111972),(1720,1031430430090764457),(1721,591805464962424588981524570308),(1722,1071984270166999238),(1723,1085495069048881318),(1725,15089819494550180372486),(1726,981897982155882520),(1727,8634089656273023344775),(1728,47832917008406),(1729,47832917008409),(1730,76473413523137769741950997),(1731,238707824627228694),(1732,454896551270432809),(1733,10846928735012546469897),(1734,1008927826928844958),(1735,391858251249369095),(1736,12027736547755672788998),(1737,92797499525532719041088924540588278242945100880592900),(1738,454910297112125460),(1739,4543789653635236283676973828587656),(1740,454917444139032612),(1741,8892344070555641061533),(1742,207996898847158476719700115462),(1743,73753035317191154398240964),(1744,7859258841835083341957),(1745,1031442526463664276),(1746,9261364524271848161428),(1747,47834258939923),(1748,604181237950603220591672991878),(1749,139104597450957),(1750,869299193499607193),(1751,70126220951342272520454278),(1752,626473226745220430662632972460),(1754,139104396042430),(1755,1393940871248812579427992966671942448186441732),(1756,47832447107091),(1757,1648378493358686247),(1758,10773348927599706152964),(1759,831924723608170158329017245737),(1760,65289927187903518518485139),(1761,47832447107097),(1762,959367887847833753),(1763,68009936535594184767340680),(1764,8892402629996791070865),(1765,16913399905),(1766,247715573369307155),(1767,9076870068535266394247),(1768,9298244486775031726204),(1769,131956428742752),(1770,959372835650044057),(1771,711654512695975969),(1772,981897982155816976),(1773,1013427577728630870),(1774,626462345010679638975304089672),(1775,3984951630216428855321),(1776,3726625153942532038681),(1777,1022438075987951764),(1778,391848903789715464),(1779,252559716987521837668862312452),(1780,262463237744553761983627837444),(1781,8412679160296561352741),(1782,6789194545579271716903),(1783,9298059812248247607377),(1784,901257829432699492432431382569),(1785,262460819745340580137078677510),(1786,1008926177124515936),(1787,9335137999664684048585),(1788,262470492037476332790507159556),(1789,131951596675096),(1790,869299193499590801),(1791,495452587550883862),(1792,495452587550908438),(1793,81919790981202),(1794,7121303483549437304856),(1795,454892702778335252),(1796,7822122094977765023765),(1797,954848886466486293),(1798,8744747577974843482260),(1799,65289410719601851297374341),(1800,2028486098790218399601680219283477),(1801,76473782561672411086716993),(1802,16913006705),(1803,17614096571487847391846150224063021060),(1804,20771337597365468860754538394114605085),(1805,391847256133091353),(1806,391847256133115929),(1807,414377899526103069),(1808,3394583752918373408805),(1809,55531914371117),(1810,212949263467218831024366600196),(1811,238717171281231877),(1812,32989308690468),(1814,463918595274367007),(1815,3726625148993857298457),(1816,17614360274996717775038350706438455300),(1817,454899299512557576),(1819,454917444138770437),(1820,47834460512281),(1823,6789194545579405934629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970121,get4 s1970121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c22885891291 0x16bc15a8a070aea 0x17b452b42b583e2 0x25262ba85910b5f) (w 0x164c33487bb17b6 0xad63e082b50aea 0x5cc09e81451361 0x142422081fd0bea)) (q (w 0x284e2ba85910b26 0x7c447e89e91929 0x117c3308a1311b6 0xad41bf85750b26) (w 0xad44a081f1140e 0x162450785aa93d3 0x164c284844108a2 0x24ec35585750b22))) (q (q (w 0x27a450387bb128a 0x164c22f845703e2 0xad63e082b50aea 0x26c4273871909ed) (w 0x9ec07887bb0d96 0x198427d82b50202 0x329a13dc57506fe 0x1eec36644f780d6)) (q (w 0x13dc15a871904f6 0x9ee15a80fd1396 0xb5c18983f30851 0x5b471982a5050a) (w 0x20944018a1f02d6 0x3c407e87cd0f96 0x287c0a287bb0202 0x237a365c37f1356)))) (q (q (q (w 0x9044ba88350d9e 0x287c0b681410546 0xb62366c0fd01d6 0xa1436649cb8d8a) (w 0x3c408087cb1006 0x109c0bb46cd8666 0x1b2c366814500ae 0xad413d89ab0f76)) (q (w 0x5c4248427b8f82 0x292a365c84709d2 0x1f5436546cd8c3e 0x250468f8c9493d3) (w 0x9ec15a80fd11b6 0x1b0c6fc427b8f82 0xad613c8bf31b72 0x260213dce3904f5))) (q (q (w 0x17b42f98a0f94ae 0x1d1a509c5750b22 0x16342ee867710ce 0xf341bb486781d6) (w 0x1cb44bf43cd8e7e 0x1ef429f84391ace 0x25bc328821914fa 0x25ac60689751202)) (q (w 0x1dec46f8adb0ba6 0x1db443383cd0e8e 0x19a41bf85a90b12 0x219e2ba85ab08fe) (w 0x293e3be83cd0e8d 0x5ac43389810be6 0x1f4c4d88a1301fa 0x198427b8e3709f6))))) (q (q (q (q (w 0x9ec1bf81690aea 0x287c0a08145027a 0x219e31e890289ef 0xf1c1bb49b1931a) (w 0x240431e8974878f 0x16444a489810bf2 0x252650f81410aea 0xa8c153830b0509)) (q (w 0x2c446c886509427 0x237c56d89750b5e 0x16ac3b6839d0ebe 0x211c0b580fd01d6) (w 0x284c12085751932 0x4f408087cb1006 0x51427b894902da 0x27c0ef4a61943e))) (q (q (w 0x77a55cc1cd0c86 0x19444c6860d0c3a 0x227c10b8ab90bda 0x2e6210bc8df1206) (w 0x85c480889d112e 0x149c294852f0182 0x26045f489e9012e 0x272c509824514c2)) (q (w 0x1f1c00188030fba 0x4040b5816d0f96 0x13dc4a480eb01fa 0x16ac09e81450282) (w 0x9ec1bf8575143e 0x237c68f8974842f 0x1f5402b817484f7 0x38e410b44f79932)))) (q (q (q (w 0x85e71c89351356 0x1d1c12a82d106ed 0x200c3fe85dd1426 0x13f40358481199a) (w 0x326462287cb0fa6 0x110c0a2813d028e 0x1a7a4a4c5090b56 0x2f8450f49e984e2)) (q (w 0x25dc6a3897e94c3 0xc4e589489573 0x110c0a2813d028e 0xb3c14249498b56) (w 0x284c6de8255054a 0x2e663dd89809717 0x85c4b587bf1572 0x31125e7ca1f028e))) (q (q (w 0x51409e8949090a 0x252628485ab0886 0xa9c0f2833118e9 0x252400c80211912) (w 0x51c1bf85910b26 0x2f862ba8a1f0282 0x3114280865104f5 0x2e2c24285af0b1e)) (q (w 0x1f2c40187d30ffa 0x15d42d5837f0886 0x1c8444b897e97fb 0x324348889d1202) (w 0x3261bf8dbd054a 0x2ac0608c370871 0xa8c153830b0662 0x143446f8c0d0192)))))) (q (q (q (q (q (w 0x18042c785010a16 0x122c5fe89811b6e 0x1ff44e58b8b090a 0x1f4c00187e11006) (w 0x4040b5816d0f96 0x110c5e78be101fa 0x51c09e81450282 0xdfc2ba8a1f0b56)) (q (w 0x3641e840c9842e 0x864116890c82d7 0x85e3dd899282db 0x2e2a348c7830e8d) (w 0x1f2c3e988030ffa 0x15bc6de82a28fc3 0x1f4c5d087fd04f2 0x2f8635886b8979f))) (q (q (w 0x2ff61518dbd0549 0x301e00c84b31889 0x30de50f81471269 0x388c1f840c98192) (w 0x2544124838f06da 0xe3c1f18df0989f 0x2fac5934c638492 0xe3c1b68c6307c6)) (q (w 0x1d1c627894f0492 0x139c2ee8ba10cc2 0x1f4c414860709c2 0x1e7c1c74b278886) (w 0x2542627cddf0492 0x115c5938c4f0f76 0x164c2848145028e 0x13dc43a88610b22)))) (q (q (q (w 0x4f42ba85ab0886 0x2f5a631c1b1143e 0x281c4bb89810dc6 0x11442f6814114c2) (w 0x31142428a130482 0x4f460387cb1006 0x14242d58443028a 0x287c2c98591028e)) (q (w 0x85c6664a618aea 0x31142408a610be6 0x287c0a2813d18c6 0x164c28485ab0886) (w 0x13a210bc5750b22 0x25f62218ba112fa 0x298647f863d12b9 0x9245ebc3e5071d))) (q (q (w 0x51c59389b114c2 0x5142c885090282 0x110c27b887510c2 0x115c50f813d0b56) (w 0x237227bc5750b26 0x164427b8bc5189e 0x23b227bc2170aea 0x3332593c8d70c7a)) (q (w 0x110c2fa81fd1326 0x2c9c2ba85ab0902 0x13dc6038c4502f2 0x5040a2813d042e) (w 0x14242d58443143e 0x85e2ba85910b26 0xb6e1f882db104d 0x2ca41c7836d05da))))) (q (q (q (q (w 0xe3a27bc99312a2 0x109c4a884f70376 0x13de18585750b22 0x2544413c79d071d) (w 0x10841c78a6098c7 0xa8c15384f718c6 0x85c00c80211912 0x5042ba85910b26)) (q (w 0x40c5304217943e 0x287c0a082170843 0x3c4aa42178192 0x287c0a08a6089ef) (w 0x31d63d5898098c7 0x51c6318ddf0da2 0x15d42c885ed143e 0xa9418a80c298c7))) (q (q (w 0x1d1c1b68813066a 0x25c10884e70bba 0x18f448940c38c0e 0x244e66689f30423) (w 0x284c12180c30bea 0x121425884810476 0x25246038c4502f2 0x106c0a0814718c6)) (q (w 0x1fd464c88610fa6 0x1f1c3ee87cb1006 0x5142d58443027a 0x16442c98509143e) (w 0x313c53040c38aea 0x311424089128fbb 0x142406185f30fba 0x51409e85910b26)))) (q (q (q (w 0x16ac2218a1f0282 0x18f447f40c38aea 0x50421080c28fbb 0x139c30340c3943e) (w 0x20a43e8885f0843 0x6ec17683f11046 0x253c594838f06da 0x209c530485f8836)) (q (w 0xa8c153830b10be 0x16442c985090042 0x30c080805f1912 0x287c0a38141042e) (w 0x13da061c0c90aea 0x253a10bc009001a 0xfc2413ca1f028e 0x20a41b68e230f82))) (q (q (w 0x1f4c3358b29071e 0x4f422f8ddf0492 0x16ac2218a1f028a 0x16442fc8593160a) (w 0x5e242fc5750206 0x17dc42f8c070c9e 0x209c08185910b26 0x16ac09e81450886)) (q (w 0x25a2413c575143e 0x209c061485f8f72 0x9341c740c38192 0x1aac35c40c987c6) (w 0x209e3de894a8d73 0x220a061c0c3186d 0x73403d8bdd187a 0x4843b68023031a))))))) (q (q (q (q (q (q (w 0x23844cc8a790452 0x2352011c98d130e 0x22ec46488b31a3e 0x273c09086ce9227) (w 0x2a3c12086cf91ce 0x10a436f81e51916 0xddc36482d10786 0x1f4c3ea8873078e)) (q (w 0xf1e330874701b6 0xf1c5d0814b11e9 0x17b44d587bf0d7e 0x244c2d5803f0a12) (w 0x23d652b89f8878f 0x1b3a1e3c5ed078e 0x1afc0f288f5151e 0x204c1f987010852))) (q (q (w 0x1fc1508241048a 0x9e43a383a106e2 0x2e84414866117e6 0x8c1e3814d0fa6) (w 0xfc2f681391356 0x8e48986690b56 0x35fc1e3c00909ed 0x8a445b865d16e6)) (q (w 0x2c744b488dd0b9e 0x17cc489802312ba 0x13842ed85dd0bea 0x17b450f80c30aea) (w 0x17422b845f0cd2 0xfce31e88b48047 0x22fc52b87bb11a9 0x16442f680c31176)))) (q (q (q (w 0x18f448344f78aea 0x79414c84288d7f 0x1b7c5478bb31916 0x1afc3df8a070e0a) (w 0xb5c1ed83cb12ea 0x26c43a38d9305a2 0x52c24886070cc2 0x21b443c814d01b6)) (q (w 0x207c3ea884510b6 0x26ac274884d1022 0xfc2c885090bda 0x15d42c9845708be) (w 0x20a62b284ca8d9f 0x25262e788458d56 0x281e58f897f12f2 0x24425eec5ed141d))) (q (q (w 0x159411084cb0d56 0x2eba61bc5cf151e 0x1afc61b8c3d8c7a 0x114443387bf189f) (w 0x18f45e94c6388ae 0x2f7465e8c629913 0x1b3c245847f0bda 0x16442c9802309ee)) (q (w 0x23d42ba85ab143e 0x1b3e2ba85910bda 0x258442287bf12cd 0x29825eec47f0916) (w 0x2f7427487d50296 0x257458e89510b9e 0x142422889ab0d9e 0x19a450f85ab007e))))) (q (q (q (q (w 0x16442c9802308be 0x1d1a367c4f70aea 0x13a43ea80db0f26 0x2f7601f86610916) (w 0x3852631c7bb12d5 0x30dc4cb4c958f22 0x32546274c37930e 0x5343ea84e90916)) (q (w 0x17b44d58c63197a 0xfc23f850908a2 0x117c50f85750b56 0xe62653c02308ae) (w 0x156c26784cb0312 0x32f448686431bea 0x1a6c3a6876312ea 0x32544fb86ab0e12))) (q (q (w 0xaa44f885270eea 0x270c476812117ba 0x1b3c5e28ca712ba 0x11444d5802309ee) (w 0xfc23f85910a12 0x115c22f8a1f0b56 0x2352011c5750b26 0x221227bc8bb0b36)) (q (w 0x64c08a86cf80f6 0x2f6c2e78e0f031e 0x2f761d982331352 0xecc5ee89a913f1) (w 0x2f763348a1f0272 0x22dc4d7862f078d 0x25a456685cf16e6 0x13dc5ee895d163a)))) (q (q (q (w 0x17420d86690186 0x2f7665e83f2878f 0x2d7a64ac8c9117a 0x32c61d98ca78242) (w 0x32f468fc63d11ad 0x35661198cb111be 0x35644768ad1194d 0x222a653c41b0766)) (q (w 0x23fc004800f02a2 0x156431e89af0c5e 0x2b342e786390cba 0x3254653895d163a) (w 0x8c20d83c7178a 0x16442f68a1f0186 0x1742ba85930cd2 0xb6415a8ba08047))) (q (q (w 0x1b143a380db0006 0x8c36384e309ce 0x14244d5845f08ae 0x16ac01f85910b26) (w 0x1d1a011ca1f0aea 0x20145c542d98d1a 0x1a36408884d0ff2 0x2ff26acca5711a9)) (q (w 0x2e2a6b0c7470746 0x111c27e87f91012 0x359e2f68a4a9717 0x52c4c085af14c1) (w 0x26ac01f8c45029a 0x17743464d798a12 0x1f8406d8b8b0e8e 0x1ff42ee8d608d1b)))))) (q (q (q (q (q (w 0x1f4c2748b8b89fa 0x1214346814d0faa 0x15d46bc84810966 0x358601f85091356) (w 0x26026bccc6d12a1 0x2a4c4b34d939572 0x364a6d9c96912be 0x313a6c9c2a70686)) (q (w 0x1a9c6bb4c4f8686 0x270c4f889f71b6f 0x9e46278ddf93de 0x35e41a18d93197a) (w 0x8415382a304e2 0x287c6b084590032 0x16ac23f84510bda 0x841514c4f8aea))) (q (q (w 0x301c2428279188a 0x11fc70a8c369ac3 0x12046fc4c37931a 0x173c5754d7988b2) (w 0x35e43dd8c3695d7 0x318c65e814d1ac2 0x26ac62787910be6 0x164c28484510bda)) (q (w 0x15d42d5803f0b22 0x30c0118c95143e 0x313e5478966986f 0x35e43ea87d31715) (w 0x3584603857508b2 0x2e2e284803f029a 0x17b4631ca0f129d 0x383e21588f49b27)))) (q (q (q (w 0xa9c1988e2b94c2 0x2e2c6038c450042 0x26ac6c98cbd029a 0x16ac01f85090bda) (w 0x355a6c9ca1f0aea 0x237c568812119ba 0x253c02e841b0766 0x1a9c3328b9e99bb)) (q (w 0x10ac4e189f1173f 0x15d42d5847f194e 0x9c46abca61194f 0x8415382a30662) (w 0x5345c58d61188a 0x17b44d58cdd197a 0x15d42d5803f0a12 0x53466e4e35943e))) (q (q (w 0x364c5e28e35180e 0x30c4d58c95186e 0x16442c985090bda 0x287c2ba85ab007e) (w 0x1eec5084bc58046 0x17b43df8a0d1526 0x2b1261bc5750b22 0x10f41cb84370f12)) (q (w 0x23cc5b08a111556 0x264c11983b317be 0x1d1c3b88369186e 0x233c4f9896313fa) (w 0x8c5e286c70d8a 0x15d42c885ed0186 0x9d454f402380ba 0xf143a34ac58916))))) (q (q (q (q (w 0x17b43e08c6c978b 0x1f044a84c378bf2 0x2e2c3464c37986e 0x285c22c84810966) (w 0x1a3601f85090aea 0x28044e68b9f1411 0x273c6db8a0a9717 0x23e41138cb0973f)) (q (w 0x2cea4d4c3b31352 0x23fc2098c590e4e 0x1ea43a4894f197a 0x23744b387850f56) (w 0x13dc3de89a912d2 0x17e42f680c30cd2 0x224a4d4cc370bf6 0x10f40608227045e))) (q (q (w 0x14bc15383310c9e 0xaa4010801b0a52 0x5346b08c07188a 0x17b44d583b3141e) (w 0x15d42d5803f0a12 0x17ec2fc85ef143e 0x3063c28d0e8037 0x13dc00d896912be)) (q (w 0x26ac61b89a90d1a 0x15d42d58a1f0186 0xa8a00dc5f90bda 0xe8c1208c65180e) (w 0xda406d897b073a 0x23cc3a3876d0242 0x1b1446789631422 0x17e42fd801b0d8e)))) (q (q (q (w 0x16ac284803f0046 0x15d450f85910b26 0x37e200dc0c31356 0x8e08385f50c06) (w 0xa9a154c0151941 0x219a346c015003a 0x224e4c6896b197a 0x26a62408853097d)) (q (w 0x1b213dc27b1731 0xa1403f82a5018a 0x122c0ee840107f6 0x8c294852f0902) (w 0xc3ed88031396 0x6d43f487cb0fa6 0x9ec08381b9037a 0x16ac01f80d51356))) (q (q (w 0x2322036ca1f0aea 0x18f44fc427b87e6 0x1b143a343f39232 0x2a3c35f46c58d8e) (w 0x2ebc57589cc8d8f 0x4e411486c7115e 0x30de3558d76941f 0x27c4636c9f71386)) (q (w 0x17cc36289a9141e 0x9ec59383f30c02 0x9c41d1827914ae 0x1a3415183410686) (w 0x26ac1708015003a 0x287c2c685ed01d6 0x32f42ba85ab08fe 0x8c444a427b80da)))))))) (q (q (q (q (q (q (q (w 0x122c27e49a98442 0x1d1c011880f048a 0xe943c186c50542 0x10a41fc83fd0742) (w 0x17d40df81b90aea 0x1f4c3e687d50c0a 0x6fe01f80d5020e 0x9ec30285af07e5)) (q (w 0x30c449806d197a 0x19945b1406d8036 0x724706898f034e 0x26443688215047e) (w 0x32f413c87ad1206 0x25ac47087850eda 0x11fc07588bf1332 0x16be13885750b56))) (q (q (w 0x34ea3c1c5cf139d 0x163c02984b314f2 0x25d23d6c5750b56 0x203a507c8bd1a82) (w 0x1ec49c4335866a 0x63c0c582630ba2 0x10ac486821f1a5a 0xecc1cc837b072a)) (q (w 0xe3a593c05d0eda 0xfc2650c24305da 0x32c633c89a505f2 0x1f8600f84570fc1) (w 0x2dcc31d860b042d 0x19a458e83c70b9e 0x253c65e88ff0f22 0x257420d88bb159a)))) (q (q (q (w 0x132a696c05d0186 0x35062e785650d62 0xe3c6b0c2f90dbd 0x2c7a6c9c249130a) (w 0x36de119818d0b9e 0x383625984851425 0xa9c71ac0c50fb1 0xbde4d582ed05ee)) (q (w 0x10e271dc45716b1 0x17d41f84e3d86c2 0x2b144028a129c83 0x2bfa402c2a3101e) (w 0x25fa562ca19142e 0x1c82721cb1f1526 0x391619b82a5062e 0x1a9438486651ae9))) (q (q (w 0x2f445018a0b1c8f 0x39143e28e431c93 0x1d1c370836d1026 0x12c411d85dd0be6) (w 0x311425784851af2 0x15d41248243180e 0x1f4c23f85090bda 0x392e3ea889110ea)) (q (w 0xc4c0dd81b703b9 0x2c0c40983f1062a 0x364c71187bf0e3a 0xdb43ce8c45130a) (w 0xe341c78e0d0e86 0x21d441288031c96 0x1f543e687cb0fa6 0x164c28489ab0fd2))))) (q (q (q (q (w 0x15d42d5803f0b22 0x18f448741b7943e 0xfcc06089ef0377 0xe341c582490f3a) (w 0xfce2f6836f0296 0x1f4440288231c81 0x1e74650830b0846 0xe3c15182a706da)) (q (w 0x6dc1238019071a 0xfcc01f85091356 0x15d42c885930b56 0x118a0dbc97b143e) (w 0x2174408883d0902 0xfce284860710b6 0x120424288210475 0x20dc24584468f3b))) (q (q (w 0x1d1c3ce846315fe 0xfce28483f30f2e 0x12043ce88210d21 0x30c0db801a888f) (w 0x1f640fa8428836f 0x1fc40782a50802 0x1a464d587d30f9a 0x1a3c34883fb07a1)) (q (w 0x177c3a38e110476 0x3dc3e985750bba 0x90c124810b1356 0x25da410c387070a) (w 0x1d1c3bd8e491a1e 0x11fc2ba84851c22 0x2fac34848238f76 0x2a3c50046919356)))) (q (q (q (w 0x20f64f788cb138a 0x27dc2b385cf0cb9 0x216e45789cd11a6 0x273a42ecc9d1079) (w 0x21744fc88d5151e 0x10a40f281f510b6 0x1d1c34a877b0532 0x23bc114883c90bb)) (q (w 0x216a41ec9ef1196 0x2ee446989f70462 0x2a4c41e4aff8682 0x273c1148a8e907b) (w 0x20f44fc88d511f2 0xf440e8842915fe 0xfec382885d0e76 0x208c5d0869105ae))) (q (q (w 0xe1c410860709ae 0x15d41248243070a 0x3dc08587e90212 0xfc6bd888110c2) (w 0x1efc3dd85ed1356 0x208e06089769043 0x282c547c6a51aed 0x208c5018bd11773)) (q (w 0xdb403f82a104e2 0x177442848238f76 0x208c1c4874707b2 0x11fc2ba84851c22) (w 0x3dc08587d31af6 0x25fa411c7bb0bda 0x20f44c04d0f8f7e 0x208c3df87bb1a1e)))))) (q (q (q (q (q (w 0x208e2f689ab0212 0x2d5c33c8d611349 0x35ec43a88211046 0x1eec2c689ab007e) (w 0x137421048218f7e 0x218408487bb1042 0x10864d5803f1af6 0x12fc383829f0e41)) (q (w 0x2144287850305ae 0x1e4c2ee87c50c0e 0x12042428e110e8e 0x220443081090aea) (w 0x20861c2858d1122 0x20343a3848b0475 0x1e4e2ba86010f26 0x208e4658d4d11dd))) (q (q (w 0x1972663ccc71675 0x3044c04d0f8466 0x1e4c6a6c7c51046 0x3ac1c288211ac3) (w 0x42c07b87d30212 0x17b44d58d7b1122 0xcfc19b880e9c83 0x392e28786e09c93)) (q (w 0xa146dd82cf0e42 0x36ee3e28e490542 0x393630085f31099 0x36ec1b68bc50711) (w 0x384450984b51c9a 0x1f342ba8481090a 0x35ec448888110ea 0x3dc08587cb1006)))) (q (q (q (w 0xcd619e8334896b 0x9c44bc8a8f12fd 0x1f644bb83350542 0x1edc406848b1426) (w 0x15d41b68d4d0c02 0x22443e6847f0212 0x42c3e588031af6 0x390425a85ed01ee)) (q (w 0x12d46b080eb1356 0x1f4c08480eb1c82 0x35ec448810b01ee 0x31d225ac5ed1356) (w 0x19e44d286d10f3e 0x10844bd84b50492 0x108601f85ed0b1a 0x12d64f7861f11dd))) (q (q (w 0x1da45c48e1311ed 0x2e643df8e43096a 0x12bc70887470ef6 0x18061c281090aea) (w 0x2bfc1e881d10851 0xfec42e883d0e76 0x270c30f88e683a3 0x1b8c3588682901b)) (q (w 0x27dc30f88f6907b 0x74425a880d107a 0x35044e741d18482 0x27e446a8a0317a2) (w 0x1a4416b870503a2 0x180462284d71742 0x4241218385070e 0x42c07b87e908fe))))) (q (q (q (q (w 0x26ac01f8d7b1102 0x15d4210858f08a2 0x1a420e8c7bf0f76 0xdb41c1807f05f6) (w 0xd9225ac9ab0fa6 0xe2421183e307b2 0x142c2868ba1096a 0x7447068c4509ae)) (q (w 0xfc3e588030fd2 0x163c4d580f70216 0x2a4a0e8c5750842 0x27f45088a0d0c3e) (w 0x4240e889f311e6 0x178a0e8c7bf0f76 0x122c214897d03ae 0xb3c3ec828503ea))) (q (q (w 0x1fc36f82a70542 0x1d0c1b683830cea 0x21d43e987e90e7e 0x26ac01f87cb1006) (w 0x3121b2c24918ca 0x203c3ec8d91062a 0xa9c1508df1012e 0x108c21283e307b2)) (q (w 0x117463283650712 0x1efc0e8824908ae 0x21d442381090f76 0xfc3e687df1af6) (w 0x163c4d5810b01ee 0x15d450f85ab0842 0x1b84722880e812f 0x1d1c3be87810f8a)))) (q (q (q (w 0x12c47088453109a 0x90c2ba84810966 0x36dc4c741d1870a 0x25d21b2c9ef1196) (w 0x16a42c48be11a82 0x163c22885ab08fe 0x25bc4bf80530aea 0xc44152805306ca)) (q (w 0x1cec4078beb0d2a 0x4e43e287a10efe 0x2e84285897b0f9a 0xfc2c78c4509ae) (w 0x15d42d589ab143e 0x203c38087208623 0x187c46f43659c92 0x26043b48a4b12ea))) (q (q (w 0xc443db88230707 0x3ac121838703a2 0x21d408580f70f9a 0x26ac01f8d7b1122) (w 0x287c2d584210b1e 0x42404b897b0aea 0xc441ef8bea884b 0x311426b8ba112f6)) (q (w 0x26ac50f803f0b1e 0x12d63e285750b56 0xa8425a83eb05f5 0x3834622850d0a16) (w 0x16ac01f87cb1006 0x15d42c789ab143e 0xcd43ec42fb8f8a 0xc4425a83df0546))))))) (q (q (q (q (q (q (w 0x200c706897b0f9a 0xfc2c789ab0f96 0x1f142ba85ab143e 0x84c054431185f6) (w 0xb3c19e81a1080e 0x1fa417d831105a2 0x1fdc3f787e31062 0x311426d84d70f9a)) (q (w 0xfc3e588031c1a 0x15d42c78a1f0b56 0x1edc1c140a99356 0x3ac21289770152) (w 0x42c01f8d7b1122 0x16ac21089ab01ee 0x42404b8575143e 0x25d46db896a8153))) (q (q (w 0x1eb445f4213917a 0xa9c029821285f7 0x2a4109c2490cd2 0x3ac09c84210b1e) (w 0x287c2ba85ab012e 0xa8a188c1b70186 0x203c19a830b0fb2 0x38a219ec9ab0f9a)) (q (w 0x78419e838387be 0x3dc08587c50622 0x26ac01f8d7b1122 0x115c124809712f6) (w 0x16ac210858f0152 0x15d406181b7143e 0x15d4109858e83c3 0x6dc0758a1f0272)))) (q (q (q (w 0x1f6450942138186 0x1c741a28c8b0623 0x92422b81e10426 0x10842c780970152) (w 0x16ac01f87cb1006 0x15d408580f7143e 0x25e0db80c31356 0x2a62f6806d1b65)) (q (w 0x75e21481d70385 0x9546de83e705e6 0xf6c5f541e183d6 0x3140ec842907ce) (w 0x26ac15382a10fb2 0x66c0e141d983d6 0x2e840ec842300fe 0x311426b85010a1a))) (q (q (w 0x1ff44e581e11c1a 0x1f4c00181eb1006 0x7c08687e90f96 0x30c4d580a90b1e) (w 0x1efc3dd841b012e 0x16ac01f81b701aa 0x25820ecca1f0aea 0x14bc24581dd1252)) (q (w 0x6d4011896912ce 0xfc06a89ab00da 0x78650f85750b56 0x84e1fd8401101d) (w 0x29c18a87d90549 0xf6c0d9880f03ba 0x1f3410981eb0852 0x66c0ed40a79356))))) (q (q (q (q (w 0x29c211807f0682 0x7842c78b1108ba 0xc0f587df1396 0x4343f487cd0fa6) (w 0x30c4d5801d048a 0x1efc3dd841b012e 0x16ac01f81b701aa 0x66e0ec8a1f0aea)) (q (w 0x106c04b806d129d 0xf9c04981d680db 0x26ac15380a70fb2 0xc42053c1eb01aa) (w 0x200c05383410d92 0x4343f487d50f96 0x163c588801f08ba 0x7640cd8c6500da))) (q (q (w 0x287c06a85ab007e 0x26ac2ba87bb0f7e 0x1b604b81b70186 0x6d4011852f03b9) (w 0x35044bb40a78372 0x22f44ba896f12fe 0x1f143d0877d1c32 0x26ac3ea889108fe)) (q (w 0x66e2ba858f08a2 0x6d624284b30fc1 0x2e8442882d90e41 0x311426b84db0a02) (w 0x163c0cd87b7036a 0xbd41bb8407014e 0x36f416882cf05e2 0x20c43fe89cb04aa)))) (q (q (q (w 0x1f543e687d30006 0x26ac00e810d0fd2 0x15d42d5803f01aa 0x337464a40a7943e) (w 0x253a0ebc8930bda 0x18144c081d9941e 0x3ac44981d703b7 0x26040ec896a83af)) (q (w 0xf8440741d981d6 0x3140ea81c307de 0xa843ec827503d2 0x7564d587cd054e) (w 0x7863bf83e10f41 0x1f3440783ef0335 0x66e0f087b71356 0x7840cd82cf0679))) (q (q (w 0x14345d081d903aa 0x272c26b85010a16 0x4343f48003188a 0x75c2c7801f036a) (w 0xfc06a89ab014e 0x29e50f85750b56 0x3ac4d581db0219 0x287c2ba85ab007e)) (q (w 0x1e64631410d9126 0x29c2f6810d047e 0x30c5078d2c821b 0x163c4b581b701d6) (w 0x25c0538575021a 0x66e06181b700da 0x261c4c88a791089 0x7564c688bf132e)))))) (q (q (q (q (q (w 0x259c58e894912c1 0x25d20ebc45112ba 0x76645e8451140e 0x122c3308a4f09d1) (w 0x66c4c087b703b2 0x1f543e980031396 0x4342c7801f08ba 0x11fc01f80a70cd2)) (q (w 0x15d450f80d50b56 0x25c0db80c31356 0x135c4ed406d80da 0xc4c18a81dc812f) (w 0xc3c18681dc814f 0xa92053c0a70542 0xcf4150410d9c6a 0x25a0cdc9ab17d6))) (q (q (w 0x33fc4d28ba10f3e 0x42c084858d1342 0x4320dbcd7b10c2 0x7a40ee410d9356) (w 0x2ecc3ec831b063a 0x6745d08beb054a 0x26ac3e6880f09c2 0x76e3c0874683b3)) (q (w 0x121427488090509 0x8ec4b241e98902 0x164c12485091af2 0xdac3628a910b22) (w 0x12fa0f5c4850aea 0xfe42818b010536 0x1d1c2ee88510c0e 0xdac2ba82491c22)))) (q (q (q (w 0x203a13ac58d10c2 0xf6416cc2a104e6 0xdac1c4842307c6 0x9cc18c831e861f) (w 0x1e0411c807f07fa 0x163c3a384531af2 0x1c0c0f582751c22 0x15d43628481090a)) (q (w 0x33ec3ea88810fa6 0x9d6121824906d6 0x16442c985091889 0xc6613c8d6c862b) (w 0x2e8426b8097075d 0x9d418a8319063b 0x33ec18782490486 0xdac36287bb0f7e))) (q (q (w 0x1f5443087cd0aea 0xc3e124882084eb 0xdde2ee83c510a1 0x282c66d877513d1) (w 0x19a45ac8cb10d7a 0xddc3a3865f1c22 0x1f1438c830f0712 0x11fc4d5858d1c9a)) (q (w 0x22442ba836b0d8a 0x121424084af104a 0xf14407430f8212 0xe243a3827305da) (w 0x74411d82a3054e 0xc3c2c78b110966 0xdac362848503d6 0x21d43e987cd0aea))))) (q (q (q (q (w 0x26ac13a87d51122 0x2a44124831483a3 0x63431e8a7a83d7 0x8b421b430f8466) (w 0xc3e18788b30776 0x14c18780c113f1 0x4c41fb837f0ade 0xeec58788b4861f)) (q (w 0x8cc21c43af9166 0xf846d6890c87c3 0xc3c19883e1875e 0x2e8409883f71362) (w 0x1e4c3e280971046 0xdac362837f0bda 0x1f5444888610fa6 0x7ac08480eb04ea))) (q (q (w 0x15d406189ab03a2 0xf844d8430f8492 0xb5c055810d0662 0x224436287c506ca) (w 0x1fdc10787e30faa 0xd961fb89ab0f9a 0x1dfc34a831b0471 0x4c41b287a10e76)) (q (w 0x142c2868ba104f2 0x163c62284d70a02 0x9241218387061e 0x1b141bf81510272) (w 0x7ac084827506d6 0x26ac0a6815303a2 0xa82187c5750186 0xc721b2ccdb1c92)))) (q (q (q (w 0x1f343e2836504f2 0xc763ea889110c2 0xfac3a3819b0475 0x1b1418e879507be) (w 0x66e4d587d306d6 0x104c48c8bed11ad 0x187c46b431d8872 0x24321b2c4131232)) (q (w 0x10e418e83650826 0x1c8419883af14a2 0x1c641e287470cd6 0x19a43e289b107e2) (w 0xf7c19e82d8863b 0x14b429782f7063a 0x2bdc2c78ba11b22 0xc3c1c4819b036e))) (q (q (w 0x7ac0758109041e 0x1fdc412827503a2 0x1f543e688471122 0x5440a680c31356) (w 0xdac362837f02a6 0x91c548419b8aea 0x66e0cd81b78216 0x74623f8b891771)) (q (w 0x27ba0ddc1bb187a 0x1dec0dd89f703a2 0x1c8413883a30e8e 0x163c25984b1054a) (w 0xb4c17a87070046 0x15d412a8dbd059e 0x1ff43ea888102a2 0x5343e9823b0902))))))))) (q (q (q (q (q (q (q (w 0x8a0ddc48502a6 0x12cc1d1858f0d8a 0x1d1a0f5c2a70542 0x2541d181c30bc2) (w 0x163c25984530546 0x108c1a084270152 0x1f7c0a8841b0f7e 0x1f4c11d87cd0fde)) (q (w 0x12040dd81eb090a 0x16ac0cd801b05c2 0x1b450f814d02a6 0x2562ba80c31356) (w 0x27cc4b1842b1325 0x1e04274420f919e 0x163c1b884530e8e 0xcdc1078023101e))) (q (q (w 0x22443e680950f8a 0x12143e9823b0faa 0x12040dd81eb0662 0x16ac0cd801b05c2) (w 0x1b450f814d02a6 0x2562ba80c31356 0x25419d833f0f89 0x6c17081bb03d6)) (q (w 0x54c3ea88910336 0x287c0a680c31356 0x15d403685ab0902 0x1d1c3be8e18812b) (w 0x12cc5fe83a30d8a 0x8ec04a86050b1e 0x1ff40cd801b05c2 0x30c4d5814d0fa6)))) (q (q (q (w 0x16ac2428a1f02a6 0x8a04ac57500da 0x25422b8b11014a 0x54c0a689ab0902) (w 0x66c00d80c305c2 0x1b450f85750b56 0x1c840df87c4812b 0x14b462286e10b1e)) (q (w 0x9e45d08d9109ae 0x211c2ba82550542 0x1ff43ea889110ea 0x6ee0a9814d0fa6) (w 0x68c3ec82010385 0x311426b84db179e 0x5442ba81bf0b1e 0x54c0a687cd0fde))) (q (q (w 0x173c4dc41a39356 0x62c69d83b312ba 0x4340f282fb09ee 0x14c2c78c450a02) (w 0x2ac011868b04f2 0x54409c8ba1179e 0xb8407585750b56 0x54c0a687cd0fc6)) (q (w 0x1c82055c9ab143e 0x1f1405585290a5a 0xbc417a82f30346 0x5340a987d51122) (w 0x6ec16982cf05a2 0x287c2ba85ab05c2 0x21443a340ab9356 0xe8c5d0823b09c2))))) (q (q (q (q (w 0xb4405582a104f2 0xb842ba85ab0376 0x26ac0a687d30faa 0x1f12055ca1f02a6) (w 0x2a2086c341068a 0x16ac0cd841b0f7e 0x68e0368a1f0aea 0x68c4498e2b09ed)) (q (w 0x135c622858f0bda 0xcc408687d9179e 0x66c00d81510156 0x1f5444885750b56) (w 0x54c06189ab029a 0x2ae04a806d143e 0xb3c3d0870513e9 0xcd4150825505e2))) (q (q (w 0x2f3c0f082790fb2 0x135c26e850b1742 0x1edc302858f188a 0x66c00d82e10156) (w 0x22043e685750b56 0x5343e987fd0faa 0x287c0a980c31356 0x10a2055c09500da)) (q (w 0x1cfc1d085e30366 0x76a0d1c3190402 0x1f14380880f06e2 0x91401184e90346) (w 0xa8436184fb0fb2 0x9e45f986610ade 0x1f5444887cd1742 0xc7c40741a39356)))) (q (q (q (w 0x6ce1b883a10746 0x216c3638d591175 0x2cc1a7832e8377 0x2cac48284170e1e) (w 0x3c6ec800d03ae 0x182c30d8d7d0012 0x2bac45840b380ba 0x4e45e989cf11aa)) (q (w 0x186c0598bfe83b7 0x149c23f81bb0c16 0x7ae2ba85ab0916 0x33a2107c66903b6) (w 0x804107825598da 0xe9c214827103ca 0x21441e583c5077e 0x1f5423f81510ef6))) (q (q (w 0x13840a689ab02a6 0x83e2ba85ab0a5a 0x80440783db0851 0xa843ec8273074a) (w 0x83c3a3866f054e 0x138c3e680eb0366 0x2ac0d1852f0a5a 0x1efc0a68153012a)) (q (w 0x6c17081bf0b1e 0x26ac50f85ab0336 0x6fe2ba806d0186 0x1f641d282010851) (w 0x9141f38e330542 0x54c0a689ab037e 0x66c00d80c305c2 0x1b450f85750b56)))))) (q (q (q (q (q (w 0x1f720dfc0ab012a 0x2572100c1db1556 0x17b43bd820111ea 0x19c4336858f0e8e) (w 0x26ac2ba87d9054e 0x312100c0eb143e 0x25a2062c1bd0372 0x13dc0c583b31a5a)) (q (w 0x3ac09c80c305f6 0x287c2d5819b0036 0x14c2ba806d0b1e 0x5441e389b08373) (w 0x287c2ba85ab0336 0x13344cd41bd80da 0x196c32c860b0c36 0x29444c6420f80ba))) (q (q (w 0x290c0de820f1192 0x19c415380530372 0x804062858f08a2 0x1f1439086d70366) (w 0x14a4296852f037e 0x5440d1852709c6 0x66c00d82e108fe 0x22443e685750b56)) (q (w 0x30c4d581530faa 0x2540368a1f029a 0x1c145f940c58156 0x68e3ea88811742) (w 0x6ec4d48a571175 0x2cc4d488d28373 0x76c3c281b903d6 0x122c293866908fe)))) (q (q (q (w 0x19e412a85750b56 0xdc41d382710532 0x14b4634807f077e 0xccc0d184d709c6) (w 0x11fc0a887bf083e 0x16ac0cd801b01d6 0x25443a87d30aea 0x2244062810d0156)) (q (w 0x30c4d581530faa 0x1fe0368a1f029a 0xe9c059c3cb0e8d 0xdc414c866f0373) (w 0x35f45938d2c8377 0x76c305861b03be 0x4e406185a90b12 0x66c00d80eb02a2))) (q (q (w 0x1b450f85750b56 0x257459389f8837f 0x6f20f5c8c9131a 0x6c07581eb037e) (w 0x5442ba85ab0336 0x30c0368a1f0272 0x1f720dec5890b52 0x19e42f682411876)) (q (w 0x7ac0ed81bd0b1e 0x1c745f98ba10a4e 0x43403f87c50e36 0x16a42c480c50662) (w 0x6c07581510272 0x22442ba85ab0336 0x30c4d581530faa 0x2540368a1f029a))))) (q (q (q (q (w 0x5bc3d0407f8156 0xad4150877d0ce2 0x3162d58ba104f2 0x19c413981e1101d) (w 0x43615382a5048a 0x29440eb83b30315 0x233435c88d282df 0x434029816f1186)) (q (w 0x314271848b03aa 0x54409c85a90b12 0x1f3407585ab08fe 0x26ac50f8153029a) (w 0x163c2288be90cd2 0x3162ba82e10c0a 0x4365d08c830345 0x75a0b7c20b1169))) (q (q (w 0x23220deca510832 0x122c0ea81bd02de 0x11440628331021a 0x1eec3db86050b1e) (w 0x254055866900fe 0x6c170847f02a2 0x5342ba85ab0336 0x26ac0368a1f02a6)) (q (w 0xd0c054407f8186 0x7c2c7868d0836 0x16ac0cd801b00fe 0x2562ba806d143e) (w 0x2a60f58e0f0fb9 0x162448980951126 0x54409c80c30b52 0x1a34198810701d6)))) (q (q (q (w 0x1fc00f858f0bda 0x287c2d5819b0036 0x205204ac57500da 0x1d1c42a877f1b7e) (w 0x17cc20e84e9103e 0x12fc28180951c9a 0x163c34689ab0902 0x1b1413c8273003e)) (q (w 0x7400a82a30746 0x16ac0cd801b00fe 0x2562ba806d143e 0xd0c13d87dd1bbd) (w 0x2ae2ba85ab08fe 0x2ac4498d571929 0x41c0a880c3012a 0x9e4138868d0662))) (q (q (w 0x17b400e80150546 0x6c03f801f0b1e 0x1b450f85ab0336 0xd041fa40958aea) (w 0x20ac42b83d10aa2 0x249443a88730bbe 0x1c7c17786df18b6 0x2a7c3f9816a8157)) (q (w 0x2ac0b886cb0f3e 0x15d42c78481097e 0x9ec53040ab85de 0x31405489b0818b) (w 0x4e42d485891226 0x17b419880eb143e 0x257462789568153 0x224c64a8a51194e))))))) (q (q (q (q (q (q (w 0x2ac05486d3018a 0x38dc11f8b570e76 0xe8c2f686c5012a 0x9c413983a504f2) (w 0x41c151858f0662 0x5400f801d0d1a 0x16ac0cd801b00fe 0x1b450f815102a6)) (q (w 0x1b606189ab0aea 0x7a41b782d7088d 0x25ec22985751af2 0x1b146bc407f9356) (w 0x15d403f836b029a 0x1fe229803f1356 0x26644c78a93132d 0x2a65c4897e812b))) (q (q (w 0x9cc055c9771302 0x1d1c3bd8781101e 0x38441c287bd0f9a 0x139c2f7859101aa) (w 0xa94153824300fe 0xfc4d584590966 0x1fe2ba8a1f0b56 0x3164fe80c11421)) (q (w 0x164c2f68d7b0a82 0xfc4d5807f0b1e 0x15d42d58481143e 0x111c5e2838a80ff) (w 0x15d43ce8d7906de 0x1b141b5897a820f 0x35ec0838592821b 0x15d42f785f70a82)))) (q (q (q (w 0x1dec05541078902 0x200c50983850e8e 0x2ae4d580d50f96 0x1d1c10687810669) (w 0x1ef4055836b02a2 0x1f2c3e686510fea 0x12cc25884531af2 0x163c06a810b1c22)) (q (w 0x1f0408681070b22 0xfc58289ab00fe 0x15d450b8a1f0b56 0x301c713407f8f72) (w 0x2b1411d40ab988a 0xfc41e286c50e8e 0x210441f82431056 0xdbc231838b071a))) (q (q (w 0x25ec40240018002 0xe34151836d0616 0x2ac12381b71942 0x1f040008c45180e) (w 0xfc58289ab0b1a 0x1fc50f85750b56 0xa12000c5f70bde 0xe140d082a1014e)) (q (w 0xf2c0ee40a786da 0x29c3a38851079e 0x1f343f787e90c9e 0x26ac06a87cb1006) (w 0x271461b89fa814f 0x2ac64e8b9e8157 0x392c13887211716 0x21441e582d11602))))) (q (q (q (q (w 0x29c1b587470ef6 0x14a4296852f0476 0x1f4c2f6847f1432 0x16ac01f80d510ea) (w 0xcd418840a79356 0x200c3e6836d070a 0x772055c9ab0f96 0x21441e783cb0c9e)) (q (w 0x8ec3f480ab0e8e 0x2ae4d580d50fa6 0x21441bb83cb16f9 0x8ec055836b0e8e) (w 0x150450c852f014e 0x42c6bd87d3018a 0x17bc000859301aa 0xfc58289ab0bda))) (q (q (w 0x1fc50f85750b56 0x2f4c05489768003 0x1a3c1c287470ef6 0x7dc3ec82a5054e) (w 0x15d44d587e9039e 0x1ef408580d5007e 0x184c32480ae814f 0x69c1eb81c906fa)) (q (w 0x263c3c284390232 0x17450088ef121e 0x2ae3248bfe8153 0x2ebc47b87a90c26) (w 0x2a43b487851712 0x3c0068884815f 0x133c2aa86430012 0x273c50a8a030d62)))) (q (q (q (w 0x14c1fb80af17a6 0x29c0a8856f0262 0x1144075847f160a 0x1f0426b8ba109fe) (w 0x140432881e50f7a 0x16ac01f810b188a 0x287c2c880d500fe 0x42ba858f1356)) (q (w 0x29e02e80c300da 0x1fa40e78ab917a5 0x2ac2062c7bd1356 0x4c41fb80af0872) (w 0x29c19880c502a2 0x19443e087bd03ca 0x135c27f85011742 0x3ac06a810b188a))) (q (q (w 0x26ac00085910b1e 0x15d42d5803f160a 0x30c036807f143e 0x1b2000c06d0f72) (w 0x89c47c407f8f82 0x13dc1d9843d16f6 0xa8c2ba8db30b5e 0x5400e82a70662)) (q (w 0x163406187bd05c2 0x17b403f80010036 0x1fe03685fb0bf2 0x31140f685010ca1) (w 0x3544d581b50fd2 0x265a053c03f003e 0x259a057c98f03a2 0x63c1d9895f03a2)))))) (q (q (q (q (q (w 0x4e407580af09ee 0xe8c0f287470ef6 0x13f45fe865104e2 0x285c25984b10ba2) (w 0x19342d48589095e 0x1f4c3fe87d50f82 0x29c01f89ab01aa 0x163c2d5801f05c2)) (q (w 0x6c03f8a1f0aea 0x2be061806d0002 0x2f3c32882030fb1 0x26ac62284d70a02) (w 0x1ef43dc80ae818b 0xfc17080a7018a 0x3542c785ab003e 0x1b40618575143e))) (q (q (w 0x603f80010036 0x20946c987bf07e1 0xdb43ea87cd10ea 0x17e422f82f906de) (w 0x26141c6838f0bee 0x2c144d585910b26 0x1ef436f407f8492 0x16344d089a505f2)) (q (w 0x26ac6bd88750bee 0x16ac50f803f00fe 0x1b2450940a78aea 0x1c343da40af854e) (w 0x2843a480091442 0x89c0e38ac90f4e 0x1e1445e88df12fe 0x7740cb898100ba)))) (q (q (q (w 0xb44167840712d6 0x37c42ed86d105d2 0x364405e84e91916 0x2ec0fb86510a52) (w 0x31943f480af0fb2 0x20c443a88470492 0xfc3e588030f9a 0x30c414740af9356)) (q (w 0x1dd43558d7700f6 0x240c4c887850316 0x26644cb8b070772 0x1405040bd917e) (w 0x69c0f181c7016a 0x2b241ab834d05ce 0x2444478841318b2 0x2ffa062c05d186e))) (q (q (w 0x23dc5f686130c4e 0x5be2098db482d7 0xcd20cdc9c7120e 0x23320d0c2a119b6) (w 0x5ac0cd80c5186e 0x2f6c61b8a0a818b 0x68413880c5142a 0x79410680bb017a)) (q (w 0x2e846c885270ca2 0xdac0a88af70712 0x4e41bf8669015e 0x211c075847f160a) (w 0x26ac3e687f71af6 0x1fc08580f70f82 0x31942d58a1f007e 0x163c22e8b110492))))) (q (q (q (q (w 0x15d4061806d014e 0x1ee403687bd0002 0x1f041fa407f80da 0x5441d280d907a2) (w 0x1fb4400882b050a 0x31a462d886d10ea 0x1ef4177830b007e 0xa8c3a1873b0cc2)) (q (w 0x741718e37047e 0x17dc2fd82e1002a 0x403680c30bde 0x16ac50f807f0036) (w 0x388c0e140a78aea 0x1d1c3c081d90126 0x198436483cd033a 0x14a46c884e90a9e))) (q (q (w 0x1fa44e581ed0ca2 0x216442380030fa6 0x24e4d5803f0faa 0x23fa057c2d512a1) (w 0x2f64b0896702de 0x30d45e940c5990e 0x6cc19880af018a 0x2642062c15106d2)) (q (w 0x3664cb8b07186e 0x2f40b5c3b30729 0x282c61b89ce817b 0x13dc05ec0bd142a) (w 0x6ec152827101b2 0x19bc062874710a2 0x19a42ba8241048a 0xecc21d40c582a2)))) (q (q (q (w 0x17405e826b1442 0xd1c06c82e909ee 0xa8c198830b04e2 0x80c3ec80c5054e) (w 0x14b4297865103ca 0x12446c884e109c6 0x211c23f80eb0cd2 0xfc3e6881b0faa)) (q (w 0x24c0a887c11356 0x163c22f845d05c2 0x3542d580a71622 0x1b4000807f0036) (w 0x2f650f85750186 0x2d43a48dab0019 0x104c5298b3b0a76 0x1744b4896711fe))) (q (q (w 0x178c27b819702d6 0x2ec1b4873f015e 0xc243ec83a70482 0x176c37e831b0542) (w 0x2fcc13c81a30ade 0x2f450c86c9056a 0x4e4075809302a2 0x117403687c11622)) (q (w 0x163c22f87d505c2 0x16ac01f8001014e 0x35406189ab0aea 0x1ef403f801b143e) (w 0x603687b900da 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92364815900713),(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(17,2150165700526935801809428260470790),(24,574473094970082794893888102536),(30,8412530502476195242009),(34,7969822190145161560199),(46,235),(55,178283314408939000453610389508),(57,65288783381669163635449991),(67,454910297179234340),(68,135802035544228),(74,8117432151737895780416),(75,12839492374438441771036),(81,887303695062114436),(82,7181475908),(84,344403642459951619849675597500991506989084),(85,1080983771027857520),(88,38884340957047103400135936313234882695),(89,441397847687389234),(96,16980418780),(97,92364815900697),(100,454899300049461268),(111,7969822190145161552008),(113,47834259185683),(114,139625333820366856),(115,105014568083509),(116,968373436022988947),(124,14942159953224739758086),(131,1382790498649790684009870206999104276272685062),(134,7181320245),(136,119989023840511190087385094),(139,65289927318509556509859976),(140,1085496166010273969),(149,117110337872019),(152,463904850171043881),(154,954848893111279751),(155,35893456234921920675547322936431018116),(170,15453999626671632325746908029262159878),(176,247725469846462489),(177,116561118240852),(179,7896021713497137275014),(181,869294244891926676),(182,869283249305419806),(184,563005484866117705),(207,139104395632813),(210,64987179224159200287596694),(219,382836208453361669),(220,3615931166055800913958),(224,139104597287117),(229,37887561966790434609303714521077227668),(239,981897982156210240),(248,391848903789715476),(252,711647912471830561),(260,9076883582632884445361),(264,15100370974),(265,14610298723676822274079),(267,8634058124478226268212),(269,139102919237789),(270,54710129053215347442876561),(284,1182075622925584638699248678375628351238979588),(286,544758907139085352214967066772),(287,486444287844851717),(296,88255311515560969450618884),(297,247607956756593339174915981316),(320,10846928735012546469894),(321,10847144907794660253702),(322,10847144912193109417990),(324,8892371100948759969961),(334,1085495069048963248),(340,22542538678277),(343,3800484190580187258921),(365,307041168638452088749129302044),(370,391830761847857172),(394,2028451434957481487536541967368196),(404,74357498236005667501834374),(405,5111771402567281864138860839272596),(421,1053948428160475281),(426,981902380337037398),(433,328789163828871193),(435,3800308532600386084889),(443,1837536825943236669),(449,68723436593188),(458,101167217803412),(461,1031423831812808851),(463,9334921797192333394068),(484,454903699236519941),(505,79327752317018450845533381432954128795916466720571396),(517,1053948428495978655),(519,60480052568134),(543,80273342496835),(548,108311694327940),(549,109411205955716),(550,116008275722372),(551,124804368744580),(554,508962288800735305),(560,11953868503918762827780),(562,11953940565911115702276),(572,74357830308926942525276326),(573,40546200519853740955700543665076764820),(574,1026937276964839556),(583,12027664488512367419398),(585,56631627382820),(596,963883583378350214),(597,1035941177416278150),(598,1035945575865442438),(608,463918594066292761),(609,64382716354892530093203609),(620,59380540940356),(623,4501419935184131186747),(626,463901000940683272),(628,15053020595190753755202),(630,112709740839044),(632,1012666085185398941849200246788),(633,113809252466820),(635,869278299288141848),(636,120406322233476),(637,454917444139106381),(642,463926292258414633),(643,1085494517548261552),(654,5132068672588564677004815451725906),(661,56631426162767),(672,123314344747336099095494722),(674,8634058124478226407589),(677,508946894630821896),(678,1080973868241920017),(695,463901001410486280),(717,1139516820744765464),(719,990910679573102740),(723,34088551882774),(730,17613609726801645310645872814238875652),(760,1085494517548261569),(817,1031441426146336915),(819,15436906723),(830,68009936535594184767242373),(833,1062977070777794724),(836,391843406298685460),(841,495452590638293065),(848,1071984270166769830),(863,123708480487454),(864,927837191354343567),(870,139104597319837),(871,76169742915970285777748092),(876,139105000153324),(877,563005485335814217),(878,4612235513113438691357),(879,13429788193594314162220),(889,73752924623204367514050724),(891,1080994217999302828),(892,1135039063399170220),(893,1135037413527748780),(895,508963389319012425),(898,1648379043718479918),(907,1080995317645164718),(961,9298172442373052661832),(967,74357940935341591244529842),(981,16980476124),(983,382838957366747161),(995,1751936540138848260),(996,76168082578372321199407124),(997,1769950938648330244),(998,1787965337157812228),(999,8412616103304641421340),(1000,1751958533056086060),(1001,1823994134176776196),(1002,1842008532686258180),(1003,486444291267928132),(1006,123707138146334),(1011,118210385412126),(1016,604183655912936430039030988932),(1021,3252517),(1023,3350821),(1027,2089330846582459044890558647549956),(1029,1769972931565568044),(1031,1783483730447679532),(1032,14352044320389790793794),(1033,1819512527466643500),(1035,16980476085),(1036,802214465302631324410425114628),(1038,3350833),(1039,14499618272979467206722),(1043,131952670416936),(1044,72846340934460285912662212),(1045,3350845),(1046,65289853472986468395065491),(1049,32038895686789422668677150),(1050,138553565610014),(1052,139104396026043),(1053,3252549),(1060,990910129817165977),(1061,1022440824767094985),(1062,14610298737421724516418),(1063,1139511872942645421),(1065,2271892347914856037619194541916176),(1071,138550545489972),(1073,8892362091552025682056),(1074,3187055),(1075,123707943551006),(1076,80273342496875),(1077,756685010740740136),(1079,1026900988382969956),(1083,900800198816596040),(1086,954843394345042004),(1089,864771401797632064),(1090,1134987379439861884),(1091,1080944183911415920),(1092,963850593599782998),(1093,80273342496822),(1099,132504104460433),(1104,657604719426961424),(1110,463918594066292758),(1115,1013430876934627488),(1120,684627416702812184),(1128,139104060448925),(1132,8449622216635707965641),(1138,9335137989218249908424),(1149,65289410611503914898604180),(1154,711649014467035166),(1162,56630687752199),(1165,8302025743848468652185),(1166,1139529467276435661),(1167,8892344074404737130656),(1168,8892362086054467592393),(1169,1035908187637710950),(1171,9298244508218461790415),(1173,14647012062339038109700),(1174,869295893689606193),(1175,81917307691044),(1176,9335165015761668710568),(1180,1008886589873487968),(1194,810728206269186100),(1206,8633945520741767520421),(1218,486444288650321940),(1226,56631426015279),(1230,391848905400557599),(1232,486444289657053225),(1234,454900949786730537),(1237,67),(1238,391848905400533023),(1239,128657961615495),(1240,105559559241758),(1241,47834258989081),(1242,72846082639502610793832584),(1244,8486403092793753395252),(1246,1085497268071956649),(1279,123706332741662),(1292,56630687973455),(1293,828761848581095557),(1294,828761848581169285),(1295,5839167510),(1296,128655814025388),(1297,9002880402216092639380),(1298,463909248217432086),(1299,56630687899670),(1300,14647106647829568995332),(1301,5838888982),(1302,391847256133115935),(1303,139104060408021),(1304,8302025743848535761041),(1305,1008926177124515953),(1306,7969952822025367494789),(1307,270245118056046617),(1308,292763116192899097),(1309,47833453682713),(1310,8744567407048492089396),(1311,8744711522236567945300),(1312,1139546511787262172),(1313,9297884160865784561694),(1314,68010047175512486482985096),(1315,833265447134036008),(1316,8006697660041149349940),(1317,16980541660),(1318,8117540287063797440665),(1320,869283249036984350),(1321,7121159369465303056526),(1322,8006643616846426308648),(1323,16980345013),(1324,977365238222061640),(1325,118209580007454),(1326,977365238222078024),(1327,64987179143083960426365063),(1329,8597047484457519939624),(1330,76473561187228334476247236),(1331,8006751703236677795904),(1332,73753182891143743537709225),(1333,833250047998476328),(1334,833201119059836952),(1335,74357498236005668642955430),(1336,8523368657784919367830),(1337,436895897662758932),(1338,833265441161150488),(1339,73752777004220180550230217),(1342,16980541676),(1343,137454927274174),(1344,977365237416656950),(1345,7121168378863580069916),(1346,1112523260728615060),(1347,1053948428160475305),(1348,954869236693827668),(1349,8117540287063462060180),(1350,1085473625216458912),(1352,30240126828564),(1353,139104396026076),(1354,16980476083),(1355,9297848145814540156980),(1356,833250047998459944),(1357,139104663273524),(1358,8855126288044705611828),(1359,262470492037476332793191841836),(1360,1139548161054744749),(1361,1085473625820561577),(1362,968384434159108228),(1363,828761848849703060),(1364,139104999932117),(1365,139104999932085),(1366,869295894964723865),(1367,544742282195181600853513895964),(1368,16913006689),(1369,9076901584935490994326),(1370,66498779337637093843304582),(1371,8265100717857529208985),(1373,9003038031501988372648),(1374,9335151508263737368750),(1375,9335025395928627650708),(1376,833250047327371304),(1377,574473094970082794893887996036),(1379,139104395952333),(1380,139104395829405),(1381,139102516584605),(1382,6641553030194527731764),(1383,7895931627206777421888),(1384,725165861937872960),(1385,725165861937872926),(1386,16980344941),(1387,382843355748802580),(1388,16980386005),(1389,1139548159779184797),(1390,8892402627796627202245),(1391,70730462455180858096132256),(1392,8560158544446727987336),(1393,7969862734086948462728),(1394,72845197092194933510815880),(1395,869295894964707481),(1396,7969952819276588228756),(1398,7969952814327443906713),(1399,8560320698775009566884),(1400,45633759518740),(1401,5829855722268025618455),(1402,144296839210555930888519739538871465066500),(1404,5111771407403575510474127448834244),(1405,71637414930176079903924360),(1406,32989040255012),(1408,34088551882790),(1409,454892702644117542),(1410,436895898602479645),(1411,8412616123095850721344),(1412,1085498367650955437),(1413,623994626362167588914137268428),(1414,16845750444),(1416,454914145604223049),(1417,810733700538114069),(1418,414377898519330836),(1419,623994626214584628575450038444),(1420,184665178586136593),(1421,328801260268757017),(1422,8412616116498780954676),(1423,1026930671908069430),(1424,382836208453320729),(1425,62871263824369476659413128),(1426,463901001477644326),(1428,382835108740366361),(1429,76473782548158315616444590),(1430,887253111956381721),(1431,864776896871931929),(1432,3210048751038498021398),(1433,131957302001805),(1434,7895855029175781105673),(1435,247720521641435143),(1436,7121298997547969536145),(1437,139104731644094),(1438,711616573504430103),(1439,30240126844950),(1440,138552894521374),(1441,391851654179504150),(1442,8560320698775009263749),(1443,238708374114467845),(1444,3726571094801937383449),(1445,277330607695589446404865884176),(1446,8449599696438547423365),(1447,9335025395928627650713),(1448,68009493773195773224362132),(1449,990910679572062229),(1450,9002984003701568995476),(1451,55531578957860),(1453,1085498367650930864),(1454,1053948428026118289),(1455,564567155623429272985993978004),(1456,562996688168656916),(1457,8523413684433733386406),(1458,454910296507842580),(1459,70729281750956954652770452),(1460,262468981064678267941168398340),(1461,1013416031379914909),(1462,463918595274367017),(1463,604180027954741832651149353093),(1464,8302025743848334500000),(1465,9335065929974206242976),(1466,8892384591956029997215),(1467,1182079702824601934320332160512943456423944196),(1468,1053948428026110097),(1471,68009752068147399820951688),(1472,108308674134052),(1473,101167217582213),(1474,131951596904472),(1475,7969952807730373984409),(1476,139105000104165),(1478,8855401035659521876039),(1479,463918595878494230),(1480,101167217803285),(1481,9076843046387410083975),(1482,8301904132363334844569),(1483,7969952822025031950489),(1485,1071983718196297894),(1486,124806919266468),(1488,252563344724350999821138575364),(1489,1022418282630906004),(1490,968391031027835033),(1491,1126035159524974767),(1492,1139534415280054432),(1493,8892402626148500578480),(1494,360328106927792145),(1495,1080950779504418839),(1496,53332421550148),(1497,60480052568102),(1498,70126220906302428157116551),(1499,117658348609669),(1501,56631627399206),(1502,463926292795432998),(1503,139102986281125),(1504,9335137997463043432629),(1505,9298239956233342033961),(1507,131953475952692),(1508,562996688168853533),(1509,9076870068535266418886),(1510,73752444949314401467441285),(1512,16913399873),(1513,1134993975838171159),(1514,1085473625417818272),(1515,292763115253374996),(1516,1035914782559625239),(1517,9298185943824139460677),(1518,8301719428147119054872),(1519,9002880402216092672153),(1521,436895895045480456),(1522,6789217026189180969028),(1523,1080994217999442085),(1524,68726255427661),(1525,2150190453584585897409895756611588),(1526,76473413554722347943174292),(1527,328785314934104086),(1528,9261373529272213880982),(1529,495452590638030889),(1530,8449599694789079015572),(1531,119989097627488584571437060),(1532,8523364151435908554902),(1533,1085473625417711761),(1534,88255274414892394825711620),(1535,1080983771162443888),(1536,486444291670548557),(1537,34088551653395),(1538,959376134184804486),(1539,247610980067397176060280905734),(1540,16980541549),(1541,9335043411426850447508),(1542,106115690315806),(1543,247715573772001300),(1544,139104597278907),(1545,8560262142083443769477),(1546,247715573772001288),(1547,73752444949314404689027219),(1548,3911173669917072728105),(1549,8117490718327281189009),(1550,463924642386993193),(1551,65289669037080275546341511),(1552,1139548161054712013),(1553,1139528917520589001),(1554,463926290647785513),(1555,1126035162947633327),(1556,810742502202318997),(1557,3726625152843020312601),(1558,247725470047715335),(1559,139104395894989),(1561,9076770979996205637767),(1563,1085494517279801510),(1564,279253416822431769),(1565,1139531664151838868),(1566,1080987613143949335),(1567,7895918079571503816727),(1568,106114684551231),(1569,15053092659383337893938),(1570,247610980104290664207699984388),(1571,1139531658782588996),(1572,436889300592959505),(1573,8560081976655523119113),(1574,1135030266232406172),(1576,463906499438460975),(1577,454892702778163205),(1578,463901001544548359),(1579,9076870067985376272585),(1580,106114684543133),(1581,307042983687456031321362907180),(1582,307042983687519092713074475052),(1583,463893304023654407),(1584,144296838723706290810476723457673614475268),(1587,1765472634030112814),(1588,13429788193594314162225),(1589,25390246441303524251942918),(1591,1085494518957662409),(1592,454917444675936324),(1593,463909248687333417),(1595,30239858483222),(1596,247725470584791078),(1597,869299193029845145),(1598,16980222149),(1599,8302025743848065728657),(1600,56631425687559),(1601,56631627227183),(1602,454914145603756037),(1604,1135030809477701655),(1605,59380540940324),(1606,262473817100029646078455365636),(1607,126458200121478),(1608,134702322122836),(1609,65289410679069454651039877),(1611,360328107062009881),(1612,15089828501747556081668),(1613,4612140933121606918180),(1614,1139548160853319900),(1615,1085496168560468145),(1617,1026940575633997924),(1618,454910296508121096),(1620,454889953395154949),(1621,76170185763930494244798588),(1622,8892375604549595537584),(1623,81915763957782),(1625,138549740183592),(1626,76473634974205726409818293),(1627,7785431306752970793092),(1628,126457260597382),(1629,1085496166010257568),(1630,47834460512287),(1631,9003002020299101733012),(1632,4543789653634645920312620712378516),(1633,959367887847833748),(1634,9076770979996407218326),(1635,9335160518762198188206),(1636,144296507045528899218114112860379381407750),(1637,307042983687519092713074475045),(1638,2150158273491163044395282002550788),(1639,138549740314664),(1640,463918595274121235),(1641,9003024538847128756372),(1642,139104060448981),(1643,8892393620598513279152),(1644,454914145604149268),(1647,247720521574326289),(1648,75566940623003906559590578),(1649,9003002018649834406021),(1650,9002898418264070848646),(1651,238708374383042582),(1653,8302025742199402438809),(1654,8117540287063193264261),(1655,74357719601440902302261449),(1656,1044962122311262409),(1657,8781695141208057897161),(1658,9076870067985174806567),(1659,106114684543129),(1660,9003074085041039106244),(1661,382841706011574301),(1662,1085495067438293168),(1663,463926291520200745),(1664,70126147096801536703266948),(1665,139104597450981),(1666,8043649699386536173714),(1667,72846340934460285912645768),(1668,8892199939422498824345),(1669,8892199939422498840729),(1670,64987179224159199817810068),(1671,8302025743848535761049),(1672,391843405828882440),(1673,8449581680390569533588),(1674,382823562458898454),(1675,16980287645),(1676,562980193548083220),(1677,16980418733),(1678,105007051849750),(1679,123705527353372),(1680,9076770979996205965462),(1681,68010047216058627024666772),(1682,279253417023758361),(1683,9002984002601856114836),(1684,33854018603818425759678508),(1685,292763116192899092),(1687,72846340893922941463986312),(1688,32989040254996),(1689,8892393620597372362921),(1690,184665178586120209),(1691,8449599694788474871961),(1692,9003002018649833898131),(1694,65289410679057909309161607),(1695,1139548161054449861),(1697,139104395952301),(1698,8781695141207319584934),(1699,16980517093),(1700,62871706577752443885592712),(1701,270246217769000985),(1703,1049465172316979241),(1704,65289632116568881095712903),(1705,5111771402567392544603303096582292),(1706,1085498367919382704),(1709,1648379043718479911),(1710,1139534415213011140),(1711,7859141737249454194841),(1713,72846340952479632224264361),(1714,810740302977540228),(1715,16980541533),(1716,47832447107094),(1717,981901280825409620),(1719,1098981125765111972),(1720,1031430430090764457),(1721,591805464962424588981524570308),(1722,1071984270166999238),(1723,1085495069048881318),(1724,144294679154210597108698960016868626284550),(1725,15089819494550180372486),(1726,981897982155882520),(1727,8634089656273023344775),(1728,47832917008406),(1729,47832917008409),(1730,76473413523137769741950997),(1731,238707824627228694),(1732,454896551270432809),(1733,10846928735012546469897),(1734,1008927826928844958),(1735,391858251249369095),(1738,454910297112125460),(1739,4543789653635236283676973828587656),(1740,454917444139032612),(1741,8892344070555641061533),(1742,207996898847158476719700115462),(1743,73753035317191154398240964),(1744,7859258841835083341957),(1745,1031442526463664276),(1746,9261364524271848161428),(1747,47834258939923),(1748,604181237950603220591672991878),(1749,139104597450957),(1751,70126220951342272520454278),(1752,626473226745220430662632972460),(1753,8117378108542367334452),(1754,139104396042430),(1756,47832447107091),(1760,65289927187903518518485139),(1761,47832447107097),(1762,959367887847833753),(1763,68009936535594184767340680),(1764,8892402629996791070865),(1765,16913399905),(1766,247715573369307155),(1767,9076870068535266394247),(1768,9298244486775031726204),(1769,131956428742752),(1770,959372835650044057),(1771,711654512695975969),(1772,981897982155816976),(1773,1013427577728630870),(1774,626462345010679638975304089672),(1776,3726625153942532038681),(1777,1022438075987951764),(1778,391848903789715464),(1779,252559716987521837668862312452),(1780,262463237744553761983627837444),(1781,8412679160296561352741),(1782,6789194545579271716903),(1783,9298059812248247607377),(1785,262460819745340580137078677510),(1786,1008926177124515936),(1787,9335137999664684048585),(1788,262470492037476332790507159556),(1789,131951596675096),(1790,869299193499590801),(1791,495452587550883862),(1792,495452587550908438),(1793,81919790981202),(1794,7121303483549437304856),(1795,454892702778335252),(1796,7822122094977765023765),(1797,954848886466486293),(1802,16913006705),(1803,17614096571487847391846150224063021060),(1805,391847256133091353),(1806,391847256133115929),(1807,414377899526103069),(1808,3394583752918373408805),(1809,55531914371117),(1810,212949263467218831024366600196),(1814,463918595274367007),(1815,3726625148993857298457),(1816,17614360274996717775038350706438455300),(1819,454917444138770437),(1820,47834460512281),(1821,76468284715779237832204329),(1822,1085473625820364945),(1823,6789194545579405934629),(1827,132506655170758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e22984871af1 0x3592036c22111ad 0x1fe343802b8056 0x24e12183e9071d) (w 0x11e2053c70914fd 0x2be3ba86650e12 0x85a05dc2790d31 0x36cc305861b0c72)) (q (w 0x2f63df805d12ba 0x8a062c5370e61 0x32744fb402381ea 0x3d6352867e81b3) (w 0x1f5401080190545 0x2bc4b3416f9b72 0x10da0cbc95f12c2 0x1741d9823316ce))) (q (q (w 0x67637882688337 0x288207ac66501e9 0x17417341a180ba 0x2c602e80b08347) (w 0x102a0d9c05d15bd 0x1744b641b580ba 0x6f602e8af88377 0x2dd20dfc05d1615)) (q (w 0x17400441c380ba 0x74602e8b5c8013 0xd2a0eac05d1579 0x17400641d780ba) (w 0x3e02e800e801b 0x8220ecc05d135d 0x17459541db80ba 0x78602e847a83bb)))) (q (q (q (w 0x2de20f1c05d1969 0x17408c41e980ba 0x7ae02e8cba8233 0x327a100c05d1781) (w 0x174543420980ba 0x83602e8d7e8417 0x2c5a107c05d0a89 0xa5c000405d80ba)) (q (w 0x6e61b881b88003 0x221210bc3b31179 0xcc4150415982b2 0x89445a423b8482) (w 0x23b212aca511192 0x2552135c2270466 0x1dc45ef42758012 0x8e011859284f7))) (q (q (w 0xa66004800f1115 0x27da15ac63d1201 0x3c44242cf8f7e 0x154c106800905a7) (w 0x3449142d58ab2 0x22e216bc009001e 0x1332061c0010186 0x1ee448c42d98116)) (q (w 0x954209843685c3 0x95653a88bf116a 0x2a3206ec19901b9 0x1edc4fc4199845a) (w 0xb9e081859085c7 0x245c179c41318f5 0xbee1b58d8e85ef 0xc2e47f8d0b12cd))))) (q (q (q (q (w 0x2b84187c1a10869 0xc461ae808d0d6e 0x10f41a881a1086d 0x341a18ec2330633) (w 0x68218fc08d0d6e 0x3413a43338dce 0x4241354335801e 0xcee3db8884866f)) (q (w 0x1acc12d86e70d05 0x6d41058432867b 0x6ec1bc820a867f 0x6ee3b683950732) (w 0xedc47f821f0631 0xd161008aa28687 0x3c43542f785ee 0x291c1cf434b8012))) (q (q (w 0xd9610f8a82869f 0x36c21bec3b70632 0x82c0ea8d710f12 0x10f45468349109e) (w 0x1d2454241d58eda 0x2400682d2870b 0xe7e2e788fa85a7 0xe861ec83e31025)) (q (w 0xe8e464810312b9 0xe9635986e30d05 0x22ea18fc5cf063d 0xebe58988b30212) (w 0x1b6569806d11d9 0xf161d8822d0631 0x27e44e783b516a1 0x1eec4c643c7929a)))) (q (q (q (w 0xf363dd88828797 0xf3e04685cf0321 0x24e21e8c1a10875 0x361a089c113023e) (w 0x854481411f8282 0xedc18c421586ca 0xf66112890086cb 0x5041edc1e702e5)) (q (w 0xf9e18c896a87c3 0x193446f8ad1126a 0x8a447043ef94d6 0x6ec4b543f58466) (w 0x100627b88be87f7 0x1ef44b5834512fd 0x253c3dc80c31302 0x253c1d8896a880f))) (q (q (w 0x260220cc0c30817 0x106420343fb87f6 0xb9c45e44078f82 0x86446f42e78aea) (w 0xf9c0a0896b1202 0x17ec06188bd143e 0x237a1f3c40705ce 0x25ac218890118b2)) (q (w 0x2fb220cca6d0282 0xd7415f82bd0062 0x25bc52584390ed2 0xafe60688df1302) (w 0x1abc22f8af51321 0x10764c3857514c6 0x22c0bc8207113d 0x261c20e84d100a6)))))) (q (q (q (q (q (w 0x6c23f8419057e 0x26ac2c985ab08a2 0x40c0a08145027a 0x17dc1f38a6d143e) (w 0x17b42f785f90bf6 0x30c000857505ce 0x19342c485a90ba6 0x115c083413d880e)) (q (w 0x4f63e0813c857f 0x37ea173c7b90801 0x864061843906ba 0x15d458288b3116a) (w 0x287c0a88e05117e 0x1f0471c88bf05ce 0x449a413d827a 0x259c68488dc85cf))) (q (q (w 0xf9e3de896b07f6 0x25421fdc2f712d5 0xd0e4c083fb0686 0x25a46e583111bdd) (w 0xc440dd894e8623 0x7b43288319045e 0x29b407583e712d6 0x5a43dc82e70002)) (q (w 0x1ee43de83430b22 0x5a40008a6d0aea 0x2abc18c431185ce 0x17e42fd896b07ce) (w 0x29b417383110bda 0xc62188c1690002 0x2c1446f8343844e 0x14e432543e78aea)))) (q (q (q (w 0x184c0ef43fb9676 0xb9c1f3896a880f 0xf9e0b4800114da 0xc4220cc6b709a1) (w 0x3405a431187ce 0x213452985db0a76 0xd3408c845d034e 0x225c21c8b890152)) (q (w 0x2c1450c88db1592 0xd3c6da8933128a 0x1ef44a6894b0f0a 0x3ac00f87cd0f72) (w 0x26ac2ba85910b1e 0x24dc47e821f0826 0x2cec3938826803f 0x1eac21c8a4b0e92))) (q (q (w 0x7c2f685f9129a 0x54c47e8413043e 0x287c09c8151029a 0x4f41888001126e) (w 0x372c6858bd2803f 0xc2a054c7b9076e 0x2a417b837d160a 0x15d43de8a1f02a2)) (q (w 0xddc3a340a9876e 0x332205ac7d50cde 0x41e0838481057e 0x7c09e80a90621) (w 0x1db437487a6857f 0x190c32481de85ef 0x5441a7c9030617 0x4f415f8311143e))))) (q (q (q (q (w 0xdf63b68daa86ef 0x2ac43de899706ee 0x8546604377857e 0x164458280eb11c2) (w 0x16a42c4837712a2 0x54409c864d0aea 0xc4400f82bf143e 0x156c1854377827a)) (q (w 0xf9e04686b7099e 0x2c1c0c682b70749 0x11fc10a83e70ba2 0x16ac075845111c2) (w 0x2a642c8858f160a 0x4e40a8890306ee 0x1ef45588997143e 0x42ba85a90b12))) (q (q (w 0x7c09e83110c9a 0x15d40834377857e 0x314c05a41078bf2 0x2d62c9838d0716) (w 0x2d4075851d07cd 0x261c3de8095132e 0x240c10a847f020e 0x287c0a8814d0b56)) (q (w 0x295c4a882fb06d6 0x17ec4cc88e10f0a 0xafc1bb85ed0bf2 0x26ac2ba8311003e) (w 0x34008401f827a 0x36d204ac009001e 0x7a073cc3701ce 0x5041ec401f8f82)))) (q (q (q (w 0x25d445e896b0632 0x30c205801f143e 0x22ec65e82548187 0x7c00080c31c72) (w 0x41e18e896a8187 0x454c82e712ea 0x287c0a889fe827b 0xc6210ac0011282)) (q (w 0x5444d8825594a2 0x454c82bf943e 0x7c061813d042a 0x22f40a082b48187) (w 0x4f600f8975143e 0x232210ac515099d 0x7c09e8e3917ba 0x35dc1558ba2827b))) (q (q (w 0x244435687091aea 0x30f435f84850c7a 0x4e40c583cf08fe 0x190c3248df48557) (w 0x24344fb837d056b 0x25d40a887bf05cf 0x1a12188c9f9143e 0xe965d183778d52)) (q (w 0xf9e31781d90531 0x26044bf837d0c72 0x2c44487440b8f7e 0xddc505441d920e) (w 0x1dc412f84851746 0xdde2288bdb139e 0x121412f83a517b1 0x18f42ba8907083a))))))) (q (q (q (q (q (q (w 0xed41e783770eda 0x16ac075845113fe 0x102c0a885910b1e 0x15d41888a1f0272) (w 0x30c09e87bb0002 0x2c4405e43a5803e 0x2f64ab89690aea 0x4e405e8e03079d)) (q (w 0x24cc2ba8ac1143e 0x2f220ec95d0002 0x164411080eb073e 0x287c09c815111fe) (w 0xe94499895d083a 0x4f43dd80010aea 0x1cda05ec01f0186 0xc421d2c5650d6e))) (q (q (w 0x7c06187bb0816 0x14c2a582aa8817 0xddc0c583c71162 0x27fc1da83cf043a) (w 0x2f4c11080010272 0x35e43c18a44843b 0x221428485f500f2 0x454092859311f2)) (q (w 0x2f4c10e80eb0242 0x27fc1da89ab0aea 0x16ac52b80010272 0x287c0a8814d02a6) (w 0x1eec2ba83110816 0x17b400f80c3027a 0x6c01140bd817a 0x8e2fa85750902)))) (q (q (q (w 0x1f72061c0bd129d 0x257450f80c302a2 0xc5205ec01f017a 0x38e44ba40c38042) (w 0x15c210ec01f1192 0xaae26884cd0d6e 0xfca06ec36f01b9 0x1e5c2f987470cde)) (q (w 0x16442c985ab0042 0xc46548838b1792 0x287c4ba815104a9 0x44a0898d076e) (w 0xe3405a80c284ab 0x25d2061c5930b22 0x12bc6cb4377803e 0x3ac08980c300f2))) (q (q (w 0x15d42d485891982 0x1e044094113934e 0x198462884e90e8e 0x9341c443c78916) (w 0x39c16743cf87c6 0x11741e783c713e2 0x35ec1b5847f0aea 0x39e4d3810b0fa6)) (q (w 0x27dc2aa86431be9 0x13fc26787bf121a 0x39c4f78c450d6a 0x44a089a708a2) (w 0x12bc08589f908fe 0x198427d83c681cf 0xf1e1b58575079e 0x27bc3df878501b1))))) (q (q (q (q (w 0x17b404b8ba1078e 0x12bc04680e70b1e 0x27e400089410aea 0x42c3e9836b19f6) (w 0x25e4d38d7b10c2 0xac44f88d77059d 0x270c0c684850582 0x162407580970ba2)) (q (w 0x11fc00089410b52 0x25e1b58cfb00da 0x12142ee87d51885 0x2d4061801b0042) (w 0x25c2c885931522 0x33ec476806d0226 0xddc1b58151029a 0x4e42d5803f0f76))) (q (q (w 0x250410e8255143e 0x7c0008575134e 0x41f74097817a 0xfd41b288668187) (w 0xfbc50f815113fe 0x25c05e80010212 0x2f2406140d9827a 0x4f404b80bd0aea)) (q (w 0x30c1b583108187 0x26ac05e801f0aea 0x41c49a40c381b2 0x94a073c00114d6) (w 0x164c01082f1016a 0x534548838b0b22 0x39c1b582fb143e 0x42ba80d90186)))) (q (q (q (w 0x4f44d58097017a 0x36611488de8187 0x1ea2060c61f0181 0x1c246ba80e78e9a) (w 0x25e43df897f0d5a 0x25bc3c2861f090a 0x42423f898111be 0x449a80d9073e)) (q (w 0x42407587bb0272 0x2fb41e98db481b3 0x2c02083c1a30392 0x44e141881307f2) (w 0x41c3d586eb17d9 0x243c1e781130612 0xdac31e89110182 0x322435f84850c3e))) (q (q (w 0x42c3e588030fa6 0xe7c07b89ab007e 0x4e400087bb13fe 0x3640a8806d01d6) (w 0x287c04b85750b56 0x7c05e81090186 0x3640a88d1f027a 0x287c2ba85ab0212)) (q (w 0x2f404b813d0186 0x204c19c80c6803f 0x32403885290a5e 0x1f3418a87db109a) (w 0xe3c01087cb0fa6 0xf942fa802306da 0x236c44c814b19f6 0x142401f89ab13fe)))))) (q (q (q (q (q (w 0x8e2ba85930b22 0x23dc549831f0f9d 0x16442f688f90f7e 0x8a42ba859308a2) (w 0x22bc18f88a280db 0x84c21487bf0672 0x1f3418a80c91026 0x55400d80210fa6)) (q (w 0x17d41b7836d071e 0x8c0368cfb07ca 0x40f282290462 0x1eec01f81691356) (w 0x15d42c984510b22 0x1b6006834a8047 0xf9a038c00d0531 0x25bc2e7863916e6))) (q (q (w 0x30458f40c79302 0x31c257898111be 0x31a060c5750b26 0x33ec2fa836f0036) (w 0x1eec4d580230182 0x25c09e8a1f0b56 0x15d400f85930b22 0x94a00dc0bd0186)) (q (w 0xe2c05a802107c6 0x6c1b5814d1522 0x1eec00f85910b26 0x30c50f85ab007e) (w 0x42ba80bd1356 0x7e18982828037 0x724010c1a7067d 0x14841ad80a08047)))) (q (q (q (w 0x6d401181c70866 0xf644ba40218042 0x1ad410582cc8047 0x6d204bc25f1ae2) (w 0x116470b40b586a2 0x3c408087d4817b 0x30e4bd801a8183 0x23cc46781471a29)) (q (w 0xc640cc81e50466 0x1edc4c989f3141a 0x44a387bb0f72 0x31e061801b12c6) (w 0x287c4f981510421 0x28440dd89930f82 0x38e446783b5018e 0x44a389630186))) (q (q (w 0xdf40ec40d98036 0x1efc3e08a0d13e6 0x251c1da80c71422 0x49408a88690002) (w 0x38e4467896301b2 0xafa063c01b0186 0xed406389930152 0x258c0618e39119e)) (q (w 0x434000801b128e 0x2322000c5750036 0x133200dc8ed01fa 0x2a9c01040a988d6) (w 0x15ac32e4021943a 0x31e37c86828187 0x75206cc6f10345 0x1e444241078466))))) (q (q (q (q (w 0x4841ca410d8102 0xde412b81a28227 0x1a5209ec399072a 0x556380814b84fa) (w 0x66637284690d05 0x147c0d3c5e50c51 0x8463cc867283ab 0x562109c25f0111)) (q (w 0x1d54342415982ba 0xc8414a415d8e92 0x164a10ec2cd0592 0xc4c41942558cde) (w 0xa662af865c8507 0x133a158c55b0e71 0x1ce215fc05308fe 0x122c6fc42c98dce))) (q (q (w 0x9fc6f442cf891a 0x1c5420b8b3a85f7 0xbc416d43118eea 0xc7e3138406862b) (w 0x89421e80b5086d 0xce62a48bac816b 0xcfe33082490ce9 0x76a1a5cd1b0341)) (q (w 0x14e43da43778e52 0x81c58c437d8f0a 0x2f622080bc873f 0x6821e3cad51309) (w 0x2b9c53e843705fe 0x1bac0d042ff844e 0xf4e11288fc879f 0x36d41ecc3cf14f9)))) (q (q (q (w 0xf9e385873687c7 0x1da433f819d0d09 0x36d41e78732833b 0x1a121f7c2090e12) (w 0x1a7a1f9c47104ce 0x155439c44078096 0x1e1c08c8469041e 0x20e43ad86810cfe)) (q (w 0x102e37187691712 0xd2c52585e507f5 0x363220bc7690eea 0x24c40f1441d843e) (w 0x10861928716883f 0x282211c6ab07dd 0x1ac420540a183ae 0x10960f284388817))) (q (q (w 0x3c004800d10ed 0x51c0a08022884f 0x10ae0f28c408047 0x2a4a1a2c3b10689) (w 0x20e408c44318bda 0xf9e2aa83e6888f 0x33ba229c6eb0345 0xdb4718445d8e16)) (q (w 0x36222fc74306de 0x189c3d240d98f12 0x15c0bb44638dde 0x1ea406c87aa88e3) (w 0x11e637a87aa81b3 0xdac67d447b8346 0x12d612183888923 0x28a02dc05b0549)))))))) (q (q (q (q (q (q (q (w 0x1de462b402d805a 0x66635881988147 0x45a261c3b30985 0xec40dd41178b82) (w 0xfce3b883f28377 0x118a22ec6ab08b9 0x11145b444638ed2 0x136e1778c5a888b)) (q (w 0x311226ec57b1365 0x110c5d044e18882 0x139e2218c0689c7 0xc6204bc3b1012d) (w 0x3cc06e44fb8762 0x41e1db810681bb 0xad21a1c3b70685 0x1da406c42b58c7a))) (q (q (w 0x13f63b98da881b3 0xb3a010c3b10041 0x9f459242cf8886 0x139e01d84e68887) (w 0x3442010c2190041 0x190c6be450380d6 0x10540ee45098c92 0x1eac3c48452882b)) (q (w 0x1c4439b44538f52 0x1ac4532450d8aaa 0x14be43a86de8a3b 0x1e1418884151b69) (w 0x10566108a7c8623 0x72a2a2c3510ded 0x1eac61d87890606 0x42447841cb8436)))) (q (q (q (w 0x187c0e58aaa8437 0x76400782748397 0x2ffa13ac6390c5e 0x30440d1454b8c5e) (w 0x24227454f8eda 0x39a2a8c00d001e 0x1f044fb40e78eb6 0x2344e645758f7e)) (q (w 0x1884036458d91a6 0xbc2cf45af8c1e 0x292a2e8c477168a 0x15ec54f45db8ed6) (w 0x177e2e48c7e8bbb 0x26604c812d0399 0x1786305861b1ad5 0x178e33286a715dd))) (q (q (w 0x17be30786210129 0x17ce30b861f11d1 0x17d61ee83e91025 0x28a42bd84551099) (w 0x6433b44558b5a 0x18061be85e08bef 0x11221a0c341054d 0x11dc239800d001e)) (q (w 0x181e22685a488ef 0x1a6c22e86a717d9 0x22dc29a85390baa 0x7342f585231ad6) (w 0x8b446880e70392 0x16b2073c8e90be6 0x514238465b8ae6 0x8e6121823888e3))))) (q (q (q (q (w 0x19ae4d5836b0492 0x192a336c1471679 0xcd2337c4eb09de 0x38a338c60f0c42) (w 0x14f402840e38afa 0x30b2252c4a50d46 0x3ac2cf468182a6 0x26945a9838e8d07)) (q (w 0x3cc08287d28d1b 0xdac6c445f58bea 0x1ad429984d48d23 0x33e468946a988da) (w 0x1dac371846d0d62 0x1af6136839c8d73 0x1afe3ab87591b42 0x1b1646987c30801))) (q (q (w 0xb3c363c10518a5 0x16b4328857b0a8e 0x2ebc1b585b101c6 0x359c364ca0d12fe) (w 0x1ad43578a011412 0x79468b88f70ed6 0xc6411788af05e6 0x17b43d446cb876e)) (q (w 0x1e143b58a010d92 0x1b265048d1711ee 0x1aa426a891d0ae1 0x10bc57d457188da) (w 0x183c31083fb0dee 0x1b243ba8a4b14fa 0x8bc45786cb0ae2 0xbcc18c808d03ca)))) (q (q (q (w 0x1ef44cb894b076e 0x15c6326876b0b52 0x1aa61c7836f18d5 0x1b261248c091915) (w 0x1b2e4bf8baf1159 0x1dac30785810b39 0x18843778a2e8da7 0x1b4c365864917fe)) (q (w 0x1dac3648a0108da 0x1b865d785a68daf 0xdf41fb841312fe 0x292c307862117fe) (w 0x1b5c378ca090eea 0x1dac2b887bd132e 0x1b5e5d785b08ae3 0x292c37cc5ed0ca1))) (q (q (w 0x79411788af0a9a 0x15363b583b70632 0x1bc4380cb6d12fd 0x27344cb854d1296) (w 0x1f043b585710f7a 0x15c61f488328a9b 0xa0e1d583e90505 0x7fc4bf80fb0d11)) (q (w 0x1bc64698d1711ee 0x1bc2381c66d02e5 0x1f2a2a6c54d0f7a 0xdac3408db90d8e) (w 0x7fc0b9470784f2 0x19b438bc0fb0e2b 0x322c1c381728e37 0x2e2453e88ef0da2)))))) (q (q (q (q (q (w 0x1c3439943878f0a 0x2a4c37186b30bde 0x100c1268c608e3f 0x19846c18389132a) (w 0x3fc077871f11de 0x235c0f9838702e6 0xdac3b5871b11e6 0xd743368d171356)) (q (w 0x244408f88f08e43 0x1c6c39088da8e4f 0x235a390cd170e4e 0xdac38d827902c2) (w 0x1c8668b87210e4e 0x16c432884b11185 0x14cc39b86b70ce6 0x1b446be86610e1a))) (q (q (w 0x29f42f6860f1196 0x1e143b58a4b1712 0x12c61ae88cd185e 0x54425888ad1171) (w 0x233445988b503da 0x1c5a258cd170e42 0x149c3824727828e 0x239447380950d26)) (q (w 0x1f4c163887f0d6e 0x3fc07780530482 0xe1c0b981770712 0x26ac61787190ed6) (w 0x198470e8995122a 0x1c7c47783ab04e2 0xdac0a38d1706ba 0x256209835d084a)))) (q (q (q (w 0xdac1c3c2790755 0x1c7c04a88da8e3f 0x345c0a3872711e2 0x25661784b10a12) (w 0xd7451683f70869 0xf3c21a44b1876e 0x300454f43cf94fa 0x1a3c2bd89471286)) (q (w 0x9e413e86510916 0x1b446b485b10b5a 0x292c5c48a7d0bda 0x26ac3c283e907ba) (w 0x93435c89428a13 0x12144a388131276 0x9e413e84030fa6 0x35a451689150b62))) (q (q (w 0x3cc08281511356 0x1424698838901d6 0x1dac0f681510962 0xd741e7450986d6) (w 0x1dac39fc3b70e53 0x2e24612890e8e8f 0x1e14284874711fa 0x2e2470389fa8a13)) (q (w 0x8e23bdca050bea 0x36246988389020a 0x38c13984030ef6 0x25146b48a2d0d02) (w 0x28145ec89110962 0x26ac1b587850a12 0x12c445688da820b 0x41447888d702a2))))) (q (q (q (q (w 0x190c03641059a2e 0x328a11cc649185e 0x1dac5258b890c1e 0x1b24284cc2f0f0a) (w 0xb5a364c6490ed6 0xbcc11c86c90c86 0x2540828649185e 0x3ac32d8abe812b)) (q (w 0x7cc08f817311c2 0x17f4665410582a2 0x263c32886730cee 0x7b4228846d0a7e) (w 0x1adc47084d109a6 0x15ec4c38b4f011a 0x122c242868f0ae6 0x35a42d885ad08fe))) (q (q (w 0x5444d587190f22 0x122c45689368917 0x4160a88105117e 0xd3a245cc2f0615) (w 0x30bc04a8991020a 0x41608f88de812b 0xd3e4808d17117a 0xcfa2fec45109b1)) (q (w 0x29f44bb868f8da2 0xd3c3a389351712 0x2544bc87850ed6 0x292c30780708d93) (w 0x1b243248c2f0ed6 0x183c2ed46c9812a 0x254364896a8ef7 0x1b2629a84a8812b)))) (q (q (q (w 0x240c6da83f71459 0x1dac1f18c2f0616 0x2541f1896b012a 0x2562a6876b0f82) (w 0x15361db808d15c9 0x1df61ae83b70869 0x16aa3bfc1511159 0x3ac1e347818e82)) (q (w 0x1e260ff86888f07 0x1adc67e871b1af9 0x16a437885d706ba 0x292c310860f0c9a) (w 0x2e3436b471b8ed6 0x173439485a91412 0x1b5e3b5871b076e 0x345c4598721069d))) (q (q (w 0x1dac36b88f70e7e 0xd8411b434f9a2e 0x6841dd83cf086e 0xdfc3b58a7d0dd6) (w 0xd3c378864d1a2e 0xf3c0c384388daf 0x61e53e86eb0342 0x16c43bf84851275)) (q (w 0x15244e343cf82a2 0x1524483471b9156 0x15245404721912a 0x1c6c39083cf113a) (w 0x61c1b08dd70ca2 0x1dac0008a4b0bda 0x252a1e7c5cd1a2e 0x1b5c1e78a090d96))))))) (q (q (q (q (q (q (w 0x28b44bf434f869e 0x292c30783fb07ee 0xd3c3ba83e3122e 0xd3e326876b0b52) (w 0x1b441248c8b05ad 0x292c53e85090c1e 0x8e43248c2f0ed6 0x1c43938d7c879f)) (q (w 0xbcc525860f0bde 0x19246178d170ed6 0x1c044e64071879e 0x1bc417985cd1296) (w 0x2ffa038c0711412 0x292c1be860f0c42 0x104c038877507c6 0x2543b587bd069e))) (q (q (w 0xd3e0a885b080e3 0x26421e7c1470e3d 0xd3c1fb84851b6a 0x47c45f4549945a) (w 0x23844b5854914ce 0x448187a90c4a 0xc2c4cb87850ed6 0x1f043de8997185e)) (q (w 0x23fa038c071012a 0x1c136816b1c5a 0xfec3ac83d70356 0x61c0d0835d0232) (w 0x1bac3c28b890b52 0xecc1c2409594fa 0x2541fd8961030f 0xf8c25785d70342)))) (q (q (q (w 0x25653e86eb0b52 0xa4a0c3c1871491 0x1adc264832f0162 0x192c2b4850d0a76) (w 0xd343878439046e 0xd7435b8c4a8163 0x9041ce893302ee 0x1af2149c4c11916)) (q (w 0xc2e53e86eb068a 0x23fc51e81f30525 0x1c00582950616 0x2c40d183d70356) (w 0x61c2eb84010cda 0x1e440d083fb0eb2 0x2e242d483e30002 0x29f437586d10f0a))) (q (q (w 0xf5a149c64d012a 0x2c400381a30356 0x61c4b089c70616 0xf8c00080950526) (w 0x2e240d083fb0eb2 0x193453e86eb0f0a 0x90464540958b52 0x253c4bc8977073a)) (q (w 0xfec04a80b18eb2 0x166436886eb0342 0x292c53e8b890c1e 0x30bc68b87850c9a) (w 0x2562d4876b07c6 0x32c075802d0b45 0x1cdc11b82c102e6 0xd7439484010872))))) (q (q (q (q (w 0x14ec3bf89330e8e 0x5440f6870d0a66 0x1e4447f88dd066a 0xfec3ab8c2f1a2e) (w 0x183c53e86eb0342 0x16a43b5864d1496 0xe740f98cae805b 0x322c260824111fa)) (q (w 0x1dfc4a141878cda 0xecc2008187121e 0x1d6401683451262 0x2e243c881a107f6) (w 0x1b44525860f0f0a 0x16a43268a7d0dd6 0x1ac271402d8ed6 0x5dc2d880e3047e))) (q (q (w 0xecc4668b3702e6 0x149c4a283fb1262 0xb5c1a2820103da 0x24444788bd913f6) (w 0x30bc68b802d12c2 0x183c3c28b8907c6 0x193453e86d11496 0x85a016c76b0b52)) (q (w 0x24c407581ed0e06 0x2c448088df068a 0x1e145c483e3129e 0xfea058ca7d0da2) (w 0x1bac01680b10342 0x2545258a7d0c1e 0x345c326876b0b52 0x5ac6c186c4805b)))) (q (q (q (w 0xfec37b83f70606 0x1dfc5048775082e 0x1e440dd897f1296 0x245c4b3864d0b52) (w 0xb9448b40958f7a 0x25407581290d8a 0x7b453e860f0c42 0x259c47b891714ae)) (q (w 0x1dac3c88d17005a 0xb63de87c100e2 0x2561ae83b10869 0x3602058c45b0f95) (w 0x26446da818787ee 0x3ac0b98a74842f 0x322c120839d0112 0x61c59d42938eb2))) (q (q (w 0x1b440a8877f0526 0x2e244c7876b14fa 0x183c0ef870d0f0a 0x85c617895114ae) (w 0x23840f6899702a2 0x25ac48189511596 0x1ef43e08071005a 0x5bc4208818805b)) (q (w 0x92c3398915177a 0x19844d582791916 0x80c1a282391116 0xb5c19a800f0012) (w 0x17bc3688dd9001a 0x225c28485ed0c1e 0xf8c3248a4b14fa 0x345c3b58001185e)))))) (q (q (q (q (q (w 0x183c31080aa82df 0x2ae0b7896714ae 0x2aa0b7c147073d 0x1c601687bd00e2) (w 0xb4038848b132d 0x22d2016c7c10f7a 0x2c0a038c151028e 0x2ae13c833f0e3a)) (q (w 0x27c4476870712e9 0x25744d3894113de 0xf8c68b85db0c2e 0x29f2101c88f0ed6) (w 0x1f1410186e30ed6 0x106c38c802d0f22 0x169422889a08407 0x33543d4875d0da2))) (q (q (w 0x185c3b583c701d6 0x25d41f28afc842f 0x9243d4862511da 0x25744a0876b13de) (w 0x8e6016898d0f0a 0xa4e324899d1219 0x25d2185c3f71601 0x2e2411c42938526)) (q (w 0x1b2101c2030f0a 0x18bc31c8ca3042e 0x85e1018cd50dd2 0x80c10b8c2f04e9) (w 0x8e60358de4842f 0x80c10b86171525 0xecc26088c88407 0x37d44ba837d1262)))) (q (q (q (w 0x8041f1860f13e2 0x30bc4a0876b14ae 0xcbe0a88d80842f 0xfee1fb83c7921a) (w 0xabc4f883111b6a 0xfdc32483c68623 0x1dac09486bf1676 0x1c344ba83111386)) (q (w 0x37d44a089ef033e 0x67e6178a570c1e 0x24c459d83f71b05 0x25d40cf88c9077a) (w 0x295c3078df50e1a 0x5da0cfcc2f042e 0x67c101421783f6 0x4a4511419f805a))) (q (q (w 0x1dac681819e8623 0x80c30b8a56833f 0x18bc036419f833e 0x92c22d86768407) (w 0x38742158172877b 0x192448643c7828e 0x25743a388c9023e 0x183c6fa862511da)) (q (w 0x176c1a2802d0c42 0xffc6c0419f833e 0xb9c4ba81510803 0x2634149895c85cf) (w 0x176c3078df505ce 0x67c617898d0e32 0x18846fa419f805a 0x2b640cf42938c1e))))) (q (q (q (q (w 0x23246a58974833f 0x28b448642e785e6 0xdf41fb8413082f 0x2ac4f8842b8eea) (w 0xdc46f4445b92ea 0xeac6dc891502aa 0x9e43308c8b0496 0x1dd40c3837c8917)) (q (w 0x23240a3848b13e2 0x1bdc17483031baa 0x116c4ae8a7d0da2 0x27bc4f989a70ed6) (w 0x176c14989750c42 0x67c4fb8575131a 0x151421a4187805a 0x23241fb83b714fa))) (q (q (w 0x23b43b5811f145a 0x15d44c689751a2e 0x15c470e445b805a 0x243417982e71192) (w 0x23b44f9815508b6 0x61c4a086211a2e 0x15d44c685db12ea 0x27c4330819f13ee)) (q (w 0x25d4215802d13de 0x15d44c685db0526 0x5ca173c02d033e 0x232407581e50046) (w 0x257455b81bb09f6 0x26340c3894105ce 0x61e016819f0aea 0x2cc2173c2930bb5)))) (q (q (q (w 0x1dfc486442b828e 0xdf43ba89f10c92 0xd2c17389751282 0x38b44e1445b931a) (w 0x82c1eb81ab0cc6 0xbcc1db890d086a 0x1d6427a8d170f0a 0xd2c1be877513e2)) (q (w 0xa0c1c5448b92ea 0x47c07d81471c3a 0x27cc1b5848b1192 0x26344ba8d1711da) (w 0x84e1d882128507 0xdf4109828312b9 0x61c1a5845b05ce 0x67c0168575131a))) (q (q (w 0x61e2e58d0e805b 0x10aa016cad90059 0x246a0cfc279090a 0x15ec6fc42838b96) (w 0xb9e5c78cd10dfe 0x2aac12f875f072d 0x31f42ce445b8762 0xabe15789708917)) (q (w 0x449e83e313ae 0x28b448444c9805a 0xfdc20989710a13 0x2a6c15789d71b6a) (w 0xb4000893d0992 0x13260a385b0855f 0xabc39f850d918a 0x27741f189d7090a))))))))) (q (q (q (q (q (q (q (q (w 0x43e089890f7a 0xb40008971005a 0x104c1a789088a4f 0x434986fd1676) (w 0xfba29dc485005a 0x14ec2a2c9d70d5a 0xabc293874912e2 0x1f043de898913ba)) (q (w 0x26fc4e98001005a 0xabe000802d13aa 0x18f41fb832f1211 0x35aa293c9d71b6a) (w 0x1d042d6453b8c5e 0x256436882490cea 0x18e42f08a570f56 0xb431e890902a2))) (q (q (w 0xabc49e89710002 0x1526016800113aa 0x14ac07180b10971 0x2ef448a83170e0a) (w 0x151424286610d26 0x1f14447888d10ca 0xb44cf87910836 0x2e3a058c7190002)) (q (w 0x24240a889ad0e8a 0x149c01680010c7a 0xb400080b11312 0xb400089710c9a) (w 0x3ac1f089088163 0x6ec47480b5118a 0x41e283b1020e 0x11541278674816b)))) (q (q (q (w 0xd3c2d684810e82 0x24243d581510da2 0x256431c863d0bc2 0x26244ec899f016a) (w 0x152405889dd0f7e 0x44df89d5055e 0x40168971005a 0x18e42f08a4a8163)) (q (w 0x1ef46a389dc820f 0x401680b1055f 0xf16000802d13a6 0x11560a8863d1211) (w 0xf140588769020d 0xc72058c02d0002 0x84c300431d876e 0x84e1a5876908b6))) (q (q (w 0x107c1d984c11189 0x27544ec8c1912b2 0x2c421189d7127a 0xf164b8802d0002) (w 0xb44e987bd13ba 0x102c4ee441f8002 0x2c420f89d30f7a 0x274c0b1802d0002)) (q (w 0x242220fc02d0002 0xd144ac82f30962 0xb4000841f12e2 0xaac0198ac285e7) (w 0x2b241158053058e 0x3ec0f288e902ee 0xfdc13883c70872 0x132470e83ab08fe))))) (q (q (q (q (w 0xbcc46285d3028e 0x25644b88cfd06d6 0x27741a286b706ba 0x274c05885a90f7a) (w 0xabc000802d083e 0x58c016800113a6 0x58e000802d13a6 0x18bc3d586e91ad5)) (q (w 0xb41e242ab8bc2 0xabe058840b0002 0x29641198b730a75 0x39a179c64d095e) (w 0xbcc462811f0f06 0x18e431e85e11212 0x16a405589d70eea 0x277449e81630162))) (q (q (w 0x39e0168001055e 0x58c0738a9b020d 0x25c4016800113aa 0x58a073c02d0002) (w 0x1da40168001020e 0x267448440e781ce 0x407389890c7a 0x14ea157c163005a)) (q (w 0x25643c2863905ee 0x58c3df89dd055e 0x401680e71312 0xaae31c82aa81cf) (w 0xb400080e712e1 0x1cc438685e081cf 0x28fc54985650d62 0x19a43c887bf13ba)))) (q (q (q (w 0xb400082aa855f 0x38c63042ab82c6 0x2424126824f0806 0x1eac368863d1916) (w 0x38741b589d9133e 0x58c073831d118a 0x34c2179c001005a 0x3ec08f82f78ae2)) (q (w 0x38740aa82f30be6 0xc74462866113b2 0x58c07387bf1312 0xb44b88001005a) (w 0x2d407341558002 0xd3a05ac02d02c6 0x584138869f08fe 0x1d344b8890906d6))) (q (q (w 0x1abc3ba81070c7a 0x2d44ac815513ae 0x1efc4c4831d118a 0x58c05882ab13ba) (w 0xb400089d501ce 0x3ec6c382f6816b 0xeac18986cd11d2 0x27641b581471c3a)) (q (w 0x231410989590ed2 0x2d41578989063a 0xb40b180e70162 0xb400089710002) (w 0x2c60348340805b 0x2bb205ac6ab07cd 0x1672073c3110b9a 0x344a083c46d0b9a)))))) (q (q (q (q (q (w 0x4a42d241558b9a 0x84e1d98b8682c7 0x9246c486a91349 0xabe02f8c988557) (w 0x1352179c05f168d 0x11b42e6808d0d6a 0x5360a68bf685ef 0xc4636186931409)) (q (w 0x2ef440f831718cd 0x1192188c3110d26 0xc7625e84b90032 0x821a0c4850991) (w 0x11b42674021825e 0x93c2fb43c58d6a 0x1ad457743c7968e 0x102e004844c87cf))) (q (q (w 0x24da20fc4851635 0x49c68043d387a6 0x135402484ca8847 0x12c64dc84c888b7) (w 0x149e2aa855b0011 0x16c229dc0610791 0x369a0a2c145091a 0x334440345458afa)) (q (w 0x18e42a54549890a 0x5040f381768a97 0x16661ad8b388ae3 0x1a6c34e804f0951) (w 0x153e5df854e8bc3 0x17be70385f51b11 0x5ca2f9c2491b31 0x1c2c5e545f783e6)))) (q (q (q (w 0x1a4e57885908c03 0x1aa621a83d70231 0x16722dac2730b69 0x14aa211c59f0846) (w 0x24ac1d546bd8f02 0xdac07780ff0b6a 0x1a6c027828e8d7f 0x84458846c38d3a)) (q (w 0x11642c9421188ae 0x1b2e3df89ea8d8b 0xf9456b46cd9316 0x40c0bc46d78212) (w 0x1bde09f8ce68de3 0x5e237fc45709b1 0x194072470180ce 0xd540008d6a8e07))) (q (q (w 0x1c6e3a48a408e0f 0x1e9238ec75317e1 0x1c6e38e871b1566 0x1c4e38984a11ae9) (w 0x5ca390c3ed1a95 0x10aa393c177002a 0x342215c27f091a 0x32321acc56906b2)) (q (w 0x32140b98179006e 0x1ca611a80ce891b 0x1cfe723804f015d 0x12d23a3c6150b39) (w 0x1d9469344b587d6 0x4bc66947538ea2 0x1f0444147818ee6 0x4f61d8813c8f27))))) (q (q (q (q (w 0x17ce2f987411b29 0x1e56322863f0669 0x202a3cbc02d12b5 0x123c22288430372) (w 0x322c17782a08373 0xdc440542ef848a 0x1c1464088790756 0x38920dcc0010372)) (q (w 0xeb41d3803b01b6 0x9e422189950ade 0x14ac24184b88f33 0x1e7607587f08973) (w 0x1a62088c0f70221 0x1642244c27f0912 0x18545b8479f8af2 0x1e9608185f28f43))) (q (q (w 0x167a3d4c84108c1 0x81469a47ad8c32 0x1e0630c8780840b 0x16543a085ed188d) (w 0xb662b382d88f87 0x28ca3e7c7730b39 0x13b427c84f30c6a 0xd54016833a8fb3)) (q (w 0x13e427684f30fb2 0x166620985988677 0x58a3ecc5cb0f59 0x1dcc65f41638ee6) (w 0x15762ae84ce8fb7 0x1f762658d9f0379 0x14541348027099d 0x1f7e0de867f0606)))) (q (q (q (w 0xe7a3f0c56b1461 0x49c2d147e3827e 0x1fb63db89ec8fd3 0x172c52e845713a1) (w 0x3bc3e547ef8c9a 0x265464184288fe7 0x21c2c744298cc2 0x18402c8548810f)) (q (w 0x163e25086008a93 0x1806689846d1a01 0x13923fac3310879 0x101c19447f780d6) (w 0x188c3088008880f 0x201603581789003 0x1cd2403c3b51a19 0x1dcc60b48098a22))) (q (q (w 0xa6630a82989017 0x203607d83ed071d 0x16d2405c5831015 0xdd43e343df87be) (w 0xdd623088370fa2 0x1972232c50108c9 0x10c42c848158a7e 0x11be23787e88863)) (q (w 0x1f623f4c6110b41 0x38422547d98246 0x1bb415840e1805e 0x20660ad85ba8563) (w 0x13d627584f50c55 0x179429985130669 0x207e19680b89037 0x2552118c2310185))))))) (q (q (q (q (q (q (w 0x2f8a410c15f02b6 0x14099482380d6 0x209e1158bfa904b 0x20c62ab855f0669) (w 0xfdc209836711fd 0x20e6034856e9067 0x20f61b0822f0879 0x10863da84210869)) (q (w 0x19da41fc3710b69 0x8640e148458536 0x211e68e84388387 0x1e52427c7b912b9) (w 0x25a2283c2090a0e 0x1ce43748635109e 0x213e2ad800112b6 0x6e2428c63512b9))) (q (q (w 0x2fcc34b85050f32 0x19841778e370373 0x13fc42786b112be 0x12bc38c896312a6) (w 0x141c4b0894f04f2 0x256a177c00112b6 0x257a3ccc0010f2a 0x1bf41208bb30332)) (q (w 0xbbc19881db0542 0x141c4b082790f32 0x253c000895b0eee 0x258441c889a85df) (w 0x1e66198820906c2 0x4dc323870f0d81 0x26c29188210e6a 0x158c06880cf013e)))) (q (q (q (w 0x14c034889b045e 0x13ac000895b0b12 0xe9c2018a5a8137 0x11645fe40cf86e2) (w 0x2d2c3fd833908ae 0x110c17580cf101e 0x258c13c856f0546 0x17e44b440cf8836)) (q (w 0x1cd436886e90fae 0x257c58e84bf0a7e 0x25843848b5b0d4a 0x44ad8719019e) (w 0x26e4ab87990136 0xce422b87b91b65 0x1c6428985631136 0x20442a084de819f))) (q (q (w 0x1ffc22182eb0fa2 0x2ff42b782a30ff2 0x258c4a984590966 0x1f3209bc48304f2) (w 0x164c42682a901aa 0x120c1d381371762 0x12243a1873b0e82 0x9e434a8dff0d32)) (q (w 0x1cd437e870912c2 0x258c4a9895f0dca 0x1c2435d40d589fe 0x34429187350e72) (w 0x226c117883d0312 0x35433484570672 0xa5c428809b019e 0x255c3cc800112b6))))) (q (q (q (q (w 0x256c3ca894f05de 0x14ac328409b8002 0xeec4198434819f 0xa5c04d88bb129e) (w 0x15bc4a740d592c2 0xcc41b0889b00ca 0x26c45d896101aa 0x2374564885e81ab)) (q (w 0x18d43ca895d1046 0x141c4ab809b1176 0x26e000895b01aa 0x163a06ac55b1959) (w 0x1b9407a41378ef2 0x207a177c4770313 0x9841f344438a7a 0x391c39f84a884c3))) (q (q (w 0x12263dd896887cf 0x3d2259cbc712d1 0x320462a40f58dce 0x1ddc1a5837c89bf) (w 0x16dc69f84cc8a0f 0x20c65b453d8e9e 0x163e31a87968a83 0x4da2dbc3611bf9)) (q (w 0x2b1c3ca41378d4a 0x1ecc39a46998f2e 0x26c499877d06ba 0x1e5437487c112a2) (w 0x19c44ac881b0f2e 0x26e2c7895d0d32 0x163e2d4879710bd 0xf1204dc6450135)))) (q (q (q (w 0x37221e2c07d0932 0x49c5e6469986c2 0x1aee30a8334824f 0x2c8a178c2f10cf1) (w 0x2c41246c1846a 0x1aee30486ba8e77 0x1af23ccc0ff0fe5 0x75c39446bd8a52)) (q (w 0x1fe03f85248fe7 0x14c415283310e6d 0x2bc38484a904e2 0x12a63528e470e7e) (w 0x1182188c68b0621 0x44f640198032 0x17242e187fb93be 0x20463e089388fff))) (q (q (w 0x1a6a40dc33b110d 0x273a40fc44b0e12 0x44f548218f6e 0x1e345b1482593ba) (w 0x1dc413286f29067 0x38545e889968de7 0x24f4000893e9073 0x213e17189f6907b)) (q (w 0x7d448648559b96 0x1fb44f541f59152 0x1dbc23b867e8fdb 0xae015852490af) (w 0x168c2ce86110e75 0x185403645258b02 0x11b407a48598c12 0xe45a140f58ede)))))) (q (q (q (q (q (w 0x188c11e40398076 0x356c207403b844e 0x1dbc670423d9776 0xa4e30b829290b7) (w 0x29da083c76f020d 0x1ac406a485d8b92 0x1fbe2e287ee81ab 0x11ea2c3c5871031)) (q (w 0x1dcc073447b8c4e 0x20663ad883281cf 0x108a043c457010d 0x42c36244238ede) (w 0xdd622083748d8b 0x14f2220c06b0a91 0x159414e453d8eba 0x20ce5c288d48a93))) (q (q (w 0x217e46a810312d1 0xae372802b0331 0x622164c3570591 0x112c723418988d2) (w 0x219667e8d7c90c3 0xa72433cadd037d 0xc8434e486b8412 0xc863ba875b161a)) (q (w 0x302436c0091035 0x21fe0bc81770286 0x1643ea80c11b99 0x24202cc87f00c2) (w 0x262a003c0070016 0xa82060c9890002 0xfb451b487f98f2 0xf0c1e083a8910f)))) (q (q (q (w 0x19943538a6e8787 0x4940b5488d8ef2 0x224e08d8d389123 0x282244dc1470b59) (w 0x228e4bf894b0262 0x35c1d58c6b1089 0x51c44d87450e82 0x23e2422c06b00ae)) (q (w 0x119425d489b805a 0x17143fd4465897a 0x9e451244bb8b96 0x35c0598c029167) (w 0x1fe43e887c706e2 0x136400e82f504a2 0x2362059c6610926 0x132206bc5810c12))) (q (q (w 0xb5217ac9ed08fe 0x1b542fe43718c5e 0x1c9c02982cf099a 0x7468845fd82ee) (w 0x19cc36a82cf002e 0x23e200ec6610cee 0x34440fd80eb0f5a 0x133416c80531162)) (q (w 0x28442fe801d08a2 0x132400089df0b92 0x16b42bd80e306e2 0x280c260894d028e) (w 0xb6629c82d2803b 0x1adc265846710ce 0x13044a6801d142a 0x277c2e483710c5e))))) (q (q (q (q (w 0x13044a6401d8002 0x35c16a84cb0d6a 0x172417a801d08da 0x764f6800113be) (w 0x5dc16ac2071161 0x2a42045c0530116 0x23e401089690f32 0x26ec3e5872703fe)) (q (w 0x106c48c8409105e 0x2d5c5fa8a0285eb 0xb3c2a386510bda 0x5dc39380eb00de) (w 0x12140f989cf02e6 0x16c417a85730af6 0x26ec50880e30b5a 0x10ac0a3800113be))) (q (q (w 0x1b7a17ac27d129a 0x124c2858c6b05ce 0x97c50186610cea 0x3e402988730586) (w 0x1e2407681770e4e 0xec401088f903fe 0x82c48c8afd12d2 0xefc16884030782)) (q (w 0x26ec508827105ea 0x10ac0a3800113be 0x51c6c08dc3129a 0x40af89ec85a3) (w 0x37c0ca8a97110a 0x37144ef42e78976 0x27b41d4800106d2 0x22144c0815f07fe)))) (q (q (q (w 0x9045c042f58272 0x1d0c4ef8d5f1016 0x280c4f689ad0002 0xdec1cd815b1302) (w 0xb9c110891905ea 0x1fea110c4bb12d2 0x5ec086882d1b82 0x27b2173c4bb011a)) (q (w 0x2c0a17ac0010c6a 0x2741ac437184f2 0xd741db843a86b3 0xf066e589f88737) (w 0x22121ffc35d1561 0x27e2204c125022a 0xccc144442b9562 0x1572144c35d137a))) (q (q (w 0x5bc458433388d2 0x3ac09087c882df 0x157604186ce8a8f 0x17f61cc819106f6) (w 0x1f044fc82e70441 0x2edc1da837f1332 0xb9c6e342218b52 0x562173c3b5156e)) (q (w 0x277c17382211436 0x10aa110c3b50002 0x4ac08681910976 0x44ef83b50442) (w 0x1b3e25d8d2285cf 0xed411082e7156e 0xe62110c00113be 0x1942173c0011922)))))))) (q (q (q (q (q (q (q (w 0x17b403d87ad9bde 0xdec0938a4d110a 0x79411782e70eca 0x32444ef818f0322) (w 0xb9e36789f90002 0x17b40b184510671 0x44ef87650ca2 0x37bc0f28c910732)) (q (w 0x273c4a6822f1162 0x44ef82e70b9a 0x58e11086cf13f2 0x8863de8dd11429) (w 0x58e36789f902c6 0x37143b28d531499 0x277c648816302fe 0x277a0bfc2330002))) (q (q (w 0x84e0bf80010426 0x49e093876516dd 0x12ec4fc817f0441 0xdc01c417f8426) (w 0x2bf42fa8a90806f 0x84e3ba885a8073 0x1f6c44285e706f6 0x11b433283f3180a)) (q (w 0xbc68942e78b02 0x127c16988850b02 0x157426a84d10aaa 0x11b42f185cd0cc6) (w 0x2fd225dc76f0312 0x1c5c01788f90c22 0x27e4173896904d2 0xb4c0a380d70b02)))) (q (q (q (w 0x12ec0c488d51302 0x277c3b785e301ea 0x125c24f89ed0002 0x30a207ace470936) (w 0x16aa173cbf509fa 0xc0c28f82e70ae6 0x178c236867f037a 0x27b400089df0ede)) (q (w 0x199423f849b093e 0x11b43ef42e781ea 0xb4a24bc6650bc6 0x19943ef84690e26) (w 0x277c00089ed0b0a 0x3d4173874f092e 0x1a1423482d88977 0x44f685850976))) (q (q (w 0x1d3c34d849713be 0xb9c07a86650eae 0x29c43ff83c08977 0x125a27ec00113da) (w 0x1de420344978ede 0x277c00084fd13da 0x3d433284bb092e 0xccc169449785ce)) (q (w 0x1c0c4588cf10c7e 0x19fa199c665027e 0xb6210ac469042a 0x253419989190c82) (w 0xb6644680470146 0x2fe429c85e905a5 0xccc16c88d48667 0x101c1948047042a))))) (q (q (q (q (w 0x27b4051888d0ef2 0x1dc417386650002 0xf02051c4971302 0x277c23687dd0b92) (w 0xb9c24b87710146 0x2212051c66501ea 0x33aa10ac15f02b6 0x100216cc5810c12)) (q (w 0x18f44cc891917a6 0x21244f689810766 0x4a43a983990c2a 0xb4a173c5cb0ee6) (w 0x27e416c82e70c72 0x26645ef817e85b3 0x5644f681670f82 0x1140ca8127042a))) (q (q (w 0xb643b98129031e 0xecc3e08998824f 0x49e16c812702b3 0xb620b3c3b31561) (w 0x15fc6a9415982b2 0x58c0c7c9ed1092 0xb643268773044e 0xb620b1c129024e)) (q (w 0x5640b182e79562 0x2b8c0bf818e82c7 0x19343b9812905ce 0x58c0bd817d05b2) (w 0x1f0416c4127824e 0x5fc113822082c7 0xb6409481631332 0x56409385c113da)))) (q (q (q (w 0x8cc3df8998824f 0x1adc50a87bd13f2 0x694046825f0062 0x171c08a8885093a) (w 0x44f68215076a 0xc6092812713be 0x304c166872b19e5 0x8720acc6b7043a)) (q (w 0x372c35b81590936 0xbd412e89f91746 0xed4403815f042a 0x277c00089ed0b8e) (w 0x27e20acc08d024e 0x27b46e581638c6a 0x5f609389df0002 0x1adc4fc83ff0599))) (q (q (w 0x2341da817d136a 0x171c08a8885093a 0x277c00089ed024a 0xc60ac8031024e) (w 0xe520acc2211561 0x68404a417d876a 0x5f412b8ab11b96 0x277c00089ed02c6)) (q (w 0x21c5014095824e 0x16520b1c24104be 0x58c16686b317b6 0x17ec6e58ab106ba) (w 0x48447c80eb076a 0x273c04a8115021a 0xc609389df0062 0x49c04ac2f513bd)))))) (q (q (q (q (q (w 0xc601889f9021b 0x16442bb85790179 0x171c69e40bd8b2a 0x59c0ac416382be) (w 0x44f6863513f2 0x10aa0acc12713be 0x9e45dd410d821a 0x17f46f741679416)) (q (w 0x8bc1d981e50ca2 0x27e411388f90bf6 0x277c0ac810d0466 0x12743d6417d824e) (w 0x10242a385730b76 0x23e42fd822f03ca 0x44f68777044e 0x564086823313f2))) (q (q (w 0x59a0bfc12713be 0x11fc6e58def0be2 0x16ec501865105a6 0x1d3c3b8863f0c8a) (w 0x25344c0817f02fa 0x17ec117803103ca 0x8cc4fc822711f2 0x27b43bb8159021a)) (q (w 0x59e09389df0002 0xb4c29f80a91bdd 0x16e431f86450ca2 0x27b40b3821502f6) (w 0x17ec11781e50002 0x49c4ef822711f2 0x564086823313f2 0x2a42e387ac8153)))) (q (q (q (w 0x8bc0f2800113da 0x277c11388f90bf6 0x43411989f9024e 0x11cc37940a982b2) (w 0x9e40578a0a821b 0x5a42ea412784e2 0xd1a0acc589095e 0xbac63b80bf0f6e)) (q (w 0x16413b82a50546 0x13a43e6892b103a 0x30ac58d8529109a 0x27b44b98be902e2) (w 0x268c01e89e10396 0x115c334829713ce 0x3c408080eb00d6 0x3f4475810312b6))) (q (q (w 0x22dc5d4835480b3 0x187c06186ca817f 0x7940fe88a711d6 0x1ac0ac8179040a) (w 0x1e944ad803d13c2 0x30e3dd89ed0cd2 0x3ac07e81cb11d5 0xa5c3dd89ed0186)) (q (w 0x1e944ad803d13c2 0x72c4f040c38cd2 0x3f44ad88eb007a 0x19a414b80eb0206) (w 0x2b6c3c380be81e3 0x3c40ac880503ca 0x27b43d2895b0c3e 0x18c42f680be8203))))) (q (q (q (q (w 0x7940f3890b0b2a 0x23ac035845702f2 0x256c01e89e10202 0x27b407881590f4a) (w 0x205461540bf8cd2 0x17b430288eb045a 0x278405f84570b2a 0x1e944ad8669007a)) (q (w 0x2fe061898b02b2 0x16605f80c300b1 0x2fe0b982af02f1 0x30e18285230df5) (w 0x2a6c32286711495 0x3c62c487b912d2 0x1222080c29904e9 0x210400c41598f2e))) (q (q (w 0x11c46358d9d017e 0x33343a083bc817f 0x197c67a82a282cf 0x167a0b8c3bd0496) (w 0x9c577417d88ea 0xf220bfc7611a02 0x11fc0b8418f80c6 0x12ca031c18f00c6)) (q (w 0x1f0442841718f2e 0x18d44ad415982b2 0x5644a8418f8002 0x69607581e082b3) (w 0x259a0e5c58f12b9 0x1ee43de89690136 0x26e0e5895b12ba 0x1e540b98ac9075d)))) (q (q (q (w 0x191c47f813f03e6 0x1ee43de896912ce 0x3c44ac88bb129e 0x26c0e5895b12ba) (w 0xd74356829c8137 0x26c2e5810081e3 0x63e0c789588203 0x256a080c09b0202)) (q (w 0x26c4a786351b06 0x78631a809a8397 0xb1416680470529 0x7f61a986b304b6) (w 0x1aea102c4b1129d 0x26a10ec09b0c72 0x21140cb425b8c72 0x13fc40182cf003e))) (q (q (w 0xcd43e582710af6 0x38c6b485b10b5a 0x1c9c01b862f0396 0x254c4b1817302ee) (w 0x51c12d85890136 0x253c38c81e112b6 0x1bb41dd83d0803f 0x20c419a873501e2)) (q (w 0x814104862f0e12 0x26c00f81e5123e 0x256c10e825b02d2 0x26c0c7815903c2) (w 0x22ec5668100803f 0x19340ac841b003e 0x19c072401f8136 0x78400f8170806f))))))) (q (q (w 0x111c55d8118803f 0x10d204dc35d0eda 0x26e1d9809b0402 0x1fb2072c27310fd) (w 0xa0c1aa855f123a 0x18e41aa41018cba 0x406080861502b3 0x1c1a0b8c3b303d5)) (w 0x376a0c7c62f0c72 0x172432e88b70a2a 0x242a0cbc61719aa 0x72e1fb84131872)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,1805979735667294212),(3,900812294652584073),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(12,11953868503918762827785),(13,8264843990133075779605),(14,623989789773296736689658978329),(15,1474612),(16,7859182269645496508573),(17,7121168344774290382871),(21,4888627757516640124024896825491624),(22,2072663),(24,1135006623242330236),(27,328779816906178577),(28,262463237633904823839481896966),(29,4381527900321665979234004776460436),(30,8412530502476195242009),(34,7969822190145161560199),(44,64681257979041852273532953),(45,328789163828887559),(46,76171219011327288455594156),(49,74357719596865824150069253),(54,981897982156013608),(55,178283314408939000453610389508),(56,711652309847171095),(57,65288783381669163635449991),(63,40546241087151246336802813209816236200),(67,454914145604149284),(68,135802035544228),(69,623982534557883851904196485142),(73,238715522013962260),(74,138553566331004),(75,8449514115399096279176),(76,8117526747124300128389),(77,1139543209829376153),(80,61662338081325388810788996),(81,76170886965429260732661884),(82,7181475908),(83,137455128600766),(84,138550613057660),(85,4169428086949006450729),(87,132506655170726),(88,328798509677707281),(89,1182079708640177267210661022146486275846348806),(90,1085494517682479280),(93,495452588557656105),(94,32039928803546089866297350),(95,14457058364756316040223320748928999442),(96,117661972824128),(97,138554371768461),(98,8892393620597372477639),(99,623994323909329222978881552548),(100,454899300049461268),(103,3800470685280138551328),(106,1085493418036633776),(107,1031448024424554697),(108,139103590645934),(110,3025504735912993669139),(111,7969822190145161552008),(112,896314743211597958),(113,5838921747),(114,247725470450524196),(115,7859218306690463473817),(116,968373436022988947),(120,1085494517749522601),(122,623994626140793147579660828796),(124,14942159953224739758086),(128,4564081967968644696214344920408150),(130,5755775993855332311065),(131,8449599694789079015577),(134,8449626716386507530413),(136,14647097636781151133702),(137,828761848245624985),(139,7933059319581075726472),(140,132504104681649),(143,391842306719981593),(147,76171218997757654090457127),(149,117110337872019),(152,463904850171043881),(154,954848893111279751),(155,1085494519158989007),(158,9002880402215824334996),(162,56630687506439),(165,495452590436704303),(166,14647106643980540108804),(170,8449568167941815607444),(172,1013429777288757334),(174,1112516666678870180),(176,247725469846462489),(177,7933005276386017091719),(179,144296506903556984054941029831053173661721),(181,869294244891926676),(182,869283249305419806),(183,623965305704567212475718901785),(184,1085473625216385177),(190,8117540287063461625989),(191,4706086068968265568331064403099785),(195,8302025742199268319385),(196,9003096602489420095689),(199,123709421158604),(203,76472860089345896334229590),(204,1085493418036633764),(205,1013416031178399892),(206,626467786025566774630070681732),(207,3800421132487614603289),(208,12953575596),(209,12483674284),(210,4949472509843348838667799039115285),(211,1008927826794610844),(217,8302007725051375820960),(218,106115691282591),(219,382836208453361669),(220,686637330334322542662908309107018839496975454478841200644),(221,1139516820744904852),(222,623995533130310267332200071364),(223,76171219038349435975893196),(224,139104597287117),(225,1085473625417703581),(229,64684652652829924252860441),(232,106115221422225),(234,1067476271821914268),(235,106115355779217),(236,15101165703),(237,1108018015457779889),(238,9335178533707510620334),(239,981897982156210240),(241,9335160519309470924981),(244,106115221414033),(245,132504104665248),(248,391848903789715476),(250,8264852992934283845665),(252,711647912471830561),(254,72846267165480795585749161),(256,1139543209829458101),(257,1013423179547607080),(260,132506654875825),(261,106115355779241),(262,1013429776953188487),(263,981897982156251301),(264,4612140935871527010377),(265,9224412494277075681458),(266,9298127371192272715900),(267,130618134565625864),(269,8486204891529061244949),(272,9298028309043504709729),(280,8892344074404938064017),(284,3210062267335139647513),(285,97317852356646),(286,13503521121745284743238),(287,486444287844851717),(296,88255311515560969450618884),(297,247607956756593339174915981316),(298,3726688205987186515988),(304,8449626716386238996613),(309,869283249036984348),(317,8449478080004806123673),(320,10846928735012546469894),(322,10847144912193109417990),(324,1085494519158808745),(329,1139532216055480416),(332,8892344072205713907872),(334,1085495069048963248),(340,22542538678277),(341,250089278182088114108220383238),(344,8892375591354986004653),(346,13691510880),(351,8560226109437797523465),(356,8892375604549595439277),(359,262474421489161483201370275844),(360,41874596679318617930551322801049206809),(361,1135026966690889852),(362,9297807599672186118169),(363,1035947774888738918),(365,307041168638452088749129302044),(368,138549069094942),(369,138553498411104),(370,391830761847857172),(375,604187585475324561788092661965),(376,486444289657118765),(377,238713322386694149),(379,8449568166842304110745),(381,17614360195764928077432756408097587204),(383,9335151485721332916377),(389,105007051874342),(391,106115221553324),(392,2271884921785777626877429379833922),(394,307041168638452088749129244700),(396,106115221495968),(398,97926681115946059326627910),(399,9335047910077265846336),(400,9261337509272361509036),(405,5111771402567281864138860839272596),(407,47832917008415),(411,58336611337101117405700117),(412,436889300593090577),(413,80273342496881),(414,1085493417432424617),(415,486445391383273513),(416,463918595274367001),(417,106114214764697),(418,1139543209829376169),(421,139103590424767),(423,47833453879327),(426,981902380337037398),(428,72845197002109746018394248),(433,328789163828871193),(434,106114214789273),(435,3800308532600386084889),(440,3800484172986658979881),(442,17613974854745491238302311272268480516),(443,1108018015122235569),(446,139104731390142),(449,68723436593188),(450,135802035544212),(451,463901001544704022),(458,101167217803412),(461,8892199942721033732249),(463,436871705521209361),(464,14905446628856040955950),(465,8264952076524132671509),(466,8892402623947866505385),(478,454917443333464069),(480,138554573062268),(481,33539064520726),(482,69218862422775455957721223),(483,3726683684792017559557),(485,123158188236896),(486,864771401797632125),(487,3800421122591875735577),(489,8301791526421677801502),(492,1139544862318141631),(493,139627533044989972),(495,170158797070203461017491916287379673071620),(496,391830211957825556),(497,1139544862318452929),(499,8892371100950370828488),(503,1139543212447031489),(505,8560320698774204096645),(506,1013398437112578076),(509,8265001619418568646711),(517,8043730788922128744582),(519,60480052568134),(522,139105000128717),(523,67705675501939923146432565),(524,72845750530553640209686664),(526,67708000323183396313637017),(527,3800421132488487018521),(528,619044377436069533701337759928),(529,4706086071084070274140598082797721),(530,106115624206369),(531,981897982156275784),(532,3800484178484686872608),(536,9335137994707015712788),(543,80273342496835),(544,255045269985431162929767718921),(545,131402243891334),(546,32039670540121858879045636),(548,108311694327940),(549,109411205955716),(550,116008275722372),(551,124804368744580),(553,1139544862318362798),(554,8301989644124694175767),(557,8560262142083443753095),(558,9076883578784056991945),(559,2150190454793806905467598824349700),(560,11953868503918762827780),(561,1139548160047816861),(562,97926681115942210632744964),(567,73752444949314405024342149),(571,1031444175731146949),(572,139102986543277),(573,1139523418150256797),(574,1026937276964839556),(581,76473561092643945134571725),(582,262473817100029646079260827668),(583,12027664488512367419398),(584,382841706145816605),(585,56631627382820),(594,609136323133350497794323972231),(596,72846304058985437423017992),(597,1035941177416278150),(598,1035945575865442438),(602,562979093835259945),(604,463924642991120452),(608,463918594066292761),(609,7859218305040390627481),(612,47833453879321),(620,59380540940356),(621,37480832969660160073408558),(622,50033617788953),(623,463924641380319239),(624,30225949719762040749342724),(625,30830486416546749686530052),(626,463901000940683272),(627,3689691127350883926025),(630,112709740839044),(632,1012666085185398941849200246788),(633,113809252466820),(634,1135030266232430748),(635,869278299288141848),(636,120406322233476),(637,106115020169376),(641,3210062261837581459476),(642,463926292258414633),(643,1139536614236217537),(644,64078898002561989708537909),(646,7822104082230603726903),(654,76473561187226685007274180),(658,604180935829842289425464361095),(659,1085487370991116421),(661,56631426162767),(663,15053101672080754704428),(669,454903699236659205),(670,626462949805711934653841612936),(672,950370032562618505),(674,5838675987),(676,8892375605650247983280),(677,131956496498800),(678,8892235973167320187033),(679,1139531664151920805),(680,124809201172684),(695,463901001410486280),(696,391830211957825544),(698,16107962433),(707,9076770979995400216723),(710,8855198339041673674776),(716,869295894494961809),(717,1139516820744765464),(719,990910679573102740),(723,34088551882774),(727,9335047913926496157736),(730,2150098843603716459575852614696964),(731,1085473625820340369),(744,70126147164368727669645445),(749,16980345045),(750,2150150844642001512495154605703212),(751,8302025742198798286993),(752,609138438975003871660595593416),(753,1040457422299799716),(759,2150185501824244315472405742198790),(760,1085494517548261569),(761,3726625148993387438100),(763,436866207963070484),(768,4706086069875033720009534223843460),(771,604181237950540141056274514052),(813,14160683030),(817,1031441426146336915),(819,15436906723),(821,17614035657403322253988199937570127876),(822,86867257270295),(823,123159665287326),(830,68009936535594184767242373),(832,391843407506776071),(833,990910679573102613),(836,391843406298685460),(838,544758907138594382882588139556),(839,1067409743314067497),(840,454896551404675113),(841,414377898989232148),(844,8892402629996791210129),(848,1071984270166769830),(852,75566755925857045459648666),(860,76473450452711899523522708),(862,56630687965263),(863,65965089389670053909351535265074847765),(864,68009752068145200797679752),(865,74357719601440902301991080),(866,382851053202612229),(867,454892702778236933),(868,117661167575174),(870,131955758202966),(873,1139531116745236676),(875,382843356084346909),(876,139105000153324),(877,563005485335814217),(878,4612235513113438691357),(879,13429788193594314162220),(880,72541378852456033883185205),(888,382835107532316680),(891,2029380556482567970841),(892,121502545084448),(893,1135037413527748780),(895,486445391383535689),(896,328780366661976081),(897,184664628830322705),(898,1648379043718479918),(899,981902380739707084),(906,436865108451442708),(907,436878302859436054),(909,76473265944738765915865238),(910,1130522268155822230),(911,463901001746030614),(912,562980193548083225),(915,17593863946245),(916,68009752068149049088393352),(925,810733705035423879),(927,132506655170695),(931,73752777004220180550230212),(937,972894631259168916),(957,16980336853),(958,1085473625820438681),(959,463918594066292767),(960,1013428127954018461),(961,9335043375135449325609),(964,3579060193705750372372),(967,74357940935341591244529842),(969,864771401797632097),(972,14499438108649850052614),(974,604183655912936430039030857749),(975,50583239294995),(976,8302007727800557576352),(980,15052921508301967499268),(981,16980476124),(982,76169705981937644399722528),(983,382838957366747161),(993,9334507411594212311060),(995,1751936540138848260),(997,1769950938648330244),(998,1787965337157812228),(999,8117540287063797563573),(1000,1751958533056086060),(1001,1823994134176776196),(1002,1842008532686258180),(1003,486444291267928132),(1004,1013427027301343385),(1008,8892344074404938391697),(1009,3578916070821227339793),(1011,118210385412126),(1012,73752555643291296035217556),(1015,8302012198407855849541),(1016,604183655912936430039030988932),(1017,68009752068154546646532232),(1018,106115221422129),(1019,3800358072196287201305),(1021,138552828133500),(1024,995412629462950021),(1026,328785314934104084),(1028,8892402629995449065648),(1029,972894630655205523),(1030,562979092895604761),(1031,1783483730447679532),(1032,1008886589873487937),(1033,1819512527466643500),(1035,16980476085),(1036,1130530513351966886),(1037,131951194325124),(1039,609139345669368582627912630404),(1040,138551887798344),(1041,3579051196402905620505),(1042,131955758366832),(1043,1085473625417687185),(1044,72846340934460285912662212),(1045,3350845),(1049,138554572472344),(1050,138553565610014),(1052,16913400000),(1053,3252549),(1054,117661972627496),(1055,2150098842696874520912291057254404),(1059,7121235933950925750294),(1061,1022440824767094985),(1062,14610298737421724516418),(1063,138554573062240),(1065,2271892347914856037619194541916176),(1066,16913400032),(1067,71335183677961896652873934),(1068,8302030245798761267240),(1070,9003024534998502449353),(1071,9297969744653746610197),(1072,8892371100945806835844),(1073,8892362091552025682056),(1074,596757224676790201967589916696),(1075,76171219038349435975893189),(1076,80273342496875),(1077,1085495069048963265),(1078,8855419053362740609158),(1079,1026900988382969956),(1083,900800198816596040),(1086,954843394345042004),(1089,864771401797632064),(1090,1134987379439861884),(1091,562979093835128857),(1092,963850593599782998),(1093,80273342496822),(1096,869294244891926661),(1097,9003002018649833971859),(1099,132504104460433),(1101,85770229178396),(1104,657604719426961424),(1105,8855473075661373423669),(1110,463918594066292758),(1113,463909248217456662),(1120,684627416702812184),(1154,711649014467035166),(1168,8892362086054467592393),(1169,1035908187637710950),(1171,9298244508218461790415),(1174,869295893689606193),(1175,81917307691044),(1180,1008886589873487968),(1230,391848905400557599),(1232,486444289657053225),(1234,454900949786730537),(1237,67),(1246,1085497268071956649),(1279,123706332741662),(1298,463909248217432086),(1299,56630687899670),(1301,5838888982),(1302,391847256133115935),(1303,139104060408021),(1306,7969952822025367494789),(1308,292763116192899097),(1309,47833453682713),(1313,9297884160865784561694),(1317,16980541660),(1318,8117540287063797440665),(1322,8006643616846426308648),(1323,16980345013),(1324,977365238222061640),(1326,977365238222078024),(1327,64987179143083960426365063),(1332,73753182891143743537709225),(1337,436895897662758932),(1342,16980541676),(1343,137454927274174),(1348,954869236693827668),(1349,8117540287063462060180),(1352,30240126828564),(1353,139104396026076),(1354,16980476083),(1358,8855126288044705611828),(1360,1139548161054744749),(1361,1085473625820561577),(1362,968384434159108228),(1364,139104999932117),(1365,139104999932085),(1366,869295894964723865),(1368,16913006689),(1370,66498779337637093843304582),(1379,139104395952333),(1380,139104395829405),(1383,7895931627206777421888),(1384,725165861937872960),(1388,16980386005),(1395,869295894964707481),(1396,7969952819276588228756),(1399,8560320698775009566884),(1401,5829855722268025618455),(1406,32989040255012),(1408,34088551882790),(1409,454892702644117542),(1410,436895898602479645),(1411,8412616123095850721344),(1412,1085498367650955437),(1414,16845750444),(1417,810733700538114069),(1418,414377898519330836),(1420,184665178586136593),(1424,382836208453320729),(1428,382835108740366361),(1430,887253111956381721),(1431,864776896871931929),(1433,131957302001805),(1434,7895855029175781105673),(1435,247720521641435143),(1437,139104731644094),(1439,30240126844950),(1440,138552894521374),(1444,3726571094801937383449),(1445,277330607695589446404865884176),(1446,8449599696438547423365),(1450,9002984003701568995476),(1453,1085498367650930864),(1455,564567155623429272985993978004),(1456,562996688168656916),(1457,8523413684433733386406),(1458,454910296507842580),(1461,1013416031379914909),(1462,463918595274367017),(1467,1182079702824601934320332160512943456423944196),(1471,68009752068147399820951688),(1473,101167217582213),(1476,139105000104165),(1480,101167217803285),(1481,9076843046387410083975),(1482,8301904132363334844569),(1483,7969952822025031950489),(1485,1071983718196297894),(1486,124806919266468),(1490,968391031027835033),(1491,1126035159524974767),(1492,1139534415280054432),(1493,8892402626148500578480),(1495,1080950779504418839),(1496,53332421550148),(1497,60480052568102),(1498,70126220906302428157116551),(1501,56631627399206),(1505,9298239956233342033961),(1512,16913399873),(1513,1134993975838171159),(1514,1085473625417818272),(1515,292763115253374996),(1517,9298185943824139460677),(1522,6789217026189180969028),(1523,1080994217999442085),(1524,68726255427661),(1525,2150190453584585897409895756611588),(1526,76473413554722347943174292),(1527,328785314934104086),(1529,495452590638030889),(1530,8449599694789079015572),(1532,8523364151435908554902),(1535,1080983771162443888),(1541,9335043411426850447508),(1543,247715573772001300),(1546,247715573772001288),(1548,3911173669917072728105),(1549,8117490718327281189009),(1550,463924642386993193),(1551,65289669037080275546341511),(1553,1139528917520589001),(1554,463926290647785513),(1555,1126035162947633327),(1559,139104395894989),(1561,9076770979996205637767),(1564,279253416822431769),(1567,7895918079571503816727),(1572,436889300592959505),(1574,1135030266232406172),(1577,454892702778163205),(1580,106114684543133),(1582,307042983687519092713074475052),(1583,463893304023654407),(1584,144296838723706290810476723457673614475268),(1588,13429788193594314162225),(1589,25390246441303524251942918),(1591,1085494518957662409),(1592,454917444675936324),(1593,463909248687333417),(1601,56631627227183),(1602,454914145603756037),(1605,59380540940324),(1606,262473817100029646078455365636),(1607,126458200121478),(1608,134702322122836),(1609,65289410679069454651039877),(1611,360328107062009881),(1613,4612140933121606918180),(1618,454910296508121096),(1620,454889953395154949),(1621,76170185763930494244798588),(1623,81915763957782),(1625,138549740183592),(1628,126457260597382),(1633,959367887847833748),(1634,9076770979996407218326),(1635,9335160518762198188206),(1637,307042983687519092713074475045),(1638,2150158273491163044395282002550788),(1639,138549740314664),(1640,463918595274121235),(1643,8892393620598513279152),(1644,454914145604149268),(1647,247720521574326289),(1649,9003002018649834406021),(1650,9002898418264070848646),(1651,238708374383042582),(1654,8117540287063193264261),(1656,1044962122311262409),(1659,106114684543129),(1661,382841706011574301),(1662,1085495067438293168),(1663,463926291520200745),(1664,70126147096801536703266948),(1666,8043649699386536173714),(1667,72846340934460285912645768),(1670,64987179224159199817810068),(1671,8302025743848535761049),(1672,391843405828882440),(1673,8449581680390569533588),(1674,382823562458898454),(1675,16980287645),(1676,562980193548083220),(1680,9076770979996205965462),(1682,279253417023758361),(1683,9002984002601856114836),(1684,33854018603818425759678508),(1685,292763116192899092),(1687,72846340893922941463986312),(1688,32989040254996),(1689,8892393620597372362921),(1691,8449599694788474871961),(1697,139104395952301),(1698,8781695141207319584934),(1699,16980517093),(1700,62871706577752443885592712),(1703,1049465172316979241),(1704,65289632116568881095712903),(1706,1085498367919382704),(1710,1139534415213011140),(1713,72846340952479632224264361),(1716,47832447107094),(1717,981901280825409620),(1719,1098981125765111972),(1720,1031430430090764457),(1721,591805464962424588981524570308),(1723,1085495069048881318),(1726,981897982155882520),(1728,47832917008406),(1730,76473413523137769741950997),(1731,238707824627228694),(1733,10846928735012546469897),(1734,1008927826928844958),(1738,454910297112125460),(1740,454917444139032612),(1741,8892344070555641061533),(1745,1031442526463664276),(1746,9261364524271848161428),(1751,70126220951342272520454278),(1754,139104396042430),(1760,65289927187903518518485139),(1761,47832447107097),(1762,959367887847833753),(1765,16913399905),(1767,9076870068535266394247),(1769,131956428742752),(1771,711654512695975969),(1773,1013427577728630870),(1774,626462345010679638975304089672),(1776,3726625153942532038681),(1777,1022438075987951764),(1779,252559716987521837668862312452),(1781,8412679160296561352741),(1782,6789194545579271716903),(1783,9298059812248247607377),(1785,262460819745340580137078677510),(1786,1008926177124515936),(1787,9335137999664684048585),(1791,495452587550883862),(1792,495452587550908438),(1793,81919790981202),(1794,7121303483549437304856),(1795,454892702778335252),(1796,7822122094977765023765),(1797,954848886466486293),(1802,16913006705),(1805,391847256133091353),(1806,391847256133115929),(1807,414377899526103069),(1808,3394583752918373408805),(1809,55531914371117),(1815,3726625148993857298457),(1821,76468284715779237832204329),(1822,1085473625820364945),(1823,6789194545579405934629),(1827,132506655170758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970121 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63a0f0c6391bb5 0x7bc453418f832e 0xeec15e86c102e6 0x1eac21b84391666) (w 0x4fc52b8a4b0ed2 0x25cc463863d1216 0x684463801f0206 0x156423c8ddd14ae)) (q (w 0x27440c784eb0c36 0x63e4f084af032e 0x17543178ba90e0d 0x182c30d8158832f) (w 0x172c3178100840b 0x115c4d0410193a2 0x7c3b486d113c6 0x186c52b8a4b0f56))) (q (q (w 0x18e449f862f0e0e 0x65a10ecad913a2 0x18e456c821d06ca 0x27844f6818f1382) (w 0x27ac36687bd0f6e 0x65e0d08438831f 0x18e43178ac706a9 0x186c5634205840a)) (q (w 0x816102818e843b 0x65a12dc171003d 0x1c2410487350dda 0x100c5bb42758abe) (w 0xabe1ae84388507 0x141418d84031a51 0x9144b98bf306ce 0x1fbc46382af127e)))) (q (q (q (w 0x1bb40d08c8b0ce6 0x198438c89e70da2 0x337c453424593c6 0x1bf40b88699118e) (w 0x25cc6128bf3003e 0x279412289e3127e 0x197431e890b04ea 0x27b43dd898b0abe)) (q (w 0x10e215ec18f040a 0xaf41ae87350f66 0x242c13a89e5048a 0x63c2af865d0c7a) (w 0x8144f687bb1316 0x18240ac424583c2 0x42468c42758c2a 0x18743068158857b))) (q (q (w 0x274415e88eb02b3 0x13ec00f897304ea 0x42458a42d993da 0xb9e2f6815911d6) (w 0x37ac173827513a1 0x1eec4c5824505b2 0x912173c20513da 0x9e40dc427584ea)) (q (w 0x18b20dcc9a313ce 0x6e44f2862f0be2 0x164439e87410dba 0x321438c88eb01fa) (w 0x27044f68be90bda 0x9d40ac89d100b2 0x7c0b88973118e 0x91416c893f05ce))))) (q (q (q (q (w 0x1eec4c5818f13c6 0x35202cc20513da 0x376c0acc1990476 0x21ac4f2863904f2) (w 0x65a0dcc5650d62 0x6e449f835d1ac6 0x72c21c41b98d62 0x13ec1ae801f06d6)) (q (w 0x104c1b3890a8477 0x15bc198843907ee 0x24fc03584a913ca 0x6e60dc89c10476) (w 0x53c40781b70f99 0x242c20184050292 0x4c41d584b50c7a 0xdac4d189e704f2))) (q (q (w 0x1b220b8c171003e 0x824723873f1756 0x5c44f281b78e12 0x1b0a0b8c1b9118e) (w 0x1dd438486650d4a 0x10440fe81a08477 0x24fc144839b076e 0x25cc0dc88c702e2)) (q (w 0xd8459a856e82e3 0x5c408041b98662 0x27b43dd898b00b2 0x10e2080c18f040a) (w 0x231c49f89730372 0x5c615781b713ca 0x24fc11d836713c9 0xdc45341b792e6)))) (q (q (q (w 0x358c39c89c10ad6 0x1b9c09f81b70d66 0x6844b9890b0232 0xfdc2088413081a) (w 0x16408088c702e2 0x8144f687bb1316 0x30e44634059831e 0x104c48583f706ca)) (q (w 0x25cc100801f06d6 0xfbc35589c08203 0x37ac09889e5010e 0x17b44e88101127e) (w 0x1bac3d387ab0ed6 0x6844b9801f13c6 0x1e141fb82010696 0x231c5c4803c8203))) (q (q (w 0x2e244f1409b8136 0x26c00f8c2502e3 0x6de6da89e50f0a 0xabc080893f12e6) (w 0x1ee44c589ed0202 0x63c02c89e10f82 0x23ac0f28d1480b3 0x894485813f045a)) (q (w 0x25cc02c8233118e 0x1941d2893e8203 0x1c4401b81771382 0x1eac3c386e906aa) (w 0x79437b801f1556 0x8d4453822d11d6 0x231c112890b027e 0xd344b980590466)))))) (q (q (q (q (q (w 0x274430b876b08a6 0x174c6b941018202 0x2704228877d0d6e 0x306449f86ff09b2) (w 0x63e4e889e70d16 0x1c940c78db513c9 0x1b4437581a10f6a 0x1e1452587490f56)) (q (w 0x295c54989e3003e 0x63e08085db12e6 0x104c3d18d551b19 0x36d41f187090412) (w 0x27040848cd88373 0x9c41a1854d11d6 0xfdc0e58b01118e 0x150c32841cb86d6))) (q (q (w 0x123466c813b00de 0x40c0b98179078e 0x24fc0e5877d118e 0x7c1b584df184a) (w 0x7944d189e7102e 0x19844e885ed00b2 0x27840c781b913ca 0x33c246406f8202)) (q (w 0x1df400f88c70206 0x6840db893f068a 0x279c330806f0dd6 0x27942f6805903ca) (w 0x27444f0818f0372 0x1be3c281710202 0x1df400f86f7118d 0x23ac02c81e5068a)))) (q (q (q (w 0xd54324890b1a2e 0x63c03786210c1e 0xcfc04d801e82e3 0x1b8c4f18171127e) (w 0x27943c287a70da2 0x1dac08089e10372 0x1dac1ec818f00de 0x2742037c97300de)) (q (w 0x1640f28ad91a2a 0x25cc09f87bd13c2 0x89446388eb1216 0x1ef44f08acf045a) (w 0x106c02c806f13d6 0x1594355886a80df 0x167c23383548137 0x172431786550c72))) (q (q (w 0x40401b89c08203 0x23ac07580fd13a2 0x4fc11a88a7045a 0x231c4f082251216) (w 0x1bc4f687b9159e 0x7a080c0590836 0x7940b941719ae2 0x242c080818f827e)) (q (w 0x2b3c46389e1044a 0x27b402c841b0f72 0x27b202cc97300de 0x1f044f087bb043a) (w 0x40602c86cd1316 0x7820dbc36b1a55 0x262c3e089e10202 0x1ee44ef405980b2))))) (q (q (q (q (w 0x9c46e14101805a 0xb0c6b7820a8373 0x27e4168808b0482 0xa5c2d48147003a) (w 0xb401888d50ee6 0xb450589810762 0x12142648980803b 0x2354505801d139e)) (q (w 0x1a2200ec02d0062 0x166407588b103f6 0x23541d88773027a 0xb401088f90152) (w 0x4bc47c83e11232 0x1dcc4c0813d01d6 0x8601680a911aa 0x379c39381e50865))) (q (q (w 0x370c07183f70082 0xa5c4dd8d810b62 0x23540a3868b0762 0x8418483490152) (w 0x2352010c02d1302 0x7401680a90372 0x7601689810042 0x2012010c11d1955)) (q (w 0x16fc4fc89cf03fe 0x3ac05488d50b7a 0x273a018c12f11f2 0x1e244fc85c90a06) (w 0x2a446a803113da 0xc609788f901d6 0x2b42b38b7f0369 0x14c4e788b11232)))) (q (q (q (w 0x344428181fb03ce 0x22e3c489f90d12 0x79c4fc86371231 0x27e208ec17303fe) (w 0x4f6132803d0c6e 0x2a446a81b5072e 0x4fc1ed41b993da 0x235404581b91232)) (q (w 0x4bc01088f90152 0x2604661877301d6 0x43401e408b929a 0x18dc32089f9001a) (w 0x4fc6908919036a 0x3ac018811d0272 0xc62d480a911aa 0x23540da813d0729))) (q (q (w 0x2464086c5a90152 0x2a446a80311872 0x9940d0403187ee 0x4bc4fc8395007a) (w 0x16a401888f90f02 0x27b2018c0a911aa 0x2a446a80311c36 0x4344f6403187ee)) (q (w 0xea461c81471232 0x841fb80a911aa 0xda43b187650062 0x26044a6808b0eb2) (w 0x22e13383948063 0x168430486330011 0xf44fc85bd0ea6 0x2a446a87730b52))))))) (q (q (q (q (q (q (w 0x33942d1410d8eca 0x10da08ec0210ee6 0x8455a811d0cb2 0xde40eb8434823b) (w 0x51c4fc839f1162 0x47405488d513da 0x1d941bd8885021a 0xdec442808b0042)) (q (w 0x142c05f408b8042 0x28a05fc6770cea 0x79421b40a38d4e 0xc40458398821b) (w 0x1dcc010894d1302 0x22c411a84368117 0x4fc5a0411d80ca 0x4bc47c8715027b))) (q (q (w 0x2a446a89f901d6 0x6e609e88d4836b 0x282c13884a716c5 0x90413287f70546) (w 0xe641ca876306f2 0x1ac2d489f9007a 0x368c4e780a911aa 0x18d44fc803d036a)) (q (w 0x23544a687730b52 0x6d604589810152 0x2fa0e5c14717dd 0x2fe3a083ab0536) (w 0x3b41cc85ad06d2 0x280c0bb817301d6 0x273c2608a0b0146 0x26ec4fc81ff0396)))) (q (q (q (w 0x2a446a8147129a 0x2a408e88d483fb 0x1dc1bc87f2823b 0x22c41cc80ad0ace) (w 0x15c40fd80eb1232 0x253408e81771a22 0x2a446a81470062 0x22c0da89ed03fa)) (q (w 0x1de2c487731302 0x1ac0a3810d02ed 0x1dc4e780a911aa 0x6d44f68031129a) (w 0xc0405040779302 0x7345af843308e6 0xe5430c822d0b4a 0x4bc1cc83790eca))) (q (q (w 0x2c6445840a18ee6 0x27e411081e50456 0x51c03b88f90142 0x22c00281b513da) (w 0x2a446a894d0062 0x4fc58c40319302 0x8ac48c80779162 0x27b2045c1e50432)) (q (w 0x2860a3813f1682 0x1940bb80a911aa 0x27e405488d5040e 0x135c23040ad9162) (w 0x1f5427186771082 0x38c2d8829b0e82 0x51c6e184c10b5a 0x15e02f805700d6))))) (q (q (q (q (w 0x22c0568e3d0781 0x2a446a898111f2 0xd64458405f929a 0x2fbc3f18053139e) (w 0x246409f81f302ee 0x22c50a81a10826 0x1ef405488d511f2 0x25344c089f900be)) (q (w 0xe7418081a080bf 0x27b40a383a906d2 0x1dcc1fb80a911aa 0x8b40978619039a) (w 0x764442408b8f02 0x26404f81d70352 0x18f448c87031162 0x18640e681c90872))) (q (q (w 0x27b40a3812f045a 0x22c05488d50f02 0x25344c088f900be 0x273c2ef88b080bf) (w 0x18540bb806b00ca 0x22e317863905a6 0x2662d48da30079 0x27e0518bef139d)) (q (w 0x273c05180571405 0x25344dd81cb02ee 0x13044f640ad827e 0x273c0758098821b) (w 0x2a446a8bef02e6 0x26404589f88133 0x2a446a8919027e 0x4340568a0a8117)))) (q (q (q (w 0x24640f3808b13da 0x2a446a894d0b12 0x5da045c05f1302 0x18f4045405780ae) (w 0x16b43a280be815b 0x280c0bb817301da 0x7fc0e589cf0146 0x51c50580ad13f2)) (q (w 0x26ec2c489ed021a 0x260405488d5129a 0x73c5a0405f80be 0x1da02fc08b00be) (w 0xf44fc8a43046a 0x2a446a841b0b52 0x51c02b407783ca 0x15e50181e51376))) (q (q (w 0x162402b807713d9 0x235202bc0a911aa 0x17c0f280a91632 0x2644fc4077929a) (w 0x79403b88b1046a 0x235409e894d00be 0x282a03bc9810152 0x27b40868147013e)) (q (w 0x17c0f2805700ee 0x2a446a894d1302 0x17e2fd89de80af 0x1de3b782ef03bd) (w 0x341a045c373107d 0x15940d98c8f0092 0x27e19382948133 0x27da051c51f17fd)))))) (q (q (q (q (q (w 0x245c09f86350bee 0x2b601689eb0c8e 0x40c6c28c0b13b9 0xb44f580ad01d6) (w 0x372c31a89f6815b 0x15642a540bf815a 0x23dc11686190cba 0x44ee85c90e42)) (q (w 0x2fc4f58dcb13ee 0x2b64e680ad142a 0x27aa05fc13f0bed 0x172441240ed8c6a) (w 0xc4c17d410d8b86 0x4761b585a70756 0xe20d4c64517fd 0xedc2c683511c7e))) (q (q (w 0x228c47b827d04fe 0x104423d82951602 0x28341fb81a1081a 0x234c31f81a9136e) (w 0x126c504849d015a 0x372c01689eb139a 0x28242078a008367 0x1da43778a7c836b)) (q (w 0x6cc59d86fd036a 0x6a43bb847f0936 0x372c01689eb0c7e 0x145438d41b3939a) (w 0x161c2a0853d0a26 0x18fc0d481b30b76 0x2b43bb88d30b8e 0x372c01689eb139a)))) (q (q (q (w 0x144c28a87aa8367 0x18fc0d4846b099a 0x20c01689eb0b8e 0x57c0ad881b0b72) (w 0x372c01689eb0366 0x6a605688d3139a 0x27740d9c7a10a95 0x407641b58002)) (q (w 0x27da0e6c9f70397 0x173c0e689dd0366 0x234c0d489f70466 0x2a2a056c9cd015a) (w 0x173c09481a98c2a 0x37040b1881a8367 0x11440d41cd9926 0x44ee8a9d0256))) (q (q (w 0x173c64981cd13d6 0x11600f83b30466 0x22095c1b51399 0x4ac07641b58c7e) (w 0x119c657859e81db 0x7942a5812b8c2a 0x75e1128917027e 0x234a0fdc4990995)) (q (w 0x2772022c04503ae 0x2b407680450396 0x1164e6810d139a 0xb40228dcb13ed) (w 0x43632380ed93d6 0x72e1d985c70399 0xf428385e517fd 0x292c40b894b0a3e))))) (q (q (q (q (w 0x16a46e584fb0eda 0x141c2f280a2839b 0x234a051ca4b14fa 0x7c4e681cb039a) (w 0x3b402289f7015a 0x68458683d68397 0x56c68641cd8346 0x75440b415b822a)) (q (w 0x57c38e8dcb1556 0x5aa0ebc5c7093a 0x75c40d812504ba 0x27dc11384c302b6) (w 0x6ec6e5415b8762 0x234c09f817301d6 0x79448b89f702b6 0x11405689cd003e))) (q (q (w 0x4360e5810d01da 0x372a0adc1d71035 0xf4051c7710146 0x56a0ddc94b0b52) (w 0x7c0948125022a 0x27da0adc22713ee 0xe52051c01f0146 0x295c0ad81d797ce)) (q (w 0x27dc6e5876d14fa 0x295a0adc01f0766 0x56a0ebca7d03ae 0x4340dd88d30146) (w 0x1144fb80ed0396 0x25fc4e680ad003e 0x7c5898e08808b 0x2b61ab82b08147)))) (q (q (q (w 0x3b64628001118d 0x275a086c5c90351 0x1ca20adc9e50002 0x8b421c41a986c2) (w 0x431a89c08377 0x77400f41cb937e 0x1fec00e803083bb 0x2a446a401d93da)) (q (w 0x7f613188908063 0x8162fc85ff11d1 0x1ba105c00113a5 0xb44f0406f805a) (w 0x124c28580188433 0x142c63540199916 0x88636a8674843b 0x2fba11dc2490d19))) (q (q (w 0x273c48c824583e6 0x98e4008ce284bb 0x9d638584a10d41 0x5f2131c2630fe1) (w 0x16c20bec0091002 0xeb20a9c153090e 0x22e4d583a90116 0x26ac07286810bdd)) (q (w 0xf7a144c24906d6 0x1fa2157c9ab07d6 0x2e4c5da42d18b02 0xb9e1208afc85b3) (w 0xbae49d84571279 0x102a17ac147187d 0xbee2ac8553041a 0xc06007800d10d9)))))))) (q (q (q (q (q (q (q (w 0x102a182c13f04b9 0x189c1804309801a 0x188418043278c26 0x191452583298c1e) (w 0xcd629083068667 0x26ac40786bf0a05 0xdac0a383ab04e6 0xd16317830084e7)) (q (w 0x28c47483db1211 0x12d413940a386fe 0x16bc554434786d6 0xa6431d806c8693) (w 0x106c47e83d30c62 0x24fc32283488697 0x32cc1a4c785005a 0x205c0ea8a5686a7))) (q (q (w 0x137c22241d58c9a 0xbac2f889450a56 0x2c142ca86510e82 0x17ec4a38b15049e) (w 0x13fc49e810906d6 0x2e244a1863f00da 0x7c3de894b0c8a 0x191c47e81ed03aa)) (q (w 0x24fc3dc894d0f0a 0x6c41a9893d0002 0x2b2431f806c8363 0x20f43de894b0c8a) (w 0xd846a441d59a2e 0x75465942eb8456 0x6c649a81b111b6 0x18603080ff02e9)))) (q (q (q (w 0x19740eac63910b1 0xd5631a893e86a7 0x6c44a083598002 0x24f41a48cce86cb) (w 0x50401b434986ca 0x16f449f89ff06cf 0x295445c88991282 0x236a1cdc5890362)) (q (w 0x6bc47e81c70ae2 0x36920d7c40d0826 0x18e453f88590e96 0x2440128029035e) (w 0x33402980070086 0x1a6435280c301a2 0x22e4317870910d6 0x8d42b5802d14aa))) (q (q (w 0x252c49d839b06c2 0x25042de893f0692 0x23f2003c5890362 0x2514242863d1476) (w 0x295449f88b9000e 0x24ec0d889410b7a 0x7543f040078b12 0xd244a581b11282)) (q (w 0xd4c2ab82028053 0x4fc01b40438532 0xd2c1b3893e835f 0x8cc45c80291132) (w 0xd244a580070086 0x18d449d81b11282 0x24f2003c1b11282 0x2504003802986b2))))) (q (q (q (q (w 0x10c41e40078362 0x1c11985cf0c6a 0x6c44a083491296 0xa42e483528087) (w 0x2e4400f40298aca 0x18bc095806c838f 0xd9449e85c90c72 0xa40f283d3027e)) (q (w 0x1c49a80431172 0x6c44a083491296 0x1aac6a240078836 0x10e24a8d508053) (w 0x1d0c3a082551651 0x11b4211406d8206 0x1aac2a4412b8b9a 0x4be097801e8363))) (q (q (w 0x1eec003c007126d 0x2534016835483ab 0x1f0400341d583aa 0x7a003c1d51282) (w 0xdec00f41218242 0x80e3b782ee83ab 0x7a12ac3b3003d 0xe5c00f425784ae)) (q (w 0xd261cc801e85df 0x7a094c129003d 0xdfc099434b872a 0x45608a801e8267) (w 0x7a092c125003d 0x1dcc00f43538eda 0xd663b8801e86ab 0x7a1b2c393003d)))) (q (q (q (w 0xe4400f43678762 0xde61bc801e86f7 0x7a12fc25f003d 0x99c00f426584ca) (w 0xe461bf83b884cf 0x9ba134c37f04d1 0x293400f426f86fe 0xe565c1801e8727)) (q (w 0x7a1cbcb97003d 0x2e7400f4399974a 0xe765f2801e8737 0x7a1cfcc91003d) (w 0x28d400f43a594ae 0xf601e801e875f 0x7a0f1c1e3003d 0x34dc00f42018402))) (q (q (w 0xece672801e8763 0x7a1dacaab003d 0xdfc68040e981d2 0xeee6e0801e8773) (w 0x7a1e3c59b003d 0x66c00f40898112 0xe8e1bf83a28337 0x7a13dc27b003d)) (q (w 0xe1400f4097812e 0x44e089801e870b 0x7a0cec37f0339 0x153c00f43c987e6) (w 0x39e073801e87a3 0x7a0b5c16b003d 0x1f3c00f43d39b8a 0xf66405801e87af)))))) (q (q (q (q (q (w 0xaa1efc37f10bd 0xdfc03f402b86fe 0xf8e1bf852480ff 0x7a1f7c37f0e75) (w 0xdfc0bf40a98152 0xc6018801e82ff 0x7a00ec01d003d 0x8400f41fd83fa)) (q (w 0xfce40b801e8043 0x7a1ffc37f0c01 0x15c00f41b38366 0x7e0eb801e80af) (w 0x204a095c37f0255 0x1fac0ab8403080a 0x1542001c0030fa6 0x1d9a0abc69d16b6))) (q (q (w 0x1f4a0ebc78d06f2 0x13b202dc5b500b6 0x265a1bfcced0236 0x19141804045808a) (w 0x101e133816a8803 0x136a204c22f04b5 0x4c419f830d077e 0xfcc4ea83710346)) (q (w 0x1ba45c489d70e1e 0x277c3c28db51676 0x35ac3dc84ff13ba 0x18d431f864513a6) (w 0x77a186c7771512 0xa1b8c6150c12 0x15e41d583a709be 0x53c1d543f38e8a)))) (q (q (q (w 0x326c043440b84ee 0x1ac433f440d88ae 0x21d2211c4690dca 0xfc636f83f11056) (w 0x10d2215c34d0869 0x10ce0d081a3174e 0x111e358852709a9 0x2c02229c2411b31)) (q (w 0x378218bc3170636 0x3bc10e4461888a 0x2ca433a8a910926 0x55210ec36b0cc2) (w 0xb402c41558246 0x12642bf8c8e88d3 0x173426a86a7099a 0x11c623686630a82))) (q (q (w 0x18840c882551071 0xc2435883b10252 0x11c4256804d0b02 0x133426a86a70afe) (w 0x198c2a085cd08da 0x15fc20e839088e7 0x17342cb8191031a 0x15fc256804d0c2a)) (q (w 0x11b426684d50d4e 0xc2423985410b9a 0xbdc331858108e2 0x1edc68789f8809b) (w 0x1142e68dcb1072 0x1fc3778bd1095e 0x11c41848473009a 0x1dbc17b84d50d62))))) (q (q (q (q (w 0x16043b085cd08da 0x18aa026c6630a82 0x1ee46e9407f8a26 0x155417d8854831b) (w 0x198c2c085130612 0x1ac442a42f7809a 0x13417d82f70256 0xc22095c6630b02)) (q (w 0x29a426885150a62 0x1734236876f0d6a 0x198c2a085810ec2 0x15fc23442f7809a) (w 0xc22095c2f70256 0x4ac1d885130a66 0x1363318581009a 0x18541068c1f0601))) (q (q (w 0x1ec083846d01ae 0x13423786631036 0x1fa095c76f0b9a 0x1334194820d8bca) (w 0x1ec2e6849d0086 0x16401688548087 0x198c40d812b0086 0x41c3b785cd08de)) (q (w 0x10e236804d02aa 0x1354265807b0895 0x144c2f2800c8257 0x1ac40958555020e) (w 0x10c331876f08de 0xbde23685cd009a 0x1344315808d0339 0xbdc22584f9089e)))) (q (q (q (w 0x1ac409585130aca 0x554083846f0086 0x198c2e6804d072e 0x215a021c46d0ede) (w 0x13631585510dc6 0x144c2b285550bca 0x41e358846d0996 0x179c68980e10425)) (q (w 0x178c0c4862b0b02 0xb4070c4f5095a 0x1934083876f0b52 0x308c369804c8257) (w 0x55649086b108da 0x2b4017835d04d1 0x3134358819901aa 0x19346d181551562))) (q (q (w 0x862017c12b00b2 0x1dbc070412b8c2e 0xbe017812b020e 0x3c15985370e6d) (w 0x9c181813304d2 0x1d5c0ae867f1a26 0x10c236876f0eaa 0x185406b85650d62)) (q (w 0x3c22540e190c6 0x19942f1845d004e 0x35c30a80e1191e 0xbe083802f10c6) (w 0x214012817f1a25 0xacc134402588da 0x18ac0cc80d505fa 0x55435880250bca))))))) (q (q (q (q (q (q (w 0x135206bc02f0c6a 0x18d40aa80d7041a 0xbe358846d005e 0x1f421188630c55) (w 0x344c35c83ff0ec2 0xbc00283ef07c6 0x1ac4021846d0ede 0x160c2e88132805f)) (q (w 0xbc2ce859f0ec2 0x1ac4021846d0ede 0x1f4697800c805f 0x16041dc844d0846) (w 0x16745a688930ec2 0xbc358846d0ede 0x11342aa83c481af 0x11b42c183090772))) (q (q (w 0x15540fd40e18d62 0x10f45584107801a 0x15a4397808f056e 0x13442658aef0cfe) (w 0x714225844f1272 0x1dbc0708d130236 0x41c31286190086 0xbc06b86230c22)) (q (w 0x111a047c46d0d62 0x35c308808f004a 0x96358846d005e 0xc2408383c909e5) (w 0x2ba468982d10ec2 0xf64358876f025e 0x132017c46d004a 0x113426583d70aca)))) (q (q (q (w 0x1ac422584ed09e6 0xbc236802507b2 0x41c2ad845a805f 0xf243b083ae811f) (w 0x11b4047802e81af 0xbe358802501ae 0x25ca06bc7b91301 0xf5a083c66d05ea)) (q (w 0x9401785810bca 0x10f4597402588da 0x15c558402f83ca 0x68455140578f72) (w 0x4ae16a88d48237 0x136312860f0099 0xb44638207114d 0x3ac60741338256))) (q (q (w 0x17943218bf51232 0xb446a82d31302 0x4cc2aa855b00b2 0x942df85690f72) (w 0x160418441338086 0x184447641558b06 0x232407580fb17ea 0x7bc172419d8086)) (q (w 0x25c0ce82b5121a 0x232426387bb131a 0x15a44548df50086 0x16fc10c89f913c2) (w 0x156c2aa81550266 0x243204bc0250b92 0x1940bc864303de 0x85a0e2c8a91282))))) (q (q (q (q (w 0x18444ba88ed028e 0x37d40e280eb17ea 0x250403285bf13c2 0x4cc46485691152) (w 0x17242ad855502aa 0x25e04b8043004a 0x243421c818f12e9 0x68c0b8819d0c86)) (q (w 0xd740d087370e1e 0x25c35887bb131a 0x8644fc80431192 0xcf401285c90b7e) (w 0xd7467e413388da 0x27e435887bb131a 0x942e485bf0432 0x33f40ed898c82e3))) (q (q (w 0x27e4358870d0f76 0x942e485bf0432 0x1eec699898c831f 0x4cc0b88df50dca) (w 0x8644fc80970d62 0x4ce01285c90b7e 0x108c13080e104bd 0x4cc3b0858115de)) (q (w 0x133a099c6b10ede 0x108c18481718a6a 0x1d842c1858102fe 0x25c358846d0ede) (w 0x9c0b8417f8266 0x1ac423686e704d2 0x133a0b8c133012e 0x1ac42368027018a)))) (q (q (q (w 0x9a41ab8738804f 0x25c3588171004e 0x27e409987bb131a 0x942e485bf0432) (w 0x188c40688ec804f 0x27e404b846d0056 0x232409985bf0432 0xae02180250b92)) (q (w 0x2fd409682c904d1 0x1ac440688ed0c22 0x4cc3dd898d012e 0x27e40bf80431192) (w 0xac6fa85bf0432 0x9c01285c90482 0x27c41e78974804f 0x16fc4f080270bc6))) (q (q (w 0x172446481331282 0x37d2013c043004a 0xae3ad878b0846 0x3164a084c113e1) (w 0x55422581d50ecd 0x62439f8e470792 0x63c01580c50cca 0x2324358876f12ea)) (q (w 0x17242df89e10086 0x9e0138133004a 0x9e445982bf0545 0x9044ba89f1028e) (w 0x25c013815d0eea 0x4cc4a085bf13c2 0x10c01285c91192 0x282a013c46d0d62)))))) (q (q (q (q (q (w 0x15c07a88d5079e 0x10c01680070f72 0x13202bc0270d62 0x30bc54987310a72) (w 0x942e486b10dc6 0x16fc02b8058809b 0x16fc02c4057804a 0x1d543da40c5804a)) (q (w 0x2ac207ac70d0eb6 0x11b402b833d0342 0x3d4062802d004e 0x4ce17a8af281eb) (w 0x17940f98caf1bc5 0x4cc01687b911aa 0x154423680270c86 0x16fc062819901ea))) (q (q (w 0x190c1708043004a 0xb40cc80f50aa2 0x2ac2012c027018a 0x1ac4012867b1a66) (w 0xb402b8027012e 0x16040704025818a 0x17944978bf481c3 0x2ac41ae8cfd05a6)) (q (w 0x31401680270f72 0x2bbc12f80e10482 0x108c02b82610d62 0x35a012c76f004a) (w 0x940138097009a 0x9e324800c804b 0x37ca026c6231835 0x1d1421840578082)))) (q (q (q (w 0xbc204bc10919f6 0x388404340c585f2 0x1b7c088887081af 0x12fc2948ca481c3) (w 0x44631a806e81eb 0x1182099c3b7000d 0x93c06b80a518e2 0x204a036c45700da)) (q (w 0x1b202dc9ab00b6 0x115c7178b210972 0x1b61b5866109be 0x16e1fe83f900b5) (w 0x28b2052c7d50f51 0x20ec18e41558806 0x28e20aec84d10a6 0x17c47c417186d6))) (q (q (w 0x387c47b405f840a 0x25c4000897282ff 0xe641aa83b28313 0x33120c7c12904aa) (w 0x57c0c88049070a 0x63c2e0812904aa 0xd2a0ccc059031f 0xce09282550066)) (q (w 0x7e1a981e3003d 0x270a0cec5270999 0x16e431f819d010e 0x9044f787b713ee) (w 0x7c05486050696 0x9ac4e980330eee 0x49412a8191032a 0x71616680068067))))) (q (q (q (q (w 0x95401982670695 0xce12a8395024a 0x10da0fdc25b1ba5 0x7f40d0820584aa) (w 0x9ac302808683fb 0x90413389ef03fa 0x7f609280a902d6 0x1ddc0fe8407003d)) (q (w 0xcc52e812504aa 0x18d40cc805913a6 0x96c40d403380b2 0x171412a82330776) (w 0x7f61a98348824b 0x7540fe81fb0151 0x49412a8939022a 0x374a0fdc0590066))) (q (q (w 0x5ac12a826d0236 0xb7c31f81ac840f 0x87c1a48359040e 0x3a420d81fb15a2) (w 0x4540ea81fd0152 0xcc02c81251272 0x7041d2403384aa 0x1814701834881d3)) (q (w 0x15cc18480e90152 0x16ec322874f0eca 0x18fc3bb826b04aa 0x4564e9800b02be) (w 0xbf40e6842b1ba5 0x1d7c3c282ef0152 0x462092c2550e96 0x49421086a906f2)))) (q (q (q (w 0x3a2092c255086a 0x95c16140e986a6 0x6842178c73000e 0x13c4f8812507ee) (w 0x11fc25184a70092 0x18fc4ba8d05022a 0xcc00582550eee 0x1392027c19900b2)) (q (w 0xa8a08ac00700d2 0x9c4145800700d2 0x90422b8492824b 0x4520d6c2550696) (w 0x9040d689ef04be 0x22a44f882550696 0xd2208ac975045e 0x2da0d6c74d0ec6))) (q (q (w 0x14425286a3065a 0xd2c12081ad024a 0x8bc454821f04aa 0x61408a8779094e) (w 0x57c0278a5d0306 0x164019819913a6 0x14612a8318809f 0x164c151860309cd)) (q (w 0x3ac12080bd1b2a 0x27ba05ec34905de 0xd4c1ac80a90422 0x27ba05ec9f3017a) (w 0x23b413d811308a6 0xda43a18745017a 0x120c1d683a701b6 0x144003827918e6))))))))) (q (q (q (q (q (q (q (q (w 0x9540b189c3006a 0x24b4153405187ee 0x44c0c5824100a6 0x2f60af82550242) (w 0x62c02987f5054d 0x2a206dc15f04aa 0x16445b085ed07a2 0x68c1ea87670ae6)) (q (w 0x2d944f7866504ca 0x36c075836506f6 0x2f447687790482 0x36e12a81631386) (w 0xe9c13887b30d45 0xfdc1ac82ef06d2 0x44e1cd84a70ef2 0xe9c222829b01e9))) (q (q (w 0xe743a2824b0c06 0x27bc22b8d9516ca 0x36c0b580eb0226 0x27cc01a80bd11da) (w 0x270c02889f107ee 0x274c102825502c6 0x14418c800680a3 0x97c003405184aa)) (q (w 0x144191843c817b 0x13c4ba8255040a 0x18d402c81990066 0x13e3dc803380b2) (w 0xe9407482ff034d 0x13c0548353031e 0xcc326805904aa 0x13e3dc80a88067)))) (q (q (q (w 0xd22028c22f00e5 0x82a039c74b0ebe 0x66c06dc033009e 0x3d612a81fd07a6) (w 0x19bc089c5330ad9 0x2fcc4f841158e6a 0x1ee44f7412192ea 0xe140f1804e824b)) (q (w 0x1bf4384812104aa 0x99412b8007024a 0x2a403983790866 0x3d412a838503c6) (w 0x39a027c16b0336 0x1ccc39a8115098a 0x10cc18180db009e 0x96c2048119043e))) (q (q (w 0xe1401985a903c6 0x5ac0cd825500e6 0x10ca027c0f506f2 0xde412a8073070a) (w 0x634054407381ea 0xe140398265003e 0x13c0b5819b04aa 0x13e3db89dc803f)) (q (w 0xca039c0a904b6 0x44403940db8002 0xcc00f81290002 0x4044e940738466) (w 0x7c03981290066 0x1ce03c8006803f 0x7a03cc7b91271 0x30bc4c0401f81b6))))) (q (q (q (q (w 0x25d43de87b912fe 0x1ddc31f8d21001a 0x64c119888b02be 0x36e08b888b02be) (w 0x924003835d0585 0x1ef45488a150482 0x39e00f87b91406 0x39c4fc8d1904d5)) (q (w 0x1dbc6198233003e 0x64c06d87490ed6 0x3d60af819101d6 0x11dc28d8a2f01cd) (w 0x36c31f8645001a 0x16740af819101d6 0x1ddc61940e781ea 0x34644fc40e781ce))) (q (q (w 0x9ac00f819101d6 0x4060af81930466 0x19146fa82930915 0x64c11981010c7e) (w 0x1ee43d6410182be 0x1794322800d0c42 0x14408080e70bda 0x3d40af819303ca)) (q (w 0x1ddc662405181b6 0x1440af8117154a 0x1124225841880a3 0x391c4f840db9036) (w 0x9244f7847f090a 0x53207ac5ab01cf 0x26ac13c83870552 0x82429887368203)))) (q (q (q (w 0x1a94723870907ce 0x31641fb84168243 0x4044f882090872 0x203c47688c915a2) (w 0xe0c4c6803904e6 0x26ac3dd8a9101ca 0xdac25a868113e6 0x16c090898c8203)) (q (w 0x27c414d829f1602 0x39c41b8c1d08ca 0x27bc3a0857d0f8e 0x404123824901ea) (w 0x16a40008681096a 0x12bc1b589f31356 0x1a945ad8df480b7 0x52442340e7826e))) (q (q (w 0x2324087890d04d6 0x23b43f286bf18b2 0x10341f687d1101e 0x9244d389f30706) (w 0x3d6348836b1c0e 0x350c080c5130e69 0x19140d08df50dea 0x18fc10487771676)) (q (w 0x12d407a410f8e12 0x9241b5806301ca 0x3d63228df480c7 0x8244de80f10a2a) (w 0x6bc46440f18c7e 0x18c2b180331152 0x10940bb41258e6a 0xcc464806b027e)))))) (q (q (q (q (q (w 0x1c3ba897500c6 0x27bc08789f90b52 0x17c44e1820901ce 0x18fc07886451bea) (w 0xce323890d0e12 0x684376812512e9 0x270c323890d0066 0x27bc3228df50be2)) (q (w 0x18fc4fc800701ce 0x1c242d4810f01e2 0xfea019c2090eea 0x25d401989e10826) (w 0x484678802a80c7 0x1d6c3a580330d4a 0x1c243ba80630f6a 0xa742998df48057))) (q (q (w 0x1ed43c5820916b6 0x39e384877500c6 0x25d4078c1511ad1 0x14d44868b9b04e2) (w 0x278438480630c92 0x694281410f8066 0x16c00f88c90bae 0x44e9810f12ea)) (q (w 0x1d2c10c89f9000e 0x18c3da878b0eba 0x270c01587090eea 0xcc4f080e70d56) (w 0x1cc2015c0e70d5a 0xc9c60540638a26 0x3ec1d188ed13a6 0x388a073c8c901d6)))) (q (q (q (w 0xc5416d838d0e86 0x162c06b89a4821f 0x35e71d84570be6 0x1ba46fa4125800e) (w 0x29f431f837d198e 0xc1a094c7510eb2 0x4452413786ae 0x7e40fa4163914e)) (q (w 0x60e3c2841482d7 0x36e04685c701b5 0x21da0c5c6ab1b5d 0xb444485c7024a) (w 0x1c7436c418d90de 0x2cfc36881390b76 0x62c16b8279067e 0x6344458125084e))) (q (q (w 0xb4444844f1036 0x13e4279844d0896 0x496003886f09da 0x1704445892f0b45) (w 0x924092887d0ed6 0x1124226802d1112 0x2042092c00710de 0x49400f88830c6a)) (q (w 0x6363b4851c8317 0x50c285810318d5 0x1c7c67f8a910276 0x4ee01e8249067e) (w 0x68c0eb86f71115 0x191c3bb8905184e 0x6840ff802d1112 0x1e1468b8aa10022))))) (q (q (q (q (w 0x206c3b5844d089e 0x44644281111272 0xfdc0c08ded1601 0x2a44120877d087a) (w 0x206c092835d076e 0x50e075801f110a 0x1b8c34382411521 0x222c5aa80eb0286)) (q (w 0x7c01688890b82 0x113c40d81111afa 0x13b427c84f30892 0x2042088c8850ed6) (w 0x220c44284491aba 0xb444441118222 0x62a088c8850222 0x13e4088870701b6))) (q (q (w 0x22140c684f309da 0x36e40d844f0892 0x222a0a1c6b7000d 0x40c3238905017e) (w 0x36c46086351272 0x13b427c8707084e 0x36e088887d09e6 0x1ddc32381650b75)) (q (w 0x13e4383844d0896 0x5a42ec84f309da 0x193406d84af0222 0x46c3148d4281b7) (w 0x351c09283b70686 0x36c6be87c11106 0x13e4088881b0c9a 0x36e27984ed110a)))) (q (q (q (w 0x13e408dc6350e0d 0x24e408884f309da 0x7c1e340db81b6 0x59600f84f6824b) (w 0x7a0c0c63503c1 0x4b40be418b866e 0x5f62b581a8825b 0x1e820c6c4eb0405)) (q (w 0x158c175418f8b92 0x64e208842a8323 0x314a0ccc411184d 0xbe41f8419b8216) (w 0x6a63b58332834b 0xa0d6c2470cd5 0xd4400340039356 0x75612c80068383))) (q (q (w 0x1a0f0c257000d 0xd7400341e386b6 0x7e6359800683eb 0x1a0fdc6b5000d) (w 0x1abc00341fd8d5a 0x8161b380068407 0x1a103c35f000d 0x234003420b855a)) (q (w 0x2060408006811b 0x1a03ac075000d 0xb04003407d80fa 0x84615c8006841b) (w 0x1a109c287000d 0x21400342178516 0x87e15d8006810b 0x1a125c2c5000d))))))) (q (q (q (q (q (q (w 0xb2c00342558586 0x1e163800684af 0xa3a12cc2970521 0xa5c134425b852e) (w 0x98614b826e84bf 0x1e4a048c2970121 0x1e140eb81dd0332 0xd4c40d844f0eee)) (q (w 0x13e4383844d01b6 0x2214276811109e6 0x36c31a893881b7 0x13b427984f90e0e) (w 0x4463dc80db8222 0x13e427686351bea 0x1eec06d426589e6 0xd6405e868484cf))) (q (q (w 0x19fc181825e84d3 0x7c1e6426b8d0a 0x33444b80b884db 0x220c061870f046a) (w 0x1e443dd87390e6e 0x206c2b584f301b6 0x9be1338882819b 0x7d4139c13315cd)) (q (w 0xa1e088893884f7 0x36c40d81f50799 0xfdc516888a8517 0xa3c2098904851f) (w 0x4cc119843b0302 0x24e414582671106 0x22220c0c4ed0222 0xa2e06d80790c6a)))) (q (q (q (w 0xe2c049824708bd 0x168c1f680eb071e 0x24e43ec85cb0022 0x248c22684850222) (w 0x1dbc43b826b0d4a 0x206c434843f004a 0x60406d844f0892 0xa2444540938516)) (q (w 0x21bc145818110d2 0x11243ec80110126 0x6060a8871e8127 0x9b406d809300f1) (w 0x7e4134409381b6 0x44408d893884d3 0x44627684f909e6 0x207c40d40938126))) (q (q (w 0x46e40d81fd089e 0x7bc136c63d1209 0x2284075806702f2 0x366c3f0859f10ee) (w 0x24c46084490c32 0xf8448241799036 0x3ec13288890c7a 0x5e400880931182)) (q (w 0x1cb4343417984de 0x7d41ab826b04be 0x1cd40fc86fa84bf 0x344221809d0e6e) (w 0x6440fa856b02fa 0x7bc029806b1142 0x5cc0ba801103ca 0x18f44828141023e))))) (q (q (q (q (w 0x1e4440d82671106 0x21dc132888901b6 0x24c46081790b92 0x120436d8ccc8023) (w 0x13742d68a3b0e82 0x36c434843f0282 0x99444480931182 0x3fc43b886f04da)) (q (w 0x172404988c10022 0x1dbc303409d82f2 0x440758449013a 0x4614381790ca6) (w 0x222204ec7750235 0x44208dc2650002 0x13c444041118022 0x1214188823d0af6))) (q (q (w 0x12f4295817999a2 0x1b6c29d83410882 0x198419d843f090a 0x24c460809d1246) (w 0x276132888901b6 0x1e40bec5c91051 0x46c43e844908fe 0x27440d88770286)) (q (w 0x24c46084c901b6 0x1e644582651112 0x27649384ad02f9 0x34438480c30e69) (w 0x24c3c880911a9e 0x220c11a881b0ad6 0x36c3dc89390f76 0x30e26089228123)))) (q (q (q (w 0x24e406680910136 0x11340eb81190f72 0x113c08d887d06aa 0x206c3dd88830222) (w 0x230443780791116 0x99444480db0126 0x2284381826c8123 0x51c43780790122)) (q (w 0x230413288891116 0x36c3dc89390126 0x2443ba80c28123 0x2224445886f00f2) (w 0x1e604988c104ca 0x222c0cf88611245 0x1e4012826910ee 0x994444811b10fa))) (q (q (w 0x113c04988c10222 0x7203cc81b0892 0x2ecc5014091840a 0x30e13880f08127) (w 0x7d40a180071302 0x3342608980819b 0x210455880190482 0x540a285450faa)) (q (w 0x7cc0bb817300a6 0x280c0a080011376 0x16a43fd89cf004a 0x12140308de68033) (w 0x5c1c640418082 0xb4a00bc0ff02ea 0x379c16784ff0c92 0x26ec00b89ed1422)))))) (q (q (q (q (q (w 0x2bc1e040618c86 0x1c7c5018a0b0c7a 0x100c48c80610492 0x5c3e98a111026) (w 0x31a030c2711376 0x9427f846d03f6 0x10450182cf139e 0xba4121824d1bce)) (q (w 0x1fec4f68a111376 0x1846c040c78482 0x15ec5158017018e 0x27b42d885450b5a) (w 0x33630c83c080c3 0x280c4e7802517ea 0xa041428249090a 0x15cc2d887fb00c2))) (q (q (w 0x26ec3e588030b5a 0x27b451580170a8a 0x18607d88f901d6 0x3345fa82211405) (w 0x142c33a40cd942a 0x3340128a030926 0x284424282cf139e 0x6f2066c7fb13da)) (q (w 0x94236822b009a 0x1944e788b10d4e 0xa9c1b186650ede 0x203c71182ed1406) (w 0x282c6f382850786 0xe8447c8999019a 0xe341c480eb01f6 0x15cc2d887fb1422)))) (q (q (q (w 0x1f342d6857b0e82 0x26ec3e588030fa6 0x27b451580170a8a 0xf0c14d8d8a809b) (w 0x18440981750716 0x16c4508804d018e 0x200c3e985ad0af6 0x5c2a289bb0f96)) (q (w 0x10d2026c9ed1456 0x50c2694061840a 0x7e439c40c7811a 0x3362af86e503ea) (w 0x25cc4bc8a2712dd 0x3ac60d88f881a3 0x5d445881e503ce 0x36e09f870302ee))) (q (q (w 0x2352040c0810cf9 0x18546be40ff805a 0x1cc028411b8c12 0xd8c65480a480a3) (w 0x3bc1b7838c814b 0x308c3bd8400828b 0x5f631f80f482eb 0x1eec4fb802b1319)) (q (w 0x17ac0e441918f6e 0x37d430887bb15a2 0x2ba40be821913f2 0x4cc0ca41bd8246) (w 0x2343dd898d15a2 0x65610c89f90246 0x1924486818112e9 0x27840ca819113e2))))) (q (q (q (q (w 0x2ba40be821913f2 0x2fb20cac1bd0246 0x10e4193832501b2 0x27e206ccb3b06fa) (w 0x1eaa0c8c2190322 0x85c35041bd8a26 0x86442741c9893e 0x684056817c83cf)) (q (w 0x4cc0fa8143086a 0x5f66198294815b 0x1420f7ccb91989 0x146002857f0266) (w 0x374a0c8c5a90321 0x27bc02189c300b6 0x44e98975184a 0x27e40c889f1003e))) (q (q (w 0xb8a021c5a90432 0x27c202dc5a90432 0x2ab20c8c191144e 0x7ee09989f703ea) (w 0xdac1f682410711 0x50c4ba88ed038a 0x29640f3819503ea 0x270c046800113a6)) (q (w 0x7c2d4821913f2 0x6420cac0430266 0x7ec486897502a2 0x27dc0ca80430e32) (w 0x8644fc83cb00b6 0xcc4f840438b52 0x1cc2019c9f7131a 0x18fc6fa86e9037a)))) (q (q (q (w 0x133a02dc6450e12 0x37d20c8c4d50b66 0x1da40c181958c7e 0x18fc10c41e78c8a) (w 0x62c06c88ec83f7 0x381c01c80eb01ce 0x1a7c101840b0492 0x2cfc1fb840504e2)) (q (w 0x1ddc4f989a70752 0x27bc3228647121a 0xdac10c849b03ce 0x4fc5fc88c881cf) (w 0x191c48680e70272 0x60c3a7874d01d2 0x86432281fb1bea 0x8640ba89d312ea))) (q (q (w 0x26344fb87b713f2 0xc9c5f640e78aea 0x3ac084818b11da 0x5d43e18d9482eb) (w 0x274a0c5c9ef08ae 0x79c322818b0352 0xc9c3c181e28317 0x23b4115843901b2)) (q (w 0x169c6c388a907ee 0x62c464813f035e 0x1914323890d0eee 0x25d410c81e713de) (w 0x23b400d83da81b3 0x4fc149832713a6 0x36400f8125076a 0x191407389c312ea)))))))) (q (q (q (q (q (q (w 0x2634323890d0f0a 0x1edc4fc82190aea 0x3a407a401b93ee 0x191410c40d98432) (w 0x39e4fb87b713f2 0x11e437a81c10669 0x4cc12084210342 0x27bc0ba80ab1522)) (q (w 0x60c3b5876913a6 0x27c406c87770f0a 0x39c6fa8575131a 0x27e410c801b0c7e) (w 0x168200dc9f70f6e 0x15fc3b582930b82 0x6e00d89748157 0x27bc081810f0f5d))) (q (q (w 0x23b468b846313a6 0x34946c38403080a 0x6c4648975027e 0x18fc06c80e71bea) (w 0x8643c28647121a 0x27dc2ba87b713f2 0x43c1c5401b93e6 0x137c20184050f32)) (q (w 0x4fc1b585a71b0e 0x4a43c740e78cc2 0xd4c10081dd01b2 0x2e244f7866701ce) (w 0x1f144868199111e 0x1e1432387770066 0x1c644f989a70056 0x8643c8841b0036)))) (q (q (q (w 0x19141498a4a81b3 0x3644ba40e78ed6 0xa8c02a8b4a81b3 0xe407985b51606) (w 0x381c07283e907ba 0xdac36386910492 0x15e406e88ec8073 0x30943e5827b0292)) (q (w 0x25d41b5819b09be 0x24344f789d30cc2 0x191c6a380e7111e 0x1c644d380330f8a) (w 0x8643c8841b0036 0xce06c88c9003e 0x156056805103dd 0x2b6098840b0005))) (q (q (w 0x50c1f582e7000d 0x270c077805318c2 0xdc60781770806 0x10e445481e502da) (w 0x7d413883130b6e 0x1c7c59f801707ee 0x23b44f989a70b4e 0x243206cc36b110e)) (q (w 0x36406ec13f0c8e 0x2a42072c02b13e2 0x12d400182470552 0x53c1b582790262) (w 0x243413d80e78292 0xac4f889f30c8e 0x152079c8c90b52 0x1704323890d01ce))))) (q (q (q (q (w 0x3cc47682bd13a6 0xac4f889f30272 0x15646487770b52 0xfdc0fa81330869) (w 0x232402a85a70e3e 0x15601589f101ca 0x24340f081c7181d 0x7ac20981a103ca)) (q (w 0x23240fa820500c2 0x2cdc3e540e5803e 0x10e443c81e50e4e 0xdcc1fb81db0e0a) (w 0xeb437e852d0636 0x1c644598e010756 0x39406e80e784f2 0x269c02a801f1192))) (q (q (w 0x25d43bb802b13e2 0x22b4072405593f2 0x27c44ba814701b2 0x278402188c90056) (w 0xcc00d89f900aa 0xce07481948057 0x10e4fc82190c8a 0x2f5c124809713dd)) (q (w 0x37d461789d30212 0x15610c864503f6 0x37d402a8ac911d9 0x19144c6804303f6) (w 0x16a021c9f90432 0x2b240ca405583fa 0x27e410c88ed0c8a 0x232407580aa80b7)))) (q (q (q (w 0x12440b88d3113a6 0x65204bc3e50432 0x15a055c645185e 0x103c323816b0852) (w 0x1ce437e82071766 0x50c374855b1bee 0xdb406489c3032a 0x1b5c67d810908ae)) (q (w 0x27bc02d83e5012e 0x2ac4e9864513e6 0x864021805513e2 0x27e46a3898d13f2) (w 0x27e410c86450066 0x6c015898d0f76 0x77c307847c8037 0x23426a402b8a32))) (q (q (w 0x1652019c5870956 0xce01985c7160e 0xcc45f8c0f12d5 0x81c32389031bae) (w 0x42434587770e72 0x261a019c98911c2 0x424019814319b2 0x1ba407485131312)) (q (w 0x263c31f81df185e 0xc7c47085ed1a8e 0x1ba403140338c8a 0x1c240fe863f03be) (w 0x191401580331322 0x77a015c0791a8e 0x29ca019c63f158e 0xac01940438212)))))) (q (q (w 0x17ec58a402b8c8a 0x2382019c2490212 0x3a44c480331592 0xac31f81df185e) (w 0xae6a38645131e 0x322c46f81a50d21 0x68c6da83bf11e2 0x98412481370342)) (w 0x5591de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,17614015387373118663031096323856187396),(3,8560081975006121230376),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,959346993972412469),(11,238718269719232517),(12,5111763944699657374356894728314905),(13,1835104),(14,9298122889585092427828),(15,12953264180),(16,9298118361792853803060),(17,7121168344774290382871),(18,132506520821961),(19,119860458938503),(20,8892402627247341117606),(21,626470505591998917006433460288),(22,2072663),(23,6789194538427948998681),(24,138546787024920),(25,3726679198785985650717),(27,328779816906178577),(28,2271892349425127791848103359094813),(29,4381527900321665979234004776460436),(30,8412152194057900466201),(32,118430394334162628607013271436267014504466),(33,436895897662955549),(34,131948912115776),(38,5111697095935691059704706791292934),(39,131955623436372),(40,65289927318514504312086568),(42,12706331414741030975421496126446426272673574430561763900858396),(44,1753174),(46,76171219011327288455594156),(47,1135023664799686749),(48,869299193498730536),(49,8892402629997261201613),(54,31133566480225694770438169),(55,16980295873),(56,711652309847171095),(57,84121834545192),(58,79723788034088),(59,596756922851226724925772922944),(60,9798992004),(62,110510113611816),(63,9298167940976811319452),(64,68009936535594184767217704),(66,110510113595432),(67,454914145604149284),(68,135802035404852),(69,32038821863774984626946052),(70,110511187370024),(71,72846340902935088521052295),(72,9298122889581065306152),(73,9298185902041758228518),(74,138553566331004),(76,4888635188179817624188368344113312),(77,1085494518890438849),(78,343044673555767541144085361515593190637702),(79,126456656355462),(80,1134975279509479447),(81,64078898313310363392876566),(82,137488034671648866407864261814329586892806),(83,137455128600766),(84,138548733771828),(86,9683596952761229898556570131427353922349270450180),(87,132506655170726),(88,328798509677707281),(89,1182079708640177267210661022146486275846348806),(90,1085494517682479280),(93,495452588557656105),(94,125905154768936),(95,436879402505281556),(96,117661972824128),(97,91815059841055),(98,55529901105197),(99,72845750562080487002808360),(102,8892362091551488745512),(103,3800470685280138551328),(104,1035945575461601302),(106,1085493418036633776),(107,9334507411593541099561),(109,5111711975699529809656209685553160),(111,7969822190145161552008),(112,20605305834438426059178568243730358278),(113,5838921747),(115,4990069507931717600536381769326614),(116,16980222004),(118,117661972496408),(120,47832447107103),(124,14942159953224739758086),(127,83571205922840),(128,8892402629996522873008),(130,5755775993855332311065),(131,117658347577367),(134,1013427027905683604),(136,80273342496821),(137,1008921229187940496),(138,4888650045273640875670565962367120),(139,7933059319581075726472),(140,132504104681649),(141,8302030245798761136152),(142,17614360195764928077464281604348329988),(143,391842306719981593),(144,8892371100950370779329),(147,76171218997757654090457127),(149,9297843639466133823521),(150,8043753310768690602117),(151,117108525670452),(152,463904850171043881),(153,106115288473640),(154,954848893111279751),(155,8892393599154546573452),(157,4624644435809629645965442890932249),(158,9298127355242910785559),(161,132506789158952),(162,29139474259987),(165,495452590436704303),(166,14647106643980540108804),(169,47833655205895),(170,391845606865674271),(171,4990069521536893074355536837083302),(172,8892362080556102787110),(173,126458200227942),(174,1248986027458586655322505057374892405438300176),(176,247725469846462489),(177,117661972430864),(178,106111194005528),(179,144296506903556984054941029831053173661721),(183,623965305704567212475718901785),(188,18611281279268183292964788331954249732),(190,74357424381469331744473255),(191,72541305065482489367658549),(192,3800421122591875735583),(193,16980541645),(195,8302025742199268319385),(196,14363033654),(198,8892371100950639321293),(199,1013427027905683616),(200,8560257638483816382600),(201,132504104665263),(203,106114684649632),(204,1126035162947657903),(205,454910295165779973),(206,596752993362621062023832731781),(207,3800421132487614603289),(208,12953575596),(209,12483674284),(211,1008927826794610844),(212,139104328802517),(214,2150150837085366486082543937691666),(215,328793011448389649),(216,1085494518890438832),(217,8301994212603360124980),(218,118211326083205),(219,292764215905853460),(220,9298127370640704331799),(221,1013416031782568093),(222,139104060317901),(223,76171219038349435975893196),(224,106114751766568),(225,1085473625417703581),(226,8560118009300698333224),(228,8781695141206379520040),(229,123709286842440),(230,869292596295729306),(232,106115221422225),(234,95118829854760),(235,9076897086833086128180),(236,15101165703),(237,1108018015457779889),(239,981897982156210240),(240,95118829191208),(244,106115221414033),(245,132504104665248),(247,609136020532996767301737037958),(248,391848903789715476),(250,132504104607784),(252,132506789388328),(254,132506789404712),(258,106115287646248),(259,132503030603816),(260,132506654875825),(261,97317987360808),(262,128105520898088),(263,981897982156251301),(264,128105521127464),(265,96218475716648),(266,9298127371192272715900),(267,127004801294376),(269,8486204891529061244949),(270,255046176126312479749035991046),(271,128104178720808),(280,8892344074404938064017),(284,3210062267335139647513),(285,66498890031566697129222185),(287,486444287844851717),(290,3578997135614520008726),(293,8560118009300832780328),(296,88255311515560969450618884),(297,247607956756593339174915981316),(298,6789194543930004275240),(299,8560118009300832550952),(300,126455515504681),(301,95668719894569),(302,623982231920542016982971785238),(303,4949504699609285120806109376970805),(304,1026911433608568873),(305,4949472509238775234883043886080148),(313,869291495643095080),(314,8892375605649576943782),(321,9683596925539969813449526631342597677736429527044),(324,32040260853933970167242781),(332,8892344072205713907872),(334,1085495069048963248),(341,250089278182088114108220383238),(343,2535563662182935433296210846433284),(344,8892375591354986004653),(359,262474421489161483201370275844),(361,1135026966690889852),(364,609136625549358438073316745351),(377,238713322386694149),(384,131956026753228),(386,5111662443893080203132202519879705),(389,105007051874342),(390,532378297082370986718966243369),(391,106115221553324),(392,2271884921785777626877429379833922),(395,61026586763311),(399,9335047910077265846336),(400,9261337509272361509036),(405,5111771402567281864138860839272596),(407,47832917008415),(412,436889300593090577),(416,463918595274367001),(418,131956496515276),(419,2535563670041617366103649683841049),(421,101166076821556),(423,47833453879327),(425,16980549684),(426,16443416628),(440,8302030245798761463872),(442,17613974854745491238302311272268480516),(443,1108018015122235569),(447,544758907139062834766384636038),(451,463901001544704022),(457,8117540287063797211188),(463,134698496589876),(466,16980344884),(478,454917443333464069),(487,3800421122591875735577),(495,9297843628468399939605),(496,391830211957825556),(499,8892371100950370828488),(505,1182079708142081899214367790006311189563506692),(506,1013398437112578076),(517,247725470047789063),(527,3800421132488487018521),(544,255045269985431162929767718921),(554,8301989644124694175767),(571,1031444175731146949),(572,139102986543277),(583,12027664488512367419398),(585,56631627382820),(602,562979093835259945),(604,463924642991120452),(608,463918594066292761),(612,47833453879321),(622,50033617788953),(624,30225949719762040749342724),(641,3210062261837581459476),(644,64078898002561989708537909),(646,7822104082230603726903),(659,1085487370991116421),(663,15053101672080754704428),(669,454903699236659205),(674,5838675987),(677,131956496498800),(680,124809201172684),(723,34088551882774),(730,2150098843603716459575852614696964),(731,1085473625820340369),(750,2150150844642001512495154605703212),(752,609138438975003871660595593416),(760,1085494517548261569),(761,3726625148993387438100),(813,14160683030),(819,15436906723),(822,86867257270295),(833,990910679573102613),(839,1067409743314067497),(841,414377898989232148),(862,56630687965263),(866,382851053202612229),(867,454892702778236933),(877,563005485335814217),(880,72541378852456033883185205),(888,382835107532316680),(892,121502545084448),(893,1135037413527748780),(895,486445391383535689),(896,328780366661976081),(897,184664628830322705),(898,1648379043718479918),(907,436878302859436054),(911,463901001746030614),(912,562980193548083225),(927,132506655170695),(931,73752777004220180550230212),(959,463918594066292767),(974,604183655912936430039030857749),(975,50583239294995),(981,16980476124),(997,1769950938648330244),(998,1787965337157812228),(1002,1842008532686258180),(1003,486444291267928132),(1008,8892344074404938391697),(1011,118210385412126),(1021,138552828133500),(1028,8892402629995449065648),(1031,1783483730447679532),(1036,1130530513351966886),(1040,138551887798344),(1041,3579051196402905620505),(1043,1085473625417687185),(1049,138554572472344),(1050,138553565610014),(1052,16913400000),(1061,1022440824767094985),(1065,2271892347914856037619194541916176),(1070,9003024534998502449353),(1074,596757224676790201967589916696),(1075,76171219038349435975893189),(1099,132504104460433),(1101,85770229178396),(1230,391848905400557599),(1234,454900949786730537),(1237,67),(1298,463909248217432086),(1299,56630687899670),(1302,391847256133115935),(1309,47833453682713),(1313,9297884160865784561694),(1327,64987179143083960426365063),(1342,16980541676),(1343,137454927274174),(1352,30240126828564),(1354,16980476083),(1362,968384434159108228),(1366,869295894964723865),(1368,16913006689),(1380,139104395829405),(1395,869295894964707481),(1406,32989040255012),(1408,34088551882790),(1410,436895898602479645),(1411,8412616123095850721344),(1412,1085498367650955437),(1414,16845750444),(1418,414377898519330836),(1420,184665178586136593),(1430,887253111956381721),(1437,139104731644094),(1439,30240126844950),(1440,138552894521374),(1444,3726571094801937383449),(1453,1085498367650930864),(1461,1013416031379914909),(1462,463918595274367017),(1482,8301904132363334844569),(1485,1071983718196297894),(1495,1080950779504418839),(1496,53332421550148),(1501,56631627399206),(1505,9298239956233342033961),(1513,1134993975838171159),(1514,1085473625417818272),(1517,9298185943824139460677),(1525,2150190453584585897409895756611588),(1543,247715573772001300),(1546,247715573772001288),(1548,3911173669917072728105),(1550,463924642386993193),(1554,463926290647785513),(1559,139104395894989),(1561,9076770979996205637767),(1572,436889300592959505),(1580,106114684543133),(1582,307042983687519092713074475052),(1583,463893304023654407),(1588,13429788193594314162225),(1589,25390246441303524251942918),(1591,1085494518957662409),(1601,56631627227183),(1605,59380540940324),(1606,262473817100029646078455365636),(1611,360328107062009881),(1634,9076770979996407218326),(1637,307042983687519092713074475045),(1643,8892393620598513279152),(1644,454914145604149268),(1651,238708374383042582),(1659,106114684543129),(1662,1085495067438293168),(1663,463926291520200745),(1680,9076770979996205965462),(1682,279253417023758361),(1683,9002984002601856114836),(1685,292763116192899092),(1699,16980517093),(1703,1049465172316979241),(1716,47832447107094),(1721,591805464962424588981524570308),(1723,1085495069048881318),(1728,47832917008406),(1754,139104396042430),(1765,16913399905),(1767,9076870068535266394247),(1777,1022438075987951764),(1783,9298059812248247607377),(1791,495452587550883862),(1792,495452587550908438),(1794,7121303483549437304856),(1795,454892702778335252),(1797,954848886466486293),(1802,16913006705),(1806,391847256133115929),(1809,55531914371117),(1822,1085473625820364945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1970121 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ec412684b918b9 0x115c33080870fae 0x1c240a188f111ce 0x1540fa87350e72) (w 0x1e140cc88ef11c6 0x17b40748ac909fe 0x1ba43d585210a26 0x15e3d9843480ab)) (q (w 0x4dc0658237032d 0x15c0998211041a 0x16e0fa87350e72 0xe0460780ad1c01) (w 0xfa458a8977048e 0x243c0f689fb0d26 0x154084803313fa 0x2cec37e85ed01a6))) (q (q (w 0x98409b81a11b6a 0x1ba43d5852101d2 0xc344b8405580f2 0x16c130813700aa) (w 0x3a43d585130a42 0x351c61786e91592 0x1ddc3c281990172 0xae322802b0c8e)) (q (w 0x1e4015863f001d 0x2140c8402b8c8a 0x382c60740558286 0x24444668ac903e6) (w 0x144c290805a810b 0x16e3748ac90f56 0x22fc0f98103181d 0x232a04bc9031312)))) (q (q (q (w 0x309413c890f02c2 0x25c0cc80b900b6 0x19143bb8785010a 0x24617836b1a8e) (w 0x216322863f0c8e 0x1cd41bb81311321 0x23c204bc3f70f66 0x275c4fd8ac90066)) (q (w 0x25c59d86fd0176 0x1540ce84d508fe 0x20c2e3852708d6 0x243748c2f0eee) (w 0x17ca02ac6450c7e 0x271c4fd8ac90436 0x524001408393ae 0x3804150803f0486))) (q (q (w 0x1ce437e83310176 0xe09882790e62 0x30944fe890f037a 0x1ba46178d4f0106) (w 0x66405c805a807f 0x16e32287770f0a 0x1bfc24984b91995 0x2c1c5d889910cc2)) (q (w 0x16c4c78989130e 0x13fc6178055007e 0x5a431f86470012 0x4c6a38645010a) (w 0x1ee401680590056 0x26ac00d87c10f7a 0x25c401988de8027 0x191c6178ac900b6))))) (q (q (q (q (w 0x4c4b58977036a 0x1640158d470c8a 0x1f043de87b9005a 0x3a40da40138036) (w 0x16401586450026 0x1f043de87b9005a 0x7f403140138036 0x1ba447080330f56)) (q (w 0x1c244c789891592 0x1eaa01fc0e9185e 0x1ba401f82090202 0x1c2431f8009007f) (w 0x19143de802b0026 0x1ee401680591a8e 0x32009c01b0f82 0x1914384863f007e))) (q (q (w 0x1ce410880568057 0x4dc1ab82610e6a 0x6ac2898521039a 0x3a456487ab152a) (w 0x191c6a384ef0dd2 0xfe3bb87850332 0x2c5412780cf1919 0x3202ac1ed0cc2)) (q (w 0x191401f80578c7e 0x16400980050016 0x1ba402b403f805a 0x69a02dc6450f56) (w 0xc5c0a540638dd2 0x1e7c1ee87cd101e 0x2a440cd824d0d26 0x20e084866106d6)))) (q (q (q (w 0x238408480550fcd 0xd402d85ed063e 0x263c01589911326 0x15a015c6451a8e) (w 0x18a02ac645185e 0xd4c1d28a7d063e 0xfc02a89890056 0xb402c86450026)) (q (w 0x682009c01b0f82 0x303c4c0402b83c2 0x24640f98103007f 0x1562c487fb0c8e) (w 0x16e12c807b14bd 0x19441a680b71bde 0xfdc0e984390b6e 0x89c4c0871f0262))) (q (q (w 0x246402a88d502be 0x282c2c487fb0c8e 0x23541ef80be80c7 0x18c0fa898104e6) (w 0x16243fd86471232 0x23541ef803e80c7 0x16243fd86471232 0x10e413c830a80f7)) (q (w 0x1ec11382731302 0x282c55880630c9e 0x2f6c05940638f72 0x7e40a1827d1406) (w 0x4fc6078e011bfe 0x18c01881f31302 0x1cd437e87091416 0xd450889bb0e72)))))) (q (q (q (q (q (w 0x16243fd86471232 0x6bc4c040858f72 0x191c48c80630062 0x1ee44e785890ff6) (w 0x2f6c19c81fc812f 0x25c384873f0e66 0x156c2b189cf1162 0x2163dc84eb010a)) (q (w 0x21431f86450019 0x1ee400985890ff6 0x4ec03e40858036 0x146c37284cf1406) (w 0x4391872500ae 0x1fec0028aa5095e 0x50a055c00b0b12 0x1b945ad8a030276))) (q (q (w 0x4055863f001a 0x2ae25785890ff6 0x2b63dc8a0b1302 0x592059c5f100ad) (w 0x2ac405980ad00c6 0x2b63dc85890ff6 0x2604102813f01cd 0x18c4588031104e)) (q (w 0x1ddc4dd8a0b012e 0x16243fd86471232 0x29fa031c7b91562 0x3437681a1161a) (w 0x2b403187090c7e 0x1ee42c487fb1562 0xa342538818812f 0x25c03182dd0332)))) (q (q (q (w 0x1ddc0428645015a 0x4c55885890ff6 0x2602031c01b0f72 0x282c03482a504f2) (w 0x16e0af805a810b 0xf415281271301 0x16c46a807b00ca 0x2dc0fb8085139e)) (q (w 0x76c1b0870d1162 0xcc40fa834d0412 0x24643bb800100c6 0x2ac42c487fb0c8e) (w 0x16e009801b0f72 0x282c501868f0e69 0x2cc06a855b0286 0x18e31f800d16b6))) (q (q (w 0x1ee37288090d0d 0xbc07e8c0f1681 0x16243fd8031040a 0x1164129402f91f2) (w 0x1a4c2ca879f07d2 0xbc08480831522 0xd450889bb1416 0x7d44e788f900be)) (q (w 0x55a017c5891302 0x7f410b863f04ea 0x1ddc0fa802f0e12 0xc2017c5890ff6) (w 0x45018033007a 0x1d042da83f28067 0x91c582879f1302 0x1a4c58a83e907ba))))) (q (q (q (q (w 0x282c41181650212 0x273c01780330e7e 0x17c0008a111376 0x123a017c8f90b12) (w 0x1384421869709ae 0x1e7c3e5874117d6 0x2c541238b050b2a 0x42434983e907ba)) (q (w 0x24640ac8026810b 0x260409f82790c7e 0xc407e81ff02e6 0x19a439f8a0b010a) (w 0xd450889bb0066 0x16243fd84af0002 0x9c437e8092804f 0x71412b8733017a))) (q (q (w 0x1f401882050156 0x33f40598a0b1302 0x16243fd814303ea 0x280c06a80568067) (w 0xd450889bb0106 0x50c67e85890ff6 0x26040598a0b0066 0x9c0fa814319fa)) (q (w 0x16c02f88f9005e 0x2ac43dc85890ff6 0x2352013c01b0026 0x95c1208133043a) (w 0x53443d402f800e 0x14b4031870500b2 0x2cfc5dd86fd062e 0x1b1c01782710126)))) (q (q (q (w 0x12bc01a89bb06d6 0x7d40a18cfd00fa 0x9c40b040339406 0x235462c802f1232) (w 0xd401988f904e6 0x1f40a184af03ea 0xbe4c0836b1406 0xce0a187090391)) (q (w 0x2a942df804b1989 0x81404882570eee 0x1f40198a0b005e 0x1400580250286) (w 0x7840e2400b83ea 0xbe10980470346 0x95c029813d02ed 0x1ddc33381d7005e))) (q (q (w 0x92a019c0310afe 0xcc05e81c5008e 0x2444c081eb03ca 0x7d44ef839f040a) (w 0x2cfc2e081b88067 0x1ddc138821302fa 0x2d02023c9810afe 0x2354025c8b1035e)) (q (w 0x11c12b807300ea 0x246202bc68b1302 0x2ab412b805b8186 0x260426480ff00e6) (w 0x277c02b8059090a 0x22c41fb85b680af 0x316448c81af1a4a 0x18e54880fb11f2))))))) (q (q (q (q (q (q (w 0x90400380750095 0xd0402c804700c6 0x15c09988d51302 0x273c34581f50066) (w 0x1ef455889df0016 0x101414140338f72 0x2d040f98c0f1a4a 0x18c02c824f049a)) (q (w 0x23544c0836b0682 0x28444dd82050266 0x2ac400589cf03ea 0x472023c7b90f7a) (w 0x18c0778403049a 0x4fc50889bb1a4a 0x12dc37c85a48097 0x3e43fe825108a2))) (q (q (w 0xe7c0f5822b11f2 0x3ac00a88b10096 0x4fc60781af02ee 0x7d44ef89bb03e6) (w 0x170402840158cc2 0x15fc4c0801511aa 0x260200ac9df006a 0x14602c8485069e)) (q (w 0x277c00589cf002a 0x1c0445840159406 0x23e40f2822301f6 0x70c048843b11aa) (w 0x24645a08413155a 0x7e45018047002a 0x2c4e781f50066 0x1ee43de8ab113be)))) (q (q (q (w 0xc0c02480068017 0x85c02e87331aee 0x282c384873f03fa 0x2ac43dc81f50016) (w 0x18fc19780588017 0x104c29989190aa2 0x1d6c4c087b507ee 0x1c2414e8dcf16b6)) (q (w 0x360200ac2090eea 0xce1fb898117a6 0x14d45cd805b1301 0xcc53f878b0c96) (w 0x11e0e7870900b2 0x170446a8b490079 0x16a450182711866 0x170446a40498afe))) (q (q (w 0x1444045859d027e 0x1bb439a83bd0a26 0x260417486450aa2 0x1d3432f83f70342) (w 0x18fc02486a31736 0x2844023857f094e 0x280c10487750e12 0x5435589cf0e7e)) (q (w 0x12667b80fe808f 0x5a428185d70f39 0x1d2c3ae89810092 0x2d04209805914fe) (w 0x1aac4e780471232 0x1c2439f8209002a 0xc200ac9df000a 0x26045088c190982))))) (q (q (q (q (w 0x273c5b68980808f 0x15e0238a03004a 0x1ee44ef8b4100b2 0x30544c0405b8016) (w 0x1764e781f300d6 0x48c03f825f0e69 0x349c2ce865f0dfa 0x11fc60e80bb0dca)) (q (w 0x16ec4c0800d08ee 0x17040af863f1a42 0x15fc02e816511aa 0x944e780510eee) (w 0x277c0028a030ede 0x2602002c0151416 0x2844028c1651832 0x29443a8c6880bb))) (q (q (w 0x142c17981450faa 0x7cc67f82491916 0x26ec2d4805d007a 0x16201ac669006a) (w 0x16c0028035008e 0x9c00580151416 0x4c55887b90f7a 0x33dc01940058036)) (q (w 0x17c4169878b0f6a 0x8243ba8709016a 0x89c01984388017 0x2844144804911f2) (w 0x280c4c0816501fe 0x282c104800b0242 0x2e4ef80ff00ae 0x3ac32482630655)))) (q (q (q (w 0x26040a3850304ba 0x29fc3a5875d0f16 0x97200ac709095e 0x48400a841317a6) (w 0x560b484af0bae 0x54505819f1301 0x2ac402c800b13be 0x5600d87b90026)) (q (w 0x273c01280471405 0x5bc4c0402793be 0x17c435581bf0ad2 0x940138a0b0e12) (w 0x1640058015139e 0x1ee400989df1562 0x18fc169400b8036 0xdd2013c5f1002b))) (q (q (w 0xbcc7118e071906 0x7cc1558c6b014a 0x191c48c8c5f028a 0x92467f8c8b0a16) (w 0x16a450889bb007a 0x282c0288a030cc2 0x943228a03004e 0x9e4ef8a11139e)) (q (w 0x26040f781390e3d 0x12bc0b288d50b82 0x73c18240339416 0x1ddc01984af1682) (w 0xe450140339302 0x24096818d11f2 0x23542e082150c8a 0x26ec09c824502ca)))))) (q (q (q (q (q (w 0xea01acb411422 0xe470388f901d6 0x3484169818d1406 0x59446a836b0b82) (w 0xee2bf8a111376 0xec023c13f0489 0x18fc4c08b41006a 0x277c01384af0066)) (q (w 0x1ef43e0800b0eee 0x6c0098ab10f72 0x102c070400b800a 0x17cc33c89a5018a) (w 0x1a945018bdb0492 0xb4c4e784ff16b6 0x29fc3ad864518de 0x18fc104836b1376))) (q (q (w 0x9e2c487fb0e12 0x1f5433c850f0a5d 0x42c07b8277010e 0x273c12485f31602) (w 0x2bc0148a0317b6 0x68420882e904b6 0x1c245a0802707ee 0x1fec4c081651376)) (q (w 0x1a445840278b12 0x1cd412085630546 0x354372807b139e 0x1d2c3ad864505a6) (w 0x1ddc0ed863f0f6a 0x1cac36280028053 0x246421c89cf06ee 0x191c11381590dca)))) (q (q (q (w 0x2c1431f88f905a6 0x1bf438686950e82 0x2c0450183f70052 0x9c50582791832) (w 0x28440b288d51302 0x16243fd87770002 0x9e409e8dfe8007 0x9e37e87091416)) (q (w 0x1ac460783df0079 0x11c0f98b5b139e 0x18fc3228b4105a6 0x1ddc000802703b6) (w 0x26040b485890ff6 0x1ee43de800b0006 0x1400d80131562 0x2d6c32282d28007))) (q (q (w 0x2e38481fd0c7e 0x280a013c7fb03ea 0x273c36886e50dfe 0x6840f0824a8053) (w 0x7d41028061052a 0x4ac03386f10067 0xa439c85631162 0x19141698b5b0e1e)) (q (w 0x1fec0fa89cf0c7e 0x5a42c480271416 0x18fc5ad82d28053 0x33f402a80330e1e) (w 0x9c3fd81f50052 0x3f401f40298b12 0x7a4115891911f2 0x7ac0f28c491162))))) (q (q (q (q (w 0x260201ac9cf040a 0x2f6c4e7803500da 0xa40fc81431406 0x9e2c480271416) (w 0x93c0f9804b181d 0xd0402c8b4100c6 0x26043dc89cf1562 0x7f40a18a031416)) (q (w 0x2ac40fa87b903f2 0xd63dc80a08053 0xee4c083f70b4d 0x273c012821d1405) (w 0x1c458824100ce 0x23e4029827f0b6e 0xa5438b81771bfe 0x1bf438787091416))) (q (q (w 0x62003c98103ea 0x16453f8a0b0682 0x190c31f878b1232 0x1cdc5ad853305a6) (w 0x26040fa803b000e 0x7cc44b8918800f 0x260401a80070256 0x9c4ef81690052)) (q (w 0x4c55880050006 0xd2a003c01b0f72 0x6610280610056 0x9c4ef80070042) (w 0xc0fa80050f72 0x1e00d80131562 0x50c10f81170229 0x10d455687b30e66)))) (q (q (q (w 0x4cc0fa843d045e 0x68418181d500f2 0x9e09981f5086a 0x1bb418385170e69) (w 0x1cdc04681128053 0x7bc02c402b838a 0x9540c2817b145a 0xac0fe8143013e)) (q (w 0x9c3d887b30052 0x8bc1fb81a11302 0x594002843d086a 0x23540998aad1232) (w 0x2ac400181f5000e 0x9e009801b0f72 0xa60fa8133061d 0x50c67e82b10029))) (q (q (w 0x3364501401583ea 0x2a44120824b03f2 0x23e40848981052a 0x4cc0c98015139e) (w 0xa400581f504e6 0x9c4ef87fb00be 0x1c0b288d504e6 0x2ac4002800303ea)) (q (w 0xe00d87b90026 0x245c0f98c0f12fd 0x265c6e5806f0c8e 0x6c00187bd0f82) (w 0x18fc18040058206 0x234c00280e90c8a 0x1f044cb8dcb00de 0x16001801b0f7a)))))))) (q (q (q (q (q (q (q (w 0x70457385ed02fd 0x1e099801f08f2 0x10dc113804311ed 0x35c09980070342) (w 0x18fc1808457003e 0x60c18040079402 0x11400387690c7e 0x265c0028dcb00de)) (q (w 0x6c3de87c10006 0x1f044cb806f0c8a 0x6c3de80031b96 0x140d489dc800b) (w 0xc4cb8dcb00de 0xe00d87c10f7a 0xb402c80058c6a 0x1fec3dd80c0800f))) (q (q (w 0x1d1a005c007000a 0x16ac16984770ae6 0x172c3b786390c5e 0x282c242800b0006) (w 0x1c00287bb00b2 0x11443418d2a8027 0xc4411484b91136 0x15ec27f86150532)) (q (w 0x18bc2d582d30e8a 0x4c50186610c72 0x282c4e780a9090a 0x1c70a88390f76) (w 0xc2e5800500b2 0x25aa009c9ab0016 0x1402c8485069e 0x18f448189871322)))) (q (q (q (w 0x2462009c0130006 0x3fc242863d1476 0xc3dd8a0b139e 0x1402c8013000e) (w 0x12f435e8178802b 0x121422086db0a76 0x28ec481401b8cc2 0x264445f84850c7a)) (q (w 0xc0098015130e 0x2602009c00500b2 0x3ac0f88031133a 0x18bc48c82d3021a) (w 0x1643dd863d0c72 0x2c0098003000a 0x23c04e4015800e 0x8ea013c0250b92))) (q (q (w 0x17241248c8b0f36 0x944c789911332 0x119c013814306e2 0x18bc31c801503be) (w 0x20e4009800b000a 0x2382013c003000e 0x6cc09788bf07c2 0x77c08680eb004e)) (q (w 0x18f431c862f1206 0x1402c8013002a 0xa009c0030016 0x563dd8007012a) (w 0x3ac2e581f111a9 0x1d343b08de30b3a 0x1dd438485e110ce 0xf9c31e891900b2))))) (q (q (q (q (w 0x157c00a86150c6a 0x18bc3dd863905a6 0x1c41c80030026 0xa62e58230804f) (w 0xa412480b11161 0x7f411c88d50062 0xb4c5018615004e 0x18e402c891907ce)) (q (w 0x273c00a86350c7a 0x20e400180130c5e 0x23e200ac7bb000e 0x3ac1bf8021036e) (w 0x1854086884b05b2 0x26043fd82d30b92 0x159435586350c72 0xc31787bb002a))) (q (q (w 0x1c00987751072 0xa745848320802b 0xdc45f40218e12 0x16744b585cb00e2) (w 0x81c3a68761113e 0x7f45ad88670bc2 0x240c1f387750e12 0x2c4c383710c7a)) (q (w 0x77c2af863500b2 0x4c31780150c72 0x9e00388390006 0xe40a8865b0725) (w 0x172c14c83f512d6 0x240c4c989831c2a 0x263c0ef83710c7a 0x18bc31c802707ce)))) (q (q (q (w 0x16400580131072 0x5400180070c6a 0x16b424081668017 0x22fc0a084dd1476) (w 0x263c27f80270016 0x1641f3890303be 0x261c31a863d0c72 0x20e400180130c5e)) (q (w 0x1c00a89931306 0x1a7412d820a8017 0x219c42582d909aa 0x30403b81df0b92) (w 0x29c19186350c72 0x159435581b10042 0x1c243ba80150016 0xc41c80130c5e))) (q (q (w 0x2084022400b800e 0x4e005841b000e 0x1643fd8001009d 0x8d40e84015800e) (w 0x9e00388328043 0xa600186350029 0x169a015c233086d 0x2c1fb841317a6)) (q (w 0xaa016c0071302 0x54c026402b8266 0x51c59f8e1d0626 0xb40158031804e) (w 0x1c00580031302 0xb6009800500b2 0xae001802b0015 0xc4c2a280410b61)))))) (q (q (q (q (q (w 0x9c0a38e1d167e 0x1402c89ab0056 0xb43db897f0026 0xfdc20986e08057) (w 0xb43db897f0056 0xae00280590016 0x4c31e81af122d 0x84457801f004e)) (q (w 0x25fc001800b040a 0xac102801d0f6e 0x76003800b000a 0x101403481ad054d) (w 0x38c5e188b102aa 0x15845e989191b02 0x284400581870c7a 0xc30a80071302))) (q (q (w 0x18e431783010062 0x16400180071302 0x101424085dc8043 0x36042d885ad02aa) (w 0x26ac31e8baf122e 0xc27f897f141a 0x25fc1b584b50a96 0x1402c80210f6e)) (q (w 0x7400180290026 0x185406d88348043 0x1c4c0802900d6 0x9c0098003003a) (w 0xae0058021003e 0xac016c6390689 0x214c596402b8006 0x15cc2bd87030b4a)))) (q (q (q (w 0x16c42d689170902 0xb427f86150c7a 0x140c0758a0d0c9a 0xac3db897f028e) (w 0x7c013863500b2 0x26ac00e802106aa 0xa4009800b0006 0x760998b948027)) (q (w 0x24007800d0221 0xae242850c8043 0x1640ad81890002 0x4c0fa801d000a) (w 0xc0e580030016 0x6240008508803b 0xfdc209863500b2 0x2c001801d005b))) (q (q (w 0x233439088f0803b 0x11541c340319416 0x56c0c4800106d6 0xc00e800500b2) (w 0x401589be803b 0x1402c815b0312 0x76005801d003e 0xae31786390041)) (q (w 0x172c00f82330532 0x863178020806b 0x25e400d8977019a 0x1c644c088bd12de) (w 0xd402c86391356 0x1c0058013003a 0xa01bc0050006 0x5c167402b8056))))) (q (q (q (q (w 0x12142bd89c91186 0xdac07185b10b5a 0x6ec018401789fe 0xac31e8071002e) (w 0x1402c81f5006e 0x2c009801d006a 0x34200bc003000e 0x1647028e1d0cda)) (q (w 0x2c20983f7000a 0x4c00e8035002e 0x18200bc0030016 0x2c00b801303ea) (w 0x25e43368a268057 0x92a018c8bd12de 0x289c461402f805e 0xc40388173119a))) (q (q (w 0x2f5400c81e501d6 0x81401581a10826 0xc0fa8035002e 0x16400e80130016) (w 0xa640104017800a 0x16c2010c5cb0466 0x25e4242863d0cda 0x7401088bd12de)) (q (w 0xc02c800b0026 0x5541a3402b800a 0x28144e388cd1222 0x18f4038871f1416) (w 0x1c31c80210056 0x16400e80130016 0x8600b8003000a 0x19b438184dd02b9)))) (q (q (q (w 0x140435e863d1202 0x121400d841f192e 0x260445e896f12f2 0x1c64003864d12f6) (w 0x742c489ab0026 0x8400f80170006 0x6e00280590016 0x1214512863d00e1)) (q (w 0xc46688c304f2 0x67c3bf8906803b 0x22ac0f28e3c8057 0x244403581af02ee) (w 0x51c31e802b138e 0xc009801b003a 0x2c010801f002e 0x360200bc00500b2))) (q (q (w 0xfdc209801b00e2 0x164010801f002e 0x1e200bc00b000a 0x26007800d0012) (w 0x7d414e8b5b0aae 0x36384862f03fa 0x35a411f80e3055d 0x1b440a88afd1522)) (q (w 0x1cd44ec89090492 0x4642af800113aa 0x1643fd83e70312 0x18f431a878d0012) (w 0x1c2431780a70c72 0x2c0098017001a 0x1cd2007c0070006 0x6e004855f0dda))))))) (q (q (q (q (q (w 0xc005802d001d 0x6bc3f08162801f 0x26fc48488c50a3e 0x4642af80010e6a) (w 0x2402c81890baa 0x18e431e86350f1a 0x5c384862f014e 0x3c00f80030026)) (q (w 0x18e400d400f8016 0x3c00dc1a106ae 0x1c24001862f0016 0x10e2007c013002e) (w 0x1cd428d859d0cae 0x2408c86150abe 0x18e43a5875d0f1a 0x76384862f014e))) (q (q (w 0x72010c6390011 0x18bc384800f0036 0x4c0058003002e 0x173c04c80c6801f) (w 0x23142b2809b0286 0x164000800b002a 0x4e001800f0c6a 0x20406f81d90021)) (q (w 0x1724005808d0266 0x460078003031e 0x50c0fa862f10c9 0x4c0c78011004e) (w 0x4600780030016 0x18f40ad81811211 0x2c00a81890136 0x3c31a80590002)))) (q (q (q (w 0x82008c0030022 0x44009c18f0c5e 0x6ea008c00f0006 0x159439b800b0f66) (w 0x3c0018635002a 0x5c31e80a2802f 0x50c0fa8189028e 0x44000800b002a)) (q (w 0x3c001863500b2 0x6e3178008802f 0x26c0ad83cf0311 0x440098015002e) (w 0x2c001863500b2 0x40514011801e 0x18d402c80ed020e 0x441198225045a))) (q (q (w 0x23e200ac0030016 0x9c3db8919023e 0x12bc20d8007008a 0x441198225045a) (w 0x3c31a80590016 0x119c00d40178006 0x7d467e87371ae6 0x5c2b2809b0286)) (q (w 0xc00a86350b92 0x240200ac00f0016 0x233200dc8bd020a 0x339c478401d8e3e) (w 0x6c038801d079e 0x18d400b80590136 0x8b40f2800f002a 0x2c0088233044a))))) (q (q (q (q (w 0x4d401940118006 0x1cdc3878b6b0032 0x15940a181f5001a 0x3c00182050052) (w 0x560058011003e 0x404d84c113ad 0x1402c80ed0312 0x3c00180150052)) (q (w 0x60058011003e 0xb7c0f0802f0065 0x1c3c6b984670df6 0x9410285c9001a) (w 0x7d466b85650e6e 0x2443db80450286 0x1c00180010c6a 0x106c00784af0022))) (q (q (w 0x50458c40058016 0x9c3db8a431162 0x106c003864d008a 0x164008801f095e) (w 0x794002800f0c6a 0x1e001800b046a 0x22f444e80231631 0x164008801f0c9a)) (q (w 0x8d40f280050c6a 0x162006c00b0006 0x3413c863501e2 0xc00780010026) (w 0x1bf434a4015800a 0x94465866104f2 0x24376830e802f 0x2c39a86390c5e)))) (q (q (q (w 0x400980070aca 0x167200cc003001e 0x46c317885d041e 0x76c31c87570112) (w 0x1724005801f0032 0x4c003801106aa 0x6600780030002 0x21743ab875d0f69)) (q (w 0x2631c862f0012 0x5c004842d0031 0x140068355119a 0x4c008801f000e) (w 0xc005800f0002 0x22ac00a88948013 0x1c4004817700ca 0x164008801f001a))) (q (w 0x8940f280050c6a 0xc009800b046a 0x1c04d800f0002 0x3c00580030026) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h81 h91 h94 h111 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R u60 (R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59) 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970121 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z4144,Z791,Z791⟩,Z1561,Z2346⟩,⟨⟨Z181,Z3825,Z181,Z181⟩,Z957,Z1770,Z2589⟩,⟨⟨Z474,(R Z3965 u91 91),Z474,Z474⟩,(R u85 Z1108 85),(R u37 Z1906 37),Z2813⟩,⟨⟨Z602,(R Z4063 u91 91),Z602,Z602⟩,Z1293,(R u121 Z2096 121),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R u1 Z45 1),(R u1 Z45 1)⟩,Z810,Z1620,Z2372⟩,⟨⟨(R Z296 u69 69),Z3905,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1808,Z2645⟩,⟨⟨Z497,Z3987,Z497,Z497⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z643 u5 5),Z4082,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1353,Z2166,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,Z883,(R u37 (R u1 Z1666 1) 37),(R u111 Z2421 111)⟩,⟨⟨(R Z375 u136 136),Z3927,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1035,Z1846,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,Z1199,Z2016,(R u57 Z2926 57)⟩,⟨⟨(R Z693 u142 142),Z4104,(R Z693 u142 142),(R Z693 u142 142)⟩,(R u21 Z1449 21),Z2253,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z156,Z3749,Z156,Z156⟩,Z925,Z1734,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z440 65),Z3946,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1064 85),(R u37 Z1879 37),Z2778⟩,⟨⟨Z551,Z4043,Z551,Z551⟩,Z1228,Z2052,(R u121 Z2942 121)⟩,⟨⟨(R u111 Z770 111),Z4124,(R u111 Z770 111),(R u111 Z770 111)⟩,Z1510,(R u37 Z2296 37),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z4150,Z796,Z796⟩,(R Z1577 u63 63),Z2356⟩,⟨⟨Z185,Z3871,Z185,Z185⟩,Z969,Z1775,Z2593⟩,⟨⟨Z478,Z3970,Z478,Z478⟩,Z1129,(R u37 Z1910 37),(R u127 Z2837 127)⟩,⟨⟨Z611,Z4068,Z611,Z611⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2117,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,(R (R Z1627 u28 28) u160 160),Z2377⟩,⟨⟨(R Z323 u5 5),Z3909,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1016,Z1813,Z2677⟩,⟨⟨Z501,Z3999,Z501,Z501⟩,(R u85 Z1168 85),(R u37 Z1959 37),Z2892⟩,⟨⟨Z650,Z4086,Z650,Z650⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,Z898,(R u101 (R u65 Z1692 65) 101),(R u127 (R u111 Z2428 111) 127)⟩,⟨⟨(R Z379 u136 136),Z3931,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1039,Z1864,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z524,Z4029,Z524,Z524⟩,Z1213,Z2029,(R u121 Z2930 121)⟩,⟨⟨(R Z720 u94 94),Z4108,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u21 Z1461 21),Z2260,Z3318⟩⟩,⟨⟨⟨Z160,Z3773,Z160,Z160⟩,(R Z930 u81 81),Z1750,Z2541⟩,⟨⟨Z455,Z3950,Z455,Z455⟩,Z1076,(R u37 (R Z1888 u5 5) 37),Z2793⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1235,Z2056,(R u121 Z2977 121)⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,Z1517,(R u111 (R u101 Z2313 101) 111),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3522,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z801,Z4158,Z801,Z801⟩,(R u127 Z1588 127),Z2362⟩,⟨⟨Z191,Z3892,Z191,Z191⟩,(R (R Z984 u81 81) u91 91),Z1788,Z2613⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,(R u21 Z1133 21),(R u101 Z1932 101),Z2842⟩,⟨⟨Z615,Z4072,Z615,Z615⟩,Z1322,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,Z1649,(R u111 Z2412 111)⟩,⟨⟨Z333,Z3916,Z333,Z333⟩,Z1023,Z1819,Z2685⟩,⟨⟨Z505,Z4013,Z505,Z505⟩,Z1182,(R u101 Z1985 101),(R Z2906 u128 128)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,Z1431,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,Z904,Z1712,(R (R (R Z2457 u44 44) u47 47) u176 176)⟩,⟨⟨Z405,Z3935,Z405,Z405⟩,(R u21 Z1046 21),Z1868,Z2753⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,Z1219,Z2035,(R u121 Z2934 121)⟩,⟨⟨Z725,Z4114,Z725,Z725⟩,(R Z1470 u157 157),(R Z2270 u124 124),Z3323⟩⟩,⟨⟨⟨Z165,Z3813,Z165,Z165⟩,Z936,Z1754,Z2560⟩,⟨⟨Z463,Z3954,Z463,Z463⟩,(R u21 Z1081 21),(R u101 Z1892 101),Z2797⟩,⟨⟨Z576,(R Z4054 u91 91),Z576,Z576⟩,(R u57 Z1248 57),Z2061,(R u121 Z2981 121)⟩,⟨⟨Z783,Z4134,Z783,Z783⟩,Z1524,Z2333,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,(R Z1600 u91 91),Z2368⟩,⟨⟨Z284,Z3900,Z284,Z284⟩,Z990,Z1798,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,(R u21 Z1143 21),(R u101 Z1936 101),Z2859⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,(R Z1337 u94 94),Z2156,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1656 u94 94) u128 128),(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨(R Z352 u69 69),Z3922,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1030,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2695 u124 124)⟩,⟨⟨Z512,Z4021,Z512,Z512⟩,Z1190,(R u111 (R u101 Z1998 101) 111),(R Z2911 u128 128)⟩,⟨⟨Z684,Z4096,Z684,Z684⟩,(R (R Z1442 u91 91) u124 124),(R u111 Z2214 111),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z150,Z3696,Z150,Z150⟩,Z921,Z1727,Z2474⟩,⟨⟨(R u1 Z417 1),Z3941,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1057 21),(R u37 Z1874 37),Z2768⟩,⟨⟨Z539,Z4039,Z539,Z539⟩,Z1224,Z2048,(R u121 Z2938 121)⟩,⟨⟨Z741,Z4118,Z741,Z741⟩,Z1501,(R Z2275 u124 124),Z3351⟩⟩,⟨⟨⟨Z175,Z3820,Z175,Z175⟩,Z945,Z1760,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z470,Z3959,Z470,Z470⟩,(R u21 Z1085 21),(R u101 Z1898 101),Z2803⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4058 u91 91),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,Z1554,Z2341,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z4146,Z792,Z792⟩,Z1565,Z2347⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,Z959,Z1771,Z2590⟩,⟨⟨Z475,Z3966,Z475,Z475⟩,(R u85 Z1109 85),(R u37 Z1907 37),(R Z2827 u63 63)⟩,⟨⟨Z604,Z4065,Z604,Z604⟩,Z1294,(R u121 Z2100 121),(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R u65 Z62 65),(R u65 Z62 65)⟩,Z811,(R u64 Z1621 64),Z2373⟩,⟨⟨(R Z298 u69 69),Z3906,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1809,Z2646⟩,⟨⟨Z498,Z3990,Z498,Z498⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2886⟩,⟨⟨(R Z644 u5 5),Z4083,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1355,Z2167,Z3201⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,Z894,(R u37 (R u1 Z1672 1) 37),(R u127 (R u111 Z2424 111) 127)⟩,⟨⟨(R Z376 u136 136),Z3928,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1036,Z1852,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z520,Z4026,Z520,Z520⟩,Z1200,Z2020,(R u57 Z2927 57)⟩,⟨⟨(R Z695 u142 142),Z4105,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u21 Z1452 21),Z2254,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,Z926,Z1735,Z2511⟩,⟨⟨(R u65 Z441 65),Z3947,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1068 85),(R u37 Z1880 37),Z2790⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,Z1229,Z2053,(R u121 Z2943 121)⟩,⟨⟨Z771,Z4125,Z771,Z771⟩,Z1511,(R (R Z2299 u47 47) u173 173),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,Z4152,Z797,Z797⟩,Z1582,Z2358⟩,⟨⟨Z186,Z3872,Z186,Z186⟩,Z972,Z1782,Z2594⟩,⟨⟨Z479,Z3971,Z479,Z479⟩,(R u21 Z1130 21),(R u37 Z1911 37),Z2838⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2124,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3604,(R u65 Z67 65),(R u65 Z67 65)⟩,Z817,Z1637,Z2379⟩,⟨⟨(R Z326 u5 5),Z3911,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1018,Z1814,Z2679⟩,⟨⟨Z502,Z4001,Z502,Z502⟩,(R u85 Z1169 85),(R u37 Z1961 37),Z2895⟩,⟨⟨(R Z666 u69 69),Z4087,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,Z899,(R u101 (R u65 Z1698 65) 101),(R u111 Z2430 111)⟩,⟨⟨Z402,Z3932,Z402,Z402⟩,Z1040,Z1865,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,Z1216,Z2030,(R u121 Z2931 121)⟩,⟨⟨(R Z722 u94 94),Z4109,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u21 Z1462 21),Z2262,Z3319⟩⟩,⟨⟨⟨Z161,Z3774,Z161,Z161⟩,(R Z931 u81 81),Z1751,Z2547⟩,⟨⟨Z459,Z3951,Z459,Z459⟩,(R u21 Z1077 21),(R u101 Z1889 101),Z2794⟩,⟨⟨Z566,(R Z4050 u91 91),Z566,Z566⟩,(R u57 Z1239 57),Z2057,(R u121 Z2978 121)⟩,⟨⟨Z780,Z4129,Z780,Z780⟩,Z1518,(R u111 (R u101 Z2317 101) 111),Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z803,Z4159,Z803,Z803⟩,(R u127 Z1589 127),Z2365⟩,⟨⟨Z261,Z3896,Z261,Z261⟩,(R (R Z986 u81 81) u91 91),Z1791,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z486,Z3975,Z486,Z486⟩,(R u21 Z1140 21),(R u101 Z1933 101),(R u127 Z2849 127)⟩,⟨⟨Z616,Z4073,Z616,Z616⟩,Z1334,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,(R Z1653 u94 94),(R u111 Z2413 111)⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,Z1027,Z1822,Z2686⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,Z1187,(R u111 (R u101 Z1986 101) 111),(R Z2907 u128 128)⟩,⟨⟨Z677,Z4093,Z677,Z677⟩,Z1432,(R u111 Z2201 111),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z906,Z1723,(R u111 Z2462 111)⟩,⟨⟨Z406,Z3936,Z406,Z406⟩,(R u21 Z1048 21),Z1869,Z2764⟩,⟨⟨Z532,Z4036,Z532,Z532⟩,Z1221,Z2042,(R u121 Z2935 121)⟩,⟨⟨Z730,Z4115,Z730,Z730⟩,(R u85 Z1487 85),(R Z2272 u124 124),Z3325⟩⟩,⟨⟨⟨Z172,Z3816,Z172,Z172⟩,Z941,Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z465,Z3955,Z465,Z465⟩,(R u21 Z1082 21),(R u101 Z1894 101),Z2798⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4055 u91 91),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),Z2064,(R u121 Z2982 121)⟩,⟨⟨Z784,Z4135,Z784,Z784⟩,Z1525,Z2335,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,Z807,Z1606,Z2369⟩,⟨⟨Z286,Z3901,Z286,Z286⟩,Z992,Z1799,Z2641⟩,⟨⟨Z492,Z3981,Z492,Z492⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u64 Z2868 64)⟩,⟨⟨Z621,Z4079,Z621,Z621⟩,Z1338,Z2161,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z842 1) 21),(R Z1657 u128 128),(R u111 Z2417 111)⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,Z1031,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2697 u124 124)⟩,⟨⟨Z515,Z4022,Z515,Z515⟩,Z1193,(R u111 (R u101 Z1999 101) 111),(R u57 Z2923 57)⟩,⟨⟨Z687,Z4099,Z687,Z687⟩,(R (R Z1444 u91 91) u124 124),Z2220,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨Z151,Z3742,Z151,Z151⟩,Z922,Z1728,Z2476⟩,⟨⟨(R u1 Z420 1),Z3943,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),Z2770⟩,⟨⟨Z542,Z4040,Z542,Z542⟩,Z1225,Z2049,(R u121 Z2939 121)⟩,⟨⟨(R (R Z746 u47 47) u143 143),Z4119,(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,Z1503,Z2276,Z3352⟩⟩,⟨⟨⟨Z176,Z3821,Z176,Z176⟩,Z946,Z1761,Z2574⟩,⟨⟨Z471,Z3961,Z471,Z471⟩,(R Z1102 u150 150),(R u101 Z1901 101),Z2804⟩,⟨⟨Z596,(R Z4059 u91 91),Z596,Z596⟩,(R u121 Z1271 121),(R u57 Z2076 57),Z3105⟩,⟨⟨Z788,Z4141,Z788,Z788⟩,Z1556,Z2342,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4148,Z794,Z794⟩,Z1570,Z2348⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,Z962,Z1773,Z2591⟩,⟨⟨Z476,Z3968,Z476,Z476⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R Z2830 u63 63)⟩,⟨⟨Z609,Z4066,Z609,Z609⟩,Z1296,(R u121 Z2102 121),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3601,(R u65 Z63 65),(R u65 Z63 65)⟩,Z813,(R u64 Z1622 64),Z2374⟩,⟨⟨Z300,Z3907,Z300,Z300⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1810,Z2674⟩,⟨⟨Z499,Z3995,Z499,Z499⟩,(R u85 Z1159 85),Z1957,Z2888⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,Z1358,Z2168,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,Z896,(R u37 (R u1 Z1677 1) 37),(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨(R Z377 u136 136),Z3929,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1037,Z1856,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z521,Z4027,Z521,Z521⟩,Z1201,Z2022,(R u57 Z2928 57)⟩,⟨⟨Z710,Z4106,Z710,Z710⟩,(R u21 Z1456 21),Z2256,(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨⟨Z158,Z3765,Z158,Z158⟩,Z927,Z1737,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z443 65),Z3948,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1073 85),(R u37 Z1882 37),Z2791⟩,⟨⟨(R Z559 u91 91),Z4045,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1230,Z2054,(R u121 Z2944 121)⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,Z1512,(R u111 (R u101 Z2304 101) 111),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,Z4154,Z798,Z798⟩,(R u127 Z1583 127),Z2359⟩,⟨⟨Z187,Z3887,Z187,Z187⟩,Z981,Z1785,Z2606⟩,⟨⟨Z480,Z3972,Z480,Z480⟩,(R u21 Z1131 21),(R u37 Z1912 37),(R u127 Z2840 127)⟩,⟨⟨Z613,Z4070,Z613,Z613⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2135,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1638,Z2380⟩,⟨⟨Z331,Z3913,Z331,Z331⟩,Z1021,Z1817,Z2680⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,(R u85 Z1171 85),(R u37 Z1970 37),Z2898⟩,⟨⟨(R Z668 u69 69),Z4088,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,Z901,(R u101 (R u65 Z1703 65) 101),Z2435⟩,⟨⟨Z403,Z3933,Z403,Z403⟩,Z1041,Z1866,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z528,Z4032,Z528,Z528⟩,Z1217,Z2031,(R u121 Z2932 121)⟩,⟨⟨(R Z723 u94 94),Z4110,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u21 Z1464 21),Z2264,Z3321⟩⟩,⟨⟨⟨Z163,Z3810,Z163,Z163⟩,(R Z932 u81 81),Z1752,Z2548⟩,⟨⟨Z460,Z3952,Z460,Z460⟩,(R u21 Z1078 21),(R u101 Z1890 101),Z2795⟩,⟨⟨Z567,(R Z4052 u91 91),Z567,Z567⟩,(R u57 Z1242 57),Z2059,(R u121 Z2979 121)⟩,⟨⟨Z781,Z4131,Z781,Z781⟩,Z1519,Z2329,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z804,Z4163,Z804,Z804⟩,(R u127 Z1595 127),Z2366⟩,⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z988 u81 81) u91 91),Z1796,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,(R u21 Z1141 21),(R u101 Z1934 101),(R u127 Z2850 127)⟩,⟨⟨Z617,Z4074,Z617,Z617⟩,(R Z1335 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,Z823,(R (R Z1654 u94 94) u128 128),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨(R Z349 u69 69),Z3919,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1028,Z1825,Z2689⟩,⟨⟨Z507,(R Z4018 u91 91),Z507,Z507⟩,Z1188,(R u111 (R u101 Z1995 101) 111),(R Z2909 u128 128)⟩,⟨⟨Z678,Z4094,Z678,Z678⟩,Z1434,(R u111 Z2203 111),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨Z147,Z3690,Z147,Z147⟩,Z908,Z1724,(R u111 Z2465 111)⟩,⟨⟨(R u1 Z408 1),Z3938,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1049 21),Z1870,Z2765⟩,⟨⟨Z533,Z4037,Z533,Z533⟩,Z1222,Z2043,(R u121 Z2936 121)⟩,⟨⟨Z735,Z4116,Z735,Z735⟩,(R u85 Z1488 85),(R Z2273 u124 124),Z3327⟩⟩,⟨⟨⟨Z173,Z3817,Z173,Z173⟩,Z943,Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z466,Z3956,Z466,Z466⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2799⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4056 u91 91),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u57 Z1254 57),(R u57 Z2067 57),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z785,Z4136,Z785,Z785⟩,Z1526,Z2336,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,(R u64 Z1610 64),Z2370⟩,⟨⟨Z287,(R Z3902 u91 91),Z287,Z287⟩,Z995,Z1800,Z2642⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,(R u21 Z1145 21),(R u101 Z1938 101),(R u64 Z2874 64)⟩,⟨⟨Z622,Z4080,Z622,Z622⟩,(R Z1339 u94 94),Z2164,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1658 u94 94) u128 128),(R u127 (R u111 Z2418 111) 127)⟩,⟨⟨Z360,(R Z3924 u91 91),Z360,Z360⟩,Z1032,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2699 u124 124)⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,Z1194,(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨Z689,Z4100,Z689,Z689⟩,(R (R Z1445 u91 91) u124 124),Z2250,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨Z152,Z3746,Z152,Z152⟩,Z923,Z1729,(R Z2487 u128 128)⟩,⟨⟨(R Z429 u137 137),Z3944,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1060 85),(R u37 Z1876 37),Z2771⟩,⟨⟨Z543,Z4041,Z543,Z543⟩,Z1226,Z2050,(R u121 Z2940 121)⟩,⟨⟨(R (R Z748 u47 47) u143 143),Z4120,(R (R Z748 u47 47) u143 143),(R (R Z748 u47 47) u143 143)⟩,Z1506,(R u37 Z2284 37),Z3372⟩⟩,⟨⟨⟨Z177,Z3823,Z177,Z177⟩,Z954,Z1763,Z2583⟩,⟨⟨Z472,Z3963,Z472,Z472⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z597,(R Z4060 u91 91),Z597,Z597⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z789,Z4142,Z789,Z789⟩,Z1558,Z2344,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4149,Z795,Z795⟩,(R Z1575 u63 63),Z2353⟩,⟨⟨Z184,Z3868,Z184,Z184⟩,Z968,Z1774,Z2592⟩,⟨⟨Z477,Z3969,Z477,Z477⟩,(R Z1128 u94 94),(R u37 Z1909 37),(R Z2832 u63 63)⟩,⟨⟨Z610,Z4067,Z610,Z610⟩,Z1305,(R u121 Z2106 121),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,(R u65 Z64 65),(R u65 Z64 65)⟩,Z815,(R u64 Z1626 64),Z2375⟩,⟨⟨Z308,Z3908,Z308,Z308⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1811,Z2676⟩,⟨⟨Z500,Z3997,Z500,Z500⟩,(R u85 Z1166 85),Z1958,Z2889⟩,⟨⟨Z647,Z4085,Z647,Z647⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2169,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,Z897,(R u37 (R u1 Z1678 1) 37),(R u127 (R u111 Z2427 111) 127)⟩,⟨⟨(R Z378 u136 136),Z3930,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1038,Z1862,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z522,Z4028,Z522,Z522⟩,Z1206,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z718 u94 94),Z4107,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u21 Z1458 21),Z2258,Z3317⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,Z929,Z1749,(R Z2537 u81 81)⟩,⟨⟨(R u65 Z446 65),Z3949,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1885 37),Z2792⟩,⟨⟨(R Z564 u91 91),Z4046,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1231,Z2055,(R u121 Z2945 121)⟩,⟨⟨Z778,Z4127,Z778,Z778⟩,Z1514,(R u101 Z2310 101),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,Z4155,Z800,Z800⟩,Z1587,Z2361⟩,⟨⟨Z188,Z3888,Z188,Z188⟩,(R (R Z983 u81 81) u91 91),Z1787,Z2610⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,(R u21 Z1132 21),(R u37 Z1913 37),(R u127 Z2841 127)⟩,⟨⟨Z614,Z4071,Z614,Z614⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,Z1640,(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨Z332,Z3914,Z332,Z332⟩,Z1022,Z1818,Z2683⟩,⟨⟨Z504,Z4009,Z504,Z504⟩,Z1180,(R u37 Z1971 37),Z2901⟩,⟨⟨(R Z670 u69 69),Z4090,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1367 u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,Z903,(R u101 (R u65 Z1704 65) 101),(R u64 Z2451 64)⟩,⟨⟨Z404,Z3934,Z404,Z404⟩,(R u21 Z1044 21),Z1867,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z529,(R Z4034 u91 91),Z529,Z529⟩,Z1218,Z2034,(R u121 Z2933 121)⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,(R u21 Z1467 21),Z2267,Z3322⟩⟩,⟨⟨⟨Z164,Z3811,Z164,Z164⟩,(R Z933 u81 81),Z1753,Z2551⟩,⟨⟨Z462,Z3953,Z462,Z462⟩,(R u21 Z1080 21),(R u101 Z1891 101),Z2796⟩,⟨⟨Z570,(R Z4053 u91 91),Z570,Z570⟩,(R u57 Z1245 57),Z2060,(R u121 Z2980 121)⟩,⟨⟨Z782,Z4133,Z782,Z782⟩,Z1520,Z2330,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,Z805,(R u127 Z1599 127),Z2367⟩,⟨⟨(R Z272 u5 5),Z3898,(R Z272 u5 5),(R Z272 u5 5)⟩,Z989,Z1797,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z489,Z3977,Z489,Z489⟩,(R u21 Z1142 21),(R u101 Z1935 101),Z2855⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,(R Z1336 u94 94),Z2150,Z3168⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,Z825,(R (R Z1655 u94 94) u128 128),(R u111 Z2415 111)⟩,⟨⟨(R Z350 u69 69),Z3920,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1029,Z1831,Z2692⟩,⟨⟨Z510,Z4019,Z510,Z510⟩,Z1189,(R u101 Z1996 101),(R Z2910 u128 128)⟩,⟨⟨Z681,Z4095,Z681,Z681⟩,Z1437,(R u111 Z2207 111),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z149,Z3694,Z149,Z149⟩,Z920,Z1726,(R u111 Z2468 111)⟩,⟨⟨(R u1 Z415 1),Z3940,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1050 21),(R u37 Z1873 37),Z2766⟩,⟨⟨Z534,Z4038,Z534,Z534⟩,Z1223,Z2045,(R u121 Z2937 121)⟩,⟨⟨Z736,Z4117,Z736,Z736⟩,(R Z1496 u94 94),(R Z2274 u124 124),Z3328⟩⟩,⟨⟨⟨Z174,Z3818,Z174,Z174⟩,Z944,Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,(R u21 Z1084 21),(R u101 Z1896 101),Z2802⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z4057 u91 91),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1256,(R u57 Z2070 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z786,Z4137,Z786,Z786⟩,Z1553,Z2340,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3559,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,(R u64 Z1615 64),Z2371⟩,⟨⟨Z288,Z3903,Z288,Z288⟩,Z1001,Z1801,Z2644⟩,⟨⟨Z496,(R Z3985 u91 91),Z496,Z496⟩,(R Z1154 u151 151),(R u101 Z1939 101),Z2875⟩,⟨⟨(R Z640 u5 5),Z4081,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1340 u94 94),Z2165,Z3178⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R u1 Z849 1) 21),Z1659,(R u127 (R u111 Z2420 111) 127)⟩,⟨⟨Z373,Z3925,Z373,Z373⟩,Z1033,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2700⟩,⟨⟨Z518,Z4024,Z518,Z518⟩,Z1195,Z2011,(R u57 Z2925 57)⟩,⟨⟨Z690,Z4103,Z690,Z690⟩,Z1447,Z2251,(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨Z155,Z3747,Z155,Z155⟩,Z924,Z1732,Z2488⟩,⟨⟨(R u65 Z434 65),(R Z3945 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1062 85),(R u37 Z1878 37),Z2777⟩,⟨⟨Z547,Z4042,Z547,Z547⟩,Z1227,Z2051,(R u121 Z2941 121)⟩,⟨⟨(R (R Z749 u47 47) u143 143),Z4122,(R (R Z749 u47 47) u143 143),(R (R Z749 u47 47) u143 143)⟩,Z1507,(R u37 Z2285 37),Z3375⟩⟩,⟨⟨⟨Z180,Z3824,Z180,Z180⟩,Z956,Z1765,Z2588⟩,⟨⟨Z473,Z3964,Z473,Z473⟩,(R u85 Z1106 85),Z1905,Z2812⟩,⟨⟨Z598,(R Z4061 u91 91),Z598,Z598⟩,Z1288,(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨Z790,Z4143,Z790,Z790⟩,Z1559,Z2345,Z3496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
