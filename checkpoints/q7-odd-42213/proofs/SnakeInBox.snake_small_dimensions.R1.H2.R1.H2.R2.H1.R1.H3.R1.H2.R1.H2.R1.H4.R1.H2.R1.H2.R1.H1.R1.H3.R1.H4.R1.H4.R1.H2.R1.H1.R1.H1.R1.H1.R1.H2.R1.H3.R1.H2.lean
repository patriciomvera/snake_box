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
private def s1970109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 1597507) (lf 6913040483)) (node (node (lf 92919001325701) (lf 10604077086) (lf 92919001325701) (lf 92919001325701)) (lf 101716168335497) (lf 119311039013001) (lf 132507057823949)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622097) (lf 101553901283135817486237712) (lf 13946297033705294348346)) (node (lf 50029859676187) (lf 12953526441) (lf 1810651) (lf 3309863))) (node (node (node (lf 4630814725) (lf 15771762704) (lf 4630814725) (lf 4630814725)) (lf 55528894308389) (lf 55531042021381) (lf 9003056068993060733092)) (node (node (lf 112710479093893) (lf 16912449571) (lf 112710479093893) (lf 112710479093893)) (lf 385059) (lf 1695949) (lf 132507192058063)) (node (node (lf 7822122132367603810436) (lf 126457259802696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607917) (lf 5704933395) (lf 139104664527069)) (node (lf 51131384569877) (lf 12819325083) (lf 68725718556701) (lf 3326269))) (node (node (node (lf 4765048839) (lf 126454038577176) (lf 4765048839) (lf 4765048839)) (lf 810742502202318980) (lf 8412670172895966150788) (lf 1044962122311188646)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234853) (lf 5167947789) (lf 1085498367919587536)) (node (node (lf 10671562903) (lf 15772336214) (lf 10671562903) (lf 10671562903)) (lf 12148170899) (lf 121510330785941) (lf 1729450434148171840)) (node (lf 279240771163570190) (lf 95509714830349899919622172) (lf 121510330736797) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (lf 127005338427527) (lf 127008023109831) (lf 1080992018976014504)) (node (node (lf 29138736029715) (lf 117660629778496) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 7449731143) (lf 2056403)) (node (node (lf 13745371906056) (lf 131956831289446) (lf 13745371906056) (lf 13745371906056)) (lf 1098979476296319124) (lf 123709622509781) (lf 3244303)) (node (lf 35736342732825) (lf 12819325087) (lf 1761487) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 86871082516496) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 811075) (lf 1876069)) (node (node (lf 110512261177481) (lf 11274616867) (lf 110512261177481) (lf 110512261177481)) (lf 101716168319113) (lf 8560262138234951729288) (lf 132507057627309)) (node (node (lf 117110136283283) (lf 876611) (lf 117110136283283) (lf 117110136283283)) (lf 35737416572945) (lf 123709085556937) (lf 2056411)) (node (lf 120409073885339) (lf 106115288703129) (lf 1810525) (lf 3244331))) (node (node (node (lf 13221568645) (lf 86871619387416) (lf 13221568645) (lf 13221568645)) (lf 88253503491431971867082756) (lf 117111747322053) (lf 61029808365639)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 1433773) (lf 1695939) (lf 16040911055)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 14698586323) (lf 139105000063196)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 139103322218715) (lf 3178821))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 56630687899719) (lf 128108608659657)) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 10671546515) (lf 126458870415456) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 9003002018649834406036) (lf 3227907)) (node (lf 1318945) (lf 35738356146207) (lf 9298167940976811344028) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 138548935098396) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 8486430125394151096454) (lf 1007723)) (node (node (lf 15944596496389) (lf 12885778496) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 16040730831) (lf 1728691)) (node (node (lf 88520954929289) (lf 16912449643) (lf 88520954929289) (lf 88520954929289)) (lf 12819308723) (lf 119311441666201) (lf 3211543)) (node (lf 53328528744465) (lf 1581121) (lf 1843297) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 303139) (lf 1859779) (lf 59380406698020)) (node (node (lf 7379454313395251101828) (lf 13422362659) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 630851) (lf 8855504637150434525356)) (node (node (lf 99516071190661) (lf 16107044931) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 132505178579089) (lf 8389615709)) (node (lf 981886983952621714) (lf 1531963) (lf 51133398294557) (lf 3211569))) (node (node (node (lf 13221666949) (lf 105563317338136) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 117111478853765) (lf 60480052543526)) (node (node (lf 927837190414786694) (lf 123156577386536) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925295) (lf 1925339) (lf 1974385)) (node (node (lf 47830836387863) (lf 14227955796) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497320592) (lf 1744981) (lf 1958079)) (node (lf 990879889489035404) (lf 35738221977645) (lf 139103053766813) (lf 3293509))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 10847144907794593103878) (lf 98530627489893313900199942) (lf 128108608430249)) (node (node (lf 12013707411) (lf 12080472116) (lf 12013707411) (lf 12013707411)) (lf 1062946280693858444) (lf 15906611405) (lf 811059)) (node (node (lf 118208171532423) (lf 138553498501216) (lf 118208171532423) (lf 118208171532423)) (lf 32988906012708) (lf 1761367) (lf 3318163)) (node (lf 53328528793629) (lf 106115691405471) (lf 15101255887) (lf 3178845))) (node (node (node (lf 79791760605869319544422404) (lf 10603749406) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 26391030841380) (lf 40136939708425) (lf 2056427)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 1958095) (lf 16980549813)) (node (lf 101715631349909) (lf 104465954128038) (lf 123709622395033) (lf 3244315)) (node (lf 87046201075363972785569808) (lf 4362477601) (lf 15101305049) (lf 3260783)))) (node (node (node (node (lf 1409359877) (lf 116557896908816) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 55531042054213) (lf 134705543946405)) (node (node (lf 9887797121271134789636) (lf 15301640227) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118009301034107016) (lf 745551) (lf 62129856897071)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 132506252353681) (lf 8389500989)) (node (lf 51131384569883) (lf 8254906427) (lf 53332555702301) (lf 3178813))) (node (node (node (lf 2617319431) (lf 116558433779736) (lf 2617319431) (lf 2617319431)) (lf 99517413499013) (lf 125908377182341) (lf 131407277777063)) (node (node (lf 2951695233922430500872) (lf 15771959336) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4094042157) (lf 6241787981) (lf 508967238280806448)) (node (node (lf 10256524826167014998022) (lf 123159664394326) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840787) (lf 50583239802900) (lf 1024065)) (node (lf 34636696870935) (lf 33538661785629) (lf 139103322218701) (lf 3260743))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 15503532199) (lf 113812943986823) (lf 132506789159081)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 3288719375) (lf 1695823) (lf 2007267)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 134702591025317) (lf 5839044630) (lf 3211529)) (node (lf 35736342749201) (lf 1581247) (lf 15101190303) (lf 3293533))) (node (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (lf 97318121824421) (lf 43985364631560) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 14362001475) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 53331750412361) (lf 2056315)) (node (lf 7969822186296669536392) (lf 104465551376534) (lf 1794139) (lf 3309861)) (node (lf 106113677910161) (lf 106115624272032) (lf 15101206689) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3342721) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 565315) (lf 106993846205060452603936802)) (node (node (lf 110511187370117) (lf 15771877406) (lf 110511187370117) (lf 110511187370117)) (lf 128105521160359) (lf 8560262142083443769540) (lf 132507057823917)) (node (node (lf 117108257235091) (lf 15302418532) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 123709085573321) (lf 2072827)) (node (lf 10404369013426366930962) (lf 12953526425) (lf 16846135515) (lf 3326247))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 97926090784102505085681668) (lf 9003074083391570215076)) (node (node (lf 112711552835717) (lf 98967321215016) (lf 112711552835717) (lf 112711552835717)) (lf 483375) (lf 1679555) (lf 132507192058031)) (node (node (lf 7822230220957885309074) (lf 15772221512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751733905) (lf 6107619411) (lf 1139548161054703836)) (node (lf 3394471143134332141580) (lf 16845889723) (lf 105181121531399715726917660) (lf 3211583))) (node (node (node (lf 9597689991) (lf 10201423896) (lf 9597689991) (lf 9597689991)) (lf 1026915284316102788) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315365933) (lf 7315628109) (lf 1085498367919587504)) (node (node (lf 10268893319) (lf 131955757547606) (lf 10268893319) (lf 10268893319)) (lf 1532083) (lf 117112149942421) (lf 3162371)) (node (lf 88521357615255) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 126454307012636) (lf 40134925950981) (lf 40134925950981)) (lf 15503515783) (lf 127007486173319) (lf 893035)) (node (node (lf 46730922074131) (lf 123158187999296) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 5302181903) (lf 2056371)) (node (node (lf 17593863946248) (lf 138553901154406) (lf 17593863946248) (lf 17593863946248)) (lf 9002839869819446395028) (lf 119311441764553) (lf 3326223)) (node (lf 53328528777241) (lf 1564859) (lf 1761439) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 1614019) (lf 59930162520133)) (node (node (lf 110512261243017) (lf 12080021539) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160357) (lf 8560262142083443769480) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 1925187) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446953) (lf 132505178579145) (lf 2056379)) (node (lf 981871590655615122) (lf 101716973658265) (lf 53332555817045) (lf 3260715))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (lf 88255274414894044026257412) (lf 125907840344261) (lf 56631493189671)) (node (node (lf 9961593105863934074886) (lf 109962437656616) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532077) (lf 1794255) (lf 16040911023)) (node (node (lf 17044108140563) (lf 123159530176596) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 14295916691) (lf 1139548161054703836)) (node (lf 990879889489084564) (lf 33539064504349) (lf 123709890977949) (lf 3195205))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 56628003282983) (lf 47833655336967) (lf 128108608659625)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 11611185293) (lf 14832738501) (lf 1007715)) (node (node (lf 118208171532435) (lf 15033262176) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 9002984002601856041108) (lf 3252619)) (node (lf 18144022470681) (lf 1432179870104240174) (lf 9298167940976811278492) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 92369580261406) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 29139004497941) (lf 15772155968) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 1695943) (lf 1126034062429536434)) (node (node (lf 101715631349911) (lf 16913358972) (lf 101715631349911) (lf 101715631349911)) (lf 12819308695) (lf 123709622493385) (lf 3227927)) (node (lf 53330676293657) (lf 35738221944865) (lf 6510321697) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 319523) (lf 1613893) (lf 55531914428452)) (node (node (lf 7379454317793297612932) (lf 14227767331) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 745549) (lf 9298240007368015970476)) (node (node (lf 117108257235077) (lf 16107724912) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 132506252353737) (lf 8389615677)) (node (lf 1286173) (lf 4094124083) (lf 53332555767885) (lf 3244337))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 125907571875973) (lf 495452590436827174)) (node (node (lf 927837191354310790) (lf 125355600674856) (lf 927837191354310790) (lf 927837191354310790)) (lf 128655344124076) (lf 1053962173398220994) (lf 7584211025)) (node (node (lf 47830433718279) (lf 15772319828) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 51132995624981) (lf 16779165886)) (node (lf 1302559) (lf 35738221977629) (lf 123709890928845) (lf 3342661))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 11745435815) (lf 98531217785703672605851654) (lf 132506789388489)) (node (node (lf 14161191059) (lf 15772057652) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 14832738445) (lf 679987)) (node (node (lf 14429708439) (lf 126459138850916) (lf 14429708439) (lf 14429708439)) (lf 32988906012692) (lf 5839142982) (lf 3326211)) (node (lf 18144022437905) (lf 12953575611) (lf 1843415) (lf 3195229))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 22542538801160) (lf 44535120453641) (lf 1941613)) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 1695887) (lf 16443547861)) (node (lf 6789122479188201341064) (lf 104465954128022) (lf 1008925627905638600) (lf 3211553)) (node (lf 88521357631633) (lf 292768064666468384) (lf 15101304993) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 46734143692805) (lf 9003074085041039229124)) (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 745539) (lf 13503521126143666798638)) (node (node (lf 117110136348821) (lf 117661166649416) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 1728595) (lf 8389369917)) (node (lf 51129505521685) (lf 3959840795) (lf 68725987057693) (lf 3244349))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (lf 125906229502117) (lf 7822338331541218279556) (lf 131407143297191)) (node (node (lf 2951695242168969052172) (lf 131952670539816) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 7315267629) (lf 7315529805) (lf 132507192107185)) (node (node (lf 10256777031044682629126) (lf 125358687682646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11289668610479358230546) (lf 46734747664404) (lf 925793)) (node (lf 34636696838159) (lf 68723570810925) (lf 123709890863261) (lf 3342663))) (node (node (node (lf 22541666164743) (lf 116558702215196) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 127008023060679) (lf 1080992019110461608)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 5436465223) (lf 2007251)) (node (node (lf 18143619768341) (lf 138553766936676) (lf 18143619768341) (lf 18143619768341)) (lf 134702322458773) (lf 14564384919) (lf 3178765)) (node (lf 53328528793617) (lf 106115691307167) (lf 1843359) (lf 3342685))) (node (node (node (lf 110512261111943) (lf 123155906297886) (lf 110512261111943) (lf 110512261111943)) (lf 101716168335525) (lf 43985364615176) (lf 110016824881924623630434348)) (node (node (lf 83417800140907063963435012) (lf 14362894422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622121) (lf 53331750412305) (lf 8389615707)) (node (lf 7969822190145161576584) (lf 12953526453) (lf 8255152219) (lf 3162407)) (node (lf 123708011454623) (lf 106115624206496) (lf 123709890961617) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 83572547584016) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 581699) (lf 15504023779)) (node (node (lf 110512261111941) (lf 131951999451166) (lf 110512261111941) (lf 110512261111941)) (lf 97318121808009) (lf 7969930299079227113608) (lf 139104396091597)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 132505178595529) (lf 16980599003)) (node (lf 87421711769747) (lf 12416524441) (lf 1794203) (lf 3162411))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 97926681079912863791333380) (lf 9003074085041038983332)) (node (node (lf 774704907479523460) (lf 105564391079976) (lf 774704907479523460) (lf 774704907479523460)) (lf 876603) (lf 1794253) (lf 16175194319)) (node (node (lf 7822230220957683957892) (lf 131954818023496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607913) (lf 5839151123) (lf 139105000128748)) (node (lf 121506840682645) (lf 1126004372998078618) (lf 105181121517887267174711324) (lf 3244351))) (node (node (node (lf 10134560903) (lf 15771828248) (lf 10134560903) (lf 10134560903)) (lf 1026919682362613892) (lf 47834058006599) (lf 1071983720075411622)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3984766962290204639244) (lf 14832771277) (lf 1085498367919390896)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 1466515) (lf 9003002018649834406084) (lf 3187075)) (node (lf 10805829783) (lf 1564735) (lf 139103053652125) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 10469859356) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 127008023044231) (lf 909419)) (node (node (lf 46731190509587) (lf 125357211287616) (lf 46731190509587) (lf 46731190509587)) (lf 7449468943) (lf 14027448519) (lf 1859795)) (node (node (lf 17593863929864) (lf 16107044971) (lf 17593863929864) (lf 17593863929864)) (lf 1098977826827436180) (lf 119311441764505) (lf 3178773)) (node (lf 53328528777233) (lf 1564847) (lf 1695903) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 1630403) (lf 55531981545509)) (node (node (lf 6198790635083801870468) (lf 12885426211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160329) (lf 8560262142083443753096) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 1597547) (lf 99516339658901) (lf 99516339658901)) (lf 62125695639569) (lf 114912724066449) (lf 16846119099)) (node (lf 981886983952629915) (lf 106115288604825) (lf 53332555816989) (lf 3309867))) (node (node (node (lf 13221601413) (lf 92369177608216) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 112713432342661) (lf 61029808136231)) (node (node (lf 9961593105864873598982) (lf 116559507521576) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925293) (lf 1925327) (lf 131407143362735)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497320616) (lf 14430134419) (lf 139104597410012)) (node (lf 990879889489084556) (lf 68723570860085) (lf 139103053766869) (lf 3227973))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 56627600613383) (lf 56630687948871) (lf 132506789404873)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 15906480325) (lf 1007667)) (node (node (lf 14429642899) (lf 15772418144) (lf 14429642899) (lf 14429642899)) (lf 29140480991253) (lf 9003002017000365523092) (lf 3260675)) (node (lf 18144022470673) (lf 1432179320012783646) (lf 1843419) (lf 3244369))) (node (node (node (lf 79791760533807327459983364) (lf 98966650126366) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663433) (lf 1646665) (lf 1958123)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 16040714439) (lf 16980549861)) (node (node (lf 119307817394327) (lf 138554572243056) (lf 119307817394327) (lf 119307817394327)) (lf 12819259559) (lf 123709622493337) (lf 3277079)) (node (lf 53330676293649) (lf 4362575921) (lf 6510223393) (lf 3342701)))) (node (node (node (node (lf 106662426886276) (lf 13087408144) (lf 106662426886276) (lf 106662426886276)) (lf 417827) (lf 46734412161093) (lf 59380406452260)) (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 8560118005452542083208) (lf 876621) (lf 9298226494919463764140)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783057) (lf 123709085524113) (lf 68727731888189)) (node (lf 33537051025429) (lf 8254890043) (lf 68725987057749) (lf 3277107))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 125906229469349) (lf 125908377247941) (lf 56631426072614)) (node (node (lf 44533509398537) (lf 126455112319016) (lf 44533509398537) (lf 44533509398537)) (lf 1417261) (lf 1679437) (lf 7584194609)) (node (node (lf 47830836371475) (lf 131955623329876) (lf 47830836371475) (lf 47830836371475)) (lf 3959857203) (lf 51132995510293) (lf 1024113)) (node (lf 18144022454295) (lf 68723839311925) (lf 139103322218709) (lf 3211591))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 118211393167559) (lf 132506789388457)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906480269) (lf 67076786634802)) (node (node (lf 14429642887) (lf 15301697636) (lf 14429642887) (lf 14429642887)) (lf 29140413874196) (lf 5839142934) (lf 3350935)) (node (lf 35736342749209) (lf 12953575599) (lf 15101255839) (lf 3244381))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 26391030841352) (lf 43985364631620) (lf 68727060930661)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 16040452239) (lf 16040714383) (lf 16443547829)) (node (lf 7969714099905612644488) (lf 101167016493206) (lf 1008925627905638552) (lf 3244321)) (node (lf 106113677910173) (lf 869299194036617376) (lf 15101272273) (lf 3342703)))) (node (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 55528357437477) (lf 55530236715013) (lf 9003074085041039229092)) (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 368675) (lf 876635) (lf 13503516619794991923246)) (node (node (lf 117110136283269) (lf 123158724870216) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833321) (lf 5839167571) (lf 68726792364093)) (node (lf 51131384602653) (lf 8254873627) (lf 68725718556749) (lf 3277117))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 125905692565637) (lf 8412634141899923931268) (lf 1071984270166999238)) (node (node (lf 2951695242168969052168) (lf 138549740404776) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4094009381) (lf 6241755205) (lf 132507192074417)) (node (node (lf 10268893331) (lf 126458199326806) (lf 10268893331) (lf 10268893331)) (lf 1482931) (lf 50583239688212) (lf 925761)) (node (lf 144132232251097102) (lf 68723570810909) (lf 139103322218653) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 117658213859356) (lf 40133852209159) (lf 40133852209159)) (lf 11745419399) (lf 118210990497927) (lf 1049465172316979368)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 7449747535) (lf 2007219)) (node (node (lf 13745439023113) (lf 15435915366) (lf 13745439023113) (lf 13745439023113)) (lf 828761849185206420) (lf 14430036119) (lf 3244301)) (node (lf 53330676293663) (lf 12953575599) (lf 1794263) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 125354929586206) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 110514274869385) (lf 110016824868412175078228012)) (node (node (lf 83418980840616371454885892) (lf 15033172035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 26941189333009) (lf 62128917192777) (lf 8389615675)) (node (lf 7969822190145161560200) (lf 12416622761) (lf 6241869851) (lf 3211559)) (node (lf 106113677893785) (lf 869299194036617376) (lf 1013430876934635680) (lf 3309947))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 680003) (lf 1053968771944571074)) (node (node (lf 110511187435657) (lf 138549069316126) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289445) (lf 8560226109437932765320) (lf 139104396091565)) (node (node (lf 117108525670547) (lf 15436636262) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 132506252353743) (lf 16980598971)) (node (lf 102815008792731) (lf 106115288703145) (lf 14698569883) (lf 3195179))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 97926681115943859833552900) (lf 1892455)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 1925325) (lf 16175194287)) (node (node (lf 7822230220957885309060) (lf 138551887888456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030800529) (lf 14430150867) (lf 139105000128732)) (node (lf 720662262378037388) (lf 35738222026805) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 1026919682631049348) (lf 56630151028807) (lf 132506789404901)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 15906513101) (lf 1085498367650955440)) (node (node (lf 14429659287) (lf 125359358771296) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 8117540287063797563540) (lf 3195139)) (node (lf 7010483411371519295630) (lf 35738356244511) (lf 8265136760400524181660) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 131951865233436) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 7896134315035445444742) (lf 876643)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 1712335) (lf 1859763)) (node (node (lf 88520954929301) (lf 16108052592) (lf 88520954929301) (lf 88520954929301)) (lf 1098979476296204436) (lf 123709622509721) (lf 3277077)) (node (lf 35736342700049) (lf 1564831) (lf 1008926177661403294) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 1728707) (lf 59380406698052)) (node (node (lf 7379382255801213173892) (lf 1597475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 647245) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 1925315) (lf 117108525703317) (lf 117108525703317)) (lf 91882494649641645491191824) (lf 132506252353741) (lf 2072701)) (node (lf 981886983818403986) (lf 864792845361676440) (lf 68725718605909) (lf 3326251))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 125908377215173) (lf 60480052543558)) (node (node (lf 87420906365063) (lf 117659019165736) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 17044108140551) (lf 126458065109076) (lf 17044108140551) (lf 17044108140551)) (lf 8855234388183685070992) (lf 8043744303020015894674) (lf 16846282943)) (node (lf 990878240020267148) (lf 68723570860061) (lf 121510733455517) (lf 3260741))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 10846892702916925472774) (lf 56630687883271) (lf 132506789404841)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 13758931085) (lf 811091)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (lf 33538661720085) (lf 9003002018649834291348) (lf 3293443)) (node (lf 35736342749213) (lf 12953575611) (lf 15101288607) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 44535120453701) (lf 1925347)) (node (node (lf 29138736029701) (lf 138551351017536) (lf 29138736029701) (lf 29138736029701)) (lf 11745419407) (lf 13893165199) (lf 16980549845)) (node (lf 88520954912905) (lf 12819161239) (lf 119311307448473) (lf 3293463)) (node (lf 87046201075363972919820304) (lf 4362575905) (lf 53332488618016) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 109960827043856) (lf 1089541) (lf 1089541)) (lf 811043) (lf 55530505183301) (lf 130307497435301)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123400) (lf 647235) (lf 1957999)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607919) (lf 132505178546321) (lf 8389501021)) (node (lf 51129237069845) (lf 4228341811) (lf 53332555767837) (lf 3309875))) (node (node (node (lf 1543577607) (lf 109961363914776) (lf 1543577607) (lf 1543577607)) (lf 125905424130181) (lf 117111747289221) (lf 60480052314150)) (node (node (lf 2951623176328392572936) (lf 11275165736) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3288703013) (lf 5436448837) (lf 7583965233)) (node (node (lf 47830836371463) (lf 138552693194836) (lf 47830836371463) (lf 47830836371463)) (lf 3557187603) (lf 50583239802948) (lf 1024097)) (node (lf 17044242358287) (lf 35738221912093) (lf 123709890928797) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766215) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 8707854109071898083468) (lf 2056437)) (node (node (lf 7895918115861830975622) (lf 15772450916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 32988905898004) (lf 47834259308566) (lf 3178761)) (node (lf 53328528793625) (lf 12953575583) (lf 1843407) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (lf 26391030824968) (lf 40136872591368) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715618958) (lf 1712209) (lf 16443416757)) (node (lf 7969822190145161576596) (lf 104465954029718) (lf 1008925627905540248) (lf 3178789)) (node (lf 106113677910169) (lf 106115624272048) (lf 15101272225) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 55531042086981) (lf 8707908163813707907236)) (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 483373) (lf 12175328519692063703106) (lf 16175194343)) (node (node (lf 6641530511650192507012) (lf 125357748158536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766673) (lf 6107603027) (lf 563017030879117372)) (node (lf 51129237020685) (lf 4501284810151336230938) (lf 51132995575837) (lf 3309885))) (node (node (node (lf 4764917767) (lf 125354526933016) (lf 4764917767) (lf 4764917767)) (lf 125906229436549) (lf 8412670170696942895236) (lf 1071984270166999206)) (node (node (lf 7674638247921714299016) (lf 105565196386356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3020201997) (lf 7315497029) (lf 132507057660081)) (node (node (lf 118207768879251) (lf 14362173526) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 119311307530389) (lf 794689)) (node (lf 279240771163602958) (lf 68723570745373) (lf 139103053717709) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 123155772080156) (lf 22541666164741) (lf 22541666164741)) (lf 15503581351) (lf 127007083520135) (lf 1080992019110232232)) (node (node (lf 15944596496403) (lf 116561118134336) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 5436465167) (lf 2056419)) (node (node (lf 17593863946260) (lf 15772467302) (lf 17593863946260) (lf 17593863946260)) (lf 1098979476296319140) (lf 972895731106496662) (lf 3211535)) (node (lf 18143888220177) (lf 12953575583) (lf 1794207) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 126454441230366) (lf 110510650499205) (lf 110510650499205)) (lf 128104984289447) (lf 128106595147913) (lf 139104396091621)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 53331750363153) (lf 8255135803)) (node (lf 32437673631771) (lf 12416622745) (lf 549489738181656602) (lf 3227943)) (node (lf 123705863938201) (lf 106115221553312) (lf 1859683) (lf 3342715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a380c6690e01 0x11342a9496f8892 0xd7436e836692e3 0x25ce19e837286bb) (w 0x45c4bac23306b9 0x25e628e855492ef 0x25ee1e983dd0565 0x1ca2053c4cf014d)) (q (w 0xd82394c72d0dae 0x11242ac472d8712 0x133c26581ae92fb 0x187c36c862492ff) (w 0x1896373863e8c3f 0x151a4c0c6d30aa9 0x15222a3c54f0db6 0x153e37787230dc2))) (q (q (w 0x260e37787030e45 0x261608e84310a95 0x15624c3c0eb06a5 0x19fc49649898262) (w 0x221a4c5c935126e 0x26364a888ef03f6 0x263e1c583891149 0xf461e883db0565)) (q (w 0x1c9a1edc6010c5d 0x4542a449918e06 0x265628e85529327 0x265e456856d1161) (w 0x24aa4ccc6f11321 0x24624cdc91d0ade 0x266e4cd85710ada 0x267648e85691271)))) (q (q (q (w 0x26742b385711235 0x15e22e8056933b 0xf644cfc69f0e65 0x21fc44388850e06) (w 0x268e1f383769343 0xdca4d2c6cf0c25 0x195c47249a787ce 0x186a4d4c8a511ba)) (q (w 0x195c30d49ab8cfe 0xe0c1c288a4935b 0x20b41c08830935f 0x116c2af49b1935e) (w 0x26d62cb853c9367 0x238a4dbc4290a89 0x1c924dcc8dd0ae2 0x1bdc4c949bb8e06))) (q (q (w 0x1da63b481389327 0x25ea4dec3190565 0x1a144c149bf9266 0x270e21485469383) (w 0x17f24e2c32507fd 0x19fc39449c78a26 0x1d463a8876e9393 0x1dbe36e86e30e49)) (q (w 0x263c45f838d1145 0x1bc437788c6931f 0x1e343ee87c49397 0xd824e6c2a7093e) (w 0xfda4e7c1090682 0x8b41ae49d1864a 0x2756377872693a7 0x1e3a4ebc6f10e4d))))) (q (q (q (q (w 0x22fa3c7c2a70eaa 0x157a4ecc1fd021a 0x149c2a449db88ba 0x21444cc886893bb) (w 0x25ec1fb49d993b2 0x184a4f0c22d13bf 0x1a1c15949e38da2 0xaca4f2c3e307ca)) (q (w 0x1fdc3b549e78e0e 0x170c37785488ed7 0xdfc1c288a293d3 0x27b61c2884e93d7) (w 0x22da4f7c2c70565 0x1a1439449f1870a 0xdda4fac5c513e7 0xf8c15949f784a6))) (q (q (w 0x232c10588be93f3 0x24ac10588de93f7 0x24e410588e093fb 0x7fc0fe88e293ff) (w 0x280e33987289403 0x14ea502c6e906e9 0x1e341534a078da6 0x1bbc2da89908f1b)) (q (w 0x194412d82969413 0x28362de89d69417 0xcc2507c4cd0d81 0xa5c14a83e5058e) (w 0x1cf4423433186ee 0xc6411682989423 0x1a1c18e86c89427 0x7f4086817c942b)))) (q (q (q (w 0x21ce4398014942f 0x286619e86f106c1 0x286e32c8325052d 0x270a50ec1fd07fd) (w 0x10bc3104a1f8b82 0x288e36983529443 0x1d22512c0691009 0x1c3c48a278fee)) (q (w 0x188416686929453 0x289c3e04a2b8c36 0x1f02513c49f000e 0x1f414c4a2d8fee) (w 0x1d4e3aa875280fb 0x1d5629b86cf0c1d 0x1baa517c33d06c1 0x8841384a318686))) (q (q (w 0x28d61a182b29467 0x28de2cb80f70a71 0x237251cc3cf07f1 0x12ca51dc8e50832) (w 0x1b1c36184e50d12 0xb243604a3d881a 0x1b0434a8a3f8d8e 0x290e38582b29483)) (q (w 0x14da522c13102c5 0x3b44284a478832 0x1d2c3a480069493 0xbb417383f68e93) (w 0x218420c88588e97 0xd5436985389497 0xbb417383fa949b 0x1b1c2638694949f)))))) (q (q (q (q (q (w 0x1940b14a518d86 0x2956035847694a7 0x295e46284191199 0x296612f8a3506e5) (w 0xd7a52dc033087d 0xe8c3754a5d867a 0x95612a82b28747 0x2972514ca29054d)) (q (w 0x13f423a4a5f8476 0x1e263c482a689fb 0x28ca3e0c7c1093d 0x3cc1aa4a618616) (w 0x29260798a4894c7 0x214a532c68d0c39 0x14da533c1eb03c6 0x1d0c0034a698b26))) (q (q (w 0x165c29c47438e8a 0x29ae1ec87328e8b 0x290a536c1290ab1 0x8545314a438ce2) (w 0x75c5224a6f8422 0x29ce1a183a494e3 0x188253ac7030e65 0x3bc0b24a778872)) (q (w 0x29ee110827294f3 0x29ea53ec4390a8d 0xd143754a7b80d6 0x9644524a7f8a56) (w 0x2c617780b09503 0x14ba541c08b02f9 0x104c2a34a8581ae 0xd543688610950f)))) (q (q (q (w 0x1b1c26386c29513 0xbbe17780b29517 0x1baa546c06b04e9 0x12c4337890f150a) (w 0x33c0904a858ce2 0xfe4346897a8243 0x25ea547c7030e4a 0x2a461fc83ff063e)) (q (w 0x1c9437182c706bd 0x168429c4a938592 0x5fc0c089cc952b 0x2c0048156952f) (w 0x2a6e35582b29533 0x28c0d7c191035d 0x14b42af40a38556 0xb1c1ae4a9d829a))) (q (q (w 0x19440b4a9f87fe 0x4c443b4aa180d6 0x2a9651d853a9547 0x1eaa553c9a710dd) (w 0x4c455347ab8ff6 0x90c1af4aa78252 0xdd2554c2ab067e 0x18d2555c05300aa)) (q (w 0x181431f4aad8d9e 0x2ac61768264955f 0x2ac2559c2490c61 0x157c1ba83731556) (w 0x9c1b14aab828e 0xaca558c11102fa 0xffc19083171472 0x2ade28485fc956b))))) (q (q (q (q (w 0xc841e84ab98b72 0x99255dc3f907fe 0xdc41b982e70286 0x1ccc31c8370957b) (w 0x4a41ba4abf87b2 0x5da561c2491583 0xff2562c17b004a 0x1b8c1b04ac785ce)) (q (w 0x14ec2c480dd0e4e 0xf3c1594ac98a6e 0x2b360c383a49597 0xd72567c3d906e1) (w 0x211a568c025004e 0x19fc3924ad38e6a 0x2b5e392896a95ab 0x2b664a184491249))) (q (q (w 0x27ba56dc4490aad 0xcfc1ff89ef85d2 0x19021b3c36106ce 0x4542a54add8092) (w 0x191436f873295bf 0x1bdc2938ade95c3 0x1d4e3a9800695c7 0xdc2572c06908f5)) (q (w 0x29aa563c3d5158e 0x112431b4a6b8dae 0x2b9e05780c28c6f 0xd8a4fcc3e513f1) (w 0x1cca574c6f5047e 0xbc41b84aeb8d2e 0x2bb638183e50e66 0xcf44b982ed06e9)))) (q (q (q (w 0x23b2577c2b305db 0x18043184af18e6a 0xc2c184882295e7 0x2bde173837695eb) (w 0x18d257cc9f912e5 0x2bf62248afb8c02 0x17ee39185fb0d89 0x25ca57fc2cd0e51)) (q (w 0x290c3994b0187b2 0x144c326848a9607 0x2c1e28e8a94960b 0x2352584c5b50a91) (w 0x3dc54a4b0b8e6a 0x2c3e3718732961b 0xff2588c6050c79 0x152a57bc3d515ee))) (q (q (w 0x241c2594b138052 0x127c51687ac962b 0x1cf44b64a2d884a 0x5044d34b178e72) (w 0x19ac3924b19867a 0xfe41b083670dc6 0x249c20c895a86cf 0xac16582429637)) (q (w 0x29e01680a6963b 0x2c2177c04d05dd 0x103423540b1809a 0x1abe33686ae88d7) (w 0x181a234c40d08d1 0x103423346078822 0x14be207852e88cf 0x10ea220c40b0881))))))) (q (q (q (q (q (q (w 0x102c21e443b8816 0x10fe205843e887b 0x1a4a348c66b0d21 0x19ac34a46938cd6) (w 0x296e2058a5a8d2b 0x2c62580c37b1601 0x15945714b1986fe 0x1cb6086872c95c7)) (q (w 0x19ea33ec6630cf9 0x84c127467b8cc6 0x9461098250849f 0x109a19dc2150675) (w 0x100c21244278806 0x11462028450884b 0x8a2229c40508a5 0x199434d42298422))) (q (q (w 0x108e20184228d37 0x180a34ec6650d39 0x84411546038cce 0x285e1c48a168457) (w 0x284a505c07b1415 0x1bcc5104a13870e 0x29963768a649443 0x2b7a53bc6f314ed)) (q (w 0xab451e4adf8dee 0x28e25280a2947b 0x2b22547c6ed151d 0x1d3c0034ac98de2) (w 0x1d1e3a380068e9f 0xa9a003c74d000d 0x1e1c153474d8f0a 0xa9e3c582a68f0b)))) (q (q (q (w 0xcea3c3c7950675 0x1ef424f433b8f2e 0x1e563df849e8f17 0x127a3cbc7c3093d) (w 0x1f1c24f47bd8f8a 0x1efe3f18602893f 0x180a3e1c7e10c05 0x1ffc38046038fbe)) (q (w 0x1c063fe87008f8b 0x1d323bdc7f90ef5 0x1fe43c5474d8ff2 0x180e3fc86028f17) (w 0x1f9a3e3c7fb0fa5 0x1fec3a347d38ff6 0x1e163fd87848e8f 0x1dfa3cac7fb0f29))) (q (q (w 0x1fdc3d6477f8fee 0x1ede3fb87b68f5b 0x1eba3efc7f30fe1 0x1fcc3dc47af8fe6) (w 0x1e3f980068f73 0x1e5a153c7f3054d 0x1f743d847978fe6 0x1f663ee87d88f63)) (q (w 0x1ef23a7c7dd0e9d 0x1e9c3b147bd8fba 0x1e0e3d387828ec7 0x523d0c7a70f41) (w 0x12a400a47a7921e 0x103e20780148953 0x52205c40b0029 0x243400a47dd911e))))) (q (q (q (q (w 0x100620080148fc3 0x52206c40d0029 0x128c00a44118822 0x12be25780148947) (w 0x523f1c8a90029 0x23cc00a47e79206 0x1fce47b80148fe3 0x523fbc8db0029)) (q (w 0x244c00a47f9922e 0x1ff647d80148ff7 0x523ffc9070029 0x23fc00a4835906a) (w 0x22a64618014911f 0x5240ac8150029 0x4c259401590ae 0x3600684b28027))) (q (q (w 0x1efa008c0110965 0x85c3e144b3842e 0x180e10b86028f7f 0xdda3e1c6f11525) (w 0x2c051485794b2 0x230e1c389e08147 0x103a46dc2211511 0x1fda479c011001a)) (q (w 0x185247bc143027a 0x278c1a848fb8442 0x175c47948ff8442 0x14ac294866b0d0a) (w 0x1bbc2da85490a9e 0xecc1da88688a9f 0xcdc19a8a2891e7 0x240e1ab8353043e)))) (q (q (q (w 0x144c329842f0919 0x50c09e840a920f 0x243e12c8640921b 0x244e2e685d70021) (w 0x282c14a82c7048d 0xdca123c25b0ca2 0x3dc29d491793f2 0x144c32c848a93c3)) (q (w 0x231422488ce93c7 0x193c34f86c29417 0x1494225874894b3 0xd8a544c5550ab2) (w 0x1bc419e8a938466 0xdc41f189ee963f 0x193c3128297052a 0x1892590c2590d3e))) (q (q (w 0x22a2312c69f0c9e 0x18fa591c143027a 0xbc1af4b2584b2 0x2aa6554833f164f) (w 0xfe43e182e90566 0x6c2174c36707fe 0x1f0e1ae8367963a 0x2ca6290851f144d)) (q (w 0x1a42595c0ed02c9 0xd4a596c4d1059a 0xb244f34b2f940e 0x28a24f3c7290e4e) (w 0xba2514c24b049a 0xb3412142e98de2 0x1b8c1af8361005e 0xd82598c7290e4e)))))) (q (q (q (q (q (w 0xaca554c33f1552 0x9c218fc31f062a 0x36a599c2130422 0x6141a0852d0296) (w 0x1c3b6414b820a 0xf5c1b941858276 0x2cd619e837b02a6 0x57a59bc58b0a6d)) (q (w 0x280a561c2711586 0x19cc4dd4b398b12 0x2cf61bd8a5c9677 0x1d9a59fc7070e4d) (w 0x4242054767800e 0x88c2114b4188ba 0x2b0a5a1c60f0c22 0x29741b0821901ba))) (q (q (w 0x214a561c33d06f6 0x1fda0f9c81103e6 0x11642424b45823a 0x2d262688726968f) (w 0x1d3a5a5c5bf136d 0x4c3fb4b4d81be 0x11ea5a7c00d0022 0x3125a8c06b0832)) (q (w 0x2b9a04dc09b00fe 0x162429c4ae780ea 0x2d561ef83fa96a7 0xdca5abc37b07e9) (w 0xf5c5ab4b5986f6 0x16c097816296b7 0x85c308889896bb 0x1ac0b14b5f8422)))) (q (q (q (w 0x8040fa880896c3 0x6b60c881ac96c7 0x110c22d83db12c5 0x133c016843c96cb) (w 0x1bdc08d81b10a9a 0x133e2b18548805b 0x214c46e8b678236 0x26125b4c5270dee)) (q (w 0x16042e549858dee 0x101c201853696d7 0x26c57387f896db 0x26ea04dc14b0a2e) (w 0x2dbe4bd8ae78d0e 0x20925b8c33d06c9 0x7a443488870136 0x26e0e481e303ae))) (q (q (w 0x2d525b9cb35110d 0x1f4c3c84b7583ea 0x12ec3e9c30f0cf6 0x1f9433d4b778576) (w 0x17c1394b798f16 0x2de63318b7896f7 0xf4634383d107f5 0x2d0a5bec01f0c29)) (q (w 0x1f2c3d587950812 0xaec33d47cb8a02 0x108c3a987b29687 0xd825bfc403003e) (w 0x5925c0c33d06f6 0x100c52a4b83803e 0x199c3084b85880a 0x2d5e1ec8b56970f))))) (q (q (q (q (w 0x2e2628f8a470a01 0x2e2e33b841f0ea9 0x1d220fcc1f916a9 0x9cc095812f0446) (w 0x1f24280806b02c6 0x1b123e4c78b0f82 0x183c48286730d3e 0x100c20489110c66)) (q (w 0x1d9c07e4633880a 0x1d9e2f1886e81fb 0x2bca5c6c03f0c69 0xd925c7c2db05aa) (w 0x3c40b24b918de2 0x18043084b9380be 0x14f420f8b28972b 0xd725cbcb6d0a72))) (q (q (w 0x17c5c14b9986f6 0x58c06387529707 0x2e6e137822302ca 0x2e325cec6f11701) (w 0x7245ab403d807a 0x2e7e2f189a0971b 0x59401e80c70309 0x100c5c1826f02c6)) (q (w 0x2ddc5af860f0c22 0x2e7c3008b8f0bde 0x61617c8767171a 0x1ee434d84510c5d) (w 0x13ec09d876d0fbe 0x17bc01e80c709fe 0x2e7c300816302ca 0x2e340c2806505fa)))) (q (q (q (w 0x184209dc2f90ece 0x9bc36784b71686 0x6160b285390a7a 0x108a3dcc5e3110d) (w 0x12ec5a147df896e 0x1ecc3ef86151707 0x1f7e3a487530fd2 0x2e361508b7716bd)) (q (w 0x19345cfc69f0d8d 0x1cdc39f813a9743 0x4ac3a487e88277 0x2e4c5ae815f030a) (w 0x60c0df418596da 0x126426f83cb1747 0x10641878501053e 0x2e965bb8755096e))) (q (q (w 0x60c24c84931711 0xa8c16b82d9037e 0x1dc43c987cd174a 0x38c07687490f4a) (w 0x2db45c98b5d030a 0x1f7c2048610830b 0x4ac035805f04de 0x1f365ae815f02ca)) (q (w 0x9445c4c06b04e5 0xc3c15b8b950fbe 0x1d243a387930efa 0x88c5be47df96ee) (w 0x12dc2bf87c896fb 0x184430a86cb0cce 0x6f4137826d09be 0x32c064812b02c6)))))))) (q (q (q (q (q (q (q (w 0x1f345be8b5d0fbe 0x2e143e540c996ee 0x125c48484910936 0x2dea064cb770192) (w 0x1f943f687431736 0x2e645c888ee8197 0x9cc10c81bd867a 0x2e0c3e680dd02ba)) (q (w 0x18cc0e0812b0196 0xb5c16d82d505b2 0x13dc5c681850192 0x75c17c8b5d0bde) (w 0xdec3788a5c8193 0x6163c8830e8197 0x23b447589e51375 0xdd41bd835911de))) (q (q (w 0x9ca136c33d06f2 0x86413683598492 0x59409480dd037a 0x32403281d702c6) (w 0x6f61ec83f68193 0x1cfc39b80c90275 0x130c30a40c98e76 0x37c2d2413b897a)) (q (w 0x1e5c3a487d701c6 0x274159426d8f82 0x125e15d87d28923 0x1ca224dc527099d) (w 0x1b8c39343d187a2 0x183a267c6f106ca 0x1e3c3f644df9406 0x25a2319c6631686)))) (q (q (q (w 0x14d45bf478f9332 0x1f262f580c88f23 0x23ba3e5cb6911bd 0x1f4e58087cd9332) (w 0x70616b82d90381 0x58a3efc4c30c1d 0x16243e989098252 0x1bdc49b49e584de)) (q (w 0x1f2c5ce8b8116bb 0x16242c5858d16d3 0x164c2cc8b688b1b 0x16c06e858d04da) (w 0x58c0af806b00be 0x2e745b9426d8b12 0x1f542d2458d8ece 0x1e4421180df0f5a))) (q (q (w 0x125c30a40df8a6a 0x1bdc24d41c18382 0x70224bc927126e 0x123c24c858d01be) (w 0x17c02d806501ba 0x58c0af826d00d6 0x1f4a06fc5890f1e 0x27942c480df0252)) (q (w 0x37e39d80c90f92 0x24520e0c9991141 0x16240e080df1332 0x180401e40c98192) (w 0x37e293854c807b 0x11e2064c73f0191 0x198c5c3426d80d6 0x1bdc2938b668b1b))))) (q (q (q (q (w 0x169619e8b588b33 0x102a3d6c4f908f1 0x166442547c98066 0x1b522ccc87510ee) (w 0x1cdc06447d58c02 0x4c00887e68193 0x13c42ee89e5801a 0x1a14343897b14ea)) (q (w 0x1cdc4ad86f11376 0x1cfc4728b5992ae 0x32639d80c912b2 0x2d9e111805f04ed) (w 0x2d9428b864d090d 0x25b4493882512c6 0x2d763788b5c96cb 0x15242a28b410abd))) (q (q (w 0x23742938563130a 0x10c406f4b4191be 0x2e743fb88df11ba 0x2d7424b8155029a) (w 0x2d165a288de96d3 0x57a5b9c11d0ff1 0x2d145b44b7781ba 0x2d745a08155029a)) (q (w 0x1f3448485a49683 0x1f4c1b58a5c9213 0x1ac2c482770432 0x16245a0806b1212) (w 0x2b0a1b5c73716ba 0x32439b836b16ba 0x264424b436b8e7e 0x1f4e4c88926892f)))) (q (q (q (w 0x1f32484c991126d 0x1242561c5950b12 0x314248c3d5079e 0x80428b832907ea) (w 0x25ac4348927104a 0x2bfc1214b4192da 0x2d045ce80cb005e 0x164035806506f6)) (q (w 0x86413b4aff84ce 0x2d060b280dd1732 0x1cec561858915fe 0x165c2ca873f0192) (w 0xc5c159436b86d6 0x166659a85989587 0x279a1b3c36716e1 0x145c02b80c305ce))) (q (q (w 0x1fdc057815100ea 0x52c3788367022e 0x21bc40888ef11ba 0x72453388ed11d6) (w 0x15e0f481d703d6 0x205c43a832907a1 0x1d649389251246 0x25b441283290135)) (q (w 0x17ac1b5409b83d2 0x54639f88de8297 0x2d3a04bc0970345 0x270446f436791d6) (w 0x23bc2f085dd06ce 0x1cec39f88ed0e6e 0xf4639b8b5c86d7 0x158c4c889db0ff1)))))) (q (q (q (q (q (w 0x57c09485270fa6 0x125c084811d01ba 0x1cdc48444978e6e 0x3745c04497892e) (w 0x125c03587d382ca 0x1d521b5c3d106d6 0x23ba1e8c4b70976 0x125e39f87371322)) (q (w 0x12ee39f873711dd 0x2d9224bc4970de2 0x136c209862f1322 0x2e5c29e86cf09ba) (w 0x2bfc2f780ed0a72 0x1645c9878f0382 0x7063e9806500b6 0x804062849107f5))) (q (q (w 0x2c02248c96b10d2 0xca4248478f8252 0x19407688250a2e 0x1e3c0b1815f00b2) (w 0x704378892712da 0xdac0a5873b0e6e 0x8645cc41c1892e 0x7040358b4086d7)) (q (w 0x1f2a0e0c0c9092e 0x149c01644918b32 0x2d744c8893710d2 0x724248846d0e6e) (w 0x7040eb81eb03c6 0x99c39b8056805b 0x13e40208a2680af 0x11dc28f852107a2)))) (q (q (q (w 0x1ac13a853716a2 0x9dc11183d18832 0x2234474805700d6 0x26a02bc1eb11b2) (w 0x72439b80751332 0x15e02b81e903ae 0x1d545b6866307a1 0x9dc10882230832)) (q (w 0x704016805700d6 0xb60a580c90e76 0x15e33186670c1d 0x16fc2d685e106cd) (w 0x1d639f84bb11be 0xbc12182c70379 0x2d741bd8b3d1702 0x152c26585ca8137))) (q (q (w 0x99c04d80748193 0x1e3c0b140758e6e 0x1d603a802c8137 0x26ea0a5c6f115cd) (w 0x17841b381c189a2 0x1cfc25d86f10b02 0x16042e443d1805a 0x25ac4128ab50402)) (q (w 0x26ea248c37b12da 0x2e740178243059a 0x19424886f10196 0x21ca04dc2670136) (w 0x134400680110026 0x16042f085e30cd6 0x12463dc86f11376 0x14c41e887370135))))) (q (q (q (q (w 0xb439d85e900ea 0x26e55482b280eb 0x75c01687370921 0x9241bc402d80ea) (w 0xf46009840c80eb 0x2d64016873f11c9 0xb639d802d12b2 0x124617d83030f19)) (q (w 0x125e351825f0c7d 0x1666016873f11c1 0x4c00680110ff9 0x1a9439945c99282) (w 0x25ec26885810b92 0x2664381814b1376 0x250c39b89450de2 0xf541fb46a39282))) (q (q (w 0x1a8c2cc43d586f6 0x273a016c02d0e76 0x5542af45998dee 0x10a424246a388ba) (w 0x1f2e28f85368f1f 0xae430886cb0e3d 0x2c0a3e9c2bb056e 0x2426190831712f6)) (q (w 0x184a4e0c41d08ed 0x46c5c049cf8c02 0x1a7c54549db8dee 0x1a7c4848a678c9a) (w 0x2bfe26d85ee95cf 0x15242a584cb0879 0x1c9259ac00b0212 0x1a1c3924b418e0e)))) (q (q (q (w 0x1f225a7c2b3168b 0x147c59b4b518022 0x2b0e1908ac28a3f 0xf4259bc14b12f5) (w 0x1fea1e8c45508ba 0x2d664b380130022 0x120a303c66f0c0d 0x152a5b2c48b0052)) (q (w 0x2c9c1b04b698212 0x10b42868484964f 0x1a94520407f80fe 0x2dee35387328a1b) (w 0x2e0e34285bf1305 0x183a5c3c34106c9 0x23d25c6c4170cee 0x136c3174b9196da))) (q (q (w 0x1fbc34d44dd89ba 0x100c23a88f09733 0xb041144b9b880a 0x13ac2ae84668453) (w 0x1db409c4ba580a6 0x12c059476d800e 0x13ac23544f389e6 0x20c088817c974f)) (q (w 0x2a7e54f897a9753 0x1c8a5d5c7391179 0xf641fc4bad8cfe 0x2ec634f8908975f) (w 0x2ece224841908ed 0x157c2e8804908d1 0x2b760238adc976b 0x1f8a5dbc6810d91))))))) (q (q (q (q (q (q (w 0x1aec4dd4bb9801a 0x99235dca7507ee 0x18ee02a82f10c76 0x157a5ddc4450f81) (w 0x2ef60a38a05940a 0x11a25dfc079081d 0x445dc4bc189d6 0x1140be4bb98026)) (q (w 0x1ea42124bc382ee 0x1bdc1b04bc58e86 0x2ab6556896e978f 0x1f8a5e4c5270abd) (w 0x13c43574105820a 0x55c02280be9797 0x7142ad820f09e6 0x2f3659b86ba89e7))) (q (q (w 0x97c3558b0f159d 0x2f460288264979f 0x1d4a5e9c5c31321 0x127c544812d0266) (w 0xb241fb4bd58f82 0x2f6639a88bc97af 0x2f6e2b5842f0a89 0x1ca438382cd15dd)) (q (w 0x992577ca5d0e4e 0x16d43944bdd85ce 0x2f8628986c897bf 0x2f22548c20d1521) (w 0x106429e4be382aa 0x41608b810497cb 0xf561fb83d51595 0xffc1fc83a113dd)))) (q (q (q (w 0x2f9e30286ea9597 0x2fa62a280310a91 0x1f22595c1e31655 0x2fae1ae83610682) (w 0x264a5f6c0eb02bd 0x10c42a34bef8ada 0x101427e4bf18232 0x115c31e44fd8806)) (q (w 0x23625f9c6a908af 0x1cfc47e4bf58e7e 0x2fe605081b097ef 0x2fee20384050aa5) (w 0x175c0094bfd91f2 0x2ffe2de85b90316 0x1002600c5d311f1 0xd72601c013001a))) (q (q (w 0x3dc1a94c059596 0x302611089ce980f 0x155a605c7371229 0x101c2028c0d8252) (w 0x100c2028476981f 0x100c11086129823 0xb341204c138812 0x305e1928a1c982b)) (q (w 0x23f442a85971721 0x2e4647a820b03fa 0x23e2354c6a90c89 0x1bb43934c198aae) (w 0x307620289949837 0x241260fc42f0a95 0x1bbc5e94c2195f6 0x308e079853a97a7))))) (q (q (q (q (w 0x23f2612c6ed1375 0x1a346124c278ba6 0x30ae3818a0c9853 0x5d2616c6ef1611) (w 0x8e08581b10046 0x155a617c20b02ed 0x152a618c407080a 0x1522619c5490996)) (q (w 0x16cc2a340c98192 0x30de028855e986b 0x308e20184071845 0x307a61cc3b306a5) (w 0x1bbc5a54c1f8de6 0x2f325a5c5270ac6 0x14142464bcd8de2 0x2eb63768bac9877))) (q (q (w 0x2e6a61ec6e10e4d 0x101c29d4c3f89ee 0xc943644c418806 0x159c60e88f89887) (w 0x2362622c56d11ea 0x592623c20b0e72 0x144c61f4c4980ca 0x4542178546987f)) (q (w 0xd0429680da9897 0x1522626c13f0202 0x446014c4f8a56 0x2d0633f8b409807) (w 0x5d2601c90b1805 0x14ac60f4c5181ba 0x23d406e8c4098a7 0x2b563768ad49883)))) (q (q (q (w 0x100262ac6e10e45 0xed41a84c578206 0x316e29689b298b3 0x315a62ec10d02ed) (w 0x1c0c56a4c578226 0x318604f80c498bf 0x120a631c5050d8d 0x11542828653085e)) (q (w 0x319e133865c98cb 0x31a603c84e70909 0x31ae03b80810801 0x1b12636cc3316d5) (w 0x4340d54c6f89ce 0x15bc6254c7183fa 0x1024201860e9897 0x4542b289dc98e7))) (q (q (w 0x31d6124827493bb 0x186a63bc38317e9 0x1bb435d4c798dca 0x244448a838307b2) (w 0x1cfc39d873711b2 0x2ed263ecc2718f7 0xd14296837504b2 0x186a5dac14718d6)) (q (w 0x1b6c3728621182a 0x31ae63e8bfc982b 0x23f263ec5130919 0x96414a4c7f98f6) (w 0x320e1058bae9903 0x2af2642c73d11b2 0x2ec456183250686 0x321e48583d907fa)))))) (q (q (q (q (q (w 0x5ea629c10318a5 0x322e0a18c8980f2 0x321639d8c8511f9 0x51c60c4c8d9222) (w 0x306620384050252 0x323e48589f910ad 0x3232648c3831569 0x321e1058383190e)) (q (w 0x1c0c33f85f10e45 0x1ce448889150dda 0x23f464388d90e7a 0xb8434d4c9398f6) (w 0x92412c8c20992b 0x325e1ec83769843 0x3740bb8b9117e9 0x51c20184070a76))) (q (q (w 0x23625fac8f518ee 0x244264cc73f07b2 0x1cec48a88d90d76 0xdcc36e87370e7e) (w 0x23e463b81471932 0x321c46c4c7797f6 0x326e60988a69933 0x327663589010116)) (q (w 0x31dc47e87391931 0x309e63b8c269933 0x16464e847711e1 0x326a64ec403080a) (w 0x24040bd8c9b870a 0x151264ecc9d18d6 0x23d264fc5b50dde 0x7fc42a8c9f13c2)))) (q (q (q (w 0x23f42018407193a 0x327664c891518ee 0x278442a85bd09bd 0x137e2048403080e) (w 0x14a42eb86851805 0x137c47a85b51306 0x236439e8911193a 0x23f46358901190e)) (q (w 0x303c64c891518ee 0x23f46228c2711f2 0x2ffc1d244df98ee 0x2d3c4fc89990b9a) (w 0x1c0c58c8aed0296 0x321448a89110de2 0x31dc47e890b1932 0x137c460837f067a))) (q (q (w 0x2ffe12c837489bf 0x300e08a86f706c5 0x309e014803102f1 0x11f41048bb50121) (w 0x100454e817902ee 0x24626f8147184e 0x2ed602380491779 0x2fda5dec4051841)) (q (w 0x13344894bf78ada 0x16d42a7872318ae 0x1cf447e89110e06 0x1bbc26f890b0e7e) (w 0x153e64c891517ee 0xacc5ebcbd71375 0xdcc1bb834305e2 0x23641c183d914ea))))) (q (q (q (q (w 0x2454377890b0a9e 0x303c47c454f9932 0x153e60c854e97ef 0x236439c89bb1229) (w 0x185c63d88fd190e 0x323a30bc4df0c32 0x236439c891514ca 0x243430cc605190e)) (q (w 0x185e63f861709be 0x137c30b80330c31 0xd8a30bcc1918fe 0x5da30cc33d0dea) (w 0xc241f94c0f9926 0x82442a88130342 0x236463f81c903fe 0x303c1bb8b91078a))) (q (q (w 0x14dc31a80dd0492 0x101c2028c190a76 0x153c47a84090806 0x8d408083628343) (w 0x22c0bd4b918dea 0x3102610c5711833 0x278442a4c418a9e 0x23046208c0f03fe)) (q (w 0x243420083451722 0x23d426f8403080e 0x24140d088a70a9e 0x2e4663d88fd0c2e) (w 0xcc14a82490c69 0x137c20484050052 0x185c48281a1114e 0xa5411889f8981f)))) (q (q (q (w 0x2e4412b807706ee 0x6844538c0f121a 0x137c4858617120a 0x185c32a8c8c8c2f) (w 0x24143238c8c9217 0x185c48588a70342 0x153c2b48bf48343 0x3074600461797fa)) (q (w 0x153c30b88fd11ea 0x309c0488bf68c2f 0x185c21f80310012 0x24626f854f0342) (w 0x101c2028c0d02e5 0x185c21f80310052 0x311c26f854f0342 0xcf41b186f1122a))) (q (q (w 0x185c21f803114b6 0x23e426f854f0342 0x5ca485c0910ace 0x2784094885503fe) (w 0x23e448588c11862 0x100c20380910ace 0x10fc018802911ea 0x137c2a781a10c2e)) (q (w 0x244419388128123 0x2e6c27e828f09fe 0x304c45388f1177a 0x10fc014890114b6) (w 0x137c2a781a10c2e 0x302a147c09111fa 0x230419e83630de2 0xc404888fd051e))))))))) (q (q (q (q (q (q (q (q (w 0x68430b843f14b6 0x2302048c54f09be 0x246048837f1936 0x24020d0c2cb0481) (w 0xde2048c09118d6 0xdf41b0428f87ce 0xdf411a8618887f 0x1944042829489bf)) (q (w 0x2d94266844089fb 0x141c286454f8906 0x4c3f9450d8942 0x185e4998011001a) (w 0x6a62dd809f0351 0x186611a833f06bd 0x11aa409c3111379 0x120c24684ed0092))) (q (q (w 0x240634f864290ab 0x18bc31a82e1049d 0x2436302890e9217 0x7760f681dd1011) (w 0x7b607380f90ea5 0x3400880131069 0x142400849bd908a 0x27e453a49e18a06)) (q (w 0x219c2e1893494b7 0x2d625b2c0eb01e6 0x2fb25acc967001a 0x4441b04b918396) (w 0x5dc04385729737 0x843b64bbd82e6 0x14d41a98357066e 0x2436325890c8edb)))) (q (q (q (w 0x2eba4dbc5b3136d 0x136c2294bf58706 0x84410a8c5897ef 0x30063de870097fb) (w 0x302e1b080cf0fb9 0x18d2538c06b14e1 0x303610b82130892 0x2e22607c1470abd)) (q (w 0x1f72609c2110426 0x2cd42a58be3023a 0x4745494b358dee 0x1ce4446411d8dee) (w 0x2f8a60ecb0117c7 0x1cdc44b4be386f6 0x95c3ee4c278ad6 0x311620c86129883))) (q (q (w 0x227a623c2170422 0x2c9c6054c578e6a 0x1d2c55f82649817 0x14460586d7159e) (w 0x2c0419e8be3159e 0xfda55fc739111a 0xf645678abf04fe 0xcf45f18739111a)) (q (w 0x8b414383d4957f 0x2afc450889d0196 0x1cfc446428786fa 0x26a5f1c28707ab) (w 0x2274576814b15aa 0x26e38186f1067a 0x302e04d873b113d 0x2f8e5f18abf1142))))) (q (q (q (q (w 0xf565f1837b07a9 0x20aa5f1c30d1665 0x227c0328ab50416 0x8441098be304e6) (w 0x222444e8a911016 0xf5444b837b050e 0x2afc04d88a0850f 0x1cf444f409b84ce)) (q (w 0xa1c446809b17c7 0x52c34b8a5a8137 0x227c326889b0c62 0x2ccc609830b1122) (w 0x84c04d837f1056 0x2afc4508217113a 0x2cd204dc287111a 0x225422185270ac2))) (q (q (w 0x2bf431a84131126 0x224444d8613188e 0x195432c864f1132 0x225c10b82110426) (w 0xa1c4468be307aa 0x1f7204dc09b1112 0x25d2143c143027a 0xf561be82870222)) (q (w 0x2be24bac37d06b9 0xf5444e8975045a 0x4443ee497586fa 0x95c4ba8abf8202) (w 0xdf419e83d506ea 0xacc30383a287ab 0x22741ad822d046a 0x1bc460e88a086b7)))) (q (q (q (w 0x34c1ad835f0747 0xdd412c897305da 0x2c9a176c37d067a 0x95c17687dd0746) (w 0xbb61be833d06ea 0xd6e11980250529 0x11414a822d13f1 0x22741b7835b0fba)) (q (w 0xd6e067837d0136 0x57a1b7c7391141 0x315c45043a383c2 0xe8c44680cb064a) (w 0x45c012884d0532 0xdc402887dd0466 0xbb409480cf06b6 0x20ac1be809b067a))) (q (q (w 0x55a04dc0dd07aa 0xdba176c25701aa 0xdf419e83610de2 0x354620435b8136) (w 0xf3c1d2897306e2 0x1b5c119822d0566 0xcf444e836106ba 0xd6c446809b06fa)) (q (w 0x26c1298ace8137 0xcf41be835b111a 0xd6e12f8aae8137 0x30a1b7c20b1569) (w 0x5da1d1c5190412 0xdbc44f43d58be6 0x1cdc39a888d112e 0x2d4a1b7c89d0e72)))))) (q (q (q (q (q (w 0xa1c4498aef0a3a 0xd8459380dd022a 0xdfc1b788a10de2 0x302a143c33d113a) (w 0x48457c49758136 0x26441668a0d0b6a 0xd8444e89bb0e06 0xcf43788b2706be)) (q (w 0x9ca090c975112e 0x2ad4106880b00ca 0x1cd44468897113e 0x48445087390e6e) (w 0x20ac108889d0426 0x26e04d8889050e 0x244c009800d0fb9 0x26642dc85a90bae))) (q (q (w 0x1cfc39c88971142 0x174c44b4287913a 0x2254506c7371017 0xa1c446837b0136) (w 0x159c5da817a955f 0x225c0a3820b157e 0x22844ba8121173a 0xdec04d8895155e)) (q (w 0x26ea04dc287111a 0x4c3ee41218d0a 0x2992143c00d0022 0x7dc1fc49758476) (w 0x149c2b18c1e94cb 0x2afe34f8a74955f 0x2942577c4cd0875 0x19d45af4a518d3e)))) (q (q (q (w 0x1bd430c46759132 0x77c0b24619870e 0x184433b8422966b 0x85c10880050c26) (w 0x18fc2768466800b 0x50c03b81728cef 0x22341c1836e96a7 0xdbe04d888b17fa)) (q (w 0x2f8e04d8bfd1115 0x22645fecc27183d 0x146c44987ab000a 0xd5406e82170daa) (w 0x222c4488211042a 0x146c5fe40058136 0x17042d782868f57 0x1c645af4bfd913a))) (q (q (w 0x37410b86d50f56 0x84410a835506a2 0x224c448809b1116 0x1bcc217854c9817) (w 0x6ac5658294983b 0x15dc23b820500b2 0x15342a484430826 0x96423686f3121a)) (q (w 0x2b7433b890e88ef 0xc942a682970db2 0x19d4309889f0826 0x84444e84771132) (w 0x11de12c846d042e 0x193c3258675113d 0x152c36c863e8cef 0x184c44f84130d42))))) (q (q (q (q (w 0x85c10888990cea 0x2434276863e9133 0x2ff42bb88990c0a 0x96433b84770b6e) (w 0x304c60688891136 0x146c2a88c0b08da 0x2f8c44682170daa 0xd54075884d01ba)) (q (w 0x20ac10882151126 0x11de04d888b06de 0x1eac33a80050309 0x304c44882a1053a) (w 0x37413980651666 0x26c44586d506aa 0x84c4498215042e 0x11dc1c088890422))) (q (q (w 0xdbc4158be3111a 0x16dc10285fc800b 0x318a0c2c5130ad6 0x1c4c1a842138d4a) (w 0x26c4458211042a 0xd0c1b84005800a 0xdbc537882a853b 0x1604d888b000a)) (q (w 0xa8604d8a6f1115 0x223442683831439 0xd5417c83ed01ee 0x8541088b3306a2) (w 0xa84415809b1116 0x7f451c881286df 0x2d7a23bc89d143a 0x225c56a85bd1406)))) (q (q (q (w 0x223439e873f113e 0x3dc426838508ee 0x2284108821506aa 0x11de04d888b000a) (w 0x222233ac571138d 0x1b5437c836f08ee 0x20ac28e8217042a 0xb3c34842178542)) (q (w 0x15c454142a189aa 0x1c9c2e1884c86df 0x19de370854c88ef 0x2992389c0dd150d) (w 0x22c0ba47ab871a 0x16d461e8b089113 0x1aea448c6ef0ada 0x1cec1c1889f07b2))) (q (q (w 0x224c377873f111a 0x20ac00288a1042e 0x226e27385fc9133 0x133444680110416) (w 0x1f744268c9f0766 0x43c08186e10e0a 0x22445ef87270226 0x1bbc04d888b113a)) (q (w 0x225c1a885b50ada 0x228410882151132 0x222c10b8893000a 0x17f23eec82b0136) (w 0x11da415c5130ad6 0x1f74381835501d6 0x224c3778211042a 0x222c00288a1042e))))))) (q (q (q (q (q (q (w 0xf6453a40058136 0x11de1648690842f 0x316a143c89d050d 0x1cec40547dd827e) (w 0x224644f8005112a 0xa1a44bc3c5157d 0x29d435285dd0242 0x22345b78005112a)) (q (w 0x296a090c89d0e7e 0x2872446c6870d3e 0x15a44d9489985f2 0x85407b8354913b) (w 0x224c04d888b0422 0x27d442681210dde 0x22542ee85e1050e 0x202c4508891000a))) (q (q (w 0x22545068005112a 0x2444194005800a 0x26e20487be8123 0x180a090c4090965) (w 0x308c04842118812 0xa1e2b78c52842b 0x1f72259c6f713b9 0x15ac48346038ad2)) (q (w 0x1f761be8b1e8f7f 0x7e2405cb850121 0x1bd452f41f98652 0x21363798bda9067) (w 0x6a2445c6ed1681 0x158c63241a98406 0x224e1c28b529123 0x2ad2286c4ad0a19)))) (q (q (q (w 0x24123489586f6 0x227e3788b30848f 0x2d3a450c1fd17e9 0x8145d749078de2) (w 0x13ce2fb84f29367 0x48e091800b024d 0x2b9a093c07b048d 0x16745c54247894e)) (q (w 0xf961f28bce938f 0x127a279c16d09e5 0x2d324eec58b0b26 0x2d42506c00501d2) (w 0x289441b4a398026 0x2ce447d4a259542 0xa840d84a5f948e 0x4a44bc42a18e52))) (q (q (w 0x29be113835494cb 0x2a0e126805b04e5 0x214a543c0051789 0x16c44eb4aa18b7a) (w 0x13343944acb8e0a 0x1494096855695bb 0x18ba584c44915cf 0x2cc63008b1f8892)) (q (w 0x1baa4f2c95713c9 0x1a1c3944b338e06 0x251c2de82a09683 0x1cd439d8a0112b6) (w 0x221a5a6c6b10e7a 0x2d3e46b88491632 0xa525a8c12d0aa9 0x4925a9c07704ae))))) (q (q (q (q (w 0x289a092c00f0012 0x25e42a9812d089a 0x163c29b4a27800a 0x1d4c5438b5f893e) (w 0xb8434e4b6f800a 0x1d0c3b280fa970b 0xadc11540fb800a 0x4fc0808176856f)) (q (w 0x2e2e08a8bc68ecb 0x2f162b6820b02f9 0x259a5e3c73b12d9 0x1cdc5e34bcf8e76) (w 0x2f6e4b58ab4978f 0x277a5f1cbc70e6e 0xd7411682b10622 0xaca5fec389022a))) (q (q (w 0xd8419f8bfd179e 0x4541ae822d0dee 0x1cdc56b4bcf8712 0xe241b086e30cd6) (w 0xc944ef86f7022a 0x4541ae822d179e 0x25344bd49df8712 0xcfc116881307ee)) (q (w 0x45437b836106ba 0x277e4ef894d0712 0x212a56bc735129d 0x201a404c80903ca) (w 0x201e40481d103b6 0x2026322866d1535 0x2a6e1eb838106ed 0x17225e7c561193d)))) (q (q (q (w 0x9645674bfd8b9a 0x3cc46d4c0b8702 0x10fe19e843e981b 0x114a609c1310aa9) (w 0x1a343914c238f76 0x1b64372854c984f 0x31060ea8162987b 0x1454b4c478262)) (q (w 0x240e0028902952f 0x1d0a514c0051451 0x140034743800a 0x1d1e0028746800f) (w 0x1d4a594c0051651 0x143a44753800a 0x1d3e002874e8e93 0x1e223c6c0050f19))) (q (q (w 0x143a64789800a 0x1e1600287848e9b 0x2a22153c005054d 0x145cb4a89800a) (w 0x273600289cc972f 0x1e42248c0050921 0x1407e4791800a 0x2dfe0028b7e81fb)) (q (w 0x2f52319c0050c65 0x143b64bd5800a 0x1600281ec8edb 0x21220f6c5810bcd) (w 0x2ac0df4c53870a 0x24ec11088ae98af 0x249c27f882498b3 0x184425f867a98b7)))))) (q (q (q (q (q (w 0x318e11086011812 0x2c017802b035d 0x1dc41728ba2835f 0x2e8e3a787490f1a) (w 0x1bc3abc7430ead 0x1e243bf824e80df 0x2e5c2bd8c00849f 0x444474c018daa)) (q (w 0x31964a68013001a 0x31ae342850b0d81 0x26f263bc753093d 0x134453a858109e2) (w 0x2cdc37889bb1332 0x8041fd4c7b908a 0x321639d883c98ff 0x13442c089bd0bae))) (q (q (w 0x211c37889bb1332 0x37429c4c7b98f6 0x16e42eb89bc990f 0x132c56e4c85990a) (w 0x3236110835495bb 0x6c2647c0eb10b5 0xe0c1b94c93859e 0x187a64cc6e9028e)) (q (w 0xe245d4423d847a 0x112c00281209753 0x1d1c3b44c9b8892 0x29761be8a5c8ed3) (w 0x1cfc39385bd129d 0x3ee06380fa993b 0xddc48b82531469 0x301e1d98c06946b)))) (q (q (q (w 0x328639e873511dd 0x3d4072841518ed 0x111428e8b070a6e 0x942424ca38896) (w 0x14f2652c4310a8e 0x9643224ca781ee 0x32ae1108a4c9953 0x19ac33685130d81)) (q (w 0x19c43768724995b 0x9243224caf8cd6 0x19c437787249963 0x191c31f4cb38cd6) (w 0x32de1108276996b 0xd845f586e915bd 0x2f0e37b81151786 0x1c9265cc5d31299))) (q (q (w 0x32ee33586710de2 0x5f2659ccb312d5 0x319265ec17b019e 0x32ac4f24cbf8e76) (w 0x129c3948caf0b12 0x32be33584b1095a 0x582660c1d302c5 0x19c43994cc381e6)) (q (w 0x331e1ec8cc58cda 0x24cc46980f3195d 0x32be3358bdf1976 0x32ee1b88bd106e5) (w 0xcf42d28bd106e1 0x2f160898bc497a3 0x8342fe4cc98106 0x308e3a98c229997))))) (q (q (q (q (w 0x19141bc844314d9 0x333611088d294db 0x248c4f28069196d 0x12b4253864d0c8e) (w 0x194419644a78962 0x331c15882ad0c9a 0x4fc08181788963 0x333e39c896a996f)) (q (w 0x24ca668c5190d81 0x146c28e86eb0dee 0x3342669c66f0ce2 0xcac196866b0cda) (w 0x334666382b1055a 0x334466ac73f1299 0x23aa668ccc711d6 0x33666638cd78e7e))) (q (q (w 0x14c1474cb99972 0x19144698467067a 0x9dc44182490442 0x19b40358c4704ea) (w 0x22e417c866f095a 0x32e44a084b11246 0x3344475864712ae 0xac466382ad065a)) (q (w 0xcf41bf8b8a99b7 0xed61da8cb299bb 0xed41a886d30aa5 0x33344228cdd11a6) (w 0x110c4ca893319ba 0x255c45c8cc711d6 0x333a1dac8451282 0x14ec06e83630de2)))) (q (q (q (w 0xdfc60189330832 0x884469833d19a6 0x191412482710432 0x250466d8845076a) (w 0xbe4337866d1972 0x23ac25889231172 0xcb4668864712ae 0xd8e1588cc7055a)) (q (w 0x19ac33886ef0e45 0x19bc3368b24876b 0x2f3e2938bce964b 0x16d4377852717d1) (w 0x32ce39e89669807 0xd8c66388eb0c9e 0x19b402a863f199b 0x32e42334cd18cde))) (q (q (w 0x32a2256c4ad19a2 0x190a654c66f0cda 0x18f2321c66d199a 0x19bc336864304fe) (w 0x12c4592427f86c6 0x9fe1b1827f095a 0x14f21b1c12902bd 0xb0c30844ad869e)) (q (w 0x265449944b1857a 0x174c4a083b50c87 0x2c942da8642964b 0x248c2e989410892) (w 0x25ac4a68967195a 0x23ac39c873f0e7a 0x190e13f895f198e 0x28a2592c6dd06e1)))))))) (q (q (q (q (q (q (q (w 0x9da656c335066e 0x11245564cb9843e 0x1d5e3ab806c955b 0x331c47586551965) (w 0x176c4414ccd8c86 0x331c475806b188e 0x1e9a668c5d31282 0xda4562817b00e6)) (q (w 0x1bcc2b68a7f0dd6 0x4a428d851d1266 0x19bc33885590aa6 0x250466284490412) (w 0x1ce13f895f0ba6 0x248c0398cd11089 0x22e4195832d0ca6 0x331c15882ad199a))) (q (q (w 0x1ce66c894d0c86 0x19ac1b4cbdf199d 0x25e23d3ccc711d6 0xf9c4418a7f8262) (w 0x25043d38933198a 0x4a462848838ba6 0x314628e89790a72 0x162462883691265)) (q (w 0x8242b880870cea 0x23ac3358883108a 0x19742e98941198e 0xac4156832b065a) (w 0x2652043ccc704fe 0x259c32c89230892 0x21c3d389330e7a 0x25043218cc711d6)))) (q (q (q (w 0x257c66c894d0ba6 0xdda039c07304fe 0x1ac13b4087828e 0xab6514827084ff) (w 0x248a158c055186d 0x159c2b889410892 0x242c3a787808657 0xda61108350865b)) (q (w 0x23aa321c4190a75 0xdec5e8465d998e 0x184c114860e8f4f 0x220e19a83508453) (w 0x1f2a213c7b3084d 0x9da3e5c4190b1e 0x582485c21d0606 0x184a61bc12d01c6))) (q (q (w 0x2bea662c2230842 0x1972126c24d089e 0x32bc4b54ccd8e72 0x335442288b9199a) (w 0x1bbc24d4caf8cba 0x24cc5e789408937 0x11e420984190892 0x1464410806708f6)) (q (w 0x257c4ab8cd509ee 0x196432786551246 0x25ac65786c30d8a 0x19b44b3865d199a) (w 0x211642280730cd6 0x255e09681330ea5 0x19721dac5b50769 0x257a32ec8450e7a))))) (q (q (q (q (w 0x11244af48459952 0xc2403484a708f2 0x144c28c89231042 0x19b436186c509ee) (w 0x1ca2253c0730cd6 0x46453e48218b7a 0x11fc23e861e92cf 0x19b433885fa88fb)) (q (w 0x211223fc0730cd6 0x17ee32e84430656 0x23ac378847f1965 0xf5223fc8eb199e) (w 0x19741bf833d150a 0x19c433586f10e46 0x147429c80dd076a 0x1c8c1da85891266))) (q (q (w 0x154433586710de2 0x23ac4a6847f199e 0x82c1c483fe87ab 0x253432e807307aa) (w 0x257c330863c87ab 0x110c19585fb0dda 0x17c42a986c50e46 0x19ac33686710bea)) (q (w 0x14742b880730cde 0x333c32e856d1266 0x1ce663894d11d6 0x32ca195c4a71965) (w 0x1124491808b13c6 0xcac45c8ca912be 0x24cc28e85530886 0x1b12195c65d076a)))) (q (q (q (w 0xcac66743b58a32 0xf544a688d311d6 0x2502039ccc700e6 0x335c4a680730ba6) (w 0xcae0fb8b5480e7 0xf5616e82e30c61 0xd44138833300e9 0x129e2ae864488ff)) (q (w 0x3062039ccc700e5 0x10644d245f58ad2 0xec02082748bf7 0xfc07d465d88a6) (w 0x24428e89790aa6 0x6411182768cc3 0x19b6098815e8cd7 0x113c2ab41d583aa))) (q (q (w 0x15fa337c9570ea6 0x1b543c8839b8736 0x289c33d86ff0c1e 0x3c433787ed0c02) (w 0x14da307c51d01c6 0x28a2338c41f0fbe 0x57448582750c1e 0x183e07180f112f2)) (q (w 0x1b523c8c28f1095 0xa9633482a50f0e 0x253c4338c2b162d 0x2bec270869a8f0f) (w 0x2d0c5ca826915e6 0x1f7e5c787ed0fea 0x2db46398b391229 0x211433787de908b)))))) (q (q (q (q (q (w 0x180433880e301e2 0x16f426748b98a3a 0x1ecc2128b5e899f 0x23ae2ed888691a7) (w 0xa3c43d49239332 0x1a6c57982491246 0x1b54199833b0546 0x1fd42d184990af6)) (q (w 0xd24337874f0fb6 0x25e2499c6010b12 0x100c0ea8933025a 0x14ec2108539097a) (w 0x9ac57949338a3a 0x24ca135c6650b1a 0xa945134933849a 0x57c0968941800e))) (q (q (w 0x1ce449981e10b22 0x100c1a48601049a 0x14ec2108539097a 0x176458a49338a3a) (w 0x25360398acb13ea 0x25364a6873912c5 0x24cc4a485db10fd 0x17645dc495f83aa)) (q (w 0x25ae0398acb13ea 0x7544d2c5db10d5 0x257e4af89e39162 0x24ca4a0c51d1281) (w 0x145424349338d62 0x155c03284431046 0x29f628e812d186e 0xd244a085910f0d)))) (q (q (q (w 0x30dc02c8a7c950b 0x168a53ec94f150a 0x29f23cbc7970fae 0x934499865b0e7a) (w 0x100c20986090c02 0x14ec2108539097a 0x1ac44af49338a3a 0x154a4afc6090cb6)) (q (w 0x1642438a7d8886 0x253443181e102ca 0x147429d84130a26 0x25824a6c1d510fe) (w 0x25244af894d0e7a 0x2bc23549339266 0x2be24380c309de 0x122424385130ae9))) (q (q (w 0x14c44a6ca7d09df 0x14ec20981590aa2 0x168a4afc64d0a3a 0x265432ec65d0932) (w 0x255c0f087bb0fb6 0x257c02c816102ca 0x14e429d84bd0806 0x106439c86270a3a)) (q (w 0x257e28e853b0842 0x19724cac73d0f0d 0x221232ec7bb0fb6 0x29f639e894f0bb6) (w 0x25324afc1d512be 0x15441f8816500b2 0x114a4a6c64d02b2 0x1eec3ed85a30932))))) (q (q (q (q (w 0x594099895703c2 0x110c277805902c2 0x2532542c1590aa2 0x147429d84130a62) (w 0x754499895f14fa 0x25362c489989267 0x2c6c4afc51d0a72 0x147429d86090e72)) (q (w 0x24ce39f8a651266 0x57c09681331281 0x12f420181e10b22 0x2b2e28e85390a76) (w 0x754435896b1755 0x10843008acb109e 0x24cc1a4851d0a76 0x24cc45881d514fa))) (q (q (w 0x14c4542855292d7 0x14ec25e84030826 0x22ac326851d0a72 0x25ac53e8739116a) (w 0x14ec210841903aa 0x24ce39f89330a3a 0x250424e86b10c1d 0x9340718739108a)) (q (w 0x1804338893301e2 0x2eca307c51d0692 0x1ce445c484580d6 0x211449986b10c1e) (w 0x183e49980ed132a 0xa8c16e83c307e5 0x574485827504a2 0x1e6c3be897902b6)))) (q (q (q (w 0x38c07687490e8e 0x25e4099873901e2 0x21c4124828e8787 0x4a40ae813104ea) (w 0xd241e18c31067a 0x218c26789628787 0x21c61f38abe908b 0x211447584cf1096)) (q (w 0x25444388948908b 0x9cc10c884510f6 0x3744bc815d0262 0x199c152484581da) (w 0x1df4128884490e3 0xbec07180f10e8e 0x16c1f8816285f7 0x1ce41e182fb0266))) (q (q (w 0x23c461f8ba085f7 0xbec40588fd120a 0x183c4ca83c305f2 0xbee39f893301da) (w 0x1eec24f87cb08a5 0x30ac5d543c38ea6 0x24cc076884f1162 0x31d217dc73f05f6)) (q (w 0x2d6c1eb837705f2 0x183e477888706f6 0x1f2e0b281c91332 0x1454194865b090d) (w 0x20944438b1b16b6 0x26644a8898d11de 0x104c3e5805900ca 0x14ec2c4858b0b1e))))))) (q (q (q (q (q (q (w 0x4a417d86090a72 0x189c22189790262 0xcea32dc51d0aa6 0x214a1cdc6cd0736) (w 0xd6414747cb9602 0x2dc419e82191017 0x1bc45ce884590de 0x22e606e89790252)) (q (w 0x221c43481f50c1d 0xe6c36a460f91de 0x183c2c788f18df6 0x196c076815d1172) (w 0x3314338874f1282 0xbec1a4851d0c02 0x4c4099812d0252 0x176c437465b92f2))) (q (q (w 0xcea45cc8e30ce3 0xf5c2d24397872e 0x16542ed88e2920b 0x221a485c86f11de) (w 0x242a499c8ef120a 0xbec29c895f1602 0x25e409881290a3a 0x9dc16a82509217)) (q (w 0x1bc45b8494184e6 0x1df44a0821901ba 0x57409680f10e8e 0x25e4099865b1216) (w 0x177c04f836692bf 0x16ec1b3496b8362 0x16242f788e30b56 0x21bc40881f312d6)))) (q (q (q (w 0x138c05b8b010f96 0xf0c04c84d909b6 0x8744af8933138e 0x1df43ad88711282) (w 0x5743a38743000e 0x37407680f102b6 0x4cc098865b1216 0x25e42a98129025a)) (q (w 0x7ce17d83490a3a 0x22e21e1c051159d 0x9da26cc6f11702 0x16c0b0465b80ca) (w 0xd72485c9570ea6 0x14ec30980dd0432 0x100c20488d906f6 0x7ce17d851d03e6))) (q (q (w 0x4a4098890510d5 0xbec204c8a512f2 0xa7c19d41f383e6 0x15ec4a086d50456) (w 0x11145ea877d0ef2 0x1d1c3a7812100d6 0x4cc0968957150e 0xbee25e8553080a)) (q (w 0x9cc32482490c81 0x106c00d802111ba 0x110c473860505f6 0x23a4472851d0aa6) (w 0x6c010880a920b 0xcf44828449150e 0x4b4094834910de 0x10144bc81310266))))) (q (q (q (q (w 0x14e429d84bd0aa6 0xfc413b480b8a3a 0x241600d80211726 0x24ce2028449150e) (w 0x4b4003887105f5 0xbee2a984050266 0x257e443833d051d 0xbea499c4bd1265)) (q (w 0x14ec4058933120a 0x14742a983490a72 0x202e4bc8133025a 0x1bd44bc81291089) (w 0xa6c128484591ca 0x250415b822b04ea 0xaf41e683f2920b 0xadc115829f0536))) (q (q (w 0xa3c2de887a879b 0x1e4619e87911332 0x9243c8873912bd 0x211439f83cd04e6) (w 0x1d1c3a787a30ef2 0x3b4078815b02ba 0x7cc1a4880b01ba 0x4c4099812d0252)) (q (w 0x14742a9840512f2 0xbec2248a86879b 0x154c2028133025a 0x1e0c4a042fb897a) (w 0x72417c8b568f23 0x6c0108b9304ee 0xd2429c853b05f6 0x13623d1c51d12f2)))) (q (q (q (w 0x14dc54384b70bde 0x241422483e9129a 0x1d1c3be874f0ef2 0x14742a98349080a) (w 0x2dc5b183fa89b3 0x9dc16a82f9015a 0x1f2c1ec836b04e6 0x167429b84b70982)) (q (w 0x113426c860f16de 0x1de443889050892 0x1d3c003875f0efa 0x3c40ad815d0e8e) (w 0xfa43d180dd01da 0x4cc0988405079a 0x25e42a98129025a 0x2b60f983490a3a))) (q (q (w 0x2de0fa820510f5 0x1b521b5c73911d1 0x1de448243cd8e02 0x13663a3874f0efa) (w 0x9d2277c65309dd 0x278a307c273056e 0x11c45434701815a 0x7ac380475f8036)) (q (w 0x4b4099875f02ca 0x229c0f989790aa6 0x147429c853b097a 0x61c0e341eb815a) (w 0x414173804d0566 0xf5c5ad83771066 0x4c4435837b1702 0x7d403986f50252)))))) (q (q (q (q (q (w 0x25ca082c13110d6 0x7ac204470187ae 0x176c45841eb815a 0x414452873f10d6) (w 0x213c0f988b30262 0x25e405681eb01da 0xcd425883c0815b 0x41645f822106ae)) (q (w 0x8841ab83b118c5 0x7ce4d3886c83d7 0x7ac1d88a2914c1 0x7cc1108357066a) (w 0x180436a8333020a 0x126424e857b1846 0x10143a7879f0b46 0x88438e8356820b))) (q (q (w 0x1ce445f41eb981a 0x106408281eb03e7 0x12f409881330252 0x1fb43ed85390a76) (w 0x14742a984051216 0x10260c98979025a 0xdd23d1caa712f1 0x1e8c2488a8d0492)) (q (w 0x15ec36a8333066a 0x1f6c09485a3093a 0x1d3c04d81931216 0x4cc0968a870892) (w 0xbec25e8553080a 0x14744bc853b0a72 0x163c1b58bd49017 0x102454384451016)))) (q (q (q (w 0x10144bc8133025a 0x14e429d84bd0aa6 0x9ac24f436b8a3a 0x232a135c4051846) (w 0x202e43684098bb6 0x884419c3b306ad 0x4a408288b91016 0x4cc29c84bd0262)) (q (w 0x101448587ed0fb6 0x10644bc812d0aa6 0x2142082c51d0a76 0x14e40828b0703d6) (w 0x217a082c36b0a3a 0x2f52422c84b0bb6 0x10142c881e111d2 0x211428e8553088a))) (q (q (w 0x4143af8a8702ca 0x4c4099812d06d6 0x12f42a9840512f2 0x41628e85390a76) (w 0xae41e082a70f39 0x22fc5318357066a 0x6741ab41e191d2 0x14e41f888bf03c2)) (q (w 0xd5a0f0c2d50a3a 0xdae45f82a78e36 0xdac1f583571015 0x2e4c139827703c2) (w 0x14ec082801b0042 0x25e4098851d0a72 0x786079880a820b 0x25e4098838f020a))))) (q (q (q (q (w 0x22a2082c159015a 0x4c4405436b8026 0x221a1f8c97907d7 0x28cc1248729051e) (w 0xcd433d878d05fe 0x198c33982c30666 0x30341108a6306ae 0x1fb4098812907e2)) (q (w 0x1014096874f12ae 0x16244bc81330aa6 0x147429c853b097a 0x9d416f80b8851f) (w 0x1b5419a878d05fa 0x2640f7849d0af6 0x176c44040b98b46 0x1e765ea81ef9296))) (q (q (w 0x250410d80b90b22 0x112423784450136 0xbec3af8a8702ca 0x1d3c1f48131051e) (w 0x1df43b989570fb6 0x4b43a1875b0e8e 0x25e40998553080a 0x147429c853b097a)) (q (w 0x7ae0f5880a8173 0x7ac54384450f39 0x14ec25e80b90b1e 0x4c4099812d0a72) (w 0x14742a9840512f2 0x7ae2ed886c8173 0x25e409881e10171 0x7245aa886c8173)))) (q (q (q (w 0xa3e24e85a283c3 0x1e643cf874d0fb2 0xcd40ce82b90782 0xfa40f08a6306ae) (w 0xa9c40541e185f2 0x9cc13b82d503c2 0x14e429d84bd0042 0x2e4078805f1726)) (q (w 0x14744bc8131020a 0x441b540b9815a 0xbe435c4105801a 0x2afc1fd867311aa) (w 0x22fc0fa83d70e52 0x10644678bf709c2 0x289c3dd89dd0e7e 0x1014099895705f6))) (w 0x4c443688d10aa6 0x162c2c4853b12f2 0x21442ca88d70b26 0x78628e85390b2e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,66498889792906709446082693),(22,8412530502476195242009),(30,56631627014151),(43,7181475908),(55,178283314408939000453610389508),(57,235),(58,104465551245351),(62,70124486732194071404748933),(63,7969916788280344584325),(67,968378385838686361),(72,548888),(75,44531004028663239178086170507977293828),(77,222108194734179),(81,66498484023084433015996549),(83,108313439240333),(86,815243897369960473),(87,315820256148460409418912161102249963167880),(88,113260906021007),(91,869283249305419806),(92,6198538402165097308185),(100,5111771402567281864138860839272596),(101,139101174407332),(111,9003002018100078477460),(125,163423802254450953630540414980),(126,207993875794555023565875363844),(130,8634058124478226268212),(142,7859141737249454235781),(144,224307217989731),(145,954862087519273109),(146,954862087519248519),(147,69823878703367138647023751),(157,55531578957860),(165,139104395632813),(168,116561118240852),(194,8892344070555641061533),(208,810740302977540228),(212,8301958157414907936913),(214,544759510605645776477924507788),(215,66498963696980992978034821),(222,12953518256),(224,139104597287117),(234,391848903789715476),(238,711647912471830561),(240,3651073915322194797404273124737028),(245,123707138146334),(246,1008927826928844958),(247,7181434910),(249,105565196886068),(252,132504104460433),(264,213861857525859),(265,1085495067438293168),(266,5704802357),(267,16980492481),(276,88255311515560969450618884),(277,10773348927599370608644),(286,8707908163811694452869),(291,1085494517548261569),(294,463926292795170823),(295,32038674249289998237229062),(296,1324114368627269638),(298,8634116660276118233255),(309,4549489509531880348730563387175746552830410756),(310,360328107062009881),(319,328789163828871193),(323,1031441426146336915),(327,105181121580940961096761372),(334,104466155503782),(336,76473413554722347943174292),(338,14757877198009343049746),(342,17614360195764927819169330527440355332),(344,972895731106242695),(347,10773348927599706152964),(372,626468390451434468412533047456),(374,64683767101067584267813015),(375,113260906135695),(399,1053948428160475281),(405,106114684543129),(406,255045269358210324930184134660),(408,4868352767089857822715825561403528),(413,1819486138784964626),(428,91811972677640),(429,1071984270167023791),(430,101167217803412),(433,83015275585556),(435,981897982156210240),(436,454896551270432809),(437,579421832443704357600170639412),(439,68009493773195773224362132),(459,1819488887564034066),(461,122104902391859758760353810),(465,72846082459332233862955144),(474,8892402629996791070865),(481,869295895098876039),(486,122106083015010073623085106),(488,70730204196258027646017668),(490,56631426015279),(493,60480052568134),(498,127006546526383),(501,6641260259931911823383),(504,6641260259934126637081),(512,80273342496835),(516,98966717595700),(517,108311694327940),(518,109411205955716),(519,116008275722372),(520,124804368744580),(529,11953868503918762827780),(530,11953940561512800755716),(531,15052993570294320373764),(541,954875284611965060),(542,1026932878649892996),(543,134152566677652),(544,1026937276964839556),(552,12027664488512367419398),(553,12027736546106405347334),(555,8781695141208057831625),(563,963883583378350214),(564,1035941177416278150),(565,1035945575865442438),(571,1080994217999302833),(574,8707894637619850805385),(575,57429510725162116585955364),(584,14905446628855839596585),(587,1085495069049110703),(589,9335043411426850447508),(591,15053020595190753755202),(593,112709740839044),(595,8781690634858912858263),(596,113809252466820),(598,3394583752918373408805),(599,120406322233476),(600,55531914371117),(601,990910129817165977),(605,16913006689),(615,9335065910730000933012),(620,2069053387529522128980127495798788),(622,56631426162767),(623,125906229469332),(631,4888627755703398950539494962692232),(633,4401797920247911455337558224027788),(638,69822882502617717389164677),(646,9298244508218461790415),(655,53332421550148),(663,981902380739747986),(675,990910679573102740),(679,586853704731496090487578239174),(710,7181475876),(716,117110337872019),(722,106115624247446),(740,981902380337037398),(762,64987179224159200287596694),(765,454910297179234340),(769,1040449724912705683),(771,15436906723),(775,88255274414892394825711620),(779,981901280825409620),(780,1031430430090764457),(783,1062977070777794724),(786,1085494515803168934),(793,307042983687456031321362907180),(795,495452589698654246),(797,131404995559591),(801,454910297112125460),(813,216195324518277137),(814,555361427917949730738600080031021548249116),(816,26297272757313290570473476),(821,454889953395122181),(822,391830761847857172),(823,1012666085185398941849200246788),(824,123707943551006),(826,8892344074403931488409),(827,9261364524271848161428),(829,13429788193594314162220),(830,13429788191944442740780),(840,1080994217999302828),(841,1135039063399170220),(842,1135037413527748780),(845,1648379043718479918),(846,1648378493358686254),(849,972895731106521223),(852,1040455772629680294),(855,1080995317645164718),(861,9335151512110216233144),(896,869295895300268182),(905,990910679572062229),(916,16980476124),(918,9002880402216092672153),(929,1751936540138848260),(930,436895898602283028),(931,1769950938648330244),(932,1787965337157812228),(933,106115221545127),(934,1751958533056086060),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,486444291267928132),(939,178283313818643190094904737796),(943,247610980067397176060280905734),(945,3350799),(946,65289927187903518518485139),(947,118210385412126),(948,19948382936384840604368900),(949,3252503),(950,15453999626671632325746908029262159878),(951,16980476083),(957,3186983),(959,3252519),(961,3350823),(962,1769972931565568044),(963,8855252368492232974364),(964,1783483730447679532),(965,14352044320389790793794),(966,1819512527466643500),(967,65289853509026811628535944),(968,15089896041998809366534),(970,14499618272979467206722),(971,2515281263158786803703400460992540),(976,3350845),(977,58035228545009893633425433),(979,8486371573100229017768),(981,869299193029845145),(982,436892599463755784),(983,3285317),(984,3318085),(987,3252551),(988,138552894521374),(990,14942340130748496445506),(991,8892362091552025682056),(992,14610298737421724516418),(993,564567155623429272985993978004),(994,1837536825943212090),(995,3219805),(996,108312969494662),(997,815237304527880220),(998,990897483285495872),(1001,563005484932931629),(1002,549495786166698034),(1006,1139510222869659781),(1007,1010196552889812956625097859113),(1008,80273342496875),(1009,756685010740740136),(1011,1026900988382969956),(1016,900800198816596040),(1017,954843394345042004),(1019,864771401797632064),(1020,1134987379439861884),(1021,1080944183911415920),(1022,963850593599782998),(1023,1035908187637710950),(1027,711654512695975969),(1028,8523413684433733386406),(1029,98962489376798),(1033,1053948428160475305),(1034,657604719426961424),(1040,139104060448925),(1045,8892344074404737130656),(1049,292763115253374996),(1050,684627416702812184),(1062,8449622216635707965641),(1066,591805464962424588981524570308),(1067,8634116662475946819734),(1080,1801498680323637266),(1081,711649014467035166),(1089,32989308690468),(1092,65289410611503914898604180),(1093,139104396026043),(1094,1139543212782600423),(1095,1008886589873487968),(1096,8892362086054467592393),(1097,761196308224704647),(1098,1085496166010232992),(1099,139104396042303),(1100,869295893689606193),(1101,1013430876934627488),(1102,8523364151435908554902),(1103,9335079442970702160040),(1104,12953297049),(1108,810728206269186100),(1116,105559559241758),(1121,8633945520741767520421),(1129,555361594152588743370374906468866600747012),(1133,486444288650321940),(1141,138553565610014),(1144,1000293334290426438926274560018),(1145,1134992872366907445),(1147,864775251229179968),(1149,486444289657053225),(1151,454900949786730537),(1152,1085495069048881318),(1153,2150098844208105591415721020260358),(1154,5963751411287831749918539980521476),(1155,76473782548158315616444590),(1156,1085498367785050289),(1158,127008962560169),(1159,1044962122311188649),(1161,128657961615495),(1163,1053943479821238422),(1169,1013430874585137182),(1184,10847144905045612494854),(1190,16980025437),(1195,15089828501747556081668),(1203,8449599696438547423365),(1207,56630687973449),(1208,56630687973455),(1209,104465954152598),(1210,9335097462319832539309),(1211,828761848581169285),(1212,5839167510),(1213,128655814025388),(1214,56630687899670),(1215,923346236043640980),(1216,5838888982),(1217,139104060408021),(1218,7969952822025367494789),(1219,270245118056046617),(1220,47833453682713),(1221,8744711522236567945300),(1222,9297884160865784561694),(1223,833250047998459944),(1224,16980541660),(1225,8117540287063797440665),(1227,8006643616846426308648),(1228,16980345013),(1229,977365238222061640),(1230,977365238222078024),(1231,137455128600766),(1232,7121154849370249412638),(1233,101166211129494),(1234,123706332741662),(1235,101167016435862),(1236,8597047484457519939624),(1237,76473561187228334476247236),(1238,73753182891143743537709225),(1239,101715093749800),(1240,101709120864280),(1241,123708011643037),(1242,436895897662758932),(1243,73752777004220180550230217),(1244,8006751703237483102272),(1245,16980541676),(1246,981897982155882520),(1247,954869236693827668),(1248,454903699236519941),(1249,8117540287063462060180),(1250,1085473625417785504),(1252,139104396026076),(1253,139104663273524),(1254,262470492037476332793191841836),(1255,56631627382820),(1256,1085473625820561577),(1257,828761848849703060),(1258,139104999932117),(1259,139104999932085),(1260,544742282195181600853513895964),(1261,117110941851805),(1262,123314344747336099095494722),(1263,8265100717857529208985),(1264,8634089656273023344775),(1266,1026940575633997924),(1267,9335151508263737368750),(1268,9335025395928627650708),(1269,101715093651496),(1270,833251703238492188),(1271,1053947328648847525),(1272,101715094102056),(1273,139104395952333),(1274,139104395829405),(1275,855785096015585430),(1276,15705039020),(1277,6641553030194527731764),(1278,7822144650911939199040),(1279,7895931627206777421888),(1280,725165861937872960),(1281,16980344941),(1282,7969961822626411495574),(1283,46733808001044),(1284,16980386005),(1285,8486403092793753395252),(1286,14942159953224739758086),(1287,8892402627796627202245),(1288,131951596412952),(1289,8560158544446727987336),(1290,9335137996364538290345),(1291,7969862734086948462728),(1292,139100570427540),(1293,72845197092194933510815880),(1294,869295894964707481),(1295,7969952819276588228756),(1296,8560320698775009566884),(1297,45633759518740),(1298,900803498021822473),(1299,144296839210555930888519739538871465066500),(1300,2150190453584585897409895756611588),(1301,5111771407403575510474127448834244),(1302,2150183033198643116711202311913476),(1303,134152768102548),(1304,1126034062429536443),(1305,454892702644117542),(1306,8633932011591884415126),(1307,436895898602479645),(1308,8634058124478226407589),(1309,8412616123095850721344),(1310,72846562326915467196104877),(1311,1085498367650955437),(1312,623994626362167588914137268428),(1313,16845750444),(1314,391830761847857160),(1315,454914145604223049),(1316,810733700538114069),(1317,8412616103304641421340),(1318,414377898519330836),(1319,106114617499808),(1320,623994626214584628575450038444),(1321,184665178586136593),(1322,328801260268757017),(1323,8412616116498780954676),(1324,1085497268071956649),(1325,139104194740396),(1326,134152566677668),(1327,626428188391663516322424594473),(1329,382835108740366361),(1330,10134151253),(1331,1085494517548261552),(1332,436895898602676292),(1333,16443621569),(1334,71939609680750471044972631),(1335,454892702778163205),(1336,3579060203602160377881),(1337,137451705688218),(1338,16980492478),(1339,8560320698775009263749),(1340,238708374114467845),(1341,3726571094801937383449),(1342,131947838316574),(1343,47834460315673),(1344,1040437078246555688),(1345,463893304023654407),(1347,247610980104290664207699984388),(1348,14647106647829568995332),(1349,1085498367650930864),(1350,328789163828887577),(1351,9335106469516872712352),(1352,1053966020816339089),(1353,73751264213560905203613829),(1354,562996688168656916),(1355,2150128559605231334346751075393563),(1356,963857191877664901),(1357,869287647956426902),(1358,118761685827731),(1359,70729281750956954652770452),(1360,9335065932722111774748),(1361,7822131103828367581207),(1362,68916151280401209981665300),(1363,58035228545009892223819799),(1364,9003038031501988372648),(1365,569517707998579925212902785177),(1366,56630687899686),(1367,1031442526463664276),(1368,604180027954741832651149353093),(1369,91816603738210),(1370,1085496166010257568),(1371,8302025743848334500000),(1372,9335065929974206242976),(1373,8892384591956029997215),(1374,69520245219349387025907865),(1375,139104396042430),(1376,101167016493079),(1377,1085496166010273969),(1378,7969822190145161576581),(1379,869295895099072672),(1380,9334881263139976527940),(1382,9224227823600260079773),(1383,106115221569702),(1384,101167217582213),(1385,131951596904472),(1386,139105000104165),(1387,131956428742752),(1388,8855401035659521876039),(1389,463918595878494230),(1390,16980222149),(1391,7969952822025031950489),(1392,1071983718196297894),(1393,968391031027835033),(1394,360328106927792145),(1395,47833453633555),(1396,8449437547608159715461),(1397,16778772591),(1398,139100570402991),(1399,1067469673342738564),(1400,131954281259072),(1401,60480052568102),(1402,1080943079768596521),(1403,869295894897623190),(1404,1053943480022565014),(1405,56631627399206),(1406,463926292795432998),(1407,436899746691997728),(1408,12953493654),(1409,130854635815084),(1410,72846304040972138493558920),(1411,562997787881611284),(1412,463918595274121235),(1413,131953475952692),(1414,562996688168853533),(1415,15973466291),(1416,1071984270167023814),(1417,73752444949314401467441285),(1419,16913399873),(1420,12148007065),(1421,9298185943824139460677),(1422,125355601207437),(1423,495452590436966473),(1424,8892384612846750998664),(1425,810732055700734004),(1426,134702926594214),(1427,1098979476296319109),(1428,262468981064678267941168398340),(1429,436895895045480456),(1430,1080994217999442085),(1431,382843355748802580),(1432,495452590638293065),(1433,1139544861311647922),(1434,130618134431408136),(1435,9335137997463043432629),(1437,16980541549),(1438,134153372082340),(1439,139104597278907),(1440,139104395952301),(1441,13429788193594314162225),(1442,1139548161054744749),(1443,65289669037080275546341511),(1444,1139548161054712013),(1445,1139528917520589001),(1446,8412422446875625267300),(1447,1134975279308193816),(1448,47834258939923),(1449,8560118005452407775367),(1450,106114684551327),(1452,1080983771162443888),(1454,134702322122836),(1456,328785314934104086),(1458,76473413523137769741950997),(1459,454889953395154949),(1460,73752444949314404689027219),(1461,1135030266232406172),(1465,76170185763930494244798588),(1466,106114684543133),(1467,81915763957782),(1468,307042983687519092713074475052),(1469,137455128264879),(1470,486444287844851717),(1471,25390246441303524251942918),(1472,134153372082324),(1473,139104395894989),(1474,1648378493358686247),(1475,1098977825887781011),(1476,328785315336847385),(1477,959367887847833753),(1478,563005485335814217),(1479,56631627227183),(1480,238707824627228694),(1481,382828510462550021),(1482,59380540940324),(1483,262473817100029646078455365636),(1484,1765472634030112814),(1485,9002839869819446304901),(1486,139101174407316),(1487,1085495069048963248),(1489,10140349670991280598220647093129396300945748443140),(1490,13423403159),(1491,126458200121478),(1492,65289410719601851297374341),(1494,1139548160853319900),(1495,12953518240),(1496,1085496168560468145),(1498,7969961814927749488775),(1499,8892375604549595537584),(1501,980480550969046753614878007362),(1502,4543789653634645879776375574003857),(1503,7785431306752970793092),(1504,126457260597382),(1505,7969952807730373984409),(1506,68009936535594184767242373),(1507,16913399905),(1508,972895731307823254),(1509,131957436235950),(1510,9335137997463043375285),(1511,1139534415213011140),(1512,69520355926838725850808488),(1513,16980287645),(1514,2150158273491163044395282002550788),(1515,9335151485721735790765),(1516,138549740314664),(1517,9298244486775031726204),(1518,1035925232349929606),(1519,139104060448981),(1520,8892393620598513279152),(1521,1135013221318787169),(1522,454914145604149268),(1523,9224471042172816867506),(1524,9003002018649834406021),(1525,9002898418264070848646),(1526,238708374383042582),(1527,8302025742199402438809),(1528,8117540287063193264261),(1529,1044962122311262409),(1530,12953321625),(1531,12027736547755672788998),(1532,8117490718327281188997),(1533,712771),(1534,1013427577728630870),(1535,1040432680939102358),(1536,92797499525532719041088924540588278242945100880592900),(1537,9335065929974877429893),(1538,70729281719430106584408212),(1539,382841706011574301),(1540,463926291520200745),(1541,127006546477225),(1542,3984951630216428855321),(1543,972895731106496665),(1544,4899495944),(1545,47834258989081),(1546,70126147096801536703266948),(1547,8892199939422498824345),(1548,65289410679062857581273238),(1549,139105000005852),(1550,8449599694789079015572),(1551,8449581680390569533588),(1552,68009493773195773224362134),(1553,252563344724350999821138575364),(1554,16980476133),(1555,9335178535359664062637),(1556,16980418733),(1557,139103321890973),(1558,9335065929974743187604),(1559,68010047216058627024666772),(1561,9002984002601856114836),(1562,8302007727800557535380),(1564,292763116192899092),(1565,72846340893922941463986312),(1566,1022438075987951764),(1568,292751019887214600),(1569,8892393620597372362921),(1570,454917444139032612),(1571,391848903789715464),(1572,184665178586120209),(1573,8449599694788474871961),(1574,968373436022988947),(1575,9003002018649833898131),(1576,65287897906419078443753557),(1577,1135008822265348120),(1578,1139544861982818515),(1579,5476443730372126982402407848345606),(1580,8412679160296561352741),(1581,9298059812248247607377),(1582,65288783476248604570755222),(1583,16980517093),(1584,62871706577752443885592712),(1585,901257829432699492432431382569),(1586,1008926177124515936),(1587,1049465172316979241),(1588,65289632116568881095712903),(1589,9335137999664684048585),(1590,5111771402567392544603303096582292),(1591,1085498367919382704),(1592,8117436686676624883865),(1595,262470492037476332790507159556),(1596,9003074085041039106244),(1597,1139516820744765464),(1598,72846340934460285912645768),(1599,869299193499590801),(1600,8560329682881567031432),(1601,123708011643033),(1602,9335047916671650897944),(1603,81919790981202),(1604,65289410679057909309161607),(1605,7969898764533436194951),(1606,454892702778335252),(1607,7822122094977765023765),(1608,1085496166010060953),(1609,8744747577974843482260),(1610,1648379043718479911),(1611,106115221471382),(1612,968389931314954393),(1613,2028486098790218399601680219283477),(1614,76473782561672411086716993),(1615,9335065929974743187652),(1616,16913006705),(1617,20771337597365468860754538394114605085),(1618,66498890031625530464845957),(1619,414377899526103069),(1621,3726656680787848798228),(1622,2150190453584401461496005454520324),(1624,1071983720075411495),(1626,8892402627248280846502),(1627,65289927318509556509859976),(1628,238717171281231877),(1629,8486358059002610696360),(1630,7969822190145161552008),(1631,1008926177124515953),(1632,139625333820366856),(1633,382835107062530056),(1634,454917444138770437),(1636,68009936571627931669045381),(1637,8302025743848535761041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970109,get4 s1970109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e40f085eb1725 0x1af45aa41e18a3a 0x120c46b88d514ea 0x295c27b87370e76) (w 0x162c28f85ef0826 0x2352153c3d703ea 0x165439d88d7157e 0x127c46784db0bde)) (q (w 0x22fc1eb8957144e 0x3c4468815b0e7e 0x154c202813303c2 0x25e4098886d0a3a) (w 0xbec20f8a6885f7 0x17a42ba8609054e 0x110c0ac85310aa2 0x22fc524813110da))) (q (q (w 0x25e40f0815b0e7e 0x2a1a153c51d0aa6 0x277429b85ef096e 0xa9c4828449089a) (w 0x1d1c3a7877d0ef2 0x3c40ad815d12ae 0x4cc09688d103c2 0x14742a9840512f2)) (q (w 0x12c439f83c082b7 0x298c1ab879f066a 0x3034110874f0c16 0x25e4099812d0842) (w 0x14ec51b8553080a 0x147407985390b2a 0x1d7c2f5816482bb 0x14ec2c9815d03c3)))) (q (q (q (w 0x10140ad80f30a72 0x25e42a9812d0266 0x1cdc46b415b8a3a 0x2b40ad80b882bb) (w 0xec411283568173 0x25e409889a482b7 0xa9e05c88b10172 0xf5c55f873b1175)) (q (w 0x289c45a873f114a 0x162c29d84bd0842 0x147429c8595117a 0x25e4098886b0266) (w 0x22dc45180f3054e 0x78405c80ad114e 0x25e42a9812d0266 0x14e429d84bd054e))) (q (q (w 0x2e445188a701e6 0x1fda056c51d015a 0x6c403c8b1d170e 0x434378802302ea) (w 0x214c47789b903fe 0x2122011c8e311ba 0x20bc41e88271856 0x249c08684ce8173)) (q (w 0x2e5433a821910b2 0xe4c1f9867b0392 0xe5c19d87df053e 0x3343a787530fd6) (w 0x248a0bac6010daa 0x1e1c0ba8c23026a 0x12f42c480910e7a 0x5d605c8553007e))))) (q (q (q (q (w 0x16240ba899912a1 0x18242c481290046 0x341b540238172 0x17f455c89e102eb) (w 0x21442b881ff1136 0x8c4658a5711ae 0x15ec2c8858f0172 0x2b428e84990af2)) (q (w 0x1084304858912f2 0x20a2011c0730832 0x21220f0c1350bb6 0x20bc41889990e72) (w 0x147429c8589015a 0xbee2ed8874854f 0x2e540e4826907e5 0x1a6c33d867515e6))) (q (q (w 0xdae17d873d14fa 0xe641b58b1910f5 0x300414f82a30752 0x168c30088b90daa) (w 0x1fbc066813508a6 0x1d4c3db87d10fca 0x127c3e0878b0f2a 0x14e425e85890122)) (q (w 0x14ec20c8421007e 0x144c241436b8a3a 0x15c41cbc64d0727 0x12761bf8c5c88a7) (w 0x5fc0cc849107e5 0x1f442d181cf037e 0x25cc3a78743078a 0x26645a7837f026a)))) (q (q (q (w 0x4a405680910f9a 0x154c01f84bd0b12 0x8c21089790a3a 0x8c153836b09c6) (w 0x2b44bc85390a76 0x223a1b5c51d0aa6 0x2e6c1b082630202 0x25241bf833d06ea)) (q (w 0x138639e88d4899f 0x110c22688cf072e 0x1d4c09a880a8af3 0x22fc2b88579093e) (w 0x2441b588cb14ae 0xfc25e8413015a 0x108430489790aa6 0x147429c853b0046))) (q (q (w 0x1c4436a436b854e 0x113424f8753019a 0x1272305c03f0c02 0x1ce44dc885303fe) (w 0x328224ec4190252 0x12744bc475b8e1e 0x1d4c09a81ea893b 0x22fc2b88579093e)) (q (w 0x2b4048849d14ae 0x154c01f84bd0826 0x108430489790a3a 0x1b6426741eb8046) (w 0x253c326869f0c7a 0x247430589490eb6 0xdac58381eb1196 0x2b40488023054e)))))) (q (q (q (q (q (w 0x110c29c84bd0252 0x106421089790aa6 0x2122011c51d0a76 0x1fe20f5c82f18f6) (w 0x5dc0bd810100f2 0x227c58d85711752 0x2542153c3890416 0x4a41c482a7113e)) (q (w 0x5d2153c60912f2 0x2ae444d89130b9a 0x295c46b89fb0ae2 0x2b40f582a71196) (w 0x5d603983e90c12 0x1f0a153cb01105d 0x12761c4836b821a 0x133e1f4820b0f96))) (q (q (w 0x133c42f8a0106d5 0x21421b5c3e90712 0x2c1c153836b1142 0x4a4056802302ea) (w 0x182429c858912f2 0xa92011c51d0a76 0x199c36a80cd000e 0x24421080230cd2)) (q (w 0x154c01f853b015a 0x1b52011c9790a3a 0x1dfc48241758c52 0xa963c587c10eee) (w 0x20bc2c489991091 0xdae28e85390e72 0x20bc1b58b011061 0x28621b5c9790252)))) (q (q (q (w 0x15e608684cf86fe 0x4843bb87831209 0x2534405460b8422 0xfc5438135169e) (w 0xa92314c4bd0122 0x33430586d50af6 0x1114238844909b2 0x12f4048851d0c52)) (q (w 0x1f3445f40cd807e 0x182e1bf8374854b 0x235c46689c911a9 0x1b54199860a8c53) (w 0xf1c0df475b8af6 0x4e405581cf152e 0x1f443b587630b46 0x1e2c3e0849f139a))) (q (q (w 0x1e4409040ab8122 0x6fa090c2730c56 0x4e40e783c702fe 0x1f1c3c287510b46) (w 0x11344a0877d0f02 0x4843ad80ab09c6 0xb5401f81290a3a 0xc0c18482730492)) (q (w 0x192448040ab84ee 0x251c48e8949129e 0xc2c05586288273 0x6c0108277054a) (w 0x16244bc80cd0006 0x2ae28e8553097a 0x434066c37f145d 0x22fc47287cb0dea))))) (q (q (q (q (w 0x31da152c1290e72 0xa92181c41b088a 0x14e429d80ab160e 0x8c1b589790a3a) (w 0xe0c64b40ab815a 0x2d3c4cc880a854b 0x1ddc3a18751826a 0x9d41398021056e)) (q (w 0x1d7a3adc03f0122 0xa94124875b0ea2 0x12f42c481290122 0x25e428e8553007e) (w 0x4346028c708ea3 0xfa41c487cb1402 0xe0c4d9410d80e6 0x43608688cb10a2))) (q (q (w 0x1d6e32486050c81 0x25e42c481290219 0xdac0558751160e 0x147429c853b015a) (w 0x1ce44b440ab8046 0xdae39e89651392 0x1d4628e85390b12 0xd7c1fc870713dd)) (q (w 0x2a544b489d707fe 0x82c1c4872d10ca 0x1bd4199875111d2 0x252c46889550daa) (w 0x2ac33486671086 0x14e42c480ad0046 0x214a011c0730a3a 0x2732055c8ef0af2)))) (q (q (q (w 0x1b522bcc44d0496 0x1cfc3e64751872a 0x22fa3b1c5950b12 0x1d8e3b1876b8e7e) (w 0x2564492875b12c1 0x21a40fe849c8eb7 0xdca24ec389113e 0x1dde1c1877387b2)) (q (w 0x1c0c39387818dba 0x18240f5849d11ae 0x25e42c48129015a 0x1e0e3b185970b2a) (w 0xfa43e5833d0e59 0x1624094849d0dea 0x12762cb859512f2 0x23343c2c7031835))) (q (q (w 0x1e0c0f5849d11ae 0x16542c480ad0ec6 0x8e28e85390046 0x1902055c0ab1061) (w 0x25ec1b9449d84c6 0x167c63b476380e6 0x9da2cfc0f50b22 0x21223c1c019003a)) (q (w 0x741ac478786fe 0xcf4330860b0032 0x4a42c487cd0b42 0x182a1acc83112f2) (w 0x324c3624791867a 0x80c1bc873113f2 0x2014423833d0a32 0x1e44039883d104e))))))) (q (q (q (q (q (q (w 0xbe4184830b0492 0x6400e878304e6 0x4a42c480dd0cc2 0x2ec036420392f2) (w 0xf1c128849104ea 0x111422681bf0792 0x21c42cf84db09c6 0x1d3c00387590efa)) (q (w 0x67c0cb87690e8e 0x24410180f50336 0x14742a9803f018e 0x176c4a8406d92f2) (w 0x199c36a419f910e 0x1b41ac42038cd2 0x3142036c023015a 0x14dc02c84711372))) (q (q (w 0x1e22185c51d0aa6 0xae41ab42fd85fa 0x106426c479d8436 0x22643c144d9803e) (w 0x14dc2cf866110a2 0x2314222844909b2 0x5dc0b9857100b2 0xfc09480910706)) (q (w 0x2344417851d0aa6 0x27ec4bc80c701ba 0x232c1f4882f0f07 0x120a3cfc0ad0046) (w 0x1ede2b885130ca6 0xd5c3e1c2c30cf5 0x5ca3e3c22111b6 0x1f3610587cb8706)))) (q (q (q (w 0x1f660398c9112b1 0x11c43f5c4491281 0x201620c8a5e8fdf 0x249a405c5910781) (w 0x5cc2b880590fd6 0x2124105838302ee 0x2ac45f47eb92a2 0x15e43bf89409053)) (q (w 0x28b22bcc2730f12 0x1ca2422c97112de 0x1cc4a98959111a 0x1ae244cc785111b) (w 0x226e17f827505c2 0x229e323869f1621 0x22e658b895b12c6 0x1e3444d87411132))) (q (q (w 0x163c36a867d066a 0xc0c237809b0af6 0x86c3af8a870892 0x12f42c4851d0442) (w 0x200c3f6874f0886 0x6640df49058ea6 0xf0416f82dd033a 0x1cf435a8a330f1a)) (q (w 0x2a1c46d87c70962 0x1fbc36883350e36 0x1df4482835506ae 0x1d1c3a787ed0f36) (w 0x2443b487530e92 0xfc29c853b097a 0x6664bc851d0aa6 0x6764a385db10f9))))) (q (q (q (q (w 0x1c6c0cf887d8f0a 0x4d41aa83530442 0x202a0cfc589066e 0xfb43a685790f32) (w 0xcd438d879d05aa 0xd541ab827304ee 0x2440cc821f0036 0x154c0cf803f097a)) (q (w 0x25e428e85390a76 0x1ddc1b588e88333 0x80c46d833312aa 0x4a40cc86631086) (w 0x147429c858912f2 0x1ebc22284248333 0x168c3e887d70f16 0x1ef404d419f897a))) (q (q (w 0x8421b5c4450892 0x109451687a9089a 0x67c38a86d506d6 0x1ef41e6419f897a) (w 0x8a108c44506d6 0xfca0ccc0ad0332 0x9d41e4875703b2 0x1d3c3a484910f12)) (q (w 0xf1c1cf43cd8122 0x326c04d862b079a 0x14742bd857d0daa 0x3e404880e70e9e) (w 0xd3c1a6821b0442 0x1cf460d888c8afb 0x326c36a86f91172 0x1ce4221851d0892)))) (q (q (q (w 0x24451483cc8e37 0x247c33a8958879b 0x17f23c5c947107e 0x211c4a785150ae2) (w 0x1e2a28ac823124a 0x19d44934799975a 0x14543cc89511092 0x9a41f981c903b2)) (q (w 0x1e6636a86310df2 0x20fc43081ff0f15 0x82428a478b928e 0xc2457a8847129e) (w 0x1e2e4e4878a8a2b 0x249c3d7c1ff0ce9 0x1e2c4a8884910d2 0xe7c0da83f30a2a))) (q (q (w 0xf1c34d87990d96 0x1c6c61183cd0546 0xd3c2be85a3091e 0x1474110821b069a) (w 0x39c07c876901ee 0xfc00287f50fb6 0x1cf439c85890122 0x1c6e39e88988afb)) (q (w 0x2c5c4b186471201 0x92438d87bd92b6 0x1ce419a849104e2 0xe9c2bd87c48e37) (w 0x326c38d83510daa 0x14221851d0892 0x162407380f90e9e 0xf1423f471b8e72)))))) (q (q (q (q (q (w 0x9dc3ab81d907e6 0x1d3c19a834b0922 0x123c32e47d18122 0xe9c1388a291846) (w 0x1f441a883ed0762 0x39c07c80f70e36 0x197639c8091000a 0x4ec30a87c311fd)) (q (w 0x1da4094857d0cba 0x143f680e701f2 0x1ce429a8091007e 0x1254147413b8e7a) (w 0x1f6c07b87390276 0x4ee048803f000a 0x11ec34e826f0d71 0x1f1426184b90546))) (q (q (w 0x1c442bd87410b46 0x11142248c9b0daa 0x1fd43ed80f70a3a 0x9be1a685351006) (w 0x234c36a844d0135 0xa3e28e859d0e22 0x11ee41f8b4d10c1 0x17f225ccbcb14e9)) (q (w 0xe0c0bb457d8416 0xe0c2b881768b47 0x212465089270416 0x18b435c465d92a2) (w 0x296a134c2690c5b 0x1cc4fc469d80e6 0x11ec3c2865c8e23 0xa3e147871b8e82)))) (q (q (q (w 0x3dc06e834d04de 0x200c07c80e70e9e 0x9be2c48091000a 0xbfe18382ff0f11) (w 0xa6c35c84c30cf9 0xbfc1388251170a 0x163c3e043078e82 0x1d441a844c38b3a)) (q (w 0x130c18383350f87 0x112464d894108e6 0x1fb43a4851d088a 0x1df400288030fea) (w 0xc1e07380f90e8e 0x2c12239c71106f1 0x20c447388dd1372 0x9241ec81390eb6))) (q (q (w 0xbf209cc27108fe 0x1d5c09c82fd860a 0x234c226894100b2 0xd2c38d859d0e6a) (w 0x110c07b851d066a 0x1df400288030e92 0x162407380f90e8e 0x374048826f060e)) (q (w 0x3741378307051e 0x3e4073874f01ee 0x162404880051006 0x219445088e88273) (w 0x1fac650426f9086 0x19cc38e87290e82 0x4e4110861511fe 0x162429a813b04de))))) (q (q (q (q (w 0x200c09480f701ba 0xfc3a3877d000a 0x4e604880e701f2 0x218209dc7390f79) (w 0x219a147c9470b7a 0xa3c3768ad5193a 0x92409d873d1132 0x1be437f849104ea)) (q (w 0x326c20a87c10daa 0x1474222844908e2 0x4ee1a6844301ee 0x14541cf81b507e5) (w 0xf1c3cc878b0d96 0x24742de8858836b 0x19fc329861e860f 0x253c2de8866873f))) (q (q (w 0x6d41478307073e 0x1edc49341b58432 0x2544424895b162e 0xf34151869b036a) (w 0x4ec543848f1846 0x3dc10d834d069e 0x1d3c3a487690886 0x143fa80f901ce)) (q (w 0x14dc2098091007e 0x1cf439c851d0272 0x124416283cc8277 0x2443a783350696) (w 0xec41d382ac836b 0x308c0da835107da 0x2a1c24784bf0982 0x1df43b4813b0fde)))) (q (q (q (w 0x39c07c803f0e8e 0x147409c85370122 0x25942de89c88277 0x252c432895512d2) (w 0x1cf439c80f70276 0x9ac0dc857e8277 0x9440ec844d07e6 0x9dc138829b0eae)) (q (w 0xd2c30884910cf6 0x1da436686d1066a 0x1d1c3be87ed0e9e 0x8842c68091007e) (w 0x2fdc16f80ba836b 0x318c04c87890eae 0xec41d3827704e2 0x6d41a883ed07de))) (q (q (w 0x88420c841f0b1a 0x3dc39c873d0276 0x1d7400287ed0f76 0x3e4073803f0e92) (w 0x154c09c85370122 0x1e2209dc51d12f2 0x1bfc3a0867d1136 0x10543e086d50df6)) (q (w 0x1114238846f1936 0x6d61a6821b0a3a 0x251c41f87cd11c9 0x20dc3e588dc84d7) (w 0x13bc3e5830a851f 0x154c22185510a62 0x16428e85370826 0x211c3e588ec855b)))))))) (q (q (q (q (q (q (q (w 0x164135828f055a 0xb6c5d182750392 0x1e24514863105c6 0x1d0438f86fd0d96) (w 0x9bc3a487690252 0x123c61184bf0926 0x25e401f8537150e 0x9ae28e85530122)) (q (w 0x1a72147caa111c5 0xe0c64242ad9852 0xa3c38883f70b02 0x17fc311868d0f0a) (w 0x1a5c35c863105f2 0x197413486ed055a 0x308c135873508f6 0x2a1c24784b7097e))) (q (q (w 0x86410d834f036a 0x39c3a4812901ba 0x1440187ed01f2 0x14dc2098091007e) (w 0x14744bc85530272 0x6d607b813b04de 0x20fc43088a111c9 0x9ac1d68a2884d3)) (q (w 0x2a1c2478c2304de 0x2444bc803f0a6e 0xc1e3a0851d0aa6 0x9c418383bb0589) (w 0x1fbc54384c1097e 0x154c01f87470efa 0x147429b809112f2 0xbf43ab42c58e82)))) (q (q (q (w 0x9ac18383ad04e6 0x1df43f7826f0e92 0xfc29b80910e8e 0x1d0428e855312f2) (w 0x7c462b426b858a 0xa6c18281830796 0x1da4162826b053e 0x1dd43b887610f4a)) (q (w 0x2a1c249848f0e92 0xfc3a3877d0fde 0x147429b89790aa6 0x4843e141f18122) (w 0xc3417f8757066a 0x197415686970d72 0x12fc13481f10e6a 0x6d43f78a87096e))) (q (q (w 0x200c3a4812901ba 0xfc3a3877d000a 0x14dc04880e701f2 0x14744bc85530272) (w 0x48607b813b04de 0xdd41ec830b071d 0x280442941b586f2 0xccc1ec81b51062)) (q (w 0xd24056835108fe 0x92413b89790252 0xc2c41841f184e2 0xe0c190884684d7) (w 0x9ac1ec83f907f6 0x7240da83430566 0x1e2416982df0176 0x1cc124875d0132))))) (q (q (q (q (w 0xeb45ca8bf70776 0x9c43ab81f10e32 0x39c3a4834904ee 0x3dc13787bb01f2) (w 0x48420c841f0442 0x1d0409481390a6e 0xfc00288030276 0x2444bc851d0aa6)) (q (w 0x9ca04cc199015a 0x1e2417e82d50eae 0x220a0dac0910e92 0x2643e981b5075a) (w 0x200c07380f90e82 0x9bc048803f000a 0x106411080f70276 0x154c09c85370242))) (q (q (w 0x1474056819912f2 0xe543ea82508133 0x2e54128426b8546 0x9ac1e0829b0586) (w 0x3dc13881f10696 0x1d1c3be87490f36 0x39c07c8553007e 0x25e428e82210122)) (q (w 0x25020f8c0ad0332 0xc345ca826b8eae 0x26439a81f10d6a 0x4ec09082210832) (w 0x1d1c3be81390a6e 0x39c4bc8553007e 0x2b4048851d01f2 0x1b431440998332)))) (q (q (q (w 0x6e40d141218b12 0xedc15f813987e6 0x4ee0e7822b056e 0xfcc1db83a91451) (w 0x9c43ab80bb0376 0x6e60e7809104ee 0xfb4248817f0345 0x12dc2608c230372)) (q (w 0x4ec3f78a87091e 0x73c3be877910e2 0x1da43a3874f000e 0x48429b801f01f6) (w 0xfa404c80ad0122 0x664063873d0e72 0x25e428e8553007e 0x6fc44b88ce8243))) (q (q (w 0x235c46a84e3089a 0x24403681970b3e 0x154c01f80c7015a 0x1e2209dc9790a3a) (w 0x9d20dcc3c70792 0x6fc05482df0eae 0xfcc1d481950f12 0x2443a481b9039e)) (q (w 0xc240bf80968153 0x107c05483ed0922 0x21c409d8537148e 0x1d3c00381cf0eba) (w 0x87407d87690e92 0x2640568091003a 0x31c39e873907d2 0x14742a9803f0332)))))) (q (q (q (q (q (w 0x203a04bc12112f2 0x16417c83090746 0x924177827304e2 0x175c467869f0c8a) (w 0x184c2ed85ff0c02 0x14d4465882f11aa 0x2640cc80ad00da 0x154c221873d07d2)) (q (w 0x1b604b81210a3a 0x1d5c1db80950271 0x31c04882770152 0x1f7c13540a9839e) (w 0x1d1c3be80a90612 0x107c07d87690ea6 0x1b429b8a47003e 0xfc09080970b1a))) (q (q (w 0x1cf44bc80c70aa6 0x2b4048851d0e72 0x6fa036c0990332 0x66c0cb859f09c6) (w 0x23943db88dc812f 0x2a6471883111da 0x2c041bb8383105d 0x18c412480a90e22)) (q (w 0x2a1c2478c230d36 0x1c7c36586fb1946 0x200c3fa84430e82 0x14dc20980910ea6) (w 0x11c426c40a98a3a 0x5d435c41218892 0x124c25b8c230f8a 0x1cd40908a87091e)))) (q (q (q (w 0xf2c04b85370152 0xa6c15e82c10676 0x8ac15b82b5053e 0x1c3d2877910e2) (w 0x1da43a987490e9e 0x4a4048801d01f6 0x14742a9803f018e 0xa9405c409792f2)) (q (w 0xd6445f40b99052 0x4a408682a68273 0x43609c858912f2 0x4ee5ce87831195) (w 0x1d1c0f5877d0fd6 0x4e408680f50b42 0x31c09480dd0122 0x25e428e8553007e))) (q (q (w 0x18b4138410d812e 0x22fc3c8883082eb 0x5fc09d81ea82ff 0xc343ab860f0492) (w 0x25c3a0865d02ea 0x1d4c40180dd0252 0x12fc25b874f0ef2 0x7c543848f1846)) (q (w 0xfc08685370242 0x31c28e85530122 0xebc3c4417592f2 0x2ec0db81a3077e) (w 0x9c43ab824b039a 0x2ee048874904ee 0x5fe37e83af0e3d 0x1e2415a83bf0151))))) (q (q (q (q (w 0x5fc39a80910e92 0x2a414d81b48153 0x308c0ba80bb02fe 0x123c25b84bf0982) (w 0x1da40038a8710e2 0x14dc00f812101f6 0x4a40488097021a 0x14742a9803f018e)) (q (w 0x4ec32e409792f2 0x200c3a081eb088a 0x3ec3a985a10b3e 0x31c09480dd0122) (w 0x25e428e8553007e 0x25c29a80570272 0x1c5c12480b88153 0x6400e8b7d04e6))) (q (q (w 0x25e409480a901ea 0x2e743cf40a9812e 0x20c205cc19901ba 0x26405c88bf099e) (w 0x2b40cc80dd00da 0x2ee32e87408173 0x237447389b9072d 0x3d6471883111da)) (q (w 0x235452b8453119d 0xa9c58084131196 0x127a07ac41301ea 0x3d4226860111e2) (w 0x21c405c80bb0e6a 0x1d4c3a780071006 0x14dc523801f083e 0xfc04b86090152)))) (q (q (q (w 0x4a406385530886 0x2b4048851d12f2 0x1b404c819901ba 0xb7416f81be80db) (w 0xb6416b81be812f 0x6fa04bc09704e2 0x1d5c17182e5039a 0x308c514827515e6)) (q (w 0x1d243c484990302 0x12f454340998122 0x1f12054c5390a76 0x1dda05cc57b072a) (w 0x210c10188e90666 0x239456a88ec8177 0x2b5442340f591de 0x3d42d18849107e))) (q (q (w 0x25a207ac6d50df2 0xd4a07dc9550f0a 0xc0c19b82110ea2 0x1429d851d06d6) (w 0x14742c5859313ba 0xd3407a410d888a 0x1df406e81291282 0x72404880c70e8e)) (q (w 0x11c423785ef0e76 0x14e429b80f91936 0x24439f80bb021a 0x25e42a9803f0252) (w 0x11b42b9851d12de 0x1cdc29885510bd2 0x2a1c3af8cb88177 0x1b54422809a81eb))))))) (q (q (q (q (q (q (w 0x1e841e083950406 0xd543d987b10436 0xc19b842506a6 0x23a41ec83788007) (w 0xcd412482d50af2 0x1e741aa82730666 0x2a1c3af80f5043e 0x24429a873f0006)) (q (w 0x154c01f8a370252 0x162c05d89790a3a 0x25c12840038b26 0xcd41a6818304e2) (w 0xe741cc81be812f 0x17ac04b86d50f8a 0x1df43a487710ed2 0x26c04880c70e8e))) (q (q (w 0x31c3a7897109c6 0x25e0488553007e 0xcd41a682fd04d5 0x2443a3877d0e92) (w 0xe642f581be81eb 0x3d436a87c5073a 0x31c3a7809b0ed2 0x25c427180970122)) (q (w 0x3e400280fb13ba 0x16242c580030a76 0x154c01f8a370122 0xe05d89790a3a) (w 0x25e47287d9107d 0x3d646e839f11d9 0x3d456a8bf5108d 0xe0c5de4097812e)))) (q (q (q (w 0x154425d8849104a 0x25c07ac1290bd2 0x8641a686d50df2 0x1d5c13a82770c56) (w 0x244298876903b6 0x31c06e803f0a3a 0x72439d873f01f2 0x4362f28b5881f7)) (q (w 0x123c611841301f5 0x3e454384b70bde 0x31c05d8553007e 0x14dc04889790a72) (w 0x2b403680030a3a 0xd44199847281f7 0xb5418782b50572 0x25c10c82730492))) (q (q (w 0x76c3ab80f50e06 0x1e4c09485310ed2 0x1cec39f80910e92 0x12dc2f780fb0392) (w 0x31c07c8413150e 0xc29c853701ba 0x14742a9803f0122 0x2b403680bb12f2)) (q (w 0x1b2001c06d0e6e 0x7f443440978e7e 0x7ac1c483ff1592 0xbe428e86290156) (w 0x198400c801d04ee 0x8c29a80ad0e76 0x16542c480970006 0x17ba04bc06d0b2e))))) (q (q (q (q (w 0x1da454381d1096e 0x7c06380910242 0x154c00f8661007e 0x2b428e89790a6e) (w 0x25c001802300da 0x1f1c39e83c08007 0x1d4c3a487ed0f36 0x10841618337066a)) (q (w 0xd541ab85930b2a 0x24429c853b11b6 0x19ea00fc221146e 0x23ec47f82c30e76) (w 0x143f685930a6a 0x25e401f801f0122 0x250204bc51d0aa6 0x11fa055c2770fbe))) (q (q (w 0x318c15a82c30e22 0x17bc5fb80b5172a 0x1da4055875703b6 0x1fb43dd82210252) (w 0x24401f87470efa 0x3e40738091000a 0x154c4bc803f003e 0x25c29b841f148e)) (q (w 0xc28e80ad00da 0x1b439b806d0e76 0x1f943bd8250800b 0x1cec16a803f1686) (w 0x33145be82730c02 0x198400c801d0cd6 0x1b405685930b2e 0x25e400280230006)))) (q (q (q (w 0x68a00ec51d0aa6 0x1bfc04c80950962 0x1f7c1cd81810daa 0x2fdc24f85010c02) (w 0x21c40e885ef09b6 0x1eec003874f0ed2 0x24401f87530f9e 0x7e1c4835c800f)) (q (w 0x107c0368a47000d 0x7429b84210cc2 0x2b428e85530006 0x140118979018e) (w 0x1b439b806d0e76 0x105422583028007 0x1e01581a0800b 0x2284434401d8c46))) (q (q (w 0xd5a011c8ef1092 0x32d2036c21b0772 0x2b3a04ac6050d3e 0x50c44740978706) (w 0x2ae0a187f88133 0x256c3c386f5145d 0x175c08240b591ae 0x232c31485a90b72)) (q (w 0x1b0205dc73d00e6 0x3942cf40c789da 0x20c458c886e81cb 0x3ee323861a81eb) (w 0xe241058a9f07f1 0x1a34120410580e6 0x3ee30280fa8243 0xaca09cc07312f5)))))) (q (q (q (q (q (w 0x1cc461413b80e6 0x5fe039885682eb 0x2a3a0c0c0731455 0x1cc520418380e6) (w 0x65e0398aba832b 0x2be20ccc0731129 0x1cc48b419b80e6 0x68e0398b208343)) (q (w 0xba2006c0730019 0x1cc4f341b580e6 0x6ee039831e836f 0x4a008c0730021) (w 0x1cc489401380e6 0x7360398908837f 0x2f320e7c073120d 0x1cc56141db80e6))) (q (q (w 0x80e0398ab483e3 0x2ec2108c073166d 0x1cc1e8421d80e6 0x92e0398a908457) (w 0x2782135c0731025 0x1cc51c426f80e6 0xa8e0398a50853f 0x28d212ac07304a9)) (q (w 0x99c001407380e6 0xa9e39b89688007 0xab6437833d134d 0x32ea04cc13d0131) (w 0xace19e83d9158e 0xade0fe820b10bd 0x14ea15cc00d1151 0x4c3fc40e581ca)))) (q (q (q (w 0x4c00887fe857b 0x2b441642bf801a 0x1cdc42440ad8006 0x23b40fa88668583) (w 0xb1639a89508587 0xb5612c864f1201 0x20c416bc0f30a71 0xe045d742d9917e)) (q (w 0x1eaa16fc20505bb 0xb9644282e387be 0x1964509813907ed 0xfe2174c3250116) (w 0xbbe1ff83190272 0x196463e43038416 0x7ec42543058116 0xae205bc0b710be))) (q (q (w 0x1872183c0130022 0xc2e32a82310d06 0x1fe2186c0f7056d 0x1a0c30f430f8e6a) (w 0xfd218fc6550462 0xcfc135433b84d6 0x1bc41ae836102ea 0x21b40fb82ee82eb)) (q (w 0x8444e8434b871a 0x1f8a172c2e50423 0xbba1a6c00d0026 0x10fa1a7c38d13f6) (w 0x70c17643598de2 0x4ec1a183a506e2 0xdf405641c380e6 0x4415e42ed86fe))))) (q (q (q (q (w 0x15c444442bd801a 0x20f407988ca86d7 0x112416a8962871f 0xccc36a43958886) (w 0xe662258556872f 0x20ba182c5710609 0xe6e524882701ee 0x2f821cec73d1175)) (q (w 0x20c3f1439f8cb2 0xea639c88e28747 0x8b411980990335 0xeb64e987108133) (w 0xebe045857102f1 0x30021d8c1311721 0x1d2419b8353074e 0xe9e29d84210c02))) (q (q (w 0xede41382df1061 0x4c41ddc1cb02bd 0x213c45088a4877f 0x82c0ff88528783) (w 0x26e460c88dc878f 0xe6609b83988793 0x20c21e5ca651601 0x2c0415641eb83d6)) (q (w 0x1aba156c9790252 0x1b7415482590d76 0x29d41b980731536 0x235c2f283d9038a) (w 0x147415682d910da 0xb62156c737015a 0x2b428e82ed0702 0x2f1c1d689d0879b)))) (q (q (q (w 0xab21d6c35911de 0x1cdc0f583cd14fe 0xbbc3d142ad8e7e 0xfb65f188ee87a3) (w 0x2a9a1e8c33d07a1 0xbbc16c43ef9602 0x14741e681eb07a2 0x1cfc39b82ad015a)) (q (w 0x55c06783ac83d7 0x2c040fa8acf04ae 0x26644778869067a 0x16542c480ad0aa2) (w 0x302c35742ad8b2e 0x13c436e8311064a 0xf6453a899107ee 0x2b415688bf11ae))) (q (q (w 0xab60f585950b12 0xf361768381117d 0x16542c4899907d9 0xf4417788be87a3) (w 0x7ac05683cd055a 0xc640e141eb8e7e 0x70e1ec83f70622 0xbbc2a888490e06)) (q (w 0xb6439b82d71362 0xd2405680030a3a 0x70e0e18bae855b 0x20c442482d98e06) (w 0x7d40d188628623 0x23b2161c9a10586 0x1cec16188e70346 0x59402c801b144e))))))))) (q (q (q (q (q (q (q (q (w 0x147409981310392 0xdcc1a1833a8587 0x84513433b87b2 0xccc12c8a6311ce) (w 0xcec4378aa71346 0x4cc10a853b0586 0x3cc4bc81290262 0x2b428e85510622)) (q (w 0x164c2cb85950b16 0x239a161c1eb055a 0x26a43288421144e 0x204219dc8dd0a3a) (w 0x164044816503d2 0xe0446e833b0912 0x154c20980050886 0x4cc09682150a76))) (q (q (w 0xb0c4d8897901e6 0x1474156858b0b26 0x15442ba80ad0006 0x1cfc0f585e90a62) (w 0x228c1e588a483d7 0x305c42842ad8006 0x56441483ad11aa 0xb9407a42c38e76)) (q (w 0xd2c45f40f582b2 0x3d60ac8b4f01ea 0x235c5e382e918b5 0xba61ec89d085cb) (w 0x81c172817511aa 0xd6445f41758e76 0x5d417742e591de 0xb0c17281d10bde)))) (q (q (q (w 0xab400189b101ba 0x3d429c81590e6e 0x26c428e87370e76 0x3d615681590006) (w 0x20a416189d905dd 0x16242ca859702b2 0xc4d882ad01ea 0xba443340f582b2)) (q (w 0xb0e0fe82ee82eb 0x15ca0bac73b02ea 0x5cc0bb80470746 0x28dc06e884f03fa) (w 0x1ddc1bb83450a72 0x154429888a507b2 0xc4d885e90a3a 0x28dc0ba42e582b2))) (q (q (w 0x13c42f342e98a3a 0x1c44039433b94ea 0xd2e4b788dc80e7 0xd9a1d1c51d0cb2) (w 0x1ca44fa83ad8b62 0x14441b343cb8d0e 0x79443788110bbe 0x17bc1e5885303a2)) (q (w 0x285436184f709d2 0x1a1c52c88e70746 0x23bc4768073063a 0xb9439b873b05d2) (w 0xc4d889790252 0x26c40ba41e582b2 0x5d600183c102b2 0x1222172cb4111d9))))) (q (q (q (q (w 0xb9403942e98cb2 0x5d4477873b14ca 0x16242ca85970782 0xc4d880f503ca) (w 0x2e436a40f582b2 0xd9a05cc7530c1a 0x2e20bac5df0bca 0x14ec1aa835314de)) (q (w 0x3d607a81ea8173 0x3400980110029 0x2bcc1a1807483cb 0x1a5c35388b50276) (w 0x22cc388869d157e 0x3d203ac9c91682 0xedc41e40f58e7e 0xb9651f871083d7))) (q (q (w 0x20c4094833d07dd 0x20ba1d1c1291602 0x25e41d183cb87d6 0xe8e05683cd01ea) (w 0x239c28e83af0695 0xd2e580833d17fe 0xd2c08081110fed 0x182c580825711c6)) (q (w 0xab419e89790252 0x22fa1a5c003131e 0xe8c1a582ad069e 0x4c442442ad81ea) (w 0x269c1ac834b910e 0x25e46438129067a 0xab4056851d0e72 0x269c4cc834a869f)))) (q (q (q (w 0x1ce44bc8129067a 0xd2e156834f0b12 0x3d41a583f1105d 0x25e417683ca8697) (w 0xd7a1a5c0f50696 0x1bc41c5833d0132 0x177c2f28c648133 0x22c404c8950869f)) (q (w 0xd6458d40998006 0x443f143a389be 0x175c2e685b90202 0x1bc44cc83611736) (w 0xf2e00188bd067a 0xe5658b8395124d 0xebc28e83a30a6d 0xe8e094800313d6))) (q (q (w 0x95c3fd814b0ff1 0x1cf419e819b06ea 0xf2c1d181010222 0x25e4094800313d6) (w 0xab41a587390132 0x291c05d419b81ea 0x2ee46288d70a3a 0x4a405d8c87075d)) (q (w 0x228c28e89eb12f2 0x1ce40cd88cb0006 0x2ee07a82ad0696 0x66e00189991179) (w 0x1b1a1d1caeb15e5 0x1fe21e5c5130cb2 0x2bf44b143cd84ae 0x1e44493824904b2)))))) (q (q (q (q (q (w 0x66a05ac159016a 0x66c1d780b506b2 0x2644bc81290b12 0x3d415687390176) (w 0x266001834b13d6 0x4444cc83cd0f21 0x25e409480990202 0x1ce405d85890336)) (q (w 0x39204cc2ad0696 0x164428e8445000a 0x1cc5a084e0816b 0x235c00188a313d6) (w 0x162404c89790252 0xab41a587390176 0x1d24261898c8133 0x1134010899107ea))) (q (q (w 0xccc36e894906aa 0x1cc4d382590632 0x23f447183811536 0xb5c2c480031162) (w 0x21ec1f3851d0a76 0x39601080a88177 0x25241aa80b90892 0x268c4d382590666)) (q (w 0x66e28e853b11fa 0xde44a383330171 0xa0e47e82830cae 0x2240b281e71039) (w 0x104c141848900b2 0x24344a341e78a76 0x247422484191292 0x1ce40cd81e70507)))) (q (q (q (w 0x21ec22183e70176 0x4cc096853b0aa6 0xb5c4bc81290262 0x14c42ba883d071e) (w 0x2641a4851d0aa2 0x2ee07a80031162 0x1cc0cdc31907ed 0x22c4471838d07b2)) (q (w 0x84a0f3ca650006 0x291c632891d0cb2 0x27d44a385890b62 0x253c56a8b41063a) (w 0x147407b885f0e7a 0xe1409480730e06 0x1caa156c0031162 0x179436e8c650d1e))) (q (q (w 0x1c0c43d89a70bbe 0x16241c2812900e6 0xd5405c80e485af 0x309a072c53b0a72) (w 0xe9c4a3834b8dda 0x113431886990f12 0x2ffc1ba89490492 0x39419986d1066a)) (q (w 0x23f42368b41129e 0x4a403982b50e06 0x4d425e8589070a 0xab429c853b05ae) (w 0x154c01f873912a2 0x25e400188b10a3a 0x26407a80bb03ce 0x22c4156853b0506))))) (q (q (q (q (w 0x1ce44a884430006 0x79c4bc851d0aa6 0x2ee07a80990176 0x79e07980f7076d) (w 0xd5438a860d0da9 0x1dcc553428386a6 0x840cf42ad8252 0x10141a983550506)) (q (w 0xa0e1c08670833f 0x4c40cf8333055a 0x3d4586858f03d6 0x14744bc853b0a72) (w 0x26405d80ad03ce 0x21bc05b82dc833f 0x7ae0f581310bb6 0xab405a833301c9))) (q (q (w 0x14e401f8405025a 0x79c2a883110a3a 0x26c4098828283cf 0xc0cf81eb03ce) (w 0x2ec056897901ea 0x67e28e85530132 0x17344de86851421 0x2d0450841e78bae)) (q (w 0x16f40f3872883d7 0xd24079839b1092 0x2640cf87390176 0x964318884083cf) (w 0x1a741bc86970492 0x7ac36883330e22 0x2e43c2883e83d7 0x212429c8589042a)))) (q (q (q (w 0x2ec42481e103d6 0x1ce401f8129015a 0x14e42c489790aa6 0x2640cf851d03ce) (w 0x2c6c48689628173 0x964318887e83c3 0x1a741bc86970492 0x7ae36883330e22)) (q (w 0x3940f5868714f9 0x24340ce41eb842a 0x7ac224841910fe 0x2b447585db0e52) (w 0x1ce401f84430252 0x14e42c4853b0aa6 0x25e409681310a3a 0x2ec0cf81e70172))) (q (q (w 0x2372056c0f50132 0x228443140b985ba 0x291c134890d11ce 0x111422587490986) (w 0x24428e84430892 0xdbc05c855302b2 0xc28e89af0782 0xf1c07c80e701ba)) (q (w 0x2ec056809901ee 0x39e1a28bfe8173 0x1ca096cbf911ed 0xd9c09687291926) (w 0xa3c42985d70b9a 0xf044d78023175e 0x2e4096c3c702b2 0x3d400180dd01ee))))))) (q (q (q (q (q (q (w 0x2e605680bb0132 0x2a94209831f15e1 0xf0416e851d0a76 0xc641fe419d878e) (w 0x11b40ce419f87b2 0x2994039819f0792 0xc4d783c70782 0x26407a851d161a)) (q (w 0x67605c80ad0176 0xd9c394868f00e5 0x42c2eb85cd11ee 0x8c5d7828f10a6) (w 0x5641e3812d0782 0x320c4524023935e 0x17e4242410b935e 0x4b4209853a825b))) (q (q (w 0xcc2096c5710116 0x2e9c54081a30ca2 0x22c1d78125025a 0x26bc28e85510a62) (w 0x49610582090006 0x14e455285890695 0x29940398125025b 0x147410588ef0e06)) (q (w 0x496001810b135e 0xf24381846d0259 0x4a4039819f11de 0x64c085812512f2) (w 0xc28e89af0046 0xd2407a80b9033a 0x8e05680bb0132 0x16f403ac0750739)))) (q (q (q (w 0x219a05cc8bd109e 0x112439e886305aa 0x7fc4f683af10b2 0x324c394410b8886) (w 0x2ffc43141258b7a 0x216400a8449068a 0x5cc0408395024a 0xdac1c2889300e6)) (q (w 0x4a400180b90216 0x2e607b80dd0e72 0x193c34f831d0d85 0x147405c85528217) (w 0x2ec056802312f2 0xc0405e40b98132 0x1c426d84e30f1a 0x2a43ac87c102b6))) (q (q (w 0x843a3874f0e92 0x164405a833506ae 0x203409a8c070766 0xfc04889a5109e) (w 0x147429d8539097a 0x27241828a4a80e3 0x1624434873d10ce 0x147429d84130a72)) (q (w 0xc1440b40b583fe 0xfcc39e83011046 0x2a40ad878d0372 0x14010874f0e92) (w 0xcdc19a83570eda 0x2d460383b30b22 0x7240ff820900e2 0xfc0ac80910006))))) (q (q (q (q (w 0x14ec20985390e72 0x441a640718a3a 0x16240948074816b 0xc45e80b90a72) (w 0x8c4bc851d0e72 0x15c41c2817a80eb 0x4a417d80bd8116 0x314c6108926825b)) (q (w 0x3fc0d6417382b2 0x1ca409282cf0b9a 0x394199837307c6 0x24409681b3026a) (w 0x5cc1c2807302b2 0x4a428e85390b12 0x39609480bd10b2 0x254a07fc58910f9))) (q (q (w 0xe145ff87270dda 0x26c36a83330e06 0x78407f81350e9e 0x106420d87970af6) (w 0x3942368449088a 0x110c09481590122 0x14e425e8589007e 0x248204dc51d0a76)) (q (w 0x1f04226838517fe 0x140108749017a 0x1644199833706ae 0x1d404d8c070766) (w 0x4a40ac809100e2 0x25e42a98739007e 0x12f407a80bb015a 0x147405c853b0a72)))) (q (q (q (w 0xdc2002c0990046 0x2e744a8402184b2 0x196442a83ca8047 0xe9409d4071864a) (w 0x195c135829880eb 0x322a04cc2350c32 0x7c41fd409b8ae2 0x964318895c815b)) (q (w 0x2e633386650492 0x19a436a89811582 0x52c4b240bb8cce 0x1c4439c873d12d2) (w 0xcf4567837111d2 0xc45b82ed0172 0x2ea05ec00511a2 0x22dc3338669072e))) (q (q (w 0x2ee002851d0006 0x3cc0ea873f03dd 0x27c41c0884311d2 0x1445b80bd0176) (w 0x10b424240038006 0x121a05dc509000b 0x14642fe40bd88d6 0x20403b87f881cb)) (q (w 0x18740188aee80ef 0x10ac30f40f58c42 0x16042e340ff8d02 0x4b63258c80824b) (w 0x17f20b9c381192d 0x142c364419d8a1e 0x6b634186c8833f 0x2ba0dcc38105b1)))))) (q (q (q (q (q (w 0x17141d640898112 0x78627f8ae4815f 0x79e30082210c21 0x1cca0f5cc290271) (w 0x294a0f7c70309e2 0x7a4624426983d2 0x9dc3bf82fe8507 0x1d2c65d428f9282)) (q (w 0x1b448142b586e2 0xb5650188da80db 0x26ec1fc82c90271 0x1aba16bc1fd143a) (w 0x1a1c09c42d985e2 0xbee0fd886a85db 0xbfe55f82ed1375 0x1bb430d81210c41))) (q (q (w 0x2afc17686c28243 0x1882176c21d0d3e 0x1b22180c433047e 0x7c4215829f0a0a) (w 0xa7e30e861b0e0a 0xa7a14bc26b052d 0x1bb456a888b0dbe 0x1aac31f429f8cfe)) (q (w 0x4e409e817e860b 0xad436e86ba8623 0xbac357433187b2 0x7dc0a08af68697) (w 0xbb632682ec8283 0x2f4214fc653053d 0xdec19e83d915da 0x85419b80a8869b)))) (q (q (q (w 0x85634280b48153 0x1fc21acc1c907f5 0xdae009800d0022 0x2722108c3870421) (w 0x222c0f8436f8b12 0x42e343810a872b 0x95609d82550609 0xfca182c6a108ad)) (q (w 0x177c0864397878a 0x1a2c2e287228737 0xe9e02d8162873b 0xd6a1d6c68f0e51) (w 0x16140c843af8d56 0x3642c3852e876f 0xd0c51883a501b3 0xf162b08c028783))) (q (q (w 0x2d4a07fc65301fd 0x159465b43c9870a 0xc0637a83008797 0xe72182c64d0609) (w 0x101c594439d8dda 0xaee15d8632879b 0x2a1a1e8c5231825 0xe1c04c43e38806)) (q (w 0xbbe1c382ee8133 0xb0a1f5c2050405 0x176c1a742c3871a 0xace1bd82b2869f) (w 0xc421f6c3811389 0xe040e143118706 0xfbe1248aac8387 0xfc6392847707fd))))) (q (q (q (q (w 0x26aa1fac6e306f1 0x2d244dd44058ca6 0x105610f8354880f 0x17340df80130571) (w 0x17345ac41bf8bae 0x106e37383728573 0x42e55f810b0e21 0x107e3788b3f0275)) (q (w 0x44009800d0821 0x1b9c1a18254884b 0x95612c871106e2 0x10ce39e873f129d) (w 0x10fe2d685bf0169 0x1136083852b13d1 0x151a229c3d903dd 0x115e21c8a77005e))) (q (q (w 0x6de1fd8315036d 0x256218ac6ef1321 0xde2237c8d511b6 0x87c4a044778666) (w 0x16a42dc861688f7 0x18143248a2088ff 0x1044206890e8923 0x9de18482768927)) (q (w 0x10d400880130815 0x103c2a644398872 0x29c09c81b68933 0xe9a053c1b11926) (w 0x29c33b41b78266 0x170c10288210e4e 0x16b42df8306814f 0x1d2409b8a88874f)))) (q (q (q (w 0xe1409e80e6826f 0x127e06e854681cf 0x12de47f871306ad 0x327a0bfc13902fd) (w 0x31e460f443d887a 0x1bbc33f842f0ca6 0xcec2d68726897b 0x1c0c37783d90983)) (q (w 0x2dfa261c5e90aa2 0x2e52267c357066e 0x151226cc2211676 0x137e37785ad0a52) (w 0x1fea271c2f10971 0x7dc5fa44e98206 0x12e40e289f689db 0x7161ef82dd0702))) (q (q (w 0x11ba277c3b1108d 0x16fc4c186730d16 0x22140e2839b1176 0x219c075834909de) (w 0x71642388ed17a6 0xe6e07581e302bd 0x11be43f83b110c5 0x17945c185df0169)) (q (w 0x2b542d689e489df 0x2e0c38186ef1322 0x5d65c1817489ff 0xfda280c5ad0629) (w 0xdc228ac325071a 0x1b3c2a9451d8dd2 0x8845ca82be8a6b 0x26ec27f85ad0ce6)))))))) (q (q (q (q (q (w 0x17945c186ef1322 0xb8c0e142bf89de 0x70e15f87030aa2 0xfa40e184ed0389) (w 0x16b42df8b588387 0x70c17f899103de 0x1bbc39d84c307be 0xd9c352869c8387)) (q (w 0x26ec39386870b5a 0x23b45c187030dde 0x70e0e1873f0e76 0x716192838707ed) (w 0xcec35385ad083d 0x23b40a587110d3a 0x17a42a884c3117e 0x52e39d873f0386))) (q (q (w 0x16b418382110699 0x2e0c17f85e51322 0x16fc08642bf8dde 0xafc46a89990b5a) (w 0xe1c116835e821b 0x1cec0e1810c857f 0x5d4476410d8296 0x1cfc39d814b021a)) (q (w 0x52e1a18b32821b 0x5d638186ef0981 0x44207811f0a99 0x1a2c21c8013001a) (w 0x1c440ba41c38dde 0x26ec3438b83069e 0x5d608686ef0aa2 0x2d2171c06b188d)))) (q (q (q (w 0x1074309433b8b9a 0x16fc632435f8446 0x2fa421e441d8b5a 0x5d220fc5b50dde) (w 0x114c20e41759412 0x5d421988e3062a 0x1b3c58f410d821a 0xc5634b817592de)) (q (w 0x22fa086ca090219 0x33c08f443d89c2 0xafc3488bde8983 0x1bbc2da87270dc6) (w 0x107c56e85448987 0x16d437787270dc2 0x70c62a8c9e883f 0x70e2da86ef0872))) (q (q (w 0x1b841ce8011081d 0x70c64f844d12ce 0x22b20e1c5b50872 0xd34463439d89b2) (w 0xc17f892f073a 0x2afc497439d821a 0x19cc3438b95137e 0x2cc434b8a6a889b)) (q (w 0x24bc34f8a6a89c3 0x434001839d09c2 0x6f61c081bc873b 0x24d41ce84e1864a) (w 0x43439f873b11be 0x24b448c892b0006 0x185a1cec003021a 0x1c8c34284ed8b9a))))) (q (q (q (q (w 0x13be2eb847f0e06 0x24bc27fca031729 0x272c11085d708fe 0x24b4456839d09de) (w 0x1a7229dc003021a 0x11fc29d869f1682 0x434001839d0bae 0x154c238828e8a77)) (q (w 0x4ec36783910732 0x19cc34788fb0c22 0x88449786ab0e52 0x185c34b88c71662) (w 0x173453a88771332 0x114c1ec85db08fe 0x14ec49a873d11be 0x24641ce8931115a))) (q (q (w 0xa3e0868003125a 0x1734362850f0c2d 0x1a5c34e8687063a 0x42c2eb892f1662) (w 0x231a1ccc10d0006 0x11fc41c89990762 0x114c43b89fd10b6 0x237c2ed82dd05be)) (q (w 0xa3c1cc89350e7a 0xc086892d1232 0x2642147c39d0bd2 0xa821ccc5d708fe) (w 0x317c49a42a181ba 0xc086828f0e76 0xe76001810d1256 0xe7414786ed0731)))) (q (q (q (w 0xc0a147c10d0006 0x4a41344303871a 0x7e4124881906f2 0x20e439481ed15e6) (w 0x8841c186dd089a 0x231c198869709b2 0x114c1ec834d14ea 0x1cec49a82ed125e)) (q (w 0x22b4495828f0aa2 0x9a6001810d125a 0x24ac39d829f1269 0x434001828f04d2) (w 0x434001892b02a2 0x1cec270893484d3 0xc08682691256 0xc086892b02a2))) (q (q (w 0x1ca4342861682a3 0x114c134c47f0b9a 0xa7e0a88003021a 0x266c1058ab909d9) (w 0xa82176c5e908da 0xec442d82d5040a 0x21dc4cc8839118e 0x114c2ed847f05da)) (w 0x544456828f125a 0xa7e0868003053e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,65289669028073076425818245),(3,98967322140813),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(14,604186074244249544311061151885),(15,869294244891926676),(16,1040435979876712617),(17,8265010639265697071200),(22,8412530502476195242009),(30,56631627014151),(43,7181475908),(54,2150098844208105591414070947512326),(55,178283314408939000453610389508),(56,40047658884367738124248332023035863209),(57,101166613864598),(58,9224227818652189425818),(59,9297920205609078169724),(62,70124486732194071404748933),(63,7969916788280344584325),(67,968378385838686361),(68,315820256148460409418912161107197832716433),(72,548888),(74,132506655170726),(75,106114818818201),(76,8449514115399096279176),(77,8301940157860208124039),(81,66498484023084433015996549),(83,76473561115160292661371028),(84,2028451434957481429006789376000004),(85,9297848146915528573052),(86,1085473625820577952),(87,9335047910077265846336),(88,113260906021007),(90,981897982156013608),(91,869283245211238428),(92,11342766187),(93,68010047270111171421732997),(94,4706088545150464936051577227116678),(99,8892393620597372477639),(100,5111771402567281864138860839272596),(101,139101174407332),(102,134152566546580),(108,117661972979867),(111,9003002018100078477460),(114,8892344074404938121361),(115,127004935659667),(122,604184865318429938479321612437),(125,9003096605238333579460),(126,207993875794555023565875363844),(127,1085493418036633764),(130,1013416031178399892),(133,139104396042409),(134,16980287575),(142,7859141737249454235781),(144,626467786025566774630070681732),(145,954862087519273109),(146,1008927826794610844),(147,69823878703367138647023751),(150,8523427187534893187208),(155,119989097659019829813854212),(156,12953575596),(157,12483674284),(160,869295894897615001),(165,1139544861311647931),(168,16980377687),(173,454899300049461268),(174,138550545489972),(185,106114214838422),(186,60480052453449),(191,1040437629144105110),(192,623995533130310267332200071364),(193,1139536612759634080),(194,8892344070555641061533),(202,76171219038349435975893196),(203,1085473625417711775),(204,132504104640672),(205,869299194036592809),(206,8892344074404938490016),(207,8892393620597171101872),(208,101167016542358),(209,1085494516138713224),(212,8301958157414907936913),(214,8892375604549595300013),(215,66498963696980992978034821),(218,76472970675218802156044448),(219,391835709717291015),(220,1139528366422302872),(221,106115355779217),(222,12953452713),(223,123708749807668),(224,139104597287117),(225,5132016674271986428058218142269592),(226,1085473625820537001),(230,132507124637873),(231,9335178533707510620334),(234,391848903789715476),(237,1139543209829400757),(238,711647912471830561),(240,436889300593090577),(242,981897982155915292),(243,486445391383273513),(245,139103590424767),(246,1008927826928844958),(247,16980238526),(248,132504104681649),(249,105565196886068),(252,132504104460433),(257,132504104665248),(264,1139543209829376169),(265,1085495067438293168),(266,76473450488741795584081960),(267,16980492481),(270,132506654875825),(276,88255311515560969450618884),(277,8043748802220925706372),(286,8707908163811694452869),(291,1085494517548261569),(293,123708011643025),(294,463926292795170823),(295,32038674249289998237229062),(296,1324114368627269638),(298,1044962119492403369),(308,9335137992516516298836),(309,106115355779241),(310,360328107062009881),(311,1013429776953188487),(315,292756518183510024),(319,328789163828871193),(321,436871705521192977),(323,1031441426146336915),(327,16980181079),(331,70124818818631641123307656),(334,104466155503782),(335,1139536063003689047),(337,76171219011327288455594156),(338,106114013405334),(339,16912310369),(342,6789203507691837923351),(344,972895731106242695),(345,1035934029315375264),(346,8486371573100430377128),(347,869283249036984348),(348,1080987619453141104),(349,37480832969660160073408558),(350,1135026966690889852),(351,9002880402216092803241),(352,138548666441752),(353,106114214764697),(354,138553498411104),(362,9335043348743948935188),(363,9335151485721332916377),(364,1080995317645164711),(366,12953395360),(367,123708011520157),(369,3210062267335139647513),(370,1085498367650955455),(372,72845750530553640209686664),(375,106115020169376),(381,8301904120267162320926),(382,14610298719827592028177),(383,1139544862318452929),(384,8560320698774204096645),(385,123708011520153),(386,1085494518957596873),(387,981897982156111924),(389,9003096601389706879145),(390,58336611337101117405700117),(391,1134987379439861873),(392,1040437628338643091),(394,131398552445001),(399,1085493417432424617),(405,106114684543129),(406,255045269358210324930184134660),(413,1013423179547607080),(421,1080995317645164721),(423,13691510880),(428,106115624206369),(429,1071984270167023791),(430,101167217803412),(431,454917443333464069),(433,83015275585556),(435,981897982156210240),(436,454896551270432809),(437,981897982156275784),(439,139104396025949),(455,8264952076524132671509),(457,72846340934460285912662212),(458,1139543212245393585),(459,860223266982592544),(460,1139544861244555348),(461,436878302859436054),(463,8892393616748611764393),(465,1126004367360303142),(467,9335047913926496256052),(468,123158188236896),(470,139102986543277),(471,127558852845743),(472,391842306719981593),(474,8892402629996791070865),(475,102265185853586),(477,139627533044989972),(479,391830211957825556),(480,75566866754953471438864571),(481,869295895098876039),(482,1139534415213011077),(483,1013398437112578076),(484,1044928033289609351),(485,7933059319581075726472),(486,32039670540121858879045636),(488,50033617788953),(490,56631426015279),(493,60480052568134),(497,30225949719762040749342724),(498,127006546526383),(501,1085491218207932573),(502,132504104542368),(503,91816133845065),(504,5132068673496845767976742559350944),(506,138001461330070),(512,80273342496835),(514,76473561187226685007274180),(515,139105000128717),(516,98966717595700),(517,108311694327940),(518,109411205955716),(519,116008275722372),(520,124804368744580),(522,238718270792957957),(525,124807321944214),(526,9335061429123894853728),(527,9335079445721628975304),(529,11953868503918762827780),(530,124809201172684),(531,15052993570294320373764),(537,16107962433),(540,1031444175731146949),(541,954875284611965060),(542,131954281709620),(543,9335047913926496157736),(544,1026937276964839556),(552,12027664488512367419398),(553,16980238529),(555,70126147164368727669645445),(563,963883583378350214),(564,1035941177416278150),(565,1035945575865442438),(567,69519064501586092565635097),(569,97868078956694),(571,104464745938995),(573,88859811116179601865359365),(574,8707894637619850805385),(575,9335065932723455115348),(584,1040457422299799716),(585,8560329674633686073476),(587,1085495069049110703),(588,604181237950540141056274514052),(589,9335043411426850447508),(590,1044962122311188615),(591,990910679573102613),(593,112709740839044),(595,8781690634858912858263),(596,113809252466820),(598,3394583752918373408805),(599,120406322233476),(600,55531914371117),(601,990910129817165977),(603,544758907138594382882588139556),(604,1139542662556663982),(605,16913006689),(606,76473450452711899523522708),(608,6641530511650326749316),(609,5132043909859803312036522180911273),(615,1703910595355922367403968960954374),(622,56631426162767),(623,1139531116745236676),(624,16174817449),(625,9335133496614678151335),(628,72543408178985816348983408),(631,9335151512112363896916),(633,4401797920247911455337558224027788),(638,69822882502617717389164677),(639,1139531658916831268),(640,16980336853),(646,9298244508218461790415),(650,1085473625820438681),(654,116011228922022),(655,53332421550148),(663,981902380739747986),(666,6644490310),(675,990910679573102740),(679,586853704731496090487578239174),(702,8302025743848535761049),(716,117110337872019),(721,7969862722541807911060),(722,106115624247446),(740,981902380337037398),(762,64987179224159200287596694),(765,454910297179234340),(769,1040449724912705683),(771,15436906723),(779,981901280825409620),(780,1031430430090764457),(783,1062977070777794724),(786,1085494515803168934),(795,495452589698654246),(797,131404995559591),(801,454910297112125460),(813,216195324518277137),(822,391830761847857172),(823,1012666085185398941849200246788),(826,8892344074403931488409),(827,9261364524271848161428),(829,13429788193594314162220),(841,1135039063399170220),(842,1135037413527748780),(849,972895731106521223),(852,1040455772629680294),(855,1080995317645164718),(861,9335151512110216233144),(896,869295895300268182),(904,1564844),(916,16980476124),(918,9002880402216092672153),(929,1751936540138848260),(930,436895898602283028),(931,1769950938648330244),(932,1787965337157812228),(933,106115221545127),(934,1751958533056086060),(935,1823994134176776196),(937,1842008532686258180),(938,486444291267928132),(945,869295895099048086),(946,65289927187903518518485139),(947,118210385412126),(949,105565196656692),(951,16980476083),(955,106114818711702),(959,3252519),(960,134703127666838),(967,65289853509026811628535944),(970,14499618272979467206722),(979,8486371573100229017768),(982,436892599463755784),(983,8892344074403931463833),(988,138552894521374),(991,8892362091552025682056),(992,14610298737421724516418),(996,108312969494662),(1006,1139510222869659781),(1008,80273342496875),(1011,1026900988382969956),(1016,900800198816596040),(1017,954843394345042004),(1019,864771401797632064),(1020,1134987379439861884),(1021,1080944183911415920),(1022,963850593599782998),(1026,76468284715779237832204329),(1027,711654512695975969),(1028,8523413684433733386406),(1034,657604719426961424),(1040,139104060448925),(1045,8892344074404737130656),(1049,292763115253374996),(1050,684627416702812184),(1062,8449622216635707965641),(1066,591805464962424588981524570308),(1081,711649014467035166),(1095,1008886589873487968),(1096,8892362086054467592393),(1102,8523364151435908554902),(1103,9335079442970702160040),(1107,132506655170758),(1108,810728206269186100),(1133,486444288650321940),(1145,1134992872366907445),(1147,864775251229179968),(1151,454900949786730537),(1152,1085495069048881318),(1153,2150098844208105591415721020260358),(1158,127008962560169),(1195,15089828501747556081668),(1203,8449599696438547423365),(1209,104465954152598),(1210,9335097462319832539309),(1211,828761848581169285),(1214,56630687899670),(1215,923346236043640980),(1218,7969952822025367494789),(1219,270245118056046617),(1220,47833453682713),(1221,8744711522236567945300),(1222,9297884160865784561694),(1224,16980541660),(1225,8117540287063797440665),(1227,8006643616846426308648),(1228,16980345013),(1230,977365238222078024),(1231,137455128600766),(1234,123706332741662),(1238,73753182891143743537709225),(1239,101715093749800),(1240,101709120864280),(1241,123708011643037),(1242,436895897662758932),(1243,73752777004220180550230217),(1245,16980541676),(1246,981897982155882520),(1248,454903699236519941),(1249,8117540287063462060180),(1252,139104396026076),(1253,139104663273524),(1255,56631627382820),(1256,1085473625820561577),(1258,139104999932117),(1261,117110941851805),(1263,8265100717857529208985),(1268,9335025395928627650708),(1273,139104395952333),(1274,139104395829405),(1275,855785096015585430),(1277,6641553030194527731764),(1279,7895931627206777421888),(1280,725165861937872960),(1282,7969961822626411495574),(1283,46733808001044),(1285,8486403092793753395252),(1286,14942159953224739758086),(1287,8892402627796627202245),(1289,8560158544446727987336),(1291,7969862734086948462728),(1293,72845197092194933510815880),(1294,869295894964707481),(1295,7969952819276588228756),(1296,8560320698775009566884),(1297,45633759518740),(1298,900803498021822473),(1300,2150190453584585897409895756611588),(1303,134152768102548),(1304,1126034062429536443),(1305,454892702644117542),(1307,436895898602479645),(1309,8412616123095850721344),(1310,72846562326915467196104877),(1311,1085498367650955437),(1313,16845750444),(1314,391830761847857160),(1316,810733700538114069),(1318,414377898519330836),(1319,106114617499808),(1321,184665178586136593),(1322,328801260268757017),(1324,1085497268071956649),(1326,134152566677668),(1331,1085494517548261552),(1333,16443621569),(1334,71939609680750471044972631),(1335,454892702778163205),(1336,3579060203602160377881),(1337,137451705688218),(1338,16980492478),(1339,8560320698775009263749),(1340,238708374114467845),(1341,3726571094801937383449),(1345,463893304023654407),(1348,14647106647829568995332),(1349,1085498367650930864),(1350,328789163828887577),(1353,73751264213560905203613829),(1356,963857191877664901),(1358,118761685827731),(1361,7822131103828367581207),(1364,9003038031501988372648),(1365,569517707998579925212902785177),(1367,1031442526463664276),(1368,604180027954741832651149353093),(1369,91816603738210),(1371,8302025743848334500000),(1374,69520245219349387025907865),(1375,139104396042430),(1378,7969822190145161576581),(1382,9224227823600260079773),(1383,106115221569702),(1384,101167217582213),(1385,131951596904472),(1386,139105000104165),(1387,131956428742752),(1388,8855401035659521876039),(1389,463918595878494230),(1390,16980222149),(1391,7969952822025031950489),(1392,1071983718196297894),(1393,968391031027835033),(1395,47833453633555),(1396,8449437547608159715461),(1397,16778772591),(1401,60480052568102),(1405,56631627399206),(1406,463926292795432998),(1407,436899746691997728),(1408,12953493654),(1409,130854635815084),(1412,463918595274121235),(1413,131953475952692),(1415,15973466291),(1416,1071984270167023814),(1417,73752444949314401467441285),(1419,16913399873),(1421,9298185943824139460677),(1425,810732055700734004),(1426,134702926594214),(1427,1098979476296319109),(1429,436895895045480456),(1430,1080994217999442085),(1431,382843355748802580),(1432,495452590638293065),(1433,1139544861311647922),(1434,130618134431408136),(1438,134153372082340),(1440,139104395952301),(1441,13429788193594314162225),(1442,1139548161054744749),(1443,65289669037080275546341511),(1445,1139528917520589001),(1448,47834258939923),(1452,1080983771162443888),(1454,134702322122836),(1456,328785314934104086),(1458,76473413523137769741950997),(1459,454889953395154949),(1460,73752444949314404689027219),(1461,1135030266232406172),(1465,76170185763930494244798588),(1466,106114684543133),(1467,81915763957782),(1468,307042983687519092713074475052),(1469,137455128264879),(1471,25390246441303524251942918),(1472,134153372082324),(1473,139104395894989),(1476,328785315336847385),(1477,959367887847833753),(1478,563005485335814217),(1479,56631627227183),(1480,238707824627228694),(1481,382828510462550021),(1482,59380540940324),(1483,262473817100029646078455365636),(1484,1765472634030112814),(1486,139101174407316),(1487,1085495069048963248),(1490,13423403159),(1491,126458200121478),(1495,12953518240),(1498,7969961814927749488775),(1499,8892375604549595537584),(1501,980480550969046753614878007362),(1503,7785431306752970793092),(1504,126457260597382),(1505,7969952807730373984409),(1506,68009936535594184767242373),(1507,16913399905),(1508,972895731307823254),(1511,1139534415213011140),(1514,2150158273491163044395282002550788),(1515,9335151485721735790765),(1516,138549740314664),(1517,9298244486775031726204),(1518,1035925232349929606),(1519,139104060448981),(1522,454914145604149268),(1523,9224471042172816867506),(1525,9002898418264070848646),(1526,238708374383042582),(1527,8302025742199402438809),(1528,8117540287063193264261),(1529,1044962122311262409),(1530,12953321625),(1533,712771),(1534,1013427577728630870),(1539,382841706011574301),(1540,463926291520200745),(1543,972895731106496665),(1544,4899495944),(1546,70126147096801536703266948),(1550,8449599694789079015572),(1551,8449581680390569533588),(1554,16980476133),(1558,9335065929974743187604),(1559,68010047216058627024666772),(1561,9002984002601856114836),(1562,8302007727800557535380),(1564,292763116192899092),(1565,72846340893922941463986312),(1566,1022438075987951764),(1568,292751019887214600),(1569,8892393620597372362921),(1570,454917444139032612),(1572,184665178586120209),(1573,8449599694788474871961),(1574,968373436022988947),(1575,9003002018649833898131),(1580,8412679160296561352741),(1581,9298059812248247607377),(1583,16980517093),(1584,62871706577752443885592712),(1586,1008926177124515936),(1587,1049465172316979241),(1588,65289632116568881095712903),(1589,9335137999664684048585),(1590,5111771402567392544603303096582292),(1591,1085498367919382704),(1598,72846340934460285912645768),(1599,869299193499590801),(1604,65289410679057909309161607),(1605,7969898764533436194951),(1606,454892702778335252),(1607,7822122094977765023765),(1610,1648379043718479911),(1612,968389931314954393),(1616,16913006705),(1618,66498890031625530464845957),(1619,414377899526103069),(1621,3726656680787848798228),(1622,2150190453584401461496005454520324),(1624,1071983720075411495),(1630,7969822190145161552008),(1631,1008926177124515953),(1632,139625333820366856),(1633,382835107062530056),(1636,68009936571627931669045381),(1637,8302025743848535761041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434001839902a1 0x9a214fc29f0dda 0x11fc27f42698bae 0x13bc4e582210bae) (w 0xa7c46f873d126a 0x43449688ad02a2 0x1a7c17242a18006 0xa84497864d157e)) (q (w 0xa3c39e89350a26 0xc14f88df02a2 0x1a9423f42a1821a 0x272428986530d82) (w 0x1c3c39e89351316 0xa7c46f82a10c12 0x544147810d0006 0x175c2e6800c851f))) (q (q (w 0x4340018268853f 0x104c114426982a2 0x237c18181b88543 0x154413489350e7a) (w 0x434001828f02a2 0x1a60348276821b 0x5020a8c71103dd 0x15bc2a241418706)) (q (w 0x98c1b84269885e 0xb962b78c1e84ef 0x4da176c1150a99 0x2f0a09aca89026a) (w 0x133c47f41378712 0x255a181c22106d2 0x17c53c433180be 0xd3608984e880bf)))) (q (q (q (w 0x12321cccabf12b9 0x10bc2b7808b0cae 0x1994598895c873b 0x1e541708b98889b) (w 0xb862268b3115fa 0x113607780e10ea5 0x133e32b842f090d 0x136603d80850ff5)) (q (w 0x103a274c6571441 0x9ec1bc44ed801a 0x1042277c6e70836 0xf3c14e453b829e) (w 0x112452a4297852e 0xbee17d88a48a9b 0x3052036c0eb00d9 0x12424145578226))) (q (q (w 0x53c1bc4573891a 0x1414285800c8aeb 0x15ee03089c08af3 0x113e099844f0ab1) (w 0xcb2292c52516a1 0xae2196c4491612 0x72c0b142b98bae 0xf3c539457f8262)) (q (w 0x18fc02a8466879f 0x98c2ba45858c7a 0x161e0a3889c8aeb 0x1cec2c5c5d31295) (w 0x18f451e813a8b1b 0x1b7c384870b092e 0xf6434f821d0e66 0x24fc2c68964892f))))) (q (q (q (q (w 0x174c39b894a8b1b 0x16341cc858f92d2 0x23a21ccc93f07b2 0x16462c5858d8e7e) (w 0x31121ccc93f0732 0x75c0af45938442 0x37409481471086 0x3741dd88648b3b)) (q (w 0x210c3f08ae9022e 0x4a40a3814d02aa 0x156c49f4117867a 0xddc35d82d88777) (w 0x23a41ec8a7508a6 0xa9c376873f05b3 0x16322cfc6270ab7 0x88445b80b902e6))) (q (q (w 0x174c4a58663172a 0x1636580858c8b7b 0x167c4aa85bd11a2 0xe642e9894b0776) (w 0x110c50243bb927e 0x88445b83db0172 0x198c2c688d1172a 0x156c4aa40b98cca)) (q (w 0xa9a05cc6270172 0x2194498852713d2 0x57c5c880dd01e6 0x45c440455b83ae) (w 0x4a42ad88d102a6 0xa9a08bc1531102 0xb42ce88b70fba 0x5543f081531102)))) (q (q (q (w 0x2dfa2adc93f029a 0x15c1ed803b08e2 0x57c07980e102c6 0x45c4aa855b11a2) (w 0x4a40a9888103ae 0x174c4a583bb0172 0xe6449f8665092a 0x2b540f3895480af)) (q (w 0xdec1c088d1116e 0x1cfc39d88e912ca 0xe6433182a70e06 0x24fc2c5884300ae) (w 0x2e61c1859080af 0x1cfc474878105b1 0x162c05c8627028e 0x24fc1cc80570b1e))) (q (q (w 0x2e63508b1080af 0x14e208bc27907ed 0x155c2a241539446 0x14d426e41e78a8e) (w 0x9c4656835084f3 0x238439e8942854f 0x3dc1d98b2e85b3 0xe6602a837886a3)) (q (w 0xeee16e837b0369 0xdc2135c26b07ed 0xfdc1ca832f0e96 0x32c19e823b0272) (w 0x227a197c37b0496 0xdec19783bb0be6 0x11c62e989288777 0x47c6164495821a)))))) (q (q (q (q (q (w 0x14d62938561078a 0x1a8c1158a9d0815 0x2f3c1e2841f1696 0x8ae2e685270ac2) (w 0x37407580a710b9 0x22bc49d82d50dde 0x16d411588c91076 0x13542e88616814f)) (q (w 0x216c41082050362 0x24b416a80dd01d6 0x8ac2e8847e8457 0x24a441c88ad118e) (w 0x173408683bb014e 0x15842e881c2814f 0x17243458bde8387 0x29c24a81c308a6))) (q (q (w 0x29e08685cd0776 0x1a34383813904d5 0x29c1c08bdf0e4e 0x29a0e1c6ef0b6a) (w 0x2b74261422b8372 0x2b7400942118422 0x84416f85350ba2 0x17340e1822b179e)) (q (w 0x29e0868471014e 0x23220dcc5d30371 0xc06e80f3173a 0x206c0e48c488387) (w 0xdec197824b036a 0x20ec0e181b9115e 0x17220dac0a70006 0x1734612868b08a6)))) (q (q (q (w 0x2932108c0a70006 0x316441d81c30b12 0x6d446481b90422 0x24ec16a80a70006) (w 0x70c0dc88af0422 0xc0da88c91076 0x2e7452440a7814e 0x19466041b581ba)) (q (w 0x29e2e980a68373 0x29c0e1c20b17e9 0x17240018616814f 0x58c00c815e8423) (w 0x92e10680c28457 0x25645380550129 0x30ca135c5b30a89 0xf32197c6dd0dd2))) (q (q (w 0x14f429c80370036 0x18d201bc15f02ca 0xf40b180390076 0xf1639f87f68777) (w 0x1b8c1b686390e65 0x107e1a181f086db 0x6ea238c32107f9 0x33c0ab41bb8686)) (q (w 0x59406e8a2e88ff 0xf240408492892b 0x39c1c28259052a 0x164c367864281cf) (w 0x17842ee8306852b 0xf2608688c8870b 0x149c0a38bc10abd 0x111c23a44938aca))))) (q (q (q (q (w 0x148429c444789ba 0x130e2d98ab688eb 0x108a290c0f30529 0x3c43a745358f66) (w 0x45c52e40e381c6 0x3c61c3833d06e2 0x32fa08bc6f70a89 0x128c25784a90ba6)) (q (w 0x1724086830e870f 0x12bc25184a9070e 0xbb637b82ec861f 0x152a2abc5191995) (w 0xf0c580455b8226 0x1ff21e1c33d06f6 0x24a22c5c13d0286 0x17a42b6899d0832))) (q (q (w 0xf545c783f28b1b 0x17ec29b43d58c02 0x18402e832c87e7 0x18623080b880bb) (w 0x2e660f842f1829 0xcb63b183430275 0x11862e085af0019 0x5920f1c1e302c9)) (q (w 0x1bdc5b4453780d6 0x6762d9819c8b1f 0x164607583bd06ad 0x1d0a2c7c52b0b1d) (w 0x108c3d4874d0672 0xdbe1b785388673 0x1522218c4310ab5 0x34420645398b5e)))) (q (q (q (w 0x1a240cf40d1805e 0x1a0432a86c8833f 0x78e0f1882e8ab7 0x172a2c9c13f0abd) (w 0x30d2255c4a10956 0xbd4059459d886a 0x39610480e485eb 0x47a2cfc06b1655)) (q (w 0x143c18345bd8012 0xc8c03e45d18a0e 0x1ccc1a583f680fb 0x17ae20f83f68697) (w 0xe122fcc7371195 0x235a2fdc21d14ce 0x182e2e985f98bf2 0x17e2306c5d31195))) (q (q (w 0xdcc36e85d30d76 0x23241c183d9028e 0x13742f745f98006 0x16c36783cd09bb) (w 0x21440b287450b12 0x1a144fa81b50e52 0x75c5c9873711ae 0xe14465886d096a)) (q (w 0x232446885d30bc6 0x233c2fc882f0006 0x21444fa815c80b7 0x174c1c288cb0b3e) (w 0x17ec46285f9105e 0x16e00188c900b6 0x3ea0aec50b176d 0x1cec46540fb8d02))))))) (q (q (q (q (q (q (w 0xbd627a82f4836b 0xf364648003118d 0x13a227ac5670ada 0x2542334237846e) (w 0x1ce446b44e9914e 0x17ee58588d68bf3 0x2efa0f5c1eb03dd 0x174c1e441ef8106)) (q (w 0x135a308c1b50c1f 0x310a309c42d0142 0xf2230ac8a30cb2 0x16c30a46178c1a) (w 0x231c3b5861111aa 0xe1428586851696 0x185c30888d50792 0x18461948c7e870b))) (q (q (w 0xdd2030c64700c1 0x133a30ac345029a 0xed2267c07b08b2 0x44c58943b58652) (w 0x18a639b89fa8c2f 0x16f2315c5b3060d 0x169c31545bd801e 0x9e626d82788c57)) (q (w 0x61c1bc80b1038d 0x7426b40b18686 0x61e34086f3003b 0x232441d80eb10b9) (w 0xb8631382e089b7 0x1d2200dc01b0845 0x2512211c12b025e 0x1272316c9370006)))) (q (q (q (w 0x1c441e0445f88be 0xd6c17983788783 0x18141e042f384be 0x14ac37082ab0dea) (w 0x290c375435b8a5a 0x1bd4302833d06b6 0x4a157c2ab055e 0x3d43758bf30e12)) (q (w 0x13341b2810901a6 0x4ec11d86210c3a 0x1bd419e860504be 0x1cbc375435b855e) (w 0xcf406780d306f2 0x18141ad863f0dea 0x1bd411d836481a7 0xd6c1d7813a86b7))) (q (q (w 0x34e19e82af01a6 0xc04157c0f506c9 0x1cfc44743c1847e 0x98c1e0840c899b) (w 0xcf4302863f0c7a 0x1d21e0c0d30dea 0x1c0c355871101b2 0xcf430289751666)) (q (w 0x10ea03ac3c10dea 0x187411f87c908be 0x14bc25286930302 0xcf43028a430dd6) (w 0x1a7c03a80d30dea 0x117c20540758782 0xd6c310803101ea 0x1bd419e86050476))))) (q (q (q (q (w 0x119a03ac07501a6 0x1904029840d0602 0x1d412f86ad05e6 0xf04069833d0c0a) (w 0x188453b840a80eb 0x98c206823f01b3 0x1bd4302863f0c7a 0x1fea07ac07501a6)) (q (w 0x36411f8181861e 0x150c31042f38dea 0x1c44375823b06b6 0x190402983790e5e) (w 0xcf430282f304c6 0x3d403a80d30dea 0x18f203ac0f50d3e 0xbcc11f840d0d3e))) (q (q (w 0x1bd430280d301b2 0x3d6232849c81b3 0x102c01887c906c9 0x1a7c3fd40318dea) (w 0xc4310823f070e 0x34c37a833d0c7a 0xc6302807501ea 0xcf4206823f055d)) (q (w 0x3d406c80d30dea 0x1d4018845b0c0a 0x1d639a89268063 0x34e49a80031285) (w 0x202206cc6f51701 0x8ec59e40f58e16 0x23b2157c6f50272 0x9da179cca1162e)))) (q (q (q (w 0x9de19e837b055e 0x1cf439d85d311c5 0x23b42e98432861f 0x5fa187c2d9061e) (w 0x8fc11d8181019e 0xdec5ce80cb04ee 0x191c325828f061e 0xabc4b9417f8062)) (q (w 0x2c9c0c0423b86f6 0x36413b823b019e 0x191c37a833d06f6 0x5fc17940d98062) (w 0xc606c80310c8e 0x3665e382c5129d 0x5fe40e81d910f5 0xbca0ecc4390c35))) (q (q (w 0x1bcc0ec423b8706 0x1e00384d683b3 0x98e13184630d51 0x152c2a285af0b79) (w 0x16cc05a42778a52 0x142c246428f8b4e 0x3ac59a430f8852 0x2bec64a83da86b7)) (q (w 0xe1e3798be686cb 0x162a1e0c5b50839 0x1bcc134441d828e 0x10ee2b589b684d3) (w 0x16320aec65302b9 0x14b42c9445b8ace 0x3d636f80f488bf 0x4d21f9c41907e5)))))) (q (q (q (q (q (w 0x1bcc0f3413597f6 0xce6201833883cf 0x2e7a02ec06b00b9 0x2b4c42444038a26) (w 0x1a0400380fe88c7 0x6b619081ac800f 0x6263868189079d 0xa7207dc42b01f5)) (q (w 0x283c0ca429d8e22 0x127610e8b9e832b 0x1b7c52182e70c7d 0x14be006818085cf) (w 0x150e206840f181d 0x162e1bd813906e1 0x1636005800f0125 0x164e46f800311c1))) (q (q (w 0x7a30ec3bd130d 0x41c62746338222 0xc2e185813a8c73 0xde231ec41b13ee) (w 0xd0c185463f82aa 0xd0c31e430b8dce 0x434434463d86e6 0x15b42b3862c8c83)) (q (w 0x19162db8bf08c87 0xdf619e837d1525 0x197629485a71099 0x198600185d31289) (w 0x2542331c5df0579 0x4f405546658976 0xdf60018b5d06fa 0x1dc0bc86430cc9)))) (q (q (q (w 0x24dc1c5837d0b32 0x190c61740778006 0xdf403b89df0ccf 0x1de00189370716) (w 0xdf60018b5d06c1 0x1e41c5cc5b0bdd 0x185c4c987f90b12 0x81c1be86e90682)) (q (w 0x24dc0bb81790392 0x199c4a8800316ba 0xbb420981e086fb 0x24dc37485ef0b12) (w 0x7245ae83610006 0x22f4103882518b6 0x24dc1be856f124e 0x1dc33389510006))) (q (q (w 0x1cec5ed896c80ef 0x199c4a8807705db 0x1ba4636899280ef 0x2d7403b816d1716) (w 0xdf61058003126e 0x24da333c64d08d5 0x4de1be8003026e 0x185e30b86e91561)) (q (w 0x190c4a8837d05d9 0x177c4434137826e 0x51409f87f886fb 0x14a42d38bee827f) (w 0xcbc1bf83608c87 0xdfe2b686f7022a 0x190c1bf85d70579 0x1cb409b437f92a2))))) (q (q (q (q (w 0x251419e873f11de 0x5dc0be8617027e 0x5de1bf86f7022a 0x185e1c4873f11dd) (w 0x12ea0bbc37f02ee 0x185c1bf46438712 0x12cc2938c6c8c2f 0x7f403b84b3928a)) (q (w 0x5dc1bf85e90dee 0x12ec1bf4077822a 0x1de30b80770cd3 0x19a450b81370965) (w 0xdfc2f486f7022a 0x5dc03b816902d6 0x5ae39f837e80ef 0x23bc09b81fd05d9))) (q (q (w 0x25141bf811502d6 0x1de30b80770aca 0x24da09bc2ed0975 0x5de03b816b8cc2) (w 0xbb60a285691911 0x174c4a88643026d 0x1dc49b8003128a 0x5de0bb8664826f)) (q (w 0x1462d437f9602 0x17842f782bd09ee 0x4fc0b4855d0bba 0x724001894506fe) (w 0x7f44348597040e 0x82c4a88077126e 0xe2a002c13702ee 0xc4a280050ad2)))) (q (q (q (w 0x21a42cb82070392 0x254403b893703fa 0x1609b81770416 0x59203bc259052d) (w 0x1a5209bc15f0662 0x264209fc2cf09aa 0x235c4e585e1074e 0x6fa0b4c5310e6e)) (q (w 0xf242fc4177833a 0x6d430788d6837f 0x81e1ec83fa836b 0xd7a0dac7350369) (w 0x1eb214bcbd50d9e 0x32c413942cf888a 0x88e1af82230bfe 0x1f0443684f90811))) (q (q (w 0x154c2ac85230262 0x1ac23c88c111a2 0x1562198ca55082e 0x15ec19887490266) (w 0x151a099c8c115ce 0x9c5104331886e 0x13f21bfc6e5182a 0x7ec415438b845e)) (q (w 0xc2e36e830a874f 0x39e325823101cd 0xdd431281730879 0xa411e417384b2) (w 0xc6c164847d011e 0x8c40738291025a 0x2434325805304aa 0xc7421e408f84b2)))))))) (q (q (q (q (q (q (q (w 0x2f5c46b40e78632 0x22fc1ec8b250e6a 0xa4432788d50e7a 0x22fa073c25901ce) (w 0x524567886d1882 0x16402288a9068a 0x4b6591882f0252 0x235439e81bd117d)) (q (w 0x8bc163812d0346 0x39e0b9825901ce 0x1b9c1a18ba51011 0x96407387110042) (w 0x2b3c0f940e782e6 0x9541c588a9068a 0xe14328812711ae 0x9640b9808f01ce))) (q (q (w 0x23c1c0843c811f 0x39c08585f881cf 0x23e0478381117e 0x235c1c18629175d) (w 0x592073c8bf0792 0x3f646080fd06b2 0x15dc06480dd03c5 0x15fc43685db1196)) (q (w 0x88c29280fd0326 0x1ac09984430896 0x1c2446280e7105e 0x29ac399864d0dc2) (w 0x6fc45f8497039a 0xf3400188d50d3e 0x232404788a3036a 0x191c24b408f8792)))) (q (q (q (w 0x39c1e485fa81cf 0x28c2047c08f119a 0x7ca07ec13b1486 0x23e1e488d7011e) (w 0x2352085cabf0c15 0x23e047810b036a 0x42e0df873f0c19 0x23e04783d9117e)) (q (w 0x23244368a0b1311 0x2ada093c5d30bb6 0x15ac2eb83070c56 0x231c2f88176825b) (w 0x23541f688a300b6 0x22fc05388d70e6a 0x2352099c5f30216 0x29c46b873509c2))) (q (q (w 0x23220b9c10b117e 0x228c03285d3148a 0x20bc436880f02e6 0x72410581fb041a) (w 0x49a0b9c10b117e 0x174c41783cd025a 0x4cc0b985fd09ea 0x1cd446a85cd0ba2)) (q (w 0x22fc04780a711ae 0x16c463408f8216 0x13841e488a302d2 0x1cdc39d88d711aa) (w 0x42c45f808f1196 0xc943278b9e80b7 0x42e0338cc0811f 0x1bc41ca8aa903e1))))) (q (q (q (q (w 0x175c2e44127864a 0x4ce1c48202825b 0xff40e686bd10a9 0x8420b4c3d90706) (w 0x2ff20b9c5cd0bae 0x29c49c41778bae 0x16a42dc812c8327 0x1cd40c989448347)) (q (w 0x6d64a182d90e76 0x17220dec13907f5 0x68c2eb85cd13e6 0x6fe2dc89f28347) (w 0x16a0d1c1a30369 0x1a240de41338266 0x143c34f821d0d8a 0x7ce19283fa83c7))) (q (q (w 0x3164101c19900b5 0x4e45ca81f30447 0x8c649d86730d12 0x88e49d82231729) (w 0xa9c3a482fd1035 0x136c0778a83013e 0xcd41ab84d71076 0x3164209845b066e)) (q (w 0x66402d8c0906d2 0x22bc11187190cf2 0x8c449d88f9127e 0x143c2fe81e3127a) (w 0x68c4a2873911c2 0x1cc41fd409f836a 0x8c404f83250d8a 0x6d428781e3127a)))) (q (q (q (w 0x68c4a2873911c2 0x169c096409f82ee 0x16ac09641e38b66 0x3dc526412d8b76) (w 0x4b62c4812d10ba 0x316409681e31251 0x1ce4470809f07da 0x80c0da81a3128a)) (q (w 0x251439c88e1036a 0x107c55e409f8346 0x21e2096c38307fa 0x1942ed816503a6) (w 0x78e1fd83291036 0x22bc096883b01e6 0xf641f680e700b6 0x143c0c342238332))) (q (q (w 0x175c21c85c9187a 0x78c06e84db0b6e 0x39c2e6812d1076 0x88c49488af0332) (w 0x238404f83d903e6 0x6d40d189450e72 0xca432d881a813f 0x2b541fd8c5905f2)) (q (w 0x2fd41bd883b00b6 0xf6438188af175e 0x23844a283d903e6 0x27c49c873f0e6e) (w 0x13fc49e409f836a 0xf642708abf18b2 0x272449d899900b6 0x1c8463781ec830f)))))) (q (q (q (q (q (w 0xbfc34f821d07be 0x13ec2f741a3957e 0x312440d406f80de 0x7d43d3883b09b6) (w 0x7b435381f703f2 0x138422988af0e66 0x1c0c0c381a307b2 0x61e04f81c9014e)) (q (w 0x61c4a1873b0325 0x144c326849c830f 0x68e30c805a8327 0x136a038c51300e1) (w 0x58c0b281291602 0x138441d88af00ca 0x81439a89430392 0x83440d83e913fe))) (q (q (w 0x61c4a287371272 0x6fc4a2409f813e 0x238439f89390e72 0x24e40bb809f05b2) (w 0x27e04f88e10e7e 0x5de0868737126d 0x1bdc59383c30ff1 0x6d61bd8599067a)) (q (w 0x1ee2084c10916e5 0x165c49b41bf8366 0x33636d80cc83c7 0x2d620f6c5b30661) (w 0x126c49a41f389a2 0x7d606e80f316ca 0x16dc2fe85090571 0x2d620fcc867040a)))) (q (q (q (w 0x174c4a142238bba 0x8f600189348463 0x270a148c4c30571 0x15c408a82a78b66) (w 0xb262ee800c8573 0x253a16cc4590905 0x4345e342ff978e 0x25b218dc943060f)) (q (w 0xfc2198c10d0e6e 0x26ec0c1870309a2 0x60e5e386f11322 0x26ec0f5858103e5) (w 0x290c1d241f39322 0xd721acc13b0272 0xda64dd8999165a 0x16c19e81470eed))) (q (q (w 0x2ddc57443758636 0x4a40aa814d0302 0xabc19e837b0b4a 0x34a1c2c8470636) (w 0x162a069c6150b32 0xdec06984d91426 0x1f4107438b867a 0x2c0203ec23312ee)) (q (w 0x24d40018943029a 0x95c03e81810b32 0x1f61bd81b30716 0x9f40a6c0cb178d) (w 0x532069c37b01a6 0x5364a7805b0466 0x602119c3c300b5 0x1f40698233029a))))) (q (q (q (q (w 0x24944a7805b06ea 0x22ec183802c80fb 0xdd4423838500fa 0x1f60e4894f00b6) (w 0x208a069c6ed03e5 0x22ec0e482011892 0x34c6558958829b 0x2d2c49a85971176)) (q (w 0x219c22985dd16b2 0x4344a181f5029a 0x211c03e8925178e 0x18ec2af407d929e) (w 0xf6453a82a51932 0x4344a181470ad2 0x253c492807d178e 0xd2c328825480fb))) (q (q (w 0x1c0c1c0819b02a2 0x249403e8bc707b2 0xa6c33d407d929e 0x9c43f4877d04a2) (w 0x884211874711b6 0x34c17c89591726 0x244425c862707f6 0xf6416e88bb0e1e)) (q (w 0x250c2ee8b59096a 0x4bc0958453021a 0x34c17583fa81a7 0x75c0af83d914ea) (w 0x2494086894303ea 0x2d2c229822281a7 0x4344a180d3126a 0x1f44a7892505fe)))) (q (q (q (w 0x180c2968aaa81a7 0x17d45628181068a 0x5360a3856905da 0x34c42383830636) (w 0x34e03e894f124a 0x34c02d837b0305 0x168a03ec94f00fa 0x34e2b78c8b069a)) (q (w 0x8f20a8c5e31285 0x221208ec33d023a 0x253c198807d02a2 0x15ac106829080fb) (w 0x1c020a8c003126a 0x58c02d88850252 0x60e0ef835b0afe 0x60c0cdc37b00b5))) (q (q (w 0x544411806506b6 0x24d42b5864510ce 0x7ec14841518006 0x24d42b583b1110a) (w 0x15ac0fc805b0006 0x63a0c1c003126a 0x1340e385cf1552 0xf5c0fd814f06ee)) (q (w 0xd8406e83bf110a 0xcf41bd82670c12 0x24d44ed88670dee 0x1212026c1810006) (w 0x121202ac055008e 0x1541bb804500a6 0xabc32e842f04de 0x16640c0804d12b2))))))) (q (q (q (q (q (q (w 0xc49a856b06f6 0x13611881510306 0x95c0c0834506e5 0x5461ec838106ee) (w 0x60e10285b70355 0x28342c787790541 0xefc02d83bb0456 0x60c43383b10396)) (q (w 0x307c4b089590c02 0x35c06780d50042 0x15ac1c08911068a 0x250c1ec8003126a) (w 0x22ec0a881290ba6 0x18043bc82288043 0xefc4b080e9141a 0x9bc24586510762))) (q (q (w 0x152c4ac85a70826 0x22ec4888c1f0a92 0xd400189350ad6 0x35c2db886681af) (w 0xc49a856b0a92 0xb7c1df886681af 0x2c9428e80d701ba 0x60426c825700a6)) (q (w 0x250c1ec83810042 0x8645d81510ba6 0x22140a781490301 0x8645d81510042) (w 0xc49a856b0521 0x17544a140d783f6 0x194403b40d781ae 0xec443340778702)))) (q (q (q (w 0x24d402d856b0c8a 0x174c4a18003023a 0xe0401080d7110a 0x602010c04d1176) (w 0x24d40698cc9027a 0x26c0a689430006 0x211a026c20b0706 0x249403e804d0042)) (q (w 0x1362f582b48043 0x1f602d8a49191d 0x67a04dc0031545 0x64c23540d38642) (w 0x9c2508513090e 0xd5a06bc42d0012 0x22b449683bd0442 0xd2403e800310b6))) (q (q (w 0x194c06b80fe80fb 0x6c206bc09f00fa 0x22b449688db01ba 0x22bc46d893a81d3) (w 0x814074800301e6 0x28430980070ce6 0x144c1c080d70b76 0x29c2e9862d085a)) (q (w 0x1dc05e40a18692 0x12840048659010a 0xfac06b4077885a 0x18b428980770142) (w 0x20ea03bc0a70ba6 0x2ea050c8390006 0x15c40418c7d0cce 0x20e21684a10012))))) (q (q (q (q (w 0x22b443b81b91031 0x2c0205dc0030136 0x16c0cc81fb1532 0x174c04180a100ee) (w 0x3294123846a80ef 0x128403b856b0b66 0x1de2e980090a26 0xa7a05ec0f31499)) (q (w 0x16a03bc02100ee 0x176c15988730762 0x35e0ac808d041a 0x35c4de820b0259) (w 0x102c2068071090a 0x4400981e50326 0x144c1ec85cd0bae 0x11c022837680e3))) (q (q (w 0x6142b5807081af 0x1dc010809f02e6 0x15ac15340718ba6 0x24f4001892e81d3) (w 0x33c0748193023b 0x4742b5878e825b 0x128c02980450326 0x55a096c513025a)) (q (w 0x82c06784c10786 0x16cc26180e9074e 0x206a0a6c56b030a 0x2ec43c88af0372) (w 0x546194824a8177 0x54405d83811435 0x14402580450142 0x4a42898143029e)))) (q (q (q (w 0x1f603e809e8097 0x6a40cc815d00b6 0x18b405d820d0652 0x17dc2a74173814e) (w 0x19642ad83ed073e 0x33c0508173064a 0x11ac09e814901aa 0x4b4313804b0946)) (q (w 0x53409484a10a26 0x196406980728097 0x8141fd40738702 0x2c0402d807d025b) (w 0x574053862d07b2 0x24ec1248a328293 0x26c07f8379115e 0x7c405d82410686))) (q (q (w 0x52417c83290642 0x1cc580805b07b2 0x91c0b4409b8096 0x82c2b886750996) (w 0x26e289809b0142 0x128c190831104c9 0x322c0a083fd06ee 0xf5c03985710706)) (q (w 0x2c403e40bb83f6 0xc840f8824101fe 0x2ec05081490652 0xf5c0fd819900b6) (w 0x29c31680730136 0x29aa03ec04b0942 0xde421d826505e2 0xd142958073048e)))))) (q (q (q (q (q (w 0xf64580811f0b7a 0x61426180e90416 0x174c025807d0ad6 0x12e010807700e2) (w 0x20dc4558a2502c5 0xafc09c80f080e3 0xec402d833d0dee 0x20dc42c813100e2)) (q (w 0x7241058205041a 0x205c194820680e3 0xfb409888ab0372 0x1c40ce856d106e) (w 0x12c2ed88751236 0x175c1b540718042 0x174c02580710b9a 0xc2e9891a80e3))) (q (q (w 0x12e02580711232 0x1c61a2813d0eed 0x37a039c1cf00b5 0x6d431640778de6) (w 0x26e002884880fb 0x216a050c2390c65 0x2f7205dc5950b36 0x3c61fb81c5043a)) (q (w 0x2b3a0a4c0031255 0x841ec83c301e2 0x53602d833d06f6 0x24e20b4c10d030d) (w 0x12fc00d4173821a 0x3f200dcb95139e 0x88425b4183875e 0x221c0eb8b60830f)))) (q (q (q (w 0x14a429c418f924e 0x140c13784ec8327 0x4429741998a12 0x44276419f8026) (w 0x16c42e2819e8353 0x16b42df819e8357 0x6d62f089910363 0x27520e2c5cd033d)) (q (w 0x176405a41c7887e 0x21ac17d85cf033a 0x17840e341cf87d2 0x1c0c08688af038f) (w 0x22f438181c683cb 0xca463041c78e6e 0x43445741f38402 0x177410a41f58bc6))) (q (q (w 0x22f422981690e52 0x7e639d87371176 0x114c05a42018b12 0x7e445e85c50b62) (w 0x2bfc1ed40b58e6e 0x12d40e880ed006e 0x1a5c43589b11166 0x22d40268ad5024a)) (q (w 0x2afc3818a7503ea 0x71c45d88bd115a 0x22dc39d873703f2 0x8041ec85e907d2) (w 0x16a01bc0b5109e 0x5a445e40b5964e 0x7c45ba40ed8e6e 0xde01b80ec838f))))) (q (q (q (q (w 0x17f4076c5d7051d 0x7e62e988ae83eb 0xdc45882018006 0x22b40f28bd8840f) (w 0x4c408541e5840e 0x158445789a5040f 0x265c416880d1162 0x213a10ac531006e)) (q (w 0x64443581a70afe 0x19da0c8c3d307be 0x1ccc14781a78dae 0x9401481910bae) (w 0x1642c680430126 0x191c09f80c50182 0x173434f849d076a 0x14640868997105a))) (q (q (w 0x22ac10a8329041a 0x158445781e51176 0xa629880371162 0x11242ed898910d5) (w 0x22bc4168029116a 0xdc4588561132e 0x155a014c5311156 0x22ec01b88b101da)) (q (w 0x141c19d404383ca 0x22ba049c19d03ea 0x10c40681cf040e 0xa4049820b105a) (w 0xdc45881e51176 0xdc45885d31156 0xa410088ac8053 0x12a014c0371162)))) (q (q (q (w 0x22c40f2802908da 0x11546344029806e 0x15bc21781e6806f 0x24e32684028087) (w 0x2292060c11b00b5 0x3b639c80298052 0x3b445e810d03f1 0x22c439f802881db)) (q (w 0xd0402d402981da 0x15b408981ec81db 0x46e1c4805a8227 0x16a09fc22d00b5) (w 0x45402d419186c2 0x73e1ae805a822b 0x16a08fc349023d 0x44402d41018202))) (q (q (w 0x796378805a8223 0x16a0f3c6f700b5 0xcf402d41ed8dea 0x7e619f805a83eb) (w 0x16a100c23500b5 0xd241204207847e 0x88e1a48244842b 0x16a114cb0100b5)) (q (w 0x2b7c02d422b95a2 0x8c6571805a845b 0x16a11ac5a500b5 0x266402d40cb8196) (w 0x8f65c0805a8473 0x16a11fc59900b5 0xb402d4241930a 0x76e0ed805a805b))))))))) (q (q (q (q (q (q (q (q (w 0x16a122cc4b00b5 0x2fbc02d424b97d6 0x956626805a84a3 0x16a138c3491829) (w 0xd24091427d8eca 0x416082805a8247 0xe3a011c02300b5 0xacc02d428f8692)) (q (w 0x26604c805a8523 0x48214dc2ef00b5 0xc0402d41218692 0xa8624a805a853f) (w 0x16a00fc01f00b5 0x45c02d42a79716 0xabe2c7805a822f 0x72003c349000d))) (q (q (w 0xd2413b401d8692 0xace1a485bc84ef 0x16a018c03100b5 0xd241bf4005800a) (w 0x26e04d805a856b 0x16a03ec07d00b5 0x28402d40cd819a 0x426084805a8143)) (q (w 0x16a093c12700b5 0xd2405c40f181e2 0xae615c805a8173 0x10a02dc36900b5) (w 0x281c53740438692 0x19c1ad42bf8842 0xb7e077841485bb 0x7e638581f90dd5)))) (q (q (q (w 0x67a010c02111d9 0x81c00f42ed8bc2 0xc6018802c85df 0xbee2d985a706cd) (w 0x10ac34086530c35 0xc0620e822885ff 0x1232183c31707ed 0x132188c6530af2)) (q (w 0x65a026c3830a2a 0x43c172419783f6 0xb96086809e821f 0x121422c8527174d) (w 0x7bc2b7848d0c92 0xbca18dc42f050e 0x4542df81790236 0x14a40d48653048a))) (q (q (w 0x149c18d846b00a6 0x10bc242848d0c92 0xcc614381ef0ade 0x15bc2a0823b02f1) (w 0x11ac02986530b7e 0x121424686490a4e 0x6a40f7856f085e 0x8ee14385290636)) (q (w 0xbcc39a857d12a1 0x11b4010856f178e 0x8ec00e868b162e 0x194c18d81a90662) (w 0x10bc379839d091a 0x7bc29486e50ade 0x13142e5401d850e 0x14140cc80d88477))))) (q (q (q (q (w 0xa1c29484c50352 0x194c06c431b803a 0x740cc831b0086 0x6a2021c2870a52) (w 0x26b424484c709ca 0x15bc21786f30cae 0xa1c0f785290dca 0x149c1724199803a)) (q (w 0x6a2021c1990086 0x10c12284c509ce 0x761438529003a 0x16cc1378b47033d) (w 0x1e4134842f0cba 0x7421882870302 0x8ea021c6f30ade 0x12140d881998b02))) (q (q (w 0x1e42b7845d006e 0x27c08680d8806f 0xa1c0c08043006e 0x9a4379856f0862) (w 0xde217801d021e 0x123424180790819 0x13142c080108087 0x194c021850504d2)) (q (w 0xdc14386f30862 0x1e6217856f003a 0x12242e5808b0241 0x1e420684af0822) (w 0x194c02184c50a26 0x43c1348431006e 0xa1c2b7801d045a 0x76200ec42f0de6)))) (q (q (q (w 0xde2e584250cfe 0x131428985050b02 0x10e329842f0906 0x160c60f80d1070d) (w 0x124407d85cb0a52 0x43403cc4ab08d6 0x17a402186f30aa2 0x2d2c26f803681b3)) (q (w 0x43e4488653085e 0x34c01783250429 0x2dac32980ff02ba 0x17a4557810f0976) (w 0x5ca069c0d9013e 0x1bcc03c40d98b6a 0x1e606980d90086 0xc1401380130819))) (q (q (w 0x16cc5d386050922 0x10c03c87bf0cba 0x9415a8c1e8087 0x85203cc42f010a) (w 0x3fc0ae82c7050a 0x194c03c85810b96 0x21602185d3021e 0x43c04281990919)) (q (w 0x194c21780430ba6 0x128407d846a8087 0xbfc3df85ca810b 0x12f405c86e500f6) (w 0x241598277183e 0x7421786f30086 0x115c08f40438ca6 0x15142a386e50a56)))))) (q (q (q (q (q (w 0x7421786f30086 0x30ec00840438ca6 0x9c420782ff00f6 0x259c31c86e50a52) (w 0x194c21786f30a8a 0x141426740b98086 0x14ac0d48271081e 0xb62069c653085e)) (q (w 0x12ea06cc0110a0a 0x1afc046828907fe 0x120c510861b0a2e 0x1034208888f0912) (w 0x34c60f8107034a 0x170c2db801d0de6 0x2e42e085af01b2 0x23621786530086))) (q (q (w 0x16bc04680790621 0x194c21780430172 0x36414f84a88087 0x307c0c986e50352) (w 0x194c37980c1143e 0x1e62178043055e 0x120c08b8513006d 0x103425184a9081e)) (q (w 0x10bc02182af0ca6 0x142c2b9407980f2 0x1b94120408d81b2 0x23403c40b9853e) (w 0x194c02180b9085e 0x14a42c0811680f3 0x10e217804300f2 0x20940328a4506f9)))) (q (q (q (w 0xa439b8849057a 0x1cdc4124079813e 0x7403c82c103d2 0x145c28585050ac6) (w 0x10c2b182e50086 0x2e609c89d080f3 0xde2e185ad006d 0x1cfc086838111dd)) (q (w 0x158c39b8079013e 0x2e425d40d98086 0x3642178079063e 0x1e6021856305ca) (w 0x36629585290351 0x3ac60e85af10bd 0x3ee00e883d01ba 0xd3c43d81d30cd9))) (q (q (w 0x1ce4471809901f6 0x319400e883d0902 0x254449c8517103a 0x36403c856302e6) (w 0x10c2b5850b0a0a 0x41e0e9887a8133 0x22c403281650bbe 0x3ec0a6410f903a)) (q (w 0x11b439c88e3021e 0x5cc4a88c650d62 0x1e441e85170ac6 0x15ac285850501b2) (w 0x1e604c801d0086 0xe0418582ad02bd 0x22443d409991c6 0x7240ef81cb103a))))) (q (q (q (q (w 0x24e400e883d0132 0x1b1c353808f0ac6 0x238c2178653064a 0x217a044c0430ad6) (w 0x68c07d80890312 0xc9436386a70276 0x1e4329873911c6 0x15ac2b1817312a2)) (q (w 0x226217831f0086 0x1ce447183250425 0x158c0b989510ca6 0x57204cc0430ad6) (w 0x310c4714117864a 0x26463286810e72 0x254403c86530112 0x10c2b5856302e6))) (q (q (w 0x8dc06982008113 0x1b942948a2105fe 0x22632986f30112 0x6a404cc4eb090d) (w 0x14ac29482b505fe 0x194c21786f30dca 0x26208fc08900f2 0x10bc3418215004e)) (q (w 0x26604480790ca6 0x10bc01380c7090d 0xc8436440c78ca6 0x194c04c80c7042a) (w 0x22439c88e300f2 0x15ac2b1817312a2 0x164442f40998086 0x1e421780070b82)))) (q (q (q (w 0x2242b1817312a2 0x74021856b107a 0x4640d68214818f 0x164442f85af183a) (w 0x1ce447180790ca6 0x47c00e883d0112 0x31942b1817312a2 0x10c2b58219018e)) (q (w 0x13c5d340998132 0x16419480c3090e 0x57c0b088e30392 0x30e49c813103aa) (w 0x43c06185df10f5 0x10bc08f807901f6 0x22404c84910ca6 0x15ac2b1801d107a))) (q (q (w 0x1141bc40898086 0x1cca022c487008e 0x319435280478e22 0x187c36f86830112) (w 0x10bc04c80ff1442 0x226021856b0ca6 0x1b7c38482ff18c9 0x14e02983988133)) (q (w 0x1ac4236814d0751 0x15ac2b1817312a2 0xda044c0890086 0x2e0c4e486c109e2) (w 0x10c2b586530cfe 0x30e29480d2806f 0x84c39b85810579 0xc940448653022e))))))) (q (q (q (q (q (q (w 0x31c33f8c42818f 0xb92063c0790ca6 0x34e25d80430ac6 0x1092063c089018e) (w 0x1c442c087330d4a 0x288430f86830dbe 0x3ee329842f01fe 0x2142c084eb0019)) (q (w 0x8540048027090e 0x158c329842f0de6 0x31c07d804300f2 0x31e16386c8810b) (w 0x1e432980850d06 0x53425d408581f6 0x21404486b108da 0x222042c079006e))) (q (q (w 0x179433140fb8e6e 0xde03c803701f6 0x1c27780cf0a75 0x1bcc01b82ff01fe) (w 0xf9c0428079085e 0xde5d38486800f 0x2401780250922 0x158c329842f000e)) (q (w 0x187a003c04300f2 0x194c2178683018e 0x14c022402f80f2 0xbdc0278486808b) (w 0x1a9c189825300f6 0xd0c510813b042a 0x194c21780450dce 0x116017871100f2)))) (q (q (q (w 0x9ec24380d106f1 0x1bcc10a863d0512 0x1c4403c8653085e 0x1c022847f005e) (w 0x13e00e80430ac6 0x121c1408b7b04c9 0x1b9c20d8379174e 0x11fc0278a210dbe)) (q (w 0x194c00e842f008a 0x1c03c80430ac6 0xda003c02f0e22 0x10bc0038009004a) (w 0x1e402185630ca6 0x1c3028182800f 0x14fc32986f3005e 0x9c01b40078086))) (q (q (w 0x36406183050012 0x30f460e8a2105fe 0x194c21786f3000e 0x21403c80430ac6) (w 0x1c0a680d2800f 0x1e358846d0112 0x9609b81b70899 0xdba013c041049d)) (q (w 0xbe07b8c070da6 0xfca01bc0f9057d 0xe340144041895a 0x45406682508087) (w 0x13e3a98534808b 0x26440f581ab0249 0x21a2029c6ed11da 0x219a03cc0bb03c6))))) (q (q (q (q (w 0x82433a407b994e 0x8c40f3824a810b 0x2f22044c1150236 0x46c0a281790092) (w 0x2260448565022a 0xcc0e740bb813e 0x16a019c1110236 0x121202dc1e503b6)) (q (w 0xfcc48e40c38af2 0x253c2ae85dd0186 0x73c10c89470e6a 0xcc02d80050b42) (w 0x5e40be82b71256 0xa2019c1110236 0x81c0e740c38532 0x8ac088811b0066))) (q (q (w 0x4cc56b40338236 0x4e408d83f8818f 0x16841f940a18142 0x81c4a380a1056e) (w 0x444002801f0432 0x284177805a8143 0xcc4ce81110236 0x174c05d809f1256)) (q (w 0x4cc0c04033813e 0x159c08d820b04fa 0x2860f2819080b7 0x3b405080c70009) (w 0x16c08d888f0202 0x2b5a05dc09f0066 0x7c08d82430172 0xaac2ee818c803f)))) (q (q (q (w 0x7dc0c881ed003e 0x9541f480bb1402 0x40407680a1000a 0xcc04f805b111e) (w 0x70411c401f8236 0x24180403383ca 0x16e39b801f803e 0x8e401982d70249)) (q (w 0x16c00281e50112 0x7c2f4809f0236 0x52439b8004803f 0x2841538105003e) (w 0x24d202dc1f50236 0x1409980898e6a 0x2ee001801e8143 0x282063c29b0521))) (q (q (w 0x16c08a8003014e 0x24aa050c20b003e 0x28408a801f02ee 0x1cdc447401f80b6) (w 0x7e05d801e80b7 0x150c0a282b10549 0x103417440a18796 0x1b1a053c1810816)) (q (w 0x1a7c274821d09ca 0x319205dc647114e 0x18603086471516 0x3192066c4c50d89) (w 0x23c26380cf8bc2 0x23e2ee821d14b2 0x83a068c19b07ed 0xb441c18223035e)))))) (q (q (q (q (q (w 0x132428883fb07ee 0x34e34486c5098a 0x3f412f84a706f1 0x1b8c38580d101a6) (w 0x1ccc36b86df0dc2 0x1784632821d00c2 0x178c34f85dd011e 0x2fcc04c406187b2)) (q (w 0x1b5c03086470176 0x1a7c1ec87330dbe 0x2e7c2738c64811f 0x1ccc384821d1516) (w 0x20f204cc69f07b2 0xfdc068838314f6 0x8742758ae10492 0x24744a3869f07b2))) (q (q (w 0x23c01480990c9a 0x29ec195883c81a7 0x3442338ae10492 0x247439986e30aea) (w 0x87406985e70052 0x1a7c1ec87330e12 0x264326808f128e 0x23e04c864f00c2)) (q (w 0x21a04cc4c50d81 0x6ac24d40878706 0x3ac147885f1256 0x23fa068c83d01ba) (w 0x106414a85330082 0x34e0148041900a 0xb42076c2950051 0x52c09d40f98642)))) (q (q (q (w 0x1a14353860701b2 0x5fa06cc6ef157e 0x1c0c20340fb83ba 0x22c2b480a681ff) (w 0x15a406987f0814f 0x150c3f3810d0ffa 0x150a069c10d0ffa 0x1ff406987f30aca)) (q (w 0x174c26640d3821a 0x406069801f0fee 0xd8a082c6ed0809 0x3644dd410f81e6) (w 0x2d1409c8a7518be 0x60437784a90e06 0x2f3c26640d98ff2 0x3643fb87f90816))) (q (q (w 0x36408687fc81b3 0x29c08040d98ff2 0x128c25780d90422 0x102c3fc81050952) (w 0xa2053c1810822 0x138401441018cb2 0x2f439f82210fee 0x4143f385d3111e)) (q (w 0x104405388350816 0x12bc108818106d6 0x1fcc3fc84a90946 0x13843fb411181b2) (w 0xb5401481810e7e 0x174c44781110b12 0x1f9c053883501e6 0x10440c0836b020a))))) (q (q (q (q (w 0x1fe425782110816 0x3643f984a90946 0x138407687e6814f 0x60439f87f718be) (w 0x3643f980f30ff2 0x171c5a040a7814e 0x34c1c682c30172 0x26f439f87f718be)) (q (w 0x3640c085e9014e 0x12a425187f9095e 0x2e62e98210814f 0x36425484a3095e) (w 0x7a053c0a7111e 0x14640a840d3861a 0x4162b584c281db 0x10c2088c51103e5))) (q (q (w 0xf7418341178ade 0x46e1ee8b7a8233 0x6d2058c3e10161 0xc64014411f8dde) (w 0x4ce18e80288243 0xa209bc22f0051 0xc8c014413f827e 0x5261928028828b)) (q (w 0xa20a5c6550051 0xe0401441518c9e 0x5e6193802882ef 0xa20bec3130051) (w 0x204014408b8116 0x5fe14680288103 0xa20c1c28b0051 0x96c014418984a6)))) (q (q (q (w 0x64612c8028831b 0xa20c9c2570051 0x99c13240298526 0x68e13382148333) (w 0x197a0d2c2670445 0x46c1e241a984ce 0x104438181f900e6 0x103c05381e50302)) (q (w 0x174c44740738ff2 0x12a4257821100e6 0x1cdc039c0d90946 0x128c2e98c65014f) (w 0x1ca06cc4a9095e 0x64c3fb41ab8e72 0x6be3798620835b 0x1320d8c1ab0fed))) (q (q (w 0x2c3c04b404d87b2 0x29c447409787b2 0x16c0e181b0836b 0x2e4447405b80e6) (w 0x128c25784a9014e 0x2e62ed8872814f 0x374033816503a6 0x155c2a387f1102a)) (q (w 0x20d420585b7030a 0x21ca0c2c18100b6 0x3643fe85db077e 0x5402d883501d6) (w 0x1a520c2c1b1030a 0x27436386c50296 0x146407680c505ea 0x1ac40a81110292)))))))) (q (q (q (q (q (q (w 0x540e481d300b2 0x4c41d8815f02c2 0x6ac3fb85db10e6 0x1ff4039870f0302) (w 0x6142b587f101b2 0x2f5200ac05b106a 0x26243678445171a 0x100409883d10aaa)) (q (w 0x16c41a80730fc2 0x1f9c05c80d90ffa 0x20d400a80ef0fe2 0x2760c2856b00b6) (w 0x102c04e86f30931 0x6142f8801501ba 0x1fd200ac0a7036a 0xb841b285230cde))) (q (q (w 0xe4a04ecb090892 0x29e286846b0ad6 0x66c114819702ad 0x1ce439b87f7111e) (w 0x5402d818100e6 0x724101405b81b2 0x30a039c19b0542 0x1f411081490202)) (q (w 0x864316800712b6 0x5dc110819a8173 0x1ecc25d801b0172 0x6422785250ea6) (w 0x75c0b1815f00b2 0x256c0988003122a 0x15443168927000e 0x6e36980a88033)))) (q (q (q (w 0xe601e80391985 0xf607184750e9d 0x166099817d0275 0x2a60c88177159d) (w 0x135c165802b0345 0xae28786810c46 0x16a05cc0811789 0x31665e817b0286)) (q (w 0x31606280d700b5 0x11ea06bc10d1091 0x1dfc09a800100c6 0x64c0aa83768003) (w 0x9fc5b3804e80c7 0x38419b8354809f 0xec01f816081b3 0x2d2c28082ec8077))) (q (q (w 0x253c04788e2807f 0x5cc4a887350e72 0x92437183a281c3 0x38e1ec82a50eee) (w 0x1c243bb81670191 0x32636b86e10dc6 0x282076c4c50e51 0x149c1c18009176a)) (q (w 0xddc0c4813a8143 0x3be0d087110686 0x2472070c55101c1 0x2bcc31b8947003a) (w 0x2bac00ec0031256 0x1ddc15286e30492 0x446070894907b2 0x5cc16241358252))))) (q (q (q (q (w 0x5b406441618aa2 0x1ccc1fe8a1d0193 0x1a5c0b0894f039a 0xe0c001892b003a) (w 0x15440b9811107b2 0x247200ec0e11292 0x1474592811712fa 0x4f4447801d0492)) (q (w 0xe0c1ec81110286 0x2524001892b026a 0x5cc4a883a901c2 0x1844a4401d8aa2) (w 0x1b02030c94f11c6 0x1774632868501da 0x3192070c5e10d3e 0x1bb407f80ed8bba))) (q (q (w 0x17740b941118bc2 0x1ca42c480bc822f 0x34411088db0ce6 0x1b742c380a9107a) (w 0x319401980ff0db6 0x178401f892b022e 0x25440b98111128e 0x10cc471894f0e6a)) (q (w 0x20f40698bf4807f 0x2a44958521052a 0xcc07f86dd0dde 0x251c2f085dd18ca) (w 0xfc48e81730222 0x1cd44a8843311c6 0xcc067403f929e 0x17840b940bd82e6)))) (q (q (q (w 0x33e4a7873512a2 0xf6410b84e3010d 0x25440b9843311c6 0x34601f894f0e6a) (w 0x24aa069c12908ed 0x1bbc0e48379021e 0xbc407f83fb0dba 0xf6410b84b905d6)) (q (w 0x20f40b985dd017a 0x17740678c6501a2 0x238c4a88173007e 0xfe4a784330e6a) (w 0x1bbc2f083c11321 0x162401e40bd82e6 0x1ca401b8af30072 0x1a5c4a38c650d0a))) (q (q (w 0x85c62f88010bba 0x23f403087410bc2 0x5cc38783e90d62 0xde01f80bd1256) (w 0xfdc09c8537027d 0x32c06e81270392 0x534011819b0406 0x1c3c01f86b1006e)) (q (w 0xfc047804c8047 0x2a32011c023107a 0x1c481891d05b6 0x18d431889470076) (w 0x5dc12482210436 0xccc368837306f2 0x252c47e835306ae 0xde1ec808f1292)))))) (q (q (q (q (q (w 0x7d411980f106e1 0x66201cc3d90336 0xc8414e832d00a2 0xfdc08c814903e2) (w 0x184440e403b87b2 0x2fb40dc885f007b 0x170421c80de80a3 0xa3c110892b128e)) (q (w 0x1940b2827301ba 0x319441e8611103a 0x217c1de806c80c3 0x21ec028812f00c2) (w 0x1b5c38485e10392 0xb4c08d8a4f0bc6 0x252c47e82490332 0x1872036c83d011e))) (q (q (w 0x28a05ecbed01a6 0x178402d8c6508c2 0xd141a1813b0bba 0xf641fa83790236) (w 0x4a40dc40a38bc6 0xa3c49580a310f6 0x2074032816501ba 0x2f442f85e30c22)) (q (w 0xec0bb806d107a 0xf64047804d0072 0x20742f1810680db 0x28e0e483fb0652) (w 0x9d409d839105f9 0x4ea05ec24904ba 0x18fc1fa83430236 0x2f60aa83d9017a)))) (q (q (q (w 0x31944bf85c101bd 0x1b742ee85e1076e 0x32e00783d90c7e 0x17844a386f300c1) (w 0x92413985dd0442 0x24ac05e82ab0196 0x59442f80dd051e 0x108c4a5806506b6)) (q (w 0x28c02f887b00a2 0xe401d817707b2 0x23c026883d11fa 0x88400d892a80a3) (w 0x18742c88537006e 0x6e02f83bd01d6 0x178c30880511039 0xd40aa801b10be))) (q (q (w 0xec0bb80a300da 0xf64026883d0072 0x71a01bc08f12a2 0x21ec05b85e50162) (w 0x207403281630262 0xf6400d885f0c22 0x5dc00e883d0072 0x217a00dc08f0076)) (q (w 0x74c0ef887b159a 0xc8440e8a430686 0xfec194831703e2 0xf2028c3d90392) (w 0x2fb40b1885f00ca 0x1440db801b0252 0xf6401c803b02ee 0x24e400e883d011e))))) (q (q (q (q (w 0x8c01f8951006e 0x7601980ec8037 0x8e4a881730bc2 0x20cc110802f128d) (w 0x31945c1892b01ee 0xbe0b985e1022e 0x319401789f510bd 0x17844718023022e)) (q (w 0x382011c95102e6 0x27d4076402f82a2 0x25440b9885f0bc2 0x17845c180ec806f) (w 0x3ec1ea8026807b 0x5e457983db0bc6 0x142c63586c90d2e 0x247407681010d0a))) (q (q (w 0x3dc20c833502b6 0xdc1d98351180e 0x24ac2f0894b128e 0x8c0178949007a) (w 0x317c471895102e6 0x5cc2f0801d12a2 0x6c471873912a2 0x16b4220401b807e)) (q (w 0x123200ec4cb06ce 0x8e22f84690116 0x15a4013ca3b0a79 0x2acc1bc40238046) (w 0x48c1b180db0742 0xd1c40380231062 0x1640bc86970bc6 0x189c29686c90d82)))) (q (q (q (w 0x214c07b88e50c02 0x2f9446e402391be 0x237c07b80230202 0x2e0c3428033098a) (w 0x317c47285dd06ce 0x178405788530b12 0xd9c34280988047 0x239c34f81510bba)) (q (w 0x317c2f0801d0046 0x27cc1b3401d80b6 0x3dc4da40238bba 0x178400e8022805f) (w 0x3dc2cb8a4c803b 0x27d442940238442 0x2e0c01988df0046 0x239400e85dd06ce))) (q (q (w 0x2de200ecc5f0bc2 0x1d5428f8225088e 0xde20c860107e6 0xfda01ec1770075) (w 0x83c0de403f8e62 0x60c0bf80f9017e 0x1b14364803f0086 0x66423940518292)) (q (w 0x4e41ac8abf01aa 0x134c02881a501f2 0xcc394876f098a 0x16c62f868513ea) (w 0x178c381811b0166 0xec5e1003a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,119989651124396285650870303),(1,712789),(2,138548733771828),(3,132506520821961),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496821),(12,5111763944699657374356894728314905),(13,1835104),(14,5132046384530587092233684593156160),(15,12953264180),(16,131948912115776),(17,3726679198785985650717),(18,123615875086331373792002073),(19,68916151280405058473689108),(20,8560081975006121230376),(21,40546342499199264779676416878695587881),(22,8412152194057900466201),(23,436895897662955549),(24,8522832658500157775897),(25,16980222004),(27,168798665274064749083957868479172175216693),(28,16174817332),(29,132506587766968),(30,132506587766824),(31,131404593037488),(32,9334507411593541099561),(33,106115288473640),(34,1013430876732858420),(35,16779165868),(37,123708011053128),(38,132506587766937),(39,137488034671648866407864261814329586892806),(40,40047780576347061329072430078590287912),(41,626470203877197005486868529216),(42,7969930299079092658311),(43,876630),(44,132503634845736),(45,9798992004),(46,31133455808768452505837577),(47,238713322386694149),(49,968378385838432296),(52,328798509677707281),(55,132044846089764292359218707008500046807044),(56,12953264275),(57,9003096581586819424264),(58,138551887798344),(59,8449599695888791928980),(60,1135023664799686749),(61,72541305065482489367658549),(62,1135024766794563636),(63,7969916788280344584325),(64,84121834528808),(65,72846082630497610763542661),(66,8892344074403931431057),(67,968380035508781209),(68,131955623436372),(70,72846340902935088521052295),(72,548888),(73,1085494518890438832),(74,132506655170695),(75,130854837076121),(76,8892402629997261201613),(77,138546787024920),(78,18611281279268183292964788331954249732),(79,1753174),(80,7969961830873352577159),(83,343044673555767541144085361515593190637702),(84,127006546477096),(85,9297848146915528573052),(86,1085473625820577952),(87,9335047910077265846336),(90,1098979476094623796),(92,68009936535594184767217704),(93,8892371100950370779329),(96,117108525670452),(97,8560118009300698333224),(98,65289004850688287698993284),(99,126456790515764),(100,5111788733727647288410589975748759),(102,8892402629996522873008),(107,83571205922840),(108,29139474259987),(111,9003002018100078477460),(113,869278850789204069),(114,8892344074404938064017),(115,132506655170753),(116,1013427027905683604),(119,101166613708840),(122,1130530513351966886),(124,8892393599154546573452),(126,1099002567986626732),(127,16980541645),(128,132506789158952),(130,1013427027905683616),(132,9298118361792853803060),(133,328779816906178577),(134,2072663),(137,1013427027905290373),(138,117108257234996),(141,137455128289455),(142,126458200227942),(143,139104328802517),(144,106114751766568),(146,1008927826794610844),(150,1013416031782568093),(153,132503030833192),(155,95118829854760),(156,12953575596),(157,12483674284),(160,106114617434265),(162,106114751537192),(164,132504104607784),(165,132506789388328),(166,106110388863028),(168,132506789404712),(169,414377898989232148),(174,1085493418036633776),(180,16980295873),(181,138553566331004),(186,60480052453449),(187,12953526312),(193,128105521127464),(195,66498890031566697129222185),(198,127004801294376),(199,623982231920542016982971785238),(200,15503515688),(202,76171219038349435975893189),(204,1035923583015108649),(205,12953526324),(206,8892344072205713907872),(207,131956026753228),(210,1026911433608568873),(211,1130524467044843668),(212,1080992019110232105),(214,7084301905715446415400),(215,8560320698775009525924),(221,106114886017169),(223,138552894808188),(226,131956496515276),(230,132507124637873),(234,391848903789715476),(240,436889300593090577),(242,16980549684),(243,16443416628),(248,132504104681649),(250,1466420),(265,1085495067438293168),(267,16980492481),(270,132506654875825),(276,12953239604),(281,12953116724),(282,106115623993396),(284,16980344884),(286,134153371811892),(287,117110337593396),(291,1085494517548261569),(294,463926292795170823),(305,127008761307271),(309,73752777004220180550230212),(310,360328107062009881),(316,56630687965263),(319,328789163828871193),(321,436871705521192977),(331,144296506903556984054941029831053173661721),(337,76171219011327288455594156),(338,106114013405334),(342,6789203507691837923351),(344,972895731106242695),(345,702645114753835061),(348,8301994212603360124980),(349,37480832969660160073408558),(350,1135026966690889852),(356,118211326083205),(359,436896997912944648),(366,328791911802544145),(367,238718270792998917),(368,2271884921785777626877429379833922),(369,3210062267335139647513),(371,9261337509272361509036),(377,16913400000),(381,8302030245798761463872),(385,250089278182088114108220383238),(391,72846340893926240267346056),(394,131398552445001),(406,869295894830612630),(407,972894631259168916),(412,17613974854745491238302311272268480516),(428,869292596295729306),(431,454917443333464069),(435,981897982156210240),(438,128108608250023),(459,860223266982592544),(461,436878302859436054),(470,139102986543277),(472,391842306719981593),(479,391830211957825556),(483,1013398437112578076),(487,137451907014810),(488,50033617788953),(493,60480052568134),(497,30225949719762040749342724),(498,127006546526383),(503,91816133845065),(506,138001461330070),(531,15052993570294320373764),(540,1031444175731146949),(547,463924642991120452),(552,12027664488512367419398),(553,16980238529),(561,138554572472344),(567,69519064501586092565635097),(568,8892199942722040471712),(570,50583239294995),(575,7895918115861831000198),(585,8486470664937689784454),(587,132506722296001),(591,990910679573102613),(600,55531914371117),(605,16913006689),(622,3800470685280138551328),(628,8892371100950370828488),(633,4401797920247911455337558224027788),(656,3726625148993387438105),(667,328785314934104084),(678,3800421132488487018521),(698,1040435979473903751),(701,454903699236659205),(706,71939646596776410226475208),(713,117661972824128),(718,8449622214436684669076),(719,3579051196402905620505),(776,1085473625820340369),(782,562979093835128857),(790,138552828133500),(800,85770229178396),(855,1080995317645164718),(916,16980476124),(929,1751936540138848260),(931,1769950938648330244),(937,1842008532686258180),(947,118210385412126),(951,16980476083),(955,106114818711702),(983,8892344074403931463833),(988,138552894521374),(1145,1134992872366907445),(1147,864775251229179968),(1152,1085495069048881318),(1220,47833453682713),(1222,9297884160865784561694),(1231,137455128600766),(1239,101715093749800),(1241,123708011643037),(1245,16980541676),(1274,139104395829405),(1294,869295894964707481),(1298,900803498021822473),(1300,2150190453584585897409895756611588),(1307,436895898602479645),(1311,1085498367650955437),(1318,414377898519330836),(1321,184665178586136593),(1333,16443621569),(1334,71939609680750471044972631),(1336,3579060203602160377881),(1341,3726571094801937383449),(1345,463893304023654407),(1349,1085498367650930864),(1388,8855401035659521876039),(1389,463918595878494230),(1392,1071983718196297894),(1409,130854635815084),(1421,9298185943824139460677),(1441,13429788193594314162225),(1471,25390246441303524251942918),(1473,139104395894989),(1476,328785315336847385),(1478,563005485335814217),(1479,56631627227183),(1482,59380540940324),(1483,262473817100029646078455365636),(1487,1085495069048963248),(1501,980480550969046753614878007362),(1507,16913399905),(1540,463926291520200745),(1544,4899495944),(1564,292763116192899092),(1566,1022438075987951764),(1583,16980517093),(1587,1049465172316979241),(1606,454892702778335252),(1616,16913006705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16c00e85dd0025 0x134c028401d8bc2 0x1a144fa8729098a 0x1784381811b0166) (w 0x30c080802680a3 0x26bc07781370266 0x2e5a013c1470102 0xdc097812b00de)) (q (w 0x9c418839b02ca 0x3dc2cb802303a2 0x239c3b388df10a6 0x12d400b88d911ca) (w 0x177400689f51706 0x1fc63340178bc2 0x1b2410784f30aba 0x134c0f880ad06f2))) (q (q (w 0x1dbc1e78199098a 0x134028818b0e52 0x5c2f1811b07b2 0x1774006868513ea) (w 0x317c2f0870300ae 0x43404f801d0016 0x6c39f873b0e6e 0x2c01982c88017)) (q (w 0x43404f801d0bc2 0x262005c01b0e7e 0x214c011872902a2 0x239446f89f50d0a) (w 0x5e0198b830d3e 0x5c10e80cd0e51 0x177400680178d0a 0x178400e800b0d3e)))) (q (q (q (w 0x1cfc086809f18be 0x5c008400b8036 0x5e2f0869f0bba 0x1b143648183007d) (w 0xd6407c8321034a 0x1dbc0c584c509a6 0x1a1401989f50e52 0x46c2f18c5f094a)) (q (w 0x13745cb401d8e06 0x7443008a4d044e 0xde2ee8010804f 0x2400785e1003a) (w 0x76086809f0016 0x17843948685006d 0x1463428124807f 0x214c07b80270ecd))) (q (q (w 0xd401f8589015e 0x239400b88e711d2 0xda00bc5e118be 0x142013c5e11706) (w 0x79411c89bb015e 0x7401388df002e 0x43404f85e10016 0x1842005c01b0e7e)) (q (w 0x3cc141882507b2 0x760268848802f 0xf2013c03d002e 0x12ea00bc849002e) (w 0xde1198737004e 0xfe25d86c50d3e 0x54201bc0370975 0x2543618b1b03c2))))) (q (q (q (q (w 0x249c41280370d3e 0x1cdc01f850b0a22 0x17742f08010807f 0x2c298862d007e) (w 0x2c0a01fc01b0e6e 0x177400886890272 0x18b425d80370d3e 0x3d2028c7370a62)) (q (w 0xaa408d826108ca 0xfc2f08051006e 0x2c25d85310c5a 0x8ca01bc01b0e6e) (w 0x12ec01b821d004e 0x9e005801b0e6e 0xde1ec817700c5 0x26a01fc5310c5a))) (q (q (w 0xc4ad8023005a 0x2542cf801c8047 0x21a4493803f0046 0x18d42478450803b) (w 0x1b3c51483e30f6a 0x28dc29e84750e8e 0xee41d58a4d043e 0x258c11980f702a6)) (q (w 0x24540118609012a 0x11b4001803512d2 0x1e4434801d006e 0x1cdc298862d004e) (w 0x7600d800b0976 0x9e25d86270079 0x240416680490051 0x5440c682a30d86)))) (q (q (q (w 0x9c4b1869f012a 0x9e25d87370292 0x1b7c38482630bcd 0x6cc34f83d90e66) (w 0x212453d802c8053 0x256c12482b10aca 0x2b8201bc5270aa2 0xa4232803707b2)) (q (w 0x193449380950d3e 0x1b8c2ba4029892e 0xa444383df0e66 0xb7a014c9370d3e) (w 0x1f9415d8743066a 0x3640278b43171e 0x2e5425a80e31092 0x53c1108c090022))) (q (q (w 0xd448a82330bbe 0x9402f8426806f 0x1124136854d0bda 0xe0c238832c804b) (w 0x9406b81f70282 0x177c0a78011096a 0xf7c2f287370466 0xdc4ad8007124e)) (q (w 0x221c3dc85e5013e 0x24dc48a84bb0e76 0xa9201bc0270e6e 0x29c406b80ab07de) (w 0x170403b403f813e 0x17742f080110872 0x14dc06e80eb10d2 0x75c119895b126e)))))) (q (q (q (q (q (w 0x15940504049924e 0xfc02480519092 0x3c4ad8007124e 0xa44b189370012) (w 0x13c3f68b428093 0x12fc02f80d90ea6 0x75c6048221172a 0x24542a88051005a)) (q (w 0xd63048937006a 0x6406b80ab01c5 0x12401a809f007e 0x9c0148963006e) (w 0x1cec0078009003a 0x6c00584bb0e6e 0x3e313804c8013 0xff450e80c906e5))) (q (q (w 0xe0c04b873306da 0x1a7c10e83d9092e 0x24dc06b800f12c6 0x29ec084823c801f) (w 0x1b7c3718a6d0492 0x256c34f87330dae 0x7623680bb07b2 0x18041af82cf0139)) (q (w 0x9e035891512b6 0x1bcc035802500e5 0xaf425a80270c12 0x29c444385e50bbe) (w 0x24dc48a801d12c6 0x2439d809f001e 0x6c39b800b0976 0xaec19a8c8c803b)))) (q (q (q (w 0x3640278b7f171e 0x88460484b5172a 0x17942ef814d057a 0x245400c824d110e) (w 0x24dc493800712b6 0x258c32684968033 0x744938019004b 0x12ec39d809f001e)) (q (w 0x3e00d87370016 0x91c00cc5dd0579 0x32345c78338803b 0x2dfc027805f0962) (w 0x2a0c06c81d70606 0x2e5425f85e3110e 0x245401682211812 0x256c300855112d2))) (q (q (w 0x21240a380e2804f 0x256c00e8963004e 0x24dc49380070bc2 0x11b42498848803b) (w 0x10d4604895a804f 0x6641bc40298826 0x37c0d386dd0236 0x21a415e85c10052)) (q (w 0x8a407585e10bba 0x63c0b2812901ba 0xf644b1888703ae 0x11b4013806b037e) (w 0x21241248b88804f 0x8a43bb83f50442 0x1ccc37180e712b6 0x29ea014c69f07b2))))) (q (q (q (q (w 0x212457080310492 0x256c01481470aba 0x1a7c2a883d901ce 0x3c49b801d004e) (w 0x6c00584bb0e6e 0x1a7c0cc400f8012 0x1ddc371811b0e66 0x21241ec8087028e)) (q (w 0x6200ec5310c5a 0x2094194815d0426 0x5a00cc6530506 0x8c43480250c4e) (w 0x11b40a680f30032 0x5e0ac85310c5a 0x3cc0b281d70f71 0xe403585310c5a))) (q (q (w 0x3c00e8017124e 0x2c25d87370e76 0xf2004c0090036 0xea007c4bb02a2) (w 0x240078177092e 0x2600d800b0976 0x2e37680ff00a5 0x2a441181bb07ed)) (q (w 0x59403383d902ee 0x8400589590a42 0x178c44281d70a62 0x1cfc4768bc702d2) (w 0x3cc00d80090e76 0x3bc15486ae8017 0x4a4229821702ee 0x3cc005853702be)))) (q (q (q (w 0x178c44281d70042 0x1cfc4768bc702d2 0x2e00d80090e76 0xcc2f085dd033d) (w 0x2f1c0b488470016 0x6c39d873f11da 0x162403d400b8012 0x7c1d68121143a)) (q (w 0xbc433400f8086 0x3c09c83f903fa 0x106400f80410086 0x3e4ac85dd033e) (w 0x1bb42ee80ff033d 0x2f1c0b48021001e 0x1cfc00488ed0016 0x5a42f0801b0e76))) (q (q (w 0x245e3873f11da 0x24d2005c01b0e76 0x2f1c0b4800b023e 0x1cfc39d800911da) (w 0x2e2e980098036 0x162007c10d013e 0x5e36086c518ce 0x52c34181330d91)) (q (w 0x18b439c85928033 0x9aa00dc00f0016 0x154c15e84390a36 0x15b437985d70b9a) (w 0x258c224801b0012 0x3c0058739013e 0x104c24f8c38803b 0xb840ff84470c82))))))) (q (q (q (q (q (q (w 0x148c25a85b3033a 0x17342a982bd0da6 0x744ad86010bae 0x258c49380050892) (w 0x3c65082f30e72 0x242b6800b013e 0x160ac80910036 0x1b94052802b0031)) (q (w 0x1a042a284d7022a 0x39437984390b3a 0x6740ff850f0226 0xd140d640198ada) (w 0x5c398837306ee 0x26bc07782ab0d12 0x23bc1de818711ee 0x6741e3850f0226))) (q (q (w 0xd9c00c88e50ada 0x6c2eb85cd05f6 0x14004800f05e6 0x142eb82fb008a) (w 0x221a002c01b0012 0x35c22485db1312 0x2439c8963124e 0x2c04f8005001e)) (q (w 0x11e413c809c802f 0x112402e8b8d0af6 0x262443740198c02 0x239c41884490bb6) (w 0x24002801711ba 0xdda002c00b013e 0x40402a8309072e 0x23cc412830f00b6)))) (q (q (q (w 0x59c0b781710206 0x26c04280830f5e 0x3740e481d51092 0x16cc07481050852) (w 0x175c2e68887057a 0x2c04f87390bb6 0x1400485130ad6 0x5e007801b05e6)) (q (w 0x1c2b5808d014d 0x2e5438c8186803b 0x239c477856b0442 0x40417d800711ca) (w 0x5c1b38429003a 0x6c00585cd0bae 0x2400782f3000a 0x20c41df8852800f))) (q (q (w 0x37400382b90182 0x1734437836701d2 0x1400b85db0bae 0x2400d800b013e) (w 0x3c0b58008800b 0x75442440078e72 0x30f42a280dd0ada 0x16140ca86d90dca)) (q (w 0x176c443809f0d3e 0x1c2d985d309d2 0x1ce42eb82bd0a1e 0xbcc00480050b9a) (w 0x15b4072400b801e 0x8840348824802f 0xb8c424809b002e 0x256c2d9800b02a2))))) (q (q (q (q (w 0x27c44384e9057a 0x1c2e985db0bae 0x2400285cd124e 0x1e39c800f05e6) (w 0x24c51f82e7008d 0x1c005c5130c9a 0x14179869f0012 0x28fc1734007801e)) (q (w 0x28fc023869f173e 0xd9c287869f02a2 0x142e680070bae 0x5e00782f30012) (w 0xf1c02283bd030d 0xd9c17d856d033a 0x175c00b84e911ca 0x6c00282f30b9a))) (q (q (w 0x2400785d311de 0x111414b401b800e 0x4c41e889890aaa 0x12d400b801b1062) (w 0x13a4437836711ca 0x174c2ed85d7013e 0x2400285cd11ba 0x1c47488d905e6)) (q (w 0x1434f800b001e 0x16007800905e6 0xfa400780750041 0xc0444007800a) (w 0x2e007809f0c5a 0x2a00bc00f08c5 0x31200dc0090ba6 0x15b410580b900e2)))) (q (q (q (w 0xff200ec17707b2 0xb744c68825028a 0x242f488690762 0x8e00283e9001e) (w 0xccc36982ad15b5 0x1cd44b088670c3a 0x26cc1ec83e90046 0x8e004800502ee)) (q (w 0x8cc11e81fb08fd 0x8c0f380c7046a 0xf64004801d002e 0x67a00ec09f000a) (w 0x1c42eb80c50226 0xf642b683830416 0x8640d740238b9a 0x18bc13f895b0bfe))) (q (q (w 0x104c35986b707b6 0x258c224854d04da 0x2212012c00f12da 0x2b642ed85590262) (w 0x27c012873512c2 0x7401180170352 0x6c00480050ba6 0x175c0e2401d800e)) (q (w 0xacc2fb832e804b 0x174c090815707fa 0xd141a1813b0bb6 0x2a41f289b306ee) (w 0x9401181770322 0x2eec4c4402787b2 0x221c000c3d10002 0x3c00489690bb6)))))) (q (q (q (q (q (w 0xa60358c11096a 0x25942ed80011109 0x1ac60880290e6a 0x5c25a8627004e) (w 0x174c04f80070046 0x1400d801d004a 0x2d402d40018012 0x66c11981f5047e)) (q (w 0x1400d800103ce 0x4c00880148003 0x207a003c5cd001a 0x2484420887f0216) (w 0x82c0ce8006802b 0x3402d40078ada 0x141c006c0130022 0x5440a48b9f1516))) (q (q (w 0x1b12008c69f0b9a 0x32009c50f0d12 0x134002401b8bae 0xc54362401d8002) (w 0x20e400c892d0d02 0x18b408e800311ea 0x12c00785d3013e 0x175c006850f0d62)) (q (w 0x400480050b9a 0xc540e64003803a 0xc2e9809f023a 0x400286b10096) (w 0x5dc1fb40038012 0xaa00cc00507b2 0x1b7c36b85b3086a 0x4b42378840803b)))) (q (q (q (w 0x14004869702ea 0x2a2c00e8c668047 0x12c00c80230e66 0x27c00385db0d62) (w 0x3401c80030ba6 0xf6400085cd0bae 0x5200cc009000a 0x9240ba83790252)) (q (w 0x28941a1869704ea 0x52419481f1039a 0x176c04f801905f2 0xe400185d3000e) (w 0xf642eb86b10096 0xe0008009000a 0x4c07e825f14d9 0x1b84371809f043a))) (q (q (w 0x267c53585d30dbe 0x175c00680030d3e 0x1400483d90b9a 0x173400d40018002) (w 0x1ac40254003820a 0x11b4002800b000f 0x2e00080090ba6 0x3600080090006)) (q (w 0x1cd444383b110d1 0xfa40078021002e 0x82c0fd820508da 0x174c04f8005001a) (w 0x11b400380090002 0x3600480050002 0x1cd401080110079 0x3c00485d300fa))))) (q (q (w 0xfa4000846d001a 0x4c45294011800a 0x5c39a898d104a 0xfa400785e90042) (w 0x27c006801f08da 0x72400880010ba6 0x360048005041a 0x1423680070011)) (q (w 0x240018001001a 0x10016 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s1970109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R u1 Z3 1),(R u1 Z3 1)⟩,Z817,Z1659,(R u57 Z2490 57)⟩,⟨⟨Z181,Z3975,Z181,Z181⟩,Z1023,Z1862,Z2791⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,Z1190,Z2034,(R Z3129 u63 63)⟩,⟨Z622,(R u91 Z1425 91),(R u111 (R u101 Z2304 101) 111),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z898,Z1732,Z2591⟩,⟨⟨Z291,Z4013,Z291,Z291⟩,(R u21 Z1049 21),(R u101 Z1889 101),Z2838⟩,⟨⟨Z507,Z4107,Z507,Z507⟩,Z1223,(R u57 Z2074 57),Z3201⟩,⟨Z690,(R u85 Z1487 85),Z2348,Z3604⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3933,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z930 u81 81),Z1763,(R Z2644 u123 123)⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,(R u21 Z1083 21),(R u37 Z1912 37),(R Z2906 u128 128)⟩,⟨⟨(R u91 Z544 91),Z4128,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u121 Z1271 121),Z2150,(R u64 (R Z3288 u63 63) 64)⟩,⟨(R (R Z749 u47 47) u143 143),Z1524,Z2373,Z3665⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,Z981,Z1808,(R Z2699 u124 124)⟩,⟨⟨Z462,Z4069,Z462,Z462⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4150,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1337 u94 94),Z2250,Z3385⟩,⟨Z789,(R u91 Z1591 91),(R u127 (R u111 Z2425 111) 127),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,(R u37 (R u1 Z1678 1) 37),Z2541⟩,⟨⟨Z186,Z3981,Z186,Z186⟩,Z1029,Z1868,Z2795⟩,⟨⟨Z495,Z4091,Z495,Z495⟩,Z1199,Z2048,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z654,Z1432,Z2329,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1749,Z2606⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R u127 Z2849 127)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1228,(R u121 Z2096 121),(R (R Z3208 u94 94) u128 128)⟩,⟨Z719,Z1503,Z2358,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1773,Z2676⟩,⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R Z2911 u128 128)⟩,⟨⟨(R u91 Z550 91),Z4134,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1288,Z2166,Z3321⟩,⟨Z777,Z1561,Z2378,Z3689⟩⟩,⟨⟨⟨Z160,Z3959,Z160,Z160⟩,Z990,Z1814,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z470,Z4073,Z470,Z470⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,(R u91 Z1368 91),Z2258,Z3424⟩,⟨Z795,Z1606,Z2435,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z190,Z3993,Z190,Z190⟩,Z1037,(R u37 Z1874 37),Z2802⟩,⟨⟨Z499,Z4095,Z499,Z499⟩,Z1213,Z2053,(R u64 Z3161 64)⟩,⟨(R Z670 u69 69),Z1447,Z2336,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3925,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1753,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z349 u69 69),Z4025,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2859⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,Z1232,Z2117,(R u127 (R u111 Z3257 111) 127)⟩,⟨(R Z723 u94 94),Z1511,Z2365,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z962 u27 27),Z1787,Z2683⟩,⟨⟨(R u65 Z440 65),Z4044,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1128 u94 94),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,Z3326⟩,⟨Z781,Z1582,(R u111 Z2413 111),Z3742⟩⟩,⟨⟨⟨Z165,Z3967,Z165,Z165⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1822,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z474,Z4079,Z474,Z474⟩,(R u85 Z1168 85),(R u111 (R u101 Z1998 101) 111),(R u121 Z2979 121)⟩,⟨Z603,(R (R u91 Z1389 91) u123 123),Z2267,Z3445⟩,⟨Z803,(R u64 Z1626 64),(R u111 Z2462 111),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1726,Z2587⟩,⟨⟨(R Z272 u5 5),Z4001,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1041,(R u37 Z1879 37),Z2813⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,Z1219,Z2057,(R u64 Z3173 64)⟩,⟨Z681,(R u21 Z1462 21),Z2344,Z3598⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3929,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,Z1758,Z2627⟩,⟨⟨(R Z376 u136 136),Z4029,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z533 u27 27),Z4124,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u57 Z1254 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z736,Z1517,Z2369,Z3647⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R u91 Z971 91),Z1798,Z2692⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1132 21),Z1958,(R u121 Z2932 121)⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,Z1329,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3352⟩,⟨Z785,(R u127 (R u91 Z1586 91) 127),(R u111 Z2417 111),Z3747⟩⟩,⟨⟨⟨Z176,Z3971,Z176,Z176⟩,Z1016,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2771⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,Z1182,Z2016,Z3105⟩,⟨Z615,(R (R u91 Z1393 91) u123 123),Z2276,Z3495⟩,⟨Z811,(R (R Z1655 u94 94) u128 128),(R u111 Z2470 111),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3892,(R u1 Z5 1),(R u1 Z5 1)⟩,Z818,(R u37 (R u1 Z1666 1) 37),Z2511⟩,⟨⟨Z182,Z3976,Z182,Z182⟩,Z1024,Z1865,Z2792⟩,⟨⟨Z489,Z4088,Z489,Z489⟩,Z1193,Z2042,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z643 u5 5),(R u91 Z1426 91),(R u101 Z2310 101),Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,Z1734,Z2592⟩,⟨⟨Z292,Z4017,Z292,Z292⟩,(R u21 Z1050 21),(R u101 Z1890 101),Z2839⟩,⟨⟨Z508,Z4109,Z508,Z508⟩,Z1225,(R u57 Z2076 57),(R Z3205 u128 128)⟩,⟨(R Z695 u142 142),(R u85 Z1488 85),Z2353,Z3608⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z932 u81 81),Z1765,(R Z2645 u123 123)⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u21 Z1085 21),(R u37 Z1913 37),(R Z2907 u128 128)⟩,⟨⟨(R u91 Z546 91),Z4129,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u121 (R u91 Z1274 91) 121),Z2152,Z3317⟩,⟨Z751,Z1525,Z2374,Z3666⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,(R u91 Z982 91),Z1810,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z463,Z4070,Z463,Z463⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4152,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1338,Z2251,Z3390⟩,⟨Z790,(R u127 (R u91 Z1592 91) 127),(R u127 (R u111 Z2427 111) 127),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,(R u101 (R u65 Z1692 65) 101),Z2547⟩,⟨⟨Z187,Z3983,Z187,Z187⟩,Z1030,Z1869,Z2796⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,Z1200,Z2049,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z666 u69 69),Z1434,Z2330,Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,Z1750,Z2610⟩,⟨⟨(R Z323 u5 5),Z4022,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u127 Z2850 127)⟩,⟨⟨Z513,Z4115,Z513,Z513⟩,Z1229,(R u121 Z2100 121),(R Z3209 u94 94)⟩,⟨(R Z720 u94 94),Z1506,Z2359,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z943,Z1774,Z2677⟩,⟨⟨(R u1 Z415 1),Z4041,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1294,Z2167,Z3322⟩,⟨Z778,(R (R Z1575 u27 27) u63 63),Z2379,Z3690⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,Z992,Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z471,Z4074,Z471,Z471⟩,(R u85 Z1159 85),(R u111 (R u101 Z1995 101) 111),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z597,Z4159,Z597,Z597⟩,(R u91 Z1373 91),Z2260,Z3425⟩,⟨Z796,Z1620,(R u64 Z2451 64),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z842 1) 21),Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z191,Z3995,Z191,Z191⟩,Z1038,(R u37 Z1875 37),Z2803⟩,⟨⟨Z500,Z4096,Z500,Z500⟩,Z1215,Z2054,(R u64 Z3162 64)⟩,⟨Z671,(R u21 Z1452 21),Z2340,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,Z1754,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R Z352 u69 69),Z4026,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u64 Z2867 64)⟩,⟨⟨Z521,Z4119,Z521,Z521⟩,Z1235,Z2124,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨Z724,Z1512,Z2366,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z967 91),Z1788,Z2685⟩,⟨⟨(R u65 Z441 65),Z4045,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z557 91),Z4141,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3327⟩,⟨Z782,(R u127 Z1583 127),(R u127 (R u111 Z2414 111) 127),Z3743⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1825,Z2753⟩,⟨⟨Z475,Z4080,Z475,Z475⟩,(R u85 Z1170 85),(R u111 (R u101 Z1999 101) 111),(R u121 Z2980 121)⟩,⟨Z612,(R (R u91 Z1390 91) u123 123),(R Z2270 u124 124),Z3470⟩,⟨Z805,(R (R Z1627 u28 28) u160 160),(R u111 Z2465 111),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1727,Z2588⟩,⟨⟨Z284,Z4003,Z284,Z284⟩,(R u21 Z1044 21),(R u37 Z1882 37),(R Z2830 u63 63)⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,Z1220,Z2064,(R u64 Z3174 64)⟩,⟨Z684,(R u21 Z1464 21),Z2345,Z3601⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,Z927,Z1760,Z2639⟩,⟨⟨(R Z377 u136 136),Z4030,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z2889⟩,⟨⟨(R Z538 u27 27),Z4125,(R Z538 u27 27),(R Z538 u27 27)⟩,(R Z1256 u27 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z741,Z1518,Z2370,Z3651⟩⟩,⟨⟨⟨Z149,Z3950,Z149,Z149⟩,Z972,Z1799,(R Z2695 u124 124)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u121 Z2933 121)⟩,⟨⟨Z566,Z4146,Z566,Z566⟩,Z1334,(R u111 Z2203 111),Z3372⟩,⟨Z786,Z1587,(R u127 (R u111 Z2418 111) 127),Z3749⟩⟩,⟨⟨⟨Z177,Z3972,Z177,Z177⟩,Z1017,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2777⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,Z1187,Z2020,(R u57 Z3111 57)⟩,⟨Z616,(R u91 Z1421 91),(R u37 Z2284 37),Z3498⟩,⟨Z813,(R (R Z1656 u94 94) u128 128),Z2472,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z819,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121)⟩,⟨⟨Z183,Z3977,Z183,Z183⟩,Z1027,Z1866,Z2793⟩,⟨⟨Z491,Z4089,Z491,Z491⟩,Z1194,Z2043,(R u121 Z3137 121)⟩,⟨Z645,(R u91 Z1428 91),(R u111 (R u101 Z2317 101) 111),Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,Z1735,Z2593⟩,⟨⟨(R Z294 u69 69),Z4019,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u127 Z2840 127)⟩,⟨⟨Z510,Z4110,Z510,Z510⟩,Z1226,(R u57 Z2080 57),(R (R Z3206 u94 94) u128 128)⟩,⟨Z710,(R Z1496 u94 94),Z2354,Z3609⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z933 u81 81),Z1770,(R Z2646 u123 123)⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,(R Z1102 u150 150),(R u101 Z1933 101),(R Z2909 u128 128)⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,(R u121 (R u91 Z1277 91) 121),Z2164,Z3318⟩,⟨(R u111 Z757 111),Z1553,Z2375,Z3668⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,(R Z985 u81 81),Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,(R u21 Z1145 21),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4154,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R Z1339 u94 94),Z2253,Z3412⟩,⟨Z792,(R u127 (R u91 Z1597 91) 127),(R u127 (R u111 Z2428 111) 127),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z823,(R u101 (R u65 Z1698 65) 101),Z2551⟩,⟨⟨Z188,Z3987,Z188,Z188⟩,Z1035,Z1870,Z2797⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,Z1201,Z2050,(R u121 Z3150 121)⟩,⟨(R Z668 u69 69),Z1437,Z2333,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,Z1751,Z2613⟩,⟨⟨(R Z326 u5 5),Z4023,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1064 85),(R u101 Z1896 101),Z2851⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,Z1230,(R u121 Z2106 121),(R (R Z3210 u94 94) u128 128)⟩,⟨(R Z721 u94 94),Z1507,Z2361,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,Z946,Z1782,Z2679⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z554 91),Z4136,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1296,Z2168,Z3323⟩,⟨Z779,(R (R Z1579 u27 27) u63 63),(R u127 (R u111 Z2411 111) 127),Z3691⟩⟩,⟨⟨⟨Z163,Z3964,Z163,Z163⟩,Z995,Z1818,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u121 Z2977 121)⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,(R u91 Z1378 91),Z2262,Z3427⟩,⟨Z797,(R u64 Z1621 64),(R u64 Z2455 64),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3905,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R u1 Z847 1) 21),Z1723,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z261,Z3997,Z261,Z261⟩,Z1039,(R u37 Z1876 37),Z2804⟩,⟨⟨Z501,Z4099,Z501,Z501⟩,Z1216,Z2055,Z3168⟩,⟨Z677,(R u21 Z1456 21),Z2341,Z3559⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z924,Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z372,Z4027,Z372,Z372⟩,Z1076,Z1905,(R u64 Z2874 64)⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R u57 Z1242 57),Z2135,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z725,Z1513,Z2367,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1796,Z2686⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u91 Z558 91),Z4142,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3328⟩,⟨Z783,(R u91 Z1584 91),(R u111 Z2415 111),Z3745⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2764⟩,⟨⟨Z477,Z4081,Z477,Z477⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z2981 121)⟩,⟨Z613,(R (R u91 Z1391 91) u123 123),(R Z2272 u124 124),Z3471⟩,⟨Z806,(R Z1653 u94 94),(R u111 Z2466 111),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z896,Z1728,Z2589⟩,⟨⟨Z287,Z4006,Z287,Z287⟩,(R u21 Z1045 21),(R u37 Z1885 37),(R Z2832 u63 63)⟩,⟨⟨Z505,Z4105,Z505,Z505⟩,Z1221,(R u57 Z2067 57),Z3178⟩,⟨Z687,(R u21 Z1467 21),Z2346,Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,Z928,Z1761,(R Z2641 u123 123)⟩,⟨⟨(R Z378 u136 136),Z4032,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z2892⟩,⟨⟨(R u91 Z541 91),Z4126,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u64 (R u60 Z3282 60) 64)⟩,⟨(R (R Z746 u47 47) u143 143),Z1519,Z2371,Z3661⟩⟩,⟨⟨⟨Z150,Z3951,Z150,Z150⟩,(R u91 Z979 91),Z1800,(R Z2697 u124 124)⟩,⟨⟨Z459,Z4067,Z459,Z459⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨Z567,Z4148,Z567,Z567⟩,(R Z1335 u94 94),(R u111 Z2214 111),Z3375⟩,⟨Z787,(R u127 Z1588 127),(R u127 (R u111 Z2420 111) 127),Z3756⟩⟩,⟨⟨⟨Z179,Z3973,Z179,Z179⟩,Z1019,Z1848,Z2778⟩,⟨⟨Z484,Z4085,Z484,Z484⟩,Z1188,Z2028,(R u57 Z3112 57)⟩,⟨Z617,(R u91 Z1422 91),(R u37 Z2285 37),Z3500⟩,⟨Z815,(R Z1657 u128 128),(R Z2487 u128 128),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,(R u37 (R u1 Z1677 1) 37),(R Z2537 u81 81)⟩,⟨⟨Z185,Z3979,Z185,Z185⟩,Z1028,Z1867,Z2794⟩,⟨⟨Z492,Z4090,Z492,Z492⟩,Z1195,Z2045,(R u121 Z3138 121)⟩,⟨Z647,Z1431,(R u101 Z2320 101),Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3918,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1737,Z2594⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u127 Z2841 127)⟩,⟨⟨Z511,Z4112,Z511,Z511⟩,Z1227,(R u121 Z2093 121),(R (R Z3207 u94 94) u128 128)⟩,⟨(R Z718 u94 94),Z1501,Z2356,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z934 u81 81),Z1771,Z2674⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R Z2910 u128 128)⟩,⟨⟨(R u91 Z548 91),Z4133,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u121 Z1280 121),Z2165,Z3319⟩,⟨Z771,Z1556,Z2377,Z3670⟩⟩,⟨⟨⟨Z159,Z3957,Z159,Z159⟩,Z989,Z1813,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z4072,Z469,Z469⟩,(R u85 Z1156 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z2943 121)⟩,⟨⟨Z592,Z4155,Z592,Z592⟩,(R Z1340 u94 94),Z2256,Z3417⟩,⟨Z794,(R u127 (R u91 Z1598 91) 127),(R u111 Z2430 111),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,Z1036,(R u37 Z1873 37),Z2799⟩,⟨⟨Z498,Z4094,Z498,Z498⟩,Z1206,Z2051,Z3158⟩,⟨(R Z669 u69 69),(R Z1446 u124 124),Z2335,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1752,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z331,Z4024,Z331,Z331⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2855⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,Z1231,Z2112,(R u127 Z3252 127)⟩,⟨(R Z722 u94 94),Z1510,Z2362,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z957 u27 27),Z1785,Z2680⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨(R u91 Z555 91),Z4137,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1305,Z2169,Z3325⟩,⟨Z780,(R u91 Z1580 91),(R u111 Z2412 111),Z3696⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,Z1001,Z1819,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z473,Z4077,Z473,Z473⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u121 Z2978 121)⟩,⟨Z602,(R u91 Z1384 91),Z2264,Z3428⟩,⟨Z801,(R u64 Z1622 64),(R (R (R Z2457 u44 44) u47 47) u176 176),Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u21 (R u1 Z849 1) 21),Z1724,Z2586⟩,⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1040,(R u37 Z1878 37),Z2806⟩,⟨⟨Z502,Z4100,Z502,Z502⟩,Z1217,Z2056,(R u64 Z3172 64)⟩,⟨Z678,(R u21 Z1458 21),Z2342,Z3560⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3928,(R u1 Z90 1),(R u1 Z90 1)⟩,Z925,Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z375 u136 136),Z4028,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u64 Z2879 64)⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z735,Z1514,Z2368,Z3645⟩⟩,⟨⟨⟨Z139,Z3948,Z139,Z139⟩,(R u91 Z970 91),Z1797,Z2689⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),Z1957,(R u121 Z2931 121)⟩,⟨⟨Z560,Z4143,Z560,Z560⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z784,(R u91 Z1585 91),(R u127 (R u111 Z2416 111) 127),Z3746⟩⟩,⟨⟨⟨Z175,Z3970,Z175,Z175⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2770⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,Z1180,Z2011,(R u121 Z2982 121)⟩,⟨Z614,(R (R u91 Z1392 91) u123 123),(R Z2274 u124 124),Z3488⟩,⟨Z809,(R (R Z1654 u94 94) u128 128),(R u111 Z2468 111),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1729,Z2590⟩,⟨⟨Z288,Z4009,Z288,Z288⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u127 Z2837 127)⟩,⟨⟨Z506,Z4106,Z506,Z506⟩,Z1222,(R u57 Z2070 57),(R (R Z3183 u58 58) u190 190)⟩,⟨Z689,(R Z1470 u157 157),Z2347,Z3603⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,Z929,Z1762,(R Z2642 u123 123)⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,(R u21 Z1082 21),(R u37 Z1911 37),Z2901⟩,⟨⟨Z542,Z4127,Z542,Z542⟩,(R u121 Z1268 121),Z2147,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R (R Z748 u47 47) u143 143),Z1520,Z2372,Z3663⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,(R u91 Z980 91),Z1801,(R Z2698 u124 124)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,(R u21 Z1141 21),(R u37 Z1962 37),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4149,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R Z1336 u94 94),(R Z2220 u123 123),Z3384⟩,⟨Z788,(R u127 Z1589 127),(R u127 (R u111 Z2424 111) 127),Z3765⟩⟩,⟨⟨⟨Z180,Z3974,Z180,Z180⟩,Z1022,Z1854,Z2790⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,Z1189,Z2029,(R u57 Z3124 57)⟩,⟨Z621,(R u91 Z1423 91),(R (R Z2299 u47 47) u173 173),Z3501⟩,⟨Z816,(R (R Z1658 u94 94) u128 128),Z2488,Z3872⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
