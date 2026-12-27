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
private def s1970121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (lf 417827) (lf 46734143692805) (lf 6510223393)) (node (node (lf 92919001391241) (lf 13087522846) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 8560262142083443769480) (lf 1080992019110232232)) (node (node (lf 46732801122309) (lf 14362894422) (lf 46732801122309) (lf 46732801122309)) (lf 62125695639569) (lf 132506252353743) (lf 67076786634802)) (node (lf 88520954912905) (lf 833265998702641304) (lf 1008925627771322520) (lf 3244301))) (node (node (node (lf 9463472261) (lf 100065222246416) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 125908377182341) (lf 55531981545509)) (node (node (lf 918828892453732493) (lf 15301640227) (lf 918828892453732493) (lf 918828892453732493)) (lf 10994736881380318609442) (lf 1695939) (lf 132507057823949)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 120407194820755) (lf 1482925) (lf 51133398294557) (lf 3227943))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 56628540203047) (lf 127007486189767) (lf 9003074083391570215076)) (node (node (lf 6493974569610265067656) (lf 131952670539816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417381) (lf 15906513101) (lf 132507192058063)) (node (node (lf 47832446984211) (lf 14362173526) (lf 47832446984211) (lf 47832446984211)) (lf 29140413874196) (lf 50583239688212) (lf 8255135803)) (node (lf 279240771163570190) (lf 12819325087) (lf 123709890928845) (lf 3178821))) (node (node (node (lf 40134925950981) (lf 10469531676) (lf 40134925950981) (lf 40134925950981)) (lf 1035923583082487942) (lf 44535120437257) (lf 9076870068535266394278)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 4058562945784431820814) (lf 1695943) (lf 132507192107241)) (node (node (lf 100615985488019) (lf 15772467302) (lf 100615985488019) (lf 100615985488019)) (lf 7010591510958326464662) (lf 14430036119) (lf 137455464202430)) (node (lf 10625756950164750401552) (lf 1515681) (lf 15101288607) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 97926090784102505085681668) (lf 15101272225)) (node (node (lf 6198790635083801870468) (lf 123155906297886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 745549) (lf 1007723)) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (lf 11879702673) (lf 114912724066449) (lf 2007251)) (node (lf 119307817394313) (lf 3959840795) (lf 549489738181656602) (lf 3211543))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 1630279) (lf 55531914428452)) (node (node (lf 9961593105864873598982) (lf 98967321215016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532079) (lf 1925339) (lf 132507057627309)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 14430150867) (lf 16443547861)) (node (lf 51129505521685) (lf 2072749) (lf 53332555702301) (lf 3195179))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 88859811120685952352403462) (lf 127007083520135) (lf 56631493189671)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1941677) (lf 13758931085) (lf 132507191861423)) (node (node (lf 47832446984199) (lf 125359358771296) (lf 47832446984199) (lf 47832446984199)) (lf 12416622757) (lf 8117540287063797563540) (lf 2056411)) (node (lf 18144022470673) (lf 1564855) (lf 123709890863261) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 43985364615176) (lf 132506789404901)) (node (node (lf 29139004465171) (lf 123157516910646) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 1695887) (lf 132507057856689)) (node (node (lf 118209782145159) (lf 16108052592) (lf 118209782145159) (lf 118209782145159)) (lf 9076653869361651826838) (lf 119311441764505) (lf 211114554949728)) (node (lf 10805829777) (lf 565315) (lf 1843407) (lf 3318163)))) (node (node (node (node (lf 106662426886276) (lf 3211649) (lf 106662426886276) (lf 106662426886276)) (lf 55528894341157) (lf 125907840344261) (lf 1013430876934635680)) (node (node (lf 1155085) (lf 15771877406) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 876623) (lf 2056427)) (node (node (lf 117110136283283) (lf 1597547) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 132506252353737) (lf 2023635)) (node (lf 7969822190145161576596) (lf 1532083) (lf 14832853147) (lf 3211553))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 47833655336967) (lf 130307766132933)) (node (node (lf 113811198697607) (lf 109962437656616) (lf 113811198697607) (lf 113811198697607)) (lf 3288703013) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 17044108140551) (lf 125358553464916) (lf 17044108140551) (lf 17044108140551)) (lf 12148170899) (lf 14430134419) (lf 2023639)) (node (lf 10805813403) (lf 16979959965) (lf 68725718556701) (lf 3178801))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 8486466157489772093634) (lf 56631426072614)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 1695823) (lf 16040714415)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 9003002018649834291348) (lf 8389615709)) (node (lf 53328528793617) (lf 105015911309471) (lf 139103053717661) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 10469859356) (lf 110510650499207) (lf 110510650499207)) (lf 22542538801160) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 29139004497941) (lf 15772074038) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 53331750412305) (lf 1085498367650955440)) (node (lf 17593863946260) (lf 101717107974297) (lf 123709622493385) (lf 3227907)) (node (lf 123705863938193) (lf 1614019) (lf 14698602655) (lf 3195245)))) (node (node (node (node (lf 4630585349) (lf 86871082516496) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 125907571875973) (lf 15504023779)) (node (node (lf 112709673787525) (lf 12080021539) (lf 112709673787525) (lf 112709673787525)) (lf 876589) (lf 1695949) (lf 68726792429613)) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (lf 16174686377) (lf 8265082710607389065360) (lf 2056371)) (node (lf 50029859676187) (lf 1532061) (lf 1810525) (lf 3309861))) (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 98530627489893313900199942) (lf 9003074085041039229124)) (node (node (lf 26940249612297) (lf 125355600674856) (lf 26940249612297) (lf 26940249612297)) (lf 486415151055273996) (lf 5167947789) (lf 62129856897071)) (node (node (lf 47830433718279) (lf 138552693194836) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 51132995510293) (lf 16577650871)) (node (lf 1302559) (lf 34638307647519) (lf 139103322218715) (lf 3309875))) (node (node (node (lf 22541666164743) (lf 86871887822876) (lf 22541666164743) (lf 22541666164743)) (lf 127005875364007) (lf 1646665) (lf 135805324288167)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 3154436111) (lf 7449731143) (lf 7584211025)) (node (node (lf 118208171548823) (lf 15772450916) (lf 118208171548823) (lf 118208171548823)) (lf 34088551858198) (lf 47834259308566) (lf 16980484317)) (node (lf 53328528744465) (lf 12819226783) (lf 9298167940976811278492) (lf 3342667))) (node (node (node (lf 110510650499205) (lf 10603487262) (lf 110510650499205) (lf 110510650499205)) (lf 101716168335525) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (lf 26941189333009) (lf 101553901283135817486237712) (lf 1007667)) (node (lf 88520954929301) (lf 12416622761) (lf 1008925627905638600) (lf 3326211)) (node (lf 15100813457) (lf 1613893) (lf 1695903) (lf 3162479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 55530236715013) (lf 53332488618016)) (node (node (lf 110511187435657) (lf 109961766567966) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 8560262142083443753096) (lf 893035)) (node (node (lf 83417800140907063963435012) (lf 15033172035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11216124826914795126800) (lf 123709085573265) (lf 2023669)) (node (lf 101715631349909) (lf 1531963) (lf 1794139) (lf 3244303))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 7822338331541218279556) (lf 59930162274341)) (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 1794255) (lf 132507057823917)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 5704933395) (lf 16980549861)) (node (lf 981886983952629915) (lf 1482909) (lf 53332555767885) (lf 3309863))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (lf 56628540137479) (lf 113812943986823) (lf 9003074085041038983332)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 14027432077) (lf 132507192058031)) (node (node (lf 30238650327047) (lf 15772336214) (lf 30238650327047) (lf 30238650327047)) (lf 3557064724) (lf 119311307530389) (lf 13946297033705294348346)) (node (lf 10805829783) (lf 1564859) (lf 139103322218709) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981531652230) (lf 43985364631620) (lf 9076843046387410583718)) (node (node (lf 15944596496403) (lf 109963377180726) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 16040714439) (lf 132507192107217)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925158) (lf 9076770979996205891734) (lf 1024113)) (node (lf 10805829789) (lf 1450145) (lf 15101255887) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3309947) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 97926681079912863791333380) (lf 15101206689)) (node (node (lf 7379382255801213173892) (lf 125354929586206) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 876621) (lf 1941739)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 16174686383) (lf 132506252353741) (lf 2007219)) (node (lf 119309428007049) (lf 8254873627) (lf 1810651) (lf 3277079))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 47834058006599) (lf 59380406452260)) (node (node (lf 87420906365063) (lf 100066832859176) (lf 87420906365063) (lf 87420906365063)) (lf 1925295) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 92484965266054652776169490) (lf 14698586323) (lf 16443547829)) (node (lf 51129237020685) (lf 2072733) (lf 68725987057693) (lf 3244331))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 127008023109831) (lf 61029808136231)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 15906611405) (lf 16040911055)) (node (node (lf 84022336846697872777953286) (lf 126458870415456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12416622741) (lf 9003002018649834406036) (lf 2056379)) (node (lf 53328528793629) (lf 12819226783) (lf 139103322218653) (lf 3293511))) (node (node (node (lf 79791760533807327459983364) (lf 123155772080156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663433) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (lf 11745419407) (lf 16040714383) (lf 1085498367919587536)) (node (node (lf 7895918115861830975622) (lf 16912449643) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653868811560468630) (lf 123709622509769) (lf 3162371)) (node (lf 15100813471) (lf 581699) (lf 15101190303) (lf 3309923)))) (node (node (node (node (lf 1089541) (lf 3342721) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 112713432342661) (lf 1859683)) (node (node (lf 24740957921293) (lf 131951999451166) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034107016) (lf 745539) (lf 1941613)) (node (node (lf 86321931657349) (lf 16107044931) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 123709085524113) (lf 2023603)) (node (lf 7969822186296669536392) (lf 1532059) (lf 1794259) (lf 3244321))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026919682631049348) (lf 56629748359175) (lf 130307766132901)) (node (node (lf 927828394321764486) (lf 116559507521576) (lf 927828394321764486) (lf 927828394321764486)) (lf 7315267629) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 14698569875) (lf 2023607)) (node (lf 10805813397) (lf 1135009372759752860) (lf 105181121531399715726917660) (lf 3211569))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 7896134315035445444742) (lf 60480052314150)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 3288719375) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 118207768879251) (lf 138553498501216) (lf 118207768879251) (lf 118207768879251)) (lf 30239992635415) (lf 1761367) (lf 8389501021)) (node (lf 18143888220177) (lf 12819325111) (lf 139103053652125) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 15771861020) (lf 92919001325703) (lf 92919001325703)) (lf 26391030841352) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (lf 16040452239) (lf 62127843418185) (lf 1085497268139327664)) (node (lf 13745371906056) (lf 12416639145) (lf 123709622493337) (lf 3252619)) (node (lf 15100813469) (lf 1630403) (lf 1794207) (lf 3244397)))) (node (node (node (node (lf 2483200005) (lf 9663963152) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 125908377247941) (lf 1053968771944571074)) (node (node (lf 95118293082253) (lf 12214255651) (lf 95118293082253) (lf 95118293082253)) (lf 385059) (lf 1679555) (lf 110016824881924623630434348)) (node (node (lf 117108257235077) (lf 116561655005256) (lf 117108257235077) (lf 117108257235077)) (lf 16174686353) (lf 8855446076609906966672) (lf 1859795)) (node (lf 10404368998033204142098) (lf 2072763) (lf 53332555817045) (lf 3326245))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 30239321546759) (lf 98531217785703672605851654) (lf 9003074085041039229092)) (node (node (lf 44533509398537) (lf 126455112319016) (lf 44533509398537) (lf 44533509398537)) (lf 11879686309) (lf 7315628109) (lf 13503521126143666798638)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 50583239802948) (lf 2056315)) (node (lf 17044242358287) (lf 1432179320012849198) (lf 123709890977949) (lf 3211583))) (node (node (node (lf 40133852209159) (lf 92369446043676) (lf 40133852209159) (lf 40133852209159)) (lf 127005338427527) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 5302181903) (lf 7584194609)) (node (node (lf 100615582834823) (lf 131956697071716) (lf 100615582834823) (lf 100615582834823)) (lf 30239925518358) (lf 5839044630) (lf 1139548161054703836)) (node (lf 10625473221738958618640) (lf 1564849) (lf 9298154428528259072156) (lf 3178833))) (node (node (node (lf 92919001325701) (lf 92369580261406) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688745) (lf 101553901350691461298487312) (lf 811091)) (node (lf 88520954929289) (lf 12416622745) (lf 1008925627905638552) (lf 3350935)) (node (lf 8264866511433774596240) (lf 46734412161093) (lf 1008926177661403294) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 55531042086981) (lf 15101305049)) (node (node (lf 110512261177481) (lf 116558836432926) (lf 110512261177481) (lf 110512261177481)) (lf 128104447385737) (lf 647245) (lf 909419)) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702697) (lf 123709085556937) (lf 2056437)) (node (lf 119307817394325) (lf 4228341787) (lf 8255152219) (lf 3178773))) (node (node (node (lf 11074084997) (lf 109960827043856) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 8412634141899923931268) (lf 59380406698052)) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 1925327) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 13422649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 6107619411) (lf 16980549845)) (node (lf 1286173) (lf 2072757) (lf 68725987057749) (lf 3326247))) (node (node (node (lf 10134560903) (lf 109961363914776) (lf 10134560903) (lf 10134560903)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 1892455)) (node (node (lf 7674638256168252850316) (lf 100067638165556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 14832738501) (lf 16175194319)) (node (node (lf 47830836371463) (lf 131955757547606) (lf 47830836371463) (lf 47830836371463)) (lf 12148170917) (lf 121510330785941) (lf 2072827)) (node (lf 1318945) (lf 12819292335) (lf 123709890928797) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 40136872591368) (lf 9076870068535266164902)) (node (node (lf 29138736029715) (lf 116560447045686) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 13893165199) (lf 132507192074417)) (node (node (lf 100615985488007) (lf 138553901154406) (lf 100615985488007) (lf 100615985488007)) (lf 9076653869361651925142) (lf 123709622509781) (lf 1024097)) (node (lf 88521357598865) (lf 104465954111648) (lf 1843415) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3342715) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 97926681115943859833552900) (lf 123709890961569)) (node (node (lf 7379454313395251101828) (lf 126454441230366) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 647235) (lf 1958123)) (node (node (lf 117108257235091) (lf 876611) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 123709085556881) (lf 2056439)) (node (lf 6789122479188201341064) (lf 549473243359494170) (lf 14832853203) (lf 3162395))) (node (node (node (lf 11074183301) (lf 126453501706256) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 56630151028807) (lf 130307497681061)) (node (node (lf 96217938927759) (lf 11274838056) (lf 96217938927759) (lf 96217938927759)) (lf 128655344124076) (lf 1679437) (lf 139104127590573)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 14295916691) (lf 16443416757)) (node (lf 414348759850500108) (lf 16980025517) (lf 68725718556749) (lf 3309867))) (node (node (node (lf 13355835527) (lf 125354526933016) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 127007486173319) (lf 60480052543558)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 15906480269) (lf 16040911023)) (node (node (lf 84023517438318590189256710) (lf 15033262176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443154581) (lf 9002984002601856041108) (lf 16846119099)) (node (lf 18144022437905) (lf 1564847) (lf 139103053717709) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 125354795368476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 7896026205551422750854) (lf 16913358972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639157) (lf 123709622509721) (lf 3187075)) (node (lf 10805813401) (lf 680003) (lf 1843359) (lf 3342691)))) (node (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 125908377215173) (lf 6913040483)) (node (node (lf 9887797121270329483268) (lf 138549069316126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 385069) (lf 876635) (lf 62129722662989)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 16174686381) (lf 132505178546321) (lf 2056419)) (node (lf 7969822190145161576584) (lf 2056379) (lf 2056411) (lf 3178789))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 927837191354310790) (lf 117659019165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 3020201997) (lf 6241755205) (lf 1957999)) (node (node (lf 47830836387863) (lf 15772319828) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 8043744303020015894674) (lf 16577781975)) (node (lf 14832345237) (lf 1564735) (lf 105181121517887267174711324) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 8486430125394151096454) (lf 131407277777095)) (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 7449747535) (lf 1974385)) (node (node (lf 87421443301511) (lf 126459138850916) (lf 87421443301511) (lf 87421443301511)) (lf 34638307581975) (lf 5839142982) (lf 68727664902236)) (node (lf 53328528777241) (lf 12819292335) (lf 8265136760400524181660) (lf 3260747))) (node (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 26391030824968) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 29138736029701) (lf 138550679928886) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 53331750395921) (lf 1007715)) (node (lf 17593863946248) (lf 12416639129) (lf 119311307448473) (lf 3260675)) (node (lf 10805780625) (lf 1728707) (lf 1761487) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 117111747289221) (lf 1876069)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 483375) (lf 1794253) (lf 110016824868412175078228012)) (node (node (lf 117110136316053) (lf 117661166649416) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 1728595) (lf 1859763)) (node (lf 10404369013426366930962) (lf 16980074677) (lf 53332555816989) (lf 3162407))) (node (node (node (lf 2617434119) (lf 98966247473176) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 98531217821735768159698950) (lf 8707908163813707907236)) (node (node (lf 2951695233922430500872) (lf 11275165736) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1450157) (lf 14027432133) (lf 13503516619794991923246)) (node (node (lf 30238650327059) (lf 125358687682646) (lf 30238650327059) (lf 30238650327059)) (lf 3557179428) (lf 50583239802900) (lf 8389615707)) (node (lf 144132232251097102) (lf 1432179320012783646) (lf 139103053766869) (lf 3244351))) (node (node (node (lf 22541666164741) (lf 98966515908636) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298439) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 14027448519) (lf 7583965233)) (node (node (lf 118207768879239) (lf 138553766936676) (lf 118207768879239) (lf 118207768879239)) (lf 34088551759894) (lf 14564384967) (lf 2023615)) (node (lf 10625756950164884652048) (lf 1564833) (lf 15101288663) (lf 3211601))) (node (node (node (lf 110511187370117) (lf 98966650126366) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402149) (lf 8560226109437932765320) (lf 1080992019110461640)) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (lf 26941055115281) (lf 123709085573321) (lf 811059)) (node (lf 101715631349911) (lf 101716973658265) (lf 977398781112287384) (lf 3178761)) (node (lf 303139) (lf 55530505183301) (lf 1843297) (lf 3244399))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 55531042021381) (lf 15101304993)) (node (node (lf 110512261243017) (lf 117658348077086) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160329) (lf 630851) (lf 876643)) (node (node (lf 83418980840616371454885892) (lf 15301640259) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 132505178579145) (lf 2007267)) (node (lf 119309428007061) (lf 8254906427) (lf 6241869851) (lf 3277077))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 8412670172895966150788) (lf 59380406698020)) (node (node (lf 9961593105863934074886) (lf 16912449571) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925293) (lf 1794243) (lf 139104396091565)) (node (node (lf 7822230220957683957892) (lf 15772221512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959873587) (lf 5839151123) (lf 16980549813)) (node (lf 51129237069845) (lf 1417373) (lf 53332555767837) (lf 3162411))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (lf 88859811084653856798556166) (lf 118210990497927) (lf 61029808365639)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417357) (lf 15906480325) (lf 16175194287)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 9003002018649834406084) (lf 16980599003)) (node (lf 18144022470681) (lf 12819292319) (lf 139103322218701) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 43985364631560) (lf 9076870067985174806694)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 1958095) (lf 132507191877809)) (node (node (lf 118209782210711) (lf 16107044971) (lf 118209782210711) (lf 118209782210711)) (lf 9076626847213796245654) (lf 119311441764553) (lf 925793)) (node (lf 10805829785) (lf 1597507) (lf 15101255839) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3178881) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 117111747322053) (lf 123709890896033)) (node (node (lf 7379454317793297612932) (lf 10604077086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118005452542083208) (lf 745551) (lf 1925347)) (node (node (lf 117108525670547) (lf 1925187) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 132505178579089) (lf 2023651)) (node (lf 7969714099905612644488) (lf 1564859) (lf 16846135515) (lf 3244315))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 810742502202318980) (lf 56630687899719) (lf 125909316706469)) (node (node (lf 113811198713999) (lf 13087604776) (lf 113811198713999) (lf 113811198713999)) (lf 1417261) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 14698602707) (lf 2023655)) (node (lf 414348759850450956) (lf 16980025501) (lf 51132995575837) (lf 3326251))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 127008023044231) (lf 60480052543526)) (node (node (lf 5570207763) (lf 117659824472116) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 8707854109071898083468) (lf 131407143362735)) (node (node (lf 87421443301523) (lf 15772418144) (lf 87421443301523) (lf 87421443301523)) (lf 9002839869819446395028) (lf 9003002017000365523092) (lf 2072701)) (node (lf 53328528793625) (lf 1564831) (lf 121510330736797) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 26391030841380) (lf 128106595147913) (lf 132506789404873)) (node (node (lf 15944596496389) (lf 12214689846) (lf 15944596496389) (lf 15944596496389)) (lf 12819226767) (lf 53331750412361) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 119311441666201) (lf 3195139)) (node (lf 10805813393) (lf 811075) (lf 1794263) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 85771570872336) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 117111478853765) (lf 106993846205060452603936802)) (node (node (lf 9887797121271134789636) (lf 11274616867) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 483373) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 11879653521) (lf 132506252353681) (lf 2056403)) (node (lf 7969822190145161560200) (lf 1532085) (lf 1794203) (lf 3227941))) (node (node (node (lf 1543577607) (lf 86871619387416) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 56630687883271) (lf 130307497435301)) (node (node (lf 44531361898505) (lf 123156577386536) (lf 44531361898505) (lf 44531361898505)) (lf 7315234853) (lf 7315497029) (lf 62129856897103)) (node (node (lf 30238247673863) (lf 131955623329876) (lf 30238247673863) (lf 30238247673863)) (lf 837769598330101906) (lf 1744981) (lf 16577781943)) (node (lf 8117288054694580748428) (lf 34638576148511) (lf 123709890978005) (lf 3277107))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 5436465167) (lf 7584211053)) (node (node (lf 100615985504407) (lf 15301697636) (lf 100615985504407) (lf 100615985504407)) (lf 34088551858214) (lf 5839142934) (lf 16980599021)) (node (lf 53328528777233) (lf 12819292319) (lf 9298167940976811344028) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 138548935098396) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824421) (lf 119311039013001) (lf 132506789388457)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 53331750363153) (lf 1007699)) (node (lf 17593863929864) (lf 101717107875993) (lf 123709622395033) (lf 3293443)) (node (lf 15100813465) (lf 1859779) (lf 1761439) (lf 3342701)))) (node (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 125907840311429) (lf 59930162520133)) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (lf 876603) (lf 1925325) (lf 139104396091621)) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 5839167571) (lf 1728691)) (node (lf 10404369013426501148690) (lf 16980074653) (lf 68725718605909) (lf 3211559))) (node (node (node (lf 4764917767) (lf 100065759117336) (lf 4764917767) (lf 4764917767)) (lf 56627600613383) (lf 118211393167559) (lf 9003056068993060733092)) (node (node (lf 2951695242168969052172) (lf 15771959336) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 15906250925) (lf 14832771277) (lf 16175194343)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 3557179412) (lf 46734747664404) (lf 8389615675)) (node (lf 279240771163602958) (lf 12819325111) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 100066027552796) (lf 40133852209157) (lf 40133852209157)) (lf 819750800968704134) (lf 44535120453641) (lf 9076870068535266394310)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468943) (lf 1712335) (lf 508967238280806448)) (node (node (lf 118209782161559) (lf 15435915366) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841255) (lf 14564384919) (lf 1958079)) (node (lf 10625756950164884619280) (lf 1515697) (lf 1843419) (lf 3244369))) (node (node (node (lf 110512261111941) (lf 100066161770526) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335497) (lf 8560262138234951729288) (lf 1049465172316979368)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 132505178595529) (lf 679987)) (node (lf 119307817394327) (lf 12416524441) (lf 1008925627905540248) (lf 3178765)) (node (lf 319523) (lf 55531042054213) (lf 6510321697) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15523a1c6890e85 0x10d42aa4971885e 0xd84389836892e7 0xda6196836486c3) (w 0xab24bac51f0aad 0xcfa4bbc3c3079a 0x25ee190897981f2 0x25f632886fd06b5)) (q (w 0x190a4bfc42f0ab5 0x198231ec63d0e0e 0x5c2321c7130e3a 0xbc21249818276) (w 0x1d6c2a3854b0d3e 0x1d1e29587250e8e 0x15224c1c6ff0aad 0x152a2a4c5510e12))) (q (q (w 0x1546392875b0e2e 0x51c4c2c32106b1 0x1c943a2875a930f 0x48c20b854c9313) (w 0x2636078833e9317 0x24c24c7c1350ab5 0x264649b89390d3e 0x264e4a981eb1129)) (q (w 0xf061e083cb0559 0x23324cac6150c99 0x152a4cbc8cb0aea 0x147c2aa4999823a) (w 0x267636382f49337 0x267e0fb81e71111 0x26864598573116d 0x24ba4d1c3a510ad)))) (q (q (q (w 0x246a4d2c91f0aea 0x26964d285770ae6 0x24ea4d3c5f710f9 0x24724d4c91f0ade) (w 0x26a64d4856d0aee 0x1d141e486bf0ec1 0x223444a88930e6e 0x1bec31449ab90fe)) (q (w 0x26be1eb8364935b 0x19e431c49b18e66 0xdd41bf88aa9367 0x20fc1b9883a936b) (w 0x111433149b7936a 0x26ee14e819e9373 0x20ea4dec4450ac5 0x151a4dfc37b06f2))) (q (q (w 0x1cb44cc49c1881e 0x270e0f688589333 0xab20a5c7890295 0x103c2a44789861a) (w 0x271e2888610938b 0x22a24e4c3210681 0x24da4e5c37b06fe 0x1f5a4e6c8db023a)) (q (w 0xa8424b87ad0fd2 0x1a3436382ac939f 0x2746376839b0752 0xf924e9c4470021) (w 0x1eba4eac1e7079e 0x152a3d7c2a10ef6 0x1ccc1b249d78a52 0x276e128836093b3))))) (q (q (q (q (w 0x152a4eec6fd0c51 0x12024efc5d10e4a 0xab24f0c47f097a 0x92c1b049e38576) (w 0x279e1e982ac93cb 0x274a4f4c1f711a1 0x7dc49d49d387e6 0x1c4438f836693d7)) (q (w 0x27be37f853e93db 0xa423d6c7ad0541 0x1baa4f8c67304aa 0x131425549f3898e) (w 0x27d630884e10b16 0x27de186821b0525 0x65a4fcc31907c9 0x424fdc1ed022a))) (q (q (w 0xc6414848819102 0x173c4e249fd8cf6 0x2806041818e93ff 0x1c82501c4150c7d) (w 0x1bfc19f4a058e9a 0x28260a38836940f 0x1dc240ac0671029 0xc3d58a0b900a)) (q (w 0x18fc16286b0941b 0xeb41564a0f8c72 0x282c3e943ad873a 0xcf2505c4970006) (w 0xc841ab4a118642 0xe7c1d882ac9427 0xec63bd8778873f 0x18923bcc33101bd)))) (q (q (q (w 0xab23bdc53b0df6 0xda41a783d10582 0xccc39043d1865a 0x285e106826e942b) (w 0x14f250cc3330559 0x12aa50dc5a701fe 0x1bc437684dd0d52 0xafc3754a1d87e6)) (q (w 0x287e37586b30de2 0x5d2510c74b0559 0xe9c1e04a23826a 0x14ea512c1e307ca) (w 0x3cc42e4a2787fe 0x1dcc3b880029453 0xd0437f853c8ee3 0x1bc426086b28ee7))) (q (q (w 0x18c0ba4a2b8dda 0x28162978a04945b 0x234a517c06908c9 0x238a518c8cb07fe) (w 0xd92519c8eb07fe 0xab251ac2591432 0x28341504a37849e 0x1eae3d582a0941b)) (q (w 0x125a51cc6fd06ad 0xe5c15647d38fa6 0x28f607c83409477 0x2162514c0f91451) (w 0x4cc1ae4a3f8756 0x1db43b580029483 0x21dc2d3853c8ed7 0x290e09d85588edb)))))) (q (q (q (q (q (w 0x156a522c3c90ec1 0x1a445104a478252 0x292609b81749443 0x1d82525c1cf1445) (w 0x4d443f4a4d8e8a 0x2946190835a949f 0xd6a529c40f0905 0x18fa52ac5590dfe)) (q (w 0x3d40bb4a578842 0x296e106827094b3 0xd923c6c8070f19 0x10842a44a5d863e) (w 0x2986070854e94bf 0x1c8252dc06914b5 0x65a531c52d066a 0xe8451d4a65810e))) (q (q (w 0x299e294854c9477 0x29a61a086fd0c4d 0x29ae37884c10dd9 0x1932536c06904e5) (w 0x28ea537c5590df6 0x14f2538c3e50612 0x140b54a738b62 0x1b341564a75800e)) (q (w 0xb9c15e831c94ef 0xe641564a7987ca 0x299a53dc3e5057a 0x14c42b14a678aca) (w 0x209253ec73902c6 0x28ea412c06900c6 0x221253fc3a512da 0xe9c1564a81826a)))) (q (q (q (w 0x20243e14a838732 0x14402983668f87 0x2a1e37d8650950b 0x982544c6190cc1) (w 0x27b41b28a8b85d2 0x2a145454a8d8e3e 0x57c2b1836706ca 0x65c012834e950b)) (q (w 0xc2c1f24a8b8232 0xf941e28a82951f 0x2a441858a829523 0x2a5628286109527) (w 0x1a643aa4a978b8e 0x142c2e486109533 0xb8c0ad82609537 0xd8a54ec36306ca))) (q (q (w 0x2a7e1e487610cae 0x642550c12906cd 0xf92551c1950046 0x4a41b24aa585c6) (w 0x29c41e68a3a954f 0x9641b14aa983f2 0x2ab654385589557 0x2abe39983c906c5)) (q (w 0x24a2558c76310a9 0x1562559c945085e 0xb944f14ab5885e 0x2ade0fb83e493c7) (w 0x1d8255cc11d0a99 0x2aee39786670e2a 0x11a255ec72f0cc5 0x1c741a74abf87f2))))) (q (q (q (q (w 0x14a455c4ac18e0e 0xb9c3b04ac38e5a 0x1bc2562c97707ca 0xa563c6750a22) (w 0xbc437743b18762 0x11a2564c30b07ca 0xc2c51d4acb80ce 0xf145528362959b)) (q (w 0x1c143818a44954b 0xf941e28a3a959f 0x23cc0a3889295a3 0x2b56217865295a7) (w 0x98256bc0ab018d 0x1d841b186c70d7e 0xf544f34ad98e66 0x1cac116834e93cf))) (q (q (w 0x2b7635a876095b7 0x1d8456fc2ed06c5 0x2b86399874507aa 0xcb41b482e906cd) (w 0x2b8e30a864e85d3 0xda2555c7371555 0xb041a74ae58e6e 0x1c002816c95cf)) (q (w 0xe561ca872095d3 0xda2575c2e306c1 0x18543284aed93ce 0x2bb2578c42f15df) (w 0x1ccc1b44aed8e66 0x28843b043698792 0x2bd620a823095e7 0x25ba57bc34f0a9a)))) (q (q (q (w 0xf9257cc8330602 0x2bf60f58afb8782 0x152a57fc51f14e5 0x1d8c46d4b018b86) (w 0xea41cd82ac9607 0x2c1e07f8a72960b 0x2c2615182a90765 0x2c2e58282e71499)) (q (w 0x197a586c7190ec1 0x2bac1f24b0f8c32 0x9c2a64aeb878a 0x2c4e1e383609623) (w 0x2c5619681571361 0x2c5e44a814711e9 0x1902566cacd15a1 0x23b2568c75b0e2a))) (q (q (w 0x257258cc88d028e 0x5b258dc92b07fe 0x8c258ec32d0662 0x115a58fc0290586) (w 0x1a34369445787e6 0x11461f984508da7 0x186a22ac3f308a9 0xfcc229461b87ee)) (q (w 0x14d61fa853488a7 0x108a213c3f1084d 0xfc4212442387e2 0x1abe34586ae884b) (w 0x1aca358c68b0d61 0xdb41b446b38d16 0x2c561b88b1486d3 0x1a72561c5691585))))))) (q (q (q (q (q (q (w 0x1a0c34d469d8d06 0x9160ff82448d37 0x91a124c1ff0491 0x804195424783fe) (w 0x10361f4840c8657 0x10e2205c3e90815 0xfac21e443987d6 0x10ee1f5843a887b)) (q (w 0x1aea10ac1fd0429 0xfa420446bb8d0a 0x1af634286bc8813 0x85a30bc6870c2d) (w 0x7f410c421783fa 0x27ee1bd89fa8433 0x27da4f8c07713e1 0x1ca450149f786f2))) (q (q (w 0x295e3948a569407 0x2b4255cc72d1571 0xfc44fa4ad18e46 0x28d639b8a3493eb) (w 0x2a3250ec2a71439 0x129c3a34a8d8e22 0x2a7e3998a9e8e8f 0xa174c2e907a1)) (q (w 0x1dbc00143d18eee 0xe3ba80028edf 0xa823bac7a70541 0x1edc19542a18f52) (w 0xcae3dc832a8eef 0x125a3d3c7cf092d 0x1f5424b47a98fa2 0x1ee63eb84968f6f)))) (q (q (q (w 0x185a24bc7d9092d 0x1fac30b47cf8fda 0x1f4640687428c2f 0x1e723a1c80b0e85) (w 0x201c3fc479d900e 0x1dd640387748fab 0x1fc23d3c8070f4d 0x20243b747d79012)) (q (w 0xa8640482a08edf 0x1e5a3d4c8090f51 0x20143d04797900a 0x1f1640287c48f43) (w 0x1eda001c7ff0005 0x1fa43e547b78ffe 0xf463f483d08f97 0x1e6a3dcc7e90f71))) (q (q (w 0x1efc3d2479b8f7e 0x128625080108f4b 0x421fac3f50021 0x244400843f187e2) (w 0xf9e1f380108f7f 0x421f9c3f30021 0x126c00843f787ee 0x129e25380108937)) (q (w 0x423ecc8af0021 0x23e400847e99212 0x1fb647e80108fd7 0x423f8c9190021) (w 0x240400847f9922a 0x201647080108fff 0x42403c90b0021 0x241400848099086))))) (q (q (q (q (w 0x203646480109017 0x42411c8230021 0x3c255401190c6 0x2600484aa801f) (w 0x1f3a006c00d0955 0x80c30b44ab8406 0x1f3e51a83608c2f 0x2c2a3a3c49d0e8d)) (q (w 0x1ce4542484387b6 0x22be1068a6890c7 0x2326006800907e9 0xcf2470c20d0c55) (w 0x232247cc20d13ba 0x14ac34586a50bd2 0x170c2a585510a5a 0xc8c50648c98e4a))) (q (q (w 0xcfc10588fd864a 0x105424149018686 0x8c2482c5110cea 0x24261a78ae7004a) (w 0x242e0ad815107e1 0x94c488c7370cc5 0x1a8428586ea922b 0x177c2f4800c9233)) (q (w 0x29a616486ae946b 0x15462a88549098e 0xaec1194a858b86 0x95433989f1051e) (w 0x88c198834e93e3 0x2c864f389d89617 0x2352591c0ff0a7d 0x1bb2592c8cb085e)))) (q (q (q (w 0x1dc2593c6710d7e 0x155c2ad85270862 0x242c1f9847e9653 0xd3a595c15102b6) (w 0x29a43ad4b2d8442 0x266429683f094d3 0x131c5344b2f8a92 0xf4c4f14b318a8e)) (q (w 0x190c148828f06c6 0x94c39986bf0ce2 0x1a8c1278a2087a7 0x1afc59387610cc2) (w 0x2cce33b86190e5e 0x210c59ac3cd07c9 0xf141f24843960a 0x2ce61fc854e966f))) (q (q (w 0x2cee17282ef0181 0x148e29185211415 0xcfa59ec0f302ed 0x8fc50649ef93de) (w 0xc241564a0d8472 0x4b43b843138626 0x346068819a967f 0x5da0cdc7170ac5)) (q (w 0x8f45714b4181de 0x7fc0fe826e9687 0x4b41948358968b 0xdb40b389ae968f) (w 0x14ea4d7c739065a 0xf3c43f4b498b36 0x4cc0b84b4b8792 0x187e30f8700969b)))))) (q (q (q (q (q (w 0x28a3c3c0030f0d 0x4cc0ba44c98992 0x189c1078408969f 0x38c0b84b518c4a) (w 0x8f43284b53825a 0x2d5e221847a96ab 0xf425acc5cd1381 0xffc2344b5b81c6)) (q (w 0x8ec1ad4b5d80d2 0x2d862cc853c96bf 0x5d25b1c36d06c9 0x22825b2c0590262) (w 0x80e0fe82030c4e 0x5d2450c137167d 0x4cc1ac4b3f80d2 0x11144ca896496cf))) (q (q (w 0x159c2a54b698852 0x262e396898a96d7 0x14ea5b6c58b0bb1 0x9c25b7c3ed07d2) (w 0x2dc602c8175007a 0x1eca5b9c9af1129 0x2dd6181869b0fae 0x1ec25bbc2b30966)) (q (w 0x18aa3d8c3030eea 0x1e9c3ed4b79803a 0x1ea41f78b5096f7 0x1f0e27c87dd0f86) (w 0x1f1a3eec2b30d35 0xfa400e84090762 0x5d4135835a96a3 0xfac1f48a2e96fb)))) (q (q (q (w 0x2e0637e865096ff 0x2e0e0b481630fe1 0xb3c1ae4b859316 0x289c27c4b8785a2) (w 0x10143bd4b898a42 0x83c3b84b8b8d2e 0x5d4138812b0262 0x1f4c3ed84f900d2)) (q (w 0x1e1c08341318f4e 0x1e1e4d789aa820f 0x2b8a3edc03f0ca1 0x5da5c6c2d5059e) (w 0x189a5c7c05d01ee 0x10142914b918c2a 0x2e4e5b7853d0a82 0x2e561d283a310ed))) (q (q (w 0x245a01ec03d0fb5 0x2ddc31347db874a 0x2df45c3826d0dfa 0x1f743134b8782ea) (w 0x150413686fb095e 0x22525cbc1770a7a 0x12bc2044b998bee 0x18ac25987dc9737)) (q (w 0xec43f987c71736 0xe945cc44b38ee2 0x80a5cec7651737 0x1bc2101c29b16ee) (w 0x1854312429b8d7e 0x2e861c28588973f 0x2e5c09587710fe5 0x2dbc5c78b6502e2))))) (q (q (q (q (w 0x2e5e0ce81be8fe7 0xa5c24784d70776 0x12bc1ff830309f2 0x2e225d1cb770ef6) (w 0x6fc0ce848f0912 0x2e8c14e82d105a6 0x1ef43c787b50fbe 0x1fcc07380f30ee2)) (q (w 0x1f7e5b78b8f16ca 0x9b425983ef0c4d 0x5dc095806900ba 0x9c23f9cb6502e2) (w 0x12cc1248b8980d2 0x1e7c18182b11722 0x2ddc3b8876f0f6a 0x2de61078b788967))) (q (q (w 0x1a1c25785890261 0x135c313862b0dea 0x5d40de826d04d6 0x12cc06780cd0256) (w 0x2ddc3f98b7916ca 0x124c5bf87c2819b 0x334246890d090e 0xb3453f40cd96ee)) (q (w 0x180c10187df019a 0xe9447a40cd839e 0x4c611a82708257 0x5d4101c12906d1) (w 0x18c0e784878256 0x18c5c340cd819a 0x33409981750c06 0x1d9c3b28b9d039e)))) (q (q (q (w 0x12d425d862a819b 0x39c07185b4891b 0x1f4c3db87710fca 0x12ce1598b748927) (w 0xcb439c836d06c5 0x1ede2948b6a89af 0x1a0c3ee87af0fed 0x1f7e1d2896a8f87)) (q (w 0x3323f2c53916a1 0x1e1c09547f38bfe 0x24361b4812a8f0f 0x70616882d30381) (w 0x5d25b2c4bb0c49 0x4cc5cd4b6b8252 0x121e243817516eb 0x1cb449c4b7784da))) (q (q (w 0x16762ce8b9496ff 0x167424985a91729 0x5d40b8805d00b2 0x16761d28b728927) (w 0x38c3e287e30b69 0x16a629c87e50812 0x7060e084b30c55 0x24ac49c872d0f6d)) (q (w 0x16742d481c08967 0x1640318485091e 0x5c4249806900ba 0x70609587df02ea) (w 0xcb439c8b4b16c5 0x704094890c8927 0x1f9431441c196ee 0x5c437e832900d2)))))))) (q (q (q (q (q (q (q (w 0x12345b88b7d02ea 0x1fcc5bb81c116ea 0x229a066c767019a 0x1f6c06641c1874a) (w 0x111432f40cd8382 0x16a635f866f0b3b 0x153a2dac6150079 0x1a423347e38a52)) (q (w 0x1fce1968b628fcb 0xfc25b1c4ef08cd 0x13dc2344b718062 0x3363b280cc96e7) (w 0x9c2524c0591491 0x35429e4b758036 0x343f440d581ce 0x2572073c009001e))) (q (q (w 0x3345bbc765074a 0x83c02e8274819b 0x1454337847c96fb 0x24ac419896516d2) (w 0x1c9c5bf4b6992de 0x2dfe39c87f28e4f 0xe942594b878256 0x2e8e09187f08967)) (q (w 0x3840b84ba59272 0x2e1c09484b3174f 0x2dac5bf4b8780d2 0x2ea61e28a7e96d7) (w 0x2ea45b54b87970e 0x4ac3b28599170e 0x7a456b4b6b8eca 0x2e9444a85150636)))) (q (q (q (w 0xe94495896f1066 0x44456bc1710266 0x24e25d2c4b301c2 0x18c5d24ba9874a) (w 0x2e965d4805700d2 0x11a423284ef0879 0x8f43f184b307f2 0x2e940bb827301c2)) (q (w 0x1f6c3b787c91752 0x1d943938b9516a6 0x2dac5248b4516fa 0x3362cc80cd0ece) (w 0x3342d385a51729 0x10f618582ac819b 0x2e52066c5ff0199 0x2e1c0954a498eca))) (q (q (w 0x15c0318ad70eca 0x1d94259811101c2 0x1d9425980e102ee 0x12cc3b28ba88967) (w 0x4a4099890c8967 0x1d942434ad782ea 0x12ce3b384b300d2 0xfe432683a516d1)) (q (w 0x150437d84d509a6 0x180c079853d1726 0x2e3c3ef81c1172a 0x706031805900ae) (w 0x5dc5a2c0f31729 0x2d140b841c18382 0x1d9c3b281c0968b 0x2922066c4b3019a))))) (q (q (q (q (w 0x12cc0668069167a 0x3340ea8a48819b 0x1a0c3438624819b 0x12ce099835a8383) (w 0x2bb429485671709 0xe8449c892b12da 0x1a0e095836d074a 0x29262a684c50bb1)) (q (w 0x2e542948567034a 0xe9439389391256 0x4cc0b880e10b16 0x1d942fe8b9d0d06) (w 0x5a457082608d07 0x26bc24984d7112a 0x2d2c322832d06da 0x121a249c7870256))) (q (q (w 0x3343b2868300d2 0x7bc2c585d6890f 0x25bc4b68833159a 0x2b5c03183a506da) (w 0x4ae132812b0926 0x4ac5cd81331689 0x17f424385370eca 0x2e72066c0cd0ece)) (q (w 0xdaa066c0cd039e 0x3c1f9412b846a 0x3360668b76890f 0x124e36182590cc1) (w 0x3c004800d0ffd 0xe944a344d79286 0x2bda066c0cd0eca 0x1cb4198811115ce)))) (q (q (q (w 0x5a42b145d79316 0x11ea341c739088e 0x1bd43aa4787881e 0x26be15982b10c4e) (w 0xc54185897715e5 0x2bb6201846495af 0x9c2579c6150c51 0x13643284af7847a)) (q (w 0x2d1611e86151686 0x2d4e33786bf14d5 0x2d25b4c6bf15ae 0x13142124b6b8016) (w 0x4445bbc54b0a9a 0x3c3f54b85800e 0x10925c3c009001a 0x15342628b8f8012))) (q (q (w 0x14845a44b9b8a96 0x10f618a843c8a43 0x121a5a4c719069d 0x1fe2243c43f088e) (w 0x2e764b4800f001a 0x11fa5d2c11107e5 0x97a5d4c9e1084e 0x2eae331865f05da)) (q (w 0x2eb624089e10a35 0x11e230dc68f0c35 0x15325d7c481004e 0x1b1c3b04bb18222) (w 0x1a942e689889767 0x1b1c1ec8760976b 0x2ede099888687b3 0x18925b9c06516e5)))))) (q (q (q (q (q (w 0x23ea34bc3fd0d2e 0x131c2124b6f96de 0x2eee121835a9773 0x1eb43d583d11142) (w 0x1354269864c977b 0x2efe3fd86ba89ab 0xfac1f4846311ed 0x2f06125836291ef)) (q (w 0x16a210ac2b70429 0x3dc2a045a98e62 0x15842294bc3880e 0x28a5e2c05109c2) (w 0x8606280c70042 0x2f1e11a812906c1 0x65a5e4c4e108ad 0x29325e5c07d0232))) (q (q (w 0x1a7c3ad4bcd8e66 0x210e3998842979f 0xe6c582843d166d 0xf245758a7a97a3) (w 0x1cbc35f8ad694f7 0x2f561d1885a97a7 0x2c125ebc6a10de5 0xd825ecca4d0d8e)) (q (w 0x19741304bdb84ae 0x1f4a32ec05305da 0x27b42b14bdd8856 0x2b1454149ed82be) (w 0x1d41fa4ac5874e 0x2f86270845497bf 0x2f8e35b842d0c99 0x65a5f2c14712e9)))) (q (q (q (w 0x2bd25f3c191008a 0x1f042054af5882e 0x2b9c11847c18ed6 0x153a5f4c34f0463) (w 0x2a1c4b84beb8a56 0x2b7e1788ade950f 0x1b4a5f6c5290ac5 0x13b43774bef89ce)) (q (w 0x2fce5868aae97e3 0x9825fac2590d9a 0x4e41d84bf7809e 0x1f4c24b8b29025e) (w 0x2fee01480c097f3 0x151a5fec7631185 0x1bca5ffc571082a 0xffc2a04c018a22))) (q (q (w 0x18c0e68b4e9807 0x301e30c8720980b 0x30262a3802f0a95 0x5c259ec1d51679) (w 0x15cc4cc4c0b81e2 0x47c20b8548981b 0x3046220865e981f 0x1672609c72f0d96)) (q (w 0xfac2aa4c158e6a 0x306647f8c1787da 0x306e007800907cd 0x3fc19f4c1d8a02) (w 0x2c2e3958b0a983f 0x245a610c20d15e5 0x1192611c9030eca 0x8ba612c3e907d6))))) (q (q (q (q (w 0xeac4304c27858a 0x30ae18c89d49853 0x64a616c1e70321 0x1b2c3334c2f810e) (w 0x26f639a89bc9863 0x266a60ec50b1839 0x10542a6499b87d6 0x30d62258baa9867)) (q (w 0x179461bca4311fd 0x30ee1c981a29873 0x30da61ec0f302e1 0xc8419f4c378aca) (w 0x310607c853e987f 0x30a2621c5e51205 0x30a6190833f01e2 0x30e2580c7251601))) (q (q (w 0xf6261cc3ed07d6 0x13842b14c458e8a 0x31260fb8190988f 0x2d9a0f2c1e51401) (w 0x13142a64a018642 0x29242a54c4b8a96 0x30764878c1c9493 0x1aba626c5c10a91)) (q (w 0x13c2b146af898e 0xfa41f68c40989f 0x314603281749883 0x314e039837f0521) (w 0x2d62619c7291865 0x14a42b38b598e4a 0x315e27f848298ab 0x23da62cc723179d)))) (q (q (q (w 0xdec09348f789da 0x2dba093c195031e 0x218262dc5990b8a 0x3cc4638c5d8746) (w 0xfa41f6853f1882 0xc643794c4191f6 0xfac61b8c4098bf 0x23fa61bc8df07da)) (q (w 0x15cc47d856d1336 0x5da4cdcc371082 0x1d145e74c3780c6 0x30760068c1c979f) (w 0x23de308851111ed 0x474620c4150a91 0x266c0fb88f698c3 0x210461c88de91ef))) (q (q (w 0x7dc30848f791ee 0xcc429880de9873 0x152a631c1530216 0x3460d4c658a5a) (w 0x14044878c1c9837 0x319e4bb83e4983b 0x155447f85e31835 0xfac5b785b70b82)) (q (w 0x23dc2cc83ed121e 0x2dbe4878c1a91ef 0x1ac260dc0e1031d 0x1d8c48b4c698596) (w 0x31b62968c3298d7 0x23dc48987630fb5 0x18442ef8c1c8fb7 0x21840fb8a9b18b6))))))) (q (q (q (q (q (q (w 0x14fc07c80ff1082 0x231c4cd83e907da 0x31aa54dc8fb0fb6 0x2a6e54d89130756) (w 0x2c8e1f483ed1645 0x23ec5918a9b10c1 0x2102430c7db118e 0x210630881f71852)) (q (w 0x130426f85df16dd 0x245c2e189891082 0x266c47b89130ec6 0x21843ed88c711be) (w 0x210638b875a8fb7 0x1c9425e84c10a8e 0x1cd4222866490c3 0x23de16486b091bf))) (q (q (w 0x24224cdc5311379 0x2740644a9b810e 0x1bc25b7c50f1647 0xc844c64c1d89fe) (w 0x316e3b389129853 0x13fc33a841508f1 0x99433f4c6b887e 0x1d426f847a98df)) (q (w 0x31ce6258b6c98e3 0x307a63ac4df0ddd 0x15d46304c778642 0x308e3ed8c2298c3) (w 0x31e61f783e90c49 0x25dc3a287311765 0x308c4878b050752 0x240c62d8c1711fe)))) (q (q (q (w 0x15a44eb47db8fb6 0x1c6c31c49d7823a 0x245c1e48bd89847 0x243c3b387651226) (w 0x310e62187db0e72 0x1c6c31f8c270c71 0x310c60c4c278e12 0x310e28884829833)) (q (w 0x31b262dc253051d 0x1d40ca4c6d821a 0x2f4263ec15b18f7 0x1c8c5e74bd186ea) (w 0x31fe16d86ba979f 0x151a640c3c906c1 0x2622641c5c30e4a 0x94c1b34c858b86))) (q (q (w 0x474396834e86cf 0x9c0178192990f 0x11c02489ec9913 0x1cac1a749ed8e72) (w 0x42c1a74c8b865a 0x652646c72b0446 0xc446004c8f810e 0x2a6c0c94c918d46)) (q (w 0x324e35a8a4c9537 0x322a64ac2c3045d 0xa3a645c36f0446 0x109a64bc67300fe) (w 0x109e23c8baf098e 0x1fb264cc98306b5 0x24d40068009001e 0x172404e81b69937))))) (q (q (q (q (w 0x1e261828788836f 0x327612783070521 0x115a64fc73706c5 0x11e424184e30092) (w 0x328e397865e9943 0x199250ac7371429 0x329635f86658e5e 0x912653c031045d)) (q (w 0x32a6326865105b6 0xec2655c6191229 0x2022656c0ed0202 0x214c004800d001e) (w 0x14b40888778995f 0x13f4282800c9963 0x2f364f38bcc9967 0x4ec65ac98306b1))) (q (q (w 0x21d42e88936996f 0x2e7265cc0f101f2 0x302a5cec9690012 0x23f419f4cbb838e) (w 0x21c2ba819691fb 0x6440418578997b 0x19b46554083831a 0x27062e089c09957)) (q (w 0x1e5c0a48b5f042d 0x85e3d687ab07a2 0x2b1465fc7191549 0x2b1639983751506) (w 0x5241ad80410ab1 0x330e269843a9983 0x2f02525c0691495 0x57c2b14bc1878a)))) (q (q (q (w 0x321c31a8ab8998b 0x1cb40918b2c998f 0x33263b2889e965b 0x28ea665c3ff0c51) (w 0xdbc55788a30496 0x15d44c54ccd865a 0x227c0fb8aa4999f 0xe94453832d0eca)) (q (w 0x2a22668c8390e66 0x2aa46644a8984b2 0x206c1d288a71146 0x225c0fe827100c6) (w 0xdb40ff8cd1199a 0x206c4518a3a9037 0x225e38f834e9037 0x2aa610081ff06b5))) (q (q (w 0x332629485671865 0x7fc25985f710f1 0x1cbc52641ff8402 0x4ec55448798d7e) (w 0x167630c859c9553 0x33361d28763114d 0x2aa640d8aa91135 0x33460fb811d1979)) (q (w 0x175a669c6bf1455 0x74c0bb45d78a5a 0x2aa40ff889c99ab 0x2a3a0ffc81b1136) (w 0x206e1d08a3b12ee 0x22943b2889f03ee 0xe9445388a3199a 0x7fe0ff883906f6)))))) (q (q (q (q (q (w 0xcf241cc3c913f1 0x8040ff889903fa 0x1ca420a854e83fb 0x17140f9861083ff) (w 0x3072100c5110ae2 0x130431c48998d8a 0x227619983629137 0x299244fc577138d)) (q (w 0x21c2bc48a38aee 0x153a452c191031a 0x21c0c748a78e2e 0x27e626f8610938f) (w 0xdd44214a6583ee 0x14442b88610951f 0x2a2639b8a889553 0x1ccc60ec3c91499))) (q (q (w 0x266e0a9899a999b 0x26f266bc0e11391 0xfbc30b4cd98ade 0xfbe1f784aa8c2f) (w 0x31b2255c4cd18d1 0x1cb44eb4c698aea 0x266e2b7899a93af 0x2ffa482c5711209)) (q (w 0x12fc4304bff8e52 0x31b63388c9c90c3 0x31aa0dbc1f1036d 0xdf464641f18ace) (w 0x1d1e2de874698d7 0x2b325c2c72d1709 0x144f84acd86da 0x2cbe08e8b2e93e3)))) (q (q (q (w 0x2fd25b4c72f16d1 0x7b45624bf58e6e 0x29ee0f98a7a958b 0x2e12635c33118d5) (w 0x1dc4f84b858a5a 0x2da624f8b6893e3 0x2fd25c5c5ad1715 0xbc5d443d587aa)) (q (w 0x168c24b402f88fe 0x3bc5ad4ba98b36 0x20544224b5b83fa 0x4a44ba4815904a) (w 0x2fd61068a10904b 0x9c2646c2130681 0x1f0264ec23f00b2 0x144c30847c183fa))) (q (q (w 0x149c097855899b7 0x193a66fc42f19bb 0x28e616a82d11472 0x312c01886350849) (w 0x4743968ab919c3 0x242403983f499c7 0x1932672c71f004a 0x33a630a8ce7885e)) (q (w 0x39a675c13b02e5 0xeac4ae40e792b2 0x2c5444a4ced8ec6 0x2c5646e885711ea) (w 0x5dc0ba80cb16a1 0x4bc2ab4cef83fa 0x1cc128828e99e3 0x4bc21a8a0a99e7))))) (q (q (q (q (w 0x282e0fe89750aaa 0x152a5d2c1231749 0x11ae5d2854f08d6 0x33d624b859f0a75) (w 0x33de0a0832906b5 0x40a67cc2db0d79 0x40e0fe876b0f0a 0x64267dc2b10431)) (q (w 0x326267ec1530216 0x8c46434cff8276 0x65a118c11d0e5a 0x3022643c57303ee) (w 0xe8c1d2872d18e6 0xdec596871f023a 0x340e17687609a03 0x340c51d868d0ec1))) (q (q (w 0x1ec1ee83e30512 0x2cb411087190e26 0xbb41444d0386f6 0x1a3451d87891a0b) (w 0x1c6438987609a0f 0xf3c1978d071a13 0x884596832d15d2 0x34042b48d03031a)) (q (w 0x34061bd811d00f6 0xfc4681c5d90a9d 0x153a685c49b094e 0x1d944b64d0d884a) (w 0x34463b3896e9a1f 0x3442689c76712d1 0x25b440d4d118eca 0x345e68887651a2b)))) (q (q (q (w 0x34660bf83a506f6 0xa24126876514fd 0x342c039818d07c6 0x31ac111834f0e3e) (w 0x34041bd811d0e5a 0x346e68c83a3074a 0x129434585190ddd 0x93433e8a3b093e)) (q (w 0xf8c144829304aa 0x1cc0c68d0703ea 0xd3c38f83311a16 0x34041bd811d0e5a) (w 0xe8c1cb83a50aea 0x6341ee87609a0f 0x153c388852d19ca 0x127c25484250bb2))) (q (q (w 0x47439686910d1a 0xe8c1d2857506f6 0x195427184509a3b 0x314c3b082f300aa) (w 0x1c4438b83f5049a 0x1b2422880548cab 0x162c686445185e6 0x2c468fc5fb093a)) (q (w 0x1cb433e845105ea 0x31b468840b1849a 0x342c1268c530162 0x15a42ba872d0caa) (w 0x1e2451d83a3074a 0x341c1cb8d011a3a 0x6341ee81e71a36 0x2c608e8d1906f6))))))))) (q (q (q (q (q (q (q (q (w 0x68c24e85911a19 0x2c432ac52d1962 0x474396818d03ce 0xe5c2ba8d0106f6) (w 0x2c668d8d190746 0x342a32ac72d0ca9 0x31b608e872d19ca 0x1952672c4251a05)) (q (w 0x6240398c6d15f6 0x341c68e87890162 0xe5c1d18d191a36 0xdec08e83a1074a) (w 0x3392058c5751a02 0x17ea32ac4990946 0x1c843b0852b0da2 0x195632a8d1e99cb))) (q (q (w 0x195438b871b19c9 0x28ec1d183a50e5a 0x3394388865499cb 0x4743968d07068a) (w 0xe8c2b485751a02 0xf74058894f074a 0x934144465582fe 0x31ac111880b1a07)) (q (w 0x34041bd81890caa 0x253c1cb87891476 0xe841bd8c670162 0x2c44a783970f12) (w 0x1e241d08afa8cab 0x253c32a81e7072e 0x2e12058c37b0162 0x2f9c65e880b18d6)))) (q (q (q (w 0x1d8c4a84655823a 0x2cbc1d28c7295f7 0x474396800b0a5a 0x3404058865503da) (w 0x1b1c57d4c6786f6 0xf8c4a982f518d7 0x253c1d28a3b07ba 0x64c027804b0caa)) (q (w 0x2c41bd811d00e6 0x19566808c671016 0xdec1488c5318d9 0x88c1d183a51a02) (w 0xf8c140819698a7 0x314c0438b8498cf 0x2c463382230522 0x2eb2629c11d06f6))) (q (q (w 0x340c1564bad88ae 0x342c25480730f12 0xe8c38f83311492 0xd3c1d083a5072e) (w 0x34041bd811d0e5a 0xfd46854c678162 0x93c5158bac98db 0x12a425182ad05da)) (q (w 0x14b45c281531492 0x1cb41d2839718da 0x9dc10d82231a02 0x65c0fa89fb04fa) (w 0x319c13d8193009e 0x9de058837b023a 0x1c443b2896d19c9 0x57468889fd19c6))))) (q (q (q (q (w 0xe941a286551a02 0x65c1ee81e70446 0x9dc62982850326 0x2c41bd811d18ce) (w 0x2e144fe8d1084f7 0x314c142827b18da 0x88c13b83a50746 0x3404058865518ce)) (q (w 0x2c61bd811d0e5a 0x9de40c81d710b1 0x9dc0e581d1102d 0x199c3468a7684ef) (w 0x3c411427b8e5e 0xa16417800d0012 0x19561e3837306c1 0x135a53bc5651905))) (q (q (w 0x2c2c5c24bad8bbe 0x4d42ab4b0b8222 0x314e3e6843a970b 0x1d6a4bcc32312f1) (w 0x153a633ca690d5a 0x2402636c7070e36 0x7f4506490183fa 0x1dae0fe876a941b)) (q (w 0x1dba001c1fd0005 0x7f4291476f83fa 0xec60fe83b08a47 0xf423b8c1fd0ee1) (w 0x7f43d643d183fa 0x1ebe0fe87ae8f5b 0x1dd23d5c1fd0f55 0x7f4150477583fa)))) (q (q (q (w 0x2ca60fe8b288543 0x273a5c9c1fd1725 0x7f43d849cf83fa 0x41e0fe81068f63) (w 0x1f0a5a8c1fd16a1 0x7f445047c383fa 0x2ef60fe8bbc9143 0x23f25fcc1fd17f1)) (q (w 0x7f465648fd83fa 0x7f60fe8216995b 0x91a10bc58b0bf5 0x167265ec3d10f46) (w 0xf443d6459d8cd6 0xf443d1824499c7 0x6fa672c0cb007a 0x83445a40a7814e))) (q (q (w 0x8d41444d01927a 0x24ac27b88329a07 0x189c25b869a9a0f 0x342e10686151842) (w 0x1eb43c782df172d 0x1df25cbc3d10ee2 0x1b6036877d8ed6 0x3c004800d1015)) (q (w 0x141c3754d0d929e 0xec424b4d198d4a 0xd6c37e864e9a37 0x20fc4c388369a3b) (w 0x347e1da83c9079e 0xd02690c69f0de5 0x941454d23841a 0x1c0c3ad4d258522)))))) (q (q (q (q (q (w 0x219a693c745149a 0xdd41b24d2981e2 0x34ae38f871102be 0x2f2a115c22b0c79) (w 0x32b41f74d2d86f6 0x52a697c42f0862 0x32c081414b8ede 0x2c841258a188207)) (q (w 0xb2c0504a1986c2 0x3ac1fd8d1a9a63 0x147c57f853b01fa 0xd9a075c4310856) (w 0x15d42a443678e6e 0x11ea699c4170236 0x34d620b85490046 0x34de39681230a9d))) (q (q (w 0x34e6190813b06b1 0x1baa69dc76312d1 0x34f6345868d0a22 0x129424f87651a19) (w 0x1242294d3f8952 0x350e3b1896c9a83 0x197a6a2c6690cc1 0x2bc26a3c66100a6)) (q (w 0x2bfc4394d49847a 0x38408e8115126a 0x35365f288909a97 0xd5a6a7c23d04e5) (w 0x65a6a8c321047a 0x34326a9c19501ae 0x8f45204d558ece 0x105439486389483)))) (q (q (q (w 0x249a6abc68f0d16 0x129418d82851596 0x18e41fc849f0952 0x1a2c37584ed0d1e) (w 0x1d6c6874d598d1a 0x343434586910baa 0xe8c254849f094a 0x329c6ac8d3d1aae)) (q (w 0x1a2c15386390c76 0x5d2153c8bf0d1e 0x22446578d0f839a 0x10bc26b816702be) (w 0xfe41b084650252 0x8d411e864111e2 0x127c13a8273040a 0x1a3c34584a9094a))) (q (q (w 0xa9c33a892700ce 0xa1445f83db05ee 0x127c25484a50636 0x3e40b9428587be) (w 0x1a343488760854f 0xa161ed82850e06 0x17b44a18d4d11e1 0x1a3452687310e66)) (q (w 0x24d43b3894f1a86 0x2564142896907b6 0x25b4642894e9a7b 0x34f434587630ece) (w 0xa164ac828512d2 0xdec1a78d4b14fd 0x9bc102820d11b2 0x33fc42982ab05ee))))) (q (q (q (q (w 0x1ccc4a188f1047a 0x1d8438187130e62 0x1a4434683db117e 0x8f467f4285850a) (w 0xd8c5fb83649a7b 0x1fcc5fb83629a97 0x333c1184bf7865a 0x353608d8c86999f)) (q (w 0x3c44394d5780fa 0x170c6aa4d59867e 0x129424f80ff126a 0xc84439833f0952) (w 0x349c39988f10756 0xc644b4868b149a 0x350c34683db050a 0x350e142831912d2))) (q (q (w 0x1d8c155c2ab14fd 0xc644b48d4311b2 0x33440584285850a 0x350e0fc861099a3) (w 0x2afa6adc72f0ec1 0x33446c4abf80d2 0x314e1d88c529abb 0x199c1b58429148d)) (q (w 0x1bfc5214d5f8e6e 0x1a446ad4a4386b6 0xa144b083db0d1a 0x18ec6538638850b) (w 0x329e0a0855687b7 0x35860a9810d0325 0x1a2c34887250eb5 0x29de2948a769ac7)))) (q (q (q (w 0x170c39285291811 0x359e09481709acb 0x28326b4c70b06c5 0x1f326b5c323064a) (w 0x30826b6c4390762 0x82c13a4d6f87fe 0x2a1e2178a869ae3 0x2ab2035c77d00d5)) (q (w 0x2a1a3bec4370292 0x250c4788aad847a 0x1a443b087310e66 0x51c4bf4d738d1a) (w 0x35de09a89749aeb 0x25d429e81291835 0x57c1b04c1b8a3e 0x35ee03482749af3))) (q (q (w 0x35f6493867512b1 0x200a627c053189d 0x1e8a3d7c6bb0f5e 0x6423d1cca907a2) (w 0x83419e4ca9822e 0x360602684549aff 0x8ec0e3801d020d 0x5d40b98b5d08d2)) (q (w 0x4cc5a38a0106ba 0xf3c03488f11122 0x256449383b50792 0x19a43378d5b117e) (w 0x1bb44878691164e 0x1a2c34686ef09da 0xeac6ac4107850a 0x1ccc1e48aa6921f))))))) (q (q (q (q (q (q (w 0x75407888f102e2 0x243c439831f0642 0x23644b6894f0756 0xffc29f48738556) (w 0x24d428f80f9154f 0x1a2c2f28c851286 0x23c4190890e968f 0x23645a3887306e6)) (q (w 0x21ce493896d0556 0x20bc217806508cd 0x34fc2f285171286 0x2564439892709da) (w 0x41c4b0867b0cee 0x1a2c34686ef0dda 0x1ccc5224873850a 0x250a487c68d0d22))) (q (q (w 0x1942f28467085e 0x129424f882f0a32 0x3572522c92709da 0x9c40ba820d0276) (w 0x2564417806303b2 0x2242417c6750a2a 0x35cc1da83cf1482 0x1bb4377882f124e)) (q (w 0x8f4345868d050a 0x243c4788873117e 0x2912417c10712c2 0x20bc4a785110a2e) (w 0x1a34377810712c2 0x2ef2083c2850d16 0xb4117482f81ca 0x214c083896890e7)))) (q (q (q (w 0x18a410a8624820f 0x249e191833c842b 0x1942522c7c70819 0x2dec27d4b47941a) (w 0x83c203862889f7 0x8fc21b8aee96f7 0x1ede39287b6847f 0x11a269fc0f913dd)) (q (w 0x8ec3b84d5980d2 0x8f464c4d5d8f56 0x4bc09c83b09b07 0x358e2e18d629b0b) (w 0x250c6c3c13b12e9 0x24d448785e511e2 0x253c429896d1ac6 0x1d82429c1070ec6))) (q (q (w 0x1a34348896d8e62 0x1d841eb85fa9ac7 0x12a4252868d0d22 0x1d9c4294d898e66) (w 0xdcc1f24107820e 0x47c52f4853878e 0x11bc236863c94bf 0x15cc4ba893488db)) (q (w 0x23c44ea8891028e 0x41c142837b121e 0x14d43ae872088df 0x42c08e834d068e) (w 0x41c34784a90d22 0x331c3768d3a868f 0xa14345868d0462 0x33445854231820e))))) (q (q (q (q (w 0xdec4ba89350462 0x2c7457480dd020e 0xd1c5f3819102da 0xf94448814708de) (w 0xdec48788f113aa 0x41c14282ab03ee 0x22420b6c553129e 0x8c61da83cf130e)) (q (w 0xd6a1a3c5170ddd 0x2584448823d028e 0x1a441188d5b0bda 0x243c47883210d1a) (w 0xdfc11883e4869b 0x243c478834d117e 0xa140b688d903ee 0x250a0b6c94f020e))) (q (q (w 0x5b64a7816d0bca 0x1bb21a6c6f50c9d 0x17f46c4446f8cf6 0xaaa347c16d0aa6) (w 0x5b446c82ab8eca 0x22460a487708ebb 0x35f249acd1302d9 0x258419e8d73041a)) (q (w 0x1a441188d5b0dda 0xc84142868b0d1a 0x1a3c478875d117e 0x27542fd4231926a) (w 0x41c14284a9094a 0x41c1bf816d0bfa 0x1df2118c2310aa6 0xb7432744a98486)))) (q (q (q (w 0xc7c095468f85ae 0xcf2095c33d04de 0x199a348ca1304ce 0xed46b1475d8ac2) (w 0x30ba118c2311286 0x19a44ac477d8ade 0xaae155816c926b 0xcf44b0820d1269)) (q (w 0x23c437683211aa2 0x1a343b3890f12d2 0x8c40b682850d16 0x22fe45f82ab11b2) (w 0xcf411a82050511 0x19ec28c80811426 0x23c437786ed0642 0xdfc3b3890f12d2))) (q (q (w 0x8c415588d9117e 0x1a2c252849f0d1a 0x5b42fe8107050a 0x5b62b78c8e820f) (w 0x26b2118c1ed1951 0x4e40b9428587fe 0x10413942ab80b2 0x40a24fc43b0076)) (q (w 0x147c4ba8555007e 0x83c13a44a59832 0x4d40b8468b802a 0xec421b85588d1b) (w 0xe242c445599b0a 0x10145b2853a8713 0xa7c3bb87008b13 0x136435d429f8d12)))))) (q (q (q (q (q (w 0x2e441338ae315de 0x2e343fb88030fba 0x1f1c2058cf48eef 0x22fe2f688948817) (w 0x2b8a46cc5850e01 0xa7c50548f184d2 0x17b443d490f8006 0x243e28f890e926b)) (q (w 0x31c27280ab08ad 0x14442bd494388fa 0xa7a2bdc47f08fa 0x1a1468d429f8d0e) (w 0x253e11e8b4319ee 0x14f42d0859f1729 0xe2419549598a3e 0xda442f43898df2))) (q (q (w 0x1cf41c487008df3 0x3cc5ca859f12c3 0x16241e8890f12b2 0xce428f861516f6) (w 0x25664ba8139025e 0x225439b83c70fe5 0x23a24b4c96511ea 0x16941b4887f0bda)) (q (w 0x147c29e83a512d2 0x25644ba81350252 0x9d4167824892b3 0xe8c37c496984e2) (w 0x25645b2c0f3135b 0x2aba4acc9750252 0xdb45574c2f809e 0x14fc0798c5c991f)))) (q (q (q (w 0x361c4ac4c5d87d2 0x230a4acc51f18ba 0x243c2cf8c5d874a 0x147c29e853f080e) (w 0x4e409788ad0672 0x1fcc39b88bb0c2a 0x4a409a887b078e 0x3cc5ea490f9156)) (q (w 0x18542c4890f17ab 0xf1c3f987371176 0x25d4094813510f6 0x361c4ac88ab0a3e) (w 0x86414b832a8fe7 0x1e642c289690e02 0x1a42158bf90f3e 0x1f043b783d107de))) (q (q (w 0x4e4097813b1b0a 0x243e25a855507d6 0x243a4acc6751a41 0x4bc09d8003053e) (w 0x243e2aa83eb0272 0x86413982950491 0x1f02654c96919f6 0x4e4097890f085e)) (q (w 0x243e25a855507d6 0x23d444a836d1625 0x2c4c57f89ac9627 0x6400f8271046a) (w 0x14f429f83a5121e 0x4d409d81290672 0x4ec5b2851f12ea 0x1fce3f989750252))))) (q (q (q (q (w 0x1c02068c0d10719 0x1e6465447438e86 0x2c4e3b783d10f3e 0x8f46a78cfb04e1) (w 0x2d961e88c530f32 0x9ca654c6750af5 0x1f02663c27119f6 0x317267ac01908ba)) (q (w 0x147c1d1885b14e6 0x1fce3f98bd50fe6 0x23425eac20d0685 0x344e43e8c5d8bda) (w 0x25d409a8d2197aa 0x358e1a18d129a77 0x20326b9c0f91a25 0x4d46894d7d801e))) (q (q (w 0x9cc16c80bc9b13 0x1c0419187ad05f2 0x25c0ee84950b0a 0x17b444740978b66) (w 0x168405ecbf9129a 0x185c4b48207012e 0x5dc217845b0856 0x34ec4878cf50f82)) (q (w 0x1f9c1e881350276 0x1dbc3cf87911b0a 0xfac097876b0efe 0x12d44ba81390aaa) (w 0x25e28f853d0a7e 0x34843e0842b0179 0x14fc25a80970b3e 0x4d409c812f0a7a)))) (q (q (q (w 0x147c2aa83eb12ea 0x2f62f6887c812f 0x25d409a8d73012d 0x14fc00f8d62812f) (w 0x25d409a809701ee 0x35f204bc7f30a3e 0x237207bc009001a 0x21742d281dd8756)) (q (w 0x1dfe28f853d0b4e 0x28a40eec76503b9 0x3e45ea477f8efe 0x33d42ff8176911f) (w 0x14fc2d1888f121f 0xfac3bf80f90a7a 0x25d42aa812f0272 0x25e3f980970a3e))) (q (q (w 0x25c4ba81351269 0x15ee337857a8eff 0x1dfe04b877f116d 0xf1c43c87671181) (w 0x12d42038a0b1176 0x1694461859b0a7e 0x22ac09c851f0a7a 0x25d409a887b0276)) (q (w 0x22f445480f90efe 0x243c04b87f3115a 0x25d42aa812f0272 0x14f429f84b50efe) (w 0x25c45488ad01f2 0x215a04bc51f0fe6 0x4be41e8835075e 0x20da3bfc0091af9)))))))) (q (q (q (q (q (q (q (w 0x144423c47f38bda 0x22b62bb866f111f 0x243e51988f311da 0x20f2690c5ed15a5) (w 0x1d43f849a39346 0x6440ca810b1a77 0xe9458d85771a5a 0x254a6b1c37b03ee)) (q (w 0x4a46b18d73874a 0x1dfa6b1c61d12ea 0x2a5c4fc8a350bbe 0x28c446e89e90aee) (w 0x25c4d18d6311a2 0x1fca3bfc1070c3a 0xda441f87f397ca 0x21626b1c83d1096))) (q (q (w 0xe8c37c8be50bda 0x1be41d1886a8df3 0x51c56288048df3 0x177c43e8009001e) (w 0x184428285ed146a 0x27a442e85770bd2 0x358c37c88d11462 0x4a404b877f15fe)) (q (w 0x187429e859912ea 0x35f6083851f0a7e 0x358a6c5c6470e01 0x331a6c6c9750252) (w 0x1e642c2870106a6 0x2f3c46d4d8f87de 0x185a6c8c8dd11a6 0x161421d87010f96)))) (q (q (q (w 0x19ac65247cb891e 0x1f0400f82709b27 0x365667a842f047a 0x365e200842b1a35) (w 0x363a0f2c57703c9 0x10046cb83b107a2 0x5046ca8cf50a3e 0x32026c7c4b5007e)) (q (w 0x24344628d9586ea 0x2c541d28d12921b 0x1e543b58d99827e 0x9cc138801f19f6) (w 0x33d26cdc03f1832 0x243411a8d9b1b32 0xfc25a81291832 0xe944ea88949b33))) (q (q (w 0x36766898d9b86f6 0x1f0400f827505ee 0x2f940a08d8f19ea 0xfc25a8c191b32) (w 0x363e4ba851f0aaa 0x231442e837514f5 0x26b608389ad11a2 0x29ee33586191579)) (q (w 0x2f9437cc6f91a25 0x2bfc4ba8129135a 0x14fc04b8d8d1b1e 0x2af66be851f0a7a) (w 0xe8c4388a730fbd 0x29ce28f8abd11ae 0x8e621a8239139d 0x256c4948a7b12c5))))) (q (q (q (q (w 0x24ac6c9896494f7 0xdd41e48364957b 0x35f61d5885c95ff 0x16946c6cb9511ba) (w 0x14f45398d8f8b4e 0xda447a4a738a3e 0x366612e86629b27 0x367e08389e706c9)) (q (w 0x3f42d085af1a35 0x16be00a8b748b43 0x2dd634486870e01 0x1eaa6d0c66f1949) (w 0x81c1a142f985f2 0x741ff8b129b47 0x14ec2d08d7c9627 0x232c215842f1626))) (q (q (w 0x6440c6857700ae 0x4a460c88c506ea 0x20f428f8555007e 0x25d406580e111ae) (w 0x17ac2dc80f69afb 0x28c43bf8577152e 0x2f9443e874f0c3a 0x234441e89e91afa)) (q (w 0x3de083809714e6 0x18f430c86751649 0x19d423c4da58c82 0x28ca6d3c5770a22) (w 0x6340c783750aee 0x2f444ad4a3383ee 0x25a25e8c10711d6 0x36ae22e8da9885e)))) (q (q (q (w 0x24aa6d6c0bf00d5 0x6342bb80571b52 0x23d40fb83750322 0x25a26d4c95310ae) (w 0x9c43d582390f42 0x9cc16d86de8473 0x18646514daf85f6 0x1da26d8c6690d7e)) (q (w 0x1a7419187ad1b5e 0x185c2c2859f0e02 0x1f042178d9708b6 0x147c106820719ea) (w 0x204c3fb83d1096a 0x14fc60c83430762 0x147c2aa803f0a7a 0x17b44454db392ea))) (q (q (w 0xcfa6dbc9491b6b 0x82c1a14db9864a 0x2bfa6d9cdb91b66 0x23bc5ba8733063e) (w 0x25d40948db310a2 0x1ccc57f4db38a3e 0x10bc3dc86169b77 0x1ee43a14dbd8856)) (q (w 0x29ca3a1c42b1b7a 0x32923dcc0971b66 0x36f64b28db38cd2 0x11a435e826d0dbd) (w 0x1f4425d84b1053a 0x1d442c287690b66 0x10ac2178d2f0e02 0x200c3f380ff0a3e)))))) (q (q (q (q (q (w 0x9b619d85391026 0x102c38084350c2d 0x12c628f85ad0ea2 0xdaa3a8cced10d9) (w 0xeac42f4ced8e66 0x2fbe5f78a4c9b7f 0xed46e0cdbf0e66 0x1b7c03580b705c2)) (q (w 0x306416682fb04e6 0xdd41b040b78daa 0x2f3436882ed195e 0x1d6c1518dbf0d56) (w 0x41c39187451b82 0x370e1ba819085c3 0x2dc1da838d0f55 0x1b5460c877105c2))) (q (q (w 0xdd42bb8190816f 0x23d442b892b03ee 0x192405b438d92a6 0x1f2c38086450c8e) (w 0x1a4c2c185850b0e 0x166439187450eb6 0x99c32586de816f 0x161e0838bcc8b0b)) (q (w 0x21aa323c10713cd 0xb842ef86498756 0x121462986450c8e 0x36fc16480b70b66) (w 0xe3439187450eb6 0x12c43b486d50ea2 0x147c103833b04da 0x3b41e880ff01c2)))) (q (q (q (w 0x32b440987e70202 0x1eaa05bc5991832 0x1a722d9c2ff05f6 0xa5436f864b8976) (w 0x16cc137824919f2 0x167c3e947cb8ed2 0x249c3e547e78b5a 0x10bc4b4845f0fce)) (q (w 0x200c3fb87710856 0x1dbc3cf8cad1026 0x33b222fc0ed0202 0x36fc16487cb8c8e) (w 0x1d14137875b046a 0x1d441c685b30e46 0x36ec42649e78ed2 0xf240954bcd91d6))) (q (q (w 0xbe267cc7330257 0x36cc47942f985fa 0x9bc67c823511da 0x25a40358bcd05f2) (w 0x16b43b1840b086a 0x147c18f832313ce 0x204c3b8842901fe 0x4043b7879f195a)) (q (w 0x2dc22f859901da 0x2dc19e80e11832 0x23bc5628870816f 0x2da205c10710a2) (w 0x3fc29c840b11f2 0x21ba05bc03f0252 0x1a7c3208619073e 0x18f21cfc1070e46))))) (q (q (q (q (w 0x1eaa22fc69f0cea 0x1d043b4869d1b5e 0xfec3e987010e7a 0x10ac22e845b1a5e) (w 0x279e19d82070a3e 0x2f364a48a331099 0x238c67cc3750319 0xdd44744daf908a)) (q (w 0x14dc654818d1b4e 0xfe42aa84290aa6 0x32a602b851f0a76 0x32a442a8cf911e5) (w 0x71402b8bcd1b5e 0xb7416a8b9704e6 0x1bd43d58a0d0c9e 0x4a43b487550e7e))) (q (q (w 0x122420587710296 0x1f042428c53096e 0x30644ba803f0a76 0x36fa5cbc51f0aaa) (w 0x2f363a28c670b0e 0x161c47485cb10bd 0x172e3918bcd0752 0x177c1b083751095)) (q (w 0x191c6e082e105da 0x190435687591b7e 0x172c35a864f0c26 0x1d441c685850e46) (w 0x19145cb86d50ec6 0x12b425784b718a6 0x81c4f387c1090a 0x1dc409480e1040a)))) (q (q (q (w 0x204c3fb810101da 0xfe460c803f195a 0x25d42aa80b70a76 0xb8607f840b0a3e) (w 0x23ac4268ac510d9 0xae45cb4585820e 0x36ac3e084b9096e 0x155401f876f0f3e)) (q (w 0x147c29d8c1912ea 0x1e7c6d58b968573 0xfc29d8c190ede 0x1d4628f855512ea) (w 0x6741dd81e1014d 0x1d4414b829505fa 0x1e0c3de814b0572 0x12143b887930f1e))) (q (q (w 0x1e7c6d587c10912 0x25d42aa803f0ede 0x29e60c851f0a76 0x1ad436f89270b65) (w 0x1b543b1838d0b96 0x12bc25b8585014e 0xb846d587c1095a 0x204c3b8812901c2)) (q (w 0xfc3b7879f195a 0x14ec60c80ed0202 0x147c4ba8555016e 0x23a2053c0ff0816) (w 0x4aa0f0c83f1466 0x78439989750252 0x83430e827500ae 0x2dc29d80a70257))))))) (q (q (q (q (q (q (w 0x147c2aa80e10252 0x7863dc809712ea 0xbe4167806b04e1 0xae660c87710f56) (w 0x1da40f089af124e 0x32b440980ed0202 0x3fc2058c19007e 0x14ec05383ff041a)) (q (w 0x1ee44ba8555016e 0x14ea0f0c51f012e 0x25d4094851f0256 0x4ae04b87b901c2) (w 0x2e44170c06b12d1 0x78409586db0602 0x14ec053820d07fe 0xfc3b7879f016e))) (q (q (w 0x40407689750aaa 0x1ee404b8c190a3e 0x168426d81be814f 0x20f205bc1a9034e) (w 0x191c1b4836106ea 0x23cc6d388ea8257 0x4ac41f88e911c6 0x314c35d864f046a)) (q (w 0x1cf407587c1090a 0x10a43b487550dea 0x30641d888131006 0x4ae28f853b07f2) (w 0x786217845d1625 0x314c3e88d8b0dbd 0x1f042428489095e 0x14ec095876303c2)))) (q (q (q (w 0xadc19583bb016e 0x33ec1578297052a 0x1ef43cc829f0432 0xec43b883d10006) (w 0x306400d81030296 0x155401f80cb0252 0x4ba05bc9750a3e 0x26b46b1412f921a)) (q (w 0x35f217ec9750252 0xcae1d288d113d2 0x1dbc4d1879f1b52 0x306417e80fd0b62) (w 0xfc065812901c2 0x2dc4ba851f0aaa 0xe3419589a285fb 0x14ec0f080e10252))) (q (q (w 0x155460c803f05fa 0xeee4ba80cb0a3e 0x72405f81bb0359 0x6ee60c827500d6) (w 0x4aa205c73f0ea9 0x30643b887ab055e 0xae2095c40b0ec6 0x6ec205812b052a)) (q (w 0x12bc25b84b90776 0x52c00187c1053e 0x14ec00e81e10206 0x4a460c80b705fa) (w 0x147c2aa803f0196 0xcac1c640b792ea 0x16c42d089a30856 0x4a40708c190206))))) (q (q (q (q (w 0x147c2aa803f0196 0x2dc29c81c112ea 0x1d4c11a812e8207 0x5400d8b7904e2) (w 0x25d4094810301fa 0xe9407b4103816e 0x2dc28f81030a76 0x4ae04b87b9014e)) (q (w 0x236c51888ad11a9 0x23a2097c3f911a2 0xfe40978369121e 0x20f41b4883e8377) (w 0x258424b41bb8376 0x1d8c0dd84350c2a 0xc14f812b071a 0x7420283b107a2))) (q (q (w 0x1874081853b144e 0x1554214803f016e 0x147c4ba81290196 0x1ee407080971832) (w 0xb640df40a7814e 0xb440df40b785ae 0x2de05b826f05a6 0x40e60c8dad04e5)) (q (w 0xb7416f81c9037d 0x28341398ae300d6 0x1eac247819918a6 0x1c02095cc190ee2) (w 0x1e9412441bb8e82 0xae6215842f092e 0x12d46cb861711b1 0x272429e853f041a)))) (q (q (q (w 0x10bc28f832116ea 0x14fc25a87c085a3 0x83413642d38a7a 0x9b61908c19067a) (w 0x14ec51389e70679 0xc845ba82d104da 0x1fdc1e887710a3e 0x9b660c83b11026)) (q (w 0xb464e4820d05a5 0xb4e42b83ab1069 0x225216cc64912a5 0xb6616c85ed147e) (w 0xf441908b750962 0x9b416880ff0762 0xb7e106851f1832 0xbf639187590c81))) (q (q (w 0x1cfc32782dd03f9 0x354416c87550dea 0x121425b8c53047a 0x81c16f853b0f82) (w 0xc845ba8147041a 0x52413682d101fe 0xcf428f8c190282 0x82c4e4426d8642)) (q (w 0x9b613682d18202 0x17b444a8bcf1125 0x2f3c4a442d99b6a 0xb6616c895312a2) (w 0x18641d68c451119 0x1a7c6d282fd0e1e 0x10a46de81070e46 0xcae6da8d2105bf)))))) (q (q (q (q (q (w 0xcac4a882df1291 0x9cc36f823505b2 0x14ec1fc845d08b6 0xa6415b86bd0b42) (w 0x81410c8cfb052a 0x200c0a383510a3e 0xf4421587990762 0xb6621781490282)) (q (w 0xd4c29d8b750b41 0xcae13a826f08ba 0xe364288d9b11ad 0xfec3808741092d) (w 0x16843d5853b064e 0x51c3b482fb071a 0x185c1d888130ee2 0xcac17b842f07a2))) (q (q (w 0x29cc252842b05b2 0x5040a4855504da 0x25c60c80a712ea 0xbfc3b442fb8a3e) (w 0x129416c832b05f6 0xec4409826d14e6 0x50404b8c190292 0x29c2aa842b12ea)) (q (w 0x1cf407542d98a3e 0x331c1a98b750e02 0xb642d8853b08ba 0x9b453984a50c2e) (w 0x30640a083d10f32 0x10bc4ba8149012e 0x3ae28f80a70aaa 0xffc51381c10b41)))) (q (q (q (w 0x50460c842b01d6 0x29cc04b84a50292 0x25d428f855504da 0x1b7c3b440eb814e) (w 0x330c24284d90d3a 0x864137823d18a6 0xec440987f70f9a 0x5240a083d10f32)) (q (w 0x23442bb8b248383 0x268c0c68c1b06f6 0x1f042578103038a 0x191411e80570a76) (w 0x314c5b280a90b42 0x147c2aa81470252 0x1dc43c184a501c2 0x30644ba81490282))) (q (q (w 0x134c26c86de8153 0xadc15a87690152 0x5040a483b11026 0x15540e08299052a) (w 0x2a660c89750a3e 0x185c24787d10e01 0x9bc11e835318a6 0x15540e082970152)) (q (w 0x5041e883b10a3e 0x2a64ba81491832 0x268a081c3010ed1 0x51c05482f71b3a) (w 0x147c2aa826d14e6 0x3ac0538975012e 0x1d5435d834c8153 0xbe41378219052a))))) (q (q (q (q (w 0x2d94205823d00d6 0x121424584b718a6 0x1d8c2d8853b0f82 0x9b453984a50152) (w 0x200c3b8851f0aaa 0x5041e887990762 0x25d40a480971832 0x6ea054c0eb014e)) (q (w 0x1da435c87ab064e 0x1a142c48209092e 0x8f45a1861504de 0xec4409877118a6) (w 0x79441941bb9832 0x4a458b892b10ae 0x7041d280bc8383 0x7066b988d0817b))) (q (q (w 0x3844ba80bd817a 0x6ac0d480be83cb 0xdec07b88dc817f 0x4a404b89a3031a) (w 0x15541368a7301c2 0x147c053853b12ea 0x9b43bf40f780ae 0x29c4ba851f0aaa)) (q (w 0x171c23d8b868357 0x41c307860d0b72 0x8644cf884a8433 0x15c07b89930356) (w 0x14ec1fc862304ea 0x1da436f81e5017e 0x134426984d909b6 0x10a40a383510376)))) (q (q (w 0x15541368a73094a 0x5241d888130a3e 0x25d40a080971832 0x2fe05480eb014e) (w 0x200c62986bb1685 0xe1c38040f78762 0x99c31081ab86ae 0x40c05e41bb864e)) (q (w 0x3840a38351017e 0x147c2aa826d14e6 0x30640a483b11026 0x29c4ba8141012e) (w 0x188c3aa40bd81d6 0x8f44a7826f0e7a 0x5fc55518a6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(16,515044718053547161499015979150),(23,574473094970082794893888102536),(30,56631425687559),(53,178283313818643190094904737796),(54,178283314408939000453610389508),(65,4543789653634645879776375574003857),(75,92364815900697),(83,6198538402165097414697),(84,50778574205022565935947780),(88,1008923426667438233),(91,1734178610306777079834),(94,50779459648738103994425348),(95,6277720932435711537359137906452083944961689238817379331391492),(102,8412530502476195242009),(104,5719941592802475295674364483305495),(106,414377896640176147),(115,1026940575633997924),(117,50778426590536479296266244),(123,1248979218155384423267066991589030367682674692),(131,235),(147,4381525409328206670678544033579140),(149,649853694812900017392132820358929645261247576268804767748),(151,37887014242676285096369693758555988020),(152,91811972677640),(165,163424406791147737239764647940),(182,64987179224159200287596694),(205,9261373529272213880982),(213,3615931166055800913958),(219,8301958157414907936913),(221,250088673460865340217495986213),(224,123153624596532),(238,98966583386164),(240,970198124271480909209272590962759206715932678),(248,8892362086054467592393),(254,1182075622925584638699248678375628351238979588),(255,8449599694789079015572),(256,1085491219550249117),(257,12282404887),(266,88255311515560969450618884),(267,1008927826928844958),(277,8707908163811694452869),(280,7969952807728763314326),(284,79326838778118623279528596160394887112428586656661510),(287,463926292795170823),(290,10846928735012546469894),(291,10847144907794660253702),(292,10847144912193109417990),(310,237710784815635909309475659799),(315,711654512695975969),(317,8523413684433733386406),(322,454910297179234340),(333,1085495069048963248),(335,14757877189211370979346),(336,1769972931565568044),(339,382835107062530056),(341,391835709247488007),(348,144294679154188313281223648958407906746374),(360,382836208453361669),(361,83571205439512),(367,2687551531794938815073866795967695100802662430),(368,3278348391354096079506844570047174596886577156),(372,4990076947966431863398354706940052),(380,14610298719827592028177),(382,9335083949871347564708),(393,128655344148625),(419,8892402629996791070865),(432,855785096552431766),(435,8523224525002509721750),(436,12282405014),(452,1000283360394115144864397418514),(458,9076897086833086128306),(463,626470506108525787461190467612),(470,139103925870766),(472,1842008532686258180),(480,128655679651999),(488,1823994134176776196),(489,72846414748440585120850056),(490,127005942538415),(492,1126035162947510431),(493,604186074354943536044875022504),(499,80273342496835),(503,224307217989731),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(516,11953868503918762827780),(517,68726725247035),(518,11953940565911115702276),(529,954875284611965060),(530,1026932878649892996),(531,586853704731496090487578239174),(540,12027664488512367419398),(541,12027736546106405347334),(542,132506856145073),(552,40047841438432966402568670886589694087),(553,963883583378350214),(554,1035941177416278150),(555,1035945575865442438),(559,9335137994714801275044),(565,604181237950603220591672991878),(566,8707894637619850805385),(567,8892402629995180458153),(579,70730204196258027646017668),(582,55531578957860),(585,74357830281905344559374511),(587,15053020595190753755202),(589,112709740839044),(591,98531217785703672605704233),(592,113809252466820),(594,26297272757313290570473476),(595,120406322233476),(596,56630687752199),(597,138554573168781),(601,247725469846462489),(612,887303695062114436),(618,56631426162767),(619,981902380337037398),(637,2271892347914856037619194541916176),(656,53332421550148),(657,262468981064678267941168398340),(666,981902380739747986),(676,990910679573102740),(680,76473413554722351701729428),(684,1012666085185398941849200246788),(701,4888632707463556092060594559189128),(706,1026875694245969944),(707,139104194322604),(718,9076870067985376272585),(724,1085494518957662409),(727,22542538678277),(730,56631627014151),(747,65289853477490068022427795),(779,222108194734179),(781,15436906723),(783,4501496501875354673202),(798,1062977070777794724),(801,1071984270166614182),(803,12819292332),(804,139103254085660),(805,13429788191944442880044),(810,824251651682721942),(814,131404995559591),(818,1071984270166769830),(833,7969961829224622252167),(837,454889953395122181),(838,391830761847857172),(839,56631426015279),(840,2287643992259903758377),(843,563005485335814217),(845,13429788193594314162220),(855,1080994217999245484),(856,1135039063399170220),(857,1135037413527748780),(861,1648379043718479918),(873,1080995317645164718),(892,45338260402270646600712220),(915,134702322122836),(929,1382790498649648692285852684565661733483921458),(931,9335137989218249908424),(942,74357719596934553157288087),(949,1751936540138848260),(950,76168082578372321199407124),(951,1769950938648330244),(952,1787965337157812228),(953,414377898519330836),(954,1751958533056086060),(955,1010196552889812956625097859113),(956,7748447747163028619411),(957,486444291267928132),(958,64987179224159199817810068),(963,65289853509026811628535944),(964,128655344148649),(966,3186971),(971,3252517),(973,3350821),(974,3186983),(976,3252519),(977,2089330846582459044890558647549956),(979,14352044320389790793794),(980,14499618272979467206722),(981,1783483730447679532),(982,1819512527466643500),(983,33854018603818425759678508),(984,33853833920188962826453008),(987,9335043411426850447508),(991,80273342496875),(992,247610980104290664207699984388),(993,307042983687456031321362907180),(994,3252549),(997,824256599887757462),(999,70730683699002957085638806),(1000,1837536825943212090),(1001,14610298737421724516418),(1002,3187055),(1003,3219821),(1004,756685010740740136),(1005,1491011),(1006,13429788193594314162225),(1007,12147720299),(1009,9003002018100078477460),(1010,360328107062009881),(1011,119688268305299409180672066),(1012,1026900988382969956),(1013,900800198816596040),(1014,954843394345042004),(1016,1134987379439861884),(1017,8301719428147119054872),(1020,1080944183911415920),(1023,963850593599782998),(1026,819735405523927094),(1027,1035908187637710950),(1028,684627416702812184),(1029,1008886589873487968),(1030,810728206269186100),(1034,900803498021822473),(1037,1085496165406253216),(1041,657604719426961424),(1042,10134151253),(1047,1182079702824601934320332160512943456423944196),(1052,1085468677548351648),(1056,1139544861982818515),(1057,1139539360934715552),(1065,824255500174753951),(1072,1139529467276435661),(1073,4665489063924366747346849066451097),(1081,810742502202318997),(1084,139104396042430),(1088,711649014467035166),(1095,72846340934460285912662212),(1096,119989097627488584571437060),(1099,9002961468658854166676),(1100,1085495067438293168),(1101,73753035317191154398240964),(1102,9076653871010986516646),(1103,8892344074403931488409),(1104,14647012062339038109700),(1105,68009493773195773224362132),(1106,4543789653634645920312620712378516),(1107,9261364524271848161428),(1111,486444288650321940),(1119,138553565610014),(1124,9335137992516784791700),(1135,8781695141207319584934),(1136,486444289657053225),(1144,4058747622505809485833),(1147,138554573168844),(1148,55529901039657),(1150,262463237560086321246666539012),(1152,262463237560086321248075939846),(1154,8892362091552025682056),(1156,604183654732200676539210301577),(1157,887309742174822532),(1160,8560329705973257527462),(1162,8560329705973257527465),(1164,8892402627798036652237),(1178,123706332741662),(1185,315820256148460409418912161102249963167880),(1196,9335137994715271078064),(1204,88859811120683203371794438),(1206,137454927143102),(1208,56630687973449),(1209,56630687973455),(1210,5839167510),(1211,15705039020),(1212,46733204037657),(1213,46732935602201),(1214,463909248217432086),(1215,56630687899670),(1216,391843406298685460),(1217,5838888982),(1218,34088551882774),(1219,391847256133115935),(1220,139104060408021),(1221,7969952822025367494789),(1222,29140413816857),(1223,47833453682713),(1224,8744711522236567945300),(1225,1134995625105686558),(1226,60480052568134),(1227,8006697660041149349940),(1228,8117540287063797440665),(1229,1040449724912705683),(1230,8892186424225972928654),(1231,88520954478622),(1232,8006643616846426308648),(1233,83571205636120),(1234,977365238222061640),(1235,118209580007454),(1236,977365238222078024),(1237,5829729635225508954142),(1239,563005484932931629),(1240,828762948696793238),(1241,73753182891143743537709225),(1242,101715093667880),(1243,101708449775640),(1244,74357498236005668642955430),(1245,10404369007379187195922),(1246,8523368657784919367830),(1247,101716972601368),(1248,73752777004220180550230217),(1249,725166411693146140),(1250,8117540287063462060180),(1251,65289410611503914898604180),(1252,30240126828564),(1253,101715093651496),(1254,8855126288044705611828),(1255,262470492037476332793191841836),(1256,1139543212715475120),(1257,968384434159108228),(1258,101166882218137),(1259,990910129817165977),(1260,855785096552530070),(1261,7010591510957722353799),(1262,55529901023268),(1263,9335025395928627650708),(1264,8560262140434176327816),(1265,1053947328648847525),(1266,7010591510958125162646),(1268,810736453881167924),(1269,963858841211764822),(1270,65289927187904617560219783),(1271,46733808017428),(1272,69823878703367138647023751),(1273,8892402627796627202245),(1274,70730462455180858096132256),(1275,1044934630963486856),(1276,1013430876934627488),(1277,972877035851686024),(1278,8892235968219517862024),(1279,7969952819276588228756),(1280,279253417023758361),(1281,8560320698775009566884),(1282,74357940935341591244529842),(1283,5570469908),(1284,5829855722268025618455),(1285,144296839210555930888519739538871465066500),(1287,5111771407403575510474127448834244),(1288,3691421732),(1289,34088551882790),(1290,75566866777478066511241399),(1291,454892702644117542),(1292,70729171038966764644147350),(1293,436895898602479645),(1294,72846562326915467196104877),(1295,623994626362167588914137268428),(1296,16845750444),(1297,391830761847857160),(1298,1053943479686914205),(1299,454914145604223049),(1300,810733700538114069),(1301,623994626362167588914137006252),(1302,184665178586136593),(1303,328801260268757017),(1304,8412616116498780954676),(1306,128657961615495),(1307,8634116660276118233255),(1308,463901001477644326),(1309,15704957102),(1310,382835108740366361),(1312,3800308532600386084889),(1313,3210048751038498021398),(1314,15052993570294320373764),(1315,10134151238),(1316,5111771402567281864138860839272596),(1317,3579060203602160377881),(1318,139104731644094),(1319,6715326459403781218327),(1320,30240126844950),(1321,70125667490469418257424520),(1322,391851654179504150),(1323,8560320698775009263749),(1324,238708374114467845),(1325,3726571094801937383449),(1326,9076653869361651695667),(1327,8449599696438547423365),(1328,9003002017000365522965),(1329,75566940623001156706558099),(1330,1013430876934627481),(1331,9003024536098215329940),(1332,76473782561672415852331212),(1333,1085498367650930864),(1334,328789163828887577),(1335,495452589698629654),(1336,8633932011592488321169),(1337,6198497868666724753428),(1338,963857191877664901),(1339,1139534415213011140),(1340,72544367576330079193792656),(1341,72542854835190057105391688),(1342,972895730301067411),(1343,12148129916),(1344,7822131103828367581207),(1345,15704899741),(1346,76473413554725100480798868),(1347,56630687899686),(1348,8781695141208258961583),(1349,604180027954741832651149353093),(1350,69521019982603231002017926),(1351,1139539360867418265),(1352,8633904989444632739997),(1353,8892384587008160563357),(1354,8302025743848334500000),(1355,9335065929974206242976),(1356,563017030409355309),(1357,40546078795680418987359757708767182996),(1358,4990042272347147856988088550359193),(1359,9224421502573895671986),(1360,9076626847213796245527),(1361,7969822190145161576581),(1362,9076626847213796319392),(1363,454910297112125460),(1364,8892344074404737130656),(1365,8523251547150365376687),(1366,463918595274367017),(1367,101167352135846),(1368,131951596904472),(1369,8855401035659521876039),(1370,463918595878494230),(1371,1013414382112473241),(1372,7969952822025031950489),(1373,1071983718196297894),(1374,623994626029964029709916094536),(1375,887253111956381721),(1376,1022418282630906004),(1377,968391031027835033),(1378,128655142658201),(1379,8892402626148500578480),(1380,8892393607401622069408),(1381,360328106927792145),(1382,1085496165339144352),(1383,16443621559),(1384,9335115476717939490980),(1385,8855256897381701705751),(1386,495452589698654246),(1387,1108018015458115761),(1388,619042864433913429815664640134),(1389,8449437547608159715461),(1390,137455463809135),(1391,9076874545743393079471),(1392,1139511873076871343),(1393,60480052568102),(1394,8523251547150365401238),(1395,9002839869819446468756),(1396,963870386419851397),(1397,828762948495474838),(1398,454903699236519941),(1399,56631627399206),(1400,463926292795432998),(1401,56631627382820),(1402,7859218307238809895077),(1403,463901000940683272),(1404,9298239956233342033961),(1405,131956428742752),(1406,8634089637579110842527),(1407,1107986125593714838),(1408,9335065929974743187604),(1409,131953475952692),(1410,16980459694),(1411,562996688168853533),(1412,138550546129052),(1413,65289853472986468395065491),(1414,135255903682739),(1415,9076870068535266418886),(1416,73752444949314401467441285),(1418,9297717489193711812632),(1419,9297978755151536250903),(1420,8486322015906839584791),(1421,9298185943824139460677),(1422,7896021713497137275014),(1423,125355601207437),(1424,8633904989444767056022),(1425,62871706577752443885592712),(1426,8486403092793753395252),(1427,1085497268071956649),(1428,14647106647829568995332),(1429,574469467639090998014450401412),(1430,7859141737249454235781),(1431,66498890031610683836121220),(1432,42041906573286160863414969609586647250),(1433,8892371100948759969961),(1434,101166882349216),(1435,828762948562706592),(1436,9003002017000365129797),(1437,7047444454062500708488),(1438,436895895045480456),(1439,328785314934104086),(1440,144131132672245765),(1441,495452590638030889),(1442,463926292258414633),(1443,17614360274996717775038350706438455300),(1444,9261364504478491115668),(1445,12818235422),(1446,247715573772001300),(1447,247715573772001288),(1448,25390246441303524251942918),(1449,1085494517548261552),(1450,463924642386993193),(1451,65289669037080275546341511),(1452,9335025395928628043977),(1453,14942159953224739758086),(1454,3726625152843020312601),(1455,247725470047715335),(1456,121501739794452),(1457,436892599463755784),(1458,1115143439989502666448198445580239168839139332),(1459,279253416822431769),(1460,132506654974153),(1461,927837191354343567),(1462,1135030266232406172),(1463,72845344589573134576918664),(1464,108312969494662),(1465,436889300592959505),(1466,7181320242),(1467,604183655912936430039030988932),(1468,486444287844851717),(1469,454917444138770437),(1470,454889953395154949),(1471,968378385771700374),(1472,56629546868774),(1473,9298127387684947132540),(1474,47834258989081),(1476,328785315336847385),(1477,68726255427661),(1478,56631627227183),(1479,70730573144651400432124101),(1480,59380540940324),(1481,262473817100029646078455365636),(1482,12147720220),(1484,138552894521374),(1485,40546200519853740955700543665076764820),(1486,1080983771162443888),(1487,59380540940356),(1488,4501419935184131186747),(1489,76170185763930494244798588),(1490,959376134184804486),(1491,81915763957782),(1492,123314344747336099095494722),(1493,609136625549358428175966994566),(1494,1013427577728630870),(1495,8560262142083443769477),(1496,73752444949314404689027219),(1497,1126035162947633327),(1498,139104395894989),(1499,7895918079571503816727),(1500,1067478469435760772),(1501,463901001544548359),(1502,144296838723706290810476723457673614475268),(1503,1765472634030112814),(1504,9076626847213796319401),(1505,454914145603756037),(1506,13423403159),(1507,855785096551391255),(1508,126458200121478),(1509,65289410679069454651039877),(1511,139104396026076),(1512,76472970526582967391518774),(1513,132506856513713),(1514,55528894308372),(1515,8892375604549595537584),(1516,1139545961830105278),(1517,7010591510958125006983),(1518,980480550969046753614878007362),(1519,7785431306752970793092),(1520,126457260597382),(1521,508963389319012425),(1522,47834460512287),(1523,7969822190145161560199),(1524,604183654732200676539210301572),(1525,9003002020299101733012),(1526,9076770979996407218326),(1527,9335160518762198188206),(1528,1085498367919128657),(1529,9076870045442367742118),(1530,55529028624425),(1531,609136019573626447386442580136),(1532,2150158273491163044395282002550788),(1533,53198824209243672341971077),(1534,138549740314664),(1535,8449622216635707965641),(1536,8892393620598513279152),(1537,454914145604149268),(1538,247720521574326289),(1539,75566940623003906559590578),(1540,9003002018649834406021),(1541,238708374383042582),(1542,8302025742199402438809),(1543,8117540287063193264261),(1544,74357719601440902302261449),(1545,1044962122311262409),(1546,8781695141208057897161),(1547,712771),(1548,67),(1550,139104731644087),(1551,46732801359901),(1552,463926291520200745),(1553,9003074085041039106244),(1554,4899495944),(1555,70126147096801536703266948),(1556,30240126771225),(1557,1085468676608745625),(1558,7969822189595405762708),(1559,828762948696727687),(1560,9076838540037729075366),(1561,8449581680390569533588),(1562,4990047236500344320192460119933062),(1563,184665178586120209),(1564,1013430876934635673),(1565,119857371906203),(1566,382823562458898454),(1567,3691421716),(1568,8449599696438547783828),(1569,72846340934460285912645768),(1571,9076770979996205965462),(1572,8302007711854148894868),(1573,9002984002601856114836),(1574,8302007727800557535380),(1575,9076770979996205637767),(1576,328780366661992465),(1577,252563344724350999821138575364),(1578,1139528917520589001),(1579,72846340893922941463986312),(1580,1139548160853319900),(1581,70126220762173494038659208),(1582,98966717595700),(1583,1085497268139327657),(1584,8449599694788474871961),(1585,968373436022988947),(1586,9003002018649833898131),(1588,1031441426146336915),(1589,1076483467988934752),(1590,1022438075987951764),(1591,1049465172316979241),(1592,65289632116568881095712903),(1593,5111771402567392544603303096582292),(1594,1085498367919382704),(1595,46732935602205),(1596,7248584771),(1597,65289410679057909309161607),(1598,65289410679070554162667655),(1599,1648379043718479911),(1600,101167352037526),(1601,9335065929974743187652),(1602,139104060448981),(1603,8301994201055266766984),(1604,7969880750134456926341),(1605,1031424932129874068),(1606,454892702778163205),(1607,100617462104230),(1608,72846340952479632224264361),(1609,139104731250799),(1610,810740302977540228),(1611,69822882502617717389164677),(1612,47832447107094),(1613,981901280825409620),(1614,463893304023654407),(1615,8523251547150365376678),(1616,591805464962424588981524570308),(1617,1071984270166999238),(1618,1085495069048881318),(1619,47834259185683),(1621,1040457421293019305),(1622,15089819494550180372486),(1623,981897982155882520),(1624,959366236768223379),(1625,8634089656273023344775),(1626,47832917008406),(1627,47832917008409),(1628,76473413523137769741950997),(1629,238707824627228694),(1630,252559716987521837668862312452),(1631,9261373511677880164512),(1632,391858251249369095),(1633,12027736547755672788998),(1634,74356907868128918665355417),(1635,88255274414892394825711620),(1636,1031442526463664276),(1637,454917444139032612),(1638,16980492471),(1639,4624916815565338378304592417194137),(1640,7859218300092588302489),(1641,623994626214584628575450038444),(1642,130618134431408136),(1643,81917307691044),(1644,8523364151435908554902),(1645,8302025743848065728657),(1646,47833453633555),(1647,463918595274121235),(1648,4949484888639168088682494141178004),(1649,262463237744553761983627837444),(1650,17115798285296357108853676720672382980),(1651,495452590436966473),(1652,495452590638293065),(1653,391843405828882440),(1654,855784546461073558),(1655,207996898847158476719700115462),(1656,47834258939923),(1657,70124486763719268796407943),(1658,247610980067397176060280905734),(1659,47832447107091),(1662,65289927187903518518485139),(1663,47832447107097),(1664,8412679160296561352741),(1665,6789194545579271716903),(1666,72240106916522971331068040),(1667,9298059812248247607377),(1668,15973466291),(1669,901257829432699492432431382569),(1670,1008926177124515936),(1671,139625333820366856),(1672,16913399905),(1673,98962489376798),(1674,9298244481827028074620),(1675,1135008273315135585),(1676,9335137999664684048585),(1677,262470492037476332790507159556),(1678,495452587550883862),(1679,860271097550381080),(1681,454892702778335252),(1682,8560118009301034123397),(1683,1139541563447935166),(1684,7822122094977765023765),(1685,968389931113570457),(1686,7969898762884168753285),(1687,2028486098790218399601680219283477),(1688,1067465272343003277),(1689,990909029500002437),(1690,66498890031625530464845957),(1691,8117526774614708363397),(1692,391847256133115929),(1693,76169742915970285777748092),(1694,463918594066292761),(1695,46733808017433),(1696,963883583378350217),(1697,1013430876934635665),(1698,74357830308926942525276326),(1699,9076870068535266394247),(1700,3800484190580187258921),(1701,609136019573626447386241253544),(1702,8301994201055266668677),(1703,463901001410486280),(1704,463904850171043881),(1705,7969822190145161552008),(1706,1008926177124515953),(1707,8301994210403196018821),(1708,360328106927792153),(1709,137454927274174),(1710,17613609726801645310645872814238875652),(1711,589329282504707861550000816215),(1712,65289927318509556509859976),(1714,9335065929974877429893),(1715,83015275585556),(1716,9076901570639759335590),(1717,2150190453584401461496005454520324),(1718,212949263467218831024366600196),(1719,3800484189480675614761),(1720,238717171281231877),(1722,463918595274367007),(1723,47834460315673),(1724,7932955736791659626649),(1725,328789163828871193),(1727,55528894382121),(1728,1035941177416278159),(1729,463918594066292758),(1730,15089828501747556081668),(1731,47834460512281),(1732,6641260259931911823383),(1734,8321925148),(1735,53332555767860),(1736,8117378108542367334452),(1737,1135006621967024182),(1738,100616455266454),(1739,144294679154210597108698960016868626284550),(1740,74357498236005667501957255),(1743,9076626847213796294806),(1744,1085494517279801510),(1745,29140078370836),(1752,132506655170758),(1755,125351037239326),(1756,3556933651),(1757,100617260572822),(1759,139100435169308),(1761,7969817686545534206100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970121,get4 s1970121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c11b840b0f55 0x40e13a82730412 0x267c097837b0319 0x213c2bd8854825f) (w 0x40c02b812f108a 0x14dc05f8491086a 0x10a40a381290aa6 0x5043b880e10aaa)) (q (w 0x187460c89750292 0x16c429d83f91716 0x3da05fc51f094a 0x6b2081cc53171a) (w 0x77c04a83031376 0x102c39f861e812b 0x124404a82f9064e 0x2fc4d78103091e))) (q (q (w 0x1d8c2d88b8b0a76 0x51c07580a9017a 0x15541368a73094a 0x1e4c3c787810a3e) (w 0x5240a087710f6a 0x25c60c80a712ea 0x2a63ef88d6812b 0x3f40a381290df1)) (q (w 0x15541368a73012a 0x25628f80a712ea 0xae4192829d0e85 0x29e1fd851f1b2e) (w 0x23bc18f872f15fd 0x29c4288b7512be 0x365a053cc190a3e 0x29c190814116ea)))) (q (q (q (w 0xfc0948c190a3e 0xe7c47940a787f6 0x215205ec8eb11ea 0x370c42b884d073e) (w 0xb3411b80bd817a 0x1dc438087410f56 0x34bc19d8767038a 0x14f430180e10196)) (q (w 0x81c05384950b36 0x116c1398275040a 0x30641fc840108ba 0x155401f8a1b0252) (w 0x15e428f897112ea 0x14dc2a985fd08b2 0x21c41d5896a814f 0x14fc6568ba9017f))) (q (q (w 0x286c60c80a70a76 0x15542158975007e 0x36e46cb40a78a3e 0x1cbc57f88ee81d7) (w 0x2dd44af831f0642 0x3ac29f40fd90a2 0x166c2d18ba9195a 0x2f2075c42b0a3e)) (q (w 0x81c0e88303059a 0x4a44b4814b040a 0x1dbc3d9879f01c2 0x2f60e28c190196) (w 0x1c040ed874105f1 0x1d9c05e8321028e 0x1dbc3b886030f22 0x117422d83fb1b2e))))) (q (q (q (q (w 0x32c0808d2f07f2 0x3f4075853d0a76 0x286c0948c19014e 0x25c44ba8555007e) (w 0x17f422c85790a3e 0x29e3b285370aa6 0x2f63e08cf51ae1 0x8e447783c919d9)) (q (w 0xc7c1918235059e 0xb446d1834104e2 0x1f0467a80bd0416 0x4a460c85391b72) (w 0x25d428f8555007e 0x2f62d1859b014e 0x67413780b70491 0x6fa05bc3230676))) (q (q (w 0x1c043e8838b070e 0x1e3c0a585ff016e 0x32c3b7879f0ee2 0x36844aa40b79832) (w 0x316455e40eb9242 0x8d436f8a7b01d6 0xe1c14b8a130c96 0xc84380873b0fa2)) (q (w 0x136426d8617016e 0x1664214897309a6 0xfc06587f707a2 0xb8205bcc190aaa) (w 0x1dc4191833b05f2 0x3ae60c876f0f3e 0xe2c1c385ff037d 0x52c07587010fa2)))) (q (q (q (w 0x306406583d10c2e 0x1f441c3869081d7 0x185c07583210e02 0x2ea44b984db016e) (w 0x40465683d1017e 0x166c05e853f0196 0x155401f8a1b1832 0x2de05389750a3e)) (q (w 0x219205ecbd11099 0x23ca05fc45f0756 0x2f405f8855151e 0xdd404140bd820e) (w 0x154c58b88571066 0x2f4041c1290bfa 0x7440358275040a 0x306429b814b0372))) (q (q (w 0x38401f851f1436 0x7143b381010196 0x3f61d5886c81d7 0x21d2081c5f91739) (w 0x2fe07e80bf0756 0x24007800d0fe1 0x19d423e84ff0be6 0x2c5c495896f12ba)) (q (w 0x15c1378205017e 0x3ac1a88d4f047a 0x12b41fc84291436 0x180c3b3848518a6) (w 0xfc08087c1095e 0x14f406580a70aaa 0x147c29d8c1912ea 0x41c04b8095016e)))))) (q (q (q (q (q (w 0x3f63e58dbe81d7 0xc0c157833d063e 0x8141388235059e 0x7440358083017a) (w 0x4a429b814b0372 0x1dc43da851f1436 0x20e0e287671832 0x1c0c38283d90559)) (q (w 0x257433a83a70c7e 0x2c5c495896f10ee 0x9c43098205017e 0xef405c864f0706) (w 0x354451c81db0d76 0x20c1a88147047a 0x314c301876701d6 0x1ef43c98485095e))) (q (q (w 0xfe43b887c11006 0x3840658101195a 0x306405b853d0a76 0x147c2aa803f1436) (w 0x25c04a80a712ea 0x20e04a8765020e 0x20c3b38b951b21 0x2542d385a50b32)) (q (w 0x72c2578602814f 0x30640f0814b0f82 0x2de01f801d0196 0x236a05cc3a51b21) (w 0x6441bd88d305be 0xdec11740bd9346 0x268c0c78191004a 0x51c09480e1017a)))) (q (q (q (w 0xdec0c840b98172 0xabc05c88dd10ae 0x1c046cb87410f56 0x8dc1a981c516ea) (w 0xfbc6638603046a 0x117422d83fb0af2 0x154c29b845912e2 0xfe409480e10bfa)) (q (w 0xf443cc87710762 0x2dc01f8c190196 0x14ec2aa801d094a 0x29cc05389750a3e) (w 0x2e604b80950106 0x2d9430181d700d5 0x30643e08485095e 0x1d9c3b280b8817b))) (q (q (w 0xfc25280b7017a 0x32c29d8555003a 0x25404b851f12ea 0x76053808314e6) (w 0x20e5ea853911f1 0x29e13a877712d1 0xc7c3e580fd11e9 0x285c1578235067a)) (q (w 0x180c66180bb1a16 0x52c053806b03a2 0x1fdc3e6820d0252 0x306401f876f0f3e) (w 0x2de1e78878814f 0x32b450d8a11014d 0x2f5408080ed1832 0x8342aa8975007e))))) (q (q (q (q (w 0x20c29d8405144e 0x7428f8097012a 0x2543b280950ece 0x51c1aa80d08107) (w 0x1fbc3c6879d0492 0xb3c01f87dd0f86 0x1bd430a87670566 0x2dec5bc82710dfa)) (q (w 0x129400a801b0d16 0x25c2cd85a30b4e 0x20c539801d012a 0x29e28f855512ea) (w 0x1d0409580930359 0x1ddc1c481990e02 0x330c24b84f90c2a 0xa7c0e5860309a6))) (q (q (w 0x1f3400183d10296 0x306401f83b10fc2 0x236c05b887c8127 0x237205bc3a511aa) (w 0x1eac16680b714fe 0x24aa05cc147064e 0x2dc4b789651b42 0x6ec13980b7846a)) (q (w 0x188405c87010fa2 0x2e60a3851f0412 0x1ac05c80b704e1 0x123c248860303ae) (w 0x1f34214843b1986 0x306401f87710762 0x10142528093028e 0x29c513853b080e)))) (q (q (q (w 0x20c53980cb0aaa 0x147c04b8095003a 0x2c1446e406b92ea 0xb3405bca7f020e) (w 0x24c035897301ee 0x12942028095144e 0x74053853b080e 0x306428f8555007e)) (q (w 0x29cc4ba80cb012e 0x1d9404a87670106 0x10c46cb401d812a 0xa464a406b87f6) (w 0x21da049c6410107 0x41c42b88f5158a 0x29e35f8d5a812b 0x1cbc30c86bf1a89))) (q (q (w 0x2ee11e86528173 0x1fc205ec375155d 0x138c37540bf82b6 0x3ae334863881a3) (w 0x234c46a80b911b5 0x3f6356822e81ef 0x25da075c61901d5 0x41c156412b820e)) (q (w 0x52e08389f4825f 0x1f3a0ccc1070781 0x41c174419d820e 0x6fe0838a248377) (w 0x283a0e8c1071455 0x41c51d41d7820e 0x77e0838a8283b7 0x2a420f0c107143d))))))) (q (q (q (q (q (q (w 0x41c56641e5820e 0x8e608389e28433 0x2c12133c10715f9 0x41c1d6426d820e) (w 0xa660838a70852b 0xf4a14ec1071641 0x41c004429f820e 0xab608383128013)) (q (w 0x3a006c1070019 0x41c51a400f820e 0xade0838ad6856b 0x2e3a15cc1071735) (w 0x41c5ec42cf820e 0xb7e083843c85b3 0x2f4a170c1071035 0x41c42142e9820e))) (q (q (w 0xbfe0838a9285f7 0x2b12181c107090d 0x41c3c44313820e 0xcee0838cb28657) (w 0x28da1a6c10719a5 0x41c50c4353820e 0x76132801c820f 0x25aa0d5c3270355)) (q (w 0x53c3f843558eca 0x81417b826e829f 0x212c0f58836870f 0x2a946a54389933e) (w 0xe2e19687330792 0xe360f681f710d5 0x20121cfc0091019 0x21fa1d6c009001e)))) (q (q (q (w 0x3c3f843bb8bda 0x13f419d80090783 0x3440343d38a0a 0x20ea1ecc009001e) (w 0x215a04bc01d012e 0x78c43a43ef8eca 0x1016042847a87f7 0x76a203c7651129)) (q (w 0xe5c195440b8d8e 0xe241e783e50877 0x254a1c4c9bf106e 0x3e429e443d8ec6) (w 0xf9418281de88b7 0x7cc243c3730792 0x122e1908cc08913 0x123e43e8c2b11b5))) (q (q (w 0x19ec4fb840b03a1 0x4aa205c319010e 0x10ec1f284918742 0x4aa24bc1f7092b) (w 0x341cf44a58d46 0x1a8c31d44b1801e 0xe3225ac677043e 0x1d8c3f844db81fe)) (q (w 0x87c351863c89f3 0xe6c19545398cee 0x21f42c4c9d50af7 0x3c3ec45a186fe) (w 0xcac1f245b38012 0xea41cd85cb8256 0x183e1bf89e90bff 0x270a30bc1f70bfd))))) (q (q (q (q (w 0x187e1bf85ff03ce 0xe6c136832b166d 0xdc41b780968c43 0x2400683c086df) (w 0xf062bb89c686e3 0x188e42580f911a1 0x20f2325c31f0e01 0x1a2e514883501fe)) (q (w 0x1f62348c67b1801 0x4ac1f2469d80fa 0xe641d385ca8d5b 0x172e05680c08733) (w 0x202a35ec15b13b5 0x4ba084c1090226 0x32ea089c3070622 0x187c43b46df826a))) (q (q (w 0x1cee1bf85fe8df3 0x1cfe41a8489107d 0x5c23a0c1eb10fd 0x1d4609a8743838e) (w 0x1d4e455839910bd 0x1d4a3aac31310b5 0x1dde4da885f03da 0xe623bfc5ff11e9)) (q (w 0x1e0e432878186fe 0x364a2bdc57b10a5 0x1e263b283a5104a 0xa8c12982d90da5) (w 0x70c52681070caa 0x23742fc87330792 0x25c3c488c510fa 0xdcc46246558eca)))) (q (q (q (w 0x1e3604b878986f2 0x268c3c68d770ca9 0x17fc68b46558eca 0x1e4e2ff88dc8f23) (w 0x195404b878d0f22 0x209408346558eca 0x20fc42b83c90752 0x147c3b2845b136e)) (q (w 0x21ba22dc097003a 0xfec0f1885f053e 0x6450587671356 0x4d40e2817700ae) (w 0x21da0f1c51f0272 0x2d2c2ff8107074e 0x306429f81e30efe 0x3e44ba8129026a))) (q (q (w 0x166c04b851f05a6 0x116c2d185a70b4a 0xeac47a41e38caa 0x169c0f1837310be) (w 0x195404b845b0b4a 0xa7e3b289a283c7 0x20d43b283ab10ad 0x361c14f851f1436)) (q (w 0x80c4ba41e383c6 0x7445488ab053f 0x2c541d285a085a7 0x322c20543fb82de) (w 0x237447a8d111a0e 0x1ccc1e482d88817 0xe9446288db08b7 0x102e3b381f50816)))))) (q (q (q (q (q (w 0x180c20584950f25 0x26dc0708d8d0396 0x5bc3b282d3003a 0x147c3b283fb0a7a) (w 0x21d21fdcd8f05a6 0x102e42f887708b6 0x17fc3bf82ff1a21 0x1d9c3b2840b03da)) (q (w 0x11c34e85788817 0x216c0f6818d0322 0xcd429e8a1b01c2 0x1ccc1e48aff06c2) (w 0x147c2a985371156 0x5bc00e89b70bfa 0x147c50d840a8af3 0x293427385fa8b37))) (q (q (w 0x41e32381068b43 0x25d4094859b0af1 0x15e60b7801d136e 0x230c2cdc3ab10b5) (w 0x5bc4db840a8b47 0x16942d3801d0b46 0x166a1fdc3fb0af2 0x230c1d288a91436)) (q (w 0x102e00e851f0eca 0xdfc6888c2b162d 0x286c24745798eca 0x51c2bc83a50c3e) (w 0xd4428f876712ea 0x102c0f183fb06fe 0x1bcc173829483c7 0xfee35285071a32)))) (q (q (q (w 0x24007800d0021 0x23a40f987528817 0x1cfc4254579834a 0x168e09a87408b37) (w 0x23a441f88c5092a 0x80c6c4883c8c3f 0x1e240f189750c3e 0x2f941c4461f812e)) (q (w 0x25c30f8d87107a 0x23121c4c1e3003a 0xa7c24bc8e9092e 0xa7e00e89cb05a6) (w 0x23741f283191605 0x125c4f4860f0792 0xa7c00e89cb05a6 0x25d40a38934853f))) (q (q (w 0x115a169c01d116e 0x11ec24180510ce6 0x125224bc5e90c16 0x187e4ba8147133e) (w 0x195639786cd1499 0xb4c00e89cb0c3d 0x187e0f18389053e 0x23743b18be5091d)) (q (w 0xa7c169861f0c1e 0x78c00e83891396 0xb4e260847c853f 0xe262f985f91a19) (w 0x1bc2247cadd15c5 0x23d2307c5110cf6 0xc7c19f40bf817e 0x22dc1b989b10c3f))))) (q (q (q (q (w 0x4a409a8889003a 0x188c6c3897511d2 0x78c14f83391096 0x21ac08488a48c47) (w 0x2c1a084c37f071a 0xea44a9469d8a3e 0x41c35e81090d3a 0xdfc2a985370792)) (q (w 0x426412801d116e 0x229434ec0e1067d 0x23a41908147133e 0xdfc41289750212) (w 0x7445b85530a6e 0x42614f81e30c46 0x188e07c80ff0e7d 0x27622bcc57910bd))) (q (q (w 0x1af609a81291696 0xdcc1dd45798af2 0xcfc18f85790777 0x74583859b026a) (w 0x188c28f897503c6 0x78e14f8109012e 0x15e641f85a30efd 0x215a2cdc61f0d79)) (q (w 0x15e4083859b0752 0xeea2bcc1290c46 0x78c2bc89b7026a 0x42404b8975003a) (w 0x361c3f94097853e 0x219204bc109012e 0xc4c43741e3890e 0x1f9c51385851956)))) (q (q (q (w 0x10bc21584310ee2 0x5bc60c851f0852 0x1d5445181e30aaa 0x7428f89b50eee) (w 0x7dc08080ed01c2 0x42404b829f01fe 0xc4e0fb878283c7 0x1ac697873d0e01)) (q (w 0x10ac3f3853b144e 0x155449a83c10626 0x25d43b88129028e 0x147c0f183210916) (w 0x3b40708c19003a 0xa7c07f81f70202 0xd9a035c109012e 0xbec04a41e3866a))) (q (q (w 0x7dc0b789b50eee 0x1be40fb8780812b 0x2544ba8147126a 0xa7c00e80ff00d6) (w 0xf92035c0970212 0x209408383c9061a 0x7dc3bb8755012b 0x147c583801d136a)) (q (w 0x30fc04b8109053e 0xbea189c06b053e 0x26d445588c303ee 0x7dc04a877e8777) (w 0x30fc00e89b50776 0x42414f806b0626 0xc44376406b812e 0x16ca04ac6710d7e)))))))) (q (q (q (q (q (q (q (w 0x341d64097801a 0xd9c38e89148213 0x91e16b8246853f 0x23a2189c253193d) (w 0x328430743ad8e82 0x15ea1ddc3190cf6 0xcac14943c183d6 0x121e11183970cf2)) (q (w 0x122e12680730511 0x31f22bcc6770dd9 0x19c414f457b8aee 0x3494119828a853f) (w 0x94c327895e8b0b 0x166e3438685046a 0x1a2438089831542 0xcb455745a38d0e))) (q (q (w 0x23bc1b7859b0b67 0x1ac46b801d117a 0x214409d8c3c86df 0xe8c0e281f710e2) (w 0x22f43b2894d092a 0xdbc03588d7003a 0x361c428837d0fbe 0x7445e88d706de)) (q (w 0xc845ba436f80d6 0x1ccc32585a28b37 0x7445e86870d12 0x147c1b7859b11de) (w 0x166c477837300d6 0x7403588bd06de 0x12ac019401d8a3e 0x3cc425406b8c7a)))) (q (q (q (w 0x104c23d436f90d6 0x76a28fc5050957 0xa422cdc32d1782 0x115c23e45a39a82) (w 0x188e36186608c1f 0x192e33d83070525 0x18f2343c6c90ddd 0x19dc31d46898d62)) (q (w 0x1cc3f846c98d3e 0x90432746f980f6 0x2ba464446b98d72 0x1b1c1838ac68e03) (w 0x1a84208863c8e7b 0x17562c585d48e7f 0xe9c3a0c6c703a1 0x44c2d1475383be))) (q (q (w 0xa7c199864309c6 0x5ca089c25306ce 0x53a14fc13900b6 0x137422b414f82aa) (w 0x18fa0aac47f0906 0x98a2d1c7030e1e 0x190e149828f05c6 0x1d560b081650fe1)) (q (w 0x273a3bbc66d18b5 0x32023bfc5ad0b3e 0x142c308478186e6 0x1e2628386f28f07) (w 0x1e3602b842908f9 0xe623c8c6a30de5 0x7b41cc479383e6 0x10dc21a8d1a8733))))) (q (q (q (q (w 0x1e761218ce2886b 0x4223d2c0851285 0x2b2a084c5f30bf2 0x83431344f789ee) (w 0xea409547b38c2a 0x1d1427387608f6b 0x1ef60ec8a2c8f73 0x24023e7c1d9186d)) (q (w 0x1a9c09547d19b46 0x1f7e0f5887a8fb3 0x1c8c31c80fd0c7d 0x21e43ec86ec81fb) (w 0x18fa3ecc2e90d7e 0x198a3f0c419045a 0xccc64f47e7809e 0x204e19582908fe7))) (q (q (w 0x85a40dc6cd0cc1 0x5440ce482583ce 0x55c57548438c8e 0x4ac32a485183ce) (w 0x2fda32ac26d0752 0xcb439983c915c2 0x14444ac485386da 0x3494022808a9147)) (q (w 0x2400687ea914b 0x4d41d648ad801e 0x92c2c243ad8276 0xb343e8458586e6) (w 0x256353809491b3 0x1cbc09783531035 0x206e3608c1086a7 0x1bf41928323168d)))) (q (q (q (w 0x40e2f98102921b 0x1d6a487c2cd139d 0x22b22e9c6ab0ba6 0x5d2493c5f30bf2) (w 0x1304534494380b2 0xb04320494f8eb6 0x25663668a8892ab 0x13224b0c2070679)) (q (w 0x1334698402b8056 0x167639a859c8993 0x1cfa4b9c5651ac9 0xddc679473f8cea) (w 0x25de1bd8cd092eb 0x1b224cfc5691ac1 0x1cac3f046c98e46 0x124e39b84928fc3))) (q (q (w 0x174a40dc66f1035 0xfb429145d38e46 0x148e15987c287db 0x1f023e1c5251709) (w 0xfac62943e987d2 0x166e1bc859a8f83 0x1252243c379090d 0x7cc17f449586f2)) (q (w 0xe661bf839885ff 0x18822c4c37f0b11 0x17b41c4462186e6 0x11ae396846a8713) (w 0x10d21c5c36d0715 0x1b0c22843eb87d6 0x11461208a38886b 0x44a35ec3510d79)))))) (q (q (q (q (q (w 0xdcc41c41138ce2 0xbee1ba82fa9073 0x10d2421c3751085 0xeac3a9443585da) (w 0x26ae0348cea8ea7 0x26b62fc85f3195d 0x346a4d7c235150d 0xdaa279c4f300c2)) (q (w 0x11924d8c70d0e32 0x1a6a232c46309e6 0x82c1a044f38fee 0x19d41fd85d49377) (w 0xebe3a283af18b2 0x177c15a800f073d 0x177c5ce439f8bd2 0x1c3c38e836487f7))) (q (q (w 0x21e404a86468bab 0x3c00483f6812b 0xccc1a949bf801a 0x94c3238c9f0e3a) (w 0x16f42e6809686a7 0x43c29689de9387 0x272e1e487b8938f 0x15224edc1ef03c9)) (q (w 0x108452b89df805a 0x279e164898893c7 0x256a46cc8d904d9 0xdaa4fac8db115e) (w 0x14944e749f7863e 0x282e12c812e939f 0x336a4b4c20b12d1 0x171c64d4a0d8ae2)))) (q (q (q (w 0x19ac5014a0f8b72 0xb940974a198c32 0x16f42e6840a85cb 0xfdc1f98914943f) (w 0x323420189dc922b 0x6431449dd8426 0xd6c020855a944b 0x1b3c3334a278292)) (q (w 0x28ce2b88c409457 0x106c006800f07e1 0xfd42a74a358842 0x24167800f146f) (w 0xeac43342cf801a 0x250e09c89429473 0x8340fec20703f9 0x28ee1a887db0642))) (q (q (w 0x170c2b88a331509 0x15fa519c86b10ca 0x103c2a74a3f882e 0x293e09d8a4e94e3) (w 0x29ce24c849d0bf5 0x30643b587850209 0x1dc40a28b28820b 0x1e162938ca6828b)) (q (w 0x78e1bb815103c5 0x29ee086811b1015 0x2d7a541c0e1187d 0xfc46414a858292) (w 0x34004800f07ea 0x18444fc87470a16 0x2a3e2b985c3113e 0x320a0cec6470339))))) (q (q (q (q (w 0xf745ed4a91884a 0xf8c3434a9384da 0x120a550c26d0eb2 0x2a9620a867909be) (w 0x13a417a823506b5 0x9b41ee83e30da2 0x272a55ec1470642 0x1c4c66749cb8e66)) (q (w 0x308c6194ac58e22 0x1c9434f84150cea 0x2b3607d8c8c9597 0x180c29284f507d6) (w 0xc842ad87850aae 0x2b5e4b388f315a6 0x29cc2d085bd14d1 0x1d1439287330792))) (q (q (w 0x8cc1f18d0295c3 0x166469989e71932 0x2b844798ad315ae 0x19e4339895b12c6) (w 0x21c19c85fd0aa6 0x16240e283ab10ea 0xdfc2ff81f51062 0x253c5298a6895d3)) (q (w 0x256c5708ad70b32 0x1d142fe87250aa6 0x294e4b183ab10ea 0x2a9424188610a35) (w 0x1954529451b882a 0x7d44188ae90a36 0x16242ff8087038a 0x17f43b388c106fe)))) (q (q (q (w 0xd0c1928b508a37 0x8fc25b833d14a7 0x74610820d1722 0x23cc5698d82954b) (w 0x16f4295854695af 0x1ccc56b4ae18e4a 0x2ba62fe85530b42 0x2e742e686ab1311)) (q (w 0x10545708ae90bf2 0x1164552895b0f6a 0x2bf632a896295d7 0x146e28d876715d6) (w 0x156a575c2ed17dd 0x30244854aff95a6 0x16f42958ae113ca 0x1ccc1e485a117de))) (q (q (w 0x154c4b1842f15fe 0x16241bf85fd0e4a 0x2c4e2cc8602960b 0x2c1649486551609) (w 0x2a4c086c10d0ff1 0xbec2a58c091216 0x16f42958ae106ea 0x242e3928ae915fe)) (q (w 0xbec549caad11e5 0x10bc3da890b03ce 0x24a458288c115fa 0x279228dc51b0ece) (w 0x18841b98bef0386 0x2152485c3cf0e66 0x3c44c04ae98dbe 0x1a4c35589f495fb))))))) (q (q (q (q (q (q (w 0x40c46085cd1312 0x224c57e88f31216 0x754078833915d2 0x40e42a83ab10ea) (w 0x146e28d87670caa 0x2a1467b8acd0edd 0x5c24fac23d0642 0x2bf60788ae983aa)) (q (w 0x1bb2582c351149e 0x1a7c33b8a1f0d8a 0x8445de4a1f979e 0x32dc19e868f076e) (w 0x39450f886d0c2a 0x21640e7817101ea 0x1f6c1908b0510e2 0xc641a88a4f0756))) (q (q (w 0x223436f886e90e3 0x2c14438885a962b 0x2162438c3ab162a 0xc84582823d0966) (w 0x21c61d58871162a 0x16f43ac8c75195d 0x1c4461f80e10a96 0x9b409586c705b2)) (q (w 0x2ed439283190752 0x2c146c1883a960b 0x21c44278837028e 0x2c1609d8afc90e3) (w 0x102c67484d10d75 0x200433d874710ca 0x15c10283d1051a 0x5d419e80f501ca)))) (q (q (q (w 0x1f6c5da86d502e2 0x34e434784a906a2 0x21b41ad82350c2a 0x4ec1d58319143e) (w 0x2b44ce44d18642 0x13440ec881704da 0xc8418c835b046a 0x134609d83cf0756)) (q (w 0xc84400c23d06b5 0x2674268885a933b 0xeac09d8b0510de 0x13465da8871135a) (w 0x814274848b0165 0x9b419e86c705ea 0x32644c38235076a 0x7d418c81470642))) (q (q (w 0x22e2059c37f0bfe 0x1eb445882111596 0xedc1e8842f117a 0x12a42ad823d0482) (w 0xd443ed8c99130e 0x38407480fb028e 0xc840598c3f067a 0x1d64237842490e3)) (q (w 0x15342a586c90e02 0x30fc19e80e1040a 0x1c4419083510e4a 0xf7416c86c70e1e) (w 0xdfc18c85ff04da 0x2a1c4414425976a 0x222c0708acb08df 0x21ec11e8d7f187e))))) (q (q (q (q (w 0xc842a98871084a 0xcf407d81fc884b 0x8dc1db8d7f187e 0x22ec64c89870f0a) (w 0x257c58c888d0166 0xd443ed8321084a 0x2cc6c1885a81f7 0x3ec4378859028e)) (q (w 0x17cc04b40fb8756 0x39a0fec5f9176a 0x3842f989271596 0x17e45da8aa5187e) (w 0xf62073c23d150e 0x16240fe80e70be6 0x134407d85f9176a 0x20fc078885e81cf))) (q (q (w 0x3ee16c833f0e66 0x20fa212c6df10bd 0x3ec2c38983149e 0xea4136812b0d8e) (w 0x180a268c3ab01f7 0x1b262cc875917e2 0x1a4c380c3f9173d 0x26242a388eb10b3)) (q (w 0x1b2639286c9179e 0x16f43ac8c750bf5 0x8cc0c0864a90e3 0x151c604854b1772) (w 0x1c444388bcf1312 0xea413682d90d8e 0xc641bf85ff07ba 0x1c44364464b8e4a)))) (q (q (q (w 0x4ac16f86c705b2 0x1b261d4839b04da 0x1b2245cc6930f65 0x116c43f885f0396) (w 0x116c47646c98756 0x422364c0e70d92 0x4261e782d90e66 0x39e07386c9176a)) (q (w 0x39a364c4e108a5 0xd8a073c51b0caa 0x360a28dc7110e3e 0x1bec2aa48bd828e) (w 0x287e0ea8980935b 0x153c0708c3f09a1 0x21c4378871108e2 0x9b409586c705b2))) (q (q (w 0xea42fe87250aa6 0x15fc18c867b09a3 0x2a962fe85530206 0x3264059846f1631) (w 0x23b45cf88ea88df 0xc4144823508de 0x153c34983f91772 0x1c444388d27179e)) (q (w 0x1c942a982d90d8e 0x4ac13685750bfa 0x6240c2839b0656 0xdfc2ff817f020e) (w 0x2acc57f446f8752 0x5fc083846f12c6 0xdfc1d485530bfe 0x3ea237caa50aea)))))) (q (q (q (q (q (w 0x1c44239854f1506 0x1b1c16c84d110e2 0xe6c136812b05be 0x17f439285530752) (w 0x17f42a9857f0756 0x69c0de40fb8206 0x69e0e581470c06 0x222c43d8c211119)) (q (w 0x69e0d38c3e837b 0x23b44da8c2111d5 0x1e140d3810488e7 0x11cc1908c3f144e) (w 0x30400980a5037a 0x153c1fc802b1772 0x7d41f2818b030e 0x1bc427684df0a32))) (q (q (w 0x349c3888bcf0cfe 0xb7c36382d910e2 0xea41cd826d0256 0xeac2fe801d0aa6) (w 0x116c5da857502de 0xdd45e340a58e4a 0x306543855b0792 0x24a455988c115ae)) (q (w 0x15d4052855312c6 0x29632a846f01f6 0x17cc4938aad07b1 0x7f45da85f90212) (w 0x102c5828cae81f7 0x4162fc81090be6 0x2ed41d580fb0aea 0xeac2c4810481f7)))) (q (q (q (w 0x24a207dc0fb176a 0x15d417d88c11526 0x258c08181e70b12 0x1d9c052865501f6) (w 0x51c2ad40a581ce 0x3ee09d899c81cf 0xcf419f801b19c9 0x156c37f86fb028e)) (q (w 0x40e2178a8712e2 0x153c082c4710de1 0x5c445480e10cf6 0x265c465883d1a7a) (w 0x21c446281471aea 0xb6436387110e66 0x4ac16f812f0396 0xe6c43e885d11aa))) (q (q (w 0x17f400e83a50752 0x154c39286550756 0x262442c85468213 0xb6443887111b22) (w 0xb7c097812b0d8e 0xe941d4839b11aa 0x42439286550e9e 0x236a084c5fd0aa6)) (q (w 0x2940848187874a 0x100c3b741098ece 0xe942f984b0834f 0x61e0c38bb50bf2) (w 0x61a0dec13b0f79 0x2960848767014a 0x152c2bf867b0209 0x4ac16c41058a9e))))) (q (q (q (q (w 0x4ec41b41098752 0x4942a74187828e 0x3c004800d07ea 0x72e39286ab146a) (w 0x1c842a780d9066d 0xd8c11a8af083fb 0xf660788176866f 0x8f43d986db142d)) (q (w 0x25243d9894a88df 0xe02238c8d1116e 0x1a4c238857308b6 0xabc2c344739312) (w 0x12dc34d86c511d2 0x11c46868c2113ea 0x22dc4a4894b10d6 0x170c2de88d11206))) (q (q (w 0x2ed432a83ab08e6 0x20443eb86d50e9e 0xe04371858688e7 0xf842388a8f0c22) (w 0x13464f389890d26 0x34344fa89cb11d1 0x22dc4a4894b10d6 0x170c2de88d11206)) (q (w 0x2ed432a83ab09a2 0x23a2239c4731022 0x252c43589f508b6 0x234448188b71292) (w 0x18241f244d19022 0x1a9c1cd812b05be 0x19541d584d1190a 0x3c09246db88e6)))) (q (q (q (w 0x30240fb85df0faf 0x4ac16f871107ca 0xeac5da88c90212 0xe6c64286a70bd2) (w 0xeac26887250b86 0x11ce23986db0caa 0x343436285f910e1 0x2f3c64285bd07be)) (q (w 0x1f42268c69f176a 0x154c26846db8556 0x137c5508ac889a3 0x16f41cd8d0d025e) (w 0x2ed41d48bcf190a 0x7dc54748378d3e 0x11cc268883690b3 0x1b54052874f0ed2))) (q (q (w 0xa7e14f88fc88e7 0x21b416680f10db5 0x241c4ab83ab04da 0xb3c00487d689a3) (w 0x18444fc87470a16 0x1c941d583e11552 0x153a167c8590b86 0x1a1a36dc64110e6)) (q (w 0x1a1e1cd826d05be 0x22243a3c1471969 0x74c0ba47d7876a 0x11ce1d28472906f) (w 0x2e9a436c42f08cd 0x177c04b4871838a 0x83c20186289117 0x23a46ba89a48807))))))))) (q (q (q (q (q (q (q (q (w 0x195422d864b1296 0x1624444801d0aa6 0x42438881048c97 0x1c9413683190d8e) (w 0xcfc19088e8820b 0x192c2a981049193 0x1b1c2c388c8820b 0x414070826d0546)) (q (w 0x2222082c3a511a2 0x192c42586df0bf2 0x34342e8886b11a2 0xe9405285cd0b7a) (w 0x4160528473020a 0x11ce2de85cd1a19 0x3c20586df1101 0xad465784b10012))) (q (q (w 0xe941d585df0bda 0x192e2f48859176a 0xa7a42cc1d318a1 0xa7e1a1821113ba) (w 0x2a42082c64b0209 0x192e2e187251812 0x26241d2869308e1 0x1c4452644718caa)) (q (w 0x265407086b50a9e 0x16144748321067e 0x252448f867d085e 0x4ac32a894b074a) (w 0x2326392826d060a 0x242c4258c2911d1 0x15d45ac48fd8b12 0x168436f87111096)))) (q (q (q (w 0x11c446488fd1112 0x279c24e84c70256 0x29a40e086551312 0x1d1439285530e9e) (w 0x2222238c3ab10d6 0x1ee41da83cf130e 0x11bc4a585a18e5e 0x338a237c9cb11d2)) (q (w 0x33dc25486b9064e 0x18545c8820f06b6 0xe94468420f847a 0x11cc4a4846f0d73) (w 0x294082895108e2 0xdfc55e85fe88df 0xeac43586df1096 0x232605289cb11d2))) (q (q (w 0x21ac46488fd1111 0x11cc23788b70756 0x1684052810508e2 0x11c423989cb11d2) (w 0x29435c80a5020a 0x1adc59c846488df 0x30fc05d8cf701c2 0x10bc190823d150a)) (q (w 0x25c437d8ce688cb 0x161c2d0c6b508e3 0x2534481846511d2 0x119639286551296) (w 0x26943e882ab1095 0x10540ff8ae101c2 0x240c00e8465123e 0x9b416683a9129a))))) (q (q (q (q (w 0x1aac686852b0b06 0x1d3c23981c11312 0x4ec52142ab916e 0x17e445e888888cb) (w 0x22dc3dc872f1296 0x254415589cb11d2 0x6142a742ab8f6a 0x1ade295872515c2)) (q (w 0xa4c53d81890a95 0x1adc31886370916 0x1b7c425837f0bfe 0x23f4182852b1112) (w 0x2624355826d1a1a 0x1d3c23981c10caa 0xaac1d5886b0e4a 0x1b4427482f48383))) (q (q (w 0xd6c11a826d07c6 0xdfc44485ff028e 0x23a419087b50b12 0x263442543059396) (w 0xeac4358321060a 0xe9446889cb11d2 0x29423782ab0382 0x15cc61c41c1820a)) (q (w 0x20ec3d9884c8557 0x216c36f8934860b 0x11bc3d984d088df 0x19544274305860a) (w 0x13a632a886e89a3 0xd0c237820d1b6d 0x134427486df01e2 0xeac6428693060a)))) (q (q (q (w 0x83e09d820e860b 0x71c35a88f102e9 0x23146898587026a 0x23545c88209041e) (w 0x217446d89a30caa 0x235c46388a911a6 0x1a4c4f3874f060a 0xaac1d283ab190a)) (q (w 0x170c3928745129e 0x83e05281050382 0x2400783f51905 0x15cc2ef82b5146a) (w 0x72a182cc850d56 0xe94182846f8bbe 0x134664285c30756 0x13a611e842f08c9))) (q (q (w 0x83e0e084d1041d 0x702268c57314c9 0x253a107c20f0bd2 0x170c39282ab060a) (w 0x324c67443058e8a 0x3a42a78b510e22 0x7461f84a901c2 0x1140b540e98e4a)) (q (w 0x298c304867d092e 0xf043998585020e 0x20fc4db86210783 0x131c1d289e704ca) (w 0x9b4642874514d2 0x195430d839b0656 0x189224bc5c30e4a 0x213c24b861501d2)))))) (q (q (q (q (q (w 0x268c41a86550256 0x279c2a9874f109a 0x131c25686930756 0x1c943a285c314d2) (w 0x30a446d40e9990a 0x147455a449790ea 0x153c519865510de 0x1c9461f80e101e2)) (q (w 0x149468d45858276 0x17fe55a8cdf17c6 0x15c454b88710aa1 0x189400f85ff1196) (w 0x235430a8b910952 0x161446980a90caa 0xd4409d87db092e 0xe9434983ab0e9e))) (q (q (w 0x170c53484c7095a 0x2a664287250e8a 0x10246748685053d 0x31e431285590f8e) (w 0x1bf437f83250426 0x1b7c19f83431b6e 0xf0214fc01d01e2 0xe944f3862106e6)) (q (w 0x32143a28a69098e 0x186c1cd832b04da 0xf062e187250caa 0xf04476829f10bd) (w 0x154c32a826d059a 0x12b464286930756 0x1c943a285c314d2 0xf0446280e90152)))) (q (q (q (w 0x3a41d285530152 0xeac1d2830508de 0x41405285c3190a 0x7042f4820f0382) (w 0x2a606b8124814b 0x253c074c3e10c21 0x192c43080e8820b 0x1c9416781050e2e)) (q (w 0x210464140e98b86 0x170c3928a350396 0x174c00683f4820b 0x320c4e38a5f0e2e) (w 0x4162e18a35020a 0x706084873311c9 0x23920e5c8b317ea 0x72c46688531a92))) (q (q (w 0x7445986551266 0x261c44241cb814a 0x16240818884841f 0xe94466826511f6) (w 0x29400e86551266 0xa7e09d855a8207 0xb6c08182cf908e 0x10bc0e58ce915e2)) (q (w 0x1d9c49b86551266 0x24dc0e080a5003a 0x40e052801d0ece 0x72e49986710fb1) (w 0x24c448d8103125d 0x326a081c01d014a 0x1bec2ab43058bbe 0x11be32a89328783))))) (q (q (q (q (w 0x125e00e80a51a92 0x293435a8ce908dd 0x125c47287330792 0x74498891b1166) (w 0x69c2314497814a 0xb6c35d84d50f0a 0x18546748af10952 0x203c3ea81cb085e)) (q (w 0x23ec3a787691022 0x17f436a801d014a 0x1bbc2858c9a834f 0x161c35383110bbe) (w 0x17a44998ce90d6a 0x740d388e5012a 0xf7c1474095814a 0x2e4402b8205051a))) (q (q (w 0x1b6436b823508ce 0x25449b8ce915e2 0x10bc052801d1262 0x125c04a86450cfa) (w 0x29408189311236 0x29400e846f003a 0x1ccc55688e4812b 0x24dc32a89330212)) (q (w 0x74052891b0ece 0x74052892f1166 0xc6433b89d08207 0x1d3c3b389371322) (w 0x7449781030c3a 0x2212081c095014a 0x25fc0d3c1470bda 0x1d6c3558c9a8397)))) (q (q (q (w 0x23944e58a0f0bbe 0x1d1432a89330396 0x40c04a87231236 0x185a04ac0a5003a) (w 0xe94466410386fe 0x22cc4988bf50397 0x24dc0e080a5003a 0x74052892f0ece)) (q (w 0xf6c38782d88383 0xea43da8675075e 0x1d3c3b389371322 0x704391861d125e) (w 0x706052801d012a 0x22121d7c0f10685 0xe9446685890166 0x740e0845b11ca))) (q (q (w 0x34a419f40b3814a 0xc8405988470756 0xe9422d88cd11ca 0x2944978767126e) (w 0xc2c13640b3803a 0xc121edc8a30383 0x11644d281f7152e 0x1b7c51c43058bfa)) (q (w 0x17b44428305108e 0x7405980950bd2 0x29400e81cb014a 0x17a42ef8008812b) (w 0x2ce1fc8214814b 0x820e5c6931721 0x2142010c0c5058e 0x15d42a3430586ea))))))) (q (q (q (q (q (q (w 0x15d4619446f882a 0x12a608e854e892f 0x4fe594813f0289 0x23e20a2c1a90685) (w 0x6a61068d7f14a6 0x2d022a8c05d1b09 0x17452c458580ba 0x43608d810c8b13)) (q (w 0x15d404386790905 0x5044484617882a 0x1a14674895e8283 0x1ea416d8bbe8c63) (w 0x18c63188ce915e2 0x119c23180190819 0x118e217829e881b 0x192e07a80e50761))) (q (q (w 0x19f633c841508f9 0x1a1603b807f0ff1 0x1a9e52c82131449 0xfd235bc6791405) (w 0x9e41b546b98012 0x1b5e38e870f0baa 0x1fca3d4c16507ed 0x28ba1dfc813077e)) (q (w 0x255436d47d1885e 0x1f6608d8c268db7 0x1fce241804908f1 0xa7a408c16506d5) (w 0x141c0044835964a 0x17c576484189fe 0x4e421b855a90a3 0x149e2938cf090a7)))) (q (q (q (w 0x1e8e2178cdf0f45 0xfea06fc52d01bd 0x71c0ba43fb8bd2 0x974408485b826a) (w 0x8b421086409023 0x21c62f2894c90bf 0x124c32f8a1d025d 0x356c38a87490e96)) (q (w 0x22461e486bf05d2 0x5c2451c20d1995 0x48c56d48c9839e 0x1d9c084896691e3) (w 0x23bc4a0873906aa 0x2c3a1aac94110e2 0x281c29e48718d82 0x241e11b8d5c91fb))) (q (q (w 0x1f662a487d90a8d 0xcf2485c9ad09a9 0x253e13789279ad6 0x3d448388a106b5) (w 0x97a450c32101ca 0x2556330865f00a6 0xe84133839705bd 0x255e07c817684cf)) (q (w 0x302a4b8c37313c9 0x14c1b549918266 0x26963818d68932f 0x1ce40b183a91b3d) (w 0x3c45ea49ad866a 0x24f41d589b590d2 0x26de4678849116a 0x26b61d28095135a))))) (q (q (q (q (w 0x2544e3c5e51259 0x25cc0928b0093a3 0x24f24eec5290aca 0x233c42488b5136a) (w 0x26b44e883ab13ba 0xfc24d6c3a5012a 0x3154341830314fa 0x159453b897301d2)) (q (w 0x3a64db85df0a52 0x24c45ea80f11471 0x3a442388b3119a 0x3a604a83a5135a) (w 0x4162b285e30209 0x1d6c38a87170db5 0x272c51a84d70d56 0x1c8c4e885c3020a))) (q (q (w 0x2542ef83a501d2 0x27940948c0a81d3 0xdcc082c3dd04da 0xdcc08288ce8607) (w 0x71424488691092 0xe9404a80e90c42 0x58c1ee8364820b 0x122431089dd066a)) (q (w 0xdcc0828739074a 0x3a604a89c701d2 0xdcc1ee89e504d9 0x1a0e1ff8b9e820b) (w 0x41236dc06502ed 0x21a40e280f31ace 0x179442484890c42 0x233a082c0e9003a)))) (q (q (q (w 0x7407c8973874a 0x233c47f88d8935b 0x272c26b48d9916a 0xd5446c49b58d56) (w 0x5dc0b8803706a2 0x41442489ad074a 0x1dca1aac0e9003a 0x2d845684145828a)) (q (w 0x27bc19f83f90dfe 0x740a282051a02 0x26b408283ab10d2 0x741d288cf1092) (w 0x24f20a2c35501d2 0x41445a88af136a 0x26b434983a5119e 0x742ef81451092))) (q (q (w 0x282c33340e981d2 0x18c68741058c32 0x3a62f280e8828b 0x3a607481f705f5) (w 0x326a17dc7391989 0x66a1aac4d7003a 0x112c651419b8e1a 0x540b846cb8d96)) (q (w 0x10dc232470d82ea 0xdc5c944378486 0x11965e1817102ee 0x176246cc1f9018d) (w 0x1cb42a4854d0b1a 0x36c402980b88b1b 0x1c2c38f8c4a935b 0x8b45608a56936b)))))) (q (q (q (q (q (w 0xe401d8650936f 0x1d822dac5b502ea 0xd7e38c835f0cae 0x4bc5108391153d) (w 0xf241ea83e5057a 0x271e19982de8caf 0x5aa4e8c31507c9 0x3840dd49dd81ae)) (q (w 0x6ee0ba81770252 0xa3c4ba807b1229 0x78e0f1837704a6 0x228e45186fb154d) (w 0x24562fa85ef0961 0xa824bac095119d 0x10e41f687c90356 0x2e44159826e8357))) (q (q (w 0xc9c15042b38412 0x1aec01e87fb06b6 0x35b20d5c01d0356 0xd741ab803b01a6) (w 0x8f4228868f1a9e 0x57c5f0856281a7 0xa862b485290e72 0x194a1f6c0e116ed)) (q (w 0x2a52121c2430866 0x3e445144338b82 0x1f263e384088873 0x10123fdc5c50a91) (w 0x1cb42a344058a26 0x12842f28d5493df 0x13e24fac49b094e 0x12844fa84d7012a)))) (q (q (q (w 0x12a227cc4a70936 0x1cb45f544a98e5a 0x1426284847c940f 0x226e23c889b03ad) (w 0x1304117802508f9 0x282e0eb8639058a 0x1532507c5171a85 0x30bc1b44a1d8236)) (q (w 0x251a512c32d06da 0xffc4964a278ec6 0x28ce2fe85731352 0x14ea51cc0e50edd) (w 0x16c3d14285850a 0x112c438405b80be 0x1e8e670854c8a77 0x309a438c03113bd))) (q (q (w 0xc240ef49df882a 0x277e4ef8c329487 0x294e6cf8333025d 0x2eaa52cc06915ed) (w 0x16fc00447e78fce 0x7540bb4a638b9e 0x29de034817694cb 0x1bba3bec37d0ef9)) (q (w 0x1cb45d84a83897a 0x1e0e2e087829523 0xaa548c52d1521 0x13b43084a938586) (w 0x287620b8a1c952f 0x2c1a54fc5bf0a95 0xfa2550cc1f0dfe 0x35402c80690972))))) (q (q (q (q (w 0x16140bb81af0a82 0xfca06ac0f302e2 0x1e2206cc02d01b2 0x19dc37941af8d52) (w 0x299441e43e98d42 0x126425185d88973 0x1e2620d8c4c8b0b 0x1d82532c2f30169)) (q (w 0x54c4064a7994f2 0x1a459e4aa582ba 0x2af60028124954f 0x2b26280850b0961) (w 0xed41e78a4110f9 0x2b5e0338d4e95a3 0x20f440f868b186d 0x7140fb81f903e6))) (q (q (w 0x1b1402180b48d17 0xb1c37780c50192 0xf9409583cd0592 0x2d618d81f513aa) (w 0x77a483c327120d 0x18a2576c1ed166a 0x1b0c0e84af784d2 0x77a580c1df074e)) (q (w 0x7920dfc1bf0616 0x1d9446841e59486 0x224639b88909487 0x2c161748b531229) (w 0x1794587ca4311b9 0x233c37986a51633 0x2342590c507003a 0x34c0d54b298bca)))) (q (q (q (w 0x6ae5a18651168a 0x234c30a82b316f6 0x231c2568b210cea 0x8f422c86d511ae) (w 0x233c58288d5118a 0x245446742b3803a 0x1cfc4694b21803a 0x9bc35a820515c6)) (q (w 0x2c8415982f7056e 0x1cc458288d5047a 0x9be462801d119e 0xc6c46a8ad7103d) (w 0x2daa159c2f705d2 0x1bbc09385f70d8e 0x27404c84cd154a 0x7d428780c9018e))) (q (q (w 0x14dc02b8067103e 0x49e24c801d119e 0xc9c1ab83b7134d 0xffc2008cc6864f) (w 0x1eac3d8879709ee 0x9c422882b1064e 0xc9e46b823d1a9e 0x1a943bd85a511b9)) (q (w 0x11a427686ef0d26 0x29ac33488d31462 0x1b5419388d50d7e 0xacc093801d119e) (w 0x1d946c841279196 0x143c40f84f707fe 0x2e82193c6d5097e 0xac43ba87a71752)))))))) (q (q (q (q (q (q (q (w 0x9c43ca879b08a2 0x100422e8cc71a9e 0x10b411e88d7118e 0x16bc06587708563) (w 0xac4290853f0fa6 0x1bd437d842d06ae 0x347432982430dfa 0x1afc46a823d0c9e)) (q (w 0x234c35086ef0d6a 0x32e25688d7118e 0x1bbc37986bf0cfd 0x2d40c580c9099a) (w 0xffc27b881f03ea 0x49c19380cb0c3a 0x7446782651652 0x231413788cb0566))) (q (q (w 0x2d600e88cf122a 0x32e2f282d9161d 0x233c39880b50792 0x1cc406540b5803a) (w 0x32e1e4801d119e 0xf9416c868b161d 0x32c462838115a2 0x20f400e88cf0e62)) (q (w 0x49e46a8265016a 0x32c0318d4f1189 0x49c17b831b103e 0x32e05a883d11aa) (w 0x234455381dd10b9 0x232c05a883d0bca 0x7446780cb160a 0x32e2838bd6816b)))) (q (q (q (w 0x3aa093c7350a75 0x77651a818b8d42 0x2992121c76711a1 0x74466426f89d6) (w 0x15b42b982b1919e 0x89611286b68567 0xb666d889ad08a5 0x3aa193cb0311b9)) (q (w 0xf45dd40eb8d46 0x1cc43da87b8807b 0x7a405680208803 0x1f45ef40218612) (w 0x10b62f28974815b 0x27e209809f099d 0x422093c669024d 0x110c33e44518e62))) (q (q (w 0xc6c1a3445d80ee 0x11a608d8b10868f 0x12c2275c76513d1 0x2c55e45218b82) (w 0x1ca421087e28a77 0x14862db85208a7f 0x242a2d7c0f51471 0xaf417244d389a6)) (q (w 0xab446c42e5871e 0x24e04984ce8ca7 0x21a233ec6a10e52 0x19fe467884901e2) (w 0x137413982f70de1 0x2e435f8453046a 0x1a2e3348db1135a 0x1022318c6450c61))))) (q (q (q (q (w 0x744a340198032 0x15c42b586a59272 0x1cdc2248d988d6f 0x2a24178836a8deb) (w 0x3a178c73704b2 0x131c21186b11036 0xe741a4863f0c76 0x1cac30c873715ca)) (q (w 0x37429682a5000e 0x1c821a4c38f0a66 0x186419683491442 0xa94154872b0e6e) (w 0x8a4164863a854b 0x256409742298e56 0xa9630c82a50452 0x128c09785350729))) (q (q (w 0x1f8431d84530d46 0xd263958005045a 0x8a4358839d025d 0xd2431f863b083e) (w 0x2a2412e83f3045a 0x186439b86610cbe 0xd26152872b065a 0xa561a486cd0529)) (q (w 0x8b45b886f50845 0x127435881d70c76 0x1cdc51087210a6a 0xa94395832d0c32) (w 0xa561a486bf052a 0xa541c7c6190451 0xfcc3f08452852b 0x1b3c178891100a2)))) (q (q (q (w 0xcb430c829504b2 0xfc214ac349054a 0x8b4178c63f14ae 0x198432f825d07e6) (w 0xa54152872b0c32 0x13e43fc43498e6e 0x1cac178822d072b 0xdac114864685e3)) (q (w 0xbc412e891100a2 0xa54152832d0c32 0x8a61a486bf0e6e 0xa561f986bf0cbd) (w 0xbc639b844f1b31 0x241ce86c10d61 0xfc45b8841f0c76 0x1fe21a4c72b0c32))) (q (q (w 0x18fc11689f50d7e 0xe3c0978a050692 0x1cdc331865f04b2 0xbc4152872b065a) (w 0x1ac21a4c6190452 0x1c8412c86230eae 0x24502852f025e 0x8b431f863b083e)) (q (w 0xcb439b838f07e6 0x186417882a50e56 0x8a611483490896 0x196c152c32d191d) (w 0x1d8c49542298452 0x8b420f86408693 0xf140ed438f8e56 0x24dc00e8944873b)))))) (q (q (q (q (q (w 0x14ce26588f68847 0x9ea082cadf0209 0x1cdc40845358e96 0x76c1d081048c47) (w 0xcb439b836d072e 0x7445a41058452 0x10f44a842299166 0x251232dcd110c77)) (q (w 0x28d431c4663944e 0x1b3e4d887608d63 0x133a358c7290d61 0x113461840838106) (w 0x14ea12ec25d0e6e 0x14ac2a685470b7e 0x16dc2e08096889b 0xa4419982388deb))) (q (q (w 0xddc043836706c2 0x3aa11cc67303c6 0x120a075c729082a 0x8e21b3c40f0a0e) (w 0xe452a423984a6 0x3c466a40398076 0x2bbc63f899486ef 0x1dd63948c068eaf)) (q (w 0x25c2239c5c308e5 0x1ca4237477b878a 0x1e56395885e88df 0x2702091c123136d) (w 0x19d406547978ae2 0x1e6e2b68a328197 0x14d21afc65906bd 0xffc14245358e2a)))) (q (q (q (w 0x4fe60b813e850b 0x16a32cc7290fb1 0x2ac442b405b80d2 0x215c07c88dc8f4f) (w 0x191c1b983128f63 0x1a84041873e8f6b 0x1e4618a87908107 0x36c20c5c4110315)) (q (w 0x191c44e47b987e6 0x1fe644c8cae8fb3 0xa6a408c9f303c1 0x241ca485f85d2) (w 0xfd417d8804913b 0x191c1b142fb87e6 0x2c04748d586da 0x5744054007800e))) (q (q (w 0x19ac4dc490b82a6 0x3192488c7350c32 0x4ec2ab410f821e 0x12d625a812e922b) (w 0x12d24b8c5d513ca 0x25c225ac71d0666 0x2bda4b8c3650666 0x1bec067835b16a2)) (q (w 0x16409d89150dfe 0x25446140cf80d2 0x15cc2b686a4934f 0x26e62e28c0e936f) (w 0x2ffa4e0c23d12f9 0xa7a4f2c52b0b6e 0xf4a4f9c9470852 0x1a5438049f58bbe))))) (q (q (q (q (w 0x1c3402b83eb08f6 0x6c675470182ea 0x189434a83eb002e 0x21da34ac6150c52) (w 0x33ac0e980e10ff6 0x11ec20280571066 0x25ac380869507f2 0xa7c00e89390ae2)) (q (w 0x155c292878513ea 0x257469e88c30276 0x1a562738370880b 0x19ec23c840f1022) (w 0x34f4461840512de 0x24e42b889f50bbe 0x34f44614405803a 0x27941e984790cf2))) (q (q (w 0x15c44f98405082a 0x10164a3801d1272 0x5d4380c1d91065 0x27223fdc057010a) (w 0x21dc1d188dd0b5e 0x245c3b7870d03aa 0x25721dec3bd0f76 0x180c2cc848d03fe)) (q (w 0x38403683eb09ea 0x24ac0b881750e1a 0x1474292842f039e 0x1e142ab855b077a) (w 0x7449c891712d6 0x90612084370276 0x12dc5a885ff0d35 0x257430a862715e6)))) (q (q (q (w 0x15c3fa82890446 0x38c0ba870d16b6 0xe8c43b81d5143e 0xcac50888dd06f2) (w 0x8d41208383052e 0x4ec00e891712d6 0x32d467f88c3086e 0x33f435242418276)) (q (w 0x21c0bd86f91616 0x17944a34297936e 0x17cc1b8432b803a 0xc641bf83e48707) (w 0x10de6888952877b 0x123608c810b0fe1 0xc6459384a51665 0x13d62088508894b))) (q (q (w 0x1db20dec1bd1065 0x34ea284c0e1022a 0x64c19885af80fa 0x32fc18e45ff9536) (w 0xf241f282bd14f2 0x2c414b8c86857b 0xa5e00e893906fa 0x2c418ec9b71891)) (q (w 0x7449c837d052e 0x2594361896e8163 0xbd458b897f0ece 0x1d402183611256) (w 0x31a40464297808e 0xf8c1ee82970fe2 0x24e448488f114fe 0xc744a9801d0e4e))))))) (q (q (q (w 0x6440f381f50326 0x1a6e6838602852f 0x26643f8859900ea 0xa5c38f833108d2) (w 0x6440c981c503ea 0x254c00e87271272 0xfe427b4297863a 0x1c7c30185990952)) (q (w 0xbd2254c01d1272 0x19a412d8665009a 0x25943b3896f086a 0x29fc1f183dd10da) (w 0x154c3f884a917d2 0x341c0c481c50e4e 0x230c0fa883300ce 0x24e414b85751256))) (q (q (w 0x10d618e8953003a 0xedc13a813f05f1 0x67447a8b17196a 0x22544b58205044e) (w 0x34220cec01300ce 0x29fc1a783dd0d86 0x1c9c3b3896f033a 0x24ac46181f51066)) (w 0x24e405882970aea 0xc744a981e7003a 0x33b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(3,900812294652584073),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(12,11953868503918762827785),(14,712789),(16,7674764365205096071313),(21,108313439338637),(23,574473094970082794893888102536),(28,391843405627465735),(30,463924641380319239),(45,255045269985431162929767718921),(53,5111761501465224958596606862622853),(54,178283314408939000453610389508),(65,4888627757516640124024896825491624),(73,40546241087151246336802813209816236200),(74,2072663),(75,981897982156013608),(79,71334740861516989435453573),(82,15101165701),(83,137455128600766),(84,6641530511650326749316),(86,950370032562618505),(88,76169005118268780462440535),(89,88258853303950413241057284),(90,1085466471947468841),(91,11677958196),(92,132506655170726),(93,495452588557656105),(94,100617260679321),(95,76167972019532010070442038),(96,6752197438351371477062),(101,1085493418036633776),(102,8412530502476195242009),(103,2048738796925900733713442519818249),(104,8892393620597372477639),(105,140212619958855378489810073670331843026948),(106,30226540074103802387734553),(108,896314743211597958),(111,7859114700806403817619),(115,47833453879327),(116,16980385975),(117,8892371100950303678637),(123,6641575525653079162932),(125,3800421122591875735577),(126,626467786025566774630070681732),(129,139103321792665),(130,127008962437301),(131,828762948294221974),(132,16980558065),(134,8855396506223854534768),(135,9003002018649833971859),(137,596756922297743321976731410582),(145,8560320691626237665413),(147,1085494519158989007),(149,1564844),(151,12483674284),(152,91811972677640),(159,1787976885721096196),(160,14647106643980540108804),(162,184664628830322705),(165,8302007725051375820960),(167,9297875169613139968124),(170,574473699433001609407595872390),(182,64987179224159200287596694),(195,711652309847171095),(197,9003096602489420095689),(204,12819202207),(205,1130522268155822230),(206,343043011047095810647949986182591968936023),(211,8301989644124694175767),(212,30528476340586927521865734),(213,686637330334322542662908309107018839496975454478841200644),(215,8892375591354986004653),(219,8301958157414907936913),(221,4990076932854822215708040197513224),(222,623965305704567212475718901785),(223,132503500480669),(224,16980517041),(229,130299040931876),(232,76171219038349435975631020),(235,623995533130310267332200071364),(237,1482926),(238,604187585475324561788092661965),(239,1425565),(240,76171219038349435975893196),(241,8560329682331811217561),(242,828762947488817297),(248,8892362086054467592393),(254,340323245631276408314010312469946798882996),(255,8449599694789079015572),(256,1085491219550249117),(257,12282404887),(263,64078898002561989708537909),(266,88255311515560969450618884),(267,1008927826928844958),(268,132503433552032),(274,8449626716386238996613),(276,117661972627496),(277,8707908163811694452869),(280,7969952807728763314326),(284,8523301086195570909334),(287,463926292795170823),(288,5111474260383382636413290044227609),(289,123157382832180),(290,10846928735012546469894),(291,10847144917140509089798),(292,10847144912193109417990),(302,1040455772629557383),(307,1085491217603928223),(310,2072750),(311,131402243891334),(315,711654512695975969),(317,8523413684433733386406),(322,454914145604149284),(330,609139345669368582627912630404),(331,41875063323315883306434140120844042327),(332,855785096418164881),(333,1085495069048963248),(334,828762948696899734),(335,47833453879321),(336,69521167687169556727668870),(338,12282405030),(339,382835107062530056),(341,1013430876733309081),(342,12483698833),(344,117661972725812),(345,1013429225250824244),(346,15101165703),(347,135256105402545),(348,4949472509843348838667799039115412),(350,74357793172218022854918288),(359,7822104082230603726903),(360,382836208453361669),(361,71637415024765417651994760),(364,8892371100950370828488),(367,16174760113),(368,132503500660896),(370,1564849),(372,16175128753),(376,8560329705974398378119),(380,14610298719827592028177),(381,65289927048272686871511094),(382,9335083949871347564708),(383,1085491217603944605),(385,626452974470374393976740618265),(386,100617059295385),(393,8523251547150365376681),(398,76170628499301261447954556),(403,138554572701748),(405,138553565610069),(411,4989943235330579381096770515427401),(413,1013429776953188487),(419,1085498367919530129),(420,138551887798344),(422,76171219011327288455594156),(425,8560329682882506621097),(426,981902380739707084),(431,1049465719052722343),(432,855785096552431766),(435,72846340893926240267346056),(436,12282405014),(439,8264843990133075779605),(440,1135026966690889852),(443,238706724847099912),(449,1135020369486536828),(451,97317852356646),(452,13691510880),(453,1035928531757236384),(454,88520954478620),(455,8707894651364148945029),(458,131951194325124),(460,11342684313),(462,12819292341),(463,123708749807668),(470,6715339975152680247319),(471,29139474292761),(472,1842008532686258180),(477,4888630234908171157745157717655721),(478,1085471975143637145),(479,70126220762173494038675592),(480,6644490262),(488,1823994134176776196),(489,9298172442926567202940),(490,127005942538415),(492,238708374383042568),(493,1139543212245655753),(499,80273342496835),(500,8892362082205639770281),(501,262474421489161483201370275844),(502,604183655912936430039030857749),(503,138548666441752),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(509,131956496498800),(512,16980304079),(513,454917443333464069),(514,623989789773296736689658978329),(515,138549069094942),(516,11953868503918762827780),(517,981897982155915292),(518,97926681115946059326627910),(529,131955758366832),(530,55011880568459482781442073),(531,586853704731496090487578239174),(534,139103321882676),(537,8302007727800557576352),(538,2810144372914103574652684248327164422591053911),(539,138554573062268),(540,3726625148993387438105),(541,12148154537),(542,138553498411104),(550,604180935829842289425464361095),(552,16980517079),(553,963883583378350214),(554,1035941177416278150),(555,1035945575865442438),(557,16980517047),(558,69218862422775455957721223),(559,9335137994714801275044),(561,463918595274367001),(562,262473817100029646079260827668),(564,73752444949314401802985605),(565,66498779337646440900370566),(566,8707894637619850805385),(567,8449599694789079015577),(568,60480052453449),(569,1139532216055480416),(579,1031434827734524040),(580,123707340431517),(581,55617081744409742328144007),(582,9297974248804807917692),(583,9224480026823626629158),(584,1564853),(585,8892375605650314944687),(586,12148088992),(587,8449568167941815607444),(589,112709740839044),(591,98531217785703672605704233),(592,113809252466820),(594,132506655170729),(595,120406322233476),(597,65289669028073076425818245),(600,981897982156111924),(601,247725469846462489),(602,73753367358560839656652969),(604,54407270129734473669050376),(612,130302598054029),(616,1013430876733300889),(617,56630687965263),(618,56631426162767),(619,981902380337037398),(621,5940540695259726127125),(628,3800421132487614603289),(629,810736453881405492),(633,15053101672080754704428),(634,70126147069782688925884552),(636,80273342496881),(637,2271892347914856037619194541916176),(644,623976489338544011595146240082),(653,950363987329343654),(655,68010047270111171421732997),(656,8302030245798761365556),(657,37480832969660160073408558),(659,5838675987),(665,138554573168861),(666,1130530513351966886),(668,1085493417432424617),(669,810733705035423879),(671,8449599695888791535749),(676,990910679573102740),(680,123615875086324775648419849),(684,1012666085185398941849200246788),(700,8892402629997059506345),(701,68009493773203469805756551),(706,1135030266232430748),(707,139104194322604),(708,238713322386694149),(710,5111721882547674288205326105936020),(717,135252212621481),(718,1071983720276877513),(720,131398552445001),(721,1112516666678870180),(724,1085494518957662409),(727,9298064320797154025596),(729,101167352160422),(730,3800484196624749502471),(741,53199193144132843315757192),(745,1139548160047816861),(746,1022421581367271574),(747,65289853477490068022427795),(767,343045171935101651590068964035187027640444),(775,4706088545150464936051577227116678),(779,8449568166842304110745),(781,15436906723),(783,12012920852),(784,139100503220384),(785,8523251546600273862791),(792,2271884921785777626877429379833922),(797,138554573062240),(798,1062977070777794724),(801,574473698252265855907775185030),(803,12819292332),(804,139103254085660),(805,15089733919008555704326),(809,8301971684156104622216),(810,2072807),(811,1049465719119863968),(812,4706086071084070274140598082797721),(813,16913400032),(814,131404995559591),(817,138554572980310),(818,1071984270166769830),(830,40047638604435223440074797306361577640),(831,7896017197252722999317),(833,486445391383535689),(834,8855342471824217809008),(835,1139543212715278543),(836,623994323909329222978881552548),(837,72846304058985437423017992),(838,391830761847857172),(839,56631426015279),(840,8892393616748611764393),(842,1135038512368287868),(843,563005485335814217),(845,76169705981937644399722528),(846,9999654962),(850,138552828133500),(851,3726683684792017559557),(854,101166882324640),(855,1080994217999245484),(856,71335183677961896652873934),(857,1135037413527748780),(859,1135030815719759996),(860,8043730788922128744582),(861,1648379043718479918),(862,6789226075719297343511),(868,117661167575174),(869,1044962122311327951),(871,9076870045442300493974),(873,1080995317645164718),(875,8375677594009993519254),(877,328780366661976081),(879,391842306719981593),(890,8302030245798761267240),(892,9297920205609078169724),(896,9297807599672186118169),(902,17593863946245),(915,134702322122836),(925,139099563622553),(926,8892362091551220162729),(927,1085493418036633764),(928,76171219011325635698483372),(929,139627533044989972),(931,47832917008415),(936,391830211957825556),(937,1085495068847374493),(938,9297983259302731743356),(939,13503521121745284743238),(942,74357719596934553157288087),(949,1751936540138848260),(951,1769950938648330244),(952,1787965337157812228),(953,414377898519330836),(954,75566940564456010818404530),(955,69823915520293541906776200),(956,7748447747163028619411),(957,100617059377302),(958,64987179210648400935698580),(959,2535563671855448907461402672087084),(960,100616656699542),(961,8892344072205713907872),(962,5838921747),(963,65289853509026811628535944),(964,8449622214436684669076),(966,8560226109437797523465),(968,1085495068914745517),(969,123707407540381),(970,8707894651364685815941),(971,9003024534998502449353),(973,8302012198407855849541),(974,17614360195764928077432756408097587204),(976,3252519),(977,604185167070210948325499510932),(978,315820256148460409418912161107197832716433),(979,138554572472344),(980,8375646055617254277252),(981,1783483730447679532),(982,1819512527466643500),(983,33854018603818425759678508),(984,9297969744653746610197),(985,486445391383273513),(986,1040432131183313065),(987,9335043411426850447508),(988,8892371100945806835844),(990,436871705521209361),(991,80273342496875),(992,30830486416546749686530052),(993,50033617788953),(994,3252549),(996,15052921508301967499268),(997,824256599887757462),(999,436871705521192977),(1000,3800421132488487018521),(1001,14610298737421724516418),(1002,3187055),(1003,8265001619418568646711),(1004,9076640358562769764518),(1005,1491011),(1006,13429788193594314162225),(1007,1013402285939949598),(1008,8560320698774204096645),(1009,9003002018100078477460),(1010,360328107062009881),(1011,609136625549358428175966994583),(1012,1026900988382969956),(1013,900800198816596040),(1014,954843394345042004),(1016,1134987379439861884),(1017,8560262142083443753095),(1020,596757224676790201967589916696),(1021,623982534557883851904196485142),(1023,963850593599782998),(1024,463901001544704022),(1026,819735405523927094),(1027,1035908187637710950),(1028,684627416702812184),(1029,1008886589873487968),(1030,810728206269186100),(1033,8560127020898335375496),(1034,900803498021822473),(1037,9076883578784056991945),(1041,657604719426961424),(1042,8265136758201097920665),(1047,1182079702824601934320332160512943456423944196),(1050,69520614136166426740162585),(1051,130618134565625864),(1052,132503433453728),(1056,1085487370991116421),(1057,1040432130780504211),(1064,454903699236659205),(1065,56630687506439),(1068,328778717394550801),(1069,391830211957825544),(1071,132506722296016),(1072,1139529467276435661),(1073,4665489063924366747346849066451097),(1078,463918595744276488),(1080,990910679572848773),(1081,810742502202318997),(1084,139104396042430),(1088,711649014467035166),(1093,1013423179547607080),(1095,72846340934460285912662212),(1096,132506722295991),(1099,9002961468658854166676),(1100,1085495067438293168),(1101,41875631369449486008200264007363903684),(1102,8855419053362740609158),(1103,8892344074403931488409),(1104,65965089389670053909351535265074847765),(1105,3726625148993387438100),(1106,38551668815298424077125357069942259849),(1107,9261364524271848161428),(1110,981897982156275784),(1111,486444288650321940),(1116,1067409743314067497),(1118,463918594066292767),(1119,138553565610014),(1124,436866207963070484),(1130,9076622342514657296550),(1132,8301971678658546483336),(1135,8781695141207319584934),(1136,486444289657053225),(1144,8449568153646822473861),(1147,138554573168844),(1148,55529901039657),(1150,50583239565332),(1152,262463237560086321248075939846),(1154,8892362091552025682056),(1155,2150098842696874520912291057254404),(1156,604183654732200676539210301577),(1157,8265109703064537825376),(1158,2150190454793806905467598824349700),(1159,433311053604868139712348897324),(1160,1040457422434017446),(1162,47834259185689),(1164,8892402627798036652237),(1171,2150190453584401429969158661242884),(1178,123706332741662),(1185,391835709717291015),(1191,2150190453584401447985206572384260),(1194,609138438975003871658447847592),(1195,382835107532316680),(1196,1044962122512392367),(1200,29140413947945),(1204,727939572700690847966047551493),(1206,137454927143102),(1208,4990076950083712286217437892124822),(1209,139102582915124),(1210,139102583685172),(1211,959377233696596121),(1212,46733204037657),(1213,46732935602201),(1214,463909248217432086),(1215,56630687899670),(1216,391843406298685460),(1217,5838888982),(1218,34088551882774),(1219,391847256133115935),(1220,139104060408021),(1221,7969952822025367494789),(1222,29140413816857),(1223,47833453682713),(1224,2029380556482567970841),(1225,1134995625105686558),(1226,60480052568134),(1227,74356280566225577106915463),(1228,8117540287063797440665),(1229,1040449724912705683),(1230,463901001746030614),(1231,7933059319581075726472),(1232,8006643616846426308648),(1233,83571205636120),(1234,1103486374659940518),(1235,92367298945064),(1236,977365238222078024),(1237,3210062261837581459476),(1238,132506655170695),(1239,91816133845065),(1240,1130507972356915350),(1241,73753182891143743537709225),(1242,972894631259168916),(1243,1135030815719366780),(1244,8302007727800288780421),(1245,238718270792957957),(1246,8523368657784919367830),(1247,124809201172684),(1248,463909248217456662),(1249,9335047913926496157736),(1250,8117540287063462060180),(1251,132503433535665),(1252,30240126828564),(1253,16980238519),(1254,8855126288044705611828),(1255,2150150844642001512495154605703212),(1256,1085471976150376608),(1257,968384434159108228),(1258,101166882218137),(1259,990910129817165977),(1260,855785096552530070),(1261,828762948562559121),(1262,7895918115861831000198),(1263,4706086069875033720009534223843460),(1264,8560262140434176327816),(1265,70126147164368727669645445),(1266,1031448024424554697),(1267,139102986608813),(1268,810736453881167924),(1269,963858841211764822),(1270,65289927187904617560219783),(1271,8117540287063797563573),(1272,69823878703367138647023751),(1275,9076653868810755031091),(1276,1013430876934627488),(1277,972877035851686024),(1278,8892235968219517862024),(1279,7969952819276588228756),(1280,279253417023758361),(1281,8560320698775009566884),(1283,8117553797861740028052),(1284,5829855722268025618455),(1285,2810226050486519311394213848618445100086001829),(1286,8302025742198798286993),(1287,1085491220020134033),(1288,3691421732),(1289,34088551882790),(1290,75566866777478066511241399),(1291,454892702644117542),(1292,1040457422299799716),(1293,436895898602479645),(1294,73752444949314405024342149),(1295,3579060193705750372372),(1296,16845750444),(1297,391830761847857160),(1298,12282404999),(1300,810733700538114069),(1301,74357461319989076585472166),(1302,184665178586136593),(1303,328801260268757017),(1306,1031444175731146949),(1307,604181237950540141056274514052),(1309,17614035657403322253988199937570127876),(1310,382835108740366361),(1311,67707852749234655196283013),(1312,3800308532600386084889),(1313,123157382930484),(1314,15052993570294320373764),(1315,10134151238),(1316,5111771402567281864138860839272596),(1317,3579060203602160377881),(1318,139104731644094),(1319,819741999438700567),(1320,30240126844950),(1321,9076626847213527859350),(1324,3800358072196287201305),(1325,3726571094801937383449),(1326,9076653869361651695667),(1327,8449599696438547423365),(1328,9003002017000365522965),(1329,995412629462950021),(1331,9003024536098215329940),(1332,76473782561672415852331212),(1333,1085498367650930864),(1334,328789163828887577),(1335,495452589698629654),(1336,73752592523266994969583764),(1337,123159665287326),(1338,963857191877664901),(1339,328785314934104084),(1341,8265100695865148883040),(1342,972895730301067411),(1343,12148129916),(1344,7822131103828367581207),(1345,8892402629995449065648),(1346,391843407506776071),(1347,56630687899686),(1349,604180027954741832651149353093),(1350,69521019982603231002017926),(1351,9335137992516583030937),(1352,972894630655205523),(1353,108312969576589),(1354,8302025743848334500000),(1355,1013430876934242385),(1356,563017030409355309),(1358,4990042272347147856988088550359193),(1359,73752555643291296035217556),(1360,68725181423645),(1361,7969822190145161576581),(1363,3579051196402905620505),(1364,8892344074404737130656),(1365,8523251547150365376687),(1366,463918595274367017),(1367,101167352135846),(1369,8855401035659521876039),(1370,463918595878494230),(1371,1013414382112473241),(1372,7969952822025031950489),(1373,1071983718196297894),(1375,887253111956381721),(1376,1022418282630906004),(1377,968391031027835033),(1378,611611296037914189755713912985),(1379,8892402626148500578480),(1380,8892344073304956895284),(1381,76473450452711899523522708),(1382,454892702778236933),(1383,16443621559),(1385,8855256897381701705751),(1386,495452589698654246),(1388,619042864433913429815664640134),(1389,8449437547608159715461),(1390,137455463809135),(1391,9076874545743393079471),(1392,1139531116745236676),(1393,60480052568102),(1394,8523251547150365401238),(1395,9002839869819446468756),(1396,436865108451442708),(1397,76473634969704878044594343),(1398,101166882201753),(1399,56631627399206),(1400,463926292795432998),(1401,56631627382820),(1402,7859218307238809895077),(1404,9298239956233342033961),(1405,131956428742752),(1406,436878302859436054),(1407,8855256897381701705798),(1408,76171219011327288455594141),(1411,562996688168853533),(1412,138550546129052),(1414,135255903682739),(1417,121502545084448),(1418,69519064501586092565635097),(1419,9297978755151536250903),(1420,138552894980148),(1421,9298185943824139460677),(1422,7896021713497137275014),(1423,125355601207437),(1425,62871706577752443885592712),(1426,8486403092793753395252),(1427,1085497268071956649),(1429,574469467639090998014450401412),(1430,7859141737249454235781),(1431,66498890031610683836121220),(1432,42041906573286160863414969609586647250),(1437,7047444454062500708488),(1439,328785314934104086),(1441,495452590638030889),(1442,463926292258414633),(1444,9261364504478491115668),(1446,247715573772001300),(1447,247715573772001288),(1448,25390246441303524251942918),(1450,463924642386993193),(1451,65289669037080275546341511),(1453,14942159953224739758086),(1454,3726625152843020312601),(1457,436892599463755784),(1459,279253416822431769),(1460,132506654974153),(1462,1135030266232406172),(1463,72845344589573134576918664),(1464,108312969494662),(1465,436889300592959505),(1467,604183655912936430039030988932),(1469,454917444138770437),(1470,454889953395154949),(1471,968378385771700374),(1472,56629546868774),(1473,9298127387684947132540),(1476,328785315336847385),(1477,68726255427661),(1478,56631627227183),(1480,59380540940324),(1482,12147720220),(1484,138552894521374),(1486,1080983771162443888),(1487,59380540940356),(1489,76170185763930494244798588),(1490,959376134184804486),(1491,81915763957782),(1493,609136625549358428175966994566),(1494,1013427577728630870),(1495,8560262142083443769477),(1497,1126035162947633327),(1498,139104395894989),(1499,7895918079571503816727),(1500,1067478469435760772),(1502,144296838723706290810476723457673614475268),(1505,454914145603756037),(1506,13423403159),(1508,126458200121478),(1509,65289410679069454651039877),(1511,139104396026076),(1514,55528894308372),(1518,980480550969046753614878007362),(1520,126457260597382),(1523,7969822190145161560199),(1524,604183654732200676539210301572),(1526,9076770979996407218326),(1527,9335160518762198188206),(1529,9076870045442367742118),(1530,55529028624425),(1532,2150158273491163044395282002550788),(1533,53198824209243672341971077),(1534,138549740314664),(1536,8892393620598513279152),(1537,454914145604149268),(1538,247720521574326289),(1540,9003002018649834406021),(1541,238708374383042582),(1542,8302025742199402438809),(1545,1044962122311262409),(1546,8781695141208057897161),(1548,67),(1550,139104731644087),(1552,463926291520200745),(1554,4899495944),(1555,70126147096801536703266948),(1556,30240126771225),(1558,7969822189595405762708),(1561,8449581680390569533588),(1562,4990047236500344320192460119933062),(1563,184665178586120209),(1564,1013430876934635673),(1565,119857371906203),(1567,3691421716),(1569,72846340934460285912645768),(1571,9076770979996205965462),(1573,9002984002601856114836),(1575,9076770979996205637767),(1578,1139528917520589001),(1579,72846340893922941463986312),(1582,98966717595700),(1583,1085497268139327657),(1584,8449599694788474871961),(1585,968373436022988947),(1588,1031441426146336915),(1589,1076483467988934752),(1590,1022438075987951764),(1591,1049465172316979241),(1592,65289632116568881095712903),(1593,5111771402567392544603303096582292),(1595,46732935602205),(1597,65289410679057909309161607),(1598,65289410679070554162667655),(1602,139104060448981),(1603,8301994201055266766984),(1608,72846340952479632224264361),(1611,69822882502617717389164677),(1612,47832447107094),(1614,463893304023654407),(1616,591805464962424588981524570308),(1618,1085495069048881318),(1621,1040457421293019305),(1623,981897982155882520),(1624,959366236768223379),(1626,47832917008406),(1627,47832917008409),(1628,76473413523137769741950997),(1629,238707824627228694),(1630,252559716987521837668862312452),(1636,1031442526463664276),(1638,16980492471),(1643,81917307691044),(1644,8523364151435908554902),(1646,47833453633555),(1647,463918595274121235),(1653,391843405828882440),(1654,855784546461073558),(1655,207996898847158476719700115462),(1662,65289927187903518518485139),(1663,47832447107097),(1664,8412679160296561352741),(1666,72240106916522971331068040),(1667,9298059812248247607377),(1670,1008926177124515936),(1671,139625333820366856),(1672,16913399905),(1674,9298244481827028074620),(1678,495452587550883862),(1679,860271097550381080),(1681,454892702778335252),(1684,7822122094977765023765),(1685,968389931113570457),(1686,7969898762884168753285),(1690,66498890031625530464845957),(1691,8117526774614708363397),(1692,391847256133115929),(1694,463918594066292761),(1695,46733808017433),(1699,9076870068535266394247),(1701,609136019573626447386241253544),(1702,8301994201055266668677),(1703,463901001410486280),(1704,463904850171043881),(1705,7969822190145161552008),(1707,8301994210403196018821),(1708,360328106927792153),(1709,137454927274174),(1711,589329282504707861550000816215),(1717,2150190453584401461496005454520324),(1719,3800484189480675614761),(1724,7932955736791659626649),(1725,328789163828871193),(1727,55528894382121),(1728,1035941177416278159),(1734,8321925148),(1737,1135006621967024182),(1738,100616455266454),(1745,29140078370836),(1752,132506655170758),(1757,100617260572822),(1761,7969817686545534206100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18dc3b386f312dd 0x164428c8a070c6a 0x68c1f184a3093a 0x1de41a78be90726) (w 0x67421a852d0662 0x341c033886d12ca 0x1c9c0fa81e71066 0x24ac18e89531186)) (q (w 0x7449c82970aea 0x34544b7419d8162 0x254c0ce82278ece 0x31cc4cc419d863a) (w 0xa5e00e89390e4e 0x14418ec66f08ad 0x12fc23d84831a22 0x2bd42c685490932))) (q (q (w 0xe8414b871f069e 0x6740bf817b0aa6 0x7449c87270162 0x266214bc1f712a6) (w 0x341c2ab851d1626 0x5fc0fa8953052e 0x7449c81c503ee 0x31214bc19d0252)) (q (w 0x16dc51a8503015e 0x2bc1138952815f 0x2cbc54883090056 0x242454587f1011a) (w 0x1c9c2a981b9163a 0x29fc5f380b1033a 0x65c00e89390742 0x1c7c545402b852e)))) (q (q (q (w 0x22540a780af88d2 0x1c9c49c81970056 0xae14b819d003a 0x26dc4a98297044d) (w 0x2f9c3f8402b8056 0xac2ba85d71796 0x2c400e8939052e 0xde01b80388057)) (q (w 0xcc401cc72f0ee9 0x2e9450387f10b1e 0x14ac20a86190fc2 0x14ac0168c32829f) (w 0x13fc22483710fe2 0x31a42d7848308fe 0x62c20a8a190aea 0x17cc44a42978e52))) (q (q (w 0x1d3429587748613 0x206c09783710666 0x3ac30c87370926 0x7fa21ac7290316) (w 0x2bf401688770b7e 0x254c0a788dd045e 0xdc409d89e50a56 0x10d40c5885711ea)) (q (w 0x1ca450c80eb052e 0x11244a3801d1272 0x3ae6d884450882 0x53e0ff846b10e5) (w 0x132c0a7851d0aa9 0x105431c81d7058a 0x7449c87291432 0x10a42228449128e))))) (q (q (q (q (w 0x282a0a7c0eb0c32 0x75e30c8a19082a 0x282c20886cb06e1 0x744a3852f0c32) (w 0x53c38481d71272 0x104434a429781d6 0x251c29782970c7e 0x197c0eb8939003a)) (q (w 0x3ac30c87110e12 0x1adc21b4297829e 0x744a38a7d086b 0x11ae21a89bc8883) (w 0x15ac2ee83d3175d 0x11043f88d1112a6 0x1cd40a780eb1756 0x280c49c801d128e))) (q (q (w 0x12cc5cc43d38c32 0x23d466c832110ae 0x8d41e982f1009e 0x24e400e89471222) (w 0xa5c46e86191406 0x74235894685e3 0x75e39481d687a7 0x2dc4012843508fd)) (q (w 0x13c3f384411706 0xf4c4a389110e6a 0xbc40eb8939003a 0x53c0758619052e) (w 0x17bc27a837083af 0x4cc0a288331826 0xb4c31c42978c32 0x17c434a42d38822)))) (q (q (q (w 0x16744618297112a 0xdc214bc911008e 0xbc666c84e70b26 0xb4c178829710ad) (w 0x1cd43f38bab008e 0x744a3859d1222 0x23d4395814f0c32 0x10da14bc1d7020a)) (q (w 0x24e420a889b0ae2 0x53c0eb872b052e 0x1fc20a7c61901d6 0x30320ebc15d02a6) (w 0x2fa214bc52b0b6e 0x251c20e837b0162 0x26d43c489d70a92 0x15cc396811d0b82))) (q (q (w 0x2c42f483708163 0xaa058c953052e 0x2bc0eb89470746 0x1cb408e8191032e) (w 0x14a463940af86f6 0x6740c8c94713ae 0x2c42fe872d03da 0x6761bd811d015e)) (q (w 0x4744fd802b0321 0x5f405885fd0e5a 0x2be057819d02f6 0x4742348025112d) (w 0x7b4113417d8e5a 0x251c058811d0056 0xae1bd80af0ad2 0x25bc3b381f712a5)))))) (q (q (q (q (q (w 0x21c111802f0cf6 0x42c3f8844702da 0x251c0eb837d0ade 0x4640158939003a) (w 0xa4c3738c14805f 0x2be33d8643175e 0x19ec05784450c85 0x8844a98ac11a22)) (q (w 0x57c0ae81d70656 0x251c2b7837d0efa 0x21c0158939003a 0x2c62f28952815f) (w 0x24e400e89471a22 0xc6414941918056 0x21c1be81910cf6 0x2d22017c0af005e))) (q (q (w 0x25b44a340af8e0a 0x6460158939003a 0x6760c883dd0929 0x341214bc709112d) (w 0x1be40cb8a7f07c6 0x6761be80af033a 0x6c4169c5970345 0x54c3bc8cfd0726)) (q (w 0x744a385f7033a 0xdf414b802b1272 0x6761be822682a7 0x29fc1ee86c70321) (w 0x15b44a9819d1a22 0x744a380af02a6 0x54e015893906fa 0x79c0f685ef1875)))) (q (q (q (w 0x1fc429881d70ef2 0x744a381530442 0xdf4113802b1272 0x24e400e89470162) (w 0xa144ae40b18056 0x29fa0a9c2050446 0x21dc2d381530916 0x254c68881ed0632)) (q (w 0x1cc0c9818d0ada 0x744a380b102ba 0x24ac1be802b1272 0x2c6c2a040b1805e) (w 0xc640a982930cee 0x3841be85a71a22 0x42c37c811510ee 0x24e4017892b0162))) (q (q (w 0xcac49c402f8056 0xbe01789530056 0x2c60ae856f18f5 0x17944a9837b044d) (w 0xac49c801d128e 0x259411e8aee8217 0x32c17b8d4e822b 0x341c5b485ff12ca)) (q (w 0x17d430183711a22 0x7140c980570bde 0x21dc2d381f506f6 0x364c00e894703da) (w 0x7dc4a9802f1186 0x54e01589390216 0x14742b184470d35 0x7d40e2848d0a12))))) (q (q (q (q (w 0x1cc40f688770b4e 0x7dc4a9801d128e 0x63601589390216 0x34446838b690229) (w 0x257430183710852 0x1cac2f785f50ac6 0x364c0c681530e12 0x7d401781c51186)) (q (w 0x254c0f688770b4e 0x251c398810b03ee 0x4560158939003a 0xdc427684ab1a0d) (w 0x15842f785f50c06 0x251c08a81d702f6 0x169c0fa81c5003a 0xac49c81ed10ee))) (q (q (w 0x45608581f712a6 0x251c08a856f0d35 0x169c0fa81c5003a 0xac49c81ed10ee) (w 0xae08581f712a6 0x8d411e80b912c9 0x11640b7857c8217 0xe8c46741158a6e)) (q (w 0x54e079886901f2 0x6364a3843912e5 0x21a40f98a9716b9 0xffc2a085990b62) (w 0x1874066893b031a 0x54c08a8439119e 0x54e12983be822b 0x6360b8855102ed)))) (q (q (q (w 0x64616584cd0d65 0x23743b3810911b5 0xe7a0cec7310eca 0x10b446e41b18f06) (w 0x1f1c00c42278486 0x250c5a88cef031a 0x89e3b182268487 0x3172165c42b16c5)) (q (w 0x4d43e9887d09de 0x235c2aa855b0a4a 0xff40348467118e 0x4e42ad42f1945e) (w 0x337442882f10ee2 0x10742a44139918e 0xcae56f8d4a85e3 0x1c6c61380251405))) (q (q (w 0x87610e8c9686fb 0x12d21cfc1eb1551 0x87c0f143bf8e16 0x94c3c041e38cda) (w 0x22c013822a87a7 0x1ddc18782bf08da 0xd4c10f81e30516 0x94c655866d00a2)) (q (w 0x1d8c1d488dc8117 0xc34145867111b6 0x9ea0f1c2c104a6 0xc4c38e8333178a) (w 0xf4c12981e30c8e 0x203419a8aae83c7 0x19cc4f88353043a 0x94c1e9808b03c6))))))) (q (q (q (q (q (q (w 0x13ac32b408b86e6 0x78e4ba88dd06ea 0x12e210ec1df10b9 0x23442bf8a4901c2) (w 0x69442d887d0bda 0x10a43338259043a 0x78c41e80690272 0x1c5438b87491196)) (q (w 0x224456787610cde 0x89c15888db0d7e 0x233c04588a90e6e 0x19a4448408b92ea) (w 0x78e4ba83268273 0x22e04588d30272 0x8760978a211429 0x2c62115c5e51485))) (q (q (w 0x89c46d427b90f2 0x233a045c08b04f6 0x22a113c01d0bca 0x2c944c7408b8792) (w 0x17942f688cf10fa 0x1e4c0f282bc84f7 0x12c42908a9483cb 0x6c215ec5710bd2)) (q (w 0x22a405a88cd0c0a 0x23743b188db1072 0xac205ac60701d2 0x8ae07488dd0456) (w 0x2c94207867b1941 0x288215fc8cf0ab6 0xafc37787610d52 0x4d42f486090962)))) (q (q (q (w 0x2c2411585e5119e 0xf24399808b0632 0x1d8c46d85df1592 0x20f40f980e911ba) (w 0x8ae0f5887d03ee 0x18c2f28a23119d 0x21f440f822b1152 0x7dc0f581f9107a)) (q (w 0xaf413d422b838a 0xacc2f2883d0562 0x2b2405a822b0c22 0x23743b188db0bbe) (w 0x25d2045c08b01d2 0x23443b288dd033a 0xae2045c08b016b 0x19c414d419d81c2))) (q (q (w 0x15cc0d8422b8632 0x89c46641b1816a 0x6c605a81b1044f 0x23142f28cb7119d) (w 0x2d213dc0b50116 0x11c13142b18bca 0x19dc10f828b0526 0x20d4462421f8622)) (q (w 0x17a429042b38116 0x17a405a42b9816a 0x91c06780f6857b 0x1494256879f07d6) (w 0x155c258876f046a 0x9ec3c28c990ab6 0x5d438680370bbe 0x2d446388d702e2))))) (q (q (q (q (w 0x233c09d82bd0a6e 0x22c46286d50562 0x1aa41c086ac806f 0x2b2425886ef0456) (w 0xacc17485df0d7e 0x2d401b81c51552 0x233c15c82bd02de 0x2d4113808b0562)) (q (w 0x20f44f481b0806f 0xde05a85fd006e 0x343a045c4bd0a91 0xdc0f140b580ca) (w 0x13946c040378562 0x31c26180a281ef 0xe8417282ef1676 0x218433140a383b6))) (q (q (w 0x184426884d70a16 0x78e2f484d68363 0xb820d8c1b10b82 0x1b94650422786f6) (w 0x1ccc1ba83e5056e 0x17a41aa42478792 0x13045d6427b8bbe 0x32142b8861113f2)) (q (w 0x17a45d642b18b86 0xae64bd80368567 0x30fc01b42bd9092 0x239c1d583a50cfe) (w 0x171c0f142bf81d2 0x31dc43442e58b72 0xe9401b83ab05df 0x251c07488e7061f)))) (q (q (q (w 0x25143b3893b0ec6 0x15cc2ef81b08623 0xafc18881b1925a 0x1d9c3b189471276) (w 0x195449f4311928a 0xb945e7893c864f 0x22d401b892d1ade 0xafc08183a5151e)) (q (w 0x1aea081c327123a 0x2d145778b4301a6 0x23fc45a823d16f6 0x1cec15e40d38c2a) (w 0x24b449e80d3074a 0x40c22c82b107b6 0xc9c07488e70daa 0x1b543b4880f0faa))) (q (q (w 0x34e3a785fd0622 0x2384081c227006d 0xac629b83ff0afa 0x3841a588af006d) (w 0x2474158892d0a9e 0x356c1f287050e2e 0x1a4c35484c70256 0x2da411586ef116a)) (q (w 0x184449e86bf05d2 0xedc41742b18a16 0x30fc190868f057b 0xdc47382111402) (w 0x23fc4a084951072 0xedc3d742bf8c2a 0x2d0c5208b4505ba 0x82401b821911ce)))))) (q (q (q (q (q (w 0x212415f88b51a02 0x2e44312879b003e 0x185436a89410d26 0xd1c414401f927a) (w 0x4cc5a181450d6a 0xdc424821911ce 0x2e443128d010f36 0x82645a893d0c2a)) (q (w 0xd1c4248c051051 0x2d0c01b86b5044e 0xbe441442bf97ea 0x327404e894f0ee2) (w 0x133c424867f01ea 0x1e6c19283230686 0x30846bf8d0107f2 0xafc4738219006e))) (q (q (w 0x250445a82090d32 0x24fc00f893d11fe 0x18442f688870562 0xc4406989470a16) (w 0x77c6148868813b 0x1b1c3af83bd1092 0x20e401b86ef11ce 0x7c04e84950632)) (q (w 0x17b444382b1127e 0xacc188850b0c22 0x17042db81e2803f 0x17242dd81e2813b) (w 0x24b463b886903c7 0x20e401b88e7013a 0x3fc3b94209892a 0xac62cc81e310d2)))) (q (q (q (w 0x3404158809d1259 0xac6188801f0412 0x6aa04ec09d003d 0x6ae47f8941047a) (w 0x24fc2ef8b690bb5 0x1bdc37d8a990356 0x1b5443480f30a7a 0x251c5c585991786)) (q (w 0x78c4968115123a 0x89c4738849013a 0x22d415880370432 0xc4449e801f0412) (w 0xe1c065401f81a6 0x8f45d6809d8e7e 0x19d442f893f0bd2 0x77c43441ab8a22))) (q (q (w 0x125439e80371542 0xae20d5c1ab116a 0x290444341e3892a 0x221a104c3b5079e) (w 0x3540e382b18bda 0xe041d188690b62 0x353c17b820907ca 0x22d4034868b127e)) (q (w 0x5bc0d5891d03c6 0x1dc206ac3510c3a 0x4f40a187ab05a2 0x17b444383b70772) (w 0x8f46a8835b12c2 0xdc19088ff1282 0x2b1c364413d844e 0x1afc1748db1135a))))) (q (q (q (q (w 0x212409e893f0357 0x19a44aa413d81aa 0x78e39786bf0c32 0xdfc1e6821f0255) (w 0x4f445a84a5077a 0x3561a880d51092 0xdd41f289c71539 0x77c26c890e827b)) (q (w 0x16b42cf864f0ca2 0x2c1c29e8d6b10d2 0x1bf437f82070416 0x3e419f834312f2) (w 0x22d449f813d1092 0x20e43998139006e 0x35447382190792 0x190206ac8ff1282))) (q (q (w 0x1c5451a84d70d42 0x193c35a87610bd2 0x814103820b1ad6 0x250419f83430dfa) (w 0x19f2104c72911fe 0x28d426b8c6d0a16 0x38433f85c50bd2 0xdc49f813d0412)) (q (w 0x86439981390bbe 0x12cc1584209916a 0x87e42488e70642 0x251c00f80d50361) (w 0xda0d8c31101a6 0x8f410f822783b6 0x24b445a820911ce 0x3560d5893f01aa)))) (q (q (q (w 0x77c104c67f067d 0x20e401b88e70642 0x87e36380d5092a 0x19dc377830b01a9) (w 0x135c28589190d42 0x35610f85df0bd2 0x22d40f18a41127d 0x2d441441e391ce)) (q (w 0x3244379891d0a2e 0x1a8c09981e30cee 0x4ac473888705be 0xf341e483cf0786) (w 0x6c442480d5076a 0xc440698947003e 0x137c51a892c803f 0x1bbc07f82fd0b16))) (q (q (w 0x1b1c434870f040a 0xeac0848a11187e 0x1a7c0e08bcf04da 0xe9401b8bf5127a) (w 0x35622d88e681a7 0x8220d8c8b501a6 0xdc47383210756 0x6c439d83a50c42)) (q (w 0x7c49d8765128e 0xe9401b401f8622 0x21a40e289910363 0x21240f5888703e6) (w 0x3a4473801f03ee 0xfe434e854e83c7 0x1c444738321173e 0x1b1c49f81090b0e)))))))) (q (q (q (q (q (q (q (w 0x262413686550d26 0x24f401b872513ce 0x24b2104c3a5179e 0x82422d88e7061e) (w 0x87e07f8c028413 0x180a158c39905dd 0x300c096806d09e2 0x5c40bb86a708ca)) (q (w 0x22d4158884901f2 0xdc190803d17ea 0x71447f8941074a 0x18544968599003e) (w 0x24ec1048655127e 0x1b1c2bc403d83c6 0x704069826d116a 0xf601e893d0d3e))) (q (q (w 0x135c26f87590d0d 0x82401e85cd0b7a 0x19fc0b8403d81aa 0x4cc0f981c5074a) (w 0x7ac44389eb1092 0x24ec07488e7003e 0xf601e89450ece 0x1b6288866f10bd)) (q (w 0x221c1e48b4d11cd 0x27ac424893b03d6 0x71401e89470eca 0x76c33f40d3803e) (w 0x7cc4f583cd01a6 0xf44a387651276 0x103c26b40d3803e 0x177c30385e90a92)))) (q (q (q (w 0x2d448e40d58ae2 0x384079892d01aa 0x7e441481f310d2 0x24ec0f588870266) (w 0x251c3b289eb1092 0xda06ac01f007a 0x7140b841c1872e 0x7ac44380d50266)) (q (w 0x1d944f588491276 0x35601e8947003e 0x19fa0f1c5110775 0x5d40bb812906d2) (w 0x82642488b500c6 0x135c263860903c5 0xc64348867b1132 0x25144f581c50412))) (q (q (w 0x7e441481f30ec6 0x239c2ef8645003e 0x251c3b2893b01aa 0x19fc0bb42b1807a) (w 0x247403282090b36 0x35447387330562 0x27ac42481f3038a 0x1d9449d81f91052)) (q (w 0x35600f803d128e 0x131c08a85471259 0x8ac37784d7116a 0x17a448e87050e2e) (w 0x24f430586070c12 0xba40d5806d1ab6 0x35449f85df0d7e 0x27ac4a2884901a6))))) (q (q (q (q (w 0x251c3b287631276 0x24e200fc01f007a 0x33fa069c0950eca 0x74c41940d5846a) (w 0x204c02b808502ea 0x10ec14440858ce6 0x254c12087fb040a 0x9942a9813b080a)) (q (w 0xde404a802f10ae 0x4542d988f4822b 0x45604a896506f2 0x23d20d5c3790b65) (w 0x24ac21781ab053e 0xbc42b8965022a 0x93c0ed402f812a 0xcb41d087b4822b))) (q (q (w 0x24ac02f8cea8357 0x32f45ca808501de 0x156c67f87850082 0x19141bc8265122e) (w 0xb3401588570276 0x6ac47a81db0552 0x215a042c095022a 0xbc04a802b01aa)) (q (w 0x92c0ed40d5810a 0x21401780d511ea 0xa9447a402f812a 0x1d540f48bfa810b) (w 0x15c42c2821681ab 0x2fa429685d703fe 0x364c06a8a7502d6 0x15c17585530746)))) (q (q (q (w 0x18c41980691256 0x8d412b82e304e2 0xd3c10281db010a 0xdb4396832d01c2) (w 0x230c015885711ea 0x4460888ba2822b 0xb8c17580d506d1 0x4c4031883300ae)) (q (w 0x95c088834f040a 0x215c1b6872d065a 0x225206ac8c30056 0x21408a80d50ea2) (w 0x21dc015885703b6 0x254a042c8f50746 0xd3c066803114ce 0x5a45c1811111e2))) (q (q (w 0xcb401588570e5a 0xdb40428369128e 0x254a042c8c311ea 0x76a06ac0cd0bce) (w 0x4cc3a141158796 0xac42b8115112a 0x4c6070812110ee 0x15c59d80290145)) (q (w 0xe8c0a281751066 0x71c09983dd14fe 0x22540158857172a 0x1cb41a78ae70332) (w 0x21409880851186 0x2d9c08a88948147 0xc7c1da802b10ae 0x14ca051c0850146)))))) (q (q (q (q (q (w 0x48c3ca853f0cd2 0x22544a3896501aa 0xd5c5b3813b047a 0x356015885706b2) (w 0x152c2db85e30011 0x3344a98565136a 0xac42b872d0aa6 0x10a451541158e3e)) (q (w 0xfe44958a2f14fe 0x215c396854d1316 0x20ca098c1110056 0x1834495829910b2) (w 0x2443b81310ae2 0xac42b85b70b8a 0x20cc01088948263 0x1a442c84ed10b6))) (q (q (w 0x2e5453f892b1ab2 0x153c1d1857107f2 0x215c39681311812 0x153a010c1110056) (w 0x1cb401085c1083a 0xd1401940218222 0x107404c857f00f2 0x1c7c015872d1896)) (q (w 0x127c4c7819e8133 0xcc04881ad070a 0x15342bf845900f2 0x105c495409183aa) (w 0x1f342428091167e 0xec413580cf0f1e 0x38c0ba85830ee2 0xd1450f81d50bb2)))) (q (q (q (w 0x14dc2cc8b950746 0x35400989170e5a 0xc7c1ad823d150a 0x1c7c4a987bd1066) (w 0x215c4a3813b0e3a 0x28fc2a740138056 0x20cc04c80131812 0x259401089530f7a)) (q (w 0x4ec1ad8235047a 0x1cb44ae8115128e 0x1c7c19887f1063e 0x215c08887130e3a) (w 0x1b843b040138056 0x1e5469b84cb11ee 0x1fc400984210246 0x1c6438e871f0662))) (q (q (w 0x154c06640138e26 0xac42b89530afe 0x8430683e48043 0x215c4958d7b05ee) (w 0x24544a340218056 0x215c28e85290123 0x189c25b82428133 0x38c1e080cf8c52)) (q (w 0x254c09d8a1f03aa 0x11642b38571128e 0x257404c854d0042 0x245c29b88f10062) (w 0x8145ca802b10ae 0x1cb40888013069e 0x266335814e8043 0x251c04c8d3d12c9))))) (q (q (q (q (w 0xac42b88c31992 0x15943b3895281ab 0x42c330896f0f46 0x9c439a8619046a) (w 0xd3c1028a7f0d9a 0x215c49580690e5a 0xa64419410b8056 0x215c08ac1c503a6)) (q (w 0x4ec0ba8b950056 0x29644b2810b128e 0x14b406a892b00d2 0x215c01087f117d2) (w 0x4c1a782050056 0x44446180850146 0xab42e540218e5a 0x74c0e38833112a))) (q (q (w 0x30d451a410b838a 0x251c44a81a10e6a 0x4a409d81331962 0x29644b2810b02ea) (w 0x1c31a862f1526 0x14b406a854f1256 0x215c1a888f10fe2 0xe8c1cb8b950056)) (q (w 0x4c53f834f040a 0x44446180850146 0x251a003c0210e5a 0x42c3f181750276) (w 0x24245f48b1f0062 0xd3c0158857000e 0x4c53f8397172a 0x44446180850146)))) (q (q (q (w 0x242003c0210e5a 0x2bd42a787e30a3a 0x215c00380691256 0x4c573834f0056) (w 0x44446180850146 0xa62003c0210e5a 0x4e031883303f2 0x2ba4010c1331731)) (q (w 0x254c070812110ee 0x215a048c02b10ae 0x42e01580d58042 0x42c5ca81d502e9) (w 0x244664892b00d2 0x154c2f28953019a 0x21401588571186 0x42e09d8b3e8123))) (q (q (w 0x1bec1ad8269019d 0x2fa42ab831f019f 0x5d40b880e101c6 0x34f44b2809912ba) (w 0x254c0ea810b1256 0x215c09d88c3122e 0x4c42b41238056 0xcbc32940138056)) (q (w 0x2fa4055851300e2 0x74c07088951066 0x4c0ba8ceb10b6 0x230c20289650132) (w 0xac42b813b0146 0x1404889470246 0x14dc3968085000e 0x4ec08a8174800f))))))) (q (q (q (q (q (q (w 0x24ac015885700d2 0x251c05188c3000e 0x1e5ca80850122 0x4e41981331459) (w 0x4ec0998b99128d 0x1f1c242840880e3 0x1bec1d887c10c52 0x155c3c2855b04d2)) (q (w 0x1a409d8cff1a7a 0x20ca02cc05d00b2 0x1a4031892b141a 0x17a41b885c102ea) (w 0x3324066405d8bbe 0x2cfc49540a38aa6 0x1644ae40ab8132 0x42c0ba892b0132))) (q (q (w 0x45609988c3122e 0x28a091cd3d128d 0x2cfc0b8892b01c2 0x254a051c02b10ae) (w 0x225409980a300ba 0x259202ec02b10ae 0x1744a38123022a 0x230c29b8895038e)) (q (w 0x2e54042802b10ae 0x16602c817480bb 0x33a051c5ed00b9 0x5c407185570dfe) (w 0x24ac04c895d02ea 0x28c4a981d50216 0x251c091813b12ca 0x215c46189170a6e)))) (q (q (q (w 0x2665ca80850056 0x264051c1b91731 0x7e4009405d80ba 0x154c06689531326) (w 0x4e0e2802b10ae 0x71448b813b00b1 0x4c4a3405992ba 0xac42b853700b2)) (q (w 0x4ec05589648027 0x4c04889470246 0x230c042805d038a 0x24e2009c02b10ae) (w 0x170417840598b4e 0x216194890680bb 0xa8c15489db0765 0xcac6a582e3149a))) (q (q (w 0x24639983c906c6 0x310a04cc3df1601 0x14440a58bc90092 0x179446489508157) (w 0x25142fb88930266 0x1edc49b40cf812a 0x38e07080f91972 0x33e04a8945019e)) (q (w 0x33c68885e512a1 0x184428283fa8217 0x45643a81f30b8a 0x7449b85711852) (w 0x42c4a28d1112a2 0x2512067c929019e 0x7449b410b8bca 0x15ac2b884228247))))) (q (q (q (q (w 0xd6c16b879c8263 0x2e720a5c321130a 0x31dc43a414f8bea 0x251462a89370756) (w 0x25142f7814f012a 0x53e4948d11012a 0x24dc0ccc43307f5 0x74085419f803a)) (q (w 0x25420d5c9510343 0x15dc0d589370332 0x21540a7895103ee 0x2712067c929019e) (w 0x2c41ca414f8b82 0xe520d5cbcb19fa 0x27344bb85d717ce 0x6ac4a2801d126e))) (q (q (w 0xdec0fb85771796 0x67c49441ab806e 0x2e9c2a4419f8216 0xfec0d6c5c1081e) (w 0x7ac4498133038a 0x90622184788413 0x6ae0d5820910a9 0x67c0d581a1126d)) (q (w 0x24a40988929019e 0x67e68889508263 0x6864a280951a21 0x6ae04a876512dd) (w 0xdc104c3a51a21 0x4c44a880cf0487 0xdc1048950819f 0x82651280368263)))) (q (q (q (w 0x7140f78c371061 0xc7c048424f9182 0xce432a83e1067e 0x7ec04a894501c6) (w 0x2544a280e3049e 0x33c47989291a22 0x254442a81310372 0x34ac32e85628123)) (q (w 0x15bc1e48a4d1b2a 0x2544a2815f0e72 0x23cc49480911a22 0x3442048c951019e) (w 0x254462386d3183a 0x8e43bd856f0e72 0x1c7c6dd423982be 0x25440d0815f0472))) (q (q (w 0x93e1d58d108473 0x21d468881c50605 0x24411c8855049e 0x24a406788f30262) (w 0x187c3e5409192a2 0x4a413682a305da 0x2544a28739149a 0x33c0b888f30792)) (q (w 0x2544a280e3039e 0x38e4a8819f1252 0xcd44cd853110c5 0x2c40b68aa3072a) (w 0x684058c15f0ade 0x24a4071885506ea 0x2444a880cf11e6 0x370a048c9510486)))))) (q (q (q (q (q (w 0x38e2ba8c7d021a 0x48a086c5f71289 0x224a091c32d165a 0x25440d58091021a) (w 0x15c40fc81988123 0x2a32086c01d126e 0x4a44c583c715ca 0x216c0ba80371126)) (q (w 0x4c60e9800506ee 0x4c40b6c36d006d 0x434418806306ee 0x15c413289b910ea) (w 0x662086c01d126e 0x15c436f889303d6 0x45401b801d126e 0x45600e89370ae2))) (q (q (w 0x5941b0825703b5 0x3843a88893078e 0xdb4132861d17d2 0xe8c43a872d065a) (w 0x4c61ca801d126e 0x67e029804708f5 0xd84022805108f5 0x279420a833b033e)) (q (w 0xe54098895b073a 0x15c4132836d0bae 0x43408a801d126e 0x2762085c10b11e6) (w 0xd841288395066a 0x2692086c3c906e6 0x171408781df0496 0x1e64059411586e6)))) (q (q (q (w 0x16d43868b5b1522 0x1b7c0e38751006e 0x256c30a811510ea 0x35c1898c3312c6) (w 0xdcc489833501ba 0xf2400e89370ae2 0x43409485e5128a 0x1e6410a40b39182)) (q (w 0x258c0778b5b0c2a 0x120433986df0ea2 0x256c2db83f90676 0x244c619854b0a9a) (w 0x7449b85711182 0x171443a40dd806a 0x24dc2b8854b01ba 0x1d4443a40dd803a))) (q (q (w 0x146c06e80e10912 0x1a141288051134a 0xf241b980b3072a 0x230408685e5128a) (w 0x5940b083948167 0x230408680b31126 0x24dc2b881988167 0x251206ec1eb003a)) (q (w 0x54a06ec0dd0bce 0x21d2077c3730ce6 0xdc2b889b90dbe 0x251400e8123126e) (w 0x2cc06e88930bca 0x23cc08588c106e6 0x355c0a883948167 0x251400e893701c6))))) (q (q (q (q (w 0x7dc1ba857b0162 0x2c405988548163 0x24a406788f30122 0xdc5148d288123) (w 0x2ce00e8a808163 0x115a067c315035d 0x1264288847d00da 0x3762098005004a)) (q (w 0x744598bd51261 0x1cfa071c3390162 0x7c071867501ba 0x24cc337809881bb) (w 0x22cc498820d1722 0x22d4457893c8133 0x1a4c04c801d01f2 0x172404f80830133))) (q (q (w 0x104c288837301ba 0x27e19c80e90bca 0x19ec03f80ef0c1d 0x3be2098499000a) (w 0x3bc04f82ff01b9 0x212204fc5e50a22 0x147a06ec847003a 0x15dc03e8c43063a)) (q (w 0x3be2098499000a 0x22cc4428145104d 0xda2085c01d0166 0xdc10c81eb14ea) (w 0x179407780dd013e 0x34d45b48456813f 0x126404f85710b82 0x2942f280050a22)))) (q (q (q (w 0x1b7c01b409f8122 0x7e42f6838b1102 0x4f2044c16f0112 0x11ec0448caf03ee) (w 0x1b41f883f303c6 0x17a4006800f0816 0x144439983c90bbe 0x29610c80368113)) (q (w 0x3be023804506c1 0x9ec10085710111 0x179404f8091003e 0x4360b1849a8113) (w 0x24ca08ac571029d 0x1b4091c93f003a 0x1e1a098c0d7022a 0x11403681230ae2))) (q (q (w 0x1444098849b00a2 0x2a4512816a8263 0x4541cf81f701ae 0x15c410085c10866) (w 0x22d40a288288153 0x2362085c10b110e 0xdcc4fe413d8636 0x11406e813d0216)) (q (w 0x56c0b2804f0096 0x7a0a7c1290a22 0x32c01b80e381c6 0x7e418d81b70432) (w 0x182421341998216 0x19ec1f488390d22 0x35c06e81990632 0x115c0a8816101b6))))))))) (q (q (q (q (q (q (q (q (w 0x4c4322814f0936 0x2a409484990a22 0x19ec06781068153 0x26437740db86e6) (w 0x38c17f81df0d8e 0x3a42888369006e 0x8d450b40998196 0x1cfc67688b5127a)) (q (w 0x42c11783330166 0xbdc18d831505be 0xda401b83c90132 0x91a059c0a901b6) (w 0x15dc44f84c516d2 0x144405980dd03ee 0xc5442182608167 0xc141f283610936))) (q (q (w 0x36c2bb837518fa 0x38a074c1eb078e 0xc54117873f03be 0x3a406e80990616) (w 0x2cc0f58219006e 0x2b3a04cc0a901b6 0x33b43cb826105da 0xcd429680db16d2)) (q (w 0xf241b481250a76 0x804219811503ee 0x179405480990ae2 0x226048809f0112) (w 0x2114458881502e9 0xdc399859a8133 0x219409a80990dbe 0x7dc0f981f9108a)))) (q (q (q (w 0x3d419f409f838a 0x260c293855b07d6 0xdc42281350f86 0x27c3c182190ae6) (w 0x12b448e89251246 0x2984457409f9106 0x356c3498bb90e2e 0x22c44908acf0dde)) (q (w 0x20e416c86bf05d2 0x126410c80370792 0x2292054c5c10a16 0x19c4089815304a6) (w 0x4d404c83730632 0x7140fb81f9108a 0x2474441809f0152 0x17b404f40a98bda))) (q (q (w 0x4ba04fc0910112 0x1bbc3a582590d52 0x1afc1748d5b0d9e 0x1cdc2858a750792) (w 0x2a43c185730bda 0x2ce04f80910112 0x4d404c83730225 0x7e4422888314ea)) (q (w 0x2cc0e281f703d6 0x247404880a9013e 0x17a445640998112 0x179404480990bbe) (w 0x742f2891c8133 0x22404c809f9236 0x2663b2892a8113 0x36ea054c6571121))))) (q (q (q (q (w 0x1f8a059c33502a2 0x116c04c40db8e52 0x266044891f0122 0x251c352802f000d) (w 0xbe0158856800f 0x38e2d285ab10cd 0x29cc03c81631015 0x19d40c886b30186)) (q (w 0x3a628a86f10dde 0x292449d801d125d 0x7ec0bc817f02be 0x2b3c38b859501d2) (w 0xf8c36382eb15b2 0xe8c1d081db0b36 0xda45128aaf0386 0xdb439983c905c2))) (q (q (w 0x1d9401540e9865a 0x29cc03c810c820f 0x19d40c886b30186 0x7ec28a86f10dde) (w 0xb841b481c3020e 0xb7c1d083a306da 0xbb41758257072e 0xdb455780e903b6)) (q (w 0x2640448091065a 0x1e601b83a5006e 0x24ea01ec0950079 0x12dc00c4099812a) (w 0x2d4200ccb9115e6 0x256410e40c3896e 0x41e20f800881d3 0x2aaa085c1f303c9)))) (q (q (q (w 0x73c59f410d878a 0x45649588950227 0x1992098ca631811 0x1aca0a7c6c10896) (w 0x4c45bb41538592 0x2453182f08263 0x524218855a82c3 0xd64042835c8293)) (q (w 0xa62042c3510fb6 0x14ac54f41998922 0x68609d8bb6833f 0x141427e833b0d71) (w 0x3c006889c8357 0x70e0998114836f 0x6da0edc00d0d71 0x26aa0f1c5bd0b9a))) (q (q (w 0xd443ed87ab1142 0xc8409d835b046e 0x8662ef81b683cb 0x2c443387431109) (w 0x25840f240b18672 0x105c0aa41e58642 0x8de1d1803682ab 0x17843c185eb012d)) (q (w 0x1aba11cc87b0fbe 0x151c08485ef146a 0x17d44e1898913ce 0x1c9445a87310a52) (w 0x5646164243812a 0x1d9c08488c082b3 0x91e39887651186 0x91c45a8765134d)))))) (q (q (q (q (q (w 0x7bc18d8b22848f 0x312c538857e849f 0x17c07a817284af 0xf941d1838080bf) (w 0x22d43b189a684d3 0x9b62f486f484d7 0x179445a427b8c22 0x91c45b8299803a)) (q (w 0x22dc2b2826a854b 0x9ae15288b3048e 0x22cc135824317f9 0x4d405a4243854a) (w 0x159445a893504d7 0x268441d881d116e 0x4aa154c537048e 0x1c1445342ad8592))) (q (q (w 0x17a46ad86f50563 0x23c0118027055a 0x64406480c50086 0x1afc42f83470cd2) (w 0x7e428b80951342 0x230445882a90636 0x22dc2b288b50486 0x21ea013c537048e)) (q (w 0x22ec21785ed131e 0x268445a883b004e 0x22c412388b70aca 0x9b450740278a6e) (w 0x90c4608247116e 0x9ec280888a8087 0x4cc05a40c58f06 0x8e413588b484db)))) (q (q (q (w 0x7dc41d8043103a 0x90c4608027018a 0x17944588247116e 0x22ca013c247116e) (w 0x22dc01380438532 0x3141144027848e 0x9c0fb85770bca 0x91c45b82431182)) (q (w 0x10c2b8827a818b 0x6b404b40438a22 0x22cc2b885e90bbe 0x7143ef8133054a) (w 0x22ac062883b0086 0x230401384590112 0x9e12388b70486 0x31c2021c66f11bd))) (q (q (w 0x105432c4097887e 0x48401b40c58aea 0x6b619880368243 0x1720eec72903b9) (w 0xda02ec5730236 0x4a44c1411b86f6 0x86e10d80368453 0xda11cc34f006d)) (q (w 0x47401b42438742 0x49619c8124823b 0xda08cc119006d 0x1cb401b42478696) (w 0x9ee395803684d7 0xda14cc379006d 0xcb401b42218442 0xaa619c83b2854b))))) (q (q (q (q (w 0xda156c32f006d 0x8b401b42238446 0xae619c8380845b 0x8ca117c339045d) (w 0x266401b42338672 0xb464fd8036857f 0xda171c369006d 0x2b0c01b42e59572)) (q (w 0xbbe56d803685d7 0x2c22178cac1006d 0x1c9c01b42f98672 0xc0e5bf803685fb) (w 0xda187c5d7006d 0x33401b43119316 0xb861708036819b 0xda189cc61006d))) (q (q (w 0x32c401b431d98c6 0xca619c8c26864f 0xda195c9d7006d 0x25dc01b432d99fa) (w 0xcc66968036865f 0xda1a2c487006d 0x125401b42038406 0x3f619c80fc868f)) (q (w 0x7f21a5c7e1006d 0x2b1401b41fd8672 0x6ee0dd8036869f 0xda133c267006d) (w 0x2a4401b435393de 0xd6619c87b086af 0xda041c3390105 0xce4049435d871e)))) (q (q (q (w 0xd8e19c844c8127 0xda1b4c3390a75 0x235401b4105820a 0xae015803686db) (w 0xdf2057c0af006d 0xa5c01b43798672 0x5f60be8036852f 0xda017c02f006d)) (q (w 0x44401b4007800e 0xdee19c89de8223 0xda009c013006d 0xce406240378332) (w 0xedc1dc87ac818b 0xc1e8878b029a 0x53603283768007 0x26fa0ccc0f51375))) (q (q (w 0x1c8219cc66114d6 0x68a156c74b055a 0xf8c17a43778b22 0xd74050437d879a) (w 0x7b40fa82430992 0x1f420c803305e2 0xce08d822d0662 0x332050c1f50205)) (q (w 0x1c4c11c4105820a 0x46c01b42398e06 0x8ec0a1835a85e3 0x1a8433a86388287) (w 0x210424143318822 0xb74509435d8cea 0x39406142db85b6 0x28f431389c915e6))))))) (q (q (q (q (q (q (w 0x125a061c3210c2a 0x14a45e442dd822e 0x120c335847b0886 0x105463480ad0aea) (w 0x47408d81928703 0x14a41c0845700a2 0x105423d84830cd6 0xe1663480ad0aea)) (q (w 0x15140c785291049 0x115c02885c10aea 0x11ec241866b0a52 0x76c0568575082a) (w 0x63e634852b0702 0x34443b18c3912a5 0x1aac22c80910aea 0x76c1c2818f0126))) (q (q (w 0x185c24186750702 0x1c6c2ba84150e52 0x24e63480ad0a56 0x2bea0c7c4bf0bb1) (w 0x6ac32d43818eca 0x14ac25f81db09fe 0x196a1c2c09318d2 0x6ac1c280c50cea)) (q (w 0x316634852b0126 0x11fc26084dd03b5 0x105439486791366 0x2b4295871b0aea) (w 0xf2056c09318d2 0x2b605680c50a52 0xc4c25f84df03b5 0x31a42958093015a)))) (q (q (q (w 0xcec5ab81b68127 0x11bc20a89e50b82 0x2874634839500ea 0x2b639485750126) (w 0x78c062c58b031d 0x15d4223809708f6 0x25432d409780ea 0xe540568097003e)) (q (w 0x1ca42ba8a1d18d2 0x105404982dd08de 0x11e403a83f2812f 0x162c00640758906) (w 0x1d427f846f097e 0x31a43948a1d0cea 0x10542ba8093012e 0x176404380fc815b))) (q (q (w 0xfcc25383f708fe 0x1d425f8511015a 0x11bc50e80970cea 0x15d404982e505ba) (w 0x1d620a872918d2 0x17644df869f0d61 0x144427f858b0127 0x19d420a8479097e)) (q (w 0x30cc06c8038812f 0x62c2ec852b0b1e 0xe62c284571432 0x25c3948553012a) (w 0x2b8404940ad8bfa 0x7c433a841518aa 0xb418c822e81fb 0x19d439f80cb019e))))) (q (q (q (q (w 0x17f466480fd16da 0x262056c0ad003e 0x1ca401c41ab8b86 0xe605681ab012e) (w 0x3c14084e30de1 0x941628125045e 0x1c442d186391866 0x1d420a87290e1e)) (q (w 0x17044f285110cea 0x3c1f940ad920a 0x186450c881b004a 0x27942e080ad1792) (w 0xe604b8039120a 0x1fc01183791865 0xa041174097882a 0x176439f80cb0576))) (q (q (w 0x3f433a80970b16 0x120a056c0390bca 0x179407e80ad018a 0xe633a84150072) (w 0x2b624c818b08ad 0x1dc19889050bb1 0x30cc565837b0e36 0xe4002836906c6)) (q (w 0x19d403a84150e52 0x14b44f181248073 0xe42a385490e36 0x19d403a84150e52) (w 0x1dc62b800c8073 0x14ac19483f50662 0x151c52f810f0e36 0xe433a84150e52)))) (q (q (q (w 0xfd427f845c818b 0x105429681db0652 0x13fc12040fd8cea 0x6d4619410f801a) (w 0x3142e785bf01fa 0x25c1ae41ab8072 0xe406285bf0356 0x128201cc675082a)) (q (w 0x1c6c0ed810f0696 0x4844ff8c33033e 0xe41ab86750e52 0x14440494097882a) (w 0x12841fa847906a6 0xd5c33a83f30936 0x25e04b84150072 0x31608785070fe5))) (q (q (w 0x43e1a5871b0621 0x43c20a80c5012d 0x23d204bc6750072 0x68447340c58eca) (w 0x162c1a9410f949e 0x105401c80970a56 0x4e3b280128073 0x20cc0318a230611)) (q (w 0x9c3b2885706e2 0x1d944194097803e 0x1d404b83ef03b2 0x145428384ff0ace) (w 0xe42b3803d0072 0x4863808856812f 0x24e2e885bd0125 0x25442481d91051)))))) (q (q (q (q (q (w 0x3845a6419f8242 0x162c2f981ff112a 0x215c1b8837311ea 0x13fc283801f012a) (w 0x14543b2819f012e 0x67e03a80390ace 0x17cc0fd81b303fd 0xc6409583e50b16)) (q (w 0x145401c857100ea 0x67c20a80970a72 0x1d9428384ff06e2 0x25e01c8567007a) (w 0x67e296852b03b5 0x3c40ff85bf10d5 0x6ae03a884b01c2 0xe2444481cd0d19))) (q (q (w 0x212c23b83450356 0x14544158d0d00ea 0x67c04b85671276 0xe42b8850709fe) (w 0x17cc0e688888367 0x20ac45b806302ee 0x21ac09d8836836b 0x7fc03c85bf11d2)) (q (w 0x11640da80e10356 0x159c49d8d0d0daa 0x145441588b700c6 0x13fc0cf80971096) (w 0x1d401c85710a0e 0x1af40b840978366 0x26044748373077e 0x20ac3d288888367)))) (q (q (q (w 0x6cc0e281d3038e 0x159c49d80751096 0xc6437886c70456 0xe42b884150cea) (w 0x6cc0ef886a8367 0x1b1c09781c10356 0x25c33a83190de2 0x105429c80390ae2)) (q (w 0x19d418c88988367 0x1b1415b889883a7 0xc6406541d98cea 0x34343508c5e83e3) (w 0x25c33a81b303a6 0x88a0d9c0390ae2 0x280c198822501fa 0x1ca40d9871b0a56))) (q (q (w 0x138423e41b38cea 0xde419881db03a7 0x1ca438d852d0a56 0x6cc04b8675082a) (w 0x8bc01281d283b7 0x25c33a84150d46 0x34423e41d38366 0x34633a8415004a)) (q (w 0x34411783150de5 0x6cc04b867503a6 0x173c1d7886a81a3 0x6cc04b84150106) (w 0x1d401c85711096 0x47c3c8822e83a7 0xebc43585bf03fe 0x212c0d980970cea))))) (q (q (q (q (w 0x74c68681db00ea 0x34401c8571040a 0x11f40268bc881a3 0x71402b831b018e) (w 0x24ec09a817102e6 0x31c2f98888818f 0x76c04b81ab036a 0x34450c8675082a)) (q (w 0x159c03a884b0366 0xdaa063c0390ae2 0x11623e8047008a 0x1b140d5c6470ec1) (w 0x3ec47480c71a1a 0x18f44a587150d46 0x168c50c873f1406 0x24ec33a841501a2))) (q (q (w 0x212c0d988b70ace 0x31e03a80390ae2 0x1c543a483311a19 0x146028899681a3) (w 0x6d636a845900f1 0x34f44a541d3818e 0x6b439041db916e 0x36c41a5819f07e6)) (q (w 0x76c30c818b135a 0x74c47481d901a2 0x1d442586750e52 0xe42b885671276) (w 0x9c2063c0c70366 0x4ec11e89c10f1a 0x1cbc10288e91296 0x25c06385a30e66)))) (q (q (q (w 0x6cc45b85671276 0x1d401c85711096 0x2592063c4150cea 0x4c075885701f6) (w 0x1d404a80270eca 0x24a009c0c70cea 0x2ed45e786eb09ce 0xe42b886750d3e)) (q (w 0x159c009801e8127 0x159c00f40138072 0x1c3c3b040eb8072 0x4aa0c5c6c50e2a) (w 0x62c20a80130a72 0x6860d08a088317 0x162c0e78ba718d9 0x68404a876510ae))) (q (q (w 0x26fc20a80c70be6 0x159c075873f0316 0x17cc20380750072 0x25439f818b137e) (w 0x317a0c5c0c701d6 0x25c33a818b0c5a 0x14ac07e418b8026 0x162c66b81fe81fb)) (q (w 0x1d9418c889906e2 0x8140758095018e 0x19d4501822301fa 0x62c1988013044a) (w 0x162c1b840138e52 0x19d40f888990eca 0x317a075c319018e 0x25c33a80eb0d3e)))))))) (q (q (q (q (q (w 0x1d8436289be81d7 0x31438a86470b16 0x117c501863d0d46 0x19d420a85a30e7e) (w 0x220c5c013018e 0x11f4056858b09c2 0x1ca41178005004a 0x25c2b38675082a)) (q (w 0x2b6075818b0072 0x1a8c075c2bb0de5 0x62c04b8675015a 0x24c06240ad836a) (w 0x4c05680c5812e 0x31406340ad818e 0x1d9406340138026 0x3142fc8382818b))) (q (q (w 0x32049c0970126 0x35c3d440c58bf2 0xcc439f80830dae 0x25c20a87290126) (w 0x20e00983d7015a 0x2864049cbc908f9 0x20c002802d0046 0x25c2b38675082a)) (q (w 0x3ac31e402d8072 0x25c33a84150d46 0x11602880448107 0x1dc17a804d08f9) (w 0x8bc36383070496 0x1c741998a03025e 0x25c33a8415008a 0x4c04186470e66)))) (q (q (q (w 0x11f406c836a808b 0x8bc4b8828304f2 0x25c33a84150e52 0x4c04186470e66) (w 0x159c016804513ba 0x982028c0750072 0x2f2423e827f1766 0x1c5438e85d506d6)) (q (w 0x1144ee80511406 0x159c33a8075082a 0xb439980970072 0xb600980830c8e) (w 0xb400280230125 0xe42b38675082a 0x18640744023812e 0x19d439480830046))) (q (q (w 0x8e01c85430026 0x206c00280250125 0xcc4388819f01fa 0x8c63681ff1406) (w 0x159c33a84150e52 0x1e405680970072 0x4e36a84590026 0x8e0c689430c95)) (q (w 0x9a016c5e50079 0x1aac0db403986fe 0x1461d887c8808b 0x1032041c3b7130d) (w 0x24e3e984fb0f8a 0x166071805910ed 0x25e472801d11cd 0x23f2035c10700d5))))) (q (q (q (q (w 0x111c5f640ad81fe 0xc442f283f11216 0xcbc03a834f061e 0x14a42b482eb0236) (w 0x35e0d88b6c818f 0x2ddc2348c8705a2 0x15a408e826b0236 0xcac17584c50a52)) (q (w 0xc72063c01f018e 0xfc411b81c106ee 0x15a40ac82eb0656 0x35a06cc11d0236) (w 0x5745f3823103ee 0x13142b4811d0236 0x31a06bc32b05d6 0xbac06b80d90842))) (q (q (w 0x31ac3b040c7803e 0x89c1ee802b01af 0x2bc11c80d98362 0x46408d81970062) (w 0x38e420847a8063 0x17bc0718285123d 0x25243b189510ac2 0x1cc406b40e3840a)) (q (w 0x38c057822707ba 0xc40d8802b0b62 0x64c0cb838d125e 0x1aa018c1190236) (w 0x1b1c2f782890d02 0x1d8436882ed0d9a 0x35e149802680d7 0x89c1f183dd00d5)))) (q (q (w 0x8b438987190362 0x65c018803305de 0x158a018c1190236 0xb9c22a83e502f6) (w 0x4ac3b086d10d9a 0x2bc11c8243044e 0xc4012807d052e 0x2bea012c1190236)) (q (w 0xa144a440318206 0x2bc1778033840a 0x254436387610e32 0x1cc408c811b0ec6) (w 0x16c4121812b044e 0x6c4015823710d6 0x7c49780251352 0x9600f85e5018e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,144294014114227627264418196650797851262980),(3,1135024766190583860),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,132506520821961),(12,97926791872973894003752969),(14,712789),(15,1753174),(16,9298127355242910785559),(17,123615875086331373792002073),(18,5645307242029156843572),(19,1376296),(21,138548733771828),(22,2072801),(23,138546787024920),(24,8264862005083287322676),(25,68917036602525606086352969),(27,101165808361524),(28,12416393256),(30,2072790),(33,8892402627247341117606),(34,9335133495515099644110),(40,207996898847158495410928009220),(44,1135023664799686749),(45,255045269985431162929767718921),(46,1013427027905290373),(47,328791911534084101),(54,132506655137993),(56,1134975279509479447),(58,125908377215129),(60,100612830724148),(65,391845606865674271),(66,32038821863774984626946052),(68,123707339964488),(69,8117540287063730528404),(72,16107044936),(73,1248986027458586655322505057374892405438300176),(74,2072663),(75,117661972742198),(76,139103255052384),(78,8892362080556102787110),(79,123709286842440),(80,132501419991092),(81,138552894808188),(82,132503433379892),(83,137455128600766),(84,1085494516138827936),(85,4888635188179817624188368344113312),(86,50583239565341),(87,1130504672546816052),(88,64078898313310363392876566),(89,12282175635),(90,328779816906178577),(91,11677958196),(92,132506655170726),(93,495452588557656105),(94,100617260679321),(95,76167972019532010070442038),(96,6752197438351371477062),(97,255046176126312479749035991046),(98,119860458938503),(99,959350839712596020),(101,1085493418036633776),(102,8412152194057900466201),(103,1085495067304075437),(104,621519653088619481380817543264),(105,116554742816852),(106,9298127370640704331799),(107,8560118009300698333224),(108,75566940532893426004000820),(109,8449599695888791928980),(110,117661972496408),(111,7859114700806403817619),(115,47833453879327),(119,855785096552194183),(123,126457260597391),(125,3800421122591875735577),(129,132501889818676),(130,69822218027972258880102425),(132,16980558065),(133,9076879071883075969181),(134,1040432681274720431),(135,963870386418819095),(136,9298118361792853803060),(137,3578997135614520008726),(138,623982231920542016982971785238),(141,12416393268),(142,117108257234996),(144,9297843639466133823521),(145,126458200227942),(146,5756068780064155664437),(147,1085494519158989007),(149,1564844),(151,12483674284),(152,4949472509238775234883043886080148),(156,132506655170743),(158,8892344067803103477896),(159,1787976885721096196),(160,14647106643980540108804),(161,247725470047789063),(162,184664628830322705),(164,47833655205895),(165,17614360195764928077464281604348329988),(166,328791911802544145),(167,8892375605649576943782),(169,138554371768524),(170,4706088545755149238312969694134405),(176,65894427121817113412665477),(182,12416639028),(190,65289853400911828973822004),(195,711652309847171095),(199,9298167940976811319452),(200,138554371768461),(204,238718270792998917),(205,1130522268155822230),(206,4949472509843348838667799039115285),(211,8301989644124694175767),(212,30528476340586927521865734),(213,1126035162746249388),(215,8892375591354986004653),(216,2072628),(219,131956026753228),(221,4990076932854822116570024523276296),(222,623965305704567212475718901785),(223,132503500480669),(224,1531956),(225,5111662443893080203132202519879705),(229,130299040931876),(232,76171219038349435975631020),(235,9298127371192272715900),(238,72846304058987637320040653),(239,1425565),(240,76171219038349435975893196),(241,1139542661952872654),(242,262469585158563110243273089049),(254,340323245631276408314010312469946798882869),(255,8449599694789079015572),(256,1085491219550249117),(257,12281348119),(260,12282028084),(263,64078898002561989708537909),(266,88255311515560969450618884),(267,1008927826928844958),(268,131956496515276),(269,95119098552372),(270,73752998410183410258919596),(271,3726656680789191073821),(272,92919806599220),(273,125905424130100),(275,1425460),(276,10134151219),(277,132506654998697),(279,774711505958502453),(281,1026915284114505781),(283,1286196),(284,1112490274037334068),(287,463926292795170823),(289,1417268),(290,10846928735012546469894),(291,12416360500),(292,10847144912193109417990),(295,8892267504960976068744),(299,4949462606927423678456619527766164),(302,1040455772629557383),(307,1085491217603747892),(308,57430691839263620207976600),(309,16443416628),(310,328793011448389649),(311,131402243891334),(315,711654512695975969),(317,16443547700),(322,454914145604149284),(330,609139345669368582627912630404),(332,12416524340),(333,1085495069048963248),(334,828762948696899734),(335,47833453879321),(336,69521167687169556727668870),(338,12282388532),(339,382835107062530056),(340,1135009372222750773),(341,1013430876733309081),(342,9076897086833086128180),(344,1130524467044843668),(345,123709421092950),(346,15101165703),(347,135256105402545),(348,833265997897203765),(350,9683596925539969813449526631342597677736429527044),(351,8117540287063797211188),(357,436896997912944648),(359,7822104082230603726903),(361,102265185861787),(364,8892371100950370828488),(365,61026586763311),(367,16174760113),(368,132503500488756),(369,12282150964),(372,16175128753),(376,87971199066164),(380,138550210428981),(381,65289927048272686871511094),(382,134698496589876),(383,1085491217603944605),(385,968378385771446324),(386,100617059295385),(398,968358592548855860),(403,959351393092788276),(406,65289927187891973176582196),(411,4989943235330579381096770515427401),(412,4990069521536893074355536837083302),(419,11342708788),(420,138551887798344),(422,76171219011327288455594156),(426,981902380739707084),(428,9297843628468399939605),(431,1049465719052722343),(432,855785096552431766),(435,72846340893926240267346056),(436,702645114753835061),(438,9076622340864987152436),(439,8264843990133075779605),(440,1135026966690889852),(446,1071952929722998926),(448,16107962493),(452,13691510880),(454,88520954478620),(458,131951194325124),(470,6715339975152680247319),(472,1842008532686258180),(488,1823994134176776196),(490,127005942538415),(492,238708374383042568),(499,80273342496835),(501,262474421489161483201370275844),(502,604183655912936430039030857749),(504,108311694327940),(506,116008275722372),(507,124804368744580),(509,131956496498800),(512,16980304079),(513,454917443333464069),(530,55011880568459482781442073),(537,8302007727800557576352),(539,138554573062268),(542,138553498411104),(552,16980517079),(553,963883583378350214),(561,463918595274367001),(568,60480052453449),(569,1139532216055480416),(581,55617081744409742328144007),(583,9224480026823626629158),(589,112709740839044),(592,113809252466820),(595,120406322233476),(617,56630687965263),(618,56631426162767),(621,5940540695259726127125),(628,3800421132487614603289),(633,15053101672080754704428),(636,80273342496881),(637,2271892347914856037619194541916176),(653,950363987329343654),(657,37480832969660160073408558),(659,5838675987),(666,1130530513351966886),(676,990910679573102740),(684,1012666085185398941849200246788),(708,238713322386694149),(720,131398552445001),(724,1085494518957662409),(745,1139548160047816861),(746,1022421581367271574),(781,15436906723),(785,8523251546600273862791),(792,2271884921785777626877429379833922),(797,138554573062240),(803,12819292332),(804,139103254085660),(810,2072807),(818,1071984270166769830),(833,486445391383535689),(836,623994323909329222978881552548),(843,563005485335814217),(850,138552828133500),(857,1135037413527748780),(861,1648379043718479918),(862,6789226075719297343511),(873,1080995317645164718),(877,328780366661976081),(879,391842306719981593),(928,76171219011325635698483372),(931,47832917008415),(936,391830211957825556),(937,1085495068847374493),(939,13503521121745284743238),(942,74357719596934553157288087),(949,1751936540138848260),(951,1769950938648330244),(953,414377898519330836),(959,2535563671855448907461402672087084),(961,8892344072205713907872),(962,5838921747),(976,3252519),(979,138554572472344),(982,1819512527466643500),(985,486445391383273513),(988,8892371100945806835844),(991,80273342496875),(993,50033617788953),(999,436871705521192977),(1000,3800421132488487018521),(1003,8265001619418568646711),(1004,9076640358562769764518),(1005,1491011),(1006,13429788193594314162225),(1009,9003002018100078477460),(1010,360328107062009881),(1012,1026900988382969956),(1013,900800198816596040),(1014,954843394345042004),(1016,1134987379439861884),(1020,596757224676790201967589916696),(1023,963850593599782998),(1024,463901001544704022),(1026,819735405523927094),(1027,1035908187637710950),(1028,684627416702812184),(1029,1008886589873487968),(1034,900803498021822473),(1041,657604719426961424),(1064,454903699236659205),(1065,56630687506439),(1080,990910679572848773),(1088,711649014467035166),(1095,72846340934460285912662212),(1096,132506722295991),(1100,1085495067438293168),(1105,3726625148993387438100),(1110,981897982156275784),(1116,1067409743314067497),(1118,463918594066292767),(1119,138553565610014),(1148,55529901039657),(1150,50583239565332),(1152,262463237560086321248075939846),(1157,8265109703064537825376),(1158,2150190454793806905467598824349700),(1171,2150190453584401429969158661242884),(1195,382835107532316680),(1200,29140413947945),(1204,727939572700690847966047551493),(1212,46733204037657),(1214,463909248217432086),(1215,56630687899670),(1217,5838888982),(1218,34088551882774),(1219,391847256133115935),(1220,139104060408021),(1222,29140413816857),(1223,47833453682713),(1225,1134995625105686558),(1226,60480052568134),(1230,463901001746030614),(1231,7933059319581075726472),(1233,83571205636120),(1234,1103486374659940518),(1236,977365238222078024),(1237,3210062261837581459476),(1238,132506655170695),(1239,91816133845065),(1240,1130507972356915350),(1242,972894631259168916),(1247,124809201172684),(1252,30240126828564),(1253,16980238519),(1255,2150150844642001512495154605703212),(1256,1085471976150376608),(1257,968384434159108228),(1258,101166882218137),(1260,855785096552530070),(1264,8560262140434176327816),(1270,65289927187904617560219783),(1275,9076653868810755031091),(1280,279253417023758361),(1287,1085491220020134033),(1288,3691421732),(1289,34088551882790),(1293,436895898602479645),(1294,73752444949314405024342149),(1296,16845750444),(1302,184665178586136593),(1306,1031444175731146949),(1307,604181237950540141056274514052),(1309,17614035657403322253988199937570127876),(1314,15052993570294320373764),(1315,10134151238),(1316,5111771402567281864138860839272596),(1317,3579060203602160377881),(1319,819741999438700567),(1320,30240126844950),(1321,9076626847213527859350),(1325,3726571094801937383449),(1326,9076653869361651695667),(1332,76473782561672415852331212),(1333,1085498367650930864),(1334,328789163828887577),(1335,495452589698629654),(1337,123159665287326),(1339,328785314934104084),(1341,8265100695865148883040),(1345,8892402629995449065648),(1347,56630687899686),(1363,3579051196402905620505),(1366,463918595274367017),(1367,101167352135846),(1369,8855401035659521876039),(1370,463918595878494230),(1371,1013414382112473241),(1373,1071983718196297894),(1375,887253111956381721),(1382,454892702778236933),(1383,16443621559),(1385,8855256897381701705751),(1386,495452589698654246),(1390,137455463809135),(1393,60480052568102),(1397,76473634969704878044594343),(1398,101166882201753),(1399,56631627399206),(1400,463926292795432998),(1404,9298239956233342033961),(1405,131956428742752),(1406,436878302859436054),(1407,8855256897381701705798),(1414,135255903682739),(1417,121502545084448),(1418,69519064501586092565635097),(1419,9297978755151536250903),(1421,9298185943824139460677),(1427,1085497268071956649),(1429,574469467639090998014450401412),(1432,42041906573286160863414969609586647250),(1439,328785314934104086),(1446,247715573772001300),(1447,247715573772001288),(1448,25390246441303524251942918),(1450,463924642386993193),(1453,14942159953224739758086),(1460,132506654974153),(1462,1135030266232406172),(1463,72845344589573134576918664),(1464,108312969494662),(1465,436889300592959505),(1470,454889953395154949),(1472,56629546868774),(1473,9298127387684947132540),(1476,328785315336847385),(1478,56631627227183),(1480,59380540940324),(1484,138552894521374),(1497,1126035162947633327),(1498,139104395894989),(1502,144296838723706290810476723457673614475268),(1514,55528894308372),(1518,980480550969046753614878007362),(1520,126457260597382),(1523,7969822190145161560199),(1526,9076770979996407218326),(1527,9335160518762198188206),(1529,9076870045442367742118),(1530,55529028624425),(1532,2150158273491163044395282002550788),(1536,8892393620598513279152),(1541,238708374383042582),(1545,1044962122311262409),(1548,67),(1552,463926291520200745),(1554,4899495944),(1556,30240126771225),(1567,3691421716),(1571,9076770979996205965462),(1573,9002984002601856114836),(1575,9076770979996205637767),(1589,1076483467988934752),(1591,1049465172316979241),(1603,8301994201055266766984),(1612,47832447107094),(1614,463893304023654407),(1616,591805464962424588981524570308),(1618,1085495069048881318),(1623,981897982155882520),(1626,47832917008406),(1629,238707824627228694),(1630,252559716987521837668862312452),(1638,16980492471),(1647,463918595274121235),(1654,855784546461073558),(1667,9298059812248247607377),(1670,1008926177124515936),(1672,16913399905),(1678,495452587550883862),(1679,860271097550381080),(1681,454892702778335252),(1692,391847256133115929),(1694,463918594066292761),(1695,46733808017433),(1699,9076870068535266394247),(1702,8301994201055266668677),(1704,463904850171043881),(1705,7969822190145161552008),(1709,137454927274174),(1711,589329282504707861550000816215),(1724,7932955736791659626649),(1725,328789163828871193),(1727,55528894382121),(1734,8321925148),(1738,100616455266454),(1745,29140078370836),(1752,132506655170758),(1757,100617260572822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970121 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc19681030729 0xaa035c56d0236 0x1ac018c1b10062 0xb4a03ec01f004a) (w 0x1f40f681e70382 0x7c035880b063a 0x66c06c4025804a 0xdf2035c15d0e62)) (q (w 0x6c4113802b18d6 0x940358053009a 0x1d8c015404d803e 0x1ae057876080a7) (w 0x254413886c7040a 0x19c11e82730602 0x122c111803280fb 0x16c4398807d004e))) (q (q (w 0x6c411383e30056 0x20ac1c6811b1296 0x57418188e903ea 0x1541798aba8067) (w 0xcc227822704b6 0x26a40c2818907ba 0x31c497815d009a 0x9a012c01f004a)) (q (w 0x90c09540338446 0x17940128030809b 0xaa012c765003e 0x24ba012c0250362) (w 0xe0401540318eca 0x1f60fb810280ab 0x116404881b100a5 0x7dc178405380fa)))) (q (q (q (w 0x31e3b1893680fb 0x6c406cc02b0206 0x2f9c04640e383ee 0x46c643857302fa) (w 0x74071408d83ee 0x14c03e808d004a 0x92029c1f7068e 0x4c018407d803a)) (q (w 0x29ac37884df0a32 0x89c05086c703a2 0x14c0d8802b0486 0x2360e082df00fa) (w 0x164c23a82bf0061 0x137c10b85fb0a32 0x8e4035403194e6 0xc437786b30c66))) (q (q (w 0x4ac05086c714e6 0x90c0128553044e 0x1f402981b10056 0xb7c08d89d5011a) (w 0x6c402a402b8382 0x20aa015c0530056 0x9dc444886b0392 0x7401680d88063)) (q (w 0x7dc012802b023a 0x94069892e805b 0xae015802d023a 0x202a016c073004d) (w 0x1f401540538eca 0x156598875a8057 0x1d944798bb511e9 0x346ca88e90ece))))) (q (q (q (q (w 0x1cc42f78c4f188e 0x6540fb82fb02ba 0x1ae4cf82fb02ba 0x3840358c3f0055) (w 0x9a035c15d0326 0x36c44a54073851e 0x8344a48429085e 0x1bc2046c55500fb)) (q (w 0x1afc16c82e909ba 0x252c050c6691b62 0x252437d807d16aa 0x154c508820d011a) (w 0x29ac686407d88b2 0x3432046c1270cd2 0x8ac26080d38bea 0x3662f782e9164e))) (q (q (w 0x94415826d1095 0x38e3778bf50a1e 0x7140e3826910d5 0x212c034813302ea) (w 0x9c4748bf5004a 0x5b40868226804b 0xd940af81fa81d3 0xf6442540eb87ca)) (q (w 0x21ac01880eb06ea 0x143c4158067074e 0xc601386a90dde 0x87412c875d19d9) (w 0x1c5c38c80e90062 0x1d8401287050e2a 0x2344a485530e5e 0x34345b4891f05d2)))) (q (q (q (w 0x1afc2f780d90bea 0x23a2012c5f71112 0x4ac1e486a901c6 0x247c2fb8889004a) (w 0x25242fa8d0d16d2 0x3642f78027011a 0x9617486bf0aa6 0x9449d83cf0fad)) (q (w 0x342018c3c911d2 0x9433480a11826 0xc43b087150e0a 0x3432046c6bf0e5e) (w 0xba4535829b09be 0x1cbc01887610e92 0x51c64c40d18d7e 0x137c0a986ee81b3))) (q (q (w 0x1afc04c82e90932 0x2752071c08d004a 0x8d452d884b06ea 0x188c07484531576) (w 0x247c39787610e32 0x6744d540e9804e 0x1f4015884b0afe 0x38c2fd80e911d2)) (q (w 0xba4013801d125e 0x1d843a487170e0a 0x252435f872f0062 0x344337891f011a) (w 0x34433880251276 0xc61ba8d78804b 0x236414801d104d 0x4dc25b80f916a1)))))) (q (q (q (q (q (w 0x267461089c9025a 0x346066820d0f66 0xe5404a84510ffd 0x19ec01340e38fe2) (w 0x3f62f2835481d3 0xaca081c02b1345 0x136c01541078bca 0x46608f8160821b)) (q (w 0x77208dc5170279 0x15c4219411d8932 0x49e287824e823f 0x2eca096c5751439) (w 0xa941b64137879a 0x56639981aa827b 0x28ea02ac72500a9 0x306400141618416))) (q (q (w 0x5f618680268007 0x9a0c2c21b004d 0xc640134189862e 0x63633b80268317) (w 0x9a0cbc679004d 0xdcc013419d8ce2 0x68614c8026833f 0x9a040c081004d)) (q (w 0x1ec0134087810e 0x1be037802680f7 0x9a03bc077004d 0xa1c01341ab8442) (w 0x6ce1258026835b 0x9a0dac24d004d 0x94c01341c984aa 0x1fe03f802683a3)))) (q (q (q (w 0x9a0e9c27d004d 0xa2c01341d984a2 0x776144802683b7 0x9a0f6c291004d) (w 0x99412f4027851a 0x7ee132826083e3 0x1a0210dc265045d 0x994047422184ca)) (q (w 0x88e13282b8811f 0x3434112c76501c5 0x1284253849b0bca 0x9ec019863e8457) (w 0x18e4162821a845b 0x62c0f6422f8c7e 0x1d3c0a986f28463 0xe5428b849b01c6))) (q (q (w 0x906394863e8473 0x6060c0818301ad 0xa843ff892715e1 0x2fd45c888050d32) (w 0x1efc1f3820d0806 0x185432287eb01c6 0xf2458680bc8307 0x1ccc5f940bd8e66)) (q (w 0x93601c8aec8497 0xe52127c2251015 0xf2440242518316 0x2202129c3b5130e) (w 0xf940838253079e 0x202c128803903ee 0x1ffa083c49b044a 0x94607180530bca))))) (q (q (q (q (w 0xcfc6d1820b1219 0x15cc2a680e10686 0xfd421782251016 0x1fac1178669100e) (w 0x1efc1f380130e52 0x41c1fb83f1072a 0xdd4054420b84a2 0x2fd40c18805100e)) (q (w 0x82c3f4810708b2 0x2672054c39503ee 0x22044038183828e 0x22440285ed00da) (w 0xe5427c80a90fd6 0x38c029810704a2 0x63411640a98056 0x89407e880a820f))) (q (q (w 0x3f624d84a70942 0xa541ca40a98152 0x82e1ca819d07ee 0x734112c5ed1101) (w 0x208c070806502ee 0x80450785490fd6 0x2a440483f10b8a 0x1d444404201872a)) (q (w 0x3c411587ff0bda 0x80400880a91012 0x8b60cf83e48403 0x8bc10d86e90c81) (w 0x1aca117c18b062a 0x26c37886ef031a 0x145c08d80c904de 0x1a441181270316)))) (q (q (q (w 0x440e281cd00ae 0x4d436f817102e6 0x1d3c1ca85ed1102 0x1fac11587ff01c6) (w 0x2a440482010ae2 0x10ac34b8bf88023 0x1f0c2ab898f0df6 0x38c3df83e7026a)) (q (w 0x8ac3ff80a91012 0x3d43f587e9044a 0x15c405488090022 0x1ca451b409b8402) (w 0x4407083f10136 0x1902008c2010c0a 0x44127409b8e52 0x46e397820a8023))) (q (q (w 0x49e115801d0ffd 0x200a07ec01101f9 0x18c43ab85250ab2 0x1354100ccdf085e) (w 0x2144231805b08ce 0x13e41f3842f0d2e 0x202408d88070c2a 0x8ac3ff80e30152)) (q (w 0x14c2b8888e8237 0x49c3f683f10852 0x46c1ca87eb01d2 0x2a4404829f01c6) (w 0x2012029c22b0ffe 0x13e408d805300f2 0x99c0b5405381fa 0x1d94405816d05c6))))))) (q (q (q (q (q (q (w 0x2a41ca80e3100a 0x208a08dc22b01fa 0x99c0fc8881028a 0x202407e839505c2) (w 0x38c3b2880b0152 0x1afc0c886ee8417 0x1d3c0478c6f0192 0x7e41ca85170152)) (q (w 0x23e07187651016 0x1b4064cd3d100d 0x1d944058239011e 0x9ac1fa82ad05be) (w 0x3f41fb81270fda 0x1fa4029811b072a 0x1ffc07180a91012 0x514112408f8456))) (q (q (w 0x1fa4029808f1046 0x8ac3ff811b0276 0x1d9440580a91012 0x1cbc064408f81c6) (w 0x46c3f48053011e 0x2a4404822b0ffe 0x5b4101820a80a7 0xfdc07e8053020e)) (q (w 0x292047c39507e2 0x1ccc0b681bb038a 0x13a43dc88068193 0x41c3f5808f100a) (w 0x49c3f680530026 0x202407e822b0ffe 0xe541f883f70152 0x23e0d0800680a7)))) (q (q (q (w 0x35a054cae312b9 0x8340c580e381d2 0x1a94009895d000e 0x8d406c4107840a) (w 0x67c01388f50237 0x23d2093c18b01d2 0x49c69e820d02da 0x1f1c00c8205020e)) (q (w 0x5442985270762 0x73c0ba817100ae 0x257409a801d122e 0x154c352892b0026) (w 0x10bc02f8cbc8033 0x5c1a040418082 0xdc200bc0f502e6 0x32f41f584ad0bf2))) (q (q (w 0x245c00b894712d6 0x2e421b405f8be6 0x26744ae89650bda 0xedc44a805f041a) (w 0x5c1e8896b0f5a 0x1a2202fc235122e 0x4c2568415032e 0x1044ae83eb1256)) (q (w 0xabc1038211197a 0x1a944a3896b122e 0x17c65a4107840a 0x14944c18017020e) (w 0x251c2ad85270aae 0x7fc2e2843680bf 0x10bc4ae892b0026 0x17c1228249041a))))) (q (q (q (q (w 0x155c28e855b0d4a 0x149c48b876f0f3e 0x3844a38983002e 0xcf202fc0f110ee) (w 0xcfa083c9471306 0x251c4c1810700be 0x41e0cf823080bf 0x49e002857502a9)) (q (w 0x55604380e90901 0x6460e8819f155d 0x1a840c5818d0de5 0xa410d41978a16) (w 0xa632084cf0586 0x239c476897f11c5 0x142c35080288377 0x5d40e38d8c8053))) (q (q (w 0x1ec6a641ff8266 0x6540ad80528417 0x3bc02941959aa6 0x25442b4195832a) (w 0x40308968844b 0x32ba000c7a1027e 0x1aa030c5b70b82 0x5a41b0413f805a)) (q (w 0x2df4028422b83b2 0xc941a040519af6 0xfc0b9423181ca 0xf24116403b8076) (w 0x17bc069403f8316 0x1d8c012895081a7 0x123a0b9c09912a6 0x36546dd82350e32)))) (q (q (q (w 0x2922116c3c90e66 0x1c643a48dbb02f2 0x199211cc7050e2e 0x3652122c4490392) (w 0x18ea124c15b03b2 0x33c069424f8132 0x111c13140cf8256 0xe4468680eb13c2)) (q (w 0x7d417c82a90bde 0x33c1f281090582 0x3a444c81ed01ae 0x94398802b010e) (w 0x33e01c818b13aa 0x2fb2069cc4f04c5 0x27b403540eb97c2 0x1ae2948375000a))) (q (q (w 0x142948039027d 0x1cc0be82328213 0x1d4015812703da 0xd840d9812e80e7) (w 0x4fe14e86470666 0x247a0b9c55302e5 0x2b8c56a894900ea 0x2caa0fac01d125e)) (q (w 0x93c0c980e9024e 0x29ec01c80870aea 0x2b740fa41278492 0x36ec6ca8719046a) (w 0x5cc4a587330792 0x247c03e8afa8327 0x23a45fa894900ea 0x7449781290326)))))) (q (q (q (q (q (w 0x154c04c89530056 0x154c04c843c80eb 0x8e60bf823880fb 0xadc3b083e515da) (w 0x7d435a807d12a2 0xdd4399801d125e 0x267447481930792 0x252c2a9809900ea)) (q (w 0x247a0fac02b02e6 0x146c4d2812d12fe 0x54440581f5046a 0xdd41e4819302b6) (w 0x24bc03a899d11d2 0x5cc4a5802b003a 0x92c35a8a6e80eb 0x49c094891f085e))) (q (q (w 0x252c2a983c91b2a 0x24bc03a803902e6 0x3a4039412d803a 0x1ce01c8087049e) (w 0x5460b9897f1295 0xe44a8818b13a9 0x51c444876302b7 0x23a4039891f02a2)) (q (w 0x254c00e892f025a 0x1d40b985530132 0x81419e4073846a 0x3a447480d70642) (w 0x24bc12781270316 0x154c48f8087003a 0x1d401c81730056 0x8145c0833c824f)))) (q (q (q (w 0x49c217807301ae 0x1d401c81731296 0x2bc44a4412d8056 0x252c0938073031a) (w 0x542039c07502e6 0x14c05988e9028e 0x1cc096802d00f6 0x1d436a815b1112)) (q (w 0x1f44a8818b024e 0x1ccc3ec407380ea 0x1f6193805280eb 0x11f2093c013123d) (w 0x254a096c4830aba 0x51e4a887630caa 0x1d8c4a985f50131 0x15a42a5415192a2))) (q (q (w 0x24bc294872508e6 0xcfc43580e101fe 0x2640d883210756 0x5444a8876312a6) (w 0x3334575803082a3 0x1cc40a888e90792 0x25443b189530132 0x4a44fb4151828e)) (q (w 0x21ac0788cbb067e 0x33345f782ed0756 0x17dc44487310792 0x19220adc0990362) (w 0x56c47481331976 0x51c0d881511096 0x254c04c85f71112 0x2620a3c9510ec6))))) (q (q (q (q (w 0x77204cc14708a2 0x1ec11a818b0072 0x4a4485835b133a 0x3aa0a8c02b0642) (w 0x77c5fa80cf0212 0x1c1439481371292 0x17bc6238d0d1896 0x1cc401285290ad2)) (q (w 0x50c00140cf8056 0xe44b0899d1aa2 0xf342fb83e51112 0x3b443581df0616) (w 0x33c49780ff021a 0x38400d820502a2 0x25341908c3f067a 0x5bc2a980251296))) (q (q (w 0x28d404d40038056 0x8b40868949125e 0xf242ea802b067e 0xb246dd831f06ea) (w 0x17bc2fa83e50582 0xccc09b82df025e 0x57c1e48dbb0e32 0x252c00188e906ea)) (q (w 0x1dfa001c731004a 0x194432782cd09b2 0x67c11a81df040e 0x16c44ec836b10d6) (w 0x23f41a1831f0dfa 0x240c07c8979067e 0x29b200dc3c9129a 0x4c480891f05aa)))) (q (q (q (w 0x194432789490076 0x67c11a820d040e 0xc7c37e89d906d6 0x2534481833f0686) (w 0xee1e480251296 0x1f8c2b3841b18dd 0x343453585cf1896 0x1d244d885f50366)) (q (w 0xc2c09b86c70e0a 0x384078886b03be 0x6c49785290076 0xf2439880251296) (w 0x15c5b7882a8037 0x5c415381c5039a 0x343408c892f01f2 0x4dc3a485f50abe))) (q (q (w 0x32ec43581df0616 0x5a40b3880b1112 0x1cc400d812902c6 0x6ca00dc0031096) (w 0x4f40e28129167e 0x90c05282e3044e 0x1cc436a801b00f2 0x72a00dc0031096)) (q (w 0x2bc4a486ef040a 0x20ac0d0818d0a1e 0x159c48f826d00d2 0x3841b7892f1492) (w 0x34345a6817514d6 0x71c38287170266 0x1b1c44485ef0bea 0x17dc16f886b026e)))))))) (q (q (q (q (q (q (q (w 0x252c0e08237044e 0x6c4748731004a 0x26e4a980031096 0x6345de82111291) (w 0x2804535899d076e 0x17d44448d0d0266 0x4dc36385f70e92 0x21ac0ef82cd0616)) (q (w 0x30a450880e501ea 0x23a404d8c3f0642 0x240c001884b0036 0x944a58953129a) (w 0x1d0411340038e62 0x1d4c4358c290486 0x4c69e818b01d2 0x252c14f842f123e))) (q (q (w 0x212c00e892f004a 0x6cc09e401b80e6 0x247a04dc243044e 0xcf4217820501c6) (w 0x5d44c1855b00ae 0x67c0c5813f0252 0x1cc42580251296 0x302c094803a814b)) (q (w 0x2941d3886b01e2 0x24bc01f81c50136 0x1ccc039884b003a 0xc49d801b11d2) (w 0x252201fc099028e 0x156c6bf842f024e 0x1c5c12b40a59306 0x77c3638137159e)))) (q (q (q (w 0x3c41c4886b0b9e 0x4d401d888901c2 0x7449780a50252 0x212c012894b0e66) (w 0x25fa01dc93b00e6 0xfc01d80790406 0xc49d801b11d2 0x1b5404c80251296)) (q (w 0x169c3b94003828e 0x4b200dc20d01fe 0x7a012c0e900fe 0x3201dc09508a2) (w 0x34403b403f8bde 0x131c350847d12ba 0x7437086e3007e 0x1a9400289d308b2))) (q (q (w 0x3a2039c00b0a6e 0x1a84535895d01a2 0x7403985ef001a 0x1ce22c85370d4a) (w 0x14d201fcb69007d 0x1bba03fc25b089e 0x3a44b2895d1172 0x29ac01f80cb0a0e)) (q (w 0x190204cc5ef001a 0x31bc052c6a11506 0x215a067ca6b0436 0x6341268b1b1a7e) (w 0x29ac04c807f019e 0x1c1438a85f5001a 0xc2c36381370bde 0x6940ef8d8d074e))))) (q (q (q (q (w 0x14dc3528731000a 0x1fe00187650076 0x66c2c080ad0055 0x6d417a80f70096) (w 0x1cc41e686c7026e 0x12e0c585370d4a 0x33e1e4819f0455 0x16402580ad044d)) (q (w 0xce2025c53710ee 0x6740e485ef029e 0x1cc40c5804b0d7e 0xba025c5370d4a) (w 0x744ae801b019a 0x2a9c05681028037 0x14dc02c892b0096 0x274062404b90ee))) (q (q (w 0x4cc11e85ef112a 0x3cc0ea817111ea 0x2594056802f0412 0x14dc352801b135a) (w 0x8d435a80a88037 0x35c0f686ed0066 0x1dc01781a100e6 0xfc4b280cf11ea)) (q (w 0x1a94074818b1132 0x12c00d80ad0a6e 0x14dc03f805910ee 0x6e001803b0eca) (w 0x81401c80c310ad 0x1ff201fc02703da 0x26435d801f0282 0x2bbc35a82db09b2)))) (q (q (q (w 0xfc11a80a914a2 0xd448b8321159a 0x3a444c807708b2 0x41a01fc95d0316) (w 0x12e03b80e903b2 0x62c01f875310ed 0xfe02588f501d2 0x12e07486bf0489)) (q (w 0x274c2b3804f17d9 0x68404781ed0e62 0x1dc0258965007e 0x14005801301d2) (w 0x61406b403f8316 0x12e0da8047025e 0x7b402b802102e9 0x1cc430d82ad0096))) (q (q (w 0x76a025c02f0a52 0x12c01980d7008e 0x23c47a82e1038a 0x24e417e82090342) (w 0x15a406a40338316 0x8d40da80d314a2 0x11e47a85290e62 0x12e419826d1731)) (q (w 0x7b4016806f10ae 0x191406788f5008e 0x7b408d8894809f 0xa7c112802d13aa) (w 0x76407781ec805b 0x10bc01688f50792 0xb649c804f003e 0x814013806f0095)))))) (q (q (q (q (q (w 0x118c00f80471422 0xe40cf885711ea 0x19140c58033005a 0x1d9c49c803f1256) (w 0xee415e402d8eca 0x2e640e78b4d1402 0x284400f82130422 0x215c47a832108c6)) (q (w 0x245c0d08039033e 0x1d9c01f892b12d6 0x8440a540338eca 0x280450880e5076e) (w 0x11e099896b122e 0xfe42308b130a9d 0x21dc5ad8799042a 0x11c17e82e103de))) (q (q (w 0x5d407080151066 0x73c0998b4d04da 0x5630a8939122e 0x5442b85690211) (w 0xd429480cf11ea 0xb0411940159272 0xf240ec80ef03ba 0x23c21780e711ea)) (q (w 0x62c0028015003e 0x257449c803f1256 0x3c436d8832802b 0x215c43b81c503d2) (w 0x27540df808f07ca 0x5444a8b99079e 0xb40c6895d0066 0x24e401f892b0316)))) (q (q (q (w 0x9a00ac7650ece 0x1bb465282c50092 0x26b40ce81c9069a 0x62c00a89650d7e) (w 0x1d1c00f40158eca 0x137c44a89bf0bde 0x23d43b083b5079e 0x351c4488a6b0e2a)) (q (w 0xba439786bf0536 0x23d458b8cb4804f 0x3262016c3b50792 0x2aec47a8b17046a) (w 0x1d242fd84e104ba 0x7c0168d5b0e2a 0x332016c1b90d7e 0x313c2b4885714b6))) (q (q (w 0x14a42a9895d046a 0x4cc2b488568067 0x12fc25e80850a8e 0x26fc35486ef0806) (w 0x4ac47a82af0bea 0x1c1c30983b50792 0x17bc01986671576 0x25ac0168529089e)) (q (w 0x2574174872f0d7e 0x9c337892b135a 0xce5fa8102805b 0x5bc4d5857f07d9) (w 0x1c6431188f50066 0x7c6ad87050e2e 0xb444a8b99079e 0x2574013866f1256))))) (q (q (q (q (w 0x24e400286bf135a 0x2fd469e802e804f 0x1dac1918198805b 0x1f745c687ef0a46) (w 0x8b442b823100a2 0x30840068b91095a 0x8242f98165041a 0xd448b802d11ea)) (q (w 0x8c2c48a44805f 0x10bc3f287d10c02 0xdd44e88a528047 0x8c11281e7060a) (w 0x17cc0b2800d095a 0x17e43b287330412 0x2ab447a403f879e 0x2574009892b007e))) (q (q (w 0x2e642fc801f005e 0x24e448b8767112a 0x3652017c0150eca 0x39c47a80bf135e) (w 0x7c525842f044a 0x28d42e780da807f 0x21dc2f785f5001a 0x24e453b80e101e2)) (q (w 0x2d3c47a404992ba 0x73c03480490412 0x8bc37740499256 0x184c35a8117031e) (w 0x2ec3508c4b0a8e 0x3451a842916aa 0x17bc623856311ea 0x215c2b4815d00d6)))) (q (q (q (w 0x1cc429480490206 0x1ca4009892b007e 0x24e4002800b12ba 0x23d2024c02712ca) (w 0x215c2b4806b17ea 0x1fdc3ee404b8206 0x162411883b100a2 0x30841068b91096e)) (q (w 0x154c02580cd039e 0x187449c8035122e 0x23d405f822c806b 0xfc00c802d044a) (w 0xbc0248035003e 0x6c00a802712ca 0x1d943b3800b000a 0x35fa002c0030076))) (q (q (w 0x302005c22d0452 0x2574009892b085e 0x2e45e88f50016 0x55c18281fb1b29) (w 0x24ac009895c802b 0x5447a8aad005a 0x2e322800b112a 0x19bc1a682c90dd9)) (q (w 0x5617486bf0026 0xf94576823913b1 0xdd405e8d5b06be 0xcc47a83c91122) (w 0xba400a80a112ba 0x40c00589650d7e 0x89a005c939044a 0x357c11a825914b6))))))) (q (q (q (q (q (q (w 0x17e40988a48802b 0x4ec4d5811501c2 0x1c643a4801511ea 0x356c38287150e2e) (w 0x564ae86bf08b2 0xf241e78b170229 0x11642bf80a1002a 0xb2c100401582de)) (q (w 0x245c4ae86150806 0x8c064401b80d2 0x6c30e872900d2 0x17e42f98371095a) (w 0x13a452588f5112a 0x24e448b801512ca 0x143b3801f0016 0x5600187650076))) (q (q (w 0x2e3429183231a45 0x2e44118805116a2 0xdc41068c21095a 0x23d42fc85f300f2) (w 0x64016823f112a 0x24ac009895d122e 0x6f447a401b9272 0x19bc0f088910a2a)) (q (w 0x6c4b286bf16d2 0x2c00a892b0026 0x24e40028767003e 0x2e00187650076) (w 0x2da400ac5ef06e1 0x12dc64e81a88037 0x3341068c211722 0x8b2011c95d0aa6)))) (q (q (q (w 0x215c5fa88f502be 0x6c4b280230206 0x24ac00985f512ba 0x4a44ce401b9272) (w 0xa842b488f501d6 0x259422c810310ae 0x2e640dc81c28047 0x9e398802308b2)) (q (w 0xfe420d8c2112b9 0x4dc0fd836a805b 0xb43f182b10e16 0x17bc43b83710b9e) (w 0x38417180f10bea 0x73c08a81770252 0xf244b28731112a 0x1a401388f50146))) (q (q (w 0x8e22c87310046 0x83442b82351711 0x25741718dbb1362 0xf246ad87190272) (w 0x8d452d40278d7e 0x158442b8abb020a 0x4e44ae802702be 0x9e35f85530792)) (q (w 0xb608e8bf512b9 0x215c0eb85f50012 0x2e6409481130206 0x311c0168370805f) (w 0x14a408188570ad2 0xce0998112805b 0x23d45cc802f005a 0x6c01185ef004e))))) (q (q (q (q (w 0x1d9400587311272 0x2e00280030076 0x4dc3b086bf03f5 0xc40af8dbb0e32) (w 0x23e200dc7310792 0x29ac334895d1636 0x1c542fa85a906e2 0x1afc2f782e91ab6)) (q (w 0x13ca011c5370d4a 0xa141d8862b0976 0x284c08080ed0476 0x2c6c495820d1146) (w 0x7c405c804312ba 0xed409583cd055e 0x40c48b86bf0046 0x1a9442b801b11ea))) (q (q (w 0x19c41940238a6e 0x1bbc102850f04e2 0x32c35080a51256 0x1c1438a85f506e2) (w 0x1cc415b85ef0ec2 0xb60ef8876804f 0x1b1c32786fb1436 0x25741da80270d6a)) (q (w 0x259411e8bf51426 0x215c00d88f50046 0x6e29b86a50206 0x259411e80211a39) (w 0x332010c6b50d7e 0x24ac33a8b4d06b2 0xdc401981cf14d6 0xadc2f785f51732)))) (q (q (q (w 0x1a94398801d0042 0x52010c16f0a6e 0x20cc18d80cb1132 0x257200ac6750f9e) (w 0x1e407c801517aa 0x5629b86a508b2 0x3e40bb81cf1731 0x8e03485370d4a)) (q (w 0x24ac0118aa71b19 0x6c01088f5002a 0xec3b287670016 0xdc2005c0050006) (w 0x6742f78a6b0bea 0x56352818b0d7e 0x1a4c350868312b9 0x255c113401b9256))) (q (q (w 0x143c419812100ca 0x29ac363801b0de6 0x24ac2f785f506e2 0x544b286a50316) (w 0x294a010c16f0a6e 0x9447a8b83033e 0x225426381cf169a 0x6bc28385f70de6)) (q (w 0x1a92011c7310316 0x8a012c5370bde 0x941b88a6b0d8e 0x226429b86a501f2) (w 0x29ac1b840238316 0x8c11386c70bde 0x1a940c580211132 0x1b1c11340218a6e)))))) (q (q (q (q (q (w 0x20cc28786ef0047 0x17d41b8801b16e6 0x17bc49589650316 0x2c6c69f85370d4a) (w 0x54010818d01d2 0x11c5a640158a6e 0x2e645088213039e 0x1d944958463003e)) (q (w 0x4a452e833e8037 0x92a010cafd01e2 0x21da012c6c70366 0x9439981df0042) (w 0x23d4010c3c9033e 0x3a44ae89650036 0x6e3b2818d033a 0x2612012c76500e1))) (q (q (w 0x9e01088f5076a 0xb63638afd0059 0x356c4b284630031 0x17bc3a48895003e) (w 0x29ac26f83710be6 0x62c013802d0de2 0x23d4012802111ea 0xec005801b0042)) (q (w 0x1f200cc0030eca 0x29240d181ab0abe 0x17dc09b85ef015e 0x14a40e08237016e) (w 0x4440d0808f0e62 0x5449c801905fa 0xec00580050eca 0x75c07540158006)))) (q (q (q (w 0x10bc00f87310ad2 0x1ec0408d0708ce 0x1d94495896500ae 0xa84543801e8033) (w 0x640ee823504c6 0x67407489651256 0x62c126803905f2 0x1afc00c401b8eca)) (q (w 0x6c06b86ed010e 0x8601c818b0592 0x1ec0bd80df00a5 0xe4400d80d70302) (w 0x4ac09783e50726 0x93401c82f90042 0x284447a401b8316 0x8610281d300ea))) (q (q (w 0x5fc0bc82170a91 0x56409f8b710d8a 0x275405988910542 0x7b2012c18b0072) (w 0xf94012801904c6 0x2884053812f0042 0x62c126803905f2 0x215c00d82c10256)) (q (w 0x1400580150206 0x6600187650076 0x8cc438836716d9 0x640098575010e) (w 0x6c160812f0042 0x93401c82f9000a 0x40c005818b10ae 0xec0018765002a))))) (q (q (q (q (w 0x9340568876800b 0x1449c80590316 0x540818857049a 0x1d9401d800b0316) (w 0x195468840058006 0x1b4a005c003000a 0x33340cf813f0546 0x5c447981291396)) (q (w 0x3e40058b4d14ee 0x17dc44981cf0122 0x143b38d11007a 0x344442a81b10006) (w 0x2e00280030ece 0xeac43a85a7043d 0x2b200ac02b12b6 0x174c3ad88750b32))) (q (q (w 0x1c8c2f781b70d56 0xf43a28091002a 0x14005802b1a22 0xf42fa80030ece) (w 0x2e00180051a22 0x78c2f780451311 0x157c02a40158802 0x272c1d4813f03c6)) (q (w 0x67c00a85290e8a 0x131c1cd81fc8033 0x1d140d88a691312 0x17d40f1401b8e4a) (w 0x6e29487310036 0x78c10681cb1311 0x6c15289cb0032 0x19544b1861b0e42)))) (q (q (q (w 0x1c94294801512b6 0x1d14398800b126e 0x1d9c0028d11007a 0x162f280038006) (w 0x802005c095003e 0x1a5c428846709a6 0x5630a842f00b6 0x6600583490121)) (q (w 0x7c352801d018d 0x7e401b401b8016 0x9600587a68043 0x9e00185e50035) (w 0x10bc2f68b170ab5 0x2c2f2801f12ca 0x17b457f402d8006 0xb43b189631566))) (q (q (w 0x6400185e5003e 0x82c0598194805b 0x67c1e4857303ee 0x20cc0c483e4805f) (w 0x21dc36f814d1326 0xc600580030bfa 0xc7c37f86bd1569 0x1d8c4b18875131a)) (q (w 0x67c08583c90062 0x9404d87330006 0x7c3998003005e 0x65402e81b6805f) (w 0xdd40fb80b30bd2 0xc62ef83c90ae6 0x257430982050481 0x1b744ca864d1af6))))))))) (q (q (q (q (q (q (q (w 0x1f443f283f90db2 0x2c4b78965085e 0x156c09a88928067 0x1d8c4b18ab30bda) (w 0x94110801f0066 0xc2f2802f0062 0xb600c8027005a 0xcfc15580e10115)) (q (w 0x17a42ef81b70b82 0x52402f402f8ae6 0x4ec5288d3905ae 0xc840178033804a) (w 0x9c005800311ea 0xd600c8005003e 0xc4798321005d 0x149c020855a805f))) (q (q (w 0x4ec69c8a5105ae 0x1f6c013802f004a 0x23cc00c8005003e 0x224a017c0350ec6) (w 0x9400c85ed04da 0x68401088310056 0x1c3b188f30006 0x2c002802f0342)) (q (w 0x19c0b08274800f 0x2be441980830772 0x2c5c44a8cb50f0a 0x25ac15585ed0a1a) (w 0xc2e0800b11ea 0x17a42ef81b70066 0x7c001800b11ea 0xee421589ce8043)))) (q (q (q (w 0x32d42ad85570106 0x1f6c2f68ad31126 0xc25688f312ce 0x23cc190896107f6) (w 0x1400f80210ec6 0x1c00180270032 0x1a40ff88be8043 0xc003800b11ea)) (q (w 0x8401580250032 0xce2f48218805f 0x5142a784fb157d 0x224c215851d0a4a) (w 0x17042f6855b0aae 0x259c2fe8033095a 0x23cc09d89ab01c2 0x179400f802f0ec6))) (q (q (w 0x84135802b004a 0x6400187db000e 0x18244da4007804e 0x5f40b583e506d2) (w 0xccc09785ed0bca 0xf540858361066a 0x1cbc0cf81d10322 0x861e480330062)) (q (w 0x1f0c0008bdd131d 0x25ac2f688950003 0x12b41a8800b0006 0x224a017c069184a) (w 0x1d8c4b385ed0002 0x840348c25005e 0x9425683510c8a 0x179400f80190062))))) (q (q (q (q (w 0x9c003802d0066 0xf5411340018006 0xb4003800102da 0x1e01c8ab68003) (w 0x24007800d01f9 0x8621782ce8033 0x7c0918097003a 0x40c58007000a)) (q (w 0x1e001809f0006 0x7c04b801d041d 0x1c1da83cf0bca 0x30a443740078006) (w 0x69c400402d909e 0x48c04b801d0642 0xc0038005003e 0x74010891a800f))) (q (q (w 0x1400f8123012e 0x62003c0070056 0x1e0c010c5df0bd2 0xbe2b9802b03ee) (w 0x65c00cc5df0031 0x238c476801511d6 0x1f6c36a88f5107e 0x1c017801f0bd2)) (q (w 0x14001800b0002 0x8601080028067 0x2494422801707d5 0x156c2ab842f0a4a) (w 0x5e25683210f0a 0x20b43a981ad16dd 0x22340f9826d07ca 0x5c491884f005a)))) (q (q (q (w 0x840cb85ed030e 0x1400f818b0066 0xc0008007005e 0x8652781ba802f) (w 0x1400f8d1f1a72 0x20b2016c3cf076a 0x248c427888d016a 0xbc01680168067)) (q (w 0x5e0018001000e 0x860f58021107d 0x151c3888717026d 0x182465786ef098e) (w 0x89c36385df0c16 0xb62f4826b00c2 0x155c456851d1895 0xcc23185df0c12))) (q (q (w 0x17a4135817101c2 0x7ac0c381f9038a 0xf94010802d0006 0x4003802f0316) (w 0x5c0d0801f0006 0x5e00b804d000a 0x15cc0fb87830031 0x17b4527855a8033)) (q (w 0x20fc47188ed085e 0x7c00080070032 0x792010c0050006 0x248c427888d0106) (w 0x17b40c3899d12be 0x42f480190042 0xc002801f000e 0x1f0c0494021802e)))))) (q (q (q (q (q (w 0x17b443f8a4f028a 0x1f443f284af09a6 0x238c476842f002a 0x17f447788f5107e) (w 0x1f6c00086d50016 0x5c00180070a6e 0x1400f80210056 0x25f42f68186800f)) (q (w 0x213c422823d085e 0x22f4441402f8006 0x8dc437403589d2 0x22340348175038e) (w 0x4ec2f680351246 0x5c0018007005e 0x1400f80210056 0x340048052800f))) (q (q (w 0x29ac2808009801e 0x177c0ce818b0536 0x2fd4498400d8d7e 0x7c16c8097003a) (w 0x1c00685e90bca 0x1bba007c0030002 0x2400bc50b0d52 0x9b4507808c8043)) (q (w 0x246c44288470996 0xb7c285801d0dde 0x2400f80970afa 0x17a42f685e50e96) (w 0x1c35f85df014e 0x3c01580030002 0xc542f48020801f 0x177c00780218256)))) (q (q (q (w 0x400386bf0006 0xf941118246801f 0x131c2a785470c12 0x170428582ab0dde) (w 0x1c5c3a5800905be 0x177c05385e90e0a 0x22017c00d0d7e 0x8401740358bd2)) (q (w 0x1c2ef86bf001e 0x294a003c0010006 0xbe418a842f148e 0xbfc1f2801f0246) (w 0x2c1ba81f70bca 0xf2439986d50112 0x3e0008003000e 0x24c435085a10ddd))) (q (q (w 0x7447d8847002a 0x179400f86a50246 0x1b5404483510016 0x177c2f480090a16) (w 0x3c0008003000e 0x48c2d082b6801f 0x22400785e5003e 0x400387330daa)) (q (w 0x1a84637400f8006 0xb7c3638a6b0dde 0x1ccc0e0809b044e 0x213c19b884c802b) (w 0x5d403288168043 0xccc010c0211816 0x2c09f82a90252 0x1ccc1e4819f003e))))) (q (q (q (q (w 0xbe00181f9038a 0xde19a81251369 0xdc4ec81290041 0x1aa416384cf083a) (w 0x142c36a8089005e 0x71439982ff003e 0x67c0cb860903f2 0x17a400485c10032)) (q (w 0xf9400185df0792 0x5400785e5033e 0x177c2f480090a16 0xc00383c90002) (w 0x170420d80288043 0x213a014c7150e0a 0x1b1c23881df162a 0xa4637402f8d6a))) (q (q (w 0x84017876114d6 0x642f686d50112 0x5400785e5003e 0x177c2f480090a16) (w 0x1c1e487330002 0x4a401940218006 0x9cc11a847106d6 0xadc40a83330d6a)) (q (w 0xbdc0c5831b05be 0x642f6801f0042 0x22400a800f0bca 0x2428587330daa) (w 0x1c2ef83c90bd2 0x357a007c0010006 0xba400b821d04b2 0x1c5438b8719003e)))) (q (q (q (w 0x1afc0538acf0bca 0x177c2f48009001e 0x400180070792 0x6c01880248003) (w 0x116400180890daa 0x2ac0aa40078002 0x144403680e90aee 0x7c00e801b108e)) (q (w 0x3e00180010bca 0x82c6a982b50021 0x47c2b880870072 0x1fe2008c0010006) (w 0x94074818b0bbe 0xc007811f0022 0x60c442400f8002 0x25c03685ed0246))) (q (q (w 0x1c00f801d0036 0xc00780010bca 0x47c2ef8034800f 0x40018007001f) (w 0x1bc436381de800f 0xc2f2801b0a22 0x17b405840118002 0x22404b813b0022)) (q (w 0x6c36a80e90316 0x7c003801d08b2 0x4600080030bca 0x25a004c5df0011) (w 0x1b4044812301f6 0x3c00d80110daa 0xc2f2801f000e 0x2c2003c00108b2))))))) (q (q (q (q (w 0x7c06e810f003a 0x9c36a80890bca 0x7ac0f9800108b2 0x46001800703ee) (w 0x1d8c44a86df10ed 0x11640058091004a 0x1c0fb81eb03e6 0xc00085e5003e)) (q (w 0x32842078008802b 0x3a40c588990de2 0x15c400a851100da 0x400180110bca) (w 0x20fc212887e8013 0x5e4ce884e8023 0x5c07d8c0b10dd 0x1b40448011030e))) (q (q (w 0x179400a801f0daa 0x71400084590012 0x1c0fb81eb03e6 0x8c37840078006) (w 0x9c28880e90316 0x2600380010006 0x740368d3d1265 0x1400f80dd012e)) (q (w 0x2401386d50112 0xac00084590006 0x103c0a94005800e 0x4c2b8800d1942) (w 0x62c60085110de2 0x23c3b1809101d2 0x2c00180050bca 0x260008459000e)))) (q (q (q (w 0x264c41981351459 0x17f404880250ec6 0x1c01584590016 0x2400085e5003e) (w 0x2e00181f9038a 0x20fc41083ad1459 0x7c003802b0bfa 0x7e40e280090bca)) (q (w 0x116400186d50112 0x7a006c0010016 0x3411e85e501b2 0xc0008005001e) (w 0xac01640118012 0x14007800b000e 0x3c1f180030002 0x4e0008003000a))) (q (w 0x18c41680111031 0x340c3801302ea 0x179400f80070056 0x7e40f581c50012) (w 0x40028003001e 0xc007800b00da 0x50002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h60 h64 h81 h94 h96 h111 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z847 1) 21),Z1727,(R u64 Z2455 64)⟩,⟨⟨Z184,Z3968,Z184,Z184⟩,Z1027,Z1869,(R Z2698 u124 124)⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,Z1201,Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z602,(R Z1444 u124 124),(R Z2275 u124 124),Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3902,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,Z1758,Z2551⟩,⟨⟨(R Z297 u69 69),Z4001,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2791⟩,⟨⟨Z504,Z4106,Z504,Z504⟩,(R u57 Z1239 57),(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨Z657,(R u96 (R u94 Z1537 94) 96),Z2336,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,Z954,Z1797,Z2592⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1934 101),Z2838⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R (R Z749 u47 47) u143 143),(R u96 Z1582 96),Z2366,Z3632⟩⟩,⟨⟨⟨Z157,Z3947,Z157,Z157⟩,(R Z985 u81 81),Z1831,Z2642⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,(R Z1154 u151 151),(R u111 (R u101 Z1995 101) 111),Z2886⟩,⟨⟨Z550,Z4149,Z550,Z550⟩,Z1388,(R u111 Z2214 111),(R (R u127 Z3259 127) u128 128)⟩,⟨(R Z803 u32 32),(R u96 (R u94 Z1644 94) 96),(R u111 Z2412 111),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,Z1734,(R u111 Z2468 111)⟩,⟨⟨Z188,Z3972,Z188,Z188⟩,Z1036,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,(R u96 Z1216 96),Z2050,(R u121 Z2933 121)⟩,⟨Z609,(R u21 Z1464 21),(R (R Z2299 u47 47) u173 173),Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,Z1765,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z326 u5 5),Z4017,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1901 101),Z2795⟩,⟨⟨Z512,Z4110,Z512,Z512⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u121 Z2980 121)⟩,⟨Z684,(R u96 (R u94 Z1541 94) 96),Z2344,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1801,Z2610⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1938 101),Z2842⟩,⟨⟨Z532,Z4133,Z532,Z532⟩,(R u94 Z1325 94),Z2165,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z779,(R u127 (R u96 Z1586 96) 127),Z2370,Z3644⟩⟩,⟨⟨⟨Z161,Z3951,Z161,Z161⟩,Z992,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2674⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,(R u85 Z1166 85),(R u111 (R u101 Z1999 101) 111),Z2898⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1392,Z2253,(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩,⟨(R u96 Z811 96),(R u37 (R u1 Z1666 1) 37),(R u127 (R u111 Z2416 111) 127),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3888,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z901,Z1750,(R Z2487 u128 128)⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,Z1040,(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z495,Z4093,Z495,Z495⟩,Z1221,Z2054,(R u121 Z2937 121)⟩,⟨Z614,(R u94 (R u85 Z1478 85) 94),(R u101 Z2311 101),Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z932 u81 81),Z1774,Z2579⟩,⟨⟨Z345,Z4022,Z345,Z345⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2803⟩,⟨⟨Z517,Z4116,Z517,Z517⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u94 Z700 94),(R u94 Z1546 94),Z2348,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1812,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z417 1),Z4041,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1131 21),Z1958,(R u127 Z2852 127)⟩,⟨⟨Z541,Z4137,Z541,Z541⟩,Z1341,Z2169,(R u64 Z3161 64)⟩,⟨Z786,Z1591,Z2374,Z3663⟩⟩,⟨⟨⟨Z174,Z3955,Z174,Z174⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1855,Z2680⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,(R u85 Z1170 85),Z2020,(R Z2910 u128 128)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1423,Z2260,Z3321⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),(R u111 Z2421 111),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3897,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,Z1754,(R u121 Z2516 121)⟩,⟨⟨Z286,Z3983,Z286,Z286⟩,(R u21 Z1048 21),(R u101 Z1889 101),Z2771⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R u96 Z1226 96),Z2059,(R u121 Z2941 121)⟩,⟨Z622,(R u96 (R u94 Z1529 94) 96),Z2329,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,Z943,Z1787,Z2588⟩,⟨⟨Z370,Z4026,Z370,Z370⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1912 37),Z2813⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,Z1288,Z2135,(R u121 Z3041 121)⟩,⟨Z724,Z1570,Z2358,Z3560⟩⟩,⟨⟨⟨Z149,Z3940,Z149,Z149⟩,Z980,Z1818,Z2629⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u64 Z2867 64)⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u94 Z3204 94)⟩,⟨Z795,(R u127 Z1599 127),Z2379,Z3670⟩⟩,⟨⟨⟨Z180,Z3961,Z180,Z180⟩,Z1017,Z1865,Z2689⟩,⟨⟨Z475,Z4080,Z475,Z475⟩,Z1188,Z2034,(R u57 Z2925 57)⟩,⟨Z592,(R u96 Z1431 96),(R Z2270 u124 124),Z3327⟩,⟨(R u96 Z823 96),Z1712,(R u127 (R u111 Z2428 111) 127),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),Z1728,(R (R (R Z2457 u44 44) u47 47) u176 176)⟩,⟨⟨Z185,Z3969,Z185,Z185⟩,Z1029,Z1870,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z480,Z4085,Z480,Z480⟩,(R Z1206 u32 32),Z2046,(R u121 Z2930 121)⟩,⟨Z603,Z1447,Z2276,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1760,Z2560⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1895 101),Z2792⟩,⟨⟨Z505,Z4107,Z505,Z505⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨(R Z668 u69 69),(R u96 (R u94 Z1538 94) 96),Z2340,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3927,(R u65 Z115 65),(R u65 Z115 65)⟩,Z956,Z1798,Z2593⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u85 Z1108 85),(R u101 Z1935 101),Z2839⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2147,(R Z3129 u63 63)⟩,⟨(R u111 Z757 111),(R u127 (R u96 Z1583 96) 127),Z2367,Z3633⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,(R Z988 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2644⟩,⟨⟨Z460,Z4053,Z460,Z460⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z2888⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,Z1389,Z2220,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u96 Z806 96),(R u96 (R u94 Z1646 94) 96),(R u111 Z2413 111),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3871,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1735,(R u111 Z2470 111)⟩,⟨⟨Z189,Z3973,Z189,Z189⟩,Z1037,(R u37 Z1876 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z488,Z4090,Z488,Z488⟩,(R u96 Z1217 96),Z2051,(R u121 Z2934 121)⟩,⟨Z611,(R u21 Z1467 21),(R u111 (R u101 Z2304 101) 111),Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,Z1770,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z331,Z4018,Z331,Z331⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z513,Z4112,Z513,Z513⟩,Z1256,(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨Z689,(R u96 (R u94 Z1542 94) 96),Z2345,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,Z1808,Z2613⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u127 Z2849 127)⟩,⟨⟨Z533,Z4134,Z533,Z533⟩,(R u94 Z1326 94),Z2166,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z781,(R u96 Z1587 96),Z2371,Z3649⟩⟩,⟨⟨⟨Z163,Z3952,Z163,Z163⟩,Z995,Z1846,Z2676⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R Z2906 u128 128)⟩,⟨⟨Z560,Z4158,Z560,Z560⟩,Z1393,Z2254,Z3317⟩,⟨(R u96 Z813 96),(R u37 (R u1 Z1672 1) 37),(R u111 Z2417 111),Z3773⟩⟩⟩,⟨⟨⟨⟨Z35,Z3892,Z35,Z35⟩,Z903,Z1751,Z2488⟩,⟨⟨Z261,Z3977,Z261,Z261⟩,Z1041,(R u37 Z1882 37),Z2753⟩,⟨⟨Z496,Z4095,Z496,Z496⟩,(R u96 Z1222 96),Z2055,(R u121 Z2938 121)⟩,⟨Z615,(R u94 (R u85 Z1481 85) 94),(R u111 (R u101 Z2313 101) 111),Z3471⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R Z934 u81 81),Z1775,Z2580⟩,⟨⟨(R Z348 u69 69),Z4023,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z2804⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u94 Z709 94),(R u94 Z1551 94),Z2353,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,Z1813,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1132 21),(R u37 Z1959 37),Z2855⟩,⟨⟨Z542,Z4139,Z542,Z542⟩,Z1355,Z2170,(R u64 Z3172 64)⟩,⟨Z788,(R u127 Z1592 127),Z2375,Z3665⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1858,Z2683⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,(R u85 Z1171 85),Z2023,(R Z2911 u128 128)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1425 96),Z2262,Z3322⟩,⟨(R u96 Z819 96),(R u101 (R u65 Z1698 65) 101),(R u127 (R u111 Z2424 111) 127),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,Z1755,(R Z2537 u81 81)⟩,⟨⟨Z287,Z3985,Z287,Z287⟩,(R u21 Z1049 21),(R u101 Z1890 101),Z2777⟩,⟨⟨Z500,Z4103,Z500,Z500⟩,(R u96 Z1228 96),Z2061,(R u121 Z2942 121)⟩,⟨(R Z640 u5 5),(R u96 (R u94 Z1530 94) 96),Z2330,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,Z944,Z1788,Z2589⟩,⟨⟨Z372,Z4027,Z372,Z372⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R Z2830 u63 63)⟩,⟨⟨Z522,Z4124,Z522,Z522⟩,Z1296,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z735,(R (R Z1575 u32 32) u63 63),Z2359,Z3608⟩⟩,⟨⟨⟨Z150,Z3943,Z150,Z150⟩,Z981,Z1819,Z2630⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u64 Z2874 64)⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R Z3205 u128 128)⟩,⟨(R Z798 u32 32),(R u96 (R u94 Z1634 94) 96),Z2380,Z3689⟩⟩,⟨⟨⟨Z181,Z3963,Z181,Z181⟩,Z1018,Z1866,Z2692⟩,⟨⟨Z476,Z4081,Z476,Z476⟩,Z1189,Z2035,(R u57 Z2926 57)⟩,⟨Z596,(R u96 Z1432 96),(R Z2272 u124 124),Z3328⟩,⟨Z825,Z1723,(R u111 Z2430 111),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1729,(R u111 Z2462 111)⟩,⟨⟨Z186,Z3970,Z186,Z186⟩,Z1031,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z481,Z4086,Z481,Z481⟩,(R u96 Z1213 96),Z2048,(R u121 Z2931 121)⟩,⟨Z604,(R u21 Z1461 21),(R u37 Z2284 37),Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,Z1761,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z300,Z4009,Z300,Z300⟩,(R u85 Z1062 85),(R u101 Z1896 101),Z2793⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨Z671,(R u96 (R u94 Z1539 94) 96),Z2341,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3928,(R u65 Z116 65),(R u65 Z116 65)⟩,Z957,Z1799,Z2594⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u127 Z2840 127)⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,(R u94 Z1319 94),Z2150,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z777,(R u96 Z1584 96),Z2368,Z3635⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,Z989,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2645⟩,⟨⟨Z462,Z4054,Z462,Z462⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z2892⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,Z1390,Z2250,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z808,(R (R u96 Z1657 96) u128 128),(R u127 (R u111 Z2414 111) 127),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3872,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,Z1737,Z2474⟩,⟨⟨Z190,Z3974,Z190,Z190⟩,Z1038,(R u37 Z1878 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z489,Z4091,Z489,Z489⟩,(R u96 Z1219 96),Z2052,(R u121 Z2935 121)⟩,⟨Z612,(R (R Z1470 u30 30) u157 157),(R u101 Z2307 101),Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3911,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,Z1771,Z2574⟩,⟨⟨Z334,Z4020,Z334,Z334⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,Z2797⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨(R (R Z695 u30 30) u142 142),(R u94 Z1544 94),Z2346,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,Z1810,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R u101 Z1941 101),(R u127 Z2850 127)⟩,⟨⟨Z534,Z4135,Z534,Z534⟩,(R u94 Z1333 94),Z2167,(R u121 Z3150 121)⟩,⟨Z782,(R u127 (R u96 Z1588 96) 127),Z2372,Z3651⟩⟩,⟨⟨⟨Z164,Z3953,Z164,Z164⟩,Z1001,Z1848,Z2677⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,(R u85 Z1168 85),Z2011,(R Z2907 u128 128)⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,(R u96 Z1421 96),Z2256,Z3318⟩,⟨(R u96 Z815 96),(R u37 (R u1 Z1677 1) 37),(R u127 (R u111 Z2418 111) 127),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1752,(R u57 Z2490 57)⟩,⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1044 21),(R u37 Z1885 37),Z2765⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R u96 Z1223 96),Z2056,(R u121 Z2939 121)⟩,⟨Z616,(R u94 (R u85 Z1482 85) 94),(R u111 (R u101 Z2316 101) 111),Z3488⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z936,Z1782,Z2583⟩,⟨⟨(R Z352 u69 69),Z4024,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1082 21),(R u37 Z1910 37),Z2806⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u121 Z1277 121),Z2112,(R u121 Z3039 121)⟩,⟨(R u94 Z716 94),Z1553,Z2354,Z3547⟩⟩,⟨⟨⟨Z139,Z3936,Z139,Z139⟩,Z972,Z1814,Z2626⟩,⟨⟨(R u1 Z421 1),Z4043,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z2859⟩,⟨⟨Z543,Z4141,Z543,Z543⟩,Z1358,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z790,(R u127 Z1597 127),Z2377,Z3666⟩⟩,⟨⟨⟨Z176,Z3957,Z176,Z176⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1861,Z2685⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,Z1180,Z2026,(R u57 Z2923 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1426 96),Z2264,Z3323⟩,⟨(R u96 Z820 96),(R u101 (R u65 Z1703 65) 101),(R u127 (R u111 Z2425 111) 127),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,Z1756,Z2541⟩,⟨⟨Z288,Z3997,Z288,Z288⟩,(R u21 Z1050 21),(R u101 Z1891 101),Z2778⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,Z1231,Z2064,(R u121 Z2943 121)⟩,⟨(R Z643 u5 5),(R u94 Z1533 94),Z2333,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z945,Z1791,Z2590⟩,⟨⟨(R Z376 u136 136),Z4028,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1932 101),(R Z2832 u63 63)⟩,⟨⟨Z524,Z4125,Z524,Z524⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R (R Z746 u47 47) u143 143),(R (R Z1577 u32 32) u63 63),Z2361,Z3609⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,Z982,Z1822,Z2639⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u64 Z2879 64)⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u111 Z2201 111),(R u127 (R u111 Z3256 111) 127)⟩,⟨(R Z801 u32 32),(R u96 (R u94 Z1635 94) 96),(R u111 Z2409 111),Z3690⟩⟩,⟨⟨⟨Z182,Z3964,Z182,Z182⟩,Z1019,Z1867,(R Z2694 u124 124)⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,Z1194,Z2042,(R u57 Z2927 57)⟩,⟨Z597,Z1434,(R Z2273 u124 124),Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,Z2435,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1732,(R u111 Z2465 111)⟩,⟨⟨Z187,Z3971,Z187,Z187⟩,Z1035,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z484,Z4087,Z484,Z484⟩,Z1215,Z2049,(R u121 Z2932 121)⟩,⟨Z607,(R u21 Z1462 21),(R u37 Z2285 37),Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1763,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z323 u5 5),Z4013,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1064 85),(R u101 Z1898 101),Z2794⟩,⟨⟨Z510,Z4109,Z510,Z510⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨Z678,(R u96 (R u94 Z1540 94) 96),Z2342,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,Z959,Z1800,Z2606⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1937 101),(R u127 Z2841 127)⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,(R u94 Z1320 94),Z2164,(R u121 Z3137 121)⟩,⟨Z778,(R u96 Z1585 96),Z2369,Z3641⟩⟩,⟨⟨⟨Z160,Z3950,Z160,Z160⟩,Z990,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2646⟩,⟨⟨Z463,Z4055,Z463,Z463⟩,(R u85 Z1159 85),(R u111 (R u101 Z1998 101) 111),Z2895⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1391,Z2251,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u96 Z809 96),Z1659,(R u111 Z2415 111),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3887,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1749,Z2476⟩,⟨⟨Z191,Z3975,Z191,Z191⟩,Z1039,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z492,Z4092,Z492,Z492⟩,Z1220,Z2053,(R u121 Z2936 121)⟩,⟨Z613,(R u94 (R u85 Z1475 85) 94),(R u101 Z2310 101),Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z930 u81 81),Z1773,Z2577⟩,⟨⟨Z336,Z4021,Z336,Z336⟩,Z1076,(R u37 Z1906 37),Z2802⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R (R Z697 u30 30) u142 142),(R u94 Z1545 94),Z2347,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,Z1811,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1130 21),Z1957,Z2851⟩,⟨⟨Z539,Z4136,Z539,Z539⟩,Z1338,Z2168,Z3158⟩,⟨Z784,(R u127 (R u96 Z1589 96) 127),Z2373,Z3661⟩⟩,⟨⟨⟨Z173,Z3954,Z173,Z173⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1854,Z2679⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,(R u85 Z1169 85),Z2016,(R Z2909 u128 128)⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1422,Z2258,Z3319⟩,⟨(R u96 Z817 96),(R u37 (R u1 Z1678 1) 37),(R u127 (R u111 Z2420 111) 127),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3896,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,Z1753,Z2511⟩,⟨⟨(R Z272 u5 5),Z3981,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z498,Z4099,Z498,Z498⟩,(R u96 Z1225 96),Z2057,(R u121 Z2940 121)⟩,⟨Z617,(R u96 (R u94 Z1527 94) 96),(R u111 (R u101 Z2317 101) 111),Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3919,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,Z1785,Z2586⟩,⟨⟨Z360,Z4025,Z360,Z360⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z2812⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,(R Z1282 u81 81),Z2117,(R u121 Z3040 121)⟩,⟨Z719,Z1565,Z2356,Z3559⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z979,Z1817,Z2627⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R u37 Z1962 37),(R u64 Z2861 64)⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R u94 Z3193 94)⟩,⟨Z792,(R u127 Z1598 127),Z2378,Z3668⟩⟩,⟨⟨⟨Z177,Z3959,Z177,Z177⟩,Z1016,Z1862,Z2686⟩,⟨⟨Z474,Z4079,Z474,Z474⟩,Z1182,Z2029,(R u57 Z2924 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1428,Z2267,Z3325⟩,⟨(R u96 Z822 96),(R u101 (R u65 Z1704 65) 101),(R u127 (R u111 Z2427 111) 127),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z1757,Z2547⟩,⟨⟨Z291,Z3999,Z291,Z291⟩,(R u21 Z1057 21),(R u101 Z1892 101),Z2790⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,Z1235,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R Z644 u5 5),(R u94 Z1536 94),Z2335,Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3924,(R u1 Z103 1),(R u1 Z103 1)⟩,Z946,Z1796,Z2591⟩,⟨⟨(R Z377 u136 136),Z4029,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u127 Z2837 127)⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R (R Z748 u47 47) u143 143),(R u96 Z1580 96),Z2362,Z3613⟩⟩,⟨⟨⟨Z156,Z3945,Z156,Z156⟩,(R Z983 u81 81),Z1825,Z2641⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,(R u21 Z1145 21),(R u111 (R u101 Z1986 101) 111),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,Z1378,(R u111 Z2203 111),(R u127 (R u111 Z3257 111) 127)⟩,⟨(R Z802 u32 32),(R u96 (R u94 Z1643 94) 96),(R u127 (R u111 Z2411 111) 127),Z3691⟩⟩,⟨⟨⟨Z183,Z3965,Z183,Z183⟩,Z1023,Z1868,(R Z2697 u124 124)⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,Z1195,Z2043,(R u57 Z2928 57)⟩,⟨Z598,(R u96 Z1437 96),(R Z2274 u124 124),Z3372⟩,⟨(R u21 (R u1 Z842 1) 21),Z1726,(R u64 Z2451 64),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
