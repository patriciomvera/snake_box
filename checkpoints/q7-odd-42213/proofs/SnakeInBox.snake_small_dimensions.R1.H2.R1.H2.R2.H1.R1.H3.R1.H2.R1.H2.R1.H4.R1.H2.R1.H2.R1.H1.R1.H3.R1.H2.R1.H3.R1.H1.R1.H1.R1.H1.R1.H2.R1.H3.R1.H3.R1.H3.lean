import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1562892 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15301640259) (lf 155655) (lf 155655)) (lf 10846892702916925472774) (lf 53331750395921) (lf 1153060609606779068)) (node (lf 110511187435657) (lf 3288719377) (lf 14564384921) (lf 3162411)) (node (lf 99516339658901) (lf 8389107757) (lf 14967038111) (lf 3457393)) (node (lf 51131384569883) (lf 7896134315035445444742) (lf 1957999) (lf 13087522846))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 8855446076609906966672) (lf 17249050849)) (node (lf 927837190414786694) (lf 132503030800529) (lf 14698569883) (lf 3408193)) (node (lf 47830433718279) (lf 516155) (lf 9445746397715736690848) (lf 92368640737296)) (node (lf 88521357615255) (lf 972891882211819716) (lf 13577312605488242360368) (lf 1597603))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 121510330785941) (lf 3416479)) (node (lf 10134659219) (lf 828761849185206420) (lf 123709890977949) (lf 3260747)) (node (lf 963857191810515078) (lf 1630403) (lf 15973531814) (lf 98966247473176)) (node (lf 88521357631633) (lf 6241787981) (lf 1859763) (lf 16912769148))) (node (node (lf 40133852274697) (lf 1433647) (lf 1540282755446259734) (lf 3490073)) (node (lf 29139004497941) (lf 12819341499) (lf 9298167940976811278492) (lf 3277149)) (node (lf 7969822190145161560200) (lf 125908377182341) (lf 68727060930605) (lf 98966515908636)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 16980599003) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1204357) (lf 1204357)) (lf 11745419399) (lf 62128917192721) (lf 17249034463)) (node (lf 1155085) (lf 7583703085) (lf 14564368537) (lf 3326251)) (node (lf 117110136316053) (lf 139100906021045) (lf 193520556818524) (lf 3252619)) (node (lf 10478164998020038557708) (lf 57729259970569) (lf 16175194287) (lf 123155906297886))) (node (node (node (lf 11074183301) (lf 15772319828) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 14698586323) (lf 17249050849)) (node (lf 114908697059465) (lf 12550824083) (lf 53332555817045) (lf 3522881)) (node (lf 5838659591) (lf 12819325087) (lf 130307497435301) (lf 109960827043856)) (node (lf 105014166282391) (lf 972891882211819656) (lf 141303419363537) (lf 14228414548))) (node (node (node (lf 13355835527) (lf 138553766936676) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 119311307415701) (lf 3547567)) (node (lf 10403111059) (lf 170428463366166) (lf 139103322218709) (lf 3457357)) (node (lf 153933305790484) (lf 55530505183301) (lf 57731139051561) (lf 116558433779736)) (node (lf 123705863938193) (lf 14832771277) (lf 1024085) (lf 109962437656616))) (node (node (lf 84122371432583) (lf 3154436111) (lf 118211661586583) (lf 3359007)) (node (lf 46732801155093) (lf 12819325107) (lf 53332690034719) (lf 3440993)) (node (lf 102815008792731) (lf 1630279) (lf 132507057823949) (lf 116558702215196)) (node (lf 125906229469349) (lf 14027448463) (lf 16846119099) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 57727112241161) (lf 123709085573265) (lf 16846282943)) (node (lf 112710479126669) (lf 7583703057) (lf 8265118743802991411352) (lf 3391797)) (node (lf 117110136283269) (lf 139100905971869) (lf 123710025212121) (lf 3391869)) (node (lf 6936696433977169445004) (lf 12101532530700077023240) (lf 1958095) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 125358687682646) (lf 1105927) (lf 1105927)) (lf 385069) (lf 14698569875) (lf 3195139)) (node (lf 6493974569610265067656) (lf 1387141674136010772) (lf 68725987057749) (lf 3342663)) (node (lf 118208171548823) (lf 175926021685296) (lf 129757741613220) (lf 9664552976)) (node (lf 105014031999119) (lf 1679555) (lf 1153054011731837104) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 16913358972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 972894631594852500) (lf 3211535)) (node (lf 7748434236364146507923) (lf 170428463366166) (lf 139103322218653) (lf 3473749)) (node (lf 101715094462613) (lf 125907840344261) (lf 1941739) (lf 10201423896)) (node (lf 303139) (lf 15906480325) (lf 696373) (lf 125355600674856))) (node (node (lf 110511187370119) (lf 12819226791) (lf 972895731106496662) (lf 3211559)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 123710025195735) (lf 3539297)) (node (lf 120407194820755) (lf 118211393167559) (lf 139104127590605) (lf 10469859356)) (node (lf 125906229436549) (lf 16040845519) (lf 141304224768221) (lf 13422362691)))) (node (node (node (node (lf 873787397950718084) (lf 13422649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929608) (lf 132505178546321) (lf 140753462083774)) (node (lf 9961593105863934074886) (lf 132503030849681) (lf 16846135515) (lf 3473719)) (node (lf 47830433718291) (lf 1135011022429913244) (lf 141302345375905) (lf 3383707)) (node (lf 8117414157133615890572) (lf 119311039013063) (lf 1974385) (lf 12080930868))) (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 1531274456545656852) (lf 3293443)) (node (lf 7674638256168252833928) (lf 103916265447573) (lf 68725987057693) (lf 3490121)) (node (lf 711652314142883974) (lf 1597507) (lf 16040648871) (lf 86871619387416)) (node (lf 8191210140627843104910) (lf 1925327) (lf 2056419) (lf 1925283))) (node (node (lf 40133852209159) (lf 15906218149) (lf 52232641372183) (lf 3375385)) (node (lf 46730922074131) (lf 12416524441) (lf 139103053652125) (lf 3424599)) (node (lf 101715631349909) (lf 125907571875973) (lf 1941613) (lf 86871887822876)) (node (lf 1466531) (lf 1695823) (lf 17181638840) (lf 138549740404776))) (node (node (lf 92919001325701) (lf 16040452239) (lf 14564384981) (lf 3424553)) (node (lf 99516339626131) (lf 4094074925) (lf 15101321375) (lf 3309935)) (node (lf 981886983952621714) (lf 13490512007) (lf 9298240007368016167116) (lf 10940039198)) (node (lf 1368103) (lf 53331750412361) (lf 141304224653501) (lf 14362001475))))) (node (node (node (node (node (lf 548871) (lf 15302418532) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 62128917192777) (lf 1139548160517701820)) (node (lf 110512261177481) (lf 7583703087) (lf 15101272277) (lf 3195179)) (node (lf 117108525703317) (lf 8389107741) (lf 14966972575) (lf 3482023)) (node (lf 51131384569877) (lf 1646665) (lf 1648378493627121710) (lf 109961766567966))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 101716705222821) (lf 8855446076609906933904) (lf 2105585)) (node (lf 44533509398537) (lf 797232803100295312) (lf 16846119067) (lf 3440961)) (node (lf 5838675991) (lf 4228341791) (lf 1876195) (lf 98965710602256)) (node (lf 105014166282395) (lf 7969930299079227113608) (lf 13577312604388730732592) (lf 13422362659))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 117112149942421) (lf 3449251)) (node (lf 10403094675) (lf 846776247694688404) (lf 139103053766869) (lf 3293515)) (node (lf 1253401) (lf 1728707) (lf 130857051930790) (lf 10201096216)) (node (lf 123705863954589) (lf 6241755205) (lf 1728691) (lf 98967321215016))) (node (node (lf 40134926016521) (lf 4228259887) (lf 1540282755446259734) (lf 3522841)) (node (lf 46731190542357) (lf 12685107379) (lf 9298167940976408625308) (lf 3318163)) (node (lf 1269787) (lf 7822338331541218279556) (lf 68726792233005) (lf 10469531676)) (node (lf 99517413531813) (lf 14027448519) (lf 16980598971) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 101553310987325458780586000) (lf 17249034431)) (node (lf 9887652997286160605188) (lf 3288670225) (lf 15101272265) (lf 3178801)) (node (lf 99516339626117) (lf 139100906021021) (lf 1585320401457348688) (lf 3449251)) (node (lf 121508719730843) (lf 12101532530700077023300) (lf 16175194319) (lf 125354929586206))) (node (node (node (lf 13221666949) (lf 131955623329876) (lf 13221666949) (lf 13221666949)) (lf 828755251310133384) (lf 14295916691) (lf 17248952545)) (node (lf 114909770817677) (lf 837768498751226002) (lf 68725987057755) (lf 3547567)) (node (lf 87421443301523) (lf 12819226783) (lf 129757741859012) (lf 116557896908816)) (node (lf 105014032031895) (lf 972891882211803272) (lf 141303419347153) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 16107044971) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 121510330671253) (lf 3383707)) (node (lf 12013723795) (lf 20804255782) (lf 123709890928797) (lf 3244369)) (node (lf 1261021641035644936) (lf 55531042054213) (lf 62129453998121) (lf 117657945423896)) (node (lf 1008894837821472912) (lf 15906513101) (lf 1024053) (lf 116559507521576))) (node (node (lf 92918464454791) (lf 11879702695) (lf 122609976533143) (lf 3490079)) (node (lf 29139004465157) (lf 12819325083) (lf 53332690001999) (lf 3473761)) (node (lf 120407194837147) (lf 47834058006599) (lf 132507057823917) (lf 117658213859356)) (node (lf 125905424130181) (lf 14966972615) (lf 2072701) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 117661166649416) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 114912724066449) (lf 140754267521246)) (node (lf 112711552966797) (lf 91882494582086001678942224) (lf 1794139) (lf 3506485)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 123710025179345) (lf 3416479)) (node (lf 8117288054694580748428) (lf 12101532530700077006856) (lf 1958063) (lf 11274616867))) (node (node (node (lf 1006706695) (lf 14362173526) (lf 1006706695) (lf 1006706695)) (lf 876589) (lf 8043744303020015894674) (lf 3227907)) (node (lf 7674566190327676371080) (lf 101716973740197) (lf 53332555767837) (lf 3375433)) (node (lf 118207768879239) (lf 21475344444) (lf 16040878279) (lf 131951059927056)) (node (lf 7010483411371519295630) (lf 1794253) (lf 1085498367919390896) (lf 15301640227))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 990909030104334484) (lf 3457297)) (node (lf 1220629) (lf 101716973658265) (lf 139103053717709) (lf 3539285)) (node (lf 101715631349911) (lf 112713432342661) (lf 1958123) (lf 15771828248)) (node (lf 319523) (lf 13758931085) (lf 17248755897) (lf 11275165736))) (node (node (lf 110512261111943) (lf 11745419407) (lf 999917878962077846) (lf 3227943)) (node (lf 86321931657363) (lf 4094124085) (lf 15101321435) (lf 3309933)) (node (lf 981871590655615122) (lf 13893181639) (lf 139104127590573) (lf 131951865233436)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 141304224768189) (lf 13423370312)))) (node (node (node (node (lf 1409359877) (lf 15772221512) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331913224) (lf 8855446076609906966728) (lf 137454927200446)) (node (lf 87420906365063) (lf 97318390276241) (lf 14832853147) (lf 3506487)) (node (lf 2080579607) (lf 1135011022429847708) (lf 9445746397716005191888) (lf 83572547584016)) (node (lf 1302559) (lf 119311039013061) (lf 13577312605488510992464) (lf 548899))) (node (node (node (lf 2617434119) (lf 125359358771296) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 121510599237843) (lf 3318163)) (node (lf 1204243) (lf 101716973625493) (lf 68725718556701) (lf 3539273)) (node (lf 963857191877664914) (lf 565315) (lf 15973761222) (lf 10200834072)) (node (lf 8191210140627843072142) (lf 1794243) (lf 2056403) (lf 16107044899))) (node (node (lf 22541666164741) (lf 15906349229) (lf 188022797295686) (lf 3408153)) (node (lf 29139004465171) (lf 101716906541208) (lf 9298167940976811344076) (lf 3473751)) (node (lf 119307280490633) (lf 125908377247941) (lf 68727060930661) (lf 10469269532)) (node (lf 1859747) (lf 5436465223) (lf 1769656) (lf 12080144436))) (node (node (lf 110511187370117) (lf 1450033) (lf 119311441764505) (lf 3457321)) (node (lf 117108525670547) (lf 4094074909) (lf 14967070935) (lf 3342703)) (node (lf 1286173) (lf 14430101703) (lf 8855504637150434525356) (lf 92369580261406)) (node (lf 3154452519) (lf 62128917192783) (lf 139104127525053) (lf 14362894422))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876611) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745435815) (lf 53331750363153) (lf 1153060608667254972)) (node (lf 110512261243017) (lf 3288703017) (lf 14564368585) (lf 3244331)) (node (lf 99516071190661) (lf 68723570745373) (lf 8265145767599913156766) (lf 3506545)) (node (lf 10478164998020038606868) (lf 40136939708425) (lf 1974511) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 8855446076609772716176) (lf 2105569)) (node (lf 10035389090457605750792) (lf 12550840499) (lf 9224371956933029675162) (lf 3473729)) (node (lf 5838659603) (lf 516143) (lf 1876069) (lf 9664225296)) (node (lf 122606352326811) (lf 936859236700815496) (lf 141303419363565) (lf 13423108168))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 121510599237829) (lf 3482023)) (node (lf 12013707411) (lf 846777897163456660) (lf 121510733455517) (lf 3342667)) (node (lf 13745439023113) (lf 1859779) (lf 62129454227529) (lf 13087473688)) (node (lf 88521357598865) (lf 100344827939109294114897932) (lf 137454121795762) (lf 11274838056))) (node (node (lf 40134926082057) (lf 3288719375) (lf 119311441748167) (lf 3391773)) (node (lf 29138736029701) (lf 12685107355) (lf 1826911) (lf 3375457)) (node (lf 50029859676187) (lf 8412634141899923931268) (lf 110016824868412175078228012) (lf 13087506460)) (node (lf 125905692598437) (lf 14966989007) (lf 2056411) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 132505178595529) (lf 17248936159)) (node (lf 86321394720901) (lf 7583703081) (lf 15101272217) (lf 3211569)) (node (lf 117108525670533) (lf 103915996946589) (lf 193520556818512) (lf 3187075)) (node (lf 121506840682637) (lf 12101424440460528091144) (lf 16175194287) (lf 10604077086))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 828759099802173576) (lf 14698602707) (lf 3162371)) (node (lf 114909770817673) (lf 1482805) (lf 53332555816989) (lf 3227975)) (node (lf 118207768879251) (lf 105015844126878) (lf 129757741858980) (lf 117657408552976)) (node (lf 122606218076311) (lf 12175328519692063703106) (lf 141303419347121) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 16108052592) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 990910679573217476) (lf 3178761)) (node (lf 12013756563) (lf 20804255766) (lf 139103322218701) (lf 3375445)) (node (lf 153933305790472) (lf 55530236715013) (lf 893035) (lf 123155503644696)) (node (lf 1008894837687255184) (lf 14027432077) (lf 827477) (lf 117659019165736))) (node (node (lf 110510650499207) (lf 12819243183) (lf 999917878962176198) (lf 3522847)) (node (lf 46731190509573) (lf 12550824091) (lf 53332690001951) (lf 3490145)) (node (lf 120407060603027) (lf 47833655336967) (lf 139104396091597) (lf 123155772080156)) (node (lf 99517413499013) (lf 16040714439) (lf 68726792364093) (lf 131953475846196)))) (node (node (node (node (lf 1335443) (lf 123158724870216) (lf 1335443) (lf 1335443)) (lf 10920940892388331929636) (lf 123709085556881) (lf 140754267521214)) (node (lf 918828892453707908) (lf 97318524493969) (lf 14967087323) (lf 3359031)) (node (lf 1237015) (lf 851282596235411612) (lf 123709890961617) (lf 3473789)) (node (lf 8117414157133615939732) (lf 114912455614661) (lf 16040714415) (lf 11275624488))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 1744981) (lf 3252619)) (node (lf 7674638247921714299016) (lf 101716973740181) (lf 68725987057741) (lf 3424585)) (node (lf 118208171532435) (lf 21475344432) (lf 16040878247) (lf 138548129792016)) (node (lf 8191075032088930599054) (lf 1695939) (lf 1153054011731607728) (lf 15302156388))) (node (node (lf 13745036271623) (lf 12684992677) (lf 990910679573102740) (lf 3227925)) (node (lf 15944596496403) (lf 12416622761) (lf 121510330736797) (lf 3359063)) (node (lf 101715094462601) (lf 125908377215173) (lf 1925347) (lf 131951596797976)) (node (lf 1351843) (lf 15906611405) (lf 2097368) (lf 15771959336))) (node (node (lf 84122371432581) (lf 16040452263) (lf 999917328870719638) (lf 3309863)) (node (lf 99516071190675) (lf 4094124061) (lf 15101321431) (lf 3211631)) (node (lf 981886983952629915) (lf 14430052551) (lf 130307497500845) (lf 138548935098396)) (node (lf 8412490009117514285188) (lf 8781650092566125265038) (lf 139105067180253) (lf 14227767363)))) (node (node (node (node (lf 2483101701) (lf 131954818023496) (lf 2483101701) (lf 2483101701)) (lf 101716168335525) (lf 8265082710607389065360) (lf 2105597)) (node (lf 96217938927759) (lf 132503030833321) (lf 16846151899) (lf 3522871)) (node (lf 47830836387863) (lf 1135011022027194524) (lf 8302034753247350751392) (lf 86871082516496)) (node (lf 10551960982613777399830) (lf 119310502109321) (lf 13577312605488510992432) (lf 1597475))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 119311307530437) (lf 3326211)) (node (lf 1543675923) (lf 846777897163571364) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 963853893275631750) (lf 581699) (lf 15973761190) (lf 10939990040)) (node (lf 8191210140077751713934) (lf 1053962173398220994) (lf 2056371) (lf 16107462768))) (node (node (lf 40133852209157) (lf 15906218125) (lf 188022797295638) (lf 3424537)) (node (lf 46731190509587) (lf 4228358203) (lf 8265136760400524181660) (lf 3490135)) (node (lf 119309428072601) (lf 117111747289221) (lf 62129722662989) (lf 10940022812)) (node (lf 1351717) (lf 6376005711) (lf 17181638840) (lf 13087703092))) (node (node (lf 110512261111941) (lf 3288719401) (lf 15101272279) (lf 3506473)) (node (lf 117110136283283) (lf 8389107765) (lf 14967070879) (lf 3375473)) (node (lf 15944730714125) (lf 13893165191) (lf 9298240007368015970476) (lf 98966650126366)) (node (lf 2751782919) (lf 53331750395977) (lf 1153060609606910172) (lf 15033172035))))) (node (node (node (node (node (lf 1106053) (lf 1925187) (lf 1106053) (lf 1106053)) (lf 11342766215) (lf 62127843385361) (lf 17249034479)) (node (lf 7379454317793297612932) (lf 3288702993) (lf 119311307448473) (lf 3309867)) (node (lf 117108257235077) (lf 103916399665309) (lf 1843297) (lf 3539313)) (node (lf 10478164998020038606860) (lf 44535120453641) (lf 16175194319) (lf 117658348077086))) (node (node (node (lf 13221601413) (lf 14227955796) (lf 13221601413) (lf 13221601413)) (lf 828759099802173604) (lf 14430150867) (lf 17249050865)) (node (lf 114908697059469) (lf 12148170899) (lf 1810525) (lf 3506497)) (node (lf 5838725143) (lf 516127) (lf 59930162274341) (lf 13087408144)) (node (lf 88521357582479) (lf 972888033719779464) (lf 132507192107185) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 131956697071716) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 121510599237781) (lf 3514795)) (node (lf 14161191059) (lf 4228177943) (lf 139103053766813) (lf 3391821)) (node (lf 1261021641035644936) (lf 1613893) (lf 62129454227497) (lf 109961363914776)) (node (lf 88521223381137) (lf 14027432133) (lf 1024101) (lf 13087604776))) (node (node (lf 79791760605864921497911300) (lf 4228243495) (lf 122610110881991) (lf 3522845)) (node (lf 46730922074117) (lf 16845873339) (lf 53332690034775) (lf 3408225)) (node (lf 87421711769747) (lf 8412670172895966150788) (lf 139104396091621) (lf 109961632350236)) (node (lf 99517145063557) (lf 16040730831) (lf 2056379) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 114912858284177) (lf 17248936127)) (node (lf 95118293082253) (lf 62125695639569) (lf 14564270233) (lf 3375413)) (node (lf 117110136348821) (lf 139100905971885) (lf 193520556802128) (lf 3219847)) (node (lf 121508719763613) (lf 12101532526851584983048) (lf 132507191861423) (lf 131951999451166))) (node (node (node (lf 7231862348606289805445) (lf 123159664394326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828759099802157192) (lf 14430134419) (lf 3187075)) (node (lf 114910844690577) (lf 33538661720085) (lf 53332555767885) (lf 3293511)) (node (lf 87421443301511) (lf 4228358193) (lf 125909249589412) (lf 123154966773776)) (node (lf 105014032031887) (lf 1695949) (lf 1153054011731837136) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 16912449643) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 990910679573217428) (lf 3293453)) (node (lf 14161240211) (lf 20804059158) (lf 123709890863261) (lf 3391829)) (node (lf 153933305774088) (lf 117111747322053) (lf 909419) (lf 125354526933016)) (node (lf 1335331) (lf 14832738501) (lf 827445) (lf 123156577386536))) (node (node (lf 92919001325703) (lf 16040468655) (lf 999917878962176150) (lf 3178789)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 52232909938719) (lf 3514795)) (node (lf 120409073885339) (lf 12027628456416746422278) (lf 139104396091565) (lf 125354795368476)) (node (lf 125906229502117) (lf 13893165199) (lf 1711436585126035516) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 125357748158536) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 132505178579089) (lf 140754267390142)) (node (lf 1171471) (lf 132503030849705) (lf 14832853203) (lf 3424567)) (node (lf 1677910035) (lf 1135011022429913260) (lf 141302345474257) (lf 3506557)) (node (lf 8117414155484147122316) (lf 110514274869385) (lf 16040714415) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 51132995510293) (lf 3260675)) (node (lf 7674638256168252850312) (lf 103916265447589) (lf 53332555702301) (lf 3457353)) (node (lf 118208171532423) (lf 21475328048) (lf 15235342503) (lf 85772107743256)) (node (lf 8191210140627843104918) (lf 1794255) (lf 1153054011597390000) (lf 1925155))) (node (node (lf 22541666164743) (lf 11611185293) (lf 1761367) (lf 3277077)) (node (lf 29138736029715) (lf 12416622745) (lf 139103053717661) (lf 3408215)) (node (lf 119309428007063) (lf 117111478853765) (lf 2056427) (lf 138548666662936)) (node (lf 1368227) (lf 15906480269) (lf 2097336) (lf 131952670539816))) (node (node (lf 110510650499205) (lf 16040583343) (lf 119311441764553) (lf 3375401)) (node (lf 117108257235091) (lf 8389107771) (lf 15101321423) (lf 3285391)) (node (lf 981886983818403986) (lf 118210990497927) (lf 139104127393965) (lf 10603487262)) (node (lf 8412526040113556504708) (lf 1712209) (lf 141304224653533) (lf 14228676692)))) (node (node (node (node (lf 4630683653) (lf 138551887888456) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 8855378520966094717072) (lf 17249050865)) (node (lf 113810124972175) (lf 132503030833297) (lf 14967070875) (lf 3375425)) (node (lf 1677910023) (lf 1564735) (lf 9445746397716005191840) (lf 10939924496)) (node (lf 10551960982613777367054) (lf 119311039013001) (lf 13577312605488510795824) (lf 1335363))) (node (node (node (lf 9597689991) (lf 131956428636256) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 121510330785989) (lf 3350935)) (node (lf 1812111379) (lf 846777897163571348) (lf 139103322218715) (lf 3244363)) (node (lf 963857191877664902) (lf 1614019) (lf 15168225446) (lf 92369177608216)) (node (lf 88521357631641) (lf 1679437) (lf 1859795) (lf 16912449571))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 188022327394326) (lf 3473689)) (node (lf 15944596496389) (lf 4094124059) (lf 9298167940976811344028) (lf 3539287)) (node (lf 7969714099905612644488) (lf 125907840311429) (lf 68727060930637) (lf 92369446043676)) (node (lf 55528894308389) (lf 5436465167) (lf 2072827) (lf 109963242962996))) (node (node (lf 92919001391241) (lf 62125695688745) (lf 14564384969) (lf 3522857)) (node (lf 86321931657349) (lf 4094009373) (lf 14967038159) (lf 3441009)) (node (lf 51129237069845) (lf 14430036103) (lf 9298226494919463764140) (lf 10603749406)) (node (lf 3154436103) (lf 62128917192781) (lf 1153060609606910140) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb242ac3270665 0x143c28483ff09ce 0x216638586e890af 0x2176284885b8cba) (w 0x42c0f6830d0589 0x21860f382c490bf 0x95c0c848638216 0x1ec00c425784aa)) (q (w 0x1b54230407180e2 0x21960a686590c96 0x13b4230486789da 0x21ae27f846c90d3) (w 0x1acc436c7190da9 0x21c638c869490df 0x21d616688738cb2 0x1c4c38848778292))) (q (q (w 0x1243dc6e710f3 0x28243ec05700b6 0x48c0a440a184f2 0x21fe2dd861284f3) (w 0x1174440c86d0cb1 0x2216030814d1107 0x113c01580fb0031 0x49c1664887889a)) (q (w 0x222e2ef85fc9113 0x62098c13108dd 0x1142446c0f5020a 0x2246088888f86ae) (w 0x222a434c11d10d1 0x22563f788938c3a 0x8aa44bc2d50bb5 0x12143f0489983d2)))) (q (q (q (w 0x123c408489b8fbe 0x12143a4489d8912 0x199244ec89d0e8e 0x1c4c35046658e26) (w 0x194438786bc913f 0x177c3004651875a 0x228e38c86e49143 0x2104452c61d0ba9)) (q (w 0x109c280846e914f 0x22a63f1877d0fc2 0x1b52367c7130d9d 0x22b622d88ab9146) (w 0x1bb2457c3750a7d 0x22ce35388b18dde 0x227c34848b58a1a 0x22e61ba8470916f))) (q (q (w 0x22ee16b82d90f85 0x11ca45ec5df0bfd 0x228245fc50106ee 0x21c434f48c18c42) (w 0x23160f182429187 0x231e3b081090ed1 0x1152464c48f0fbd 0x6fc0da48cb869e)) (q (w 0x233e2b38604919b 0xeb434386e30d85 0xa9c15f48d1846a 0x235607e801891a7) (w 0x1a2611a863f0d11 0xcd246bc3110c01 0x140409848d9863e 0x40408187e08263))))) (q (q (q (q (w 0x13541de48c7918e 0xf1c1d448db898a 0x1c4c34848dd874e 0x123c240881291bf) (w 0x22de45b833691c3 0x175a471c61d0bad 0x178425248e585aa 0x23a626383bc91cf)) (q (w 0x8b2475c6870469 0x134446b48ed840e 0x12541e783bc91df 0x10c40b684a491e3) (w 0x4cc096801891e7 0x1de43c0801891eb 0x62625c81888f03 0x23de1bd83731025))) (q (q (w 0x23e615582e90c35 0x186a47dc8c30665 0x23e416a820b04e2 0xef424c85c50196) (w 0x75c2278451079e 0x173c40b48f99036 0x44401487df0a5e 0x23e406080190056)) (q (w 0x176c21381d708de 0x221e46d888691f3 0x205a46ac11111a9 0x207c29588db8b8e) (w 0xef426983d5079e 0xac247ec81b092a 0x22de0ef828d116e 0x87c10e825f0485)))) (q (q (q (w 0xbec45b87c9040a 0x189c2f185f3103a 0xf4c40b85c7103e 0x12741de835b07a2) (w 0x3f406287df0b8a 0x1134069802b0032 0x221c3b388fd089e 0x109c2ed85d511f2)) (q (w 0xd0440d83811022 0x14dc29c804f03ae 0x10a41ea83bc893b 0x7cc014845108aa) (w 0x14ac297821d04b2 0x1f8c2e7883106aa 0x17ce2ed883503ae 0xc6c1d580210585))) (q (q (w 0xd3c22a84d30792 0x10a421583bd0032 0x12642e248b78b86 0x641de82a711f3) (w 0x11442278357069e 0x8f445bc8d5116e 0x17cc16a820b046e 0x176c41a81d702f6)) (q (w 0xd3c08684548be7 0x10ac1de801909aa 0x1dac47ec8870852 0x135446545f38be6) (w 0x1152465c429077a 0x1c41a783ab0792 0x23fe214842b077a 0x1254480c4990c35)))))) (q (q (q (q (q (w 0x1144227834f077a 0x6247fc34111fe 0x23fc481c10701ee 0x7140dd48ff8682) (w 0xd7424c84e0838b 0x2416228844f110e 0x23c622888f1089d 0x241430d49039206)) (q (w 0x11ac09a80190222 0xb22235c4270682 0xc9c42a82c99186 0x109c481846e920f) (w 0x242e2dd861a9213 0x24363a482d70fc1 0x109c0a8890511e9 0x243e311875491eb))) (q (q (w 0x3ce07f80f30031 0x1d3a488c8fb0595 0x244e2ac855b0a5a 0x1d0430e85cb0ead) (w 0x1c4644f8710922b 0x23fa44fc3d10af9 0x14e402781d706e6 0x245e1aa852e91ff)) (q (w 0x232a48cc5e90b89 0x8f445b8887021e 0x22de16a820b046e 0x22da465c5cb0e81) (w 0x22de24285db03ae 0x121448ac9150ba9 0x13c1a08373116e 0x186a48dc7530a6e)))) (q (q (q (w 0x1a54165891d863e 0x2486201850e923f 0x8542d181dd1225 0x248e201828d0a96) (w 0xd041c08427110d 0x176a492c04f03ae 0x24a6106892785b6 0x248a488c2fd1221)) (q (w 0x190c32286790e02 0x1d3a322c6a30d4a 0x77429689238b8e 0x24ae2a5828d042a) (w 0x244c1a382bb08a1 0x1bfc35c85a30716 0x19e433e86430c8e 0x15f430d85bb1256))) (q (q (w 0x1d4c1b483af07d6 0x152c14684030eae 0xc0c19b49138eaa 0x244c49287371257) (w 0x1d5c3aa828d0c8a 0x1d4c0fc861d0c46 0x8dc39f85d50e8e 0x176c16a820b04e2)) (q (w 0x1b62322c04f03ae 0x191448a46d98e16 0x191648d85370a72 0x1ba4489c70b0d69) (w 0x232a496c391122b 0x9c43ab820b05aa 0x75c30986190bbe 0x24c62ef8612925f))))) (q (q (q (q (w 0x24ba34bc70b0d2d 0x18c38d492f8ba6 0x14bc12c857c9267 0x96411749358a56) (w 0x90a49bc57d04a6 0x1c2c33c4939861e 0x24e618489389277 0xb02451c8a30d29)) (q (w 0xd8449a48c5918a 0x14b40f488ca927b 0x152c029873f126e 0x1d5c359838b071a) (w 0x1d4c49a83470eaa 0x90c2f3891e927f 0x232a48fc75303ca 0x14b42be825b058a))) (q (q (w 0x7e40eb8205123e 0x24fc32587530eae 0x852465c7550806 0x14b432381dd0cfa) (w 0x8dc1c5857d0d72 0x1cfc105854b051a 0x24d41a384491196 0x13c0fc81d706d2)) (q (w 0x100c3a985370a72 0x188c3ab89230eaa 0xfac49785d70c3a 0x191423c8381075e) (w 0x13c1a0891b0e8e 0x17243ab46458a72 0x187448dc7491197 0xa94121491f8c8a)))) (q (q (q (w 0x24fe2b8852a925f 0x90a4a0c5710a59 0x23a24a1c30b0626 0x18fc31e48e989b2) (w 0x34615380d08c7b 0x14bc12985ad113d 0xb540f4852d045e 0xaac2f285c48b5b)) (q (w 0xd8c004857d0476 0x16b41de8935085a 0xaa42f385c48c7f 0x25160eb820a913f) (w 0x1bbc36e4947809e 0x234a4a5c69b1293 0x234e431801901f2 0x90a4a6c5e10b89))) (q (q (w 0x17842f183bd0aee 0x23a44a186050c02 0x191c34d82ca8aef 0x23a618f845b0dba) (w 0x14244a7c8b30665 0x1394474874a92a3 0x1754309861508ce 0x232c0fc83690bbe)) (q (w 0x14e43228749123e 0x22b645685088c8b 0x16ba474c4670ba9 0x142248fc5b504a6) (w 0x255643489539156 0x184a4abc8e90c31 0x11e42ea495991d2 0x25762e587e092b7))))))) (q (q (q (q (q (q (w 0x9c410582d512b6 0x13c0eb85d712ae 0xb542e587e292bf 0xfac30c82710416) (w 0x17542eb84850702 0x75c1a0895f1042 0x1a54165495f809e 0x2d24b0c69f0c96)) (q (w 0xc0c3918761011e 0x1a7c0a6833300c2 0xb4434a864b0cb2 0x88448887df0246) (w 0x90c10582d5043e 0x18642f3831f04e2 0xfbc1f183eb0c26 0x75c1a083810772))) (q (q (w 0x257c22b804f03f2 0x244444d49638bae 0x1864138820b05aa 0x191c36e846109ca) (w 0x7e40eb82d10d36 0x244609185d70baa 0xb3a4b2c1c1016d 0x259e36e86470d36)) (q (w 0x1864272896988c2 0x7e40918911063e 0x13c1b489630706 0x1182488c53912be) (w 0x247c2bf495f9296 0x87c105457f8b5e 0x1724488491f84d6 0x179c12149118c8a)))) (q (q (q (w 0x19f4146821892c7 0x100c1c886b90c8e 0x25b6032896b8a96 0x219a4b4c12312d1) (w 0x7043b14867823a 0x9ec19b496f8e4a 0x25ce43c865a92e3 0x19f44bac6ef0d71)) (q (w 0x25e6324866292ef 0x124bdc0e30ec1 0x17524bec6350c66 0xf54295497f8922) (w 0x217642e814e9303 0x20724c1c549071d 0x5324c2c8170ab6 0x10b448c498780be))) (q (q (w 0x260e03289829313 0x19e628788590cf1 0x1a7233fc6490cfd 0x24541c646498c92) (w 0xa9c00c469d8a1e 0x262e15f886310b3 0xe424c6c2050485 0x1944c7c4030a96)) (q (w 0x264e071814e9323 0x14bc01183d106c5 0x26560f485ad0a5a 0x84a4cbc9150a1d) (w 0xa2c20286798cf2 0x2666032896b0e66 0xa3402f84090cf1 0x19e64cc881d0e52))))) (q (q (q (q (w 0x1fb234ec4050d39 0x14ba4ccc06512d6 0x8d24cdc1dd068e 0x152442346858d0a) (w 0x1afe35f83ac933b 0xc1e18683070485 0x2162186c2d51316 0x216616282bf03ce)) (q (w 0x155c2de82e71189 0x100c03287d685cf 0x1c063818700918b 0x143c2d1898b8dd6) (w 0x143c48a838a933f 0x2686201834b0a8a 0x21224d1c5cd1091 0x188c42949a58c3a))) (q (q (w 0x177c4ac49a78c3a 0x12924d4c9a312b3 0x26ae2f284fd02d6 0x26924d4c5391351) (w 0x14b24d4c9a90b9a 0xef412189ad8aea 0x82c2f285e7043a 0x255c23382710c26)) (q (w 0x75c1a085d50bae 0xf4431f49af809e 0x874110852d0a5e 0x8c31f49b183ae) (w 0x14b429783d106c6 0x6444f82428c7f 0x119431f81eb03ca 0x1f6410289b10bb6)))) (q (q (q (w 0x26bc4d3862312da 0xda41a0881f10a2 0x14e402781f903ae 0x18fe1bd83750a6e) (w 0x256421a89a90c3a 0x10d429c89a90c7e 0x227e0e080b88c7f 0xafa043c021010d)) (q (w 0x12cc4d049a984aa 0x217e42f8242935f 0x197c35bc7030d6d 0x25ee074897a9363) (w 0x53a4d9c0cd0555 0x102439449b59362 0x1a8c19a49b78806 0x19403087209373))) (q (q (w 0x1944da898e9377 0x26f642d850e936b 0x18ce31a863310f9 0x18fa31ac5730a59) (w 0x196a31fc6450b92 0x18b4002487d8d9e 0x5ac0de462f8c5e 0x234e16a88d2937f)) (q (w 0x48c4b3c96708bd 0x19140fc83691383 0x19ea4e1c63f1072 0x271632f867b8e06) (w 0x220422f42138426 0x25524e3c12304f2 0x155c4b1495589da 0x270e2e489c292c7)))))) (q (q (q (q (q (w 0xc360eb830d0415 0xef24e4c11f0299 0x1c2c32e49cb82d6 0x5244e7c6a3139b) (w 0xb424e9c33513a3 0x38c4e349d5864e 0x276630e89c293af 0x9c44edc5df0c29)) (q (w 0x13c0eb88e50416 0x27742e887e293bb 0x270c4ec85390246 0x247a4eec6450c7e) (w 0xc7c168491f83ae 0x7e44f0c9db13bf 0x276429c869513ba 0x12cc3b549dd9386))) (q (q (w 0x9c427285770a12 0x75c41a89db1262 0x191c34d89e08aef 0x2786091845f0dba) (w 0x1b941b983410aee 0x141c21a85d50922 0x27644ee864b0a72 0x7e4322863f1386)) (q (w 0x12141c0457786d2 0x270e1a088210c7f 0x24c24ecc05d029d 0x139449849dd87d6) (w 0x7e41b489e093c7 0x20824f0c6450a72 0x12424f2c375090a 0x279429c850712b2)))) (q (q (q (w 0x25662bb85d513c2 0x256423c89dd1385 0x17544f08539009e 0x113a4acc61d0aee) (w 0x52428780d3094e 0x204a4e1c6590dca 0x1f344b688f70be6 0xda41a08835106e)) (q (w 0x14dc02781f903ae 0x23de213846e8be7 0x20dc3e6896d1025 0x18b4386866e93c3) (w 0x47c144800503c2 0xcdc00e85cf022e 0x1a9c1588149029e 0x190c32386910cba))) (q (q (w 0x1b9c37486ed0c82 0xbec201896d0a1a 0xdcc45b401d81c2 0x78629b804f0682) (w 0x113c1e784c30779 0xe0423c842708a2 0x12142ed462d8682 0x114c01180188c83)) (q (w 0xb0411785c3054e 0x235442c81e304a2 0x79c21580188c87 0x24bc46a82c10b8a) (w 0xee418684e10c86 0x12141c083af076e 0x21642ed82e708f2 0x235429b820505aa))))) (q (q (q (q (w 0xb9e1a081d7009e 0x1843bd89650e41 0x196434d814d13aa 0x1b5436e864b0c8e) (w 0xc6c186c45f0246 0x23541b482c1010e 0x190e09187c90682 0x190c32ec5bd0c35)) (q (w 0xe041f583e307de 0xafa321c7cd0682 0x9ac321866f8cba 0x251c11b823d04e2) (w 0x176c23c838107d6 0x2354322853903f2 0x7841a081d7009e 0x256428382e70faa))) (q (q (w 0x1384043830c8c87 0x16ec2de844f0586 0xedc1f183eb0c36 0x1f341c08123075e) (w 0x1f2428383690682 0xf3c48083bc861b 0x109c478844f08a2 0x1f5429c834106f6)) (q (w 0x25540dc877a8d23 0x113c253818f0316 0xfac18d861b0b76 0x1a443e68381061a) (w 0x8dc11e827304e2 0x190c2e9820b123e 0x1f643ea891103c2 0x191429c81f906d2)))) (q (q (q (w 0xd040eb804f11aa 0xc36283895905ce 0x6e43c7896d0f05 0x129c0c7818b12aa) (w 0x174c31185f3089e 0x7e41b485bb0c32 0xe041f586450a72 0x14ba0c7c04f0682)) (q (w 0x63c30d41b986c2 0x75c46a85390636 0xc34283895905ce 0x9c4139823d046e) (w 0x7841a0838107d6 0x117a0c7c04f047e 0xa3440e45f38daa 0x1a7c0a6833700ca))) (q (q (w 0x48c2f9864b0cb2 0x63c2eb862313c2 0xb9c32281f906d2 0xbc4186850712b2) (w 0xc6a0c7c23f03c2 0xdec23c8427110e 0x13c0eb8341031e 0x8fc11e823712b2)) (q (w 0xa9c2358138831f 0xf3c1de84990b8a 0x23c4227845108de 0x141c1bd8479084e) (w 0x23544ac85370a72 0x9c41a081d7009e 0x174c30c446b847e 0xd041c083eb0a72)))))))) (q (q (q (q (q (q (q (w 0xb400c4643809e 0x170c21582c30d23 0x1b5646a844f08aa 0x170c153869108a5) (w 0x1b5432182bf058a 0xd040eb804f11aa 0x63c11f81e104e2 0x242c228469188d6)) (q (w 0x63405a46d5805a 0x14a42d98679016e 0x640fa842b08a2 0xb0c0ee80870daa) (w 0x138433786430cba 0x7e41b48691094e 0x75c46a86450a72 0xc34283895905ce))) (q (q (w 0x9ac1388273046e 0xf8c1db83af031e 0xd04235838107d6 0x636027823f03c2) (w 0xcdc0c7c9cf0299 0xc36032814c83c3 0x141c173818d0415 0x6364ac804f03ae)) (q (w 0x192c235c1230be5 0x16ce18183370d3e 0xa34321c6231055 0x25b432145b38b66) (w 0x16cc41083751022 0x191448881f906d2 0x25642bb818d105a 0x204423589e48b67)))) (q (q (q (w 0x191c376850f0806 0xda434f86a70c96 0x215a235c5770c8a 0x1b94287850907ba) (w 0xf7609185f30c96 0x2654323c5c71049 0x1b0c1ee89e50cbb 0xc8411a86870c76)) (q (w 0xcdc19982890506 0x176c311882b08d6 0xc0c2d987cb05aa 0x14dc1b483410972) (w 0x20a441387f50f4e 0x15dc0c6882d1222 0x234a235c64512b2 0x16ce0eb8205060e))) (q (q (w 0xcdc18082f70469 0x192c31d869f0d0e 0x48c1ee85f30d86 0xa3440883751042) (w 0x1fd43d3836912da 0x24440fc8643104e 0x19144ac8577105a 0x65404889ca87bb)) (q (w 0x1e1439581c10332 0x20b431189108c77 0x190e0c6857712b2 0x34c19382f10c75) (w 0x52419a833700be 0x192c32c869f029a 0xdcc41081230be6 0x25b4146881106ea))))) (q (q (q (q (w 0xf7425386431056 0x16cc3e5820b04c2 0xda41a0846b0ed2 0x191402781f903ae) (w 0x6362bb818d1052 0x25642bb882d12ba 0x454272846e87bb 0x18ee0b3819488d7)) (q (w 0xd041c0848511f9 0x2492321c04f03ae 0x190e321837508f2 0x1b944e1846b0a19) (w 0x454167446b884e 0x192c272869508de 0x100c3ba846b003a 0x11e4213881f0c86))) (q (q (w 0x7e41b4837506f6 0x1efc428864507ba 0x20e200ec959101a 0x269c00e846b9382) (w 0x19140fc83690b96 0x22ac286401d92b2 0x26c40a6464b88c2 0x1f0c31189988cf3)) (q (w 0xda40fc801d0fbe 0x1a1e1b9818d0c8a 0x90c348c3290c35 0x704059808f12c6) (w 0x13b425c877d0ec2 0x1fb4201864b0a1e 0x14c03086230e46 0x1c6432c86e5029a)))) (q (q (q (w 0x1fbc3ef81230be6 0x1a1c102801d0fc6 0x191429c836903ae 0xfac1dc818d12b2) (w 0xdcc1bd83ef07c6 0x20e40fc89c08d0f 0xda41bd86871222 0x18fa343c9590c8a)) (q (w 0x18fe1a085d512b6 0x52400c80d31209 0x140408a81350c36 0x215418f877d1152) (w 0x1aac35386630666 0x143c37686f10dde 0xc0c31187ed0806 0x109c22b850703ae))) (q (q (w 0x1fbc25c87eb08f2 0x743f586430ec2 0xd041c08479093a 0x6344ac86450a72) (w 0xf74343863f0aee 0x171c3f3449d809e 0xfdc1d583550aef 0x1b940a6850f00a6)) (q (w 0x1d8438c84b90cb2 0x1fac09186430be6 0xda400e87e30fde 0x18fc0c689590c8a) (w 0x12141ba804f0d0e 0x1fba00ec3dd093a 0xf7616b818d8c3a 0x7424485db0baa)))))) (q (q (q (q (q (w 0x2dc048841a893b 0x143a321c1c70162 0xf7400e46459166 0x198e0e380b687bb) (w 0x14c031831b0e6a 0x9ac138896b0cde 0x82c3ec8237047a 0x1a1e0eb888d03f2)) (q (w 0x26543ba89af1091 0xd041b486870b66 0x7429c8537009e 0x18744d3881f105a) (w 0xfac1f183ef031a 0x120424783810772 0x13c1a083dd0bb6 0x1fba0c6c49d003a))) (q (q (w 0x123c16b838113ba 0x6342ea85d70902 0x7429c804f0682 0xf7624085da831b) (w 0x1712059c0750165 0x18c4b5449d8866 0x1a1e24485da8b67 0x106a34ac48f0bb5)) (q (w 0x1b5605b80b1079a 0x1b7600e84811149 0x24c23eac6270b69 0xe041f588578c3a) (w 0x14e402783410dba 0x1b7424788a48dbb 0x258419a46dd803a 0x1cd43c88291064e)))) (q (q (q (w 0x1cd2443c1c7037e 0x25ac02980630c86 0x247c10587d904e6 0xdec40f85db05b2) (w 0x75c0fc83750902 0x269c283804f06d2 0x190e36e801d0c46 0x1e4403881670365)) (q (w 0x259c08a812702be 0x13c079836903f2 0x1cd2038c1d70682 0x16cc1f18053016e) (w 0x1c440f838112d6 0x82c3ec827304e2 0x7e42ed82d9123e 0x13c1a0836903ae))) (q (q (w 0x190c41c801d134e 0x182c24e40718dba 0x6ec0b489b302ce 0x4540938791119a) (w 0xedc1f583ef12ce 0x1c4244848f0702 0xd041b481d703f2 0x14dc00e82ad009e)) (q (w 0x1b743218839031a 0x1b744d381f9110e 0x9c44854071803a 0xb640ac820b089e) (w 0x174441684890d0e 0xebc1db83eb09c2 0x13c1a081d70702 0x174441640f38a0e))))) (q (q (q (q (w 0x82c13888ff093b 0x3cc24785db05b2 0x214429c804f03ae 0x740c686dd00e2) (w 0x54c484849c81e7 0x3cc240837b0bb6 0x2144027834103ae 0x3ce00e818d0dba)) (q (w 0x16cc02986d50e69 0x82c3ec827312d6 0x207c2ed82d9123e 0x7e41ba848106f6) (w 0x141c027836903ae 0x1b7400e8623134e 0x33c2e2460b81e6 0x182427e89b302ee))) (q (q (w 0x49c3c881bb0366 0x1a7c38c85f3022a 0x9cc138828d066e 0x75c10587d9047a) (w 0x6ce41c804f06d2 0x6cc16c86870939 0x1dd417d80f30c16 0x7429b89a700e2)) (q (w 0x1c636e818d055a 0x259c0dd81270f21 0xe04139827107d6 0x5740ab820b1072) (w 0x175416c8481091e 0x7e436e80710bae 0x13c1a0836903ae 0x123c1c04071803a)))) (q (q (q (w 0x55e16c868681e7 0x5761a0837b1211 0x1c20c6c2d90d29 0xb9418b41b38b96) (w 0x18262f38690862f 0x1bb437786a7066d 0x1024321c50f0c17 0x252c22f46918522)) (q (w 0x1b7616c85da8dab 0x57448188f50c35 0xb64105823f04e2 0xd040eb8687084e) (w 0x17ac2838539009e 0xdec00e848100e2 0x8fe16b85da82bb 0x8fc2e4815d0fc1))) (q (q (w 0x6cc038801d0902 0x254013845082bb 0x2dc05a8159038e 0x186c39180530b76) (w 0xfac1f185b312d6 0x23fc1c087df075e 0x13c1a0836903f2 0x1f8204ac7eb0a72)) (q (w 0x1fb404a81598b92 0x8dc13982710c46 0x22ec48f85d30416 0x13c0eb82d705b2) (w 0x5740d98071003a 0x1f842e48070812b 0x6cc00e80950d0e 0x1cac02986628367))))))) (q (q (q (q (q (q (w 0x188c41585b312d6 0x9ac102831b0f96 0x16ce0fc8237047a 0x16cc29b865d0415) (w 0x17ac1f183ef1022 0xe041dc836900e2 0x5741a0823f091e 0x1a1c0eb81b3009e)) (q (w 0x19ba1dcc01d012a 0x75c42c820b04e2 0x16cc2e483b88b67 0x8fc247838107d6) (w 0x740eb888d02ba 0x13c29c80950366 0xc72038c0710682 0x175a04ac3190476))) (q (q (w 0x6ce105815d85b2 0x1c400e804f03ae 0xc7624485d48633 0x18641f580f30ba9) (w 0x9c4079c34112ae 0x13c00e80710632 0x12342ea401d8a72 0x3cc13881b280e3)) (q (w 0x20ba079c04f03ae 0x122c3a681b39382 0x18641f585d50702 0x7e4105827112ae) (w 0x13c1a0836903ae 0xee62e587e48633 0xee424185c912b9 0x11ac3ab45b38baa)))) (q (q (q (w 0xda40fc85df0b66 0xb26164833488d7 0xe042d9c48b0ba9 0x2394235861307d6) (w 0xd0429c801d0632 0x25a4417465d809e 0x184c272865d0e9a 0x23941b481f908d6)) (q (w 0x11ae29c801d0632 0x1f9432ec5d11045 0x198e4ad85d508fa 0x11aa337c47d0ba9) (w 0x14e418c88e50cc6 0x152c10c4319803a 0x3cc18c446b851a 0xf4429640f38a72))) (q (q (w 0x123411f43198a5e 0x8644bb838e8cc7 0x17ca376c0650696 0x86409186770e32) (w 0x1fae03d83aa8be7 0x208a428c3b91081 0x8fc24488598b92 0x7430e884110a2)) (q (w 0x17ca428c0f30c4a 0x20bc40a80650a96 0xda40fc837b06e6 0x1d34311883f051a) (w 0x74079862510a2 0x221e4e883368be7 0x189430e85cb1081 0x22a600e80f3111b))))) (q (q (q (q (w 0x21e04383d70169 0x101c297852b0e5e 0xe3c1c8834707ee 0x20ec33e86ef0d72) (w 0x17943768219077a 0x186c41180650a96 0xdd42338479102a 0x83441e834106d2)) (q (w 0x14dc1b481b30e9a 0x21443a6828d0a72 0x9c4139826b0be6 0x7e4311883f0416) (w 0x189402781d7041a 0x6ca2f9c01d01e6 0x7e4428874d06d2 0x6ce00e80f30c4a))) (q (q (w 0x24d429780870a55 0x23542138450810f 0x21c41d834b1046 0xd1c1fb84070e5e) (w 0x1bbc35c838f0722 0x1942a582190cfa 0x17cc0d98375102a 0x20f429b834106d2)) (q (w 0x9ac428874d051a 0x20fc30e820b04e6 0x75c10681f90c46 0x189445487e5009e) (w 0x176a043c01d01e6 0xb9c42c41b38922 0x21c3e7861d1082 0xee400e80f30c4a)))) (q (q (q (w 0x3cc312861d1082 0xf2c2d84087803a 0x11e42ed40f38b6a 0x8644e2814e8417) (w 0x1242139c0650a96 0x862173c37b06e6 0x14de2a583b980ca 0x90a2f9c5230a7d)) (q (w 0x10bc23846b98b26 0x19402f87288ddb 0x21462c287ec8e53 0x176a454c4f90c2d) (w 0x1c2c37f48b388fa 0x13c4260851e8e17 0x22de08082c489e3 0xe4c2d1870b0d69))) (q (q (w 0xbba35ac063080e 0x159c2ff42ef82d2 0x2336022853e8e17 0x1852469c10908a1) (w 0x170415e48d58b72 0x23d62e082c091e3 0x12469c42711a5 0x13d4239463d8c7a)) (q (w 0x23fe11e831a91fb 0xb02480c3790751 0xa2c39949039352 0x1aac3544905851a) (w 0x101e20385a28d53 0x4ea1fac09f07e9 0x14ea09dc13f001e 0x94c296413f8a46)))))) (q (q (q (q (q (w 0x19b6355866c9213 0x186430b858d12c5 0x207c18187669217 0x90c19486169223) (w 0xfcc050492592c6 0xaae0ec82aa8143 0x10ca1c0c3410701 0xcfc1b343f38686)) (q (w 0xd8e19f836286cf 0x15e21b2c33f06c9 0x15442bd44338aa2 0x15ee2a8857c8af3) (w 0x7ca0fac1d503e9 0x7540fb41f383aa 0x15f617689b283ef 0x1592469c47b11a5))) (q (q (w 0x74c10045658a9a 0xdbe19e836e8403 0x22fa2c1c54f0b05 0x11fc2ed48bf826e) (w 0x252e09389d4925f 0x1ad22a8c551126d 0x18e4002428f851e 0x18c631880048c73)) (q (w 0x8d2002c6370009 0x1a0c11a46378d02 0x1a0635e83ac846b 0xeb2341c6c10759) (w 0x1b141d646b58d86 0x1af636383c4875b 0x19a21e2c6c90789 0x1c4c35e46698e32)))) (q (q (q (w 0x194e38186528d7b 0x19821e2c7030789 0x1bbc33546618dde 0x199e35586668cd7) (w 0x18c231bc70d0c6d 0x1c3c11a46318e1e 0x1a063878680846b 0x19ca32ac7090ca9)) (q (w 0x1c2435646738e12 0x1637b80048d57 0x193a341c6f70d05 0x1b8c357464f8dc6) (w 0x18e637186388d5b 0x62357c6e30d69 0xd0c00c43b5876a 0xcfe19f80188687))) (q (q (w 0x6235ac79d0031 0xd0400c43398672 0xd161a280188683 0x621d8c3b10031) (w 0x1f1c00c43bb8776 0x1b0e40180188d83 0x62362c7f30031 0x203c00c46c78fee)) (q (w 0x1b8e40580188d93 0x62377c7fb0031 0x1ffc00c46f78e8a 0x1c263ee80188e07) (w 0x62386c7270031 0x5c1de40198eca 0x1c3e3d083bc802f 0xef2006c00d0779))))) (q (q (q (q (w 0x1ee438740138026 0x15f60ec857c877b 0xce235ac1cf0d69 0x76c1a243398f3e) (w 0x1b063ca86c0868b 0x1b12361c7b50d85 0x1ea436346c58f4a 0x1b263e086c88d8f)) (q (w 0x1bba371c7bd0dc5 0x1cf437b46ef8f5a 0x1c0e3d887028def 0x1c32384c7990e11) (w 0x1d7400c470d8e3e 0xa3e2a5828e8033 0xb32387c3271111 0x15ac18d47138c92))) (q (q (w 0xb14160852d054a 0x4a38cc1e911ea 0x180238fc4f309ee 0x1d162bc872784b6) (w 0x1d960f482a70581 0x101e148855b080d 0x24c430b82770659 0xc0c3b0479d8bbe)) (q (w 0x1d142fe47a185fa 0x1ee619387828e8b 0x10e23e3c0290579 0x100c1c947dd81c6) (w 0x1fde25889208fe7 0x53c3fdc87d0871 0x200e25980e30fff 0x20e2405c9970725)))) (q (q (q (w 0x177c30b480f8b8e 0x24de08b897c90fb 0x25561fd83ff0759 0xbba274c4e90a11) (w 0xb1c10c42ef854a 0xa3419b4957829a 0x74c0e8821492b3 0x19fc4bc895692bb)) (q (w 0x1abc379856492af 0x1bce08b82cc8acb 0x1682274c4a909d1 0x178c30049618b02) (w 0x16002865692cb 0x45e08b80d50291 0xc944ab86330d09 0xcdc17f83350642))) (q (q (w 0x45c33f895d0d52 0x44419c411792f2 0xf54300463381fa 0x25a61b8886a8caf) (w 0x18e24b5c111089d 0x149c2d1496d81aa 0x100c1c985278436 0x12bc468497780ca)) (q (w 0x1941a58392932b 0x26662ac859a932f 0x1dc006840f0171 0x23c05849a9811a) (w 0x143a4d7c09b011f 0x47c49b49b387fe 0x24de1ba846c823f 0x6724e1c42708ee))))))))) (q (q (q (q (q (q (q (q (w 0x12c428749cb8cda 0x27762e387be93a3 0x11dc23749e18f66 0xcec4c14477884e) (w 0x1407849e5867a 0xb0c2de8600800b 0x98c132819e93cf 0x27a61ba853a84cb)) (q (w 0x14324f5c0bd0009 0xb419f49ed87be 0xbdc191833293df 0x272602b89c88647) (w 0x3400b80130d85 0x53c01d89ea93e3 0x27ce4ae8219029a 0x114a4fac5850a81))) (q (q (w 0x27ba4fbc427021e 0x19fc4f949ef83aa 0xf3c27049f992f2 0x15bc45e49fb88a2) (w 0x187c45049fd861e 0x280600b834093ff 0x532501c3f70751 0xa144754a0590b6)) (q (w 0x187c4fe4a0784fa 0x3400986ee9413 0xe4a505c835002e 0x27ca48ac50d122a) (w 0xd2c4bc867f022e 0x143c40586f1069a 0x24b4287411780ca 0x27343518332925b)))) (q (q (q (w 0x28364e7814e93e7 0xe4a507c9790299 0x2d2508c65f0d6e 0x90a0d3c0b9034e) (w 0x178c29f853b04ea 0x1814300856f0b72 0x27264bc89c884eb 0x113c22883cf06c9)) (q (w 0x285600480fd1427 0x204250bc62312b5 0x205c50b8a198b9a 0x16242a04a1b80ca) (w 0x24e42b785fe943b 0x13409c4a1f8486 0x11e450a846f08da 0xd1c1c74a21884e))) (q (q (w 0x44435b84511447 0xda40a683410cbe 0x11bc2368115026e 0x28962138479142a) (w 0xd92513c01313dd 0x113c22883cf001a 0x184c2dc853c9453 0x14ea515c6230b0a)) (q (w 0x161400e86130b72 0xb42515c6231456 0x2882439c14d10e6 0x27b40cf4a2d944a) (w 0x19644e686690dd2 0x21ca4f6c11b029a 0x14043c24a2f8236 0x28ce28087b89463))))) (q (q (q (q (w 0xc9c518ca171461 0x109c23c844e946b 0x21cc08d8a30946f 0x14043c14a31946a) (w 0xc9c280878a946b 0x188c47489f49473 0x28ac50d8a3103f2 0x28be1938a2e91d3)) (q (w 0x2652518c5010efd 0x1424274828505be 0x1ba40ce83350666 0x27340fd86690d46) (w 0x27b40a688730cb2 0x28e4280878b0236 0x173442187b31002 0x286c51588e909ca))) (q (q (w 0xb7e30e88bc850b 0x26443de8a250f1d 0x4540a6865f0d6e 0x11e4236846f06d2) (w 0x152c4ce44e9884e 0x26564e2814c91d3 0x187443e499d8432 0x27b62e3881e938b)) (q (w 0x4444f6837b0c59 0x11b4237804d0d8a 0x285403288171036 0x28d250dc479084e) (w 0x2fc0024a2580ca 0x6740a4850902fe 0x1a9c33489cd1162 0x46c19a869f0d46)))) (q (q (q (w 0x286c2728a25064e 0x15c02d82ad1022 0x207414687f10f46 0x19440b85cd00ca) (w 0xcdc262891082ff 0x28dc31686a31452 0x53408889cd06f6 0x11bc02681150d8a)) (q (w 0x109c23c8a1508da 0x205c1468a191036 0x63a316c17f103a 0x28cc51a83350236) (w 0x5fc40e828d0c5a 0x206e0a18a2c8c5b 0x1ef440d85cd1055 0x13a240dc8e9108e))) (q (q (w 0x23a40a18a210336 0x20b42ad85a289d3 0xc7c4ab89c50e0e 0x244c38089769223) (w 0x25de35186a51276 0x20944bb89110669 0xcd2488c403051a 0x25dc35d8a1992ae)) (q (w 0x265e201828d132e 0x271437887f71091 0x265c146831f12ae 0xe4c21b89208fef) (w 0x273448988b1029e 0x265e20186a30d4e 0x24444cb87f70669 0x13a4474881b051a)))))) (q (q (q (q (q (w 0x13a6142862d02fe 0x67419981810a11 0x273433486a30dd2 0x43c0a687730cb2) (w 0x1e3c51483270236 0x139428084fb09fe 0x20ac23c8427109a 0xa140bf88470b9a)) (q (w 0x1aa450c418189d2 0x1fde146850d0de2 0x13a427281810806 0xa140bf862d11d2) (w 0x6061f1841a82ff 0x143a142c4b10a11 0x75415e44018802 0x216c28644e983b2))) (q (q (w 0xdfc238462d829a 0x43c08880189037 0xdc41bb8a0090b7 0x18742e3879086ef) (w 0x4c37149118f16 0xb324cbc84d002e 0x286634f8a0190e2 0x286e42385c7134d)) (q (w 0x270c510c60d0a81 0xb440fc8a2586ea 0xa3419a869f10e2 0x286e08d83271436) (w 0x286a514c0fd0681 0x20b2488c9110c46 0x28b62e38a1b8b9a 0x28b441285c91349)))) (q (q (q (w 0x5fc4888a338c3a 0x28d621388909223 0x104c1a9c3530755 0x1b242e386c29473) (w 0x11de23b8a35026a 0x28ca51ac5931289 0x140445f861d08ee 0x11de0bf847f1222)) (q (w 0x216a45fc06d0751 0x28d429d485b81fa 0x28ce2df89118a7e 0x28e24dcc9cd1371) (w 0x2374210407780ee 0x26f40a64a358752 0x3f422849bd8962 0x1f1e3e382be9473))) (q (q (w 0x175232bc65705bd 0x5fe0bf847f08ee 0x26223bc42f0685 0xfe41fe84930ca2) (w 0xfac1c88505080a 0x13942a0819f06d2 0x19a435b8a2b0b0a 0x197c0fc81fb03fa)) (q (w 0xc9c0a688730cb2 0x1fe428387870236 0x185204cc0651066 0xa644b182430652) (w 0x12e44fc4299853e 0x143408b834d0de2 0x45e2a48065122a 0x27f44ed832b0545))))) (q (q (q (q (w 0x1cb420281171072 0x282c079827b0532 0x1614272850309fa 0x20d410682ad1456) (w 0x26441987f90f5a 0x66204cc5490c46 0x134c44541178122 0x264409429f8ada)) (q (w 0x141c24884351062 0x1c1a04cc17f0286 0x156c151c5a312ae 0x18621a6c61d1072) (w 0x255c272870712c2 0xcd418f834d0fee 0x20dc201828d12ee 0x204c2a480650132))) (q (q (w 0xcd204cc17f1062 0xa344bb855b0546 0x187441b88390806 0x19404c85d50c46) (w 0x5fc41888130a92 0x61633381848133 0xa8e2c6832b0c29 0x16d21a6c4e51455)) (q (w 0x203c41842998532 0x1752396c17f0ca3 0x12142ea47f78c46 0x20ce24b85c4901f) (w 0x175424285cd1041 0x20c439680990c3a 0x46c3c3409982fe 0x24561808336906b)))) (q (q (q (w 0x258608d83270599 0x67a4bbc3d106c9 0x1fc20cfc11b064e 0x27e619e833b0716) (w 0x11b2143c287066d 0x46c4ea49fd89f6 0x28ee043853c93ab 0xecc26f4a3d8a76)) (q (w 0xd540fa44df89c6 0x176631485d889c7 0x17f204bc097016d 0x12342ed4a3f8ace) (w 0x233602188cc9483 0x1172521c4b90fb1 0x267a522c5091156 0x143a523c2910812))) (q (q (w 0x138a4c5c5a11316 0x7bc29644e386ae 0x7429e4a498ad6 0x13b42864a4b8a76) (w 0x293e1958616949b 0x14b2528c6270bad 0x188c2eb4a538a46 0x295e291852a94ab)) (q (w 0x9ac0584a598ab2 0x1f2204ec945013a 0x138c22a4a5b88fe 0xd2c3ee4a5d890a) (w 0x297e2918a4a8fbb 0x23da530c3750741 0xd2c21c48f788f2 0x12ac2738a4494c7))))))) (q (q (q (q (q (q (w 0x299e0e982ca94cb 0x1712534c12308bd 0x173c4004a6b8a46 0xab42be84a314d6) (w 0x17443fa4a6d8942 0x1fd4032880294df 0x11f423c87f10ffa 0x3243b1846f08fe)) (q (w 0x1284251833b11e6 0x113a479c49b093e 0x147a538c44d0056 0x12ec3fe880d0c52) (w 0xcec03287ff1006 0xdd43f847ff81c6 0x1d8c4b587f50ffe 0x11b409c81a102d6))) (q (q (w 0x126c24f84a108de 0xb543e288f30672 0x29b43ed82d70e86 0x29ce2e4880c8fff) (w 0x194401876311ae 0x174c3f887fd0fea 0x1ffc23f847d08f2 0xb5c16a87430f8a)) (q (w 0x128c19d8a6d0fb6 0x162442f47ff8936 0x20245358a5f0afa 0x1adc4c1898f1002) (w 0x1dfc08d814d0cbe 0x1e7c19e816b02de 0x1284251833b100e 0x19423e87fd0ffe)))) (q (q (q (w 0x23cc19c847f0fe2 0x1d8a0b7c4810e86 0x1fd4032816f1006 0x11e43f887fd0e86) (w 0xcec23f847d0902 0x1fee3fd814882df 0x147a42fc0e30966 0x217c3fe88f38c4a)) (q (w 0x4e40d0816b0ec6 0x1fd408a833b0286 0x11bc064833914e2 0x686250849b093e) (w 0x5be3ff816f0bb5 0x1d0a3ffc7ff07b9 0x1f6a0d0c7ff0342 0x187453947ff8ba2))) (q (q (w 0x1f143ff88e5131f 0x68423c87f502de 0xc4416a886082df 0x5b43ed87c50672) (w 0x1d8c06980e900ca 0x203442f8279029a 0x25e4091833b0b92 0xcf43f88a690dbe)) (q (w 0xa9c4f7416d8ff2 0xd920d0c2c5057e 0x1dfa430c0090eca 0x384387876302d6) (w 0x25e432481230292 0x29b619e8a690dbe 0x1f120d0c1a108a5 0x29d616a814d00ca))))) (q (q (q (q (w 0x27bc4b381f90455 0x14c03287c510c2 0x25e453a8633029a 0x1fc419e8a690dbe) (w 0x1f6c31984530246 0xecc0b687f514da 0x5b63fc849b0942 0x21862418633089d)) (q (w 0x1d8c0b589610efd 0x21843fa814901c6 0x192409184a10936 0xcf453486df12f2) (w 0x120c22748618ffa 0x52406980e90fea 0x5b43fe88610fb6 0xcf453486df12f2))) (q (q (w 0x1fe4091849b0942 0x126c24588f282db 0x14642ea4861893e 0x189428d45198916) (w 0x127c24d848b0a32 0x1214538451990c2 0x38c259843890c3 0x29b6061833891e7)) (q (w 0x12842428861089e 0x235c3ff48618936 0x23cc40687630c3a 0x1b3c43087f50b92) (w 0x14643fe8a690dae 0x128c19d833d02da 0x17520b6c7f90936 0x1c3c3bf4519891e)))) (q (q (q (w 0xb9416b831502d6 0x96c36f86490bae 0x128c24d86010bfa 0x49c527877e90c3) (w 0xb94121886108be 0xcf42fe860104b6 0x127c25188070f3e 0xc743fa44a38936)) (q (w 0x1f6a527c5c910c3 0x293c4064a778b96 0x1fe40b687430946 0x29c453644a382de) (w 0x126c2508489089e 0x29e630e880c949f 0x293c3fa898f0945 0x5b60b7816d0e86))) (q (q (w 0x29b20b7c33d14d1 0x13b452244a3820e 0x1fe2536c127149f 0xd5c22a4a7b94d2) (w 0xdcc29d4a7d821a 0xb12540c59114ff 0x184a541c2d303d2 0x272c36f4a858b0a)) (q (w 0x109c23d81309397 0xcf44e584628263 0x5c006833888c7 0x2a1e12c81f29397) (w 0x1142544c52908a5 0xdd41d34a8b86aa 0x30c0868338951b 0x2a462ef88ee951f)))))) (q (q (q (q (q (w 0x276a389c7130dbd 0x2a561958a938b26 0x1804172894302f2 0x1874403879f09ae) (w 0x140c0064a978bbe 0x8f417289250cae 0x1e7c0bb81730476 0x2a662ef861d100e)) (q (w 0x1f6a54bc339152e 0x2a6e0b082d70b9e 0x2a7609384ed08c5 0x1f6c18882d70f8d) (w 0x278c4564a9f8ba2 0x15e43e280990b16 0xb540f881ed001a 0x42c16182df0cae))) (q (q (w 0x201c19e83110f8e 0x1d0c3ff85df0c3a 0x18020f6ca99153e 0x278e2ef87c78c3a) (w 0xa8a54fc6a9066d 0x187454a4aa18bbe 0x278c172894302f2 0x1e7c54c81ed094e)) (q (w 0x2a5c3fa8339100e 0xcac45441ed82da 0x1ffa4f1c6290bbe 0xb940bb8aa38622) (w 0x2a9e26888c0954b 0x7b43fe8a99154a 0xce40b68a970fea 0x23be31488ee83db)))) (q (q (q (w 0x140c54bc5910c25 0x2a9616b85d69533 0x2a640064aa98e86 0x187440388d709b2) (w 0xbb40bc81770b7a 0xce40b681ed0afa 0x7b624485dc82f3 0xbb623783eb08e1)) (q (w 0x271a2eec47908dd 0x11f41734a9981d2 0x13fc23784750bba 0x5c06480cf0286) (w 0x12041764aab900e 0x201c00b8aab0e86 0xb7a176c0c9019e 0xbb4555c7c707aa))) (q (q (w 0x2ab616b82be85db 0x1dfc30e85030c2d 0x2a5a557c31f064e 0xcf445684e50c3a) (w 0x2ab43ff48ad894e 0x1d8c3fa89d70e86 0x22b43fe84d10992 0x1f1c06180cd067a)) (q (w 0xbb43fc8aab002e 0x19bc3fc40cd900e 0x1f1e2698a3685db 0x2182066c5df0199) (w 0xb5c3ed861d0ba2 0x66c518486191c6 0x1f1c3fa8aa302ea 0x11bc23883eb002e))))) (q (q (q (q (w 0x32406780c3100e 0x614369417585ca 0x1d8c07188f30966 0x11e43fe87f51546) (w 0x58c19d817508fa 0x275c3b1417585e2 0xcf42e887db0622 0xccc18f8a92830b)) (q (w 0x24e43ed419b8c3a 0x25e40a480e10336 0xbc4403879f0d52 0x1d8c53486df0246) (w 0x2a743fe419b867a 0x1dfc22783270906 0x1fd40cd81670316 0x58c0ba87f9030a))) (q (q (w 0x21843a180cf0186 0x30e0b68179019a 0x27ea066c3cf08a1 0x5d62138a3708f2) (w 0x8b2066c0cd089d 0x29d403287c512e2 0x113a0bcc14d00a6 0x171c400419b93f6)) (q (w 0xd5c01781f10f8f 0x12140cd80cf0686 0x1e7c0fc81790fe2 0x25e40a680530d52) (w 0x199c0c380890246 0x1fe419e8a690dbe 0x172c3ed863302ea 0x1ff440684b902c6)))) (q (q (q (w 0xcf409189670ec6 0x1f6c31981750ff2 0x2034181880d0b96 0x1a7439240898ec6) (w 0x14c03d80750fe2 0x11520bac33b067a 0x200449e83611302 0x5e640386230b9e)) (q (w 0x185c0d681a502bd 0x2ab43ed817502f2 0x5dc0b982e505d6 0x170c2df80cf0686) (w 0x128c244819b0b76 0x1d8c25c80890e86 0x2263fe880d0f3e 0x5040d681ab0c2d))) (q (q (w 0x1dfc1938a9c82e7 0x5e40b94177837e 0x5840af82d70fb6 0x30c0b1817502ee) (w 0x16ec2448339151e 0x58621387f90b7e 0xd840118a9b1001 0x5dc0b084a708aa)) (q (w 0x2a3c0b184270ff2 0x1f1a0b0c4890672 0x584228817386c2 0x2a3c061880d0912) (w 0x1fdc40441618672 0x11440b9880c82eb 0x5b40618089151e 0x29d453b41738672)))))))) (q (q (q (q (q (q (q (w 0x29a436f89790bb6 0xe8a0bbc123067a 0x143c00683f706e6 0xd5c22a84a709aa) (w 0x53402981770fe2 0x1b7c43689790dca 0x109c3fc812314d2 0x2034403833d02e6)) (q (w 0x5843a18339151e 0x1ff40b680c30112 0x5e61bd886a82e7 0x8ac117826b060d) (w 0x1e7c53a81e710c6 0x1943e28a77100e 0x1b7c4bc814d00a6 0x1fe43f8812314d2))) (q (q (w 0x1d0c0b98479090a 0x203419e833902c2 0x5b406180890ffa 0x13b4193846282c3) (w 0x12243fc87430246 0x17720b9c7fd08f2 0xc9c54e87f909fe 0x5c06780c902c6)) (q (w 0x59c3bf8173019a 0x2245478161019e 0x30c0b68163100e 0x248440440898ffa) (w 0x30c53941618c46 0xcca044c0890fea 0xdd446e416d9432 0x61e1f98a6a82e7)))) (q (q (q (w 0x12340d5c6250ba9 0x29ea0f3c089035b 0x2032172c33d08fa 0x283a061c0c314ee) (w 0x1f143f886df00ca 0x1754472848b05ca 0x30c17681230c4a 0x2240f387430c4a)) (q (w 0x11b4026846e8113 0x79e2e688008187 0xb9621384790185 0x674176c66b0d35) (w 0xe8e08d8961064e 0x1fc2231c62711c9 0x30c400847f0a8a 0x17ca251c5bf0a46))) (q (q (w 0x11fc2ea45dd840e 0x20042a2860d0fe2 0x14fc2f985410946 0x11ca251c80906fe) (w 0x14ec333c5d50c1a 0x20043f8852308fe 0x81c3e285470a96 0xdfc40484a30096)) (q (w 0xf9421680128947 0xea446e847108e6 0x1a76021804b08fe 0x148c430c5850a75) (w 0x1fc42a4880110c7 0x201c10387c50d3a 0x128c4fa84a306fe 0x118c40644a386fe))))) (q (q (q (q (w 0x79c3fa44638fb6 0x12c51048ad88f2 0x22b42ea84710186 0x259e29185bf06fe) (w 0x23f24b8c47d0355 0xdfc29f804b08fa 0x25041b1852e91fb 0x85c2e481dd101a)) (q (w 0x1aec0f380650cfe 0x12044fc87f50e86 0x100c33387f108f2 0x23f43fe88611012) (w 0x81c34e87c50fe2 0x14fc29d81f90096 0x201c1bf84a312ce 0x11c2251c089000e))) (q (q (w 0x1f1c40646678096 0x23f62e487f490c3 0x1fc41bc83a706aa 0x5de29188cd02ee) (w 0x14bc4b3c57503e5 0xfcc009835b0a56 0x8fc2be85c50942 0x181c0bb874305b2)) (q (w 0x21842918a5f0b22 0x1c00788070bb6 0x1ff425187f90112 0x175430e880d0356) (w 0xe3c4378a6882ef 0x1d0c2a58065071f 0xcf416a82d70f8a 0x70c28f486f8676)))) (q (q (q (w 0x4c55782cc8387 0x177c32b86010936 0x17243b1880d0622 0x48c19d880711e6) (w 0x1b5c36786df0c92 0x1fd43fc833d14d2 0x25e40918a748a3f 0x1fc419e8a690dbe)) (q (w 0x175a36bc5d70916 0x147c24287f114ea 0x1b7c4bc86d70ffa 0x1fe419e812314d2) (w 0x1224537451f9552 0x1394122892491e7 0xc84325877f046a 0x264410086710e1e))) (q (q (w 0x16142c988090806 0x20143cd88070f3e 0x99c36d86b70006 0x29a436f8649059a) (w 0x28f2001c123067a 0xc30a879b8b72 0x121424187f10ffa 0xb342e8831f0fea)) (q (w 0x29a44e086df0c92 0x1f6c47987430246 0x147e3fc833d0a3e 0x147c30e85cb1019) (w 0x201604484a302ee 0x20043e282071131 0xe342a2854b00a6 0x12243a148998716)))))) (q (q (q (q (q (w 0xcec19e88989303 0x29a44c087f49133 0x2264359886d0b92 0x1874404880d0806) (w 0xcf440287db0c46 0x128c28f85d30ff2 0x1fd2402c1770112 0x20143f88485131e)) (q (w 0x22425181770a3e 0x201431287fc900b 0x128c04481770a3e 0x5de15b852c8113) (w 0x29da251c0610299 0x23f4320851f85aa 0x128424d844e900b 0x17761bc85dc9133))) (q (q (w 0x272a4c0c42b089d 0x15ea4e5c8070026 0x148c29749d784ba 0xf941f3861893f7) (w 0x28c612d857a8c33 0x175228bc5170ba9 0x18942eb4a6f8c52 0x122c3f8886f14e7)) (q (w 0x11f43fc85d10fb6 0x1b5a53ac4830fea 0x1f6c53a88090c56 0x1d0c23e87f90ba2) (w 0x6ac24187f5091a 0x5bc0ae87428daf 0xc4e0415d90da 0x297c2eb82d90e86)))) (q (q (q (w 0x1acc4fc85451002 0xcf43f8840302ba 0x1fd2001c6d70ffa 0x1f6c24287431532) (w 0x175c47285d505b2 0x272a001c003067a 0x271432b8aaf09fa 0xc7c193877f0bbe)) (q (w 0x2034188828d066a 0x217c2e487db0ec6 0x175424287f50ba2 0x1aa436b87fd0676) (w 0x1d0c0b781230dbe 0x57600187c50a32 0x175443788f30fb5 0x21b40b787430bae))) (q (q (w 0x100c2a589f90d66 0xc3e2815d0fe2 0x1682001c6d70ffa 0x297c2c0815d851a) (w 0x264445689750e0a 0x12043a1833d0a96 0x1ff423f87f10806 0x23943ff46b38dae)) (q (w 0x17543fa86b30f8a 0xe00187f912b6 0xce2359c28d0f89 0xeac01480c7119a) (w 0xf541e58a5d089a 0x245c52b893504b2 0x172440287f506aa 0x148c4068599100e))))) (q (q (q (q (w 0x31e001861d10c2 0x23f2402c3d508a9 0x174c06348618c82 0xc30e880d10c2) (w 0x27e454f86ba818f 0x1f1417e88618a96 0x176c11f82d90fb6 0x263c001486f8fe2)) (q (w 0xb64359886e915b 0x22b43fa84890d0e 0x100c406816f0e86 0x31c36b87fd0fe2) (w 0x29da359c0030c3a 0x1f1440085230b5a 0xe342a5854500a6 0x1acc36d86b70716))) (q (q (w 0x203406387f10806 0xcec403833d0c3a 0x31e00186d70ffa 0xce219dc47911f9) (w 0x30c51b8a710182 0x58427284a708de 0x1f120b0c4270a1a 0x1ba448989910a3e)) (q (w 0x17243fa820b02c2 0x1fc419d8003067a 0x1b5c3fe80c70ff2 0x1f14146886082c3) (w 0x1f6c17e85db05b2 0xcec0b08743047e 0x5863f880c70ff2 0x30c1ea84fb1395)))) (q (q (q (w 0x113415d86330a62 0x109c1aa89691516 0x176c53b847f11fa 0x58406387f908fe) (w 0x148c0bf40c38f8e 0x1f143a182db1222 0xea4041808100da 0x1fc423f85db06ea)) (q (w 0xfdc20484030e4a 0x1fe436b87fd0186 0x1a7429f4081818e 0xb12061c3751222) (w 0x25041b185f90056 0x7a4105852f0a5a 0x20453c40c785aa 0x148c06140038006))) (q (q (w 0x58600181748103 0x121447e417588fe 0x5fe00188090fee 0x202419cc6270ba9) (w 0x1c2c0f3433b8006 0x1fd40c286270bbe 0xcec24784850e86 0xc404817f101a)) (q (w 0x5820bac1750ff2 0x175c16b87db11e6 0x58600188090c46 0x272c20b80910171) (w 0x95c485850309fa 0x1c944b782a10452 0x1dfc02980610ec6 0x25840a680d301c2))))))) (q (q (q (q (w 0xb340fc831f0292 0xcf447287db1382 0x202431180890f3e 0x25e432481230006) (w 0x5843a1816f0dbe 0x297a044c1750fe2 0x2794400817f8b0a 0x1b6c35b80890f8a)) (q (w 0x1d0c001880902de 0x1ff40ba87f102c2 0xc4438540898dae 0x5fc04c416f8bbe) (w 0x1ff404480031012 0x1ffc0b087430dae 0x2243fc895b0fea 0x58600188090c46))) (q (q (w 0x5d62e485d108c5 0x20240448a170ff1 0x5d43fa40898006 0x1f1400188090112) (w 0x188c472400382c2 0x58620685b48113 0xe820bac61f1541 0xdcc1d4417f86aa)) (q (w 0x79e2768508830b 0x8aa150c1e914a5 0x10b4237433b840e 0x14bc543852a882f) (w 0xc7c19844638b7e 0x148c0f5852e8a3f 0x159c30f85fc8bf3 0x3d416046338bbe)))) (q (q (w 0x1124297469d83d2 0x1b5e17e83328d67 0x4c00680170d8d 0xca417746db9052) (w 0x3d408286c685df 0x11bc1bf847681eb 0xa5c2d8447788e6 0x1c9630289430b12)) (q (w 0x7ca3a1c4830ba9 0x14ac12a8763805a 0x233c2fe85b90a5a 0xfd23bfc6270ace) (w 0x3f5881e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1703885830509216145507382959587332),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(14,13356032097),(56,17181712537),(59,972890232943943813),(64,1053968221316128936),(67,1630375),(68,16174719145),(71,53199119357155448965939336),(74,138551150149788),(75,7674638256168252801039),(76,8412530502476195242009),(78,415998331756530938785947517062),(80,131401304367238),(89,62870046267194771252543621),(97,1053966572048687272),(99,636377653200402804079133630633),(102,972894631594926228),(104,7748447747163028619411),(121,1153054011731583152),(122,7822234722908043788372),(139,66498484090639526938181777),(143,14647012050794166018052),(152,118211795476633),(157,117658348617879),(159,15973785798),(171,14295572633),(172,116560313163828),(174,13577312605488242360361),(176,9445818464105263603888),(182,4161241110),(183,9445872508951535722653),(185,972895730770976904),(186,139104395583647),(187,8707894651363075236021),(188,118761685926095),(191,8449581680390435315910),(192,8855446076609772716231),(194,972891882614497416),(195,75566313316602463133253778),(196,85838345315539249942134796),(198,13490266265),(199,176473294159880),(205,623989487689483388551901184148),(207,1288081172555046926),(208,544758000333941088814342766726),(211,62870636590030026458628232),(213,1843416),(214,1843353),(217,8265105231903792234648),(220,1031448573777313925),(225,77379554490089514531545245),(226,67102393467516392284758158),(240,270242367599198216),(243,1585320401323089951),(246,140751784050841),(249,810742502202318980),(250,1026915284316102788),(251,1026919682631049348),(256,1324083581899038726),(261,14430150840),(265,10367286364749420593160),(282,14499618255385133416482),(287,14496997529),(299,6383316631413488566420),(306,10551960975468025602070),(313,34154847844943360432480276),(314,633901773564589932844028493986),(316,153937466564628),(322,1585335794821480533),(323,175925887344657),(327,4169450589554852831249),(332,633898146676450617914761142417),(335,1153060609002741965),(336,129757741490345),(337,1153058959734988959),(341,102266662445202),(356,34088081997846),(367,16980476092),(370,122060220833927),(371,8265118742703144231064),(374,2547999),(375,9224218816401206665373),(387,8633927506343123763357),(390,1261048030589820950),(395,1135011022027194523),(396,125909249663140),(398,17181614233),(401,175930249535519),(412,16980517080),(413,828755251175686279),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,16174030943),(425,7969930301278451204229),(433,954875284611965060),(434,1026932878649892996),(435,1026937276964839556),(439,1468216364308684806),(443,579421832775745762476176982148),(448,963883583378350214),(455,31435281372250444272967688),(465,51679127093273),(470,15053020595190753755202),(472,923326993851793540),(474,932334193106534532),(476,89464347903039054343880729),(477,986377388634980484),(478,119860593524899),(482,128452353245149422426816524),(494,14429913241),(505,981902380739747986),(506,71939277553794800009076881),(512,1585320401323008017),(515,111225787599528250736975889),(523,999919528296767638),(537,1135039063399366860),(561,8449559153044570308740),(565,10920981438528873611272),(571,8191327264454925795460),(590,138552693194805),(593,1261048029516054545),(623,1135030266232471708),(625,7859218307238809895077),(628,103366442524835),(632,77379554476576516559077533),(651,123709890953425),(652,17181515929),(655,175934678728752),(659,61150491679154695724429164440912732168),(667,89464679944432381115809817),(680,76171182140342292813521032),(690,2515288693821595319438654726225964),(699,125356406186036),(700,1080994217999302828),(701,1135039063399170220),(702,12081062043),(703,633901471333153051283839123660),(705,201218077605934),(726,636377351153428858003856367752),(729,17181712585),(748,139103322177720),(750,125907571646599),(761,15369552038),(764,125907236102277),(772,130856783405215),(773,23689920560),(780,140751515803838),(790,3579091732646768853000),(791,14351864145614343290884),(792,14499438098204019703812),(793,139104396026076),(794,1139536614974136484),(795,14352044302795457003554),(796,14942159955973048942596),(797,66497856775239681491239059),(798,15089733908562725355524),(799,1153038616421261446),(800,14295834808),(801,436899746759016496),(802,176478126571600),(803,125358553669716),(804,3547447),(805,3579091736498750930966),(807,3318029),(808,138553767673942),(809,3481873),(810,3252501),(811,1153060609606656188),(814,123159530176565),(816,3514649),(817,15100977305),(818,3416349),(819,7969961829224420794503),(820,3383583),(821,3514655),(822,3547423),(823,17181712599),(825,3252519),(828,180871340670984),(829,3481897),(831,3547433),(832,14499618272979467206722),(833,14794766178158820032578),(834,14610298719827390726178),(835,14295695513),(836,15089914065743839068194),(840,508960090381320209),(842,13490389145),(843,3449143),(846,69217792390006045798506643),(852,3547457),(853,3252551),(854,3318087),(855,14942340130748496445506),(857,8449626718586067517589),(858,80273342496803),(859,3481929),(860,1076488966285656226),(862,126034501605920164077404172),(863,14610298737421724516418),(864,756685010740740136),(865,1026900988382969956),(866,900800198816596040),(867,954843394345042004),(868,1134987379439861884),(871,3416405),(874,170979897163798),(875,175930249560117),(876,3449175),(877,981901280825409620),(878,14496899225),(881,1080944183911415920),(886,972895730300797075),(887,963850593599782998),(889,170428463259667),(891,684627416702812184),(896,3481969),(897,1008886589873487968),(900,810728206269186100),(901,9445872513900143747260),(902,657604719426961424),(903,20804460575),(904,3121473),(905,23018848278),(908,623994626029900987564490457236),(911,1053966022829768839),(914,5192923329041194579897064396963997),(915,9445872513899875238061),(916,900799093062967305),(918,76170739166224114201731097),(929,17181712597),(930,77380587633869427754893516),(945,887308094182588581),(946,8449437547607555735699),(959,9335137994716076212392),(960,711649014467035166),(973,2056430),(974,1153060607727452318),(976,98966516506685),(988,109961766567999),(1002,1139543212849496240),(1006,102762421323924269040902169),(1013,7969930299079092543621),(1017,99136086640987943144554504),(1019,1974488),(1021,3394583752915957235732),(1025,3579051193653321211912),(1026,8744729585569586774164),(1029,31435650392705809278074888),(1031,17181614281),(1037,972895731106103431),(1049,1126024166489415858),(1050,963857187447447575),(1064,131403720032308),(1066,21475328031),(1067,16980492510),(1068,123159530414176),(1069,959366236432547868),(1070,3579091739243838603272),(1071,3579051193653321211926),(1073,16175112390),(1074,3468379737509561810952),(1075,3579060201952221798408),(1076,12618009843414641926169),(1077,972895731106570438),(1078,3383639),(1080,3383607),(1081,279244069295800328),(1082,18858098710),(1083,34086538362900),(1084,3416445),(1085,3121505),(1086,140754468716734),(1087,140753462083795),(1088,2810137),(1089,154487692648470),(1090,3468379739158829252625),(1091,270242367599198228),(1092,170430141284383),(1093,140754468831452),(1094,17247764533),(1095,7969952822025367224453),(1096,7969952822025367494789),(1097,16980476124),(1098,1062970470419103796),(1099,14496997545),(1100,986407079945396372),(1101,977380080823631924),(1102,119302649348120),(1103,62870636590033324993511560),(1104,140754468700348),(1105,2892087),(1106,2072792),(1107,123159798841440),(1108,1153058958661370015),(1109,2892119),(1111,124259243991206),(1112,3514721),(1113,15101255864),(1114,176478126587984),(1115,6936804533563037032601),(1116,972895731106521238),(1117,101715093651496),(1118,140754468831420),(1119,7969930299079226695815),(1120,139103322210492),(1121,2629943),(1122,72541747719780215866728457),(1123,689132662241525788),(1124,977380085454143540),(1125,138548666343448),(1126,15167725703),(1127,9445872508951536042172),(1128,2150158270771006118241827568320546),(1129,968391031027835033),(1130,140753462124734),(1131,9445872513898734067869),(1132,21476401200),(1133,125357748363336),(1134,972890232944377992),(1135,3416373),(1136,119307279974472),(1137,2072760),(1138,17181352105),(1139,9335052421375286984858),(1140,1080989261941514281),(1141,14905446625006743552034),(1142,828759099801927815),(1143,1139548159779184797),(1144,1022420481855627428),(1146,1022418282630906004),(1147,122060220833942),(1148,1017935026519163058),(1149,20871364668),(1151,1135011021691650204),(1152,972891882211311751),(1153,828761849185280148),(1154,131951059410985),(1155,32987899224086),(1156,1031448571361468580),(1158,954864831465685016),(1159,141297445634072),(1160,124258102870150),(1161,3449161),(1162,175930249445421),(1163,1031448573777617060),(1164,1017933926403367090),(1165,138552693424152),(1166,137454927200319),(1167,101716705206406),(1168,1585329197751697481),(1169,125354527137816),(1170,77379886531457549583270047),(1171,118759336771736),(1172,118759336640553),(1173,175930249445405),(1174,31435650392705809278091272),(1175,14430052536),(1176,140754468847838),(1177,5608458756888971116553),(1178,76171182126845240645615812),(1179,999917878962176201),(1180,9335106447525834768546),(1181,3449129),(1182,623994323983116211369488777349),(1183,1139536614974398660),(1184,1139536614974398628),(1185,9335106447525364908189),(1186,95668787273862),(1187,109413085282471),(1188,3514711),(1189,170430141087775),(1190,1139534965237235890),(1191,23689936956),(1192,436900847075967036),(1193,188572754493532),(1194,123314603042287727034376258),(1195,130870057179804107303755784),(1196,175929444237353),(1197,17181630677),(1198,1333122667527872547),(1199,1400671166997774358),(1200,20804001817),(1201,138000387637410),(1202,1153060607593251003),(1203,71637304344289428509073540),(1204,972895731106570441),(1205,8117540287063797440645),(1206,1002751380351690879196421210116),(1208,1843415),(1209,3121433),(1211,1067478469435760772),(1212,3547417),(1213,810733700538114069),(1214,14647012050793696116740),(1215,9445741889717794308248),(1216,990910679572709523),(1217,99135643779503741924089881),(1218,8855464086055177527368),(1219,1261030437330010129),(1220,1017933926738911410),(1221,34156213156237184021954608),(1222,8633913990596103823522),(1224,99136086609449551411879961),(1225,1261054626854281224),(1226,163279154626568),(1227,8855419053362740494448),(1228,13577871053491706593360),(1229,125909248548901),(1230,31433842382079911780335624),(1231,34156139369260889183748144),(1232,34155881083315910609543238),(1233,138553766936661),(1234,141302546006116),(1235,17247993968),(1236,4746623650774252489188737853563013),(1237,990912328638914717),(1238,1031448573240516772),(1239,435807185773826451725500874887),(1240,2695449),(1241,1585329197751697485),(1242,34155733401264832295149588),(1243,900799097895395409),(1244,18858098736),(1245,756683907134595081),(1246,37782510914157411832086536),(1247,67103463518287554891923598),(1249,122060220833993),(1250,16980361406),(1251,47833453633556),(1252,238047019081735),(1254,3449113),(1255,2629913),(1256,1585335794821406800),(1257,279249566853939220),(1258,170426852696089),(1259,1135039063399170189),(1260,1261048029516038149),(1261,140754468847806),(1262,16912261155),(1263,170437120409622),(1264,16913301539),(1265,139103321841823),(1267,77380587498732848476881044),(1268,130857052070089),(1269,1703885830509216145508482672541700),(1270,138551887700040),(1271,108312969494662),(1272,8634103167071704154212),(1273,18858098748),(1274,16174858406),(1275,8117535783463230546077),(1277,15369535652),(1278,986407080080064710),(1279,139104395952316),(1280,27716468758),(1281,972888033719287889),(1282,194065480204296),(1283,14905446625006944854050),(1284,139104395632813),(1285,981902380337037398),(1286,176473294143496),(1287,238045945315336),(1288,10367538587771379154952),(1289,68916741670855888258367620),(1290,68916741670855888258637971),(1292,21542453270),(1293,138552693194853),(1294,132504440135846),(1295,5192923331761462141452026243301538),(1296,141302211068070),(1297,12101951378659562012680),(1298,1157543316030038182),(1299,70730204155725630730969234),(1300,64382642513860942950875268),(1301,16175054945),(1302,16913170533),(1303,20892801507336),(1304,1135039063399170237),(1305,116011765661830),(1306,594278926672802243065335120008),(1307,120960709206164),(1308,7969952822025031950483),(1309,15973761223),(1310,1949922),(1311,9445872513900143747292),(1312,15101001881),(1313,9297915671219567656989),(1314,436900847076171798),(1315,4169450606599229636625),(1316,1085493419445756077),(1317,15973761121),(1318,1585320400987488287),(1319,436899747228540950),(1320,16980517048),(1321,15839568036),(1322,1974456),(1323,15839568068),(1324,15369535597),(1325,977399327914262568),(1327,15973785697),(1328,972895730972303556),(1329,12544240884268099248148),(1330,563003285842878486),(1331,20804255779),(1332,188022327394329),(1333,137454323122354),(1334,53332488675359),(1335,16980386008),(1336,990910679573217413),(1337,1843384),(1342,8117540287063193264261),(1343,130857052004553),(1344,15168299209),(1345,8449455562006065258644),(1346,140754267545822),(1348,71637304411861567680061588),(1349,8449581680390569533588),(1350,972895730502500488),(1352,1153060607928737949),(1354,140754468331679),(1362,17181352089),(1363,139103321948317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562892,get4 s1562892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3400980170ded 0x3f406847538ea6 0x48c166479f8856 0x90a3e3c8710f8b) (w 0x18042fe825b05c2 0x213400689968fe3 0x31415a82aa8feb 0x135426287f48ff3)) (q (w 0x1ffe21689fc8ffb 0x20062ea861d13b9 0x200424285cd0f4d 0x1a6c4a4845c9003) (w 0x1e5a403c889024e 0x1d9435a48098b96 0x1e9a35ac06f00f2 0xd5c1d347658b92))) (q (q (w 0x21364f981489053 0x294a430c28d12b9 0x170c160486f8ace 0x123416b85d8915b) (w 0x13340f883628bb3 0x159c3a1852d0a56 0x1eec3d98523119e 0x1e4c3d1854b0a92)) (q (w 0x16cc31485d705aa 0x18a42d948f38c52 0x1eec43787b291fb 0x23f43d1854b0a92) (w 0xb543c988f3056e 0x1e9a479c6290bae 0x23bc3a1875b1326 0x85c33e86610bbe)))) (q (q (q (w 0x1e4c47981d103a6 0x176439d85d705aa 0x16cc3d141d18c52 0xb543c981d100ca) (w 0x18a42ec873b0bae 0x85e09182ce83a3 0x24942ecc1ef0c69 0x28bc3bb85010b26)) (q (w 0x148c52f87a300ca 0x74c3d5809908fe 0xb5c39d87b7039e 0x1ebc47287930bae) (w 0x2492479c5d503a2 0xc442c982df0ae6 0x1394276875b0eee 0x1e9c52f845d01c6))) (q (q (w 0x1e8c40084850f66 0x25240a6814900ca 0x48c167869b0cc2 0xb5c39d85d511e6) (w 0x1edc0e781d30bae 0x23943c981d10f5e 0x1dde2c289da83a3 0x11d62e2853308e9)) (q (w 0x299a479c52313d1 0x8fa461c3351186 0x18740e8490b891e 0x25be16b83dc83a3) (w 0x230c4ab87070b41 0x1eec14684030a96 0x16043d180650b0a 0x1ebc3968a5f0102))))) (q (q (q (q (w 0xb5c3c9873b12e2 0x115c0e887b705aa 0x100c04087a28e5b 0x257433f87070b42) (w 0x1edc52a87bb051a 0x1cb40e889e1041a 0x255e0e889e09187 0x1c042cd855914a5)) (q (w 0x12c420189210dd6 0x82c23f87a70f46 0x1efc4ab81e90bb6 0x1eea4abc72d03a2) (w 0x1e4c4ab895d94aa 0xd8a461c72d1186 0x14bc011895787a2 0x7a429185ad0a5a))) (q (q (w 0x15142a587b30f26 0x188c23f87bb0f46 0x1edc2eb85db0416 0x230e461872d03a2) (w 0x1efc2e38a5f0f65 0x230c4bac58103a2 0x1cb639688b30f5e 0x1efc31287430ec9)) (q (w 0x7444ee48b383a2 0x7b616b81ec9187 0x1efa0e9c1d3042d 0x16b210bc1d10b92) (w 0x34c02985d711ea 0x1a6c3308149029a 0xb540e887b703a6 0x1cb43d5812303d2)))) (q (q (q (w 0x1e9c343873b131f 0x230c3d982d5042e 0x8fc24787a2842f 0x74c2d0873b0806) (w 0x19dc33f88710e0e 0x85c3c9828d10c2 0x1cb43d588b30f5e 0x85e45987af12ea)) (q (w 0x245c49a82bb1009 0x1ecc1aa8a570a46 0x1edc32084851002 0x1efc3b2859903a2) (w 0x56c35a467783a2 0x148c2ed85ad0e76 0x1ecc16a88e5131e 0x1edc2a585450f26))) (q (q (w 0x1e8a0adc21703a2 0x1d920adc15b0cee 0x7443df87f7090a 0x25720e8c15b0f76) (w 0x1e4a10bc2d702b6 0x19840a680650112 0x1cec09181d30d36 0x1eec0e887a3042e)) (q (w 0x56e39687ab02b6 0x28720e8c4b90a1d 0xfb41c04217840a 0x202235ac53d0cef) (w 0x162c0b0472d82b6 0x162e1e583aa82c3 0x1e5a3b2c5851479 0x16ca3c9c15b0ba2)))))) (q (q (q (q (q (w 0x9742bc47a38c4a 0x12bc4d947af87ae 0x1eee26886008f67 0x184a400c6290e85) (w 0x250c22e84e50b26 0x1d6c26b85df0c02 0x19844a4814901c2 0x73c0e981230d36)) (q (w 0x1e9c0ad87970f6e 0x1cec39687bf0f26 0x18743c987a7063a 0x18020adc72d0f7e) (w 0xf0425e41cf89ae 0x187439687be83a7 0x56e0ad87ab12b6 0x56e0ad87930f4d))) (q (q (w 0x275a25ec02d06c5 0x187c3bb461387ae 0x3d608480f48e5b 0x5ba084c47f02e5) (w 0xb4c34e416f8c3e 0x1a7616b868682e7 0x195a203c545080d 0x15342b246578bbe)) (q (w 0x10941d784228acb 0x5ce15381728847 0x195a212c42b1429 0x30437646578c3a) (w 0x12a425783ac8ddb 0x56c06f896c895f 0x279c2dd8a888e77 0xc4426b86010c0a)))) (q (q (q (w 0x5c513475b821e 0x88c1cd85b50b1e 0xf440fa857906ca 0x114c15f8243005a) (w 0x17840ea8259089e 0x155c2dd85bd0bc6 0xc4446b89e70c0a 0x1d1a111c4d7021e)) (q (w 0x6622abc7291266 0x24c22c7c6050f5e 0x131c46b47778c42 0xe6c2d747938bc2) (w 0x1e5e43882ce8b5f 0x12f23d3c88114d1 0x117a25ec52d079e 0x220c0a447ab8232))) (q (q (w 0x1ede091814a8f5f 0x18123dfc84513e1 0x1172187c56f061e 0x44451441198232) (w 0x202609282ce900b 0x1502422c36508a5 0x181c2e248618b26 0x100c20287329103)) (q (w 0x22ce2c9861a9107 0x1c7638e84090f1d 0x150e2a185530d71 0x1ae620484051039) (w 0x166c2d0824b0ac9 0x474277845c9187 0x1ac6358836e89df 0x532499c5bf08a5))))) (q (q (q (q (w 0x56c317495d823a 0x18c60ad86308c5f 0x25f231ec15b0c79 0x56c31c496d82b6) (w 0x23ae0ad88ea8c73 0x1a12344c15b0d11 0x56c31b468582b6 0x8d60ad82348c6f)) (q (w 0x281a468c15b11a1 0x56c002497582b6 0x25f60ad89ea800b 0x295a08fc15b023d) (w 0x56e2b38523097a 0x263e23c84890e95 0x264e41084810e91 0x265e41686271055))) (q (q (w 0x26ce3aa84891055 0x270631c86750401 0x74e0e986830dc1 0x264a341c63911d5) (w 0x18bc32646e1931e 0x100c2d0406780ce 0x193609187ae8c5f 0x4c381499381c6)) (q (w 0x20f641e8017001a 0x1d4a4e5c63d0759 0x25d24ebc4d9098e 0x277619983370642) (w 0x6960cb81a50331 0x15044c6c1d71319 0x279608e87ae93c3 0x27a611b823d0629)))) (q (q (q (w 0x27ae103837f0a7d 0x27c627584e70d7d 0xd5c083848708a9 0x27ce0228380890f) (w 0x27e635f86ab06dd 0x23424fec9790295 0x18f43584a078ac2 0x14b43b1852a8d63)) (q (w 0x2856092845c8ec7 0x234250bc04b1289 0x40418d4a1d864a 0x86a15ec2bd0582) (w 0x13c3334a2780ca 0x1bee34486fa8ccf 0x1f12157c2af066d 0x15744cf48fb91f6))) (q (q (w 0x15542a98a3c9453 0x114408184e08aa7 0x273c4ae4555889a 0x283419b4a2f866a) (w 0x7e00f897c941b 0xff41c983c30a1d 0x25f603283928787 0x294e34281fd12d9)) (q (w 0x142428684ab12a9 0x299e026838094bb 0xcc618082890661 0x29d60918035059d) (w 0x29de10082350ce1 0x862200c4b50801 0x29e61b78037007a 0x2a4253dc59b1095))))))) (q (q (q (q (q (q (w 0x1d3439b87570c42 0x26c0284a878e82 0x26e178851e80a3 0x148c28fc5850a79) (w 0x2a3e2dc852a9513 0xb32548c5930eed 0x2a243f64125824a 0x15cc0f94a938fce)) (q (w 0x60e0c18332952f 0x24f2121c5530485 0x154c2d6493d8aa6 0x250e2a989428b5b) (w 0x24d2183c553060d 0x154c2bf49358aa6 0x24e62a989388aff 0x32492c5531249))) (q (q (w 0x154c009400d8aa6 0x5e2a980168027 0x9d238fc5530e3d 0x154c50f42758aa6) (w 0x26a62a989a8943f 0xdda14cc5530531 0x154c3f843778aa6 0x30e2a980c28fe3)) (q (w 0x202392c5530e49 0x154c4f040818aa6 0x154e2a9898c93c3 0x75c3da8a890f79) (w 0x160c13f85a2931b 0x4ac364427f8b36 0x2a6e00687089533 0x23aa54ec28d0b45)))) (q (q (q (w 0x5c3644a9f864a 0x2a8e1b4845e9543 0x2aa600b80131535 0x15ae0f2856b0a59) (w 0x2aae00680170d81 0x90a556c2a31249 0x3a43be4aaf8656 0x4c5504ab18e72)) (q (w 0xbe44754aa1801a 0xc0c3af42f385e6 0x1d3407487e49567 0x1fc42668752956b) (w 0x1ddc43e85930b22 0x2ade31085df0e7a 0x2ae60ec81d50581 0x2aee3aa80e90fd9))) (q (q (w 0x25ec39b80ef0e81 0x1f9c074874e81df 0x22ce19588b292f7 0x5ac12180930ea5) (w 0x275c0cc819502d2 0x177c45985911286 0x7a44fd41698e7a 0x18844a188a0957b)) (q (w 0x15602a814c9143 0x90a55fc11d0291 0x141214ec297053a 0x2b0643e89db07e2) (w 0x3400b80130031 0x66414a89429587 0x24620980910172 0x180205cc2550c09))))) (q (q (q (q (w 0xf2c1d24ac59272 0x2b2654888a0958f 0x154c45985b90a85 0x134456445438486) (w 0x2aae0098aaa9593 0x494100c2670401 0x178c1214acb9012 0x364073863c959b)) (q (w 0x2b461fb850c959f 0x14fa113c251044d 0x38c3a646b58d6a 0x38c39c4ad38eda) (w 0x9541134ad58eb2 0x1eee31487ba844f 0x1f9a4f9c9f30459 0x79431a4ad78ab6))) (q (q (w 0x2b6e2c4853c95b3 0xbbe121896305dd 0x80e14b82030459 0x22da4d7c06b135d) (w 0x15cc12148b78622 0x2b7e2c98a3c95bb 0xb141838ae191ea 0x2b96181877295c7)) (q (w 0x1be03c806f0d91 0x14bc29683d10af5 0xa9412d831a80f3 0x2a0c47a82c10a5a) (w 0x255c296431b83d2 0x40418382c495cf 0x41419d86c895d3 0x8ac1358ae90636)))) (q (q (q (w 0x7a40b9806f045e 0x17242e687c11092 0x416354870680df 0x5ce32b857905bd) (w 0x6ca037c8e300dd 0x1bc22b843514e6 0x6ce56783ac80df 0x1b7a115c03d0d61)) (q (w 0xac4ab426b93fa 0xcea015c52f0a5a 0x17343a7431b80e6 0xe961b383a48677) (w 0x90a4abc61d11c9 0xafc16282a503c6 0x26ba575c30713fb 0x17244d149af8536))) (q (q (w 0x2bbe1b48a6895db 0x16b2576c95715d9 0x148c55e8af1873a 0x281e2af8a0695e7) (w 0x1bc2ed8af311c9 0x1c22037c95715da 0x233435a412b8256 0x2bd6082833495db)) (q (w 0x1bc57bc5c90fdd 0x16044cc406f91c6 0x25524ccca5f14ae 0xb540374af9959e) (w 0x26e64dc814c95f7 0x29a257ec0610522 0xcd257fc14b070a 0x228c4904b018506)))))) (q (q (q (q (q (w 0x2c162cb861a9607 0x2b22583c7f70fd9 0x532564c7ef0f32 0x17343f34a119422) (w 0x2bda585cafb1613 0x1df427c8b0d938a 0x1f7a587c31f064e 0xd8c49a4b118f46)) (q (w 0x21544f1877c9627 0x1a7c46082f11286 0x1f943cc80ef0f8e 0x1d042e487ef094e) (w 0x2bec106806f1176 0x215c13b87f0962b 0x139458bc5df138a 0x1fbc31484a70f32))) (q (q (w 0x249258cc7e50b92 0x1df42b984f913c6 0x2c5458c89e5112a 0x1fbc31484a70f32) (w 0x22ec3a08b0b0b92 0x2bec3f2820d00de 0x1df42ef88a893cb 0x18a44f2831f064e)) (q (w 0x2bec3f285c90fde 0x7e41b485f29153 0x21b41688a6913cb 0x48c36986cd0c92) (w 0x21cc0fc8a928d9b 0x724391806115fa 0x25c3914b158246 0x22140cf827b00a6)))) (q (q (q (w 0x1964336833512ba 0x1f1c3be86df0d3e 0x139427c851308ba 0x9dc45040978246) (w 0x1fbc43e877709a2 0x3bc58a80970b92 0x83445d87410f32 0x25e0d586250a4a)) (q (w 0x1a6c330894915fd 0x1b3404b8439059a 0x1bc45d87410246 0x2c2c57d87e5041a) (w 0x2bec3f28b111152 0x25c58787e4812f 0x22943f7409795f6 0x1b3657d80970962))) (q (q (w 0x12442ea861d15ed 0x10d404b85070706 0x83403788bb08ae 0xf44e0488595f6) (w 0x21c443682d114d2 0x98406c80e70d3e 0xbc44a1884d0666 0x1d842e985df0c02)) (q (w 0x12c425986cd0fde 0x25c3cc8003094e 0x1bc45d87410246 0x642366cafb041a) (w 0x20c0e080b1035e 0x9743f68a470e46 0xb7c2ac856f04a6 0x1e6406980ef1286))))) (q (q (q (q (w 0xcac49288770656 0x17243f7861d138a 0x293c522877d09ca 0x48c04b87990d9a) (w 0x83403788bb0e82 0x2c657d88850fbe 0x276c30085931285 0x1fbc3b0861d0bbe)) (q (w 0x1e6425384b10966 0x29142728b0c835f 0x25c058831f035e 0x22ec57d87410246) (w 0x1dda037c20d00de 0xa9412140978b22 0x90c2a98ada8163 0x1dde2dc85e30d9b))) (q (q (w 0x34c0c9802503ed 0x1ebc24f82290396 0xe7c20c85fb04e2 0x16c44ed84e50a0a) (w 0x5d40b088570b6a 0xc2c4a1829d0b1a 0x115c3fb84910626 0x13345544025886a)) (q (w 0x4bc54c41f7897e 0x7944848228853b 0xe7e1b689ca8627 0x117416783e10455) (w 0xc9c403422b88be 0x29622d8c4ed093f 0x143a2fdc59b068e 0xa4450647af8812)))) (q (q (q (w 0x14c501480780c2 0x70e27c81c290ef 0x27c2442c5d100dd 0xa4419a48a98ce6) (w 0xa6c14a82429213 0x1c4e389845c8537 0x272e20488b51211 0x242501c9550a19)) (q (w 0xc8454f409189b2 0x228626888a0941b 0x1a22527c5731179 0x2a3c2fe4a5984c2) (w 0x9d2547c57106a2 0x180210bc2171286 0x12fc3f842759286 0x177c43e8ab71522))) (q (q (w 0xb644714a918e7a 0x140c2c888569533 0x2ade2818924953f 0x18042ff89d70ade) (w 0x1cf42ef82a31286 0x275c2b98ab695ef 0x177c4a186010bfe 0x275c54745ff8e7a)) (q (w 0x271427e85030ea6 0x21f22ffc5ff0656 0xfc62ef861507e2 0x117230ac6771221) (w 0x12fc555426b84d6 0x2a3e32489de8cef 0x249255bc3cf14ad 0x21f41958939149e)))))))) (q (q (q (q (q (q (q (w 0x2bee2c38540949f 0xe9600380430749 0x2a5e2958a970a5d 0x2bfe1ac81f10a5d) (w 0x14f2025c04b0a7d 0xd642fc4b0b8b26 0x3400986c48bf3 0xdcc57d4b0d802e)) (q (w 0x90c2a98b0a95f7 0x24fe1a8893e9617 0x2302587c4c70c01 0x15bc12145118a22) (w 0x15bc19482429623 0x2c5616f872d152a 0x29fa1ccc3990b69 0xb6c4714a7f8b0e))) (q (q (w 0xe6c12785b69633 0x148c52b87630a5a 0x148c52b85d5097a 0x12f600381f28737) (w 0xe6e2b3839b0efd 0x2c22194c329155d 0x10d41cd85b78ba2 0x189c58a439b8c4e)) (q (w 0x1d4c28c86c4955f 0x2c5600680170026 0x2c5258dc25d0321 0x2b7258ec4c709b2) (w 0x13642fe4add8bc6 0x140c5864b1f8ae2 0x232416d4b2189fa 0x23262e888e30baa)))) (q (q (q (w 0x2322591c0570299 0x1c30a48c98c3a 0x2c9e54a8942964b 0x26c4ed458f8b1e) (w 0x26e2ac858105be 0x1aa438085a30b42 0x168e28686f10dd6 0x1812593cb270c01)) (q (w 0x2b764a1860115ba 0x2a5a170c2e10629 0x2e431a431586c6 0x26c54e40b98ae6) (w 0x1b44354870102ba 0x26e30e828d0da6 0x143427288d91389 0x1c1c38286a91162))) (q (q (w 0xa3452f858102ba 0x1b46201854b1612 0x27142f9871f0701 0x22543f881f90ae2) (w 0x16442c981f704e6 0x148c2468a3d0e82 0x1f942e687e70baa 0xe0c2f584570da2)) (q (w 0x1f0c3f6828d0f32 0x23242e8861d0bbe 0x1b443f641f78736 0x12363e3865884e7) (w 0x1df44ed895d063e 0x19445089e30b26 0x18743cc874101de 0x9cc3f2861d00e2))))) (q (q (q (q (w 0xe6c2e887c303ee 0x134456e41f79192 0xe6e45a833684e7 0x33e06784a107e5) (w 0xbba250c33d0d61 0x2ae457542ef860e 0x1b4627489fc8d63 0x281a19ec33d13f1)) (q (w 0x456546d38a9a 0x24604180908003 0x8aa382c61f15ed 0x80c2bc422b8006) (w 0x113c1e88365073a 0x7d427482a50486 0x14a40d0800704b2 0x16f430185c308a6))) (q (q (w 0x43c16284d7057e 0x1d6c11141a18622 0x88e0e089ae8407 0x17fa1cec6211521) (w 0xe9448f45298c3a 0x10341b9816115f6 0x12440ed8aaf0a0a 0x177c3fb8765150a)) (q (w 0x211a0b0c6570c3a 0x1e4c0b083a58b9a 0x115c21a83110f76 0x15e616b861d0bbe) (w 0x2a14300849502c1 0x27d20b0c61d0bbe 0x24e4138826d0732 0x1cb424881db02c2)))) (q (q (q (w 0x18743fb85850eca 0x10d41d2816185ae 0x13944c9439988ae 0x20743b38747150a) (w 0xb5c2bc83990b66 0xe6630e85df11c6 0x173442b85910f7d 0x24c22bcc64d09ca)) (q (w 0x29b42c887390a06 0x17fe30e8579162a 0x17fc301c5cd1075 0x1e4c46b8657094e) (w 0xb5c30e85df0622 0xcd44e782788bff 0x21f418f833b051a 0x195c30084dd092a))) (q (q (w 0x188630e85df086a 0x221a3adca951271 0x1ce23ddc2f10246 0x12cc5368939152a) (w 0x1eee3dd87370e7a 0x24e4272859310ad 0x1db43a687b11326 0x17fc310c6210f76)) (q (w 0x17fe146861d05ae 0x22dc16f825902e5 0x17fc2eb48a18622 0x173440b45ff8c3a) (w 0x18741cc85ff0b66 0xa9441987f48733 0x24e412186570c02 0x1d9430e85df131a)))))) (q (q (q (q (q (w 0x20ce1a089108bff 0x4c00b800d077a 0x22d62918793163e 0x29ac0ec82e90485) (w 0x137424a849710fa 0x18742ef86570c02 0x22de2918a3d0b26 0x22dc3dd87b11271)) (q (w 0xb5c30e85d9086a 0x148c51e859311c6 0x195c25f8b0c8f77 0x16cc3d289391182) (w 0x17fc14688b50f76 0x187451e85910b26 0x149429185d90bbe 0xc7c16643998732))) (q (q (w 0x139432c887d10e2 0x193409182790b67 0x1f24485861d0e7e 0x1943db43998732) (w 0x1edc2d9826a8f6f 0xcec135c0650246 0x29441d2433b8c3a 0x26a19dc33b05ae)) (q (w 0x1d3c5438a630806 0x1e4c32b84a70af2 0x17ac0bd831111ae 0x152c30e85df055a) (w 0x1874310409b8676 0x18741354579851a 0x13e424f873884d7 0x9ac24fc39d09ca)))) (q (q (q (w 0x26e19d809b0af2 0x15643c5875b05bd 0x1dbc259899f14da 0x187420185cd0f6a) (w 0x2284301828d0a96 0x166404d82d71482 0x279429b409b8676 0x197c436867b14d2)) (q (w 0x144219dc7b70cb2 0xcec39e839d1272 0x164c24885ff051a 0x176451e82d70b22) (w 0x149429185d511c6 0x115c21a861d0136 0x1cfa04dc3990706 0x1cb416b831f0f8e))) (q (q (w 0x195c33b433b94aa 0x164c24889391182 0x238c51e82d70b22 0x17343e885230baa) (w 0xe0c04d87950c3a 0x7dc22b84350732 0x21f443889de8137 0x19340a484e50cb2)) (q (w 0x293c3ce43998246 0x12cc46b8736873b 0xadc2984511894e 0x15e62b883510cae) (w 0x16ce28184fd0ea5 0x17fe3a786631075 0x29b42728a4f0ef5 0x19de1ed84a08c43))))) (q (q (q (q (w 0x1eee2b381770e15 0xda429f81f90731 0x18742db89c70a46 0x16de2e887408733) (w 0x238c04d82d90732 0x18142f18b108733 0xe6243ec9430c02 0x229204dc09b12ae)) (q (w 0xf3c2fe43998922 0x22e04583c48bfb 0xfd21e2c3ed14cd 0x160a1fac5030b22) (w 0xc84192836b0df6 0x116c3178a9d049a 0x21b43808337066a 0x1bc437286eb0d52))) (q (q (w 0x100c146854b0a1a 0x116e2fb852c849b 0x1964438886d0455 0xeb2115c123029a) (w 0x12be25789551452 0x8ae56780570455 0x21b425486e51405 0x12ba37dc45d148a)) (q (w 0x12be37d84eb09ce 0x36407385470456 0x2b3a115c28d0246 0x117437d86df1392) (w 0x22ac3d946fb8246 0x2b3c25083ad14d2 0x26e2450c0d901ce 0x1bd42c148ab80be)))) (q (q (q (w 0x115c0b08a50916b 0x38c3ae4161886a 0x4c41948b78e7a 0xa9c4bf8a81001a) (w 0x8e412c82c30b82 0x1e4c45e865702e6 0x34c21a84570622 0x2552464c1610c3a)) (q (w 0x156426e899f0926 0x177c45e86570c02 0x151c31e875b0c3a 0x1d5439c80ed051a) (w 0x1d44288874f0e6e 0x2f409181270252 0xc30e85df086a 0x8ac3b940bd916e))) (q (q (w 0xc07187710ede 0x7f418f82c88457 0x12bc272863d138a 0x3741468547148a) (w 0x1d3c39b875501da 0x18742ef87510a22 0x100c50840dd8006 0x1dcc03285450696)) (q (w 0x374071822b0ede 0x2f60b088c9017a 0x14c4248858d0b5d 0xadc2ea88b7143e) (w 0x1c2c52a816f0612 0x18742ef84350ace 0x13b4527878e81bb 0xfc418f871309ca))))))) (q (q (q (q (q (q (w 0x2c7c3c987f50f7a 0x3b6091861d0bbe 0xb440a682110b39 0x1a9443889cd0e02) (w 0x160419a869f0d46 0x13944e28931063e 0x48c30e828d148a 0x129c22b80dd01da)) (q (w 0x22f42ac85df11ae 0x293a076c61d0622 0x1d4c53687390a06 0x2c7c25380ed0e7a) (w 0x18742ef879311ae 0x13b45278ad481db 0x58645b861d09ca 0x38c3b886fb0ee5))) (q (q (w 0x293c2bc85b282df 0x29b43a38ad511c6 0x1d442888755049a 0x3b445b816102de) (w 0x115c05e80dd0006 0x18740fb85df0136 0x24e432b8b20817b 0x177c3c18175155a)) (q (w 0xe7206eca090c3a 0x2a9405e40ed8c3a 0x1f4205ec61d03ee 0x188452241618b9a) (w 0x1d7c46b84a702c2 0x26c39f80e30246 0x1e5430e81f70bbe 0x7dc30e8aa5017a)))) (q (q (q (w 0x10243228908817b 0x140c1958b0482df 0x8ae05e860282eb 0x93629185911479) (w 0x2b4c3c98b1f107a 0x8ac552861d0bbe 0x2f430e809b03ee 0x38c2e6876e817b)) (q (w 0x17fa115c5df11de 0x8ae283822b0b9a 0x12fc2e2801707e5 0x90c4608657054a) (w 0x28f42ec85931272 0x22dc2ef8523049a 0x177c477843508ae 0x26c0fb86630456))) (q (q (w 0x140c55440bd817a 0x195c263856f155a 0x1e64012887d05be 0xa8c38280e90246) (w 0x177c04d80ef017a 0x7de3e3869e804b 0xb9c1fa422b866a 0x1c6c173c58f13ae)) (q (w 0xd2e4e5822b0e7a 0x21c44e68a750299 0x12be34f86a3073b 0x48c19a87e91142) (w 0x139c42b816901d2 0x10d41a584e509d6 0x2ad455d80ef01a6 0x272c115871a82d3))))) (q (q (q (q (w 0xb4401e84a08697 0x494073812314d2 0x1cf458e87f08a23 0x271442b85910a22) (w 0x21b41a584e509d6 0x70419a869f10e2 0x177c0778a9502d2 0x940018ab51576)) (q (w 0x6420b4c5d50136 0x974111870902ce 0xb7c0b984c71352 0x7044a1858f0122) (w 0x2463cc8723152a 0x1cf438d81c105cd 0x9ec148809101d2 0x2aec07780d3086a))) (q (q (w 0x48c0d78a448123 0x2c74593417381d2 0xfc427281730e7a 0x2440b4831f138a) (w 0x3bc2ef80250baa 0x187405e809b156a 0x1d1c07487de804b 0x2aea012c09b004a)) (q (w 0x1bc048c5450672 0x22120b4c0bd0136 0x941c184910122 0x26c21a845712f6) (w 0x131c00b4025817a 0x93454a870915ba 0x2c7c3cc85f90bba 0x228c28740918bbe)))) (q (q (q (w 0x2f404880ee82e7 0x14a430e809b01d2 0x941cc809b01de 0x2ad2012c43508ae) (w 0x26c0128ab10b62 0x2b22048c8fd004b 0xa5c2c487d50a26 0x5a42a28abb10fa)) (q (w 0x3bc26885eb12f6 0x18a405e806f0f32 0x3a404887df004a 0x5c54d40918136) (w 0x15c427b84f30e3e 0x17ac44a89e30f3a 0x244139823d0c52 0x134431480e90f32))) (q (q (w 0x16dc04d80ef004a 0x2f44ab80bd1532 0x24e44b28242804b 0x75c0ed851e8123) (w 0x5c00683448137 0x4bc09540bd8026 0x1f0c2a487e681df 0x4be47e88228257)) (q (w 0x2aaa0b4c3691445 0x4ba0c8c4c309a6 0x10642da412f901e 0x6e40148454835f) (w 0x1c9c445422386c2 0x73c39b425d8bbe 0x130c2698752839f 0x234086819884e7)))))) (q (q (q (q (q (w 0x12fc26686da811b 0xd2e291891685cf 0x2b0a1ccc7f10e59 0x6e2288c4c309a6) (w 0x1da2289c52303d6 0x23aa268c4c909a2 0x18ea17fc2f505fe 0x139422e451f81f6)) (q (w 0x91c19b4529938a 0x14a2123c2f90562 0x21b43e2831f0246 0x15be13c865910e2) (w 0x21b43e2831f0a51 0x14a613c865910e2 0x20522bcc32711f5 0x19cc000412f825e))) (q (q (w 0x73a2c6c6850c72 0x1fc20e7c2f105f6 0x1ce4195859104e6 0x139427689c510ae) (w 0x177c01287490e7a 0xb8c53542738c3a 0x2c2c222843d0c02 0x1d3c291863513f6)) (q (w 0x1cf415881dd0b9e 0x22942ef861d039e 0x9d626b82748563 0x129c20183990ea9) (w 0x1ce454a85090a1a 0x1a4c43888b10e1e 0xe662ef873d0d1e 0x1d041cc82b11631)))) (q (q (q (w 0x1d2430e880f0e8e 0x127c3a68273004a 0x5c19f42b18ade 0xd841ad83bd0026) (w 0xe441a4839e8733 0xdb443243498726 0xdc250439f80b2 0x12860908b22893f)) (q (w 0x18fa2b7c121073d 0x24cc1f18365000e 0x2b6c2b685670faa 0xabc10d4297852e) (w 0x198433d86a7055f 0x15b6146814d0cbe 0x23a440e8547102d 0x10a41de83408b1f))) (q (q (w 0xde41ab834f0856 0xea41d5844f06e6 0x75c1a143bd890a 0x16fc215853f119a) (w 0x113c22a8023072e 0xa5a1dec485077a 0x12143928217040a 0x135c43e85890672)) (q (w 0x1b6a10bc2db0c4e 0x2a5413a4297961e 0x152c2b645af8bbe 0x13ac24f456d80ca) (w 0xaba24fc45d08be 0x1432157c6a90cfe 0x1aec378899108b2 0x100c146856d055e))))) (q (q (q (q (w 0x2942157c54b00ca 0x1ec42d74217842e 0x27043cb456d8eda 0xe7c28683250dca) (w 0x249417884e511f6 0x48c2ef825d0c02 0x1d9c2018511055e 0x394070875d0ee6)) (q (w 0x16ce54a800301ae 0x440eb81db0d69 0x115c2d985af0b6f 0x200430e856d101e) (w 0x14422b6ca9f01c2 0x1cb404d87f10b5e 0x38454a8a9f0ada 0x2582288c61d0bbe))) (q (q (w 0x100c28686f10c92 0x1d6427687670ee6 0xbcc33582648adb 0x222411588fb0d36) (w 0x18e42b6872d063e 0x1d643b384ed073e 0x48c00187710eda 0xbce2bc878884cb)) (q (w 0xe7e1d783b30a09 0x9d42a980110d69 0x297c2eb859305b6 0xc2c12e880f0a46) (w 0x177c30e84d70c02 0x1d1404d82168a0b 0x1e74179839f0a0a 0x135c30082f10616)))) (q (q (q (w 0x1874407851104ca 0x34c22b88010bbe 0xac406b80e501c2 0x250c32b829684cb) (w 0x177c3d48a95153e 0xbc42bc42978c3a 0x1c3c3c242f3954e 0xe1c33b430b804a)) (q (w 0x534434850d006e 0x1a6c33089491162 0xbcc41184ed0616 0x1da414b8785023a) (w 0x394070802504ca 0x2832132c2b101ae 0x134c55442978e76 0x1fc427e850305e7))) (q (q (w 0x187c3968a850546 0x166a151c5df0f32 0x15c438087e70a8a 0x16042868aa90dd6) (w 0x24944ed84e509fa 0x225412e87f10ab2 0x100c2ef87990bd6 0xc2c26182f28617)) (q (w 0x2a7c1518a950fda 0xa8e30e880f0fbe 0x177c30082f110a9 0x1af2179c6a90c3a) (w 0xd2435f83850aba 0x1f9c0be81650a8a 0xc7c126896d033a 0x2b0455480d501be))))))))) (q (q (q (q (q (q (q (q (w 0x135c26184d30ec2 0x19b448982f3094e 0xdac37886e70dd2 0x100c325850d06da) (w 0x1f7c3ed87e908ae 0x13b408e861d101e 0x20043f282a30efa 0x99415880250fc2)) (q (w 0x1b940c181e6823b 0x85c3e387610d3e 0x4743f6872d063e 0x20043f282a30efa) (w 0x9413287e10f32 0xe6a08ec2b101a6 0x1e720b2c403051a 0x8f43a2817d873e))) (q (q (w 0x135c2d782750a0a 0x11720c1c61d0bbe 0xa24342896d0252 0xccc19b8321064a) (w 0x1bc437286a910da 0x1cdc07580db0a1a 0xc22b81cf0306 0x9cc2ef87510e7a)) (q (w 0x1d343aa84030e82 0x203c3a382b11002 0x47401287490c3a 0x18044f487f081b7) (w 0x1cdc17d8951094e 0x36c3968217063e 0x9cc30e85df0e7a 0xac406988010e9a)))) (q (q (q (w 0x4743a080250e92 0xa34148872081b7 0xf1c1f3801281d7 0x4a60fa82c2823b) (w 0x1c3a0c1c4290899 0x261a093c12712be 0x21c438741cf8246 0x9d621485c4842f)) (q (w 0xe42151c0bf0745 0x178451f42b18cf2 0x295c2c384450732 0xbce19c856714be) (w 0x251422380070251 0x4a613889390122 0x27fc4bb82b91265 0xe0426180071116))) (q (q (w 0x4a44fa83eb0ea6 0xce439682f30b82 0x115c5158a550eca 0x203c39e8a09053e) (w 0x1c4bb41ed83da 0x6441c0888b08a6 0x5244fa80d307d6 0x17042df86590252)) (q (w 0x1d9419c872d0676 0x203c50484571456 0xc7c3e342718246 0x1940a686590e5a) (w 0x14c2138c12304e2 0x1c2c3fb82b7088a 0xae62ef86330ace 0x2c3400384c31089))))) (q (q (q (q (w 0x150406983eb0702 0x16fc32c81290292 0x1cb42c282170b82 0x37451587650672) (w 0x282414f845704e2 0x37604d8123101e 0x7b2094c2b914a9 0x20f206ec12901ba)) (q (w 0x14a2094c4c309a6 0x5320f6c12301c2 0x9c60328123091a 0x23943f2429f8f9e) (w 0xfc418f829f03da 0x4a609484d70eda 0x233c3bf85b902ed 0x5de2b38a3f14a2))) (q (q (w 0x7b6193848d157d 0x2bba04bc4f7012d 0x7e432c854110da 0xa7e0918873029a) (w 0x277215cc30f0121 0x12dc28742fb85fe 0xcd2187c3fd0617 0x9f617d832504fa)) (q (w 0x1e6217dc0631259 0xa24506433989d2 0xc2a19dc3370666 0x8c42b2430b87fe) (w 0x1a0437a827f0b06 0x8c620188c30a9e 0xcec17f83251601 0xd44b6427f8d5e)))) (q (q (q (w 0x15342a78a7a8693 0xe6e17f833a8723 0x9fa0c2c40f0309 0xe1c23043a38616) (w 0xe1e18789f10a1a 0x14aa1f5c6ad0ce9 0xff620d83cb078e 0xbfa223c10708c5)) (q (w 0x10a44d542ff8e76 0x52439d839a88c7 0x18c439d89d88737 0x8b2246c6710cea) (w 0x8a225bc229056e 0x9ec443426f84de 0xabe15789b489d3 0x1cb4032831f053d))) (q (q (w 0x4bc3e7874d0b0a 0x36c06e8627004a 0x1fca06ec627063a 0x19ec201828d0a4e) (w 0x1fd2282c7010d6e 0x24e432b86010986 0x1ef43c78a9f152a 0x139c11845118bbe)) (q (w 0x2644282850d07c2 0x1bc41e185110806 0x25e410b86b70e02 0x48c0a686590cbe) (w 0xc03288e90bd6 0xa3413985a28463 0x23a411887550806 0x85c3bd423181b6)))))) (q (q (q (q (q (w 0x6444908a9f0dca 0x2a540484191894e 0x1d14300830902fa 0x177c0c8817d84ba) (w 0x115c11887950fae 0x177c0be419181b6 0xfc418f822a82fb 0x5f426184d3161a)) (q (w 0x1f243a3881d051a 0x37422b81910f4a 0x4a40be419181b6 0x64409787b10e9a) (w 0x374012845701b6 0xc7406d40dd863a 0x200430e80dc8253 0x212c201839081bb))) (q (q (w 0x5f623e8a6e825f 0xbca0c8c587027d 0x183452f42318c4e 0x4543f087e311ee) (w 0x1f9c16685c90e1e 0x21c431287e50b8e 0xc0c19388550d3e 0x1f7c4908a9284bb)) (q (w 0x7e42ac8a5706aa 0x21e445882cb0bde 0x1a7c35086a710e2 0x1f9c2e487e10666) (w 0x2a8c2f942738b8e 0x852163c1f9058e 0xd540ee87df0a96 0xb1c2918a570a5a)))) (q (q (q (w 0x21e449d85ef0ab2 0x1a7c35086a310da 0x1fb43f1828d066e 0x1f9c13986230262) (w 0x1f0c2e485c70fc2 0x12e416b877d05b2 0x4c616b825d0606 0x1fbc09886250fc9)) (q (w 0x294a098c2d70ec2 0x111c226421583f6 0x152c317425d88aa 0xb1e1938a2e84e7) (w 0xb2e2ad85470b39 0xbce29e89470a75 0x1712082c1050b3d 0x1f8a184c1d903b6))) (q (q (w 0x1b6a1c8c7e1004a 0x2812223ca0b004a 0x1314231451180ca 0x53400d814888c7) (w 0x2734379863d0a4f 0x14a634f86a310e2 0xd40cf82ed1295 0x53414280050066)) (q (w 0x196437282a30a4e 0x48c276821703da 0x534051850c8067 0x48c3e386590dca) (w 0x149c1a4814c83db 0x19244bc86f305a2 0x13ac1d684010de2 0xa04342868903da))))) (q (q (q (q (w 0xccc19a830105ee 0x7b60fb812314ca 0x7de431804f1511 0xa061a0834308d9) (w 0x12e436389f70031 0x154200cc4a70962 0x2643e642a38046 0x75c0ed853e85db)) (q (w 0x10063d683750693 0x153e27f84fb1551 0x7540ec82390579 0x1e43da42418482) (w 0x172c45287c080f3 0xf7416b87090902 0xaf600a800b0022 0xb04120802501e9))) (q (q (w 0x75400881d905ae 0x1b0207ac2bd0f5a 0x12244524241851a 0x172c3e080250d8e) (w 0xaf43d680f50e12 0x4400580150e7a 0x76c0ea852c81eb 0xbc417e8338857b)) (q (w 0x76c0ea83188583 0xf7657a862e8673 0xce629683390af5 0x15461c184570b6d) (w 0x75e0ed81d70a79 0x177c45284650611 0x542a886ef0692 0xcd2184c0110016)))) (q (q (q (w 0x2c00a82d50482 0xb0419942418022 0x1aa436b87990482 0x90618487c10de2) (w 0x16dc4ad84271101 0x248425886c703ae 0x5418487c10482 0x76c008800b03b2)) (q (w 0x22044ad41d78706 0x109c0ed81d91496 0xda44d0807883b3 0x27143e084b10692) (w 0x1ea419387790a02 0x75411c859903b2 0x16dc0eb831f03b6 0x8e419c40798706))) (q (q (w 0x22920ebc1db03aa 0x9436381d9890a 0x1e9400880150016 0x171c3e041db80f2) (w 0x2c2cc81d70d86 0x1002005c0150022 0x2c03c87a503b6 0x1e626581128017)) (q (w 0x75e00589710f61 0x76e00581ab0f61 0x1ec40ed848b0b6d 0x52a005c1d70016) (w 0x11f4236414b806a 0x13d400583430682 0x76e1808a0c83af 0x18744ad42398676))))))) (q (q (q (q (q (q (w 0x23942e887088483 0x1b0412086c70c3a 0x2712160c335051a 0x129c2728adf0fe2) (w 0x1b1420189210a1a 0x20f41a288a508fe 0xeec1d883b503ae 0x22c430e85df0016)) (q (w 0x652160c2c10d4e 0x67408081c702c6 0x234c3368ac309b6 0x4e437882f10606) (w 0x45428489510f02 0x11b423884e50a02 0x406364883d0032 0x1b1c2e689350f7d))) (q (q (w 0xec41da834508f2 0x2c19f85990776 0x640b7870d0202 0x20f41a18341067e) (w 0xed416086c903ae 0x6600583b10776 0x11e4080c5c90d8d 0x642e5870882c7)) (q (w 0xa0200cc2c10d92 0x1e04005850102c6 0x1b220b1c019064e 0x1e042808163138a) (w 0x6600c831f064e 0x39e06c80e70c71 0x1b220b1c47908a1 0x2a5c3df41958b96)))) (q (q (q (w 0xd142e586c90b9e 0xed410682ad067e 0x75e00583bb0762 0x2342160c4850899) (w 0xc2625a84ab09d6 0xed41dd84851619 0x113419cc00b0762 0x10060058343067e)) (q (w 0xe841d380830841 0x1144042807888cb 0x100419c83a708ca 0xd0c1a0833f0b32) (w 0xec41da83bb161a 0x75c36082ad0016 0x111c08086c880f3 0xeec00c80790203))) (q (q (w 0x1e600583b50762 0x1e603c88970e11 0x6403c84850201 0xec41da83bb161a) (w 0x216c22940798016 0x20ca080c4a70972 0x1e6005834500f2 0x1b020ebc3451221)) (q (w 0x15142a587bf157a 0xec41da833f0776 0xb3a19cc0790016 0x20f409181011606) (w 0x238c53986f70d92 0xd1435a81f90d0e 0x1e41c18343067e 0x282c03786c705aa))))) (q (q (q (q (w 0xeec1d883b50032 0x40619c82ad0016 0x2c080834103ad 0x282c01281948203) (w 0xeec1d883b50032 0x65608087090016 0x1b0c08085cf0e11 0xcfc1d885eb126a)) (q (w 0xce62cc83450016 0xce4364815701b5 0xec41da80191416 0x1b1c080800b0776) (w 0x12242aa4401832a 0x1b2454b80dc88cb 0x65436384010672 0x282c19f83450202))) (q (q (w 0xeec1d883b50032 0x1e603c83830016 0x7e0a6801f029d 0xe6a080c5e504e9) (w 0x5320cac6a912f2 0x18940e142758246 0x1fd400680788387 0x1a8443c85ee8673)) (q (w 0x17bc38889588737 0xc221dac3030763 0x143c28682630642 0x2852184c3370666) (w 0x23b21ddc0011152 0x265410d406b80d6 0x13ac1b588648803 0x155625a850e8aa3)))) (q (q (q (w 0x9fa2aec0650c59 0x142418584e709d6 0x19844bc86a70de2 0x15964ac89a68617) (w 0xf76146854b07b9 0xfe627583f90c95 0x58a2b3c42702c5 0x58e213802d0052)) (q (w 0x5322b6c3d514ad 0x244201dc0590076 0x1314006404b8096 0x10ac51c459b89aa) (w 0xcf61f0833c8b47 0xc1618285610bdd 0x16842af89f10815 0x1be436585830b3a))) (q (q (w 0xf8453c86ad0d56 0x2024133845f041e 0x48c00287c50232 0xa4a107c05b00ae) (w 0x18e4346812100aa 0xccc13188eb046a 0xc5c0cc4055866e 0x16ac1d541218326)) (q (w 0x99e262844e84c7 0xc5e21580fd089d 0xf862918a3b027d 0x1382205c7a10761) (w 0x1c8a22fc3af076e 0xdc4006455f8106 0x157c1d5437186ee 0x157e29181b886ef)))))) (q (q (q (q (q (w 0x1f7a2c1c5450fce 0x16860b185831386 0x16841d3849506e1 0xd5c03e83ab0792) (w 0x29c40b185830fbe 0x58e23c84270f32 0x12541f283c91551 0x2aa22c1ca6106e3)) (q (w 0xbca2d0c4150822 0x14b41f6857b046e 0x24d41ac89ef0702 0x24291804b009a) (w 0x3fe07f815e8b57 0x1f821cdc39b1255 0x4b438445af80de 0x13438445b38266))) (q (q (w 0x1362df842b0096 0x4c626184c50261 0x1fb437886a91211 0x103c206850b0e46) (w 0x2aa41b983a907ee 0x284c22784a70262 0x554193804d019a 0x122436e85d50d0e)) (q (w 0x1df42d987e309da 0x142e0d687e501de 0x1340258a8b0789 0x16cc2858a5f0a46) (w 0x122436e81ad0fca 0x1c8c20282fa809b 0xda41f783e30166 0xbee031880a8167)))) (q (q (q (w 0x2741e2c5910a81 0x1c8c20282fa813b 0x129c3f28141013a 0x1f0c3f387df0a92) (w 0x1f7c2a480b310d6 0x9c1ab8aa90fce 0x129c098834706c2 0x1f945388451019a)) (q (w 0x2436e87c3035a 0x12242ea804d000e 0x9e343815302aa 0xd7424383c90755) (w 0x292c1f68aa90702 0x16fc21384290096 0x1f943438155004e 0x1c24486dd035a))) (q (q (w 0x9043f74027809a 0x13409487e2809b 0x2aa2026c7ef0c3a 0x27141f884fb156e) (w 0x175c24082da813b 0x2b62059c20d0baa 0x2cc3e181298a46 0xb7c0bd861d05c2)) (q (w 0x2743f7804d0722 0x225402683910c3a 0x165c42b409d8fde 0x250c2638aa909fe) (w 0xb7c04e8761163e 0x18742ef8799112a 0x2763f7804d0722 0x131c059c24d1551))))) (q (q (q (q (w 0x50630e879915ba 0x13740a9c49714d5 0x90c17481410fe2 0x153c4e2885704ee) (w 0x177c3cc85710ae6 0x1341c885070c3a 0x1f9204ec09d0fde 0x1341c8809d12e2)) (q (w 0x2c243f0409d8fde 0x2662026c04d013a 0x4d4140409d8712 0xac20a0c477026e) (w 0x23dc236811506d2 0x9a170c42708f2 0x57217dc5b3020e 0xec00f43ef8806))) (q (q (w 0x25f40a783b9086e 0x152c3ed874100ca 0x25e43e1828d0806 0x1bfc48987070cfe) (w 0xee633787e2803f 0x1f8a202c4bb0769 0x10de23e84830b5e 0x14b429783d10545)) (q (w 0x235452542a383d6 0xb844e887e087a3 0x15744bc84e50de2 0x1342a58065061a) (w 0x15a452b42e18806 0x13762c189c28977 0x44c1bf85b308e1 0x153c23741138e12)))) (q (q (q (w 0x17402c896c88df 0x15a600484768a17 0x6d40b8816709c1 0x93456b40ef81de) (w 0x28ac3f6841b153a 0xfdc0f386eb0e02 0x1341e48371094e 0x3bc38441718fca)) (q (w 0x2a403a80ad00d2 0x1192054c3c906e2 0x202c1a38a4b0b7e 0x1f943ef804d0bd6) (w 0x10741db83e709b6 0x17ac1e484a707ee 0x5c43be40ad809a 0x2b403f80a90f86))) (q (q (w 0x2a602685eb00a6 0x1e6424085b30ad1 0x1a603480750e12 0x4ac2a5885114bd) (w 0xdc403487e30152 0x1fc3e187e50fbe 0x218c0fb838080d3 0xa6c047854280eb)) (q (w 0x2a643f886a80ff 0x2b63f285150a2d 0x143a077c3750ffd 0x129c26287a1129e) (w 0x5c60ac804c8257 0x126430b831f0256 0x13405683f706e2 0x9e013815e8257)))))))) (q (q (q (q (q (q (q (w 0x2b4283831d09b5 0xf24095804d0bd6 0x109c236415f8e82 0xc7c3e241f788f2) (w 0x143c37886490c32 0x1f8c0af83f7094e 0xdc455483e303ee 0x2b4283812b09b6)) (q (w 0x4ae02685eb0792 0x57e2a3855b1539 0x13455484c502b1 0x2a2c2bb429b8792) (w 0xa6c26f8485092e 0x2aa4311841b0bd6 0x141c1e4812b009a 0x4c4343431d815a))) (q (q (w 0x1d0418582788263 0x137c18e80d30262 0x188c3f6829b0ec2 0x129c3f487db1552) (w 0x2b428385eb0792 0x24d2098c12b009a 0x121454583550b7e 0x156c2a3899e8537)) (q (w 0x40c3e1829b0fce 0x166402685eb031a 0x22d42cf429b8522 0x1bac36982350e02) (w 0x7b43d78a65064a 0xbdc14d87410246 0x1c8c14886910602 0xfdc3f487db081e)))) (q (q (q (w 0x136c22f83d9094e 0x141c1e48131076e 0xa6e02685eb015a 0x1f0c0e0860900fd) (w 0xcc18680530efa 0x1e643ed8123029a 0x1a4013407f82f6 0x1d040e384890206)) (q (w 0x143c378897900fe 0x166414d87df0846 0xf9c1b884a707ee 0x136c22f83e907c6) (w 0x2b42838131076e 0x1a602685eb0792 0x1fb203fc6230255 0x136a034c07f00d2))) (q (q (w 0x6041db807f83ee 0x1fa098c3c90836 0x1fe1e483b707c6 0x1f8c09586230261) (w 0x1342f5837100d2 0x24da095c0ad0a0e 0x2aa424b812b08fe 0x141c03487e300fe)) (q (w 0xf2402685eb015a 0x4d4384406986e2 0x2b629189ea80ff 0x41c08180f70225) (w 0x11ec17d846f019a 0x3041a040f7884e 0x3060fb82e511ee 0x234203fc13700fd))))) (q (q (q (q (w 0x2754286826907be 0x19a443886f1033e 0xc0417b865912f2 0x12ac069884d0292) (w 0x1fa43ed804d146e 0x153c1df84e5094e 0x1d0408d84f50fca 0x14043be832701ee)) (q (w 0x29c40608a368207 0x129c081842708f2 0x32c44040c18f32 0x1f9c3848a5f0a46) (w 0xd1c1c5854502c6 0x244c0a480d30ace 0x1bc437487c312f2 0x1fb4490840305c2))) (q (q (w 0x1d0421385d50fee 0x45423c80c101ee 0x23dc1b489710fca 0x40e3ef81f705ca) (w 0x64a083c4670c35 0x10bc37684710192 0x1f6416c87568193 0x14fc1cb89fa8227)) (q (w 0x4ae2918221044a 0x2462098c43111f1 0xc0c3b441358862 0x2c43787bc82c7) (w 0x64e3e0818183aa 0x6e629781b9067d 0x7c40eac0790dc5 0x2c3de41b98372)))) (q (q (q (w 0xa6e216894c8017 0x4a0c7c18f12b1 0x752080c5910202 0x1d2a170c0f90216) (w 0x1f3217dc749004a 0x862185c7cb004a 0x210218ec557120a 0x214c3ec881f07de)) (q (w 0xe2e1cc852a86e3 0x27ea1dbc5cb1071 0x148c1cc838b12ce 0xf5c1e98a5687b3) (w 0xd445638a5687af 0xf7e29188cd06f2 0xe9a1f1c7eb03e5 0x8021f4c341067e))) (q (q (w 0xc1a1b7c36f07d6 0x2a0c38c853d040a 0xb4c29181e90056 0x16e42f38b0a8057) (w 0x3c40a582d087d7 0x3c632a811f12da 0x47e1668201059d 0x52e09186d505a1)) (q (w 0xb9a04dc09b0015 0x12140bf42018992 0x2a627f80a882ff 0xfe2173c03d06dd) (w 0xa2c455436b86d6 0x74e1e081d28517 0x14121b7c3030735 0x17e41f4439b8a92)))))) (q (q (q (q (q (w 0xd4425d43c18bba 0xfe6180828687df 0x148c55e81e915cd 0x8c2d3822e8837) (w 0x7a420d802b0a5a 0xae1698523157a 0x24ba169c23711fd 0x48c522441d85aa)) (q (w 0x66412a802e8847 0xbe1e483c70242 0x157a12ac2dd0599 0xdf40c842cd83e2) (w 0x10a41a18013126a 0x115422885a307aa 0x105458641918a46 0x3ec4c042dd8822))) (q (q (w 0x29a419e845c81f7 0x164c177433d8246 0x117427582e68823 0x29ca173c12314d2) (w 0x76c19a441585aa 0x24820edc97513ba 0x1d0c416442d8a22 0x11be2e887ee88cb)) (q (w 0x11943ec8a7305aa 0x7e423544718c4a 0x268c43185f310a6 0x21b40328a6906d2) (w 0x119432f867b0cb2 0x48c0328625029a 0x119633184710eae 0xb6a235c59312c5)))) (q (q (q (w 0x8340a185d708ca 0x1d5a232c62508e2 0x1c6312846500e2 0x3fa232c96f1071) (w 0x120c0d5407b80f6 0x1c44b8883881ff 0x1b22038c7a3103e 0x6fc03d81b702ce)) (q (w 0x123c11f846e80f7 0x11c653481678eae 0x123c28c860f00f5 0x11ee08a81230eae) (w 0xd643f583d7005d 0x5440aa829d0b56 0x6fc11f85db00f6 0x1ecc0d9402f891e))) (q (q (w 0x139c27581490942 0x1464307802e80f7 0x1dd423d807b0eae 0x1aa44bc86e50746) (w 0xda423886df10da 0x115c406884f1222 0x139c27588530a46 0x1c44208a5f0b0a)) (q (w 0x183c0e2402f8fb2 0x16142478519146a 0x1dd418f89be80f7 0x1d5c091885f0592) (w 0xd1c0fc804700f6 0x24d4550804b0a7e 0xbc46683df06f2 0x148c12687d9051a))))) (q (q (q (q (w 0x210452f858510a6 0x264c3ba402f80e2 0x6f43ab816b02a3 0x12c29f804700f6) (w 0x23341ef83791542 0x934038884114be 0x12a457c407b8a46 0x108c32684a10c96)) (q (w 0x1b7c4bc81670246 0x1ec488836908e2 0x214c291880d109e 0x1c44208a5f0b0a) (w 0x1d5a017c7d9005e 0xc7c307822b0a32 0x214c3ec828d005e 0x1c44208a5f0b0a))) (q (q (w 0xbbc0a8402f903e 0x1d5c27287c105b6 0x15d430685d70a32 0x13f4550835114ae) (w 0x297c2c9881f005e 0xbe12680711082 0x1e4403885b11081 0x214c2a5802f805e)) (q (w 0x1c44208a5f0b0a 0x8440a6407b8fb2 0x196436f864905a2 0xc7c09187c708ba) (w 0x123c27283d10eae 0x207c3fb8a2b0b0a 0x151c2a48853134e 0x1c4420807b1092)))) (q (q (q (w 0xe04488407b8fb2 0x1c41a6884082a3 0x11bc16b8a5482ab 0x5ae2cc89a682cf) (w 0x148c14c839f0afd 0x10643b28a2b0b0a 0x1cd40b585d50922 0x117436f8979039e)) (q (w 0x5540b387570246 0x210421a84570f82 0x2ba20aac7d900e2 0x262a0b3c2ef03de) (w 0x1e440b387750966 0x1f0414685b10b26 0x297c2c0807b0fb2 0x1a5440f84031346))) (q (q (w 0x1c4420846f05ae 0xba0b5c15510a6 0x1c1a017c9a30706 0x207c0328371141e) (w 0x5ac3ab8123005e 0x5544d18a5f0b02 0x1ec3ec80711082 0x188c2c283d0805f)) (q (w 0x179427e861680f7 0x148c151841a82ab 0x214c40f85451092 0xb840f1831a82d7) (w 0x21220d9c6b105de 0x175c2ed85cd15e6 0x13403782d502d6 0x295421a802f0ba2))))))) (q (q (q (w 0xbc2e8804d05aa 0x1c6038884080df 0x1a74416806f08c9 0x6f6032885c82d7) (w 0xe440dfc5c900dd 0x15520e2c7e30fc2 0x13ac27383ad12aa 0xde445f41cf94ba)) (q (w 0xa762e3804c8533 0x102a0e2c4350389 0x226a18dc7610972 0x7163ef847f038a) (w 0x2a744cf817b003d 0x100c106828d0636 0x12c406087e0803f 0xc6e2bb804c8183))) (q (q (w 0x7c4c585ed031d 0x18942c087e50806 0xa343f385d707c2 0x29543f6829d0a96) (w 0x48c032804d0286 0x7e0a1820d05b6 0x7c0e281431251 0xd362e4804c803f)) (w 0x73a1acc2f702d9 0x7fc1b8c8b10a52 0xa0c19a82c90d4e 0x1ff8246))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1396277518532935699),(1,67),(2,207993875794555023565875363844),(5,1966243),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,968354193227153521),(14,13356032097),(15,810695765172494361),(18,16979255381),(19,534854478912727284358365380660),(21,5111763976437981993371424422903961),(23,1134999473396310101),(25,309514329482501458472519041049),(29,1261048030455603207),(37,124258102870167),(38,12080611380),(40,59847953106111429574983815),(42,29233155003409967067571155160699942528771351003140),(51,178283314408939000453610389508),(52,121510062096436),(53,828759099802001543),(55,138546787311701),(56,16912449632),(58,1085493418640654536),(59,972890232943943813),(60,80273342496881),(61,16174792801),(63,7932910687049342812212),(64,125908511432872),(67,1630375),(68,16174719145),(69,578524555094182224912445523076310490021892),(70,66498779238544706290983045),(71,53199119357155448965939336),(72,77380587498728999716487330),(74,138551150149788),(75,16980385999),(76,8412530502476195242009),(77,163),(78,7464493769923341982349129410977801),(80,131401304367238),(84,9445804941212290506950),(86,125908511170695),(88,815249950523097250),(89,1031444175126954036),(92,9445872502354264948909),(94,124809201172684),(96,7932910668354020941876),(97,124259243991208),(99,636377653200402804079133630633),(100,544758907212818263323842863244),(102,972894631594926228),(103,117661972979867),(104,7748447747163028619411),(109,139100301754455),(110,9335079439123485098071),(115,14942245541958624911366),(117,92368641335345),(118,9335083947669975376034),(119,120411020517577),(120,540419911934569628368545215825744027074564),(121,1153054011731583152),(122,1335320),(123,968391029953863732),(125,990910679572783251),(127,1843413),(128,8818561597860631429255),(129,8191322759758337179700),(130,11843318662559812943920),(131,9224444012877531635902),(132,118211258949768),(137,1135008819244761112),(139,66498484090639526938181777),(140,1540282755445891091),(142,1076480171736342663),(143,1396277515378671622),(144,623988277361513036796581281932),(146,170430141284371),(147,51682885550111),(148,139103590260905),(149,1031434828002959497),(151,13577884560991651110985),(152,1017935026518900883),(154,1017933924859789459),(157,117658348617879),(159,15973785798),(160,8191327264454925869188),(165,391851654649266201),(168,8338892204900095426694),(169,1126025815756857522),(170,140752186753183),(171,14295572633),(172,116560313163828),(173,9335137994716143583432),(174,13577312605488242360361),(175,13577366650332836921385),(176,125355600551976),(177,954848891298807869),(178,4169401061504159547433),(179,567032155258911508934968975513),(180,12101960436988187844616),(181,138550613057660),(182,4161241110),(183,508960090381336593),(184,14228553780),(185,170980568432720),(186,137452846440607),(187,9445872508951536042152),(188,118761685926095),(190,16980386007),(191,1031441426616492230),(192,16980418723),(193,990912329042010308),(194,972891332455571592),(195,75566313316602463133253778),(196,85838345315539249942134796),(198,13490266265),(199,4169234399177667166216),(200,41875489365342743288519534220527435908),(201,15369265276),(202,8782563164869021186698217254993926),(205,623989487689483388551901184148),(207,1288081172555046926),(208,1139527816062607517),(210,67405731857672160349945996),(211,62870636590030026458628232),(213,1843416),(214,1843353),(215,9445818464104860745873),(217,4868276012389459831964729418703005),(220,594280438199043157025853948038),(222,29319919527911915526496276),(223,16912146517),(225,1013430876934234269),(226,119309091799092),(231,1010265462141191375150966825026),(232,1585335794821365789),(233,2515281262251981731508037960089628),(234,131951194325124),(235,891805094995083396),(236,16980287689),(237,14906410432164667015209),(240,270242367599198216),(243,1585320401323089951),(246,309517049934625056153189687313),(249,810742502202318980),(250,1026915284316102788),(251,122060220833990),(255,2535581006945450578922962021638169),(256,1139534415615606868),(257,1153060607123431581),(261,14430150840),(263,10160523287737198720590383326507576750954724692044499332483427459269787657),(265,10367286364749420593160),(266,262463237744544753136515039236),(267,27716673567),(273,8449626720235536687237),(275,851281496253997222),(277,47832916951065),(280,1139543212245557345),(282,1769972931565568044),(284,14906410432165137170495),(287,14496997529),(288,16980304085),(289,102266259734690),(291,1441321209106374676),(294,1876175),(298,170428396429334),(299,6383316631413488566420),(302,567043036882735784835784442009),(305,77682376308355324911845512),(306,9334863232798682423321),(307,8080646798916378140820),(309,9334444354599540432916),(311,8818331890087829471368),(312,391853303916732441),(313,111225344864155832655675433),(314,153937466564616),(316,153937466564628),(318,1819630178432000029),(319,792315781208162599688567537693),(320,67103352950414751847989380),(322,1585335794821480533),(323,175925887344657),(325,279245718563242001),(327,4169450589554852831249),(331,262463237929012187275601289222),(332,972891882211385479),(333,1139534965237276850),(334,12080422964),(335,1071904544230940680),(336,129757741490345),(337,76171182104325590422462597),(341,102266662445202),(343,279803768539683866969412804633),(344,31435023117833409453539336),(348,77380587593326032837787810),(350,15839568035),(352,990909030104375492),(355,391839557940879368),(356,34088081997846),(357,111225787599531549271654441),(358,125908377051269),(361,138551150108828),(366,8302016732800453058632),(367,16980476092),(368,1080963426908545158),(370,122060220833927),(371,846780306532383525424421199897),(374,68916667739741308687400985),(375,6678505075586893078685),(377,130857051734184),(381,1139528367697231896),(383,262463237855234218180017823750),(386,14020088508101261893661),(387,851279847053607069),(388,58492522495126516876928237622786490412),(389,1139528367697362984),(390,1261048030589820950),(391,1585320400316342301),(393,8449626694393858932872),(394,5132016674573996467982646822371460),(395,990910679572979859),(396,125909249663140),(397,15302295604),(398,732933046185504256289761730598),(401,175930249535519),(404,105014904504479),(408,1441220607819104301),(412,8855419053362740609158),(413,1819630178902294588),(414,846783026726225683925705105414),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(420,1622179),(421,125908377215140),(422,12080291892),(425,7969930301278451204229),(428,68723637968918),(433,954875284611965060),(434,1026932878649892996),(435,1026937276964839556),(437,436896997912944662),(439,563009333223620637),(440,4783946788415424757743629685015920813199769606),(443,534852968530378161599099076624),(448,963883583378350214),(451,539065762171427619481254119213453312966665),(453,8707894651365021622478),(455,31435281372250444272967688),(460,1031444175731146949),(461,128452537753131901748846600),(462,15534018544539980185607),(463,1008928926440464542),(465,7140200496266596183360915615793181),(466,131956697071701),(470,15053020595190753755202),(472,4612194984565083177001),(474,4612194984565083021341),(475,138552827101237),(476,1153045211745271860),(477,6937351639313341500753323632164883),(478,990909029970157716),(480,69218973071693807485075592),(481,106397573658627413568462856),(482,13893157030),(488,140753461821537),(491,15369609357),(492,567042432309113992829350510724),(494,4169459609948582821929),(496,1949925),(497,4381515518200857899821476688994457),(500,65289410579971019784634500),(501,138000253395106),(503,132506520756425),(504,140754468593854),(505,981902380739747986),(506,932355637073141905),(508,175930249420817),(510,72543998803600184572494024),(512,31433842382078812268707848),(514,4612194984564613259293),(515,13577366650332836864017),(520,8818358913334592659613),(522,15100977321),(523,999919528296767638),(525,8449563658843288051844),(526,118210990350505),(530,8412688192242479177875),(534,34155733486834874482630678),(537,1135039063399366860),(539,8302012213255826374708),(547,9335034403677772824780),(557,9482765990501684060324),(559,1135030266232430748),(561,120410818732189),(565,138004749713570),(570,75566682269498885455364246),(571,8191327264454925795460),(579,990909029500002437),(582,730469250679269274514310184966),(590,138552693194805),(591,846780306532383502882956189700),(592,1261055727171215367),(593,1261048029516054545),(599,1445703310819639303),(603,6973684508163130572936),(606,810742502202318983),(616,1139534415614607388),(622,547234787291456600410657554484),(623,1135030266232471708),(625,7859218307238809895077),(628,797170121071312916),(631,1540281106178498585),(632,77379554476576516559077533),(645,14647043593583743614985),(649,125908376952965),(652,17181515929),(655,66498779238544706425299091),(659,153933305790469),(660,123624508162562816590659590),(667,89464679944432381115809817),(679,1004420928095289396),(680,29319661214948087363190792),(681,102266125492391),(686,29319919473868719998050326),(690,1441293176324718633),(693,1085493419445690537),(694,125908914118852),(695,423386198627786759),(700,47832782594073),(701,1135039063399170220),(702,12081062043),(709,8744729581171271827592),(710,551308944146907815804070660812997939740676),(711,1080989268317118505),(717,995412629462950021),(720,8302016732799110881332),(721,972894630655205523),(726,77682782100701645718757512),(731,14362935459),(748,1139536614974202029),(761,15369552038),(764,125907571646597),(765,111229624522298881059979333),(766,9445872513899808006341),(773,23689920560),(777,138554573168781),(778,8818561598410118725766),(794,1139536614974136484),(795,1751958533056086060),(796,1823994134176776196),(798,1842008532686258180),(800,14295834808),(801,436899746759016496),(803,125358553669716),(804,3547447),(805,3579091736498750930966),(807,3318029),(808,138553767673942),(809,3481873),(811,16980222140),(814,123159530176565),(816,3514649),(818,3416349),(819,972895731106242695),(822,3547423),(825,3252519),(829,3481897),(831,3547433),(833,262463237744553761983627837444),(834,1783483730447679532),(835,14295695513),(836,1842030525603495980),(842,13490389145),(843,3449143),(846,14295670937),(852,3547457),(855,14942340130748496445506),(856,6789217066326523355284),(857,8449626718586067517589),(858,1017931176953036934),(859,3481929),(860,1080973868241920017),(863,14610298737421724516418),(864,756685010740740136),(866,900800198816596040),(870,8892348559309915103394),(871,3416405),(872,6936804533563708219540),(873,309519165997544756919495245870),(876,3449175),(877,981901280825409620),(878,14496899225),(880,119302783664152),(889,170428463259667),(896,3481969),(897,1008886589873487968),(910,8855148803293056737310),(916,900799093062967305),(925,14942159953224739758086),(930,77380587633869427754893516),(937,981897982155882520),(945,8707894651362471149736),(946,1974498),(955,9335183037306198368418),(969,1153060607526084765),(971,27716272150),(973,2056430),(975,959366236768223379),(976,98966516506685),(977,1843401),(979,154487222747161),(981,1540278906014343187),(983,1585329197751697425),(987,10330568534579856220180),(988,109961766567999),(989,633901773896662856317873365173),(994,170430141284377),(995,227054990114841),(1002,1139543212849496240),(1006,102762421323924269040902169),(1017,99136086640987943144554504),(1018,1080983771162443888),(1019,1974488),(1020,102266997989525),(1021,3394583752915957235732),(1022,8855432568010047725680),(1023,120411020517574),(1025,3579051193653321211912),(1026,7859209291242790887558),(1027,4169292956418183430161),(1028,170430141087763),(1037,972895731106103431),(1044,7969952817077363474565),(1050,963857187447447575),(1054,1008926177124515936),(1068,123159530414176),(1072,13288988838),(1075,3579060201952221798408),(1078,3383639),(1080,3383607),(1082,18858098710),(1083,972888033718837257),(1084,3416445),(1085,3121505),(1088,1157556511042060466),(1089,1080943081916342345),(1091,270242367599198228),(1094,17247764533),(1095,7969952822025367224453),(1096,7969952822025367494789),(1097,16980476124),(1099,14496997545),(1100,986407079945396372),(1102,119302649348120),(1103,62870636590033324993511560),(1106,2072792),(1107,123159798841440),(1110,950360688592978068),(1111,124259243991206),(1112,3514721),(1113,137453853073567),(1116,972895731106521238),(1117,101715093651496),(1122,72541747719780215866728457),(1123,689132662241525788),(1125,138548666343448),(1126,15167725703),(1128,262470492037476332793191841836),(1130,140753462124734),(1133,125357748363336),(1134,972890232944377992),(1135,3416373),(1136,119307279974472),(1137,2072760),(1138,17181352105),(1139,9335052421375286984858),(1141,1819512527466643500),(1144,1022420481855627428),(1145,130857253396681),(1146,1022418282630906004),(1147,122060220833942),(1148,1017935026519163058),(1149,47832917049369),(1152,972891882211311751),(1153,828761849185280148),(1154,131951059410985),(1155,32987899224086),(1158,954864831465685016),(1159,141297445634072),(1160,124258102870150),(1161,3449161),(1162,175930249445421),(1165,138552693424152),(1166,137454927200319),(1168,1585329197751697481),(1169,125354527137816),(1170,9445732860525622345887),(1171,118759336771736),(1173,175930249445405),(1175,14430052536),(1176,140754468847838),(1178,9298240002969432588484),(1180,1139514621721690274),(1181,3449129),(1182,76171182104325592368906373),(1183,1139536614974398665),(1184,1139536614974398628),(1186,95668787273862),(1188,3514711),(1191,23689936956),(1193,188572754493532),(1194,123314603042287727034376258),(1195,16980025513),(1196,175929444237353),(1204,972895731106570441),(1205,8117540287063797440645),(1206,1787965337157812228),(1207,14429888665),(1208,1843415),(1209,3121433),(1210,1819512527466668073),(1212,3547417),(1217,99135643779503741924089881),(1218,8855464086055177527368),(1220,1017933926738911410),(1223,119311306506264),(1226,163279154626568),(1227,1157541660789178452),(1229,125909248548901),(1230,31433842382079911780335624),(1231,34156139369260889183748144),(1234,141302546006116),(1235,17247993968),(1238,1031448573240516772),(1240,2695449),(1241,1080983215097413656),(1243,900799097895395409),(1245,756683907134595081),(1246,37782510914157411832086536),(1249,122060220833993),(1250,16980361406),(1254,3449113),(1255,2629913),(1256,1585335794821406800),(1257,279249566853939220),(1258,170426852696089),(1264,1071965575448985769),(1267,77380587498732848476881044),(1269,124259243729031),(1270,138551887700040),(1273,529900603873446858035872211110),(1274,16174858406),(1277,15369535652),(1280,27716468758),(1285,981902380337037398),(1286,222108462866476),(1288,31435023117832309941911560),(1289,68916741670855888258367620),(1290,188022797295635),(1291,95668787273879),(1292,21542453270),(1293,138552693194853),(1294,262470492037476332793527484460),(1296,141302211068070),(1298,1157543316030038182),(1299,89464347903039054343864345),(1301,16175054945),(1302,16913170533),(1304,1135039063399170237),(1305,116011765661830),(1306,594278926672802243065335120008),(1310,1949922),(1311,9445872513900143747292),(1313,9297915671219567656989),(1314,436900847076171798),(1315,4169450606599229636625),(1316,1085493419445756077),(1317,15973761121),(1318,1585320400987488287),(1320,16980517048),(1322,1974456),(1323,15839568068),(1324,1842068461975978028),(1325,977399327914262568),(1327,15973785697),(1329,12544240884268099248148),(1330,563003285842878486),(1332,188022327394329),(1333,137454323122354),(1334,53332488675359),(1336,990910679573217413),(1337,1843384),(1338,1396163714918457351),(1339,32038674249289998237229062),(1342,8117540287063193264261),(1343,132506319446217),(1344,15168299209),(1350,972895730502500488),(1351,238057085517846),(1354,140754468331679),(1355,76473007717332334281031812),(1356,16979927193),(1358,13577312604388730732585),(1360,1135026966690889852),(1364,981897982156111924),(1365,981897982156013608),(1369,756690507694317608),(1371,129757741818061),(1374,125907236200617),(1378,77380587633858429484122274),(1382,1139548706112372898),(1384,193528073035870),(1391,1851567),(1392,828761848983879828),(1393,6789217060828495454356),(1394,1080949680865411133),(1398,1017931176953036937),(1399,188029843726361),(1400,5213203259137621209263462988292265),(1406,4169292957517695074321),(1407,1031448572972146821),(1411,118759336312884),(1413,1017915781911224482),(1414,981897982156275784),(1417,623994323798635252136325742724),(1419,1153060607727730850),(1421,71635791567149200395419796),(1426,8818561598410118725765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc609183710d4d 0x49429385c901e1 0x73c378864912f2 0xccc34286890606) (w 0x7fc09183590662 0x3c63f487db009a 0x1a7c351839d06e1 0x1343ed87e901e2)) (q (w 0x48c25740f18246 0xd401b814a8723 0x48c43a8123029a 0xde1418a76806b) (w 0x1a9c1688331066a 0x1fa432c866110e2 0x8aa0a5c04d06b2 0x1fa401a8359006e))) (q (q (w 0x1341808123003e 0x147421485a0806f 0x139424184cb089e 0x25b407381190fc2) (w 0x1a1447589490392 0xa44141869b0e46 0xc0401b82c905a2 0x149c1ac87db0f42)) (q (w 0xd40a5814901a6 0x7c07887e50fd2 0x48c0b68123009a 0xde1ae8454806b) (w 0x7742f9816913f5 0x24ec10c8a2703f2 0x1d02073c0651226 0x26b201ac1ad006a)))) (q (q (q (w 0x24940aa8aa903ca 0x2b7c27c8625049a 0x1f9c19385230efa 0x1f7c0d584370a8a) (w 0xd418f87990f46 0x6b400f8740806b 0xc6a01ac0350f86 0x1fb43b281198a46)) (q (w 0xd631283b9006a 0x2ce1ba87ff0165 0x14c20a5c3f706ed 0x23741d082250796) (w 0x2cc1ba816986a2 0x137416040b3925e 0x4220f2c427069e 0x12c40b787230106))) (q (q (w 0x1f9402681e50fc2 0xd4a041c327006a 0x1404239416f80fa 0x5bc03fc07f06ea) (w 0xdba041c0830efa 0x3243f087610962 0x1cc0e5801903ca 0x1fc1ba88dd010a)) (q (w 0x1f9c2ad80350fca 0xf34034804d0166 0x20c20987230522 0x1cc03e810880e7) (w 0x1fe2a7846c80e7 0x1ffc00640838b7e 0xdd40418a4b0b22 0x21603980350fca))))) (q (q (q (q (w 0x27ac00c842f00fd 0x1cc04283750106 0x3040264073960e 0x56203fc0350fca) (w 0x20e02680730206 0xec13480bf0d05 0x67419881490a4e 0x46c4ea8323033e)) (q (w 0x14043f6877d064e 0x19244bc866d0fee 0x139428486f10d52 0x176c16c87410106) (w 0x1fc02687db0fd2 0xd43f280730fbe 0x1d0407b81708077 0x1cc0a1892680e7))) (q (q (w 0x7c3f1403b8076 0x1a41d540738076 0x534069805308aa 0xec3f181230292) (w 0x1a24144891480ff 0x1a9c37881cf0107 0xc9403f866112f2 0x1fdc3f680f10642)) (q (w 0x1f8c02687db0fd2 0xd1c01a87e50076 0x27443d7814a80ff 0x12c403987c3068e) (w 0x1f94026807f0fc2 0x14c13a4073806a 0xd1c57783a680ff 0x1fc436803b0fc6)))) (q (q (q (w 0x1cc37886e512f2 0x1ce583803b0fc6 0x17bc1c4832f133d 0x1b9c4bc8879029a) (w 0x1fe20189210de2 0x34c1448301110d 0x129c25a845511a2 0x1b4c2e487e100fe)) (q (w 0x1fb40788321064a 0x48c1b58a650fee 0x1f9402687db0fd2 0xd1c01d87e3006a) (w 0x22a039c0730fbe 0x17bc32786af0602 0x1aa40ca88790472 0x248437886e70dd6))) (q (q (w 0xc9419086d30806 0x53402c85270946 0x12c41dd8004810b 0x16404284b50972) (w 0x1a5c0a4814d0a4e 0x1f6c3f486d9139a 0x1340918a6506d6 0x1aba042c0350fca)) (q (w 0x1ba411c8921096a 0x2994042808b8d46 0x7c078812306d6 0x1f9402687db0fd2) (w 0x1cc01d87e3006a 0x1b6424f40738fda 0x2cc17388088167 0x3c4091814d0a4e)))))) (q (q (q (q (q (w 0x1f8c01a87e5003e 0x1b6403987ed0076 0x20a039c697139a 0x73c0788321064a) (w 0x1fb403986a30dd2 0x1f8c02687db0fd2 0x1fdc01a87e50076 0x1a40c6825c8077)) (q (w 0xec3a083550756 0x1a60b880530636 0xec3a086dd0f85 0xc0c25c864280e7) (w 0x231c0e380268107 0xa3439180830ec2 0x1fb4201807300c6 0x1f7c1a687e10fee))) (q (q (w 0x1f94026805300d2 0x9e01d8741006a 0x244c10d899b0fe5 0x9cc38386ff0cfe) (w 0x152c2918a5f0b02 0xa3401380350fca 0x1d0445d829d0fce 0xd540b840278076)) (q (w 0xf8a031c29d0fce 0x295c49a82590796 0x148c031806993f6 0x166416c804d0bd6) (w 0xec3a0829d0fce 0x176c58380270fbe 0x9c2448170804f 0x18e12680748077)))) (q (q (q (w 0x1ce067857d0b89 0x16425c87ab0009 0x149c0a6807f070a 0x1b644e680850292) (w 0xc84192808b0da6 0x7c078836b14ca 0x1343ed87e90246 0x1bfa00fc0350fca)) (q (w 0x297c2c0815d01ce 0x1d62a5828d0806 0x1f7c3b2801f0fd9 0x124421a87e30e82) (w 0x56200fc027006a 0x9c026801f08f2 0x16d200fc03b0232 0x1f1c13d86e515a2))) (q (q (w 0x1ec272831f0456 0xd63118a2b0b0a 0x9c00f83830389 0x9e1dd863c803f) (w 0x142c0a282550d09 0x38c3aa403b8de6 0x1334505404d8ee6 0x13dc505407f897e)) (q (w 0x148c524408589e6 0x2fe2f286168167 0x30647886b30589 0x32604c81e70f15) (w 0x20b2067c94f1241 0x223a078c83900de 0x16141f040f7821a 0x43627d84168207))))) (q (q (q (q (w 0x15ea08cc16b0ead 0x148c4fd852d06b6 0x96c58d414583e6 0x295a0a5c2570a5a) (w 0xd5457f82bb0322 0x5662ed85230696 0x5be1bf804b1035 0x28fa0b8c2ab0535)) (q (w 0x636094877702b6 0x1d8a0adc15b02ed 0x15ec1b1852d03e2 0x8241c083af126a) (w 0xbcc29e853b046e 0x2bc420d41778a46 0xcda0c8c523157a 0x17ec3f94105820a))) (q (q (w 0x292c2c084030a96 0x4d400b41958a46 0x24f41b0856c826b 0x1d4a0cec5230446) (w 0x10c4535419f87b2 0x1d440f41c58bca 0x11fc54641c78fb2 0x1adc38081948397)) (q (w 0x79e1af800c83cb 0x11820a9c5e902a5 0x814430421992a6 0x23428f80788437) (w 0x4161488104811b 0x1e653e80fb00f1 0x2a62c8837b0151 0x261440884050ecd)))) (q (q (q (w 0x88e0be82fa81f7 0x8963b480250ed5 0x37211cc5cf1061 0x956012882b0c82) (w 0x100422c86eb0a19 0x100c03282af0736 0x212441c881f03be 0x10020efc5cb051a)) (q (w 0x59212bc065051a 0x100c041416589da 0x96640b876f051a 0x96212dc4b90769) (w 0x16fc45c42598b8e 0x9a62e4864684bb 0x9ce3b2858511a9 0x9d626384d90db5))) (q (q (w 0x29c2141c8670f21 0x940df429d8b36 0xabe14682ca837f 0x56a0b8c00902e1) (w 0x8c2d642e78c4e 0x239420d8abd018e 0xf241d040c78a46 0x3f416142f3869e)) (q (w 0x44416d431b854e 0x1172191c48708aa 0x1940c7434d89ce 0x2b8435843538606) (w 0x28c4060435d821e 0x148c29689fb06b6 0x5d414a89f286bf 0x1ac41f582050436))))))) (q (q (q (q (q (q (w 0x26c1ae810f03c6 0xdbe3cd861a852b 0x284a14ac2d50529 0x166c01b429d853a) (w 0x26dc0824037801a 0x4841de81c10e6a 0xf2c2ba861309aa 0xe2c2c08aa10ab2)) (q (w 0x212429183e1049a 0x118c03d88530b9e 0x15e447d8791063e 0x1dd422b80f101a6) (w 0xab413280e10b96 0xe405241058286 0x18e44388653059e 0x128c50686590cbe))) (q (q (w 0x100c001806115fa 0x704018808c8073 0xc9c50687910c72 0x1e2030c84f0006) (w 0x1cd401c881f090a 0x283431c803100c2 0xdba01cc003109e 0xe2030c5910a06)) (q (w 0x1ec550885309aa 0xc9c3c8846300c2 0x3c4091822b063e 0x115c0a182ad04ca) (w 0x1cd40e081168073 0x214c550829109aa 0x1e6231807b00c2 0x24c0cc81a3032d)))) (q (q (q (w 0x27c047408d89aa 0x214c14887350382 0x23455085031456 0x26c23180790652) (w 0xf6c0e9407984f6 0x13b40938a4d09de 0x14c03c879114da 0x19844a488b1029a)) (q (w 0xe419787c50d36 0xc08282f105f2 0x35c07480d30246 0x115c078884f01ca) (w 0x99407085cb0eea 0x29a201cc143055a 0x8d4338811f007a 0xab4132820d109e))) (q (q (w 0xc94167886d0286 0x196443887c50642 0x91c2e581230292 0x196c33088df0d4e) (w 0xe609180390292 0x1a2c0e786b90525 0xc31b86890612 0xc8419289790de2)) (q (w 0xf633086a70666 0x1e642181e906bd 0x834242803d0b8e 0x73a01ec2d5112e) (w 0xf441588270d12 0xccc44383250642 0x1bc433086a70006 0x48c0a481bf12f2))))) (q (q (q (q (w 0x73c52c81b2811f 0x1244413878502c6 0x50c22b85071056 0x1a2419281fe813f) (w 0x2b7a052c003039e 0x43c35882bf0b82 0x1dc405240d785aa 0xbdc04f80d70ee6)) (q (w 0xc04782f10606 0xb5452a88970136 0x1bc432c821712ae 0x48c0a481bf12f2) (w 0x121414a8772811f 0x20ac3c787330312 0xa1c44382890492 0x1a9c0df808f0602))) (q (q (w 0x19643308665042e 0x48c22b81490cb6 0x23e16a8a55112e 0x1a9c2f7824b066d) (w 0xc0432d866110f2 0x17bc43d830e813f 0x53428586bf0ac6 0x8cc25c80d5013e)) (q (w 0x273c251409f8602 0xa543c740e187f2 0x1dcc07080330e66 0x121440e836b013e) (w 0x295444b84570006 0x7c16a812314ca 0x3962e4882a81c3 0x7c16a8a5501c2)))) (q (q (q (w 0x73c25a802681c3 0x21e445885ef020b 0xe4400d887110da 0x78434f86a10d4e) (w 0x3841448561066e 0x83400182330602 0xc8405240e18246 0x1a9c1c883711162)) (q (w 0xc841ac41178006 0x49401d80668243 0xc0ff81ed0666 0x53453a8527022e) (w 0x294378864912f2 0x283201dc1230242 0x29d401d83250b1a 0x19244bc814d0a4e))) (q (q (w 0x48400180a50de2 0x1394325403b8246 0xfac30d83690806 0x78c2c9821b1032) (w 0x209c1ae86b1090a 0x26c06a80d90ee2 0x34c16a88970246 0xbc401e81e080cf)) (q (w 0x1406b805d0a4e 0x295409180030ee2 0x10d4070895705aa 0x7c44b83830922) (w 0x366283814308ae 0xc0c490887b0bdd 0xec2a680d90972 0x209a06cc20d01c2)))))) (q (q (q (q (q (w 0x49644b84850b92 0xdb4158854500f1 0x206420180d900b2 0xc7c03381250922) (w 0x48c0a184570a0e 0x38401d8a55112e 0x83400f895705aa 0x12e418180ce80cf)) (q (w 0x1dc414a878c80f3 0x124439880790066 0x141c001838315fa 0x225c091814308ae) (w 0x49440c40cf803e 0x83401d8067019e 0x392033c0e1003e 0xb5452a8897090a))) (q (q (w 0x12d42728218819f 0xfac468861b06d2 0x9842c9821b0656 0xc1ae86b103c6) (w 0x48c53282d50136 0xb4c2e082be81b3 0x49616a895715be 0xc19b803d00a9)) (q (w 0x212c0918121041a 0x25b41c3814c807b 0xe4443689cd1162 0xf434f86a30d4e) (w 0xc18180df01aa 0x1e3a01ec84b0246 0xf4019877301b2 0x33c248881d06d6)))) (q (q (q (w 0x38409080671096 0x141c001808f01a6 0x225c091814308ae 0x7c4ab82d514aa) (w 0x13b44598790807b 0xfac1b4864b09ca 0x43c35881e30436 0x100c091809b06ba)) (q (w 0x115c0788485103e 0xb5452a8853112e 0x1b94526405592ae 0xbc419d4067842e) (w 0x164092873b0da2 0x25e40a4814d01a6 0x23e16a80030d52 0x21c44e68527004d))) (q (q (w 0xeb434f86a30722 0x248418784ad04fe 0x1dd404786df0de2 0x121440f836b00aa) (w 0xf442780f110a6 0x255c44b82d514aa 0x8340018039003e 0x642013c12308ae)) (q (w 0x20aa01ec5230546 0x7a02ac75502ae 0x188c472808f8b96 0x1cda02ac5c900aa) (w 0x225c04740cf83a2 0x37e55e892281b3 0xa82070ca5f1245 0x171c2f7874f0ab2))))) (q (q (q (q (w 0x1b4439b82f10972 0x164c06f84490d62 0x37e16a889701c2 0xa543a784070e35) (w 0x29341ae873903d2 0x1c5c38088b1019e 0x7c16a80df0e2a 0x115c3a384030b96)) (q (w 0x121406c40cf8e92 0x82c3a58749019e 0x1d242ed84830e9a 0x33c30e8118819f) (w 0x3662eb890f0bae 0x36c3ab80cf00a9 0x1d24105874b01b2 0x33e37087f680ab))) (q (q (w 0x36c06cc2410e95 0x14040a040db8e92 0x36c2e5811281bf 0x83416a801f05b2) (w 0x191c015803c81b7 0x17ac07a80db0e92 0x225c44e838311ca 0x152015c5cb003e)) (q (w 0x36c015805582ae 0x15606d80548057 0x1543a48a991059 0x1562e4802b8056) (w 0x10d402a8a9901e1 0xbec46540558056 0x156015843500aa 0x10d420e80c71245)))) (q (q (q (w 0x36e015805512de 0xb5406d88e30ead 0xaa02ac05512de 0xae02a801f0ba2) (w 0x13ec14d82e91389 0x15c455b889280ab 0x178c1548a6a81b7 0x90c137853c81c3)) (q (w 0x4cc0ea41138aa6 0x49e2c083e08233 0x4ce3a680ff1235 0x1d3409980ff0445) (w 0x9406e878481ff 0x37401288228267 0x942e480708283 0x122441781579046))) (q (q (w 0x6b42ea81638902 0x6b40b1418981fe 0x172c038416381fe 0x223411f801e8323) (w 0x3fe07f818902c6 0x1a208cc11908ed 0x1a61aa8523047e 0x12f20b1c23b0555)) (q (w 0x24d40a8823f0aea 0x148c1268a5713f6 0x6664b7801e8313 0x46608c812d08ed) (w 0x4b608083b307b1 0x176c1c185c91139 0x68e01582ad05b6 0x1ce439b8463033d)))))))) (q (q (q (q (q (q (q (w 0x100c0b280070106 0x68c3a3849102a2 0xbf416d85db0b22 0xa343a58507055a) (w 0x297c291802b0e7e 0x118c3a9416581fe 0x27ec296857506c6 0x16442c982ef03de)) (q (w 0x20c03387370e72 0x1d1c30a8403000e 0x1cfc146874b01ea 0x3fc52f85230056) (w 0x5620cfc165003e 0x17243a44159890a 0x7c0cf81590347 0x5962f580f502ca))) (q (q (w 0xfd20cfc42904cd 0x164414e41ad86e6 0x6ce2e085c3147a 0x1d3a0b2c1651245) (w 0x5943aa85c70206 0x172c34e801e82cb 0x59c3c241cf82ca 0x164c04180670ed2)) (q (w 0x3d44d9828d0806 0x3fc52f802b0f96 0x209452a82d70bb6 0xb5c34a81cf1022) (w 0x5942e485cb003e 0x58e0b18100839f 0x2c62c980b11101 0xb5c2eb868707e6)))) (q (q (q (w 0x148c07a802b03e6 0x7461d980ff14be 0x28f20e9c8cd1201 0x1d9441b41e38c2a) (w 0xac3e6832707ba 0x20c452f85810a46 0x3fc0e7816511c2 0x14b40e8836283ff)) (q (w 0x175c05985a514ae 0x1854003800f0d0e 0x297c01582d70d2a 0x1daa0e8c52301fe) (w 0x100c2c9808302ce 0x1e1c0e88837051a 0xb5c11f88e103fe 0xac3e6816501ea))) (q (q (w 0x3fc0e7883114be 0xc7c03d4165811e 0x5962e3816482cf 0x1f42033c40300cd) (w 0x67406f41cf8ab6 0x17ac07a81a3131e 0x5920d1c16508ae 0x662047c08f12de)) (q (w 0x68c3a741998b96 0x68e04787390b8e 0x1cfc1468a190669 0x68c193802b011e) (w 0x16fc510846c83a3 0x11fc12e80c283ff 0x297c2c083dc8417 0x23c39f874f0e8e))))) (q (q (q (q (w 0x74408a820b0b8e 0x68c19381650056 0x6643aa408f81fe 0x1422047c165011e) (w 0x6663738a2b09ca 0x59422b85cd019d 0x12043a740cf811e 0x23c06781030fee)) (q (w 0x2294424408f82ca 0x1272067c481011e 0x183400f8119033a 0x297c2ea896f114a) (w 0x3fc24087f7019e 0x58a067c08f01ea 0x78c0a2835b001e 0x3c4034819d0312))) (q (q (w 0x23c015823f114a 0x40c07f8a5f0a46 0x2a5c2b885fc80d3 0x187447182d7062a) (w 0x78c07880070bbe 0x148c034848f0912 0x2092034c08f0056 0x2694012851901ba)) (q (w 0x33c03488491062 0x1d4a034c08f0056 0x90c32b82a502a6 0xb6c2ec8939158a) (w 0x177c30e88e30b26 0x1d5c2918a5f049a 0x3fc01580690e9e 0x7a034c08f01ea)))) (q (q (q (w 0x1a4067c16b0b9e 0x267a08cc8a5011e 0x2b1416f84a70ab2 0x19c0998a951272) (w 0x294412a828d0806 0x3d407f801f121a 0x152430e85df0a4a 0x3c418580251022)) (q (w 0x23c08c84810912 0x1a42e780690056 0x3fe2e6806881eb 0x46407a85cd0dc1) (w 0x3fc3a440f580d2 0x37406c40ff81ea 0xac07a875701fe 0xae0348525011e))) (q (q (w 0x33c3ab40d983b2 0x33e034808f01b2 0x33c034808f1435 0x123c23f82fa80d3) (w 0xac0678069114a 0x12d4436833c8057 0x15844ac83b10d3e 0x299409080a50602)) (q (w 0x2022034c0570246 0x524002820f0422 0x19fc43687011256 0x1bac354864912f2) (w 0x17c03486f10dca 0x48c001805b00ae 0x1bc4052405b851a 0x5340c789790602)))))) (q (q (q (q (q (w 0x20ac02fc12100b6 0x1fdc2e487cb104e 0xe0c44b802b0246 0x17244104069803e) (w 0x22940788069011f 0x33e2e3883a80d3 0x1a42ea862510b1 0xb22034c8a501e2)) (q (w 0x20fc2a0828d03f2 0x1e2419387f70c1a 0x82c08a87cf0a02 0xdd406185bf08da) (w 0x1ffc0848aaa81b3 0x25e40a6805312d2 0x1f643e582850de2 0x115c452802b0132))) (q (q (w 0x139410581150102 0x225c06185bf08da 0x25c406c40c386ea 0x175444b80690186) (w 0x48c41a4069803e 0x1c414188388187 0xb2c064883a81b3 0x1c0445885ef039e)) (q (w 0x1a8435286a710f2 0x1e3a064c0eb066e 0x32441f883710ce 0xb0c0dd82f101b2) (w 0x1604307860d0142 0xeac51e80530042 0x134c03b83c9039a 0xda41b98037001a)))) (q (q (q (w 0xd0c488813d0372 0x175444b802b0286 0x10a42df85c3094e 0x10fc220842b084e) (w 0x23341d340218016 0x188c010403786f2 0x17542df843f006e 0x114404d88048043)) (q (w 0x1de04d8340806f 0x28c05b89050e41 0x1b9419a850f04f6 0x6c4500829f0d3e) (w 0x1fdc30d831f0352 0x225c17681150056 0x28601581430276 0x20fc051c55b0769))) (q (q (w 0x20ec05bc76d0fee 0x1e7c05080710f9e 0x125424c849b0a66 0x5c09884c3098a) (w 0xe541cb8077054e 0xde401b834f06aa 0x129c44b837306ea 0x1c201bc0211122)) (q (w 0x129c26184c5016e 0x117c2f588a68143 0xd5441d80a1002e 0x168c1a788970f9e) (w 0x20ec2e38070816f 0x2dc26b85a306aa 0x48c105882e816f 0x25a400b40c9822a))))) (q (q (q (q (w 0x2643e689c3092a 0xd541a788970056 0x285c2a040d98b46 0x3ae2c885031166) (w 0xcd207acab30fb1 0x1dc43b9828d022e 0x6c10a40ff8606 0xbd416489d30802)) (q (w 0x214c3ba828d0a8e 0x3d407f884f1092 0xc6c0ee84e3048a 0xd5405d800305e2) (w 0x6e091816d0246 0xcdc4ac884b12e9 0x1f4c19d87d6822f 0x171c4234117822e))) (q (q (w 0x4ce4ac85650233 0x1f440b1c5c70fb1 0x53443b850e82cb 0x1a8c35389cd1162) (w 0x1874099816482d7 0x212c12d87708267 0x12820c4c54d109e 0x85431c80570426)) (q (w 0x2b9442940578006 0x25e4378850f12aa 0x283434480570a4e 0x77427182450312) (w 0xbc419780f50636 0xc94190816b0266 0x5c24984c50036 0xc3fb861d01d6)))) (q (q (q (w 0xd3c05d84a70baa 0x24442dc85a306aa 0x4ec0918897001e 0x6e22b802b0286) (w 0x251418d823709c5 0x16440cd85410316 0x34444c80170c3a 0xd3c05b80d90036)) (q (w 0x225c00785a301fa 0x6e01b80210baa 0x143c30d8a8f0de1 0x10c1d483f707ca) (w 0x16442dc854103f2 0xfdc0b940579502 0x10c18f83a905a2 0x2de2a0861b03f2))) (q (q (w 0x74c1fb8173059d 0x1e42068c1f90a6a 0x1dec3c5878f055e 0x5340298a3500a2) (w 0x1bc437589790e02 0xfc0da871c80a3 0xfdc14c83a9039a 0x34453680510a1e)) (q (w 0x126424d80b70b02 0x33400984c5092a 0x15c30e87f70286 0x1754253802b0246) (w 0xf24036842080a3 0x16a036c3a1074e 0xc1401d405b8312 0x16e02d87d30ebe))))))) (q (q (q (q (q (q (w 0x1f64424854702b9 0x1cec13e405b80b6 0x16c42587d70ee6 0x21e43808149029a) (w 0x1bc437386eb12f2 0xea42c083f70a1e 0x125424c8041016e 0x112c0098051098a)) (q (w 0xc402b806d069e 0x1fdc30e81d502b2 0xac001812302d6 0x10d42ea8383112e) (w 0xd240108891094e 0x1a40d5801b006e 0x199c5124051803e 0x7540ac80990f9a))) (q (q (w 0x225c01587f70c3a 0xd2402bc8910baa 0x6c01b802100a2 0x14600f80690356) (w 0x48c02dc91d0591 0x150441785b903f2 0xf9c4e189050a76 0x4c1f2840f081a)) (q (w 0x1b63e7802b0792 0xd3c02183c50025 0x1b603683a10752 0x130c05081591075) (w 0x1443e7870300da 0x224401b83490036 0x1a400f88970042 0x171c453401b8356)))) (q (q (q (w 0x860c183551076 0x4a01bc0c90055 0x16fc226834f0b22 0x146010853f0a82) (w 0x14ec48285b900b5 0x47420683e5030a 0xea446e83a70026 0x1f3c02881f90086)) (q (w 0x860108897006e 0x244438185bf1121 0x8618b88970042 0x8201bc3570645) (w 0xdc18b870306f2 0x269a010c8970bb6 0x14600184b90746 0x1dd43b9815f0edd))) (q (q (w 0x13ac273818900a2 0x143428787f70c3a 0x25e438086a70de2 0x43c0a4865f0cc2) (w 0x146015812301a6 0x16fc214811d0a75 0x26202dc44f08aa 0x290a028c02b00a2)) (q (w 0x25e4378850f0c3a 0x15a036c02b04f2 0x1d7c03687cd084e 0xaec087834b00a2) (w 0x225c1fb805b01a6 0xd2418b85db0baa 0x10243fb87d680a3 0x1c843af87cd00da))))) (q (q (q (q (w 0x1d64181879080af 0x85c48281bb03c2 0x1fdc30e860d0c1e 0x26409181470cb2) (w 0x73444b802b00ae 0x34c087820b0a82 0x14c020803f0086 0x5fc14c83a9077a)) (q (w 0x225c015814300a2 0xc5c0eb80210baa 0x8644b85db006e 0xdc010837900ed) (w 0x1a40d5801b062e 0x6e00f88970bb6 0x115c2d282bd0131 0x742ea85b70a7a))) (q (q (w 0x1b041a281d50682 0x7644b802b0e06 0x20ec0328549071d 0x863e78815105e) (w 0xd1c1b083ed1496 0x16fc21384550702 0xda400e896b0222 0x7618b88970056)) (q (w 0x7444b8a3312d5 0xc5c44b801d03ae 0xde12c8118803b 0xde01b85c70fa1) (w 0xfe20180651421 0x10e04681a50c2d 0x26409180ff02d9 0x1f5c01d87d880a3)))) (q (q (q (w 0xe6a02bc7d30f9a 0x214c40f865f00ca 0x48c01b81491092 0xa5c3b940378132) (w 0x146001825900a2 0xfe429803f103d 0x20743b9836b013d 0xfc12c8a6500a2)) (q (w 0x48c0698455068e 0x59404c8189006e 0x37417640378006 0x7e44ce4037806e) (w 0x43c50985bf0a7e 0x20fc14683530eda 0x20ec2a48065000e 0x48c0388623102a))) (q (q (w 0xac3e7882f0282 0xfe2ea801d112e 0x225c3fb858f006d 0xbb406e81650056) (w 0x7b201bc8970056 0x4841b58a65143a 0x1f4c3e487d90e42 0xc72028c1230006)) (q (w 0x1fdc32f858f0cf6 0x2d40288729029a 0xb0c0fa824f048a 0x7e41048047060e) (w 0xf4c29f88cd077e 0x16c2e185bf06ca 0xdc0878a1308aa 0xfc17680dd0246)))))) (q (q (q (q (q (w 0x4444b802b0286 0xfe00e8031000e 0x109c0fb86671441 0xfe2ea801d007e) (w 0x175422782b51101 0x27ea023c5230bb6 0x40202dc4550576 0x11c2e1805b06b6)) (q (w 0x176c01f8523027e 0xe6402d403f803a 0x1ca4028405b8bb6 0x93c12280b5029a) (w 0x14609182c303ea 0xdc0288593060d 0x12401880110a7a 0xefc2df804f008a))) (q (q (w 0x110c00983d3078e 0x25e406e80070b86 0x841768a690dbe 0xdf4214805b068e) (w 0xfc1b4801d06fe 0x1eda008c02b112e 0x1f3c40a882f0f4e 0x1154069810f006e)) (q (w 0xac214805b0022 0xdf41b48031112e 0x4600e803f06fe 0x20ec3db89b11305) (w 0xdc3e78815105e 0xda401888970056 0xd1c00e803f06fe 0x113c08780d3089a)))) (q (q (q (w 0x11c29e40218022 0x13c00880210a46 0x1502008c01d007e 0x19414f401d86fe) (w 0x863e888171062 0x7c00d81ab0021 0x4e00983388023 0x205a018c2ed105d)) (q (w 0x2994357403793da 0x214c3b983c304fa 0x62435b86a70de2 0x197c3308979085a) (w 0x264091814d06d6 0xfe032858f0006 0x20ec3b680a300e1 0xac01b803f107e))) (q (q (w 0x109c0bc403782ca 0x130c26980310026 0x129c212803701ba 0xde44b802b0356) (w 0x1c0c15388811479 0xfe44b842702de 0x100403881dd08b5 0xfc417812306a6)) (q (w 0xb34032854b051a 0x6ac40a883f0eda 0xdc2ea85230056 0x10fc1598a6a807f) (w 0x17c42fb8a570a5a 0xf541c540458a46 0xacc05881010852 0x1d9a023c52303de))))) (q (q (q (q (w 0xac03a81c704b6 0x5344b985ee8093 0x20dc03283030246 0x12440e88530ee6) (w 0x11c29685590056 0x148c00584a70c2a 0x29aa023ca5f008a 0xb9421381d5054e)) (q (w 0x297c3068607008e 0x6ac22f8897007e 0xdc2ea8045033a 0x15c13c87cc807f) (w 0x1dec4bc828901be 0x100c19386f10106 0x1f5c3af80791242 0xfc3e787c90fb2))) (q (q (w 0xdc2ea8045033a 0xac0d584a70016 0x442ed87f7112e 0xe6201bc01f0036) (w 0xfe2918935049a 0x1163c885c70f15 0xa34163404794da 0x205441f878900ca)) (q (w 0x5d4023804f8f9e 0xb401882c3060e 0x16fc509845102f2 0x6cc2c88a3d0b72) (w 0x2c08788970056 0x1fdc01f84250026 0xdc26b84c509aa 0x7c00884a70356)))) (q (q (q (w 0x5843e540118036 0x1f42016c4570132 0x10b201bc83b0132 0x9401783a50962) (w 0xe6c32f403f8246 0xfc4158825029a 0x279a01fc12300ca 0x7ec17882ff09a2)) (q (w 0x26740f081dd03fa 0x48c00180d30802 0xb742904047904e 0xcd2028c1c909e2) (w 0x1c1c0e186a90f72 0xfdc20f8a9d099e 0x2c3202dc81d051a 0x16c28d84cf0982))) (q (q (w 0x189405484f500a2 0x14640e80fb130a 0x204c028817d00e1 0x5c00940518a0e) (w 0x5dc5928b1280b7 0x172401740698a46 0xbe3e587cd0616 0x1b600885c901e1)) (q (w 0x1b44118075007d 0x225c008802f0056 0x1d4417403f803e 0xbc015803f0062) (w 0xbe00f88970022 0xbc41581bf106d 0x1724408402f8022 0x6c00880f1005e))))))))) (q (q (q (q (q (q (q (q (w 0x2052017c1ab114a 0xac2c7809900a2 0x11ca01fc8970f92 0x227c024404b8096) (w 0x156430982530046 0x14b44fd86c50272 0x2c444081ef054e 0x2c015814308d2)) (q (w 0x148c51e881d0f92 0x79c4fd404986fe 0x934086847703e2 0x1ca44db89bc80a3) (w 0x12c02881150092 0x28f440a83fd0c1a 0xfc2918625049a 0x1f2440e8811103e))) (q (q (w 0x175444b802b0016 0x220c1c6403f88ae 0x1260a6865f0d6e 0x1f3c41f828f0e5d) (w 0x8c0d389bb0092 0x15643098253068e 0x14b44fd82810272 0x2c444081ef054e)) (q (w 0xda41bf811508d2 0xff4306804b00a2 0x50c312824d147a 0x175444b802b0016) (w 0x1f42011c523007e 0xfe2c787d70a8a 0x8c016826900e1 0x225c01580110036)))) (q (q (q (w 0x46452802f003e 0x4200dc11b0299 0x148c18c40118fee 0xacc2358a6a8047) (w 0xecc1f9802303de 0x185400785b700d2 0x1812016c52305aa 0x25042b884cd056e)) (q (w 0x16542f08446805f 0x61a024c0910c02 0xadc02484bf0bea 0xd8c4fd8a570566) (w 0x1c01685d9005e 0x16dc2918615001e 0x12442e983e105aa 0x7c008802b0286))) (q (q (w 0x50c248810314e6 0x55a016c0110056 0x122c41780110916 0x1e22016c011005a) (w 0x19f4330801b0822 0x14b40ee81ef144e 0x24ac2ce876d0ab2 0xa3407386a30dfe)) (q (w 0x148c00f883f0a96 0x1f3c40a80650f62 0x1d942c080710056 0x7c063852307c2) (w 0xbe008847d08fe 0x7c41b183cf1125 0x148c00f8a570a5a 0x1564093859c8093))))) (q (q (q (q (w 0xa3407386ff0092 0xbc173883f0a96 0x11fc06388150f9e 0x7c015802d08fa) (w 0x1734411402d8022 0xb4008847d1076 0x94134806e805f 0xbc01685cd1062)) (q (w 0x12e18f82728093 0x161c2c482010571 0x12c1348071053e 0x20843d4801f0c56) (w 0x208c245881100ca 0x9aa028c02b0022 0x9a40388629008e 0x194028882b051a))) (q (q (w 0x2094410801f0a92 0x208c24588110056 0x10543e540478022 0xbc0248823008e) (w 0x24c2016c01f005a 0xa7a017c59109fe 0x205403280478b0a 0x20bc3e7804b090a)) (q (w 0xb4241802b08f2 0x120c41f86230022 0x14a2024c011005a 0x22402440518722) (w 0xb4241883f003e 0x55441e40498022 0x77418f894107e2 0x39c3518401066a)))) (q (q (q (w 0x1942a5828d0a46 0x174c3e780dd009e 0x121440a801f05aa 0x120c23c882f0246) (w 0x16640158011005a 0xbc406040698092 0xa3420081e103ba 0x1f3c06e80650a96)) (q (w 0x20bc0918485102a 0x7c034804908f2 0xac008802d0906 0x33a034c01f12ae) (w 0x1e5c32c406d8be6 0x1e60f480ce80df 0x1bc0a68053045e 0x48c00f806d03f2))) (q (q (w 0x120c0158479105e 0x1a40388011005a 0xc0c06b876c80db 0x1e41ae406f85e2) (w 0x44241806900e2 0x1b2041c01f005a 0x2c41138251010e 0x1e447a88ad147a)) (q (w 0x1ec404181250da2 0x120c034807111ca 0x1b600f802d0022 0x75439784e900d5) (w 0x34c08880fd100e 0x205400f806f00da 0x11e44178123090a 0xac008802d0906)))))) (q (q (q (q (q (w 0x1a403880490b32 0x1940c7804880d7 0x121440a806b0f9e 0xac23c882f0246) (w 0x1b6008802d0906 0xbc416281dd0801 0xd4c3b6810f00da 0x1f3c032854b051a)) (q (w 0x121440a801f00d6 0x120c23c882f0246 0x1240158011005a 0x1002035c06900e2) (w 0x152c01580650246 0x24c021406d851a 0x164c41e82ef09aa 0x14fc29e83ed08c6))) (q (q (w 0x17044ca853703f2 0x1b40ee82c30b7a 0x13c2e987b105e2 0x43c14680650b32) (w 0xb543e783530eda 0x124242881500d6 0xac23c882f0246 0x44241806900e2)) (q (w 0x1940c7801f005a 0x12403582d50f9e 0x11e440a882f0246 0xac0168483090a) (w 0x185a016c011003e 0x48c2dd845d09ca 0x46442940438056 0xc082850e8093)))) (q (q (q (w 0x45a027c86d10e2 0x15842cf40698d5e 0x231402b85810512 0x1f6403d83d10fae) (w 0x1bf40a4830d029a 0x48c22b802d0cb2 0xec0a4406b8056 0x1bc41778979048a)) (q (w 0x1f64019804f0ef6 0x19402e80590fa6 0x48c0bd801f0006 0xfc1c9403b8806) (w 0x114c05f83470732 0x248428684a709ca 0x197c4bc86b70de2 0xe0c201803b029a))) (q (q (w 0x7c101810f0246 0x5541cc80488077 0x1ff401984530f1e 0x164c2c8803b10a6) (w 0x16dc0bd800307a2 0x43c035886d0086 0x50c22b84910406 0xb428380110056)) (q (w 0xb403d801f0706 0x29404583308077 0x198435389cd0006 0x1f4a01fc9790de2) (w 0x1c0401f812f0a96 0x182c027403f8cbe 0x1f4c02c83010512 0xc340a6852700ae))))) (q (q (q (q (w 0x115c201803f0292 0x48c0908a6506d6 0xefc35781da807f 0x118c33087f50d4e) (w 0x1f5c3c7830d00c2 0xcc090803f1096 0xdac0bd800314ca 0x124403d81a10246)) (q (w 0xb4283802b0286 0xe0c008803b0ba6 0x95a01fc01f08ae 0xfc3ec88530a96) (w 0x48c03d8ae303ba 0x174c0d085b7021e 0x115c248801f0076 0x141c008802b0286))) (q (q (w 0x1a201fc383005a 0x4c02b83bf0602 0x2ec030846300f6 0x48453280050ef6) (w 0x1f4c3ec80590066 0x524186814d0a4e 0x68401f869f0cb2 0xc01d85d306d6)) (q (w 0x10d4091817b003e 0xac0a184570922 0xe0c01685070022 0x6842e982028027) (w 0xfe013802a8077 0x2aaa009c013005a 0xbc18887930cae 0x1f2c2e487d90c3a)))) (q (q (q (w 0x4400f87cd08f2 0x10e03a802a805f 0x187432b87930fe9 0x1242e488528093) (w 0x20dc23c80499056 0x9342c983070086 0x7c017809914be 0xac009802d0022)) (q (w 0x13e016807b0136 0x292c1a282070039 0x15e03d802c803b 0x43c17089eb0921) (w 0x1a62c986b080c3 0x17243c8406180c2 0x9ec4e983270f0a 0x45409b8041045a))) (q (q (w 0x124430e860d08ea 0x1a4069810f05c2 0x16e42e085bf0a6a 0x141c008814300c2) (w 0x7c47282d50706 0xac0168057009e 0x3e400e84908083 0xac0a1810f0216)) (q (w 0xb42838011003e 0xc440838650803b 0x240c15f823d13c2 0x16e42e0801d0d62) (w 0xb400880411496 0x7c16a80130706 0x18452f4013809e 0x4401581430a46))))))) (q (q (q (q (q (q (w 0xb541c1802d0a0e 0x4c02b804f003e 0x106044801e8027 0xcac4e6801b0089) (w 0x12dc19980530d46 0x81413682f10622 0x742e086b1057e 0x23943078a5f1496)) (q (w 0xb400f802b05aa 0x6e009831f0706 0x124422b8099005d 0x141c008801f0286) (w 0xac00d8383005a 0xa7c0328162803b 0xec17683830042 0x7c52f801d08f2))) (q (q (w 0x4c18f802d0022 0x16a010c02b0036 0x2c1948463011a 0x19c0198852809f) (w 0xbb42c8804f008a 0x7423c810f0076 0x5ec01680110006 0x9dc183802b0036)) (q (w 0x76005801f0026 0x40421d83d7032d 0xcb415282eb14d6 0x11e408781e3009e) (w 0xc1c00d83830022 0x148c005801f04ee 0x4c3088591003a 0x394429401d8042)))) (q (q (q (w 0xbc1ee80488067 0xc1c2c0801b063e 0x4c2c8800b04ee 0x124422b801f0042) (w 0x440158143003a 0x761c1802d0a0e 0x1434d89491429 0x17421a81490f8a)) (q (w 0xa7c2b784910cb2 0xc22b81230f8e 0xb22002c3830286 0x7e4079811b04f6) (w 0x14044fa8aab0ef6 0xc423384fb09fe 0x141c008801f000a 0x6c009831f02f6))) (q (q (w 0x161408186230056 0x740168a2b09ca 0x141388098800b 0xc7c016801f0206) (w 0x1600e802b0026 0x59c009c0470055 0x6e015802d00ca 0x964273827f0ee9)) (q (w 0x157409783c301ba 0xc201854b032a 0x141c00881430922 0x1adc03285510706) (w 0x1984353865f0e02 0x1418689790de2 0xb400d802b0246 0xc3c1a686ae803b))))) (q (q (q (q (w 0x74425877304fa 0x21b435386f10036 0x154432c866112f2 0x140018065061a) (w 0x6e0158123005a 0x1f4c00183a30fad 0x25e437886610d4e 0x4c311804a803b)) (q (w 0x4285814d003a 0x48c016800310e2 0x19cc002875f0056 0x53406a850a8003) (w 0x1afc000865904f2 0x1f4c01581230006 0x2912000c0050ebe 0x47a009c4e7095a))) (q (q (w 0x53406a8059091a 0x1bc4324897904f2 0xdac0098001061e 0xc091801b0ebe) (w 0x6016802b000a 0x1f340218063106d 0x7c015800105da 0xca000c383005a)) (q (w 0x4e01680430206 0x3b402d82b31311 0x295c2b8824d11c6 0x6f41a384e513f6) (w 0x1dcc02684b31006 0x4c17381811056 0x11e400283830286 0x10c29180650022)))) (q (q (q (w 0xac00084570132 0x662009c02d003e 0x40c01b87dd0d9e 0x115c0158507003e) (w 0xb4002875f0966 0x423c80130f96 0xd1c04e401b8022 0x53c5318439006e)) (q (w 0x1bac4bc86cf0e02 0x100c49086f10dce 0x141c00f801b0fae 0x38c01684b308ae) (w 0x1f2c01580050ebe 0x4400084790026 0xf2002c0410003 0xb5400881e906be))) (q (q (w 0x2092009c01f11ca 0x11e451688490b92 0xac01380130ca2 0x1400f800112ae) (w 0x20aa000c011005a 0x6ba002c81d090a 0x7b4115872b04f6 0x161403d8623063e)) (q (w 0x209c015802d0006 0x4408847f1042 0x9ec11540138022 0x106401585850faa) (w 0x265c025828b0e56 0x20840918013105a 0xac3e5881108fe 0x4400080050082)))))) (q (q (q (q (q (w 0x6e11880dc8027 0x6c40f806311b5 0x4c24284791026 0x40028041005a) (w 0x26452d40058022 0x4400f802b05da 0x20da009c001005a 0x2b3200dc81d08fe)) (q (w 0x64c05987bb0b12 0xb54009852314be 0x9400d8a510c4e 0xb4008801f0bd6) (w 0x207a00dc0050002 0x172400ec0f108fe 0x400284350036 0x209c02f40058022))) (q (q (w 0x1400085c90f96 0x6e0158123005a 0x121440c805f0f91 0x4008801b086a) (w 0xac091802d000a 0x6e016802b004e 0x8624284791025 0x84408847f1041)) (q (w 0x4400d85c90043 0x154586401b8002 0x164c49c82430cae 0x148c52f85d9049a) (w 0x2c016801f0026 0x7401280050b32 0x11fc000801b086a 0x7400f89570022)))) (q (q (q (w 0x44000801b086a 0x10d430e801c805f 0xc600880010036 0x90c02d82a502a5) (w 0x24fc12685930122 0x4c2918a5f0bb2 0xbc409803111ca 0x7c21a801d004a)) (q (w 0x2c000802d0022 0x9600d80050b32 0x15cc36d84fd1249 0x9fa017ca95049a) (w 0x8944aa831f00a2 0x9d424984fd017e 0xffc1fd81ad0db6 0x151c523899f0e56))) (q (q (w 0xb7c2ac802f104a 0x2a5449c8ac50cae 0x1f2c4138785051a 0x2c00f8003090a) (w 0x1664536812308ae 0x840168027000a 0xac0088001004a 0x130c58640038bbe)) (q (w 0x93449c8ac50cae 0x12443c180dd152a 0x7c0a185df0006 0x29b422b800b0a0e) (w 0xb401380050b32 0x4400080250042 0x121440f40038056 0xa018c82d005f))))) (q (q (q (q (w 0x6c01280310c3a 0x72001c0110002 0x115c1cf401d805e 0x164c52f80130e8a) (w 0x239458b8ac5152a 0x129c00e861d0bbe 0x1664005801b0006 0xb42838001000a)) (q (w 0x16a000c01f0022 0x187432b8601092a 0x174401040038bbe 0xac0a182ad04ca) (w 0x5c418a40058002 0xab413282388023 0x4e01581430002 0x224c58b85710109))) (q (q (w 0xab413286290f5a 0xac0a184910002 0x6e00980050706 0x124400d809700fd) (w 0x50c00082ad04ca 0x6e00283830056 0x17cc10e84bd1289 0xfb42ca85d7003f)) (q (w 0x27ec50585730bee 0x111426184d314ae 0x6c241882f14be 0x50c00082ad04ca) (w 0x7a010c0130056 0x415683ed0b2a 0x1c2898150803f 0xb8c08040258a46)))) (q (q (q (w 0x224c58b80030ae2 0xb629180b90486 0xbe21485e114d5 0xbc1c585711415) (w 0x3c016823d0556 0x940f9821d0d6a 0x1eb42eb80b9003e 0x50c00082ad04ca)) (q (w 0xe0c30e85230056 0x20bc1188a5f000a 0x99400d80130906 0xac0a18001055a) (w 0x934009401f8042 0x99402187cc804b 0xac0a18001055a 0xe1718002805b))) (q (q (w 0xc2a98aed0225 0xbc2be88e7005a 0x18d421e80251416 0x8400f802313f6) (w 0x120c4178231106e 0x1eb400985230036 0x50c00082ad04ca 0xe00283830056)) (q (w 0x60429181291615 0x189c0c6815a8027 0xc23c80050706 0x4402d401b8302) (w 0x4156801301b6 0xc23c80050706 0x16a002c01b0a46 0xab43b1857100aa)))))))) (q (q (q (q (w 0x4611d85230002 0xc002852300a9 0xcfc21780e08027 0x15c40118a5703d6) (w 0x44056801300b6 0x6c0c08003000a 0x17440004005849a 0x442e788248023)) (q (w 0x40018479000a 0x1ffc02d4003914a 0x4ac1d485a907ce 0xdd404088f302d2) (w 0x1fea002c5d50bb6 0xe4410401181d2 0x70406180111046 0xc4c0a58087146a))) (q (q (w 0x129458584a709be 0x10c403980c50552 0x16c1a38355038a 0x2a040028003126a) (w 0x148c51e860d0c0e 0x175416d812b0782 0x50c2ed8001055a 0x295a002c00b0056)) (q (w 0x4ac00283510b16 0xab4015814305b6 0x295a002c5db0002 0xb6c09585d504c6) (w 0xac0a18001055a 0x16a409f400b8bb6 0xaa409a4011872a 0x1dc00a86cd0027)))) (q (w 0x2c00881d30752 0xb6c09585f90ad6 0x175400283ef14fe 0xab40a185230bb6) (w 0x2c02b0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,253),(2,125909115535561),(6,119860593524869),(9,1017926779175133331),(11,119860593524883),(12,968354193227153521),(14,138553028739144),(19,92915242819609),(21,24),(26,132497661419545),(28,761161669178466329),(31,11342192727),(56,16912449632),(59,109411205955716),(71,117661972275286),(74,138551150149788),(94,124809201172684),(97,117658347577367),(119,120411020517577),(120,138552828133500),(123,7969952822025367298181),(132,118211258949768),(150,39715331605486878593283987273449267332),(152,1017935026518900883),(162,623994323798576687746836136068),(200,16912220213),(206,9298240002968761573509),(207,986407079945412756),(213,1843416),(229,118210990473352),(239,41875306786513269851882659837160792089),(242,128456817451800197893267464),(255,9482648889763808460966),(341,102266662445202),(352,990909030104375492),(370,122060220833927),(377,8154433775210881163462),(420,1622179),(435,1026937276964839556),(475,138552827101237),(500,65289410579971019784634500),(537,1135039063399366860),(590,138552693194805),(681,102266125492391),(700,47832782594073),(702,12081062043),(761,15369552038),(778,8818561598410118725766),(800,14295834808),(814,123159530176565),(976,98966516506685),(1019,1974488),(1020,102266997989525),(1023,120411020517574),(1044,7969952817077363474565),(1088,1157556511042060466),(1111,124259243991206),(1147,122060220833942),(1148,1017935026519163058),(1155,32987899224086),(1160,124258102870150),(1175,14430052536),(1204,972895731106570441),(1306,594278926672802243065335120008),(1310,1949922),(1327,15973785697),(1336,990910679573217413),(1344,15168299209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x20bc3c487a10af1 0x4156802b00e2 0x1e84483400b8006 0x2c01c88390f0e) (w 0x2ac05381b50186 0x32c0cf809504be 0xea451a857d018a 0x87c2a988810ffe)) (q (w 0x18340fc821d0442 0xab429d853f1222 0x176c001802b0002 0x1fdc218800f0baa) (w 0xedc01381908023 0xab40a1801585b6 0x176c001802b0002 0x1fdc219801106ea))) (q (q (w 0x24002800306ce 0x4c2004c0170026 0x176c16084510ff2 0xe404740118862) (w 0xc000802b01e2 0x22bc11081ca8037 0x6e00d865c803f 0xac0a182db003e)) (q (w 0x4400fc001055a 0x176c00b80130012 0x10a447c8a708013 0x3bc00d80008023) (w 0x1400f8367001a 0x176c00082ad05b6 0x2a002c02b0286 0x8a401380af036e)))) (q (q (q (w 0x16a429c8421076e 0x28f4001802b0002 0xba407b84950052 0xb04228857d0556) (w 0xd5c00883ab0852 0x4f403b807d001a 0x242ea837506f2 0x176c00082ad05b6)) (q (w 0x2e002802b0286 0x81c110882907d1 0x1400583490a7e 0xac0a1800905b6) (w 0x2a042ed8001055a 0x25a43ff80bc800b 0x2004c5bf06ea 0x2400a400b8b96))) (q (q (w 0xac0a180050bb6 0x160018001055a 0xdd4004c0391071 0xac00082c105e6) (w 0x141a7800300e2 0x342138008801b 0xc03880010056 0x8840ff88ae8013)) (q (w 0x2407883750212 0xc00285d50bb6 0x24bc32080f0800b 0xac0a1800505b6) (w 0x2c0018001055a 0x172c00e40058356 0xc0008383000a 0xc005849c800b))))) (q (q (q (w 0xc0c840098002 0x2c41c400d8002 0x32c00c40118006 0x220430682e511ee) (w 0x148c0ce8a5f0baa 0x166421384790006 0x4c2e788488027 0x4e001800b0002)) (q (w 0x2c00987f710a5 0x24006801108f2 0xfb409640098006 0x51411d82ab0be6) (w 0x41568003000e 0x115c0028615001e 0x1a62003c5230012 0x1c0fc82cf03ca))) (q (q (w 0x1664091820d00ca 0x3c4002881f0056 0x1c452f800908ae 0x1f62003c0030016) (w 0x2400080070072 0xc00580710056 0x2c01f8070800f 0x1f62006c0090006)) (q (w 0x21242a2800d03be 0x2c038881f000e 0x115c00280030002 0x22002c02b0012) (w 0x214c0158071006a 0x42e58003000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h27 h28 h32 h44 h58 h64 h115 h116 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562892 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4087,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z959 u51 51),Z2026,(R Z3207 u122 122)⟩,⟨Z185,(R u32 Z1190 32),(R u124 Z2259 124),Z3517⟩,⟨Z497,(R u32 Z1515 32),(R u127 Z2427 127),Z3829⟩,⟨Z681,Z1813,Z2806,Z3968⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,Z2061,(R u127 Z3293 127)⟩,⟨(R Z349 u69 69),Z1227,(R u101 Z2320 101),Z3615⟩,⟨Z521,(R u32 (R u27 Z1554 27) 32),Z2486,Z3900⟩,⟨Z751,(R Z1865 u116 116),(R Z2884 u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),Z2150,Z3331⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),Z2359,Z3666⟩,⟨(R Z564 u91 91),(R u101 (R u65 Z1698 65) 101),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3923⟩,⟨Z805,(R u37 Z1907 37),(R u121 Z2943 121),Z4014⟩⟩,⟨⟨Z159,Z1129,(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨Z471,(R u85 Z1475 85),Z2379,Z3746⟩,⟨Z617,Z1758,Z2768,Z3944⟩,⟨Z906,(R u37 Z1969 37),(R u121 Z3137 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u115 Z981 115),Z2031,(R u127 Z3240 127)⟩,⟨Z247,(R u32 Z1197 32),(R u124 Z2265 124),Z3525⟩,⟨Z501,Z1533,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3854⟩,⟨(R Z697 u16 16),Z1834,(R u115 Z2839 115),Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1038 u116 116),(R u121 Z2096 121),(R u124 Z3302 124)⟩,⟨Z386,(R u121 Z1280 121),Z2330,Z3619⟩,⟨(R u27 Z532 27),(R u127 Z1595 127),Z2586,Z3906⟩,⟨Z756,(R Z1869 u116 116),Z2893,Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1079 21),Z2158,Z3339⟩,⟨(R u65 Z443 65),(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2367,Z3675⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1724,Z2663,Z3929⟩,⟨Z818,(R u101 Z1933 101),(R u58 (R u57 Z2952 57) 58),Z4022⟩⟩,⟨⟨Z172,(R u21 Z1141 21),Z2211,Z3460⟩,⟨Z475,(R u85 Z1484 85),Z2386,Z3760⟩,⟨Z647,Z1765,Z2791,Z3950⟩,⟨Z924,(R u101 Z1988 101),(R u121 Z3150 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,Z2046,(R u127 Z3252 127)⟩,⟨Z288,(R u32 Z1202 32),Z2271,Z3564⟩,⟨Z505,Z1545,Z2462,Z3874⟩,⟨Z718,(R Z1843 u44 44),(R u127 (R u115 Z2849 115) 127),Z3979⟩⟩,⟨⟨⟨Z88,Z4125,Z88,Z88⟩,(R u21 Z1044 21),(R u121 Z2109 121),Z3319⟩,⟨Z400,(R (R Z1309 u25 25) u28 28),Z2341,Z3651⟩,⟨Z545,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2593 u116 116) u122 122),Z3912⟩,⟨Z767,(R u101 Z1890 101),(R Z2907 u116 116),Z4000⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R u85 Z1104 85),(R Z2167 u122 122),Z3384⟩,⟨Z455,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2371,Z3712⟩,⟨Z594,Z1750,(R u101 (R u85 Z2736 85) 101),Z3934⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u58 (R u57 Z2956 57) 58),Z4026⟩⟩,⟨⟨Z176,(R u85 Z1166 85),(R Z2220 u123 123),Z3500⟩,⟨Z484,Z1500,Z2409,Z3764⟩,⟨Z657,Z1796,Z2796,Z3955⟩,⟨Z929,(R u101 Z1998 101),Z3187,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1014 u28 28),Z2056,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R Z323 u5 5),Z1218,(R u101 Z2310 101),Z3577⟩,⟨Z516,(R Z1549 u96 96),Z2481,Z3881⟩,⟨Z723,Z1849,Z2859,Z3984⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4131,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1061 85),(R (R Z2139 u41 41) u44 44),Z3325⟩,⟨Z405,Z1326,Z2345,Z3658⟩,⟨(R Z559 u91 91),Z1659,(R u115 Z2639 115),Z3919⟩,⟨Z774,(R u101 Z1896 101),(R u121 Z2939 121),Z4008⟩⟩,⟨⟨Z150,(R u85 Z1109 85),Z2188,Z3432⟩,⟨Z463,(R u124 Z1440 124),Z2375,Z3719⟩,⟨Z603,Z1754,Z2753,Z3940⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4032⟩⟩,⟨⟨Z181,(R u85 Z1171 85),(R u124 Z2252 124),Z3510⟩,⟨Z491,(R u32 Z1511 32),(R u127 Z2418 127),Z3824⟩,⟨(R Z670 u69 69),(R u115 Z1801 115),Z2800,Z3962⟩,⟨Z936,Z2016,Z3199,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,Z2028,(R Z3209 u122 122)⟩,⟨Z186,(R u32 Z1191 32),(R u124 Z2261 124),Z3519⟩,⟨Z498,(R u32 Z1516 32),(R u127 Z2428 127),Z3830⟩,⟨Z690,Z1818,(R (R Z2832 u51 51) u63 63),Z3969⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1026,Z2062,(R u127 (R u124 Z3295 124) 127)⟩,⟨Z372,(R Z1229 u96 96),(R u101 Z2322 101),Z3616⟩,⟨(R u27 Z522 27),(R u32 Z1556 32),(R u121 (R u115 Z2516 115) 121),Z3901⟩,⟨Z753,Z1866,(R Z2885 u64 64),Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2152,Z3333⟩,⟨(R u65 Z437 65),(R Z1339 u122 122),Z2361,Z3668⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),(R (R u115 Z2646 115) u123 123),Z3926⟩,⟨Z807,(R u37 Z1910 37),(R u121 Z2944 121),Z4017⟩⟩,⟨⟨Z160,(R u21 Z1131 21),(R (R Z2196 u41 41) u59 59),Z3439⟩,⟨Z472,(R u85 Z1478 85),Z2381,Z3756⟩,⟨Z618,Z1760,Z2773,Z3947⟩,⟨Z920,(R u101 Z1985 101),(R u121 Z3138 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z983 u91 91),Z2033,(R u127 Z3241 127)⟩,⟨(R Z268 u5 5),(R u32 Z1199 32),(R u124 Z2266 124),Z3545⟩,⟨Z502,Z1536,(R (R Z2459 u16 16) u64 64),Z3861⟩,⟨Z707,(R Z1839 u44 44),(R u127 Z2840 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1039 u116 116),(R u121 Z2100 121),(R u124 Z3307 124)⟩,⟨Z394,(R Z1282 u91 91),Z2332,Z3620⟩,⟨Z539,(R u127 Z1599 127),(R (R Z2588 u116 116) u122 122),Z3907⟩,⟨Z762,(R Z1870 u116 116),Z2899,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),Z2161,Z3341⟩,⟨(R u65 Z446 65),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2368,Z3691⟩,⟨(R (R Z589 u28 28) u44 44),Z1726,Z2666,Z3930⟩,⟨(R Z828 u96 96),(R u101 Z1934 101),(R u58 (R u57 Z2953 57) 58),Z4023⟩⟩,⟨⟨Z173,(R u85 Z1156 85),Z2214,Z3465⟩,⟨Z476,(R u85 Z1487 85),Z2387,Z3761⟩,⟨Z648,Z1770,Z2792,Z3951⟩,⟨Z925,(R u101 Z1995 101),Z3158,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1010 u28 28),Z2050,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z293,Z1205,Z2276,Z3569⟩,⟨Z506,Z1546,Z2466,Z3875⟩,⟨Z719,(R Z1844 u44 44),(R u127 (R u115 Z2850 115) 127),Z3981⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4127,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1048 21),Z2112,Z3321⟩,⟨Z401,Z1316,Z2342,Z3652⟩,⟨Z547,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u115 Z2632 115),Z3914⟩,⟨Z771,(R u101 Z1891 101),(R Z2908 u116 116),Z4001⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R u85 Z1106 85),(R Z2168 u122 122),Z3395⟩,⟨Z459,Z1434,Z2372,Z3715⟩,⟨Z597,Z1751,(R u101 (R u85 Z2742 85) 101),Z3935⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u124 Z3097 124),Z4028⟩⟩,⟨⟨Z177,(R u85 Z1167 85),(R Z2221 u123 123),Z3501⟩,⟨Z486,(R u32 Z1501 32),(R u127 Z2411 127),Z3816⟩,⟨(R Z666 u69 69),(R u115 Z1797 115),Z2797,Z3957⟩,⟨Z930,(R u101 Z2000 101),Z3188,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4109,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1015 u28 28),Z2058,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z331,Z1220,(R u101 Z2311 101),Z3578⟩,⟨(R u27 Z518 27),(R Z1550 u96 96),Z2482,Z3895⟩,⟨Z724,Z1855,(R Z2880 u64 64),Z3989⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),Z2144,Z3326⟩,⟨Z406,Z1328,Z2348,Z3660⟩,⟨(R Z561 u91 91),(R u37 (R u1 Z1666 1) 37),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3920⟩,⟨Z775,(R u101 Z1898 101),(R u121 Z2940 121),Z4009⟩⟩,⟨⟨Z155,(R u85 Z1111 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3433⟩,⟨Z465,(R (R Z1441 u91 91) u96 96),Z2376,Z3721⟩,⟨Z606,Z1755,Z2764,Z3941⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4036⟩⟩,⟨⟨Z182,Z1182,Z2253,Z3512⟩,⟨Z492,(R u32 Z1512 32),(R u127 Z2420 127),Z3825⟩,⟨Z671,(R u115 Z1808 115),Z2802,Z3963⟩,⟨(R u27 Z941 27),Z2019,Z3204,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u115 Z969 115),Z2029,(R Z3210 u122 122)⟩,⟨Z187,(R u32 Z1193 32),(R u124 Z2263 124),Z3521⟩,⟨Z499,Z1520,Z2430,Z3831⟩,⟨(R Z694 u16 16),Z1822,(R u127 (R u115 Z2837 115) 127),Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,Z2063,(R u127 (R u124 Z3296 124) 127)⟩,⟨(R Z378 u16 16),(R u121 Z1268 121),Z2325,Z3617⟩,⟨(R u27 Z528 27),(R u32 (R u27 Z1558 27) 32),Z2541,Z3904⟩,⟨Z754,(R Z1867 u116 116),Z2887,Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z2154,Z3335⟩,⟨(R u65 Z440 65),(R Z1340 u122 122),Z2362,Z3670⟩,⟨Z567,(R u101 (R u65 Z1704 65) 101),Z2659,Z3927⟩,⟨Z808,Z1931,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4020⟩⟩,⟨⟨Z161,(R u21 Z1132 21),Z2198,Z3452⟩,⟨Z473,(R u85 Z1481 85),Z2382,Z3758⟩,⟨Z622,Z1761,Z2778,Z3948⟩,⟨Z922,(R u101 Z1986 101),(R u127 (R u121 Z3143 121) 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z2043,(R u127 Z3245 127)⟩,⟨Z284,(R u32 Z1200 32),(R u124 Z2268 124),Z3546⟩,⟨Z503,Z1543,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3866⟩,⟨Z712,(R Z1840 u44 44),(R u127 Z2841 127),Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1040 u116 116),(R u121 Z2102 121),Z3317⟩,⟨Z397,Z1288,Z2333,Z3645⟩,⟨Z542,(R (R Z1600 u91 91) u96 96),(R (R Z2589 u116 116) u122 122),Z3908⟩,⟨Z763,(R u37 (R Z1888 u5 5) 37),Z2900,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R Z2164 u122 122),Z3351⟩,⟨(R u65 Z449 65),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2369,Z3707⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1728,(R u37 (R u21 Z2710 21) 37),Z3931⟩,⟨(R Z829 u96 96),(R u101 Z1935 101),(R u58 (R u57 Z2954 57) 58),Z4024⟩⟩,⟨⟨Z174,(R u85 Z1157 85),(R Z2217 u123 123),Z3467⟩,⟨Z477,(R u85 Z1490 85),Z2389,Z3762⟩,⟨Z651,Z1774,Z2793,Z3952⟩,⟨Z926,(R u101 Z1996 101),Z3178,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1011 u28 28),Z2052,(R u127 (R Z3259 u123 123) 127)⟩,⟨(R Z298 u69 69),Z1214,(R u101 Z2304 101),Z3572⟩,⟨Z512,(R Z1547 u96 96),Z2472,Z3877⟩,⟨Z720,Z1845,(R u115 Z2851 115),Z3982⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2117,Z3322⟩,⟨Z402,Z1317,Z2343,Z3654⟩,⟨Z551,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u115 Z2633 115),Z3916⟩,⟨Z772,(R u101 Z1894 101),(R Z2910 u116 116),Z4002⟩⟩,⟨⟨Z146,(R u85 Z1107 85),(R Z2169 u122 122),Z3415⟩,⟨Z460,(R u124 Z1435 124),Z2373,Z3716⟩,⟨Z599,Z1752,(R u101 (R u85 Z2745 85) 101),Z3936⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4029⟩⟩,⟨⟨Z178,(R u85 Z1168 85),(R Z2222 u123 123),Z3505⟩,⟨Z488,(R u32 Z1503 32),(R u127 Z2414 127),Z3820⟩,⟨(R Z668 u69 69),(R u115 Z1799 115),Z2798,Z3959⟩,⟨Z932,Z2009,Z3192,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4110,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,Z2059,(R u127 (R u124 Z3291 124) 127)⟩,⟨Z334,Z1221,(R u101 Z2316 101),Z3579⟩,⟨Z519,(R Z1552 u96 96),Z2483,Z3897⟩,⟨(R Z747 u16 16),Z1859,(R Z2881 u64 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),Z2145,Z3327⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),Z2354,Z3663⟩,⟨(R Z562 u91 91),(R u37 (R u1 Z1672 1) 37),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3921⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4010⟩⟩,⟨⟨Z156,(R u85 Z1112 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3434⟩,⟨Z466,(R u21 Z1449 21),Z2377,Z3722⟩,⟨Z610,Z1756,Z2765,Z3942⟩,⟨Z883,(R u37 Z1960 37),(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4037⟩⟩,⟨⟨Z183,(R u32 Z1187 32),(R u124 Z2255 124),Z3514⟩,⟨Z495,(R u32 Z1513 32),(R u127 Z2424 127),Z3826⟩,⟨Z676,(R u115 Z1810 115),Z2803,Z3964⟩,⟨(R u27 Z944 27),Z2022,(R Z3205 u122 122),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u115 Z972 115),Z2030,(R u127 Z3239 127)⟩,⟨Z191,(R u32 Z1196 32),Z2264,Z3524⟩,⟨Z500,Z1532,Z2435,Z3832⟩,⟨(R Z695 u16 16),Z1825,(R u115 Z2838 115),Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1037 u116 116),(R u121 Z2093 121),(R u124 Z3301 124)⟩,⟨Z383,(R u121 Z1271 121),Z2329,Z3618⟩,⟨(R u27 Z531 27),(R u32 (R u27 Z1559 27) 32),Z2560,Z3905⟩,⟨Z755,(R Z1868 u116 116),Z2889,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),Z2156,Z3337⟩,⟨(R u65 Z441 65),(R u27 Z1358 27),Z2365,Z3672⟩,⟨(R (R Z586 u16 16) u28 28),Z1712,Z2660,Z3928⟩,⟨Z814,(R u101 Z1932 101),(R u58 (R u57 Z2951 57) 58),Z4021⟩⟩,⟨⟨Z164,(R u21 Z1140 21),Z2201,Z3458⟩,⟨Z474,(R u85 Z1482 85),Z2383,Z3759⟩,⟨Z645,Z1763,Z2790,Z3949⟩,⟨Z923,(R u101 Z1987 101),(R u127 (R u121 Z3144 121) 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,Z2044,(R u127 Z3246 127)⟩,⟨Z287,Z1201,(R u124 Z2269 124),Z3563⟩,⟨Z504,Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3868⟩,⟨Z713,(R Z1842 u44 44),Z2842,Z3977⟩⟩,⟨⟨⟨Z87,Z4124,Z87,Z87⟩,(R Z1041 u116 116),(R u121 Z2106 121),Z3318⟩,⟨Z399,Z1305,Z2340,Z3649⟩,⟨Z543,(R u32 Z1608 32),(R (R Z2591 u116 116) u122 122),Z3909⟩,⟨Z764,(R u101 Z1889 101),(R Z2906 u116 116),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R Z2166 u122 122),Z3378⟩,⟨(R u65 Z450 65),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2370,Z3708⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1749,(R u37 (R u21 Z2716 21) 37),Z3932⟩,⟨Z830,(R u101 Z1936 101),(R u58 (R u57 Z2955 57) 58),Z4025⟩⟩,⟨⟨Z175,(R u85 Z1159 85),(R Z2219 u123 123),Z3488⟩,⟨Z478,Z1496,Z2395,Z3763⟩,⟨Z654,(R Z1788 u51 51),Z2794,Z3953⟩,⟨Z927,(R u101 Z1997 101),(R (R Z3182 u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1013 u28 28),Z2053,(R u127 (R Z3260 u123 123) 127)⟩,⟨Z300,Z1215,(R u101 Z2307 101),Z3575⟩,⟨(R u27 Z515 27),(R Z1548 u96 96),Z2475,Z3878⟩,⟨Z722,Z1848,(R u127 Z2852 127),Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4129,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z2135,Z3323⟩,⟨Z404,Z1325,Z2344,Z3656⟩,⟨Z556,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u115 Z2636 115),Z3918⟩,⟨Z773,(R u101 Z1895 101),(R Z2911 u116 116),Z4006⟩⟩,⟨⟨Z149,(R u85 Z1108 85),Z2170,Z3417⟩,⟨Z462,(R u124 Z1436 124),Z2374,Z3718⟩,⟨Z601,Z1753,(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4030⟩⟩,⟨⟨Z180,(R u85 Z1170 85),Z2251,Z3508⟩,⟨Z489,(R u32 Z1504 32),(R u127 Z2416 127),Z3823⟩,⟨(R Z669 u69 69),Z1800,Z2799,Z3961⟩,⟨Z934,Z2011,Z3198,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z2060,(R u127 Z3292 127)⟩,⟨Z335,Z1224,(R u101 Z2317 101),Z3614⟩,⟨(R u27 Z520 27),Z1553,Z2484,Z3899⟩,⟨(R Z749 u16 16),Z1862,(R Z2883 u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4137,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),Z2148,Z3328⟩,⟨(R u1 Z411 1),(R Z1337 u122 122),Z2358,Z3665⟩,⟨(R Z563 u91 91),(R u101 (R u65 Z1692 65) 101),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3922⟩,⟨Z804,Z1905,(R u121 Z2942 121),Z4013⟩⟩,⟨⟨Z158,Z1128,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3436⟩,⟨Z470,(R u21 Z1455 21),Z2378,Z3724⟩,⟨Z613,Z1757,Z2767,Z3943⟩,⟨Z898,(R u37 Z1962 37),(R u127 (R u121 Z3132 121) 127),Z4038⟩⟩,⟨⟨Z184,Z1189,(R u124 Z2257 124),Z3515⟩,⟨Z496,(R u32 Z1514 32),(R u127 Z2425 127),Z3828⟩,⟨Z678,(R u115 Z1811 115),Z2804,Z3967⟩,⟨(R u27 Z953 27),Z2025,(R Z3206 u122 122),Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
