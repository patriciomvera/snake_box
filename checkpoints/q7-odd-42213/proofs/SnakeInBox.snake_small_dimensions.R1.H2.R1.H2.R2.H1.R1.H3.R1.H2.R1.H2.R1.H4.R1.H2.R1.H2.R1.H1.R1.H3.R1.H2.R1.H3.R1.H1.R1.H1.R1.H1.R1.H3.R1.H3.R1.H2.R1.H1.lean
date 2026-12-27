import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s1561413 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 846777897163456660) (lf 9371950412022486253726) (lf 139648178307096)) (node (lf 5704458261) (lf 106115691405495) (lf 811091) (lf 5704458261)) (node (lf 102815008776339) (lf 14832738501) (lf 17249050849) (lf 102815008776339)) (node (lf 1433773) (lf 15101272279) (lf 3293515) (lf 1433773))) (node (node (lf 11074183301) (lf 12416639157) (lf 141302345474209) (lf 139650191573046)) (node (lf 1237015) (lf 7084410014100092207262) (lf 7852433461) (lf 1237015)) (node (lf 6509830175) (lf 14966972615) (lf 3547567) (lf 6509830175)) (node (lf 4228243495) (lf 8389369947) (lf 3375457) (lf 4228243495))) (node (node (lf 13355901063) (lf 16845889723) (lf 1941613) (lf 13355901063)) (node (lf 87421443301511) (lf 9445602264933595545760) (lf 16980598971) (lf 87421443301511)) (node (lf 88521357598865) (lf 5839151123) (lf 3424553) (lf 88521357598865)) (node (lf 401453) (lf 1135030266232520908) (lf 3506547) (lf 401453))) (node (node (lf 7674566190327676371080) (lf 139100905971885) (lf 7449976881) (lf 7674566190327676371080)) (node (lf 18143619768341) (lf 181425459019852) (lf 14093884496544902529118) (lf 18143619768341)) (node (lf 3691372583) (lf 972894631594852500) (lf 3506487) (lf 3691372583)) (node (lf 12550840499) (lf 123710025195679) (lf 3506559) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 11437512784544503578662) (lf 12986944728738600452128) (lf 117658348077086)) (node (lf 5704425477) (lf 106115691372703) (lf 2056419) (lf 5704425477)) (node (lf 10478164998020239933460) (lf 14832738445) (lf 1157564759124213952) (lf 10478164998020239933460)) (node (lf 1417261) (lf 15101272217) (lf 3424597) (lf 1417261))) (node (node (lf 2617319431) (lf 12953526453) (lf 9445746396616225063072) (lf 138551351017536)) (node (lf 17044108140551) (lf 1441187619047702560) (lf 2105561) (lf 17044108140551)) (node (lf 53328528793617) (lf 1712209) (lf 3408153) (lf 53328528793617)) (node (lf 12819226791) (lf 68725987057741) (lf 3490145) (lf 12819226791))) (node (node (lf 9739988966106397196292) (lf 35738221977645) (lf 8389501005) (lf 9739988966106397196292)) (node (lf 118207768879239) (lf 5704884293) (lf 14020088513050675347516) (lf 118207768879239)) (node (lf 123708011454623) (lf 14698602707) (lf 3195179) (lf 123708011454623)) (node (lf 106114751783057) (lf 53332690034719) (lf 3219847) (lf 106114751783057))) (node (node (lf 1543675923) (lf 35738356244535) (lf 202317387923504) (lf 1543675923)) (node (lf 1261021641035644936) (lf 14631420108) (lf 14093884494345342271550) (lf 1261021641035644936)) (node (lf 12282355879) (lf 12617996332616565440534) (lf 3408193) (lf 12282355879)) (node (lf 1482805) (lf 140202833862863) (lf 105562780467216) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 105015642841255) (lf 1585320401323032608) (lf 105565196386356)) (node (lf 117108257235091) (lf 140200686117023) (lf 1859763) (lf 117108257235091)) (node (lf 86441664369572614550798350) (lf 7449747535) (lf 3227907) (lf 86441664369572614550798350)) (node (lf 11879686285) (lf 6376087579) (lf 3359063) (lf 11879686285))) (node (node (lf 4764917767) (lf 1531963) (lf 1603345246266867748) (lf 2064508)) (node (lf 47830433718279) (lf 106115691421873) (lf 2056315) (lf 47830433718279)) (node (lf 6509830169) (lf 6510223377) (lf 3522841) (lf 6509830169)) (node (lf 16040583343) (lf 123709890978005) (lf 3424613) (lf 16040583343))) (node (node (lf 112161729912964) (lf 8389140541) (lf 8523735119) (lf 112161729912964)) (node (lf 100615985488007) (lf 13691822212) (lf 14020088509751603462204) (lf 100615985488007)) (node (lf 1008911880453079192) (lf 12544308438262509879364) (lf 3375413) (lf 1008911880453079192)) (node (lf 105564995960976) (lf 69825498701903) (lf 3441021) (lf 105564995960976))) (node (node (lf 1220629) (lf 35738356211743) (lf 958515) (lf 1220629)) (node (lf 101715631349909) (lf 7315529805) (lf 1153061709118423230) (lf 101715631349909)) (node (lf 3288653861) (lf 122610110881943) (lf 3522881) (lf 3288653861)) (node (lf 11363716796102272647188) (lf 122610245099679) (lf 86871619387416) (lf 11363716796102272647188)))) (node (node (node (lf 13221568645) (lf 828762948696850582) (lf 123709890961617) (lf 139650057355316)) (node (lf 117110136316053) (lf 105015642808479) (lf 8389566549) (lf 117110136316053)) (node (lf 8191075032088930599054) (lf 14027448519) (lf 3350935) (lf 8191075032088930599054)) (node (lf 15906218149) (lf 1810525) (lf 3490135) (lf 15906218149))) (node (node (lf 11208302727) (lf 12819341499) (lf 1958087) (lf 123159664394326)) (node (lf 47832446984199) (lf 141300197728433) (lf 8523833435) (lf 47832446984199)) (node (lf 35736342700049) (lf 1728595) (lf 3211559) (lf 35736342700049)) (node (lf 401455) (lf 139103322218709) (lf 3457393) (lf 401455))) (node (node (lf 113810124955783) (lf 139100906021045) (lf 17114718383) (lf 113810124955783)) (node (lf 6715326495144419672198) (lf 13893165191) (lf 1153060609606779068) (lf 6715326495144419672198)) (node (lf 434213) (lf 12544308438262509764628) (lf 3506485) (lf 434213)) (node (lf 3557187603) (lf 69825364418639) (lf 3359103) (lf 3557187603))) (node (node (lf 5704425491) (lf 69823350956063) (lf 974899) (lf 5704425491)) (node (lf 7969822186296669536392) (lf 14027432133) (lf 141304359002337) (lf 7969822186296669536392)) (node (lf 162730271342600) (lf 999917878962077846) (lf 3342663) (lf 162730271342600)) (node (lf 846777897163571364) (lf 140202699579551) (lf 1245208) (lf 846777897163571364))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 1843297) (lf 105563719991326)) (node (lf 46730922074117) (lf 106115691405471) (lf 811059) (lf 46730922074117)) (node (lf 119859250946194) (lf 15906480325) (lf 17249050817) (lf 119859250946194)) (node (lf 1532077) (lf 14564384921) (lf 3342667) (lf 1532077))) (node (node (lf 13221666949) (lf 106115288719513) (lf 9445746397716005191888) (lf 1572928)) (node (lf 17044108140563) (lf 9371810785588751483038) (lf 8523800663) (lf 17044108140563)) (node (lf 18144022437905) (lf 16040845519) (lf 3178761) (lf 18144022437905)) (node (lf 11879702695) (lf 53332555767885) (lf 3408225) (lf 11879702695))) (node (node (lf 1677795335) (lf 1548349) (lf 1024109) (lf 1677795335)) (node (lf 100615985504407) (lf 9445602264933327044768) (lf 17114816699) (lf 100615985504407)) (node (lf 106113677910169) (lf 14430150867) (lf 3457321) (lf 106113677910169)) (node (lf 3288702993) (lf 1826911) (lf 3252619) (lf 3288702993))) (node (node (lf 7674638247921714299016) (lf 864795044787683500) (lf 202317522370640) (lf 7674638247921714299016)) (node (lf 13745439023113) (lf 1695949) (lf 14093884496544902529086) (lf 13745439023113)) (node (lf 3691307015) (lf 990910679573102740) (lf 3522871) (lf 3691307015)) (node (lf 12148170899) (lf 123710025162959) (lf 3539327) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 11437512784544503578646) (lf 1585320401457348640) (lf 123155906297886)) (node (lf 5704687637) (lf 140200686117047) (lf 2056403) (lf 5704687637)) (node (lf 10478164998020239884300) (lf 1695823) (lf 3162371) (lf 10478164998020239884300)) (node (lf 4094009381) (lf 1008925627905638552) (lf 3473749) (lf 4094009381))) (node (node (lf 4764803079) (lf 12416622745) (lf 6644342821) (lf 1736788)) (node (lf 30238650343447) (lf 1441187619047604256) (lf 2105529) (lf 30238650343447)) (node (lf 53330676293663) (lf 6510223439) (lf 3424537) (lf 53330676293663)) (node (lf 11745419407) (lf 8389402717) (lf 3514795) (lf 11745419407))) (node (node (lf 84122371432583) (lf 4362575925) (lf 8389500973) (lf 84122371432583)) (node (lf 118209782161559) (lf 5704818693) (lf 14020088513050675216444) (lf 118209782161559)) (node (lf 106113677861009) (lf 14430134419) (lf 3244331) (lf 106113677861009)) (node (lf 106114751766673) (lf 53332690001999) (lf 3375485) (lf 106114751766673))) (node (node (lf 10134659219) (lf 35738356244511) (lf 974965) (lf 10134659219)) (node (lf 1261025489527685128) (lf 1679437) (lf 141304358756543) (lf 1261025489527685128)) (node (lf 11745419399) (lf 12618104422856248672278) (lf 3440961) (lf 11745419399)) (node (lf 11363464594523139899412) (lf 123710025097375) (lf 1179664) (lf 11363464594523139899412)))) (node (node (node (lf 4630683653) (lf 100617327796375) (lf 123710025212121) (lf 1474612)) (node (lf 117110136283283) (lf 105015911309471) (lf 1728691) (lf 117110136283283)) (node (lf 122606352326807) (lf 6375989319) (lf 3252619) (lf 122606352326807)) (node (lf 15906250925) (lf 14967087323) (lf 3408215) (lf 15906250925))) (node (node (lf 4765048839) (lf 4228358203) (lf 1603345245595533348) (lf 2080894)) (node (lf 47832447000599) (lf 141300197744801) (lf 8523849851) (lf 47832447000599)) (node (lf 4362346513) (lf 123709085573265) (lf 3326235) (lf 4362346513)) (node (lf 8781505959783715618958) (lf 139103322218715) (lf 3457381) (lf 8781505959783715618958))) (node (node (lf 113809185431687) (lf 8389107765) (lf 8523735087) (lf 113809185431687)) (node (lf 118208171532423) (lf 1630279) (lf 141304224522429) (lf 118208171532423)) (node (lf 1008911880453079184) (lf 12544200348022960848916) (lf 3391797) (lf 1008911880453079184)) (node (lf 105564995944592) (lf 53332689936415) (lf 3473789) (lf 105564995944592))) (node (node (lf 1677893651) (lf 69823350956087) (lf 1007735) (lf 1677893651)) (node (lf 119307817394325) (lf 6241755205) (lf 1153061708313116862) (lf 119307817394325)) (node (lf 2617548809) (lf 999917878962176198) (lf 3547567) (lf 2617548809)) (node (lf 11363716799950764670996) (lf 140202699612319) (lf 98966247473176) (lf 11363716799950764670996)))) (node (node (node (lf 10000375941) (lf 855785096552431766) (lf 123709890961569) (lf 1490998)) (node (lf 117110136283269) (lf 140200551833775) (lf 8389566517) (lf 117110136283269)) (node (lf 1318945) (lf 14966989007) (lf 3416479) (lf 1318945)) (node (lf 15906349229) (lf 53332555817045) (lf 3539287) (lf 15906349229))) (node (node (lf 10134610055) (lf 12685107379) (lf 1958055) (lf 139652339056726)) (node (lf 84022336846697872777953286) (lf 141300197728417) (lf 8523833403) (lf 84022336846697872777953286)) (node (lf 53328528744465) (lf 5839167571) (lf 3309863) (lf 53328528744465)) (node (lf 4362477615) (lf 139103322218701) (lf 3482023) (lf 4362477615))) (node (node (lf 927837191354310790) (lf 106115557138605) (lf 16040714415) (lf 927837191354310790)) (node (lf 7895918115861830975622) (lf 14430036103) (lf 1139548160517701820) (lf 7895918115861830975622)) (node (lf 303109) (lf 121510599237781) (lf 3522869) (lf 303109)) (node (lf 3959873587) (lf 69825364418591) (lf 3383707) (lf 3959873587))) (node (node (lf 46732801122323) (lf 69823216705591) (lf 1007715) (lf 46732801122323)) (node (lf 7969822190145161576584) (lf 14832771277) (lf 141304359002305) (lf 7969822190145161576584)) (node (lf 162730942447624) (lf 999917328870719638) (lf 3162443) (lf 162730942447624)) (node (lf 846777897163571348) (lf 140202699514015) (lf 116558433779736) (lf 846777897163571348))))) (node (node (node (node (lf 1204357) (lf 34638307581975) (lf 53332690051105) (lf 1294366)) (node (lf 46732801155093) (lf 140200686117051) (lf 679987) (lf 46732801155093)) (node (lf 6241345557) (lf 13758931085) (lf 141304224555201) (lf 6241345557)) (node (lf 1532079) (lf 15101272277) (lf 3375445) (lf 1532079))) (node (node (lf 13221798021) (lf 12953526455) (lf 9445746397716005191840) (lf 117660629778496)) (node (lf 30238247673875) (lf 1581121) (lf 8523800631) (lf 30238247673875)) (node (lf 35736342749209) (lf 14966972559) (lf 3211543) (lf 35736342749209)) (node (lf 12819243183) (lf 68725987057749) (lf 3440993) (lf 12819243183))) (node (node (lf 1677795333) (lf 35738222026805) (lf 893005) (lf 1677795333)) (node (lf 118208171548823) (lf 9445602263833815416992) (lf 2072701) (lf 118208171548823)) (node (lf 123705863954585) (lf 14698586323) (lf 3506473) (lf 123705863954585)) (node (lf 532529) (lf 53332690034775) (lf 3449251) (lf 532529))) (node (node (lf 7674638256168252850312) (lf 1135012671898730668) (lf 202317522370608) (lf 7674638256168252850312)) (node (lf 10330320810210796666888) (lf 1794253) (lf 14093884496544902398014) (lf 10330320810210796666888)) (node (lf 30239724199943) (lf 1761367) (lf 3350935) (lf 30239724199943)) (node (lf 12550856883) (lf 140202833862871) (lf 83572547584016) (lf 12550856883)))) (node (node (node (lf 872488965) (lf 11437512780695877238806) (lf 12986944728738600452128) (lf 139648580960286)) (node (lf 46732801122309) (lf 106115691307167) (lf 2056371) (lf 46732801122309)) (node (lf 1302559) (lf 5436465223) (lf 3187075) (lf 1302559)) (node (lf 11879686309) (lf 1794139) (lf 3490133) (lf 11879686309))) (node (node (lf 1543626759) (lf 12953526425) (lf 7315431461) (lf 1753174)) (node (lf 47830836387863) (lf 1441187618913386528) (lf 1777849) (lf 47830836387863)) (node (lf 2214797329) (lf 6510223437) (lf 3473689) (lf 2214797329)) (node (lf 16040452263) (lf 8389369941) (lf 3539297) (lf 16040452263))) (node (node (lf 84122371432581) (lf 68723839311925) (lf 15906472108) (lf 84122371432581)) (node (lf 100615985488019) (lf 1459212463857246212) (lf 14020088513050138345532) (lf 100615985488019)) (node (lf 123708011454609) (lf 1744981) (lf 3309867) (lf 123708011454609)) (node (lf 105564995961004) (lf 69825498701911) (lf 3391869) (lf 105564995961004))) (node (node (lf 10403094675) (lf 69823350956091) (lf 1007733) (lf 10403094675)) (node (lf 1261025489527668744) (lf 5436448837) (lf 1153061709118554334) (lf 1261025489527668744)) (node (lf 12282290311) (lf 12618104419007622332438) (lf 3473729) (lf 12282290311)) (node (lf 11363716799950764785700) (lf 140202833862815) (lf 116557896908816) (lf 11363716799950764785700)))) (node (node (node (lf 10000343173) (lf 855785096552530086) (lf 141302345490653) (lf 116560312827956)) (node (lf 99516071190661) (lf 140200551866551) (lf 137454121795762) (lf 99516071190661)) (node (lf 122608365609119) (lf 7449731143) (lf 3293443) (lf 122608365609119)) (node (lf 12684992677) (lf 16846135515) (lf 3424599) (lf 12684992677))) (node (node (lf 9597689991) (lf 4094124083) (lf 1603345246266621988) (lf 117661971955796)) (node (lf 47832446984211) (lf 106115557171377) (lf 8389615707) (lf 47832446984211)) (node (lf 6509830161) (lf 123709085556881) (lf 3391773) (lf 6509830161)) (node (lf 1450033) (lf 139103053766869) (lf 3342703) (lf 1450033))) (node (node (lf 96217938927759) (lf 106115557187765) (lf 1648386740299874350) (lf 96217938927759)) (node (lf 118209782210711) (lf 179225630400518) (lf 1153060609606910172) (lf 118209782210711)) (node (lf 1351717) (lf 12544308438262509879316) (lf 3424565) (lf 1351717)) (node (lf 1466419) (lf 69825498701855) (lf 3506557) (lf 1466419))) (node (node (lf 46730922074131) (lf 35738356146207) (lf 974947) (lf 46730922074131)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 1148555359906676926) (lf 6789122479188201341064)) (node (lf 1333091880531165192) (lf 999917878962176150) (lf 3178821) (lf 1333091880531165192)) (node (lf 103916265447573) (lf 140202699579599) (lf 100065759117336) (lf 103916265447573)))) (node (node (node (lf 11074117765) (lf 106115288719541) (lf 141302345474257) (lf 116560447045686)) (node (lf 810731505810817156) (lf 140200551833759) (lf 958549) (lf 810731505810817156)) (node (lf 2214846489) (lf 16040730831) (lf 3449251) (lf 2214846489)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 3211615) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 12685107355) (lf 1630375) (lf 138553498501216)) (node (lf 100615582834835) (lf 7121298999747529801888) (lf 17114833147) (lf 100615582834835)) (node (lf 53330676293657) (lf 6107603027) (lf 3375401) (lf 53330676293657)) (node (lf 3288719377) (lf 139103053717709) (lf 3506545) (lf 3288719377))) (node (node (lf 97316511015049) (lf 139101174472885) (lf 139654017433774) (lf 97316511015049)) (node (lf 7896026205551422750854) (lf 117661570228358) (lf 1153060608667254972) (lf 7896026205551422750854)) (node (lf 11544076420) (lf 990910679573217476) (lf 3359031) (lf 11544076420)) (node (lf 3691405331) (lf 105784551419033653416149022) (lf 3408255) (lf 3691405331))) (node (node (lf 1677893637) (lf 69823216672815) (lf 1007699) (lf 1677893637)) (node (lf 7969822190145161560200) (lf 15906513101) (lf 17249067233) (lf 7969822190145161560200)) (node (lf 162730942431240) (lf 123709622509781) (lf 3195211) (lf 162730942431240)) (node (lf 828761849185206420) (lf 8265145767599913156766) (lf 117657945423896) (lf 828761849185206420))))) (node (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 1585320401457348688) (lf 116558836432926)) (node (lf 3556941829) (lf 106115691372719) (lf 111830139851395718072385586) (lf 3556941829)) (node (lf 4093911061) (lf 15906611405) (lf 17248821441) (lf 4093911061)) (node (lf 12483674284) (lf 14564368537) (lf 3391829) (lf 12483674284))) (node (node (lf 1543577607) (lf 12416639129) (lf 9445746397715736690848) (lf 123158187999296)) (node (lf 47830433718291) (lf 1441187619047702576) (lf 7986667575) (lf 47830433718291)) (node (lf 53328528793625) (lf 8781650092566125265038) (lf 3375385) (lf 53328528793625)) (node (lf 16040468655) (lf 6510321749) (lf 3473761) (lf 16040468655))) (node (node (lf 1677860873) (lf 68723839311931) (lf 892973) (lf 1677860873)) (node (lf 100615582834823) (lf 1613893) (lf 14020088513050675347548) (lf 100615582834823)) (node (lf 106113677910161) (lf 14295916691) (lf 3522857) (lf 106113677910161)) (node (lf 401425) (lf 69825498701915) (lf 3187075) (lf 401425))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 202317522141232) (lf 7674638256168252833928)) (node (lf 1261025489527685140) (lf 1794255) (lf 14093884496544365527102) (lf 1261025489527685140)) (node (lf 1324087980348203014) (lf 12618104422856248672326) (lf 3375425) (lf 1324087980348203014)) (node (lf 12282388627) (lf 123710025162911) (lf 86871082516496) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 11437512784544503480342) (lf 1585320401457250336) (lf 100067638165556)) (node (lf 99516071190675) (lf 140200686117039) (lf 1859795) (lf 99516071190675)) (node (lf 86441664369572614550798358) (lf 6376005711) (lf 3195139) (lf 86441664369572614550798358)) (node (lf 12685025453) (lf 6376104027) (lf 3539285) (lf 12685025453))) (node (node (lf 2617434119) (lf 864792845495992472) (lf 1603345246266867780) (lf 1835104)) (node (lf 30238247673863) (lf 106115691421881) (lf 17181638840) (lf 30238247673863)) (node (lf 4362346521) (lf 53331750395921) (lf 3490073) (lf 4362346521)) (node (lf 12819226767) (lf 8389369933) (lf 3391845) (lf 12819226767))) (node (node (lf 83572078723204) (lf 68723839311917) (lf 1957999) (lf 83572078723204)) (node (lf 118209782145171) (lf 117111747289221) (lf 114852565098911132447113276) (lf 118209782145171)) (node (lf 864779649745617040) (lf 51132995510293) (lf 3326251) (lf 864779649745617040)) (node (lf 97318457409680) (lf 53332690001951) (lf 3416479) (lf 97318457409680))) (node (node (lf 12013723795) (lf 35738356211759) (lf 958547) (lf 12013723795)) (node (lf 119307817394327) (lf 6241787981) (lf 1153061709118554302) (lf 119307817394327)) (node (lf 100067236438150) (lf 12618104422856248573974) (lf 3506497) (lf 100067236438150)) (node (lf 11363716799950764785684) (lf 140202699612375) (lf 123154966773776) (lf 11363716799950764785684)))) (node (node (node (lf 11074084997) (lf 855785096552530070) (lf 141302345490593) (lf 123157382692916)) (node (lf 117108257235077) (lf 140200551866527) (lf 1024117) (lf 117108257235077)) (node (lf 7010483411371519295630) (lf 7449862223) (lf 3326211) (lf 7010483411371519295630)) (node (lf 11611185293) (lf 16846151899) (lf 3473751) (lf 11611185293))) (node (node (lf 10134560903) (lf 8254890043) (lf 1859783) (lf 123159530176596)) (node (lf 47832447049751) (lf 106115557171361) (lf 8389615675) (lf 47832447049751)) (node (lf 6510092321) (lf 123159329751244) (lf 3359007) (lf 6510092321)) (node (lf 4362477615) (lf 123709890928845) (lf 3408241) (lf 4362477615))) (node (node (lf 113810124972175) (lf 139101174472891) (lf 17114718415) (lf 113810124972175)) (node (lf 118209782145159) (lf 14430101703) (lf 1153060609606910140) (lf 118209782145159)) (node (lf 368677) (lf 12544308434414017740820) (lf 3473717) (lf 368677)) (node (lf 3691421747) (lf 69825364451415) (lf 3539325) (lf 3691421747))) (node (node (lf 3556941843) (lf 69823350956079) (lf 974931) (lf 3556941843)) (node (lf 7969822190145161576596) (lf 7315496973) (lf 17249067261) (lf 7969822190145161576596)) (node (lf 162730942447652) (lf 972895731106496662) (lf 3227975) (lf 162730942447652)) (node (lf 101716973625493) (lf 122609976598687) (lf 105563317338136) (lf 101716973625493)))) (node (node (node (lf 13221601413) (lf 101717107974297) (lf 123709890896033) (lf 123157516910646)) (node (lf 954846693886673028) (lf 140200551768223) (lf 958517) (lf 954846693886673028)) (node (lf 4362346527) (lf 14027448463) (lf 3514795) (lf 4362346527)) (node (lf 3288719399) (lf 6510321755) (lf 3318163) (lf 3288719399))) (node (node (lf 11208417415) (lf 12819325083) (lf 130857051930790) (lf 139653010145376)) (node (lf 118207768879251) (lf 9445602264933595545776) (lf 16980599003) (lf 118207768879251)) (node (lf 53330676293649) (lf 5704933395) (lf 3408169) (lf 53330676293649)) (node (lf 4362477613) (lf 1008927827197329612) (lf 3539313) (lf 4362477613))) (node (node (lf 6493974569610265067656) (lf 139101174472877) (lf 7449976913) (lf 6493974569610265067656)) (node (lf 1253401) (lf 745551) (lf 2089087) (lf 1253401)) (node (lf 1368103) (lf 990910679573217428) (lf 3408183) (lf 1368103)) (node (lf 12282405043) (lf 140202833862875) (lf 3441023) (lf 12282405043))) (node (node (lf 3556974613) (lf 69823216672799) (lf 1007667) (lf 3556974613)) (node (lf 10404369013426501148690) (lf 14027432077) (lf 17249067201) (lf 10404369013426501148690)) (node (lf 163831125229612) (lf 14564384981) (lf 3244363) (lf 163831125229612)) (node (lf 846776247694688404) (lf 9371954918371161129118) (lf 123155503644696) (lf 846776247694688404))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169629585c50b49 0x1392320c1df042d 0x129413f86438966 0x191e19d836a8c8b) (w 0x1926263847d06a1 0xa16142828f030d 0xa3e23b847d09c9 0xda22d7c5cf0b5d)) (q (w 0x7ba1b4c36f08ee 0xdbe0eb84a1010a 0x1642325c3f506e5 0x176c2ae464d8bb6) (w 0x1912328c5270c9f 0x173c2e6465387aa 0x131c32bc5a30cab 0x2cc07346598816))) (q (q (w 0x197624584ec8cb7 0x82a32fc64d0a4d 0x177c2b084e508fe 0x16542cc851d0a3e) (w 0x11e4242836a8cc3 0x1354245835e8cc7 0x199e25e84d48ccb 0x1762334c33b06a9)) (q (w 0x19b62e5866b8bb6 0x19be097808101c9 0x189a338c6550b6d 0x18a2339c5030a02) (w 0x18a6339863d0a0e 0xa0e141828d030d 0x18aa146c14301f5 0x19d62fc8673870e)))) (q (q (q (w 0x17e433bc3890c5d 0x14d62e785348cf3 0x19ee25e84fb09b1 0x161233ec09906bd) (w 0x15a233fc5910bb6 0x17242be46818b9e 0x1a162ed85a08d07 0x17142aa46878bb2)) (q (w 0x1a2e32785508d13 0x161a14ec29d042d 0x1a362d185878b9e 0x16a2342c6850b21) (w 0x1a042a945a98b56 0x1a462e285888d1f 0x135a349c47d09c1 0x9cc2724695897a))) (q (q (w 0x1a662ed85668d2f 0x159a05dc5250175 0x11c40f545258c9e 0x26430941eb83e6) (w 0x173c2db41f38c56 0x15342cf85808b6f 0x136234dc17f05c2 0x11bc1ac469d84ba)) (q (w 0xa44161435386a6 0x14642a743598286 0x120c219454f82fe 0x1a8613382aa8d3f) (w 0x154a351c18d030d 0x16ac2ac46a58b9e 0xe0c31646a78b1a 0xa5614a81868d53))))) (q (q (q (q (w 0xab22ecc6990bb1 0x16ac2c646998d1e 0x1ab622084dc8d57 0x862357c4b909c9) (w 0x15340bf46b18926 0x1ace18082e88a9b 0x109c21483210726 0x1ade147836a8d6b)) (q (w 0x1ae606480bf0011 0x2f606380bd0011 0x1742344c6890ba1 0x1a2426546bb8b8a) (w 0x71434c81ea8d13 0x4d4206469982b2 0x1afe22184c88d7b 0xaa4340c6810b99))) (q (q (w 0x154c2e7853e8d83 0x5640e281ed02ee 0x15042e2856a8d87 0xeac34481ec8d8b) (w 0x22344c49b04a6 0xdd401186c780d6 0xe541cb835d06be 0x17142ca43958686)) (q (w 0xaaa2cac5df072f 0x13b2364c12b04f2 0x170c28846cb897a 0x1b3e000854b0d9b) (w 0x1502368c261030d 0x96436845418b8a 0x15fa369c1fb0da3 0x1b3617080010d9a)))) (q (q (q (w 0x146e28d85cd0995 0x7b232bc6570995 0x11ec21846d583ae 0x1b660ef81fc8daf) (w 0x1b6e25183cd06cd 0x82236ec2730555 0x1b7e252820983ae 0x145a370c68709c9)) (q (w 0x6540c345178a32 0x19040fe81fb0526 0x16a4203429383be 0x16662d585988a33) (w 0x5640bb46e38ac2 0x1b7e13986de8dcb 0x12841d3808b06a9 0x1ba625984ca8dcf))) (q (q (w 0x131a375c68d0815 0xd542c4851d0ba2 0x1bb634782a88b13 0x195c20546ef83de) (w 0x1bc6342840a8caf 0x61a379c1c50555 0x1a0426446f58986 0x836371820c8def)) (q (w 0x3aa298c5210a61 0xcc420746e38142 0x132c23e83548df3 0x147428f85d10b1a) (w 0x228ec5550ab2 0xdba288c5130a22 0x126428e45138486 0x4f413986f28a3b)))))) (q (q (q (q (q (w 0x3aa28fc6230c36 0x77c0fc4555808e 0x151e29085468b1b 0x7c22b1c5210ac5) (w 0x156a379c08503ae 0x1b3c0bf45218a42 0x1b3e11086d88ab7 0x5fa28ec51d03dd)) (q (w 0x11ec217454b8a96 0x15fe2bf82e08db3 0x16e212ac255030d 0x11a42d385b98b76) (w 0x173c29446fb8822 0x1b922a9c0ed0aa6 0x840fd45cf838a 0x1bfe00b804e8dfb))) (q (q (w 0x7c2380c19503f5 0x17aa381c4a1010a 0x8842c647058662 0x1c2611086408e0f) (w 0x14a2385c47f09c9 0x142c000470d8b0e 0x16ec2a1450b8a1a 0xdb22a1c52d0a1b)) (q (w 0x129c059865b0cbe 0x1c34073470f8676 0x1c341aa471186aa 0x1c5605780ea8e27) (w 0x15ac295c5c50a55 0x39a38cc0e70e2f 0x1b6a38dc0a100e2 0x13ba378c3cd0de2)))) (q (q (q (w 0xcec36d471d897a 0x83c23c82068db7 0x83e1a18374840f 0xd7c18083b505d1) (w 0xb741bf834306c2 0x5bc0ef86d285bb 0x1c5e38b80ea8da7 0x14f238fc04d00c1)) (q (w 0x15762ae853d8bb6 0x126c129808b0a39 0x1b603681188a3b 0x131a376c6ed03d9) (w 0x1a0c2ce47218886 0x96c12a459d85c2 0x6560ca826484ab 0x1a0e1558525040d))) (q (q (w 0xab238cc7190559 0x1472391c251025e 0x9e4272451d875a 0x30c10b472587b6) (w 0x120c2184727844e 0x16a394c1f10907 0x72412a41ab8356 0x27a395c2c30582)) (q (w 0x72c142472d80d6 0x12ba397c2c1058a 0x6340fc47318702 0x64e0c984d7091a) (w 0xa8a399c385095d 0x36a39ac1810306 0x73a39bc0050006 0xb0c16081a7031e))))) (q (q (q (q (w 0x73e35d85b0834f 0xdca35dc23904c9 0x1bf4383473987c6 0x14f42c846fd83be) (w 0x191c33f83548a7b 0x19fe02385ea8b23 0x60c0f0815d03f1 0x16c62e285b08e77)) (q (w 0x8522e2c3e7084d 0x1cf614584ef0876 0x73e21a81cf099d 0x10d61bb843d0431) (w 0x16ca267c507095d 0x5407b45b38b76 0x8e40ca401581f6 0xb0a0cac1fd03f6))) (q (q (w 0x96c12a82830346 0xb140e582828b77 0x1540d9473f8582 0x9542dd82830392) (w 0x7ea02ac73f04b6 0x5a410a41b3891a 0x16ee14081868507 0x1a8a3a0c28b0429)) (q (w 0x8040f086a3834a 0xd823a1c2c503f6 0x19c423447458132 0xbf42144747898e) (w 0x145e28b80008e93 0x8623a3c4b30e8d 0x8e4151474b82da 0xa5614d82948e9b)))) (q (q (q (w 0x8523a7c18504c9 0xa6c2778751835a 0x6a410c4753897a 0x1d340d4c1df0c82) (w 0x1c040fe474d8c82 0x1400180dc8e03 0x17342db846481bb 0x173621080fc8b6f)) (q (w 0x86a2b8c5730ae1 0xa5432041a38346 0x110425884d68ae7 0x1c942ca836a8eab) (w 0x165625184b307b6 0x1d320e6c18d0399 0x77c0fd81a90526 0x1d5e14586408e4b))) (q (q (w 0x1d660ef87530da1 0x17b23adc43b09e5 0x71c2f5475d838e 0x1c001809e8ebf) (w 0x1d8e14d82828ec3 0xa0a3b2c03f0429 0x10f41bc42998532 0x1da61dc835e8ecf)) (q (w 0x1dae12f8257030d 0xb0a3b6c48d09dd 0x16420d1c2870346 0x641b045918676) (w 0x1dc621d84ee8edf 0x13b23b9c1c70bd1 0x122421f44398872 0x944318477589da))))))) (q (q (q (q (q (q (w 0x82c13384f08eef 0xa723bcc47f0962 0x13c23bdc1df0186 0xa5e37a8187052e) (w 0x1d0e12e87430581 0x7600e819702b9 0x1d5a01ec03d0355 0x87c3bd4197843a)) (q (w 0x1bce25086f28357 0x133a37ec2210df9 0x129434b47578452 0x64e13081928d2f) (w 0x1cfa330c4a50cc1 0x12642c4473f828e 0x73e24b81ce8b13 0x1de202ac14700a9))) (q (q (w 0x6a4149477988e6 0x145628a80008527 0x5fa000c50f0001 0x15ec170417f8a92) (w 0x15262be82e08a1f 0xb822bdc58105c1 0x170424342e18b06 0x14de2ed8536890f)) (q (w 0x143a297c5ab0a5d 0x1724000450f8b8e 0x5fe2e4817e8003 0x15da2a4c5c90a91) (w 0x167c28a45778b86 0x15ee2cf857a8a2b 0x1b0a299c5650a65 0x5643944565893e)))) (q (q (q (w 0x56434f81ec8afb 0x1c0400b815c8b03 0x16bc2c0458383fa 0x7b22c0c49f0d4a) (w 0x174429085b10906 0x56422184c90bae 0x2dc105459f8936 0x125c35f45ab84e2)) (q (w 0x170e2b1820a8b83 0xfa417445c78bc6 0x66c26c43df87be 0x122c2edc44d0b93) (w 0x19941af83630606 0x9940fd46658772 0x99624684c30e02 0xa82261c295042d))) (q (q (w 0x12f436584f10362 0x176e2ed84d48d3f 0x1afe30282710c35 0x10c2361c6610c8d) (w 0x11ec2ab87298b66 0x56424f859f03da 0x72c2dd45578886 0x16ee16282c10392)) (q (w 0x1dac0e482870585 0x11fc2ab477b8b76 0x840fc45578b3e 0x61c2cfc73b03c2) (w 0xb141608193034a 0x15d416641938e86 0x10bc166c50f02b6 0xe941d4832b0862))))) (q (q (q (q (w 0x1344234847b096a 0x16bc32a85b90b82 0x125c15685690ada 0x131a287c1c50886) (w 0x13cc258844f0b6e 0x11ec263457589e2 0x125c2d786550862 0xcfc19e86cc8b6f)) (q (w 0x104419fc32b067b 0x12741d3808106aa 0x5dc02280290c56 0x11140e2813d02fa) (w 0x18ac04083528e77 0x18aa3a1c5690b0e 0x1cec2168743074e 0x15ac2a085690b0e))) (q (q (w 0xcf239dc56f0b52 0x3b41aa800d004e 0x2041d3810b0e32 0xcac196862b093a) (w 0x161c29a873b08d2 0x16e42b5852b0ad2 0x4f40e282ad0ada 0x974311400d8486)) (q (w 0x9bc052855a8e33 0x99c05087090c36 0x15c429882ab01ce 0x1044164833e8e77) (w 0x163c2d6835306aa 0x4f402280430e76 0x1bea19fc49d038a 0x10ca3a1c445065a)))) (q (q (q (w 0x1c4240820102aa 0x120624e835306a2 0x12023bec1990899 0x143a240c5870b5e) (w 0x10c19e477f827a 0x1e0e183877c8f03 0x13c23c2c37f095d 0x9740c94787897a)) (q (w 0x840cc815c8327 0x136424681f903f6 0x167c0fd478989ba 0x7240c341e183c2) (w 0x55c2a641c98396 0x81413d81770397 0xf1c357427d84fa 0xcac19682e08b3f))) (q (q (w 0xf4422282e08d5f 0x167c357840f08d2 0x29428b851504fa 0x3b407380450086) (w 0x1e2e245837684fb 0x5ea1e4c3c90815 0x138a3c6c0eb040a 0xab23aac4630eaa)) (q (w 0x14c43c6478f838a 0x1143c0478d8a8e 0xe9c04080ed06aa 0x101620283548f03) (w 0x10b40b1833d06a1 0x12740be817b02b6 0x1d40578516885b 0x1e4607680eb0106)))))) (q (q (q (q (q (w 0x1e4e052807501cd 0x1e5602280430a2d 0xb823c9c7930f22 0x104420783a307a2) (w 0x102a3cbc7930d5e 0xe6c1e3859f0d0e 0x111422882e08d0f 0x169c2dc846908ce)) (q (w 0x1e663c987970d5e 0x145c0ed80a50415 0x55c0b181610a9e 0x55e0be817b02b6) (w 0x1e6e05281dd0415 0x55e3cd879502ad 0x3543cac289042d 0x102a3cec1df043a))) (q (q (w 0x1e861cd879f878e 0x39a1e4c39b0791 0xd52051c0750146 0x16842c3866b051e) (w 0xe643d1c40b0b46 0x121423b820a8f4b 0x149c2c3864f06aa 0x11de05580e70a52)) (q (w 0x1a1c2b5852b0f31 0x1ea626084d88f4f 0x1e7a3a1c3a30e85 0x145c357879f873e) (w 0x10c022827d00e6 0x1eb601282d08f57 0x296052807301cd 0x1ebe2b1854702ad)))) (q (q (q (w 0x1f407580af0a21 0x14bc052827d0f56 0xcac2bf81570ac2 0x1abc3d785e3065a) (w 0x136203ec4a50f3e 0x26c1af40a5860e 0x55e1958410815f 0x12743a183a70f02)) (q (w 0x1e0610e82bc860f 0x1e023cfc79d0c35 0xcb420847818512 0x10c05480ea8f57) (w 0xd7c38d83748153 0x104420783990786 0x2ac105471b8686 0x1ec625985c08f5f))) (q (q (w 0x12d411b854f0d5d 0x8de26884c70822 0x103a25ac0750a21 0x1abc1708467062e) (w 0x1ed61fb83788f67 0x2225bc4b70995 0x12da3dbc0d7019e 0x20c07644b7848e)) (q (w 0xb2419e47b9808a 0x144219ec35506a6 0x10ba039c57f00e6 0x1b64264442f85ea) (w 0x1eee01280088db3 0x9ae123826b0551 0x5f238ac0430e29 0x5f23dec15b008a))))) (q (q (q (q (w 0x18ca3dfc0ed0a86 0x18123e0c6310cf6 0xbc4324479f8f3e 0x28c36642ed85da) (w 0xbc63dc83c90152 0x1ee405480a30ab5 0x6dc2b8853104d6 0xc3c34d4649837e)) (q (w 0x102c1e484b705da 0x163c2d685d70822 0xe940df81b70c92 0x9d4127855a85db) (w 0x9ac3dc80a90146 0x15c429882ab055a 0x2a61d2840b0b5a 0x9d620585a501d5))) (q (q (w 0x6fe0db81bf0a99 0xc3e15586c502f5 0x5e225bc16104de 0x11cc273455b82be) (w 0xaac2ec847389d2 0x82c23f869689cf 0xafa23fc64f0cd6 0xbb405444e984ce)) (q (w 0x15c4135873a8153 0x1c40c4833d0b1e 0x163437e81fb02ba 0x62624e822103be) (w 0x66403887a509b9 0x163437e81fb02ba 0xb42135c22103be 0xbb61af83610602)))) (q (q (q (w 0x1ba22ecc0050126 0x19443cd46498d82 0x15fc17085110f26 0x11de04084768ca3) (w 0x1bf40ae46c1874e 0x5e2362c2210b1a 0x1b1239dc0ed0a86 0x1d36384874d0e6a)) (q (w 0x1ace1af86b306c1 0x12da37bc6f70551 0xf1c2bf41b7836e 0xb2432843c787a2) (w 0x2043d143d18596 0x129427144b7874e 0x1afc1fc86328ca3 0xd0c1bf835e8d7f))) (q (q (w 0x18cc1fc86048f27 0xe5404d86b287f3 0x35c16b84950012 0x17641ba8373086e) (w 0xe560ef834306fe 0x1a5214ec0d50539 0xf4c0c4443789ee 0x10dc31883a50152)) (q (w 0x342c686c50332 0x10c022829d0c0a 0x127411081df038a 0x16a4183400d8c56) (w 0x15ac2b785870a56 0x99c054c2ab0ad2 0x6260e280d50e12 0x15bc29585a905e1)))))))) (q (q (q (q (q (q (q (w 0x139c15584510ad6 0x18141ea829d84f2 0x1d0c00686330312 0x186c0e283950c56) (w 0x150c07542f18c46 0x19040af80a102f6 0x862183c1df042a 0x15ac0af852b0dc6)) (q (w 0x99c187c2ab061e 0x7140ef8221060e 0x188c17883078c36 0x1b3c3dd836085e3) (w 0x10d406b80090136 0x77c1a1837f0bb2 0xa7430240d78442 0x340c487430c66))) (q (q (w 0x186c0e280d70c56 0xc1c311400d8c46 0x3617883c3001a 0x1dfa0c4c4f70f0d) (w 0xb7214ec6310eee 0x2404d829d05ae 0x17641b983750082 0x9f214ec37f0686)) (q (w 0x14ac2a085b90b52 0x15b42b780710cd6 0x147c35985670ad6 0xfe41f883f7094a) (w 0x188c0e282030c0a 0x414205427d8686 0x14ac2d4810f01ce 0x159c2b5856f0a6e)))) (q (q (q (w 0x9f413880ab0556 0x18ac1bf829d0786 0xcfa13ec623038a 0x1dfc127854b096a) (w 0x9bc0c48631074a 0x10c022826704d2 0x2a60e286330152 0x129413987a70a3d)) (q (w 0xa7631181c50406 0x2a435f86c107f1 0x188c13e849d053a 0x1ddc15640a98406) (w 0x14ac16b82dd0ad6 0x28400480eb0136 0x17641b983750082 0x8da13ec34306fe))) (q (q (w 0x110c1d2877f049e 0x6242d685d70c62 0x6dc0e282670f1a 0x11542324237893a) (w 0x1ecc16f839b085a 0x16e42d487910b6a 0x15bc2c3852b0a82 0xaac2b4856b0ada)) (q (w 0x1d0c14e8633046e 0x6dc0e2827d0c56 0x1c5a0dbc0a90c46 0x1afc1fc82ab0156) (w 0x1f438d42378406 0x16a414e862b06fe 0x15bc29585410b72 0x9cc28f856b0ada))))) (q (q (q (q (w 0x188c0e281b7046e 0x3600680a90406 0x9fc39581470c09 0x6c412a407d84ce) (w 0x51c39f80550e56 0x2a6197841080ab 0x18ca0dbc55b0431 0x1d6c3a0423789fe)) (q (w 0x18cc30d81df0516 0xa1422c84f284fb 0x1b0214ec25b04aa 0x7840e482bf04ce) (w 0xb7633f80550c0a 0x6d422183a50ae9 0x12740c482bf0c62 0x1f0216fc7850c56))) (q (q (w 0x11dc178c399074a 0xb7c13382910c0a 0x18ac319849d053a 0x8a411b878504fa) (w 0xcc43a3427d801a 0xae403385eb0ebe 0xe6410083370576 0x1eec167801f0032)) (q (w 0x125c04d83610f26 0x100c31880090886 0xdfc1a185d90a06 0xb6c16b801f8452) (w 0xa761a1837f06e6 0x102c3cb83d50f3d 0x175429885a90f42 0x110c1d284c70bae)))) (q (q (q (w 0x18ac318849d0966 0xaee2d2840e8573 0x9f4281829d0571 0x634274429d801a) (w 0xf542c686c504d6 0x18ac24e879f0c36 0x12da135c2290f0a 0x15403e860507aa)) (q (w 0x1a1c3cc407d8cfe 0x10442d685310f1a 0x6d40e485eb0662 0x11443aa42df894a) (w 0x19ac2dc871507a2 0x16842d385310902 0x1a1c20885ad0b46 0x11dc3024307894a))) (q (q (w 0xc1c19885eb00aa 0xe9c16f82bf04ce 0x1c640f0826b00fa 0xa94315849d0572) (w 0xa7403ec2290f0a 0x9d2135c00d04fa 0x18ac24e82dd05e2 0x195c25884ee84eb)) (q (w 0x18c41428459074a 0x90c12e825b04aa 0x65c30d80ab04ea 0x18ac31983f9093a) (w 0x1e1425783710786 0xdda11bc229046e 0x34e069825b85b6 0x194c30283f7003e)))))) (q (q (q (q (q (w 0xeac26385cb0cd6 0x186c2598443092e 0xd0c28180d70c62 0x140c15c823706fe) (w 0x1e0c26b401f846e 0x7c03e40d7891a 0x36006826b046e 0x7e30280550bd5)) (q (w 0x82a006c1310019 0x11fa02ac5670c9e 0x24c004407d894a 0x1f6139807c846f) (w 0x9cc03e85670555 0x9d6346835484d7 0x29421b427d8816 0xa761a58008814b))) (q (q (w 0xae611087590d89 0x1c1a15fc00d0c59 0x1d6415c84d70332 0xae611084f7097a) (w 0x82a16ec31d08b9 0xb4216fc0ab04e2 0xfbc1b942f18606 0xb2c0418352860f)) (q (w 0xc7612684c88597 0xcbe1db83b105d1 0x196219bc383095d 0x86a19fc1310756) (w 0x140425743538142 0xe5627e84ae86e3 0x64400d830900a1 0x86200dc06100ca)))) (q (q (q (w 0xe241b8405183be 0x6462dc846680cb 0x12ba1e8c3890729 0x140c25743d389fe) (w 0x102c342836a87f3 0x99c0b6821a885b 0x11de0b686b088ab 0x190c259851b0bb9)) (q (w 0x1c7223fc3ab04a6 0x1ac41bb448189f6 0xcc423444958196 0x50406080fa896b) (w 0x940ae404b8096 0x3dc01b80fc8183 0x506380815c81f7 0x12ec34d44c783fa))) (q (q (w 0x11cc272831508a6 0x13a6326866b06ce 0x1c7227dc4430e8d 0x1164277451b852a) (w 0x150e0d887508a3f 0x156e0ef87650e11 0x5a422c876d0e81 0x169e370840a8aeb)) (q (w 0x1bd22dac5030f09 0xa5427984f10a86 0x83e1bf820e8a87 0x17562c682810d45) (w 0x1dea329c3b909b9 0x9342ab4657829a 0x1a1628384248cb3 0x1a361ae802306bd))))) (q (q (q (q (w 0x39a351c07f01cd 0x20438746bf827a 0xf3413986608d83 0xe9c09b840a8dc3) (w 0x48421646e3879a 0xfa4279470f879e 0x8f611e81028e2b 0x1c722e1c5c30b35)) (q (w 0x109a14fc29f08b2 0xc841bb47178666 0x8ac0fd432186ea 0x1c6e11481fa8e33) (w 0x1eba38ec3bd0f25 0x8b419b472b83ae 0xd7c18083608e87 0x1d5616b864a8ea3))) (q (q (w 0x1a5a3adc0550551 0x9fc395475f8966 0xdcc02083748e57 0x1372020c34306fe) (w 0x4bc15447658e92 0xd0c39c476d84a2 0x122c26a477b85ae 0x1dfe17c82fd06ba)) (q (w 0x10023c1c22b095d 0x9cc1054145828a 0x1e361e7840a8803 0x12ba3c8c34906e9) (w 0xe1c257479789ee 0x124c21e83768f33 0x1e8e1dc835c8f3f 0x3e23d2c09903f9)))) (q (q (q (w 0xffa011c0190046 0x13ac1ff47a785ca 0x1ece042865a8f5f 0xde41ba82db0539) (w 0x1b9c09086ea853b 0xe3c17046eb874e 0x11ac10542f585ea 0x23428b438f88e2)) (q (w 0x1ac036447180f6 0x40e11f810280db 0x2cc25386630415 0x61a11fc64d0c9e) (w 0x136426a819b0472 0x1a8e08e86a28337 0x1324008851705e9 0x460f684cb03de))) (q (q (w 0x18a17ac349060d 0xe043ab43078652 0x1eee1e1836a8f73 0x3b2349c69306d5) (w 0x124c0fe47c1808e 0xe2411583708f87 0x1f1e11587988f8b 0x1f2625983cd09c1)) (q (w 0x1e32334c3a50cd1 0x90c356478d824e 0x1eae1d187aa8d5b 0x10a23e5c22700c9) (w 0x8b41fc47cd8636 0x1d961dd87648f9f 0x1dfa2adc2210ab5 0x129c2d5477f85f6))))))) (q (q (q (q (q (q (w 0x99625e82648b57 0x195a052c4bd0149 0x127c2be46578a0a 0x1b6624b86d88afb) (w 0x12da349c4a30d25 0x8843a644b78262 0x7440c081d28e9b 0x74e1a385d883a3)) (q (w 0x1f22052c4f70149 0xa6c2ba45d98946 0x11fe24d847e8537 0x15d61cd83a305c1) (w 0x1b2a3e4c67f0bf1 0x1a9c0f544f989f2 0xe6412183550d4f 0x13723e8c4d509ae))) (q (q (w 0x88425747d38606 0x1e241ad81fa8fab 0x39c32f86468faf 0x1f66053836a8cbf) (w 0x1f6e05f808f01ed 0x50604c81410f49 0x18ee1ea83cf0c75 0x18ec30483cd0c19)) (q (w 0x18ee36b85c08c1b 0x48609081350bcd 0x1b2a09ac7cd0849 0xdf43d146d789ee) (w 0x1f762d7857c8f9b 0x12940eb8055054d 0x14243cc405584e6 0x15e62bc82d48f33)))) (q (q (q (w 0x1f7e2eb8571054d 0x1f8619a833305d1 0xbbe20782ef0815 0x1c2a3f1c39307f9) (w 0x4ac377447988f2 0xf54272846d08f2 0xb428b470b84f2 0x41403b810f0222)) (q (w 0xbbc18882e1010e 0x159c29b840b081e 0x1c2c154856f0b52 0x9e4239812b0b3e) (w 0x564376402d87aa 0xf5413c84790256 0xaa2016c02d08d6 0x9e401685e30ae2))) (q (q (w 0x142c291402d8256 0x21e1c0837080ef 0x41625380b30cbd 0xc34366410f8102) (w 0x4c16480690062 0xd441b38647080e 0x161c1cb85a906aa 0xcec2ee85df0bc2)) (q (w 0x44625183cd093a 0xaa41568269037d 0xc0618087d28257 0x2ea235c15903e1) (w 0x2b432f40018002 0x61413140bb824a 0x2cc10541858302 0xb52285c1d7094e))))) (q (q (q (q (w 0x3a216ac57f0aee 0x112c34d45238a62 0x146628c85bc8897 0xdaa29bc5170af1) (w 0x2cc13540b5816a 0x502135c3cd027a 0x1f320a0c1df043e 0xd0c34645778686)) (q (w 0x1ac41ba45798772 0x16f634782a68aff 0xaaa024c0770091 0x111437d4077827a) (w 0x1a34168835c8bc3 0x111c222869a8cbf 0x171e33185c68d1f 0x9cc059875f0cc2))) (q (q (w 0x127c0f646638946 0x1ac62b486a502b2 0x1f7c2e046cd854e 0x75c0e286cc8ddb) (w 0x152c0b185108d9b 0x103c1ce86ae8a97 0x2c428b470b8816 0x9b42a640a7814e)) (q (w 0x6407e426d84ee 0x2a61d480a88033 0x5c615381710411 0x3a20e5c57b0395) (w 0xa9a2bdc0430162 0x10bc1a84107820e 0x67c0b3442f8592 0x5f20cfc17902fa)))) (q (q (q (w 0xcc0bc47cd808e 0x2c4021836d0fa7 0x1f9612581ea8fbf 0x88e111828b042d) (w 0x85c1408287030d 0xc3418a84628503 0xc5425c82e088c7 0xa9a18ac47309ca)) (q (w 0xac3e94205840a 0xbc013817888e7 0x13c2017c47306da 0x183c30884bd0516) (w 0x116427c41798c32 0x6034800088e7 0x153225cc1c508d1 0x9242a647d384de))) (q (q (w 0x22c2f947e7848a 0x2b435147e98102 0x604680008d47 0xb822fac0810be9) (w 0x1e8417780a7061a 0xf340708083081e 0x3862488214814f 0x6ce12e81b30d39)) (q (w 0x33606680d10011 0xb02177c45309c5 0x4b42f4430d8ed6 0x1a760cc81868923) (w 0xd9a3f5c0810bfd 0x16642d48647014e 0x1c92053c4a30676 0xa060ef87010502)))))) (q (q (q (q (q (w 0xcec37183a704e9 0x7ec368819484eb 0xd5c386865a8fdb 0xf3c323470d8676) (w 0x10bc18a47ef816e 0x11ec28b85870b5e 0x1bc427280890b46 0x1b8c34383cd0222)) (q (w 0xe9c19d827304ea 0x1b843234111826e 0x5142114315879a 0xb8c17282fd0852) (w 0x10da0a2c5db09aa 0x166a217c0a5089a 0x4bc38645238a46 0x4bc15546878102))) (q (q (w 0x1126224844a8dc3 0x62436b81b10335 0x115c27c444b897a 0x189c1c583d289f3) (w 0xe2c257470d8c7e 0x2041d387108fe3 0x1fd61dd82e88fe7 0xac16a47f78766)) (q (w 0x3a4323836d07b2 0xae19d85290b26 0x1fe6250808b04e9 0x16223fdc4510d35) (w 0xcec25985d908be 0x19ac2d18407074a 0xcec1aa85850b0e 0x1042203c3cd074a)))) (q (q (q (w 0x191a22fc13b0662 0x1abc20745858b86 0x10060eb84008b87 0x2ea3e9c2690fa5) (w 0x1c4205dc4a307b6 0x1b5a3fec3a70262 0x144a36bc3fb08ae 0xe642cd84d90a42)) (q (w 0x128419d859106d6 0xdaa289c4a7010a 0x19e4257420d841a 0x156435586e68fff) (w 0x128419d815903e2 0x7c63ff808b03ae 0x7c43ffc22d0bf1 0x68c18641f18c46))) (q (q (w 0x28408d82890347 0x1bac2c8827d0c0a 0x128419d861b074e 0xc361e6822d0946) (w 0x22c18680650c5d 0x188c0f885f9045a 0x1dac142851e83e3 0x1a54220857c861b)) (q (w 0x147c12f830c8a3f 0x162c29085b3097a 0x19dc31986e70b1e 0x17e4045833b0f9e) (w 0xc8c3c341f183e2 0x188a186c4bd09de 0x35c38d41f183e2 0x184c12e81b30402))))) (q (q (q (q (w 0x3cc0c940d7845a 0x8b43e780d70c26 0x1e2206bc1f10bf2 0x3ce12e81930836) (w 0x188a06bc0d70c45 0x35e06b81b38a06 0xd5a0f8c13b0aa9 0x14842c386f30856)) (q (w 0x166c2c98599090e 0x75c28986470962 0x214250833b0166 0x184c215c61b0647) (w 0xe2c1fc8229044a 0x35c06f8365069a 0xf3420184a30a06 0x144e09d87c0890f))) (q (q (w 0x147e09d86f90b4a 0x1aac01582c906ad 0xae37985590d4a 0x157c35281590de5) (w 0x56401545558a16 0x21425084a30676 0xae30d83d70166 0x10aa291c5230c8d)) (q (w 0xae25185030056 0x68a215c6570cfd 0x2b430282890292 0x1f7c0cf41a38142) (w 0xbcc2a4853902b2 0x1934286835706aa 0x14b41ec83d70b0e 0x3a429185290a4e)))) (q (q (q (w 0x128c19d842b0346 0xe2c10180850942 0xd340158225095e 0xae28180df06ca) (w 0x16ec16182570391 0xfe20a3c289028e 0x67e30b838b0452 0x184c11480f3095d)) (q (w 0xd340cf81a38a06 0xae01580df06ca 0x140c0cfc2250fe1 0x35c243802a84af) (w 0x1aac20287b28057 0x56437985590a5e 0x128419d84a70646 0x16cc2be4357810a))) (q (q (w 0x10162c7858b0a42 0x5643e884410dce 0x67c2508621097a 0xcec1b2834d06ae) (w 0x100c015850301be 0x35a0cfc0d7010a 0x12743fe43578102 0x148e11487f0890f)) (q (w 0x2cc19d8357090d 0xe4c1df435781ae 0x18640bc80a50cf6 0xd941a685230a06) (w 0x5e6201850301be 0x12740d683530fe5 0x1dac14a82250a36 0x97430c860f0262))))))))) (q (q (q (q (q (q (q (q (w 0x140c19d817904be 0x67c01580d706ae 0xf0c3c3863282f3 0x155413384a70646) (w 0x67e06b802b0a06 0x11041cc840506a9 0x128419d86950cf6 0x11643b541ad810a)) (q (w 0x12f428182af09de 0x186c14d876a852b 0x140c31981ad052a 0x67e01580d7033e) (w 0x1c320d1c1a30c2d 0x1e240c984af0836 0xd340d1822904ba 0x35c28180df06ca))) (q (q (w 0x188c0cf81790056 0x7ac356857c8057 0x60c36b82a081af 0xcac03941798302) (w 0x103c3d587a10086 0x166c298808301d6 0x128c323864d0b42 0x58c1064073879a)) (q (w 0x116424041838172 0x11c09687be8327 0x97c1428192808f 0x92c35341938ed6) (w 0x1220cfc39906aa 0x151c2e7817d0052 0xd9c378859b027e 0x1260e283cd02b2)))) (q (q (q (w 0xc4372853d06d5 0x71402485370066 0x89c2574033879a 0x114428c84668093) (w 0xf340e280330656 0x14840ac87e48067 0x1b9c317413f8b1e 0x22c015833b027e)) (q (w 0xcd41f082e88347 0x17ac09a84250852 0x47c09986790c0a 0x1a640cf811b025e) (w 0x100c25081590496 0x67e0d1802b0676 0x68e26a87490bb5 0x18ca0cfc08b033d))) (q (q (w 0x13a42b341ad89ee 0xb436482790492 0x18fa0f5c3cd0946 0xaa09fc13f0dce) (w 0xcec09f862f0ff2 0x67c27b85010056 0x173c2ae8208827f 0x191a104c26f02c2)) (q (w 0x1a943268569040a 0x1f9c0f685650aa2 0x128419d81830a2a 0x8240eb8159038a) (w 0x6442cb4183894e 0x15d4357836b08a2 0x21419d84710002 0x61cd83cd0946))))) (q (q (q (q (w 0x64629f8593005d 0x177c2a38397005d 0x114c3fd402f8bc6 0x91423d802f09c2) (w 0x16bc2c084330492 0xe6c0f580010322 0x71419d834f0746 0x128425181590306)) (q (w 0xcc046807b079a 0x21403d808d0676 0x140431740018946 0x6b40158001005f) (w 0xba2000c19f027e 0x3aa019c3f307f6 0x59c0ba407b8086 0x9dc29d826d0316))) (q (q (w 0x38c15582ad0a2a 0x1cc2b785450162 0x29c13580750106 0xf3401581c5027a) (w 0x6000861280e7 0x66a046c2fd0bb5 0x8e413140a78732 0x62423980a681c7)) (q (w 0x1352053c3c30e22 0x6ec3f3408d811a 0x5d60978698827f 0x7ba0c1c4570cb9) (w 0x62e0eb82730b7a 0x10020c8c37d0af1 0xac42ea419b894a 0x6b624d831c833f)))) (q (q (q (w 0x3ca0f5c4970e41 0x129c2c240f38a0a 0x81624e833c83db 0x42104c4a30d85) (w 0x140439940118936 0x67e10e819e841b 0x18ca12fc4a30629 0x1b4213bc0010572)) (q (w 0x15c43504285853e 0xd541e1858f0f0e 0x127409b83a704fa 0x71427b833b0c5e) (w 0x29c087427d8056 0xac19d80b3025e 0x8ac1e840a7897a 0x186c24e80a70bf2))) (q (q (w 0x9dc31984f704fa 0x8843f840a78002 0x9d624e8274821f 0x15c03642778056) (w 0x11c04f82e90bd6 0x104c1d983bb0836 0x1bf40fd878902aa 0x71414c86d10b1a)) (q (w 0x77c257810f0c0a 0x1b82023c0df0442 0x57c0bb850d0ada 0x334320821904ce) (w 0x1b442c686fd02aa 0x140430581c50532 0x2ec11081df008e 0x9dc0158365069a)))))) (q (q (q (q (q (w 0x19e41b8862e808f 0x8840538277008e 0xbcc16a40478002 0x81c343871102c6) (w 0x149c1eb864f071e 0x1b0432d81050626 0x9cc19d80b3025e 0x18ba036c02b0c36)) (q (w 0xac115806504ea 0x29c023806d0bf2 0x77c39340478002 0x1b6228853680cb) (w 0x7e434a81e10d39 0x29e10f87530eb2 0x29a05dc12f01cd 0xe9c21640a783be))) (q (q (w 0x20430084a3079a 0x2843f581370676 0x1ce0398620819b 0x15d435785e105c1) (w 0xe6c2d085c2820b 0xcec1b5842d0c9a 0xf2c1e28104821f 0x3343924105821e)) (q (w 0xac15280710442 0x2cc12f8632819b 0x3342fc802b00e6 0x1ce02380010fd6) (w 0xdac32685a10dc5 0xd9430686330946 0x1c9406180a10676 0x89c038802b054a)))) (q (q (q (w 0x1cc02380010c5e 0x128c24e811080e7 0x9cc10480b900d2 0x18cc30d802b079a) (w 0x41e08382aa819b 0x11c03980cd0c5d 0x33615c85f480e7 0xefc37d838d0d5d)) (q (w 0x1a5405284d90882 0x145c14284f7097a 0x43e0448137038a 0x2dc05c83a70be2) (w 0xac1a680690166 0x1494083411189ee 0x6240b18267040e 0x10b408283c30a2e))) (q (q (w 0x22403c8137038a 0xac253833b074e 0x402380cd0222 0x294019407980e6) (w 0x22612c81e08067 0xd341d3810f0c09 0x66410040cd89ee 0x41636881870d2a)) (q (w 0x1a405b80b90199 0x102205cc02b0c36 0x4dc1d38153060e 0x740ae80dd01ea) (w 0x7542d081fd0b06 0x6bc1b581ed0c9a 0xf0c05c8267034a 0xa7c22c869f09de))))) (q (q (q (q (w 0x186c25381050302 0xcec1b280a70112 0x13dc01582a5097a 0x11c03c822b00e2) (w 0x1e5a015c0730002 0x11c3f5822b0cee 0xae03980010056 0x11c3e280810bf1)) (q (w 0x184a000c0010056 0x114c273402b8116 0x1dc11f8566808f 0x1b443d4818680e7) (w 0x226050819a80f3 0x56435285af01ad 0x9b4023854c8117 0x11e09f82450492))) (q (q (w 0x1a62053c6a50fb9 0xd0403640b98496 0x3361b4836b0d26 0x35e309813d0171) (w 0x1dfc2ed84bf05d1 0xee406ec429026a 0x18bc1c2850101eb 0x431580b90236)) (q (w 0x59a06bc61301ae 0xa60bf85390052 0xa2082c1370171 0xa612282490342) (w 0x41e0e286990556 0x5f4083811b01b9 0x22c2b4853f0b9e 0x17fc1c285010772)))) (q (q (q (w 0x17ec0ac81c5020a 0x35e00080d70be6 0xc3206ec2570c39 0x1a8c30241058516) (w 0x17ac2d681470a62 0x18cc1e6851f0816 0xed41de82e9020a 0x51c30241058732)) (q (w 0x144c07385eb015a 0x894082808b0a52 0x188c06e861b0a06 0x4c4201800106ca) (w 0x832056c0d70c26 0x195c3ae40dd844a 0x18dc0ac842b0f7e 0x414106862e820b))) (q (q (w 0x41630d8001044a 0x18dc09686570bd9 0x17bc0a3860a820f 0x41c106812d023a) (w 0xe1407a4107844a 0x46c083861d0c3e 0x13143148623020a 0x37430b40f58002)) (q (w 0x3d430a860f0c22 0x2b606b8001015a 0x17e206bc1930cf5 0x841b140ad815a) (w 0x12f42e4866681eb 0x41e28b86ae820b 0x10fa087c3bd05d1 0xb42088c2dd0632))))))) (q (q (q (q (q (q (w 0x38421f413585f2 0xa3c169844f04ce 0x19ac1b583690d26 0x127c23540e18c9a) (w 0x54e106862a827f 0x18cc30280330311 0x99c0e282ad0486 0x15bc285819b0b56)) (q (w 0x1afc293852f0c9e 0x75c059862f027a 0x2b4101822f02a6 0x1a9409f40338002) (w 0xcc31141538a52 0xdac237846a8067 0x5760eb84a7079a 0x54e05681d702a5))) (q (q (w 0xf0c2c985dd0199 0x35c342808b0c66 0x15ec02283850772 0x3a4073811b0c56) (w 0x2b405984a702a6 0x33601985030002 0x2cc0a9c13101cd 0x1a94326815c82cf)) (q (w 0x2cc0b385290a4e 0x59e1da810e82bb 0x140c31980d7061a 0x193c28582670c56) (w 0x18bc0ae81530a4e 0xcc05680010166 0xce2fc8613019a 0x1ea056c0a101c1)))) (q (q (q (w 0xe14332407b8162 0x1ada066c5010163 0x1fc01940e18946 0xff20a9c6130067) (w 0x2d20aec2e305ca 0x54c2fc40b58682 0x5760ae869e82a7 0x122c0bbc2d10f45)) (q (w 0x3c421481450efe 0x8341dc8501012e 0xd720a2c387019a 0x124c10a417f868a) (w 0x66e05981f08333 0x10ba0d0c3870f9d 0xc0c1b140e381c6 0x69625e86670bb6))) (q (q (w 0x135a0d7c229095d 0x1c6c100848d0efa 0x8a43c483bd06b6 0x5da0d7c1af04ba) (w 0x10fa0bbc3b90d1a 0x5ae22d816b05b2 0x1220f0c06b0139 0x5e40714049870e)) (q (w 0x38e18687c70092 0x68a0bcc225095d 0xee40a280f1097a 0x3c61c28665041a) (w 0x2340a2c2b70851 0x51418041a389b2 0x122c0bb835d0efe 0x1e8a0a2c3b90346))))) (q (q (q (q (w 0x194c26c82f10916 0xee40d1c1f50136 0x7e61f484f883db 0x3820fec25d0f11) (w 0x9fc05b86610b8e 0x87c061828081c3 0x70434d42098132 0xe7c35741b98372)) (q (w 0x1f620e0c40f0816 0x71c3e6423f8682 0x57414f8078848b 0x4142ed84d904b2) (w 0xf0c0394079897a 0x115c18686cb04ce 0x1e41da83bd05d2 0x18cc15c81c50c36))) (q (q (w 0x54c15283650bf2 0x1a6430940738c5e 0x6941218071026e 0x12f41c387c709b2) (w 0x38c17440798c5e 0x1e415283b5077a 0x92c35882ac80f3 0x75c0e280e3826e)) (q (w 0x18fc30c8621020b 0x1cc3e3804900f2 0x38c0eb861a80e7 0x54c0248613038a) (w 0x5a405681a88093 0x90c15685670da2 0xf3425181df0fae 0x9ac30d4079838a)))) (q (q (q (w 0x1f1c056c1c50bf2 0x57409b807882bb 0x8840564079895e 0x1cc02487c700f2) (w 0x1d443d640498c5e 0x80438c84930e8a 0x1e92039c099070e 0x19f41b184930182)) (q (w 0x264039826109a6 0x1bf411b4073870e 0x8540b486d10da6 0x54c11081df0ab6) (w 0x2b6056863280f3 0x70203cc26700f2 0x19342d4823f0a2e 0x11402185670ade))) (q (q (w 0xf340e2830f00ee 0x4dc2fc86330946 0x1e405681df0442 0x1ca03cc4f702a6) (w 0x99c23c40738456 0x159c30d866b0e4e 0xab40ea81d70c0a 0x4dc12580e3005a)) (q (w 0x184c31983cd038a 0x13dc317807900e6 0x1ce0d980498092 0x1240a981af0c45) (w 0x684311407380e6 0x54a024c04900e6 0x83406681ed01e2 0x1241b28501070a)))))) (q (q (q (q (q (w 0x1ce1ed80e08093 0x1e625d827b09c9 0x133a056c22507a5 0x1e52070c381044a) (w 0x21407340f1844a 0x76c22484c882bb 0x5860b0854a834b 0x175c27184610359)) (q (w 0x62c2a885210cd6 0x12cc24d81d703de 0x110c232418b894a 0x6be252872a835b) (w 0xecc25f82e50bb5 0x4e409285e68367 0x180c09185e8824b 0x3cc0bc4123824a))) (q (q (w 0x4960a98505043a 0x18d209cc5050e61 0x376092813901ba 0xdf40c8809d0ed1) (w 0x89406e409d8686 0x496112873081bb 0x37409cc0010c59 0x374282812481bb)) (q (w 0x123c21f40dd8f96 0x5e61f18716824b 0x706266846d09a1 0x3e075800f01cd) (w 0x19241548525071d 0x3c28b41ed84e6 0x15ac327852b0f36 0x9c102400f8ace)))) (q (q (q (w 0x9e16580e701da 0x80613984b30dd9 0x155a016c24b0059 0x8443b8420584a6) (w 0x8ec39e4211891a 0xb040c781870dea 0x8de145829b0586 0x1d1a108c2110435)) (q (w 0x1ac06d423b8756 0x2840388292847f 0xa9a075c0eb01da 0x16741ee40ed849a) (w 0x95e0e282008493 0x1efa12cc47b0e51 0x109212ec13d038a 0x19c40d6425f85f6))) (q (q (w 0x1f4a130c1c50b82 0x20c28a426b849e 0xdfc1b0407580ea 0x77c12a871a84db) (w 0x162412c858a84eb 0xf2c34d425986aa 0x103c1ce81bd0386 0xcc422f80a908d2)) (q (w 0xfb406d40a98276 0x6f60ef85730a86 0x8740cb803f0e81 0x1a043c741c383be) (w 0x876128812f0382 0x9de3a887ad06c1 0x3d213dc3a90821 0xfc43c840f5804a))))) (q (q (q (q (w 0x5c2e680f484fb 0x7140764017812e 0x9fe1a1826c81db 0xd0c012802104d9) (w 0x9616b87388043 0x512136c32f01e9 0x13c03141458a0a 0x53c0c7800700b6)) (q (w 0x1304131809d030a 0xee426a84dd0d6a 0xbe4171819105e2 0xddc2bb8177060a) (w 0xd0c0a2837507ce 0xd1c049835e800f 0x4bc03f86ee80b7 0xe5431e409d83ae))) (q (q (w 0x108400c41778f2e 0x1b3200cc68d06c2 0x9dc3d2418f8496 0x3dc07d800900de) (w 0xd8a037c35f0842 0x1e9407d80c10842 0x124c1a380090e02 0x1f0c00c406f80de)) (q (w 0xdda00bc06f002e 0xb9c1e04019817e 0x19b40f5406f85c6 0x60a060c4b30c8a) (w 0x69c277418389fa 0x98e0f38434834f 0x64400381e10161 0x1e04383810a02)))) (q (q (q (w 0x20e0ad80830f7d 0x22058c3ad0439 0xaea0adc37705b6 0x4ee09d81f10662) (w 0x3c20b0c1db02c1 0x1e7c10d419181aa 0x7c614480f103c3 0x1d1a142c4b303d5)) (q (w 0x197432541c7838e 0xa4e1398650851f 0xa561c180c50f21 0xa7e1bf834306e5) (w 0x103a156c3310d79 0xdea157c3d5024e 0x1e9a109c4930426 0xf6c06042b185c6))) (q (q (w 0x79c06782188577 0xb0604b876e819f 0xb0e02086c7041d 0xd0c1bf868d0f26) (w 0x16bc32a86d88597 0x6c60d8845c85a7 0x3a2146c0c50519 0x31c3a540e98f92)) (q (w 0x1c042618724818f 0x7dc0db42d583be 0x17f20dbc1df02aa 0x1dca16ec5fb0002) (w 0x5ee3e4817b038a 0x15e02b833300c5 0x18e315851d0c61 0x822172c4fd0fa9)))))))) (q (q (q (q (q (q (q (w 0x5340bc41ab8356 0xa9c34086e88413 0x1d0a173c27304a2 0xfc414a42f38a06) (w 0x2d625380b4852b 0x6203cc4a500f1 0xfa40c140198696 0x1ce25180728307)) (q (w 0x3a2147c3f5051d 0x11404140e981be 0x20e24c8258808b 0x220c0c1810e9d) (w 0x8cc10540c98192 0x26400b4233846a 0x188a00bc22b0712 0x140428382358eee))) (q (q (w 0x9e4032860484b3 0x186c2b882a704ce 0x110c26482010bae 0x18ac24c82590966) (w 0x188c31881c5002e 0xf4431985070a02 0x8ac25786130456 0xaaa00bc6130712)) (q (w 0x1d40df812b04d6 0x14c42b8807b0cb6 0xf9c12f85c480cb 0x1ee3c1861280eb) (w 0x4ae20b84210595 0x5c62b1857102e1 0x8da047c08f0011 0x128438840ef81de)))) (q (q (q (w 0x8061448726837f 0x74c24982c10011 0x3ee07e80fb0b06 0x88c27f80ef0159) (w 0xb84357827a81df 0x3f638583cb078a 0x1d6a111c3cd0cc5 0x3f20edc24703b6)) (q (w 0x15bc0b285a9001e 0x2cc0dd80770d06 0xd8a007c13d094e 0x12ac21c4077859e) (w 0xd0c16182ec82cb 0x91e25986888377 0x1b5212cc2870505 0x9220b8c52102e2))) (q (q (w 0x42c0e080b305ee 0x15a432a853503da 0xaa42b3866b0ebe 0x3fa085c27304a2) (w 0x92429980b303b6 0xe4408583af05c2 0x193c335879b0ebe 0x9cc12882a90ace)) (q (w 0x24400440ff894a 0x1de1db80768217 0x1e920b0c1dd02c1 0x1c3a0eec1df043e) (w 0x87e25380b708fa 0x6fa047c08f098d 0x22c09f8399090a 0x2140ae85290d4a))))) (q (q (q (q (w 0x9e0ab80268117 0x18120abc07f0c25 0x14040d9415d87aa 0x18cc19d8594837f) (w 0xa3a12fc62b0c5a 0xbb2135c45705ae 0x9fa13cc3430216 0x96c13c8023012e)) (q (w 0x17da011c343070e 0x184a13cc227044a 0x5c2fc427b840a 0x133c311827f8cb2) (w 0x9e630d827f04f2 0x9e613c84030cf1 0x5340aa87c90e75 0x954162858d0236))) (q (q (w 0x57c3118507033e 0x8fc38481a90432 0x1d8403881df0442 0x3c4311419f81be) (w 0x1bf412a862281e3 0xa64078806b013e 0x77c13c80df033e 0x188a078c61b0442)) (q (w 0x13f40de40e181c2 0xa6412a419f8442 0x67c140862301b6 0x131c38080050006) (w 0x37c07080f103f6 0x186c11081df04f2 0x175c2a3817a800b 0x1ec40e6805702be)))) (q (q (q (w 0x84136819901b6 0x7412181810006 0x9dc2c18281032a 0x131436781fb098e) (w 0xb9411081d303be 0x188a010c3850eae 0x1600283850eae 0x34439a86bb0d89)) (q (w 0x77c110855b0e96 0x26c010863280af 0x74c17280570012 0xa9406f84c5070a) (w 0x110c058862a8043 0x9e4002802100af 0x1242002c27b0c36 0x151429780eb025e))) (q (q (w 0x19c3a687c9036e 0x1d8404f86ff00d6 0x740c6841b0832 0x1bf43c481fb0d8a) (w 0x1f540ef80dd0b1a 0x88404382dd0a02 0x1cb426340218f96 0x1b440d482990e6e)) (q (w 0x77c15c80870042 0x188a010c7cb0442 0x1ae309815702ea 0x179403a817905d1) (w 0x46c08f81330be2 0x17dc31587e90d32 0x1ae1c0861300d6 0x6fc035824b0c45)))))) (q (q (q (q (q (w 0x8430981530c5a 0x140430d80dd0f96 0x1a010c0050c62 0x14041c287d50f96) (w 0x18c401080490c5a 0x8fa002c61b000a 0x10ec13a84f30226 0xa2c14d8741046e)) (q (w 0x8840cb84ff0386 0x1edc0ad400783be 0x186c06580228043 0x1edc13180208047) (w 0x21e32c863080d7 0x5f204fc1530c59 0x1e3c15585cf0052 0x7140ac85690a7e))) (q (q (w 0x186c11385f88053 0x14441e3804681a3 0x11412e80430a2a 0x5640e2862b0c66) (w 0x188a022c13d0d32 0x10da023c61b044a 0x1a6405382430882 0x55c05c40db8052)) (q (w 0x8843098047027a 0x188a023c0d10c36 0x78439340b9810e 0x33a068c0cb0706) (w 0x2200cc019087a 0x136a010c02108ee 0xac411c844d077e 0x13ac15187350a12)))) (q (q (q (w 0xd2419b82170566 0xddc3c583790926 0x8400a8169087a 0x61426d40cf8032) (w 0xffc39a8393089a 0x13ac15185090562 0x79416b83370566 0x125410d857f091a)) (q (w 0x5406780510432 0x186c01180190042 0x8e023810d000a 0x1a3410d83930f5d) (w 0xddc190806b087a 0x1461a18785041e 0x17e2011c0230bf1 0x17e2011c0230706))) (q (q (w 0x8e30d80230196 0x32c1c187670afd 0x33c08a80d0819f 0x6401080150c0a) (w 0x11c01183830196 0xc8408740198c36 0x8e31583430d1a 0x7c200cc0190bf1)) (q (w 0xd2c03540cb81aa 0x51c03140218042 0x18e042851f0bd6 0x14fc3528157027d) (w 0x12a4031862a80d7 0x86c21e82130786 0x644144861303aa 0x4fa031c37f0f3a))))) (q (q (q (q (w 0xdfc31540cf8aa6 0xa2c108821681a3 0xf2408340dd89fe 0x14bc2d480a3055e) (w 0x33c31985590086 0x564042800b0e06 0x79c0b686130012 0x85c10d870903aa)) (q (w 0xf5425b400b824e 0x99c3198043893a 0x6406880dd0016 0x18c302861b008e) (w 0x18e30d80470032 0x37400582670085 0x32c06e86330c0a 0x18c06580510c56))) (q (q (w 0x11c00c80050c36 0x434028862a8017 0x14602886068087 0x184a010c0230041) (w 0x841b280b9057e 0x86021805104fa 0x111438181d90089 0x1e5c011c0a70d4a)) (q (w 0x2e40ac80850052 0x188c15f813d0c26 0x1430d8021069a 0x2c023801906ca) (w 0xa406d80228043 0x184c05c8159010a 0x8e31182bf027a 0xdfc005801906ca)))) (q (q (q (w 0x841bf862b0042 0x1e5c01686328017 0x18ac302808706fe 0x6400686130c46) (w 0x11c30d800b01aa 0x341a68022801b 0x952006c01906ca 0x860ef86fd04b2)) (q (w 0x18ac04581270c09 0x35405085b50a06 0xa610286308047 0x8430980190046) (w 0x11c00587b7001a 0xcc014400b8c36 0x7a400580df0c5a 0xf40a5871e801b))) (q (q (w 0x17ac06382010012 0x1bc1e082fb0612 0x124c1a383450332 0x168c1b08363055a) (w 0x73c2db8267058e 0x56412983ab08fe 0x2b431984b30886 0x11fa00cc1a10c62)) (q (w 0x24405e800908aa 0xf342518019012e 0x68405686310c66 0x662fc862b0ce6) (w 0x1764323803100d9 0x8e1e684a30db6 0x110c1d2802b0105 0x6419d80010c62))))))) (q (q (q (q (q (q (w 0x660ac862d03d2 0xa600080490c55 0x18b400c8623010e 0x14023800b001a) (w 0x110c11d400d8c36 0x99c1d585a68033 0xf3425184b30ab6 0x131c04986330012)) (q (w 0x1240ef80210c62 0x18c43bb850e805b 0xb6024802d0c46 0x31c04780210f31) (w 0x17c090403183be 0x1d2c01b803b0f02 0x1c1c004801d031a 0x131c12a80930d8a))) (q (q (w 0x46c0ef802104b2 0x4c409b85f6803b 0x124018802d003a 0x97c302401d8c5a) (w 0xb5405080c30c46 0xa40478631012a 0x7431681df018e 0xb6000862a8053)) (q (w 0xa41c587d50a12 0x20a014c01d0c5a 0x431883a50886 0x101a018c62b0676) (w 0x554018403d8932 0x131c12a80710e0e 0x18b4014802104b2 0x7630981df003a)))) (q (q (q (w 0x7ec0aa80710105 0x6b2010c1df0e0e 0xf1427a844f0372 0xdb432384630786) (w 0x284218823108ea 0x1fb41328155030e 0xb24367870105aa 0x16e4334835100e2)) (q (w 0x174c32686910b62 0x90c0e085cb0ba2 0xcec0ef84430042 0x77c3b183a50932) (w 0x77c07780068043 0x860108630800f 0xa622183ab0439 0x13d2018c6230bf2))) (q (q (w 0x85403787e30876 0xe1c3f6826501ea 0x77404c81410356 0x77c3b1862b0062) (w 0x18c415c80070042 0x184c00e862d0572 0x186c023800b001a 0x195431d4007800a)) (q (w 0x2e22184970b5e 0x1600380050c5d 0x6b2003c09f0c61 0x94359400d838a) (w 0xdfc1ae401d8762 0x1ae40ad40218686 0x11605980ba8087 0x3f42a7826f001d))))) (q (q (q (q (w 0x9a40ed400f827a 0xd440098022808f 0x19343358691016a 0xe9424c85cb0ba2) (w 0x4e1e6803d0676 0x19e43ff84cf0c5d 0x8340d1822e8047 0x80c28083b9019a)) (q (w 0x98201ec385000a 0x13cc278844f0962 0x82c0b0820680a3 0x18cc139862280bf) (w 0x115c38a4063800a 0x4024860680db 0xfb430486590c62 0x934028406f87ca))) (q (q (w 0x184c03781890c62 0x13f431182710f06 0x18bc13380050712 0x1462fc802300c6) (w 0xba41dd808d0845 0xde41ba82d70916 0x14040c7807a80c7 0x1dd2037c0050712)) (q (w 0xa72041c4570632 0x7a400b40878192 0x3da00bc5f90c5e 0x175c08d85630112) (w 0x12cc22185c10dee 0x9340c580710936 0x11440b180108113 0x1a943af82930dbe)))) (q (q (q (w 0x22430940118c9e 0x18c40028389002e 0x17e4028862f00de 0x178c0348010802f) (w 0x1542b385690bae 0x12940e280ed02e2 0x62c24d81d70966 0x5c1158613049a)) (q (w 0x18bc0378631000a 0x184a008c5f900a2 0x18cc27e87830cb2 0x14403786310022) (w 0x188c2fc862f0712 0x24402140118046 0x5e1a187930d1a 0x8e04380bf0539))) (q (q (w 0x8f40048035022d 0x31400a828d0fb6 0x175c3d840358286 0x184c0eb81ef0a42) (w 0x3dc1218071006a 0x50c14a80c5057a 0x8b41c180050c0a 0x75c09f4035892e)) (q (w 0x129432185e30a42 0x34c01c81248087 0x184c3ed800905b6 0x8c03883c30086) (w 0x314146801501ee 0x99c0d886050286 0x1426f822d0706 0x6624b80188073)))))) (q (q (q (q (w 0x1c14315804b0215 0x40408b40198032 0x12c0e4805d0012 0x641d287470e0a) (w 0x540da84970886 0x314146814301ee 0xe0c01c80350c0a 0x1ed200ac011045a)) (q (w 0x5416b8605018a 0xeac00840158706 0x1400a83d50182 0xf4c31940158022) (w 0x8b41c180150033 0x18c200ac2f30c62 0xd633a86230f9e 0x18c43e780010d51))) (q (q (w 0xa1201ac623006a 0x69a009c3a50026 0xe60a182910e7e 0x46c094872f0bd5) (w 0x18141e780b7085a 0x70425882430072 0x1fba01cc4a703d6 0x7c0154043894e)) (q (w 0x18141ac81b5096a 0x1a442dc86690086 0x172c2e885d30c9a 0x4c31984ff0072) (w 0x12641d2833b0886 0x4400286730d52 0xae01a8623045a 0x4400280130031)))) (q (q (q (w 0x75c0ac82468027 0x184c0f980fa8033 0x4400281430032 0x4c31583d30c66) (w 0x4e11680150c5a 0x4c30283ab0575 0x1431683d30c66 0xac11680150022)) (q (w 0xa7a009c623006a 0x7f200ac2d707ee 0x17e200cc5030452 0x94428740138026) (w 0xae0098011026e 0xd617a83ef02c9 0x1c1201cc02b0c61 0xf0c004840d009a))) (q (w 0x124c0f1837504b6 0x82c05080f90b06 0x159c2b7864f0b52 0x18cc25282730556) (w 0x184c03d822b09ee 0x71401c800501c6 0x441d38013026e 0x438c56))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,54),(3,117659825012860),(5,229256563490852),(6,202318529019969),(7,7139717694814870486187605489975321),(8,786456),(9,524312),(10,118211795869855),(11,990910679707459737),(12,139102986444981),(13,66800826099900788803485832),(14,68010231787099202006958228),(15,9445602261634589638672),(16,120960709206212),(17,999917878961709188),(18,1013428677844287695),(19,7140250064340488503568602849550356),(20,68725986828313),(21,1024024),(22,16980279383),(23,17249050720),(24,105563317837921),(25,9334863232798682423321),(26,9408965497909734465721),(28,2064408),(30,1139534415078621336),(32,122060220833927),(33,65289927313988914115919896),(34,10330568530182749233172),(35,37783285587324972227100694),(36,16980287575),(43,116556621684761),(45,990910679572979859),(47,93696104730988572913614852),(49,633901772974240078191490949270),(50,8782592869688267454514465069072409),(53,1337668048932716569),(54,1153061707440578750),(57,69824827285535),(58,77379554463065167250063519),(59,8302007727800557142149),(60,1720444882952609847),(61,140751985123380),(62,15237582613718174720022),(65,9445881505704088035494),(78,35061247124809994245414937),(79,139102583685272),(82,140204712763580),(84,7464798281714388420300196932689937),(87,8117540287063797440645),(88,563009332753997849),(105,972895731106177159),(107,140204712886465),(113,436884901540020272),(116,1261087062178840596),(121,9335065930523156611253),(122,990910679572848773),(127,172884213530575338993671157299990220709908),(129,119859586490514),(130,53330676473909),(136,9371963917873096016038),(145,864777999537676313),(149,1157548813722493089),(154,14027366532),(156,16980295765),(157,436900842579345425),(159,169328347856916),(162,9335065929974743048377),(174,86869942214751),(179,139103053717710),(181,124258706907271),(187,1148536664584323168),(189,1333171053019660326),(191,990912329042010308),(192,138551351550127),(193,140202833764559),(201,140204712665277),(205,10330613578273650843665),(210,63140865403076392176900687118874337326),(215,11437553313092724842521),(217,140754468741339),(221,999917878962200708),(223,16980386011),(227,38388006981259840262373393),(229,3320765255823988736037),(232,12886352016),(233,118761551470739),(246,314474552304843223513463783446),(252,140204712927439),(258,1024053),(260,77379554463065167384551569),(270,563009333223759897),(271,4538335941879778435103),(273,38388006895679900658098201),(281,11437512783995016241174),(282,16913006653),(290,162730137034769),(292,29017724957496355706208286),(299,572025876515356727),(301,972895731106103431),(309,1153061706836664527),(315,972894631594598548),(322,208915733127260),(329,14093884496544365289527),(331,9445881505701738938527),(335,122060220833990),(349,4686035995259021221919),(351,99512312578073),(357,122060556394709),(358,3320792278522472734757),(361,1878069771338547260),(367,93696104744499372198453273),(371,38388006981251042357207088),(374,972894631594459268),(375,14093884496544902135855),(376,15906414724),(400,972895731106570390),(415,37783433390988083753369625),(439,11363577188362450542617),(440,139103322177720),(455,1396180210076278806),(458,140202833805496),(489,140202229637304),(495,140202833862860),(508,139102718009528),(549,1153061709319749852),(572,1720444882952634419),(577,1603345246266482724),(604,202317387923521),(611,828761849185075332),(627,38387453479834795660148768),(637,4686036008453496504368),(647,563003284097826848),(661,3449113),(663,3514649),(664,3547417),(666,3416349),(672,3449129),(696,3547457),(705,828761849185075337),(719,14093884494344469831742),(724,3514721),(727,3416421),(732,3481969),(736,208915598884924),(749,1153060609606779084),(788,141295566454848),(802,14093884498192558907423),(806,3383639),(807,3383607),(810,3416445),(814,1153061708313116883),(815,990910679573217484),(817,38388006882169101775986713),(821,3383679),(823,10330559522981481201672),(831,9663881225),(833,19647332212727234408218646),(837,2548021),(838,990910679573217413),(839,490941842641600558),(843,14093884496543291547703),(850,3416373),(853,3514709),(858,77379554463061318557016224),(878,11806488200064608370720),(898,9664471121),(904,287229897544375165541547163668),(905,10367592637564782788628),(908,846776247694598292),(910,1139528917520588948),(913,1441220604597764121),(938,1148536666665402575),(939,123709555220661),(943,14093884498192558989367),(946,77380587521266241387331744),(950,1441220604597878809),(956,93701196901639459355156502),(957,1013428677844312271),(966,12986944727638752878617),(967,175926223011872),(969,120960709206164),(988,123709488111797),(989,12618577314011262107670),(990,162730942341125),(993,950360688592978068),(1008,123709689569425),(1018,1139534415615705294),(1019,139103322218702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561413,get4 s1561413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3142b3815d00f9 0x18cc07c878f0142 0x1c6427b85830486 0x75c309807b0456) (w 0x4409b804303aa 0x10e01c80050026 0x159c0e281370555 0x2841e1827300fa)) (q (w 0x1d54190829f0c66 0x1c741da82e905ae 0x440218343002e 0x5e01c80050026) (w 0x11a4218832d0395 0x1e4347846d08f6 0x16bc2dc859f0d2e 0x15b422984510cd6))) (q (q (w 0xaac27385670ad2 0x10e13984a5038a 0x4c0028011026e 0x1360eb80e28097) (w 0xf0c01180950c26 0x4400b80050096 0x1ea00bc013038a 0x5c31984f7009a)) (q (w 0x4401c8005038a 0xf3431640178026 0x1ec27b86330086 0x5c0028137020a) (w 0x4600980110072 0x441c3802d0c61 0x441c1862d0056 0xd417440118bf2)))) (q (q (q (w 0x3a009c0a504d6 0xbbc0d2400f8b5a 0x19ac32a838f0416 0xa9c2b385690c9e) (w 0xa1200bc2730966 0x12cc14985dd0caa 0x180c15d86248047 0x18c406f80308057)) (q (w 0xafa018c62f005b 0x18bc016c02d0092 0xd600884af0452 0xe62218497067d) (w 0x12cc15f8043879a 0x641e986310c66 0x662558011005a 0xb61768493098d))) (q (q (w 0x6601a80190c5d 0x441b282bf0c5d 0x178c2b8876c806b 0x13611486228097) (w 0x1c8a028c4ab0845 0x1d7c2f18571038a 0x13402883c300ab 0x8a401e8631000a)) (q (w 0x18cc00c801101be 0x9cc025404d8c26 0xccc0af817a8097 0x123c174816b0222) (w 0xc168835d02fe 0x922028c01101be 0x3fc08483a1008a 0xbac19a814f021a))))) (q (q (q (q (w 0x14d42a0852b00a2 0x12ac2b4856b084a 0x9cc09782510552 0xf0c2598293062e) (w 0x18c4319804b0ebe 0x100c00880df007a 0xd8c0388623000a 0x8a4001804d026a)) (q (w 0x12022c6130032 0x90c319863104ae 0x3d424981ff0c46 0x11400480af0136) (w 0x37c114803d00b6 0x11630980190022 0x6417181830cbd 0xd1403b82e88097))) (q (q (w 0x1c8a026c0af0136 0x2a028c5bf0ae2 0x15a41d082d3059a 0xc441288723043a) (w 0xd34221800d0972 0x7141ef805105d6 0x53c0ce82968017 0xcd417f82fd03a2)) (q (w 0xba40fb81f508b2 0xd740bf83630cba 0x37c2118425026a 0x12c27e82290022) (w 0x2c318400d8032 0xf400680190022 0x188c00c801101be 0x114025804d0452)))) (q (q (q (w 0x1f0a005c6130032 0x36057809b01ea 0x5a01ec2570c49 0xf5c1ec84a5038a) (w 0xf431180b30cc6 0x1141288622808b 0x180a025c343008b 0x149c335807d0c8a)) (q (w 0x18433f812301ca 0xf0c05080370076 0x6ec069825b0256 0xb4038804b008a) (w 0x18c431984af0a0e 0x140088371072a 0xd741688305026a 0x141c00680090096))) (q (q (w 0xe5425786310c66 0x16c00c800b06e2 0x2e3098011000a 0x72006c3b90469) (w 0x8c31140198686 0x8e1cc844f003b 0x16409181ed0c45 0x2cc011832700a6)) (q (w 0xba402082d9007a 0x10741db83b10732 0x18c427e8633082a 0x3400280110772) (w 0x7141eb80168047 0x2cc25286230cc6 0xf41858011000a 0x2404d82e90032)))))) (q (q (q (q (q (w 0x140e9800d0046 0x13f431983b70762 0x18ca006c3b90c62 0x142278457003a) (w 0x1640a740178c62 0x66213832700a6 0x17a424b8443038d 0x71424b84fa803b)) (q (w 0x761948333003a 0xfac011c0550055 0x18cc00e80190786 0x18c400880df000a) (w 0xa8200ec2d9002e 0xc7c0b5803f0232 0x40c244841f0106 0x1b427680190482))) (q (q (w 0x80c16c801d07be 0x5c00880df000a 0x125c26540198732 0x188c15485690caa) (w 0x20c21f86b50236 0x7fc121818102de 0x99c244848d0962 0x1b4276836104ee)) (q (w 0x18c400282030306 0x74c004809b002e 0x71424b82e68013 0x1400486330c46) (w 0x8c31940098c62 0x241e183e907d6 0xe6400880050032 0xee431883b70762)))) (q (q (q (w 0xba43bd800d03a6 0x263ab83b70762 0x10a006c2bf0c71 0x5e31780110966) (w 0xf4c31983f90c62 0x2431740198452 0x240088019057e 0x7601880108033)) (q (w 0x189c072807d0a4d 0x1c409182bf0cfe 0xc01b82ed0036 0xc941fb815101b2) (w 0x28431983c30636 0xb5c1908755053e 0xef400682e90686 0x74c00e8049076a))) (q (q (w 0x4400c800901be 0x184c00580050406 0x2601a86128007 0x11c1278065001d) (w 0x4f400086310a1e 0x2cc25386230c56 0x14004800d0c5e 0x2600186130022)) (q (w 0x18ac00080570c61 0x2e00880030c46 0x1812007c0570021 0xf0c1f3847905be) (w 0x120a00cc273094a 0x19bc1058173088e 0x18c050868300be 0x150429587bd0032))))) (q (q (q (q (w 0x15ac327866b0b5e 0x4bc36e85670ad2 0x1431984a504e6 0x14040e2849d0022) (w 0x1fd42254019837e 0x6fc00c81f907ca 0x18ac00786310a02 0xc00586230c5a)) (q (w 0x141c01a40038012 0x32004c229095e 0x141c0048631002e 0xfe41e984af0c66) (w 0x184c00880030452 0xc1c0862e8007 0x4422180b08013 0x4e4318400b8c46))) (q (q (w 0x2631580090016 0xc00483850c5d 0xc1c2862a8013 0x47400f400b8c5e) (w 0x2041d68711025a 0x14059800b0676 0x3cc31884970022 0x184c00482290a0e)) (q (w 0x1ee431680030c5e 0x2630980090c5e 0x184c00482bf0021 0x7c1d5878c8017) (w 0x2cc25382330152 0x16e4293864f0886 0x3629885ad0a5a 0x170423e87bb0ef1)))) (q (q (q (w 0x1954327864d001a 0x2cc25385290a4e 0xe41d5821e801b 0x340cd801f079e) (w 0x12a425680290c46 0x2400186130c66 0x7a006c0050022 0x12a425686230276)) (q (w 0x4400480030c26 0x341e6822300e6 0x1400880b30012 0x3e1bf862c801b) (w 0x18aa006c00d0015 0x4005400f801e 0xe2a000c00d0c62 0xd9420180df0092))) (q (q (w 0xc000800f0012 0x600686310022 0x37c00081e9013d 0xe9c01340038022) (w 0x14bc35585a90262 0x2140eb813f0ab2 0x7a4019800f0013 0x14000801101be)) (q (w 0x131400383810c5e 0x4406f800103d2 0x2e125809c800f 0x14101822f095d) (w 0x40f4801101be 0x4c4008400d800e 0x3c382840e801f 0xad403382cb0786))))))) (q (q (q (q (w 0x37c069804f026a 0xfe415b82d1060a 0x90c0f785590b52 0x1a3401082f109ba) (w 0x4424f85030686 0x1e4c038800503ae 0x4003801502ce 0x9ac0b380d6801f)) (q (w 0x6bc345813e802b 0x54319860500fe 0x1400081d7001e 0x18b400385030022) (w 0x37c00081e90066 0x9cc005400f8022 0x34005c4f70c66 0x44000849f001e))) (q (q (w 0x18ac0078623000a 0x1f843fb8428801f 0x91200ac14d0412 0x56400a85ed00d6) (w 0x18dc0df8501001a 0xcc00281d70c6a 0x4406f800103d2 0x18ba00ac00f000e)) (q (w 0x5e00383f9028a 0x5c006800b0c51 0x1424f800f002a 0x2e26280010022) (w 0x1400880010012 0x18b40c980128013 0x5dc27b84bd001a 0x40f48033098a)))) (q (q (q (w 0x24003801101be 0xe6438980e8801f 0xce41bc85db0142 0xb5c1f182090916) (w 0x128404282e9004a 0x52403a40138366 0x90c08d8764802b 0x1a94297836f01ce)) (q (w 0x2ac0d7855f0ac2 0x4c00a80850c0a 0x428180030c5e 0x2c0038011000a) (w 0xe00786330012 0x24001802f0019 0x18c410280008007 0x6))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  intro h20 h28 h36 h44 h50 h56 h64 h78 h115 h116 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3949 u36 36) u78 78) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s1561413 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1340 u122 122),Z2434,Z3939⟩,⟨(R u14 Z472 14),Z1580,(R u57 Z2926 57),(R u14 Z472 14)⟩,⟨Z656,(R u101 Z1936 101),(R u124 Z3302 124),Z656⟩,⟨(R u85 Z1060 85),(R u124 Z2255 124),Z3668,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u124 Z1424 124),Z2477,Z4064⟩,⟨Z512,Z1600,(R u57 Z2956 57),Z512⟩,⟨(R u14 Z781 14),(R u101 Z1995 101),Z3339,(R u14 Z781 14)⟩,⟨(R u21 Z1140 21),(R u14 Z2339 14),Z3758,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1488 85),Z2753,(R u65 Z129 65)⟩,⟨Z543,Z1655,(R u121 Z3138 121),Z543⟩,⟨Z808,(R u57 Z2080 57),Z3510,Z808⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z2379 u78 78),Z3840,(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨Z401,Z1544,(R u56 Z2863 56),Z401⟩,⟨Z566,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3232 u64 64),Z566⟩,⟨(R u20 Z941 20),(R Z2167 u122 122),Z3578,(R u20 Z941 20)⟩,⟨(R u121 Z1268 121),Z2412,Z3885,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1363 u28 28),(R Z2457 u44 44),Z3971⟩,⟨(R u14 Z477 14),Z1585,(R u121 Z2939 121),(R u14 Z477 14)⟩,⟨(R u14 Z694 14),(R u101 Z1940 101),(R Z3314 u120 120),(R u14 Z694 14)⟩,⟨Z1076,(R u124 Z2268 124),Z3710,Z1076⟩⟩,⟨⟨(R u1 Z91 1),(R u124 Z1433 124),Z2487,Z4077⟩,⟨Z517,(R (R Z1629 u28 28) u64 64),(R u124 (R u116 Z3095 116) 124),Z517⟩,⟨Z786,Z2011,Z3433,Z786⟩,⟨(R u85 Z1166 85),Z2343,Z3762,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1511,(R u56 Z2767 56),(R Z163 u36 36)⟩,⟨Z547,(R u50 Z1729 50),(R Z3180 u64 64),Z547⟩,⟨Z813,(R u121 Z2102 121),Z3519,Z813⟩,⟨Z1216,Z2386,Z3868,Z1216⟩⟩,⟨⟨(R u1 Z408 1),Z1554,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u1 Z408 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3236 u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨(R u115 Z980 115),(R Z2192 u44 44),Z3615,(R u115 Z980 115)⟩,⟨Z1288,Z2416,Z3903,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1378,(R (R Z2461 u44 44) u64 64),Z4035⟩,⟨Z489,Z1589,(R u121 Z2943 121),Z489⟩,⟨Z748,(R u37 Z1961 37),Z3321,Z748⟩,⟨(R u85 Z1105 85),(R u37 Z2291 37),Z3716,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1447,(R (R u50 Z2563 50) u52 52),(R (R Z4112 u36 36) u100 100)⟩,⟨Z521,Z1634,Z3105,Z521⟩,⟨(R u14 Z790 14),(R u56 Z2031 56),Z3439,(R u14 Z790 14)⟩,⟨(R u85 Z1170 85),Z2356,Z3778,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1516 14),(R u56 Z2814 56),(R (R Z298 u69 69) u78 78)⟩,⟨Z555,(R (R (R Z1761 u97 97) u100 100) u114 114),(R Z3184 u64 64),Z555⟩,⟨(R Z826 u78 78),(R Z2138 u44 44),Z3563,(R Z826 u78 78)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2390,Z3876,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨Z459,Z1559,(R u57 Z2918 57),Z459⟩,⟨Z603,(R u37 Z1908 37),(R Z3260 u123 123),Z603⟩,⟨(R u20 Z990 20),Z2203,Z3619,(R u20 Z990 20)⟩,⟨(R Z1312 u28 28),Z2421,Z3919,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1391 u123 123),Z2472,Z4049⟩,⟨Z501,Z1596,(R u57 Z2952 57),Z501⟩,⟨Z772,(R u101 Z1985 101),Z3328,Z772⟩,⟨(R u85 Z1109 85),Z2329,Z3722,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),(R u116 (R u115 Z2626 115) 116),Z4124⟩,⟨Z532,Z1647,(R u57 Z3117 57),Z532⟩,⟨Z794,Z2064,Z3500,Z794⟩,⟨(R u56 (R u20 Z1189 20) 56),Z2367,Z3829,(R u56 (R u20 Z1189 20) 56)⟩⟩,⟨⟨Z344,Z1533,(R u115 Z2850 115),Z344⟩,⟨Z559,(R u115 Z1810 115),(R Z3207 u122 122),Z559⟩,⟨(R u50 (R u20 Z898 20) 50),(R Z2143 u44 44),Z3569,(R u50 (R u20 Z898 20) 50)⟩,⟨(R u57 Z1245 57),Z2399,Z3880,(R u57 Z1245 57)⟩⟩,⟨⟨(R u14 Z466 14),Z1563,(R u57 Z2922 57),(R u14 Z466 14)⟩,⟨Z615,(R u101 Z1932 101),Z3293,Z615⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2221 u123 123),Z3651,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R Z1336 u122 122),Z2427,(R (R Z3928 u36 36) u100 100),(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,Z2435,Z3966⟩,⟨Z474,Z1582,(R u57 Z2927 57),Z474⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1937 101),(R u124 Z3303 124),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1062 85),(R u124 Z2259 124),Z3670,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1426,Z2482,(R (R Z4067 u36 36) u100 100)⟩,⟨Z513,Z1603,(R u57 Z3011 57),Z513⟩,⟨Z782,(R u101 Z1998 101),Z3351,Z782⟩,⟨(R u85 Z1156 85),Z2340,Z3759,(R u85 Z1156 85)⟩⟩,⟨⟨(R u20 Z149 20),Z1500,(R u56 (R u50 Z2764 50) 56),(R u20 Z149 20)⟩,⟨Z544,Z1657,(R u121 Z3144 121),Z544⟩,⟨Z809,(R u121 Z2093 121),Z3512,Z809⟩,⟨(R u56 Z1198 56),Z2382,Z3854,(R u56 Z1198 56)⟩⟩,⟨⟨Z402,(R Z1547 u78 78),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z402⟩,⟨Z567,(R u101 Z1889 101),(R Z3233 u64 64),Z567⟩,⟨(R u20 Z944 20),(R Z2169 u122 122),Z3579,(R u20 Z944 20)⟩,⟨(R u121 Z1271 121),Z2413,Z3886,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1364 u28 28),(R (R Z2458 u44 44) u64 64),Z3972⟩,⟨(R u14 Z478 14),Z1586,(R u121 Z2940 121),(R u14 Z478 14)⟩,⟨(R u14 Z697 14),Z1958,Z3317,(R u14 Z697 14)⟩,⟨(R u21 Z1081 21),(R Z2271 u100 100),Z3712,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u124 Z1436 124),(R u50 Z2551 50),(R (R Z4103 u36 36) u100 100)⟩,⟨Z518,(R (R Z1631 u28 28) u64 64),(R u124 (R u116 Z3096 116) 124),Z518⟩,⟨Z787,(R u56 Z2019 56),Z3434,Z787⟩,⟨(R u85 Z1167 85),(R u14 Z2345 14),Z3763,(R u85 Z1167 85)⟩⟩,⟨⟨Z172,(R u14 Z1512 14),(R u56 Z2768 56),Z172⟩,⟨Z548,(R u50 Z1732 50),(R Z3181 u64 64),Z548⟩,⟨Z820,(R u121 Z2106 121),Z3521,Z820⟩,⟨Z1222,Z2387,Z3873,Z1222⟩⟩,⟨⟨(R u65 Z434 65),Z1556,(R u57 Z2914 57),(R u65 Z434 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z1905,Z3247,(R (R Z590 u28 28) u44 44)⟩,⟨(R u115 Z981 115),(R Z2193 u44 44),Z3616,(R u115 Z981 115)⟩,⟨(R Z1309 u28 28),Z2417,(R (R Z3906 u36 36) u100 100),(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1381,Z2462,(R (R Z4038 u36 36) u100 100)⟩,⟨Z495,Z1591,(R u121 Z2944 121),Z495⟩,⟨Z757,(R u37 Z1969 37),Z3322,Z757⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3718,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1449 21),(R (R u50 Z2565 50) u52 52),(R (R Z4113 u36 36) u100 100)⟩,⟨Z522,Z1642,(R u57 Z3106 57),Z522⟩,⟨(R u14 Z791 14),Z2046,Z3449,(R u14 Z791 14)⟩,⟨Z1180,Z2358,Z3780,Z1180⟩⟩,⟨⟨Z333,(R u14 Z1519 14),(R u56 Z2815 56),Z333⟩,⟨Z556,Z1765,Z3200,Z556⟩,⟨(R Z827 u78 78),(R Z2139 u44 44),Z3564,(R Z827 u78 78)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2391,Z3877,(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u14 Z460 14),Z1560,(R u57 Z2919 57),(R u14 Z460 14)⟩,⟨Z604,(R u37 Z1910 37),(R Z3262 u123 123),Z604⟩,⟨(R u20 Z992 20),(R Z2217 u123 123),Z3620,(R u20 Z992 20)⟩,⟨(R Z1314 u28 28),Z2424,Z3923,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1392 u123 123),Z2474,(R (R Z4053 u36 36) u100 100)⟩,⟨Z505,Z1597,(R u57 Z2953 57),Z505⟩,⟨Z777,(R u101 Z1986 101),Z3331,Z777⟩,⟨(R u85 Z1111 85),Z2330,Z3724,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1478 85),(R u116 (R u115 Z2627 115) 116),Z4132⟩,⟨Z533,Z1648,(R u57 Z3118 57),Z533⟩,⟨Z795,(R u57 Z2067 57),Z3505,Z795⟩,⟨(R u56 Z1191 56),Z2369,Z3830,(R u56 Z1191 56)⟩⟩,⟨⟨(R Z352 u69 69),Z1537,(R u115 Z2851 115),(R Z352 u69 69)⟩,⟨Z560,(R u115 Z1811 115),(R Z3209 u122 122),Z560⟩,⟨(R u50 (R u20 Z899 20) 50),Z2156,Z3570,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u57 Z1248 57),Z2401,Z3881,(R u57 Z1248 57)⟩⟩,⟨⟨Z469,Z1566,(R u57 Z2923 57),Z469⟩,⟨Z616,(R u101 Z1933 101),Z3294,Z616⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2222 u123 123),Z3661,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R Z1337 u122 122),Z2428,Z3929,(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1358,Z2439,(R (R Z3969 u36 36) u100 100)⟩,⟨Z475,Z1583,(R u57 Z2928 57),Z475⟩,⟨(R u14 Z678 14),(R u101 Z1938 101),Z3306,(R u14 Z678 14)⟩,⟨(R u85 Z1066 85),(R u124 Z2261 124),Z3707,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1427 124),Z2484,Z4069⟩,⟨Z515,Z1606,(R u57 Z3012 57),Z515⟩,⟨Z783,(R u101 Z1999 101),Z3424,Z783⟩,⟨(R u85 Z1157 85),Z2341,Z3760,(R u85 Z1157 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1501,(R u56 (R u50 Z2765 50) 56),(R u20 Z155 20)⟩,⟨Z545,Z1658,Z3158,Z545⟩,⟨Z810,(R u121 Z2096 121),Z3514,Z810⟩,⟨(R u56 (R u20 Z1200 20) 56),Z2383,Z3861,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨Z404,(R Z1550 u78 78),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z404⟩,⟨(R Z586 u28 28),(R u101 Z1891 101),(R Z3234 u64 64),(R Z586 u28 28)⟩,⟨Z953,Z2170,Z3613,Z953⟩,⟨(R u121 Z1274 121),Z2414,Z3895,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1365 u28 28),(R Z2459 u64 64),Z3980⟩,⟨Z479,Z1587,(R u121 Z2941 121),Z479⟩,⟨Z724,(R u37 Z1959 37),Z3318,Z724⟩,⟨(R u85 Z1103 85),Z2276,Z3713,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u124 Z1439 124),(R u50 Z2560 50),(R (R Z4104 u36 36) u100 100)⟩,⟨Z519,(R (R Z1632 u28 28) u64 64),(R u124 (R u116 Z3098 116) 124),Z519⟩,⟨(R u14 Z788 14),(R u56 Z2025 56),Z3436,(R u14 Z788 14)⟩,⟨(R u85 Z1168 85),(R u14 Z2348 14),Z3764,(R u85 Z1168 85)⟩⟩,⟨⟨Z178,Z1513,(R (R (R Z2802 u114 114) u117 117) u120 120),Z178⟩,⟨Z550,(R (R Z1734 u33 33) u36 36),(R Z3182 u64 64),Z550⟩,⟨Z823,Z2117,Z3524,Z823⟩,⟨(R (R Z1230 u84 84) u120 120),Z2388,Z3874,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z1557,(R u57 Z2915 57),(R u65 Z437 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1906 37),(R Z3258 u123 123),(R (R Z591 u28 28) u44 44)⟩,⟨(R u115 Z982 115),(R Z2194 u44 44),Z3617,(R u115 Z982 115)⟩,⟨(R Z1310 u28 28),Z2418,Z3907,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1389 u123 123),Z2464,Z4039⟩,⟨Z499,Z1592,(R (R (R u121 Z2945 121) u122 122) u123 123),Z499⟩,⟨Z760,(R u37 Z1970 37),Z3325,Z760⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z3719,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1452 21),(R (R u50 Z2567 50) u52 52),Z4114⟩,⟨Z528,Z1643,(R u57 Z3111 57),Z528⟩,⟨(R u14 Z792 14),Z2052,Z3452,(R u14 Z792 14)⟩,⟨Z1182,Z2361,Z3825,Z1182⟩⟩,⟨⟨Z334,Z1527,(R (R Z2832 u51 51) u53 53),Z334⟩,⟨Z557,(R (R (R Z1788 u33 33) u36 36) u51 51),(R Z3205 u122 122),Z557⟩,⟨Z883,(R Z2140 u44 44),Z3566,Z883⟩,⟨Z1235,Z2392,Z3878,Z1235⟩⟩,⟨⟨Z463,Z1561,(R u57 Z2920 57),Z463⟩,⟨Z612,(R u37 Z1913 37),(R Z3263 u123 123),Z612⟩,⟨(R (R u20 Z1010 20) u28 28),(R Z2219 u123 123),Z3632,(R (R u20 Z1010 20) u28 28)⟩,⟨Z1326,Z2425,Z3924,Z1326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1421,Z2475,Z4054⟩,⟨(R Z506 u78 78),Z1598,(R u57 (R u50 Z2954 50) 57),(R Z506 u78 78)⟩,⟨(R u14 Z778 14),(R u101 Z1987 101),Z3333,(R u14 Z778 14)⟩,⟨Z1128,Z2332,Z3752,Z1128⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),(R u116 (R u115 Z2630 115) 116),Z4139⟩,⟨Z541,Z1653,(R u121 Z3132 121),Z541⟩,⟨Z796,(R u57 Z2070 57),Z3508,Z796⟩,⟨(R u56 Z1192 56),Z2372,Z3831,(R u56 Z1192 56)⟩⟩,⟨⟨Z385,Z1539,(R (R Z2856 u117 117) u120 120),Z385⟩,⟨Z564,(R (R Z1813 u97 97) u100 100),(R Z3210 u122 122),Z564⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R Z2164 u122 122),Z3572,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u57 Z1251 57),Z2404,Z3882,(R u57 Z1251 57)⟩⟩,⟨⟨(R u14 Z470 14),Z1571,(R u57 Z2924 57),(R u14 Z470 14)⟩,⟨Z617,(R u101 Z1934 101),(R u124 Z3296 124),Z617⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2250,Z3663,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R Z1338 u122 122),Z2430,Z3930,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1362 u28 28),(R (R Z2456 u44 44) u64 64),Z3970⟩,⟨(R u14 Z476 14),Z1584,(R u57 Z2929 57),(R u14 Z476 14)⟩,⟨(R u14 Z683 14),(R u101 Z1939 101),(R u124 Z3309 124),(R u14 Z683 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 Z2265 124),Z3708,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z90 1),(R u124 Z1430 124),Z2486,Z4070⟩,⟨Z516,(R (R Z1628 u28 28) u64 64),(R u57 Z3015 57),Z516⟩,⟨Z784,Z2009,Z3432,Z784⟩,⟨(R u85 Z1159 85),(R u14 Z2342 14),Z3761,(R u85 Z1159 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1504,(R u56 (R u50 Z2766 50) 56),(R u20 Z158 20)⟩,⟨Z546,Z1712,(R Z3179 u64 64),Z546⟩,⟨Z811,(R u121 Z2100 121),Z3515,Z811⟩,⟨(R u56 (R u20 Z1201 20) 56),Z2385,Z3866,(R u56 (R u20 Z1201 20) 56)⟩⟩,⟨⟨Z405,Z1553,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z405⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1895 101),(R Z3235 u64 64),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z962 u17 17) u51 51),(R Z2191 u44 44),Z3614,(R (R Z962 u17 17) u51 51)⟩,⟨(R u121 Z1277 121),Z2415,Z3897,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1366 u28 28),(R (R Z2460 u44 44) u64 64),Z4034⟩,⟨Z488,Z1588,(R u121 Z2942 121),Z488⟩,⟨Z747,(R u37 Z1960 37),Z3319,Z747⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3715,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1441 u84 84),(R (R u50 Z2562 50) u52 52),(R (R Z4105 u36 36) u100 100)⟩,⟨Z520,Z1633,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z520⟩,⟨(R u14 Z789 14),Z2026,Z3437,(R u14 Z789 14)⟩,⟨(R u85 Z1169 85),(R u14 Z2349 14),Z3776,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1515,Z2806,(R (R Z191 u84 84) u100 100)⟩,⟨Z554,Z1756,Z3183,Z554⟩,⟨(R Z824 u78 78),Z2135,Z3525,(R Z824 u78 78)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2389,Z3875,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z1558,(R u57 Z2917 57),(R u65 Z446 65)⟩,⟨Z598,(R u37 Z1907 37),(R Z3259 u123 123),Z598⟩,⟨(R (R Z983 u81 81) u84 84),(R Z2195 u44 44),Z3618,(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1311 u28 28),Z2420,Z3909,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1390 u123 123),Z2471,Z4041⟩,⟨Z500,Z1595,(R u57 (R u50 Z2951 50) 57),Z500⟩,⟨Z771,(R u37 Z1972 37),Z3327,Z771⟩,⟨(R u85 Z1108 85),(R u101 Z2316 101),Z3721,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1456 21),(R u116 (R u115 Z2623 115) 116),Z4115⟩,⟨Z531,Z1644,(R u57 Z3112 57),Z531⟩,⟨(R u14 Z793 14),(R (R Z2058 u100 100) u120 120),Z3460,(R u14 Z793 14)⟩,⟨(R u20 Z1187 20),Z2366,Z3827,(R u20 Z1187 20)⟩⟩,⟨⟨Z335,Z1530,(R u115 Z2849 115),Z335⟩,⟨Z558,(R u115 Z1808 115),(R Z3206 u122 122),Z558⟩,⟨(R u50 (R u20 Z896 20) 50),(R Z2141 u44 44),Z3568,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u57 Z1239 57),Z2394,Z3879,(R u57 Z1239 57)⟩⟩,⟨⟨(R u14 Z465 14),Z1562,(R u57 Z2921 57),(R u14 Z465 14)⟩,⟨Z614,(R u37 Z1915 37),(R u124 Z3291 124),Z614⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2220 u123 123),Z3645,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨Z1328,Z2426,Z3925,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1423,Z2476,Z4056⟩,⟨(R Z507 u78 78),Z1599,(R u57 (R u50 Z2955 50) 57),(R Z507 u78 78)⟩,⟨(R u14 Z780 14),(R u101 Z1988 101),Z3337,(R u14 Z780 14)⟩,⟨(R u21 Z1130 21),(R u14 Z2333 14),Z3756,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),(R (R u115 Z2646 115) u123 123),Z4140⟩,⟨Z542,Z1654,(R u121 Z3137 121),Z542⟩,⟨Z797,(R u57 Z2074 57),Z3509,Z797⟩,⟨(R u20 Z1193 20),(R Z2377 u78 78),Z3832,(R u20 Z1193 20)⟩⟩,⟨⟨Z400,Z1541,(R u56 Z2862 56),Z400⟩,⟨Z565,(R u37 Z1879 37),Z3211,Z565⟩,⟨Z936,(R Z2166 u122 122),Z3574,Z936⟩,⟨(R u121 Z1265 121),Z2411,Z3883,(R u121 Z1265 121)⟩⟩,⟨⟨(R u14 Z471 14),Z1572,(R u57 Z2925 57),(R u14 Z471 14)⟩,⟨(R Z644 u5 5),(R u101 Z1935 101),(R u124 Z3297 124),(R Z644 u5 5)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u124 Z2252 124),Z3665,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),Z2432,Z3931,(R Z1339 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
