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
private def s1561419 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 51132995510293) (lf 3514795)) (node (lf 1543675923) (lf 12819292311) (lf 123709890928845) (lf 3342663)) (node (lf 18143619768341) (lf 140200551866527) (lf 6644342821) (lf 3375485)) (node (lf 35736342732817) (lf 1794243) (lf 137454121795762) (lf 10603749406))) (node (node (node (lf 13221568645) (lf 138552827412566) (lf 13221568645) (lf 13221568645)) (lf 4362477615) (lf 52232641470535) (lf 3473689)) (node (lf 46731190542357) (lf 12819325083) (lf 69825364451415) (lf 3424597)) (node (lf 17044376608787) (lf 12953559201) (lf 876643) (lf 10939924496)) (node (lf 1335331) (lf 13758931085) (lf 114248139091603012690067514) (lf 1597603))) (node (node (lf 11208351879) (lf 3691421747) (lf 6376087579) (lf 3522857)) (node (lf 810731505810817156) (lf 68723839311901) (lf 140202833862815) (lf 3375457)) (node (lf 51131384569877) (lf 5704884293) (lf 8523735087) (lf 98966247473176)) (node (lf 3557072901) (lf 16040730831) (lf 139105000063196) (lf 13087703092))) (node (node (lf 9887797121271134789636) (lf 12148170901) (lf 53332555767885) (lf 3424567)) (node (lf 100615582834835) (lf 69823350956091) (lf 1585320401457348640) (lf 3375473)) (node (lf 105014031999119) (lf 180325276237892) (lf 1007735) (lf 12214255644)) (node (lf 162730942447624) (lf 123709085573265) (lf 140204511707326) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 12544308434414017740820) (lf 3211535)) (node (lf 12013707411) (lf 1581239) (lf 1008927827197329612) (lf 3457353)) (node (lf 10330320810210796666888) (lf 7084410014100092207262) (lf 1603345246266867748) (lf 3473789)) (node (lf 53328528744465) (lf 5436448837) (lf 958549) (lf 123155906297886))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 401453) (lf 12618104422856248672278) (lf 3391773)) (node (lf 29139004465157) (lf 1548349) (lf 69825364418591) (lf 3359063)) (node (lf 10404369013426366930962) (lf 581699) (lf 1925347) (lf 9664225296)) (node (lf 811043) (lf 5436465223) (lf 17114816731) (lf 15033172003))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 14832853147) (lf 3260715)) (node (lf 47830433718291) (lf 68723570745373) (lf 140202699579599) (lf 3490145)) (node (lf 1302559) (lf 1630279) (lf 16040714415) (lf 13087473688)) (node (lf 1368103) (lf 13893165199) (lf 139104060407996) (lf 12080472116))) (node (node (lf 87420906365063) (lf 846776247694688404) (lf 53332555702301) (lf 3178813)) (node (lf 100615582834823) (lf 35738356146207) (lf 123710025212113) (lf 3482023)) (node (lf 1318945) (lf 180325276237832) (lf 1007715) (lf 14227767324)) (node (lf 1433773) (lf 1728595) (lf 3162371) (lf 116561118134336)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 117112149942421) (lf 3358995)) (node (lf 15944596496403) (lf 1581209) (lf 53332690034775) (lf 3195211)) (node (lf 1261025489527668744) (lf 1441187619047702576) (lf 1958115) (lf 3383707)) (node (lf 123705863954585) (lf 7315628109) (lf 8523800631) (lf 139648580960286))) (node (node (node (lf 1543577607) (lf 17046683755) (lf 1543577607) (lf 1543577607)) (lf 401425) (lf 122609976533143) (lf 3211559)) (node (lf 83417800140907063963435012) (lf 33539064504349) (lf 123710025195735) (lf 3490135)) (node (lf 119857371898002) (lf 1630403) (lf 893005) (lf 123154966773776)) (node (lf 1859747) (lf 7449731143) (lf 68726792364093) (lf 1925283))) (node (node (lf 1677795333) (lf 33538661720085) (lf 9224371956933029675162) (lf 3375413)) (node (lf 47830433718279) (lf 139101174472885) (lf 9371954918371161194702) (lf 3391845)) (node (lf 86441664369572614550765582) (lf 14430101703) (lf 202317522370608) (lf 10201423896)) (node (lf 11745419399) (lf 1712209) (lf 14093884496544902529118) (lf 105565330604086))) (node (node (lf 927837191354310790) (lf 34638307581975) (lf 68725718556701) (lf 3408193)) (node (lf 118208171532435) (lf 69823216705567) (lf 123709958095056) (lf 3391859)) (node (lf 18144022437905) (lf 876635) (lf 811059) (lf 1925148)) (node (lf 1433763) (lf 6107619411) (lf 3252619) (lf 15772155968)))) (node (node (node (node (lf 1409359877) (lf 139652204838996) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 117112082825364) (lf 3277079)) (node (lf 46731190509587) (lf 12819341499) (lf 53332690001951) (lf 3342667)) (node (lf 10268876937) (lf 1441187618913386528) (lf 130857051930790) (lf 3539327)) (node (lf 123708011454617) (lf 15906513101) (lf 8389615707) (lf 12215148598))) (node (node (lf 2617434119) (lf 105564995961004) (lf 122060220711062) (lf 3408169)) (node (lf 117110136283283) (lf 35738221977629) (lf 140202833862871) (lf 3244381)) (node (lf 51129237069845) (lf 630853) (lf 8389501005) (lf 10200776728)) (node (lf 3557072901) (lf 7449731087) (lf 14020088513050138345532) (lf 17046986878))) (node (node (lf 1677860873) (lf 11363716796102272647188) (lf 53332555816989) (lf 3506485)) (node (lf 47832446984199) (lf 1135012671898730668) (lf 1843297) (lf 3539301)) (node (lf 122606352326799) (lf 963883583311200390) (lf 974965) (lf 10603446300)) (node (lf 3288637449) (lf 663629) (lf 14093884494345342271550) (lf 117659958689846))) (node (node (lf 7674566190327676371080) (lf 11437512780695877238806) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 118209782210711) (lf 140200686117051) (lf 123709957996704) (lf 3449251)) (node (lf 53330676293663) (lf 1794253) (lf 2056403) (lf 10940039198)) (node (lf 1925307) (lf 14295916691) (lf 3350935) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 1925187) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 12544308438262509879364) (lf 3547567)) (node (lf 82814444134824463330082835) (lf 105015642742935) (lf 139103322218709) (lf 3375433)) (node (lf 13745439023113) (lf 140200551833775) (lf 7315431461) (lf 3391869)) (node (lf 53328528777233) (lf 1925339) (lf 1024117) (lf 13087522846))) (node (node (node (lf 10000375941) (lf 139652339056726) (lf 10000375941) (lf 10000375941)) (lf 401455) (lf 52232641372183) (lf 3490073)) (node (lf 29138736029701) (lf 16845889723) (lf 52232909938719) (lf 3473749)) (node (lf 32437673631771) (lf 869299194305052832) (lf 1007723) (lf 98965710602256)) (node (lf 303139) (lf 15906611405) (lf 17114833147) (lf 14228414548))) (node (node (lf 11208417415) (lf 3959857203) (lf 104576584825608357357961242) (lf 3162411)) (node (lf 954846693886673028) (lf 33538661785629) (lf 140202699612375) (lf 3408225)) (node (lf 85835946946058649289785356) (lf 5704818693) (lf 13503584176538449985582) (lf 100065759117336)) (node (lf 98967590576290) (lf 14027448463) (lf 139105000063164) (lf 116560312827956))) (node (node (lf 112161729912964) (lf 12685058213) (lf 68725987057749) (lf 3473719)) (node (lf 118207768879251) (lf 35738356211759) (lf 12986944728738600452128) (lf 3408241)) (node (lf 8191075032088930599054) (lf 1477224662940811272) (lf 974947) (lf 12885426204)) (node (lf 162730942431240) (lf 123709085556881) (lf 140204511576254) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 102762974726246480931749908) (lf 3244303)) (node (lf 10403111059) (lf 1499289) (lf 1135030266232520908) (lf 3490121)) (node (lf 1261025489527685140) (lf 1581121) (lf 1603345245595533348) (lf 3506557)) (node (lf 53330676293657) (lf 6241787981) (lf 958517) (lf 10604077086))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 4362477613) (lf 12618104419007622332438) (lf 3440925)) (node (lf 46731190509573) (lf 35738222026805) (lf 105784551419033653416149022) (lf 3408215)) (node (lf 10404369013426501148690) (lf 680003) (lf 2056427) (lf 13087408144)) (node (lf 1351843) (lf 6376005711) (lf 17114816699) (lf 15033720928))) (node (node (lf 1122313) (lf 12282405043) (lf 14967070875) (lf 3309867)) (node (lf 30238650343447) (lf 95507501207548606221221916) (lf 122609976598687) (lf 3514795)) (node (lf 52231030431767) (lf 5839118407) (lf 1144045712696787118) (lf 116558433779736)) (node (lf 3691372583) (lf 16040845519) (lf 2089087) (lf 15772057652))) (node (node (lf 113809185431687) (lf 1499191) (lf 68725987057693) (lf 3277119)) (node (lf 118207768879239) (lf 69823350956079) (lf 123710025212065) (lf 3506545)) (node (lf 18144022470681) (lf 180325276221448) (lf 1007699) (lf 14362001436)) (node (lf 1417379) (lf 5839167571) (lf 3187075) (lf 117660629778496)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 121510330671253) (lf 3178773)) (node (lf 29138736029715) (lf 105565331554456) (lf 69825498701915) (lf 3244363)) (node (lf 10268893333) (lf 1441187619047702560) (lf 1859783) (lf 3408255)) (node (lf 123705863954577) (lf 7315496973) (lf 7986667575) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 17047576702) (lf 2617319431) (lf 2617319431)) (lf 4362477585) (lf 122060220809414) (lf 3227943)) (node (lf 83418980732527781374738436) (lf 68723570860085) (lf 140202833862875) (lf 3539287)) (node (lf 119859250970779) (lf 1728707) (lf 892973) (lf 15771762704)) (node (lf 1351717) (lf 5302181903) (lf 14020088513050675347548) (lf 16912449571))) (node (node (lf 1677795333) (lf 11363464594523139899412) (lf 1810525) (lf 3391797)) (node (lf 47832447000599) (lf 139101174472877) (lf 8265145767599913156766) (lf 3424613)) (node (lf 88521357615255) (lf 118211393151111) (lf 1657385143260282928) (lf 15771828248)) (node (lf 819750800901554310) (lf 6510223439) (lf 14093884496544902529086) (lf 12214362166))) (node (node (lf 18143082831881) (lf 11437260579116744491030) (lf 68725718491165) (lf 3440961)) (node (lf 118209782145171) (lf 69823216672815) (lf 1013431976714698912) (lf 3506547)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 679987) (lf 16912449564)) (node (lf 1532079) (lf 5839151123) (lf 3260675) (lf 138551351017536)))) (node (node (node (node (lf 4630618117) (lf 123159664394326) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 990909030104334484) (lf 3375385)) (node (lf 46732801122323) (lf 12685107379) (lf 69825498701903) (lf 3359055)) (node (lf 10805780617) (lf 12953575613) (lf 1925227) (lf 83572547584016)) (node (lf 123708011454609) (lf 14027432077) (lf 8389615675) (lf 12885426211))) (node (node (lf 4765048839) (lf 105564995960976) (lf 999917328870719638) (lf 3424553)) (node (lf 117108257235077) (lf 68723839311925) (lf 123710025162911) (lf 3277149)) (node (lf 33537319477269) (lf 696389) (lf 130307833036972) (lf 86871619387416)) (node (lf 434213) (lf 100949364644900102929432590) (lf 114852565098911132447113276) (lf 100067638165556))) (node (node (lf 139273) (lf 93091568025196665124454420) (lf 68725718605909) (lf 3522869)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 53332690051105) (lf 3211631)) (node (lf 105014032031895) (lf 5436399685) (lf 1007733) (lf 286748)) (node (lf 1333091880531165192) (lf 6510223437) (lf 140204578824415) (lf 123157516910646))) (node (node (lf 7674638247921714299016) (lf 11437512784544503480342) (lf 123709890978005) (lf 3547567)) (node (lf 118209782145159) (lf 140200686117047) (lf 123709823778976) (lf 3187075)) (node (lf 18143888220177) (lf 1695939) (lf 2056371) (lf 98966650126366)) (node (lf 1053944579064430754) (lf 14698602707) (lf 3416479) (lf 14362001475))))) (node (node (node (node (node (lf 1204357) (lf 1597547) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 12544200348022960848916) (lf 3383707)) (node (lf 10134659219) (lf 855784546461073558) (lf 139103322218701) (lf 3408201)) (node (lf 18143619751945) (lf 140200551833759) (lf 7852302373) (lf 3416479)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 8389566549) (lf 116558836432926))) (node (node (node (lf 13221601413) (lf 15033262176) (lf 13221601413) (lf 13221601413)) (lf 4362477615) (lf 12618104422856248672326) (lf 3522841)) (node (lf 46730922074117) (lf 12550824091) (lf 69825364418639) (lf 3490133)) (node (lf 50029859676187) (lf 1597507) (lf 1941739) (lf 100065222246416)) (node (lf 319523) (lf 14832738445) (lf 16980599003) (lf 14362001443))) (node (node (lf 13355901063) (lf 3557187603) (lf 14967087323) (lf 3195179)) (node (lf 1237015) (lf 68723570810925) (lf 122610245099679) (lf 3440993)) (node (lf 85837127663781805736280084) (lf 117111747289221) (lf 17114718415) (lf 105563317338136)) (node (lf 94569074278532) (lf 14966972615) (lf 139104999932092) (lf 117659824472116))) (node (node (lf 9961593097067841052678) (lf 12685058197) (lf 53332555767837) (lf 3506487)) (node (lf 87421443301511) (lf 35738356211743) (lf 1585320401457250336) (lf 3441009)) (node (lf 8191210140627843072142) (lf 1477224662940811272) (lf 974931) (lf 548892)) (node (lf 385069) (lf 123159329751244) (lf 140203706269886) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 12544308438262509764628) (lf 3457297)) (node (lf 14161240211) (lf 1581237) (lf 1135028616763703500) (lf 3539273)) (node (lf 1261021641035644936) (lf 35738356260897) (lf 13134604257418180853796) (lf 3539325)) (node (lf 53330676293649) (lf 7315529805) (lf 7852433461) (lf 15771877406))) (node (node (node (lf 7231862348606289805445) (lf 16912449643) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4362477585) (lf 12618104422856248573974) (lf 3359007)) (node (lf 46732801187861) (lf 35738222026781) (lf 105785658228184424664121374) (lf 3424599)) (node (lf 120407194820755) (lf 811075) (lf 1941613) (lf 116557896908816)) (node (lf 1368227) (lf 7449747535) (lf 9372081034554964132026) (lf 1925155))) (node (node (lf 1677795335) (lf 6863008549520194945170) (lf 14698569883) (lf 3326251)) (node (lf 47830836387863) (lf 139101174472891) (lf 140202699579551) (lf 3539297)) (node (lf 86441664369572614550798358) (lf 5839052807) (lf 7315529777) (lf 117657945423896)) (node (lf 3691307015) (lf 14966972559) (lf 69827243663423) (lf 138550545711156))) (node (node (lf 113810124972175) (lf 34638307680295) (lf 68725718556749) (lf 3350935)) (node (lf 118209782161559) (lf 69823350956063) (lf 123710025113761) (lf 3539313)) (node (lf 35736342749213) (lf 647245) (lf 1007667) (lf 15033171996)) (node (lf 1532077) (lf 6107603027) (lf 3195139) (lf 123158187999296)))) (node (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 91277957943850287122137102) (lf 120960574963908) (lf 3277077)) (node (lf 46730922074131) (lf 4228358203) (lf 53332690001999) (lf 3260747)) (node (lf 10805780631) (lf 11806208975238779502624) (lf 1958087) (lf 3441023)) (node (lf 123708011454623) (lf 14027432133) (lf 2056315) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 139654889193596) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 122060220809366) (lf 3309863)) (node (lf 83418980840616371454885892) (lf 68723570860061) (lf 123710025195679) (lf 3359067)) (node (lf 119859250946194) (lf 1859779) (lf 8389501005) (lf 138548129792016)) (node (lf 3557138469) (lf 7449862223) (lf 14020088513050675347516) (lf 16912769148))) (node (node (lf 73733) (lf 11363716799950764785700) (lf 53332555817045) (lf 3424565)) (node (lf 47832446984211) (lf 139100905971885) (lf 9371954918371161129118) (lf 3457381)) (node (lf 105014166282395) (lf 13893165191) (lf 202317522141232) (lf 138548666662936)) (node (lf 3288653861) (lf 663631) (lf 14093884496544902398014) (lf 13087719478))) (node (node (lf 82209907429036952849072136) (lf 11437512784544503578662) (lf 105180088500219139439820828) (lf 3473729)) (node (lf 100615985488007) (lf 69823216672799) (lf 123709958095008) (lf 3539315)) (node (lf 53328528793625) (lf 1695949) (lf 111830139851395718072385586) (lf 17046683676)) (node (lf 1925295) (lf 14430150867) (lf 3293443) (lf 139650862661696)))) (node (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 120960574849172) (lf 3408153)) (node (lf 15944596496389) (lf 12685107355) (lf 53332689936415) (lf 3375445)) (node (lf 720660063086346376) (lf 12953575585) (lf 893035) (lf 9663905808)) (node (lf 864779649745617040) (lf 14832738501) (lf 8523833435) (lf 12886237248))) (node (node (lf 10134560903) (lf 105564995944592) (lf 1794139) (lf 3457321)) (node (lf 117110136316053) (lf 35738221912093) (lf 140202833862863) (lf 3211615)) (node (lf 51129505521685) (lf 5704818693) (lf 1957999) (lf 10200834072)) (node (lf 303109) (lf 14027448519) (lf 14020088509751603462204) (lf 105565196386356))) (node (node (lf 204809) (lf 11363716799950764670996) (lf 51133398294557) (lf 3359031)) (node (lf 84023517546408279781031942) (lf 35738356244535) (lf 53332689952801) (lf 3285391)) (node (lf 122606218076311) (lf 5436399625) (lf 958547) (lf 1335324)) (node (lf 162730942447652) (lf 794705) (lf 140203773386943) (lf 12214689846))) (node (node (lf 7674638256168252850312) (lf 12819292339) (lf 139103322218715) (lf 3211591)) (node (lf 6715326495144419672198) (lf 140200686117039) (lf 1859683) (lf 3219847)) (node (lf 35736342732825) (lf 1794255) (lf 1859795) (lf 100066161770526)) (node (lf 1417261) (lf 14430134419) (lf 3449251) (lf 14362894422))))) (node (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 12544308438262509879316) (lf 3244301)) (node (lf 10403094675) (lf 1499317) (lf 139103053717709) (lf 3424585)) (node (lf 10330320810210796666888) (lf 140200551768223) (lf 1603345246266867780) (lf 3441021)) (node (lf 35736342700049) (lf 1679437) (lf 8389566517) (lf 117658348077086))) (node (node (node (lf 11074183301) (lf 15772418144) (lf 11074183301) (lf 11074183301)) (lf 4362477613) (lf 12617996332616565440534) (lf 3326235)) (node (lf 46732801155093) (lf 16845856923) (lf 52232641437727) (lf 3539285)) (node (lf 50029725442067) (lf 565315) (lf 1958123) (lf 105562780467216)) (node (lf 417827) (lf 15906480269) (lf 16980598971) (lf 14362632278))) (node (node (lf 13356032135) (lf 3959873587) (lf 16846135515) (lf 3244331)) (node (lf 30238247673875) (lf 68723570810909) (lf 140202699612319) (lf 3473761)) (node (lf 85837127663781805736230924) (lf 112163408068740) (lf 17114718383) (lf 10201096216)) (node (lf 98967120789636) (lf 16040714439) (lf 1139548160517701820) (lf 123157382692916))) (node (node (lf 9961593105864873598982) (lf 12148056213) (lf 68725987057741) (lf 3522871)) (node (lf 118208171548823) (lf 69823350956087) (lf 1585320401323032608) (lf 3457393)) (node (lf 8191210140077751713934) (lf 180324605132808) (lf 974899) (lf 1597468)) (node (lf 10994736881380318609442) (lf 114912791199888) (lf 1148555359906676926) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 117661971955796) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 121510330785989) (lf 3522833)) (node (lf 1220629) (lf 1482905) (lf 1826911) (lf 3162443)) (node (lf 1261025489527685128) (lf 11806208975238779502624) (lf 1603345246266621988) (lf 3359103)) (node (lf 106113677910169) (lf 7315497029) (lf 8523800663) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 16913358972) (lf 1105927) (lf 1105927)) (lf 532529) (lf 103367511432038389123694614) (lf 3440927)) (node (lf 46732801122309) (lf 68723839311931) (lf 105785658223678075989245982) (lf 3473751)) (node (lf 102265185853586) (lf 1614019) (lf 1024109) (lf 117657408552976)) (node (lf 1466531) (lf 6375989319) (lf 2072701) (lf 1335403))) (node (node (lf 73735) (lf 1482805) (lf 16846119067) (lf 3457327)) (node (lf 30238247673863) (lf 139100906021045) (lf 140202699514015) (lf 3375461)) (node (lf 86441664369572614550798350) (lf 12027664488512300269574) (lf 202317522370640) (lf 123155503644696)) (node (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 69826438225983) (lf 139650057355316))) (node (node (lf 113810124955783) (lf 30239992635415) (lf 51132995575837) (lf 3375425)) (node (lf 100615985488019) (lf 69823216705591) (lf 123709890896033) (lf 3359091)) (node (lf 53328528793629) (lf 876621) (lf 811091) (lf 876572)) (node (lf 1925293) (lf 5704933395) (lf 3227907) (lf 12885778496)))) (node (node (node (node (lf 1089541) (lf 138552693194836) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 120960574963860) (lf 3211543)) (node (lf 29139004465171) (lf 4094124083) (lf 69825498701911) (lf 3293515)) (node (lf 10805780629) (lf 1441187619047604256) (lf 1958055) (lf 3506559)) (node (lf 123705863905425) (lf 14832771277) (lf 8523849851) (lf 12214255651))) (node (node (lf 1543626759) (lf 106114751766673) (lf 118211594469526) (lf 3375401)) (node (lf 117108257235091) (lf 35738221977645) (lf 123710025162959) (lf 3178845)) (node (lf 981886983952621714) (lf 1613893) (lf 8389500973) (lf 139647641436176)) (node (lf 368677) (lf 6375989263) (lf 14020088513050675216444) (lf 17046683683))) (node (node (lf 1677860873) (lf 11363716799950764785684) (lf 68725987057755) (lf 3473717)) (node (lf 47832447049751) (lf 864795044787683500) (lf 9371950412022486253726) (lf 3506533)) (node (lf 105014166282391) (lf 14430036103) (lf 202317387923504) (lf 139648178307096)) (node (lf 3288653833) (lf 6510223439) (lf 14093884496544365527102) (lf 116560447045686))) (node (node (lf 82209907429036952849055752) (lf 11437512784544503578646) (lf 105181121531399715726917660) (lf 3506497)) (node (lf 118208171532423) (lf 96114251527134608856825886) (lf 1013431976714698912) (lf 3252619)) (node (lf 35736342749201) (lf 1679555) (lf 2056419) (lf 10603487262)) (node (lf 1532067) (lf 14698586323) (lf 3326211) (lf 14227767363)))) (node (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 1761367) (lf 3424537)) (node (lf 29139004497941) (lf 12819325107) (lf 69825498701855) (lf 3391829)) (node (lf 1269787) (lf 12953559217) (lf 909419) (lf 86871082516496)) (node (lf 1008911880453079192) (lf 15906480325) (lf 8523833403) (lf 1335363))) (node (node (lf 10134610055) (lf 1466419) (lf 6376104027) (lf 3506473)) (node (lf 117110136283269) (lf 68723839311917) (lf 123710025097375) (lf 3318163)) (node (lf 51131384602653) (lf 565253) (lf 8523735119) (lf 10939990040)) (node (lf 3557138469) (lf 14966989007) (lf 139105067049149) (lf 12080144436))) (node (node (lf 83572078723204) (lf 12685058227) (lf 68725718605853) (lf 3408183)) (node (lf 87421443301523) (lf 35738356244511) (lf 1585320401457348688) (lf 3342703)) (node (lf 105014032031887) (lf 5436383241) (lf 958515) (lf 12080021532)) (node (lf 162730271342600) (lf 663569) (lf 140204511707358) (lf 15772074038))) (node (node (lf 7674638256168252833928) (lf 12282388631) (lf 139103053766869) (lf 3293511)) (node (lf 1253401) (lf 140200686117023) (lf 7315677253) (lf 3309947)) (node (lf 53328528777241) (lf 1925327) (lf 1728691) (lf 105563719991326)) (node (lf 7315267629) (lf 1744981) (lf 3482023) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4a2d0c5230b41 0x1b1241bc16d05ca 0x138441cc61f0df2 0x20ee05384630216) (w 0xbd441ec5970ba9 0xfac214483f8b22 0x16cc2b584029083 0x17fc38386a31087)) (q (w 0x143c36986d50bfa 0x7ea2ffc52f0676 0x175217cc2f905fa 0x1b42422c5650ad6) (w 0x212637188478e0a 0x109e2168565084d 0x1aa2216c4c90865 0x2136341884b8e22))) (q (q (w 0x186c427c7110cb9 0x904085827710a3 0x1c143814853814e 0x16cc42bc6c310ab) (w 0x42a42dc4e110b3 0x15e42ef485d81a6 0x218614e813690bf 0x10a4431c84b0c35)) (q (w 0x164433c10f10cb 0x17542b6827690d3 0x180438a866510d7 0x21b635686b10bfa) (w 0x21be25f84b50709 0x21c62b385730851 0x21ce2e08579082d 0x21d606b824104ed)))) (q (q (q (w 0x10d243bc5a30b81 0x1c44387487981ce 0x5243ec70110f7 0x10aa43fc0df01ca) (w 0x21b4214488181ae 0x16441f580d70952 0x221642a86e29107 0x95a443c54f0b66)) (q (w 0x21dc3e74889813e 0x6543c7488b8f9a 0x18a2446c8290fe6 0x168c2e246298e0a) (w 0x195437c862a911f 0x224638286708c57 0x1e22449c6fd0d21 0x1b020c7c199031e))) (q (q (w 0x1bbc2ba48958e22 0x133421a46ef8c0a 0x1dec3e187cf07ea 0xbfc2f148978f8a) (w 0x226e42786509133 0x1a7a44ec56f0a15 0x2286361889f8e0a 0x1094451c8950d51)) (q (w 0x1b2636586c8914b 0x22a627288a78cee 0x224432948ab862a 0x1a82457c30f115b) (w 0x12ec21a48b18df2 0x10942b585d09167 0x22de2d185c2916b 0x19ba45cc2e70ba9))))) (q (q (q (q (w 0x185c06d48bb8e22 0x185e427866e81b7 0x22f63af80bd0ed1 0x171e229852d0b8d) (w 0x94e12e855f04a5 0x206212ec7110dc1 0x1a5a45fc7cf017a 0x79c1b9864b0d7e)) (q (w 0xecc1dc88b49183 0x10142ae840c8767 0x79c2fc864c880b 0x22d62b8850a8c9b) (w 0xc5a461c5a703f5 0x133443c48c585b6 0x231e382865290f3 0x232635286cb0cb1))) (q (q (w 0x1a8a465c40904b2 0x1024466c6d50dd2 0x228427348cf8a16 0x22ee45d870e91a3) (w 0x22b418c48d3862e 0x96c2b9840a91ab 0x1036468840c91af 0x232a46cc6cb0d49)) (q (w 0x6643de48db8b1a 0x14b42e448dd8f8e 0x238625d843891bf 0x1022471c59d0ba9) (w 0x192c0f348e58ae6 0x239e22984fa8c97 0x23a60c884c109f1 0x174c12ec25d0e1d)))) (q (q (q (w 0x11141ce838491d7 0x23b627c84fb078a 0x52477c8450851 0x38c3c1c7790f06) (w 0x1e1a478c0e701d6 0x23c43d387fd10fe 0x74c0f9824c90ff 0x94a478c1ad051a)) (q (w 0x23560dd822f11aa 0x155a479c8ad04ad 0xa1c3a148f58dc6 0xa3c3dd48f78e82) (w 0x23de47b88f98516 0x16d247dc2e704e9 0x224438148fd8a5e 0x18e2480c31311ff))) (q (q (w 0x241632989038e0a 0x6ec117825503ba 0x18ec37c8672920f 0x10bc30186b29213) (w 0x224c36d490b8cce 0x114c20a46db86e6 0x243e37c86ac921b 0x5e4488c2ed062d)) (q (w 0x245637c86869227 0x24661b489178d8a 0x168c2ef491b89ca 0x1c5437c8660923b) (w 0x247e2ea82750cc3 0x17ba490c05b0e35 0xb540fd49238dee 0x18ee37c863a85ab)))))) (q (q (q (q (q (w 0xb3c16a49258dca 0x4491869285ab 0x216426f492386e6 0x17ec38185b690b3) (w 0x225644a865c8e07 0x1816302865d04f1 0x1422493c24104a9 0x125c21249298ad2)) (q (w 0x1c14342492b8b1e 0x164447d492d8d3e 0x24c61738316925f 0x1644499c24104e9) (w 0x24de0dd850a926b 0x141a2fbc5f90bed 0x1b4420185f98ade 0x1ce2368c5fb0d3e))) (q (q (w 0x1b2c35849398582 0x77249dc6650d63 0xb9c49a493d8376 0x24fe2d28580926b) (w 0x247a4a0c5970b6d 0x165c2c8849f05ea 0x250e1ee84e4923f 0xc4a42bc85709cd)) (q (w 0x13824a2c4e1114e 0x1c1c2d948a5914a 0x251e20386a10bfa 0x95c456c8ad0625) (w 0x252e1ee84e69293 0x21d24a6c8a309c1 0x8bc18b48758b26 0x25462d581fa929f)))) (q (q (q (w 0xc644a9c8ff0b69 0x9e24aac2bb0b0e 0x14dc2da493b9276 0x256642a861c92af) (w 0x18fc345c6cb0d15 0xf740f0836912b7 0x180c312495d845e 0x25524afc1110c4b)) (q (w 0x100a4aac22f0a5e 0x2843af49618676 0x2596458870692c7 0x1a942db856b080d) (w 0x19642fe86010e0e 0x17bc00046018caa 0x161430045ef8be2 0x17f435084068be3))) (q (q (w 0x16dc12b87070ae6 0xd8a2fec5850be2 0x442300c405125a 0x240c34f46558c3a) (w 0x240e02b810e8d43 0x17f24b3c05d06cd 0x19022fec0a70576 0x180c33346418c06)) (q (w 0x25a61ee83688ccf 0x90412c496b80ba 0x180c32d496d814e 0x25be48b84e68cb7) (w 0x15b42f8c5f104ad 0x29c2c285fd0576 0x25c61ee83608bfb 0x251a323c64703cd))))) (q (q (q (q (w 0x25ce2c285610aca 0x1c04203856b0b65 0x251a4bac5850d3a 0x25de2c2856d0ae6) (w 0xdca4bcc5690a0d 0x23fc2de46938d26 0x1b9e37486e692f7 0x139c2ab897d8d8e)) (q (w 0x260619d836092ff 0x23c62c0828911e1 0x194e32987050c39 0x211c34249838222) (w 0x98c10481c2930b 0x826117893c8387 0x1bb2131c8470c71 0x261e33c85570c06))) (q (q (w 0x26262c680a704b1 0x164406582f510a5 0x1a26374868890a7 0x29c4b1498b8c42) (w 0x26364c5811092c7 0x10124c7c92d0811 0xc5a2fdc5fb0d3e 0x26344b449918ce6)) (q (w 0x20e4273498d80ba 0x28430049938222 0x62c0bf87628c03 0x265e2b685d4932b) (w 0x227c30e48fb91f6 0x266e23084029333 0x17a62f585e90001 0x18f22f5c6710631)))) (q (q (q (w 0x2676310863d8dd2 0x267e42e88630855 0x26861f5859301a6 0x26224d1c93b0855) (w 0x14ac4a849898cb6 0x101c4cc810a92a3 0x269e067810e934b 0x19cc30fc6f90c3d)) (q (w 0x9ea4d5c10b1353 0x24aa4d6c59305ca 0x1a9a4a6c497129a 0x180e33c84070c06) (w 0x1a7a4d7c5a30bc1 0x159c139469f9122 0xa243ec427384f6 0x3343be427b8fd6))) (q (q (w 0x26c632982589123 0x43a4d9c3f50869 0x26de18c89b59352 0x4424dcc05d021d) (w 0x6ec0ef49bb8146 0x26fe025807c937b 0x1b324e0c98b021d 0x270e047895f92be)) (q (w 0x1a0c4c049c589c2 0x19743888636938f 0x220a4e4c2090cbb 0x8b439a488385ea) (w 0x268e2c989a29397 0x23ce2c680ad11e5 0x161c16380ad0be1 0x22b645682548be3))))))) (q (q (q (q (q (q (w 0x16024e6c52f0b65 0x16d24e7c2a7054a 0x1af24e8c537058a 0x12bc449c3731126) (w 0x274e38589cc895f 0x88c2e8825d0aa1 0x226c12b49d58a82 0x275e19b841c9137)) (q (w 0x2766050817d1341 0x10624d5c9ab0631 0x5f418c49db87ea 0x11c42f849dd8582) (w 0x277e38886ce8be3 0x9644f0c5710a11 0x7844ce811093c7 0x1740f049e580ba))) (q (q (w 0x23ae475855093cf 0x23024f4c0a10ec1 0x1c3a091c123024a 0x9742aa412593be) (w 0x1c3e4cc810884bb 0x1022496c92d06d5 0x1c3e0b580a10e1e 0x10ca4efc4b70865)) (q (w 0x10da4f5c3fb0962 0x27be07989ed87fa 0x162419d889d0811 0x27c626085e2913b) (w 0x10224f9c6250211 0x152a4fac33b0b12 0x26141b343c7878e 0x27e6426836693ef)))) (q (q (q (w 0x15524fdc6f90dc9 0x12a441f49fd8dc2 0xb1c23888d693ff 0x1be436948d7815a) (w 0x280636586d68da7 0x1092501c8cd0a0d 0x21bc3bd4a058d5e 0x1022437c7c10f96)) (q (w 0x28261f58a078676 0x239a505c4bb09f1 0xd2428c48e787a2 0x283e0e4853d141b) (w 0x235e351865711ad 0x1b52508c8c90815 0x2ec20b4a138dd2 0x285e229841c942b))) (q (q (w 0x155c343c9fb0d0d 0x27ee02d83df06d6 0x1b2c2b8865904b5 0x100c36a86a5126e) (w 0x235c23880ad0dd2 0x74a352c1bb0676 0xa0e10d82830086 0x106236ac5c3105d)) (q (w 0x22142ab40bd817a 0xcdc1b548d78b66 0x286e1ef836a9433 0x250ec39909f5) (w 0x165c46b45f78bee 0x287e25c843891af 0xb62510c2310e6d 0x4e40a64a2383e6))))) (q (q (q (q (w 0x1a7431784090806 0x1aa435687110df2 0x16241f5833b0852 0x1aa625c84348c5f) (w 0x1552356c98f06cd 0x19ec33c46f98d0e 0x155a4c7c3150cf3 0x5b43174a2587be)) (q (w 0x289e118871a8c5f 0x188a514c2310e69 0x28042854a2b9402 0x1c3c084856f0c46) (w 0x1c6a084c16b0b12 0x120c20b470f87be 0xb4c16681fa9403 0x14bc4bd8314859b))) (q (q (w 0x28be1188726945b 0x1d82518c5150bbd 0x1462519c7e10582 0x178a51ac5df0aee) (w 0x15b42ca827705b6 0x1e3c06b87e0946f 0x7ec18085e29473 0x6b4141430192a2)) (q (w 0x9360d7824c8507 0xd622d6c52b0b59 0xcbc1a343598662 0x74e0d681d2868f) (w 0x14ea2a5c5270a95 0x6ac0e2453b8a4a 0x71e0d581c6838b 0xf1a0e1c1ab0385)))) (q (q (q (w 0x6940e743c78a4e 0xd3e194834e839f 0x25b22a1c51f0a85 0x164445c496d8b1a) (w 0x28ee2c589369173 0x21b24d6c0d71359 0xcbc476486d8b22 0x17fe2c185fe91db)) (q (w 0x251a1d9c4a50765 0x8c44fd49478b0a 0x28b62c18a2c93f7 0x1a9251bc561146d) (w 0x28408446a58b0e 0x17d62fa80008213 0x22f6c5ed0001 0x184404140018be6))) (q (q (w 0x17ce32181e68107 0x79a308c64503cd 0x193c10a41e78c92 0x190e3478372842b) (w 0xdca322c69106e5 0x1a5c1b946498d2a 0xdce34c83728c9f 0x110a1ddc69b0775)) (q (w 0x1bc42ba44438d6a 0x1a4637a85748d1f 0x16822bac6f30ae9 0x1c4431645a18dfe) (w 0x20e38880828c5b 0x110a1ddc7110775 0x1c1434744438e22 0x1836374860c8d1f)))))) (q (q (q (q (q (w 0x188a10ac6e90429 0x19ec30746238d96 0x17ce37d85f28c1f 0x17b2321c6fb0c85) (w 0x1bf430845ed8dfa 0x191637e86448c23 0x2319c6f70c65 0x1b740f340018dba)) (q (w 0x192636e864883cf 0x17d233dc6bf0cfd 0x1afc32745f58d7e 0x189e33686268c9f) (w 0x521bdc37b0029 0xcbc00a43338666 0x19b64028014865f 0x52192c3250029))) (q (q (w 0xcd400a43318662 0xdde1bb8014866b 0x521c0c3810029 0x1f9c00a467f8ff2) (w 0x1a5e40480148d2b 0x5234cc80d0029 0x1f5400a469b8ffa 0x1afe3a480148d6b)) (q (w 0x52365c8010029 0x1cac00a46dd8f82 0x563b380148dd3 0xe12009c0130709) (w 0x241c246f18f42 0x3e00783848013 0x19b21c2c7b10de1 0x1e7c192466d8f5e)))) (q (q (q (w 0xcd60d88334864b 0x1a5233fc7a30cfd 0x1ed434b46958f3a 0x1a663dc86988d2f) (w 0x1ad234dc7a70d35 0x1cfc35f46b58f32 0x1b2e3d586ca8d7f 0x1ba236ec7950db9)) (q (w 0x1d7400a46e98e42 0xece2c783b2802b 0x1a92378c58b120d 0x6ec4f146a5858e) (w 0x21d430b830e8de7 0x6ec28746f585ca 0x6ec45a82548def 0xae415d87728df7))) (q (q (w 0x231c42386fa8dfb 0x211c28446fb8b16 0x255418c85690ce2 0x1bfe2c581bb0a5e) (w 0x1b4c382c9e104a9 0x16d438687070cb6 0x1c462c381bb0a5e 0x1c8617280d704ed)) (q (w 0x9da395c58311f9 0x1d9e38c87498cce 0x1e8625984bd001d 0x14ec3d8c20b0b89) (w 0x10741cf85790f83 0x120c3eac873082e 0x8cc2978a248fcf 0x178c10e83088ff3))))) (q (q (q (q (w 0x17ba3fec5a3123a 0x10a421383f3069a 0xbb417287e29003 0xaec160875e900b) (w 0x1f063e085c09013 0x1bd2041c1210105 0x226c43a46f58572 0x2102406c2e50482)) (q (w 0x38436e487390da 0x284c28440e181d2 0x1c4412a85690cae 0x3a629781bb0b16) (w 0x1bfa44dc3370835 0x62c37fc22f0576 0x1c442b680e8916b 0x146429e85d281d3))) (q (q (w 0x252a388c5770b2a 0x31421b48fd8316 0x25561548318920f 0x19d437383dd0aad) (w 0x2786117852f0632 0x215428485690b65 0x248a4f1c583108e 0x1012491c3ef07da)) (q (w 0xf741b54a258142 0x103251fc05d147b 0x1012206c4650142 0x290e0888a419332) (w 0xdaa522c4650142 0x19040f1496f92de 0x25bc4bf86cd0a06 0x174117818b11fa)))) (q (q (q (w 0x62c4f04a4787ba 0x227c472825693c3 0x81c46148e5918e 0x178a103c5c90b8a) (w 0x8d40fd48c38b46 0x31c2f74a49846e 0x293624988e29497 0x293e1eb83db06e5)) (q (w 0x155a528c579086d 0x7822e3c4e70b8e 0x177a529c10f04e2 0x139252ac53d091e) (w 0xc622e7c5550b9e 0x147c2a84a57845e 0x68c0ee4a598a3a 0x18945294a5b834a))) (q (q (w 0x1bb42e74a538c82 0x430c45cf8d9a 0x25406ec03901ba 0x44408781e1014a) (w 0x18663208a5b0c4a 0x31c52ec24904ed 0x13fe27f868e94bf 0x1154530c49309c1)) (q (w 0x299626688c294c7 0x299e2e183a30a75 0x101c2b9856504ed 0x187430d889f109e) (w 0x9a2534c0cb0216 0x142c125808f0366 0xc9c19687d30812 0x169c2e2424b8656)))))))) (q (q (q (q (q (q (q (w 0x29b617f88c294d7 0x430a4a6f899a 0x185622c8a608003 0x784048809d01b9) (w 0x19043128111021e 0x2986015834681bb 0xc92538c48f0ba9 0x1712539c0b9017e)) (q (w 0x2fc20b4a758746 0x29e604885f494ef 0x2400780130d29 0x78c281855694f7) (w 0x29f602e83dd06d6 0x29fe02e833b06d5 0x1a62540c1cd04f1 0x2a0e4198009001e))) (q (q (w 0x1752542c3db09cd 0x6a428442f185e2 0x33c5254a878346 0x2a2607c877e9497) (w 0x21aa545c0cb04ed 0x1b34360866710f6 0x201c297850690d7 0x1caa546c327065a)) (q (w 0x19a41654a8f8b2e 0xbdc0f3866a8597 0x148c2d941e7852a 0x19a6265843885ef) (w 0x100a335c59b0b6d 0x143a548c32b064e 0xc144614a93803e 0xca41938966952b)))) (q (q (q (w 0x2a662908508952f 0x77a17bc51d05ed 0x19aa54dc1a50346 0x25e42d9466b855e) (w 0x2a7e29c8389153b 0x442000c0010169 0x178a05ac051014a 0x15c413b4aa1899a)) (q (w 0x20d4266878e9547 0x2a9e02e81de954b 0x11e2549c1bd1525 0x17bc35d80950122) (w 0x1712048c6930c92 0x1742554c2690af6 0x1702555c5230a3e 0x1741b44aad8a5a))) (q (q (w 0x2a6628e8a98955f 0x24bcc9790b69 0xac1974ab18102 0x269e02689a69567) (w 0x2ad60de805103c5 0x43c08880391561 0x78a55bca5b03c2 0x2aca55cc111133a)) (q (w 0x2ad455b4ab38356 0x2aee3128641156f 0x29ea55ec0f90509 0x6cc2874a7b8fe2) (w 0xe241c686d0957f 0x1e3c55288988713 0x1484283438d906a 0x32c13c4aa58a3a))))) (q (q (q (q (w 0x10641ce848a9583 0x138441c810e9587 0x884113864a958b 0x24007869a8443) (w 0xdaa563c81f0026 0x78248bc4e5122e 0xc5a564c3171212 0x246427349099212)) (q (w 0x2b2e1f684029233 0x175a566c9a90221 0x22ec2ebc5d90ac2 0x15b445c45d9862e) (w 0x2b3e427887b04ee 0x2702568c625021d 0xdaa569c36b0196 0x16ea56ac6210d12))) (q (q (w 0xd1a56bc5090ad2 0x2b6620b8419073a 0x250256dc0050172 0x241a349019202) (w 0x105c20c839d15bb 0x2b864a9831295bf 0x2146087885104e5 0x124e24d84930d25)) (q (w 0x2a0a571c681069d 0x259a541c8330026 0x2b9e3518ae58d12 0x2712574c5910ba5) (w 0xfd420a841908a6 0x213c43d88fa938b 0xfd420b48fb8b22 0x241e1a4890695d7)))) (q (q (q (w 0x2bb640584cd0f01 0x2bbe3328623020d 0x43c310868912d5 0x10cc21a8349018a) (w 0x26740874af187ea 0x1f5a579c1e1133b 0x2bde5788af5850e 0x211c18c82a90495)) (q (w 0x1a1433c8619113e 0x92e2c48a7f0d1a 0x2b2230cc22f07ba 0x52c0874af98392) (w 0x1a3433c8625062e 0x8bc19d8a7f122e 0x17457b861907ba 0xcec52287628297))) (q (q (w 0x52c57886198fd2 0xcdc48b414b80ba 0x2bd41ee89c5938a 0xf7448b4af580ba) (w 0x123c02e8af50676 0x14bc2ab414b8296 0x294c46186ed102e 0x1b9c53e4af585b6)) (q (w 0x19cc33a863b122a 0xb9c57a881894fb 0xf741178a7d062e 0x294e529831695eb) (w 0x8bc53f8a7d0d1a 0x18645788af507ba 0x18660a5805d15e2 0x1394366867914a5)))))) (q (q (q (q (q (w 0x123c4e24a53845e 0xcec48b49c587ba 0xf7452989c50fd2 0x52c02e8619091e) (w 0x5840ab80788297 0x186623584e082c3 0x149c29585df1065 0x294e41c84e4938b)) (q (w 0xa340a54af18222 0x294e529810e8297 0x3dc57ac357086d 0x118c29786d095ef) (w 0x2fc00a4afb8b12 0x2bfe146899495fb 0x52a580c8470a0d 0xb044f0414b95fe))) (q (q (w 0x19bc427827693c3 0x2b3e2c88ace95ff 0x21aa581c0b90661 0x2e457e486b8b22) (w 0x6bc49f838495fb 0x2b3a582c3350662 0x187c4c84b0785ce 0x2c1c33783169323)) (q (w 0x2e420c4b0985ce 0x138445084069617 0x29d653a88b6961b 0x1bb2587c3fd0665) (w 0x278423185571576 0xf7402e818b0a5e 0x20824f0ca47045e 0xc6415489e1111e)))) (q (q (q (w 0x8bc5238a7d08a6 0x1fac0c587fb049e 0x37455b49e18296 0x173c12586250c82) (w 0x29f418b82e705da 0x278441183dd045e 0x1fec3d2824f00ba 0x3760a587eb0316)) (q (w 0x252a125c0cb0f0d 0xf042a547a58d92 0x17fe23185fe93c3 0x1fda523c28d01b9) (w 0xd242194a7d9522 0x2aee1cf8346956f 0x14e629c83411085 0x54606582e502a1))) (q (q (w 0x210e194832706c1 0x9ca588c4c30865 0x16d2589c0cb05ca 0x241984b158576) (w 0x1064240847b010a 0xd6258bc045082a 0x10c602283c50862 0x18a58cc68f0e25)) (q (w 0x1f41028023074a 0x165c475402380f2 0x39c45940638a5e 0x1384451842880fb) (w 0x165c3818712840b 0x15544be84e6874b 0x215e42b85bc8e07 0x1392451c52f11ad))))) (q (q (q (q (w 0x2582475c1790932 0xc1c2f149618b12 0x2c761fa84369637 0x1742512c33b1449) (w 0x3442fb4b1f8a7e 0x1a4c1b988010192 0xd2c1d983ba9643 0xece43d884b0a7e)) (q (w 0xda21ddc0591435 0x120c2e44b238d06 0x2c9e5018408964b 0x2c72594c84b0855) (w 0x17e420440fb81f6 0x6940d382749657 0x2cb6069842a84eb 0x9cc1b381d7062d))) (q (q (w 0x1b5c33c86670d16 0xc9c1948a3b0db2 0x2cbe1728179065a 0x2cc632c86230215) (w 0x27c0be858b04ae 0x9043a387650572 0x112c21a80c50fa6 0xaec0744b33889a)) (q (w 0x2cde27a87fe966b 0x1e0408a80c5165e 0x1134599843501ce 0x2cbe3e984490896) (w 0x112c226808b0869 0x2ce63448a969667 0x1894085817f166d 0xc9c19584090d4e)))) (q (q (q (w 0x105a59dc58d013e 0x1fdc59ec4150052 0x3f40a987651676 0x2ccc1928435018a) (w 0x2cbc3f282910e8e 0x2cbe224844b089a 0xc9c02e8a45166d 0x1d940be8a770fee)) (q (w 0x113421a80fd02a6 0xa343f284490896 0xa3c3a38b33064a 0x1882522cb2f0f7e) (w 0x29040854ae595ca 0x2906050817f08ca 0x42a597c19909e9 0x62c0854b33813e))) (q (q (w 0x29ce5398416966f 0xcac5968b390d5d 0x2ce63fd85930652 0x2cee254886d085d) (w 0x10124d0c0a11341 0x21b259fc0a108ca 0x25c25a0c49705ce 0x1a244b8c3270652)) (q (w 0x1e025a2c6af1687 0x24ac06b880b1636 0xa740fd8b450856 0xca42e085c50416) (w 0x113c19588030f3e 0x2d1e2c984490896 0xc942f88a150fed 0x35c3c0812d0eca))))))) (q (q (q (q (q (q (w 0x1efc1208b450856 0x11341958329051e 0x2d1c40385930892 0x29143fd8b390e8e) (w 0x45c27a412d8fa6 0x1ca411686f48be3 0x6440cb87810eca 0x13d43f287bf02d2)) (q (w 0x4b43ff8291051e 0x1d1c3fd84490896 0x4b63e98a451672 0x2cb250ac4650ec9) (w 0x29162c9832b0652 0x2a462c284711521 0x35c24c816f0409 0xcac19488809673))) (q (q (w 0x21e61fa88789103 0x35c19583291675 0x2d1e25e85e49677 0x2d2600980090649) (w 0x2d2e27c83c302c9 0x4d25a6c0ad04ad 0x1d243594b4f853a 0x2d462a389ae8e93)) (q (w 0x133c0044b53860e 0x7cc14e830114ea 0x1e7c09a813103da 0xc945aac5a31006) (w 0x24ac24b886c96af 0x2d66195832901a6 0x2426583510865 0xfd459e84870262)))) (q (q (q (w 0xc944018b590ff6 0x2d5e5ab880b05ce 0x2cf42bc8b4f0b89 0x28ea5adc3250906) (w 0xae41898671108e 0xc9c55982690f7e 0x2ace19280bb065a 0xfd4229894d0ff5)) (q (w 0xb9c5598419083a 0x2d540c2829d1016 0x1d1c05d8765026a 0xca45ad87ff16ae) (w 0xc4a559c3250656 0xae42c6840b0d3e 0x1a7e193832b015a 0xa3c3a38b5901b9))) (q (q (w 0x202c173869f0f7e 0x1d945aa8465030a 0xc9c49b4b558fca 0x16444054937865a) (w 0xcac2ca85a30dde 0x19e418c4b57865a 0xc925adc68d16b3 0x1f9455987f716aa)) (q (w 0x27c25aac7d3025a 0x1ca25aec5a3060e 0xc9c27c83e113f6 0x1645214b5f897e) (w 0x64c3a387290142 0x245af81690322 0x170c22984850a5a 0x4d409882a70b8a))))) (q (q (q (q (w 0x2d543ff8b4f0eca 0xc9c4018ab30fee 0x1f94192812d0fa6 0x2d3e2a285de9567) (w 0x4b455982a50269 0x2d5c34e8408854b 0xc9c195858d014e 0x2d563fb8ab38482)) (q (w 0x1b625afc3e109f1 0x14345b0c2590cb6 0x162c19683270376 0x42a286c5c30a5a) (w 0x27c286486390c6 0xa443a3450d8482 0xa9c14687bf0a1a 0xa943b28135053a))) (q (q (w 0x10da152c12d0fa6 0x1fec286c435078a 0xca42c9842a96c7 0x218c2154b658656) (w 0x218e195832902fe 0x1fdc52285fb0d55 0x27c43187ff0906 0x34c2c98453064e)) (q (w 0xa343df8b630eca 0xe8c00982910e8e 0x23440185c50b86 0x143400945fb8116) (w 0x218e045808d1006 0x1a7e34f828f0f7d 0x218c2e283a30b85 0x6144a6880a90c7)))) (q (q (q (w 0xe8c3ff8765116e 0xcac1948453090a 0x2d3c4054b638b8a 0xca4452894d091e) (w 0x6143b248a58656 0x114c2c988a5169f 0x1ca425f8b5e914b 0x5a40b681810f02)) (q (w 0x95c315814496cf 0x90415c858d015a 0x26843a3828f0f7e 0x120c3b287f716ce) (w 0xca422988a50ffe 0x2d8c00985c5023e 0x17ec3f288630ff6 0x194412b411f9006))) (q (q (w 0xae42c680ad0dde 0x17ee196832b0482 0x1efc14789d90e8d 0x1fda315c3290bf6) (w 0x2343b2862b1402 0x141a315c0870b22 0x17542c48863824a 0x2bac2e487f70a5a)) (q (w 0x123c25b8013090a 0x200c31587fb086a 0x234043832d064e 0x18ae17385910116) (w 0x1efc147814b0e8d 0x1c6433c83130572 0x10d43fd848f0baa 0x52e17385910ff6)))))) (q (q (q (q (q (w 0x175438a890f0849 0x2d3c3b2814b092e 0xca4173862b0ffe 0x1644045808d0656) (w 0x2d14495414b9016 0x2d52315c32b0652 0x1ffc14887471402 0x1efc2d1880b0c56)) (q (w 0x121c575462b851a 0x2acc452c7f70e2b 0xa4426587470026 0x18ac3fd8803086a) (w 0x1efc045808d0266 0x168c0a587e5051a 0x52e04385950b4e 0x47a315c2411515))) (q (q (w 0x2d6c1b1411f8296 0x25320a5c22d00b6 0x114c5a7832b0652 0x21c50084170ffe) (w 0x114c205490f811a 0x165432c85c111b2 0x163405685fb04ae 0xc9c195890f0fee)) (q (w 0x1efc12085930552 0x284412b45fb851e 0xc9c195858d015a 0x121c1a38418921f) (w 0x1704229890f0fee 0x82c2fd880b0b46 0xa3c3df82d70482 0x23404380050eca)))) (q (q (q (w 0x17ee3f2829d0552 0xb9c5a784650d3d 0x5244598aed0ffe 0x23421a87650266) (w 0xf1400988a50116 0x17ec3fd8435086e 0x21c40182910fca 0x47c14e808b011a)) (q (w 0x19c444f8b3e8bf7 0x2bb43ff82e70626 0x4cc0be81491166 0x1c543fb83270eca) (w 0x10d421b83c50026 0x22c04680871006 0x1d9234fc29d0552 0x202a452c32913b2))) (q (q (w 0xc4c16d82e716a2 0x24ac16a87be9257 0x19e43128b37013e 0x34c15488030f3e) (w 0x1ffc59686b302fa 0xcac19487651402 0x1fec45287f70b26 0x1a7e04680870d3e)) (q (w 0xcac194817f133d 0x1aaa452c0d30b26 0x1fdc522858d11ca 0xc9c45287ff1402) (w 0x119448748a5813e 0x1c54265801291cb 0x1ffc47287f7086a 0x90445287fb1166))))) (q (q (q (q (w 0xb443b281330f7e 0x17ec3a3869f0fca 0x22c08f82a9053a 0x200c1528087011a) (w 0x1062043c12d0fa6 0x105a046c417073a 0x284c285411f9586 0xd44216412d8cae)) (q (w 0xa7626484348267 0xc5a152caff0625 0xa842f142d1845a 0x165c45c42a7854e) (w 0x21d42c9890a8bf7 0x1e043fd82e501ae 0xcac19484c10972 0x2c642fd469f891e))) (q (q (w 0x1a7c40585910b2e 0x904196832b091e 0x2cd43df48a58b0e 0x23960438807051e) (w 0x201c485c5831519 0x1f924a6c8471257 0x2396472899f8522 0x24ac36b868b12cd)) (q (w 0x1b624d0c3270652 0x1b3c54649d98cf2 0x13ca508c5870dde 0x16cc0b483d108a6) (w 0x1b8c38483170aae 0x1b644238a130cf2 0x201c2c1852f151a 0x23944d087469517)))) (q (q (q (w 0x34c2174087810e 0x18aa217c32b0652 0x12ec3c088e585ea 0x1ac4333842f0ff6) (w 0x9042c385750d22 0x165c2c8832d0656 0x161c2ba4691891e 0x1644196832b0482)) (q (w 0x211c54645758b2e 0x164c4d0cb2d0d56 0x2d82559c32b0652 0x2682561c9370376) (w 0x201c2c1832b0652 0x64c27c49a18b26 0x10cc022843495db 0x10dc0ae81309633))) (q (q (w 0xfd458c844b06ae 0x1efa0aec0870016 0x43449b808f04d2 0x1a343428625108e) (w 0x3ac3a3805d06ce 0x16241938329018a 0x21c0058130926f 0x1a8c50a8960966f)) (q (w 0x2cdc25d87ff1686 0x28560ae87f70656 0x24dc09b81ed0389 0x2c6421c857f01ee) (w 0x218209bc0030016 0x285421c813701ee 0x1fdc04383570016 0x112c58c413782ba))))))))) (q (q (q (q (q (q (q (q (w 0x4de0438137089a 0x2c620aec3530871 0x10c21b435387ea 0xa9c0058134889b) (w 0x178c0aa84f490c3 0x4bc430844f0892 0x556043800b054e 0x2c22584c10261)) (q (w 0x1d1c46189a08263 0x5520adc0e502b6 0x153a098c0870262 0x160c1ee85071092) (w 0x1794403853d0a5e 0x55619683271186 0x211c11783dd11e9 0x14bc19683270a0e))) (q (q (w 0x1be41b3444b8b06 0x124025822f07ba 0x247429e85170a2a 0x201a024c3270652) (w 0xbfc3f280490896 0x4bc0ad815502be 0x21c00587d3054e 0x4c43ff81370ff6)) (q (w 0xca45a18a048093 0x12424785930656 0x1fec3e981310ffe 0x15d43df4049826e) (w 0xd9c4268b2c8263 0xca4147874700ba 0x5562c983270656 0xcac40385971421)))) (q (q (q (w 0x4d20adc241065a 0x11241d1853b03da 0x95415485c50b86 0x1b64367865b16ae) (w 0xc9c2c581bb1476 0x1efc0ad8241065a 0x124405859302aa 0x1fec043800b0fa6)) (q (w 0x29c2044049826e 0x21e193832b0b1a 0xc4a09bca1d0b91 0x1fea0adc2c102fa) (w 0x57e06280eb16ca 0x22043a381910f01 0xe8e1958329165a 0x1126401800f1691))) (q (q (w 0x4720aec0eb02b9 0x1122225c0c50096 0x1142227c4b1096e 0x179228bc4b30b52) (w 0x277a2bac3bf0782 0x243a37cc35107ea 0x201c3b28861858e 0x13ea47ac453090a)) (q (w 0x15e42e0490f872a 0x24de1ca8399082a 0xa3c3df824110c1 0x1fdc430c8070eca) (w 0x26862298481090a 0x64426b4a0589e2 0x1fdc479830e9423 0x135c08b8715045a))))) (q (q (q (q (w 0xae4452869f100e 0x1e04394876505ca 0x6640c881970fca 0x1efc12084fb02d2) (w 0xdd450289a1051e 0x34c3a4469f86f2 0x23ce12088a5885e 0x2686127830b0525)) (q (w 0x1644315805715dd 0x18ae06584b91016 0x18ac3fd859311e5 0xc84447462b891e) (w 0x27c31582f51016 0x65439487810eca 0x5a44d087e50336 0x1d1c24284f109f6))) (q (q (w 0x1fea315c7d30d3e 0x1a4440584b91566 0x1a4640385870fa6 0x23ce24088f50fed) (w 0x18ac479869109e1 0x1f4c34f87470482 0x32c1178b088c57 0x22943fd84bb0f02)) (q (w 0x1a46247859105ce 0x1e042c982e51149 0x202c25c84c10ff6 0x5a414687e50d22) (w 0x1a443f248a5891e 0x1e04405828d02d6 0x29143fd84bb0972 0x284205869d1096)))) (q (q (q (w 0x1fdc40387650b0a 0x13ec2298481090a 0x1d1c193832b114a 0x120453e46918d3e) (w 0x5a44dc48a588a6 0x189444f88a509f6 0x10bc06986b30d56 0x26e2217c69f0e8e)) (q (w 0x5cc1728acf0c36 0x12e43c0880b0196 0x1f9421787fb0976 0x1a442af8567051a) (w 0x10be247869f0e8e 0x295a348c2bf12ad 0x19e414687e50582 0x1614050840b0d4e))) (q (q (w 0x5a43fb88070eca 0x13e42298481090a 0x18ac3df842f09e2 0xc9c195869f0e8e) (w 0x16bc546442f8fa6 0xc6433888470b06 0x1012315c22f0582 0x3144dc4405864e)) (q (w 0x18941a884390d3f 0x29143fd84050d4e 0x120c22487f70142 0x114c315880708fa) (w 0x1f940be884b09e2 0x1d941478747051a 0x5560aa87fb089e 0x27c15c899f0e8d)))))) (q (q (q (q (q (w 0x2b0c32d82550eca 0x28ec2c581bb0db2 0xc9c0aa87bf0482 0x55621787d3065a) (w 0x2bb2202c2e704ed 0xf7c2aa442f8982 0x2a5c3a3462b8466 0x1b3c51d87bf051e)) (q (w 0xcb419381550d06 0x22961178a8a82ab 0x11ec3fb86010ec9 0x1806193832908a6) (w 0x1d92479c22f0621 0xd8c342889f1522 0xca4193815507a2 0x4c440548f580ba))) (q (q (w 0x1fdc1fb851714e6 0xca41b1868b11ea 0x180402487d3064e 0x4c60aa83d100ba) (w 0xd8a300c3fb1631 0x1fec2c98b2d109a 0xca402e81310c02 0xf443e983270656)) (q (w 0x1a41f3413182aa 0x57c440878102c6 0x164c024884b0746 0x1a0c421415f8fa6) (w 0x18043fd83d102be 0xc920afc37d02aa 0xfdc59e8417016e 0x114c430436388f6)))) (q (q (q (w 0x165417388a48c03 0x1f4c28b84511016 0x2cbc3f285af0092 0x212c1d184f4909b) (w 0x1fec2c988430d06 0x1fdc300884d07f6 0x4c43a3815f06c6 0x16bc0aa83d10fa6)) (q (w 0xd8e0e4851882bf 0xd94346864103c2 0xef4394823100b6 0x57c22483e10782) (w 0x5541e883270652 0x1a14423890a82bf 0xf84394805b06ca 0xf4419383290892))) (q (q (w 0x4c43a343a38b5e 0x114423d87f70c02 0x1240af85770afa 0x1f4c0aa83a30b5e) (w 0x4c644f89608093 0x1ca402d83650d0a 0x11f43fb844907c2 0xcac19484530906)) (q (w 0x1f020afc3d1064e 0x7840e485190aee 0x16c1b2868d0c82 0xf041de87290462) (w 0xc9c194844907c2 0x16943e043a387a2 0x5540af83a308a3 0x2cea024c049100e))))) (q (q (q (q (w 0x12d4405878105ea 0x1fec22485930966 0x1f4c024844f077e 0x2b3c3f2404982aa) (w 0x2d5c146826d04de 0x28ec40585890f7e 0x170449b85a30fee 0xe641cb832d064e)) (q (w 0x190442381e11256 0xd9434686850d06 0xca4247805b0462 0x1ca41e887d3064e) (w 0x57e0aa804907c6 0x1f92137c9150ce5 0x172415483210296 0x13d40b483270652))) (q (q (w 0xd944a686848297 0x52c193832900b6 0xe641cb83d102be 0x55402483e30e52) (w 0x1244b887fe8093 0x2914523414b8d12 0x1ffc3e9828f0e8e 0x52e0a586af0092)) (q (w 0x28ec36b868b1085 0xcb4193814b0f7e 0x12602487ff07ba 0x9da0a5c22f0aa9) (w 0x26640864155818a 0xcb61fd843482bf 0x2ab21d1c2db0621 0x1052224c50708a6)))) (q (q (q (w 0x120c43b444f8906 0x13561bc84d48c03 0xcac19484990849 0x1e0625c85de8e53) (w 0x1223e9c633039d 0x21c413c480b8516 0x24009867e9087 0x2c3a426c815001e)) (q (w 0x218621c843506ae 0x230210cc2190a95 0x1d8a440c2ef05e6 0x156413b48a58142) (w 0x2bc2fb48f58abe 0xc1c550490b8136 0x4c35f492b8b46 0x25363a98009001e))) (q (q (w 0x9da09ac2a10269 0x213c069859310e2 0xa640fd42a19096 0x82e2e285c10416) (w 0x22604482610499 0x2c424abc16b1665 0x1ac4420497187f6 0x164c43a80d70cca)) (q (w 0x253e337894e933f 0x24624d0c273109e 0x98c543491987ba 0x8bc2c1852f14b6) (w 0x1ece3d9828d0f36 0x1422502c33b0a15 0x22dc13a852d0ab2 0x2d7446182d505b6))))))) (q (q (q (q (q (q (w 0x24bc3bb87b70982 0x1eb40d081a71626 0x213c31c88470352 0x69402e81df0c6e) (w 0x1e5c147873d0346 0xa343cd41a1850e 0x18f455341a18342 0x69406982790cc6)) (q (w 0x1e5c2c981a3034e 0xa3c39e41a9850e 0x37439e41a98352 0x1ea40d4828f051a) (w 0x2a6a06ec7b30342 0x125c2e841a180ba 0x5ec08841a98b2e 0x1dde29e854e84eb))) (q (q (w 0x2a123cbc2a911bd 0x23344b047a988c2 0x1ece04f875a8f5b 0x9623dbc08f13ad) (w 0x18e4463858b0f66 0x1e4c0d181a70342 0xefc27d41a181ba 0x11e61c584788347)) (q (w 0xa443cd82b90de1 0x1e4c0d381a50eb6 0x3760d0873d01ba 0x1d1a09bc485026d) (w 0x21e04381a19016 0x24da0d2c3f50539 0x164c39041a7872e 0x1bde2c586f6853b)))) (q (q (q (w 0x54237ac16d0de9 0x168c53a415182e6 0x1cf62c98b2c8e43 0x1b423a3c2e711f5) (w 0x16241c446d18b12 0x1bce2c586f28713 0x25e2206c17f0819 0x160c54f475b8b06)) (q (w 0xece25283b28f27 0x8f23cdc5931085 0x2b6a11dc23b03d2 0x163c0d4423d87f2) (w 0xe261c583888353 0xeca3c9c38b0f25 0x2144f643b387aa 0x115423083728f67))) (q (q (w 0x37404e8a7888c3 0x210e02e89209017 0x14ea466ca890fa1 0x23644e948df874e) (w 0xfac2c2833b0806 0x7060e0825891f7 0xfac19d892d0805 0x24b61cf85c89243)) (q (w 0x24de243847f14f5 0x1e6e427884b0f35 0x2584204890b08c1 0x9624bcc0dd0b1a) (w 0x215a096c58b025a 0x4324ebc3dd0a5e 0x38c34c49ed81a6 0x1af42564a1581d6))))) (q (q (q (q (w 0x14c428344ad8c8a 0x1af62b7855d0672 0x150a51dc0bf1605 0x184c0584a458426) (w 0x23ba058c0dd0bd2 0x296e06b84a905ea 0x13d2494c9290e55 0x84c2aa41a38346)) (q (w 0x159458f4a73841e 0x211c3794a758ad6 0x97612e85d694f3 0x14241c785331181) (w 0x17421c7c0dd0a16 0x230253ec59d0942 0x2a1606e84a1094a 0x2a1e38686790621))) (q (q (w 0x2a261f183e10011 0x2a2e0668173021d 0x2a36272838b09c1 0x17a2091c0dd0245) (w 0x3742f645e981ba 0x248e06e89228bdb 0x17ba2fbc0dd0bed 0x3742fa45ef81ba)) (q (w 0x192e06e864a8beb 0x191a326c0dd0c99 0x3742f9464781ba 0x184606e86108be7) (w 0x2302400c0dd1001 0x37411048c181ba 0x24606e80908443 0x2ac2000c0dd0001)))) (q (q (q (w 0x3740f34a9181ba 0x292e06e8a4a83cf 0x220254bc0dd1641 0x374485488181ba) (w 0x159e2b3899681bb 0x156c2b381791291 0x242e176849f0baa 0x5340a780370bed)) (q (w 0x4e60548139012e 0x4a40a68037029d 0x4e423c809b01ba 0xdcc32186270d6e) (w 0x13842728a8d075a 0x1b24337862d0a3e 0x17d432540378cee 0x1fdc2298aea8253))) (q (q (w 0x1ca404384e10ff6 0xdc425889f0d92 0xc4c33786710cee 0x17542cf890b011e) (w 0x175c0bc883d149a 0x22b201bc49f05da 0xbb42b381790376 0xde01b8559093e)) (q (w 0x21e38c86790625 0xde0bc82ed006e 0x4e63f1891d0fc1 0x1b2a0a7c3dd0aa9) (w 0x209c0098009001e 0x11e62fb8372875b 0xc4c18c82dd0441 0xf4c1a583608443)))))) (q (q (q (q (q (w 0x15660c2861887a7 0xbfc3a188750e75 0x10d230cc2db05f6 0x24b2079c3fd01e6) (w 0x6ec12c439d873a 0xa243a182410c87 0x27c3b446b78e8a 0x1fde4fb85068e53)) (q (w 0xb5a06dc5ed01b5 0x2c23fdc1e903e6 0x124434948ad8102 0x185c41b490b892a) (w 0x2d3241bc2e504ee 0x17fa496c58d0572 0x72450649978376 0x164c069827693ef))) (q (q (w 0x27dc4f34a0d8482 0x27de2948527155e 0x23ea54dc1bb03c5 0xbfc26948fb8b2e) (w 0xe0c1bf8833138a 0x28ae515850686ff 0x2a7e292852b0b85 0x432550c171021d)) (q (w 0x24544fb4aa78c4a 0x155c37686e50c82 0x78c482825493ef 0x2abe2c581bb0482) (w 0x109a558c0d30f35 0x17450c4ab381a6 0x2b0e52387ca9433 0x165c42c846b0ee1)))) (q (q (q (w 0x10a2567c5830a5e 0x5e45844adb81aa 0x2c22576c49701ae 0x2bbe24b818b01a6) (w 0x2c0e24b8b41084d 0x2cf2584c3f5089d 0x1e02587c48307ea 0xc5a3c0c5270a56)) (q (w 0x116c2d94b118316 0x120c27d4b138b32 0x2c8602e81e2963f 0x14ac15482bb0da9) (w 0x11c22646d58a4a 0x113632686de808f 0x17f2326c2510631 0x13042ef45fd88c6))) (q (q (w 0x25fa596c5270a56 0x17d431a4b338a62 0x3a41638770966f 0xf7424b8ace9677) (w 0x2cfe1a4896a959f 0x2d0e59e83470829 0x2d161ee849709bd 0x2616283898506c1)) (q (w 0x27da45ac8b51585 0x14c446049f78a5e 0x2a2a5a4c5331587 0x22e25a6c3171352) (w 0x2b3418c48d391a6 0x1d9e4388766959b 0x34c2fd8b4f90da 0x25825aac58f05ce))))) (q (q (q (q (w 0x25124b2c5b312ca 0x22408f4b578316 0x20ec40a83f50b02 0x7e4413837f02ea) (w 0x271424785290706 0x1e34065828d0f96 0x1d4c14487df05fe 0xc6c54f882f0522)) (q (w 0x149c29588330bc2 0x23c19b8a168113 0x14bc12c86f713c6 0x211c46385870376) (w 0x1ac4420881506ff 0x28342c9865f0cca 0x20bc0448781103e 0x1e3454f82410196))) (q (q (w 0xc6c3e587530fbe 0xa34148828905fe 0x178416d89c5091e 0x226293852b1066) (w 0xb6c4e2848f16ad 0x2243f885270bc2 0x114c41988b70552 0xe0e29585250b82)) (q (w 0x2cb4184828705ad 0x7bc45b8383104e 0x178429281f903ea 0x224293852b1066) (w 0xa8414387de83df 0x123c45a8b350f96 0x19bc0f7882f138a 0xb6c0c5822f062e)))) (q (q (q (w 0x149c29588330bc2 0x1f2a1c1c0890fe2 0xc240b982870dfe 0xe0c4138b2d0f1a) (w 0x7e40fa81ef105e 0x149c29588330bc2 0x9520f7c0890fe2 0x231c0fac1bb0b16)) (q (w 0xe0e18881f98ce2 0x8bc36a85298482 0xa3c3ef87cb0dab 0x1fc40f787530516) (w 0x20cc2f082db0112 0x2892044c5270a56 0xc6440a8671113e 0xaa422984830ee2))) (q (q (w 0x14942958a9f0b82 0x5fc3d2865883df 0xaa4229877104aa 0x14942958a9f0b82) (w 0xa243ef82410ea6 0xa343e5858b0376 0x7341d8834e8a4f 0x1b8c4de83690a9e)) (q (w 0xdfc33d86390d0a 0xb1440a82230c96 0x14bc4fb8acf0566 0x149c41780e9132e) (w 0x22428d805d07ba 0xa243ef82410ea6 0x28921bfc28d0f96 0x95440a865911b2)))))))) (q (q (q (q (q (q (q (w 0xaa422984830ee2 0x14942958a9f0b82 0x6ec14487df0482 0x149e14687cb0b16) (w 0x209c2938b3b105d 0xa343e5875306fe 0xc643d2867686ff 0x2a7c15487530316)) (q (w 0x14ac29285c108a6 0x14961bf87f1045e 0x209c3b8817d03dd 0x1fc411787530a4a) (w 0x2bbc45a41ef86fe 0x64c3994525845e 0xf441ef878d09f2 0x2d544fb848f0952))) (q (q (w 0x1f7c2928827045e 0x20bc59a87cb050e 0x1d4c1bf87f103de 0x2a1c39545278112) (w 0x297c55a85ee8a57 0x19cc0e6884f0c76 0x19ee18b8ac90cde 0xf4427a845311ad)) (q (w 0x5cc3c68a0b0976 0xafc323867b02d2 0x149c40f852b055e 0x18c2a08525104e) (w 0xa1c3ef859105ce 0x160c297805d0f96 0x1d4c401851b166a 0x2240f7882f0b2e)))) (q (q (q (w 0x7be1bf87f1045e 0x9041bfc22f0705 0x1f2c17386d48a37 0xa2c14787f10fbe) (w 0x22604481ef0522 0x9520f7c4971565 0x7c54845258486 0xcec22d8aca8a4f)) (q (w 0x6dc11381e28cf7 0x32404a810c844f 0x6f41a1850a8dab 0x14c41c485568e67) (w 0x1dc612486ee8ea7 0x17ba3c0c05d06d5 0x16ca3c6c647039a 0x17da3d2c599087e))) (q (q (w 0x17223e5c0c901a2 0x8ac18847df8552 0x184431847f1857e 0x20561c585569007) (w 0x207e17582e10c95 0x75618881d51265 0x192a413c1cd0be9 0x20ce327882f836e)) (q (w 0x20ee02680d10219 0xeae1da83ab0aa9 0xc4245ac4c11529 0x3642fb49978276) (w 0x192435d8476938b 0x78c10781ce88ef 0x15c0f1464983be 0x27de01d81de8d77))))) (q (q (q (q (w 0x1f3a50bc59b0b69 0x1dec3e687c7116a 0x266e1a0899a916b 0x2a4615b81bf04a5) (w 0x1d0254ac2af142d 0x14b455f4a9f851a 0x11e2559c5c91552 0x1176055845d08de)) (q (w 0x7600c801d03c5 0x2afe1d483b10a9d 0xdca178c59f05e1 0x175c2ea83b10b3a) (w 0x8a411186469597 0x11b422d8692959f 0x14961598524965b 0xb7e16f82e90c8d))) (q (q (w 0x16ee2cd82b50b75 0xc4259dc56d0b65 0x6443ac4b5784e2 0xd601a89f696b7) (w 0x10ac01c803103bd 0xe4440a4031806a 0xaa41d1403588ee 0xeac21f803483bf)) (q (w 0xd340278366806b 0xe8e04c845c8723 0x297222ec5471239 0x22417c481581aa) (w 0x7ee04481fa85f3 0xb32476c08911d9 0x22416a42cd8112 0xc06044830085ab)))) (q (q (q (w 0x81a004c0890011 0x22452442078112 0x3e044800e93ef 0x1e82009c0890025) (w 0x22456f47a18112 0x29760448adc9493 0x82a56ec089162d 0x224544420b8112)) (q (w 0x1bbe12386ee8113 0x1dec3de8a6d0f9d 0x68404080da94db 0x150c111855681b7) (w 0x166c3774a898a9e 0x1d3c0ca873a8b37 0x2436e418f831e 0x2b7e11785568ddf))) (q (q (w 0xb2a58bc2e30c95 0x4c35a42cb8be6 0x4c34b45f38012 0x20be2fa882e96c3) (w 0x1bbe009800f0ddd 0x16f25b1c3990b81 0x3c5b04b658576 0xadc3254b618012)) (q (w 0x29c3e34b678556 0x12144a64b698e9e 0x151c2a2820b16d7 0x168c39f891d1186) (w 0x10ae1a6842a96db 0x258c39c80ad0e81 0x10ae06c842a96df 0x143a5adcb5b0ed9)))))) (q (q (q (q (q (w 0x6643b14b718a5e 0x2dd605780da96e7 0x230c4d783cb09a5 0x131c2678a7a96ef) (w 0x4c0078014898f 0x27a43a14b798012 0x2dee0df825493d3 0xb8c4994b7d856e)) (q (w 0x17ca522c543148a 0xea41b945f3801e 0x13945318a8d0f96 0xca424b8101014a) (w 0x25405285f696ff 0x2e0e2a085d29703 0x2e1625a84bf0ddd 0x4a604d80af0251))) (q (q (w 0x1d5a2aac97d0aa9 0x1d3a5c3c7750142 0x10925c4c76d0142 0x1ac4364884116fe) (w 0x1cea5bfc58f07d6 0x10225c5c7590142 0x266442e4b8d82be 0x13da4ccc3eb0812)) (q (w 0x13043e085c10732 0x15045614b8f8b46 0x155c15e82ad0942 0x1b9c18a88410c56) (w 0x1a8c33c884b0766 0x25841ef86a70d3a 0xb9c119818107d6 0x18ae0be89a4862b)))) (q (q (q (w 0x23464b083dd11a1 0x2b0e24b8b411081 0x1aaa091c3b90245 0xd2c59143b98da2) (w 0x8cc5164b238766 0x2e4e23188fa9723 0x2342485c5ef1215 0x1f44468c465030a)) (q (w 0x13c25cac7610fb6 0xde41cc84fb1422 0x28463e085c106ea 0x22da5cbc6790dd9) (w 0x2ce229dc7210a76 0x22845a24b398b26 0x162459348a192c2 0x2e665c08372964f))) (q (q (w 0x2662553caa70d65 0x1b724ccc0a102fa 0x280c2014b9b81be 0x23642b489d29407) (w 0x14bc2c284031406 0x2e765cb831693a7 0xe3a44cc8990ef5 0x1124201438f8ad2)) (q (w 0x264408744498b12 0x2e7e11283169323 0x164c215834d13f1 0x27e64fc873c9743) (w 0x82a56acad5021d 0x2e8e461891d043a 0x1a241b44ba58b46 0x2ea62a2891c974f))))) (q (q (q (q (w 0x22625d5c33b1405 0x1bba44cc48f0932 0x23025d6c47d090a 0x274a5d7c46d08b6) (w 0x8cc56649d38676 0x42a5d8c18700b2 0x231c4964bb382e6 0x168427f4bb58cbe)) (q (w 0xaac32785570806 0xc443a984dd09b6 0x19bc44f858d062e 0x9dc331884f0dce) (w 0x266c46044ff8482 0x2df427f82dd05c6 0x9042c688c7113e 0x16864c3831089ff))) (q (q (w 0x197c3718a450a9d 0xdcc29883410da2 0x1b4636f8461149e 0x139236fc7491081) (w 0x1ea44854749949e 0x101612084048ea7 0x2c5a485c0dd08c1 0x225426f498785ba)) (q (w 0x266e30d810a912b 0x112644f88470891 0x82c23e84850be5 0x168c461854508ba) (w 0x1f8c3cc87db0272 0x3345d941398b5e 0x117423e820a948b 0x1cfc2d188c316da)))) (q (q (q (w 0x2db60568774962f 0x10a2267c4cf1751 0xcec465493b9276 0xfac5bec58d0376) (w 0x14b437b4bb38482 0x2ede22984010b92 0x2ee6148824f16dd 0x268e0e6834d1345)) (q (w 0x9041f58bb916f9 0x2eee05687629773 0x1d0a5d9cbb91766 0x16c50d4bb98512) (w 0x2ecc1488bb89437 0x2ef614587d09773 0x2ece5d98bb90e8a 0x14b422987ad0ded))) (q (q (w 0x1eb619d88b7111e 0x6ec467857116f9 0xfac5bec58d0676 0x17841e588c29773) (w 0xfac4504bbf8b46 0x2f06232875e9143 0xa4454f48a19142 0xa3c3de4a9f9766)) (q (w 0x2ecc54f87451787 0x2ece2f78ace953f 0x8dc2d38a67040d 0x81e19189f7046a) (w 0x25b211ac0a71771 0x210211bc8c70376 0x18cc56749f7954e 0x258a319c64903c6))))))) (q (q (q (q (q (q (w 0x57c5044a67851a 0x16243dd80d300ba 0x8d4533828d154f 0x2f163448a1a94cf) (w 0x299e54f828914cd 0x2a7a5e3c2890f75 0xa343e74235846a 0x2f1e1468bc69793)) (q (w 0x1bce12987970de5 0x1e5e53388a5153d 0xfac4fa805d02bd 0x1f420afca9f0f2e) (w 0x2a7c0af80d3050e 0x57e53382350f7a 0x7a40f684cf0611 0x1341eb8090846b))) (q (q (w 0x81427287a914c6 0x189405283eb021e 0x210442586c10d66 0x2c9a048c4970b1e) (w 0x194c08647978676 0x3640e6893a8f53 0x150429f838e914b 0xbc617885d70baa)) (q (w 0xb3416982f916a1 0xe3e3298252859b 0x2aca49dc4bf1695 0x227c423896108a6) (w 0x29ea531c33b0b12 0x962533c47d090a 0x22ec2b34a9f8ace 0xf4c1c889788acf)))) (q (q (q (w 0xcec1f5868b11b2 0x287650e87c092f3 0x49454c4ab38b82 0x1a8420441259556) (w 0x24ca350c343156a 0xb8c0e582090cba 0x19c45ab8840964f 0x1bc432888c71096)) (q (w 0x22942fa8b6704aa 0x6ec117858d07d6 0x1bc62c98b270482 0x73427f86390411) (w 0x124436880dd01b2 0xfac2c986f1092a 0x68404d80af0b5e 0x13fe0af822f014e))) (q (q (w 0xc631c86ab0061 0x1b4637d86710621 0x17d41b98b670682 0x68404d80af01ba) (w 0x27242024b4b814e 0x2c9c5a580d9039a 0x2726117858f05ce 0x189436180b50ea5)) (q (w 0x1a9c44f80d10192 0x2d61f58407134a 0x76c0328073062d 0x213c31e82150cde) (w 0x15040e589350cc6 0x17d42f78b670c16 0x944032c2e7045e 0xb944f8877a80e7))))) (q (q (q (q (w 0x134087421585b6 0x8040e781da84a3 0x17d41758635103e 0x34408183170632) (w 0x29404886770c7e 0x62c5bf8aef012a 0x125c0af822f0b5e 0x62c02e8af08123)) (q (w 0x13c59b81ce83b7 0x1bac10481e314e6 0x6ec27f89790c7e 0x68404d80af1062) (w 0x57c11783dd014e 0x137c52c890a880f 0x1b0c371839107a6 0x1eb415486fb0d0a))) (q (q (w 0x29c0d083eb0676 0x13fe0af822f07ba 0x14f445b81df135d 0x13fc20341df8a5a) (w 0x101c5dc44ff9772 0xc5c26d8960880f 0x1bb43718679113e 0x230c29e82db0296)) (q (w 0x123c1f58407123a 0x101e0af822f07ba 0x13fa26dc18b1319 0xe643e04407880e) (w 0x1d4e5b68bb889ff 0x78c4208b5b0895 0x197c31c86ab053a 0xaa42c982410df6)))) (q (q (q (w 0x6ec19d87ad0ec2 0x57c1f58b6f0516 0x101c5dc80ad011e 0x112e3a9815f045e) (w 0x82c23e848516f1 0x2df4056876d0eba 0x15142a385a307d6 0x112c247891d1186)) (q (w 0xb5a203c4070ea6 0x13fc2e0444b8532 0x1740be8acc89ff 0x2b2a3d6c2b90ea7) (w 0x2dd4299853105be 0x210437b80dd0bde 0x21ec5098031084a 0x1a74351889f1096))) (q (q (w 0xcec0dd858f07d6 0x29c0d080af0de2 0xecc4e340dd8136 0x2eda49ac34b07aa) (w 0x25e642386fb0552 0xd7431a8a73039d 0x8240f184250bea 0x18e435586e30062)) (q (w 0x1bc406e896112f2 0x26c057858f07d6 0x57c11780a70342 0x2ee2018c33b0376) (w 0x12844e440dd96de 0x1dbc3b089350062 0x101c0af80dd0516 0x27f2018cbb9015a)))))) (q (q (q (q (q (w 0x3761ea83b30a7e 0x2b7a112c22516cd 0x19e4373814b03be 0x77e11786a70d46) (w 0x77c1aec5891411 0x101e3e7815f07ba 0x16bc5538a451169 0xf045d6463582be)) (q (w 0x13045c788e9123a 0x1e5c2538b488de3 0x15c412381cb0946 0x35c14e89ad1082) (w 0x23dc2c986f10ef6 0x286c3a08723032e 0x189442586890c6a 0x1a9c34e86a30cce))) (q (q (w 0x57c1f5833b06ba 0x1f1c3e787bf0f92 0x2582203c031080e 0xf743e781df1782) (w 0x1bc20efc3eb02be 0x15c422444a38322 0xfac42086df0d56 0x82a224c5930676)) (q (w 0x230c22e8545175a 0x35c224848f123a 0x23dc10a84a30ef6 0x1e540af8b6f01fe) (w 0x101c0ef87c70b46 0x23aa0efc0310f9e 0x28f2203c913114e 0x6400e84a392b6)))) (q (q (q (w 0xf6440f8aca8033 0x1b542fa84230f96 0x2e3453f8967044e 0x8bc1f5805d0d42) (w 0xcec1c885890b1e 0x13e41f08bac894f 0xaa409b8b8509ea 0x220c173877b0622)) (q (w 0x1d0414581970f76 0x1a2450d8723094e 0x19e4312864110f6 0xd74353869d0d46) (w 0x8bc3df87c90676 0xc445087c702be 0xd4080884086bb 0x19e442586eb0632))) (q (q (w 0x248434686830d16 0x1742c4822f14fe 0x190400e40358142 0xdac1d1868d115a) (w 0x18d619d85891242 0x13ec27c84851709 0x12c31a46a18322 0x23c06280d9023a)) (q (w 0xc541f087228097 0x13d43af8453175a 0xf440258873091e 0xb9c3bd81910d42) (w 0x1d0414587bb1106 0x163c3df87c912c6 0x1f1c0af822f01ba 0x77c018835d1142))))) (q (q (q (q (w 0xba43e982de8063 0x22a418c404b85ca 0x77e0be88d4823b 0x26aa16fc5671291) (w 0x62c26d81db0846 0x217a174c3dd045e 0x19044f343158a8a 0x159e06c89a286bb)) (q (w 0x205236ac58f14f9 0x164420246df8b26 0x1bc61958922880b 0x702058c1a10161) (w 0x68445641c18b16 0x1cce2c487328fa7 0x19ea40ac58713a1 0x160c5b8467b8b12))) (q (q (w 0x22862c38b149107 0x2732453c58716c9 0x164c21548a98b06 0x22b62c489208857) (w 0x2d2245ac58f14b5 0x162c35b48eb8a3a 0x233e2c488ce8d6f 0x2c8a490c5891405)) (q (w 0x164c452492387aa 0x256e1948aca914b 0x2b0a439c58f10e5 0x160c4eb49798b1e) (w 0x256e555895a931b 0x2ae205ac0b51619 0xc24d1c17d00ba 0x162405a49ad850e)))) (q (q (q (w 0x2d602483eb0fba 0x2c4405a89a910b9 0xc5a05ac22f0316 0x1ce40c285890c06) (w 0x2d611783eb016a 0x1d3c06985890c55 0xb6c05a87db0eda 0x114c24484451186)) (q (w 0xfac1ff87210b8a 0xb5205ac5a302be 0x1df43cc860396a6 0x62c4d580cd01a6) (w 0x2d4c39d462b8552 0x1cfc2328b3905aa 0xfac31587430e72 0x19e4462462b82be))) (q (q (w 0x26a602e89ec8f33 0x1d5a4d5c8d10ee9 0x18944d489c7851e 0xcec2c484090d4e) (w 0x26624e4c7e307d6 0x1db43a7833b0b12 0x8bc05a862b0fb6 0x22445c640b582be)) (q (w 0x4e42c4805d0982 0x13641f5833b0e86 0xb6c47a8a068273 0x123c44f884f1186) (w 0x26a44fb861d0c36 0x164c1f5805d01a6 0xb9406b84488c57 0x2c5c24784c10e76)))))))))) (q (q (q (w 0x57c05a81390c56 0x26b44e4828f0b46 0xb5439040b58062 0x119439c4139929a) (w 0x18ae09b85f28893 0x27d223bc43f08ed 0x272630e8891913e 0x21ec3448aab094d)) (q (w 0xca421186250c82 0x1ab4353869d0d46 0xcec2c489f5171a 0x57c02e858f07d6) (w 0x27264e489a8894f 0x23da3ccc7990d99 0x1e5a4e6c4a7049e 0x15423c479791d6))) (q (q (w 0xcec4c086ad07b2 0x27d435186890b12 0x233c0e5882e8d5b 0x15a42cf892f0e66) (w 0x91c3cb482f8ada 0x1ab421182770ae2 0x174c45c85410942 0x284c36f842b105e)) (q (w 0x1a8c333884b10f6 0xcec4fa86a70d3a 0xfac3a8822f01ba 0xa3c17381a10b1e) (w 0x2d44e684a702be 0xb58062 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496796),(12,436886550471680005),(14,162730942308357),(17,66800826099900788803485832),(24,139100301221973),(26,1382806833200303588629314583154352502304088085),(27,4685909879624235917343),(35,118211594215559),(36,1491011),(37,32038932580268223769075718),(49,4686036009554215944240),(50,11601851291988629965073945456115211427791635529732),(57,11601851291988629965073945456115184401246068981764),(62,1013428127752511641),(65,1022563257273840241868556894227),(67,1724914395572043808),(68,1013429776952729733),(70,117112082899092),(72,5131764098533964383846352990445589),(88,15717068780756244143063044),(90,139094060081172),(94,959382182505652377),(109,16321605477540953281576964),(110,69824827482160),(112,6752319063033396625460),(116,8389099573),(121,122060220588179),(125,968391031162069127),(132,210470359745753296268953829384),(142,29319919473864323226796064),(143,9298167939327208341652),(145,18445188565120529758305334745335291919),(146,4686004483257111658532),(148,2150145887743171664255145149112326),(150,3615868112362147184660),(152,229254349103186),(153,140202162667727),(154,119859586490514),(155,1139534414541717664),(156,5172640912485112403328507330101272),(165,202317522141249),(167,202317522280496),(168,86441664383096057816621070),(170,11437661434119002185778),(173,11806479192865823236121),(174,999917328669024391),(175,5839167552),(176,62871189992352237745176712),(199,869283245211238424),(208,548888),(209,123709823770784),(210,1148536116775346326),(211,139102516814029),(212,14093884498193632993367),(224,1387137825643855877),(225,1548453),(226,11544076420),(227,12080947332),(231,1324087980348203014),(233,100067236438150),(234,6491138631658601506050866701312037),(237,3579091732649453232148),(239,2398346974698888437780),(243,311992928795602618697247981598),(247,103367843486942513972305945),(250,169328817643570),(252,176475643224114),(253,102266259734690),(258,292183169190877664491052728342),(259,76471679389625041353441425),(260,162732083421222),(261,9335178522162974015650),(266,631424986201115371362553618484),(268,139654017433777),(272,122113314174702019414515744),(274,14905446628856040955953),(275,162732083355656),(282,77078355985284595721879725),(283,1878047777549099033),(285,12886352016),(286,14295670931),(293,7895918079571503816727),(294,837769598330101906),(296,1261025489527685127),(297,1387141674136010772),(302,4685968442363652587568),(305,2924841),(311,2695489),(313,1396149973036613654),(314,10330307299411780313096),(317,117653516058678),(321,12819161239),(334,11437373174605322534943),(336,15237433991081979469849),(338,292173496603584993957834391574),(339,140202632241307),(357,262462633392378466706752110620),(358,1148557006153949346),(360,1441187619047473169),(362,1139514621721690274),(367,53337849484119914431734252904909111316),(372,3579060199205388886036),(376,4259926916113732481058193531796040304807936031),(379,1711436585663029340),(380,1148524020670759074),(384,9408839372378203242655),(394,140202632437967),(402,80273342496835),(406,122060489285782),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(419,13691822212),(423,1468220762757849094),(425,122060220833927),(428,117661570228358),(430,238047488950297),(433,130857051930663),(441,15053020595190753755202),(443,923326993851793540),(445,932334193106534532),(447,292768064666509362),(448,986377388634980484),(449,2398355985748044693552),(450,119860593524899),(452,229253879308365),(454,76171550976138523995766814),(455,1265544484197007380),(456,180325745983495),(462,139101979844796),(465,262471398990104467994314973190),(466,14130777986341454708796),(469,202316515500080),(470,1008926177124515936),(473,227057674674255),(476,1544794051990691908),(477,180324470562833),(483,139654017376430),(489,1477234009930588228),(514,11437553318590417379350),(515,38386973832971928358748191),(518,35062427820024499074736153),(531,1540282755446259734),(533,1540278906819895303),(534,1148536116574019782),(535,1148541613997547665),(536,14966907031),(545,124826092304153396034289690),(548,684600475916083224),(549,864796144500637868),(550,1652879341253935148),(551,1139534415078768836),(552,139102986657996),(558,140204712902831),(560,123314344747336099095494722),(571,2515281263158860604190494181310492),(572,262470492037476332790507159556),(585,119688342092277903713206338),(593,163283986841608),(598,2555846082366163931527589801771038),(599,2555846082063747991168796903096350),(611,9408843892471847182400),(615,140204712779935),(618,9371954918370355814558),(621,436887651124191252),(639,139104999932113),(646,118211594543254),(651,9408852908469007302810),(653,292768064666525749),(658,11363757363134139375652),(659,207994783005536658841307095046),(660,2398355985748178935856),(661,4612235493320216248368),(668,114860497212373625362620493),(669,140204712624300),(673,1648386740299874350),(677,139654017433774),(682,194071184932912),(684,12987070831177568362525),(691,391858251249369095),(698,140201759989950),(717,1022576255735541137062188507191),(720,3984857043629741932592),(726,1144052860663316666),(733,114852565071885135562367005),(739,7464798320405253933118329161383968),(743,130568674428267821642678304),(747,1720444884026638398),(748,38387453479834795660148768),(756,1751936540138848260),(757,1873533183140954144),(758,1769950938648330244),(759,1787965337157812228),(760,1013431976714248341),(761,981897982156128310),(762,1823994134176776196),(763,1842008532686258180),(764,1603345246266744900),(765,14093884498192558989367),(766,4612122914324849532953),(767,68725986992164),(768,1148557009039925461),(769,9408978992213592916127),(770,15237542059880044871702),(774,3481873),(775,3547409),(776,1769972931565568044),(778,12987079838376621506589),(779,2629943),(780,767599900499239686596781842456),(783,3449113),(785,3514649),(786,3547417),(787,3350811),(788,3416349),(789,626465669999464003016945041462),(790,3383583),(791,2393557092255555577396234580893718),(793,89464421622464652970622982),(794,9683418545442666530474368444589253590814581391366),(797,3449129),(798,3481897),(800,3547433),(801,1387172460461703188),(802,14499618272979467206722),(803,1783483730447679532),(804,10921796579615731417094),(805,1819512527466643500),(806,96716463884617087231197205),(807,14942340130748496445506),(809,2531609),(810,1873515038850056200),(813,3547445),(814,2548009),(816,3137847),(819,3547447),(820,968387732626989206),(821,14020088509750529499195),(822,80273342496875),(828,3547457),(829,186925366075477),(831,954843394345042004),(835,3023177),(836,3481929),(837,3514697),(839,126035018231867610875183154),(840,14020088513050674995245),(841,14610298737421724516418),(842,864771401797632064),(843,1134987379439861884),(844,1143994578694602878),(845,963850593599782998),(847,153941761589273),(848,76472860062306153809518644),(850,562996688168853533),(852,1148541614467727510),(856,3514711),(858,819735405523927094),(859,11363878931736373166100),(861,1333091880396857361),(862,23891435597),(863,684627416702812184),(868,3514721),(869,1008886589873487968),(872,2509049962089165529136),(873,3449189),(874,1720444884026613847),(877,13540387581146570522690),(878,810728206269186100),(879,1396163717401862163),(883,3481969),(884,657604719426961424),(887,981897982156111924),(888,32039670540121858879045636),(889,107605762279583057193500692),(890,26296534901074886576562205),(891,195720318058549),(892,123709488275663),(893,229252738285621),(894,138542827675701),(895,68723839246368),(897,4058720595962860273696),(898,107605761662528336062488612),(903,83572548050968),(904,115461676930526082587607102),(906,1139528917520588948),(912,140204712763580),(916,954809304047886357),(917,208915598884924),(921,195719647109125),(926,12617964804669589348377),(931,15237582613718174720038),(932,1010265461440143036158426234912),(937,2398346971950109368340),(941,14021128846213328175164),(947,948365437604033328960510550038),(952,1022575349041176426090307444755),(955,202326179414096),(960,180325276221465),(961,711649014467035166),(966,2150098843603716468584701136879620),(969,1711563579859804237),(972,1589875676184707104),(973,15237433991081509568534),(976,1148541615004549255),(978,14020088509751603486811),(980,1391626030229389320),(982,2398315446752717774868),(984,1139548160584810669),(985,118210788761747),(987,120960573808661),(992,139104999932108),(997,15089828501747556081668),(1001,15717068780757343856017412),(1002,139102986608788),(1007,139104060407869),(1011,139103322153108),(1016,1441220604597878829),(1019,4280131067741139927048),(1020,202318528651281),(1021,105565801316527),(1022,77078356052838589796892830),(1024,983027758704023976657954193412),(1025,1328620168083259436),(1026,1144014365272825887),(1028,98964435640381),(1029,14942159953224739758086),(1030,287228385649131817761157406740),(1034,1711436586065240109),(1039,14905541226988472623148),(1043,14942159967519330418692),(1049,262470492037476332793191841829),(1051,292173496529775496914805170198),(1052,2892057),(1053,1261055726097432583),(1054,14093884498194169839678),(1055,14093884498192558907423),(1056,12618104422856248696854),(1057,10201726985),(1058,1720444882952806462),(1059,3416421),(1060,3023205),(1061,3383639),(1062,981901280825409620),(1063,3383607),(1064,18740379517029239962648584),(1065,38386530966984125631946777),(1066,3416445),(1067,309520072655047512638869700640),(1068,309521886338974382107604516944),(1069,309521886338974382107604516896),(1070,10330568524683647590420),(1071,140203706269907),(1072,999917325649100932),(1073,1724942436205871172),(1074,10367601645863683375126),(1075,292182262238213470250569220104),(1076,292182262238213470250569220113),(1077,13023973324872827199510),(1078,12655038443398636167190),(1079,8302039248048467902494),(1080,1540282755446104086),(1081,38386863152510234679238678),(1082,11437373172956055117855),(1083,140204713017564),(1084,1148536116774953113),(1085,3383679),(1086,3137917),(1087,689133764974657566),(1088,2576128490155799620174094440783916),(1089,195721458909220),(1090,3121521),(1091,37783433390989184003178576),(1092,93091568025196665124397081),(1093,8707854093673433104436),(1094,9297884160865784561694),(1095,140204712886460),(1096,229253879316500),(1097,12950091770787864870978),(1098,1400672816735158352),(1099,54407196473381263413510174),(1100,631424985020523768239476105268),(1101,990909030103941189),(1102,1603468390025166868),(1103,3416405),(1104,14020088513050138124341),(1105,4686036008453496504368),(1106,3468379744108645072903),(1107,14020088505352482988085),(1108,208915598884956),(1109,240188780329896536974230421536),(1110,414379000178802696),(1111,11400380605617169367072),(1112,3449173),(1113,1013428127752511638),(1114,14094852773211485429791),(1115,140204713017532),(1116,14093884496543291547703),(1117,3137857),(1118,689132662241525788),(1119,9371635122109512581172),(1120,262470492037476332793191841836),(1121,140204712902846),(1122,1441256888481480736),(1123,3416373),(1124,2793781),(1125,287227781813447336650000859156),(1126,7932964725840985636894),(1127,3615944689499939045396),(1128,436895898602577949),(1129,314473645684265489935932719136),(1130,292766964684947476),(1131,38388006981259840262373424),(1132,3514709),(1133,25692699239112873404039188),(1134,6641553030194527731764),(1135,15906209933),(1136,1013428126947205270),(1137,14093884494344268505150),(1138,93696437024583479422345241),(1139,123705796304977),(1140,1148541613997547673),(1141,4021795574920528740398),(1142,1013424278723928224),(1143,945889557857612051978509598742),(1144,75566202600097675964727430),(1145,175926223028284),(1146,1396180210076278806),(1147,3624304664),(1148,10268098612),(1149,572025878327517269),(1150,1585320401322909721),(1151,3121473),(1152,314474553190408538990710325280),(1153,1261025489527685137),(1154,2531625),(1155,118211593429015),(1156,1337604827618082848),(1157,2150175606465360032561456377667590),(1158,117112082825309),(1159,1013430876196348064),(1160,11806488200064138477599),(1161,11806488217657465503775),(1162,3449161),(1163,3579091732649654616072),(1164,436899746087698440),(1165,3579091732649788833800),(1166,140204713033950),(1167,38388006895662307465281567),(1168,3984938123267985260612),(1169,69824827482120),(1170,3023145),(1171,11363716799950899028004),(1172,114861087508183985141809188),(1173,1148557007630229663),(1174,11363577191111095369757),(1176,11806488200064608370720),(1177,11437512784544503603238),(1178,69824827531343),(1179,9335047913926496354368),(1180,684615867199627288),(1181,8301967182756507279510),(1182,162731278073894),(1183,1139534965237235890),(1184,14020097521899197399100),(1185,193520556818464),(1186,29319919527907518889558048),(1187,37783433354950489835978772),(1188,287221736446443471758726266900),(1189,193520556802080),(1190,981897982155882520),(1191,226503757905952),(1192,1148555905367113890),(1193,11843372712352948256828),(1194,1441255788969852960),(1195,10330415389101976133654),(1196,3121433),(1197,1010274529158647972564272996414),(1198,436887651124297736),(1199,1589788262325714952),(1200,186923151433810),(1201,98961750958101),(1202,37783433390988083417751634),(1203,180324605132825),(1204,180326417088520),(1205,180326417088537),(1206,11363577185613537116185),(1207,3579082725450399875080),(1208,140202431144134),(1209,4612222006162847604756),(1210,15200680126069894455316),(1211,4612172457770383466516),(1212,38386973832974677137874966),(1213,11843372709053876371516),(1214,3023201),(1215,3984933619668022067232),(1217,1391629878721413128),(1218,4280131067741811032132),(1219,14905446628856175190060),(1220,15975263202941212065817),(1221,2695449),(1222,563003285909766176),(1223,15975173135897138167840),(1224,19647332181193240051105800),(1225,29319845686869884097691656),(1226,105559626096665),(1227,96716463925149483609071637),(1228,287228386387037615004250775577),(1229,1855500640340590612),(1230,1337586683192983560),(1231,28412966877252667945951263),(1232,2398355982998258843670),(1233,2398292922157511155732),(1234,287229897544375165541547163668),(1235,1261038134381191175),(1236,1261055728110739476),(1237,9371513496329519775809),(1238,139100502548565),(1239,140204713033918),(1240,10367592616121956859924),(1241,122060220833942),(1242,1445673074249875464),(1243,19647258394216945212899336),(1244,153933775577110),(1245,10330415389651463372805),(1246,162731277991944),(1247,7674638256168252850185),(1248,1481701871268839432),(1249,1589852584225742856),(1250,123615875086332472095555588),(1251,139650124464152),(1252,3210116319877456404500),(1253,1134986279256596529),(1255,124258908332187),(1257,68725651447890),(1258,4686022498755199877167),(1260,2924865),(1261,118211795779732),(1262,11806479192864883712025),(1263,1013428127752904902),(1264,139654017458350),(1265,1878069771338743844),(1266,216193674982400020),(1267,162730942447641),(1268,819738700769837077),(1269,123709756727494),(1271,118210789040275),(1272,1148555359033999519),(1273,15975024496765919461384),(1274,186922681647124),(1276,26297162157935633918795784),(1277,7248314385),(1279,14093884498192089145375),(1280,1139534415078768788),(1282,1603345245595672612),(1285,1013428127618302111),(1286,11437373172956055117849),(1287,124252263604263),(1288,76776124724053866293411993),(1289,3481957),(1290,9371914347487110922366),(1291,14020088509751603200059),(1292,180333128056857),(1294,9335178531511104929952),(1295,1148541614467629206),(1296,139647641436209),(1297,1135012671898640556),(1298,1531274456545337369),(1299,83572547788824),(1300,138548129792049),(1301,1265575274214080580),(1302,37782326356634788933533728),(1303,105562780467249),(1304,140204511576263),(1305,1135007166018068534),(1306,1148548761762971814),(1307,11438129865658947002390),(1308,9297978755151536250903),(1309,7859209291242790887558),(1310,180326417072136),(1311,180326417072153),(1312,3579051193653321211926),(1313,27808430103891370167140360),(1315,99512312578073),(1316,981901830849675412),(1317,14647012062339038109700),(1318,14093884494344469831742),(1319,15053020599039849799746),(1320,138003139313814),(1321,29319919473846178935914504),(1322,140204510666847),(1323,175926223011872),(1324,24696938544),(1326,119860593524933),(1327,11437512784544503373843),(1328,13691822245),(1329,126039851594102634177011794),(1330,1148557007630352543),(1331,9335065932723052347456),(1332,2352987320682783589940046306942996),(1333,139102986404027),(1334,76472749255711228795715614),(1335,1148557007630377119),(1336,14094316844858177667134),(1337,202315508604967),(1338,1720444882952806479),(1339,990909030104211589),(1340,1878170376652365844),(1341,981897982156210240),(1343,180325611864089),(1344,11437512780695877107719),(1345,1144034165945630846),(1346,2576128491667288936085707345477676),(1347,1715907196317302832),(1348,13578452024990328553550),(1349,10330568530181138620424),(1350,1585320401457225760),(1351,208915733127228),(1352,1387144422915153940),(1353,1603345246266236933),(1354,14020088509751603241019),(1355,465525886210949823445525536671426419040260),(1356,195720855248932),(1357,162731278073864),(1358,114861087508183985142071364),(1359,7748643078046812736959218155028500),(1360,10330316306611169271816),(1361,11437512804885938495510),(1362,195720855248964),(1364,9335043396581295685780),(1365,1720444884563615838),(1366,139104999932013),(1367,270246217769156616),(1368,15237433991081509568537),(1369,1139548159779504288),(1370,162730942341125),(1371,122060220809287),(1372,1771049578256566222856),(1373,15906414724),(1374,7932955736241568268447),(1375,202317387915335),(1376,93696104699460626340372505),(1378,29319919527889374464360456),(1379,981902380337037398),(1380,2398355979149968146440),(1383,217710416314417),(1384,1950076232515371016),(1385,24181025397202181765144584),(1386,2951785314162053398536),(1387,940942028867043206283848548388),(1388,117112082432132),(1389,103367511432038389123571731),(1390,557137400726875964603970633879),(1391,202317387923521),(1392,309521886338974364513270726688),(1393,1837515932202229766),(1394,154486081880089),(1395,187471430713369),(1396,14093884496544365264951),(1397,120960709206164),(1398,38386973832963681350451231),(1399,38386973832963681350451225),(1400,29319919473846178935898120),(1401,1771058585455820980232),(1402,118211594076295),(1403,118211594150023),(1404,6161505288682851270664),(1405,1878069770600489028),(1406,959366236432547868),(1407,11843341154166113714198),(1408,1878064823536468036),(1409,38386973832966430800666646),(1410,626461136084909589234153734276),(1411,15237582613718174720022),(1412,1139534415213011140),(1413,959382182505652371),(1414,287231409033736142291944603668),(1415,1139534415213011077),(1416,11806353092076257017881),(1417,14020088509751603454037),(1419,9408979012007553597464),(1420,122060220809351),(1421,1148555358832550047),(1422,118211795796118),(1423,1139534415078752416),(1424,162730942431257),(1426,1139540463198052540),(1427,531460493849042991),(1428,15237542077474378661910),(1429,107606942254149055151636500),(1430,119688268305299409180672066),(1431,1013431976714576025),(1432,1391629878721429524),(1433,3579082725451003985952),(1434,8389140533),(1437,14020088509751603462195),(1438,120960574963845),(1439,180333262413849),(1440,103670074941846170930438166),(1441,120960574963916),(1442,1585336894333091927),(1443,1148548761964372158),(1446,215421214167837361072901398536),(1447,948300457841229042642370093078),(1449,140204712517791),(1450,38388006882169101775986713),(1452,1950094376806252576),(1454,1148557008301318303),(1455,1013431975841890449),(1456,1135026966690889852),(1457,1139548159443869901),(1459,14905446628856040955950),(1460,8264952076524132671509),(1461,76472860120873842840371224),(1462,1143983580289343509),(1463,98966247743509),(1465,1013398437112578076),(1467,77078356061860084581908638),(1468,119860593524764),(1469,11363716799950764785709),(1472,15089819494548301324294),(1473,14093884496544902135855),(1474,8302039248048468779060),(1475,1143997876692230165),(1476,1008889885857849365),(1477,711652309712748565),(1479,9408979012007419445407),(1480,37782326356634788933402641),(1481,572025878663061589),(1482,8265006136211597312054),(1483,3023169),(1484,2150158272886700134584116373004294),(1485,54407528636407517608443956),(1486,1661864000788758560),(1487,1441187619047596064),(1488,3210102801381992759303),(1489,9408979025751449501858),(1490,1148557008100360354),(1491,233651590184968),(1492,140204712902863),(1493,4280131067742616461394),(1494,9335065932723052249140),(1495,2535563671855448907461402672087084),(1496,292766962805800977),(1497,32038969451241120420904964),(1498,11474257655553352679453),(1501,864737861994717205),(1502,105563384447030),(1503,140204712779966),(1505,105563384447028),(1506,28521824273),(1507,12952453172),(1508,139650929770548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561419,get4 s1561419 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561419 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129e0c380590221 0xa1234ec2f510e9 0x5f408546ad8af6 0x1816302861a8f2f) (w 0x2a7a226c44d0a85 0x18e431b887b118e 0xb7c18945438376 0x6140c5873885bf)) (q (w 0x1f8c3ee8090905f 0x2ccc1b940918092 0x1d2243ac461149e 0x81442584550d82) (w 0x21d222ac3eb0852 0x115622a84950922 0x1d2602b81871321 0x189420086cd11f9))) (q (q (w 0x1741ee810f15aa 0x57c0c5809101a6 0x18d402a80b08123 0xf7411780dd11a2) (w 0x1d0c4bc808101b2 0xfac04887510eae 0xa1c024824f02be 0x24605a80311712)) (q (w 0x2c9c104882716cd 0x100614580908163 0x209e0af83eb1355 0x57c18583eb1729) (w 0x18d402a87d290eb 0xf740d083eb11a2 0x97406e851f045e 0x93c07f83dd045e)))) (q (q (q (w 0x125c173887301b2 0x18d6413887502be 0x25823e9c997062d 0x212c44f842b0746) (w 0x1db43e9866f0ce2 0x209407f81a107d6 0xb9c11780dd02be 0x100431a882b0fb6)) (q (w 0x2d4048815f0062 0x1006050875c8123 0xa1c4f4442b8e7e 0x25fc21e8a4e8c6b) (w 0x1c842e2852d0912 0x17dc30185a3116e 0x1cec0558185045e 0x3643a884490e72))) (q (q (w 0xffc04080d301ae 0x10ac135804902be 0x9cc30b87d2887b 0x17dc46181cd05b6) (w 0x8bc1028455091e 0x1ce40558099030a 0x164c1f587510892 0x266135804902be)) (q (w 0x17419d83dd15a9 0x18d421e80990316 0x24401880b502be 0x78a048c031051e) (w 0x35c31740998946 0x2d41478b888157 0x27a2048c0310122 0x2482102c0b5135a))))) (q (q (q (q (w 0x114c296865f1546 0xcec2e285c314c6 0x72c1238646887b 0x18e41398277044e) (w 0x13c5d044498cbe 0x298c154803488ab 0x12841b9844907b2 0x11544398b810bde)) (q (w 0x1743b7833b1246 0x294050809501a6 0x164c04783eb0b5e 0x57c173826b0092) (w 0xe8c0988670806b 0x8bc22a89350fa6 0xd43a887390676 0x9ac02484d907d6))) (q (q (w 0x2e1c147815f05ce 0x24405a828f040a 0x123c48e40358062 0xb6c16a843c8263) (w 0x8162d189f116ba 0x188c1548677061d 0xb940b98a8b087a 0x17411782051716)) (q (w 0x57c04783eb01a6 0x8162c985a30856 0x13045c582e50155 0x81439c8b17091e) (w 0xa1c4f4859302be 0x2d40188035051e 0x2b43b040318122 0x2db43e740358f76)))) (q (q (q (w 0x2ae14c83088123 0x141a05ac5410bb1 0xcec4c2415f91d6 0x11f425a84f4840b) (w 0xb5453581fa8747 0x10f60728b9a8857 0x6ec46388470de5 0x1156432810a8893)) (q (w 0x9140648b3104b1 0x207c05a864a848b 0x12264638a78816b 0x8bc02e81bb1571) (w 0x6ec4d187688947 0x17545c18a848c07 0x14c42b68243061a 0x21ec548825904a6))) (q (q (w 0x18e431b88c70912 0x62c251462f83c6 0x1f3c2d185c68c6b 0x189424b86e70d9a) (w 0x4440ed82a90c42 0x8bc02e83dd05d2 0x18ba0edc18b0c6a 0x1ffc415805d0b1e)) (q (w 0x6ec2c5822f104a 0x171e31c8b2085d3 0x128c17484830892 0x1802174c1bb045e) (w 0x5f43b68483143a 0xba42d184a302d2 0xba611780310c06 0x128e33b8955111d)))))) (q (q (q (q (q (w 0x1b72174c1db05d1 0x1ab459e80f501de 0xaa43bd85c50af2 0xc5c18c82db05da) (w 0x4440e486230cee 0x3be02e822f13ca 0x13d43bd81a71709 0x120c0b4817309f6)) (q (w 0x188c25187ce81eb 0x17407a811101de 0x1f0c3e3822f0906 0x3be01881db05d2) (w 0x18c4019c033039d 0xae439c40f58c22 0x1ce20edc8d5039f 0x3d20edc1db030a))) (q (q (w 0x3d615582b70422 0x84611788d5062e 0x68c0d384511299 0x78c108816909f6) (w 0x112433886390412 0x8bc0ed874f0906 0x1d043a8874b0376 0xc2c149803101de)) (q (w 0x8462aa84e481df 0x112436684531295 0xba6088861d0c4a 0xbec5df44a380ba) (w 0x180614487608aab 0x180e251817f132a 0x123c24b849914d9 0x18be14487bc8c23)))) (q (q (q (w 0x3bc30186358f76 0xf4419f87808c07 0x32431884fb0bda 0x444086864902d2) (w 0x187431c86851076 0x120c02e81bb0892 0xc43f487e50fda 0x17422486548193)) (q (w 0xa243eb87db0906 0x11442f946558062 0x120c27d81a3034e 0x5a414487d70fb6) (w 0x18d401880c90caa 0x42a064c0ef0c06 0xb3444746039072 0x195614487448c6b))) (q (q (w 0x32607780c90e86 0x3be02e83dd15e1 0x21da356c0270839 0x2532379c5a30f62) (w 0x15543d8c47f090e 0xc4c11283168aab 0x12144264225903e 0x85c0fd47ff88fa)) (q (w 0x27841de851883f7 0x209e1ec854e842f 0x1641ef8ba70c41 0x121c5bc4839894e) (w 0x8ac40f483b88fe 0x21d6241876890cb 0x223e15682bd0c95 0x219618988650631))))) (q (q (q (q (w 0x1b541b98531104d 0xac4161864a8dab 0xfc435e86928563 0xecc161c4291002) (w 0xd1a325c84b092e 0x13045d146bd872a 0x7945b348278b46 0x17d40f2c22510ca)) (q (w 0x190e2c58642844b 0x9044d4861d118e 0x9ac14949218192 0x1bba49ac0c9125f) (w 0x13ec4aac1a3034e 0x22d43bd81950746 0x1f0c24186351792 0x3ba45ac7950062))) (q (q (w 0x1f1c308875f02fe 0x186c425887b116a 0x248449a830b1352 0x196c32146118192) (w 0x18d45df87b0916b 0x69c4a646198c32 0x63c1d181a309f6 0x1a7424184d90e76)) (q (w 0x112431a865f0eae 0x1d0413584830526 0x63e018874b0e7e 0x256a34ec8b50e31) (w 0xce419f84250bee 0x964328812d1096 0x156c2b488a50376 0x164c2ea88450dbe)))) (q (q (q (w 0x125c120826b0092 0x15bc19f812c84b3 0x212c24b84290c96 0x229632b8a130ca2) (w 0x26f456780550bdd 0x36406a8271127a 0x9ac0248593114a 0xbbc32b863d0482)) (q (w 0x90432187510376 0x190c328884f04b2 0x3240c7874f0482 0x90434e86110e82) (w 0x96630880c90e82 0xc1c2a287b10415 0x1264461891d0e76 0xc43a5873f091e))) (q (q (w 0x122436143078b46 0x170c29683dd09be 0x24d431a82cd08a6 0x9643ab85a3060e) (w 0x1d0439f818f0e9e 0x892064c0c90c22 0x24c0518105009a 0x3440808224809b)) (q (w 0xb0a082c0930146 0x6ec324418f908e 0x106c1ec8a18844b 0x20041f483f10d26) (w 0x7244f342598852 0x94606882508c23 0x192600e81cd0001 0x90415481bb04a9))))))) (q (q (q (q (q (q (w 0x1a760bd872284ab 0x19dc326c64d03c5 0x43c31086230c7a 0x1f9c04f876c8f63) (w 0x18ec54d48a5811e 0x229406448b58ce6 0x1ec611787b0914b 0x26e43118677009a)) (q (w 0xca443d8aab0316 0x212c24b858f084e 0x412026c09f0ec6 0x139419386cd0cf2) (w 0x40c24b83dd122e 0x125c43d8aab0202 0x190411241058b1e 0xf7431884e50d9a))) (q (q (w 0x28c08287e50bda 0x40c06884970126 0x250a026c04d0202 0x892082c6c10316) (w 0x25ac1a685ed0c62 0x1f94341863700ba 0x125c04980a3020a 0x13645280c9009a)) (q (w 0x1802082c6251371 0x1da4064804d013e 0x136064809f0062 0x1984112c58f11dd) (w 0x125c17384051682 0x6ec56781e2864f 0x9642f7886d05de 0x27c3b14405869a)))) (q (q (q (w 0x952300c0d3064e 0x157434682070cb6 0xa84214825905b6 0x124069858f1096) (w 0x1dbc3ae849704d6 0x1c740b4805d1246 0x10144b541898312 0x34c2c786370d06)) (q (w 0x248c24b826b0092 0x262c4dc420780ba 0x81c425818904b2 0x9ac02480d30b1e) (w 0x174491876f092e 0x1b04423864a8313 0x6242298b450d86 0x124069858f0ede))) (q (q (w 0x28c04f808f04d6 0x32445286010126 0x18f4058404d809a 0xc402687688313) (w 0x192a026c0c9013e 0x81e3df87c90b1e 0x8bc15e82ad0169 0x344405862f10ca)) (q (w 0x1b0433c8847040e 0xf7427286cd0d86 0x27424b87bf0f92 0x1f9c3e3875f02fe) (w 0x2d604780310f86 0x1b0c3608847040d 0x5fc24b83dd09ca 0x1eec069875f013a))))) (q (q (q (q (w 0x1f0c3f387c7016a 0x134064808f0062 0x27602e87b0809b 0x2d633c86410c99) (w 0x1b344b5842309c9 0x8bc04e80b50d1a 0x27602e83dd0316 0x1394082c1050d99)) (q (w 0x27c0268774840f 0xf7452942558192 0x3340ba849900ba 0x1d8a202c75904b3) (w 0x1d7441d8635013a 0x23c3f3876d013e 0x1db2300c4cf013e 0xde42694405880a))) (q (q (w 0x180420244d386ea 0x27c04787e704aa 0x27c01887690192 0x121c37742558192) (w 0x1b1c373854e880b 0x26bc247853d09ca 0x1bcc105852d0602 0x168c3ca85af1116)) (q (w 0x1012300c3dd0f9e 0x5fc300840588fe 0x1f3c2678b530ebe 0x133c12c877a899f) (w 0x1f0c3f387c7009a 0x954064808f0062 0x940108078809b 0x133e1a4871084b3)))) (q (q (q (w 0x6842f486130165 0x18541eb864e8167 0x6140f28a8d09ca 0x17a61f98ada83cb) (w 0x13c213803912b9 0xfcc2144601869a 0x62309c0b301b6 0x2d642e74019803e)) (q (w 0x184c11282b9030a 0x212c43d860101b6 0xf7420384970b1e 0x1ce200fc22f0032) (w 0x7c33786c103ca 0x125c01887510342 0x1d2c3f3874f0caa 0x1d04135808f0062))) (q (q (w 0x7e02680c90eae 0x2cc03981851155 0x6406e80d90102 0x8bc173832715da) (w 0x1ce1ee84970342 0x2d14366865b03e9 0x36e120813b027a 0x1b540fa85410561)) (q (w 0x1b34363865b0dce 0x17dc2fa80db09ca 0xf7424b87510342 0x1e6a06dc0a90482) (w 0x1ce406d80d9039a 0x212c43d83b30bd2 0x1f9c3a784970b1e 0x36e018808f0e96)))))) (q (q (q (q (q (w 0x2d14272813d0e71 0x1d5c24b80db0d82 0x1d2c3f3874f07ba 0x7c3a1808f0062) (w 0x7e02687410192 0x36e17981cb1265 0x4ee39f85550c69 0xc43a5873f0c31)) (q (w 0xf74117811c83cb 0x1ce40e78185023b 0x1ff209dc13b0e8a 0x36440042f389a6) (w 0xb8c11586470bde 0x212c189831905ba 0x139436686c10cf2 0x1ce40548097030a))) (q (q (w 0x164c3a881a1039e 0x1d04183813b0e86 0x23c3f3874f07ba 0xc43a5801f0192) (w 0x114c44a413b809a 0x4ec3a2863503ca 0xc1c39f874107ba 0x32404787e70e9e)) (q (w 0x134018874b003e 0x13602785f4803f 0x32605b80bb0d95 0x2a02034c06900f1) (w 0x6ec382413b81b2 0x1bec047889a839f 0x2a42fa41e58892 0xd1c227422b812e)))) (q (q (q (w 0x28440d3857905bb 0x120c05d811709f6 0xae43b644078fce 0x90417383828aab) (w 0x8ae11582b08c27 0x4dc43a81a31099 0x1fd2158c2a90572 0x2f0a30ac7570522)) (q (w 0xfdc20a46198522 0x1f4415c87608c5f 0x7a40f683088c63 0x112e225853a8c9b) (w 0x170459e8abb0829 0x5fc59886428d97 0xe3c08846d5813e 0x266a1c7c2b9013e))) (q (q (w 0x27041b447118f36 0x1ec623f894c8f37 0x21dc3e0839f0839 0xcdc37b48658b46) (w 0x8ae09d822a912b 0x142a44dc5790829 0xeb2452c1bd067e 0x240a455c47f090e)) (q (w 0x2cf416e48ef82f6 0xd5428c42dd8906 0x11e20e8c54903a2 0x214060490387e2) (w 0xa8430d8a8a9243 0x1a402d87309267 0x203431c878903c6 0x45c2c581bb0892))))) (q (q (q (q (w 0x1f1c04780c90232 0x168c27f828f10ca 0x134c48e40c9845e 0x1f1c215854716a6) (w 0x3243a7805d155e 0xe9c37987ab083e 0x8bc39082a910ee 0x231c42387048193)) (q (w 0x162c0dd81e30c72 0xa1c3a787c700ba 0x8bc06487db0516 0x1c8415488770a5a) (w 0x134e4d889a88193 0x1c160be81bb071d 0xa3c14582350895 0x4c41504235977e))) (q (q (w 0x34c087861b0a8a 0x1c143e382870fb6 0x2efc16d817d00ba 0x4c6455876d0fda) (w 0x101c08b85a31565 0xb72203c7e70906 0xc8427d480d8af2 0x24d62e284ff0643)) (q (w 0x10540d383210739 0x120c49a857905ba 0x2aec2bc844e8643 0x99405f8b250b8a) (w 0x250e11686f4926b 0x256e1168671061d 0x2576117884303c5 0x20324bcc4831269)))) (q (q (q (w 0x203624184ff034e 0x4324c0c3850665 0x12f45d44997811e 0x268e32989a89337) (w 0x2e7a110c88f0441 0x8924d5c22105c6 0xbd406b886d0ece 0xbae1758b9e844b)) (q (w 0x10923b3c17f10b9 0x8e2194c3290656 0x226c2e242398406 0x73c2bc8aac8657) (w 0x94a0e7c84703ca 0x7d209ec13f027a 0xcfc51e413f8486 0x17a44e241e580aa))) (q (q (w 0x11641b9864b0652 0x2d141d981e508d2 0x21ec555884b0652 0x23ac5b3813e8487) (w 0x4fe56f820914e6 0x153a212c34b0585 0x1bca234c51d0a3e 0x24741808545126e)) (q (w 0x223a42ec5a31636 0x23c321489b8bea 0x223e405888e926f 0x88245fc8bf0ead) (w 0x8860be87971016 0x109a35dc2310d75 0x7dc16b4425884a 0x78c02a80649017)))))))) (q (q (q (q (q (q (q (w 0x18ec373813e80cb 0x19cc33a864f118e 0xc6424a84910ce2 0x4fe11783dd023a) (w 0x1f02327c09d09b5 0x196c0e740c98192 0x73e2c586cd0d86 0xfcc09384590885)) (q (w 0x2b7c2f785cd11d6 0x191c18b860103ca 0x19e442589150dce 0x1b1c2a082bd055a) (w 0x47436686c10d8a 0xf740c284e50422 0x49e11780dd092e 0x230c29e848f0421))) (q (q (w 0x1392108c5a30bc2 0x125c1ee8b45027a 0x284c3648242827b 0x194432b86590d12) (w 0x8aa121c4970b1e 0x190c366866701b6 0x904121813d03ea 0xcc15b8802827b)) (q (w 0x78c49e831905c2 0xbac32081bb062e 0x140c0f140338cf2 0xf741178a3d15be) (w 0x8ae37386890c7a 0x34c121c10f0c42 0x2312156c18b00ba 0x8bc11582110cea)))) (q (q (q (w 0x17415687e307ba 0x842156c2870316 0xc1c0c284e50f32 0x1d5c39c83dd045e) (w 0x10aa156c01f055a 0x171416782f316a6 0x4c42d186f30f82 0x1eac3a7882b050e)) (q (w 0xc2c20f801f055a 0x32411a88aa8263 0x1c72064c5a30616 0x8420c6c185031a) (w 0x1a40c683dd045e 0x464199844b16ee 0xde405b80bb022e 0x13fc43286cb11be))) (q (q (w 0x107c43b86f30f82 0x3242d1828f0616 0x8bc599813e80d3 0x19b40c282b907ba) (w 0x2400786ef1076 0x11fc24382350026 0x684147830b08a6 0x202c034413f81fe)) (q (w 0x32409f86f30b8a 0x1a6147830b0b46 0x61415c81f90631 0x90411787750193) (w 0x1a441587cf0fc6 0x1a6098828f0516 0x150c06c80d500c9 0x89412080730706))))) (q (q (q (q (w 0x1d8406e82e7064e 0x6ec092822f0342 0x49c24b858f0b16 0x163c0dd858b024a) (w 0x19607f81a1092e 0x1943e481270ebd 0x7c14580ff0342 0x1ce2032c0690062)) (q (w 0x1d82039c751024e 0x8bc57787dd024e 0xa1c02480730092 0x1960348065051e) (w 0x1ce17380d31321 0x17403982870fb5 0x1db400f874f02fa 0xae43094073845e))) (q (q (w 0xa3c14587c70fb6 0x194117876d00e6 0x238c178406580d2 0x1ce0be876c80d3) (w 0x24f41b08a0f029d 0xf7431c86850dc6 0x36637d85ea81ab 0x4f45de41258572)) (q (w 0x6ec2c787ef0fca 0x1fd442e877e824f 0xb0c325848f0932 0x187430d88471096) (w 0x1e6c087833f0696 0x1f442c980d315aa 0xf740bf805d050e 0x1e743f787630e8a)))) (q (q (q (w 0x19400f828d0fca 0xcfc1a5818e8263 0x139448b891b0d86 0x230c108848f03ae) (w 0x212c13b827905b6 0x4f61ee8593109e 0x7d4321814109cd 0x90409e86510d82)) (q (w 0x46403f413d87ba 0x1bcc432823911be 0x121c39081a710ee 0x1c9c5a9885d098e) (w 0x5a40b781830efe 0x73a08cc2910f3a 0x121c39084e50552 0x1dfc42e84c7091e))) (q (q (w 0x1fd408c813d01ae 0x1fbc3b183dd024e 0x6843de87d10f3a 0x3fc147828b0522) (w 0x7a08cc0650262 0x4643f6828d0522 0x101c00f406580ca 0x19420f87e712f2)) (q (w 0x49e4bc87e68233 0x1752098c4a90449 0x2bea09ec59f05de 0xf74234413f8676) (w 0x2342618b788307 0x204c4d981a507ea 0x63604780a7013e 0x3b43a8809f0edd)))))) (q (q (q (q (q (w 0x6341458750831f 0x207414387c9031e 0x15420c6c8310fba 0x147424486e3045e) (w 0x63e14487ef0a3e 0xcec0968573119d 0x63c3ee41a58376 0x73e14387c8831f)) (q (w 0x6363ee818d031e 0x3c00480130cd9 0x75e1fa8432831f 0x1eb20fcc28b0fb9) (w 0xa1c3f787c9045e 0x120c40980a10512 0x8d627a82118ede 0x10e437680c515a1))) (q (q (w 0x17411783bd0aa2 0xa2410887ef09e2 0x8d40b4851f0a3a 0x1f7440e81f90ea2) (w 0x8d619d8aa48423 0x1c4c42a88a1039d 0x3e43c582ed0ba6 0x148c28e83510872)) (q (w 0xa243f7882d0a3e 0x148c28e8964839f 0x11c43b742398aca 0x75c4098239055b) (w 0x160c41681cf06a2 0x20740c68211105a 0x11ec52e41cf8fba 0x2b743368b3d068a)))) (q (q (q (w 0xfd44d981d706a6 0x1b4c11a42118f5e 0x148c28e85b30e0e 0x204c41682ad0b0a) (w 0x1f7440e80f30422 0x12140c740f3839e 0x2d8c0c7421188fa 0x10d41968579031f)) (q (w 0x15e41fd818e8473 0xd2402e879a831f 0x8e4062818f0866 0x13c427a83d102d2) (w 0x1d440e780f30422 0x1762079c81d03f2 0x1fbc0b982ed045e 0x1e2c3a8851f0512))) (q (q (w 0x7e4079848f0976 0x3ce3ee881d031a 0x20920c7c8471531 0x2b120e7c751148e) (w 0x2cf43c5845302ea 0x19b406280f9091e 0x27bc07d84370866 0x29c0d240fb87ea)) (q (w 0x148402e80fb1026 0x147410240fb8f92 0x204c2c683dd0a42 0x127c3c580f91366) (w 0x8161a487c9091e 0xf74272897d0305 0xa243f74205840a 0x73c07d82050316))))) (q (q (q (q (w 0x7e43a880f3104a 0x3ce3ee881d031a 0x32207dc1cb0f19 0x2b44a4418d845e) (w 0x7e6235898c839f 0x81617281731699 0x9e2108c52f0aa1 0x24c05180fb1496)) (q (w 0xcfc44142398482 0x43432b8a4b1426 0xacc32382390c86 0x17406d80e9058a) (w 0x8e62c882410376 0x232a156c59111c9 0x1f020dcc1b9067a 0xb0e23e85a506f2))) (q (q (w 0x2caa167c0c50219 0x6c42c042eb8676 0x5cc38f42f1835e 0x5c439342f3830e) (w 0x1f12179c2f30efe 0x2802183c7c30062 0xc9e1fa8b0f0182 0x1744de820f03c5)) (q (w 0x144c2c0420f8376 0x14b42fc433d8866 0x227c42385c90812 0x227c42382ea880f) (w 0x15e02b8aa085d7 0x2132215c0310f45 0x1462221cac70062 0x2c2222cc4330afa)))) (q (q (q (w 0x3c0098385065e 0x11a61f18089109a 0x1702263c4b716bd 0x157c59d451d94a2) (w 0xb0416481e68a43 0x16e42ad85bc8a47 0x126c29f85d68a87 0xc4c30b88f48937)) (q (w 0x2a122afc2e71202 0x230a2cfc2bf055e 0xb145bd45b38972 0xe2c10088c08b73) (w 0xb2a0eec55703ba 0x8a44608473045e 0x15fc21941dd83ba 0xcc419984328403))) (q (q (w 0xe2e32d868c8597 0x1a622e6c2b90029 0x174e16d82e70b66 0x174c117833b0da1) (w 0x2c7a2e9cb350d2e 0x131c2e9867f08d2 0x2abc02d86e9032e 0x8bc34b82c30b9a)) (q (w 0x173614586b5166a 0x174e17385970a55 0x17942bc85150865 0x11ac00a45eb8bc6) (w 0x18062978ade8bf3 0xb1c07446138dce 0x192e15c88d48c2f 0x10a440083f10d25))))))) (q (q (q (q (q (q (w 0x1b0429a884b0766 0x165c2c78b4510b2 0x2cd440b43b387ba 0x6942b789f48da3) (w 0x132426186ee8e3f 0x8541e885a08f17 0x20242e987cf11d2 0x14bc2bc80d70ef6)) (q (w 0x186411780ff11ee 0x28b210ac3f50f8a 0x20240b685a111ce 0x1e9a3c6c52f0ebe) (w 0x1bec06a47998062 0x1e8c3d582a90676 0xbc41fa85cd0a76 0x8bc59a87b50b46))) (q (q (w 0x1b7434a81b103d6 0x44003800d051e 0x4414586b483d7 0x1d722e6c00d000e) (w 0x90417383830572 0x8bc2e6828f0dba 0x1ee4008800d000e 0x1c008869503d6)) (q (w 0xaec18841eb801a 0xc408c867e8b9b 0xa3c36e8b350f6a 0x1a5439f81eb0f4e) (w 0x7ae00680070022 0x1eb62d183f505e1 0x1bc2255c8930955 0x12e448e4803809e)))) (q (q (q (w 0x21761f184f29017 0x224e27a83970709 0x150a450c22f0ba5 0xcdc281841d08a6) (w 0x22ae1fd83848a07 0x2ada0b2c3c902c9 0x2e740a748c5891e 0x25ac1378316829f)) (q (w 0x2c12137c18b045e 0x4428c83511156 0x6c40d6800d000e 0x53e117814e9157) (w 0x6b428c834904dd 0x9be18581eb0362 0xc2c0f5818b029d 0x25820a7c26f0a7a))) (q (q (w 0x291c3ca426f88a6 0x232e18581eb166a 0x1ee417380330b9d 0x8bc52387ad0dba) (w 0x1c00888cb0f6a 0x7ac0c587af001a 0x1de2019c41f0616 0xb9c17686b5157a)) (q (w 0x3400381af0022 0x12a467c2db035a 0x279455c803b037e 0x29c02e822f09b6) (w 0xa1c07c86dd0f06 0x1c0d78011050a 0x62c3d781ad001a 0x1e8c16d830b03d6))))) (q (q (q (q (w 0xce1ee814f0066 0x133446188cb0f69 0xcc35a82e50ef2 0x4420f88cf0f72) (w 0x53c16d800d000e 0x125423080008067 0x643e5808101a2 0x252c2728141013a)) (q (w 0x1b1c18c8111021e 0x8bc11586750c42 0x1e7c01987a700ba 0x7ac0c583dd0f5e) (w 0xa243ce40198616 0x1c00886b50032 0x1ddc28c4033801a 0xf740d881ad0097))) (q (q (w 0x1b8c3498531013b 0x211c1f883490696 0x109421484271002 0xcc2c987af0f3e) (w 0x50608c842a81a3 0xef44b483c9137d 0x274374834906b2 0x14bc2ab821f0462)) (q (w 0x1c00881410f6a 0x1a2420f83dd001a 0x13940b486af0dce 0x53e42586c107ba) (w 0x141c42386e30139 0xcfc08c87b50a5e 0x15742b7867f0692 0x10a4420842701a2)))) (q (q (q (w 0x340038011029e 0x5204ec0330b26 0x1cfa068c6dd0c2e 0x274069814f8522) (w 0x27600c879d0066 0x643ce828d0f29 0xcec206875c837f 0x6fc2c583dd0f46)) (q (w 0x190c1c58780850b 0x10545758337011e 0x30420c438b87ea 0x22a43da8487068e) (w 0x114c26f86c310aa 0xfd417885950716 0x1a6c1ee80ff050a 0x6fc120824f013a))) (q (q (w 0x3400380110066 0x27600c879d029e 0x3a40a7c2c70eb9 0x1e743da828d0dba) (w 0x3400880070032 0x1eb40a087a6837f 0x904243838a850b 0xa341e386dd1156)) (q (w 0xfd414884330d7e 0xa143dc84970d36 0x340038011037e 0x643ce83dd03e2) (w 0x6fe04e848f0066 0x227c142c0a70e3d 0x29fc52386850dba 0x1afc00680070022)))))) (q (q (q (q (q (w 0x1c3d1879d0522 0xf7424b800d0022 0x2760df809d0032 0x1b8c2ab81d906d5) (w 0x4fc2ff852f0d0a 0x6fc3d1833b07ba 0x1afc0658a4083b3 0x4453782910f06)) (q (w 0x543cc800d000e 0x2743dc81d90f6a 0xcec01980190f3a 0x1e8c00680070022) (w 0x158c2844015837e 0x62c1178ab88033 0xa14464896c8067 0x53c493409d8376))) (q (q (w 0x1d720a7c58b0376 0x12e44d941bf813e 0x4344d480c50d36 0x1ebc3cf82390f72) (w 0x19fc02e80150f56 0x340088007013a 0x19644278623037e 0xc843da814f0ca2)) (q (w 0x27433f80150f56 0xa4435f82890d6a 0x44003828d0dba 0x654505414f801a) (w 0x7661cb84f4837f 0x16a40ab88931415 0x217c2ef84350612 0x7c425c85e5050e)))) (q (q (q (w 0x15bc448423983ee 0xcec4b387f70d0a 0x9a40478afd0f46 0x6ac0d782a90582) (w 0x3400380110d2a 0xbc62c181eb00ba 0x1ee446785970a56 0x14bc59a87950472)) (q (w 0x1a5411780150f56 0x340038011029e 0xc5c0b484fa8473 0x1a34374867907c6) (w 0xcec20089671072 0x4434a822f03d6 0x1eac242800d000e 0x49c060438b802a))) (q (q (w 0x233c1c5867f0e2a 0x1ed4455880b0f72 0xd2428a83510472 0x53c0f580ff0d2a) (w 0x1c00880150f56 0x10044d24127801a 0xfa422981690b12 0x13c427c87a3018a)) (q (w 0x12dc0eb84390866 0x8e60f8854b13c2 0xe140ab8485171d 0x151450f82810ffa) (w 0xb0c11c85b30972 0x6c428c81eb03ee 0x12e44f041f7835a 0x1d7211cc4f509f6))))) (q (q (q (q (w 0xe160b483190582 0x191c1348a4b132d 0x114c2de866b0552 0x1ad40e583850472) (w 0x7c40d581af050e 0x543d587af0f3e 0x2cd43ca85830a5e 0x1b8c42a86250cf2)) (q (w 0x19041138ab513ce 0x8bc29e82110dda 0x3400380110d2a 0x1ed40a781eb00ba) (w 0x6b4093851903ee 0x53c00a87ab0362 0x1cac4428210824f 0x8843ae41ab845e))) (q (q (w 0x279c06981cb039a 0x19e431286410d6a 0x8443ca86ed050e 0x1ebc3cf822f166a) (w 0x14f409387a703d6 0x1c008814f0d2a 0x5043da41af801a 0x6be09387a7035e)) (q (w 0x13e4229897b0709 0x2cd43ca82f109e2 0x1ed4117852f0b06 0xd641de8141078a) (w 0x1e9c0d785190692 0x1eac0d881ad024e 0x1c0088695002a 0x13d2003c14f001a)))) (q (q (q (w 0xf54378400d88f6 0x8cc0c383188023 0x49e25d8432802b 0xb2a0a0c0e711c1) (w 0x5b45bc414f800e 0xe040a784bb0f06 0x6b6003837706f6 0x1c1998331086d)) (q (w 0x5e44a6887f035f 0xe040d683ad0316 0x107c003837706f6 0x6c625c8432835b) (w 0x7c600383330662 0x9340f6829b0a75 0x133413f80fd051e 0xcd42c08433086e))) (q (q (w 0x168c00383330662 0x7de57f831683db 0x123c4a282c116f1 0x1a5c1d685f90866) (w 0x7c40d683330662 0xddc1c0837b03da 0x133416541ed800e 0xb943c180070443)) (q (w 0xa1c35a423983da 0x14bc45342398472 0x243427086c310aa 0x19fc0038333065e) (w 0x123c07686bf0bfa 0xccc1988433086e 0xdec0f883ad035a 0x1b74003838106ee))))))))) (q (q (q (q (q (q (q (q (w 0x8843c141f18472 0x1c0f886b505ca 0xb6c46141f183da 0x8860f8869703da) (w 0x133407e827f0b01 0x1c19983350442 0x3fc0f886970b46 0x1c1998331086e)) (q (w 0x1e0c17286b48443 0x7b416d8a650516 0x1afa0f6c1f10d2e 0x14620f6c1ed0442) (w 0x19cc29e863b0c22 0xcd411783170bb2 0x10cc24780070662 0xccc198878305da))) (q (q (w 0x7b434c81ad000e 0x7c407c843683e3 0x7c600383330662 0x17643a3853d06c5) (w 0x19bc0038331066a 0x10ea110c2e7062e 0x187c110848f0d3e 0xcc411783170ce6)) (q (w 0xb9c0d680070666 0x7c435a81ed0d32 0x886236853883e3 0x3b435a8b07129d) (w 0xccc1988437018a 0x25340f68699035a 0xe041bd837703e2 0x53e0a7848f000e)))) (q (q (q (w 0x53c176887f086d 0x7b434c81f1129a 0xddc1bd83310702 0x53e20f80070666) (w 0x3b443f82f50d69 0x24da0d6c1af083e 0x19fc31c8419118e 0x90402e809d137a)) (q (w 0xa2453d41af8d6a 0xdec1bb8381029e 0x1b545bc41ed800e 0x6bc0938271075a) (w 0x1ad417a82410f06 0xddc197838103da 0xcc40d686bf0666 0x1b72093c00706f6))) (q (q (w 0x53c53d8127051a 0x1c1bb838106f6 0x16544788518824f 0xcd42eb85d50a7a) (w 0x6b600383330662 0xa3413b82410db9 0x3140d687190cce 0x29ec1998331086e)) (q (w 0x1ad42c88127029e 0xe041bb837b03da 0x123c1654127800e 0x10da093c007024e) (w 0xa2416584cd01fa 0x29ec07f83330662 0xddc1c0837b029e 0x49e0938699000e))))) (q (q (q (q (w 0x25320d6c62511dd 0x53c53d81270522 0x1c1bb838106f6 0x11ac57e841a824f) (w 0x20c29141af88a6 0x9e413b80fb0396 0x6dc0de856b0b2e 0x22a42a185210b76)) (q (w 0x213c297858313c6 0x26a430e861b10aa 0xa1c35a859301a6 0x114c34b808f15fa) (w 0x19b420a844f0832 0xccc05e86bf064a 0xdec0938ac7065e 0x20e003838106ee))) (q (q (w 0x122c4a589c30835 0x1a5c0bf85af035e 0x1afc02e8b790232 0x2b1c1978333017a) (w 0xdec04183ad024e 0x20e003838106ee 0x259205ec3eb1391 0x11c45bc41af8b0a)) (q (w 0x14bc1f581af03db 0x20c33f84430d2e 0xddc1bd8127158e 0x100a0f8c0070702) (w 0x141c36b88d903da 0x14bc19d81f10ad2 0x1a5c2c28ac707d6 0xddc1c081270886)))) (q (q (q (w 0x20c33f800706f6 0x1a5c3528b788107 0x49c56383eb0062 0x1c1c0837706f6) (w 0x3420f6c0830dba 0x46434b40838106 0x2b1c0f6867f0106 0xe041bb837b024e)) (q (w 0x12dc58c4083800e 0x49e2588b1881a3 0x7b608785270221 0x3ec1b983f10b35) (w 0x7c60e685930bee 0x15ac2b4855b1755 0x1b7c50680008473 0x20a13fc26b0092))) (q (q (w 0x21542a1429b8012 0x295a178c67105db 0x5f4192c54311fe 0x298420c43338582) (w 0x16c4564335811a 0x19c40c08a5686ef 0xb1c12b88c70c2a 0x107441a808f0b0e)) (q (w 0x13a45418395034e 0xb1c5574257897e 0x13d4241883506f7 0x1cdc510805b04ae) (w 0xf8c54142578482 0x95c3f1438187c2 0x3fc147828b0f9e 0x91212bc3810eea)))))) (q (q (q (q (q (w 0x1f3a122c0930376 0x5f43ba4385851e 0x26740f1438b8fea 0xf1e2fa89aa875b) (w 0xeb21c5c28d0715 0x208c069822f00ba 0x1f8c0d9833507ea 0x1fd41c5828704ce)) (q (w 0xccc3ba438b851a 0xe2c3ab43c988a6 0xe1640c87cf070a 0x27c16389a304b5) (w 0x1f9c41a85870eea 0x6cc19a83f51046 0x9c0e3425b8482 0xe3a013c24f04b6))) (q (q (w 0xa243fa877502fa 0x6cc02e80270fc6 0x5fc4c940278eae 0x1742298775013e) (w 0x9c415875707ba 0x96e12084d2804f 0x71c1c5c02b0d59 0x20d2013c24f004e)) (q (w 0x196032838f966a 0x1920e3c24f038d 0x10641fa882309b2 0x71c01587f50176) (w 0xe2c0e3402b8522 0xac415848300cb 0x12fc12b84f8838f 0x194240847b1506)))) (q (q (q (w 0x213c14e87910322 0x161c15d89270ca2 0x6cc12081c7106a 0xac41582910fea) (w 0x95e14587e280cb 0x2014338822f0b99 0x1f44938791118e 0x208c2c382bb07ea)) (q (w 0x9ac0e38065106a 0x1fd4015882b04ae 0xe140d980270522 0x26744de40279032) (w 0xd444ef402b80ba 0x1ec0ac807e80cb 0x27c163825280ff 0x71e1fc8b0a82b3))) (q (q (w 0x94e16081810631 0x2c038805f00f5 0xc9c3fd819d0406 0x172447685a705ae) (w 0x2c3c55d84830b82 0xb741d0839506ea 0x10d425d84371612 0xcb2005c3f50642)) (q (w 0xfcc48140718962 0x211c285868f037a 0xfe405c841684af 0x49619b81248173) (w 0xb5e17386fd0a35 0x287a168c17705a1 0x178c2ef82810a2a 0xa042f243198972))))) (q (q (q (q (w 0x15e435481b10a2a 0xc9218cc4b90632 0x2dbc52143279012 0xdd41be848a870b) (w 0xfc61cb86ee86fb 0x156419b88bd0831 0x1bac42386c90a0e 0x160c1ff8adf0dc6)) (q (w 0x100627e857d0a5e 0x114c23588bd082d 0x100430c440d87fe 0x45c3c6440187ba) (w 0x20dc2b68ae08837 0x13ec3af880902d2 0x120420d841d072a 0x1bbc11782e50b26))) (q (q (w 0x12f410a877b11ee 0x1f141fb80ff0982 0x14bc2c1861907ea 0x215440485b4842b) (w 0x106e29785830e26 0x165c45c828b0f75 0x8543e785970836 0x255210ac619091e)) (q (w 0x64424186a10746 0x20241d285fa8747 0xe9607f861911ee 0x174a215c8fb0f99) (w 0xbb4371443b9012 0x23a41e88adf1012 0xbb6297843b0f9e 0x3fc47b83a30f9a)))) (q (q (q (w 0x23da1d1c619045e 0x186411780ff05da 0xf8c1f086ee85db 0x4541de84388877) (w 0x113e25b81a309e2 0x22a42fd843f03b9 0x215431e86e70e32 0x9cc32f86630cce)) (q (w 0x174c157852f0b2e 0x8bc031853f0a82 0xb20eec59105ce 0x464183402d822e) (w 0xb2230c7c5087f 0xe9c1cc84fb0236 0x17142e081c3073e 0x1c8c11688d2805b))) (q (q (w 0x13c40b48197091e 0x1f3c173859509f6 0xb0c377802d0b46 0xa2c3dd8461089e) (w 0xd9208dc7cd0c32 0x21ec48a81c9099e 0x16c33786731592 0x8bc39182d102ee)) (q (w 0xcec08d83d10876 0x1f43bd8b0f0f86 0x164430c82e70af2 0x1bbc01685a30f9e) (w 0x1eec230844f0586 0x10e2016c7cd0516 0x1f625b811506a2 0x16c3bd880515f1))))))) (q (q (q (q (q (q (w 0x50440584590302 0xef41e0822f0e46 0x12dc03e84f9098e 0x120c5d683070ebe) (w 0x1f341458619005a 0x1f6172878c805b 0x65c39188091721 0xbb43bd82e502d2)) (q (w 0x186407f88f7005a 0x1fe45cb82d08237 0x8bc03e802c8387 0x23dc176877b0236) (w 0x114c01680ff0c32 0xbc617882528237 0x20fc1d3c87d1151 0xc9c46e448b8b2e))) (q (q (w 0x13643af847102d2 0x1f3c2e988f6892b 0x8541a286ef062a 0x107411782c107ee) (w 0x3fc30c8b3d0176 0x8563af811b005a 0x1b4c283856f035d 0x160c2cb88a90e0e)) (q (w 0x1f0c238852f0676 0x133e3af802d042a 0x2243e283770e45 0x13ec25984b907a2) (w 0x11c426787cf09ea 0x1d7c10a87c3092a 0xb6016852f0236 0x46e1cc81c31115)))) (q (q (q (w 0x2024570856d0549 0xc1a10ac5830a5e 0x45c10a87cd10ca 0x164c06b811b09f6) (w 0x1f1407f88f705ca 0x13ea08dc1770f9e 0x186210ac1970876 0x46e10a87230236)) (q (w 0x14bc1f58239035d 0x1f343e187c5035f 0x46c2298bad0902 0x12e425e877b0dde) (w 0x46e3e784c10966 0x107c3e183070855 0x1f342c183a48473 0x123c11c848306ef))) (q (q (w 0xdda1d2c4530236 0xe943e284b7175a 0xdde08d848f08a6 0x17ea1d2c8ad0f85) (w 0x123c30c85970836 0x2eba20dc8f90236 0x174c29f82af057e 0x1644173822f00c6)) (q (w 0x69c2d286ee8857 0x45c27d81a309fe 0x106c3e683770fce 0x1a42ce8832834f) (w 0x21ec42388b9027a 0x19bc33885410a7e 0x1c8c0bb82d10bb2 0x1bbc10a877b070e))))) (q (q (q (q (w 0x162416184b70976 0x8bc0d387c3060e 0x18643dd82e70b22 0xddc20d87cd0516) (w 0x1f243df848f0236 0x15e408a843480d3 0x13c427a830709fe 0x11c4178411b80d2)) (q (w 0x46c3e6852f1012 0x65c391875f0466 0x1a459784f50f7a 0x8bc03e411b8f86) (w 0x1dec30c88f7092a 0x3fc3e6852f05da 0x1f608d84530f86 0x57436e83fd00c9))) (q (q (w 0x46c03e8bad060e 0x1f9a016c069005a 0x168203ec4830be2 0xf443bd880905ca) (w 0x46e27a84f10322 0x1d7c193816d0ef5 0x14bc08d84530746 0x1864117807d0f9a)) (q (w 0xb414587bb00d2 0x3ac07186dc805b 0x1f6238875e80d3 0x11402186e70095) (w 0x10a429786dd0d5e 0x1f341f4857d07f2 0x31408c8ad907ba 0x126407087bb0b26)))) (q (q (q (w 0x10f43bd80690f8a 0xd62022c02d0f8e 0xb4001804b86fa 0x38e24b83b281c3) (w 0x46e28c82830bc1 0x10a440488990f79 0x158442a884b0a86 0x153c44386e30dc2)) (q (w 0x38c3e7811b0a7a 0x1f342c1852f01c2 0x15e41f4857d0232 0x1efc4ed84190f8a) (w 0x11400b80c50f92 0x114c01687c707ba 0x1b8c2b48b0081c3 0x14bc2c1854f110e))) (q (q (w 0x146424c84008237 0x179c0b082830ef6 0x29241f28447088a 0x103c0128021068a) (w 0x5c2c180e30f9e 0x1efc3e480c5008a 0x14f429789fb0e46 0xcdc08c87cd0236)) (q (w 0x1f1c1ee845301c2 0x1f1408c837d005a 0x1f1408c804b005a 0x12e0228003005a) (w 0x179c3e7849f0915 0x1f342c0824d053e 0x10c4524847f088e 0x114c28983510a2a)))))) (q (q (q (q (q (w 0x21ac271411b8f76 0x1ef43af818502bb 0x10b43e782f50522 0x10cc24784451492) (w 0x39c3dd877b0236 0x384207804b01da 0x11400280c508a6 0x1601687c707ba)) (q (w 0x38c025c46b0ebd 0x160c00b87c90f7e 0x1a0c2b18b2881c3 0x14641a48361130a) (w 0x1f3c2a285e10506 0x1bbc2c1852f01c2 0x1f1419b83450f9a 0x15e41f4857d07ee))) (q (q (w 0x105c575841d08c2 0x1f1c02283dd000a 0x1f32002c0c5005a 0x193422540458232) (w 0xa4c3e6828b10f2 0x1604289843681c3 0x1bba071c27d0502 0x1bcc390847f0266)) (q (w 0x38c07082f90636 0xfd43e685a30f2a 0x1bbc24386ca81c3 0x3844618bbf0986) (w 0x3863e685a307ea 0x11607080450f89 0x24744d784cd0155 0xb418c82928157)))) (q (q (q (w 0x3863e68045060e 0x247429e83dd0e05 0xaa44c740e38f9a 0x1e2c27087210d9a) (w 0x11418380e3091e 0x5e411782db0f9a 0x1f1c3de83050ef6 0x2ac39040e381c2)) (q (w 0x1dea055c78b0bba 0x1c0c21c817901ce 0x8bc14983dd0a2a 0x14f402283070f7a) (w 0x38c05587cd123a 0x3843e38045060e 0x1e542d1820b08a6 0x1fec39040ab8f9a))) (q (q (w 0x24ac18187fd0f16 0x11418380ab03e6 0x2dbc53440ab8f9a 0x1d040ba84530b12) (w 0x1dec14882db0f86 0x82c17d87bb14de 0x11418385a305fa 0x3863e680ab0f2a)) (q (w 0x2eb418e83c109f1 0x1e2c48e80e10f8e 0xbf4169820b0e42 0x168c3ca80ab05f2) (w 0x2ae3e68045060e 0x1e2c39087950599 0x11418380ab1186 0x4743de40e18f9a))))) (q (q (q (q (w 0x1e2c39082a9091e 0x3843de81791186 0x16cc3e38a650ef6 0x1f3402283070156) (w 0x2ae5cb8550808b 0x3863e6841f087d 0xb2a071c4cb01f9 0x3b643080f701e2)) (q (w 0x2dbc232895f1295 0x1d7c0bf805d01fe 0x3141a4879a81e3 0x3de1fa89b30866) (w 0x123c10389071235 0xfd402e83dd01ee 0x1f0c07087c501ef 0x3c63af817f01e2))) (q (q (w 0x1603480bb0009 0x3843e280f10e82 0x2dc1ab86dc8237 0x14342028aeb167a) (w 0x1d041fa811b086e 0x3843e287cd01e2 0x46e1ee814a81c3 0x79429888031479)) (q (w 0x14fc48a833b11a2 0x139c381897f0d8a 0x1f0c23283dd045e 0xa443de818501c2) (w 0x1f243af80f10e82 0xa4a022c0450f9e 0xe12070c0e701f2 0x24843f340f188a6)))) (q (q (q (w 0x295a005cb0f0016 0xbac33b852d0fbe 0x1624088861d0c46 0x1f0c19d80f116de) (w 0x1d7a07cc74100ba 0x3e63a080f902fa 0x2eb43af84c70d39 0x5c4391411d82d2)) (q (w 0x13ec25d843b0ef6 0xb0c0b4811d09ea 0xf44569877a823b 0x58627a84fb0976) (w 0x1c8c3bd83df15a5 0x2f1c0b0819b032a 0x1f0c19d811d01e2 0x7c3e2805d0016))) (q (q (w 0x1143e3802d0e82 0x3e43de40f18f9a 0x7c3e2800b01e2 0x1f3402287c7005a) (w 0x13ec258843a808b 0x11c419940f189ea 0x20244a989dc81f3 0x16a421d411d8ebe)) (q (w 0x32c4f9871882c3 0x123c3bd883f02d6 0x1aa421a88b30f9e 0x2bac59e808f1242) (w 0x1d7c23887c307ea 0x114c0168741008a 0x5e6016874100ba 0xf7c27c819b0e45)))))))) (q (q (q (q (q (w 0x11ec21d41a787a2 0x66c3e180f109f2 0x8c44588723144a 0x14bc45488d70e0e) (w 0x1d0402285970b06 0x3c60d3875f005a 0x5862ef816109f1 0x12043e18b6f0179)) (q (w 0x1bbc21d84fb0417 0x12e425e84b30f8a 0x1d043e7819b02c2 0x7c45584161805a) (w 0xcfc28081b707e6 0xeb4434861b0696 0x15c1c3879b15aa 0x12cc3bd86ef02e2))) (q (q (w 0x1efc24784bd0982 0x34c2c9805d0f92 0xef41b140578b06 0xe5c0b883e710a2) (w 0x15dc27c84f50ef6 0x177c16d831d05fe 0x11406980570bca 0xb43a087cf00ba)) (q (w 0x15e0b087230462 0x13e427a83bd07e1 0x217c2d48433063a 0x7c625c85e50bbe) (w 0x7c41ef80570f89 0x15e3e781610e46 0x1bb431288ef0ebd 0x34c1ef82310aa6)))) (q (q (q (w 0x11401687410a5e 0x114c23d83a482c3 0x66c27c84f50876 0x114c24083a4842b) (w 0x12cc21d86ef09f6 0x1bba126c19b042a 0x69c27d84b30416 0x1c8c0cd824d07a2)) (q (w 0x1d0402e854502c2 0x5c456a4161805a 0x1a1c56f417187be 0x9360b989108417) (w 0xa243dd817901e1 0x2f1c0bc848a81e3 0x12ec3bd848f008a 0x15e428a81b082f3))) (q (q (w 0xa0e18e84f884fb 0x25c421d839707cd 0x151428a84f509f2 0x12e413e85e3063a) (w 0x215445441f183e2 0x165c5a286c3053f 0x229421242cb808a 0x212c214855d0ade)) (q (w 0x1efc36186c1108e 0xb4e06985930f92 0xcfc0f282570d09 0xd2c2b5856f152e) (w 0x109c4388429039a 0x34c2c9884b1562 0x2afc36d8a8884af 0x95c34186e112d2))))) (q (q (q (q (w 0x1efc02e85830a5e 0x119c22b80450f92 0xb4c02285cb09be 0x2f1c148874107ba) (w 0xbae12380fa85a7 0x2dbc42d856b1619 0xbb62c2875f08d6 0x7341a183410de1)) (q (w 0x12745608a41134a 0x12ba17cc17f0196 0x221c1f683d707b6 0x17942ca853d128e) (w 0xbe43bd82ff0bc6 0x25d44bb848f109e 0x1efc29782ed12e6 0x11ac20f85cb0f92))) (q (q (w 0x16143af817f178e 0xa443a08b6f008a 0x1812176c1f10f8e 0x15cc4d380cf039a) (w 0x32c44b42f98aca 0x180c4a542fb818a 0xbfe2d48a3085fb 0x23408f878b12e2)) (q (w 0xc0e1fa80450b5e 0xbec181808f05f9 0x107c2e582ed0f86 0x5fc5e3804508d6) (w 0x1f1c3af82910e82 0x2dbc4d242ed83e2 0x1f143e1858507d6 0x14f40b042fb8e82)))) (q (q (q (w 0xbb43e285cb00ae 0x187202bc7c7178e 0x47c0478767053e 0x22642bc85950b52) (w 0x34c0bf82fb05a6 0x11ac1488bc70e82 0xbb43e2805709b2 0x15e02285af0ebe)) (q (w 0x1a0c4d487b71479 0x119c22b82570c36 0x1f0c165858308a6 0x1f243df8b9300ba) (w 0x1f3c24b8bc7008a 0x47e148874100ae 0x165c29783dd10b1 0x15c3e780450b06))) (q (w 0x95e025804482c3 0xda214fc8a90089 0x189448a89b909ba 0x17414f870d0e0e) (w 0x26cc21980c50692 0x165c48f07ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,7933059317382052503604),(3,163),(4,119860593524869),(5,9335065929424987127960),(6,1013431976647631008),(7,119860593524871),(8,32039670540123508146487300),(9,119860593524883),(10,1441187618913198097),(12,1603346896071262244),(14,162730942308357),(15,139100301754455),(17,66800826099900788803485832),(19,139649050722388),(21,238711673119252502),(22,123707138973748),(24,16979255381),(25,3578961104068319281160),(26,819754093932625941),(27,4685909879624235917343),(34,12080611380),(35,118211594215559),(36,1491011),(37,810716658913746996),(38,1823994134176800772),(43,140200686026804),(49,4686036009554215944240),(50,123709488251087),(52,7932910683750807928884),(56,123709756727446),(57,1008859097451470873),(62,810716658645246004),(63,67405289081771194986889352),(65,9798992004),(67,1724914395572043808),(68,1013429776952729733),(70,117112082899092),(72,1144013269855019029),(76,436886550471802888),(78,46732935602201),(85,176478999117872),(88,49183829430838356197426626065659478020),(89,25388475337673277540712452),(90,130868618288730361081012232),(92,120960574726291),(94,391859900516605972),(100,3578961113415846068253),(104,1013428127752904839),(106,15348708936173010460720),(108,2509049960989184098336),(109,11437553347727475515439),(110,69824827482160),(112,968379485081821335),(113,552186244921855674144104005766),(116,8389099573),(118,999917325649174660),(119,436900843049132052),(120,68010268676071652955512884),(121,7181353014),(122,262462935697633858557747453961),(123,968391024382836761),(124,4612172453920750411801),(125,262463237744594294381683556356),(130,194065949990934),(132,210470359745753296268953829384),(140,16980287575),(141,202317522280513),(142,3651143250543639650675017831022617),(143,869293690639278132),(145,18445188565120529758305334745335291919),(146,7268309928157622042653),(147,1013430327111729287),(148,2150145887743171664255145149112326),(150,3615868112362147184660),(152,572022029701013535),(153,140202162667727),(154,119859586490514),(155,1139534414541717664),(156,5172640912485112403328507330101272),(157,11437512798288398925831),(158,14093884494344268242999),(159,229256563794005),(160,1013428126947205273),(165,202317522141249),(167,968354193227153473),(168,86441664383096057816621070),(170,11437661434119002185778),(172,11363757328497979400217),(173,11806479192865823236121),(174,2576106208444534829790038247866390),(175,7220825050611112224958839314137134),(176,7121253913717436547124),(178,67103020836979225140650134),(184,2508896819358319386632),(188,68010305569559800374616116),(193,24696938593),(196,70617630862870124648000514912680034308),(198,436884901540020253),(199,229255959896100),(208,548888),(209,123709823770784),(210,53881774448660),(211,8302034738401526816820),(212,14093884498193632993367),(213,563017031013113916),(214,1950074583247929361),(215,68725651464277),(216,1148541614467727558),(220,35061985084641086548377605),(223,1013428127618572447),(224,1387137825643855877),(225,562985691710218257),(226,11544076420),(227,117111143178387),(231,2352969983477604519072596129742877),(232,124258706907271),(233,100067236438150),(234,6491138631658601506050866701312037),(235,122060220833990),(236,1013431975976476832),(237,5608247083309243498516),(238,2576175536712552971679644323725334),(239,2398346974698888437780),(242,22012502021),(243,311992928795602618697247981598),(245,12886237208),(246,46524683745734436907960492245091680262),(247,103367843486942513972305945),(248,9408852905718483157044),(250,169328817643570),(251,292173496603562473210784251926),(252,563003283762053149),(253,860289795288826018),(256,122060220711091),(258,26296534901072136656592904),(259,3579091732647238639638),(260,162732083421222),(261,180876911181889),(263,162731278065689),(264,202318529019952),(266,4564091864536380831572359962329096),(267,9371963917873096016038),(268,139654017433777),(272,14021056788619827257421),(274,4686004471161141256223),(275,162732083355656),(277,233652730994696),(282,195720855248981),(283,1878047777549099033),(284,7822230205010939666484),(285,12886352016),(286,14295670931),(289,3578961101869296041992),(290,4280036467407403032595),(293,7895918079571503816727),(294,11806488200064138469401),(296,1261055726567235591),(297,11806479192864883712017),(298,9334863232798682423321),(299,98962556821556),(300,7674732831760427630725),(301,35062058750020190508097556),(302,4685968442363652587568),(305,2924841),(311,186931808477266),(313,1396149973036613654),(314,10330307299411780313096),(317,117653516058678),(318,1148555909729624279),(319,51509349614293674749765282574907785220),(321,1013431975909269695),(322,186922681409561),(333,981897982155833478),(334,11437373174605322534943),(335,1711466822635323444),(336,15237433991081979469849),(338,292173496603584993957834391574),(339,140202632241307),(342,11437553313092724842521),(344,5132006768635830347489026282856501),(353,16980386011),(357,4361245481648008038259460877484057),(358,1148557006153949346),(359,1261090910469521416),(360,1441187619047464977),(362,1139514621721690274),(363,1134976929448255541),(366,1139534415078768844),(367,2576153250165031468994611160285204),(372,76468136997683969067745288),(373,262463237633895815540916764676),(376,309517654212968340239404998673),(377,864777999537676313),(379,1711436585663029340),(380,373829007789203463),(383,140202632503495),(384,9408839372378203242655),(394,140202632437967),(396,140202833797303),(400,139103322153153),(402,4612172457769041362976),(403,6641390875868662341664),(404,1540295950055694403),(405,1139531666299584700),(406,122060489285782),(407,887298196832829572),(408,896305396087570564),(409,4612172457769041109017),(410,117112082571412),(414,1126021967063433394),(419,13691822212),(423,1468220762757849094),(425,122060220833927),(428,117661570228358),(430,238047488950297),(433,130857051930663),(441,15053020595190753755202),(445,4611933745547172880392),(447,292768064666509362),(448,9371959419221404950654),(449,2398355985748044693552),(452,229253879308365),(453,120960574595205),(454,76171550976138523995766814),(455,1144052852273455157),(456,180325745983495),(462,139101979844796),(467,210564866326620),(469,202316515500080),(470,1771049578256566239240),(476,1544794051990691908),(477,180324470562833),(483,53171269930242354252742134070876618756),(484,76774943573931811989364761),(489,1477234009930588228),(515,1032518465439511907500697354260),(518,64383048216109430539526196),(530,7221384605554088682794637695565828),(533,2576175536713549185937665373429806),(534,1148536116574019782),(535,1148541613997547665),(541,8302016732799110881332),(545,9335034403677772824780),(548,1878140147598794772),(550,38085258972469627871150124),(551,1013430876867518617),(552,139102986657996),(554,292182262238213470250569220116),(556,1071978771534889126),(558,140204712902831),(564,626465669999504546960073957460),(571,2515281263158860604190494181310492),(572,262470492037476332790507159556),(580,229255422582804),(581,4686035996358868394015),(585,119688342092277903713206338),(589,1720444883154100286),(593,9334489379600093880340),(595,1261043631469527057),(597,2150173131189928875084353894891550),(598,2555846082366163931527589801771038),(611,1013428127551193233),(618,9371954918370355814558),(639,139104999932113),(641,114855811842966640824647717),(646,118211594543254),(651,9408852908469007302810),(653,292768064666525749),(654,9335115471769801638038),(658,11363757363134139375652),(660,2398355985748178935856),(673,1711436585126035516),(677,139654017433774),(682,1008859097451700277),(687,314474552304843223513463783446),(691,391858251249369095),(698,140201759989950),(719,21104029996757999467943174895263260718),(720,3984857043629741932592),(726,1144052860663316666),(732,11363757363133736697901),(739,228701640097817),(743,130568674428267821642678304),(745,4686035980413802307632),(747,1720444884026638398),(748,38387453479834795660148768),(756,12618104422856248451091),(757,140202632470718),(758,1769950938648330244),(759,1787965337157812228),(761,981897982156128310),(762,1823994134176776196),(763,1842008532686258180),(765,14093884498192558989367),(768,202318528774209),(774,3481873),(775,3547409),(777,233654610165825),(778,139646432968728),(779,8389042205),(780,10268180532),(783,3449113),(785,3514649),(786,3547417),(787,3350811),(788,3416349),(789,626465669999464003016945041462),(790,3383583),(791,120960977641668),(792,864791188107345973),(793,89464421622464652970622982),(794,1148557007965921442),(797,3449129),(798,3481897),(800,3547433),(801,169328347856916),(802,14499618272979467206722),(804,49183139729873303872123948127580495890),(805,292763114984939540),(806,864796144030818462),(807,3579060201954503729177),(809,2531609),(810,100615515013144),(813,3547445),(814,2548009),(816,3137847),(819,3547447),(820,968387732626989206),(828,3547457),(829,186925366075477),(836,3481929),(837,3514697),(840,14020088513050674995245),(841,14610298737421724516418),(843,1134987379439861884),(844,1143994578694602878),(852,1148541614467727510),(856,3514711),(859,11363878931736373166100),(861,162730137034769),(862,14027366532),(872,1135023659967586357),(873,3449189),(874,3578907068569640706070),(878,810728206269186100),(879,1396163717401862163),(883,3481969),(888,32039670540121858879045636),(890,26296534901074886576562205),(891,195720318058549),(892,123709488275663),(893,229252738285621),(894,138542827675701),(895,68723839246368),(898,292763114783580168),(903,83572548050968),(904,232759023551541112353339916308),(906,1139528917520588948),(911,186922681409556),(912,140204712763580),(916,954809304047886357),(917,208915598884924),(921,195719647109125),(926,12617964804669589348377),(932,2398355979149095649297),(937,2398346971950109368340),(941,14021128846213328175164),(952,1022575349041176426090307444755),(960,180325276221465),(965,9408843898519966613556),(969,1711563579859804237),(971,10330469431197724491796),(973,2951794321361308139528),(976,1148541615004549255),(978,14020088509751603486811),(980,1391626030229389320),(984,76472712510885858941009944),(985,118210788761747),(992,139104999932108),(1001,11806208975237974040597),(1002,139102986608788),(1011,139103322153108),(1016,1441220604597878829),(1020,202318528651281),(1023,9335065932723455115348),(1024,983027758704023976657954193412),(1028,98964435640381),(1030,139103322153169),(1034,1711436586065240109),(1039,14905541226988472623148),(1043,9408979012007419461791),(1047,83569393803297),(1049,262470492037476332793191841829),(1051,292173496529775496914805170198),(1053,1139532216055480348),(1054,14093884498194169839678),(1055,14093884498192558907423),(1056,12618104422856248696854),(1057,10201726985),(1058,1720444882952806462),(1059,3416421),(1060,3023205),(1061,3383639),(1062,981901280825409620),(1063,3383607),(1064,18740379517029239962648584),(1065,38386530966984125631946777),(1066,3416445),(1067,309520072655047512638869700640),(1068,309521886338974382107604516944),(1069,309521886338974382107604516896),(1070,8302034753246612160657),(1071,140203706269907),(1072,999917325649100932),(1073,1724942436205871172),(1075,292182262238213470250569220104),(1076,292182262238213470250569220113),(1077,13023973324872827199510),(1078,12655038443398636167190),(1079,8302039248048467902494),(1081,38386863152510234679238678),(1082,1139534415614607388),(1083,140204713017564),(1084,1148536116774953113),(1085,3383679),(1088,2576128490155799620174094440783916),(1089,195721458909220),(1092,93091568025196665124397081),(1094,9297884160865784561694),(1095,2150098845719558013830939430526982),(1098,195726291075125),(1101,2150098845719558013830938960642052),(1102,1603468390025166868),(1103,3416405),(1104,572025876515356727),(1105,4686036008453496504368),(1106,195720855175173),(1108,208915598884956),(1111,11400380605617169367072),(1112,3449173),(1113,1013428127752511638),(1114,176475173421064),(1115,140204713017532),(1116,14093884496543291547703),(1117,3137857),(1119,9371617095063800545304),(1120,262470492037476332793191841836),(1121,140204712902846),(1122,118211593625671),(1123,3416373),(1126,7932964725840985636894),(1128,436895898602577949),(1130,292766964684947476),(1131,38388006981259840262373424),(1132,3514709),(1133,25692699239112873404039188),(1140,1148541613997547673),(1141,4021795574920528740398),(1142,1013424278723928224),(1145,175926223028284),(1146,1396180210076278806),(1147,3624304664),(1150,1585320401322909721),(1151,3121473),(1154,2531625),(1155,118211593429015),(1156,1337604827618082848),(1157,2150175606465360032561456377667590),(1159,1013430876196348064),(1161,11806488217657465503775),(1162,3449161),(1164,436899746087698440),(1165,3579091732649788833800),(1167,38388006895662307465281567),(1168,810731505945059460),(1169,69824827482120),(1170,3023145),(1171,11363716799950899028004),(1172,114861087508183985141809188),(1174,11363577191111095369757),(1175,105565197107255),(1176,11806488200064608370720),(1177,232759023920584092863374237704),(1178,9335065932173766205589),(1180,684615867199627288),(1181,8301967182756507279510),(1182,162731278073894),(1183,1139534965237235890),(1184,14020097521899197399100),(1185,26296534901074885435695121),(1188,287221736446443471758726266900),(1190,981897982155882520),(1192,1148555905367113890),(1195,10330415389101976133654),(1196,3121433),(1197,15347983837391013281809),(1198,1333149062249586724),(1200,186923151433810),(1201,98961750958101),(1203,180324605132825),(1205,180326417088537),(1207,3579082725450399875080),(1208,140202431144134),(1215,3984933619668022067232),(1216,65894242622850078675615876),(1217,1391629878721413128),(1219,14905446628856175190060),(1220,15975263202941212065817),(1221,2695449),(1226,105559626096665),(1228,287228386387037615004250775577),(1229,140204712927439),(1231,28412966877252667945951263),(1232,2398355982998258843670),(1235,1261038134381191175),(1236,1261055728110739476),(1239,140204713033918),(1241,122060220833942),(1242,1445673074249875464),(1243,19647258394216945212899336),(1245,10330415389651463372805),(1246,162731277991944),(1251,139650124464152),(1253,1134986279256596529),(1255,124258908332187),(1257,68725651447890),(1258,4686022498755199877167),(1260,2924865),(1261,118211795779732),(1262,11806479192864883712025),(1265,1878069771338743844),(1267,162730942447641),(1268,819738700769837077),(1269,123709756727494),(1272,1148555359033999519),(1274,186922681647124),(1276,26297162157935633918795784),(1277,7248314385),(1279,14093884498192089145375),(1280,1139534415078768788),(1282,1603345245595672612),(1285,1013428127618302111),(1289,3481957),(1290,9371914347487110922366),(1291,14020088509751603200059),(1292,180333128056857),(1297,1135012671898640556),(1298,1531274456545337369),(1299,83572547788824),(1300,138548129792049),(1301,1265575274214080580),(1303,105562780467249),(1304,140204511576263),(1305,1135007166018068534),(1306,1148548761762971814),(1307,11438129865658947002390),(1308,9297978755151536250903),(1309,7859209291242790887558),(1311,180326417072153),(1313,27808430103891370167140360),(1315,99512312578073),(1316,981901830849675412),(1317,14647012062339038109700),(1318,14093884494344469831742),(1322,140204510666847),(1323,175926223011872),(1324,24696938544),(1326,119860593524933),(1327,11437512784544503373843),(1330,1148557007630352543),(1331,9335065932723052347456),(1335,1148557007630377119),(1336,14094316844858177667134),(1338,1720444882952806479),(1339,990909030104211589),(1341,981897982156210240),(1343,180325611864089),(1345,1144034165945630846),(1347,1715907196317302832),(1351,208915733127228),(1353,1603345246266236933),(1354,14020088509751603241019),(1356,195720855248932),(1357,162731278073864),(1358,114861087508183985142071364),(1364,9335043396581295685780),(1367,270246217769156616),(1370,162730942341125),(1373,15906414724),(1380,2398355979149968146440),(1383,217710416314417),(1386,2951785314162053398536),(1387,940942028867043206283848548388),(1388,117112082432132),(1390,557137400726875964603970633879),(1391,202317387923521),(1393,1837515932202229766),(1394,154486081880089),(1395,187471430713369),(1396,14093884496544365264951),(1397,120960709206164),(1401,1771058585455820980232),(1402,118211594076295),(1403,118211594150023),(1409,38386973832966430800666646),(1411,15237582613718174720022),(1412,1139534415213011140),(1415,1139534415213011077),(1416,11806353092076257017881),(1417,14020088509751603454037),(1422,118211795796118),(1424,162730942431257),(1427,531460493849042991),(1429,107606942254149055151636500),(1430,119688268305299409180672066),(1434,8389140533),(1438,120960574963845),(1439,180333262413849),(1440,103670074941846170930438166),(1441,120960574963916),(1443,1148548761964372158),(1447,948300457841229042642370093078),(1450,38388006882169101775986713),(1455,1013431975841890449),(1456,1135026966690889852),(1459,14905446628856040955950),(1460,8264952076524132671509),(1461,76472860120873842840371224),(1463,98966247743509),(1465,1013398437112578076),(1468,119860593524764),(1472,15089819494548301324294),(1475,1143997876692230165),(1483,3023169),(1484,2150158272886700134584116373004294),(1490,1148557008100360354),(1495,2535563671855448907461402672087084),(1496,292766962805800977),(1497,32038969451241120420904964),(1498,11474257655553352679453),(1501,864737861994717205),(1506,28521824273),(1507,12952453172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561419 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4e1a4833b12cd 0xb4c21983e912c1 0xa7c38388b1122a 0x58424782cb0f86) (w 0x165c08f87c504ae 0x1d0402280570f9e 0x2d3c41e411f8522 0x165c45441618b1e)) (q (w 0xb2e1148556853f 0xffc02b82390f9d 0x1bb203ec04500fa 0x10ec2ab8723035a) (w 0x13d427d84b507a2 0x235c43781a6835b 0x1d7c0d684530902 0x114297858301a6))) (q (q (w 0x1d04112877b032a 0x1f0c5e3858f005a 0x1f1c02b87cf00fa 0x2a4c400407d823e) (w 0x189442586d31352 0x16d438687010e0e 0x87c56783230552 0xbbc3bd819500fa)) (q (w 0x14bc0b0822505b6 0x1efc5e380d30b06 0x1d0402285970f92 0x163c08f87c7005a) (w 0x3c203ec0570f9e 0x1f3c08f87c702f2 0x8c446b40f180ae 0x160c297872302c3)))) (q (q (q (w 0x69c27a821508a6 0xb43a0804500ba 0x12a43bd8195091e 0x1f1c07887c500fa) (w 0x15e02b87cf023e 0x3041ab8069086d 0x1e2c21a40698dba 0x30642f842c80fb)) (q (w 0x2ba2078c3c1077a 0x39c196411f85ce 0x9440f6878082f3 0xdd426a419580ba) (w 0x6b6254848a834f 0x23405d80b700d1 0xfd400287cf00fa 0x1eec1d385fa80d3))) (q (q (w 0x144d9848f0516 0xb43e383f5081a 0x1a42cb80570f7a 0x8bc08e4005808a) (w 0x11429785830b2e 0x15c3de80050e82 0x26cc0428330800b 0xd1a034c1d706a6)) (q (w 0x12c3e3407d834e 0x11400287cf0972 0x2cf40348aea800b 0x114c002804b87ea) (w 0x15c3de40058f2a 0x211c42a875a80af 0xcec2978b2a810b 0x2302046c847113e))))) (q (q (q (q (w 0x1e042a8821307aa 0x7ea0f6c22f13ce 0x1daa0fdc2990406 0x80e3e2874d013e) (w 0x24fa10ac6f51041 0x26d452b422587f6 0x9340b989b48473 0x1d2c018874c849b)) (q (w 0x7841178a2e84a3 0xf8403d41e19086 0x46c41442d380da 0x15043c9859e8237) (w 0xbb62cb86010e56 0x9d2177c19b098d 0xde42684275813e 0xfb420442fb86ea))) (q (q (w 0x19f434086451702 0xc440ff85b485fb 0x23fc4a041ff857e 0xc0e17382c10622) (w 0x5e2182c4830ffd 0x164c2f44179898a 0x8d62c48234860f 0x49a09ec5910279)) (q (w 0x12f418a412787f6 0x3c626480f0862b 0x4ea18dc5851625 0x163c098413b8b26) (w 0xc8e1f084688263 0x16e2198c5891409 0x132406043418b0e 0xd0e11687488183)))) (q (q (q (w 0xbc21b0c0d30e21 0x2bc0dc42f18582 0x5c602c81708373 0x288a194c3290849) (w 0xb1c44441e983d2 0xa5413b43778b0e 0x21c08f4295852e 0x3ea043c17d05ce)) (q (w 0x91c2b6826d03fe 0x76450541ff8492 0x10ac14f41d98976 0x9dc0ff827284db) (w 0x7fe135804905ce 0x4160c5810511f9 0x13d42d4839716c1 0x20d426088e913e2))) (q (q (w 0x64416d82e71276 0xdf61478044852f 0x146a006c4b50019 0x1bf414587e1052e) (w 0xa443f9828f0f9a 0x28a40eb8214852f 0x2d843b983e1077a 0xe16274839708f6)) (q (w 0x10543b983f50429 0x8561f183951452 0x164c3b986fd106d 0x2d8425888211472) (w 0xa443f984f50346 0x1f8414787cd0482 0x20821d1c78f0516 0x1dcc4d987351286)))))) (q (q (q (q (q (w 0xe8c08a819709da 0x1f843c78385042a 0x1f3414887f30516 0x12ec0254215851e) (w 0x3fc127892e870b 0x85427c43a38616 0x12e44d98879022a 0x2d8417f89ea874b)) (q (w 0x13d427c839701e2 0x231c4ad42ff8972 0x1bf4172892d074f 0x1dcc3f9878f0e6a) (w 0x5a40cc8191032e 0x1d541d2881705fe 0x8dc30e42ff8482 0x8de3b980cb12ae))) (q (q (w 0x2d842f280f10505 0x75c240847b0a2a 0x1fcc11b88170096 0x8de25c87b50746) (w 0x9a40ab864d05b1 0x3c42bd85ab09f2 0x2d842ef85e5066a 0x120423d85151476)) (q (w 0x12c0eb89b306a6 0xa3425c87b507ea 0xcec5214283808a 0xa0c40b835380ba) (w 0x5a422983a584d6 0xa0c40b87730142 0x22c09743b384d6 0xfec28b8153054e)))) (q (q (q (w 0x13c40788b61065a 0xcec0b8408b8972 0x1cd42bc86a9018a 0x1ed4025881707c6) (w 0x9a2097c4b909e2 0xa6402281c50186 0x193418482370006 0xc743c787e101fa)) (q (w 0x1d5410e81570502 0xff442f81150bc6 0x10e40d882010af2 0x28c2061c4b903ae) (w 0x1f820a9c0c30972 0x1d541be82ff0516 0x5c411b83b282e3 0x1f840ab878f025e))) (q (q (w 0x1aa428a83190bca 0x12e406181530af2 0x1c424640c382e2 0x9f42f2412f9366) (w 0x54e25c82810bc6 0x8dc1d1888d09f1 0x12345b0828301e2 0x54c3f0817109b2)) (q (w 0x7c2078c4b9025e 0x172c146838d046e 0xe8c1d2415782e2 0x2840ab87f302fa) (w 0x3c42d4847b102e 0x1dcc09781530fc2 0x3c60b884b908a6 0x12e4078808b09e9))))) (q (q (q (q (w 0x13d41cb84f88117 0x12e404580c301e3 0x13e40b483528117 0x1bf44a440c38142) (w 0xdf412080ad0b1a 0x20d417380c30eaa 0x13e40b487730116 0x214c3e640c38fc2)) (q (w 0x22340cc828d0eaa 0x13643f080c30fe6 0x13e40b4808b106a 0x1dcc37e81ce8187) (w 0x9040b481990fe6 0x5b437e82de825f 0x22cc3c7415385ea 0x61c119893082af))) (q (q (w 0xb9402e893282e3 0x65c4e586f48333 0x120427d81b18ee6 0xdf44cf8817042a) (w 0x2d8417281990eaa 0x130425e84b30f1e 0xb9c1bf41c5891e 0xb5c3e641cf8482)) (q (w 0x71441a81f1851e 0x8760be87728403 0x174150861b021e 0xb9c100875501a6) (w 0x71624781c5106a 0x8061f183430e69 0x1dcc117817d136d 0x2f211bc0d300ba)))) (q (q (q (w 0x120440b87730142 0x25844cc847684fb 0x201c416833b0b12 0x8dc3aa428187d6) (w 0xdcc45285f6846f 0x23d425084a50ae2 0x213c15086df04ee 0x187430d81cd108e)) (q (w 0x201c416810f10a2 0xa0e02e80d30b26 0x804141816909ed 0x34c1c381c505ce) (w 0x1cd2100c75504fa 0x5a40c384f707c6 0x141428087708533 0x78407d83290842))) (q (q (w 0x2ad43cd8ad512ba 0xf441f1822f044e 0x18f414a8a3709e2 0x1884423884f1096) (w 0xa64087861d0c36 0x9f411b8201106a 0x20b43aa80d300ba 0x7141858593100e)) (q (w 0x82c53f4201851e 0xdcc1ec85310417 0x29404a834d0bee 0xcec05e84a113f2) (w 0x201c41683eb10e6 0x374173805d01a6 0x8741414237845e 0xa0e17383d904fb))))))) (q (q (q (q (q (q (w 0x14a213ec2e704f9 0x1d5414787cd0dfa 0x9f6173833904fa 0x1b7c13986491351) (w 0x1a3433386250c82 0x34c56a836b02fa 0x8bc141827d00ba 0x7c43aa8293049e)) (q (w 0xb9c185826b100e 0x198c0c486fa83e3 0xcec403882d0cbe 0x36c5b381ce8313) (w 0x236c04d85f50312 0x159c0dc81bb0676 0xa3c3e682410b1a 0x20b41f582370eaa))) (q (q (w 0x36e0f88593100e 0x6dc31c88470661 0x15c412380fb044e 0xa020c4c27704e6) (w 0x29fc420834b0712 0x164c069805d13f2 0x197c44f833b07d6 0x199435886630d12)) (q (w 0xdf437e86fa8373 0x136432f81b90eaa 0x2b43b941b98676 0x9040dd88db039f) (w 0x7c619d83eb06fa 0x17940fe854712a1 0x17d416d89870bc6 0x29404a8189069a)))) (q (q (q (w 0x34c02e80bd13f2 0xcec0dc81f10eaa 0x164c3da8807105a 0xfac06d8835038a) (w 0x6e62408b608313 0x13e427d84bd0966 0x7f610a811503e3 0xa443f081890fe5)) (q (w 0x8de04588210516 0x15c446d427d902e 0x16c5574281834a 0x1bf40448735045a) (w 0x37c00687f30d2e 0xa4408a88e901ca 0x205c14581fd0fc2 0x7c206fc37d046e))) (q (q (w 0x6c406f8297042a 0x1f84148878f0fe6 0x20841be828b052e 0x37e13e80df0116) (w 0x76450583bd16c1 0x3960c8814102f2 0xa443f080db0fe5 0x208406f88350516)) (q (w 0x13ea072c0e5022b 0x6c65758179822e 0x11ec240806516c1 0x3941fa82150362) (w 0x13ac06141b1822a 0x6c440b81150516 0x2b40a940c388a6 0x30c27c848f0ee6))))) (q (q (q (q (w 0x37c41a82910fe6 0xa2c3f080e50f1e 0x1f340d888170b1a 0xe9c39a40c3851e) (w 0x1bf40b48197125a 0x1fcc06184fb0ee6 0x37c41a82f50522 0x1f8412080e50f1e)) (q (w 0x205c14787cd0516 0x163409740c38362 0x16c45a8316825f 0xf8c514873502ee) (w 0x4bc27a84b116c2 0x1f3414887f3089e 0xa2c3f082f5051e 0x3943c780df106a))) (q (q (w 0x30c0d88817022a 0x1dcc5da8276825f 0x54e120832d018a 0x10e40bb80c503ed) (w 0xf841de8a290e6a 0x13a41cb815316c2 0x6c440b80c3025e 0x164417a8241022a)) (q (w 0xa3c3f087f30f9a 0x3943c7828b0522 0x3ea061c0df106a 0x37e1178ab5044e) (w 0x1d5406280cb02ad 0x11ec0dc40e58186 0x394583848f0096 0x5f418b866f00ca)))) (q (q (q (w 0x36c41083f50ee6 0x30c3aa87b5045e 0x15dc1b140db85ce 0x5f416d85df10a2) (w 0x1dcc2ba83bd0782 0x13e427a847b16c2 0xa4c0e2805d0402 0x2084069826b0616)) (q (w 0x1d5406d88350116 0x91c06f40e58186 0x2d8208aca5f04ee 0x178c2f285a90a8a) (w 0x18f44f3811505b6 0x8bc30d8621109e 0x34c0e28201021e 0x22c41082930b26))) (q (q (w 0x20b402e80db106a 0x9ac0618755100e 0x36e07281690616 0x10cc27983e904dd) (w 0x9340b4878f0976 0x30c3aa805d021e 0xd3a072c08b106a 0xd2407280cf05fa)) (q (w 0x259c1e883d907aa 0x20b419d858914fe 0x8bc46c8623100e 0x208434580c30eaa) (w 0x33e06d88170312 0x3964f3865d04e5 0x19dc117821d1261 0x20840458835019e)))))) (q (q (q (q (q (w 0x1d5406d88170312 0xa3402240cf8186 0x4be04f877281b7 0x3b40df800d0111) (w 0x20d4156878f0976 0x66c12d88210116 0x213c31e81e31452 0x4bc32186510cae)) (q (w 0x2740dd858b102e 0x1fcc3da80db0482 0x30c3aa805d019e 0x1a9c2b88988801b) (w 0x29c0dd8285034a 0x227c423889c8113 0x112045cb210c72 0xa243f9409d850e))) (q (q (w 0x1f343828772814f 0x30c3aa805d050e 0x3600687e1014e 0x962053c6411535) (w 0x19e40ea406d80da 0x2c9c5b340c38cce 0x73c19d88da819f 0x4be1f581bb0482)) (q (w 0x54e4b0890b0e3d 0x1dca097c12f0f99 0x3441483eb11a2 0x55c14687f282af) (w 0xa243f0412f825e 0x1a320abc7f3025e 0x29e1c8804f014e 0x284c06a84fd0661)))) (q (q (q (w 0xcec0dd86a3113e 0x2d9c109811a82ef 0x190437d86eb127a 0xf4c34686850d16) (w 0x29c2fa817702a6 0xcec14080af0136 0x20a41f58807105a 0x6ec0ab822f001a)) (q (w 0x27609787e1013a 0xf1a053c00d1051 0x25bc366804f0cf2 0x1c2c18d411b89ce) (w 0x27d433e88d90c8a 0xf5401c86f1069e 0x43455a896707b2 0x1a14371855713ce))) (q (q (w 0x14bc117861d0c72 0x17419d8589011a 0xea439986f08073 0x29fc4b3856f05f2) (w 0x227c423868913ea 0x290c30e862108de 0x17419d817d0222 0x55e050876a82a7)) (q (w 0x14bc1108a1703d9 0x1b8c345833b0b12 0x19ec5098709108e 0x1f120c4c6d711b2) (w 0x1f620d8c089051a 0x6c43f58153050e 0x1f1440e81570ed6 0x2e0457141578112))))) (q (q (q (q (w 0x6e611982528363 0xabc1708a87142d 0x155c1af8226837f 0x190436986e71106) (w 0x6dc38687070e12 0x165c29785830d22 0x275406e88c0838b 0x1f1c22b8467092e)) (q (w 0x163c2cb87bf0f92 0x37600287c50f9e 0x374016811d0e81 0x6fc0e285970f86) (w 0x160c297822f0f9e 0x27743af40dd808a 0x47601687410cf2 0x1dec40480cd0471))) (q (q (w 0x1c8c27d842f02d2 0x1bb456f87f907a2 0xb43a0805d023a 0x1f1406e82570f8e) (w 0x1142978453000a 0x1d7a002c7c3045e 0x14bc01687410666 0x61419340cd808a)) (q (w 0x1406687c70ebe 0x1d02002c0450a5e 0x24543e38a7f005a 0x155c37186e5027e) (w 0x100a066c0450a5e 0x62446c82af175e 0x1bc427e85070dae 0xec29e82130a32)))) (q (q (q (w 0x259c10881c90692 0x1b8c55a89e7044e 0x14bc2c186390d0a 0x23206ec05d045e) (w 0xb43a080dd12c6 0xf741ec83d50f8e 0x1efc3e4833b019a 0x1411780450b06)) (q (w 0x91c152400580ae 0xd1420e402d855e 0xfd40348ad8808b 0xd24573896080af) (w 0x1a621a843907d2 0x3360c282c103f1 0xdac34083a9069d 0x40e0818b8106ce))) (q (q (w 0x292208ec5370595 0x474440413f811e 0x299a08ec3dd0a7e 0x59614880e702ca) (w 0x9dc00e80810161 0x19cc42784890c76 0x1644117866f0ce2 0x203a00ec24105ce)) (q (w 0x344007408182ae 0x243c20a40b1824e 0x16a42f140d18902 0x196c0618926824f) (w 0x211453a88808187 0x34c1c984aa82af 0x18a42af81470a86 0x21ec2fd867110aa)))))))) (q (q (q (q (q (q (q (w 0xb9c16083130cde 0x34c016812a828f 0x11cc1b984ab0c4e 0x297c2fd8441028e) (w 0xc4c337884f10f6 0xb62c882e70582 0x1a32095c3f505b9 0xf7c1dd80770c1e)) (q (w 0x2dc041405980b2 0x1de1fa8a01161e 0x2bd2022c4810089 0x924175414781d6) (w 0xddc32982748313 0x71600f8754837f 0x73e1568661107d 0x114c2d888950839))) (q (q (w 0x144b1872883ab 0x7c6145874a83db 0x6ba093c4b3024d 0x27c3b041af88c6) (w 0x196c0ac876083ef 0x140dd85090db2 0x1d820acc5830a5e 0x7e6117867913ba)) (q (w 0x23c51987530ec1 0x1b642838337083a 0x160c29785af03f2 0xccc3b041f9845e) (w 0x7e629781f908a6 0x188437289150329 0xf74066822b15be 0x1742978a470316)))) (q (q (q (w 0x7e43e84195849e 0x27720acc159051a 0x28cc3b0872b11fe 0x16bc14687d1045e) (w 0x1430b876083f3 0x122404781d483fb 0x7560dd884713c6 0x26f4319803b12d5)) (q (w 0x6ec02e86390d0a 0x80615981d50077 0x5642b481f903f9 0x2c24132839c82b3) (w 0x291c3ed87e70256 0x5fc174412b8fb2 0xc840fb87db0ec2 0x17409580050526))) (q (q (w 0x5643f080ff0232 0x2cd408c87e08257 0x89409f41598fa2 0x3240c2823f11aa) (w 0x143428980770fb6 0xfd4117843715ea 0x2cd43f086310ec2 0xd4406040c98fa2)) (q (w 0x29743f180c18a8a 0x276c3ed803708fe 0x1dc3be8aeb0e2a 0x32407580e10226) (w 0x1f840ac87d90c62 0xa3c14887d1166a 0xde095874311ee 0xd60bb80350e3d))))) (q (q (q (q (w 0x17cc24283e309f5 0x1bea03bc197098e 0x16c0f186390c62 0x6ec16180770e4a) (w 0x1dc01a87da80ef 0xa3c01b87d70676 0x1f4459a87e1045e 0xd607f88f70522)) (q (w 0x1a3431289e9094d 0x1d4a03bc7430776 0x290c2298aa90552 0x1743b089e902fa) (w 0x8bc3a18089000a 0x187422984068193 0x3ae2c481111486 0x3ac0b484c70c55))) (q (q (w 0x22a075c08f04ca 0x3ac06489e90366 0x8bc002805d0586 0x2f1c3e880770e4a) (w 0xe203bc7430112 0x12403b87e113d2 0x291c3ed87d90fba 0x2245e387d1000a)) (q (w 0xdc3eb833b0e86 0x216a01ac7d9006a 0x1f4201cc5990922 0x3fc14888f7166a) (w 0x1dc044874280ef 0x1f4407c87608117 0x1dc3a1808b178e 0xd4018809d0a5e)))) (q (q (q (w 0x75a01ac0370fae 0x1c1c2478915167e 0x14bc1ee829f10b2 0x230201bc5970b06) (w 0xd2c16482b50446 0x215c01c897f0672 0x11ac0bf896f1232 0x160c297805d07ba)) (q (w 0x1de14380348073 0x22e07482c70ec5 0x2a6a064c28b0ca9 0x1072075c843144e) (w 0x19cc04789151432 0x5600a8bb107be 0x3e630b8b350ec5 0x1dc00280350512))) (q (q (w 0x4ae044876880ef 0x8bc22486391535 0x17404487e910ea 0x1ce4002828903da) (w 0x1dc00680350516 0x1da4018876a827f 0xd4143813e82b3 0x944044880e827f)) (q (w 0x2240ef87e882ef 0x25320efc00503da 0x1cec38d81d9098e 0x23540b4816d0302) (w 0x77c3a281f116de 0x2243f44181800a 0x60415c80c903bf 0x1400f81770586)))))) (q (q (q (q (q (w 0xa24145813f050e 0x4fe03b800d006a 0x5de143828b0015 0x6ec224822f0b8d) (w 0x140bb827b0e9a 0x120c08c8287011e 0x34145813f0fce 0x139203bc03500ee)) (q (w 0x8ac1d684230d8e 0x6ec1ee805d0c9e 0x2cd40c5822f1042 0x1741018032827f) (w 0x1409f801f0376 0x3a429782008067 0x22412a87e90fe6 0xa2c01987ef04f6))) (q (q (w 0xd414380050512 0x1d3459a81c48067 0x1414580330192 0x78a019c035050e) (w 0x295c18b820901ea 0x8bc0dd86710c72 0x25e04b873881eb 0x276a054c0a90e71)) (q (w 0x23c0f880b3024a 0x8bc19d80d88167 0x150424985d8824b 0x14c445b8757103e) (w 0x143a09fc1a10a5a 0xadc5b3813f0676 0x17bc05981250552 0x6ec2c581a10bea)))) (q (q (q (w 0x1d540548097045e 0xcec0f84097966a 0x2a6047833713b6 0x8bc0dd804f0131) (w 0x3d442380970152 0x14019841f01e6 0xd414580c9050e 0xd414580c9105e)) (q (w 0x1414580c903b6 0x77a027c035050e 0xd414380050512 0x19d45884097809e) (w 0x17405a822b0b9e 0x2a6117818b07ba 0x1224154852d116d 0x1da2059c0f511aa))) (q (q (w 0x62c0f680890c96 0xd41438005012e 0x192c0024097809e 0x31408240b58316) (w 0x1054229883b0a1a 0x190c2b8850b066e 0x6ec07a88c7108e 0xa1c00280b50b16)) (q (w 0x25c1fa841f01e6 0x13c0c580350066 0x27c0548774816b 0xd41438005016a) (w 0x123c07740a9809e 0x127c07740b59366 0x1d8c04f80b5119a 0xa1c00280a90fea))))) (q (q (q (q (w 0xa240198097132a 0x128a054c04f006a 0x2d64ca8763013e 0xcdc1ee805d12dd) (w 0x23c57589db08a6 0x2d420f80f30166 0xa2404b89950152 0xcc01a8287000a)) (q (w 0x241c48c4097809e 0x2a60c5805d020a 0x14bc4f182b30075 0x2a43f981bb01d2) (w 0x3ba01dc41f01e6 0x12c047848f132a 0xfd401d845315d6 0xcc0278097000e))) (q (q (w 0xd41448287000a 0xd24247891a8067 0x1e6a01dc437086a 0xec0628207118a) (w 0x224368403b80ba 0xa1c002803303be 0xd41448097009e 0x231c0f686428067)) (q (w 0x260c321404f8c72 0xa02054c1ed012f 0xcca059c1a50ade 0x1d940ca40b588d6) (w 0x1ce205ac52f016a 0x2d605a80c9819a 0x1f943f780390ec5 0x24a201cc0b50e8a)))) (q (q (q (w 0x14bc2c1884710aa 0xc408c8810816b 0xcdc4ed8810819b 0x235406c808f16d2) (w 0x1d3a06cc22f000a 0xa2c14487ed00e6 0x7c06c881a80e7 0x15540028b351052)) (q (w 0xa2400287ed00e6 0x1dc019828b050e 0xcec1b2401f806a 0xcec0dd80b28067) (w 0xf541a68b98806b 0x12402e820b13f2 0x116c236852f04d6 0xc404e83eb13a6))) (q (q (w 0x1de117821080e7 0x24612780910069 0x20c45c381530ee9 0xa343fa801f01fe) (w 0x144e38091000a 0x15408d40918122 0x1194468896f07de 0xf741358049030a)) (q (w 0x9040dd812c813b 0x366120818c8167 0x18843448a3f1055 0x265402e811101df) (w 0x20ac048824f117e 0x36400f40f3811e 0x20ac07980050eea 0x1dd2079c3370fea))))))) (q (q (q (q (q (q (w 0x1441a86ff030a 0x208c08c87f51056 0x24440c80f315d6 0x34c077810e81eb) (w 0xa3c3ab805d0316 0x3cc575882301ea 0x24440c801f1056 0x13ea077c7f5066e)) (q (w 0x26dc39b81690702 0x17406982a9002a 0x15fc1fb875704d2 0x2bac20b828f1046) (w 0x20641178027003e 0x277441a40158122 0x26a431186770232 0x8bc0488819003e))) (q (q (w 0xc3c090889a804f 0x18f433b814d156a 0x188431181cb0c5a 0xb9408380e50c36) (w 0x2bd42478791018a 0x9c411804b070a 0x1dd402e802f02fa 0x104401488bf0d32)) (q (w 0x2e41178015011e 0x7c1358049049e 0x3bc3fa88310f72 0x2a00ac0911032) (w 0xe5459a883502f2 0x12c03284b114ba 0x1407787f50f72 0x24440c8411002a)))) (q (q (q (w 0x9e08c838e8017 0x1fd400580299046 0x5400280911032 0x2c57580288017) (w 0x20643fa8015000a 0x14945d9400b8122 0x190432d813b1642 0x1b6404980a30cce)) (q (w 0x9040dd86f704b6 0x20d400285870a5e 0x12408c828d0c2a 0x2064418801f04d6) (w 0x2c19b830b0122 0x143c2a68780802b 0x18f43448a131536 0x6ec12086430cae))) (q (q (w 0x1854002805d0b16 0xa6185801f051a 0x544118aeb011e 0xcdc04888190016) (w 0x211c42a8a9c8017 0x1dd200ac52f0b06 0xa3c338875713ba 0x8bc59a8005002a)) (q (w 0x3be0058453066e 0xdf2014c3370051 0xec3ab80f381b2 0x1dd441183dd030a) (w 0x20d43f381191056 0xa4077c7f501de 0x2c209840f003e 0x7a014c0911032))))) (q (q (q (q (w 0x2c209840f01de 0x1dd2005c0911032 0xa3430a8005013e 0x2e014800b0616) (w 0x162c29782c715ad 0x143406286d48053 0x120c2438a831056 0xfd4014883508fe)) (q (w 0x196c4118a130e1a 0x27c321825b0cae 0x14120858b0376 0x114c3ba828d0c2a) (w 0x24440c830b003e 0x3d61fa841481df 0x23c00281bb04b5 0x7c20e828d0c2a))) (q (q (w 0x46441a85830616 0x2c40c80f51046 0x1d4a077c0ef0122 0x107404787750582) (w 0x14bc3ab83c91032 0x4640028835051e 0x2c40c822f004e 0x9e07787f50122)) (q (w 0x20ac34c84810161 0xa4c52381c7017e 0x208c1fa826b01fe 0x285457a86988237) (w 0x46c3ab80b70176 0x208c1fa89db01ea 0x206400f80ef004e 0x1e5a005c0910016)))) (q (q (q (w 0x17411c402781a6 0x1ce2048c17d0582 0x3be00280e9058e 0x1ada08dc291051a) (w 0x289c5b78a9b120a 0x14185819b1086 0x25341f180ea8243 0x102c22981a309f6)) (q (w 0x19642b7863d11b2 0x163435b80b30cae 0x140908b6f0676 0xc2c00f828d0586) (w 0x2cc190874a8167 0x46c05382910e9e 0x1f9c49a82928167 0x3ae00f826b0906))) (q (q (w 0x5a452b80850ce1 0xcdc1a3841101a2 0x2cd400280bf0a5e 0xa740c9873a81a3) (w 0x16d456f856d0e1e 0x19d442788550dce 0x5a452b866f0ce2 0x1cea08dc52f0b06)) (q (w 0xf4426085a105ca 0x1d3408d84fb09ea 0x174c00580d101ea 0x8bc00f87390582) (w 0xe544a640d18a5e 0x46a090c1a309f6 0x1d341fb81211272 0x3445758417083a)))))) (q (q (q (q (q (w 0x12f45af40d1803e 0xc94005871b02d2 0x2534160830305e2 0x114c23d84810e72) (w 0x160c117801f01a2 0x1d1407587550a5e 0x14f42ca81aa81a3 0x1cea08dc5e50bc6)) (q (w 0xb9438d83d1085e 0x1b8c18887f915be 0x2c19d80850ce2 0x14bc117801f0ba6) (w 0xb9c171844c8243 0x18c2a0826c824b 0x9ac024859105ce 0x24e4090413b845e))) (q (q (w 0x3443a587450eaa 0x209a090c0b30e9e 0x9ca09fc99b16d6 0x9ac02482770312) (w 0x19bc3e9840a82ef 0x5e632f884f113e 0x14cc28389d911e5 0x9dc0bb8571057a)) (q (w 0x10e41f480c502f2 0x12144a6835100ca 0x1624117875108a6 0x24541a4803282f3) (w 0x210c2bc86730866 0x64c1e884ff062e 0x5e427a84f102d2 0x5c09f800b0b22)))) (q (q (q (w 0x7c25d80ed0e72 0x5e19d822f0586 0x16742a0853f02bd 0x22e42eb813d0ad2) (w 0x19bc43d826b0092 0x2532019c671108e 0x13c40ce83e307c2 0xc5c019848f09ea)) (q (w 0x1cec3a2873902da 0x5e2076c745045e 0x12144a68739096e 0x7c161800b01da) (w 0x94400b833b0b12 0x7ac3a280d10e96 0x12e422e813881db 0x242209cc2c31336))) (q (q (w 0x6f439c81e302da 0x5c39d80ed00aa 0x16443a2874b045e 0x9ac14981390016) (w 0x7c0f580d104a2 0xa4c09c800b05ce 0x1d3c068812104a2 0x7ac00f826b0e8a)) (q (w 0x59427a40178166 0x1560c881410976 0x1fac01881190fd1 0x27ea02ac7ed00aa) (w 0x12068c7270a5e 0x154053828f01f2 0x2c17382f50efe 0x29ea02ac2db003e))))) (q (q (q (q (w 0x23a427a8575072e 0x1aba076c1910982 0x3e6420833b178a 0xa3c002837b0ec5) (w 0x21dc118805b014e 0x13a41f183990e4e 0xcec1dc88408243 0x120405387e90a5e)) (q (w 0x48427d8453090a 0x12e43f5859301ae 0x7c53d80f1091e 0x4862a28b4681e3) (w 0x29c30c805b06f5 0x4e6118801f1186 0x464002837b014d 0x3e402d87e9051e))) (q (q (w 0x1fac06b85930462 0x1c9c09c848f0972 0x1dfc078819716e6 0x484093801f01da) (w 0x6e45cb87f880b7 0xc408c878481af 0x13043c38b35014e 0xaec08d40ed8972)) (q (w 0x1407688c3014e 0x7c02d82e5051e 0x33440d405b85b6 0x1459a80a714ca) (w 0xb943c482db051e 0x15402d801f0fda 0x7d202ac0b3002e 0x16e0b682b9115e)))) (q (q (q (w 0x90411785550705 0x7c3f6828f000a 0x3c60598055002e 0x2c9c32181cd0251) (w 0x90415582b7127a 0x3e6117826b0092 0x2424284ff09e1 0x10e421a83510af2)) (q (w 0x3e43b4412790c2 0x296412083830572 0x19d4463863b0dce 0x1f9c18b86710ce6) (w 0x4a60b48117045e 0x4e6241880d09f5 0x190432d80f90185 0x165428f88b90e32))) (q (q (w 0x123c1e884ff04ba 0x8bc2c884f509f6 0x14b400e40c38b1a 0x1c743ac85c305a2) (w 0x19426381410af2 0x1dbc5bc815906a2 0x12141c182a90572 0x9ac02480c308fa)) (q (w 0x114200ec22f0482 0xae4158813710ea 0x8bc00e83830552 0x2c2c881290272) (w 0x7c2d7837d0482 0x4c0a78442803b 0x12142418009001e 0x8bc02d81588187))))))))) (q (q (q (q (q (q (q (q (w 0x13ec08b87e701da 0x30c5d284ff0972 0x7c2d7837d0482 0x7416185a31336) (w 0x15141de8a34803b 0xa3c59a800480b7 0x7ac00e80a701db 0x5c07880550166)) (q (w 0x1864059808b003b 0x49a07cc01d002e 0x21ec13b80c514e2 0xb0c3288569109e) (w 0x2b43f58643025a 0x6ec12080310676 0x4e2056c01f0b22 0x2e9208bc7e7022e))) (q (q (w 0x2c25c899b14ce 0x1fa401880ad0fd6 0x1fcc1be8763022e 0x154078801d01f2) (w 0x5e05981eb002e 0x57200ecbbb0069 0x123c3bf816f05ea 0x75c00580c501c2)) (q (w 0x29ec1a881330a1a 0x7c229847f090e 0xcba02ac3f5002e 0x2cf408980b715ea) (w 0x1543ea80ad81ea 0x4643f583f50ec6 0xdf41ee801d0fd2 0x1fcc0f58017051e)))) (q (q (q (w 0xfd40568aea803b 0x74045861880ab 0x22e48f877e803b 0x72056c0e70cd1) (w 0x3bc3aa401d8522 0xa3400e874b0232 0x1d52059c01d0e8a 0x5c0598031035e)) (q (w 0xa343a240b3803a 0x38600e80ef003a 0xc7c1b2807f1085 0xe741d086850692) (w 0x2aec02f84490a3a 0x248419b8347072a 0x3d40258b3d011e 0xa341fa873f082e))) (q (q (w 0x132c0eb40e78e9a 0x2534078c35101df 0x2bdc073847f090e 0xfd400b83dd0e8a) (w 0x39e00e80b30e9a 0x253443580c50a19 0x114c23f848709c6 0x2cf403e40f987ea)) (q (w 0xbd407c80f50096 0x136400f85cb093e 0x1cec1fa873f002e 0x1c8409987b080fb) (w 0x1f400582cd0c6a 0x1ce4073873b02de 0x1d3439f83f501b6 0x1d5400b83dd0166))))) (q (q (q (q (w 0xd2059c01d0e8a 0x1d14146800516de 0x7407080b30e96 0x21428180b4803b) (w 0x5a059c8550a5e 0x1daa05ac01d0192 0x3b405a40c98582 0x6143ac40b5803a)) (q (w 0x25c42618a3081b7 0x9040c6877281c3 0x7400b828f000a 0x33a073c0b5003e) (w 0x26404d80af009a 0x9040dd80350706 0xb9c2c8826b0092 0x13605a837c806b))) (q (q (w 0x35416d8511135d 0x1c8415486fb0706 0x168c07080c116f2 0x1da419d80350016) (w 0x134120818d0ede 0x5c073801f045e 0x244c06d4035803a 0x2c1c337822f062e)) (q (w 0x2c062848f05ce 0x4cc056850d03ae 0x1c5423f8a5d06a2 0xd41fa89db00aa) (w 0x7418581eb002e 0x20ca026c0e7003e 0x15a42ab850907b6 0x22e409e88eb0ab6)))) (q (q (q (w 0x21ec42386e7149a 0x19d428f85410a7e 0xc5c2ec866f0ce2 0x1644117826b0092) (w 0x51c041405585ce 0xd41fa80bb016e 0x3cc00f4035809a 0x56400e8017016a)) (q (w 0x1daa026c0e7006a 0x5c00f837d01b2 0x13408c80b5003a 0x1ce201ac0e7006a) (w 0x1d4400f801d013a 0xd43a5833b002e 0xcf4071850c809b 0x11fc2df80030012))) (q (q (w 0x97c38a8aeb15b2 0x9ac1498265047a 0xfd400e830b003e 0x2d43aa81190e9a) (w 0x15204cc04d006a 0x5c025848f105e 0x7c00e830b03d6 0x1d5402681190e9a)) (q (w 0x1560058035016a 0x20bc1a880ef00f9 0x15423f8487129a 0xf743a6801d0016) (w 0x2d43aa804d0232 0x253200bc035002e 0x168c39080c101c2 0x4643a68099002e)))))) (q (q (q (q (q (w 0x2d401a8755009a 0x7655a80fa802f 0x92a01ac1cb0b3d 0x20740ee404d81a6) (w 0x15613580490fd6 0xa7a03ec2e71341 0x21a04cc71310aa 0x26408f40878582)) (q (w 0x6b43f540998b2e 0x244c0409b8efe 0x2b62978332813b 0x2be40d805d13f1) (w 0x2c0c35580b30fe5 0x2c52380d303de 0xf140578a310faa 0xd6419b82a9051a))) (q (q (w 0xfa41fa841d04d2 0x2fc1c585790afe 0x7c1a4808314ee 0x74a05ac0b9002e) (w 0x15142f085190436 0x215454787f2816f 0x125c21486ab1682 0x2ee523859301a6)) (q (w 0x2ec3f688a1014d 0x243ea80b70016 0x9a41a282a9051a 0xfa42be83f7083a) (w 0x2fc1c585790afe 0x5c00f826b14ee 0x2605c8083016a 0x1644069849708a9)))) (q (q (q (w 0x24205ac995148e 0x2de053876d01a6 0x2d405dc7ed1036 0xd1c3e0841d011e) (w 0x240018017003e 0xfd41f48579051a 0x2d5401a85d2819f 0x34c11780a701ca)) (q (w 0x209440d82e7019a 0x7c13580490fda 0x115c08e4035802e 0x1fbc3f9829f0352) (w 0x21b442a86e70e2e 0x1aac35786b11682 0x46406984970852 0x16441358049148e))) (q (q (w 0xfd40678387006a 0x2c146801707d2 0x22c3f940cf803e 0x2654026807d0ae6) (w 0xbec01a8167016a 0x72402380430082 0x273c151854b0a32 0xde41ce85ad03e6)) (q (w 0xd1c2c08375070e 0x1054047826104ca 0x7c00580cf15b2 0xa340048003002e) (w 0x1fac01c87f2806b 0xf7402e8ad48073 0x291a045c9950083 0x1462045c08b01a6))))) (q (q (q (q (w 0x2d60eb80470bb6 0x2d4045c08b0175 0xcdc1a385810e42 0x2b6420a826104ca) (w 0x240018017003e 0x2da01ac035051a 0x7c3f6881b019a 0xd41fa828d002e)) (q (w 0x188402e822a816b 0x265452380d30216 0x107419b8040816f 0x291c05b80d3011e) (w 0x26541ff80ff0072 0x10408c8a468083 0xd41fa80b50083 0xd600b801f051a))) (q (q (w 0x1fb405381c30e61 0x1e416d8a470f12 0xfc0d3819f0bc2 0x75c21b8af7007a) (w 0xa3400b80ff083e 0xe842e0828d0116 0xcdc1a38395073e 0x15dc2be8511082a)) (q (w 0xc00b801f006a 0xa3402040358012 0x7c19b80af00f3 0xfa41ab8349002e) (w 0x2ea045c009006a 0xa3413280410656 0xd41ab8017003e 0x106045841d0012)))) (q (q (q (w 0x1e440d8ae51351 0xd5c1a48017003e 0x105419b8009006a 0x260208417011e) (w 0x165c3b580870fd5 0x1064348726806b 0x1e62c880d316aa 0x1fac043c0d70e5d)) (q (w 0x135c0c980790ed6 0xde41ba8169091e 0x17ec45d893080f3 0x14bc431883e8117) (w 0x13f4045877f0b06 0x1ec10f82190a32 0x11c0ce803d007e 0xfd41ab8af7086e))) (q (q (w 0x123c07f837500f2 0xd8402a403f82d2 0x12fc28c804d0392 0x3c04783c50796) (w 0x3d4317841d0afa 0x5a401f8347082a 0x7c27884fb091e 0x5c07f80eb014e)) (q (w 0x2c002800909b2 0xabc00e403f8006 0x1fc4547822f13ce 0xb9c13580490ede) (w 0x190442a8a5f02b6 0x1c6438986790cce 0x14146803e803b 0x3d41d080b0807f))))))) (q (q (q (q (q (q (w 0x64c27d404787ea 0x4c44fd877f0e4e 0x29c00f852f0fd6 0x5c07f828d01d6) (w 0x24023800b09b2 0x19e411789dc80ab 0x17ec5aa87190ed6 0x11c02a84f1091e)) (q (w 0x3ac053801f007e 0x136400b80ff051a 0xfe002800b0012 0x7617385910039) (w 0x2114023c48f09e1 0x5c00f82e7003a 0x123c0ab40558016 0x1fac164845f00ae))) (q (q (w 0x1c244d48a8f053e 0x1b3c509862510f6 0x1d8c29785070db2 0x23c1c380550fde) (w 0x15bc20a8417068e 0x12401f855d07d2 0x29c003801f04d6 0x5c07f828d01d6)) (q (w 0xc005800909b2 0x22040bb403f800a 0xca454784a10592 0x211c42a884f1096) (w 0x26a430e861b1246 0x17419f833901a6 0x1243f787630fd6 0x17ea02ac59104d6)))) (q (q (q (w 0x23c02a801d008e 0xfc19b80f5083a 0x3ac053800b003e 0x136400b80ff051a) (w 0x11e201fc0050012 0x5140a1845f0036 0x19c4427862914be 0xb0401683130cde)) (q (w 0xb9c2c8826b0092 0x1c7406983428037 0x6740a4801b0ed6 0x136407f838707c6) (w 0x1daa00dc16905ce 0x72403e80d3010e 0x3c0e8821707c2 0x23c27a81690036))) (q (q (w 0x1054317841d0afa 0xed428f802f066e 0x123c02b8597023e 0x29c005801d0bf6) (w 0x136400b80ff01d6 0x6e0038003003e 0x85c1f081c903c1 0x18bc2be800f03a2)) (q (w 0x3fc0018347082a 0x9c255402f802e 0x524016814508be 0xbc1c383e3033a) (w 0x13d4314863b0c3e 0xb0418986710ce6 0xb9c135804902fa 0x165c08f83b50a3e))))) (q (q (q (q (w 0x2c00e85fb091e 0x5c07f80eb014e 0x1e02013c01f09b2 0x1dac016c9a91316) (w 0x123c02b83d1004e 0x29c005801d0bf6 0x136400b80ff01d6 0x6c0038003003e)) (q (w 0x1fac02a802c8037 0x3d420e808f0036 0xc01f83d10d7a 0xa3407580a7003e) (w 0x2426c801701fe 0x74a00dc00b000a 0xef41e0851903d2 0x7c002828d04d6))) (q (q (w 0x29c450801e804f 0xb6154800b09b2 0x1dfc393819300d9 0x1fac297813113f6) (w 0xcdc04e8027005a 0xfd420e804504d2 0xe2c2bf857d07ee 0x6c0418a77017e)) (q (w 0x29c05c801f0016 0x5c07f828d01d6 0x6e002800909b2 0x241ba83151685) (w 0x123c0b48866804f 0x29ea016c4f109f6 0x29dc05f83f7008a 0x10452a8552805f)))) (q (q (q (w 0x1d8c310817b0dce 0x1c9c04782311352 0xf4435e83e3083a 0xfa41fb802d14f6) (w 0x164c017805d0af2 0x15bc515403f81a6 0x1af4047802d1352 0xfc20a8417066e)) (q (w 0xbc02e859301a6 0x1fac25c8056805b 0x160c297802f005a 0x3ac0538007003e) (w 0x2426c801701fe 0x48c3b5402d804e 0x5440a6822700ee 0x19d4316863b0dce))) (q (q (w 0xc5c0e5866f0ce6 0x17417281731592 0xe1c40e804d0f0e 0x123c3d084b90982) (w 0x5c00f826b0092 0x27743b5402f845e 0xf442ab86ed0cf2 0xbc297805709e2)) (q (w 0x20c0038017045e 0x1d62017c0090172 0x23c4d4403f8332 0x19c433980b30c3e) (w 0x130401f82c113ba 0xc0201fc22f091e 0xe6411d819d041a 0x9942a383e30736)))))) (q (q (q (q (q (w 0x107442f800f04ce 0x13d435e84150c5e 0x1c00b80ff09e2 0x2e40418027051a) (w 0xfc01740418012 0x7c00b84d9014e 0x3fc07580410012 0xa340168009002e)) (q (w 0x10740228a5c805b 0xb453b80bf07ee 0x14004801b004e 0x6e06487ea8013) (w 0x17414f8959021d 0x2c0b4803501a6 0xf2c1e0854509f2 0x29c00b801f0a7a))) (q (q (w 0x1bc0ce402789b2 0xb627c83cf00d6 0x1c9c2c1852f02c1 0x8bc2c188a2805f) (w 0xd61e883e1005e 0x26c01fc01d0bf5 0xb424784bf0083 0x3fc00f800b006a)) (q (w 0x9c26c80a7002e 0x58c184404586aa 0x16c1e181d10086 0xa8c09a857709de) (w 0x1e8409085df005a 0x7c1358355008a 0x114c013801701fe 0x21542c185b6805b)))) (q (q (q (w 0x5a406883130ce2 0xb4c02d851911da 0x7a40fd864d03a6 0x9413482d90552) (w 0x15ec2ca83370042 0xcd416d82a30aee 0xc5409085df0832 0x29c003801f04d6)) (q (w 0x20c05f802709b2 0xf7c0174021847a 0xbb43b540258e4e 0xc0c42388550dce) (w 0x24c42c186710cea 0x26401f822f0a3e 0x961358049004a 0x6c16089ff0eb1))) (q (q (w 0x26c026801d0abe 0x13e40b480250326 0x7c010800b006a 0x6e26c80a7002e) (w 0x12f425f80410015 0x7c016801b091e 0x120423d8453002e 0x8f426c8483014e)) (q (w 0x3e007829a8037 0x8f400786f90035 0x6e146848108f6 0xe200eca471035) (w 0x291c20f80d3020a 0x2b4053402181fe 0x7c010876d0fda 0x2c1c30d4021802e))))) (q (q (q (q (w 0x291c02e87ed020e 0x2b64011808f05e6 0x67c07e8003007a 0x123c1df83cd0996) (w 0x4cc0eb80c50016 0x3c1fa83510a1a 0x46423f8487003a 0xffc07f823d0042)) (q (w 0x5c146801b08a6 0x14004801f04d6 0x2605081528007 0x259c0e683d50361) (w 0x1a2408689e714fe 0x1a9c35186250c82 0x17419d826b0092 0x243b6401b845e))) (q (q (w 0x291c40888250fda 0xc00b801f083e 0x6bc0974009800a 0x62c12140218062) (w 0x34c02e80210fd2 0x2f419d80728043 0x8440888250fda 0x5c00f8009003a)) (q (w 0x2962004c003000a 0x8bc03982351092 0x274a00ec33b017a 0x17bc00e87ef165a) (w 0x2544fc834b069a 0x12405e833b014a 0x761f5805d04d6 0x3ec2608a370d21)))) (q (q (q (w 0x18fc0ff89e70016 0x9ac02486770cca 0x7c00b80d30b26 0x7400b4021845e) (w 0x76018801f025e 0xe440e6835d0d19 0x2c260811a8047 0xb6c1738025861a)) (q (w 0x199c312827f021e 0x9e00f801701a6 0x1e4c3d282ed0959 0x1c343c0830700ee) (w 0x1a3435986d90dda 0xfcc4fc834b004e 0x136413580490002 0x81429780d30122))) (q (q (w 0x5c117802300ba 0x98c55a4023803e 0x8bc00b80231526 0xf5409240238a5e) (w 0x2ad43c0807702ee 0x1a243738a95057e 0x2154042884f0c7a 0x26a430e861b0c42)) (q (w 0x7c06985930046 0x8e297822f002e 0x1dc52f83ab0249 0x2a540108329044e) (w 0x213c425863d0dce 0x1884311884710aa 0x34c2c9861d0c36 0x8bc00b805d003e)))))))) (q (q (q (q (w 0xd6c2ab40218a5e 0xfcc35986ed0e7a 0x9ac0248001004e 0x34c048822f00ba) (w 0xcfc297801f002e 0x77416d80248003 0x26a400081cd01ca 0x8c19f8021021e)) (q (w 0x1242c182050f0a 0x17400f80d304d6 0x61178813002e 0x2aa2010c17d02b1) (w 0x72c154888f10ea 0x2bcc4db81b3039a 0x1240478021075a 0x204c069841f04d6))) (q (q (w 0xb9c461800a8043 0xca4247817705b6 0x5c00f80d30b26 0x212c31e8227156a) (w 0x186c3108847109e 0x29c01089a90c3a 0x1fa4409822f0002 0x5c001805d003a)) (q (w 0x2426c801f000a 0xb0c0618ba48003 0xec40d8401d8972 0x1b9c1b481110296) (w 0x19d40e689150c3e 0x12418b8ac90ce6 0x86117805d04d6 0x5a418b86130ce9)))) (q (q (w 0x8bc27884f507a2 0x14bc19987688047 0x197c0aa402588a6 0x5403485730aca) (w 0x114c012833b13a6 0x740068023002b 0x12e40608017003e 0x1c25c85eb05b6)) (w 0xf440b48020803b 0x10c4f109ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12885614644),(1,1744948),(2,1474612),(3,163),(4,15033958452),(5,2080894),(6,16913277052),(7,119860593524882),(8,32039670540123508146487300),(9,119860593524883),(10,4503242166495619758957057899159577),(11,24),(12,1603346896071262244),(13,103064099344969521332166678),(14,1148541614467743809),(15,54),(16,4564091872693161855857176017821721),(20,114861087508170787311091741),(21,238711673119252502),(25,794795892896054901814881402935),(27,64987621689287597072547865),(29,7933045760948537917465),(36,1491011),(37,999920077985456290),(38,963857185367072791),(39,10958320841864079884313),(44,2508973384400476708876),(49,4686036009554215944240),(50,123709488251087),(52,67103315764154141648650265),(56,123709756727446),(63,67405289081771194986889352),(64,117661971955737),(65,9798992004),(68,5704687641),(70,1878069771875557396),(75,1955580069388444925960),(83,16912449632),(84,64079709506160151887028232),(85,176478999117872),(96,17114521807),(97,9335065932723857768513),(110,69122391344485062730002776147760783385),(111,49183585942887606744814765621750415368),(114,2287643989510319185942),(116,8389099573),(120,118211795869855),(122,120960709206212),(123,968391024382836761),(125,262463237744594294381683556356),(129,6652843301376687705718196378181638),(132,210470359745753296268953829384),(138,3457018419702944014752005688074706367178522632),(149,116551789543449),(157,114852638899392727065567287),(158,1720444882952609847),(184,11806488200064608182289),(193,24696938593),(199,229255959896100),(223,37780887443024900887027720),(224,1387137825643855877),(231,38388006882151508784439321),(234,15385543892921120956469),(235,122060220833990),(236,1013428127416975519),(242,22012502021),(243,311992928795602618697247981598),(246,116560312344597),(257,963869286505037845),(261,486435494369435673),(263,162731278065689),(290,4280036467407403032595),(298,9334863232798682423321),(342,11437553313092724842521),(353,16980386011),(357,202317387923501),(359,1261090910469521416),(362,1139514621721690274),(375,1013428127551463569),(377,864777999537676313),(379,1711436585663029340),(380,373829007789203463),(386,1139534415615606868),(400,139103322153153),(401,76472860107361394892087380),(416,1387177408264028205),(419,13691822212),(443,11363757328498918924313),(477,180324470562833),(550,38085258972469627871150124),(556,1071978771534889126),(580,229255422582804),(589,1720444883154100286),(611,1013428127551193233),(673,1711436585126035516),(758,1769950938648330244),(759,1787965337157812228),(774,3481873),(775,3547409),(785,3514649),(786,3547417),(794,1148557007965921442),(797,3449129),(798,3481897),(800,3547433),(801,169328347856916),(809,2531609),(813,3547445),(836,3481929),(841,14610298737421724516418),(861,162730137034769),(862,14027366532),(874,3578907068569640706070),(941,14021128846213328175164),(960,180325276221465),(980,1391626030229389320),(985,118210788761747),(1034,1711436586065240109),(1053,1139532216055480348),(1059,3416421),(1062,981901280825409620),(1063,3383607),(1066,3416445),(1070,8302034753246612160657),(1085,3383679),(1088,2576128490155799620174094440783916),(1103,3416405),(1123,3416373),(1154,2531625),(1168,810731505945059460),(1170,3023145),(1175,105565197107255),(1176,11806488200064608370720),(1205,180326417088537),(1226,105559626096665),(1235,1261038134381191175),(1241,122060220833942),(1245,10330415389651463372805),(1246,162731277991944),(1265,1878069771338743844),(1267,162730942447641),(1289,3481957),(1298,1531274456545337369),(1317,14647012062339038109700),(1318,14093884494344469831742),(1326,119860593524933),(1327,11437512784544503373843),(1335,1148557007630377119),(1341,981897982156210240),(1343,180325611864089),(1351,208915733127228),(1356,195720855248932),(1357,162731278073864),(1370,162730942341125),(1380,2398355979149968146440),(1386,2951785314162053398536),(1388,117112082432132),(1390,557137400726875964603970633879),(1402,118211594076295),(1403,118211594150023),(1422,118211795796118),(1424,162730942431257),(1434,8389140533),(1438,120960574963845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1561419 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xf8c007c013001d 0x24c40b482f309f6 0x123c25d84b10066 0x162419d82e70042) (w 0x215406e4013845e 0x147c29f83d90276 0x12429780630416 0xcec173859104d6)) (q (w 0x12dc0094023845e 0x6a009c2e70042 0xfa421c8403018a 0x30c0328351096e) (w 0x29c161801308a6 0x5c26c801f0046 0x4e00585890676 0x7c24280150019))) (q (q (w 0x4c040400d802e 0x3442e4013802e 0x1e14247884d0326 0x314065813d00e2) (w 0x18ec52f811501be 0x19bc339884f10f6 0x9ac02489311592 0xb9c2c8801700ba)) (q (w 0x361178813003e 0x5c006817d0ed1 0x14b40558930801b 0xb5426385c302d2) (w 0x14f42a48063014e 0x31407281c908b2 0xd4425b85790872 0x1c00b800d00ca)))) (q (q (q (w 0x7c173859109b2 0x1824033400d845e 0x17b409e80cb076e 0x2ad406f811500ea) (w 0x21ec31d860d14be 0x19d40e681cb109e 0x5c4564866f0ce6 0x34396818707be)) (q (w 0xb9c0098813045e 0x20400e800b0b22 0x9ac00b804900ba 0xdb4033400d803e) (w 0x284303860b00c2 0x44403a80cb1496 0x9ac024810f00b2 0x1a34307862507be))) (q (q (w 0x5ec3b140138776 0x7340e581b70026 0x19044f38b21156a 0x1c9c11883bb0d1a) (w 0x4e00b805d003e 0xb0c26381d914f5 0x187416740158fe6 0x54238808d00d2)) (q (w 0x2840b5877f0976 0x5a42c4801700ba 0x44200ac0130ec6 0x1a1408789a70206) (w 0x17413580490c3a 0x13ec1e88a7e8037 0x44422986210d12 0x1743b180a1144a))))) (q (q (q (q (w 0x4200ec89f002e 0x11bc56a81bd05f2 0x289406581090812 0x64c3b1877f0142) (w 0x5400d889f003a 0x1fac02e85890026 0x343f787e90676 0x1400b80030002)) (q (w 0x141468009003e 0x8a40db8b208003 0xc49282ca8007 0x17412780a88007) (w 0x140bf8768800b 0x16000801f0482 0x14c4dd86530381 0x3602e80968013))) (q (q (w 0x9e2004c0a30011 0x231c42786430202 0x9044de86390c6e 0xce4349401180ba) (w 0x126c0f287810bde 0x195c43d8689149a 0x40413886430ca2 0x9041358049018e)) (q (w 0x4e2c8801107ba 0x7a00ac7a90c85 0x93c00b80ff125e 0x3c441d401b8002) (w 0x4c00a808f082e 0x164402e8011039a 0x1dbc1fa8a6f0016 0x5fc4ca876b0eb2)))) (q (q (q (w 0x95400f824102ea 0x5c07f8001049e 0x11fc243800e8027 0x1c0608635001f) (w 0x4c07b8016803b 0x84101800c8043 0x93c12a801f0482 0x4c00b80ff0002)) (q (w 0x7c120800c8027 0x412781ed001b 0x4c002402182fe 0xc1427d4005802e) (w 0x4e0cd82ef0646 0x4c396804f0d75 0x2044161801b0376 0x95400f8241101e))) (q (q (w 0x5c07f8001049e 0xe8403f4013800a 0x2cf435e834700be 0x2bdc007804b01ea) (w 0x1e2410f873101e2 0x18f41568a9b0d76 0x190c3288657109e 0x1740dd809f0016)) (q (w 0x206c3b683f5003a 0x95400f82410642 0x5c07f8001049e 0x14009801b000e) (w 0x3e0448000800b 0x5a002c017000a 0x14400a400f801e 0x8400b40138146)))))) (q (q (q (q (q (w 0x764177884c8037 0x203c3c2872d00e2 0x5f404487e91022 0x44406280cb02d2) (w 0x188c04f81bf021a 0x6c05383770cb2 0x7c0008241000a 0x6e00b805d002e)) (q (w 0x2b7423d848114b9 0x1c0eb89b30096 0x2a003c3f500ca 0x7600384b9151e) (w 0x1e1c0b5805d020d 0x27c00f84c1009a 0x2202010c001002e 0x205429a845f0a7e))) (q (q (w 0x16d42db85d50ba2 0x8400585910b2e 0x161c1358049091e 0x207432c862310f6) (w 0x194432d870d003a 0x5c00f824106ee 0x8600d8001058e 0x114c397819b09e9)) (q (w 0x6ec14980290d76 0x3fc135801d0042 0x18f4163801b049e 0x196c38686571426) (w 0x7c000824106ee 0x114c07a401d802e 0x14bc2a1875b066e 0x1c3432b8a13058e)))) (q (q (q (w 0x1405383770cb6 0x5c00f80010482 0x29c00d801d1036 0x27c006401b800a) (w 0x6c00b817f0002 0x6e0028772801b 0x1d8c00d8b350001 0x17400a401d801a)) (q (w 0x9dc5098018802b 0x1224321865f0cae 0x90457a80c50376 0x1224342896a8033) (w 0x6404187b30692 0x5c00f8ad9011e 0x14bc1fa80010b0e 0xebc22640198036))) (q (q (w 0x83c4b584df0a9e 0x18e434286c30dc6 0x3a400189e30566 0x1dbc01b83dd0376) (w 0x14bc00c8b3d08a6 0x6c1fa80170002 0x14bc24486848033 0x86047834912d6)) (q (w 0x2b6401089211639 0x5c000824f01fe 0x79a010c01b07ea 0xec31c8175041e) (w 0x3a401b81d50006 0x114c3b783dd0a5e 0xfd400c8021167a 0xc2c00d80170002))))) (q (q (q (w 0x409580168007 0xe006801d0006 0x12e43ac81cf0015 0x1da4003848f0976) (w 0x5c00f800f0eda 0xc00280a70002 0xe006876b001a 0xacc07d818f0c39)) (q (w 0xac122810f058a 0x12402e81bb01d2 0x242c380d304d6 0x7c00b80030482) (w 0x241459040078002 0x2611481b50682 0x2e04f87a906ed 0x1c240c1847505ed))) (q (q (w 0x2a644238a130dc6 0x3ec35c836f06e2 0xacc0e680930bde 0x2400980150016) (w 0x2240dd80e90022 0x904135804900ba 0x5c00180d30b26 0x1c0008587003e)) (w 0x29c36a8772800f 0x140008241000e 0x7c00b800301a6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h50 h56 h64 h78 h92 h115 h116 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u128 := (R u124 (R u116 (R u92 Z3096 92) 116) 124)
  have u108 := (R u124 (R u116 (R u92 Z3098 92) 116) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561419 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),Z2135,Z3337⟩,⟨(R u1 Z408 1),(R u92 Z1373 92),Z2366,Z3651⟩,⟨Z566,Z1595,(R u50 Z2551 50),Z3873⟩,⟨Z791,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1187 20),Z2181,Z3436⟩,⟨Z472,(R u85 Z1487 85),Z2394,Z3710⟩,⟨Z619,(R u92 Z1644 92),(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨Z830,(R u101 Z1938 101),Z3129,Z3992⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1239 57),(R u37 Z2291 37),Z3515⟩,⟨(R Z506 u78 78),Z1516,Z2418,Z3758⟩,⟨Z690,(R u50 Z1729 50),(R u56 Z2815 56),Z3923⟩,⟨(R u50 Z903 50),(R u101 Z1987 101),(R (R Z3205 u122 122) u128 128),Z4037⟩⟩,⟨⟨(R Z272 u5 5),(R u92 Z1317 92),Z2340,Z3575⟩,⟨Z541,Z1557,(R (R Z2458 u44 44) u64 64),Z3826⟩,⟨Z767,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2919 57),(R Z3945 u78 78)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2046,(R (R Z3259 u123 123) u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),(R Z2141 u44 44),Z3384⟩,⟨(R u65 Z440 65),(R u124 (R u92 Z1427 92) 124),(R Z2377 u78 78),Z3656⟩,⟨(R Z587 u44 44),Z1600,(R (R u50 Z2563 50) u52 52),Z3877⟩,⟨Z795,(R u37 Z1906 37),(R u57 (R u50 Z2954 50) 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 (R u20 Z1195 20) 56),(R Z2193 u44 44),Z3452⟩,⟨Z476,Z1500,Z2401,Z3716⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),(R u121 Z3143 121),Z3999⟩⟩,⟨⟨Z139,(R u57 Z1251 57),(R u101 Z2311 101),Z3522⟩,⟨Z516,Z1520,Z2425,Z3762⟩,⟨Z724,Z1765,(R u115 Z2851 115),Z3927⟩,⟨Z936,(R u101 Z1997 101),(R (R Z3210 u122 122) u128 128),Z4044⟩⟩,⟨⟨Z331,(R Z1339 u122 122),Z2344,Z3598⟩,⟨Z546,Z1561,Z2463,Z3830⟩,⟨Z777,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2923 57),(R Z3950 u78 78)⟩,⟨(R u85 Z1060 85),Z2064,Z3317,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),Z2152,Z3401⟩,⟨Z460,(R u124 (R u92 Z1439 92) 124),Z2383,Z3663⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R u116 (R u115 Z2621 115) 116),Z3881⟩,⟨Z810,(R u37 Z1913 37),(R u57 Z3012 57),Z3980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 (R u20 Z1201 20) 56),Z2214,Z3500⟩,⟨Z480,Z1506,Z2409,Z3722⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 (R u65 Z1698 65) 101),(R u56 (R u50 Z2765 50) 56),Z3909⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),Z3178,Z4008⟩⟩,⟨⟨(R u20 Z155 20),Z1305,Z2325,Z3563⟩,⟨Z521,Z1539,Z2429,Z3776⟩,⟨Z749,(R u115 Z1808 115),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3934⟩,⟨(R u115 Z981 115),Z2011,(R Z3232 u64 64),Z4050⟩⟩,⟨⟨(R Z352 u69 69),Z1358,Z2348,Z3615⟩,⟨Z551,Z1569,(R (R Z2482 u108 108) u128 128),Z3835⟩,⟨Z782,(R u37 Z1885 37),(R u57 Z2927 57),(R Z3956 u78 78)⟩,⟨(R u85 Z1065 85),(R u57 Z2076 57),Z3322,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4123,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R (R Z2167 u108 108) u122 122),Z3427⟩,⟨Z466,(R u85 Z1475 85),Z2389,Z3670⟩,⟨(R u92 Z605 92),(R (R Z1632 u28 28) u64 64),(R (R u115 Z2646 115) u123 123),Z3886⟩,⟨Z822,(R u101 Z1934 101),(R u57 Z3111 57),Z3986⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1230 u84 84) u120 120),(R (R Z2221 u108 108) u123 123),Z3509⟩,⟨Z495,Z1512,Z2414,Z3745⟩,⟨Z678,(R u50 (R u36 Z1724 36) 50),(R u50 Z2770 50),(R Z3918 u78 78)⟩,⟨(R u20 Z897 20),(R u37 Z1974 37),(R Z3182 u64 64),Z4016⟩⟩,⟨⟨(R u36 Z159 36),(R Z1312 u28 28),Z2333,Z3569⟩,⟨Z532,(R Z1550 u78 78),Z2435,Z3783⟩,⟨Z759,(R Z1813 u100 100),(R u57 Z2914 57),(R Z3940 u78 78)⟩,⟨(R u20 Z1001 20),(R u56 (R u36 Z2023 36) 56),(R Z3236 u64 64),Z4055⟩⟩,⟨⟨Z401,(R Z1365 u28 28),Z2354,Z3619⟩,⟨Z557,Z1583,(R (R Z2486 u108 108) u128 128),Z3861⟩,⟨Z787,(R u101 Z1891 101),(R u121 Z2940 121),Z3962⟩,⟨(R u85 Z1073 85),(R u121 Z2100 121),Z3328,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R Z2138 u44 44),Z3339⟩,⟨Z429,Z1384,Z2367,Z3652⟩,⟨Z567,Z1597,(R u50 Z2560 50),Z3874⟩,⟨Z792,(R u101 Z1901 101),(R u57 (R u50 Z2951 50) 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u56 (R u20 Z1189 20) 56),Z2188,Z3437⟩,⟨Z473,(R u85 Z1488 85),Z2395,Z3712⟩,⟨Z621,(R Z1656 u128 128),(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),(R u121 Z3132 121),Z3996⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2299,Z3517⟩,⟨(R Z507 u78 78),Z1517,Z2420,Z3759⟩,⟨Z692,(R u50 Z1732 50),(R Z2832 u51 51),Z3924⟩,⟨(R (R Z931 u84 84) u114 114),(R u101 Z1988 101),(R (R Z3206 u122 122) u128 128),Z4039⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u92 Z1325 92),Z2341,Z3577⟩,⟨Z542,Z1558,(R Z2459 u64 64),Z3827⟩,⟨Z772,(R (R u36 Z1840 36) u44 44),(R u57 Z2920 57),(R Z3946 u78 78)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2052,(R (R Z3260 u123 123) u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z2142,Z3385⟩,⟨(R u65 Z443 65),(R u124 (R u92 Z1430 92) 124),(R Z2379 u78 78),Z3658⟩,⟨(R (R Z588 u28 28) u44 44),Z1606,(R (R u50 Z2565 50) u52 52),Z3878⟩,⟨Z796,(R u37 Z1907 37),(R u57 (R u50 Z2955 50) 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1197 56),(R Z2194 u44 44),Z3454⟩,⟨Z477,Z1501,Z2404,Z3718⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R u121 Z3144 121),Z4000⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u101 Z2317 101),Z3524⟩,⟨Z518,Z1521,Z2426,Z3763⟩,⟨Z743,(R u36 Z1770 36),(R Z2856 u120 120),Z3929⟩,⟨(R u20 Z941 20),(R u101 Z1998 101),Z3211,Z4045⟩⟩,⟨⟨Z333,Z1341,Z2345,Z3610⟩,⟨Z547,Z1562,Z2465,Z3831⟩,⟨Z778,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2924 57),(R Z3951 u78 78)⟩,⟨(R u85 Z1061 85),(R u57 Z2067 57),Z3318,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),Z2161,Z3412⟩,⟨Z462,(R u92 (R Z1441 u84 84) 92),Z2385,Z3665⟩,⟨(R u92 Z594 92),(R (R Z1629 u28 28) u64 64),(R u116 (R u115 Z2623 115) 116),Z3882⟩,⟨Z812,(R u37 Z1915 37),(R u57 Z3015 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1202 56),(R (R Z2217 u108 108) u123 123),Z3501⟩,⟨Z481,Z1507,Z2411,Z3724⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 (R u65 Z1703 65) 101),(R u56 (R u50 Z2766 50) 56),Z3913⟩,⟨Z883,(R u37 Z1971 37),(R Z3179 u64 64),Z4013⟩⟩,⟨⟨(R u36 Z156 36),(R Z1309 u28 28),Z2329,Z3564⟩,⟨Z522,Z1541,Z2430,Z3778⟩,⟨Z751,Z1809,(R u56 (R Z2882 u52 52) 56),Z3935⟩,⟨(R Z983 u84 84),(R u36 Z2016 36),(R Z3233 u64 64),Z4051⟩⟩,⟨⟨Z358,(R Z1362 u28 28),Z2349,Z3616⟩,⟨Z554,Z1571,(R Z2483 u108 108),Z3840⟩,⟨Z783,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),(R Z3959 u78 78)⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),Z3323,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1166 85),(R Z2168 u122 122),Z3432⟩,⟨Z469,(R u85 Z1478 85),Z2390,Z3680⟩,⟨(R u92 Z608 92),(R u92 Z1633 92),Z2700,Z3895⟩,⟨Z823,(R u101 Z1935 101),(R u57 Z3112 57),Z3987⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1233 u84 84) u120 120),(R Z2222 u123 123),Z3510⟩,⟨Z500,Z1513,Z2415,Z3746⟩,⟨Z683,(R u50 (R u36 Z1726 36) 50),(R (R Z2802 u114 114) u120 120),Z3919⟩,⟨(R u50 (R u20 Z898 20) 50),Z1983,Z3183,Z4034⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1313,Z2335,Z3570⟩,⟨Z533,Z1553,Z2439,Z3820⟩,⟨Z762,(R u36 Z1819 36),(R u57 Z2915 57),(R Z3941 u78 78)⟩,⟨(R (R u20 Z1010 20) u28 28),(R u56 Z2025 56),Z3251,Z4056⟩⟩,⟨⟨Z402,(R Z1366 u28 28),Z2356,Z3620⟩,⟨Z558,Z1586,(R (R Z2487 u108 108) u128 128),Z3866⟩,⟨Z788,(R u101 Z1894 101),(R u121 Z2941 121),Z3964⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),Z3331,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1105 85),(R Z2139 u44 44),Z3341⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),Z2369,Z3653⟩,⟨Z576,Z1598,(R u50 Z2561 50),Z3875⟩,⟨Z793,(R u101 (R Z1904 u69 69) 101),(R u57 Z2952 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 Z1191 56),(R Z2191 u44 44),Z3439⟩,⟨Z474,(R u85 Z1490 85),Z2399,Z3713⟩,⟨Z622,Z1659,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R u101 Z2304 101),Z3519⟩,⟨Z512,Z1518,Z2421,Z3760⟩,⟨Z694,Z1756,(R u115 Z2849 115),Z3925⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1995 101),(R (R Z3207 u122 122) u128 128),Z4040⟩⟩,⟨⟨(R Z322 u5 5),(R u92 Z1326 92),Z2342,Z3578⟩,⟨Z543,Z1559,(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨Z775,(R (R u36 Z1841 36) u52 52),(R u57 Z2921 57),(R Z3947 u78 78)⟩,⟨(R u21 Z1044 21),(R (R Z2058 u100 100) u120 120),(R (R Z3262 u123 123) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,(R Z2143 u44 44),Z3395⟩,⟨(R u65 Z450 65),(R u124 (R u92 Z1433 92) 124),(R Z2380 u78 78),Z3660⟩,⟨(R (R Z589 u28 28) u44 44),Z1609,(R u50 Z2566 50),Z3879⟩,⟨Z797,(R u37 Z1908 37),(R u57 Z2956 57),Z3976⟩⟩,⟨⟨⟨Z87,Z4158,Z87,Z87⟩,(R u20 Z1199 20),(R Z2195 u44 44),Z3460⟩,⟨Z478,Z1503,Z2406,Z3719⟩,⟨Z657,(R u37 (R u1 Z1678 1) 37),Z2753,Z3907⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3155,Z4006⟩⟩,⟨⟨(R u20 Z149 20),Z1282,(R u101 Z2320 101),Z3525⟩,⟨Z519,Z1530,Z2427,Z3764⟩,⟨Z747,(R u36 Z1774 36),(R u56 Z2875 56),Z3930⟩,⟨(R u20 Z944 20),(R u101 Z1999 101),Z3226,Z4048⟩⟩,⟨⟨Z335,Z1352,Z2346,Z3613⟩,⟨Z548,Z1563,Z2470,Z3832⟩,⟨Z780,(R u37 Z1873 37),(R u57 Z2925 57),(R Z3952 u78 78)⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),Z3319,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1154,(R (R Z2164 u108 108) u122 122),Z3417⟩,⟨Z463,(R u21 Z1449 21),Z2387,Z3666⟩,⟨(R u92 Z597 92),(R Z1630 u64 64),(R u116 (R u115 Z2626 115) 116),Z3883⟩,⟨Z813,(R u101 Z1932 101),Z3105,Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4167,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,(R (R Z2219 u108 108) u123 123),Z3505⟩,⟨Z484,Z1510,Z2412,Z3733⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R u65 Z1704 65) 101),(R u56 Z2767 56),Z3916⟩,⟨(R u20 Z894 20),(R u37 Z1972 37),(R Z3180 u64 64),Z4014⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R Z1310 u28 28),Z2330,Z3566⟩,⟨Z528,Z1544,Z2432,Z3780⟩,⟨Z753,(R u115 Z1810 115),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3938⟩,⟨(R u20 Z990 20),(R u56 (R u36 Z2017 36) 56),(R Z3234 u64 64),Z4052⟩⟩,⟨⟨Z378,(R Z1363 u28 28),Z2351,Z3617⟩,⟨Z555,Z1572,(R (R Z2484 u108 108) u128 128),Z3841⟩,⟨Z784,(R u101 Z1889 101),(R u57 Z2929 57),(R Z3960 u78 78)⟩,⟨(R u85 Z1068 85),(R u121 Z2093 121),Z3325,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R (R Z2169 u108 108) u122 122),Z3433⟩,⟨Z470,(R u85 Z1481 85),Z2391,Z3707⟩,⟨(R Z613 u108 108),(R u92 Z1638 92),(R u37 (R u21 Z2710 21) 37),(R Z3896 u78 78)⟩,⟨(R Z824 u78 78),(R u101 Z1936 101),(R u57 Z3117 57),Z3988⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1234 u84 84) u120 120),Z2276,Z3512⟩,⟨Z501,Z1514,Z2416,Z3752⟩,⟨Z684,(R u36 Z1727 36),Z2806,Z3920⟩,⟨(R u50 (R u20 Z899 20) 50),(R u101 Z1985 101),(R Z3184 u64 64),Z4035⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R Z1314 u28 28),Z2336,Z3572⟩,⟨Z538,Z1554,Z2444,Z3823⟩,⟨Z763,(R u36 Z1825 36),(R u57 Z2917 57),(R Z3942 u78 78)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u56 (R u36 Z2028 36) 56),Z3257,Z4059⟩⟩,⟨⟨Z404,(R u92 Z1368 92),Z2358,Z3644⟩,⟨Z559,Z1588,Z2488,Z3868⟩,⟨Z789,(R u101 Z1895 101),(R u121 Z2942 121),Z3965⟩,⟨Z1076,(R u121 Z2106 121),Z3333,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),(R Z2140 u44 44),Z3375⟩,⟨(R u65 Z437 65),(R u124 (R u92 Z1424 92) 124),Z2372,Z3654⟩,⟨(R Z586 u28 28),Z1599,(R (R u50 Z2562 50) u52 52),Z3876⟩,⟨Z794,Z1905,(R u57 Z2953 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1193 20),(R Z2192 u44 44),Z3449⟩,⟨Z475,(R u85 Z1493 85),Z2400,Z3715⟩,⟨Z625,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3903⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),(R u121 Z3138 121),Z3998⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),(R u101 Z2310 101),Z3521⟩,⟨Z515,Z1519,Z2424,Z3761⟩,⟨Z697,(R (R Z1761 u100 100) u114 114),(R u115 Z2850 115),Z3926⟩,⟨(R (R Z933 u84 84) u114 114),(R u101 Z1996 101),(R Z3209 u122 122),Z4041⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1328 92),Z2343,Z3579⟩,⟨Z545,Z1560,(R (R Z2461 u44 44) u64 64),Z3829⟩,⟨Z776,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2922 57),(R Z3948 u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2060 u100 100) u120 120),(R Z3263 u123 123),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),Z2148,Z3399⟩,⟨Z459,(R u124 (R u92 Z1436 92) 124),Z2382,Z3661⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1627 u28 28),(R (R u50 Z2567 50) u52 52),Z3880⟩,⟨Z809,(R u37 Z1911 37),(R u57 Z3011 57),Z3979⟩⟩,⟨⟨⟨Z88,Z4159,Z88,Z88⟩,(R u56 (R u20 Z1200 20) 56),Z2196,Z3463⟩,⟨Z479,Z1504,Z2408,Z3721⟩,⟨(R (R Z665 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),(R u56 (R u50 Z2764 50) 56),Z3908⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1969 37),Z3158,Z4007⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1288,(R u101 Z2322 101),Z3540⟩,⟨Z520,Z1533,Z2428,Z3775⟩,⟨Z748,(R Z1791 u51 51),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3931⟩,⟨(R Z962 u51 51),Z2009,Z3231,Z4049⟩⟩,⟨⟨Z344,Z1355,Z2347,Z3614⟩,⟨Z550,Z1566,Z2476,Z3833⟩,⟨Z781,(R u37 Z1876 37),(R u57 Z2926 57),(R Z3955 u78 78)⟩,⟨(R u85 Z1064 85),(R u57 Z2074 57),Z3321,Z4073⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R u85 Z1157 85),(R (R Z2166 u108 108) u122 122),Z3424⟩,⟨Z465,(R u21 Z1452 21),Z2388,Z3668⟩,⟨(R u92 Z603 92),(R (R Z1631 u28 28) u64 64),(R u116 (R u115 Z2627 115) 116),Z3885⟩,⟨Z821,(R u101 Z1933 101),(R u57 Z3106 57),Z3985⟩⟩,⟨⟨(R u1 Z99 1),Z1222,(R (R Z2220 u108 108) u123 123),Z3508⟩,⟨Z489,Z1511,Z2413,Z3742⟩,⟨(R Z670 u69 69),Z1712,(R u56 Z2768 56),Z3917⟩,⟨(R u50 (R u20 Z896 20) 50),(R u37 Z1973 37),(R Z3181 u64 64),Z4015⟩⟩,⟨⟨(R u20 Z158 20),(R Z1311 u28 28),Z2332,Z3568⟩,⟨Z531,(R Z1547 u78 78),Z2434,Z3782⟩,⟨Z756,(R u115 Z1811 115),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3939⟩,⟨(R u20 Z995 20),(R u56 Z2019 56),(R Z3235 u64 64),Z4054⟩⟩,⟨⟨Z379,(R Z1364 u28 28),Z2353,Z3618⟩,⟨Z556,Z1577,(R Z2485 u128 128),Z3854⟩,⟨Z785,(R u101 Z1890 101),(R u121 Z2939 121),Z3961⟩,⟨(R u85 Z1069 85),(R u121 Z2096 121),Z3327,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2170,Z3434⟩,⟨Z471,(R u85 Z1484 85),Z2392,Z3708⟩,⟨Z618,(R u92 Z1643 92),(R u37 (R u21 Z2716 21) 37),Z3897⟩,⟨(R Z826 u78 78),(R u101 Z1937 101),(R u57 Z3118 57),Z3991⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R u37 Z2278 37),Z3514⟩,⟨Z505,Z1515,Z2417,Z3756⟩,⟨Z687,(R u50 (R u36 Z1728 36) 50),(R u56 Z2814 56),Z3921⟩,⟨(R u50 Z901 50),(R u101 Z1986 101),Z3194,Z4036⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u92 Z1315 92),Z2339,Z3574⟩,⟨Z539,Z1556,(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨Z764,(R u36 Z1831 36),(R u57 Z2918 57),(R Z3944 u78 78)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u56 (R u36 Z2030 36) 56),(R (R Z3258 u123 123) u128 128),Z4060⟩⟩,⟨⟨Z405,(R u92 Z1370 92),Z2361,Z3649⟩,⟨Z565,Z1589,(R u50 Z2547 50),Z3871⟩,⟨Z790,(R u101 Z1896 101),(R u121 Z2944 121),Z3966⟩,⟨(R u21 Z1080 21),Z2117,Z3335,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
