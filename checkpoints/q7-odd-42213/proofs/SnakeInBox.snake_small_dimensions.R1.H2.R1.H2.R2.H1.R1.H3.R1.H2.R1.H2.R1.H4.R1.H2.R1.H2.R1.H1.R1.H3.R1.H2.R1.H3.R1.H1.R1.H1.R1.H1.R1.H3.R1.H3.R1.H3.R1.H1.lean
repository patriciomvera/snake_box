import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s1561413 : Store4 := (node (node (node (node (node (lf 57349) (lf 532529) (lf 139103053766869) (lf 3342667)) (node (lf 46730922074131) (lf 35738221977645) (lf 7315431461) (lf 86871619387416)) (node (lf 1261025489527685128) (lf 141300197728433) (lf 8523800631) (lf 1261025489527685128)) (node (lf 123708011454609) (lf 5839167571) (lf 3416479) (lf 123708011454609))) (node (node (lf 11074183301) (lf 12282388627) (lf 69825498701915) (lf 3277149)) (node (lf 14295441557) (lf 12685058221) (lf 8389500973) (lf 105565196386356)) (node (lf 102815008776339) (lf 179225630400518) (lf 17114816731) (lf 102815008776339)) (node (lf 12282290311) (lf 12544308438262509764628) (lf 3522841) (lf 12282290311))) (node (node (lf 13355835527) (lf 34638307581975) (lf 123710025162911) (lf 3309935)) (node (lf 47830433718279) (lf 69823216672815) (lf 202317522370608) (lf 1753174)) (node (lf 122606352326811) (lf 7315628109) (lf 14093884496544902529118) (lf 122606352326811)) (node (lf 4094009381) (lf 122610110881943) (lf 3309867) (lf 4094009381))) (node (node (lf 96217938927759) (lf 12416639129) (lf 53332555735073) (lf 3391869)) (node (lf 118208171532435) (lf 105015642808479) (lf 679987) (lf 118208171532435)) (node (lf 10805829785) (lf 14027448519) (lf 17249067233) (lf 10805829785)) (node (lf 16040468655) (lf 16846135515) (lf 3440961) (lf 16040468655)))) (node (node (node (lf 1204357) (lf 106114751766673) (lf 139103322218709) (lf 3391829)) (node (lf 46732801155093) (lf 106115557187765) (lf 1603345246266621988) (lf 1245208)) (node (lf 119307817394325) (lf 9445602264933595545776) (lf 17248755897) (lf 119307817394325)) (node (lf 303109) (lf 5839151123) (lf 3383707) (lf 303109))) (node (node (lf 1105927) (lf 11363464594523139899412) (lf 53332690001951) (lf 3408225)) (node (lf 12147925125) (lf 1564735) (lf 1957999) (lf 139650057355316)) (node (lf 14832377997) (lf 117661570228358) (lf 14020088513050675347548) (lf 14832377997)) (node (lf 3288653833) (lf 990910679573217476) (lf 3211559) (lf 3288653833))) (node (node (lf 1122313) (lf 11437512780695877238806) (lf 122610245099679) (lf 3441009)) (node (lf 47832446984199) (lf 106115691405495) (lf 1007733) (lf 117661971955796)) (node (lf 7010483411371519295630) (lf 14832738501) (lf 14093884494345342271550) (lf 7010483411371519295630)) (node (lf 12684992677) (lf 999917878962077846) (lf 3473717) (lf 12684992677))) (node (node (lf 6493974569610265067656) (lf 12953526425) (lf 12986944728738600452128) (lf 3506557)) (node (lf 118209782210711) (lf 7084410014100092207262) (lf 2056371) (lf 118209782210711)) (node (lf 88521357598865) (lf 14966972559) (lf 141304224555201) (lf 88521357598865)) (node (lf 16040583343) (lf 53332555817045) (lf 3547567) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 16980386013) (lf 3539285)) (node (lf 10268876947) (lf 139100906021045) (lf 1958055) (lf 98966650126366)) (node (lf 7969822186296669536392) (lf 9445602263833815416992) (lf 8523849851) (lf 7969822186296669536392)) (node (lf 11544076420) (lf 14698602707) (lf 3178773) (lf 11544076420))) (node (node (lf 1543626759) (lf 11363716799950764670996) (lf 69825364451415) (lf 3514795)) (node (lf 1237015) (lf 35738356211759) (lf 17114718415) (lf 123157516910646)) (node (lf 990879889287708812) (lf 1794253) (lf 14020088509751603462204) (lf 990879889287708812)) (node (lf 162730942447624) (lf 990910679573102740) (lf 3408169) (lf 162730942447624))) (node (node (lf 9739988966106397196292) (lf 855785096552530086) (lf 140202699579551) (lf 3539313)) (node (lf 118207768879251) (lf 106115691372703) (lf 974947) (lf 123159664394326)) (node (lf 35736342749209) (lf 15906480269) (lf 1153061709118554334) (lf 35736342749209)) (node (lf 15906218125) (lf 15101272279) (lf 3408183) (lf 15906218125))) (node (node (lf 1543675923) (lf 8254890043) (lf 123709890961569) (lf 3408255)) (node (lf 7896026205551422750854) (lf 1441187619047702576) (lf 137454121795762) (lf 7896026205551422750854)) (node (lf 123705863954577) (lf 53331750395921) (lf 3187075) (lf 123705863954577)) (node (lf 401455) (lf 68725987057749) (lf 3227975) (lf 401455)))) (node (node (node (lf 11074084997) (lf 12282405043) (lf 16980353229) (lf 3473751)) (node (lf 14295408787) (lf 139101174472885) (lf 1024109) (lf 117658348077086)) (node (lf 1270064576834265106) (lf 1459212463857246212) (lf 8523833403) (lf 1270064576834265106)) (node (lf 30239724199943) (lf 12544308438262509879364) (lf 3408153) (lf 30239724199943))) (node (node (lf 10134560903) (lf 828761849185206420) (lf 123710025195735) (lf 3424613)) (node (lf 17044108140551) (lf 69823350956079) (lf 7449976913) (lf 123158187999296)) (node (lf 1302559) (lf 6241787981) (lf 1153060609606779068) (lf 1302559)) (node (lf 1433773) (lf 12618104422856248672278) (lf 3522857) (lf 1433773))) (node (node (lf 9731940485) (lf 106115288719541) (lf 9371950412022486253726) (lf 3449251)) (node (lf 100615582834823) (lf 140200686117023) (lf 1007699) (lf 100615582834823)) (node (lf 35736342700049) (lf 7449747535) (lf 1148555359906676926) (lf 35736342700049)) (node (lf 4228243495) (lf 15101272217) (lf 3277119) (lf 4228243495))) (node (node (lf 10403111059) (lf 1548349) (lf 9445746397716005126304) (lf 98965710602256)) (node (lf 18143619768329) (lf 106115691421881) (lf 958549) (lf 18143619768329)) (node (lf 15100813465) (lf 123709085556881) (lf 3260675) (lf 15100813465)) (node (lf 401453) (lf 12839492372788973043788) (lf 3195211) (lf 401453))))) (node (node (node (node (lf 155655) (lf 401425) (lf 14832853205) (lf 3244369)) (node (lf 46732801122323) (lf 68723839311925) (lf 1603345246266867780) (lf 98966247473176)) (node (lf 1261025489527668744) (lf 141300197728417) (lf 7986667575) (lf 1261025489527668744)) (node (lf 1351717) (lf 6107603027) (lf 3449251) (lf 1351717))) (node (node (lf 13221666949) (lf 1482805) (lf 53332690034719) (lf 3211615)) (node (lf 99516071190661) (lf 139100905971885) (lf 8389501005) (lf 1474612)) (node (lf 981886983952621714) (lf 14430101703) (lf 17114816699) (lf 981886983952621714)) (node (lf 100067236438150) (lf 121510330785989) (lf 3277083) (lf 100067236438150))) (node (node (lf 11208417415) (lf 11437260579116744491030) (lf 140202833862863) (lf 3342703)) (node (lf 47832447000599) (lf 69823216672799) (lf 202317522141232) (lf 1835104)) (node (lf 122608365609119) (lf 14027432133) (lf 14093884496544902529086) (lf 122608365609119)) (node (lf 11879686309) (lf 999917878962176198) (lf 3326251) (lf 11879686309))) (node (node (lf 113810124972175) (lf 106115288703129) (lf 1585320401457348688) (lf 3416479)) (node (lf 118209782145171) (lf 140200551833775) (lf 111830139851395718072385586) (lf 118209782145171)) (node (lf 10805829777) (lf 14966989007) (lf 17249067201) (lf 10805829777)) (node (lf 12819226791) (lf 16846151899) (lf 3473729) (lf 12819226791)))) (node (node (node (lf 9798992004) (lf 97318457409680) (lf 15101305045) (lf 3424597)) (node (lf 46732801122309) (lf 12953559227) (lf 1859783) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 9445602264933595545760) (lf 1777849) (lf 6789122479188201341064)) (node (lf 3557138469) (lf 14430150867) (lf 3178761) (lf 3557138469))) (node (node (lf 1543577607) (lf 11363716799950764785700) (lf 69825498701903) (lf 3440993)) (node (lf 14295408773) (lf 35738356244535) (lf 8523735119) (lf 105565330604086)) (node (lf 14832607393) (lf 745551) (lf 14020088513050675347516) (lf 14832607393)) (node (lf 1333091880531165192) (lf 990910679573217428) (lf 3227943) (lf 1333091880531165192))) (node (node (lf 1677795335) (lf 11437512784544503480342) (lf 140202699612319) (lf 3457393)) (node (lf 84022336846697872777953286) (lf 106115691405471) (lf 958547) (lf 123159530176596)) (node (lf 8191210140627843104910) (lf 15906480325) (lf 115457101795695841518534718) (lf 8191210140627843104910)) (node (lf 11611185293) (lf 999917328870719638) (lf 3506485) (lf 11611185293))) (node (node (lf 7674566190327676371080) (lf 864792845495992472) (lf 1585320401457250336) (lf 3539325)) (node (lf 118209782145159) (lf 9371810785588751483038) (lf 1859795) (lf 118209782145159)) (node (lf 106113677910169) (lf 1712209) (lf 17248821441) (lf 106113677910169)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 3178821) (lf 8781505959783715618958)))) (node (node (node (lf 2483200005) (lf 3557187603) (lf 139103053717709) (lf 3359063)) (node (lf 99516071190675) (lf 16980091067) (lf 1630375) (lf 105563719991326)) (node (lf 7969822190145161576584) (lf 1613893) (lf 8389615707) (lf 7969822190145161576584)) (node (lf 1368103) (lf 14430134419) (lf 3277077) (lf 1368103))) (node (node (lf 2617434119) (lf 103916265447573) (lf 69825364418639) (lf 3539297)) (node (lf 17044108140563) (lf 35738356211743) (lf 17114718383) (lf 139650191573046)) (node (lf 990895282853200020) (lf 1794255) (lf 141304224522429) (lf 990895282853200020)) (node (lf 162730942431240) (lf 1761367) (lf 3424553) (lf 162730942431240))) (node (node (lf 84122371432583) (lf 855785096552530070) (lf 140202699514015) (lf 3359091)) (node (lf 87421443301511) (lf 140200686117047) (lf 974931) (lf 138553498501216)) (node (lf 53328528793625) (lf 1695823) (lf 1153061709118554302) (lf 53328528793625)) (node (lf 3288719399) (lf 14564384921) (lf 3424567) (lf 3288719399))) (node (node (lf 1812111379) (lf 12819341499) (lf 141302345474209) (lf 3441023)) (node (lf 1253401) (lf 1441187619047702560) (lf 1024117) (lf 1253401)) (node (lf 123708011454623) (lf 6510223377) (lf 3195139) (lf 123708011454623)) (node (lf 4362477615) (lf 68725987057741) (lf 3293511) (lf 4362477615)))) (node (node (node (lf 13221568645) (lf 12550840499) (lf 9298167940976811344076) (lf 3490135)) (node (lf 117110136283283) (lf 12953559213) (lf 893005) (lf 123155906297886)) (node (lf 10671579283) (lf 117111747289221) (lf 17114833147) (lf 10671579283)) (node (lf 1324087980348203014) (lf 12544200348022960848916) (lf 3424537) (lf 1324087980348203014))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 140202833862875) (lf 3457381)) (node (lf 30238650343447) (lf 69823350956063) (lf 7449976881) (lf 138551351017536)) (node (lf 86441664369572614550798358) (lf 7315529805) (lf 1139548160517701820) (lf 86441664369572614550798358)) (node (lf 1532077) (lf 12618104419007622332438) (lf 3195179) (lf 1532077))) (node (node (lf 11611021453) (lf 101717107974297) (lf 1843297) (lf 3187075)) (node (lf 118207768879239) (lf 105015911309471) (lf 1007667) (lf 118207768879239)) (node (lf 53328528744465) (lf 6375989319) (lf 17249067261) (lf 53328528744465)) (node (lf 7449468967) (lf 1008925627905638552) (lf 3350935) (lf 7449468967))) (node (node (lf 12013723795) (lf 35738222026805) (lf 9445746397715736690848) (lf 105562780467216)) (node (lf 18143619751945) (lf 106115691421873) (lf 958517) (lf 18143619751945)) (node (lf 12953329809) (lf 123159329751244) (lf 3293443) (lf 12953329809)) (node (lf 4362477613) (lf 123709890978005) (lf 3244363) (lf 4362477613))))) (node (node (node (node (lf 141838207991812) (lf 4362477585) (lf 16980353243) (lf 3293521)) (node (lf 29138736029701) (lf 68723839311917) (lf 1603345246266867748) (lf 100065759117336)) (node (lf 101715094462613) (lf 141300197695665) (lf 2105561) (lf 101715094462613)) (node (lf 368677) (lf 5704933395) (lf 3514795) (lf 368677))) (node (node (lf 13221798021) (lf 33538661834789) (lf 53332690001999) (lf 3318163)) (node (lf 117108257235077) (lf 16980091061) (lf 139104127393965) (lf 116560312827956)) (node (lf 14832607387) (lf 13893165191) (lf 2072701) (lf 14832607387)) (node (lf 3288653861) (lf 117112149942421) (lf 3326235) (lf 3288653861))) (node (node (lf 13355901063) (lf 11437512784544503578662) (lf 140202833862815) (lf 3375473)) (node (lf 47832446984211) (lf 96111964126363120197550110) (lf 202317387923504) (lf 2064508)) (node (lf 87421577519247) (lf 14832771277) (lf 14093884496544902398014) (lf 87421577519247)) (node (lf 12685025453) (lf 999917878962176150) (lf 3375413) (lf 12685025453))) (node (node (lf 113811198828687) (lf 12953526453) (lf 12986944728738600452128) (lf 3441021)) (node (lf 100615985488007) (lf 140200551833759) (lf 2056419) (lf 100615985488007)) (node (lf 12953329823) (lf 14966972615) (lf 17249050849) (lf 12953329823)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3506497) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 1466419) (lf 139103322218701) (lf 3473749)) (node (lf 10182836929063844724740) (lf 139101174472891) (lf 1859751) (lf 123155503644696)) (node (lf 7969714099905612644488) (lf 9445602264933595480224) (lf 17181638840) (lf 7969714099905612644488)) (node (lf 3557072901) (lf 14698586323) (lf 3326217) (lf 3557072901))) (node (node (lf 2617319431) (lf 11363716799950764785684) (lf 53332689936415) (lf 3473761)) (node (lf 14295670933) (lf 35738356244511) (lf 8523735087) (lf 1490998)) (node (lf 12684796045) (lf 181425459019852) (lf 14020088513050675216444) (lf 12684796045)) (node (lf 162730942447652) (lf 972894631594852500) (lf 3309863) (lf 162730942447652))) (node (node (lf 1677795333) (lf 105015642841255) (lf 140202699579599) (lf 3482023)) (node (lf 87421443301523) (lf 140200686117051) (lf 958515) (lf 138552693194836)) (node (lf 1318945) (lf 13758931085) (lf 141304358887647) (lf 1318945)) (node (lf 15906218149) (lf 123709622509781) (lf 3522869) (lf 15906218149))) (node (node (lf 7674638247921714299016) (lf 4228358203) (lf 1585320401323032608) (lf 3359103)) (node (lf 6715326495144419672198) (lf 1581121) (lf 1859763) (lf 6715326495144419672198)) (node (lf 123705863954585) (lf 6510223439) (lf 1157564759124213952) (lf 123705863954585)) (node (lf 1450033) (lf 68725718605909) (lf 3227973) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 3959873587) (lf 14832804045) (lf 3408215)) (node (lf 117108257235091) (lf 106115557138605) (lf 130857051930790) (lf 1294366)) (node (lf 7969822190145161560200) (lf 5704884293) (lf 8389615675) (lf 7969822190145161560200)) (node (lf 3691372583) (lf 1744981) (lf 3211543) (lf 3691372583))) (node (node (lf 4764917767) (lf 846777897163571364) (lf 69825364418591) (lf 3375461)) (node (lf 30238247673875) (lf 69823350956087) (lf 140203773255855) (lf 1572928)) (node (lf 990895282450497676) (lf 14631420108) (lf 1153060609606910172) (lf 990895282450497676)) (node (lf 385069) (lf 12618104422856248672326) (lf 3457321) (lf 385069))) (node (node (lf 84122371432581) (lf 828762948696850582) (lf 8265145767599913156766) (lf 3506547)) (node (lf 100615985504407) (lf 106115691307167) (lf 974899) (lf 139653010145376)) (node (lf 53328528793617) (lf 5436465223) (lf 1153061709118423230) (lf 53328528793617)) (node (lf 4228259887) (lf 15101272277) (lf 3506487) (lf 4228259887))) (node (node (lf 82814444134824463330082835) (lf 12685107379) (lf 9445746397716005191888) (lf 3539327)) (node (lf 18143619768341) (lf 1441187619047604256) (lf 8389566549) (lf 18143619768341)) (node (lf 10805780625) (lf 12396644407632502292496) (lf 3227907) (lf 10805780625)) (node (lf 3288719377) (lf 68725718556749) (lf 3342663) (lf 3288719377)))) (node (node (node (lf 11074117765) (lf 12148170899) (lf 1826911) (lf 3539287)) (node (lf 10268876933) (lf 139101174472877) (lf 892973) (lf 139648580960286)) (node (lf 12550660251) (lf 13691822212) (lf 16980599003) (lf 12550660251)) (node (lf 12282355879) (lf 12544308438262509879316) (lf 3473689) (lf 12282355879))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 123710025162959) (lf 3539301)) (node (lf 47830836387863) (lf 69823216705591) (lf 7449747505) (lf 139650862661696)) (node (lf 86441664369572614550798350) (lf 6241755205) (lf 1153060608667254972) (lf 86441664369572614550798350)) (node (lf 12483674284) (lf 12618104422856248573974) (lf 3244331) (lf 12483674284))) (node (node (lf 13758734477) (lf 12416639157) (lf 53332690051105) (lf 3219847)) (node (lf 118209782161559) (lf 140200551866551) (lf 811091) (lf 118209782161559)) (node (lf 53330676293657) (lf 7449731143) (lf 141304359002337) (lf 53330676293657)) (node (lf 11879702695) (lf 6376104027) (lf 3375425) (lf 11879702695))) (node (node (lf 1220629) (lf 68723839311931) (lf 9445746396616225063072) (lf 1179664)) (node (lf 1261025489527685140) (lf 106115691389105) (lf 7852433461) (lf 1261025489527685140)) (node (lf 15100813457) (lf 114912791199888) (lf 3326211) (lf 15100813457)) (node (lf 3288702993) (lf 139103322218715) (lf 3260747) (lf 3288702993))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 123709890928845) (lf 3375445)) (node (lf 46730922074117) (lf 68723570810925) (lf 1603345245595533348) (lf 105563317338136)) (node (lf 101715631349909) (lf 7121298999747529801888) (lf 2105529) (lf 101715631349909)) (node (lf 434213) (lf 6107619411) (lf 3547567) (lf 434213))) (node (node (lf 7231862348606289805445) (lf 33538661720085) (lf 69825498701911) (lf 3375457)) (node (lf 117110136316053) (lf 16980091053) (lf 15906472108) (lf 123157382692916)) (node (lf 12684894357) (lf 14430036103) (lf 68726792364093) (lf 12684894357)) (node (lf 2617548809) (lf 121510330671253) (lf 3359007) (lf 2617548809))) (node (node (lf 13356032135) (lf 11437512784544503578646) (lf 140202699612375) (lf 3408241)) (node (lf 47832447049751) (lf 96114251527134608856825886) (lf 974965) (lf 2080894)) (node (lf 122608365592731) (lf 15906513101) (lf 14093884496544365527102) (lf 122608365592731)) (node (lf 15906250925) (lf 972895731106496662) (lf 3391797) (lf 15906250925))) (node (node (lf 97316511015049) (lf 12416622745) (lf 1585320401457348640) (lf 3473789)) (node (lf 118208171532423) (lf 140200551768223) (lf 2056403) (lf 118208171532423)) (node (lf 15100813471) (lf 16040845519) (lf 17249050817) (lf 15100813471)) (node (lf 12819226767) (lf 1810525) (lf 3522881) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 15101305037) (lf 3490133)) (node (lf 10182981059645083369476) (lf 12685107381) (lf 1958087) (lf 139648178307096)) (node (lf 7969822190145161576596) (lf 9445602264933327044768) (lf 2056315) (lf 7969822190145161576596)) (node (lf 12081004709) (lf 14295916691) (lf 3391763) (lf 12081004709))) (node (node (lf 4764803079) (lf 11363716796102272647188) (lf 69825498701855) (lf 3490145)) (node (lf 117110136283269) (lf 69823350956091) (lf 1648386740299874350) (lf 116560447045686)) (node (lf 846764701211852940) (lf 1695949) (lf 14020088513050138345532) (lf 846764701211852940)) (node (lf 162730271342600) (lf 990909030104334484) (lf 3375401) (lf 162730271342600))) (node (node (lf 1677860873) (lf 100617327796375) (lf 122609976598687) (lf 3506545)) (node (lf 100615582834835) (lf 106115691372719) (lf 1007735) (lf 139652204838996)) (node (lf 18144022437905) (lf 15906611405) (lf 141304358756543) (lf 18144022437905)) (node (lf 15906349229) (lf 14564384981) (lf 3359031) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 4094124083) (lf 123710025179297) (lf 3383707)) (node (lf 7895918115861830975622) (lf 35738356260897) (lf 1728691) (lf 7895918115861830975622)) (node (lf 106113677910161) (lf 6510223437) (lf 3162371) (lf 106113677910161)) (node (lf 4362477615) (lf 53332555767885) (lf 3342661) (lf 4362477615)))) (node (node (node (lf 10000343173) (lf 3691405331) (lf 16980353237) (lf 3424599)) (node (lf 12147925139) (lf 12953559221) (lf 1941613) (lf 116558836432926)) (node (lf 1270064576834289691) (lf 5704818693) (lf 8523833435) (lf 1270064576834289691)) (node (lf 3691307015) (lf 51132995510293) (lf 3375385) (lf 3691307015))) (node (node (lf 4765048839) (lf 846777897163571348) (lf 105785658228184424664121374) (lf 3391845)) (node (lf 47830433718291) (lf 35738356146207) (lf 139654017433774) (lf 117660629778496)) (node (lf 990895282853150860) (lf 5436448837) (lf 1153060609606910140) (lf 990895282853150860)) (node (lf 163831125229612) (lf 12617996332616565440534) (lf 3506473) (lf 163831125229612))) (node (node (lf 79174032212100) (lf 855785096552431766) (lf 9371954918371161129118) (lf 3252619)) (node (lf 118208171548823) (lf 140200686117039) (lf 1007715) (lf 139654889193596)) (node (lf 53330676293663) (lf 6376005711) (lf 1153061708313116862) (lf 53330676293663)) (node (lf 7449485359) (lf 14564368537) (lf 3522871) (lf 7449485359))) (node (node (lf 10134659219) (lf 9224227824150620029082) (lf 9445746397716005191840) (lf 86871082516496)) (node (lf 13745439023113) (lf 1441187618913386528) (lf 8389566517) (lf 13745439023113)) (node (lf 12953329817) (lf 123709085573265) (lf 3252619) (lf 12953329817)) (node (lf 4362477613) (lf 12839492374438441861196) (lf 3162443) (lf 4362477613)))) (node (node (node (lf 13221601413) (lf 12550856883) (lf 53332690034775) (lf 3178845)) (node (lf 12147957909) (lf 16980123837) (lf 8389501005) (lf 100067638165556)) (node (lf 14698143899) (lf 1630279) (lf 16980598971) (lf 14698143899)) (node (lf 11745419399) (lf 12544308434414017740820) (lf 3490073) (lf 11745419399))) (node (node (lf 10134610055) (lf 1499191) (lf 140202833862871) (lf 3285391)) (node (lf 30238247673863) (lf 69823216705567) (lf 202317522370640) (lf 1736788)) (node (lf 105014166282395) (lf 7315497029) (lf 2089087) (lf 105014166282395)) (node (lf 1417261) (lf 103367511432038389123694614) (lf 3260715) (lf 1417261))) (node (node (lf 87420906365063) (lf 12953526455) (lf 53332689952801) (lf 3375485)) (node (lf 100615985488019) (lf 140200551866527) (lf 811059) (lf 100615985488019)) (node (lf 53330676293649) (lf 7449862223) (lf 141304359002305) (lf 53330676293649)) (node (lf 12819243183) (lf 14967087323) (lf 3408193) (lf 12819243183))) (node (node (lf 29138736029715) (lf 68723570860085) (lf 6644342821) (lf 116557896908816)) (node (lf 1261021641035644936) (lf 141300197744801) (lf 8523800663) (lf 1261021641035644936)) (node (lf 15101075617) (lf 1728595) (lf 3350935) (lf 15101075617)) (node (lf 4362477585) (lf 15101305051) (lf 3293515) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x166c315c6590c55 0x1b6e10c82528db3 0xb0c36ec5110a89 0xe041dc46df8a02) (w 0x14a426c83988dc3 0xb3416b81bc8dc7 0x134c26c8544859b 0x18de33186368dcb)) (q (w 0xede1de84d3076d 0x83c27e80890459 0x1b9e22683c2877b 0x173a374c66f0c25) (w 0x1bb62cb86eb8cde 0x22410780fd048e 0x1bc621786de8ddf 0x18a4379c6630cc1))) (q (q (w 0x3f237bc5290deb 0x139c2a846f98186 0x1bf637485968df7 0x17542a284db048d) (w 0x186c2c185850ce6 0x13841dc45858c2e 0x139c1d546ff89aa 0x83c12347018a6a)) (q (w 0x146c29a4703818e 0x1c1e06b83c48e0b 0x197c384c66f0cd9 0x334069800a8e17) (w 0x10d42c283b88e1b 0x1c3e2808381018e 0x1c12388c6f30c8d 0x159435c47138ab6)))) (q (q (q (w 0x15ac35d47158ace 0x6f238ac7150da6 0x44a165c2cb05aa 0x143c2a542d582d6) (w 0x1c5e1eb86be8a97 0xf6436147198d12 0x157c29c471b8d12 0x29c1d5471d8a36)) (q (w 0x184c33786068e3f 0x1c8e33185de8e43 0x1c962b1855b0d75 0x1c9436b85670d79) (w 0x1b5e28d85388d7b 0x19b4392c66f0c4d 0x138a394c46b0e4f 0x94a329c5890ca6))) (q (q (w 0x198c304472b85ca 0x184a396c6290c13 0x1cbe1da87258e4a 0x18ba398c5890b89) (w 0x11ac2f2862f8c62 0x1cd639185c68e67 0x16062c085c7045d 0x150239bc6590c15)) (q (w 0x19a4296473989b2 0x1cf628d85368e77 0x177239fc2b50a89 0x157436b47418cde) (w 0x32e2ca80ca8e87 0x8a22cac6eb0bb9 0x1a8a114c231099a 0x1912118c6bf014e))))) (q (q (q (q (w 0x198c32347458cde 0x170431285fe8e8f 0x8da2ffc1b7065a 0xa6429c4749843a) (w 0xe6c26583a08e97 0x5ac16c830e8737 0x6dc2bf85c28e9b 0x1d3e1c583aa8b87)) (q (w 0x121a3a8c6e50769 0xa9429c475389be 0x1d5e28f81bc8eab 0xeaa383c4510e0d) (w 0x70c0de4759882e 0x1d7633185c68eb7 0x1d7e30786310b95 0x1d8e1cf8761845e))) (q (q (w 0x1b023b2c4fd041e 0x1934306476787a6 0x1da6243839f0c76 0x8da3b5c72d08d9) (w 0xb740de476d854a 0x1dbe3a0866c85bb 0xe823b8c73505ed 0x18c430743a18ed6)) (q (w 0x1d8e27e87628c1f 0x15123b5c4970a79 0x13bc12a47738a2e 0x1dde270839e8eeb) (w 0x19b22e0c5c1036d 0x1de62a187458e8a 0xee23bdc4110ea9 0x8643b6477d8dca)))) (q (q (q (w 0x364067800a8edb 0x5dc14f8310819f 0x8043b882288eff 0x1c2c2954771830e) (w 0x1a0c12e86848f03 0x984133869e8d07 0xad412246838d06 0x1e1624c852a8f07)) (q (w 0x16c2391c7230cc1 0x6b43c3c5c70cc6 0x1e260c382010456 0x1e2e2d986590bc1) (w 0x8c3c6c0770015 0xf8c1d483ab078a 0x185a1f0c38b07c2 0x185e33983e38cb2))) (q (q (w 0x1e3e0ab82bb05e9 0x174a3c8c51b0aa1 0x1e4e33985d38cb2 0x16f43cac6570ae9) (w 0xa8c0de4797800a 0x1e6e32c85b28f33 0xa443cc46498c92 0x143ca85fa8523)) (q (w 0x1bdc2314795865a 0x1bd637a852c8def 0x16262c485cf0491 0x12123ccc20f0455) (w 0x86411c479d89ae 0x13fc21383b48f3f 0x47c20283e48f43 0xf962808782823f)))))) (q (q (q (q (q (w 0x9123c1c2b505e9 0x1e8e2808245841e 0x1e9614982a70379 0x15f23d3c7270a89) (w 0x7240de457d8afe 0x1b6c11c823705b6 0x18bc231457f8432 0x186e318861a8f53)) (q (w 0x25c3a447ab8baa 0xaa428785448e93 0x1ebe0c381ac8f5b 0x1db210fc21f0379) (w 0xad43d147b18152 0x1cbe39784668f47 0x182c2c186650a51 0x1cd41794583873a))) (q (q (w 0x119a3d9c22d0c17 0x1c9423346f58dea 0x1c0e28187028f6b 0x6f23dbc20105e9) (w 0x1c8c29547b98a46 0x1ef63d582488f77 0xb2a2d0c5870b41 0x594188830f0536)) (q (w 0x1f0605881008f7f 0x123e1c37308d5 0xef22bac5770aea 0xad43db457784f2) (w 0x1ede35a86ad02ba 0x94a3e2c04f0201 0x8d210fc19d043e 0x18ac2d947c78432)))) (q (q (q (w 0x16e62c385b88b67 0x8ba2ebc5870bad 0x1732315c089041e 0x1e5c0db45878b0e) (w 0x1e7e12e879e8f2f 0x14a22dec5bd036d 0x181c32f839d09b2 0x13842c147c989ea)) (q (w 0x120a3e5c4f509b6 0x17ec19647cd89ae 0xa2614481bc8bf7 0x1f3e150828f0379) (w 0x192a3e8c7230a61 0x1f4e316864b8c9a 0x8ea3eac46d098a 0x16623ebc75509d2))) (q (q (w 0x40c2e3c5c70cc6 0x1f6e10087ae8fb3 0x8da3eec021046d 0x22411741c98392) (w 0xb0c37747df89fa 0x1f860a985010176 0x1f1a3f1c3730cf9 0x97436d47e584ba)) (q (w 0x1fa626d85448fcf 0x123f5c6090b31 0x16d22b7c5710ade 0x16d62ce85718c9a) (w 0x1fb61ce87eb01f9 0x4023f5c7eb0739 0x19642cd47ef817e 0x3f43f8c5e10b37))))) (q (q (q (q (w 0x1ed43d047f385ea 0x146c2a947b5884e 0x1fde1c087a08feb 0x90e12584d50485) (w 0xf12125c7410c25 0x100419a47418716 0xe2c1d683ab0692 0xeea3fcc329079e)) (q (w 0x1fc408047fb89c2 0x46e08d81328ffb 0x173c3ffc66f0b5d 0x20061c787588b9f) (w 0x8aa387c2c30e1d 0x1264294460b8c16 0x1284143852a9007 0x1eae3d583ba900b))) (q (q (w 0x1302144c2950511 0x7c4403c5410e8a 0x16541214809895a 0xe2c1d6459585ea) (w 0x10d415d85449017 0x98406a8252901b 0x204626f8484901f 0x173431c8813845e)) (q (w 0x19ac33285e90cb2 0x1de63bc84c08b9b 0xc3c18582070511 0xc4410482cc902b) (w 0xf4428648178616 0x13a40e182349033 0x52a40dc1c70a6e 0x1d14261406580ca)))) (q (q (q (w 0x143240ec5410e8b 0x6ec175481f87aa 0x12cc0de48218372 0x7840e2820a9047) (w 0xf0a105c30f0616 0x1f743f24825887a 0xe4c1e347dd8432 0xc440e1823c904f)) (q (w 0x184e3ff86129053 0x1c8637087210739 0x6f23ffc04f0cf9 0x1552415c28b0536) (w 0x64411a482d888a 0x8f2417c1bb0436 0x6411c48318306 0x20aa419c0a3022a))) (q (q (w 0x20d61878311059e 0x19b231cc6590c71 0x144440e46598e62 0x1cc6220847a8cdb) (w 0x11da40ec40f08f9 0x94221cc43907fe 0x20de16985530922 0x20e61e3849304a9)) (q (w 0x18ea41dc56b0a19 0x5c087463b8c9a 0x27c11e464d8226 0xb2c0ee830e907b) (w 0xb2a0eec2950512 0x20fe18583110412 0xb2c103806103d5 0x20fc14a828903ba))))))) (q (q (q (q (q (q (w 0x77614b823c80c3 0x9420f5c4e9046d 0xb240de4841833a 0x9de08e82769087) (w 0x8f2422c2d304a1 0x1d6a00bc0170032 0xa54414475b83be 0x8f410d875a9053)) (q (w 0xeb2423c311046e 0x1c442624849814e 0xd1c23e484b8a52 0x15f62be8004909b) (w 0x952425c5111095 0x9cc175484f8342 0xb7617182dc90a3 0xb8c2a981e504a1))) (q (q (w 0x78c12a41e58a36 0x2144429c2190db6 0x72411c48518db6 0x215613c88308393) (w 0x198633087470981 0x179a3a3c4730229 0x143c29b45e78bd2 0x185c1dc45e9892e)) (q (w 0x13fc2888435101a 0x214c2bf88508c2f 0x1b6a2bfc219046e 0x794148480d85a6) (w 0x12442ab41e58432 0x215e101867e8523 0x210242cc2030cf9 0x10c128485b85c6)))) (q (q (q (w 0x217e170884090bb 0x11da430c4930791 0xa340de4863883a 0x7843fa4865853a) (w 0x13a42a9486790ca 0x1c861c0872090d3 0x154a435c01b0759 0x1e0436e44918922)) (q (w 0x21b624785508f03 0x143c12382a90aa9 0x211c185486f89b6 0x72c0c848718532) (w 0x96440641cb803a 0x18ae27e862a901b 0x20ea3eec25d0fb9 0x140439f487384ca))) (q (q (w 0x206e151881a8e7f 0x17322c2c5010b09 0x5bc41f45cd89f6 0x160e27a8582907f) (w 0x182433c30110cd 0x133c437406182de 0x15ee2bd800490df 0x122b9c5730009)) (q (w 0x163c03a40058af2 0x15e62dd81b680eb 0xcb20dbc5bf036d 0x17e4196458f8bee) (w 0x16fe2fe832c8b77 0x138a196c6010659 0x19bc2d344e38caa 0x1d633180748b4f))))) (q (q (q (q (w 0x163a2cfc6310b3d 0x19742b9458f8cb6 0x15e632e85788ae7 0x16aa2ddc65d0b75) (w 0x195c2f645ab8cae 0x17c632b85f08bdb 0x6da002c63f0009 0x18fc2df41b78c7e)) (q (w 0x17ce31285f28b7f 0x15ea2fbc6250c09 0x176c2d2457b8c4a 0x16362ed858c8b4b) (w 0x1e2210fc21f04ad 0xbec43345db89f6 0x17f60c388128bf3 0x8aa300c1870911))) (q (q (w 0x1e5a302c1870ea6 0x642312c2130422 0x18c611c81c90032 0x13ec3ae86370c09) (w 0x18e4408822a8c0b 0x14ac33586650b0e 0x18fe27b81870932 0x195615980c7048d)) (q (w 0x91a32bc4f30f09 0x197633a865b8bae 0x198e21d84430669 0x129c337c1cf0a71) (w 0xec41a584e70ea7 0x1024380c7010756 0x1e2616e82528f0b 0x1e442aa81e905d1)))) (q (q (q (w 0x1d4c29a48118a36 0x1a5415986ac8ea7 0x219e2c286e09027 0x6cc324c6490989) (w 0x21d6101804f06e6 0x172443bc63b0909 0x18fc11584d710f3 0x21ee24c818709f6)) (q (w 0x21942fc82d7061d 0x81c104884285af 0xc3a2fcc3110616 0x17e44328207059e) (w 0xb5e16b830a9087 0x18fe31f84db10f5 0x1a243dc1d100dd 0x8d20f3c1df03ce))) (q (q (w 0x20be417821b0042 0xc2c40d81df037a 0xc6240dc8710622 0x120c2c781890bd6) (w 0xfc41f9836d090a 0x14c426284d70a26 0x18dc379864b0cae 0x13cc17b85df0bc6)) (q (w 0x4da2f5c2010932 0x14a2438c23d0396 0x155c28784a90cc2 0x135c29446618aaa) (w 0x13cc31b86f3090a 0xe141c1879490fb 0x1afa1c2c36d0707 0x13cc24c853107e2)))))) (q (q (q (q (q (w 0x177c37982a50d8a 0x57413c820105ee 0xac405a879690ff 0xaa405887e70d5a) (w 0x179c2d082f501fa 0x11b418a83849103 0x1844319839b073a 0x574026804b1102)) (q (w 0x1f521c2c4f90402 0x121a441c49b06de 0x1f426e823d0306 0x221627c839b0732) (w 0x2212443c1cd094d 0x17aa442c6090c6e 0xd3c443488982ba 0x18243bb822c9117))) (q (q (w 0x71c3ab47778eba 0x14323abc53d0a72 0x146c2aa488d879e 0x206e14c881a911f) (w 0x84448c1cd0321 0x14e42748235046e 0x20bc11b48938a7a 0x81c0de482f8436)) (q (w 0x2d42ba48958412 0x6b40c285c0912f 0x22661608241057a 0xcb244dc4210ee5) (w 0xcb244ec36d06de 0x11ac262842b0936 0x15ec44c889b113a 0x13402580b50afa)))) (q (q (q (w 0xf1a44cc10301fa 0x12f42a4489f89ce 0x6a412144bd88be 0x108c23348a181fe) (w 0x86e10d82768847 0x9de08082410361 0x150a451c2150f2d 0xbda2f4c4bf0bd2)) (q (w 0xe4408f48a58402 0x9da08fc51d0892 0x225213bc5b90b42 0x91a182c305105e) (w 0x1b9426d839d01ea 0x1404230845f0a8a 0x229e22e839c88bf 0x12040cb83830731))) (q (q (w 0x13e40d981b10312 0x20405f857c9153 0x22ae0818101010e 0x22b605a808101f9) (w 0x22ac026804b0af9 0x10ac19648ad915a 0x2274236846b07de 0x1c9c23348af915a)) (q (w 0x1c9e1f484211136 0x130c24d84ab0659 0x2274316864b098a 0x91a458c8ad115e) (w 0x22d605a88b3842e 0x3a445bc2d104a5 0x119a45cc21904b2 0x223a45dc3e90842))))) (q (q (q (q (w 0xf9c3b548bd88a2 0x108e1f48422917f 0x2ce04080b301f9 0x230629b834f094d) (w 0x182438486e50739 0x230e23386290c4e 0x134c12348c587ce 0x1824375839d09c2)) (q (w 0x2ec07e85990b2e 0x17842cd88b089a7 0xfbc44148c78e4e 0x114416c888e9107) (w 0x142c948c98abe 0x232e20e8790800b 0xc72466c1630cf5 0x2b41d548cf804a))) (q (q (w 0x14e2469c41711a3 0x2bc1d5434f869e 0x14641f785fe91ab 0x15242a284630956) (w 0x65c12448d79136 0x21c0cb88a291b3 0x22d44508243048e 0x228e45c86ac9143)) (q (w 0xe6c18a83170705 0x11b246dc0bf073a 0xafc2a2436f86de 0x12c05c8100857f) (w 0x225e05f88968173 0x236a46ec0bb048d 0x228422e842b01ea 0x12f40fc81f111ae)))) (q (q (q (w 0x7e6288865683e3 0x170c44e44bd8d9a 0x14a4236851304e2 0xfc443e42718a62) (w 0x2042ba46cd8932 0xb1c0db85d89143 0xd7c23542c784da 0x235e44e832d0986)) (q (w 0xf2246dc2a90619 0x145429648df889e 0x7540eb854291c3 0xc642be85ee83ab) (w 0x96411b41d7802a 0xb9444748e38432 0x238613e88e085cb 0x23a472c7cd0a51))) (q (q (w 0x21c0814005800a 0xc541c148e7809a 0xc621c1c39d0736 0x2041fc439b866e) (w 0x17ec2df85750c42 0x23ae1cb81d691d3 0x123e6c7cd0a55 0x9400548ed80e2)) (q (w 0x9f415682f291df 0x1fbe02587ee91e3 0x23ce0c4804d0365 0x23d608185b50365) (w 0x23de362871d0d8d 0x1b8a451c8a30d29 0x1e5219bc3370676 0x239c21180b90166)))))))) (q (q (q (q (q (q (q (w 0x2e405987968677 0x179c2d088f111ce 0x17fa47cc1f703de 0x108c470833706ae) (w 0x18cc335846d08ce 0x7dc0f788f90c22 0xa143cb433787e2 0x239c05c80b3056e)) (q (w 0x168417a82f711e2 0xfc423386330bce 0x119c36c81008f2f 0x7bc0fb85c091c3) (w 0xbd43c581b091f3 0x23ee0ca82b10f17 0x151a3f8c7f10205 0x1dbc267c549099e))) (q (q (w 0x136c39f454785ea 0x15263758709048e 0x1dbe14b80ad11c5 0x1e5a471c2a90611) (w 0x23c44404337866e 0x6fc1c186110bce 0x1f7411b819100fa 0x13e412e82190f8e)) (q (w 0x1f4462853c9103 0x1f7411b8191039a 0x231612e82190f8e 0xeac1d683490639) (w 0x23f6004809b11e3 0x15d445686ed1169 0xcd2376c5fb065a 0x111c22687550832)))) (q (q (q (w 0x1f740c848ff8a36 0xbd2480c25d0f8e 0x11407647f18fe2 0xf3c47e83c50786) (w 0x239c2ba49038716 0x240205cc0b90166 0x21463f388511042 0xeac1d683490669)) (q (w 0x1eee3dd82f2920b 0x17ea0f7c1ef11f5 0x1bb2210c42b0842 0x150a376c317062a) (w 0x114436348fb8a02 0xf3c1d549079026 0x114434a49098716 0x2bc482490b8d8e))) (q (q (w 0xc8c278800b07c2 0xf141e1848b01d6 0x8641c583cf11fa 0x122e074872a87c3) (w 0x2202278c55b0e79 0x1b141f88337085a 0x1f1c48081cd09e2 0x134245869510fe)) (q (w 0x97410c82010096 0x1f9219bc6bf09f2 0x1e6c0d681830542 0x64c17a81bd0bc2) (w 0x214c12a82a905b6 0x86410080e90fce 0x18bc19d442d84ba 0x12ac2f085e50b36))))) (q (q (q (q (w 0xcee15d854705ea 0x1b1c2168695085e 0xf8435f8883066e 0xf8635a86ad0402) (w 0x6c4245c5b50201 0x94436d81930162 0x1f0412a46db8432 0x1e2c2f081930b36)) (q (w 0x97436d82a905ea 0x1b6e35682010432 0xeb21f0c6b507c2 0x2c057879f11de) (w 0xf3c47e883901d6 0x1cae12e82190716 0x220c363833b0d29 0x1cac35f8337085a))) (q (q (w 0xcde35a86ad0402 0x107419b86db0d69 0x156c447433787c2 0x4bc0a2806a8677) (w 0x1f5413c836b02c6 0x80436284991112 0x4bc19187f8825f 0xeb4484801f07ce)) (q (w 0xf14022800b015e 0x8fc07989030786 0xe2c47e87ff0092 0x18bc44c412f879e) (w 0x1c242cd879b0c96 0x17842f185e500fa 0x14043db89050bba 0x1a544858449089e)))) (q (q (q (w 0xe2c35a8201047e 0x3f40398004828b 0x17842d3859b0276 0xacc05d82f50bba) (w 0xf3c097841d028a 0x12c02682230d7e 0xe12039c6b50402 0x222414285bd1142)) (q (w 0xac419d86c507e2 0x12c02682a90556 0x125c15284f0825f 0x12bc36684c10d8a) (w 0x3dc1218195034e 0x235c19583e90706 0x192c31788ad0c86 0x179437586090b36))) (q (q (w 0x17742ef85e10bc6 0x134363812f05ea 0x80444184f90096 0xad446387b6825f) (w 0x1ad4100823f0a02 0x1b142ad88fe828b 0x4bc20e890b0f2e 0x80403981450d8e)) (q (w 0x100c48240738d6a 0x2c05783231212 0x23f41e183c5008a 0x9c2097c38b079e) (w 0x12641f88889050a 0xcec319866b0d8a 0x7bc10082a904ee 0x12bc260416389f2)))))) (q (q (q (q (q (w 0x235c19583e91152 0x192c31788ab0c86 0x1794304859b0f36 0xbd42ef85e10bc6) (w 0x220c0a286c702c6 0x7bc100812f0d7e 0x1ff2097c0730d6a 0x241c48582f50176)) (q (w 0x23cc4764163847e 0x1e6c0808103028a 0x1e2c2f081970b36 0x4bc0b182b50f6e) (w 0x8fc11186b50402 0xdea039c33700e6 0x7a4144412f86c2 0x5bc41f8061102a))) (q (q (w 0x5161b8846c80c3 0x1b1a0b1c4e90471 0xa4442241ef8ac6 0x1b1c356821905a6) (w 0xb34259855684e3 0x205a148c2950512 0x1982195c7ff02f6 0x1b140f6849907e2)) (q (w 0x1afc27c833b0612 0xfc447b4337911a 0x5ec42c436187ce 0x8f441481830366) (w 0x15c41b084d300fa 0x1a5405d81010b3a 0xcdc15482cd05b2 0x1b1c27c82910656)))) (q (q (q (w 0x7bc44682710d7e 0x212a138c07304ca 0x1bc33e885906e6 0x8f41bd83030602) (w 0xc6c00f801b07ce 0x2bc1d6890911de 0x1b14005849909e6 0xe2c47e856708b6)) (q (w 0xc8c037c265079e 0xe2c1e783c3064e 0x22bc21788a28523 0x168431788bb08ce) (w 0xfc4294866b0cd2 0x1b1427c85110932 0x1b6423543018d7e 0x159c14883008607))) (q (q (w 0x238a148c07304e2 0x1f1c48088c50386 0x13e445186ad085e 0xcde132888d0d7e) (w 0x21d21b8c17b0ffd 0x5ec11a867d0306 0x14e429e84e9092e 0x1c9c458437b87ce)) (q (w 0x11b431985a104ee 0x7b444a867d06e6 0x12ac2f442778a02 0x1c2432587ef0dda) (w 0x189c31685a1110a 0x1c9c23686330c52 0x5ec33e43858a02 0xc24154838506e6))))) (q (q (q (q (w 0xcdc1b8837b04ee 0xc04152881b105e 0x9de132888d0d7e 0x9c603982710522) (w 0x1b1c195836111c1 0x143c2a942918d7e 0xb3425983f10dea 0xa6414a82890d8a)) (q (w 0x1ab405d829104f2 0x1b1c48584f9101a 0x14341e0841d0d7e 0xa4613281ef111a) (w 0xcae1f380ad1211 0x39c19bc327078d 0x1a54227806f06c3 0x14a432f87090de2))) (q (q (w 0x144424c84f30656 0x159c39586c50d5a 0xc0414883cf0716 0x14da037c2910ace) (w 0x9da180c4e91116 0x1cc138829100de 0x1ce0ae86b480df 0xd2418e802503b9)) (q (w 0xf3c05683ad1212 0x212a0eec2650716 0x18bc15481f108be 0x175c2d087090e6e) (w 0x197c3328669060e 0x140429483050cd6 0x12641f88511052e 0x1b14451867d09f2)))) (q (q (q (w 0x56c0a9814d0d7e 0x9942b381dd03de 0x19f20eec06f00e6 0x9940f7c69500c2) (w 0x54c0ad81dd00e6 0x1bac123406f80de 0x14042a440738bba 0x7c6289852883bb)) (q (w 0xa1425087d105ed 0x77615a81dc84e3 0xad40ee85dd05e9 0x119c396839c84ef) (w 0xc161a784f08523 0x2402195c3930015 0x8da1a7c25d03ca 0xdee05683718f9e))) (q (q (w 0x1f921c2c06f0d81 0x7941a78537039a 0x79612e855b0a36 0x1b8a1a7c34b0639) (w 0x182427984a3062a 0x111c1e143c18de6 0x10b6141852a87c3 0xfee20383fb0669)) (q (w 0x143222fc3d30a19 0x158428644a38aca 0x1264288877889a7 0x17a610c82548a93) (w 0xb5a251c3d90945 0x192c26142d785a6 0x1b6e1ec84d28cc3 0x1432371c5630a19))))))) (q (q (q (q (q (q (w 0x1c941dc46ed8ace 0x6843ba46f588ce 0xb5e2af82d68e4b 0x4522afc55f0fe9) (w 0x1dd41e3472b80aa 0xdcc262472d81ba 0x8141b987d48ef3 0x5a406981128f17)) (q (w 0x940c840d380a6 0x1e5e01c81148227 0x7240c847b7821e 0x17fa3e8c2390f83) (w 0x15141ae84ad0a32 0x1ba438483b5099e 0xb7616e87f48fab 0x1f9a3f7c4ff0db9))) (q (q (w 0x21123fcc21910ba 0x1ff60ce84b310d2 0xa2e14588950f7d 0x1efe14f84170e39) (w 0x22323d3c7a708cd 0x2254188480d8ace 0x13fc390482982f6 0xa2e145883e908b)) (q (w 0x214e0b78895060d 0x15523a0c3cf0e81 0xf343a7485d8ac6 0x1f1c164875a8e9f) (w 0x21fe204853c90d3 0x1bd2421c1811085 0xe1e1f5841f070e 0x3f2440c0c30775)))) (q (q (q (w 0x18fa441c5cb0b3e 0x15ac23b48858506 0xea401183aa9113 0x8dc10e88ee9117) (w 0x57407e421d847a 0x87610e83ae9133 0x228621382b50b09 0x14ea451c29f0a79)) (q (w 0x196c30e48a9882e 0xb9c25987f48cb7 0x146c173882c9157 0x15943bd48ad8aca) (w 0x22be1bb847a8ef7 0x22c61e28365078d 0x14e2462c267046d 0x8da463c5650822))) (q (q (w 0x83c46e48d784ca 0x2386134845e91bb 0xeb2471c4171211 0x121a476c3ab0692) (w 0x1b9a477c5c90c76 0x1cc17948f78646 0x9a40bb810e91ff 0x24160ab84669207)) (q (w 0x1cfa483c1ff05e9 0xb0c46e490b8a22 0x5c60b8847a91bb 0x1161e180450789) (w 0x112486c15705e9 0xf1a022c38b079e 0x59c23b40438086 0x1d660508758921f))))) (q (q (q (q (w 0xeaa488c84d0a79 0x139c29a4913871e 0x24561a183470752 0x116248bc2670a19) (w 0xad4123416d82da 0x5c622281709233 0x125248dc20105e1 0x14743a9491d8326)) (q (w 0x248610084c2923f 0x119a491c729099d 0xe441e249258852 0x24a61b58478924f) (w 0x1432495c55b0a19 0x124c1e3492d87ae 0x10241d4492f89de 0x10242ae87049263))) (q (q (w 0x24d605382389267 0x8e00d80230221 0x115a49bc33108ad 0x16ac0cd49398a9e) (w 0x24ee04486f88b57 0x86a49ec6ff0491 0xc9c195421b85be 0x12da195c3c9078a)) (q (w 0xf7419641e183c2 0x55c33b493f8682 0x131c123494182be 0x22c2be44cd899a) (w 0x1bfc12349438106 0x1ba437580c30a06 0x73c13981bc928b 0x24fa0e7c5390a6a)))) (q (q (q (w 0x8b429580130afa 0x8b2296c22b0a5a 0xe441f046258c4a 0x175430d86e08723) (w 0x140c38180c707c3 0x21ce1e88872927f 0x7fe02781ff0fe1 0xee23f8c3d71091)) (q (w 0x1ce41dc4947883a 0x252602781028e73 0x14211cc4ef0471 0x117a321c6430b1a) (w 0x109c2a0494b84ce 0x54c492494d8a22 0x253e2c3822a924b 0x129a3b5c2790ed5))) (q (q (w 0xdba4a8c35103a2 0x984251436f87de 0x255620b853892a7 0xfe24abc36308f9) (w 0x9a437643f98672 0x1d661c5875892b3 0x1fe2488c40d1221 0xd1448a47f984ba)) (q (w 0x19562818654922b 0xf02300c4fb0c01 0x146c18243c187ea 0x22062818880860b) (w 0x210a3bbc4fd0eed 0x5640ff48438ad2 0x17f627d85fc83ff 0x9c23e6c4f30f99)))))) (q (q (q (q (q (w 0x140c49e427183f6 0x1ce627f8738927b 0x23f2428c25d10a1 0x156c18248fd871e) (w 0x253627f894c860b 0x209a171c2e30ff9 0xfbc196407780ee 0x44c1d747fd87d2)) (q (w 0x1f5c29e84e7039a 0x105c05682a50eaa 0x256e3ff8688904f 0x254629e8951026d) (w 0x1e424aec18d045d 0x1d7c114495f8aba 0x14dc1f38279073a 0x10143aa475f8a6a))) (q (q (w 0xd2c29e49618a3a 0x259612e850c92c7 0x24f637586e91279 0x23be27d88ef045d) (w 0x1bf607e86fd0dc1 0x40c080807103ad 0x25a605b83b892cf 0x10de2dd8623086d)) (q (w 0x188e06282170491 0x2320edc1db095d 0x1caa046c56f0b22 0x24c08745918146) (w 0x1f0449a472b81a2 0x1e7432b47c1814e 0x208e41184948f3b 0x1e424abc95708ed)))) (q (q (q (w 0x18dc2fe496b8ab6 0x196173806492db 0x1404107807305e1 0x15b44964073856a) (w 0x1d163a284ce925b 0x121419f849d0bfd 0x17d4190433f890e 0x10c421985fe92df)) (q (w 0x19ac2f382f092e3 0xdde1bb833492e7 0xce4233497586f2 0x13543f4497788d6) (w 0x1fa40ab87b28fd3 0xaec21785450992 0x4ec018813c92f3 0xfe404189430232))) (q (q (w 0xcb42c785a50c3e 0x119c235897706b2 0x179431785dd0b4e 0x151428c897905e6) (w 0x133c0ab86dd1136 0x182a018c42f0576 0x1fa40ab8119830e 0xc4263842f0576)) (q (w 0x4ee04487b28063 0xc433a85e705e5 0x4d2018c1570576 0x24010801d0246) (w 0x4f62b7858a803b 0xfe620f83e90521 0x131e20c84050669 0xbcc17b82ab11f1))))) (q (q (q (q (w 0x4d40a081368adf 0x162e1a489628283 0x32a2c7c187045d 0x2f437e40cb8ae6) (w 0x1c4046457382a2 0x109420f85fa811b 0x140c06182468b4b 0x17c419045a7841e)) (q (w 0x168407f460b8bf6 0x1ea63d4864e8c3f 0x83c0d987870455 0xeda3c3c4fb030e) (w 0x15f44b747b38186 0x924270888092c7 0x25e606283b892df 0x109c063815704ed))) (q (q (w 0x574061827692f7 0x22841db4277884e 0xaa42a9497d884e 0x10241c5888a92ff) (w 0xf163ba83c49303 0x1d4637487090ea1 0x14239ac73505e1 0x57417a413d827a)) (q (w 0x260e05683b08eeb 0x144e28983ed0a51 0x10a4a7c94f0ce9 0x89c17b4043808e) (w 0x222c18e83a8808f 0x2616050810e844f 0x127624e849b0bfd 0x161432ec6ff0cb9)))) (q (q (q (w 0xad4061890b130f 0x13ec115498989fe 0x177c3ae898b830e 0x25cc32b498d85e2) (w 0x26461f3884a931f 0x6ca3d9c4270f65 0x130a0c2c18503ee 0x65c2ba41f78956)) (q (w 0xfac44e49938b7a 0x15f24cac46708d6 0x14aa4cbc0b70182 0x16f24ccc51504fe) (w 0xbc24cdc897095a 0x25ba4cec28503f6 0x25be061802f005a 0x17024cfc3390989))) (q (q (w 0x4524d0c2b9055e 0x6c1d849a38036 0x31c37f8654934b 0xfcc0a249a78852) (w 0xbc40d28244828b 0x26160bb8984834b 0x3fa483c15f120d 0x6c24d4c04b0182)) (q (w 0x26ae190802f006e 0xd5e1af83570985 0xd7e2df862107ed 0x6bc0d981d30335) (w 0xfde02781b283a7 0x6ba310c9970ff9 0x12c1dd89ad806e 0x145429549af8182))))))))) (q (q (q (q (q (q (q (q (w 0xa040c582288a2b 0x26c617787e88317 0x98c04f829710e1 0x27c12d876c84c7) (w 0x21c613e851484b7 0xc2a131c17704c5 0x6f23d6c5390f5a 0x6ca164c2c9059e)) (q (w 0x12fa009c00f0026 0xafa25fc35506ba 0x145c19642bf8a32 0x26ce267854506ba) (w 0x17ea355c29f0d55 0x1b0a4dac3f507da 0xadc2de49b78822 0xa7c18542ad855a))) (q (q (w 0x90612082f09373 0x6ba4d6c02f1359 0x26b41dd80330056 0xd7c1a0899e8057) (w 0x194a019c35707ba 0xb4c2aa41af844a 0x1aa434f86a10a36 0xd0606288b2844b)) (q (w 0x1312065c0710195 0xac42e0435f8402 0x194e0b288cc87bb 0x6f214ac2950599) (w 0xbc1dd48b385ce 0x9ec14085c0919b 0x122624c8488933f 0x15762ae87a50dad)))) (q (q (q (w 0xb6e17082db0379 0x1152065c08b0195 0xb8644787f506ce 0x2a604b80a90015) (w 0x112e22584530669 0xcb236bc3170f29 0x22ec4bb899706aa 0x109c07a808708d6)) (q (w 0x946276825086ab 0x7ae14c81eb0e95 0x37e06f80e50015 0x13b604080870af9) (w 0xbc23a5c4ad0a85 0x12b426041d583aa 0x1f4e3e984c28f2b 0x18bc37083550769))) (q (q (w 0xd5627f83810c36 0x86e0de87b90435 0x25de06384290dc1 0x31c21481570de9) (w 0x109c45086e0935b 0x20f6152883c9377 0x16924dec31f077d 0x5b423a49bf8aea)) (q (w 0xcbc198834708fa 0x13c20b6c7530a6a 0x258a4e0c305094e 0x187c30e49c3806e) (w 0x13d41f887ec8c3f 0x271e0a986f4938b 0x27261ff840f0669 0x217634882d910b9))))) (q (q (q (q (w 0xcfa4e3c429138d 0x12d42ac433f89ae 0x25ac0f481ce896b 0x1e920e7c51b0676) (w 0x12c44af45598966 0x1ae41ed86e292bf 0xf6c28649cb8daa 0x1074214885c939b)) (q (w 0x1036206833490bb 0x182a3b2c18d0ec9 0x1b841dd8433005e 0xe042cc861501fe) (w 0x189415c81d4939f 0x161c114818b031a 0x1ddc2ef86710c22 0x181a0eac4fd073e))) (q (q (w 0x13f41cf8769035e 0x9241ad89c2835f 0x18961c083bb0dc2 0x1e2a3b4c4291209) (w 0x12ac2ff477782be 0xfd41f685fe8f17 0x270e2558962920b 0x14444a684b90b05)) (q (w 0x18a423183f10702 0xe7430386090e12 0x12e621383f10702 0x27460ad837308d9) (w 0x1952487c445121d 0xf86063842907c2 0x1d9236bc3150dad 0x196c3704765862e)))) (q (q (q (w 0x57c39989068cb7 0x6bc0ea473386e6 0x84c36b84df09b6 0x185446680fe835f) (w 0x26fa0eac0c10b32 0xc5c31044df86de 0x1b5e1c0839f073a 0x119a466c1f30989)) (q (w 0x161c314895d0c42 0x13f436b86110c12 0x1702310c15d0112 0x15ec13d8481119a) (w 0x257411687df073e 0x161c304864b0316 0x11ac31986290c5a 0x13f41c0862106da))) (q (q (w 0x30405b815d0112 0x188610789188317 0xf7236bc2050ef1 0x10442ae43dd8556) (w 0x13fc21a85728abb 0xdb439485408ae7 0x62c26d81af0956 0x30427e838107f2)) (q (w 0x13fc0ae84270dfa 0x57c3e1418b8112 0x6be1b982050fa6 0x25aa102c7a50a71) (w 0x15da1fcc4530962 0xf9c30e85390b0e 0x13f41c087210772 0xee226dc5030112)))))) (q (q (q (q (q (w 0x77c3ab45778f7a 0x231a3bcc30b0e53 0x1d841ce47bd853e 0x1f4e38d850c8ec3) (w 0x152a466c1ed0365 0xa7c18585390552 0xfa41f7860b06ba 0x1e841ce817707ce)) (q (w 0x172c37487090c1e 0xe040c3822f0b8a 0x109c10784ff09fa 0x5dc4dc454b8192) (w 0x13fc2a5865b0552 0x6ca2a5c427041e 0xdcc0c384630b66 0x1d5c41f83e70cfa))) (q (q (w 0x31c08580490d2a 0xaa40ef865b0162 0x1dfc0bb830b03da 0x1a242a5807d053e) (w 0x83c27f87d3084e 0x14f424b860088c7 0x1a222a5c3e7072e 0x1ad423185b384d2)) (q (w 0x1de63bc883488c7 0x1d143e9c0351385 0xdcc0aa872f0dea 0x1d5c2fc83e70cfa) (w 0x77c35682d10d2a 0x5dc0f6830b0552 0x9a427f829f0efe 0xe040458083084e)))) (q (q (q (w 0x128c36184630d12 0xa42397c68904d2 0x1d5c34a815507ce 0x17e40ef82d10cfa) (w 0xa7c3bf81770616 0x9a427e83810d5a 0x128c36141df884e 0x1a24134872f03be)) (q (w 0x1a020efc6b508c6 0xaa416c841d127e 0x12c428d85530f22 0xf6c495825f0d0a) (w 0xa7c38e88c7098e 0x1a3c28d83b3072a 0x71c39e446383be 0x5dc18586c7059a))) (q (q (w 0x71e134829f0efe 0x118a347c4970bf9 0x223a0e3c1df038e 0x77e28d855306ce) (w 0x235a0e3c1c70d69 0xa640f5823d0602 0x206a0f5c2690d46 0x25640f586a30212)) (q (w 0x4260e3868904d2 0xa6440d84711125 0x42608486b4838f 0x4240f5c5670d69) (w 0xc060ad87c48213 0xd9e05e81530df9 0x82428f88c10ead 0x118e1868895040e))))) (q (q (q (q (w 0x5ec2d083010cf1 0x1a7c06186e10c3a 0x18ac23f839e8dfb 0x186c27185870c12) (w 0x1b84287861d0c2a 0xe04061820f09b6 0x1ab423fc08909fa 0x99412f86a309b7)) (q (w 0xecc1ca83db0dda 0x13fc2b3810901e6 0x2522271c42708b6 0x1f0c36c861b82b6) (w 0xc541cf46d982b6 0x172c3ae860f139e 0x61c315472f8c56 0x1d162d385d10eba))) (q (q (w 0x13fc1c081870e5d 0x10c4061808909fa 0x1b823bfc6ad0e5f 0x1dfc26d461f8c3e) (w 0x1ffa26dc4ff0ace 0xa7410f477f9086 0x1a5416881730616 0x74a3e2c0b1017a)) (q (w 0x16ec2d48187135e 0x15c41cf839d067a 0x10cc21886090dd2 0x187c2cc85970b3a) (w 0xe043bf87c501fe 0x8fc04484fd09fe 0x136c12f850d07b6 0x159c07983b3072a)))) (q (q (q (w 0xc3c146889483a7 0xa36168816f0bf2 0x1a9c1ed82650dd9 0x9940e3850c8863) (w 0x10c42b386a30867 0x74c07983b3072a 0x10c612f89cc83a7 0x138c0e944db8ace)) (q (w 0x1cbc23f41d38212 0xb0c32d44e389fe 0x229c49d45bb886a 0x18ac2e5859f0c1e) (w 0xe04281847f030e 0x17f230fc08909fa 0x184430685870c76 0xf9c355871c8cb7))) (q (q (w 0x1d7c24b865b073a 0x13f4359851b030e 0xd9e21483668d57 0xe5430f84310d55) (w 0x159c07983810766 0x424044845b03a6 0x1aa414c88d68863 0x118a30fc4e90a36)) (q (w 0x21ea231c69105b2 0xbf4166804906d6 0x54c170810108ca 0xc0433c84630272) (w 0x187437485a10c4e 0x217437e83b9080a 0xe041d982650d52 0x30c281823f08b6))))))) (q (q (q (q (q (q (w 0x159c29c83e70a6e 0xe544e6807d0c3e 0x116c2b380f30766 0xa7c08481d30862) (w 0x9940b2881a88c7 0x11962b386a90d3a 0x14de42e84f90e41 0x14dc30fc2651399)) (q (w 0xecc1ca871d07ce 0xa7c28d845b0ace 0x3cc231836708ca 0x30c281843103a6) (w 0x59417043678212 0x97c16b82d307be 0x1aa434f82250e3a 0xecc1ca861f0ace))) (q (q (w 0xa7c22d856701e6 0x10c40e9810906ce 0x107444786c6844b 0x1d14154850308fe) (w 0xb5e08481d30ace 0xf9c170c65b0739 0xe0439e871d092e 0x21921b3c08909fa)) (q (w 0x159c17c85530966 0xb8c43242f98a36 0x1b1c1b382f90d5a 0x74c08482d70ace) (w 0x1b5421986a885af 0x1ef435342f98ace 0x11c44e543678a36 0xa64449881b0a1a)))) (q (q (q (w 0xe5417c836704ca 0x4242b380f30766 0x42616b822503a6 0x14f42c386370d1d) (w 0xee41f3861d0c2a 0x13fc27e8381108a 0x42608486b483a7 0x9e430e85870451)) (q (w 0x61c27f81d30dc2 0x8a43b585fc83a7 0x6440b3801c844b 0x147c29e81cd12a2) (w 0xfe4174401d8fae 0x12c1b688e88533 0x1bd4235836f1176 0x168404383810202))) (q (q (w 0x1b8437486270c3a 0x3fa16bc42709fe 0x31c2dd42e98b8e 0x3240cb857685f3) (w 0xfe625f860a86cf 0x151425684ab067d 0x157a15fc2bf099e 0x22fc2fe44318966)) (q (w 0x1d743048637073a 0xb34218443389fa 0x1e82218c865053a 0xd44b144639366) (w 0x1ba4384846288cb 0x1d94117857d0b8a 0x31410784fd0702 0x31621382b510ce))))) (q (q (q (q (w 0x22ca231c7e9045d 0x1c2439f42df85be 0xb8627e82e088e3 0xe0436384f1092e) (w 0xb861c082e088ff 0x1c2421389b10521 0x12fe1c0839d0c0e 0x61c11487610d86)) (q (w 0xe041ce86110b0e 0x11fe23f810909fa 0x147e34a82011219 0x1ba41da84650dc1) (w 0x114c361851f0bba 0x12c4154896b083a 0x4241c086c703be 0xb409e446586a6))) (q (q (w 0x16e409ec7db0366 0xed43da861d02be 0xed61008427030e 0xd43d786130771) (w 0x8041da8963006e 0x119436183b5884e 0x22c041833506a6 0x14de08483810112)) (q (w 0x161c2afc1870451 0xe7423f861104f2 0x11fe27e83810a6e 0x1d8229bc2610a19) (w 0x18442c38229097e 0x12fe27e8381073a 0xf9c202841908fd 0x157e13c855e88ff)))) (q (q (q (w 0x61c170876b0451 0xe041ce86110b0e 0x146c36342e189fa 0xd7a2ddc5390aef) (w 0x14d424b877108c2 0x16ec13c86c70a36 0x172432586c30212 0x1e822ddc5bb0abe)) (q (w 0x1854323802b07f2 0xfbc1f484330b62 0x1b0c24b81870702 0x11840fb43f98a7a) (w 0xd410087710c16 0x109c1f487a10dc2 0xe7c18a86c30702 0x172c374864b0c1e))) (q (q (w 0x9e411485c50b92 0x13f41c0818707f2 0x11fc17085bb0212 0x125c2878806806b) (w 0x4c20fbc53d0a72 0x25ac22a81470286 0xcc41a885590fea 0x146c29c85350ea6)) (q (w 0x1f41d984650d8e 0x16e4374802a8263 0x1ff431e86351286 0x7dc25583b50a96) (w 0x20c0458381084e 0x42410081870112 0x12ac3d484c2828f 0x109c10083b506da)))))) (q (q (q (q (q (w 0x1b8415a80ca83ef 0x16c430a82f10056 0x7dc1cb86050bbe 0x109c0a382790062) (w 0x61c10081310d86 0x22c04481090702 0xd623f80350106 0x13f41f381870ec1)) (q (w 0x51e25982dc8263 0x121424b85770a69 0x61c11785c90c76 0x13541c0813109fa) (w 0x4f2098c4ff09a2 0x1ccc28f85e10f36 0x25ac154841d08a6 0x20c04584b103be))) (q (q (w 0x4f60c382010112 0x9e424b88790455 0x4f426385390a6a 0x13f436381870a36) (w 0x134427f81310d86 0xd6084803509aa 0x1a5435686eb0e05 0x12cc16e85c51026)) (q (w 0x1574153855f115a 0x42420886c70e86 0x16b42fb83748263 0xe7419c804f0956) (w 0x1f6c0d984c10336 0x75432d879506be 0x10cc24b85b10c8e 0x13fc27e83810a7a)))) (q (q (q (w 0x4f60c381090402 0xe7407c803303a5 0x15c4325860f0366 0x1dc411485c90b96) (w 0xe04271813d04f2 0x42410084fd0a4a 0x19641174033830e 0x143c20e820f0e7e)) (q (w 0x254c0b684770d5a 0xcc38d868902f2 0x42427e83b3030e 0x4c429f841108b6) (w 0x21343a94033806a 0x5e4098c53501f3 0x104436386890a36 0x116c01980890e36))) (q (q (w 0x253c39f413d806a 0x143c13c841d041e 0x5b44a884770d5a 0x1a240c3817912a6) (w 0x1044044807d09fa 0x4241d9813d0a7e 0x116c01980890e36 0x156c3634033806a)) (q (w 0x4f616d821e806b 0x3120c5c18b0211 0x13fc1c0820f06ce 0x61c25f83ef084e) (w 0x6bc15c878a818b 0x12ac30541af8e66 0x192c3d0802b0986 0x17142e486e90ae2))))) (q (q (q (q (w 0xa043ea85dc83a7 0x13fc018878f0576 0x11840e941d5884e 0x80427f87710452) (w 0x141406941d3830e 0x4dc04e80910016 0x58406a813d00b6 0x1ab434a867d04c2)) (q (w 0xa0413d81af0d12 0x3141f381d304f2 0x12fc1f783e903aa 0x62c1008427030e) (w 0xd436183810212 0x912062c0330aca 0xac40ca87db0b9e 0x177c12086e0827b))) (q (q (w 0x176c2e2875d0dd2 0xd9c2bd899f0456 0x61c10084fd0702 0x62e281813d041e) (w 0xee425586610c31 0x250c06587fd113a 0x109c27f80890702 0x185401540cb87d2)) (q (w 0xf8c01541af8b62 0xae33a86730b72 0xac2a084ad0f15 0x121c140827b09ae) (w 0x32c0d786370c0a 0xe5c1f783e903aa 0x61c0c582010702 0x20c21384fd09fe)))) (q (q (q (w 0x22c1c081f70116 0xae27f80890106 0xac065c5650d85 0xcc06280350212) (w 0x18a447384de8057 0x182406080b70b42 0xe041ce87ed0c22 0xd622582e48067)) (q (w 0x6aa062c04b0201 0x16b44d081c10336 0xbd417b857b0572 0x17942db80c101ee) (w 0x9dc040808705ae 0x804292815d06aa 0x1a8a0c5c4270212 0xd1c3a9402b8056))) (q (q (w 0x7cc4cf41ab8a6a 0xadc2d582ac8383 0x1f6c0d98281005a 0x179c2dc82f705ea) (w 0x1bea0e9c1870402 0x1cd411641d58962 0x26020fbc20f056a 0xcf44754229879a)) (q (w 0x19622980648483 0xd02122c5030c45 0x140431042778a06 0xade17d8868855b) (w 0x201215cc4fb12b9 0x13cc24442d789ee 0x86e3e7821a85b7 0x200a16ec4f70859)))))))) (q (q (q (q (q (q (q (w 0x140c17c42e189e6 0x4ee27e813a85cb 0x71a17cc50312dd 0x140c4d641c78ad2) (w 0xce6281836685f7 0x219a19ec4f90705 0x13dc296434189fe 0xd9e152874886a3)) (q (w 0x13bc10e80071121 0x105c11b84e90a76 0x87615280ad047a 0xada1c1c565103d) (w 0x13fc4dd42b784b2 0xed628183e0872f 0x18921f0c0bd138d 0x39417543e38a06))) (q (q (w 0x6e40d087f904aa 0x20bc0f289010016 0xa941b387b10432 0xcc14843f984ba) (w 0x42417683f88067 0x13e401942918056 0xce084815d0702 0x12c434084530f21)) (q (w 0xcc342833505f6 0xce2ad81090702 0x13e425888cb0e41 0x1a3419a85030186) (w 0xc141f380330d62 0x146c15289610eaa 0x2702019c2670ab6 0xa9441e84f1039a)))) (q (q (q (w 0xe54019892b07b6 0x1b1c28d877b0766 0x2082019c02b0522 0x6843fc825501ca) (w 0xa943b689010152 0x86412e853f05da 0x104444941cd8212 0x68404b800a8523)) (q (w 0x1f7411b80df04aa 0xac0e68032812f 0x736152829081bf 0x107423c834706ed) (w 0x14f40ff83410cfa 0x26dc152896102ce 0x15942b98695056a 0x42406183970d86))) (q (q (w 0x14c00541ff8d5a 0x19f4085805500a7 0x2c404f836702c2 0x1b0c21383970e66) (w 0x1a5413382b50946 0x7fc34481090e1e 0xac01980df0d5a 0x37e10c880e8067)) (q (w 0x170a0ffc19712c5 0x1d7423142918562 0xbee2ee85df0e12 0x1db20c5c18b0d65) (w 0x1b1a1b3c07d04ba 0x4240c580c3072e 0xac36183670d12 0x96c015418b8066))))) (q (q (q (q (w 0x1d24029425b8316 0x234085800d054a 0x1a54399867d02c2 0x99c11180f300fa) (w 0xd0406480b10e1e 0x1ab40848427056a 0xac12d86c30d8e 0x112a029c0330316)) (q (w 0xb9c25a408d860a 0x92c17a410b88a6 0xacc06386ff0317 0x92e1da842902ae) (w 0x6e40dd829903bd 0x258418289c1066a 0xac0f2855b054a 0x14e08482ed00a6))) (q (q (w 0x1dec15289610039 0xcc03e85650822 0x151a00ec02b00a6 0x18c4088402b895a) (w 0x14e24e84828067 0x1ba42cd82f90201 0x4262ee85e10dd6 0xab20dcc5d70559)) (q (w 0x18dc112425b8162 0x1dd2112c1870eba 0x220c117429985f6 0xa6205bc213016e) (w 0x9ec14088f91342 0x15ea117c18709f6 0x23d4117804b009a 0x61c05b82010ee2)))) (q (q (q (w 0x8be213815d09f6 0xa044d0802b0b81 0x25b2015c1c104f6 0x270c3a842998eba) (w 0x5743ba85470bba 0x2552173c42709fe 0x270a17cc77104f2 0xedc1dc87390712)) (q (w 0xbe617c86be85f7 0x8bc363851b0ab6 0x8be351815d003a 0xf542b288630055) (w 0x26dc361857b02fa 0x1b1c025804d12b6 0x8043b880b711ea 0xcd21a0c18709f6))) (q (q (w 0x255c48a87530a3a 0x15941b3c40908fa 0xd040a686c307aa 0xd43d283048683) (w 0xd62ad869b1156 0xf5420480f91265 0xbe40a68151006a 0x1afc1a0851b0ab6)) (q (w 0xd6351822f003a 0x15e42d4802d0335 0x3e613d828103b2 0xd635680350d11) (w 0x1aba0cdc0991001 0xa3434a422f89b6 0x186c07e867d017a 0x97c20b82250b32)))))) (q (q (q (q (q (w 0x1ad411786ad0ace 0x8be22d801d0766 0x97c34a828d0cf9 0x56c35a86ad0ace) (w 0xd4351822f02a6 0xa3612f8382845f 0x1dfc47a884310ad 0x1b0a17cc6cb030e)) (q (w 0x7412f82f90706 0x16c446642f98d5a 0x104414f82250622 0x53436581870efe) (w 0x105c14f87788683 0xd060a6825f0682 0x1abc35883d506cd 0x1ad417c814d0682))) (q (q (w 0xbe600e85250e2a 0x1a7c350828d0d4d 0x7411782f90d4a 0x105c4514035806a) (w 0xbe6218871c845f 0xec201ac0350d11 0x81c3ab40218042 0x19bc3824341861a)) (q (w 0x15f444e43678a36 0xd761ae896286ef 0x268417981c105e9 0x16405581368383) (w 0xc2c394831080b3 0xbdc0fd89a08623 0xd0c18e41fb85e6 0x7ec0da899e85e7)))) (q (q (q (w 0x12520dac57b0382 0xc7c25482a904a2 0xee41db87390dca 0x2a0e0c6e90e12) (w 0x26408d41fb8132 0x94627d858e8237 0xcea1cbc3830d7d 0x9e43638695011a)) (q (w 0x1954154820105ee 0x1bac2f285a7055a 0x57444c85970b3e 0xe5c10780c30d86) (w 0x7401a823f04d6 0x16643ae8250811b 0x23604686b485ef 0x109c1dc84cb0b1d))) (q (q (w 0xbda1cbc20f0a06 0xbea17bc035041e 0x1b1c20e86150ce2 0x102417c8889044a) (w 0x1afc4d4804d07aa 0xbdc07f80fd029a 0x7401a80c30a06 0x1a217bc08d0ace)) (q (w 0x2c165805f03a2 0x46c1a0805905fa 0xa7c20b828b045e 0x1242b387ff0d2a) (w 0x5340a986bf00bf 0x30c00e80ff01fa 0x1d7437483968237 0x30c08d85990b2e))))) (q (q (q (q (w 0x10140ef83348237 0x1a5c17c82d90832 0x5340a9805f0d9e 0x17e2b380ff01fa) (w 0x10040e8c4130669 0x159c36382f903be 0x1bac2d382a90d7e 0x1b0c08d805f0b2e)) (q (w 0x23401a801d0186 0x94201ac6a305ee 0xd4344405f8b0e 0x23620b8204806b) (w 0x105c380411b9156 0x3ec02581b483bf 0x6d2102c07f010a 0x1fc04280c101ea))) (q (q (w 0x1ce4025835c836b 0x31217bc101076e 0xf543c240c58182 0x11c0d942f98aca) (w 0x16742cf85710bca 0xbe436140478202 0xbf601a807d05f7 0x17941028201008d)) (q (w 0x2140ae82f70b3e 0x1ba4213870900fe 0x1e6c0c240478d6a 0x6d42bd89a10bc2) (w 0x30403f808505ce 0x11c35a820101ee 0x5741028100808f 0x11c35a85970bba)))) (q (q (q (w 0x3040da86b48183 0xbf401a80470bba 0xc240ce8756808f 0x97c14f84170382) (w 0x1b9415485670d5a 0x1c2437484ff0772 0x1eb2060c2fb084e 0x97c14f841702ca)) (q (w 0x2f42b386ad0d2a 0x109c27f87090182 0x19f205ec07d05f6 0xc440bd814d0f86) (w 0x1ab412f829f082e 0xbec21380bd0c4e 0xd4023856700fa 0x2f600e86be808f))) (q (q (w 0x13fc3be4047808e 0xab445087930183 0x1eca07bc427056a 0x30c374893d03fe) (w 0x5ec4a84165884e 0x5942cb83010cfa 0xebc2c5833506a6 0xa7c29c84e70a3a)) (q (w 0x3dc35a8567082e 0x1fc042807d05fa 0x1afc02380c3006a 0x46a023c6a3003a) (w 0x51c04640f78a36 0x23628d841706ce 0x232023c0470d8d 0x156c07b408d8ab6))))))) (q (q (q (q (q (q (w 0xcbc198845481ef 0x14e414988110ea6 0x23407b84170f7e 0xbe4023851b0ab6) (w 0x2f401a807d0766 0x7c00d806a806b 0x11e1c48978803f 0x2362035c0350d11)) (q (w 0xb2410f408d8192 0x3de18e89308193 0x11f40b6891509ce 0x10242b280a5020e) (w 0x46e1eb82f90706 0x244420889570669 0x9e44c5414784f2 0x5b6061830082cb))) (q (q (w 0x6d637586e9134d 0x18020e0c3d712b1 0x139c1d441ff8626 0x102444580f6840b) (w 0x87e12f850c81ef 0x46c083851b0261 0xf543c283830812 0x3de27380f6820f)) (q (w 0x14e41a784e71261 0x8cc057811b90fe 0x8044ad81b28263 0xb2620481308467) (w 0x10240d5891501ed 0x6ae221895e81ef 0x31c2c2865d0181 0x189c3b440c18586)))) (q (q (q (w 0x81429c41b5836a 0xb9e0f688da840b 0x2a17bc04d132d 0xe244b442fb80aa) (w 0xc4610183f685fb 0xd7629d88870475 0x1aa1b3c34b0a75 0x2840ef4397904e)) (q (w 0xafa0efc39707ae 0xafe31e86750ee6 0x13bc42488ed119d 0x29c1eb823d118a) (w 0x13bc0898934872f 0xa8c299871f0762 0xa8e1eb80a7072e 0x13bc454834b06b9))) (q (q (w 0x142446983b109ce 0x105c056821d054a 0x99c151421d80d6 0x1edc00d800a8547) (w 0x74c15f401b822a 0x58434a82bb12f6 0xec4283801b029a 0xf5c20b80a10336)) (q (w 0x109c27f84fb030e 0x1a8c100855b0d8e 0x77c361821d0546 0x1aa00dc1df03d6) (w 0xe0c17c82c9020e 0x6c1d9856507aa 0x30621a80c08037 0x41e28c82bd0a89))))) (q (q (q (q (w 0x23b420188f70669 0x97c37141d38756 0x7ae12f88b683bf 0x264a10ec08901f9) (w 0x12ec16e42a3832a 0x161c384866b0a86 0x83c11681f70b8a 0x7de280851109ee)) (q (w 0x2372116c4990981 0xcc43a942bd8a02 0x19da15fc3fd0a3a 0x19ea164c15902a2) (w 0x53e1648693029e 0x87a14ec29d0a79 0x1ac2b48259038e 0x87e2b48818838f))) (q (q (w 0x71c10f828d0d91 0x97c40c41c784be 0x96600e86c0843f 0x15a410f41c7838e) (w 0x12520e3c953038e 0x10f4457421f89d6 0xb2600380ec851b 0xb7629784c90a61)) (q (w 0xcc621584ab099d 0x3ae07580e30015 0x3e080800f01f9 0xd2e142827d12e1) (w 0x166c45a800f0af9 0x3e2ee85e10dd6 0x1a5433e80cd05f5 0xbee08a810f0f6e)))) (q (q (q (w 0x1d3a1aec4ef11d9 0x14444c74397815a 0x123c1e143af856a 0xed62aa855709ce) (w 0x88c13c8231046d 0xf642b58536876f 0x13a4126849087ef 0x1ee413a8836849b)) (q (w 0xc3c18581c5037a 0x95a0dec2d305c6 0xadc41a41c5849a 0x9360bf82970616) (w 0xbc213ac1c30611 0x8041d742b78506 0xec41f382dc85c7 0xc72184c3130902))) (q (q (w 0xfac0f8430f91da 0xfe626b887683e3 0xff60ae820111e9 0x8b2200c34508ed) (w 0x104e10086570e22 0x3dc23e81270235 0xe5a07bc4090f0a 0xf3407b411b8816)) (q (w 0xe5e14283dc81ef 0x24721e6c49f0a51 0x21c2bd442b8952 0xf3c1d6442d8102) (w 0x112e20583a88867 0xe742c183f90c19 0xdcc10184c487f3 0x7f421285fe88c3)))))) (q (q (q (q (q (w 0x131423583eb03ea 0x56c1b989d1028a 0x7d61ea844a828b 0x7f6272834906cd) (w 0xd2613b85a70009 0x22921b3c561121d 0xeb2225c2dd0e46 0x8f4231c8ed119e)) (q (w 0x1fc0c380b688cb 0x11fe2778464816f 0xc3e1eb830f0fe1 0x11b2240c48b0365) (w 0x94010446d87e6 0x81e103882a8043 0x82224c449124d 0x121e05280190e8e))) (q (q (w 0x10ca15bc201056d 0x100c19a44338716 0xc8c4124489882a 0x124613f82a28917) (w 0xdd224ec35b0c15 0x1304261849f0b4a 0x17c43208603095e 0x6a41ad89ab0be6)) (q (w 0xe2412281d90776 0x30c002834905fa 0x26aa002c04d0096 0x6a61dc83bb06ae) (w 0xeaa0ecc4030755 0x1b4a04dc38f0136 0x268a122c92b09a6 0xbf644583ad08e6)))) (q (q (q (w 0x2c03d84631269 0xeac239810f0f6e 0x44c23983b080f7 0x2c0e489350f6e) (w 0x1ee03d84ef071e 0x1ec243823905f9 0xbf606883c680f7 0xb821a4c40b08ed)) (q (w 0xdd628886df0e16 0x11f20eac56103a9 0x82c2a9438f92ea 0xeae11088388417) (w 0x12ac13e82851209 0xad41008549075e 0x189c49243bb8a02 0x3840054473928a))) (q (q (w 0x3da070c32b01ce 0x23d2073c5650452 0x2a07bc189010e 0x24a20c4c3c7064e) (w 0x13d4422422987ce 0xdcc1814487884e 0xa8a180c15b0602 0x3a40f54303842a)) (q (w 0x127e497825686e7 0x1b720f5c2d103d6 0xb82251c4ff130e 0x81c2fc44af8a22) (w 0x6fc1814207906a 0xaa416582470486 0x12ee37d86e6896b 0xf0a25fc2b511f5))))) (q (q (q (q (w 0x106c1e1c3cf0716 0x4be1a2812f0666 0xcce217815308d5 0x93e277824f0795) (w 0x1f0a1a2c32f126d 0x10d41ba415b82b6 0x88407182548797 0x106e052886a81c7)) (q (w 0x1d02052c0a51349 0xc72022c0450f1a 0x225c2fd4435868a 0x222c02289088987) (w 0x1f32263c38b079e 0x12da264c6370de6 0x27c34441e983d2 0x35c16a44b78d46))) (q (q (w 0x248421581b085ab 0x256c07f442b8402 0x7c627981f08997 0x23ba008c0110631) (w 0xe7c270831989ba 0x134e2918822873f 0x15fa06cc0d9109d 0x135610c81c90f12)) (q (w 0x136e1c684030751 0xa7226fc1810519 0x1eac121429d894a 0x52a252c3810186) (w 0x159c470411d823a 0x11e28180468297 0x41a271c4f71331 0xe4c17e41078a02)))) (q (q (q (w 0x75622181d485fb 0x232221c4f50a25 0x13fc060408d8a06 0x12ee22684ba8183) (w 0x134a097c363025d 0x29c187436389ca 0x11ce2148472861f 0x3da265c0f30995)) (q (w 0x13d41fc40f7809a 0x36e06d800a87f3 0x9b6137826d048d 0x99c1ec80a700f5) (w 0x45400c800a80f7 0x12dc0bc823d0f6e 0xf6407982790e92 0x1a52137c6a304ce))) (q (q (w 0xbc415482bb01be 0xebc33586ad0bce 0x9bc28884990a56 0x80403d86bf09ea) (w 0x15ac2b286b50d8a 0x1a8c13386db0d8e 0x1a8c1ec82670a1a 0x37e04c891280f7)) (q (w 0xee41fa83ed0939 0x1ba41ce808d1102 0x16642cb86090dd6 0x13d406185030702) (w 0xcf2137c089041e 0x172c2f8860f136a 0x69c1ad862b0642 0x1ba412488810772)))))))))) (w 0x83c28183810dd6 0x9bc07f804d1352 0x224061801d0d8a 0x4df))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2256089379257186495026787043542429073750271564385651654665),(7,8296300321064353740143185021288454),(8,1459212463857246217),(9,162730942308357),(11,846777897163235461),(13,16980287575),(14,16979255381),(15,7674732831760427630725),(16,990910679572848773),(17,7969880750134456926341),(21,122106193677446372066238496),(24,4685909879624235917343),(25,65288783476258499906945172),(26,1139509671972495385),(33,972895731106242695),(34,999917329071644804),(35,1540282755446136851),(41,881448370435926785273295749166),(44,8117526762517664243845),(47,238047824592916),(48,9445602261634590695569),(50,9408771818932743168154),(53,139100301754455),(55,118209647484953),(57,38385793119740276307787798),(58,126033542186047456325828627),(59,972895730300788883),(61,15100747828),(70,1396163716932059143),(75,6936804534663689683103),(77,990910679572979859),(82,8117540287059971874949),(84,12147925126),(89,10330559504839942021139),(91,4280036467407403032595),(92,14647975849152439640089),(94,16980279383),(96,69824827285535),(98,1261055726567235591),(100,869295895434592406),(101,17249050720),(103,100615582834820),(105,7969822189595405721735),(108,828762948696744071),(109,968358042658816132),(111,120960776315027),(112,999917878961758340),(113,968375087236694163),(115,139103322169557),(117,118209782145156),(123,382832358753247237),(124,19647369133240279133118473),(131,1720444882952609847),(132,97019507005258390101475335),(133,1148555357825917087),(137,13221855397),(140,35061247124809994111172640),(141,123709488275637),(142,8191210155471317229710),(143,139102919516319),(151,9298167940976609992911),(152,5192923324204900924559548483018901),(157,210469454010749894714980565017),(158,531460493849042991),(160,8228238752157246062732),(162,7464798281714388420300196932689937),(163,77380587521267341636927549),(165,139102650900633),(167,864777999537676313),(173,1585320401456799761),(177,1130504673687797908),(178,169337474687026),(182,10330613578273650843665),(184,77380661308242536426627217),(194,162732083355656),(196,7969961829221199396996),(197,1544770410477125664),(205,139102718173331),(210,6491138631658601506050866701312037),(212,7464773583669061218677123556179990),(213,140204712927439),(215,15348222541916635693063),(218,3579082729298489434143),(219,220455974060076),(220,15975452360722967076886),(222,9445881489759491514528),(224,139102516682905),(226,77380661150598955605057686),(227,139103321989303),(228,828761849185280148),(229,1351821),(230,1153060607928762549),(231,1153061709319749852),(232,1139532216391082190),(233,9408812373323179245716),(234,140202833764559),(235,3099395315889445421062),(236,986407079945846932),(237,1648386740299874343),(238,15237582613718174720022),(239,140202229637303),(240,139654017433777),(242,140204712583349),(243,7047444454062500708488),(244,139654017433791),(245,65289927228437565975814294),(247,9445602261634589638672),(248,1711436585126076507),(250,123709354033348),(251,314474551308705532734266056724),(252,208915733127228),(253,117107988676740),(254,1139535514053419196),(255,195726291075125),(258,77380587498748243787415740),(259,9445602261634724921489),(261,633902378359356469407051415696),(269,1148517422460141727),(270,10330559516384881221654),(271,130856045297830),(274,15385737618081358192660),(275,990910679573217484),(276,9445746397711977652305),(278,202318529019952),(279,1153060608667197633),(280,84122639433780),(281,1333149062249586724),(284,950360688592978068),(288,418872699906048006),(289,1396149973036613654),(290,1148536664584323168),(293,29319661241965289094381599),(294,9445746381770670399669),(295,8191322751510859112615),(296,169328347856916),(300,16980295765),(301,11437661439067005837365),(305,120959232549017),(310,11437512783995016241174),(311,15237402464784606470169),(312,4612208486566060204064),(314,77378373754336014710972581),(315,1396163717401862163),(324,106115557138606),(325,1153027619828261009),(326,77379554463065167384281233),(328,15089729420908701343788),(330,1148524020670898357),(332,229255422582804),(334,9445872497405053116589),(337,2140070034721686568964),(342,11437553318590417379350),(347,1441220604597878837),(348,1387137825643855877),(350,11437553313092724842521),(351,140754468741339),(355,38083524784862568542208030),(356,6715326495144419672197),(357,106115691282591),(358,140200686117036),(362,65289927228437564365152392),(363,1711436586065240109),(365,195721458909220),(366,1711436585126035516),(367,140200551743647),(368,208915598884956),(369,572025876515356727),(370,4685864854622742921247),(371,9445602263832203878449),(372,1391626030229389320),(377,14027366532),(379,1842020078028251145),(380,139103322153108),(381,65288783381669163500290064),(382,972895730300821651),(384,436900842579345425),(385,2029371555880919777284),(386,140204712763580),(388,940899719710127775767996104741),(391,959382181498790020),(392,162730137034769),(396,3062465790150860636180),(405,999917878961684612),(406,224306412503116),(408,1720444883154100286),(409,12987079838375883300889),(411,972895731106103431),(412,3468379744108645072903),(413,140204712902846),(415,881450486720193897527224156196),(416,633901772789642017670159401105),(418,1144037465621373086),(420,9445746397715736731808),(421,314474552415622775944287592494),(423,15906414724),(424,517280375533267470266346813816649917022214),(426,1062190940680720776838831611925),(427,202316515500080),(430,972894631259168916),(431,202317387923521),(432,972895731106177159),(433,1148555906977726630),(435,1148541614803320991),(439,1585320400853245984),(440,828761849185288340),(441,968380035039117471),(442,4686035996358868394015),(443,3579073718797545291780),(445,959367887847833774),(449,139103322153144),(450,99512312578073),(451,37783285731457754636484630),(455,77379554481081215765184657),(456,1148538315999994054),(459,14905532197249095278647),(461,1459212464192790532),(463,102762974694711935744901140),(464,287231408959917638049996210196),(469,65289927304998759641038995),(471,4686035980413802307632),(474,9445881505704557863102),(475,6789217068524472270909),(477,38388006877664402636988462),(478,11363577188362450542617),(480,229256563695693),(481,122060220833990),(482,67103352950426848959185046),(485,4686035995259021221919),(486,14020088513050675216461),(494,1819489987813892140),(496,35666890761360860283920409),(497,6937351633570500991596581343084548),(498,11437553318590417354790),(507,123708011634841),(508,37782916774054983438204948),(509,123709890928846),(510,3578961104068319281160),(512,77379554490087315038904480),(518,1139534415615705294),(521,563017031013113916),(525,7969952822022145908869),(528,1783495277937418316),(529,12986944727088862855199),(533,111232096894959892933648392),(534,1824004580007124998),(536,140204712665277),(537,118211795779732),(538,9371954918369751449732),(539,38084705520614419095715870),(540,9445746396066469306528),(545,1711436585126027349),(548,986407080079646870),(549,4612172457769041362976),(559,140751918268569),(560,202317388062737),(561,972894631594598548),(562,65289853518024663893450900),(566,12987070831176628936736),(568,15237582629113283747895),(569,29319845718411576177057817),(575,65289853418943272866701460),(576,1771049578256566239240),(579,314474552489432276285918461972),(580,14832804046),(581,1013428677844287695),(584,309503447969474754899869843460),(590,427891447724302342),(591,65289927214926767093866646),(593,38388006882169101574660118),(594,292180146544188141653834645529),(599,208915733127260),(602,6288024879719256470878735766274052),(603,9999646744),(604,38388006981253792612917268),(605,77380661366789332052598982),(606,14020660519682112651324),(607,14093884496544365289527),(609,27203708975708465048772612),(611,122060556394709),(612,1878069771338547260),(613,1261087062178840596),(614,1396180210076278806),(615,1720444884026638398),(618,7084378487253365866644),(621,120411020501188),(623,77379554463065167384551569),(625,1711436585125765173),(630,1842018978516606982),(632,140204713017532),(650,14020088509751603200059),(676,4686036009554215944240),(695,14906410399176231149600),(696,3481897),(698,218254266122244),(701,222652312633348),(702,224851335888900),(704,15385107004170954899476),(707,3547445),(708,15237542059880044871702),(710,3350793),(712,65288783476248604302254213),(714,19647332212727234408218646),(717,3449113),(719,3514649),(720,3547417),(723,11437373172956055117849),(729,12953526296),(730,2433305),(732,3547433),(734,217707194990636),(735,220458121805900),(737,224854020571180),(742,1715930835213123604),(745,3449143),(747,3547447),(755,3547457),(756,828762948898177174),(757,563003284097826848),(758,3252549),(765,217709342736460),(767,3320765255823988736044),(768,195720318058549),(775,3514709),(779,38388006850641155605127190),(791,3514721),(792,828761849185075337),(795,3416421),(796,3449189),(797,3481957),(799,8389099573),(801,13540018245290564829188),(804,163284725137456),(805,3481969),(806,7969822190145161576581),(809,88521356869648),(811,208915598884924),(817,140202833862860),(822,38388006990268139162959920),(833,101708449873944),(862,141295700901952),(870,1878069770600488996),(875,1657384043010334737),(876,436900842579329041),(878,14093884498194169839678),(879,14093884498192558907423),(880,12618104422856248696854),(881,140202229637304),(884,3383639),(885,3383607),(886,139102718009528),(887,292179541232660548004851425302),(888,14093884498192760234015),(889,3416445),(890,292183169190877664491052728342),(891,309521886338974382107604516944),(892,10330568524683647590420),(893,1153061708313116883),(896,9445872497405791477908),(899,9408812373322977501337),(900,3383679),(902,87421443301508),(905,140204713017564),(907,14563876948),(908,14563311640),(909,14563409944),(914,950360688727081095),(915,38387748641265069089865760),(917,65289927187903518518485139),(918,65289927250955564112724121),(920,77379554463065167451390111),(921,436900845264027665),(923,3449173),(925,15790975944126792171580),(927,14093884496543291547703),(928,122060220833942),(933,14093884496544902135855),(934,77380661164109754017243289),(937,1153060609606779084),(940,1139529467410686105),(941,105015844151461),(942,3416373),(945,25692699239112873404039188),(947,14563876950),(951,117110941868213),(952,292766964684947476),(954,11806353092076257017881),(955,486442092244508689),(957,139104999973045),(960,2576175541550174941234547688718396),(961,11806488200064608370720),(963,270246217769156616),(968,1153061709319880926),(969,3137847),(971,65288783381669163702583431),(972,11363716799950899028004),(973,3449129),(974,114861087508183985141809188),(975,100617461989524),(977,11437553318590417379366),(978,16980091054),(979,314473646569853338256736239648),(983,162731278073894),(985,103367843486942513972305945),(987,7969822190145161560199),(988,140204578291884),(989,309521886338974364513270726688),(992,7859141737249454104708),(995,846777897297813668),(996,15200680126069894455316),(997,4612172457770383466516),(999,12685058222),(1000,828761849185075332),(1001,4685972933315070672900),(1004,1391629878721413128),(1005,162732083421222),(1006,103366375415941),(1007,11363577184513824161817),(1008,38386973823950984403214361),(1009,9664471121),(1010,103366375415972),(1011,104465887043734),(1013,10367592637564782788628),(1014,287229897544375165541547163668),(1015,14093884498192559169598),(1017,19647332181193240051105812),(1019,12618144956902162473030),(1020,104465887043719),(1021,12618104419006816870422),(1023,9663881225),(1028,4686022498755199877167),(1029,972895731307806868),(1030,1139528917520490680),(1031,855784546461016217),(1033,100066161860671),(1034,77378373754333815486283921),(1035,77380661164111953577377937),(1038,9445746394416664912032),(1039,140752589594808),(1040,1144019871287582878),(1041,9408857399971791863974),(1044,9445602263833949700241),(1046,9445881521098324426911),(1047,103366643876021),(1048,846777897163325477),(1049,65288783476258500376731781),(1053,123709555220664),(1054,1139511872942538905),(1055,9445602263833815277713),(1056,855785096552530095),(1059,633883637832414120660243316884),(1061,38388006981259840262373424),(1063,828762948696719495),(1064,9371810781190369296534),(1065,58337681405932864185557137),(1066,828761847171096613),(1067,116557896908849),(1068,1179697),(1069,1148519072331612335),(1071,828762948696924319),(1072,999917878961823894),(1078,1153061709118423239),(1079,93701196901639459355156502),(1080,14020088509751603241019),(1081,123709488111797),(1082,486442088486084625),(1086,1878069771338743844),(1088,12617964804669589348377),(1090,8389140533),(1093,990910679573217413),(1094,140751918506168),(1098,106115355779217),(1099,1787959290313760772),(1100,10330613566177009647636),(1101,14093884494344469831742),(1102,224306882363473),(1103,1130522268155822230),(1104,103670074941846170930438166),(1106,175926223011872),(1112,972895731106570390),(1114,11437512784544503373843),(1116,968380035039142047),(1118,9445881522746920779935),(1121,2576153251072795879983591515750420),(1124,1148557007630377119),(1128,990910679573217461),(1130,8117540287063797440645),(1131,869298094323679380),(1133,9445602263833278414911),(1135,7969961827575153287318),(1137,139102651064468),(1138,114861087508183985142071364),(1144,972894631594459268),(1145,162730942341125),(1147,1148536666665402575),(1148,222105711362097),(1150,118761551470739),(1151,292173496603584993957834391574),(1153,972883632652992660),(1154,37782363340203724858834988),(1156,120960709206164),(1157,14093884498192558989367),(1160,77380587521266241387331744),(1163,140751985352857),(1165,175926223028284),(1167,1153060607593504972),(1169,38387453493361538668937248),(1170,12986944727638752878617),(1171,999919528296767638),(1173,140204712853688),(1174,76776087713465529613615257),(1180,77681749056007523851034782),(1184,711647912471830561),(1187,12618577314011262107670),(1189,140751918243993),(1190,14093884498193632993367),(1193,139103321907353),(1195,9445746396616225054880),(1196,139102718009497),(1197,10201726985),(1202,140751985369269),(1203,693271812246240726328182636550),(1209,1715907196317302832),(1210,123709689569425),(1211,103367511445549188207009823),(1214,38386973832966430800666646),(1215,1153061709118554175),(1217,990910679573102773),(1218,7969952812678377578646),(1220,38388006882169101775986713),(1222,2398355985748044693552),(1224,66797837569716716472762416),(1226,15054128499941815599136),(1229,314470319810050930504722735108),(1230,1441220604597878829),(1231,1819489987679658030),(1242,1783494178157273166),(1243,16980353120),(1246,103370499912668569754288150),(1250,309514329408786528776199782420),(1252,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561413,get4 s1561413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22413785c504a1 0x12741dc426f841e 0xaee06185031102 0x99414b856b0615) (w 0x155c259821a8617 0x1b1c0df84450ac2 0x1ad415a881307ba 0x404216814d0616)) (q (w 0x86e154823f01fe 0x20b423c852112e9 0x204c36384450ac2 0x5f418586b5056a) (w 0x9bc351821b12b6 0x1b0c15d861d0b42 0xf9c1f883f507da 0x743628381047e))) (q (q (w 0x86e15480c301e6 0x1fb430782ef0e75 0x6fc1ee842d073a 0x20b443784b30f72) (w 0x1b1c22285610aae 0xe0411f82b51026 0x30c00e86c509ea 0x9d411a42ef8552)) (q (w 0x12cc27483630512 0x8d62ab8555091e 0xc2a13ac46f0615 0x1b1c172869502e6) (w 0x15ac2868275046a 0xaa417786b504ca 0x91c046821b0326 0x1a8c28180c30492)))) (q (q (q (w 0xd54334419384de 0x1b1c24384af084e 0x7436282650dc6 0x20413882a2846b) (w 0xaac0ae89c5010e 0x1b0c1ed82350d6a 0xe5413786a30326 0x1b1427a83810766)) (q (w 0x92410d80f3003a 0x140c0618247011a 0x17ec0a880b8811b 0xe5c17a4193886e) (w 0x1be421688f90ade 0x86e2d085e7018a 0x21e026808701fd 0x5340c0895b0201))) (q (q (w 0x1b1a0c0c0f30616 0x235c371807d090e 0xf6c1f8829704ca 0x1b141d983950d86) (w 0x83406180f3003a 0x175c046820f0d46 0x30c15481810d6a 0x23410786a30b42)) (q (w 0x12d2046c6b50bae 0x234043830b04ee 0x30c28185d70b42 0x1ad40b9826f0d46) (w 0xb8411484c4811b 0x19ac1dc841d0932 0x2164046861d0ca2 0x140c1c0817300c2))))) (q (q (q (q (w 0x1a8c132856b0186 0x1b1428886b504de 0x30434a4061803a 0x1004398406180c2) (w 0xeec257408d8882 0x8a648b86a28303 0x69211ac8470615 0x2a0d2c5d70bce)) (q (w 0x4f44cf42718126 0x43c2c8870c84eb 0xb9627e87ec84ef 0xbbe20d84ef1065) (w 0xbbc18784ef0f81 0x15ac11a42ef822a 0x8d60bf829704ca 0x40e07e82f70205))) (q (q (w 0x107c196889d08d9 0x145217bc995084a 0xc3e13e82af12e6 0x259c08185ef0021) (w 0x2272008c0c503ae 0x2622062c49903e2 0x85447f4103884e 0x3c17b41d784fa)) (q (w 0x16542f281990c5e 0x140c06181f30eea 0x30c084419982ba 0xbc252808e8213) (w 0x30c08080fd005a 0x600080030a06 0x90c12380370ff5 0x42cb86eb0dd2)))) (q (q (q (w 0xbd40f981b70b26 0x140c0eb8109133a 0xc6c1d840018186 0x12ac48283cc8007) (w 0x150c36e827d0696 0x19cc4ce82f10e96 0x144427a85e10cca 0x59c40e402d89fe)) (q (w 0xde283886c805f 0x1161c5804511e1 0x1e62047c2cf1081 0x472084c587034a) (w 0x47644a82090596 0xa04ac0950015 0x85c1814003880e 0x7c613887d0834b))) (q (q (w 0x7ce27b85110f01 0xb92104c5cd0a51 0x89412883e709c2 0x22410e85990eba) (w 0x16642708580842b 0x876044821d138a 0x109c37a84d90f4d 0x9f60bf834884e3)) (q (w 0xb3e15e87930dbd 0xf9c29381ff0761 0xb96223892683ff 0x17fa181c4230bf5) (w 0x159415f432189c6 0x1ac2b286d0865b 0x1b1c1c08616867b 0xc421a4c6bf0d82)))))) (q (q (q (q (q (w 0x7fa101c2030c92 0x18dc43e829900fa 0xc8c25d41ff830e 0xde423e434b8962) (w 0x98412f868686ab 0x1a8c0bc883286b7 0x1a8c10c87d10d12 0x33c427800a86c7)) (q (w 0x864049c0a30126 0xd8c049868886f3 0x221435186830432 0xfdc35a40938d5a) (w 0x1a1a1b1c6ad0126 0xd6c04983631076 0x932049c6ad0126 0x1c6c049424d8ad6))) (q (q (w 0x5fc103409388b6 0x1ad433e825f0ad6 0x61c14c85b10622 0x126444280890d5a) (w 0x221435a435b8126 0x15ac40f86be86c7 0xd6c356836304be 0x8cc0be81e686b7)) (q (w 0x1ad448d85e10f36 0x9e43e788410552 0x8dc31881830396 0x97412682190f3e) (w 0x1f3c0f384ca86c7 0x49e03e8127025a 0x1d6c119817d00d1 0x1f1c41781830396)))) (q (q (q (w 0x17843cd859b024e 0x49e15480f31236 0x1fcc0a68069029d 0x1f1c41781cb0eb6) (w 0x934100812704f2 0x1fe4154807d04ba 0x2c401c86b50152 0x2a442780e5007e)) (q (w 0x97410c824d06c6 0x3cc356835b0d46 0x5f41c740398126 0xf4419685b10466) (w 0x26dc35a86c1044a 0xfe0c3856508b6 0xfc034c0890d7d 0x254c03586a3038e))) (q (q (w 0x1b1435689530d12 0x9740e6403f8072 0x1b142b286ad007e 0x39c360403f8072) (w 0xe4362803f0036 0x217c3e780968073 0x62201fc21904ba 0x66c445809381d6)) (q (w 0xeac0494097882e 0x221436240e581d6 0x1ae03586c081cf 0x1ad4093c6a301ce) (w 0x1ab412e825f04c2 0x1f6c07c81b2825b 0x177c2d888a505ea 0x1a2207cc201030e))))) (q (q (q (q (w 0xaa0a7c6ad04c2 0x12c2bd85750842 0x1afc36380f707fa 0x5743b881870402) (w 0x13c40c4c2130057 0x9e412884970936 0x3e43b8875d0532 0x574356825d0d46)) (q (w 0x97c35a41c7829e 0x1a40e341cb8d5a 0x72c356825d0d46 0x125c2784069829e) (w 0x3e43b8829904f2 0xe2c1e78096829f 0x4b43568069012f 0x4b607386b480d3))) (q (q (w 0x97c12e86a300d2 0x13641fc40698d5a 0x127c40741c78412 0x38a0e5c0dd07a6) (w 0x2a071c2fd0926 0x1ad2049c0930e4a 0x18b42dc864b0856 0x1f8c02484690c66)) (q (w 0x4a40ba809d004e 0x63c253853b07ce 0x21442b6834504e6 0xbfc2a782eb1042) (w 0x13bc20e845f04a6 0xf1c44f83c9091a 0x534011819d0926 0x8e07180930c9a)))) (q (q (q (w 0x9e435a80310d8d 0x20841ef84a70a76 0x153c2b6834508ae 0x13a4191845f05fe) (w 0x1cb412b83c50d46 0x193401185e904aa 0xe435680e30126 0x24e2011c0690272)) (q (w 0x124c445825707be 0x1d041e388b101ca 0x1a22013c38b111a 0xf4c34440238046) (w 0x37434440238046 0xf12011c6ad0046 0xc606e83d310c2 0x1a5401881430395))) (q (q (w 0x37407180930c9a 0x1ab4034802307a6 0xc607481ea8047 0x24e049839301c9) (w 0x19f2011c0230d11 0x1afc04486d90516 0x124c127841d0a0a 0xdcc16886a304ae)) (q (w 0x94206ec3cf1172 0xf3c35f40e38fb2 0xb4c0e2825281cb 0x108c1bb41298ac6) (w 0x167c31780b30666 0x38c36385cb0096 0x61c044800d0fbe 0x8840d086a30016))))))) (q (q (q (q (q (q (w 0x94c12b87e7041a 0xdbc18140b382a6 0x167c31783310172 0x1b1c2e285cb0e12) (w 0x86435181870fbe 0x1b1205cc153041a 0x19f41f888290ace 0x22436c88c30536)) (q (w 0x722071c4f90376 0x10bc07186a30152 0x213c36380a982a6 0x32405982a90172) (w 0x1a401180e50252 0x8c06e86950d5a 0x2a206ec6ad00d2 0x2cc15480b9109e))) (q (q (w 0x1b1c34a81290192 0x9c35f80310252 0xe435680dd0062 0x1afa018c0690046) (w 0x1a5a054c139004e 0x22c40e84027804e 0x24c35f838b1116 0x4b41c286a28127)) (q (w 0x9c22480930766 0x6243ef40278152 0x24e14c875d0936 0x61c04480f91256) (w 0xe140ae86a3025a 0x1ab401383950d6a 0x1a401183b30072 0x53c04940278062)))) (q (q (q (w 0x4b40c3808901f2 0x1ad41c2815d0d46 0xc401183b30127 0xf3c35f8027079e) (w 0x25c0734027804e 0x1bc35186b50d7e 0x24a018c6ad0046 0x8c1d98031072a)) (q (w 0x1f7404782888063 0x54c34a40938432 0x1afc054c215012f 0x3a4058880d0ace) (w 0x7c1b483c28167 0x12242198323025e 0xe2c44580ab02f6 0x87435f867d079e))) (q (q (w 0x21d427b80b10072 0x2cc36281870932 0xc404986a30046 0x1ab4034802701d6) (w 0x1ab401380e9012e 0x1e4064401f8046 0x4cc02c805b0016 0xb6a011c17b026e)) (q (w 0x1bdc332839b0c72 0xa401183e705c2 0x1f4042807f0aea 0x8e2f6849909f6) (w 0x31419982c50fdd 0xa642e686290ce2 0x6dc2ec85c3030e 0x109c24c85111012))))) (q (q (q (q (w 0x18fc143827f09fe 0x22401186be804f 0x144440485bd004e 0x158c363842709fe) (w 0x9fc33e817b040e 0x18fc43a8279050e 0x1b0401a86c50932 0x3cc09381870d6a)) (q (w 0x88c00f80690d5a 0x1f8c42c89908047 0x33c08a8055014a 0x126427d898502ee) (w 0x70436281df0d8e 0x1a2435f87170142 0x25343e986e0804f 0xa621384ff0fee))) (q (q (w 0xa436385630379 0x19c4041808b02ee 0xfc436683f90c2a 0xe0400e86c50932) (w 0x61c3608689004e 0x7400d86be804f 0x9c35a80e70063 0xabc4c640278d82)) (q (w 0x9a02ac21104f6 0x1ab4034801f0046 0x7c4049892c8047 0x1f42013c21901b2) (w 0x3ba02cc219015a 0x1c05784d5007e 0x9c3b780590012 0x1a52013c6c10036)))) (q (q (q (w 0x2c406a86b50692 0x7c436280a309aa 0x1b0410c80d90062 0x2f42b64031804e) (w 0x1b0401883db12ca 0x12641fc4031804e 0xe0400e86c507e2 0x13d425c403f8d7e)) (q (w 0x1f940c1803e80b3 0x23c3e8828900fa 0x9c36080310126 0xfe2013c6a30432) (w 0x1f9411b818300fa 0xe0424c87cf0432 0x1b1410c885b07e2 0x216c1bd86be8063))) (q (q (w 0xc60f280310432 0xe14345837906e1 0x864013885b0062 0x1a400f80230d46) (w 0x1e7200fc0390d5a 0x126427986370de6 0x7c01c86c28047 0x9e03586c4803f)) (q (w 0x8b2018c4891115 0x18ec16d40398402 0xfe0c382510b92 0x13cc31b86f311c9) (w 0xf3c1d4405b8932 0x4fc09a40698716 0x17620a805d026e 0xbdc2e182b10331)))))) (q (q (q (q (q (w 0xaac0eb407982ba 0xe6400a8028811f 0x1ba43848737008e 0x2a00ac65f0cca) (w 0xd84471819b0156 0x24e22880e08053 0x5204bc2d70641 0x1641c083f109ea)) (q (w 0xad40fb4015884e 0x175c37483e280b3 0x1b0a052c66b0cbe 0x2ce38d85b31076) (w 0xbe41c1813104d5 0x7c11f85650812 0x143c20940b987aa 0x3162ab85550952))) (q (q (w 0xad42a484ad0301 0x90a064c2010a02 0x14a067c247034a 0x135c28b84ad0956) (w 0x1c2439f84cf020e 0x14e2ef86370bba 0x7c36382b50d69 0x7400d869681ab)) (q (w 0x111434c88850d8a 0xa0c06240d9887e 0x1a8c06c833b0d8a 0x158435a82b3122e) (w 0x1b0c154801f07b2 0x31634480b301aa 0x13bc19580a30065 0x2444208891e8067)))) (q (q (q (w 0x8044c68279028e 0x1594114820f02f2 0xcaa051c01f07b2 0x88c03d40d581b6) (w 0x43a03dc6890d86 0x19ac0a685d704b6 0x144424c86570f76 0xa0c0fb807d09ee)) (q (w 0x12ac0cb835081b3 0x1d7448584bf0f46 0x36435140db8dd6 0x1b1400f83d900f6) (w 0x1a2406286c30146 0x19d403880da80f7 0x1cc2ee85df0cd6 0x140410082b70212))) (q (q (w 0x7dc27b820f0a22 0x1ec13386a30506 0x1b0c05186c5003e 0x1a8a038c689018a) (w 0x158448b8073910a 0x28c36280710d8e 0x1a2436183d9018a 0x592038c0b30d6a)) (q (w 0xa1c248407b841e 0x29c0e940a38456 0x34419540a78716 0x1f448140b381aa) (w 0x91c058858704a2 0x31610785010bae 0x18fc13c8177060d 0x5dc14b830681a3))))) (q (q (q (q (w 0x34613480d10d46 0x19d42c3820f04a1 0x87a06ac5010dba 0x2c19383610076) (w 0x107406a86a30e56 0x193408780b300fa 0xee0b580d705aa 0xf4c15481e90d2a)) (q (w 0x35600f853f04d2 0xfac1f986f3012d 0x212c11886470956 0x13cc28884c50cda) (w 0x34c04a40978932 0x25604b87e30d7e 0x19c00581210291 0x212c3f180d3112a))) (q (q (w 0x13cc24c809507e2 0x5ac087864d03da 0x193416080b3083a 0x5ac06b82d50076) (w 0x35406881e10d2a 0x140429f826907a6 0x237a01dc071003e 0xec191869501ae)) (q (w 0x314351403b87a6 0xb0c1e983e704c6 0x1c401d86f10cea 0xec2178375003e) (w 0x1b1a01dc071003e 0xf4c01d80678dc6 0xee0a586c504d2 0x1ad438c89590d89)))) (q (q (q (w 0x256400e8766812b 0x25635a80950d8a 0x25e40b82951029 0x561f88015095d) (w 0x5ac16c883f0415 0x55440b867c818b 0x10a406386f5029a 0x143c13c80c50d2a)) (q (w 0x31628182e105ba 0x1f8a063c50312ed 0x1d340f684c50516 0x1ba432580c70d2a) (w 0x158c062865f0cce 0xe0424c80150d8e 0x7c38b876707e2 0x25435a826900e2))) (q (q (w 0x7c00a8066818b 0x118417d406780e2 0x18fc0ff86470142 0x1a8c11882ee818f) (w 0x1c409c816b018e 0x1b0403386bf0932 0x3c2063c2690076 0x261405080df0f2e)) (q (w 0x1a541e583e702ee 0x1afc37186c7018e 0x7c11f86c100ce 0x25406282690076) (w 0x11fc46b403b8d6a 0xf0a033c297015a 0x1a2204ac323089e 0xe340ec403b8076)))))))) (q (q (q (q (q (q (q (w 0x132418480228143 0xa42011c6f30932 0x17ac17a82f7050a 0x57c2f540c58402) (w 0x5c2c8867f04f2 0x334277800b0836 0x45408787b70c62 0x1c444286a302c2)) (q (w 0x9da00bc6890076 0x1ddc33e40c782d2 0x221435180c70932 0xec038801707e2) (w 0x215416e40178d12 0xfc424c86f30d9a 0x14144bf82f0818f 0x3360b1823d04f2))) (q (q (w 0x6bc009864303b5 0x60c1fc81ad0366 0x13041b684a9019a 0x177c2d8864706be) (w 0xe0400a86c7018e 0x1b04281807107e2 0x1a8c24c8201003e 0x1a2438b803b110a)) (q (w 0x18bc43880c48027 0x191c32785e70de6 0x4c0af86d70ca2 0x1b0427980710932) (w 0x4e00b801f0076 0x5e442809f0d45 0x4e344803b0026 0x1a24009826700e5)))) (q (q (q (w 0x1c6423f40138076 0x92c13c86bf076e 0x99c00b82010bd6 0x1c401d86890d82) (w 0x22143518695003e 0x1a5200bc03b0026 0x1c401d801302ae 0x1edc0054013802e)) (q (w 0x99c395809f0b22 0x2504039801787a6 0xec0a680130d02 0x12640f940c580e2) (w 0x10743638501056a 0xa0c00f80b30126 0x33600983d30076 0x15b2039c0730075))) (q (q (w 0x99c4a5864d0126 0x1cc34483d301ae 0xec176807108b6 0x3140a680130a4a) (w 0x1c1c22880328127 0x116c133894b0ada 0x149401d82ed00e2 0xce00980d707a6)) (q (w 0x35c1e981610c99 0x1c1c27380370026 0x35c1e984510792 0x12643dd40c58026) (w 0x31436382b50a22 0x1a8c14184f7019a 0x1a5401d801f0066 0x15b2019c6890126))))) (q (q (q (q (w 0xbb4009894b014e 0x1c422d85250076 0x177c25b80c68127 0xacc133820105ea) (w 0x1c401d8157003e 0xf4c04986bf0446 0x4c03980330d12 0xe4422380368027)) (q (w 0x1ce00986c48067 0x125c19a84190e25 0x156c24180330696 0x1b1c268892b0a36) (w 0x133410782ad048e 0x14a049c01f0076 0x156c029c6c7085e 0x2c426680930452))) (q (q (w 0xec159807300e2 0x18dc2ee86eb003e 0xcdc02b40938bbe 0x8dc0ba801909de) (w 0xa9441e810f0222 0x67c411401984ce 0x1e94153829300af 0xcdc19a84eb060a)) (q (w 0x1ea053c2e5064e 0x55c17a85df0eba 0xd2c19a407b8566 0x156c1728305018b) (w 0x13ec03d8053018f 0xbd404980190d46 0xec03882b302ae 0x80434a8073003e)))) (q (q (q (w 0x156c0e740538076 0x1c420e842f0d8e 0x1a8c0cb87ae80f7 0x5d42c6801700a2) (w 0x11ac39987e3113a 0x179431785e10f36 0x312028c20105ea 0x1b1c20284190ab6)) (q (w 0x1ee038842f00f6 0x61c0ba80170d45 0x14423581b30fc6 0xc5c03d846707d2) (w 0x17943cd862f0d7e 0xacc0ab82f50bc2 0x804039801f00e2 0x5e02986950076))) (q (q (w 0xa8c1f280c70d8d 0x1bac12880830116 0x9ec2d885af0eba 0x1e1c0d982790502) (w 0x83c35f8201030e 0x6408686a30092 0xec00b80d702c2 0x1cc3ac8073003e)) (q (w 0xcc419f873e802f 0x1724384863b1136 0x4f4128841d0b8a 0x83c27d818700aa) (w 0x27c04e86a30166 0x1f400f8501056a 0xec1008071002e 0x274053800a8033)))))) (q (q (q (q (q (w 0xd2c49581050122 0x1cc00c86c70ab6 0x2f40394017802e 0x1b0200cc0170d82) (w 0x1cc00b80190036 0x1b1405e8767002f 0x1a24009801707ae 0xd2c01983348027)) (q (w 0x1ba415d4017860a 0x112c1c485dd07e6 0xa14250857d114a 0xe1c047807905ee) (w 0x134061850302ba 0x1444c40198096 0x16842dc86e90c96 0x18cc313862d0bae))) (q (q (w 0x30c281804f0032 0x663198078800b 0xee2eb899b019d 0x1e6c32585f50351) (w 0x17842f1800f0dd2 0x54417a80010bba 0xacc10080c30a06 0x140c15a82708003)) (q (w 0x16c3148924801f 0x1aea024c6bd0d26 0x1ecc4be86150046 0x1c0436383850186) (w 0xd943618507006e 0x8e4194827904ca 0x139c277838b0476 0x2c46a80af0042)))) (q (q (q (w 0x26c009801f063e 0x12540f181a28047 0x1aea01bc4b10aa6 0x185445086f303f2) (w 0x140c06184270772 0xb8c362404f870a 0xdc363804f0d72 0x99428383350e02)) (q (w 0x8ec11c831b04f2 0xdfc275838d0762 0x2bc01084e709de 0x4c00f823f11aa) (w 0x8e04d800b0046 0x109c1dc88a10d69 0x1b0c28083850186 0x1434132801306fe))) (q (q (w 0x23c201bc01f0d8e 0x1c01b804f815a 0x1c02740518046 0xa3c02b40538046) (w 0x155202ac7cf0542 0x6ec091805d0282 0x15409a823b0226 0x2b41d8831d069a)) (q (w 0xe3402ac0070136 0x14402984e709de 0x15341a240518046 0xd840348495063a) (w 0x1c1c583c30086 0x23c427787d08087 0x141c02bc0ad00a7 0x146011800700a2))))) (q (q (q (q (w 0x1c02884eb009d 0x1ffc080404f8046 0x6440e1814d00da 0x146061823b026e) (w 0x1bec15082df08a9 0x141c01b80510aa6 0x220430e85a1091e 0xd3436187d1070a)) (q (w 0x4c00f83a50686 0xf4020831f000e 0xdfc27784e7064e 0x13c192838d066a) (w 0x8e46889830046 0x141c23a802f08b1 0x28418e832f0686 0x8c056811b0762))) (q (q (w 0x7a017c6a3000e 0x9e436386c505c6 0x84277823b0d6a 0xbc00588d5015e) (w 0x3cc13280b90136 0xbe35180230026 0x8c19781d5044d 0xe340018334806f)) (q (w 0x260a001c8d5015e 0x10fc360403d85e6 0xf601e84748083 0x10601185610082) (w 0xdfc27589bd00a9 0x2b4478835d09ce 0x30c28186450dd2 0xaa40c583be809f)))) (q (q (q (w 0x13ac02a8553063e 0x23c41ae84e706fe 0xdac23e814d015a 0x126401c835f0952) (w 0x198c02780c30a06 0x13e100841d0876 0xf601185610079 0x1b140208561009d)) (q (w 0x26c005801f0026 0x3cc05c803d0046 0x99435a80230026 0x8c01780370006) (w 0x8411c40038d46 0xc02b88d5015e 0xe9c23240038d46 0x99403340218746))) (q (q (w 0xbe1c286d08047 0x12401bc1b50d29 0x1f3c017810b0d86 0x9401088f702c6) (w 0x4c00f83130746 0xf9c19a850700a6 0x1054011856d0a7e 0x102c20b80ad0806)) (q (w 0x1b0c1f086948043 0xdfc281837b0216 0xeb401784e709de 0x141c2b680211016) (w 0x105419a801f0026 0x8c20b80ad0806 0x1a52010c3e70816 0x42c012c2a908e6))))))) (q (q (q (q (q (q (w 0x1ad201ec4b10aa6 0x4940958065006e 0x139c27484630476 0xd2c01783e7007a) (w 0x105405683350042 0x7c20580230806 0x118c11d40378026 0x154437d803d89d2)) (q (w 0xf6273803c8083 0x114c01e80250aa5 0xf9c01b87cf0082 0x841a5802f0962) (w 0x100c20a80ad066a 0x1b0c00f80130816 0x57400740218816 0xbc36186b50186))) (q (q (w 0xb22007c013003e 0x22c41e188f1089e 0x1b1c007838b0646 0x105447e83350042) (w 0x102c01180ad0806 0x7c11f800307ce 0xe351801301e6 0x3e009806f0d85)) (q (w 0xecc35183850d85 0x86c00c40218026 0x1b142f5808f050a 0x1ad435f815d003a) (w 0xbc36180c30a06 0x1a8c009801f0042 0x16d447940198006 0xd5c0c94021810e)))) (q (q (q (w 0x194406484430dc2 0x1bcc1e086e90b3e 0x16c42d785b70b72 0x8e10080c30a06) (w 0x69415180a510e1 0x1ba422182ba804b 0x16642cb86f30782 0x65c012808101fe)) (q (w 0xe0427c81850362 0x25d2012c0c30042 0x15841b3817107fe 0xa142e980ce806f) (w 0x1b1c15a83af005a 0x8c01287ff006e 0x126400086950042 0x80400e86c50702))) (q (q (w 0x140c06186b50d7e 0x116c00f80130006 0xec335402d8032 0x3241878549050a) (w 0x13e428082b5075e 0x25d423d40378402 0xbd201dc17d0872 0x19441b385e71026)) (q (w 0xdac1be835f081e 0x272423a403d8402 0xec33e8159007a 0x8fc2b0834b087e) (w 0x23ca01dc013003e 0x32401b866b0b72 0x7c24c803b0d8e 0xde10086bf0026))))) (q (q (q (q (w 0x10742ee80bb03b9 0x59c23a87830d2a 0xcd44888347029a 0x1dec29e84e70916) (w 0x4c00f8411054a 0x804363832d0aca 0x10fc20681ce8077 0x1594196803b0356)) (q (w 0xde36080370d8a 0xcd201dc17d06a9 0x5f401d8439051a 0xb401b86b4807b) (w 0x6600c86a30006 0x10842fd84ab1245 0x14342b5800e805b 0x214c33e400f84ca))) (q (q (w 0xaa400a86970602 0xa5c06084a3105e 0xbc06186c3084e 0x1b1c2b5800f0d8a) (w 0x99437686e30a1a 0x1a8c009801f0032 0xf4436140038006 0x6a200ac003001f)) (q (w 0x23c10d861d0ca2 0x140c27680fb0bea 0x12c10083810186 0x85c08b80748033) (w 0xaec2ba85a30c2a 0xfd41f689b50b7e 0x1622017c3810186 0xfe43e487cb034e)))) (q (q (q (w 0xd64438802e806f 0x1bcc325803906be 0xfb415d86150c32 0x12c00c803707ea) (w 0x40118021004a 0x30c28184990402 0x7c00984f90702 0x1b12000c6c10d6a)) (q (w 0x1afc00a800104b2 0x12c422687908003 0x41ea86c2802b 0x1bac06740018006) (w 0xb340108597037e 0x1f442c84cb0552 0x5fc11a80970616 0x15ac17680610d8e))) (q (q (w 0x1a8c00086c304ca 0x7c00980c30a06 0x1b0c00183d50d7e 0x436188730d82) (w 0xe1400940018d46 0x20c200cc6a30002 0x142408279015a 0x1a8c0ae82010bd6)) (q (w 0x19f2002c3950186 0x9b441781451052 0x1264061850304f2 0x167432585970dd6) (w 0x21ba010c5a10c66 0x8432b84d9128e 0x165c37986eb0dd2 0x8606185030b32)))))) (q (q (q (q (q (w 0x5b433e817b012d 0xf6c00286b50042 0x3cc36385050a16 0x422d80030d46) (w 0x1600f80130766 0x142c35a830103dd 0x400186a30a0a 0x109c08180c10026)) (q (w 0x4c0618001000a 0xf3c3604005803e 0x1600280188043 0x62011c0210d7d) (w 0x6600286c5003a 0x116c079801b07b5 0x6401180010766 0x1436280130006))) (q (q (w 0x4111806a8003 0x2a2001c01301e6 0x1dd2002c6950176 0x22f435a82a90402) (w 0x1d742ef80051192 0x66044820f04a2 0x7a00dc3050669 0xd42ad80230032)) (q (w 0x4c07980010446 0x3cc1118525004e 0x6636380010026 0x3e00c800f0005) (w 0x80413a80f70af5 0x8c009801f0002 0x224010802a8033 0xad437780b50a7e)))) (q (q (q (w 0x140436186b502ba 0x7c00980230002 0x2d405f8018803b 0x57415a813b0dde) (w 0xd4011820f0d6a 0x4c07980010446 0x1b0c007801f0a02 0x226c261401987a2)) (q (w 0x47418682a9096a 0x14041a98063053e 0xb2c1a0402182de 0xa7c19a8419053a) (w 0x22d2012c16f023e 0x18c010811d11b6 0x5bc14f80250043 0xe7c33e8317062a))) (q (q (w 0x1c242b8860f0622 0x17142e485cb0dd6 0x159c1288187000a 0x13f4044820f0032) (w 0x3cc11180350046 0x7c28080010026 0x161e886c3001e 0x1a542b3844f0049)) (q (w 0x1bac18a82bd003a 0x9440c385c5073e 0x13f4044801f041e 0x3cc11180350046) (w 0xf4400780010026 0x4c0ad867d000a 0x1420e83d10d86 0x1402f8632800b))))) (q (q (q (q (w 0x8c044801f041e 0x4c0798223006a 0x17c30840058002 0x22400f820f000a) (w 0x3cc11180350046 0x149401380010026 0x4c07980010446 0x3e18c8762800b)) (q (w 0x10d200cc2e904a1 0x1a4445800b06c2 0x76002838b098e 0x7c11f826b0a19) (w 0x4111801301e6 0x2ac1a74023800a 0xa7c380822f040a 0x9e20b80050ace))) (q (q (w 0x88c01a80690d81 0xae000801301e6 0x7f436083270085 0xd4005802b063a) (w 0x400980f30446 0x105c002819b08b6 0x1b02017c0270046 0x88c01a888b0716)) (q (w 0x1400980f30002 0x83c15a8118806f 0xd841a2403989f6 0xe435b838b098e) (w 0xbc13c802b063a 0xd400f80370016 0x4c07980010446 0x105c002819b08b6)))) (q (q (q (w 0x9c011855b0d8e 0x1a4c1c580288057 0xac0ae81530d6e 0x88c01a86bf004e) (w 0x1400980f30002 0x66c20b801c8053 0x8c2b2855b067a 0x3cc01486bf004e)) (q (w 0x1400082230026 0x15f444e802c803b 0x1c9c18b8315112e 0x9e05f80b50a02) (w 0x171420e84d908e1 0x63415c80e10ec6 0xe82006c20f001a 0x15f444e802d07de))) (q (q (w 0x1a54013800d112e 0x1c9c3f084fd0112 0xad437780bf016a 0x156c363815d0a02) (w 0x400f82ed0046 0xc009801d000a 0xa7c2278020801b 0xc4433e8653004a)) (q (w 0xc5437587090ae2 0x3c2e285c9062e 0x1a542b3818704a2 0xc044820f0d6a) (w 0x743f08501001a 0x1b1c00f80130002 0xcc218801a801b 0x156c28d80150046))))))))) (q (q (q (q (q (w 0x14001800d1256 0x1b042188016801b 0x9142ad851b0046 0x411180350a4a) (w 0x34002801301e6 0xf9c3f584ca801f 0xdfc1e487530162 0xc8c21e84df09ce)) (q (w 0x13f404483350916 0x5cc0464015857e 0x9e40a68910802f 0x1d742cf83bd01fa) (w 0x2ec15e85d10baa 0x5400b80890d2a 0x42b380030d86 0x740028013003e))) (q (q (w 0xe00786c7001a 0x3400180cb0045 0x21402680188007 0x161c0518248800b) (w 0x3627b820f0bae 0xe2c24583fb098d 0x561898068801f 0xc4458809501d9)) (q (w 0x7c11f8009000e 0xe2c1e7801301e6 0x2600186c4800f 0x5e00488850001) (w 0x1dc00583610d29 0xc9c0fd40198716 0x105400a803e8037 0x1b1c47b8447066a)))) (q (q (q (w 0x1f400d8019059e 0x83c02288f1083a 0xe2c009801f0002 0x560038009079e) (w 0x2241f88187038d 0x424c84f70d7e 0x2600980150012 0x19f426f89c90079)) (q (w 0x61c14c85b10622 0x1b0c1e8856b0932 0xc36280130002 0x5600080130112) (w 0x1b1c19a85630695 0x1a434d82bd082a 0xc4c1b084db0dd6 0x94401f800b0b8a))) (q (q (w 0x1c478807d0132 0x83c36583cf0716 0x1b14009801f0002 0x11f2005c0150006) (w 0x102c0fa800705e6 0x80a003c3d10716 0xec23e867f06d6 0x10e400983351392)) (q (w 0x661e8856b02fe 0xf9c363836b1095 0x255c1a5847b10ae 0x126400c843d09be) (w 0x61c0bf856b09ee 0x5fc003800107a2 0x1b1400a800b0ad6 0x2240fb40078006))))) (q (q (q (q (w 0x6e2005c2b50506 0x12f43dd866b01ea 0xad4005849903ee 0x7c28886b50506) (w 0xc36284f70026 0x1afa005c0070002 0x53435a82830276 0x27241da84770552)) (q (w 0x1b1c2b0843f0696 0x7c000820f0016 0x1b1400383d10026 0xa0c02c400b8006) (w 0x1f436382cf0d26 0x242420e8441087e 0xf44005840b001e 0x1b14009801f0002))) (q (q (w 0x1ae2005c0070006 0x24003800b002e 0xfcc00840078d82 0x1754300887d0b3e) (w 0x34124863d0ba2 0x83c00280b70546 0x61c27b80c30a06 0x131417385a68013)) (q (w 0x7fc1b585d10c8e 0x102c1ea856b08fa 0x9fc00486c302fe 0x1afc35a8279050e) (w 0x126413788850c7e 0x1c009801f0002 0x92402382a28013 0x9f42e88615083a)))) (q (q (q (w 0x140c2b583d503fe 0x30c002827f050e 0x400f820f000e 0x109c023400b8026) (w 0x9240ca82a3058e 0x83c2e886150b4e 0xce2006c0c30a06 0x1fc22e824109ba)) (q (w 0xa6443e8601090a 0x1b0c0a9800d0c6e 0x30c10780050016 0x1c13786bf09ee) (w 0x1ad40c3801f0026 0x18fc000827f050e 0x40048499110a 0x30d8a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h50 h56 h64 h78 h115 h116 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s1561413 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 (R u20 Z1200 20) 56),Z2361,Z3670⟩,⟨Z463,Z1511,(R u50 Z2560 50),Z3919⟩,⟨(R (R Z590 u28 28) u44 44),Z1647,(R u57 Z3012 57),(R (R Z590 u28 28) u44 44)⟩,⟨Z823,(R u57 Z2067 57),Z3331,Z823⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),Z2385,Z3746⟩,⟨(R u78 Z498 78),(R u78 Z1543 78),(R u56 Z2768 56),Z4035⟩,⟨Z656,(R (R (R Z1788 u33 33) u36 36) u51 51),(R u121 Z3143 121),Z656⟩,⟨(R u115 Z982 115),(R Z2143 u44 44),Z3439,(R u115 Z982 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1358,Z2415,Z3824⟩,⟨Z521,Z1571,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4104 u36 36) u100 100)⟩,⟨Z754,(R u37 Z1913 37),(R Z3232 u64 64),Z754⟩,⟨(R u21 Z1081 21),Z2203,Z3524,(R u21 Z1081 21)⟩⟩,⟨⟨Z334,(R u124 Z1430 124),Z2450,Z3874⟩,⟨Z551,Z1596,(R u57 Z2928 57),Z551⟩,⟨(R u78 Z804 78),(R u101 Z1985 101),(R u124 Z3296 124),(R u78 Z804 78)⟩,⟨(R u85 Z1159 85),(R u101 Z2310 101),Z3616,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1222,Z2367,Z3708⟩,⟨Z475,Z1527,(R (R u50 Z2567 50) u52 52),(R (R Z3928 u36 36) u100 100)⟩,⟨Z604,Z1654,(R u124 Z3097 124),Z604⟩,⟨(R u50 (R u20 Z899 20) 50),(R u57 Z2080 57),Z3341,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨Z88,(R Z1309 u28 28),Z2389,Z3759⟩,⟨(R u78 Z502 78),Z1553,Z2806,Z4049⟩,⟨(R u78 Z712 78),(R (R Z1813 u97 97) u100 100),(R Z3179 u64 64),(R u78 Z712 78)⟩,⟨(R u20 Z995 20),(R Z2164 u122 122),Z3500,(R u20 Z995 20)⟩⟩,⟨⟨Z141,(R Z1365 u28 28),Z2421,Z3828⟩,⟨Z532,Z1580,(R u57 Z2915 57),Z4114⟩,⟨Z771,(R u101 Z1936 101),(R Z3236 u64 64),Z771⟩,⟨(R u85 Z1107 85),(R Z2221 u123 123),Z3568,(R u85 Z1107 85)⟩⟩,⟨⟨Z400,(R u124 Z1439 124),(R Z2459 u64 64),Z3878⟩,⟨Z557,Z1600,(R u121 Z2941 121),Z557⟩,⟨Z808,(R u101 Z1999 101),Z3306,Z808⟩,⟨(R u85 Z1170 85),Z2330,Z3620,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),(R u78 Z2371 78),Z3715⟩,⟨(R u78 Z486 78),Z1533,(R u116 (R u115 Z2627 115) 116),Z3964⟩,⟨Z615,Z1658,(R u57 Z3106 57),Z615⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u121 Z2102 121),Z3412,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1314 u28 28),Z2394,Z3763⟩,⟨Z512,Z1558,(R u115 Z2849 115),Z4056⟩,⟨(R u78 Z719 78),(R u101 Z1891 101),(R Z3184 u64 64),(R u78 Z719 78)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2169 u122 122),Z3509,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1389 u123 123),Z2427,Z3832⟩,⟨Z542,Z1585,(R u57 Z2920 57),Z4124⟩,⟨Z783,(R u101 Z1941 101),(R Z3258 u123 123),Z783⟩,⟨(R u85 Z1112 85),(R u124 Z2255 124),Z3574,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u21 Z1456 21),Z2474,Z3882⟩,⟨Z564,(R (R Z1628 u28 28) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z564⟩,⟨Z812,Z2026,Z3318,Z812⟩,⟨(R u56 (R u20 Z1189 20) 56),Z2341,Z3645,(R u56 (R u20 Z1189 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R u78 Z2375 78),Z3721⟩,⟨(R u78 Z492 78),Z1539,(R u56 (R u50 Z2764 50) 56),Z3971⟩,⟨(R (R Z643 u5 5) u14 14),(R (R Z1734 u33 33) u36 36),(R u57 Z3118 57),(R (R Z643 u5 5) u14 14)⟩,⟨Z953,(R Z2138 u44 44),Z3433,Z953⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u122 122),Z2409,Z3778⟩,⟨Z517,Z1562,(R u56 Z2862 56),Z4070⟩,⟨Z724,(R u37 Z1907 37),(R Z3207 u122 122),Z724⟩,⟨(R u85 Z1060 85),(R Z2193 u44 44),Z3515,(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1421,Z2434,Z3861⟩,⟨Z546,Z1589,(R u57 Z2924 57),Z546⟩,⟨Z794,(R u37 Z1961 37),(R Z3263 u123 123),Z794⟩,⟨(R u21 Z1140 21),(R u124 Z2268 124),Z3610,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1500,Z2485,Z3901⟩,⟨Z570,Z1633,(R u57 (R u50 Z2954 50) 57),Z570⟩,⟨(R u78 Z816 78),Z2052,Z3323,(R u78 Z816 78)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z2354 u14 14),Z3663,(R u56 (R u20 Z1195 20) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 (R u20 Z1201 20) 56),(R u78 Z2362 78),Z3691⟩,⟨Z469,Z1513,(R (R u50 Z2562 50) u52 52),Z3923⟩,⟨(R (R Z591 u28 28) u44 44),Z1648,(R u57 Z3015 57),(R (R Z591 u28 28) u44 44)⟩,⟨Z883,(R u57 Z2070 57),Z3333,Z883⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2386,Z3752⟩,⟨Z499,Z1544,(R u50 Z2770 50),(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z670 u69 69),(R u115 Z1808 115),(R u121 Z3144 121),(R Z670 u69 69)⟩,⟨(R (R Z983 u81 81) u84 84),Z2148,Z3446,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1362 u28 28),Z2416,Z3825⟩,⟨Z522,Z1572,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z4105 u36 36) u100 100)⟩,⟨Z760,(R u101 Z1932 101),(R Z3233 u64 64),Z760⟩,⟨(R u85 Z1103 85),(R Z2217 u123 123),Z3525,(R u85 Z1103 85)⟩⟩,⟨⟨Z335,Z1432,(R (R Z2456 u44 44) u64 64),Z3875⟩,⟨Z554,Z1597,(R u57 Z2929 57),Z554⟩,⟨(R u78 Z805 78),(R u101 Z1986 101),(R u124 Z3297 124),(R u78 Z805 78)⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3617,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1231 u84 84) u120 120),(R u78 Z2368 78),Z3710⟩,⟨Z479,(R u78 Z1529 78),(R u116 (R u115 Z2623 115) 116),Z3930⟩,⟨Z612,Z1655,(R u124 (R u116 Z3098 116) 124),Z612⟩,⟨(R u50 Z901 50),(R u121 Z2093 121),Z3351,(R u50 Z901 50)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1310 u28 28),Z2390,Z3760⟩,⟨(R u78 Z503 78),Z1554,(R u56 Z2814 56),Z4050⟩,⟨(R u78 Z713 78),(R u37 Z1879 37),(R Z3180 u64 64),(R u78 Z713 78)⟩,⟨(R (R u20 Z1010 20) u28 28),(R Z2166 u122 122),Z3501,(R (R u20 Z1010 20) u28 28)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1366 u28 28),Z2424,Z3829⟩,⟨Z533,Z1582,(R u57 Z2917 57),Z4115⟩,⟨Z774,(R u101 Z1937 101),Z3237,Z774⟩,⟨(R u85 Z1108 85),(R Z2222 u123 123),Z3569,(R u85 Z1108 85)⟩⟩,⟨⟨Z401,(R Z1441 u84 84),(R (R Z2460 u44 44) u64 64),Z3879⟩,⟨Z558,Z1603,(R u121 Z2942 121),Z558⟩,⟨Z809,Z2011,(R u124 Z3309 124),Z809⟩,⟨Z1180,Z2332,Z3632,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1245 57),Z2372,Z3716⟩,⟨Z488,(R u78 Z1536 78),(R u116 (R u115 Z2630 115) 116),Z3966⟩,⟨Z616,Z1712,(R u57 Z3111 57),Z616⟩,⟨Z936,(R u121 Z2106 121),Z3417,Z936⟩⟩,⟨⟨(R u1 Z102 1),Z1326,Z2399,Z3764⟩,⟨Z513,Z1559,(R u115 Z2850 115),Z4064⟩,⟨(R u78 Z720 78),(R u101 Z1895 101),Z3200,(R u78 Z720 78)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2170,Z3510,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨Z172,(R Z1390 u123 123),Z2428,Z3833⟩,⟨Z543,Z1586,(R u57 Z2921 57),Z4139⟩,⟨Z784,Z1958,(R Z3259 u123 123),Z784⟩,⟨(R u21 Z1130 21),(R u124 Z2259 124),Z3575,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z411 1),(R u85 Z1475 85),Z2477,Z3883⟩,⟨Z565,(R (R Z1629 u28 28) u64 64),(R u57 (R u50 Z2951 50) 57),Z565⟩,⟨Z813,(R u56 Z2031 56),Z3319,Z813⟩,⟨(R u56 Z1191 56),Z2343,Z3649,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1268 121),Z2376,Z3722⟩,⟨Z495,(R u78 Z1540 78),(R u56 (R u50 Z2765 50) 56),Z3972⟩,⟨(R u78 Z645 78),Z1756,(R u121 Z3132 121),(R u78 Z645 78)⟩,⟨(R (R Z962 u17 17) u51 51),(R Z2139 u44 44),Z3434,(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),Z2411,Z3780⟩,⟨Z518,Z1563,(R u56 Z2863 56),Z4077⟩,⟨Z747,(R u37 Z1908 37),(R Z3209 u122 122),Z747⟩,⟨(R u85 Z1062 85),(R Z2194 u44 44),Z3519,(R u85 Z1062 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1423,Z2435,Z3866⟩,⟨Z547,Z1591,(R u57 Z2925 57),Z547⟩,⟨Z795,(R u37 Z1969 37),(R u124 Z3291 124),Z795⟩,⟨(R u21 Z1142 21),(R Z2271 u100 100),Z3613,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z446 65),Z1501,Z2486,Z3903⟩,⟨Z576,Z1634,(R u57 (R u50 Z2955 50) 57),Z576⟩,⟨(R u78 Z817 78),(R (R Z2058 u100 100) u120 120),Z3325,(R u78 Z817 78)⟩,⟨(R u56 Z1197 56),Z2356,Z3665,(R u56 Z1197 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u56 Z1202 56),(R u78 Z2365 78),Z3694⟩,⟨Z473,Z1515,(R (R u50 Z2563 50) u52 52),Z3924⟩,⟨Z594,Z1650,(R u124 (R u116 Z3095 116) 124),Z594⟩,⟨(R u50 (R u20 Z896 20) 50),(R u57 Z2074 57),Z3337,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u65 Z71 65),Z1293,Z2387,Z3756⟩,⟨Z500,(R u78 Z1545 78),Z2799,Z4039⟩,⟨(R u78 Z707 78),(R u115 Z1810 115),Z3158,(R u78 Z707 78)⟩,⟨(R u20 Z990 20),Z2152,Z3449,(R u20 Z990 20)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1363 u28 28),Z2418,Z3826⟩,⟨Z528,Z1574,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4112 u36 36) u100 100)⟩,⟨Z761,(R u101 Z1933 101),(R Z3234 u64 64),Z761⟩,⟨(R u85 Z1104 85),(R Z2219 u123 123),Z3563,(R u85 Z1104 85)⟩⟩,⟨⟨Z346,(R u124 Z1433 124),(R Z2457 u44 44),Z3876⟩,⟨Z555,Z1598,(R u121 Z2939 121),Z555⟩,⟨(R u78 Z806 78),(R u101 Z1995 101),(R u124 Z3302 124),(R u78 Z806 78)⟩,⟨(R u85 Z1168 85),Z2325,Z3618,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2369,Z3712⟩,⟨(R Z480 u14 14),Z1530,(R u116 (R u115 Z2624 115) 116),Z3931⟩,⟨Z613,Z1656,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z613⟩,⟨(R u50 Z903 50),(R u121 Z2096 121),Z3359,(R u50 Z903 50)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1311 u28 28),Z2391,Z3761⟩,⟨(R u78 Z504 78),Z1556,(R u56 Z2815 56),(R (R Z4053 u36 36) u100 100)⟩,⟨(R u78 Z714 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3181 u64 64),(R u78 Z714 78)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2167 u122 122),Z3505,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z155 20),Z1378,Z2425,Z3830⟩,⟨Z539,Z1583,(R u57 Z2918 57),Z4122⟩,⟨Z777,(R u101 Z1938 101),Z3245,Z777⟩,⟨(R u85 Z1109 85),Z2250,Z3570,(R u85 Z1109 85)⟩⟩,⟨⟨Z402,(R u21 Z1449 21),(R (R Z2461 u44 44) u64 64),Z3880⟩,⟨Z559,Z1606,(R u121 Z2943 121),Z559⟩,⟨Z810,(R u56 Z2019 56),(R Z3314 u120 120),Z810⟩,⟨Z1182,Z2335,Z3635,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1248 57),(R u78 Z2373 78),Z3718⟩,⟨Z489,Z1537,(R (R u115 Z2646 115) u123 123),(R (R Z3969 u36 36) u100 100)⟩,⟨Z617,(R u50 Z1729 50),(R u57 Z3112 57),Z617⟩,⟨(R u20 Z941 20),Z2117,Z3424,(R u20 Z941 20)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1336 u122 122),Z2401,Z3775⟩,⟨Z515,Z1560,Z2852,(R (R Z4067 u36 36) u100 100)⟩,⟨(R u78 Z722 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3205 u122 122),(R u78 Z722 78)⟩,⟨(R u21 Z1044 21),(R Z2191 u44 44),Z3512,(R u21 Z1044 21)⟩⟩,⟨⟨Z178,(R Z1391 u123 123),Z2430,Z3840⟩,⟨Z544,Z1587,(R u57 Z2922 57),Z4140⟩,⟨Z786,(R u37 Z1959 37),(R Z3260 u123 123),Z786⟩,⟨(R u21 Z1131 21),(R u124 Z2261 124),Z3578,(R u21 Z1131 21)⟩⟩,⟨⟨Z429,(R u85 Z1478 85),Z2482,Z3886⟩,⟨Z566,(R (R Z1631 u28 28) u64 64),(R u57 Z2952 57),Z566⟩,⟨(R u78 Z814 78),(R Z2033 u36 36),Z3321,(R u78 Z814 78)⟩,⟨(R u56 Z1192 56),Z2346,Z3651,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1271 121),Z2382,Z3724⟩,⟨(R u78 Z496 78),Z1541,(R u56 (R u50 Z2766 50) 56),Z3980⟩,⟨(R u78 Z647 78),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u121 Z3137 121),(R u78 Z647 78)⟩,⟨(R u115 Z980 115),(R Z2140 u44 44),Z3436,(R u115 Z980 115)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),Z2413,Z3783⟩,⟨Z519,Z1566,(R u56 Z2869 56),Z4078⟩,⟨Z748,(R u37 Z1910 37),(R Z3210 u122 122),Z748⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2195 u44 44),Z3521,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u78 Z293 78),(R u124 Z1424 124),Z2439,Z3868⟩,⟨Z548,Z1592,(R u57 Z2926 57),Z548⟩,⟨Z796,(R u37 Z1970 37),Z3293,Z796⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3614,(R u85 Z1156 85)⟩⟩,⟨⟨Z459,Z1504,Z2487,(R (R Z3906 u36 36) u100 100)⟩,⟨(R (R Z588 u28 28) u44 44),Z1637,(R u57 Z2956 57),(R (R Z588 u28 28) u44 44)⟩,⟨(R u78 Z818 78),(R (R Z2060 u100 100) u120 120),Z3327,(R u78 Z818 78)⟩,⟨(R u56 Z1198 56),Z2358,Z3666,(R u56 Z1198 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2366,Z3707⟩,⟨Z474,Z1518,(R (R u50 Z2565 50) u52 52),Z3925⟩,⟨Z603,Z1653,(R u124 (R u116 Z3096 116) 124),Z603⟩,⟨(R u50 (R u20 Z898 20) 50),(R u57 Z2076 57),Z3339,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨Z87,Z1305,Z2388,Z3758⟩,⟨Z501,(R u78 Z1546 78),(R (R (R Z2802 u114 114) u117 117) u120 120),Z4041⟩,⟨(R u78 Z709 78),(R u115 Z1811 115),Z3178,(R u78 Z709 78)⟩,⟨(R u20 Z992 20),Z2161,Z3460,(R u20 Z992 20)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1364 u28 28),Z2420,Z3827⟩,⟨Z531,Z1577,(R u57 Z2914 57),(R (R Z4113 u36 36) u100 100)⟩,⟨Z766,(R u101 Z1934 101),(R Z3235 u64 64),Z766⟩,⟨(R u85 Z1106 85),(R Z2220 u123 123),Z3564,(R u85 Z1106 85)⟩⟩,⟨⟨Z385,(R u124 Z1436 124),(R (R Z2458 u44 44) u64 64),Z3877⟩,⟨Z556,Z1599,(R u121 Z2940 121),Z556⟩,⟨(R u78 Z807 78),(R u101 Z1998 101),(R u124 Z3303 124),(R u78 Z807 78)⟩,⟨(R u85 Z1169 85),Z2329,Z3619,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),(R u78 Z2370 78),Z3713⟩,⟨(R Z484 u14 14),(R u78 Z1532 78),(R u116 (R u115 Z2626 115) 116),Z3939⟩,⟨Z614,Z1657,Z3105,Z614⟩,⟨(R (R (R Z931 u81 81) u84 84) u114 114),(R u121 Z2100 121),Z3403,(R (R (R Z931 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1312 u28 28),Z2392,Z3762⟩,⟨Z505,Z1557,(R (R Z2832 u51 51) u53 53),Z4054⟩,⟨(R u78 Z718 78),(R u101 Z1889 101),(R Z3182 u64 64),(R u78 Z718 78)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2168 u122 122),Z3508,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z158 20),Z1381,Z2426,Z3831⟩,⟨Z541,Z1584,(R u57 Z2919 57),Z4123⟩,⟨Z782,(R u101 Z1939 101),Z3247,Z782⟩,⟨(R u85 Z1111 85),(R u124 Z2252 124),Z3572,(R u85 Z1111 85)⟩⟩,⟨⟨Z405,(R u21 Z1452 21),Z2468,Z3881⟩,⟨Z560,Z1609,(R u121 Z2944 121),Z560⟩,⟨Z811,(R u56 Z2025 56),Z3317,Z811⟩,⟨(R u20 Z1187 20),Z2340,Z3641,(R u20 Z1187 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1251 57),(R u78 Z2374 78),Z3719⟩,⟨(R u78 Z491 78),(R u78 Z1538 78),Z2753,Z3970⟩,⟨(R (R Z642 u5 5) u14 14),(R u50 Z1732 50),(R u57 Z3117 57),(R (R Z642 u5 5) u14 14)⟩,⟨(R u20 Z944 20),Z2135,Z3432,(R u20 Z944 20)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1337 u122 122),Z2406,Z3776⟩,⟨Z516,Z1561,(R (R Z2856 u117 117) u120 120),Z4069⟩,⟨(R u78 Z723 78),(R u37 Z1906 37),(R Z3206 u122 122),(R u78 Z723 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2192 u44 44),Z3514,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z1392 u123 123),Z2432,Z3854⟩,⟨Z545,Z1588,(R u57 Z2923 57),Z4167⟩,⟨Z787,(R u37 Z1960 37),(R Z3262 u123 123),Z787⟩,⟨(R u21 Z1133 21),(R u124 Z2265 124),Z3579,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1496,Z2484,Z3897⟩,⟨Z567,(R (R Z1632 u28 28) u64 64),(R u57 Z2953 57),Z567⟩,⟨(R u78 Z815 78),Z2046,Z3322,(R u78 Z815 78)⟩,⟨(R u20 Z1193 20),(R Z2353 u14 14),Z3661,(R u20 Z1193 20)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1274 121),Z2383,Z3742⟩,⟨(R u78 Z497 78),(R u78 Z1542 78),(R u56 Z2767 56),Z4034⟩,⟨(R u78 Z648 78),Z1765,(R u121 Z3138 121),(R u78 Z648 78)⟩,⟨(R u115 Z981 115),(R Z2141 u44 44),Z3437,(R u115 Z981 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1341,Z2414,Z3823⟩,⟨Z520,Z1569,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4103 u36 36) u100 100)⟩,⟨Z753,(R u37 Z1911 37),Z3211,Z753⟩,⟨Z1076,Z2196,Z3522,Z1076⟩⟩,⟨⟨Z331,(R u124 Z1427 124),Z2444,Z3873⟩,⟨Z550,Z1595,(R u57 Z2927 57),Z550⟩,⟨Z797,(R u37 Z1972 37),Z3294,Z797⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3615,(R u85 Z1157 85)⟩⟩,⟨⟨Z462,Z1507,(R u50 Z2551 50),Z3907⟩,⟨(R (R Z589 u28 28) u44 44),Z1642,(R u57 Z3011 57),(R (R Z589 u28 28) u44 44)⟩,⟨(R u78 Z819 78),Z2064,Z3328,(R u78 Z819 78)⟩,⟨(R u20 Z1199 20),(R u78 Z2359 78),Z3668,(R u20 Z1199 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
