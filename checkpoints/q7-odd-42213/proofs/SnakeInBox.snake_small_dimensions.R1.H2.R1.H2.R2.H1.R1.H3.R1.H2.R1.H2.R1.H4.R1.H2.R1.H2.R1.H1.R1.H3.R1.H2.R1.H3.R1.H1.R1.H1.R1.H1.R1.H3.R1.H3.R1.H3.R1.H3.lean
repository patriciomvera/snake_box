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
private def s1561418 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 368677) (lf 1794255) (lf 8523800631)) (node (node (lf 1207006484530044932) (lf 16913031292) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12819226791) (lf 14430134419) (lf 3490065)) (node (lf 30238247673863) (lf 4228358203) (lf 139103053717709) (lf 3522881)) (node (lf 12684796045) (lf 140200551768223) (lf 893035) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282290311) (lf 13758931085) (lf 68726792364093)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362477585) (lf 117112082825364) (lf 3244315)) (node (lf 118208171548823) (lf 68723570810925) (lf 69825364418639) (lf 3342667)) (node (lf 122608365609119) (lf 1597507) (lf 8389500973) (lf 3473791))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 14966989007) (lf 17114816703)) (node (lf 29138736029715) (lf 1482805) (lf 999917328870719638) (lf 3424553)) (node (lf 13745439023113) (lf 9298023808194401697964) (lf 9371954918371161129118) (lf 3244381)) (node (lf 53330676293649) (lf 117111747289221) (lf 202317522370640) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 663569) (lf 3293443)) (node (lf 10268876933) (lf 34638307680295) (lf 68725987057749) (lf 3359031)) (node (lf 1269787) (lf 69823216607263) (lf 15101304993) (lf 3539301)) (node (lf 12953329809) (lf 1477224662940811272) (lf 811059) (lf 138548666662936)))) (node (node (node (node (lf 286739) (lf 12885426211) (lf 286739) (lf 286739)) (lf 3557138469) (lf 1053962173398220994) (lf 8389615707)) (node (node (lf 11610988677) (lf 123159530176596) (lf 11610988677) (lf 11610988677)) (lf 8781505959783715618958) (lf 51132995624981) (lf 3277077)) (node (lf 47832446984211) (lf 16845873339) (lf 9298167940976811344076) (lf 3342663)) (node (lf 990895282853200012) (lf 35738356260897) (lf 1941739) (lf 3309947))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (lf 3288653833) (lf 5436465223) (lf 14020088513050138345532)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 52232641372183) (lf 3359007)) (node (lf 100615985488019) (lf 12953559227) (lf 140202833862875) (lf 3424597)) (node (lf 8191075032088930599054) (lf 811075) (lf 8523735119) (lf 86871082516496))) (node (node (node (lf 2617368583) (lf 13087719478) (lf 2617368583) (lf 2617368583)) (lf 1925295) (lf 16040714439) (lf 2089185)) (node (lf 46730922074117) (lf 11363716799950764785684) (lf 14967087323) (lf 3162411)) (node (lf 1261025489527685140) (lf 69823350956091) (lf 53332689952801) (lf 3375457)) (node (lf 10805829785) (lf 5839118407) (lf 974965) (lf 10200834072))) (node (node (node (lf 1677795335) (lf 139650862661696) (lf 1677795335) (lf 1677795335)) (lf 15906218125) (lf 123159329751244) (lf 3416479)) (node (lf 117108257235077) (lf 11437512784544503578662) (lf 12839492374438441861196) (lf 3506487)) (node (lf 12550660251) (lf 106115691405495) (lf 7315677253) (lf 3342703)) (node (lf 123705863905425) (lf 647245) (lf 2056371) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 94569074278532) (lf 7315529805) (lf 114248139091603012690067514)) (node (node (lf 96217938927759) (lf 139652204838996) (lf 96217938927759) (lf 96217938927759)) (lf 4362477615) (lf 12544308438262509879316) (lf 3293463)) (node (lf 84022336846697872777953286) (lf 16845856923) (lf 53332690001999) (lf 3457353)) (node (lf 34636831121431) (lf 11806208975238779502624) (lf 1941613) (lf 3441021))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 1333091880531165192) (lf 6375989319) (lf 2089087)) (node (lf 10403094675) (lf 3959873587) (lf 12618104419007622332438) (lf 3244321)) (node (lf 118208171532423) (lf 106115557138605) (lf 123710025162911) (lf 3359063)) (node (lf 35736342749209) (lf 1859779) (lf 13503584176538449985582) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 12214689846) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 6510223439) (lf 1843393)) (node (lf 10182981044251920580612) (lf 103915996995749) (lf 14698569883) (lf 3309867)) (node (lf 88520954929289) (lf 35738356146207) (lf 1585320401457348640) (lf 3490145)) (node (lf 88521357598865) (lf 13893165191) (lf 1007735) (lf 105563317338136))) (node (node (node (lf 73733) (lf 14362894422) (lf 73733) (lf 73733)) (lf 7449485359) (lf 6107603027) (lf 3547567)) (node (lf 14295670933) (lf 105015642841255) (lf 139103053766869) (lf 3277119)) (node (lf 981886983952621714) (lf 140200686117047) (lf 1603345246266867748) (lf 3457393)) (node (lf 417827) (lf 745539) (lf 137454121795762) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 3691307015) (lf 7315496973) (lf 9372081034554964132026)) (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702993) (lf 121510330785989) (lf 3424537)) (node (lf 100615582834835) (lf 68723570860085) (lf 53332689936415) (lf 3195211)) (node (lf 86441664369572614550798350) (lf 12953575585) (lf 8389501005) (lf 3359103))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 6375989263) (lf 14093884496544902398014)) (node (lf 12013756563) (lf 12148170899) (lf 122060220809414) (lf 3309863)) (node (lf 7895918115861830975622) (lf 12685058221) (lf 140202699579599) (lf 3490135)) (node (lf 53330676293663) (lf 5704818693) (lf 1144045712696787118) (lf 116557896908816))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 4094009381) (lf 663629) (lf 3195139)) (node (lf 117108257235091) (lf 99517749035156) (lf 53332555817045) (lf 3424565)) (node (lf 87971199107220) (lf 69823216705591) (lf 15101321437) (lf 3391845)) (node (lf 123705863954577) (lf 5436399625) (lf 1007715) (lf 117657945423896))) (node (node (node (lf 204809) (lf 1925187) (lf 204809) (lf 204809)) (lf 7449600047) (lf 14430150867) (lf 3211535)) (node (lf 30238247673875) (lf 100617260679318) (lf 15101305045) (lf 3408193)) (node (lf 14832607387) (lf 140200551866527) (lf 1958087) (lf 3359091)) (node (lf 1466531) (lf 1679555) (lf 958549) (lf 10604077086))))) (node (node (node (node (node (lf 286725) (lf 12080930868) (lf 286725) (lf 286725)) (lf 3557072901) (lf 1925327) (lf 7986667575)) (node (node (lf 9731940485) (lf 17046683715) (lf 9731940485) (lf 9731940485)) (lf 11745419407) (lf 14698569875) (lf 3522833)) (node (lf 47830433718279) (lf 4094124083) (lf 14832804045) (lf 3547567)) (node (lf 846764701211852940) (lf 9371810785588751548590) (lf 909419) (lf 3449251))) (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 819750800901554310) (lf 15906480269) (lf 14020088513050675347548)) (node (node (lf 7674638256168252850316) (lf 139653010145376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 990909030104334484) (lf 3277083)) (node (lf 100615582834823) (lf 11658630518499585720364) (lf 69825364418591) (lf 3359055)) (node (lf 122606218076311) (lf 565315) (lf 130307833036972) (lf 3506559))) (node (node (node (lf 2617319431) (lf 139650057355316) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 16040730831) (lf 17114587327)) (node (lf 46730922074131) (lf 33538661720085) (lf 6376104027) (lf 3457321)) (node (lf 18143619751945) (lf 1564735) (lf 1843297) (lf 3277149)) (node (lf 10625612834976808763408) (lf 112163408068740) (lf 202317522370608) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 12885778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 6510223377) (lf 3318163)) (node (lf 12147957909) (lf 34638307581975) (lf 68725987057741) (lf 3408183)) (node (lf 1270046982769172498) (lf 96111964126363120197550110) (lf 15101206689) (lf 3244399)) (node (lf 15100813457) (lf 180324605132808) (lf 679987) (lf 139648178307096)))) (node (node (node (node (lf 548883) (lf 12886237248) (lf 548883) (lf 548883)) (lf 3557072901) (lf 1679437) (lf 8389615675)) (node (node (lf 9961593105863934074886) (lf 14227955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 51132995510293) (lf 3293461)) (node (lf 47830836371463) (lf 12819325107) (lf 1826911) (lf 3375433)) (node (lf 990895282450497676) (lf 35738356162593) (lf 1958123) (lf 3375485))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 3288637449) (lf 6376005711) (lf 14020088509751603462204)) (node (node (lf 1543675923) (lf 17047576702) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 12618104422856248672326) (lf 3490079)) (node (lf 118208171532435) (lf 12685107381) (lf 123710025195679) (lf 3473749)) (node (lf 8191210140627843072142) (lf 1614019) (lf 8523735087) (lf 9663963152))) (node (node (node (lf 4764852231) (lf 116560447045686) (lf 4764852231) (lf 4764852231)) (lf 1532067) (lf 13893165199) (lf 2089153)) (node (lf 46732801155093) (lf 11363716796102272647188) (lf 16846135515) (lf 3195179)) (node (lf 1261021641035644936) (lf 35738356211759) (lf 53332555735073) (lf 3408225)) (node (lf 10805829777) (lf 5839052807) (lf 1007733) (lf 10939990040))) (node (node (node (lf 73735) (lf 14227767363) (lf 73735) (lf 73735)) (lf 1433647) (lf 114912791199888) (lf 3449251)) (node (lf 117110136316053) (lf 11437512784544503578646) (lf 12839492372788973043788) (lf 3522871)) (node (lf 14698143899) (lf 106115691405471) (lf 6644342821) (lf 3375473)) (node (lf 1335331) (lf 876621) (lf 1859795) (lf 100066161770526)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 98967120789636) (lf 6241755205) (lf 17114833147)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 4362477613) (lf 12544308434414017740820) (lf 3326231)) (node (lf 84023517438318590189256710) (lf 1548349) (lf 69825498701911) (lf 3490121)) (node (lf 52231030431767) (lf 1441187619047604256) (lf 1024109) (lf 3473789))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 162730271342600) (lf 7449731143) (lf 69826438225983)) (node (lf 10403111059) (lf 3691405331) (lf 12618104422856248573974) (lf 3326241)) (node (lf 118209782210711) (lf 12953559221) (lf 123710025097375) (lf 3408215)) (node (lf 53328528793625) (lf 1613893) (lf 17114718415) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 15772074038) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 663631) (lf 139654889996480)) (node (lf 10182981059645083369476) (lf 103915996881045) (lf 16846119067) (lf 3326251)) (node (lf 88520954912905) (lf 69823350956079) (lf 12986944728738600452128) (lf 3514795)) (node (lf 106113677910169) (lf 14430036103) (lf 974947) (lf 10201096216))) (node (node (node (lf 1677860873) (lf 15033172035) (lf 1677860873) (lf 1677860873)) (lf 4228243495) (lf 5704933395) (lf 3383707)) (node (lf 117110136283269) (lf 105015642742935) (lf 14832853205) (lf 3309887)) (node (lf 12684894363) (lf 106115691307167) (lf 1603345245595533348) (lf 3482023)) (node (lf 811043) (lf 876635) (lf 1024117) (lf 116558836432926)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 10846928735012479320070) (lf 14832771277) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 139652339056726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362477585) (lf 121510330671253) (lf 3473689)) (node (lf 118207768879251) (lf 35738221977645) (lf 69825498701855) (lf 3244363)) (node (lf 86441664369572614550765582) (lf 12953559217) (lf 8389500973) (lf 3383707))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 368675) (lf 7449731087) (lf 14093884496544365527102)) (node (lf 14161240211) (lf 12550856883) (lf 122060220809366) (lf 3326247)) (node (lf 7896026205551422750854) (lf 139100905971885) (lf 122609976598687) (lf 3539287)) (node (lf 35736342700049) (lf 565253) (lf 7449976913) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 6510223437) (lf 3227907)) (node (lf 12147925139) (lf 846776247694688404) (lf 68725987057755) (lf 3473717)) (node (lf 84122707067016) (lf 69823216705567) (lf 15101321425) (lf 3424613)) (node (lf 10805780625) (lf 5436383241) (lf 1007699) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 14698586323) (lf 3244303)) (node (lf 47830433718291) (lf 104465886920854) (lf 139103322218701) (lf 3440961)) (node (lf 12684894357) (lf 105015642808479) (lf 1630375) (lf 3391859)) (node (lf 1859747) (lf 1794253) (lf 958517) (lf 15771877406))))) (node (node (node (node (node (lf 548869) (lf 12214255651) (lf 548869) (lf 548869)) (lf 434213) (lf 1794243) (lf 2056315)) (node (node (lf 11611021453) (lf 17047249022) (lf 11611021453) (lf 11611021453)) (lf 12819226767) (lf 8043744303020015894674) (lf 3178773)) (node (lf 47832447000599) (lf 12819341499) (lf 16980353237) (lf 3211591)) (node (lf 990879889287708812) (lf 9371810785588751483038) (lf 876643) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 3288653861) (lf 8707854109071898083468) (lf 14020088513050675347516)) (node (node (lf 7674638256168252850312) (lf 16912449643) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 120960574849172) (lf 3293467)) (node (lf 118207768879239) (lf 11658900734477227950124) (lf 105785658228184424664121374) (lf 3375445)) (node (lf 122606218076303) (lf 581699) (lf 1135037413930401964) (lf 3539327))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 14027448463) (lf 1148555359906676926)) (node (lf 46732801122323) (lf 11363464594523139899412) (lf 6241869907) (lf 3506473)) (node (lf 10330320810210796666888) (lf 35738356244535) (lf 53332690051153) (lf 3211615)) (node (lf 10625756950164884619280) (lf 116561454579844) (lf 202317522141232) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 123709085573265) (lf 3326211)) (node (lf 14295441557) (lf 65424633159703) (lf 68725718556749) (lf 3424567)) (node (lf 1270064576834265106) (lf 96114251527134608856825886) (lf 1013431976714698912) (lf 3285391)) (node (lf 15101075617) (lf 180325276237832) (lf 111830139851395718072385586) (lf 10603487262)))) (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 5436448837) (lf 8523833435)) (node (node (lf 9961593105864873598982) (lf 15772319828) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4362477615) (lf 12544308438262509879364) (lf 3211543)) (node (lf 47832447049751) (lf 12819325083) (lf 53332690034775) (lf 3408201)) (node (lf 990895282853150860) (lf 1441187619047702576) (lf 1925347) (lf 3391869))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 1333091880531165192) (lf 7449747535) (lf 16980353213)) (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 12617996332616565440534) (lf 3522847)) (node (lf 118209782145171) (lf 139100906021045) (lf 123710025162959) (lf 3490133)) (node (lf 1318945) (lf 1630403) (lf 7449731119) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 14966972559) (lf 2072801)) (node (lf 46732801122309) (lf 93091568025196665124454420) (lf 14832853147) (lf 3244331)) (node (lf 1261025489527685128) (lf 35738356211743) (lf 1585320401457348688) (lf 3440993)) (node (lf 12953329823) (lf 12027664488512300269574) (lf 958547) (lf 98966247473176))) (node (node (node (lf 1677795333) (lf 14228676692) (lf 1677795333) (lf 1677795333)) (lf 3288719399) (lf 1728595) (lf 3482023)) (node (lf 12147925125) (lf 11437512780695877238806) (lf 123709890978005) (lf 3178813)) (node (lf 12550627475) (lf 106115691372719) (lf 7315431461) (lf 3408241)) (node (lf 303139) (lf 647235) (lf 1859763) (lf 105563719991326)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 7315497029) (lf 17114816731)) (node (node (lf 927837190414786694) (lf 14362173526) (lf 927837190414786694) (lf 927837190414786694)) (lf 401453) (lf 102762974726246480931749908) (lf 3375385)) (node (lf 84023517546408279781031942) (lf 35738222026805) (lf 53332690001951) (lf 3539273)) (node (lf 86440483642843358226989070) (lf 1441187618913386528) (lf 893005) (lf 3506557))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 162730942447624) (lf 5302181903) (lf 14093884496544902529118)) (node (lf 12013723795) (lf 12282405043) (lf 103367511432038389123694614) (lf 3211559)) (node (lf 118209782145159) (lf 12953559213) (lf 140202699612375) (lf 3424599)) (node (lf 35736342749201) (lf 630853) (lf 17114718383) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 6510223439) (lf 3162371)) (node (lf 10268876947) (lf 103366241173668) (lf 9224371956933029675162) (lf 3375413)) (node (lf 720660063086346376) (lf 69823350956063) (lf 1585320401457250336) (lf 3539297)) (node (lf 123705863954585) (lf 963883583311200390) (lf 974931) (lf 13087473688))) (node (node (node (lf 1677860873) (lf 15033983072) (lf 1677860873) (lf 1677860873)) (lf 3154436111) (lf 6107619411) (lf 3178765)) (node (lf 7822230218758660702340) (lf 104465887019174) (lf 16980353243) (lf 3350935)) (node (lf 14832378011) (lf 105015911309471) (lf 1603345246266621988) (lf 3506545)) (node (lf 1351843) (lf 12175328519692063703106) (lf 8389566549) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 14832738501) (lf 68727732019293)) (node (node (lf 114908697059465) (lf 15033262176) (lf 114908697059465) (lf 114908697059465)) (lf 532529) (lf 120960574963908) (lf 3490073)) (node (lf 87421443301511) (lf 68723839311925) (lf 69825364451415) (lf 3260747)) (node (lf 88521357615255) (lf 12953559201) (lf 7315497005) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 14093884494345342271550)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 118211594469526) (lf 3375401)) (node (lf 1253401) (lf 16980091061) (lf 140202699579551) (lf 3440987)) (node (lf 53328528744465) (lf 5704884293) (lf 7449976881) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 116561118134336) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 794705) (lf 3252619)) (node (lf 14295408787) (lf 103366241058964) (lf 68725718605909) (lf 3506485)) (node (lf 87971199107208) (lf 69823216672815) (lf 15101321377) (lf 3457381)) (node (lf 12953329817) (lf 180325276237892) (lf 1007667) (lf 10201423896))) (node (node (node (lf 84122371432581) (lf 1925315) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 14295916691) (lf 3293455)) (node (lf 30238650343447) (lf 855784546461073558) (lf 15101305037) (lf 3473729)) (node (lf 12684894349) (lf 140200551833775) (lf 130857051930790) (lf 3473779)) (node (lf 1351717) (lf 1925325) (lf 7852433461) (lf 138549069316126))))) (node (node (node (node (node (lf 548871) (lf 12215148598) (lf 548871) (lf 548871)) (lf 303109) (lf 1925339) (lf 8523849851)) (node (node (lf 13758505101) (lf 117661971955796) (lf 13758505101) (lf 13758505101)) (lf 16040583343) (lf 1744981) (lf 3227925)) (node (lf 47830836371475) (lf 12685107355) (lf 16980353229) (lf 3227975)) (node (lf 990895282853200020) (lf 1581121) (lf 1007723) (lf 3219847))) (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 2617548809) (lf 1695823) (lf 14020088513050675216444)) (node (node (lf 7674638256168252833928) (lf 16913358972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105564995961004) (lf 1761367) (lf 3326235)) (node (lf 118209782161559) (lf 106115557187765) (lf 123710025195735) (lf 3391829)) (node (lf 122608365592731) (lf 680003) (lf 1957999) (lf 83572547584016))) (node (node (node (lf 1543626759) (lf 12214362166) (lf 1543626759) (lf 1543626759)) (lf 1532079) (lf 14966972615) (lf 2089213)) (node (lf 29138736029701) (lf 11363716799950764785700) (lf 104576584825608357357961242) (lf 3522857)) (node (lf 10330320810210796666888) (lf 35738356244511) (lf 53332690051105) (lf 3318163)) (node (lf 10625756967207516225552) (lf 1630279) (lf 202317387923504) (lf 86871619387416))) (node (node (node (lf 1677795335) (lf 138551351017536) (lf 1677795335) (lf 1677795335)) (lf 15906349229) (lf 123709085556881) (lf 3350935)) (node (lf 99516071190661) (lf 11437260579116744491030) (lf 12839366271999406669900) (lf 3473719)) (node (lf 10671579283) (lf 96114251522628260181950494) (lf 1859683) (lf 3309935)) (node (lf 106113677861009) (lf 180325276221448) (lf 2056403) (lf 10940039198)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 98967590576290) (lf 6241787981) (lf 8523833403)) (node (node (lf 87420906365063) (lf 138552693194836) (lf 87420906365063) (lf 87420906365063)) (lf 401455) (lf 12544200348022960848916) (lf 3277079)) (node (lf 47832446984199) (lf 12550824091) (lf 69825498701915) (lf 3424585)) (node (lf 1302559) (lf 1441187619047702560) (lf 2056427) (lf 3416479))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 162730942447652) (lf 5436465167) (lf 1139548160517701820)) (node (lf 10134659219) (lf 3557187603) (lf 12618104422856248672278) (lf 3211553)) (node (lf 100615985488007) (lf 16980091067) (lf 140202833862871) (lf 3539285)) (node (lf 18144022437905) (lf 1728707) (lf 69826438094895) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 1712209) (lf 2072769)) (node (lf 10182836929063844724740) (lf 11363716799950764670996) (lf 14967070875) (lf 3260715)) (node (lf 1261025489527668744) (lf 69823350956087) (lf 12986944728738600452128) (lf 3473761)) (node (lf 15100813471) (lf 14430101703) (lf 958515) (lf 100065759117336))) (node (node (node (lf 1677795333) (lf 14362001475) (lf 1677795333) (lf 1677795333)) (lf 4228259887) (lf 5839167571) (lf 3514795)) (node (lf 14295408773) (lf 11437512784544503480342) (lf 15101305051) (lf 3277117)) (node (lf 14698111123) (lf 106115691372703) (lf 1603345246266867780) (lf 3441009)) (node (lf 319523) (lf 745551) (lf 1728691) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 3691372583) (lf 7315628109) (lf 17114816699)) (node (node (lf 82209907429036952849072140) (lf 15772336214) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4362477613) (lf 12544308438262509764628) (lf 3408153)) (node (lf 87421443301523) (lf 68723839311931) (lf 69825498701903) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 12953575613) (lf 892973) (lf 3539325))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 162730942431240) (lf 7449862223) (lf 14093884496544902529086)) (node (lf 14161207443) (lf 12550840499) (lf 122609976533143) (lf 3227943)) (node (lf 6715326495144419672198) (lf 16980123837) (lf 122610245099679) (lf 3473751)) (node (lf 53328528793617) (lf 696389) (lf 140203773255855) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 139650191573046) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 6510223437) (lf 3187075)) (node (lf 99516071190675) (lf 103366241173652) (lf 1810525) (lf 3391797)) (node (lf 720660063086346376) (lf 34638576148511) (lf 1585320401323032608) (lf 3375461)) (node (lf 106113677910161) (lf 5436399685) (lf 974899) (lf 116558433779736))) (node (node (node (lf 139273) (lf 876611) (lf 139273) (lf 139273)) (lf 7449468967) (lf 5839151123) (lf 3244301)) (node (lf 1237015) (lf 104465887019158) (lf 123709890928845) (lf 3375425)) (node (lf 12684845197) (lf 140200551866551) (lf 1859783) (lf 3539313)) (node (lf 1368227) (lf 1695949) (lf 8389566517) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 12282355879) (lf 15906480325) (lf 68727732019261)) (node (node (lf 6493974569610265067656) (lf 15772418144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 401425) (lf 120960574963860) (lf 3522841)) (node (lf 100615985504407) (lf 68723839311917) (lf 69825364451359) (lf 3293515)) (node (lf 122606352326811) (lf 869299194305052832) (lf 8389501005) (lf 3441023))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 14027448519) (lf 17114816735)) (node (lf 1220629) (lf 6863008549520194945170) (lf 122060220711062) (lf 3408169)) (node (lf 18143619768341) (lf 16980091053) (lf 140202699514015) (lf 3178845)) (node (lf 53330676293657) (lf 5704818693) (lf 7449747505) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 6510223377) (lf 3260675)) (node (lf 117110136283283) (lf 1499191) (lf 53332555767885) (lf 3522869)) (node (lf 87971199090824) (lf 69823216672799) (lf 15101305041) (lf 3506533)) (node (lf 15100813465) (lf 1477224662940811272) (lf 811091) (lf 15771828248))) (node (node (node (lf 79174032212100) (lf 16912449603) (lf 79174032212100) (lf 79174032212100)) (lf 16040468655) (lf 14698602707) (lf 3457297)) (node (lf 47830836387863) (lf 1531963) (lf 16980386013) (lf 3506497)) (node (lf 14832607393) (lf 140200551833759) (lf 1925227) (lf 3506547)) (node (lf 3557138469) (lf 1695939) (lf 8523800663) (lf 139648580960286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d32308c5870c21 0x22c634c88af8f06 0xb72459c1490aa2 0x836076820d0672) (w 0x18e245ac2b505ed 0x18041af88b78c0e 0x22ee23784ae9173 0x22f631185db0919)) (q (w 0x19ac33687910e56 0xedc2ba875b0eba 0x176c31c466d8b26 0x1e3c3ac48bf8baa) (w 0x12b2461c76d1183 0xb5a256c4b30baa 0x14e425c44b38666 0x231e3cd8730918b))) (q (q (w 0x232e25688c98e16 0x22e2466c79b0dc1 0x1e3c3c648cf8a36 0x188c469c74b11a3) (w 0x235e183817091ab 0x1a5246cc185031a 0x177417548db918e 0x1e7c37488dd8c72)) (q (w 0x1cd439c866b0cde 0x14cc295840891bf 0x175c2f184ae91c3 0x239615582ea91c7) (w 0x11bc24848e7821a 0x23ae09084ba91d3 0x1e2c476c79b0f31 0x59c06d818291df)))) (q (q (q (w 0x45c08e802091e3 0x23d608684b091e7 0x43429188df095d 0x1db247bc60108de) (w 0x170431188f991a2 0x193c326886091f7 0x2284328886691fb 0x7540ae48ff91fa)) (q (w 0xdac1b9824e9203 0x240e0e9815c86d7 0x1c92482c0eb093d 0x1be2483c7310f36) (w 0x191c43349098f1e 0x193c434490b8c96 0x1d22486c90b115a 0x24463cc890f8f36))) (q (q (w 0x1de42f249138aaa 0x233436a47798ce6 0x245e2ef8572922b 0x1c9a48cc37f05ed) (w 0x24763a5891b8f1e 0x1d42487c90f0e61 0x247e37f87518ea6 0xe461c889218aaa)) (q (w 0x1ca2491c9090dad 0x14c425d49258f06 0x24a62ed8634924f 0xd3c31c492b8956) (w 0x24be3cd86f6925b 0x1fb2498c1c902b9 0x24c60ae893103ba 0x1bda088c68d0221))))) (q (q (q (q (w 0x16443174933919a 0x18d41b3493589ae 0xb121b3c5dd055a 0x1daa162c2cf0b9e) (w 0x3ac42542cf8f36 0x198c3484937905e 0x1a4649983928cc7 0x24e642180eb1121)) (q (w 0xfd436887470e3d 0xae416b493b847a 0x24aa49fc0df127b 0x125a21ac4350876) (w 0x1b4a21dc48f0b9a 0x127a247c23d0cce 0x1d2c2ab449788f2 0x24ae2f085728da7))) (q (q (w 0x55a475c53d11d5 0x39441b49418392 0x141424f494381c6 0x155448f8392928b) (w 0x1a4e3338692928f 0x1b5a12fc25f049d 0x1d4c36e49498f1e 0x124c165894b8e5a)) (q (w 0x253e2fe82ab129b 0x25463ae87730e55 0xb5a4a9c5730926 0xddc1274955867a) (w 0x255e497879886ef 0x248c1ca49598726 0x25763a9872c92b7 0x21824afc5fd1299)))) (q (q (q (w 0x1fda4b0c1df03ba 0x12fa4b1c1df0392 0x183431c49658a62 0x25a62f782f892cf) (w 0x8f24b5c2a905f1 0xb3c3cc46d18da2 0x13524b6c637059f 0x12ba0b7c48302de)) (q (w 0x38c0af496f917e 0x824b9c1dd12e3 0x46c3f8c7e70fe2 0x1fd24bac121024a) (w 0x25d440d887111e6 0x205c47987f292ef 0xbe440348f390da 0x25524bcc1f703f2))) (q (q (w 0x1e0c3c84955856a 0xa744ad82c492f7 0x1940af495b840a 0x171a4bfc1ad12fb) (w 0x23bc31249818eda 0x26161a782e89307 0x22424c3c5930c49 0x262e42e89898c96)) (q (w 0x1afa484c9090f19 0x263e36b898d8f1e 0x81414e82c7045e 0x1b043c186fa9323) (w 0x265626b849c9327 0x1e7c39ac7830e69 0x26661aa8392932f 0x1e0c387499b8372)))))) (q (q (q (q (q (w 0xf944cfc74d133b 0x1b924d1c5551343 0xba4372c79f0f06 0x1c3c1f249a58c72) (w 0x1dc3d349a78cd6 0x26ae3c0865a9353 0x1b024d6c33b049d 0x26c63b789af8f06)) (q (w 0x26b24d9c5c7045e 0x26b616b832d865a 0xfd400689ab0e35 0x19ac360822c9357) (w 0x1d442aa49b58e9a 0x235646a854c936f 0x1b8417649b989c6 0xaac16346738ce6))) (q (q (w 0x26f62ec85709377 0x12aa4dfc2b505b1 0x1c324e0c5ff0a26 0x26124e1c7270f1e) (w 0xd3c1c949c58c02 0x272615582e8938f 0xcfc12749cb8c02 0xcfe0c6832f865e)) (q (w 0x18e24e6c2050ae5 0xd5428d85551222 0x6a418683829223 0x199c332430d8356) (w 0x19962ef856e8707 0x19a43938759091a 0xdd4130824e8ccf 0xad445a82d905ae)))) (q (q (q (w 0x1ce63a987388eb3 0x36c49e49cf8dd2 0x274606d8954927b 0x93a4e9c205045d) (w 0x3b44aa49d58576 0x2766303862293af 0x26924e5c34f1395 0x181c300851b06be)) (q (w 0x234e469855693b7 0x27762a8891f071d 0x1ca433587910c45 0x12aa4f0c49113bf) (w 0xe3a4f1c46f0c06 0x279e16489e59246 0x15424f4c45d0aad 0x180c47349eb921e))) (q (q (w 0x27b614e839291cf 0x189230bc617049d 0x17dc1ca89099212 0x273c17649ef863a) (w 0x27c62cd8624939f 0x1b14389c7530e25 0x117411a83e513e7 0x16f431249f5853a)) (q (w 0x1a7e338869e93ef 0x164c4f749f9829e 0x3dc0a649ef853a 0x27f6231855493f7) (w 0x1e424ffc3b70919 0x176c2484a01924a 0x19bc3c8872d0c4e 0x19be36c86dd0cd6))))) (q (q (q (q (w 0x196e32e865b0019 0x124232ec5f50cdd 0x1e442f1866b0e52 0x17d432e86270592) (w 0x19be4c687268cd7 0x12ea36cc0730299 0xf8a394c50b08da 0xc74335472d80f2)) (q (w 0x1054311466b8196 0x87c4ea82f6931b 0xad416a49d583ee 0x1b0645786c09407) (w 0x1b1a457c2b5107d 0x19c437546c78ce2 0x155c4cf83de8dd7 0x281e22e83e4940b))) (q (q (w 0xaac1654a0980f2 0x19c436f4a0b8196 0x283e4cf8556941b 0xb22502c45f1409) (w 0x19ac18e85dd0cba 0xf72335c0cb0bea 0x1b3411e4a1188ba 0x284e2ec856e8d9b)) (q (w 0x93a38dc71b07e9 0xcac1274327864e 0xce6432832b8672 0x1e3424685db0c4d) (w 0x1dc2334c6690e4e 0x1dc63a787278ee6 0x28562ab878d8b8e 0xb6a50bc3b707b9)))) (q (q (q (w 0x1e3c34b4a198bd2 0x286e0a786d78dae 0x274a50ec8c10e19 0x230435f4a1f853a) (w 0x171c33887769443 0x288e23186718e02 0xb5a512c03705ad 0x32c1654a2784c2)) (q (w 0x1dcc3884a298bfa 0xafa515c69b0e23 0x28ac0a740b98172 0x28be4e18492945b) (w 0xe4a518c0830319 0x11a40534a338df6 0x1e45168a06946b 0x180407e82ee945b))) (q (q (w 0x28e62ee8638946f 0x246c34b4985930a 0x28f626f848c9477 0x195632b86550019) (w 0xe5232bc35f146d 0x1dcc3614a378df2 0x12c2520c69b147f 0x28345144a43939e)) (q (w 0x185e2c78616948b 0x28a60f681f11451 0x1a62523c1010299 0x292637d86998f06) (w 0x29361c98a4b8292 0x293e301834d05dd 0x27ae28989eb1381 0xb9a528c46f1381))))))) (q (q (q (q (q (q (w 0xb2a173c2ef0bae 0x24bc39842ef8dae 0x24be23c84ba8e63 0x7dc11182b51359) (w 0x294e2f184b0935b 0xe5452aca490299 0x296603c814c94af 0x8ca52dc0c7029d)) (q (w 0x59c0c34a5d840a 0x298603280a494bf 0x298e256890f0aa9 0x1d52515ca2b0299) (w 0x27e62a880bf13f2 0x27c052808708d1 0x247c2ab40a583b6 0x299e3858a1694cb))) (q (q (w 0x1af2534c07d0141 0x287c370c6e10f36 0x29b61aa839094d7 0x23da537c47d1289) (w 0x180c52148f786be 0x29c60d6815e9487 0x6a2539c0bf02b1 0xd344e44a758162)) (q (w 0x27964f282c694ef 0x188a166c65d0599 0x24bc44b465d8b26 0x135c3114a79911a) (w 0x166c190862494f7 0x3dc03281548b37 0x29fe0418a6894fb 0xe521a0c3070681)))) (q (q (q (w 0x1dcc3c94a818536 0x287c2ee86c30c4a 0x164c18e85f71322 0x2a0e3ca865c8d87) (w 0x1212193c331064d 0xb3c2e140b7816e 0xcc62d5828f0c6a 0x2a161c9893305cd)) (q (w 0x8ba543c3b30949 0x292c1ca4a898d8e 0x2a2e23c84a09497 0x18e2546c79b0ead) (w 0xbda547c52306aa 0x17842b84a91823e 0x1d6c54ac2cb1527 0x1e4438187830dbe))) (q (q (w 0x29040a746df8f2e 0x2a6603c8234952f 0x20e24b6c96d0b85 0x2dc2f84a9b8972) (w 0x163c203858d10fa 0x7400c8138816f 0x1e665468798953b 0x18d4546c2cf0b89)) (q (w 0x8fc1218384953f 0x4400781389543 0x2a962da824e9547 0x1d6a553c9c307cd) (w 0x15d4312897b92f6 0x2aae29684b89553 0x280a556c6c70461 0x12f2512c2b5144a))))) (q (q (q (q (w 0x124a557c12d0902 0x17e41db8ab1922e 0xca419a824e9567 0x2ad634f81468653) (w 0x2ade1db85f90925 0x90c15b821105a9 0x17c03082f89573 0x2af60fe82dc9577)) (q (w 0xf8a55fca1d07c5 0x1e0c3b74ac19192 0x2b163b585c49587 0xb62563c05502b9) (w 0x2b26073815f005e 0x170a565c5231171 0x1e0c3ad4acd9186 0x1e0e4a8856e8eb7))) (q (q (w 0x12aa54fc607153d 0x23843f44acf8e6e 0x124a470c835107e 0x2b4e2378ad1876e) (w 0x169c56ac3c70af9 0x2aa256cc21515af 0x1ff2554c3b70b26 0x2b6e44c88ad0a46)) (q (w 0x2b7625e857b05f1 0x1dcc3ae4adf824e 0x57401681588ebb 0x2b8e07182dc95c3) (w 0x171c387cac30e1d 0x2b0e03b846107ce 0xb72144c0910511 0x87c17a4ae58666)))) (q (q (q (w 0x265e4cb88ba95cf 0xb72574c37105e9 0x88a016c02d005e 0xbce14082f300ba) (w 0x2b2a12fc27b04bd 0x180c0868523132e 0x2bae07584a0932f 0x2bb631188f90b8d)) (q (w 0xb524efc9df0919 0xecc1f34aef8bda 0x2bce23083e695e3 0x3257ac47915d5) (w 0x181c57643838706 0x2be603b83e695ef 0x1f1257dc22105f1 0xa7c3dd4afd853e))) (q (q (w 0x2c062ff8a8e95ff 0xdda581c3050709 0xa0417c437786fa 0x2c0c582c2b5116a) (w 0x289c16c4b03916a 0x44007813a944f 0x1e8c39c84b4960f 0x2c2e51783e29613)) (q (w 0x242255ec3131579 0x57a586c5f30b26 0x1c0c3804b0f8ac2 0xbec14181aa8e03) (w 0x11842e3428386f6 0x2c4e1bb88b49623 0xb5c58287591605 0xa7c3d34759856a)))))) (q (q (q (q (q (w 0x2c5e1b888b4962b 0x1ee258cc29f0f85 0x87c1934b1b853e 0x15402d809e963b) (w 0x2c7e1be8ae680b7 0x2b9a590c05d05e9 0x17d45544b2386f6 0x2c960fe89be9553)) (q (w 0x12fa593c4610f4d 0xc42504b298af6 0x2aa63038aa89657 0x22da356c7030d59) (w 0x181c54749839306 0x2a3c1aa8958951f 0x2cbe08f8918965b 0x43442a4b31856a))) (q (q (w 0xae409d4b338ffa 0x148c45b4b35856a 0xcc1318210966f 0xbce0fb82f29673) (w 0xafa59cc1f51671 0x163c30c42bf83f2 0xf561d683d48c33 0xf0a242c3af0909)) (q (w 0xeac1e243c38756 0x88e0fb8222878b 0x168a2dcc58b0b71 0x16242d245a38b12) (w 0x8460fa82108b13 0x83a109c1f50425 0xc3c05c420f83ea 0x97e0fa825e8173)))) (q (q (q (w 0x86a259c0e30965 0xe941e6421b83de 0x16962c185b0879b 0xce22d8c5fd1415) (w 0x76c53f43399016 0x24b6300892c9417 0x293a53fc5fb1399 0x17fc5474a4f821a)) (q (w 0x2cde2ff8b36951f 0x1b7a46fc60111bd 0x92c55c46df8bf6 0x19b62f9866c9573) (w 0x269221ac5210869 0x17d44f049a58c02 0x2b0e14f8ac293c3 0xd9a596c5ff1659))) (q (q (w 0x198400643678556 0x196632c800c8cc3 0x8f2006c65f0019 0x1b2c11e465f8d92) (w 0x8f6367823c8d93 0xfd2365c71707e9 0x1c741fa46cf8e32 0x1c6638f83f48e2f)) (q (w 0x10f21fac72107e9 0x1cf4263443d8e46 0x1c763bd85e4898f 0x179238fc77f0bc9) (w 0x1e2430845e58efa 0x1aa63cd86a88c23 0x1c7221ec79b0879 0x1dcc33f471d8f1e))))) (q (q (q (q (w 0x1a063a986808cff 0x1aaa34ec7530d39 0x1c0c34146ab8ea6 0x197e3c2865e8d07) (w 0x1962365c7850d95 0x1e1c36446598f0e 0x1b3e3c386ce8d93 0x1ada343c7810d0d)) (q (w 0x1e0438346b78f02 0x363b2800c8e07 0x1c5a11ec7650479 0x1d1c33e47078eca) (w 0x1a2e3a3868a8cfb 0x1982352c7470d49 0x1d1c38c46618e8e 0x1a9e37a86a68e2f))) (q (q (w 0x1aca35dc6f50d75 0x21f401046b38dea 0xffe1ff80208deb 0x821d7c3af0041) (w 0x203c01043ab8756 0x1c8643d80208e33 0x821d0c3a10041 0xec401043ad875a)) (q (w 0xfe61fc80208763 0x82202c4050041 0x216c010472390da 0x1d1e44080208e7b) (w 0x823a9c8850041 0x2124010476590e2 0x1dee3ea80208ee7 0x823bec8750041)))) (q (q (q (w 0x1edc010477f906a 0x7e00f84088043 0x10223c0c8130811 0x6c2044015802a) (w 0x102641287808037 0x2e237ac8250de9 0x7ac38c40b983f2 0x1c8641187208e33)) (q (w 0xec21d0c8110741 0x205c39143b183f6 0x1cf6405873c8e47 0x1d4a3a3c8290e8d) (w 0x206c3b24753905a 0x1dce40387728ecb 0x1df23bdc7cb0ef5 0x200c3bf477d903e))) (q (q (w 0x863d680208eff 0x10d23c0c9d505f5 0x17ec4c844358bfe 0x1e1e0dc89108f0b) (w 0x2a521b3c5d706cd 0x46439e4789840a 0x8142ba478f8246 0x81449582c68f37)) (q (w 0x289c01782108f5b 0x23043d647b785b2 0x15c23d6c5fb1292 0xe542ec86f91182) (w 0x17ec102859313de 0x48c08c83aa8fab 0x1d6c54982c6900f 0x18943cb8791141a)))))))) (q (q (q (q (q (q (q (w 0x203e2fb82050b26 0x204e1a6810d05d5 0xbaa41ac5f3130d 0x216e3d288498dd6) (w 0x2c42436c37705ed 0x196a438c2a10b26 0x12bc25684770796 0xd541a6885690eb)) (q (w 0x21f623e83aa90f7 0x1dfa440c8df1175 0x171a442c1230232 0x118c11b89119362) (w 0x15c2495c29f00e6 0x176436d89878eba 0x8142fd880f058e 0xc743ea49918b26))) (q (q (w 0x17744c847d5853a 0x6fc4f4480f901e 0x275607b84bc9323 0xa1613d8285013d) (w 0xadc4f7c03705a9 0x11742e34a959572 0xe54588c6fd0e4e 0x63259dc29d0b26)) (q (w 0x188a59ec2dd1672 0x230446885710bb2 0x11c44d54b3f8be6 0x11741f34b4188e6) (w 0x223c1db80791687 0x53c51d843a968b 0x283e50783e6968f 0x1d542b686c7046d)))) (q (q (q (w 0x6fc4c88a0f142a 0x2d2622e8079053a 0x177c16e81fd0ae5 0x17e421d848d017e) (w 0x8425a5c91b1182 0x2a5416b426584ca 0xa8c1274a95856e 0x3e432d42a3854a)) (q (w 0x2d3e2878966969b 0x2d4622a845b07e9 0xb6c2d185e90c5d 0x63459c8085010e) (w 0x2d562f384bc96a7 0x24d62ab89350b8d 0x2d5e0a682e30469 0x2d662e286330aa9))) (q (q (w 0x170a5adc29d0729 0x8ba5aec5810b06 0x2f25afc1ef03da 0x59c15c84810256) (w 0x1a7c5ab40bd81b6 0x2a541514b578d8e 0x1d543bb8b5896c3 0x454006868e96b3)) (q (w 0x8d406480c3009a 0x2d7c34f814f029a 0x16544d541158d8e 0xe0a4d5c5a9040e) (w 0x53406480c30202 0x30c0a44b63829e 0x19c1c14b6581f2 0x2d965b28b6300da))))) (q (q (q (q (w 0x155426f851707e9 0xbaa5b3cb510aae 0x2dae07c8b698566 0x4cc5b6c36f05ed) (w 0x15a438e4b6f856a 0x2dc626c848c8ad3 0x2dce26c850f0aa1 0xad405f81fd05b5)) (q (w 0xea442384930ae6 0x2d9a5bac3a70746 0x8f43774b6796e6 0x343444325864a) (w 0x9c0698101001b 0x53c0a6823716d6 0x1b1c34f86eb16ae 0x1bbe01d83c28d13))) (q (q (w 0x2dde1af851b0c79 0x2de606f80f30741 0x127a5bdc70f07cd 0x7c39e4b7d81e6) (w 0x171a5bfc0150036 0x11741f382370ada 0x17741744b8180f2 0x183c26f893a9707)) (q (w 0x18f431c854d0b52 0xedc1f34b85969e 0x8641764b8780f2 0x2e2e1b7839e9713) (w 0x18e222dc45b0aad 0x7cc2b8435b86b6 0x4045a64b8d83da 0x2e3e09987ec969b)))) (q (q (q (w 0x2e460f081cd0f51 0x65a5c9c0fd05d5 0x23b446e4b958d5a 0x23763aa87490dd6) (w 0x21542c984e113b1 0x164c2b749d99096 0xe8c1d4887f172f 0x2e6e27085569733)) (q (w 0x16042c386251149 0x2e7e3038834973b 0x1bb41914ba1911e 0xd9411e86f08647) (w 0xd41e143658602 0x3c40c684a30842 0x2e8e2c386228ddb 0x189a5d2c53b097d))) (q (q (w 0x9c431b4ba78c16 0xe8c2464ba984de 0x2d941fa4bab874e 0x2eb605f814e96cb) (w 0x2ea25d7c13f0875 0x2e0e137826d1706 0xb5a5d4c0290ae9 0xdec1444bb1856a)) (q (w 0xe941d1872c8513 0x2ed62c285709767 0x2e8a137c26f05d1 0x7b41194ba38b02) (w 0xc5c5d34bb783de 0x2ee65098622974f 0x34a5ddc59f081a 0x81c5d4400d801a)))))) (q (q (q (q (q (w 0x104c20b85749753 0x1d0c06184ea977b 0x2efe38d87070cb6 0x18d25e0c3cd07c9) (w 0x2f025e1c5870b06 0xe3a5e2c3830e12 0x1e41f24bc78626 0x155421686349793)) (q (w 0x16045da4bcb8a2e 0x168412a8624976b 0x284e509862484ab 0x325e6c45107c9) (w 0x10bc2aa4bcf8156 0x2f4e01d83aa97a3 0x2f5618b8347071d 0x9562d089bd04a9))) (q (q (w 0x8da523c067148d 0x2f3a5ebc20700da 0x8d40a6814f009a 0x290411b4bd996be) (w 0x7843764bdb829e 0x11e407884a297bb 0x2f861a1863897bf 0x2f625e9c1f517a5)) (q (w 0x2f6634f86c717ae 0x12fa5f1c13305f9 0x21945bf4be58a16 0x1034208866696ff) (w 0x10461e38be4881b 0x19643648217108d 0x16042c2856e97cb 0x2fa6307863697cf)))) (q (q (q (w 0x2fae2a888b10299 0x2fb614682930da1 0x7c00a801b0ec9 0x267c1f34bef912e) (w 0x264c11a499f8aaa 0x85c1a58bf18726 0x26864d0855697e7 0xe3a5fac4710919)) (q (w 0x53a5fbc6990df6 0x174431d4bf99492 0xe4c4ab863b8c7a 0xbac2ee892c8c7b) (w 0xf9a4abc8cd11da 0x2ec25fdc69b0e22 0xf325fec33301e2 0x1c6c34f8703148e))) (q (q (w 0x283c2ab83b50eaa 0x143c28b80791342 0x12c1dd8bc49343 0x66c5b583e707ca) (w 0x1a6c35488cd0e22 0xd7c07e814d0d2a 0x15ba025c60100f2 0x1b944674bff92f6)) (q (w 0xc2454a46578cae 0x10741e143098c32 0x37c600c49f0942 0x146c4564c038022) (w 0x8445014c058ffa 0x2f1a603c9d7067a 0x1c8c34c8a250df6 0x3dc09a812d029a))))) (q (q (q (q (w 0x280c5128210978f 0x22d45818aa11813 0x302e00a83c29607 0x303624f84a1083a) (w 0x1c5a484c909071d 0x2fca607c5170a1e 0x143c38d428d851a 0x2f440cd4bf38a2e)) (q (w 0x1a5434c86a90e9a 0x2dc25e8c0fd029a 0x1c241e64b7188e2 0x2edc51085729823) (w 0x1cb2609c1ed03e6 0x18da60ac72b0e22 0x135c4fc4c178c02 0x27e623c849d0942))) (q (q (w 0x180446688ed1309 0x27561e389d4930b 0x306629b853b16fd 0x53434d87111411) (w 0x12e425d83c701ee 0x29040a64c1b88f2 0x3dc60ec2351483 0xad417a88b5042a)) (q (w 0x2fc410a82f8983f 0xad460f8343178e 0x306c5e3c84b053a 0x1a644fd82f89843) (w 0xe4c5f886fb042a 0xe541898b749847 0x1c0408a891b1182 0x17e45c387150e1a)))) (q (q (q (w 0x2dd614e845d022b 0x1a7c1c981930299 0x2e1c4cf87150e02 0x2dd422e829d076e) (w 0xb5a0c9c0791842 0x3dc05f8b050672 0x1c5434f814d029e 0xad460d885d170e)) (q (w 0x1e40c9884508ba 0x27e41d9899e8327 0x26fa4fcc45d0673 0x27e45e34b7581e6) (w 0x2f1c4fc885c978f 0x11744cf4bc780f2 0x142c03c8bc7076e 0x164c2e341938326))) (q (q (w 0x2d5c3238777111e 0x26743938b80978f 0x2e0637d86fd135e 0xe4c1a78bc71121) (w 0x2f1e22e829d1702 0x1c54610cb570725 0x117414e8b871702 0x24325e3cc1b178e)) (q (w 0x21645078b6709c2 0xf9c388874f10c6 0x1c5434f8b6308ba 0x21741db845d07ce) (w 0x306c5e3880910b2 0x30825b1c19300f2 0xa742aa87550e02 0x1174285833896cf))))))) (q (q (q (q (q (q (w 0x2f1e1db899e8673 0x11745b3833910ba 0x64c03c8b630a16 0xce622486448327) (w 0x1542224c43f08d1 0x23045584b6389c2 0x2fc0a786971236 0x17e45018bb103fa)) (q (w 0x7e40fa82d49563 0x30862f482d896cf 0x262c27083b7141d 0x243422e80791836) (w 0x1c141e64a0f870e 0x3dc1e384c0984b 0xb5c0a683e30bde 0x2d2c05f86970e1a))) (q (q (w 0x64a613c3b7168e 0x1e460d4a0f941e 0x30a645885549837 0x2fc28d8c2b829e) (w 0x2ec65b78bb10fe6 0x1a262e386890eed 0x1fcc28d8bd10095 0x181c4d088d48097)) (q (w 0xf4c25f49a18be6 0xdac10687230262 0x2f464468817017a 0x7841cf83430096) (w 0x1804344828b1636 0x1e41608bb11096 0x164c22e886b102a 0x12e199864f111e)))) (q (q (q (w 0x309c55884e110a9 0x1a7c5b24ab1876e 0x2d144cf87150a2e 0x137c452887f08ba) (w 0x309c60984d909c2 0x2ac403c83b70bf2 0x306c025833300f2 0x12e0c98a0f0c9e)) (q (w 0x135c0c9c0f1092d 0x2ac61e984bc941f 0x1e44fc4b658262 0x13c00649f98a16) (w 0x1a7c0a6814f0156 0xedc1dd8755102a 0x267c2aa89a30746 0x27e403c82c108ba))) (q (q (w 0x282025c04b0a16 0x20c0188093087e 0x30641e18b7f0972 0x128424b841d09e6) (w 0x199a049c47901e2 0x27e62fc84e10b26 0x27e4433833d1695 0x26ac2b94bb1837e)) (q (w 0x11cc01f86350ade 0x1cf42ea85db0bbe 0x2d4c05f80ed0926 0x2ec426b854709b2) (w 0x27e4433890d067a 0x1c2c48d88c111da 0x17e422e83e70e1a 0x2f4049885d076e))))) (q (q (q (q (w 0x218c3f687b300f2 0x6fc0d6880910b2 0x2b92049c1bd0366 0x125c20e83c30076) (w 0x26ae23c80f10942 0xedc5a5870d170d 0xccc2708bb188ba 0x2f12609c90d1316)) (q (w 0xf9c2e083bb0b52 0x2674393803f16d6 0x1e7c3d087230dd6 0xdac45b820d0f4a) (w 0x212c1cf86010686 0x164c5b780bd16c2 0x21ac44787f30f72 0x6cc0d68815111a))) (q (q (w 0x2d9c03c864f037a 0x2f162a3854b0666 0x18ec12885ab1709 0xe7c300834306d6) (w 0x2344476874f13b2 0x1c442fc8b6f16c2 0x1ff43e1870d0e16 0x229c452887f104e)) (q (w 0x151c5e284e1168a 0x26ac0df8c130a96 0x193c0d681b3037a 0x12c049833316ce) (w 0x2d845e8839e8a97 0x2d9c44687f30f72 0xccc2a58bb10666 0x6b40d981bd1356)))) (q (q (q (w 0x23524ecc04b0126 0x11742f985930c0e 0x27642858bb1111e 0x26ac60983330a96) (w 0x12c0df80930c9e 0x24e460856e8097 0xbaa2a5c5410971 0x255a4d5c6f7119a)) (q (w 0x180446e49578c02 0x2766304862291bb 0x28ca5a2c34f12ad 0x1bdc1c94a338d32) (w 0x17c25b7c34f168a 0x2abc25c83b10c7e 0x2ec61898b3a8c7f 0x2f162a8891d0921))) (q (q (w 0xeba4f7c9ef05ad 0x181c31a4bd18902 0x3066043818c9827 0x1ddc60f8b571099) (w 0x164c1c985c70686 0x226422e829d1702 0x217c03c81bf0c8e 0xcac16b4c1b8096)) (q (w 0x4545ec4c1f81e2 0xe4c1a7835516b2 0x226c22e829d1702 0x21bc16080791836) (w 0x456025885f037e 0x2ce45c0c5ef05b5 0x306e370823297b3 0x1eec1998b611715)))))) (q (q (q (q (q (w 0x6b40d981bd0fea 0x221a5c5c81b112e 0x27a2613c4e117fa 0x2e2c31187950ea2) (w 0x17cc325889b0c0e 0x12c08a8c270b26 0x309e32788989717 0x2e2e02581151716)) (q (w 0xb5c3dd85ef17b9 0x1a2419980f1053e 0x268426b84e1110e 0x2064160807908ba) (w 0x164c08a889510de 0x12c5c5884d0c02 0x268622185b88d13 0x221c5c5c4e10cd9))) (q (q (w 0x17b45778c1f03fa 0x27c02b89a10afa 0x1d94047805b0146 0xdac106808511e2) (w 0xccc5b0839f06e6 0x6cc0de87f50f76 0x192c44d8689035a 0x12c08a881b112e)) (q (w 0xdae0258115184e 0x11441ee84310aa9 0xed42cf856e86e7 0x2eac43546898be6) (w 0x3f41a682ea91e3 0x2d861e384b895df 0x12325eec41f0785 0x22f2616c75f12ba)))) (q (q (q (w 0x66a45ec59f077a 0xf72617c0fd069a 0x1552618c3a50746 0xd341734c338a32) (w 0xc743124c3581fa 0x2bc00a83ac986f 0x127425084f709da 0x12dc1ea4c3980be)) (q (w 0x25b225bc05f088e 0xbe24b6c5930c0e 0x1edc0af4c3b856a 0x30fe285892c987b) (w 0x1252620c7270b89 0x1e44492875b0cca 0x11845bd88709887 0x311603e846a96f7))) (q (q (w 0x2baa53dca7b0ac9 0x1540ad4c478062 0x176c2574c4985f2 0x313648784ae9897) (w 0x8844b44c4f8aa2 0x314e03e815e98a3 0x25a425e4c5581c2 0x118c2e34c57824e)) (q (w 0x316e28a8c4e98b3 0x317615084631429 0x1ec0e8811d02b9 0x17143b8855698bf) (w 0x318e01d821098c3 0x31960ac805302bd 0xec0af839d05b9 0x234c3154c678062))))) (q (q (q (q (w 0x31a6513821091a7 0x183c49d4c6b85b2 0x18ec31c84330b56 0x31b646388ed0956) (w 0x1552637c10d1175 0x27fa638c1b90a2a 0x231c25749ff8bf2 0x38403e815498e7)) (q (w 0x31de23c84bc98eb 0x22d263ccb230271 0x2bea590c2b51642 0x176c6394c7b825e) (w 0x17fc2aa87870e92 0x31f62d4863498e7 0x21d407d81030705 0x10f263fc71b07ea))) (q (q (w 0x231c2d483c9086a 0xb3c2e0443591da 0x10f61d9849c859f 0x75e0eb82a3073d) (w 0xf92640c07515e5 0x231c2584c838e16 0x321e09a8c76990b 0x4d425f85311605)) (q (w 0x124a55dc2b51576 0x11d462746658cca 0x12c2644c4db0a1a 0x1d43da4c8b820a) (w 0x32360d681e3029a 0x1a9636886a502c9 0x522647c34f1105 0x4da648c6dd0d3a)))) (q (q (q (w 0xc744074c9382d6 0x2ece3888bb2992b 0x325e24e8039093d 0x12ec059813d1925) (w 0x1592649c4d1099e 0x31160ef815f188a 0x133c1fd840101c2 0x19a43694c99899a)) (q (w 0x6343da831308be 0xe8c0af802b00fa 0x19a627085f501c2 0xe4c37c891b0919) (w 0x19a40ed87b50536 0xe8c1d385f509c2 0x220c28d8b6e8cd3 0x1b4e0dc8647053a))) (q (q (w 0x6e4369866910fd 0xd7c0cb4669869a 0x233c28d87a50d5a 0x1f44b988328da7) (w 0x6dc38e87b50556 0x233c30386d30f3a 0x17d432588830c02 0x19a442c864f10fe)) (q (w 0x4843f78c9910e6 0x325c4358c930fa6 0x12ec07b80b30742 0x58442383a9074e) (w 0x19a626684cf09a2 0x2eaa4b9c2a91591 0x2f4a5d5c4e10bea 0x324e16e82d70572))))))))) (q (q (q (q (q (q (q (q (w 0x52264cc16b0fdd 0x324c2514c9b837e 0x2de65bc849e993b 0xe9c6458bb30e6d) (w 0x21625d9c603074a 0x323e3288649191e 0x12d25d9cbb310dd 0x32862918c9f91be)) (q (w 0x237a651c0b10741 0x220c652c513069e 0x414327864710b2 0x180c1d283a71916) (w 0xe8c1d28a10994f 0x1cdc654c7111423 0x12c40868c989957 0xe945d58725118e))) (q (q (w 0x328a64cc603074e 0x1334268849f192e 0x2ecc07087d29947 0x18da656c8470cd2) (w 0x1e743c5838d13ee 0xc7438e87790df2 0x181c1d483a70556 0x4340cb49f7869e)) (q (w 0x1ab40b587ef0372 0x2704289834f0e76 0x193c32388591106 0x31144398c9910fe) (w 0x5841d383a5195a 0x133426783fb0802 0x1f4c651886b10de 0x19a642386691766)))) (q (q (q (w 0x134c334816f0741 0x2c220b7c4cf099a 0xe940868a8f0a46 0xe82269c603074e) (w 0x3f43f7466981ce 0xe9c1d288f49613 0x20c048833e91eb 0x1cea048c8791022)) (q (w 0xe94650433f972a 0x12d25cac10d074e 0xcfe1d383a5067e 0x2ece00f80150741) (w 0x15f264cc4450355 0x2c43344ca18b66 0x328e282862e8cd3 0x2c605880ef0741))) (q (q (w 0x1fba424c8490e75 0x144c46f4cad82ce 0xe9c1d281051382 0x11e42828c96995f) (w 0xd3c1d08caf10de 0xcfa657c6471106 0xd3419fc10d0a2a 0x57c0d681c90fde)) (q (w 0x21bc0188cb18c06 0x3a42828497094a 0xe9407b8c9e9967 0x1f4a64fc601074e) (w 0x19344398caf1966 0x27ba657c3a102c2 0x89c5a34cb3867a 0x1a3c08980cb0b62))))) (q (q (q (q (w 0xc6c5c1851b047a 0x2724175860f0aa2 0x1de43a5838f0726 0x1c043758a0d11da) (w 0x123439787251236 0x20341d383a513d6 0xe8c005800710ee 0xaac1a786010752)) (q (w 0x144c64f468f8bfa 0x1f40ab812110de 0x1fbc3e987b501c2 0x6b40dc81bf0382) (w 0xd3c65988330d1e 0x32a4395468f90b2 0x27ae1d183a7091a 0x27361d483a31399))) (q (q (w 0x220a544ca890ec1 0x1a3e3478b838c8e 0x191c44182271395 0x1cbc375869f029e) (w 0x6fc0658493129e 0x253e2fe83a3074e 0x3840c6802b02ad 0x164439385c69397)) (q (w 0xc441c9862f0dfa 0x1ed40b884630542 0x5bc4e581db0392 0xd3c4a787d30742) (w 0x327e42386471106 0xe4c2aa85bf0c75 0x1ce438087490f46 0x2944289873b118e)))) (q (q (q (w 0x146c3558196996b 0x48417587ef0dd2 0x32d44378c9f01ee 0x1f4c1558161074a) (w 0x220c1a78601129e 0x1ed2355c8470c8e 0x6b40e0818d0106 0x253c3e980e10d56)) (q (w 0xe3a355c3a1108e 0x327e1a78a510e62 0x26740ab8065140d 0xe3c43786fb0242) (w 0x191c441834f193e 0x253c3e980e1074a 0x3dc0ab4c9f90d6 0xd3c1c686f712ae))) (q (q (w 0x24404f828b1706 0x7042a387b500fa 0x5dc0b98171193e 0x3843558313060e) (w 0x32cc419894f0fa6 0x21ac1d0868f09ae 0x211c0b78859195e 0x24432688728123)) (q (w 0x5ce016815e8123 0x12e653804b10dd 0xcf40ba81730fa6 0x5ce326887301da) (w 0x12e326804b10e5 0x12c3e981c91679 0x5c419e80ed02e6 0x211c04880b9061e)))))) (q (q (q (q (q (w 0x12e32783a102de 0x2461658a0d0ec1 0x2e625d84470979 0xe9c1d286030961) (w 0x21e405c801e82e7 0x15020bbc0b30176 0xfdc326864702ce 0x5dc05980bb0976)) (q (w 0x1a3e1a78b8282ef 0x191c4418b951959 0xcfa347c68f0c06 0x1a3c437433f8c06) (w 0x5de327885902ee 0x2e4a347ccab1381 0x141424b46ab8556 0x211c0bb804a929f))) (q (q (w 0x1074250404b82de 0x32ac6454177893e 0x180c4abc3a5074e 0x6740af4b8390de) (w 0x28143da419d82b6 0xe8c1d2806500fa 0x28140e087b4940b 0xd3419f4a0580fa)) (q (w 0xcfe0d681c90fde 0x2c40b08a051961 0x211c23c886f0742 0x17dc65485e4940b) (w 0x220c41986070556 0xea41d3864b0966 0x11e443786030bde 0x329e018815e993f)))) (q (q (q (w 0xcfc50284d7094a 0x11e44378c9f10b2 0x12c43f8161108e 0x329a19fc3a10162) (w 0xcfc24f84a102ea 0x15ca19fc3a10162 0x2d22502c6db0eba 0xcfc3e9849f09ae)) (q (w 0x2e0a5a4c8730162 0x1f4c5a48b8388f2 0x2d264398847067e 0x1c74303864b1105) (w 0x322c15585f70e66 0x21bc4f786031066 0x12942f7847902f2 0xea41d383a50942))) (q (q (w 0x1c3446089cc82f3 0x255c1b5872d1066 0x255e2f983a3074a 0x21bc64fc3cf1189) (w 0x32ae30086031106 0xf0400a8b8312ae 0x21e45a4885902f2 0x1f4c1d080b110fe)) (q (w 0x211c0b7804b067e 0x14e425d417990e6 0xcfc62d886e867f 0x3f40d986d31106) (w 0x5643e9433f874e 0x135c0598161067e 0x7c05d8cab093e 0x1fbc24f817702ea))))) (q (q (q (q (w 0x2c40bc80bb02ce 0x21fc0b7884710f2 0x1302058c8730096 0xe3a059c53b079e) (w 0x17d45cc40bb9356 0x21cc5d5872b0eba 0x5620b7c86b10fe 0x6e42a8417583ba)) (q (w 0xcfe14d839282f3 0x2c602580b102dd 0x27da0b7c6071259 0x2c2369c6010bee) (w 0xc4c16b49578c92 0x1c043bc838d0552 0x2e6414e87610eae 0x1b4c41986690be6))) (q (q (w 0x220c3008607069e 0x21fc1d483a712ae 0x2e62334c8470096 0x255e43f86d38be6) (w 0x2d263ce89f79182 0x2c4334865110b1 0x1d7c389872c8163 0x19a61d183a512ae)) (q (w 0x6b422784d70ac9 0x1e4c1c985c70c46 0x23043ae87010eda 0x17cc2c98b990ec2) (w 0x19a43e94b8390fe 0x12d2025c04b0162 0x2d240b740b1820a 0xe9405844b590fe)))) (q (q (q (w 0xd7c35540b1874e 0xaac2fb871e8d57 0x181c30083a9074e 0x273410280909693) (w 0x12e402f84ba8123 0x17d427089ea98b7 0x21cc0ef815c93d7 0x49425f805713d6)) (q (w 0x22e43f74cab90d6 0x23b429785311106 0x2e644f5875710e6 0x32ac285886b0bea) (w 0x11e455849eb90fe 0x19a43e9812513d6 0x168a334c04b108e 0x1414651849d083e))) (q (q (w 0x5c412183070622 0x133c1e984bd0346 0x12c00b847918b6 0xb6c41943118cd2) (w 0x23040a589cd017e 0xf8c38a870d0d3e 0x4943e98079083f 0x17e41d183a501ee)) (q (w 0x1e407e841e93d7 0x107e2fc83a3074a 0x22c0ab81ad0331 0x85c33c806500ee) (w 0x29dc1a68be5046e 0x5d442c831b053a 0x1443b880d07da 0xb1c423800b000e))))))) (q (q (q (q (q (q (w 0x1bac36386ad141a 0x8140488761017e 0x2ae441982ab14fe 0x8444f5841f0fa6) (w 0x90c17f830f060e 0xea41d187ef02e2 0x3c00b8161108e 0xc4443585f90096)) (q (w 0x20cc19e8b3c800b 0x230405f84d7139a 0x1cac386849313fe 0x21cc22e8ca9142e) (w 0x142c0028531033e 0x19a41d183a7074a 0x16188886b0bf2 0x27ac0b882430421))) (q (q (w 0x316c25f85ef0262 0x235a048c00f002e 0x1425f80910262 0x21ac02583d3002e) (w 0x133c62d40058622 0x16025800509a2 0x2e62025c47918b5 0x284438688c10c8e)) (q (w 0x192443940919106 0x18044418091060f 0x1642380050b92 0x1702048c2a11705) (w 0x2602187c56f1186 0x15bc460829d08ba 0x17cc2c983a90746 0x191c42c887f0623)))) (q (q (q (w 0x1924439841f8c96 0xe946548ace899f 0x20ca334c603074e 0x144c33448d79692) (w 0x23b461f8b828cd3 0xd3c4ab8757053a 0x194443f88590c0e 0x220c33488730c9a)) (q (w 0x144378847099e 0x17f40658492800b 0x29fa267c3a3074e 0xea41d18a11143a) (w 0xf7450e8b988cd3 0x25124c0c3a3074a 0x29de23c89eb81ca 0x134626884cd093d))) (q (q (w 0x21ba55cc5911945 0x5ce07b812502e6 0x7960f28333030d 0x2b3e0e78b091919) (w 0x2c261a681b1071d 0x135c05f81e51065 0xe9c4788493099e 0xeba0f2c86b0746)) (q (w 0x7543f74b4988fa 0xe9464588f50fa6 0x11f424f4b99874e 0x21e400d8bb297cb) (w 0x30fe05f81569767 0x2eca2c4c2690b11 0x1352646c5270a5a 0x2eca30ac5290c2a))))) (q (q (q (q (w 0x1592654c5330a56 0x12d2655c4fd03be 0x32ac32888590a16 0x12d632686491106) (w 0x65c18f82750d49 0x2c245ea8c35185e 0x14c43f780fd0362 0x1ab439a80b110de)) (q (w 0x1e943cf87010dd6 0x2164300834f02de 0x1934328888310fe 0x21dc406850b0c92) (w 0x12d43e983f10016 0x78c04381888163 0xc4c15087b509fa 0xd3c0028b090726))) (q (q (w 0x6c442386491106 0x652352c65110b2 0x19e4351808b02ca 0x20341f686c9047a) (w 0xfc4005800710ee 0xc7c4f840078362 0x2c36c80068017 0x18dc2e782b104ee)) (q (w 0x234434c8aef186a 0x1bec35488cd11da 0x6c435286f70df2 0x181c1a7860101fa) (w 0x1924441864d10fe 0x1e423865110b2 0x1fbc27e81cf0ac9 0x2c425a87d3000e)))) (q (q (q (w 0xd3c1754007908e 0x134c65487ee8163 0x2e0a0cacc8d10de 0xd3c0ca83ed853a) (w 0x220c43f88590c0e 0x1c324864d0ca2 0xa741c64007908e 0x61c6478313032b)) (q (w 0x79405f8859159e 0xe9c24385f50926 0x1a7c3808005108e 0xf7c386891b0e2a) (w 0xe941d18007089e 0x235c44141e580f2 0x21ac23d861516f2 0xe941ef871303ca))) (q (q (w 0x13bc00288470746 0x796003844f00f2 0xf7a1f8c47f18b5 0x21bc3018c8b1192) (w 0xe9403c81e507e2 0x113c42383a3074e 0x23c23541e5800e 0x5cc47a87ef0352)) (q (w 0x180c00288c71732 0x1c2c6184173908e 0xfc4437844f02e6 0xe820b9c401000e) (w 0x325c24f81a981b2 0xfb21efc4ed08f6 0x13544418605069e 0x186c00288470c2a)))))) (q (q (q (q (q (w 0x3112002c65110b2 0x1c3448d8493017e 0x1424184051862 0xf7c43585f509de) (w 0x20440f287d302e6 0x1c22783a3074e 0x8542be40058802 0x1c3446086d282e7)) (q (w 0x11943da807707c2 0x113c1d183a51766 0x1600380050c36 0x21fa0f2c91b13fd) (w 0x2e52002c0050c9a 0x14ac44187ef06be 0x21bc5d986030a52 0x211c0028c8d0882))) (q (q (w 0x267437d4005800e 0xfb64fb870c87bf 0x216464786070121 0x19442ad888310fe) (w 0x119c3da86490c9a 0x164238007000a 0x1712003ca1110e5 0xc741634091853a)) (q (w 0x186c1f68c3087e3 0xfb6002887308ba 0x1f4c235c0e302b1 0xe4c41981ad037e) (w 0xd3c1d483a314fe 0x230438a829d0e02 0x21cc22e8c310e1a 0x191c4418847000a)))) (q (q (q (w 0xfb443f864f10b2 0xe3415883248907 0x21dc4068a7f05d6 0x3dc42383a90746) (w 0xa742e385970906 0x23043ba80910b56 0x1c3438987010dd6 0x21641a78c310e2a)) (q (w 0x14439845d0c9e 0x191c44188470c02 0x18ea002c3ed10fe 0x3a40d443ed9226) (w 0x120e07b82ea8353 0x52a25ac0e5092d 0x14542a844d39476 0x14a6075849689ab))) (q (q (w 0x1fba30ac47f0975 0x3122351c8730a2a 0x74435146a58246 0x1a3c44146a383d2) (w 0x107e1d383a5083e 0x21fc2c8832f0c5d 0x23c45d5856f09ae 0x21e4408891b1182)) (q (w 0x1a3e43583a90746 0x1b4e2f7857b0979 0x49c17d880d85ee 0x1a3c3864847800a) (w 0xa0456f85e71422 0x211c2fc800505e2 0xa0620f886f10d6 0xbe415a86691065))))) (q (q (q (q (w 0x21bc00281270502 0x3942504281883e 0x107c43784790cd3 0x38c3ac42818502) (w 0x1e4c41a831d1066 0x216430389570eba 0x49c32486511106 0x193443f88791022)) (q (w 0x1a3e002828110e6 0x47c0ea846b1065 0x2a3c41a87ef063a 0x1d5c3ae88ed0f26) (w 0x220c42c860712ae 0x193443f86490ca2 0x21bc002828110e6 0x17bc17b42818d1e))) (q (q (w 0x211e07582d88d1f 0x21de018803902b5 0x235e02a805718ad 0xf12478c3fb0a81) (w 0xc4443948f590ee 0x220c325864910b2 0x135c25a886f0bfe 0x164c2f985d10c46)) (q (w 0x6a423e81768623 0x1411083c30742 0x145425549138502 0x21ba4f8c3a7074a) (w 0x1fbc4f886430976 0x220c324837f10e6 0xbe415487790c0e 0xc44489896905f6)))) (q (q (q (w 0x1d5c3ae88c70f26 0xea41d3887712ae 0x17cc30d8281000a 0xa0443b89128623) (w 0xdfc4b489ea86ff 0xc46188887f000a 0xf8c35180770f69 0x1d7c4638713095a)) (q (w 0x20cc2fd89cd0eae 0x6a401889bf02be 0x464403886f17a6 0xc4407b81270246) (w 0x141d18811074a 0x151418341a98502 0x17242ff848d1106 0xe9c1d284b1095a))) (q (q (w 0xc1e0d4886b0746 0x3dc0d488f50501 0x1c4c4ae8c31060e 0xc463268956860f) (w 0xc1c3af841f10e6 0x23041888006860f 0xc1c39b87110e66 0x21bc09388f4800f)) (q (w 0x140d48281000e 0x6a63218540800f 0x86a140c1ad02b9 0x7c39143078d6e) (w 0xc46446801b002a 0xdfe06b80e70e45 0x12fc25d83d317a1 0x35407087228753)))))))) (q (q (q (q (q (q (q (w 0x13f40438184883f 0x9fe13f85b88d47 0x1ed61ac835d1275 0xad43f7c0f105b1) (w 0x7040dc87a891eb 0x173c2e482ea9227 0x31406683828b9f 0x6c00f877a92af)) (q (w 0x29d24e6c7df002a 0x238c17549f7815e 0x231c46681050c06 0x117c0db85549423) (w 0x29d60738a269477 0x18aa567c127097d 0x252419082c704b6 0x1b845af425b91a2))) (q (q (w 0x2b7e415829d138a 0x2bbe0f881ef0c92 0xfc60f681f107e1 0x56457080d50e31) (w 0x45c62a87189613 0x22ea584cc5f1612 0x2e0e3748b798e72 0x17fc2898b790e3d)) (q (w 0x1c7e0f981f108de 0x49c3f289db1009 0x2de60f881ef0242 0x6dc14f89b513f9) (w 0x46438c807d0f56 0x7c40f789db100a 0x144c029806503da 0x8b24dacb791032)))) (q (q (q (w 0xbb43738a3f053e 0x2c2408f87ab100a 0x20642ff89b50fca 0x57c07b806516f2) (w 0x7c40f781dd02b2 0x20ac40e882703da 0x26d632586510c9e 0x2fc2584c9f307cd)) (q (w 0x7bc0e887e506aa 0x2d625bcc065035a 0x7bc1168bf10d8e 0x2de43d5846303da) (w 0xa740328159035a 0x26d440480bf02b6 0x10640404b79817e 0x1a043bb809b0b8e))) (q (q (w 0x8ec00186c50d8e 0x1a1c18e80ce8477 0x8ec37e8677072a 0x1eac231822d147e) (w 0x7bc0ac81ad03b6 0x2fc0f680090006 0xa740328827027a 0x191c05f89b51012)) (q (w 0x2fc0ad8b791056 0x260ef81588007 0xe05f8003103a 0x2cb40da807d0f55) (w 0x46440c87e50e32 0x2bbc4028127023e 0x8ee02986491056 0xbb43738a3f0459))))) (q (q (q (q (w 0x48440288190c06 0x7b40f881ef023e 0x1a4220cc06501ee 0x31c2340ca4f069a) (w 0x1eac231822d0d82 0x201408c871900fa 0x1940f681ef0d02 0x10643f281b900a6)) (q (w 0x20141a68bf08d0f 0x6e43438819024e 0x1940f7823b103a 0x201211dc4190fca) (w 0x1a1c5b78819024e 0x20ac40e851b0372 0x8ec41386470c9a 0xa7407b84190fca))) (q (q (w 0xfc211dc9b51012 0x7240af43f18bee 0x1eaa343c23b0833 0x2d7a348c1db0542) (w 0xd5414e83931326 0xe524c9c6471056 0xc744a486f90d22 0x6b44c9882707e2)) (q (w 0x1a1c3f2823b02be 0x264a1f8c9b51012 0x2024326881d0372 0x264e34387e5136a) (w 0x23344f6c6f713d9 0x49c402834d05ce 0x3dc4da880903de 0x1a02527c6870fca)))) (q (q (q (w 0x1a060d681ef0d22 0x201415a8bb105ad 0x293c40c81ad0d02 0x1a1c3f289b51012) (w 0x264c41383f11002 0x77c40e43f1835a 0x7943a543f187e2 0x8ec1f8815e83cb)) (q (w 0x1c62001c0bf0006 0x8ee51282d7015e 0xe121f8c23f180d 0x1c640978387152a) (w 0x289415a82d7015e 0x7ac41083f1065a 0x193c40446818c62 0x1c62340c6810d0f))) (q (q (w 0xcb451282d701b6 0xad40f5882107e2 0x20ac34082f90442 0x26b21f8c647056a) (w 0x275c38c4681843e 0xbd459086808d23 0x1a061f88821056a 0x2c8434080af0d21)) (q (w 0x1c621f8c3f1116a 0x6c43f2812f01da 0x246c5684681815e 0x206423781490d2e) (w 0x205438c85f5026a 0xfc441380f101da 0x1a0405780bf01ee 0x1a465fb81488d03)))))) (q (q (q (q (q (w 0x164c41a897b1719 0x192441586070be6 0xb5c18983f1104e 0x6fc59d4993856a) (w 0xb5c1898993103a 0x1a041f88827056a 0x20840f58b1c8d03 0x17411d86811012)) (q (w 0x3c440a423b856a 0x1c7e303871f1327 0x1c7c4d6c6511039 0x1c6409a85f31032) (w 0xc9c51282d7015e 0xbd4574836d1056 0xad441081eb0476 0x202407b83f1104e))) (q (q (w 0x7ac195423b8d02 0x1a0611d8b051042 0x2fc03c8a97176d 0x1c64131805a8e3f) (w 0xdd406d824f04be 0x6c40dd87e50f56 0x1c7c41081eb035a 0xb5c51282d505f2)) (q (w 0x22d458282b50d02 0x2d8c4c942638476 0x146c5c6875f0ea2 0x194440e85930366) (w 0x20ac1b787e505ae 0x98c40485f3162e 0xad4340823b116a 0x15c211dc3f1104e)))) (q (q (q (w 0x98e46085f30b26 0x7cc0f68c710e96 0x29d41d442d588ba 0x49c45a8b130c86) (w 0x1f2415a882103d6 0xb5440c41eb8476 0x209c325880903d6 0x1f2459887e507e2)) (q (w 0x192440e41eb8476 0x28845c641eb83d6 0xa742f9859316be 0x209c328880905ab) (w 0x12cc329468187e2 0x8ec3e481eb0d02 0x188a0f5c2b507e2 0x8ee2c98b8d12f6))) (q (q (w 0x15ca1f8c1270979 0x24a425744b3876e 0x1c66039814e8d03 0x2d7a38fc8d702b9) (w 0x17bc16c47ab853a 0x1644189862e9043 0x191c56f88089253 0x20140f881ef0c9e)) (q (w 0x180c08a497b83d6 0x20ac3258649103a 0x4560f588050c02 0x135c27085291029) (w 0x207408a87c90476 0x17244bd88270c92 0x20ac30188190ba2 0x4560f588050c02))))) (q (q (q (q (w 0x25ec16ac2d5104d 0x2022527c8091327 0x8ea54bc9930c96 0x2b4630385f509c2) (w 0x25ec4138a971056 0x8ee2f9823a95bf 0x181c56f8815141e 0x25ec4138a971056)) (q (w 0x264e4c98809135a 0x28fc54bc079176d 0x7b413186e295bf 0x3dc4814ae983e6) (w 0x4343f281050f92 0x7c40f7811505da 0x264c40c81eb100a 0x8cc13186be822b))) (q (q (w 0x7bc574811500ca 0x25ec41381f303da 0x144c31a4115949e 0x164c5c641eb8c0e) (w 0x1f9601883c284c7 0x2016250815f02ee 0x2e324bdc5a70b81 0x20042fb823b0c42)) (q (w 0x25240f682c7022a 0x45440085f71182 0x17dc131499383e2 0x1352131c1151002) (w 0x187c5c644d58366 0x17dc0f681f1058e 0x252446081151002 0x11b424f461f9326)))) (q (q (q (w 0x181c11d877909ae 0x202432580e51056 0x7bc1318a1f0eae 0x20042fb81f303e2) (w 0x205430f86bf022a 0x8ec54b87c88477 0x2b4411dc61f0d7e 0x7b40f882cc8c3f)) (q (w 0xb3608a88010bee 0x26b4325861f1055 0x1de43c588348c3f 0x7c4324882b0c0e) (w 0x45440085f703e6 0x138400182cc9327 0xc742378993103a 0x187c40481151002))) (q (q (w 0x18745c642cd8476 0x1de43ae895d0922 0x28a436a86db0dba 0x32c2fb81f303e2) (w 0x1f2423781151002 0x168a11dc23b059a 0x1552166c42304d2 0x137c22d461d8386)) (q (w 0x187e4a889fe88b7 0x1f223bcca3f0f55 0x7c451482cb0006 0x45440085fd03da) (w 0x1b6c51f8b5e8f57 0x193c404829d0f56 0x128a4c9c23b104e 0x141465189ad8bce))))))) (q (q (q (q (q (q (w 0xecc2c88313017e 0x15cc2b882c70596 0x7cc0f681f10bf6 0x1d5450681151002) (w 0x2a1a0f9c74b1182 0x17ec1654a29817e 0x2d7c35f8949149f 0x193c4048003053a)) (q (w 0x45440081ed03e2 0x1552001c23b104e 0x7cc2898a8788ba 0x8ec4138993102a) (w 0x191c41541f3837e 0x1f2411d882703e6 0x193440e40038006 0x1a1c11d88270006))) (q (q (w 0x13aa001c23b104e 0x192c41541f3881e 0x209a11dc0030bfe 0x20040f786c30c8e) (w 0x20ac11d8809022a 0x1282001c0030bfe 0x2c2454b41ef817e 0x13e440e845d00f2)) (q (w 0x2fc250849f0766 0x293c001881908f2 0x45440081ed03e2 0x7b65ac8392822b) (w 0x45608a8adf0db5 0x20620f8c4d7192d 0x4543e4800314ee 0x1d74131400385aa)))) (q (q (q (w 0x3944da423b8db6 0x4543e480031012 0x4563bc86da8007 0x2024327823b104d) (w 0x1eac40a4115822a 0xf0a001c1150006 0x1c3e941158842 0x8ee2118588800f)) (q (w 0xdfa131c4cf000d 0x78c35142d581d6 0x133e3008b7686ff 0x1e6a2c4c6031025) (w 0x6c461746878bf6 0x1b0e3018c8a8d47 0x199a3bcc34f1309 0x17e420646678bf2))) (q (q (w 0xe601c8c66881b 0x284a3c4c5fb0f11 0x17cc5dd479b8be6 0x94e12982548f57) (w 0x1a0212ac5210869 0x144c63944358bfe 0x1f263288aba8d03 0x7aa3e9c47d1805)) (q (w 0x103c20641eb8bfe 0x1eae20787aa881b 0x952129c5f304a5 0x137c1fa425588a6) (w 0x1e44d4480189b2 0x204e5c788449013 0x2a0a166c2cd0319 0x17d41db848d12ba))))) (q (q (q (q (w 0x82c165481588de 0x2076553848c9033 0x277a413c46f076e 0x17d42ec85df0ad6) (w 0x124c4ab88008ad7 0x20ae00185fd13fe 0x26162fd8a050595 0x236e0a488db1175)) (q (w 0xba24c9c0e70f1d 0xeba4d4c3010606 0x57c0ac8ac900a6 0x164c46949b58bde) (w 0x4140a548d388ba 0x22b459887fc93bf 0x281642087e110aa 0x1d2a509c0fb095d))) (q (q (w 0x293e2c989e9167e 0x2a5e092811b0ea5 0x149636787450a49 0x17341da85950add) (w 0x2c341ca47458bbe 0x13944c6848c954f 0x16924c6c8d11236 0x1a140674abb84ee)) (q (w 0x314a067c0030caa 0x35c0ac4ad181ce 0x31a44234adf8236 0x145444d4ae981d6) (w 0x144c3ff4aef8a36 0x1912577caef0fea 0x26f441a45b58b6a 0x15f42c58aa4937b)))) (q (q (q (w 0x42408780ce954b 0x13fc3174b09820a 0x9b413b85c4961b 0x176c2ea8c7c962f) (w 0x1e264608788963b 0x180415589ab0719 0x13408949ab869e 0x12fa089c2eb05d2)) (q (w 0x12fa030c05d00c2 0x18ea5afc05300ae 0x165c49d4a8d951a 0xc2b98571082a) (w 0x183428e8634882b 0x1474290893a96c7 0x1c041c64b778006 0x525c6c79716f3))) (q (q (w 0x5325c7c46708ca 0x15425cac0ff0362 0x2e125ccc555081e 0xc32a4b858006) (w 0x196600186588cab 0xe0a5a0c0031681 0xc32d43838006 0x198600186608cb7)) (q (w 0x123a368c0030da1 0xc366448f8006 0x197e001865e8d9b 0x8f2364c0030d91) (w 0xc43a423d8006 0x24ee001893a90eb 0xc925d5c00317d9 0xc5df43258006)))))) (q (q (q (q (q (w 0x36001800c9763 0xd925d9c003179d 0xc5a643658006 0x2ede0018c6c969b) (w 0x1ed25ddc00318fd 0xc4ab47b58006 0x255e2eb8a388007 0x28e649d83b50add)) (q (w 0x172c4ab81b913cd 0x2efe1aa851b0c72 0x6625e7c7070e85 0xc0b28197008e) (w 0x1a9c39f81f3018a 0x2e6421683f50d96 0x1aa42c185510aaa 0x11e37f87510dee))) (q (q (w 0x65a0b2c6610da1 0x662056c0ab015a 0x135c24b408b8116 0x98c2a8886f10d6) (w 0x231c48d875113e2 0x1bdc37c86ff008e 0x183c5df80bf071e 0x6e445b8b4f0c72)) (q (w 0x11e28d83550c76 0x6e40ccc20513c9 0x172428d835512ae 0x117c3e14047808e) (w 0x1e94380838e83e7 0x11e0dc8355008e 0xdc01981710315 0x117454640338022)))) (q (q (q (w 0x172622e85c484c7 0x236a353c5130c75 0x1df24f8c603020a 0x227c00f80150036) (w 0x2f461c183f4977f 0x2f4e28384f51399 0xe3c1ca83451755 0x2fb61e483dc97ab)) (q (w 0x4b425d4bf788a2 0x67c0c64c038902 0x814165418b8316 0x9a4133818c833f) (w 0x9a655f856e84cf 0x2afe0928b5f02ad 0x1cfe365873f09cd 0x33a088c6590221))) (q (q (w 0x8145c54c078156 0x2b5610a8ad4985f 0xbaa618c36b177d 0x31161558603020a) (w 0x162c5e48ad51531 0xc6449d4ad58b1a 0x312602b83d49793 0xbaa629c205046d)) (q (w 0x2baa53ec23714fa 0x319416b8c930bde 0x38c3ef4c5b81d6 0x2056303881498cf) (w 0x31b60ae80af02bd 0x1bd2639c0cb0295 0x31b6636815d024a 0x31b263ec69f0295))))) (q (q (q (q (w 0x15c263fc15f01d2 0x1dc5564a899512 0x1b1c4ce8ad4955b 0x2b562e387770ede) (w 0x85410288af05e9 0x227a457c235046e 0x263c1634c8b8ca2 0x17ec10282ab046e)) (q (w 0x2bc603c8af0991b 0x39425287e502bd 0x235426b84e1111a 0xff42f985930c0e) (w 0x32a608484ae991f 0x32ae06b811702b1 0x2b1a656c05d0445 0xc4c16d4ac780ba))) (q (q (w 0x2dbe0828b6e995f 0x2ba2658c513037e 0xf1c50b4cb3856a 0x20fc63382dc996b) (w 0x11e464b4c67837e 0x32e64b484ba996f 0x1fec455853d0c89 0x163c1a1834d069e)) (q (w 0x9742b8458f8b16 0x248c1c6425d84b2 0x32ee07182d89247 0x32f60df807917e1) (w 0x251a65fc31f1275 0x6fc1c94cc1837e 0x331606a86f49987 0x188a663c0f10949)))) (q (q (q (w 0x8da664c60909ba 0x123c3b44ccb80f2 0x333e1618394999b 0x1ae2335c4e10cd5) (w 0xeec1f34cd18cc2 0x231c12a899d1776 0x21e42bf878b0f22 0x7746474cd38bfe)) (q (w 0x31b2647c45d0a26 0x2b7c56886f500f6 0x14a44464c6d83ce 0xa7c57b84d709c2) (w 0x1282636cc6d0f82 0x7740728c7f0fca 0x20fc617888d08f2 0xff4647889718da))) (q (q (w 0x193c45385930be6 0x17bc24f47e588ba 0x2822636c0f105ae 0x24ec12a83c90e16) (w 0x31b441f83210632 0x223466988350626 0x135c27084db09c6 0x17fc289833111aa)) (q (w 0x164c2f988790afe 0x31b603c860708ba 0x12e463fc3c71411 0x235459f850b0e1a) (w 0x323e22e85930be6 0x325c669c3c30939 0x223423c8c8f09ae 0xdac41f8205185e)))))))))) (w 0x1f943ef8c6d112e 0xff432588ab0c0e 0x1f96645864f114e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,548888),(4,123705327009940),(5,14020088513050674995245),(6,25389877416323669033009156),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(22,103366240837765),(25,66498963705999737574637701),(28,887315241612025989),(35,4685909879624235917343),(37,122060220833927),(45,6494006103054195196039),(48,122060220457095),(69,389327891109150983242244042177918917541894),(72,202317522141249),(73,1878064823536468036),(82,67707446749695258907492488),(86,86441664369572614550757395),(88,93696437024588977114857494),(89,968389382498410646),(91,1058463574404776087),(92,118211594543254),(93,292173496603584993957834391574),(94,118209647992979),(103,19949194593122984313012228),(136,163424406791147737239764647940),(137,51513223638715148703515830934464299026),(138,13221601412),(178,262463237744553761983627837444),(183,14093884498192558989367),(185,130857051930663),(186,106113140965524),(187,117112082899092),(188,12986944728738600329247),(197,8228238752157246062732),(201,120960709206197),(202,175926223028284),(204,35061247124809994111172640),(206,716157563171930248),(207,1387172460461703188),(212,8265145767599376162974),(235,579414276066963901515499298961),(242,194069977014354),(245,14093884498193632993367),(246,1069676912694047615717728452640),(247,117112082825237),(248,117112082309213),(249,1134986279256858705),(262,12148121733),(263,12081004709),(264,11544076420),(265,12080947332),(269,1324087980348203014),(273,100067236438150),(285,16913375373),(286,1806001728584532012),(297,1711563579859542061),(298,227057674674255),(301,126035128903311656718057517),(302,1603345245595476013),(303,1053947328648847525),(305,4685968444013859553328),(306,15906152580),(307,1067474069577007252),(308,4280131067741139927048),(311,93696104699460627078701094),(319,139654017433777),(320,84122706968609),(321,8191178623676855869590),(322,7047444454062500708488),(324,71937838568131166416920721),(326,292764215503224840),(337,8633945523490613641361),(351,837769598330101906),(354,1387141674136010772),(358,1067474070583640212),(359,210563859578960),(362,815235655193903188),(371,1396149973036613654),(375,10367592616121956859924),(377,12819161239),(387,1787958741967364102),(388,1144052860663316661),(390,5152281742740121736583994464714894),(391,4280140080439831953476),(392,981901280825409620),(401,14314961665113761153068),(402,37480611392548597437677612),(403,8633945525140149616802),(404,1053948428361777314),(405,1053946228801650850),(406,9335106447525834768546),(407,1139539361270186146),(408,4686022498755199877167),(412,9408965499558397796542),(415,1441187619047473169),(416,9298023808193998979227),(429,115457101795695840444506143),(434,311992928795602618697247981598),(435,7748667831708851914846762539794462),(437,99512312578073),(441,12987985061900917964832),(443,9408893424920318804130),(447,1013422626436186257),(449,1842008532686258180),(456,240188780329896536974230421536),(464,80273342496835),(468,999917325649100932),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(481,13691822212),(482,14228693124),(486,1468220762757849094),(490,117661570228358),(495,2695489),(502,38387453493361538668937248),(504,968389381894627481),(506,15053020595190753755202),(508,923326993851793540),(511,932334193106534532),(514,986377388634980484),(516,119860593524899),(518,229253879308365),(520,118207567093831),(522,59152998834415690269835019083449745444),(524,87421443276936),(527,954847243642388564),(538,115465033918161135642271766),(541,1531274456545656852),(542,120960574963781),(548,123159329734855),(557,1585320400853245984),(565,99516540985494),(577,11437661434119002185778),(578,981902380739747986),(583,1842030525603495980),(587,120960709206164),(598,1540282755446259734),(601,1603345245595672612),(602,120960709206169),(603,14966907031),(611,126941712488478997090025498),(615,14093884489946423025695),(616,120410818699412),(617,1535741218305245192),(618,12986944727638752878617),(658,2555846082366163931527589801771038),(660,990910129817165977),(677,628941247846620404402334777502),(692,1032478869355459474336814506034),(693,4612172461619144204325),(708,11437373174605322534943),(711,1058464114294644791),(717,14020088513050674896941),(721,15906472108),(722,1648386740299874350),(728,11363577185613537116185),(730,1148555358832672943),(732,139654017433774),(740,202317522280496),(743,1396180210076278806),(754,128150638416193211930918962),(776,14905536733288342437946),(778,122060489285782),(779,1148555905367113890),(780,1144052860663316666),(782,7140121263267935842131545805750288),(783,196269000269906),(797,1720444884026638398),(798,38387453479834795660148768),(799,631414407546872550818185265284),(810,1751936540138848260),(811,38388006895662306659917849),(812,1769950938648330244),(813,1787965337157812228),(814,1711436586065756252),(815,1751958533056086060),(816,1823994134176776196),(817,3318039),(818,107606942254149055151636500),(819,1878060424416108612),(820,117112082825369),(821,4612122914324849532953),(822,68725651447844),(823,2793769),(824,176478864670768),(825,15237542059880044871702),(830,3318031),(831,3481873),(832,314466089639706037113791438870),(833,3547409),(835,195720318058549),(836,195721459155021),(837,3318037),(839,116011228913814),(840,19647332235236435579551764),(841,3350807),(844,3449113),(846,3514649),(847,3547417),(849,86441664383096057816621070),(850,824256598612541575),(851,14093884489946423287870),(852,3383583),(853,93696437024583479422345241),(854,3547423),(857,3350817),(859,3252519),(861,3350823),(864,2892073),(865,12617964804669589348377),(867,3547433),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,118209513840790),(875,2531609),(876,1261025489527685137),(879,1715930835213123604),(880,2548009),(882,3137847),(885,3547447),(886,8117526774614171492512),(887,13691822245),(890,129202415255684),(896,3547457),(897,3252551),(899,14794766178158820032578),(903,3023177),(904,3481929),(905,3514697),(907,14942340130748496445506),(908,1261025489527668753),(909,14610298737421724516418),(910,126035018231867610875183154),(911,7932924198398115102855),(912,80273342496875),(913,954843394345042004),(915,3481969),(916,118207567093843),(918,180324605132825),(920,2810177),(922,3449175),(924,3514711),(926,864771401797632064),(927,262472305979671137239970709570),(930,23891435597),(931,1134987379439861884),(936,3514721),(937,1143994578694602878),(940,628944269201794618008427217044),(941,3449189),(942,3481957),(946,963850593599782998),(952,3023201),(953,819735405523927094),(956,15237582613718174720038),(957,684627416702812184),(958,1008886589873487968),(959,810728206269186100),(960,1053946778691666070),(961,1535791251856310340),(962,292766964685094950),(963,38387896309796549140422687),(964,1878170376652365844),(966,194071050715184),(967,7084373967159050666048),(972,3137893),(973,14021128846213328175164),(981,1711563579859804237),(982,229252738285621),(986,2576128490155799620174094440783916),(987,99517748904073),(996,9371959417570392973447),(1001,14295670931),(1002,68723839246368),(1010,1925313),(1015,117110136520868),(1016,711649014467035166),(1024,123314344747336099095494722),(1026,959382180089503892),(1027,7268841412844082880644),(1028,10201726985),(1030,968378385771585686),(1031,8389099573),(1033,7932964725840985636894),(1034,572025878327517269),(1036,11363716796102272516101),(1038,35062243352584862296473608),(1040,116010624778388),(1043,4280059004100794777608),(1045,56494339996462971996124668918069895174),(1050,208915598884924),(1059,959366238378950809),(1060,12654997893409333985302),(1069,14130737419306098114582),(1078,77077654900915705845399702),(1080,202318528651281),(1082,983027758704023976657954193412),(1083,108312164221061),(1085,1144014365272825887),(1086,7859263343234412232836),(1088,314472436758544967143413702678),(1090,6752319063033396625460),(1111,10921530942014372577288),(1112,2892057),(1113,29319919527889374464360468),(1114,104465887043734),(1115,14093884498194169839678),(1116,14093884498192558907423),(1117,12618104422856248696854),(1118,114860497212373625362620493),(1119,1720444882952806462),(1120,3416421),(1121,3023205),(1122,1148536116574019782),(1123,3383639),(1124,2810185),(1125,1481735960290443286),(1126,3383607),(1127,14093884498192760234015),(1128,3416445),(1129,4612208489316651335712),(1130,309521886338974382107604516944),(1131,968374535467376775),(1132,66498963579883553704525964),(1133,292182262238226981049451331604),(1134,13023973324872827199510),(1135,12655038443398636167190),(1136,8302039248048467902494),(1137,1540282755446104086),(1138,11437512784544503603222),(1139,11437373172956055117855),(1140,12544308438262644121620),(1141,1148536116573626521),(1142,3383679),(1143,3137917),(1144,9371954918370355814558),(1145,7822108621017824526366),(1146,117110270763172),(1147,572004987136565279),(1148,3121521),(1149,37783433390989184003178576),(1150,16979329088),(1151,8322285632),(1152,1013397337601654920),(1153,869282149525799048),(1154,990909030104211609),(1155,2810197),(1156,309521886338974364513270726688),(1157,17113776192),(1158,8456732736),(1159,2892119),(1160,163284725137456),(1161,711647912471830561),(1162,2548021),(1163,1603345244588900388),(1164,1148518522240098454),(1165,3416405),(1166,2892117),(1167,2892097),(1168,1445708813008764960),(1169,1391648023146627120),(1170,3449173),(1171,1013428127752511638),(1172,1139548159443050557),(1173,486442088486084625),(1174,14093884496543291547703),(1175,122060220833942),(1176,689133215487098910),(1177,2629943),(1178,7464798320405253933118329161383968),(1179,6715303975492518330420),(1180,9371635122109512581172),(1181,262470492037476332793191841836),(1182,12617949331),(1183,117110606307475),(1184,716156463458975880),(1185,84122639433780),(1186,139102516822164),(1187,29319919473864323361013792),(1188,3416373),(1189,2793781),(1190,287227781813447336650000859156),(1191,139102651064468),(1192,2924885),(1193,35062464713513746005524500),(1194,139100503318676),(1195,1720444882952634419),(1196,1724914395571945504),(1197,292766964684947476),(1198,3514709),(1199,25692699239112873404039188),(1200,88520954478656),(1201,88520954478622),(1202,1013428126947205270),(1203,14093884494344268505150),(1204,116010759012502),(1205,100616455241779),(1206,4686036009554215944240),(1207,945889557857612051978509598742),(1208,99516540985480),(1209,815239503753027635),(1210,968358042658701342),(1211,689133764974657566),(1212,10939973686),(1213,202326179414096),(1214,87971199090697),(1215,84122571907081),(1216,138546250383427),(1217,2576175541550174941234547688718396),(1218,3615868112362147184660),(1219,1914093620555431972),(1220,116561185587284),(1221,116556688949312),(1222,126035128930346450769559629),(1223,2531625),(1224,1585320401322909721),(1225,58035191665068833410031680),(1226,117112082825309),(1227,4686035992510107934751),(1228,11806488200064138477599),(1229,11806488217657465503775),(1230,3449161),(1231,3579091732649654616072),(1232,139654017458350),(1233,3579091732649788833800),(1234,38387896201690914952200230),(1235,231452566929416),(1236,11437512783995016241190),(1237,38385793119740276307787798),(1238,1130524467044843668),(1239,3449129),(1240,3023145),(1241,486432743442661412),(1242,63777515435697482656546962),(1243,1932097572764778528),(1244,309521886338974382107604418637),(1245,11363716799950899028004),(1246,114861087508183985141809188),(1247,100617461989524),(1248,12618144956902162448454),(1249,2793801),(1250,11437553318590417354790),(1251,11806488200064608370720),(1252,11437512784544503603238),(1253,8117414157133347471493),(1254,981897982155882520),(1255,12654997889560707645462),(1256,139100503318675),(1257,162731278073894),(1258,118211593429015),(1259,139100503318661),(1260,14020088509751603462235),(1261,38388006895662307465281567),(1262,29319919527907518889558048),(1263,10330568524683177787400),(1264,37783433354950489835978772),(1265,12617996332616766767159),(1266,287221736446443471758726299680),(1267,287221736446443471758726266900),(1268,193520556802080),(1269,139102516822169),(1270,226503757905952),(1271,103366241173637),(1272,28412966877248818111520788),(1273,2695465),(1274,436887651124297736),(1275,8191075032088595030158),(1276,1878069770600489028),(1277,1261090910939324424),(1278,1585320401456857105),(1279,186923151433810),(1280,3121493),(1281,103366375415972),(1282,76166975773704256911294488),(1283,180326417088520),(1284,180326417088537),(1285,936832844864536709),(1286,3547445),(1287,118211795656797),(1288,15237433991081979469849),(1289,103367511432038389123325971),(1290,3984933619668022067232),(1291,180325611864134),(1292,1130506872711053460),(1293,1391629878721413128),(1294,2924873),(1295,162732083421222),(1296,2924841),(1297,1445714860523782161),(1298,103366375415941),(1299,99517749108884),(1300,120960573808661),(1301,1481701871268839432),(1302,436887648909598740),(1303,12138480064792407605268),(1304,8117414157133011886213),(1305,1265547233580154912),(1306,554659404806624820135881441416),(1307,1873533183140954144),(1308,484581366492117963356714798398534962233388),(1309,1585320401456848913),(1310,102762974748764479068676164),(1311,3481897),(1312,1337586683192983560),(1313,26297162157928486757777430),(1314,15975263202941212065817),(1315,1261038134381191175),(1316,2629913),(1317,19647258394216945212899348),(1318,19647332181193240051105812),(1319,563003285909569568),(1320,12618144956902162473030),(1321,12618104419006816870422),(1322,1445673074249875464),(1323,19647258394216945212899336),(1324,153933775577110),(1325,10330415389651463372805),(1326,162731277991944),(1327,8117414157133750108307),(1328,7674638256168252850185),(1329,29319919505397767626555414),(1330,1445708812874547232),(1331,226505100230726),(1332,62870046267194771252543621),(1333,170978420629542),(1334,2576106208444092040377174826680351),(1335,139102516314259),(1336,84122572750881),(1337,87971199107093),(1338,815249400700018821),(1339,139102651064473),(1340,1058467968289783892),(1341,7707872789508370737014910508499052),(1342,421999319663372127552779584868394033610788),(1343,195719646969909),(1344,1441187618913255441),(1345,1927609368179540060),(1346,19647332212727234408218646),(1347,193520556818464),(1348,4280131067739663286308),(1349,118211795779732),(1350,4685968442363652587568),(1351,14093884498192089227295),(1352,855784546461016217),(1353,1603345246266482724),(1354,12617998517),(1355,9371914347487110922366),(1356,162730942447641),(1357,8191300233512520171572),(1358,963859941059395735),(1359,38388006990268139162959920),(1360,1144019871287582878),(1361,963857191877664901),(1362,77077359820568918949675170),(1363,4612235493320081932320),(1364,572025877857533988),(1365,1013428127752904902),(1366,1950085029480923153),(1367,118210789040275),(1368,118211594076295),(1369,1603468390025166868),(1370,15975024496765919461384),(1371,186922681647124),(1372,1139548158973935725),(1373,1648386740299874343),(1374,99515734925349),(1375,8191322730618124664967),(1376,188570942341128),(1377,7248314385),(1378,226506777952304),(1379,91819959591047),(1380,815249399827603589),(1381,14093884498192089145375),(1382,196270208417840),(1383,999917328065290393),(1384,815239503753126021),(1385,1531287650819547156),(1386,1058405291429068825),(1387,124255954919495),(1388,124252263604263),(1389,9372081014208897974367),(1390,968389380887953558),(1391,968373436425642131),(1392,87971199107205),(1393,103366241058969),(1394,106115020128404),(1395,104465887019183),(1396,959366238378860676),(1397,959382182505652377),(1398,37783433390988083417710640),(1399,1144031963700273247),(1400,180333128056857),(1401,180324470497288),(1402,968391031027835033),(1403,38388006981259840262373424),(1404,180325276221457),(1405,100617260548231),(1406,139647641436209),(1407,117657408553009),(1408,14093884496542821785631),(1409,9371810781190369296534),(1410,100617462079638),(1411,963870386419851397),(1412,26296571794562482562048004),(1413,35061985084650433605173256),(1414,1139548160517742780),(1415,1013431422462099592),(1416,176478864810032),(1417,77077654900917355112841366),(1418,83572547788824),(1419,202315508604967),(1420,138548129792049),(1421,116557896908849),(1422,1720444882952806479),(1423,140200014921903),(1424,104465887043719),(1425,100617260753055),(1426,100617461858341),(1427,83572548050968),(1428,122060220457110),(1429,959382179284066437),(1430,38388006850631808615448607),(1431,1148518522240098457),(1432,1148518522441425049),(1433,9297978755151536250903),(1434,7896021713497137275014),(1435,14093884498192089202719),(1436,1351821),(1437,563003284097826848),(1438,990895284262535316),(1439,1878069771338743844),(1440,262468981064678267941168398340),(1441,180326417072136),(1442,15237582613718174720022),(1443,27808430103891370167140360),(1444,959382729979379844),(1445,15385431333715688726596),(1446,14647012062339038109700),(1447,14093884494344469831742),(1448,15053020599039849799746),(1449,76472675504793973989474449),(1450,138003139313814),(1451,130868544510761265497579528),(1452,130568674428267821642678304),(1453,175926223011872),(1454,24696938544),(1455,122060220211335),(1456,122060220809287),(1457,14093884494345342246999),(1458,118211594150023),(1459,12617949347),(1460,11437512784544503349267),(1461,11437512784544503373843),(1462,869295345343127702),(1463,314465182945273766651015462937),(1464,12544308441011691626564),(1465,12987079838376621940768),(1466,959367338091905157),(1467,2576128491667288936085707345477676),(1468,1950094376940568624),(1469,562987341178871816),(1470,990909030104211589),(1471,981897982156210240),(1472,950362887616233620),(1473,11474406290286256496662),(1474,34897276695313299220736059383628371407701358788652),(1475,180325611864089),(1476,11437512780695877107719),(1477,68725986992164),(1478,1715907196317302832),(1479,8634089656273022886021),(1480,106113676853264),(1481,93696104730988573316341785),(1482,10330568530181138620424),(1483,1603350194606063684),(1484,1585320401457225760),(1485,12987070831176964505632),(1486,1711506404651393084),(1487,208915733127228),(1488,14020660519682112651324),(1489,1711436585663029340),(1490,968387732626989206),(1491,14020088509750529499195),(1492,1603345246266236933),(1493,1819512527936503857),(1494,1261089811427696648),(1495,102762089250996396344156183),(1496,168797668150216573936684183442075429158916),(1497,25389877416324768745963524),(1498,195720855248932),(1499,4605276766547232621471992846694181155251929132),(1500,114861087508183985142071364),(1501,465525886210949823445525536671426419040260),(1502,1603345245260062756),(1503,1008926177124515936),(1504,99143944872889204607090694),(1505,1720444884563615838),(1506,287231409033736142291944603668),(1507,3579091735399238991880),(1508,20771337592410081520240228794185924652),(1509,945892580172179116144766607392),(1510,1477234009393643528),(1511,12876304794493026664514),(1512,262470492037476332790507159556),(1513,1139532215585275928),(1514,122113314174702019414515744),(1515,162730942341125),(1516,950362887616102541),(1517,1771049578256566222856),(1518,15906414724),(1519,990910129817288885),(1520,14094172729670101811294),(1521,7932955736241568268447),(1522,120960574455955),(1523,195720855248964),(1524,14093884494345342009403),(1525,29319919527889374464360456),(1526,1477228511902687300),(1527,981902380337037398),(1528,2398355979149968146440),(1529,119688342092277903713206338),(1530,12544308438262912557124),(1531,1477234009930588228),(1532,1445673074249859080),(1533,154486752968712),(1534,117110941868213),(1535,1715935236951130180),(1536,117112082432132),(1537,122060220588179),(1538,9372080983420290474079),(1539,19949194593124084025966596),(1540,103366375415980),(1541,1053962173398220997),(1542,8634058128326919831700),(1543,122408425186410819356295234),(1544,1837515932202229766),(1545,14093884498194169970782),(1546,187471430713369),(1547,14093884496544365264951),(1548,8117490733720645304465),(1549,170976608550920),(1550,1771058585455820980232),(1551,8634035592734449189026),(1552,138000857333908),(1553,453139853975778010760919326728),(1554,1765458338164301830),(1555,117660697198678),(1556,1265564827913945120),(1557,29319919473846178935898120),(1558,13171497736768634634308),(1559,68725986992181),(1560,67707889606689056719814681),(1561,12986944721041146249247),(1562,11437274089914821238809),(1563,114852565098911132446892085),(1564,4746640984655217755168260771561623),(1565,100617462005910),(1566,815249399827603604),(1567,720660063086247957),(1568,233653603532848),(1569,115154464449357872502439956),(1570,11437373172956055117849),(1571,7859258830838087884933),(1572,117661570228361),(1573,12618126954048994861078),(1574,13023932792477858807830),(1575,292183169190877664491052728342),(1576,116010758881415),(1577,162731278073864),(1578,87971199066245),(1579,968382783818088601),(1580,1657384043010195473),(1581,959370086870941849),(1582,3984933619667015303185),(1583,87421443252359),(1584,4058720595962860273696),(1585,13221855397),(1586,87971199090823),(1587,71031328616774848370606113),(1588,815249400163106948),(1589,99517748904068),(1591,103367511432038389324898335),(1592,12986944724889504325663),(1593,10330559516384411435016),(1594,720660063086321797),(1595,118211795796118),(1596,529893651738219230689976533126),(1597,100617260621959),(1598,1950072384023330824),(1599,180333262413849),(1600,180324470562833),(1601,226504764604424),(1602,15237542077474378661910),(1603,968391031162069127),(1604,37783285731457754636484630),(1606,270246217769156616),(1608,1391629878721429524),(1609,887312492832915590),(1610,8389140533),(1611,120960574963845),(1612,67103094659984316997820566),(1613,10330613566177009647636),(1614,66498779337639292866560134),(1615,140202162667727),(1616,1148542163686572198),(1617,1139548160517644476),(1618,103670074941846170930438166),(1619,887297097791078533),(1620,103367511432038389123571731),(1621,815239504155844755),(1622,100067236438167),(1623,815249400095998013),(1624,38386973832963681350451225),(1625,959367338091815044),(1626,180333262315600),(1627,120960709206149),(1628,999917327058518166),(1629,99517749035161),(1630,3578961118363514093593),(1631,20771337592410081520240230993746149422),(1632,29319919473864323361013785),(1633,11806353092076257017881),(1634,1058430035071910020),(1635,120960574849205),(1636,14020088509751603454037),(1637,162730942431257),(1638,1652879341253935148),(1639,96716463884617087231197205),(1640,1328598175166021636),(1641,990909030104400004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561418,get4 s1561418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea636cc0f1349 0x1532645c36f0af6 0xf72647c45d0a26 0x20fa66ac56f143a) (w 0x914189831d1812 0x56266bc7e510ca 0x164c56a4cd981ca 0xa7432388a715ab)) (q (w 0x336e3f2886508ba 0xd0c5ac86c7115d 0x32c428988531982 0x6fc03c845d053a) (w 0x1b1c37e81ec9983 0x33041b541ed947e 0x7b411b8205107e 0xa7403c845d037e))) (q (q (w 0x1f944328cdb1156 0x72401982109983 0x13844a18b3d05ba 0x285441f831309ae) (w 0x229c2c987d51676 0x101c12682450c8e 0x11743f28865053a 0xf0a019ccc10fbe)) (q (w 0x394252815f00fa 0xff426b84e1111a 0x319a126ccc10fbe 0x2cfc189831d03fa) (w 0x1db4468824d0c56 0x229c2f985930b8e 0x6b40e087c10c8e 0x11743f28865053a)))) (q (q (q (w 0x287c41f40338066 0x47c17d88b5042a 0xd3c1aa88530ff6 0x1f7c3f288650686) (w 0x93601988ab1982 0x48453c8cb5097d 0x1bec44b87fb133a 0xe4c28585130a36)) (q (w 0x33043ef824d128e 0x117401988ab03da 0xce3f28865053a 0x7b62cb85951275) (w 0x9360ac8ae11989 0xf542be8223023e 0x100c124858b18be 0x33043ef82498b1a))) (q (q (w 0x1fec0e087c1035a 0x1f9443280330372 0x48462f824c87fb 0x1f040d68cc10fbe) (w 0xcc0dc87fb0382 0xce1fe87e510ca 0x9360198649113d 0xc4c6048b6f10a5)) (q (w 0x181c3ea8aa7107e 0x93432688ab114e 0x1f94432829d048a 0x2e521fec033113e) (w 0x24b2201c3931492 0x3024429858f12b2 0x20fc3038aa70626 0x229c12687d51156))))) (q (q (q (q (w 0x9141fe88970c9a 0x227c3f28865053a 0xa3442943fd8066 0xc5c18f8c0916ee) (w 0x20fc22c8aa70626 0x1e43ea8ad50c0e 0x15fc122864d114e 0x1f94432829d10f2)) (q (w 0x22ac1fe8033113e 0x291c330428d849a 0x1a643688b6b17ae 0x1bec2d588cd135e) (w 0x163c1c9896d0dee 0xc7c60488530c02 0x20fc5538313062e 0x193445387d50c0e))) (q (q (w 0x934455828d112e 0xa7443c857f048a 0xcc44f87e510ca 0xa365fc8394848b) (w 0x237c1fec8e310b5 0xd3c082816f080f 0xd0c457458b8bfe 0x1e5c38086c7071a)) (q (w 0x219414e8cd7106a 0x14c453d458d8fca 0x162c3ce889711a2 0x113c2c6885302de) (w 0x6b414e8ad500f2 0x229c30385930be6 0x1fec32488ab0c9a 0x1f9443282450362)))) (q (q (q (w 0x15ba2c7c033113e 0xedc336875b0ad6 0x13e4311888d0f22 0x2b54227856509ae) (w 0x163c28585930be6 0xa7432688a70c0e 0x91432488ab035a 0xcc44f87e510ca)) (q (w 0x188c50089fe848b 0x20fc0718b3c8ad7 0x6b4189831d09ae 0x23441c9838d0c46) (w 0x5bc3d2879d0e02 0x163e30385f3069e 0x57415a80eb016d 0x19441f81ad02be))) (q (q (w 0x335c2c6880f154e 0x181c3f28865053a 0x9143ef864d114e 0x9344558033113e) (w 0x26d462386f4816f 0x3ac3e98c6502be 0x9243e0466d904a 0x19b444683b71586)) (q (w 0x1fec0ea88a70b26 0x2dc429858f0a46 0x164c12688ab053a 0x19344538c95107e) (w 0xcc44f82450fbe 0x2de25387e510ca 0x49c03289011605 0x181c12287df0b1a)))))) (q (q (q (q (q (w 0x325441f824d1156 0x1f944328033113e 0x163657083a88493 0x171a336c1d50242) (w 0x1c9c49d87d588b2 0x2a9c37e8317063e 0x164c43c857f0726 0x2b4455f86f48aff)) (q (w 0x6d456f87c101c6 0x1fec28f857f035a 0x142c2d585a90cda 0x18041a7858f12da) (w 0xa74412824910a6 0x181c2c982450fbe 0x325441f824d1156 0x1f944328033113e))) (q (q (w 0x193445380b7112e 0xb1a019c033113e 0x252405bc2050bf6 0x20d2122c38d0df2) (w 0xa741224249971a 0x52607c8148849b 0xf322bfc2ad058d 0xa45d9458f8e06)) (q (w 0xedc26e8bf48deb 0x80414982368f83 0x3ec061814a8fbf 0x81c1df85728fcb) (w 0xf9c20985568ff7 0xd245f4445788ae 0x165420685c6904b 0x20fe10a82f4881b)))) (q (q (q (w 0x196a429c07907cd 0x188a42dc6cd0432 0xe0a432c6090986 0x196a43cc0fb0206) (w 0xc64312488d80da 0x16ac36648978c16 0x229e1e5865a913f 0x171a455c6c90d69)) (q (w 0xd2436848af881e 0xc4252494786a6 0x434471858892b3 0x43c32d49b58a2a) (w 0x292610c86609403 0x2d2a53cc1dd19b1 0xedc48b4a7b876e 0x2a9e0e0833e922f))) (q (q (w 0x4ea55fc0cd0cb5 0x40c0a54ad583a6 0x10ac2e24b6f80ce 0x10cc6094be9886e) (w 0x13a2290c5210956 0x86a274c7070e86 0x1c1e119823704da 0x1d0e27784fd16fd)) (q (w 0x8ca5fac073046d 0x182c3124bf980a2 0x311e14e82348c17 0xb1251ec3bd1479) (w 0x2c4a633c31b0412 0xcc15a82f903ee 0x88406b877c996b 0x32d417c8a75144e))))) (q (q (q (q (w 0x2cf265ac8a3056a 0x33160718cc18666 0x182a66bc0e312a9 0xc1c3664cd9862e) (w 0x33160ee8cc499b7 0x2f863028be105ed 0xda41b681f7049d 0x337601982f705f2)) (q (w 0x337e0128027046d 0x338621484330b81 0xfd21adc60f06b5 0x18ec31c84330c1a) (w 0x18e047806299c7 0x18e20c8c1910aa9 0x1552672c60f0602 0x202c1bb4ce78852))) (q (q (w 0x1b321b8c03306e2 0x1c6a674c295051e 0x15fa675c4e509ba 0xd44366457f8632) (w 0x1aec10d4347868e 0xe3235dc3c907ea 0x1145fc4ced85c6 0x1340208232808b)) (q (w 0x22ba020c0450962 0x2fa426184e9082e 0x7e40fb82f4808b 0xf2c03583e2882f) (w 0x2fa60918746915f 0x93a5b4c10916d1 0xcc3c0424f8066 0xcbe019832e8f03)))) (q (q (q (w 0xc9a195c0330655 0xcc19443278066 0x97e019825e8653 0xcb21bbc03306ed) (w 0xcc3ac432d8066 0x2c4e0198b128eb3 0x52436c03310d9 0xcc15140158066)) (q (w 0x6e019801a8547 0x303200fc033003d 0xcc6054bf98066 0x30360198c1e9817) (w 0x75a60fc0331871 0xcc5c741d78066 0x1c05581108067 0x169414785c68223))) (q (q (w 0x45c3a34b8f8b82 0x33be145839e9873 0xbea678c0150efd 0xa742e34cf3825e) (w 0x33de1a586d099eb 0x1f6c41d8cc510c1 0xc8e32f832299f3 0x1ed449d83570a49)) (q (w 0x335c0e487ea86af 0x108c13385a28cbf 0x1d1a211c18d0c5e 0x184c2114cfb803e) (w 0x10ac1ee4423867a 0x6c678442b8862 0xe041274cf1803e 0x33fe18e862a99fb))))))) (q (q (q (q (q (q (w 0xb1a680cb090961 0x6c67d4d038bba 0xc6c3684cfb802a 0x32c41d4d05862a) (w 0x340c3134d078fb6 0x342e1e584b09a13 0xb660fc81f505b1 0x18bc04280870b45)) (q (w 0xe042da4d0d831a 0x342e0878d0a8b6b 0x343e0e481db0f51 0xbe2688c5930ae9) (w 0x1df254ec1f7153a 0x1fb2689c0d501c2 0x93a68ac1dd0392 0x6340c3808502d2))) (q (q (w 0xdd41274169865e 0x334088437586f6 0x346627a8b7e9a2f 0x76c2aa84630f65) (w 0x3b43bd4d1b835a 0x2fa442a4d1d81b6 0x347e10482c697d3 0xd2c4e44d218636)) (q (w 0x93a691c5a51576 0x10a41fa4d2586d2 0x15545b98b9910f2 0xe94289813f0192) (w 0x21144aa88669733 0x34a62f682f49a4f 0xe0a692c36d1a49 0x18da695c0c30192)))) (q (q (q (w 0x16ac2e14d2d8b56 0x31406681649a5f 0x34c61c482c482cb 0xf72677c34319dd) (w 0x1dc42e24d33881e 0x46432687469a6b 0x40c3304d378246 0x22ec5cc84aa9a73)) (q (w 0x17fc23787390ea2 0x289c66e87589733 0x1d45bd4d3b856a 0x23e441a4b7b876e) (w 0x134e26984929a7b 0x22ea0b6c16d049d 0x320a127c513194a 0x2b8a641c2550792))) (q (q (w 0x9ec0d54ae3867a 0x34fe270881484f7 0x15ca6a0c7010eed 0x323a616c5f9185a) (w 0x270248ec9ff123a 0xfd2487cc8f121e 0x31f439d4d439a56 0x35160d98c4e98fb)) (q (w 0x7a6a3c1170efd 0x12326a4c4ef09fa 0x176454147838f06 0x17d4246878312ba) (w 0x35041c94a838b26 0x351628a8d449a97 0x2fda6a6c5d90829 0x20c26a7c2550e16))))) (q (q (q (q (w 0x241c6854337866e 0x532483c46f13fe 0x28ce03a82a11466 0x2b022dbc5b70c89) (w 0x35463018d0b0796 0xf24560cac10d85 0x11bc6a88d2b07ea 0x2fee5fd814c9aa3)) (q (w 0x21da519c1bb1465 0xedc3c14d53960e 0x35561488d2e8f07 0x2f4261cc11d1871) (w 0x1a5c0a54bd18796 0x47408b87529aaf 0x5e628a81789ab3 0x31726adc70d142d))) (q (q (w 0x4bc3a34c5d8382 0x1ed431b41298252 0x357e2d4893a9abb 0x358627284dd1275) (w 0xa32541c3b71505 0xa360dd80750542 0x162217ec37b05f9 0x17b42be437b8556)) (q (w 0x285c1e5882a9ac7 0x28be5178b429acb 0x162628a8b830b11 0x171c24686110ad1) (w 0x15242a383150e2e 0x17f41c9838d081a 0x233439386f71236 0x103615582eb0dce)))) (q (q (q (w 0xd141a58a3d1275 0x252448d8d21081a 0x1622206c2ab0bfa 0x19c41c64549821a) (w 0x1db469185c08ad3 0x16541de86670dc6 0x1da44008b5107ea 0x7044908aa68c23)) (q (w 0x2d442aa467188c6 0x2e0e3308946947b 0x2c2673cce714a1 0xc4004d218556) (w 0xd161a28cf69a47 0x1cf267bc1c113f9 0x17026b3c117023a 0x13a26b4c2550ed6))) (q (q (w 0x1c446b24d6b88b2 0x11bc39987371236 0x141c68c4d65876e 0x273e4e784ae9a33) (w 0x17f410283b71299 0x8da6b7c46f1adb 0x164434346c18d82 0x8641e58a429ae3)) (q (w 0x7960f2854c9487 0x1d2c6474d7389ae 0x20ac001891b1002 0x353c6b289c10796) (w 0x27061db846f08ba 0x2be2579c07715e5 0x187c3434af988be 0x35d603b8a068c3f)))))) (q (q (q (q (q (w 0x8144a985e11ad9 0x35b623785fd076e 0x187a4a8c9510d0d 0x11bc48e461f876e) (w 0x1d2c083861c923b 0x246c3598383095e 0x1ac03888011aca 0x28bc6a78ab700ee)) (q (w 0x11bc1db89c1123a 0x17f42ff8513000e 0x23f4327883108ba 0x1eca30ec61b121a) (w 0x6b40ed899f00ee 0x135c19e80e3167a 0x117428983b7123a 0x186c48688fd0c9e))) (q (q (w 0x187632787d10c3a 0x1c62359c1bd0db1 0x6f44fe88b1037a 0x1c660658d6c8db3) (w 0x33a24e0cc7d1175 0x27f638382370d6e 0x270238cc7190c39 0x135c48e49c180f2)) (q (w 0x286659c8a1898fb 0x2dcc03384551761 0x534627855508b6 0x1cec34f80c908de) (w 0x17fc45d88c70e92 0x31f45a944558a26 0x1ecc0d6833d017e 0x349c0828455037a)))) (q (q (q (w 0x186c42c890d017e 0x144c2ff89c111fa 0x23f430e861b121a 0x270632787191062) (w 0x289411089d10e79 0xad458282f9065a 0x270407b8105108a 0x1c64418880b0c3a)) (q (w 0x193c431432d8c9e 0x1b5c0a5432d865a 0x43c10c89ce8c3b 0x16ac2d48d4c8e33) (w 0x27061ad863b0c72 0x8c24e7c74b0a99 0xe7c17d828b042a 0x2dce1b7841693a3))) (q (q (w 0x33f24abc9570595 0x22bc415437986f2 0x11bc389895d17ee 0x47c0ab482b876e) (w 0x28413e82a69763 0xdd43c0427d814e 0x2f0c3cc8bb4854f 0xc6c5db86f68f33)) (q (w 0x17fc023899b06aa 0x47c0ae4cfd8a26 0x8543638a1e9a4f 0x17a45f082f90f4a) (w 0x2f5c337849297c3 0x1b844e443bf877e 0x19be1a58217143e 0x231c37c8ced1175))))) (q (q (q (q (w 0xb1c3c286d51292 0x11bc38c86611a0a 0xaac102829d0bfa 0x287a3c2c6030cde) (w 0x43c10c840d0d7e 0x144428686110006 0x186c23786030f0a 0x32c00380c5019a)) (q (w 0x1cda206c32d053a 0x2d4425785a91882 0x11bc0018d171002 0x144c2ff80cb000e) (w 0x1ccc020461189b2 0x1cd40204b518d7e 0x1063d2879f0d8e 0x10431a85ab1abd))) (q (q (w 0x15cc18d83150bb2 0x18445a888c10f5a 0x122c26f84d919fa 0x1e643c2829d08de) (w 0x144c2fe85ff040a 0x33406280cb000e 0x1eb437c838c8c23 0x19841fa8d05077a)) (q (w 0x1c06280cd0006 0x29ac69043bd8196 0x19bc1de810f0432 0xef614e85ff069e) (w 0x8b2535c0670299 0x1ae44a382590436 0xe4c1ca866106a6 0x1bfc36281030282)))) (q (q (q (w 0x32c406180c908aa 0xa7430d81bf1732 0x30aa116c513065a 0x86a22ac1bf00f2) (w 0x2c5c0358b9999a2 0x1b143ba8a1f046e 0x22a4102840d1056 0x32c00380c5019a)) (q (w 0x35b4196829d08ba 0x20ae0df8a2c881b 0x247217ec21f05f9 0x147426346118c22) (w 0xc541fa86a102c6 0xb1c58080030cb6 0x109c50688ed16a2 0x24942ca85e10bb2))) (q (q (w 0x2efc39787251236 0x13d44ff861f185a 0x17f423784d70a0e 0x1c06280cd0bfe) (w 0xedc102889d0196 0x338a0b1c32d0c22 0x345c2cb8595068e 0x22ec34380030cb6)) (q (w 0x23b43ae8b510956 0x1c94395891b118e 0xedc10285ff08de 0x32c00380cd0f0a) (w 0x95453344c7818a 0xa9a27ac3c908a6 0x10344514507823e 0xcb2206c6470c9a)))))))) (q (q (q (q (q (q (q (w 0x2b345de46118c22 0xf64048461f8b2a 0x1cd439382370956 0x1e943cf87a10d8e) (w 0x17fc30f84e916c6 0x230c67a461f853a 0x1a862ca8459177a 0x10408f8b010fed)) (q (w 0x3414317866117c2 0x81444e85ff0626 0x2d445c1838c8083 0x165c02087ad0df2) (w 0x227414e85ff0b22 0x2c0468b4041840a 0x231c4768b511176 0x10434387571182))) (q (q (w 0x16ac35084e90c1a 0x131c42789ff0c3e 0xcb430d846f0f0a 0x31406685ff0bfa) (w 0x81444e80cb000e 0x18440b184f5076e 0x213c08f81588083 0x14743fb8963077a)) (q (w 0x2fc27a80410a46 0x19341968611113a 0x9542d48ac48083 0x104683416388a6) (w 0x19342068d6d0c22 0xa461488d048083 0x210a1dec5f915a5 0x1924421440d8c8e)))) (q (q (q (w 0x13d6020840c898f 0x16ac2cb89471709 0x1c9c3a585c919ea 0x1cac48d871711da) (w 0xef426f84d90e4a 0x17fc419883d123a 0x1174289829d02c6 0x141c4174611865a)) (q (w 0x31c2283c7cd1006 0x1c2a30fc99b123e 0x1944a38b43176e 0x141c08f815504a2) (w 0x17fc419883d105e 0x2d0a128c7cd0a26 0x9466f850793e6 0x9441278b090d43))) (q (q (w 0x137c26c87170392 0x20f423783b7123a 0x2fc0b185ff1066 0x117430f87e90f9a) (w 0x20f4308822d053a 0x338a128c32d1066 0x12a443c8459128e 0x1cb43ef87e50cc2)) (q (w 0x1e41df84d3170e 0x17e42ff829d08de 0x20ea1dfc3b7115e 0x10412886118c9a) (w 0x301c3638cde8083 0x9461db83e70e2a 0xd1a020c04109e9 0xc6c0218351060e))))) (q (q (q (q (w 0xe541c98a1f046e 0x81414e87010d8e 0xd1e0708a30860f 0x292a27ac9230589) (w 0x6fc41584550952 0x2a623c2c45d053a 0xd0c5bc47e58d8e 0xd3c49182c8923f)) (q (w 0x43c52149238556 0x107e072841e93e7 0x2da2516c5ff16c5 0x18046904a318c06) (w 0x292e1d38b409487 0x2062067c007019d 0x1c60348198bf6 0x1fee2fc87fa94cf))) (q (q (w 0x1f022cdc5f70b35 0x7e454e47c18bf2 0x2b162f98d10953b 0x33fa566c5f7186d) (w 0x17cc32e4b098bee 0x2d063018d0a8cbb 0x1a025b1c51b1475 0x17dc12d46818372)) (q (w 0x209e2fc882684b7 0x19b24c6c5f51319 0x180c483466d8a62 0x7b62c081ec920f) (w 0x254a3acc2d90eb1 0x114c64149538bf2 0x1c66301871896d3 0x338a35dc3cb0d75)))) (q (q (q (w 0x346c4b04b79874a 0x22062ff888092c3 0x1052022cb5d0089 0xcf449e4415976a) (w 0x327400782649707 0xb5c2f4862f0bde 0xcf407882dd0a0a 0x93e2ff824e84cb)) (q (w 0x35122a4c6030a91 0x17cc4694b8581fe 0x1aee1d286ba91a7 0x25825bccbc316f1) (w 0x4bc1c2496183ba 0x8fc1108b2105f2 0x2a543238c090ea6 0xcf45c189d7056a))) (q (q (w 0x2ede020832d070e 0x25c24efc07913bd 0x2bcc4da80651a1e 0x1f8c32688a31686) (w 0x1a7c463871113be 0x1cbc392872b0dd6 0x11bc1db85f90926 0x2edc323832d10ae)) (q (w 0x4bc55049718082 0x34741108b2105f2 0xe1c19e89551812 0x2ede66b82b50c62) (w 0x2ada5dec1db02bd 0x301e34b8be19236 0x23b43888bc3077d 0xe94254869f0d8e)))))) (q (q (q (q (q (w 0x2c2c39787250e56 0xedc2fc8ab709a6 0xcb403c85ff08de 0x134e60389de877f) (w 0x2c2e19683bf176d 0x197c0718c7d1679 0xa7430f884f067a 0x1f3c427865f88ba)) (q (w 0x19341df832d1616 0x200403883829617 0xedc2fc891d145e 0xa740b1810f0212) (w 0x11bc3ee87db049e 0x343c0ac4a2f800e 0x144c127867101ee 0x29f2338c32d069e))) (q (q (w 0x2adc39786eb0d8e 0xaa414e867112c6 0x38c57182d703fa 0xd3c2ff846f067a) (w 0x2c2c1968a2f11ee 0x2a421dfc64d077e 0xefc4b84671856a 0x19cc34a43bf8082)) (q (w 0x28be66685a492e3 0x1e944abc94912ad 0xa741c983070df2 0x255a53ec20506aa) (w 0x1bdc37c895791da 0x1afc4ab86bc9617 0x21441164957840a 0x2552116c00510ae)))) (q (q (q (w 0x1d544c84bb7817e 0x5345fd869f0916 0x8b4082807908ba 0x33a116c32d037e) (w 0x117414e825100e2 0x1f3c12780ab021e 0xb04196822d0fc6 0x209a116cbb7000a)) (q (w 0xedc26b8d5108b2 0x1e444e80bf16a6 0x14743de81cb067a 0x23dc4408a330fee) (w 0x228c427834f020a 0x2edc002822d0fb6 0x8b61df832d0082 0x19bc50f8a491a09))) (q (q (w 0x8b466b8040849f 0x2cf426b88269493 0x299c19e81c900e2 0x1174160813d017e) (w 0x215c086810f0ffe 0x209c032819c96a7 0x72459e818309ae 0x2ce415485890ffe)) (q (w 0x180c19e8ae305ae 0x215c5a9832d08ba 0x197c196419d817e 0x9440388a668b13) (w 0x4f414e845d000e 0xd3c440810f0582 0x6742c4832d0a26 0x28c466f80ce833b))))) (q (q (q (q (w 0x241c5a586e30d7e 0xcf44b18b3d09ae 0xedc160813d017e 0x213c1a7829d11ee) (w 0x104524819d1146 0x191c1df822d065a 0x33e28382368083 0x7042318a65154d)) (q (w 0x14fc1c085b6833b 0x238c3988392845b 0x14540dc834d021a 0x193402042518a92) (w 0xcb62d5863c8083 0xb340c68a191619 0xc321c0c33d09fe 0x1edc0ad427b84f6))) (q (q (w 0xefe0f6856e861b 0x13fe6618a110ded 0x290a2a4c3b719a9 0x16de39d85898dd6) (w 0x351a32fcd1d12a9 0x3dc521411d823a 0x2c615480b08e63 0xabc07d8c910595)) (q (w 0x251c19686d091c7 0x1e264a48788865b 0xa7403c820517b5 0x255c4a48d30920f) (w 0x22224aac2370d7e 0x34b45bb4a198c9a 0xab41c48a498c72 0xb2c16285950bba)))) (q (q (q (w 0x25243c488ed18ce 0x299e11b86bf0d7a 0x24d2586c1bf120d 0x1c9c3aa88430c26) (w 0xc4c34d869f0a26 0x11743c2814f08aa 0x6fc586829d00f2 0x1e42ff8a6688ab)) (q (w 0xa7444e88731146 0x241c32682050bf6 0x115430884550c8e 0x184e585839288ab) (w 0xd9a021c0430435 0x23b45ac82cb0b76 0x1af436389490f12 0xd9e10285fb0d7e))) (q (q (w 0xd9c50f8043046d 0x8f436486f10d6a 0xc5418d861306a6 0x8142fd895b14fa) (w 0x1ad4021423d853a 0x144c11e43678d92 0x184e32387e2847b 0x287a11ec7dd047a)) (q (w 0x98c4ab85ab19b6 0x17ec18a831b0712 0x165c45546f1853a 0x1c9c50f8cf50086) (w 0x1b6c1a48353147e 0x1ac37882c509ea 0x255422e829d040a 0xa7410285fb0a26))))))) (q (q (q (q (q (q (w 0x10e3ee823d0c26 0xc5418d827306cd 0x10c32687da847b 0x10f2021c4550f9a) (w 0x34d42aa42738bce 0x10f606e8a6e86cf 0x1c1c07d83bb19a1 0x1c345b7814b1686)) (q (w 0x115603c86970d7e 0x1784651827314fd 0xb1416585910626 0x11544a488c10f12) (w 0x21642fd82050a0a 0x9ce327804110ba 0x9cc22ac64f1061 0xeec42942738086))) (q (q (w 0x10c13988fc8b23 0x1bc632787d084e7 0x1292021c04304e6 0x7dc17c4273806e) (w 0x14044e6478583f2 0xe3c14883928a03 0x1e141534291928e 0xb2c10a896a854f)) (q (w 0x28343638205143e 0x20c077818c9157 0x268421f857c920f 0x255e22c85c092ab) (w 0xe3c1ca8297128d 0xfd42ca8956852f 0x1d1438d4957945a 0x256e257887508ea)))) (q (q (q (w 0x25ae463851304aa 0x3412516cb731539 0xa4614882970472 0x148c62542978cc2) (w 0x34a42be4a679602 0x22fc1e385a70686 0x23b425784ad086a 0x3743bf4a6f918e)) (q (w 0x297e06e8a5e94fb 0x25240cfc5fb033d 0x10c15589df0d2e 0x20ec658840c953b) (w 0x2a74418864d053a 0x67a54ec64f0086 0x2de2585c7a5141a 0xed41dd84ab0706))) (q (q (w 0xb2c36a8985118e 0x172c2ec8719040a 0x180c31c88bf1462 0x144c15582df000a) (w 0x177c1dd8984961b 0x231c28984af12d6 0x2d2e36d875d0daa 0x297467480710cb5)) (q (w 0x43c08482e313a6 0xb7c00286031696 0xd6436d8a3f0556 0xaac0cf87dd040a) (w 0x67c36a88cd161a 0x10c32687db0556 0xaac5858a9d0f9a 0x184c54e80430f9a))))) (q (q (q (q (w 0xebc2514043953a 0x6c00a8c0b003e 0x19c14b401f8812 0x50e06080c70286) (w 0x50c1488d390299 0x30406386f70d2a 0x40c09f82968813 0x2f4214bc0c1018e)) (q (w 0x184e1f383e5076a 0x256a4d6c3c31359 0x1bdc37c88c71182 0x2c2e1028706953b) (w 0x1c6c251845915e1 0x12bc43a846d08ea 0x20c0b3872295e3 0x2a62586c187031a))) (q (q (w 0x40c5354b4b842a 0xf2c52982c694d7 0x1c5c13583831a0a 0x1ef422c816907ea) (w 0x14740d681bb0c26 0x1a74389895b029a 0x1afc36289491182 0x81403c8b69046e)) (q (w 0x227443985ff0bf6 0x8da529c29d103e 0x28fc37f8b53999e 0x2dce0a6869b0d3a) (w 0x17fc5338a530fed 0x193428280c1018e 0x294e47688c7017e 0x299e37d89af18a5)))) (q (q (q (w 0x21cc0218141052e 0x314a5dbc29d113a 0x294c37b86bd0286 0x2274430829d176e) (w 0x294e021864d10e6 0x50c5b9c29d16e5 0x6fc52c869d0dfe 0x12b41d288ed1786)) (q (w 0x50e46385130bfe 0x14145788a1d12b5 0x17fc5e180c7017e 0x23b421a8433074a) (w 0x10d64638513095a 0xe8c3aa8701052d 0x144c22e899f0aaa 0x2f0c14bc13f0282))) (q (q (w 0xe8e2ff851311da 0x15543aa86c71615 0x216432c845d0d6a 0x144c06080c70746) (w 0x10d409f81410206 0x1d240df8a868747 0x196435a8b0a976f 0x1af403c8a090796)) (q (w 0x31c5db88590e16 0x10c1d185130182 0x28621d1c64f14a6 0x1af462948598082) (w 0x102414b814294a7 0x222c4358859037e 0x193c42e41438082 0x1041d18143052f)))))) (q (q (q (q (q (w 0x17fc4b741438086 0x1b9c51f8c528747 0x1e45218409853a 0x50c082861b11fe) (w 0x329437283a290b3 0x25be289834f1486 0xd641028ce9046d 0xf2c578865b11be)) (q (w 0x1c2c03c8a0916d2 0x218c21a85050d7a 0x30406385ff017e 0x25bc28982df000a) (w 0x10c42c864f020a 0x28fc12744358286 0x21644b7829695e3 0x10421a8143020a))) (q (q (w 0xa40128b428287 0x12bc1e58477001a 0x231c41985ff14c6 0x15543a6899d0e92) (w 0x214a012c51308ba 0x940818bb30052 0x11742aa874d133a 0x1152012c5131066)) (q (w 0x193441d8025037e 0x17fc4b540258082 0x50c0128042886b 0x343404389ac804b) (w 0x50e282818d120e 0x2d4a42cc07916e5 0x15524b5c7010d8e 0x1c543aa8a090952)))) (q (q (q (w 0x6fc14e885912d6 0x243442cc07908ba 0x10c32688a30c36 0x1a7c52c49ad804a) (w 0x2d4e2aa8b0b8eaa 0x10324d6c6471359 0x282012c9ad004a 0x2861e180350062)) (q (w 0x342206c475095d 0x34600386550d0a 0x171c2e2859d113d 0x167638d8ce908b2) (w 0x42e32d810b10e9 0x5a232ac4771951 0x1344fa41698396 0x1a161e5806b095a))) (q (q (w 0x3440888477095d 0xa601486a08223 0x17fc46386850221 0xa422e861f0a26) (w 0xabc3304111853a 0x8dc163894700d6 0x17ec1028597071a 0x1e9c0d681430626)) (q (w 0x1dac67b855519ea 0x1bdc35e86d50e92 0x2fc14e80290222 0x1043eb87dd000e) (w 0x1f6c378845d0a26 0x1f8c3e682df0c9a 0x342088c0250086 0x25bc014810f0156))))) (q (q (q (q (w 0x1f6c3f186f1053a 0x4443e780410c9a 0x9601287cd0086 0x10e1ae82171391) (w 0x1592012c6470049 0xcc00f8a69089a 0x11ec25283c1006a 0x2ec446c401f893e)) (q (w 0x1982019c0350062 0x43c5c4411180d6 0x50e6928780821f 0x5642688033100d) (w 0x14140c3843d094a 0x134640f831301ca 0x2fc11b898f0589 0x187e0ae815900ca))) (q (q (w 0x148c0118a9d0719 0x4643fb877d06aa 0x187c07b8123023e 0xa74102816309a2) (w 0x218444e813d000e 0x328a268c5ff0c9e 0x27ac2f382cd859a 0x1a1618980e50a0a)) (q (w 0x213c155834f0489 0x218414e868509a2 0xecc57944d18c9e 0xc1c25287bd0e2a) (w 0x258c072850503b6 0x218416f81ad113a 0x258a183c4d10c9e 0xe4c37b88cd11ce)))) (q (q (q (w 0x6b4183884f069e 0x228c430829d09a2 0x94327864d1076 0x134615580b6860f) (w 0x1272342c313016d 0x231c4da46a188f6 0x28ac1f246f1919a 0x201e1d986868f03)) (q (w 0x227e50886951729 0x8da177c2ef13bd 0x227a473c29d1012 0x12b24dac34f0a46) (w 0xff41d149f58a16 0xe8e1af810d11be 0x5e6378874902f1 0xe961d283a70955))) (q (q (w 0x200a19bc33d066d 0x47c69d43a796ce 0x41c08543fd81d6 0x2f640c6410790ea) (w 0x2f3c275410b8dda 0x1c41dd8b428ddb 0xb3628282cc9457 0x19540e1865b0d61)) (q (w 0x2d22534c0070746 0xf244ad4a9d80fa 0x28060848a009693 0x2d9e2c085830b81) (w 0x2dce38b8d0517a9 0x1f8a5c4c0bf033d 0x4345a24bb19272 0x3cc3bd410d8a46))))))))) (q (q (q (q (q (q (q (q (w 0x284e23b8a129767 0x12b25dbc29f17e9 0x24a43434b499692 0x169c54649298f5a) (w 0x20ae42c882a979f 0x2fc34f89fb1a75 0x27ee2aa8c2b0eaa 0x117c03b86c10aa9)) (q (w 0x8da360c1c10536 0xa745a18cf50ada 0x1c9c3888a3f08ba 0x2f660a6869b17a3) (w 0x57a4b3c9671381 0x5dc37749c19286 0xb7416b85ef15d6 0x211a603c0eb17eb))) (q (q (w 0x241425285ef18c6 0x3ac603833b0c5a 0xc1e32383070677 0xc1c482c2650049) (w 0x194687815e860f 0x1cdc3888bd115e6 0x144c2ff84af0d02 0x1944cf4c0788ba)) (q (w 0x3dc0ac815b035a 0x11b422e8513180e 0x141425289eb0766 0x2b642e44c0781ca) (w 0x1c343b689d307ba 0x24a2604c45d0d7e 0x210c14e8c091182 0x179c2f583b3180e)))) (q (q (q (w 0x39413289eb094a 0x28da494c6470a0a 0x24a44824a378f5a 0x29a42aa4307860e) (w 0x1ccc3a58a2b15f2 0xb3418987ad0e1a 0xe8c1558d150e32 0x4f422e85130bfe)) (q (w 0x31344b042cd81ca 0x1cf443b803301ee 0xecc16688450d4a 0x179c2f7846d08f6) (w 0x3944f5843d094a 0x20c428985ff0a0a 0x193c30d890d0676 0xc1c47e8905060e))) (q (q (w 0xb3629183a28067 0xc1e30783590c71 0x2d9a1acc3b713f1 0xdac3ee43a388ba) (w 0x208c5138b13024e 0x2254324889d056a 0x13cc64f8c0a920b 0x24a6250849f02ee)) (q (w 0x229464a864b10c5 0x2fc482883d0c8e 0x170a4b0c8a910a2 0x16043c4876d053a) (w 0x27e632588630b06 0xedc4c285e312a5 0x27e44544953840a 0x1384078888a930b))))) (q (q (q (q (w 0x161c2c085f311f6 0x191c45249f98b06 0x192444e845d13f2 0x25844c2883d120a) (w 0x12e2482c8a910a2 0x12d4445496188f2 0x1c8225ac4d709c2 0x2b840ae80d511ae)) (q (w 0x261609381df02b2 0x18ea347c68f0975 0xbec65c83430a16 0x29a62858b2893f3) (w 0x2032603c5830c76 0x23b44fc8c070686 0x193444e83a30ed6 0x2032603c1270b06))) (q (q (w 0xedc445480d824e 0x2b7423c85f317ce 0x160c31d879d1182 0x20341788343024e) (w 0x49c5348c07114a 0x261425a889c85e3 0x27e43ce88d10c46 0xbe415a883d0bee)) (q (w 0x160460388a505e2 0x214409385830b0e 0x12d61db8be685e3 0x2b341898a251079) (w 0x18dc3ce88d10c4a 0x4d43fc872106aa 0x16041e784bf0266 0x229460185830b0e)))) (q (q (q (w 0x15aa406c65110c6 0x161e2ea85870b02 0x15940f18a330f7d 0x11945bd87be930b) (w 0xd542c384d7130a 0x222c07b81330ff2 0x20341e78961097e 0x17cc3288863114a)) (q (w 0xbc43ee864d114a 0x161e4288895120a 0x325c1e084ed1815 0x25840258c1f0e42) (w 0x1efe4118479125e 0x20363c8875b0969 0xc4c512831d1079 0x26144068b9c930b))) (q (q (w 0x22942fa865110c6 0x4d40308cb8901b 0x222c601880d0e42 0x214444a8c030f7e) (w 0x18f22c3c64d0b0e 0x218c0d88355053a 0x1fe43ee85830ca2 0xbc42c3850b0a62)) (q (w 0x2ed22c3c895120a 0xdac44e47bf9182 0x6cc5f5480d8fba 0x142c64b87f909ae) (w 0x12e439080f70266 0x11e45578c87097a 0x222c0658952930b 0x20f42c28079130a)))))) (q (q (q (q (q (w 0x16142c08548930b 0x24bc44585fd08ba 0x142c28d87f90266 0xe8a2a4c3c7107a) (w 0x152422e85550ee2 0x218c0998c8a8a93 0x15240d981bf0ff2 0x161c44e880d130a)) (q (w 0x225448282f10fba 0x85c42d42f190a2 0x18dc2de8acc8a93 0x1b5450688ed0f2e) (w 0x17dc15582c91246 0x15922c0c6010c0e 0x256a2c2c5331932 0x1c9c67086250ba2))) (q (q (w 0x298c46088d1118e 0x8c3a587490e9e 0x1fcc3918c710a2a 0x3dc08f81230232) (w 0x164c2f9886b1116 0x23bc5d0458788ba 0x100a2dec61b151e 0x170a201c34d0362)) (q (w 0x2d34176480d8b26 0xaac06080c70a92 0x1aae30086aa90b7 0x2416300852318dd) (w 0x80e10183b91299 0xee60fc81fb0be1 0x25360dd81b10f51 0x25343f681af0f65)))) (q (q (q (w 0x20dc0208838835f 0x29741368236929b 0x17c24adc20500f2 0x205a4c2c4b90aee) (w 0x10418849f98082 0x17ac2be4a6997de 0x18aa566c4b9155f 0x18ea314c6290b96)) (q (w 0x11a2315c5170b52 0xeaa221c6450886 0x2dda234c135025a 0x347a5bdc31f062e) (w 0x96449d4b9d8642 0x2f9e2e3822f081e 0x2f9c14a829d0645 0xeb41d784b88647))) (q (q (w 0xd3c303824897cf 0x13845ef872297d7 0x16a40f64bdf89ae 0x1834307863b0b56) (w 0x2c06580852306aa 0xb04189894305ad 0x1e5c48f86709807 0xa742de8ba10fe6)) (q (w 0x217460186491122 0xad4326888f0ca2 0x1842ae8ac68b7b 0x49c3ac82f905aa) (w 0x192432885bd110e 0x68458145bd856a 0x18456386430732 0x49c17c88b505aa))))) (q (q (q (q (w 0xddc69d4061856a 0x49c45a8061144e 0x18615a8817110e 0x1fcc44781b90b0d) (w 0x2cbc3238b131316 0x16f444488170c62 0xb5c1898a2700c2 0x335c3294061856a)) (q (w 0x4643918ac9073a 0xb5c35280611a76 0x38c2de82b5102e 0xb562c98cf480c3) (w 0x192c4478c9510b9 0x161e03088370c8e 0x16f617c8221083d 0x2f4449a80650501))) (q (q (w 0x1b6c3aa87770626 0xa740cf88ab09ea 0xaa405f864f10ba 0xbec1a185bd0bd2) (w 0x8142fd841f0442 0x222422e8061106e 0x2f3c2be42818c9a 0x57403d80571636)) (q (w 0x7741a1845d0a36 0x88417d836f0fe6 0x13d4328888889eb 0xa044478c9510ba) (w 0x16f42f68061106e 0x161c4484281883e 0x107a140c28109eb 0x552140c2810246)))) (q (q (q (w 0x1e345b1441f80fe 0x57c03e87b91636 0x4643f9872303ba 0x11742c9811f0246) (w 0x1944447888902ea 0x13d4140885d0c9e 0x266c0e487f28b0f 0x19411b8a3f0dfa)) (q (w 0x814140815b02b2 0x1934444829d09ea 0x20dc2c38c95111e 0x1a043f9428180c2) (w 0x3dc093811f110e 0x1934444845d0502 0x20dc2c38c95111e 0x1c6a030c4f500c2))) (q (q (w 0x954257887508ea 0x23543a48599118e 0x117430385ff191e 0xad45d682d68503) (w 0x2f4441b83130d36 0x6fc03c8c951676 0x13d644780610fae 0x222431886471316)) (q (w 0x9427a45878c92 0x27ea27ac0610582 0x6fc27a883708ba 0x224403c8513102e) (w 0x2ad227ac0610fae 0x1fcc07b87a50366 0xd0c1b782f9116e 0x2fc3918b210442))))))) (q (q (q (q (q (q (w 0xccc49e82d713de 0x166603087d7056a 0x20dc40783211791 0xcc427184db0b32) (w 0x11742c98b6911aa 0x193c44785f30c0e 0x144c03c84f510ba 0x1843eb888b10d6)) (q (w 0x13d62c388910bfe 0xcac4f7893d0e45 0xad459082f5043e 0x32544474587902e) (w 0x16f641b80250b33 0x83449e8c7b0e45 0x1fcc59183750656 0xd0c14e8c230362))) (q (q (w 0x21742de82b50b0e 0x1f5c03c88170ca2 0xdd627a888900c2 0x13d64a985df156d) (w 0x14d629c853519e1 0x14e60fd81f70af9 0x161e0fa81f91975 0x1dfc3238c951051)) (q (w 0x64009873d0b0e 0x49c4bc45bd803a 0x64009801d0ee6 0x32542c388028ce3) (w 0x64009801d0e7a 0x1a960fa8ae28d03 0x17642ca854918d9 0x29fc2ba8029018a)))) (q (q (q (w 0x30244a488c1033e 0xc5453b8817076e 0x19bc122831b1a0a 0x207c2fd829d040a) (w 0x208c40881fb0c9a 0xaac416834f0c02 0x4c00c86a50efe 0x1a044148671003a)) (q (w 0x4c00e873d0b7a 0xcc39145bd8032 0x1dfc64a88290082 0x1f2c2de881b0b0e) (w 0x64009801d0e7a 0x104e2098d328b0f 0x15922dec06b1495 0x135c314468188ce))) (q (q (w 0x15b61d9856d094a 0x2afa352c1770785 0x135c32e478d818a 0x153428584b890d7) (w 0x142c5b048ab878e 0xc4c18e83a6923f 0x25e66a585c8874f 0xa7450483df0725)) (q (w 0xa744bc43df837e 0x15f41e383de93f7 0xe1c2c381fb03ee 0x161c0df89fa87bf) (w 0xf7e1ef85a7070e 0x200a4fdc4d713fd 0xe1c2c38c9506d6 0x1dcc5f187e694ff))))) (q (q (q (q (w 0x7e400e834f06aa 0xd0c0fb80190026 0x191c53f88288fcf 0xf7c25387e7105a) (w 0x1444400800c87bf 0xa443c80ab0206 0x5344f4855510b2 0x2f4434d874f029e)) (q (w 0xf7c40d8079053a 0x6fc22e88231022 0x14e2014c3870b0e 0x267431d85a718fe) (w 0x15543a4874d11da 0x1174338877b0366 0xdc4416851b0686 0x105c1b787f10482))) (q (q (w 0x4c3b980291016 0x2d221efc01d0032 0x8144b3879f0e6a 0x135c662877f0bf6) (w 0x1d243ab8a2b191e 0x28b42ff8a6f0e16 0x1e1407b83df1036 0xdbc41687f10a36)) (q (w 0x1dcc20b834306e2 0x64009801d0482 0x202c411881103ee 0x25ec2be42418052) (w 0x11740fd81f706e3 0x1db438d859507bf 0x230423a83c70792 0x2d2425784ad10ea)))) (q (q (q (w 0x90430188231022 0x11d601989f8882f 0x10fc503844b14c1 0xf7c01083c707aa) (w 0x164c2e3828b053e 0x4c00e84751052 0x1c44253845d0032 0x15540d687370e4e)) (q (w 0x14e6463874908ba 0x15bc460876d07bd 0xeec01988290b26 0x17342ef8723078e) (w 0x12bc45d84ad082e 0x64009801d0a72 0x273a1efc2410c06 0x205c20bc4e106b2))) (q (q (w 0x1f2c07b845d14f2 0xf7c08284751052 0x906014880b0482 0x334a1efc45d082d) (w 0x105e30c83fb0996 0x1c8c23c83b90c96 0x1d94327882907be 0x64009801d0482)) (q (w 0x906014880b0496 0x1d9423c84170771 0x4c00e882d0a26 0x904325824b0032) (w 0x202c32780291016 0x32c27a42418052 0x12b6327880a882f 0x1c3447d8ad7142d)))))) (q (q (q (q (q (w 0x13841ac85930c0e 0x7ec0fb84ad1052 0x205c2fc802908ba 0x8ac1f340298482) (w 0x164c386876d0b8e 0xedc22e83591716 0x90612088170457 0x20b412086471051)) (q (w 0x136c4ec40298052 0x12b62ec89868483 0x25244608a931031 0x2f6a105c20b0bf6) (w 0x207a29cc1bf053a 0x16c22e6c0290ca2 0x16c610284171296 0x2f82338c4f90949))) (q (q (w 0x1cb4134870d0bbe 0x2fc0788817076e 0x7d40fc831305b6 0x9242f9858700f2) (w 0x192441687e70c0e 0x207c2c98c951006 0x173439e829d0052 0x92600c8013003a)) (q (w 0xf1c124864d1051 0xe32124c029103e 0x192441683a70fce 0x20a440687770e02) (w 0x9242be85a70c9a 0x207c0fd81f7053a 0x742e6873d0052 0x2032124c0190026)))) (q (q (q (w 0xe9c14e883511f2 0x193441688290c0e 0x1cf4014881f0c92 0x64009801d0b9a) (w 0x190417a40298b4e 0x2b041dc87730c32 0x121c23783b7090a 0x6400981f9003a)) (q (w 0x92e40d824b03ee 0x200c0fa81f90fdd 0x1e464a824b0e46 0xf5423a84011052) (w 0x206c014857d078e 0x1cf40fd81f70492 0x161c00c8013003a 0x13e40c940138b9a))) (q (q (w 0x7629884b88033 0x2f9a014c12112c9 0x7f465741938026 0xbac1c682370552) (w 0x38c0af8065053a 0x1bac3638a430efe 0x18040b787a50e02 0x12f407b81270ee6)) (q (w 0x1d4c3f881b1139a 0x64c285852f0a62 0xeb4202864d0e8e 0x4c1d783f907fe) (w 0xeb425e41f5835a 0x25dc0fbc013075e 0x2efc0df81b9139a 0xfe41ff840503ea))))) (q (q (q (q (w 0x12f20fac4a70026 0x1dcc3f881f98266 0xeb43a9834f06aa 0x7d60fa8013075e) (w 0x1fc44bb853d0981 0x129c0df81b9139a 0x92629784b883f7 0x10140fa81fb177e)) (q (w 0xebc1fc83ff075a 0xc7c1a241f58026 0xeb412441fb97aa 0x342124c013075e) (w 0x1744056862709c2 0xbac4f38049004e 0xaac17389bb027a 0x23342fb8773026e))) (q (q (w 0x66c37c88d11292 0xc741c786f70d52 0x18fa013c0f70fe2 0x5840c34049856a) (w 0x14240cb80e303b6 0x1d541898af50d5a 0x15444ee87f1026e 0x12f4285853d01ee)) (q (w 0x1d1c5df8bdf0972 0x27a41ac874a832f 0x8402481968337 0xeb41d58bdf033a) (w 0x9245df81f5075e 0x10141ff86470e8e 0x9a0cbc01307f2 0x12e425e850b0a7a)))) (q (q (q (w 0x1a440f78722804f 0x49c2a8877b09c2 0x12f4013850b01ee 0xe3c37f87510972) (w 0xeac0cb877f063a 0x2efc0fa83af075a 0xffc32387470492 0x9e00983f9080a)) (q (w 0x4c0cbc53d17cd 0x676013834d0fe2 0x1dca0f7c6470e8d 0xebc1d6819d0092) (w 0x164c58440498026 0x26542a8874b11a2 0x1c8c00983af0756 0x142c093877b0cd6))) (q (q (w 0xebc1d684b9097a 0xffc1248bbf03ea 0x1dfc009840507f2 0x65c3f840498092) (w 0x4c0248773069a 0x2f9a013c1ef004e 0x2d2c2be40498a82 0x18f437d85a7135e)) (q (w 0xeb41d8829d0726 0xd5425c850b0026 0x4c1d783ad0fe2 0x7e4013875303ea) (w 0x65e00983af075a 0x1de40b9c5a702e5 0x4c1d683b10c7a 0x6761a783930dee)))))))) (q (q (q (q (q (q (w 0x142c26080f714b1 0xe4c37d8699033a 0x4c1d783ad053a 0x9c3a9834f03ea) (w 0x22f20cbc1970ee6 0x2d144f6419d89ca 0x12f407b81270ee6 0x1d4c0fa83af075a)) (q (w 0xfe40cb89cd004e 0x142c009840507fe 0x25dc25e41938326 0x65c4e6819306aa) (w 0xeb420280270ea6 0x4c1d783f907fe 0xd7c3b94027894e 0x7dc253812712ee))) (q (q (w 0x30c06486608327 0x12844a48b88832f 0x16c452e87230d7e 0x1dfc3b982ab00f2) (w 0x1fc400e8bbf06d6 0x101410f877306be 0x129c1d783f90756 0xeb41ff81930ef6)) (q (w 0x88c00ec2150026 0x33a4033888c83df 0x274c11982af055a 0xb5a0fac205033e) (w 0x1dfc0fbc2b5064e 0x2fc25087230196 0x18620fcc3af0756 0xc9c2f88a950c9e)))) (q (q (q (w 0x193c3a34223856a 0x1afc3c485930493 0x7e4111877f14ba 0x85400e81ef00f2) (w 0x10140138b7f075e 0x18c40c9877b07f2 0x761d8801307fe 0xbec09986510a95)) (q (w 0x10140138b7f075e 0xeb400e834307f2 0x7be00983ff0c62 0x12742f885050c31) (w 0x1dcc15f85b10e46 0xeac20282c103de 0x91c0c9877b075e 0xeb400e857d0b72))) (q (q (w 0x4c1ff86310762 0x129c3288c30803b 0x9c5bf801d0efe 0x4c1fc840507fe) (w 0x31ca00ec1930ef6 0x4cc024419380f2 0x18c400983ff080a 0xebc1d684bd0a86)) (q (w 0x19445df40498026 0x9c5bf804903df 0x4c1fc840507fe 0x9c3288b7e8093) (w 0x4c1fc840507fe 0x88e45b824883f3 0x23943bf8bdf0cb9 0x234432787470c0e))))) (q (q (q (q (w 0x88c3d2879d0dd6 0xeb41d584bd01ee 0x740138b7f075e 0x2efc02487730c02) (w 0x10141fc83ff03f2 0x129c1b5401d8026 0x742858be68093 0x192c5bf401d8026)) (q (w 0xfe420283ff004e 0x7600e87530026 0x12444f084ad0e55 0xc841048d0283f3) (w 0x1282104c5fb0b36 0x4c1d583af01e2 0x3c463488f48447 0x31a44df4247856a))) (q (q (w 0xad427089e1017e 0x2efc32483088493 0x17c430285930492 0x11bc1d783b1056a) (w 0x29a43a38bef0e46 0xfe4202801d0446 0x134a124c01307fe 0x17d42b5424b88de)) (q (w 0xbac10b8356855f 0x33ac50084af05da 0x1394270860308de 0x10ac4f142db89ba) (w 0x178416d83578792 0x2b142b782070402 0x1bac46387110eba 0x17d439787250e56)))) (q (q (q (w 0x2ea468042db876e 0x1c3438588c1118e 0x11bc1e48453142e 0x3dc05843a78c06) (w 0x2463587530e7a 0x34ac4e68649198a 0xe8446688c71682 0x2c605f860308de)) (q (w 0x20d41d8c3131679 0xe9c1fa80b10f16 0x78c16d8493017e 0x138427284dd177e) (w 0xe8439082af09ae 0x1dcc2fa846f0582 0x9241db8ac30042 0x1c8c53487470b26))) (q (q (w 0xffc00e8bef0446 0x86009840507f2 0xe9c5df80b107e9 0x124c26b84e109ca) (w 0x1d5c3af895d091a 0x842ec86090ade 0xe843908593076e 0x17d45f7846f0582)) (q (w 0x101400e8a690e8e 0x1c8c00983ff07f2 0x8612487730446 0x2c622e83591ab5) (w 0x2adc2ba82c30f35 0x17f448d88c111a2 0x32543a34223876e 0xffc00e8bef0082)))))) (q (q (q (q (q (w 0x926009840507f2 0x9245bf8c2f03dd 0x745f780410e8e 0x4c20283f907fe) (w 0x27f20f7c0210efe 0x1afc03c8b6f13be 0x3943c4877b0d2e 0x7bc3918721017e)) (q (w 0xfe41ff801d17de 0x1dfc1028013080a 0x203c18c84a10042 0x7bc39183af0756) (w 0x164c010877f0026 0x92401987468493 0x745f781ef0e46 0x4c20283f907fe))) (q (q (w 0x9260da8b2c83df 0x53a161c1b11659 0x1e0a1d0c14d0dea 0xe9e2ed85d90b96) (w 0x48c3b243b98c46 0x3ac16b44058232 0x1f403d87648857 0x1216060865888eb)) (q (w 0x145188c450019 0x331c421449185be 0x540f744ad9122 0x1be446886288983) (w 0x5dc37784a089a7 0x2a022a8c2dd0a97 0x2344684456b8382 0x6d41ca45b19292)))) (q (q (q (w 0x81447145cd8536 0x245c24645d18182 0x18162fc891b1182 0x194a304c5ef0aa1) (w 0x31ac564839d0ac2 0xb465fa82d10676 0x9841688c630949 0x1a9457542d197ea)) (q (w 0x224449c82d08677 0xccc43442d19086 0x189e30d86528c33 0x22b430c83870a86) (w 0x1be231fc36b0066 0x2d6c2c984d7167e 0x19444568869094a 0x7f431f88a30c9a))) (q (q (w 0x84401d82d30626 0x19c2108c7e304c2 0x6fc30c463f98c6 0x186431f88a28c33) (w 0xb4c13087e30422 0x98652082368423 0xb5a169c4d70959 0x844304c0f10c12)) (q (w 0x846448884305a2 0x19c2168c0f10aa1 0x186616082130076 0x186431fc0370425) (w 0x22ac50346198582 0xb0431f854a8c83 0x17dc18e85b08c7f 0x18fa352c505115a))))) (q (q (q (w 0x135c352463f88f2 0x24342c98b3e8d4b 0x1a9626b81fd0d4a 0x9b428683b50d75) (w 0x8cc11b8b430a9a 0xb7c454845d140e 0x1a9435f870d0e96 0x135c0fe863f1136)) (q (w 0x186445187e300f2 0xf2428686128c7f 0x281c2a680c1018e 0x1a5c386874b13be) (w 0x117403c88831152 0x152460d82ec8d4b 0xb2c18c80c1018e 0x1a944a485b104b6))) (q (w 0x41401288ad0bee 0x7f444188a90c06 0xaac3f180790582 0xecc28382328d4b) (w 0x30406384a10a92 0x96c1658319017e 0xaac03c89490b62 0x25b8bee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,548888),(4,123705327009940),(5,14020088513050674995245),(6,25389877416323669033009156),(9,163),(10,119860593524869),(12,123709488275637),(13,119860593524871),(14,118207298977924),(15,557139516457533563772435832965),(16,99515601305732),(18,139100301754455),(19,968354193227153473),(20,1013428126947205273),(22,103366240837765),(25,16980287575),(28,887315241612025989),(32,16979255381),(33,11437553347727475515439),(34,111225750629473961313321008),(35,4685909879624235917343),(36,118209647484953),(37,122060220833927),(45,6494006103054195196039),(48,116560514719828),(49,59847953106111429574983815),(69,389327891109150983242244042177918917541894),(72,202317522141249),(73,1878064823536468036),(80,7674764377299790995598),(82,67707446749695258907492488),(86,86441664369572614550757395),(88,68725986992198),(89,968389382498410646),(91,169328817643570),(92,118211594543254),(93,292173496603584993957834391574),(94,118209647992979),(103,436886550471802888),(104,3099161102320341663748),(131,983027758704023976657954267140),(133,8117526762519073652884),(134,15237582609869884022815),(135,11437512798288398925831),(136,1823994134176800772),(137,51513223638715148703515830934464299026),(138,13221601412),(142,6641544022998964535348),(148,9297983259302731743356),(161,869295344940499094),(164,10330424396850718212115),(177,69824827482160),(178,2150145887743171664255145149112326),(180,76472675441733133778714769),(182,783720904035360915),(183,14093884498192558989367),(185,124258102403111),(186,106113140965524),(187,117112082899092),(188,3579082729298489434143),(197,8228238752157246062732),(200,106389051217820016693207063),(201,1261054628464893974),(202,175926223028284),(203,14942245541958624911366),(204,35061247124809994111172640),(205,563003285909970976),(206,14021056788619827257421),(207,169328347856916),(212,8265145767599376162974),(215,864777999537676313),(235,58337681405932862709162129),(242,3579091739247865643088),(245,14093884498193632993367),(246,4021795574920528740398),(247,9798992004),(248,117112082309213),(249,1134986279256858705),(250,762660528621452742238228652052),(251,7121267470701176307860),(252,309520072655024990792576172052),(253,1000352270420319868178714255392),(257,35061985084641086548377605),(260,1711537191580508205),(261,1878060421798330373),(262,12148121733),(263,12081004709),(264,1144005023517802548),(265,12080947332),(269,1324087980348203014),(273,15385147566806520184885),(277,8389402709),(278,1148555357825917087),(285,16913375373),(286,262462935697633858557747453961),(288,14020088509751603503195),(290,2398355985748044693552),(291,117110270763140),(292,38388006850631808615440401),(293,391859900516605972),(294,292768064666509362),(295,49183829430838356197426626065659478020),(296,29319661241965289094381599),(297,1711563579859542061),(298,227057674674255),(301,4649995329365022017608174351665094393474613273),(302,1603345245595476013),(303,105015844151461),(304,1771049578256566239240),(305,4685968444013859553328),(306,16980287669),(307,1067474069577007252),(308,4280131067741139927048),(311,93696104699460627078701094),(313,990909029164556421),(317,5152281742740121750094793346826382),(318,62871226944392128122421384),(319,139654017433777),(320,172884213936292865381750220276428680904708),(321,8191178623676855869590),(322,7047444454062500708488),(324,71937838568131166416920721),(326,292766962805800977),(328,122113314269300151913193504),(331,139102448681024),(337,869296994543485073),(339,100616857968790),(343,4612235516961729716306),(351,837769598330101906),(353,38388006850631808615440409),(354,1387141674136010772),(358,572022029701013535),(359,210563859578960),(360,117112082759861),(361,9371828764246891200564),(362,202318528774209),(364,12148039828),(365,6916611192499949217855951417655351),(371,1396149973036613654),(375,287228385280165408339654811668),(376,7181353014),(377,12819161239),(382,824256600089026710),(387,14093884494344268242999),(388,1144052860663316661),(390,815249399357816980),(391,4280140080439831953476),(392,981901280825409620),(401,33617838315919746318186210713438112594703291891750),(402,37480611392548597437677612),(403,869298644079460514),(404,106115557081250),(405,103915996954786),(406,8194407948685255838303909260394528),(407,139100905914530),(408,4686022498755199877167),(411,139100905013300),(412,9408965499558397796542),(413,7859258830838087975044),(415,1441187619047473169),(416,9298023808193998979227),(418,14905446628856175190060),(419,8117414157133347430533),(427,103375259033023050030809143),(428,229256563794005),(429,14093884494344268242975),(434,311992928795602618697247981598),(435,4058720597062371901472),(437,99512312578073),(440,13577821560628807827536),(441,12987985061900917964832),(442,116560514179156),(443,1148522920622260386),(444,1148522919883980959),(445,11437373174605322559519),(447,1013422626436186257),(448,1139534412930875540),(449,1842008532686258180),(456,240188780329896536974230421536),(464,5679282683805473255366270824546310),(465,24696938593),(466,1540295950055694403),(467,67627213619285),(468,999917325649100932),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,990891434562453565),(476,14020088509751603462229),(478,186922815889428),(479,7220825050611112224958839314137134),(481,13691822212),(482,14228693124),(486,1468220762757849094),(490,117661570228358),(495,68725987065941),(502,38387453493361538668937248),(504,968389381894627481),(506,15053020595190753755202),(508,923326993851793540),(510,76774648682762601346883737),(511,932334193106534532),(513,26296534901072136656592904),(514,7896030706402270937174),(515,948300457841229042642370093078),(516,170978420629512),(518,12618104422856517148694),(520,118207567093831),(521,180326148710470),(522,7220825050611112224957739265540132),(523,186922681409561),(524,87421443276936),(527,48362678163893039741845636),(529,9408979009256023130260),(533,959370086871089305),(538,8377516618003416995251042719547396),(541,1531274456545656852),(542,16980287635),(545,77078245381397841012424894),(548,123159329734855),(554,139100301033524),(555,12987985061900783452168),(557,1585320400853245984),(564,7932987261437885997188),(565,99516540985494),(570,7895895594564756512854),(577,11437661434119002185778),(578,118779396986059571631013892),(583,1842030525603495980),(584,6287762404088583343475557809569796),(587,120960709206164),(598,9371936889123069657140),(601,1603345245595672612),(602,195720855248981),(603,14966907031),(608,981897982155833478),(611,123707138752564),(615,14093884489946423025695),(616,169328817659957),(617,1445724207111176252),(618,12986944727638752878617),(628,307041169819187842248950251586),(634,186922681409556),(639,240188780588150954005828599833),(640,76472712533407705502777368),(656,945889557857643590370040889423),(658,2555846082366163931527589801771038),(660,990910129817165977),(666,9408843898519966613556),(668,3578961104068319281160),(676,262463237744594294381683556356),(677,117112082571412),(680,959382181968781460),(692,3984857043629741932592),(693,1441205211435073553),(694,114855811842966640824647717),(703,11363757363134139375652),(704,314474551308705532734266056724),(706,68010194853064910488985750),(707,12886237208),(708,15975452360722967076886),(709,38388006882169101775986713),(710,8191322731718106095766),(711,1787976336301154310),(712,180325275869189),(716,1135023659967586357),(717,1711436586065240109),(718,980559736975376149370165018682),(721,15906472108),(722,1648386740299874350),(730,1148555358832550047),(731,12655038427455247786006),(732,139654017433774),(734,32039670540121858879070212),(740,202317522280496),(742,1441187618913247249),(743,1396180210076278806),(744,4280036467407403032595),(754,128150638416193211930918962),(770,1878051627853185060),(772,14295728309),(773,14020088509751603200059),(776,139100301295668),(777,54500497985455042025896464396077563908),(778,122060489285782),(779,1148555905367113890),(780,123709353664565),(782,1391626030229389320),(783,48362678163844655122612260),(787,139653010686077),(788,1711436585126035516),(789,1720444883154100286),(797,1720444884026638398),(798,38387453479834795660148768),(799,628940340967644112762646282293),(800,871608927507161874070652977160),(810,12618104422856248451091),(811,38388006895662306659917849),(812,1769950938648330244),(813,1787965337157812228),(814,208915598884956),(815,9334876759544845877272),(816,1823994134176776196),(817,3318039),(818,107606942254149055151636500),(819,1878060424416108612),(820,117112082825369),(821,4612122914324849532953),(822,1013428124531286169),(823,531460493849042991),(824,123709353918612),(825,15237542059880044871702),(830,3318031),(831,3481873),(832,8302034753246612160657),(833,3547409),(834,169337474687026),(835,195720318058549),(836,195721459155021),(837,3318037),(839,999917327528419478),(840,19647332235236435579551764),(841,3350807),(844,3449113),(846,3514649),(847,3547417),(848,120960977641668),(849,86441664383096057816621070),(850,5152140605484318624935549212221493),(851,14093884489946423287870),(852,3383583),(853,11437553313092724842521),(854,3547423),(857,1261061223655587857),(859,3252519),(864,436900845263814673),(865,12617964804669589348377),(867,3547433),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,118209513840790),(875,2531609),(876,436900842579329041),(879,1715930835213123604),(880,2548009),(882,3137847),(885,3547447),(886,307041169708493863709275947074),(888,15237447501881062907935),(896,3547457),(897,3252551),(899,10921796579615731417094),(903,3023177),(904,3481929),(905,3514697),(907,14942340130748496445506),(908,3468379744108645072903),(909,14610298737421724516418),(910,126035018231867610875183154),(911,7932924198398115102855),(915,3481969),(916,118207567093843),(918,180324605132825),(920,11437661439067005837365),(922,3449175),(924,3514711),(926,864771401797632064),(927,262472305979671137239970709570),(929,1013431426019229760),(930,23891435597),(931,1134987379439861884),(936,3514721),(937,1143994578694602878),(940,9371810781190369230996),(941,3449189),(942,3481957),(952,3023201),(953,819735405523927094),(958,1008886589873487968),(959,810728206269186100),(960,2951794321361308139528),(963,38387896309796549140422687),(964,229255422582804),(966,14647097636781151133702),(967,7084373967159050666048),(972,4686004483257111658532),(973,14021128846213328175164),(981,1711563579859804237),(982,229252738285621),(986,2576128490155799620174094440783916),(987,99517748904073),(991,229255959896100),(992,186925366075477),(996,9371959417570392973447),(1001,14295670931),(1002,202317387898928),(1007,162732083355656),(1010,238047488950297),(1021,195719647109125),(1024,123314344747336099095494722),(1026,959382180089503892),(1027,195726291075125),(1028,10201726985),(1030,202318529019952),(1031,8389099573),(1033,7932964725840985636894),(1034,572025878327517269),(1036,1387137825643855877),(1038,35062243352584862296473608),(1040,116010624778388),(1042,14093884494345342033979),(1043,414379000178802696),(1045,3579060201954503729177),(1050,208915598884924),(1055,104465887019047),(1059,959366238378950809),(1060,12654997893409333985302),(1065,180325276221465),(1069,540419908648873741938555603450339256377365),(1074,14020088509751603486811),(1077,208922041360506),(1078,9408663734191759048854),(1080,202318528651281),(1082,983027758704023976657954193412),(1083,108312164221061),(1084,15089828501747556081668),(1085,1144014365272825887),(1086,7859263343234412232836),(1088,38386863152510234679238678),(1090,6752319063033396625460),(1099,14020088509751603191861),(1103,232759023920584092863374237704),(1107,14647106646730057334788),(1111,180325745983495),(1112,2892057),(1113,29319919527889374464360468),(1114,104465887043734),(1115,14093884498194169839678),(1116,14093884498192558907423),(1117,12618104422856248696854),(1119,1720444882952806462),(1120,3416421),(1121,3023205),(1122,1148536116574019782),(1123,3383639),(1124,2810185),(1125,1481735960290443286),(1126,3383607),(1127,14093884498192760234015),(1128,3416445),(1129,563003285909766176),(1130,309521886338974382107604516944),(1131,968374535467376775),(1132,66498963579883553704525964),(1133,292182262238226981049451331604),(1134,13023973324872827199510),(1135,12655038443398636167190),(1136,8302039248048467902494),(1139,1333149062249586724),(1140,12544308438262644121620),(1141,1148536116573626521),(1142,3383679),(1143,3137917),(1144,9371954918370355814558),(1145,7822108621017824526366),(1146,117110270763172),(1147,572004987136565279),(1149,37783433390989184003178576),(1150,16979329088),(1151,8322285632),(1152,1013397337601654920),(1153,869282149525799048),(1154,12618144951404469870623),(1155,8117526762517664243845),(1156,309521886338974364513270726688),(1157,17113776192),(1158,8456732736),(1159,4685909894469455069254),(1160,163284725137456),(1161,711647912471830561),(1162,2548021),(1164,1148518522240098454),(1165,3416405),(1166,572010485164728405),(1167,118211593625671),(1168,1445708813008764960),(1169,314471831225602389870454898708),(1170,3449173),(1171,1013428127752511638),(1172,1148536116775370900),(1173,486442088486084625),(1174,14093884496543291547703),(1175,122060220833942),(1176,689133215487098910),(1177,2629943),(1178,7464798320405253933118329161383968),(1179,6715303975492518330420),(1180,9371635122109512581172),(1181,262470492037476332793191841836),(1182,12617949331),(1183,117110606307475),(1184,716156463458975880),(1185,84122639433780),(1186,139102516822164),(1187,14905541226988472623148),(1188,3416373),(1190,1139528367697461300),(1191,139102651064468),(1192,187473980850229),(1193,53881774448660),(1194,9371963917873096016038),(1195,8276169015705756936495346720817218),(1196,990909025943101573),(1197,162731278065689),(1198,3514709),(1199,25692699239112873404039188),(1200,122060220833990),(1201,88520954478622),(1203,520010609877164609504174015098626918088735),(1204,116010759012502),(1205,130868618288730361081012232),(1206,4686036009554215944240),(1207,38386973832963681350492182),(1208,10367601624420723245078),(1209,815239503753027635),(1210,968358042658701342),(1211,689133764974657566),(1212,4058720581118245339168),(1214,87971199090697),(1215,84122571907081),(1216,138546250383427),(1217,2576175541550174941234547688718396),(1218,1126021967063433394),(1220,116561185587284),(1221,116556688949312),(1222,15385147574503101579341),(1223,2531625),(1224,1585320401322909721),(1225,58035191665068833410031680),(1226,117112082825309),(1227,4686035992510107934751),(1228,11806488200064138477599),(1229,11806488217657465503775),(1230,3449161),(1231,3579091732649654616072),(1232,139654017458350),(1233,3579091732649788833800),(1234,38387896201690914952200230),(1235,231452566929416),(1236,11437512783995016241190),(1237,38385793119740276307787798),(1238,9334863232798682423321),(1239,3449129),(1240,3023145),(1241,486432743442661412),(1242,38386604798997516188327944),(1243,1932097572764778528),(1244,309521886338974382107604418637),(1245,11363716799950899028004),(1246,114861087508183985141809188),(1247,100617461989524),(1248,720660062146297908),(1249,2793801),(1250,11437553318590417354790),(1251,11806488200064608370720),(1252,11437512784544503603238),(1253,8117414157133347471493),(1256,6004071144966971833987800838209544),(1257,162731278073894),(1258,118211593429015),(1259,139100503318661),(1261,38388006895662307465281567),(1263,1261055728110739476),(1266,287221736446443471758726299680),(1269,139102516822169),(1271,103366241173637),(1272,28412966877248818111520788),(1273,391858251249369095),(1274,1540353673946251286),(1275,8191075032088595030158),(1277,186931808477266),(1278,89464421622464652970622982),(1279,186923151433810),(1280,14647106643980540108804),(1281,103366375415972),(1282,76166975773704256911294488),(1283,180326417088520),(1284,180326417088537),(1285,936832844864536709),(1286,3547445),(1287,118211795656797),(1288,15237433991081979469849),(1289,12618104422856248205331),(1290,3984933619668022067232),(1291,180325611864134),(1292,139102448779348),(1293,1391629878721413128),(1294,2924873),(1295,162732083421222),(1296,2924841),(1297,1445714860523782161),(1298,103366375415941),(1299,99517749108884),(1300,120960573808661),(1301,22012502021),(1303,38085258972469627871150124),(1304,1396163717401862163),(1305,292768062317445137),(1306,554659404806624820135881441416),(1307,2509049960989184098336),(1308,484581366492117963356714798398534962233388),(1309,1585320401456848913),(1310,1010265461440143036158426234912),(1311,3481897),(1312,1337586683192983560),(1313,11437553318590417379350),(1314,15975263202941212065817),(1315,1261038134381191175),(1316,519972560624373215246038185125622944579628),(1317,32039670540121858879045636),(1318,19647332181193240051105812),(1319,563003285909569568),(1320,12618144956902162473030),(1321,226502952484872),(1322,1445673074249875464),(1323,19647258394216945212899336),(1324,153933775577110),(1325,10330415389651463372805),(1326,162731277991944),(1327,8117526762517664358547),(1329,29319919505397767626555414),(1330,1445708812874547232),(1331,176475173421064),(1333,1261055726567235591),(1334,2576106208444092040377174826680351),(1336,84122572750881),(1337,87971199107093),(1338,815249400700018821),(1339,139102651064473),(1340,117110941622422),(1341,1878104410853965909),(1342,7859123705255805616180),(1345,68725651447890),(1346,19647332212727234408218646),(1347,193520556818464),(1348,4280131067739663286308),(1349,118211795779732),(1350,4685968442363652587568),(1351,14093884498192089227295),(1352,855784546461016217),(1354,12617998517),(1355,9371914347487110922366),(1356,162730942447641),(1357,8191300233512520171572),(1358,64383085150145370989338758),(1359,38388006990268139162959920),(1360,1144019871287582878),(1361,963857191877664901),(1362,77077359820568918949675170),(1363,1441205211435089937),(1364,572025877857533988),(1365,1013428127752904902),(1366,1950085029480923153),(1367,130856045297830),(1368,118211594076295),(1369,1603468390025166868),(1371,186922681647124),(1372,1139548158973935725),(1373,1648386740299874343),(1374,99515734925349),(1376,26297162157935633918795784),(1377,7248314385),(1378,195721458909220),(1379,91819959591047),(1380,815249399827603589),(1381,14093884498192089145375),(1382,1071978771534889126),(1383,999917328065290393),(1384,815239503753126021),(1385,1531287650819547156),(1386,529896674200279170007562338438),(1387,124255954919495),(1388,124252263604263),(1389,9372081014208897974367),(1390,968389380887953558),(1391,968373436425642131),(1392,87971199107205),(1393,139100368961689),(1394,106115020128404),(1395,104465887019183),(1396,959366238378860676),(1397,959382182505652377),(1398,37783433390988083417710640),(1399,1144031963700273247),(1400,70617630862870124648000514912680034308),(1401,22012264465),(1402,968391031027835033),(1403,38388006981259840262373424),(1404,180326417072145),(1405,100617260548231),(1406,139647641436209),(1407,117657408553009),(1408,115457101737132000979460127),(1410,100617462079638),(1411,963870386419851397),(1413,194065949990934),(1414,4462655056205441690649825123549268),(1415,1013431422462099592),(1416,176478864810032),(1418,83572547788824),(1419,202315508604967),(1420,138548129792049),(1422,1720444882952806479),(1423,140200014921903),(1424,104465887043719),(1425,100617260753055),(1426,100617461858341),(1427,83572548050968),(1428,122060220457110),(1429,959382179284066437),(1431,1148518522240098457),(1432,1148518522441425049),(1433,9297978755151536250903),(1434,7896021713497137275014),(1435,14093884498192089202719),(1436,1351821),(1437,563003284097826848),(1438,990895284262535316),(1439,1878069771338743844),(1440,1540278906819895303),(1441,180326417072136),(1442,15237582613718174720022),(1443,27808430103891370167140360),(1444,7221384605554088682794637695565828),(1446,14647012062339038109700),(1447,14093884494344469831742),(1448,15348222541916635693063),(1449,3579091732647238639638),(1450,138003139313814),(1451,130868544510761265497579528),(1452,130568674428267821642678304),(1453,175926223011872),(1454,24696938544),(1455,122060220211335),(1457,1585336894332592145),(1458,118211594150023),(1459,24696938576),(1460,69824827482120),(1461,11437512784544503373843),(1462,869295345343127702),(1463,1261055726097432583),(1464,12544308441011691626564),(1465,435579043755355389315240166094248790573088),(1466,959367338091905157),(1467,2576128491667288936085707345477676),(1468,1010274529158647972564272996414),(1469,21104029996757999467943174895263260718),(1470,990909030104211589),(1471,981897982156210240),(1472,950362887616233620),(1473,16980025491),(1474,35666890761360860283920409),(1475,180325611864089),(1477,68725986992164),(1478,1715907196317302832),(1479,13578452024990328553550),(1480,106113676853264),(1481,93696104730988573316341785),(1482,10330568530181138620424),(1483,1603350194606063684),(1484,19949268479188366558019588),(1485,12987070831176964505632),(1486,11363757363133736697901),(1487,208915733127228),(1488,14020660519682112651324),(1489,1711436585663029340),(1490,968387732626989206),(1491,14020088509750529499195),(1492,1603345246266236933),(1493,1819512527936503857),(1495,102762089250996396344156183),(1496,9371617095063800545304),(1497,64381978300462753186365464),(1498,195720855248932),(1499,162730137034769),(1500,114861087508183985142071364),(1501,465525886210949823445525536671426419040260),(1502,84122572824712),(1504,99143944872889204607090694),(1505,1720444884563615838),(1506,287231409033736142291944603668),(1507,3579091735399238991880),(1509,945892580172179116144766607392),(1510,1477234009393643528),(1512,233652730994696),(1513,1139532215585275928),(1515,162730942341125),(1516,3578961101869296041992),(1517,1771049578256566222856),(1518,15906414724),(1522,120960574455955),(1523,8191322731717166416004),(1524,76167972019532010070442038),(1525,4686035980413802307632),(1526,1477228511902687300),(1528,2398355979149968146440),(1529,119688342092277903713206338),(1530,959370086870884500),(1531,1477234009930588228),(1532,981901830849675412),(1533,2951785314162053398536),(1534,117110941868213),(1535,1715935236951130180),(1536,117112082432132),(1537,815249399357276221),(1538,9372080983420290474079),(1540,15348708936173010460720),(1541,119860593524933),(1542,959366238379032738),(1543,122408425186410819356295234),(1544,1837515932202229766),(1545,14093884498194169970782),(1546,187471430713369),(1547,14093884496544365264951),(1548,8117490733720645304465),(1550,1771058585455820980232),(1551,557137400726875964603970633879),(1552,138000857333908),(1554,1765458338164301830),(1555,117660697198678),(1556,1265564827913945120),(1559,68725986992181),(1561,12986944721041146249247),(1562,11437274089914821238809),(1564,9297875169613139968124),(1565,100617462005910),(1566,815249399827603604),(1567,720660063086247957),(1568,233653603532848),(1569,115154464449357872502439956),(1570,11437373172956055117849),(1571,162732083298312),(1572,117661570228361),(1574,13023932792477858807830),(1575,292183169190877664491052728342),(1576,116010758881415),(1577,162731278073864),(1578,87971199066245),(1579,968382783818088601),(1580,1657384043010195473),(1581,959370086870941849),(1582,486442092244508689),(1583,87421443252359),(1584,4058720595962860273696),(1585,13221855397),(1586,87971199090823),(1587,1387144422915153940),(1589,99517748904068),(1592,12986944724889504325663),(1594,720660063086321797),(1595,118211795796118),(1596,529893651738219230689976533126),(1597,100617260621959),(1599,180333262413849),(1600,180324470562833),(1602,15237542077474378661910),(1604,37783285731457754636484630),(1606,270246217769156616),(1607,1585336894333091927),(1609,887312492832915590),(1610,8389140533),(1611,120960574963845),(1613,10330613566177009647636),(1615,140202162667727),(1616,1148542163686572198),(1617,1139548160517644476),(1619,887297097791078533),(1621,815239504155844755),(1622,100067236438167),(1625,959367338091815044),(1626,67706598221985866740383840),(1627,120960709206149),(1628,999917327058518166),(1630,3578961118363514093593),(1631,20771337592410081520240230993746149422),(1632,990898033041604756),(1633,11806353092076257017881),(1634,120959232549017),(1635,120960574849205),(1636,14020088509751603454037),(1637,162730942431257),(1642,4280131067741811032132),(1644,14020088509751603241019),(1645,32038674285319895036256262),(1646,869295345343234198),(1647,162730942308357),(1648,202317387915335),(1650,14093884494344268259387),(1651,7140254969859233053838438837116960),(1652,217710416314417),(1653,119688268305299409180672066),(1654,96716463916146133651742743),(1655,869298092913451057),(1656,981897982156111924),(1657,855784545655709831),(1658,202317387923521),(1660,8265132189720754159640),(1661,1135026966690889852),(1666,14905446628856040955950),(1671,88520953937936),(1673,1008890439170834528),(1674,88520954216478),(1676,1139532215585603648),(1678,815235105438089240),(1681,2150175606465360032561456377667590),(1682,869299743725289634),(1683,824246703410585736),(1685,15089819494548301324294),(1686,14093884496544902135855),(1687,1657394489108856879),(1691,8301859076023881072764),(1694,202868284932156),(1695,572025878663061589),(1696,3023169),(1697,2150158272886700134584116373004294),(1700,123709890871443),(1703,572010484829118532),(1705,7896093772740442660997),(1706,1657394489108996143),(1707,1873511190358032392),(1708,9371662145907978174590),(1710,4259615216634865389204808041038199806283407404),(1712,2535563671855448907461402672087084),(1713,130855172726950),(1715,7084265880767993774144),(1716,4685968450060703891535),(1717,307041169819187842249151594562),(1719,391859900382593044),(1720,195728975102005),(1721,8153897781426228183120),(1722,180326417088529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c386874b0c81 0x96e23c807908ba 0x22a412d85051159 0x1a9444d84d71106) (w 0x7f426b863f10ae 0x96e30c88a30fc6 0x9ca177c2ab05dd 0x96c10982738076)) (q (w 0x3254456425b8582 0x111404f45078066 0x532053c1e1014e 0x16c608289bb0dae) (w 0x1d52109c2c10425 0x118c10a8553155a 0x1f141cc8afd05ea 0x74c0f38aef160e))) (q (q (w 0x135c2f78479035a 0x9cc250815f02b6 0x84c074802f0076 0x79e0fe86511146) (w 0x15aa29bc5370c29 0x226a22fc45f14ca 0x3a425084790a0e 0x79c109803b10d2)) (q (w 0xbc587827283cf 0x79c12d421381d2 0x14442288a6283cf 0xec01b84a084b7) (w 0x79c108403788f2 0x10442a641e79122 0x1340a6421187ba 0x290452e441180d2)))) (q (q (q (w 0x29c00a455380f2 0x52053c50309e6 0x2aaa30cc50309e6 0x13340b8463f879e) (w 0x190618c8548899b 0xd060c283410319 0x1852352c4531ad5 0x13cc24f46158a4e)) (q (w 0x1bbe07286708d77 0x1bd623e80df093d 0x325c2508561194d 0x127c018887c8e43) (w 0x13e43778c6502be 0x20a4391c0e503be 0x152c42347658c9a 0x56463283ab016a))) (q (q (w 0x2d624f8aeb0ac2 0x319463185610949 0x11f41d78a27108e 0x1c8205ac0b50bde) (w 0x2d605a82131042 0x12f2109c1b5067d 0x106c678433f8236 0x127a390c4c90882)) (q (w 0x1de624384d71286 0x4523bdc6511061 0x77c377818d003e 0x21c418987af1286) (w 0x1e8446887270c4a 0x164c2f984870f3a 0xd0c54887e8803f 0x24b431c8a8f105e))))) (q (q (q (q (w 0x21aa3c1c5ff0c0e 0x1e0c3ce801f11a2 0x142c32488430c0e 0x1dec23c88390bde) (w 0x1e162768cf08f07 0x1eba3e5c8151081 0xc8a3f3c3b71586 0x1e9432e816f0986)) (q (w 0x1bac4688a3f0e4e 0x181c17386e30dce 0x16ac5f583170b26 0xd3c14e896d0b52) (w 0xcc4a647ef8c02 0x2102405c8390fe3 0x350410948118c9a 0x2bdc263481590e2))) (q (q (w 0x57c03e87af08c2 0x164c070829d0be6 0x1dec0ef881109ae 0x22e4477865c903f) (w 0x34f42e348238c0e 0x63414f84610626 0x164c03e802b0f5e 0x20440af860701c2)) (q (w 0x131c07081df103e 0x15bc2ef82ae903f 0x197442cc7910eb6 0x84a435c5f30c0e) (w 0xe9c157487d8e02 0x1f2a1d3c59308de 0x13e42538837129a 0x33c23e5c4d7098e)))) (q (q (q (w 0x1f2c41c852d09fa 0xaf456e47cb8992 0x142c496877a9107 0x181c32e878b11da) (w 0x23a441c488d898e 0x3544a1877f11ae 0x2214004815d017e 0x1e44492888d105e)) (q (w 0x17cc40f81df0cba 0x1f9a446c4c70c0e 0x3544a1877f00f6 0x22140ef800902ba) (w 0x164c3f3c81f105e 0x3943c1849e9157 0xc7c6b047838f96 0x25b45f585a9062e))) (q (q (w 0x1f2e300834f053a 0x164c30383310ef6 0x22ac3c188370c02 0x20f428584c7111a) (w 0x1dfa263c8111066 0xea43bdc1250236 0x7c41b47839006 0x208c39a84d7120a)) (q (w 0x1fa456585230f3e 0x181c442811d105e 0x193442087831072 0x192442186511062) (w 0x250a00fc81f098e 0x164c3f38009132e 0x193442087831072 0x207c26386491086)))))) (q (q (q (q (q (w 0xb6c3f34811803e 0x250c2378ad3055e 0x1fa40ea8159017e 0x17cc41e88331022) (w 0x1e0c41c86070b26 0x1924421864d1082 0x7e00f881f098e 0xdc2263c0d50011)) (q (w 0x1cdc02f805d0e4e 0x11f425785930efe 0x1174420846d0bd6 0x180c07b80331802) (w 0x20e428a8885105e 0x20ec08e87e90ef6 0x3174418405d803e 0x210c50587af0c96))) (q (q (w 0xf54487844b087e 0x11b426b800f078e 0x164c00f883b1072 0x144c140405f9082) (w 0x282c62e87ae823b 0x1914325844d1062 0x7c41d857d05e6 0xbcc39084428503)) (q (w 0xfdc2d9857d0502 0x33c2140c4d7003e 0x47442182810a06 0x21042f9859300be) (w 0x179c2f5847b0066 0x20cc54584a11072 0x17401180f7107a 0x17e26b801f1076)))) (q (q (q (w 0x23ec3b685d90125 0x24e2c985f30b82 0x1ebc02e80311779 0xcc42085931586) (w 0x47602f83b31072 0x1914421851b1045 0x21042f882bf0616 0x12dc5fc84f10996)) (q (w 0x135c2bb83cf0af2 0x27ac4204281905e 0x2fe446288431046 0xa0425c850b0992) (w 0x49c090882f0fd2 0x135c02f8499023a 0x7c41d805d0022 0xd1c189879a80bf))) (q (q (w 0x1ccc46088d103b6 0x164c28985ff095e 0x31c43b88cf4823b 0x192c29f88310fd2) (w 0x174c64242818c8a 0xf1c1ee8cd50e16 0x16cc14082f30afa 0x2b0c3d7811d1086)) (q (w 0x210467885f30b26 0x11ec41c83b30782 0x202c2f3846d0bd6 0x17c24f8497094a) (w 0x7c41d805d08ba 0x191c420405d81ee 0x47609087e880bf 0xa0642084a70fe1))))) (q (q (q (q (w 0x142c28d811d125d 0xafe07b8bfa823b 0xbce2aa845b17e5 0xea4098812b17cd) (w 0x3dc1e387808257 0xc2e23c892f0972 0x142c5a989d51345 0x11e403c845d0616)) (q (w 0x1721b8c2811072 0x242221c77b01d2 0x16f45a1444b88ba 0x28ac41e83b713fe) (w 0xdc453b87cc88b7 0x165422d8371906e 0x1d342d4891b133a 0x155c6308a150e96))) (q (q (w 0x20e402f88431082 0x116a257c45d0502 0x1d2c48d86670b2a 0x116e1db845d0422) (w 0x1d3c4ff87290a99 0x116c38687111236 0x20e402f88430b52 0x84222dc45d0502)) (q (w 0x1dd44ce8751076e 0x20dc22d80910ede 0x1f343f48a770242 0x210425781bf0372) (w 0xa7422e82811072 0x116e2a383928423 0x2a6424584110741 0x1e40df8853029e)))) (q (q (q (w 0xa7422e88330f9a 0x26743bb86c70d3e 0xdcc2c744118ede 0x20ba179c45d05e6) (w 0x1fa41318d27069e 0x76c17981b90a8e 0x2d0c3d7806500d6 0x20dc1db8a1715e6)) (q (w 0x26743a8841114ee 0x20cc048876f0eea 0xa0441c8841107a 0xa7422e805f1086) (w 0x2d0c03583cc85e7 0x2ada1b9c45d142e 0x165c4a388bf14e6 0x246c476877519ea))) (q (q (w 0xdcc386870b0e26 0xedc38b86cf0e0a 0x48441b84d909be 0x151c3e687e914ee) (w 0x20cc0d681bf0372 0xa0441c8841107a 0x122e22e805f1086 0x1d3c2aa86330725)) (q (w 0x12be38a87110e02 0x12de367870506e5 0x20cc26c84df076e 0x122c2578371107a) (w 0x210410882f30b52 0xa0441c805f1086 0x210422a829d08ba 0x7ba02fc8410c22))))))) (q (q (q (q (q (q (w 0x33d2108c4bd07a6 0x6c44cc42818e1e 0xdc6099892e85e7 0x197222ac3df00bd) (w 0x181c647874b11a2 0x16445dd448b80be 0x1d344638255133a 0x117441e88330e92)) (q (w 0x122c26d84e30bfe 0x87c144425580be 0xbfc15181d70652 0x7ac31c85a706c6) (w 0xdbc2ff8607070e 0x26745158b488513 0x1e743cf88c10e6a 0x20cc2c983310512))) (q (q (w 0x17fc3038803107a 0xa263f4882f00be 0x30a2151c94300b9 0x6f60de86b308c6) (w 0x152217fc8a719d5 0x2e6c41b44af8562 0x1a7c28587550616 0x17c03c8a5916a6)) (q (w 0x40410c89708617 0x132e2ea85e3148e 0x5142f082270ae5 0x1bac34f88c11726) (w 0x6cc46787a50f3a 0x17cc3f4865706be 0xf4c25e80f70262 0x2fc06e83b30efe)))) (q (q (q (w 0x11e424b849d192e 0x17c26b84e1106e 0x265432e41318c02 0x1b8c41c88d108f2) (w 0xac44d282e90a26 0x80441b87b51276 0x15bc2b883b3076e 0x181c41e88330b26)) (q (w 0x17c34485f30c02 0x20d44d48322828b 0x1b1c3b687930cba 0x1d84460875d0dd6) (w 0x181c41e8833028a 0x16a402f85930c02 0x80414a89b2828b 0x18cc4dc87b4844f))) (q (q (w 0x135c65b43238c0e 0xd64095865d106e 0x144c371883911a2 0xc8c4d282e90a16) (w 0x5142f089db0fd2 0x181c401883d1066 0x16ac2d485f30c02 0x17c2c9845d044e)) (q (w 0x136c28788d4828b 0x164c2f98607028a 0x192c421845d00be 0x1e4411489a6828b) (w 0x89e303862315ee 0x142c289892f1071 0x23b417588b701ee 0x1c5438582b10dd6))))) (q (q (q (q (w 0xa541f2893b0646 0x180441e88330452 0x136c27185ab0b52 0x89e02f845d044e) (w 0x2e443e680651381 0x233c5048a071aea 0x1dac3b788ed133a 0x2c441b82270b8e)) (q (w 0x164c2f9864b1086 0xf1c22e814500be 0x142c2898a9a844f 0x15bc50e88528453) (w 0x1de424e87cd0766 0x20da191c4d70be6 0x8a446a832307be 0x89c2be85eb0ace))) (q (q (w 0x164c0a2845d042a 0x192c42186070b4e 0x17a0a2c05f0be6 0x11742e042278b26) (w 0x8a611387a10e4e 0x4c441b811d0f99 0x23ea08ec05f09c2 0x304c41c811d08ba)) (q (w 0x514113822903d6 0x210c30386010be6 0x1a3a08ec05f0c96 0x146c3f4836f0266) (w 0x117418541318a16 0x4cc3e687e90366 0x2a2a0a2c0f7024e 0xf0c35042278766)))) (q (q (q (w 0x15041fd84c9192e 0x150c23c892f0172 0xc2e22a88368453 0x4c40a2818f0452) (w 0x474417864b1086 0x8a636982fa8263 0x1fa4191c36f16da 0x47441781450262)) (q (w 0x122c0f8830a8263 0x17bc15e82210efe 0x20e42898b6d05f6 0xdbc32588430262) (w 0x1c5a0a2c11d105e 0x138c26d86f316d2 0x20cc245828900f2 0x3dc0de87af107a))) (q (q (w 0x210c09888390a26 0x47c3e6805f0c96 0x47441787e9028a 0x210c289830a823b) (w 0xa8c53c41458c96 0x9542aa41f1890e 0x11740f887cd0366 0x20e4289811d028a)) (q (w 0x47632588430262 0x4c62ff8407116d 0x171a0a2c6070cb9 0xcd40eb41f1852a) (w 0x20ea12ac1430576 0x12ea08ec11d0ca2 0x152417642898a6a 0xc2e1a78c168547)))))) (q (q (q (q (q (w 0x1e453583a110a5 0x10044b085088743 0x241a1f2c41b0892 0x16ac0f644078626) (w 0x155220dc56f0c56 0x23c2224c51b0366 0x292c246445587ee 0x4b417c448b8192)) (q (w 0x3a459544f1857a 0x143e07489588a13 0x5da2b9c9431281 0x110c421828901ca) (w 0x7c313417788f2 0x17c0bb8631023a 0x21c401f808a82ef 0x1c9c00e81610cfa))) (q (q (w 0x16ac0c4832d0d52 0x1bdc37e80dd0b52 0x18f4189831f062e 0x20f414e890905e6) (w 0x17c2c985f30c0e 0x5dc3e681b106aa 0x1274210811d1062 0x33c45fc87e9192e)) (q (w 0x149c29885590aba 0x194c23c863f0a16 0x17c318861b023a 0xf0c05783f8803b) (w 0x22e23c8c97092e 0x307c045841d0f09 0x7425c804b125e 0x194c23c88030c7e)))) (q (q (q (w 0x18c402f861b023a 0x22e0778a7c803b 0x12c49780af0759 0x11541e1404b92c2) (w 0x24ec18f8362815f 0x18e4609827919ca 0x58638b86f30c0e 0x155413a842f1275)) (q (w 0x23343aa86a3186a 0xc5c34a869f0d52 0x2fc3488c9b063e 0x20cc02f849709b6) (w 0x102c28584d7107a 0x14bc41d81bf0a6a 0xd340bb87cd01fa 0x210c29e87e9105e))) (q (q (w 0x5de08e8831003a 0x127404584691561 0x5dc4018c97092e 0x125a045c47909ae) (w 0x5de23c8c970096 0x30ca13ac1e30ac9 0x22c0bb428988a2 0x20c2045c80309ae)) (q (w 0x23443cd411d823a 0xa1c2dc432d9182 0xedc2c98664850f 0x24ea1b1c8c11236) (w 0x214c2e1827708a6 0x12121fcc29d1532 0x484481441d818e 0x2440b982348843))))) (q (q (q (q (w 0x20240a54091853a 0x9062f9824082e7 0x290c08980ab0595 0xd3c15586e70db6) (w 0x111c19c442f8c02 0x48c57d433987aa 0x289c436875887ab 0x3b40f74443856a)) (q (w 0x6c452a40db81b6 0x1043ec444785e6 0x112c45044698fae 0x12160dc89788897) (w 0x20d42d587ab16f5 0x2eca16ac60705aa 0x2cc41fe452781be 0xbac2f18b4087fb))) (q (q (w 0x14d65188a010cc2 0x1b3c69584710925 0x10ea2bbc7050e12 0x95c312448b8916) (w 0x101212bc31f071a 0x14c41b84405824e 0x149e075852686e3 0x19521a3c1db068d)) (q (w 0x17e425a45798c06 0x163e2fb8896896b 0xcfa183c601060d 0x17d4664433f8902) (w 0x43e301810e8b23 0x12ca166c5ff0599 0x17dc5ce44b38bf2 0x48e091871e8b73)))) (q (q (q (w 0xcea1f2c44107c9 0xf2412d433b81d6 0x11061db860484b7 0x21d216cc2d90885) (w 0x72c5864443874a 0x41e1d281068b7b 0x42a0b9c13d02e5 0x334101410b81e2)) (q (w 0x117e0e0845e8407 0x7e21dcc5f90771 0xe945a441f98bea 0x5865e18160874b) (w 0x1b422f8cbb512cd 0x99c1a046059a5a 0x59c260423b8476 0xfc43b9416b82d6))) (q (q (w 0x34aa133c3ad075e 0xd060a7814d0202 0x1a41c18d2b0291 0x313a0a4c34100de) (w 0xb221a0c1bf020a 0x8ba164c2ab0bee 0x4943be422f84de 0xc04175426f8236)) (q (w 0x3ac05a43f18606 0x57c01780208c23 0x18960ef82dd18ca 0x1522313c0dd17c9) (w 0xac42ee82e104ae 0x1f2c0a242578566 0xbac12b82e685c3 0x95e16f8005069e)))))))) (q (q (q (q (q (q (q (w 0x19560df8b0b1321 0x1ff232bcb6d0ff9 0xa844e3465d924e 0x1e444f42a18376) (w 0x23dc4474665869a 0x192445687fd0eca 0x1c4457987c28cfb 0x124c3a3872b00f6)) (q (w 0x2b840ac80bf01ae 0x17e444080f71202 0xd3c285805f076e 0x19f40ea8649115a) (w 0x3414646468f88de 0x180c45288cd0086 0xa6c529829b00ee 0x1a3c32488ad00ee))) (q (q (w 0x1bdc0e282908d23 0x12aa148c543114a 0xa4446388ed16f2 0x22b41a786030d22) (w 0x102c0c7813d0c92 0x19f4295853319f6 0x1c6408483830cc2 0x21fc50086b10a16)) (q (w 0x1a3c15585fd0406 0x16dc45d410988de 0x142c301868f0212 0x932084c649115a) (w 0x223a126c2ab069e 0x42608482918eca 0xc4c051828b0719 0xdfc27e818b034a)))) (q (q (q (w 0x33ec3e18467010e 0x14cc05f81ad0376 0x1ff44ef814d0a56 0x284433286f70d2a) (w 0x4243f0810500f2 0x142c32488ad069e 0x317c65580208147 0x7a456888f70ffa)) (q (w 0x339410385488043 0x28c411b8235008a 0x1b1c4768775071a 0x1c4c2cb87010dd6) (w 0xf9c56187150e16 0x229423083b7104e 0x1dc1a7860310fe 0x1d9444785430536))) (q (q (w 0x42401087c28213 0x19243b288ad111e 0x62e1408b868043 0xe0c1fa84590b2a) (w 0x2b0406480c30796 0x22041db824b0a3a 0x41443f88a508de 0xa740b1834f00f2)) (q (w 0x13e41d8838c834b 0xf9c38a870101e2 0x13e42b2420780f2 0x1f0c0ec80a3089e) (w 0x1ff4082834f1466 0x19c2051c079136a 0x28c10383b301e2 0x76414e81a5111e))))) (q (q (q (q (w 0x4141a78a330f86 0x1f8403c89b50ffa 0x2bc43d640a38042 0x21fc45286e30dce) (w 0x34141264207876e 0x31433082070086 0x80c10283b712be 0x210415585fd13e6)) (q (w 0x11bc0d287e10042 0x86301887f114a 0x210403c84091889 0x223c3b280a30fc2) (w 0x12ca010c34f0042 0x1f7c10086bf1182 0xb9c2f082b10a92 0x192445640a385d6))) (q (q (w 0x17844af41a58042 0x27404a420392a6 0x2ccc1af8880812b 0xe4a103c7fd10aa) (w 0x6d4126c07714ce 0x24cc52142818f86 0x1ff407b88550426 0x1f0c01484bf159e)) (q (w 0x1f0a1bfc465087e 0xc4c1a386f70426 0x290c4d58747119a 0xec607b81250236) (w 0x185467d84670501 0xdfc2af829d0762 0x23fc32488ad0ab6 0x20a433642818a86)))) (q (q (q (w 0x2154093858c86ff 0x20a41bf87fd0502 0x2bea140c5630ab6 0x169c1bfc0551ac6) (w 0x2b845468c490e8e 0x22b4103815d098e 0x150c47f829d0c92 0x63c44c8563089e)) (q (w 0x226432488ad0a46 0x246c05f84f4840f 0x1f0c10986f902b2 0xa042b1820708ca) (w 0x33d2103c54311fe 0x1ce439387a31602 0x17fc43f88bb0e6e 0x81c07b88990a46))) (q (q (w 0xa04227854311fe 0x2152103c649115a 0x1924456811f0042 0x27da204c54311fe) (w 0xdfc3a3807f013a 0x215462482831342 0x840ae815915c2 0x150c47f8649115a)) (q (w 0x226420485630ab6 0x2bec2f68954813b 0x27dc1ff828300aa 0x5740ac8ae110aa) (w 0x102404e84450042 0xa0444c82070ffa 0x23fc32488ad1052 0x2762b1855b0a86)))))) (q (q (q (q (q (w 0x6ac2c28ac70129 0x47c693828305f6 0xd3c1aa88550ffa 0x22b42a188ff0686) (w 0x158c2ad855f0c92 0x42461d8854812b 0x1ec02a88990f86 0x2b8406b874716be)) (q (w 0x1924456815d02b2 0x42602f854311fe 0x2fa40d5c0211131 0x23fc00b800f024a) (w 0x5e32488ad0a86 0xb40da83130175 0x2b440af82a90f86 0x1d1c3fe80e71592))) (q (q (w 0x8444c8adf0242 0x22b42a188ff0c02 0x5e00b80f70c92 0x2ee69b82b51591) (w 0x17c084801710aa 0x156c2b18095013a 0x27605d805e812b 0x27442a834f002d)) (q (w 0x1924456854311fe 0x1cea00bc1df00be 0x1f445d87c310fa 0xd542ff80e102be) (w 0x34dc3fe889915b6 0x1924456811f024e 0x77c07b854311fe 0x2740d58854813b)))) (q (q (q (w 0x150c47f8649115a 0x60c12181708177 0x13bc03e808304fa 0x84c1d880e10f86) (w 0x49408d87fd0e8e 0xc4c37b80bb0242 0xd3c52189ab119a 0x5c0ef809d10aa)) (q (w 0x1924456865101ee 0x2542a188ff053a 0x21c1e28424802f 0x156406a823b00fe) (w 0x120405c84bb19f6 0x25424386510e8e 0x5c30a81df0582 0x26bc3938090812b))) (q (q (w 0x11842f586fb0dfa 0x15c3e184bd0426 0x246032834f00f6 0x24404acae10129) (w 0x192445688ff03be 0x2763fe80170a86 0x2ee0ef801702b9 0x27401480570129)) (q (w 0x6ac0ef80170176 0x150c47f8649115a 0x22641548d6e812b 0x57402a88d705f2) (w 0x1d1a04ec159017e 0x564570809d01aa 0x5c04a885503be 0x39c1108746812b))))) (q (q (q (q (w 0xad416c82f901ae 0x25402f80170ca2 0x1dc23083e0813b 0x226425f83c7076e) (w 0x1bdc37d810d133a 0x7a41c987fd0f86 0xa740d6855d03aa 0x27442a834f002e)) (q (w 0x1924456854311fe 0xa404887fc8177 0x1d1c02b80211132 0x5740ac8ae101ae) (w 0x17c04e88550176 0x150c47f8017012a 0x5e1488649115a 0xa745eb87df0a91))) (q (q (w 0x3dc07e865c8053 0x17a02bc0170fc2 0xe34629831305a2 0x1f8403c86f70d7a) (w 0xc22048c479002e 0xaa40bb898509da 0x290c175850b00be 0xa7404888cd168a)) (q (w 0x8444c847900ae 0x19244568601069e 0xac401440219052 0x27ea048cb6b05d6) (w 0x14c425c856508da 0x53422381ad0ffa 0x22b400b87e100f2 0x15dc1e640958c92)))) (q (q (q (w 0xf1c04a8101013b 0x1cb4227845908a6 0x22941db85f9170e 0xa744ae869d10fe) (w 0x226438980170fc2 0x86010888f034a 0x25654c86e105cd 0x17c02b80db1701)) (q (w 0x19842a48d0507e2 0x14c4095800f0046 0x7f412c87fd0626 0xbcc1c68219042e) (w 0x229414e8a991996 0x1b1437f882910fe 0xd3c01086e916d6 0x226432488ad0c02))) (q (q (w 0x23fc00b87e1034a 0x31e416c40218a86 0x4400783330656 0x20a405f8c6b05ae) (w 0x291202bc05f056a 0x105c4a9872f0bc2 0x2aca05dc0cb040a 0x332c35f891b1182)) (q (w 0x2b9c02982848213 0x60419580db160a 0xc4c14687c303c6 0x4240fe8a03137e) (w 0x2ec02f82b51052 0x8442a80170fc2 0x111c3fe4109853a 0x1d6407b8133021b))))))) (q (q (q (q (q (q (w 0xa7408480bf00ae 0x192432888ff115a 0x21542a180bb00be 0x5c3f080790042) (w 0x31ac27c827280af 0x8442a82b5137e 0x22b2084c057111e 0x16ec214864912ae)) (q (w 0x1a1c1f3872d0706 0x129444c83b3115e 0x23b43898777092e 0x1b1436384f91182) (w 0x31c62986bf0d7a 0xa7408488410182 0x1f8403c887f114a 0x2fc02b888f002e))) (q (q (w 0x22620d2c54311fe 0x177418183891492 0xb142ca83710bae 0x23b43fe819f18ce) (w 0x1af40d889490f12 0x8146298bdb0d7e 0x8442a887f114a 0xa7400b87e100f2)) (q (w 0x3dc097810c8357 0x424079874715f6 0x6ac02f82b50fa6 0x1e414e8649115a) (w 0x223c47f80170fc2 0x150c010885500ae 0x1b1c6294017834a 0x3dc07f86568043)))) (q (q (q (w 0x42619c8aa480af 0x339a086c2bd1521 0x696289873b0eaa 0xd0c45a819f1081) (w 0x2f2c35381ab8bba 0x10b452887390f46 0x144c2ff85550852 0x18d20f4c1a5141a)) (q (w 0x10a421983ed0356 0x1d2446388ed14a2 0x17fc0d28a0d03d2 0x35c3a341a58a26) (w 0x3dc0d241ab81ce 0x228428985ff11b6 0x2c8c19541a5802e 0x7a663582d71546))) (q (q (w 0x2002094c12916d9 0x257c00181e51a9e 0x21fc45283b708ba 0x5c450851308de) (w 0x22842898719040a 0x2104155846f002e 0x8ee127890c840f 0xb1c16580cd018a)) (q (w 0x229439d86c7141a 0xaac2fe860310fe 0x229411d4259840a 0x33b450f423b90fe) (w 0x1be43258867053a 0x22b411d89bb1292 0xa0e3378d048503 0x1afc4a482c7121a))))) (q (q (q (q (w 0x229406686610502 0xa0615585fd10fe 0xaac14083b712bd 0x81412c88bb0af2) (w 0xaac301846f0e32 0xc40089fe84b3 0x1af448d88cd021e 0x334062823b0d7e)) (q (w 0x21fc45280b7033e 0x1444155860308de 0x43e12c80171142 0x8ee4ff8d2309e9) (w 0x1b744a4895d16a2 0x9642888205021e 0x11bc43f88a5040e 0x210430180171142))) (q (q (w 0x19c1c18a3c821f 0x2d5c06480c30e92 0x27c439d88c709b2 0x11bc45d834109fe) (w 0x6fc082829d0c06 0x81e26b8b3c80cf 0x79212cc4d71989 0x247448641e588ba)) (q (w 0x1ff2140c0171142 0x23dc3e1834303ae 0x2a5408281bd1102 0xa0412c83330fc2) (w 0x20a4433890d0a26 0xa0608780171142 0x1f0c0ac8ad11871 0x24842b5428d8ffa)))) (q (q (q (w 0xc4c14681c108c6 0x1f8407181c9167a 0x43c43f88a500ce 0xa0414e82510ffa) (w 0x19e00b88a109ae 0x9ac37e85a51881 0xa74189832b16b6 0x38c12587e0851b)) (q (w 0x1cc1304291817e 0x72c3f087c3020a 0xb7459e81fd0392 0x1c5c3b3828d0522) (w 0x19c28885450a8e 0x229426b84d909be 0x18c4087882910fe 0x9443fe83870ca6))) (q (q (w 0x5c4508281053a 0x1ce082865480cf 0x209c07181c912f9 0x19c03987e108ba) (w 0xa0414e82510ffa 0x19e08780171142 0x22ec4638749150d 0x4a2039c0171142)) (q (w 0x6cc19987fd144a 0x17c15a805700e6 0x5c45085130bfe 0x1cec34f819280e7) (w 0x1cc28985ff1176 0x19c42a80171142 0x3dc12a8056821f 0x6cc3fe836f021e)))))) (q (q (q (q (q (w 0x32c36c87c31052 0x1cc00b88a10a26 0x1d1a087c06710aa 0xbec1948023043a) (w 0x20041b781d710f2 0x6943fe82bd0576 0x236c07b80ff00ae 0x1b643e1810f178a)) (q (w 0x229403985fd0196 0x219c237882910fe 0x144c2ff806710aa 0x5c450890b115a) (w 0x1d1c03d815c80e7 0x19c42a82bd18ea 0x4a626b81e4821f 0x16c3a380d5031a))) (q (q (w 0xa9463a8085066a 0x11bc0878cdd05f2 0x22b4289806710aa 0x107a02dc0171142) (w 0x632087c01101aa 0xac0a183351ae6 0x11bc41480e102aa 0xae00b88a10a26)) (q (w 0x267a087c10f0e8d 0xdbc3fe83b7036e 0x215403b822105f6 0x2284231851300ce) (w 0xac0874193802e 0x1f0c231806710aa 0x1f0c0c980171142 0x28d2015c8ad00b6)))) (q (q (q (w 0x23641cd840107f6 0x20c64784d7031a 0x2d8c07087c300fa 0x22ec3fe88c70e92) (w 0x3dc08f811917d2 0x17fc03388550056 0x5c45088ad0a26 0x16e1b78a908057)) (q (w 0x1cc3f081dd0055 0xd1a015c8671216 0x8438a407389ae 0x12ca010c8af00d6) (w 0x246c3ae8c090ace 0x43e1db82050e56 0x274c68282770895 0x1c4c36387ad0eea))) (q (q (w 0x8ec5fb87150e1a 0x3140108661021e 0x22941db8203019a 0x5c450846f10fe) (w 0x86102802b053a 0x3fc16c80e30fc1 0x215402f838701ee 0x16920c9c02b00ce)) (q (w 0x2adc3b380ad06a2 0x1ab448d87170706 0x137c400806b00e2 0x96c3aa874b09b2) (w 0x31c40f2899f06ce 0x229428a81b90326 0xac14e846f10fe 0x2b600b88a108ba))))) (q (q (q (q (w 0x24640df8079057d 0x117405687fd140a 0x8402f82b5076e 0x215400b88a1115a) (w 0x194a010c02b00ce 0xe1c01080ad8c62 0x2fa2010c0170056 0x17bc564402b8232)) (q (w 0xac42a41938a12 0x1f403d87468057 0x49408d8746834b 0xcec2f78ae8843b) (w 0x94600b88a08477 0x3ac0af81930475 0x33ec1e38ca08327 0x11b42f5847b0962))) (q (q (w 0xc4c49f81a484ab 0x944553838f0f86 0x11e40bf85508503 0x1bdc37888990a52) (w 0x6b4128834d0502 0x3ac0ad87fd0326 0xa360ee81928503 0xa06146828110cd)) (q (w 0xa0442a828d05b1 0x5fc139428181d6 0xad44f78847051b 0x64c14088550056) (w 0x4940bf8c928057 0xa04075852915ea 0x2c1c11d417f8326 0xac16f828102fe)))) (q (q (q (w 0x2082015c1930392 0x5fe0758509005e 0x2f020c9c313040d 0x1d1a103c71b0e06) (w 0x8042594281805e 0x243428d8bc68523 0x81a152c0171142 0x137c10c899d0a32)) (q (w 0x2fc437d839109b2 0xa6c2e6834d08be 0xb40db8313054a 0x57c3e181f300ca) (w 0x1ff442a81ab15a2 0x4840938125043a 0x229400b88a108d6 0x223c010889910fe))) (q (q (w 0xa0441041ab8056 0x81e25d8b5f0902 0x22840d681f3178d 0x81c2858065002e) (w 0x22640d5815102a6 0x546015888f0042 0x1f4103c2b918d5 0x6ac0a98151034a)) (q (w 0x54e071815a82a3 0x1bec4ce83b715f1 0xa9414d834d0726 0x22843e181f300ee) (w 0x1ff442a81db002e 0x5440a98121024e 0x8444c81ab035a 0x1642015c02b111e))))))))) (q (q (q (q (q (q (q (q (w 0x1c144ae86cf0f2a 0x13452583cd156e 0x2f5c396845908a6 0x1db42e38a990296) (w 0xa7434b86bf0e1a 0xedc2fc83630b26 0x2254437804d80f2 0x54e3fd8a4a82a3)) (q (w 0x20e41b586511125 0xb620d5c85f0196 0x7a640d82b503d2 0x164c0ce860b07f1) (w 0x1db438983b70bf2 0x1f043ae87931182 0x2a620cec75f12ba 0x6520f9cbab0a92))) (q (q (w 0x1f7c3808895068a 0x21bc0cb80790d8e 0xa6e0f4884c8503 0x20e409e83870502) (w 0xa6a140c0bf0176 0x65c140831703e6 0x4f41c3889510de 0x1b1c3ef80bb1072)) (q (w 0x32406180bf00f2 0xb9c1c58a98832f 0x21340808a470432 0xe1c05f819703d2) (w 0x1bac05d8839027a 0x21bc02686c70d3e 0x19344494197912a 0x2ec41c836b03e7)))) (q (q (q (w 0x65e0cb82819132 0x54a0a8c1510501 0x217a0a9c5df0d12 0xdac44981510ca2) (w 0x27fa0a8c0bb1072 0x13c0a9865b19d6 0x1d845c3872d0852 0x6ac0cb87150e5e)) (q (w 0x225443780c30192 0x304214dc281076e 0x177c4ff42a59a56 0x311a15dc68909ca) (w 0x213417686e7147e 0x4f42f085d303d2 0x2fc05d883900f2 0xa9402883870536))) (q (q (w 0x1cb44378b870852 0x5440d581970e2a 0x65c3b08b97076e 0x17e414081510356) (w 0x1a4c0894151876e 0x11c423983f50f6a 0x134c1ca41978bc6 0x6ae149831f0b42)) (q (w 0x23b40058b771825 0xd4c1a488d1131a 0x20344b6876d0ed6 0x11bc2ff86070be6) (w 0xd245c6860a83d3 0xf6c3ef4281862e 0x1d6c3938ac50b8e 0x1e5c3c887930d8e))))) (q (q (q (q (w 0x164c2f9800b0402 0x88417d42938c0e 0x6243bf81a70346 0x86a0d1c313080e) (w 0x2a6422184ab009e 0x1e2c36388c717ae 0x20bc0d18b9f0f2e 0x2384262858b010e)) (q (w 0x1ebc2b2873f16ee 0x33d4438844f081e 0x189c2a185ff1066 0xb0c3f481cf09ae) (w 0x20e40b1801f0f9a 0x1b3435b88370116 0xa04149883d0b56 0x17c2f98593053a))) (q (q (w 0x110c081821a809f 0x21e35b85ff0b16 0x14d420983cb0435 0x2e7c043863316f6) (w 0x231c4ce8bd71532 0x1dbc37586c711a2 0x13c3bb876d0ed6 0x16ac36886cd0d6e)) (q (w 0xa041498833107a 0x17c2f98593053a 0x20dc04588390bfe 0x29aa027c01f0f9a) (w 0x2e7c35b821b0712 0x1b1c46886cd1532 0x1db41a9834f0d3e 0x13c406896d0eee)))) (q (q (q (w 0xa741408293107a 0x17fc02f85f30b26 0x1f3441b808b1072 0x58c49d404f803e) (w 0x136c27185130662 0x181c419883d1076 0x22c41c88430bfe 0xa041498837009e)) (q (w 0x17cc2c9829d1086 0x1945a1404f80be 0x12943f483b30ae6 0x1d444a1805d18e2) (w 0x1dbc3ba8411133a 0x17c2c9845d0b8e 0x22c41c84d7053a 0x192441d4087906e))) (q (q (w 0x2dba027c04f010e 0x142c509866101a6 0x73c36885650d16 0x1c9c3f48bd71a5e) (w 0xb0c34f86c7118e 0x1e5c3c587930bfe 0x2bdc0a28839089e 0x210c1498281003a)) (q (w 0x7c3e684f90c92 0x164c2f98833107a 0x7641b829d00be 0x562043c45d15ed) (w 0x250c02e8a15035a 0x1dd43a889910f9a 0x7441d845d0b8e 0x17c2c98837009e)))))) (q (q (q (q (q (w 0x7c3e6401d853a 0xd644ce883b170e 0x164c2e3876d0ede 0x5b43bf404f80be) (w 0xfc041808504d6 0x196c0c3818d091e 0xfd41898317063e 0x2ea406184d719d6)) (q (w 0x199c3e0879b017e 0x246c46088d106c6 0x17cc419883d1006 0x123202ec05f0b26) (w 0x6744ae83171ac2 0x292c2b3856f0ebe 0x1442d382770afa 0x1cb44068215078e))) (q (q (w 0x1db45eb8a990fbe 0x164c2f986bf0e1a 0x172045c079053a 0x7c3e6808b03c6) (w 0x114c230883b0f5e 0xedc027845d08b2 0xa7402f8833107a 0x2b1200ec11d003a)) (q (w 0x1394157401f8766 0xf245e6404f8b3e 0x17e1e084a480bb 0x12e23c804b1801) (w 0x11b41e38c1513fd 0xf32069c4bb097e 0xf8c1f387090852 0x8ba08ec1411a56)))) (q (q (q (w 0x5b610b86eb0d8e 0x1eea0cec72718b1 0x6b40ed83931446 0x337c055824e8347) (w 0x23343c489af05d6 0xa7437b86f90df6 0x69e155834f0c02 0x10bc393845d19e9)) (q (w 0x17ec43781a71336 0x9146828663040a 0x22541a7829d0556 0x67a0d3c6010cde) (w 0x1bac50682eb0156 0x16a40f68b4f0f4a 0x91418a824f0b92 0x1804337834f0556))) (q (q (w 0x245440c421b853a 0x86c0008cdf0226 0x6e42178a3f0e4e 0x198c10285fb10de) (w 0xa7415582451a0a 0x18043378895069e 0x2d3c0f6421b834e 0x18f437b85a911da)) (q (w 0x1654607821b0726 0x91418a8d05034e 0x21bc44a82ab0cde 0x69e1a78601053a) (w 0x1eec10dc47502a9 0x20407181c9012e 0x44c04680a90002 0xc1c2dd851b15de))))) (q (q (q (q (w 0x85c07b81ed104a 0x18c44e282eb0432 0x1bf433f88cd0b2e 0x1a3433c836b0fb2) (w 0x2d3c36586750d9e 0x18ac44a886f0c02 0xa741c986f711da 0x1812000c595069e)) (q (w 0x1c5c00085dd0562 0x21bc44a8b4f0c56 0x23b42cb85950c02 0xd3c14e83930dee) (w 0x164c32688988003 0xaac1418244812f 0x18ac0008717003a 0x23b404b8893169e))) (q (q (w 0x21bc44a83930dee 0x16541a78601053a 0x3dc054821a8003 0x38c46682eb0226) (w 0xedc1b940978fb2 0x25c3858265110e 0x6b42c988991126 0x2254367868d0e0a)) (q (w 0x16541a7860110de 0x740e087bb0372 0x224c00081bf034e 0x3dc5c1821a812f) (w 0x38c3d286eb05d6 0x2d3c31580968153 0x22641a786010152 0x1eec3ec81ad0b26)))) (q (q (q (w 0x6fc0d3801d0382 0xb5a04bc8930002 0x38c19e80970552 0x6fc3ec81a7003a) (w 0x224c2c980011132 0x25e0a888868003 0x2962054c36d15cd 0x14545a94113969a)) (q (w 0x231c1d2421b8366 0x1a0c38a422f9182 0x1d42308c810136 0xf7456b85c480eb) (w 0x93e0928ab08137 0x18a414f819d0f25 0x17bc26b82d70626 0x128425288610f66))) (q (q (w 0x359c07381d503a2 0x39c0af88670b26 0xacc257419d9ace 0x9ae15a884684cb) (w 0x66e0d684e10335 0x9de63580d703dd 0xa4e44c8021111d 0xa6e2fb86071305)) (q (w 0x22e2157c6df0c45 0x1292159c6ab0dca 0xaf626b8621100e 0x4b609a812d03dd) (w 0xeba15fc58f1275 0xb0e24f86f504e6 0xef42c983b712a1 0x1f5a163c893058b))))))) (q (q (q (q (q (q (w 0x940f9406180c2 0x2c5412487c683e7 0x297c0f742498f4e 0x1c345a142d1920e) (w 0x1bc1dd80c70416 0xbce27083a68417 0xf1c285846d0971 0x138405883df1506)) (q (w 0xc0e05f89448163 0xc4c1d98bff173d 0x192408584a510ae 0x2e543f581cf01e2) (w 0x1e42f985930d3e 0x15bc1d98cc68613 0x17cc2c983090ec2 0xc2400c884c8613))) (q (q (w 0x26741d0430989f2 0x2f4467a869b0ede 0x164c1b581bf08ba 0x170a194c2c100f2) (w 0x1c9c54c872d15b2 0x1e443c986c7133a 0x42c18988350f2e 0xecc56187b103c6)) (q (w 0x164c07884f9094a 0xa7c4888bb68673 0x1e2405f82bc8677 0xd0610288c1167e) (w 0x29744fe80511411 0x81403c86bf0e1a 0x2be44b58714868f 0x64a1a8c0770382)))) (q (q (q (w 0x199c0f1879b017e 0x22c46088d106c6 0x17e442880050b26 0x2ec00e83b7108a) (w 0x1174427845308b2 0x21520c9c4610f62 0x117442781930c9a 0xd661b5884e8327)) (q (w 0x62a1b3c0410c9a 0x64c1b388550b26 0x64e42280bb003a 0x19441ac43678c9e) (w 0xd6605d801d094e 0x213a1b6c4e11505 0x2134237836d0ca2 0x64c1b3885506b2))) (q (q (w 0x10417980208327 0x3254328884486b3 0x841b8c01d06cf 0xdfe1ac884f0082) (w 0x2b4463282070ee5 0xedc56187b103be 0x842c980bf06fe 0x1f3c1ac884f0082)) (q (w 0x2c6b042078326 0x355429087950502 0x1db43ce895d053a 0x17fc54188450e66) (w 0x19441b183bd0c0e 0x2144002864910ae 0x842c9846f0bf2 0x81c1ac884f0082))))) (q (q (q (q (w 0x24240da87b08017 0x2cf4013831300fa 0x38c56f815f18ca 0x164c2fc84d703be) (w 0x6d46218144836b 0x211442b887b0c0e 0xd9c00e86510c92 0x193442a85930bf2)) (q (w 0xe3455e8ac4840f 0x1e5c3c887010eb6 0xa7430381b5028a 0x1924422885710f6) (w 0x2fc32688550ca2 0x21543f58371040e 0x1f3c009864d0cda 0x2c42683b70326))) (q (q (w 0xd241a981ec836b 0x1c2c47688bf163a 0x142c1e38a1719aa 0x1fac09084bb097a) (w 0x176c2ef84710f0e 0x11742fc80050baa 0xd4e09087ea840f 0x2fc0d681b902b2)) (q (w 0x246c3a784930aaa 0x9a1acc70d0e22 0x57c013c12501c2 0xf1c0ed833f097a) (w 0x2be450b80650f62 0x12ea1b3c45d1686 0xd64285851b06a6 0x11742fc820706ce)))) (q (q (q (w 0x724570812a840f 0x142c28d87eb0242 0x57c013815c86a7 0x2be403287b103b6) (w 0x12041a983591686 0x211442b820708da 0x2c442a864f0c8e 0xedc0da884f08ba)) (q (w 0x64c3e7800b109a 0x194a005c0130bf2 0x77453b8619193e 0x3a464b815f08f2) (w 0x49408d82670a12 0x2c42584790026 0x300406c8266804f 0x3a4545419388f2))) (q (q (w 0x11e4558819310ee 0x212c00980270327 0x7443d840278016 0x14246a98ac302be) (w 0x6d62508c010766 0xeba103c0e51095 0x57c63287b100fa 0x12941d981dd1586)) (q (w 0x144c30388d509ae 0x11f422e864b10ae 0x10ac1468ac886a7 0x325400e823b108e) (w 0x6d42f78353108a 0x21542c985f3040e 0x4c013884d0066 0x9e005884b109e)))))) (q (q (q (q (q (w 0x211464a83290039 0x5843cd41b5800a 0x6cc46088d111da 0x214c4cf870d0e16) (w 0x235427184db00f2 0x720b0c5f30c0e 0x2fc07887330f12 0xecc1dd84a51776)) (q (w 0x135c26d84e302c2 0x144c3038b6911aa 0x6d432588570bfe 0xcc42a85930be6) (w 0x11744258851000a 0x31fc4b0416180f2 0x23543c8850b133a 0x17cc2c9845d028a))) (q (q (w 0x2d943b942078c0e 0x12741e1862708aa 0x81c26b8177192e 0x4c0da864b10ae) (w 0x1f3c0b0884d08f2 0x2c425884f004e 0x1a6c181814e836b 0x193c42281bf17a2)) (q (w 0x213423c81b510aa 0x9c3e7807902c2 0x9e427800b1096 0xce20b0c2cf03d5) (w 0x215c30383090ace 0x325400e829d0c92 0x193442a8651108a 0x6d6005884b004e)))) (q (q (q (w 0x6d43e789370169 0x19444228c95003a 0x212c013864d10aa 0x2c9a005c0130016) (w 0x157c2b08af704fa 0x31ac59c827309ae 0x164c4df8a270f6e 0x1f8c32882b50be6)) (q (w 0x4c30880f10c92 0x194430887d1053a 0x1f42013c00b0026 0x7464a86510e46) (w 0x1e6a013c013004e 0x1cac4ae875d0f2a 0x740ef8ac8816b 0x6d455487e2836b))) (q (q (w 0xb5c63581fd0626 0x192415a8061137e 0x2bec0f741b5803a 0xad407380d7080a) (w 0x1f643e48d1c83d7 0x137465f420783d6 0x58c02780b50b56 0x181c14081e91506)) (q (w 0x1f8c14e83b7077a 0x17cc2c980070fba 0xf540f7404f88de 0x81c02780e701ae) (w 0xad432481b5017e 0x9c0308c95003a 0x2bec39e404f8016 0x6d44c980e701ae))))) (q (q (q (q (w 0x2d616082b50ca2 0x19441db8ac30f65 0x56408c81ef00fa 0x2fc0ef815f18ca) (w 0x164c05a801d058a 0x2c013804f00c2 0x9c32887d0804f 0x235c1334027809e)) (q (w 0x77c570815d098e 0x4c3e8885f024e 0x9e005804f004e 0x9a027c07718a5) (w 0x38c61e40278ca2 0x2fc59240b583be 0x17e44608363158a 0x4bc4b440d7876e))) (q (q (w 0x2ec01341638442 0xfc03c89fc836b 0x2edc3d9890703de 0xc4c18c83410d7e) (w 0x218c1028593101e 0x6d442e84f90c4e 0x1a1a0f4c027192a 0x1afc46087891452)) (q (w 0x7a40f187b3176e 0x164c64a885d09f2 0x19440138205036a 0x3c41398c6a836b) (w 0x7a615a88f509f2 0x81e42e8aa910d1 0x26bc47381e30509 0xdf410381950df6)))) (q (q (q (w 0xc4c1958ae70686 0xb5c3db81fd1672 0x4c32882b5137e 0xa140b9420783d2) (w 0x2fc0bd81810656 0x239c0f1809e82e7 0x2a540fe8b3904be 0x26bc34c81731406)) (q (w 0x4f400981950df6 0x27c0d741738686 0x2ce412f8a4d035a 0x5cc1898a03152a) (w 0xd0c05f8651053a 0x355a04fc0db1642 0x27c42e807901ae 0x4bc02c80f700a6))) (q (q (w 0x81c05f80db15f6 0x7415a865103d2 0x9c09e800b036a 0x11a405d8886804f) (w 0x16605d885c80a7 0x9e013864d002d 0x289449e8c7b03dd 0xad40098b230656)) (q (w 0x4be19582d6813f 0x17bc0ee80e51009 0x606096821082e7 0x2c00981270325) (w 0x10f464b81808327 0x220c0c041b58a0a 0xf1c19f41e9825a 0x12a43a78554840f)))))))) (q (q (q (q (q (w 0x1e44158bd104c2 0xa7444c820508ba 0x2ae2108cc95037e 0x128c2e383130bce) (w 0xecc3bb850516b6 0x33c4b580bf0dfa 0x117403c853917a2 0x844012820500a6)) (q (w 0x14e00e829d037e 0x8da12fc05d0c25 0x2d6c1c98a1f047a 0xa7410286f90d7e) (w 0x99e4a78060847b 0x99a13ec0bf018a 0x28da133c0bf019a 0x18f2142c29d076e))) (q (q (w 0x1f8c4a385ab17e6 0xa3600385950c8e 0x341414683b70ae9 0x196c06882850636) (w 0x8142fd80070cc2 0x1f84133827d053a 0x2cc5e940d1992a 0x17b42f582fd02d2)) (q (w 0x99e08784f48167 0x330a0dac4790369 0x25ac5e88b590dfa 0xa740df845d00f2) (w 0xf1c28589a284fb 0x1e02142c4bd0976 0xa1407b8b53123e 0x2ec2cc428d80f2)))) (q (q (q (w 0x8a454842c580b2 0x15ec2784229824e 0x31440f742cf867e 0x4a431741818302) (w 0x194c22a83050b46 0xe6432183851542 0x17bc236850b05ee 0x15ec25e8b55097e)) (q (w 0xb3c0c08ae1043e 0x117403289a28253 0x18bc0be817b007a 0x2a84264820f0b46) (w 0x190c32984550a82 0xf1c1e7850b0732 0x315c17d8cb90bd2 0x6b40948c3b05f2))) (q (q (w 0xb3c0c08ae110ee 0x9c005819300c2 0x24844cd403d831e 0xa74094c1b90a36) (w 0x193c32387d10fc6 0x5ee22e80b10fc2 0x325c17d84c90351 0x12f405c81e90af6)) (q (w 0x1820bec479125e 0x2c01e817d02f6 0x34201ec18f004e 0x26fa0bdc06b1182) (w 0x3bc11341a98a4e 0x5143c8875b158a 0x32543e8864b0fc6 0x135c0d4801d040a))))) (w 0x18423c8037192e 0x1a98456 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67707741676899863303299127),(1,15089819494550180372486),(2,1491011),(3,548888),(4,123705327009940),(5,1490998),(6,25389877416323669033009156),(9,163),(10,119860593524869),(11,16913277052),(12,123709488275637),(13,119860593524871),(14,1474612),(15,195726291214372),(16,138546787311701),(18,139100301754455),(19,1843254),(20,49183585942887606744814765621750415368),(21,138550613057660),(22,103366240837765),(25,16980287575),(27,118211795525765),(28,887315241612025989),(30,7932775544969150849048),(32,16979255381),(33,11437553347727475515439),(34,111225750629473961313321008),(35,4685909879624235917343),(36,118209647484953),(37,999917329071751300),(38,309517049528787679332526137364),(39,162731278073873),(41,7896017195050008584217),(43,623980117222938104293765619735),(44,954868678414213145),(45,869295345343127705),(46,1477234009930588168),(47,990909029768396933),(48,116560514154520),(49,59847953106111429574983815),(51,1134975281657454647),(57,846760852317053021),(58,2508973384400476708876),(67,38388006981259840598016048),(69,69122391344485062730002776147760783385),(72,3457018419702944014752005688074706367178522632),(73,563010432735510596),(74,2287643989510319185942),(75,117661971955737),(77,111233277486563018158932016),(78,3791284592382472691357552008021996975769722886),(79,12282405023),(80,7674764377299790995598),(81,3456776136663428382286969270919592119195729924),(82,67707446749695258907492488),(83,547233879785268486219259510917),(84,106115154460847),(86,138553499058303),(87,9371954918369751449732),(88,118205889388629),(89,344403476529541321819678782213094869442584),(90,123707206287513),(91,169328817643570),(92,118211594543254),(93,5704687641),(94,118209647992979),(103,436886550471802888),(104,3969825318583176518584249179214537147224858630),(105,67103315764154141648650265),(107,1878101662075166805),(109,12147925126),(131,119998505701174801837842436),(132,42374213527658688665356615883970330758),(133,990909028627816608),(134,855784545185898643),(135,1535780804951973936),(136,1823994134176800772),(137,119996218070701037062397956),(138,13221601412),(142,6652843301376687705718196378181638),(145,968374535937269895),(148,4685909887870908629023),(149,999917325649174660),(150,118209782145156),(151,815249400767201428),(152,38388006882169101574660118),(161,869295344940499094),(162,208915733127260),(164,123622995615119366364069913),(168,117653516230681),(169,107599010109148719252881414),(176,38388006954238242833752144),(177,116010758955143),(178,2150145887743171664255145149112326),(180,76472675441733133778714769),(181,927853684095934598),(182,15975411822828427010084),(183,14093884498192558989367),(185,117110941835417),(186,106113140965524),(187,999920077985456290),(188,3579082729298489434143),(189,4649998047138360524401088586530312173157261321),(190,8265109736052034355350),(191,959366236701008005),(192,968374535266123908),(197,486435494369435673),(200,106389051217820016693207063),(201,118211795427382),(202,175926223028284),(203,231981141862295485947008506681983380056001866075717656),(204,35061247124809994111172640),(205,88519075438677),(206,41875002505800958319918304270581039168),(207,169328347856916),(209,4340834318119504897049163706384432),(210,9297848144166682435708),(211,529876723787971217738548289560),(212,532369530857374641375050211352),(213,563000535318634528),(215,864777999537676313),(218,139102651064503),(222,436900842579345425),(235,58337681405932862709162129),(242,436900847076155474),(243,139649050722388),(244,118211594346628),(245,824258247879991382),(246,4021795574920528740398),(247,9798992004),(248,202317387923501),(249,1139528365549748320),(250,762660528621452742238228652052),(251,7121267470701176307860),(252,37782916774054983438204948),(253,1000352270420319868178714255392),(257,3136315825087020564500),(259,118207768846407),(260,1711537191580508205),(261,486442089626935301),(262,12148121733),(264,9298122836800547758105),(265,1441187619047464977),(269,3579060207449779937302),(270,9298127371192272715900),(273,15385147566806520184885),(276,968378385771520153),(278,1148555357825917087),(279,1032566818708791394366998626308),(285,117110136316036),(286,15348168486624600432672),(288,1711436585126076507),(290,2398355985748044693552),(291,117110270763140),(292,391234996908559841883104747544),(293,391859900516605972),(294,2398355981899418304529),(295,118211594100871),(296,16912449632),(297,1711563579859542061),(298,465548652201904108566665794567997947043862),(299,4237577200660638210330850841612808920594825220),(300,106115020038237),(301,436896997912608790),(302,1603345245595476013),(303,54500498002787109528519923447734796292),(304,1771049578256566239240),(305,4685968444013859553328),(306,32038969437731422795522052),(307,436895896656281620),(308,4280131067741139927048),(309,959367338091905177),(311,8265109703064537825376),(313,120960574595205),(314,1013431976714698897),(315,815249399357685892),(317,5152281742740121750094793346826382),(318,4685909879623765925909),(319,139654017433777),(320,38388006981259838450262064),(321,122105861690096240822771765),(322,64987511112390551940628488),(323,139654017433791),(324,1585320400450224159),(326,7933045760948537917465),(328,195719647109165),(329,138552828133500),(331,139102448681024),(333,314474553264267588822505062453),(336,11806488200064608182289),(337,421969743245000365807426330968630222798852),(338,212951379308764085510406840326),(339,100616857968790),(343,309521886338974379356073525268),(345,38388006882151508784439321),(349,1603468392709922893),(350,107602256925278867387031605),(351,517249969098023311461261407400700556984364),(353,66498779207022258014027910),(354,1135023667215245337),(355,67707741667885517155770388),(356,11363757332347545362452),(358,69824827285535),(359,118209782161555),(360,66498779238544706425200774),(361,9371828764246891200564),(362,517290349428484864047483653511424785268801),(364,864791745917010068),(365,6916611192499949217855951417655351),(368,7707630123940456203232824573485102),(371,1396149973036613654),(375,35062058750020190508097556),(376,7181353014),(377,68725987008597),(383,20771337599840442171142085379954458628),(387,1720444882952609847),(389,14093884496544365289527),(390,815249399357816980),(391,4280140080439831953476),(392,981901280825409620),(401,968380035038961814),(402,37480611392548597437677612),(403,869298644079460514),(404,54708505460475745316380697),(405,103915996954786),(406,1878069771338547260),(407,139100905914530),(408,4686022498755199877167),(411,139100905013300),(413,486432742637248529),(415,118210788794515),(416,15385543892921120956469),(418,14905446628856175190060),(419,125732196386546113910841369),(424,29318960175611898044260369),(427,103375259033023050030809143),(429,14093884494344268242975),(433,1878069771875557396),(434,311992928795602618697247981598),(437,99512312578073),(438,68725986992210),(441,99143944922432099513385028),(442,116560514179156),(443,1148522920622260386),(444,1148522919883980959),(445,11437373174605322559519),(448,1139534412930875540),(449,1842008532686258180),(465,24696938593),(466,881516675482676841161454436356),(468,999917325649100932),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(476,1711436585126035541),(478,186922815889428),(479,7220825050611112224958839314137134),(481,13691822212),(486,1468220762757849094),(490,100617260572807),(495,68725987065941),(498,9298167940976609992911),(502,38387453493361538668937248),(506,15053020595190753755202),(510,7859137233648753041561),(513,26296534901072136656592904),(514,824242854582845526),(518,12618104422856517148694),(522,7220825050611112224957739265540132),(524,87421443276936),(525,4259926916113691903857168094642625945002295354),(526,14499438108649850052614),(528,968380033428299912),(529,9408979009256023130260),(533,959370086871089305),(538,8377516618003416995251042719547396),(541,1531274456545656852),(542,16980287635),(544,229254349103140),(548,12987079838375883300889),(554,1144037465621373086),(555,12987985061900783452168),(557,96717644665413729882980400),(564,1139528367697231896),(565,99516540985494),(577,11437661434119002185778),(578,4058720581118245339167),(581,56494542842844044950830547780260536326),(583,1842030525603495980),(584,6287762404088583343475557809569796),(587,120960709206164),(598,9371936889123069657140),(602,23891632213),(603,54500498002787109491648959899415117890),(608,981897982155833478),(613,373829007789203463),(614,995397782834733202),(615,14093884489946423025695),(616,169328817659957),(618,12986944727638752878617),(628,307041169819187842248950251586),(632,118209782268051),(634,186922681409556),(640,76472712533407705502777368),(643,9371905325440153690165),(644,959382179619610757),(647,990909026278645893),(658,2555846082366163931527589801771038),(659,959366236432547864),(660,990910129817165977),(667,120410952949910),(676,262463237744594294381683556356),(677,117112082571412),(680,959382181968781460),(681,238711673119252502),(692,3984857043629741932592),(694,114855811842966640824647717),(700,1540282755446136851),(703,11363757363134139375652),(704,314474551308705532734266056724),(707,12886237208),(708,15975452360722967076886),(710,8191322731718106095766),(711,1711436585125765173),(717,1711436586065240109),(718,980559736975376149370165018682),(722,1648386740299874350),(728,2352974933726346100123832875687944),(730,1148555358832550047),(732,1387177408264028205),(734,544757697290698821731009740884),(743,1396180210076278806),(744,4280036467407403032595),(754,128150638416193211930918962),(760,63477857651021070496060933488509222943),(772,14295728309),(776,1013427026294751385),(778,123709756727446),(779,1148555905367113890),(780,121510330744965),(782,1391626030229389320),(783,48362678163844655122612260),(786,8301881609415315062930),(787,14765695123),(789,1720444883154100286),(797,1720444884026638398),(798,38387453479834795660148768),(799,123709488251087),(800,20771337532983820924986806187289886724),(812,1769950938648330244),(813,1787965337157812228),(815,9334876759544845877272),(816,1823994134176776196),(819,1878060424416108612),(820,117112082825369),(821,4612122914324849532953),(822,1013428124531286169),(823,531460493849042991),(825,15237542059880044871702),(831,3481873),(832,8302034753246612160657),(833,3547409),(834,169337474687026),(835,195720318058549),(846,3514649),(847,3547417),(850,37480611550193828399554626),(853,11437553313092724842521),(861,120410819149972),(864,436900845263814673),(865,12617964804669589348377),(867,3547433),(868,1769972931565568044),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(875,2531609),(885,3547447),(886,307041169708493863709275947074),(887,123709353918617),(888,15237447501881062907935),(896,3547457),(897,3252551),(899,10921796579615731417094),(904,3481929),(905,3514697),(907,14942340130748496445506),(909,14610298737421724516418),(910,126035018231867610875183154),(915,3481969),(918,180324605132825),(920,11437661439067005837365),(922,3449175),(926,864771401797632064),(929,1013431426019229760),(930,23891435597),(931,1134987379439861884),(936,3514721),(937,1143994578694602878),(941,3449189),(942,3481957),(956,959382179619250228),(958,1008886589873487968),(960,2951794321361308139528),(964,229255422582804),(966,14647097636781151133702),(967,7084373967159050666048),(972,4686004483257111658532),(981,1711563579859804237),(982,229252738285621),(986,2576128490155799620174094440783916),(987,99517748904073),(991,229255959896100),(992,186925366075477),(997,2576175536713549185937665373429806),(1001,14295670931),(1002,202317387898928),(1007,162732083355656),(1010,238047488950297),(1015,2576175536712552971679644323725334),(1026,959382180089503892),(1027,195726291075125),(1030,202318529019952),(1031,8389099573),(1033,7932964725840985636894),(1034,562985691710218257),(1036,1387137825643855877),(1038,35062243352584862296473608),(1040,116010624778388),(1041,4686035996358868394015),(1050,208915598884924),(1055,104465887019047),(1060,12654997893409333985302),(1065,180325276221465),(1068,943348093368850757556550410308),(1069,540419908648873741938555603450339256377365),(1074,14020088509751603486811),(1077,4686036004055450034244),(1080,202318528651281),(1111,180325745983495),(1112,2892057),(1113,29319919527889374464360468),(1115,14093884498194169839678),(1120,3416421),(1121,3023205),(1123,3383639),(1124,2810185),(1125,1481735960290443286),(1126,3383607),(1127,14093884498192760234015),(1128,3416445),(1129,563003285909766176),(1130,309521886338974382107604516944),(1134,13023973324872827199510),(1135,12655038443398636167190),(1139,1333149062249586724),(1141,1148536116573626521),(1142,3383679),(1145,7822108621017824526366),(1150,16979329088),(1151,8322285632),(1156,309521886338974364513270726688),(1157,17113776192),(1158,8456732736),(1161,711647912471830561),(1165,3416405),(1169,314471831225602389870454898708),(1170,3449173),(1172,1148536116775370900),(1173,486442088486084625),(1174,14093884496543291547703),(1175,122060220833942),(1176,689133215487098910),(1178,7464798320405253933118329161383968),(1180,9371635122109512581172),(1181,262470492037476332793191841836),(1182,12617949331),(1185,84122639433780),(1186,139102516822164),(1188,3416373),(1191,139102651064468),(1193,53881774448660),(1197,162731278065689),(1198,3514709),(1200,122060220833990),(1201,88520954478622),(1204,116010759012502),(1206,4686036009554215944240),(1207,38386973832963681350492182),(1209,815239503753027635),(1210,968358042658701342),(1211,689133764974657566),(1214,87971199090697),(1215,84122571907081),(1216,138546250383427),(1220,116561185587284),(1221,116556688949312),(1223,2531625),(1229,11806488217657465503775),(1230,3449161),(1233,3579091732649788833800),(1234,38387896201690914952200230),(1238,9334863232798682423321),(1239,3449129),(1240,3023145),(1243,1932097572764778528),(1246,114861087508183985141809188),(1247,100617461989524),(1249,2793801),(1250,11437553318590417354790),(1251,11806488200064608370720),(1252,11437512784544503603238),(1253,8117414157133347471493),(1256,6004071144966971833987800838209544),(1257,162731278073894),(1259,139100503318661),(1263,1261055728110739476),(1266,287221736446443471758726299680),(1269,139102516822169),(1271,103366241173637),(1273,391858251249369095),(1274,1540353673946251286),(1279,186923151433810),(1281,103366375415972),(1284,180326417088537),(1286,3547445),(1287,118211795656797),(1290,3984933619668022067232),(1291,180325611864134),(1292,139102448779348),(1293,1391629878721413128),(1295,162732083421222),(1296,2924841),(1298,103366375415941),(1299,99517749108884),(1301,22012502021),(1303,38085258972469627871150124),(1307,2509049960989184098336),(1308,484581366492117963356714798398534962233388),(1309,1585320401456848913),(1311,3481897),(1313,11437553318590417379350),(1315,1261038134381191175),(1317,32039670540121858879045636),(1319,563003285909569568),(1323,19647258394216945212899336),(1324,153933775577110),(1325,10330415389651463372805),(1326,162731277991944),(1334,2576106208444092040377174826680351),(1336,84122572750881),(1338,815249400700018821),(1339,139102651064473),(1340,117110941622422),(1341,1878104410853965909),(1345,68725651447890),(1346,19647332212727234408218646),(1348,4280131067739663286308),(1349,118211795779732),(1354,12617998517),(1355,9371914347487110922366),(1356,162730942447641),(1358,64383085150145370989338758),(1359,38388006990268139162959920),(1367,130856045297830),(1368,118211594076295),(1371,186922681647124),(1373,1648386740299874343),(1376,26297162157935633918795784),(1377,7248314385),(1378,195721458909220),(1382,1071978771534889126),(1384,815239503753126021),(1386,529896674200279170007562338438),(1387,124255954919495),(1390,968389380887953558),(1391,968373436425642131),(1392,87971199107205),(1393,139100368961689),(1394,106115020128404),(1397,959382182505652377),(1398,37783433390988083417710640),(1399,1144031963700273247),(1401,22012264465),(1402,968391031027835033),(1403,38388006981259840262373424),(1404,180326417072145),(1405,100617260548231),(1406,139647641436209),(1407,117657408553009),(1410,100617462079638),(1411,963870386419851397),(1416,176478864810032),(1418,83572547788824),(1419,202315508604967),(1420,138548129792049),(1423,140200014921903),(1424,104465887043719),(1428,122060220457110),(1431,1148518522240098457),(1434,7896021713497137275014),(1435,14093884498192089202719),(1437,563003284097826848),(1438,990895284262535316),(1439,1878069771338743844),(1441,180326417072136),(1443,27808430103891370167140360),(1446,14647012062339038109700),(1447,14093884494344469831742),(1449,3579091732647238639638),(1454,24696938544),(1458,118211594150023),(1459,24696938576),(1460,69824827482120),(1461,11437512784544503373843),(1464,12544308441011691626564),(1465,435579043755355389315240166094248790573088),(1466,959367338091905157),(1470,990909030104211589),(1471,981897982156210240),(1474,35666890761360860283920409),(1475,180325611864089),(1477,68725986992164),(1479,13578452024990328553550),(1480,106113676853264),(1484,19949268479188366558019588),(1487,208915733127228),(1488,14020660519682112651324),(1489,1711436585663029340),(1490,968387732626989206),(1491,14020088509750529499195),(1492,1603345246266236933),(1493,1819512527936503857),(1495,102762089250996396344156183),(1496,9371617095063800545304),(1498,195720855248932),(1499,162730137034769),(1500,114861087508183985142071364),(1502,84122572824712),(1512,233652730994696),(1515,162730942341125),(1516,3578961101869296041992),(1518,15906414724),(1525,4686035980413802307632),(1526,1477228511902687300),(1528,2398355979149968146440),(1529,119688342092277903713206338),(1530,959370086870884500),(1531,1477234009930588228),(1532,981901830849675412),(1533,2951785314162053398536),(1534,117110941868213),(1536,117112082432132),(1537,815249399357276221),(1538,9372080983420290474079),(1540,15348708936173010460720),(1541,119860593524933),(1542,959366238379032738),(1548,8117490733720645304465),(1550,1771058585455820980232),(1551,557137400726875964603970633879),(1552,138000857333908),(1554,1765458338164301830),(1555,117660697198678),(1559,68725986992181),(1564,9297875169613139968124),(1567,720660063086247957),(1574,13023932792477858807830),(1577,162731278073864),(1578,87971199066245),(1581,959370086870941849),(1583,87421443252359),(1586,87971199090823),(1589,99517748904068),(1592,12986944724889504325663),(1594,720660063086321797),(1595,118211795796118),(1600,180324470562833),(1604,37783285731457754636484630),(1606,270246217769156616),(1607,1585336894333091927),(1610,8389140533),(1611,120960574963845),(1615,140202162667727),(1617,1139548160517644476),(1622,100067236438167),(1625,959367338091815044),(1626,67706598221985866740383840),(1628,999917327058518166),(1630,3578961118363514093593),(1632,990898033041604756),(1633,11806353092076257017881),(1634,120959232549017),(1637,162730942431257),(1644,14020088509751603241019),(1645,32038674285319895036256262),(1648,202317387915335),(1650,14093884494344268259387),(1652,217710416314417),(1653,119688268305299409180672066),(1655,869298092913451057),(1657,855784545655709831),(1658,202317387923521),(1660,8265132189720754159640),(1666,14905446628856040955950),(1671,88520953937936),(1673,1008890439170834528),(1674,88520954216478),(1676,1139532215585603648),(1682,869299743725289634),(1695,572025878663061589),(1697,2150158272886700134584116373004294),(1700,123709890871443),(1705,7896093772740442660997),(1706,1657394489108996143),(1708,9371662145907978174590),(1710,4259615216634865389204808041038199806283407404),(1712,2535563671855448907461402672087084),(1715,7084265880767993774144),(1716,4685968450060703891535),(1720,195728975102005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1561418 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a068c06b01a1 0x6e411e826702f6 0x129c17887d1053a 0x1f840da8061076e) (w 0x81409a812d0352 0x193c005803d024e 0x4d409681a90fc2 0x5ee005803d024e)) (q (w 0x1f840bd865f0039 0x49c09a812d0352 0x1f1a01ec00b007a 0x7dc16c4135813e) (w 0x4d409381eb160a 0x1ff209ac4a70026 0x5ee32781d30336 0x33c0cdc0771a1d))) (q (q (w 0x1fb414e8205076e 0x49c5948cb88353 0x83c0d08228841f 0x604570817b0352) (w 0x49c0c982cf00c2 0x2c01e8135003a 0x99c06880ce82f7 0x34614e8205076e)) (q (w 0x11e464b80b90a01 0x1f8446080d100c2 0xbc43e88c95047a 0x14dc09a801d094e) (w 0x5ec3e3800b0266 0x4cc19140d1807a 0x60424081e88343 0x135c2208c088353)))) (q (q (q (w 0x99c05f81690166 0x6d43d38061076e 0x1f840d480d10382 0x6843e8829d192a) (w 0x4d400e82050026 0x1f1c09982a7047e 0xf60bd800b007a 0x36a059ca1b033d)) (q (w 0x2ec00e40d195f6 0x36c5134135856a 0x4d457d80bb003a 0x22b209ac0130286) (w 0x2240c441698162 0x6040b883350732 0x120423f84d705ee 0x181c14288d50bde))) (q (q (w 0x6cc28d85930be6 0x2244447845d00f2 0x193c0be81350fe6 0x50c121864b0342) (w 0xf4013800b0026 0x1ddc19789348113 0x25a4363874f043e 0x314c5e882c50bce)) (q (w 0x117403c801d051a 0x5f442e836b053a 0x129c009818f0366 0x5c60be87f2826b) (w 0x7434d827d029d 0x22441b581bf17a2 0x129c0da807910ba 0x14f4329417b8c8e))))) (q (q (q (q (w 0xdac00e417d925e 0x129c0be82c50303 0x4d609a817102f6 0x2b7405f846d156d) (w 0x1c3415a82d91236 0x117405d8b87003a 0xf4013800b026a 0x2ec0c040898112)) (q (w 0x6fc14e8260826b 0x11e4146417180f2 0x204c42e81b302f7 0x117407b820502e2) (w 0xde01b8b7482e3 0xf402481710039 0xf425381350112 0x28940548326826b))) (q (q (w 0x5ec4474171856a 0x1ff422e80bb0366 0x9b40288cda82f7 0x1e43c0855304c2) (w 0xbc40bec20508ba 0xc6419080f7094e 0x4cc327817b101e 0x4d40b8801d007a)) (q (w 0x4c0058089025a 0xd1c1a087f28303 0xc640c081b30176 0x129c1788593101e) (w 0x5c400e864f02f6 0x4cc009812d026a 0xf601e800b0112 0x97a044c0ff0435)))) (q (q (q (w 0x23443898bb50482 0x1c1c35f86c51182 0x3ec08186610d72 0xd041a340fb80f2) (w 0xf407d82f1110e 0x117430d89810176 0x8142c9820b0bf6 0x128a07dc80f0632)) (q (w 0x1fd41d982d102c6 0x6cc56284d7017e 0x7844608b3f0f12 0x221c3dd834702fa) (w 0xf400582f110be 0x8142c9892b0176 0x203c18c83210626 0x23241d240ff81f6))) (q (q (w 0x90406085d304be 0x2cfc3c485470ae2 0xd1c0be88c111a2 0x1e422e85fb040a) (w 0xc6419085930416 0x230c5da4103901e 0x3ec07f810316ce 0x17ec102861b1302)) (q (w 0x1445cc40fb88ba 0x29745158a090182 0x1b1c389814b12b6 0x1e43b0875f0d3e) (w 0x40e21a890c81ff 0x107435a87070d7a 0x1e41028a090796 0x4ce06380ff114a)))))) (q (q (q (q (q (w 0x31c09981030e15 0x20fa07fc0ff114a 0x28fc16581f50552 0x52c34b869b1292) (w 0x22943fe836f01fe 0x26b404488671302 0x17ec102813d0582 0x217a07fc07908ba)) (q (w 0x2c07f8103984e 0xf409e805301f6 0x26dc36240ff8582 0xcd445689d10a26) (w 0x50c325836f039a 0x26b404488670ffa 0xb04009813f0206 0x4ce07b8079027a))) (q (q (w 0x85436d8a3f14b9 0xdbc15482fb033e 0x22443387fd00ae 0x1e409e82c1135a) (w 0x3fc099810301ee 0x3ec22e82050016 0xb0401e813d00a6 0x8f44bf8c5280a7)) (q (w 0x1fd202bc29d0d7e 0x22614e899b0392 0xab418a83490489 0x1eec4d7804e81f7) (w 0x187c04481d10df6 0x81402387f5023e 0xecc6b84047853a 0x15c2528ca31182)))) (q (q (q (w 0x27ac07285050bce 0x191c44d80470626 0xcc17887d910be 0x325444c404780c2) (w 0x76c3e1404f90be 0x15e032807702be 0x12843fe85ef165d 0x33c3a783b318e2)) (q (w 0x1174072805717a2 0x32543f08653053a 0x29c44694089840a 0x127c60084d70a12) (w 0x57c03e87b281ff 0x7a081c1ad036e 0x135c3a584a51182 0x145408188d30aaa))) (q (q (w 0xf5459781ef0fda 0x39407f85ef08fa 0xaf459f401f88ba 0x1e3a07fc2051182) (w 0x76c0ac815f00fa 0x1db42e3829f0f66 0x164c00f80e501fe 0x2243e888670ca6)) (q (w 0x11741028047009e 0x14c0308027007a 0x1f40f7401f8016 0x5640af8c650232) (w 0x1ca023c0e503b6 0x8f451b84410626 0x47c20287f50372 0x1eec05f81db02aa))))) (q (q (q (q (w 0x43c032807709ea 0xbc442f829d019e 0xedc149804108d2 0x7c2438205185e) (w 0x7e005803d00a6 0x1ce4a985df0405 0x121c617864f0525 0x11c57f85c68113)) (q (w 0x164c40783410eda 0x1843ec864f1132 0x16a402387c481ff 0x138c26d828f1276) (w 0x15341d185c70b82 0xd043a5876d1476 0xc842c9845d0c96 0x35a2081c80f0632))) (q (q (w 0x138c26d87170b52 0x181c19888d50da2 0x1f8a087c45d0bfe 0x1f7408781198c96) (w 0x203c19083190206 0x1842fd80070b26 0x117404480ff0a2a 0x17c40c883a48207)) (q (w 0x231c47687511752 0x1dac3ba88c10f12 0x17ec102845d0eda 0x2c62099c5ff0a2a) (w 0x117409985c7008e 0x4ce1c3890d114a 0x28ac1b081070d99 0x23b44ce835b0be2)))) (q (q (q (w 0x1d243a688c1118e 0x41e2ff85150e96 0x41c51d80470f85 0x1f8448681330b2e) (w 0x1c28a8103114a 0x1842fd8205070e 0x40e22e808901fe 0xc643ff8aef021d)) (q (w 0x164c407864b0642 0x17ec00387fd0ff2 0x4640b9805a820f 0x17fc3cc810e80b7) (w 0xc8418c805b0a26 0x8140038593101e 0x8840f740078bf6 0x74c0868ae105f6))) (q (q (w 0xdbc00387e1023e 0x3fc0198103020e 0x1e22e808900c2 0x2e7a02dc36f19e5) (w 0x6343ae83130f26 0x1861d98035158a 0x2c01e8053000d 0x5c43294007803e)) (q (w 0xad400983d504ee 0xb6404f8138803f 0x91c008800f01e6 0x7e019801f17fa) (w 0x6e43ec83fd0fe9 0x14e5fe885f06d6 0x10ac329862d0585 0x1f640f583d504d6))))))) (q (q (q (q (q (q (w 0x1122044c2b506d6 0x3dc3fa81471162 0x7bc1108afb00b6 0x1f6405f80df00f2) (w 0x2240b88cb318d6 0x7c44d845d00a6 0x1f6200fc2b50026 0x5c463581eb02a2)) (q (w 0x29b2029c887056a 0x11743fa8aef0372 0xb5c16c8313023e 0xdac14e87d903d6) (w 0xad444d805310be 0x194c020837480a7 0x226009801f00a6 0xdd40208b8b0041))) (q (q (w 0x2a41938a0303fa 0x4c00f80530112 0x7e200fc01d056a 0x280c16b81fd017e) (w 0x11bc2c9832b056a 0xad458f801309c2 0x30341ba40538042 0x191c02982b5163e)) (q (w 0x7ac09740538026 0x2c7c029836b0fb2 0x1c00e82b5003e 0x9c0058013007a) (w 0x230446889bc800f 0x191200fc5930be6 0x33d42d383d913ea 0x1ccc3b68231101a)))) (q (q (q (w 0x7f410a801f0d7e 0xddc30b89bf05ea 0x289453a80e70626 0xf5465a827701ee) (w 0x2c7c31885930026 0x222201ec29d056a 0x332c35f80d7181a 0x280a029c29d056a)) (q (w 0x1f6c02981fd0656 0xad458f8013007a 0xf6449864b10c2 0x186c029c3870ca5) (w 0xeec1d24089807a 0x1e7c4608735158a 0x1fdc59b85230f3a 0x2bec02d834301ee))) (q (q (w 0x227406d82211642 0x280c0fe81f70bfe 0x4c15a80a9064e 0xf4451808910c2) (w 0xcc444403d9126 0xf4450805b8082 0xdc0f4403d9126 0x344635403788f2)) (q (w 0xad44eb8089825a 0xad4044409f807a 0x114c22c808a8113 0x164c1db818b01ae) (w 0x49c0f582d88153 0x5c443080a90fb6 0x222404f82510112 0x4c01e84a7006e))))) (q (q (q (q (w 0x5d201bc89d10e6 0x77409381231a26 0xfd42298bec807b 0x12343e0800309ca) (w 0x224c163846f115e 0x1d7c389895d007a 0x227443983b7158a 0x325443085fb040a)) (q (w 0x1f6a001c037003a 0xdc00e80030176 0xd5412687bc8007 0x2b840d6896303b6) (w 0x218445181a9053a 0x1f6c3278647024e 0x228402088930176 0xe01b801d0006))) (q (q (w 0x1fc57684d70a1d 0x1ef40af829f08c2 0x77402380e518ca 0x218432588a30c0e) (w 0xcc1288c950b26 0x742fd81931126 0x2c0018889006e 0x60a01ec007004e)) (q (w 0x7a464b80ef099a 0x2cdc449847909e2 0x34941b487f7010a 0x7841cf834306de) (w 0x8cc14587bd042a 0x1afc3ce8ccb176e 0x4c32583411146 0x21842c98079040a)))) (q (q (q (w 0x22244078313192a 0x7401e87db0006 0x9c003800b006e 0x940da8892808f) (w 0x222401e80471142 0x1c00580370006 0x1643e84003804e 0x2e05d87e2800f)) (q (w 0x1d741f3806b02a5 0x1ca013c3b70e22 0x325a01bc3b7040a 0xf2c6a1403d8c32) (w 0x1e40c58ac108a6 0x13942c982df000a 0x842378a8309ba 0x356459a40478082))) (q (q (w 0x2d4568800918ca 0xef405f80470fc6 0x78c32882db10d2 0x2b0c1b687c51146) (w 0x141db85931506 0x84454800305be 0x16644d846f0082 0x1ce1db80470495)) (q (w 0x72042c29d1019 0x2b12044c059006e 0x15fc366816d0ec2 0xc15588a90b72) (w 0xd5c38d409f840a 0x1d744ae82bb0f82 0x1b6c36e88c70e22 0xedc3c6809f0daa)))))) (q (q (q (q (q (w 0x74155808913e6 0x8423785f500b2 0x1444d86030082 0x86454800305be) (w 0x16636d875d1589 0x288452e4089876e 0x7740af8065158a 0x33418e854910d2)) (q (w 0x16e42bf80bf018a 0x2c044819f016e 0xb7c00283b7040a 0xc2fe82ab1152) (w 0x2aec2d68d048113 0x6e42428245150a 0x3dc09087ff069a 0x19840ed876302ae))) (q (q (w 0x2fc06287c50f1a 0x19403b807100d6 0xb7c00280cf006e 0xa7410282ab1152) (w 0x1c432688a280e3 0xedc005864f10d2 0xc0108089115a 0x2d341a280948017)) (q (w 0x33ac38b82010a92 0x199c3e08ac519b2 0x22c48d88c111a2 0x324061845308b2) (w 0xedc2c9804d0316 0xa7445482df000a 0xc25388ad0bea 0x1934010865110d2)))) (q (q (q (w 0x1f142308568809b 0x2a5c0168ad10626 0x38c0ef800902be 0x164c1a6865110d2) (w 0x193433688ad0ffe 0x21a414e804d0fc6 0x8441680030ca2 0x1f12026c00b003a)) (q (w 0x19403b815f03b6 0x2b8c07181fd019e 0x5a4058890d053a 0x2c00e8021076e) (w 0x82038c04d1146 0x228c005801d0092 0x2e03887e3009a 0x8600580f11121))) (q (q (w 0x21a403c81bf0165 0x136001801d0556 0x8402680e50fc5 0x2fc451800b1122) (w 0x233411282ec8043 0xc7434a85b114ae 0x414456814d0bee 0x1f8c0128079037e)) (q (w 0x9600e82ab0c06 0x55c63a807b075d 0x226c0198652809b 0x2c4488021092e) (w 0x1c6410849e8043 0x1c203dc50d0819 0x3c4005889103ce 0x22b2044c00b1122))))) (q (q (q (q (w 0x844348c950c9a 0x2e3a010c089003a 0x5b45fb848f0ed2 0xc643b0870d0eda) (w 0x203c56283410642 0x117430182050b26 0xc45680898556 0x193c00588911152)) (q (w 0x330204fc6511146 0x4145fd81ad01e2 0x1c2054c45d00f2 0x27c00e80a91762) (w 0x2c0f388910006 0x841d986511146 0x81402c819e80e3 0x2d94313875280b3))) (q (q (w 0x325c32883c308aa 0x1c444d847902ee 0x2c448882d0042 0x13b431f8bf88043) (w 0x1c4282865280e3 0x224401084990936 0x23445dc40718016 0x27e2c985f31182)) (q (w 0x226c01984f90ca5 0x2c448802100e2 0xa2c0538afc80e3 0x164c22e876d0b8e) (w 0x194448688a3013e 0xc401a8071070e 0x126426b83b31802 0x8400588910936)))) (q (q (q (w 0xc623c849c8043 0x32f201ac0f115c9 0x24ec1a28bab042e 0x32245d384570e2e) (w 0x1c443aa85f30356 0x1a6c34f88ad11a2 0x1e452c80330d2e 0x180c45482df000a)) (q (w 0x1c608281bf04b6 0x3a454b8ab10ea5 0x22ca053c47901b2 0x2d9407b87ff0366) (w 0x135c05f84791562 0xc42ac88a30a16 0x8454580a70fc6 0x1d4a053c00b1122))) (q (q (w 0x20b402580a701ba 0x2c44880211516 0x22440108a8b01de 0x141c256404b8016) (w 0x2244328886909f2 0x12c44d800b0042 0x1c416082d2814f 0x844488003004a)) (q (w 0x226c05388a30016 0xa8a012c13d0096 0xc6417786e30182 0x81410583410642) (w 0xd400e82ab101e 0x21a448685f30b26 0xb7c0028105004a 0x2c0f388911152)))))))) (q (q (q (q (q (q (q (w 0x29c45180030c06 0x57a012c04b1136 0x2bf42508c65153a 0xd043b685c701ca) (w 0x164c416880f03ba 0x20845754035915a 0x117401a801d1272 0x1f8c0f3889110d2)) (q (w 0x224444d803300a6 0x8402580a71146 0x1daa005c0250016 0x3002010c76d045e) (w 0x186402f4025807a 0x1d246384015802a 0x3bc0f740358de2 0x12e5b2894f087a))) (q (q (w 0xafa029c53d0255 0xd3c2c0405f8b36 0x1dac476830a80e3 0x29e18785c10bb2) (w 0x27c1b184890445 0xd7c17540a98b26 0x56407b81210fee 0x125405f82dd073a)) (q (w 0x7f400e85e10bbe 0x1d6c2ba86870ade 0x18040a28791124a 0x192c04f800b0dc6) (w 0xedc2c985f50006 0x34609281ee816f 0x1ef205bc651016d 0x57c561826f00fa)))) (q (q (q (w 0xaac02c80bf02ea 0x194467c83b70b26 0xc05b84d703ba 0x1e3467440b7870e) (w 0x152452e89d300d6 0x1b1c50685b90afe 0x15d406280cd0ec2 0xb7c002859300b2)) (q (w 0x8141db82ab0bea 0x2dc32887da81af 0x2a0c26b8cf8816f 0xc1c3889d01ae) (w 0x194405b889308de 0xbac6778c52816f 0x29e40af80f700ca 0x77437186bf01ca))) (q (q (w 0xaac40783130682 0x74c58340df8b26 0xe40ad815f1516 0x7411d80eb02fe) (w 0x192c005860101be 0x2dc32887db1112 0xe1c47f800305be 0x73c12487d8816f)) (q (w 0x13e400c810b03c6 0x19240058beb0626 0x325400e829d0006 0x663e8864d0fc2) (w 0x2fac06fc6490015 0x28ba074c29d0006 0x712077c34f0696 0x24ec35780ff8a3e))))) (q (q (q (q (w 0x37c6aa816f0d92 0xb7c002887108b2 0x10b407783930f3a 0x1db4042859319ea) (w 0x1f74074831f062e 0x1f4414e87e10006 0x3a63ed86f9016e 0xd3c4b685ab05c1)) (q (w 0xa7416f80050c02 0x3a446880df0207 0x1f443ee80030fc2 0x2dc3ed80190fae) (w 0xbac13282e68033 0xefa074c2df000a 0x176430685ab0b52 0x14496863b060e))) (q (q (w 0x230437b88ed05be 0x193400c41078df2 0x164c56140198fb6 0x6340308114821b) (w 0x203c18986ef01ca 0x184400e4061840a 0x754030800a822b 0x56208ac11509f2)) (q (w 0x1ecc56880e31ace 0x164c06b8ac3003a 0xc08a885d076e 0x217208ac1d510c6) (w 0x454128411981ae 0xd7c43087ed11fa 0x456001800b069e 0x47e02080330fe5)))) (q (q (q (w 0x2182091c05b1125 0x49e3238251192a 0x4b63be82b904ed 0x17a42f682b70211) (w 0x4843db8215041a 0x5640af8235025a 0x1ddc07186c718ca 0x42614e807710e2)) (q (w 0x4ce5688c5f0259 0x258c084c1090f7a 0x191c1288127003a 0x1924430834d0fee) (w 0x161c0018343022a 0x1df208ac019016e 0x38c106893d18ca 0x1ef423085690626))) (q (q (w 0xa7408483790266 0x42664a801d0b26 0x2b4409680e318c9 0x4243fb88150f7a) (w 0x191c1288c95003a 0x20540ed87bc8213 0x191c128810912c6 0xedc196410990c2)) (q (w 0x161c08441278b26 0x42605b81150032 0x186c08480b70ca5 0x3dc0328c3e825b) (w 0xaac5218c53033e 0xe4c0d6846a8267 0x25cc1754135853a 0x7409a80f704de)))))) (q (q (q (q (q (w 0xe4c0d686010266 0x28340918133853a 0x1e9438086eb0d8e 0x7b43ea41238006) (w 0x16ac2d4825d1276 0x18ec2e585d90c1a 0xb7c00283070c72 0x3840af41358c02)) (q (w 0x84c62a87bc8273 0x1634090826f0fee 0xe4c0d681350a16 0x233446087270dee) (w 0xc44e86e30dce 0xa7402d88930246 0x27ba0a1c8610016 0x290c175801d0552))) (q (q (w 0x51e30080f704de 0x19bc0cf821902c9 0xaac18a831b13a6 0x54614e82df000a) (w 0x26bc0a889ef0039 0xe4c37c86fb1292 0x24bc0d685ef1112 0x22742c683a90976)) (q (w 0x546189829d0006 0x4ca0a9c25d1471 0x1d8438086c7141a 0x16ac2d481ed02a6) (w 0x18ec2e585d90c1a 0x54428583070c72 0x180444e82df000a 0x50c0018313028e)))) (q (q (q (w 0x2c091805b1126 0x18b42a8412390c2 0x4ce294847901d6 0x39e1d480e70619) (w 0x8c2f0829104c9 0x3dc13782e705d6 0x50e44e82df000a 0x12ec073c5ef01cd)) (q (w 0xedc083850b0286 0x224c09988890bf2 0x2304268801d00b6 0x1bdc37c88cd1292) (w 0x2c3008123071a 0x944430829d0006 0x2dc2c38109025a 0xea202dc1150032))) (q (q (w 0x3fc49d40d181a2 0x1164230839302de 0x1e2c576870111da 0x40c6b086af0f2e) (w 0x160c2d585a90d92 0x2fac4b68281063e 0x180416f80050b26 0x189207fc29d0c0e)) (q (w 0x2fac189893d1286 0x17cc160829d01fe 0x45432682510006 0x56207fc01900b6) (w 0x1e5c0d686eb0e62 0x181c2c988351212 0xc742c080bf0bee 0x94400180ff003a))))) (q (q (q (q (w 0x6408a805b0c9a 0x2ae055854881ff 0x37a084cc950039 0x16a07fc05b01fe) (w 0x46400141238c92 0x13e4030411990c6 0x48c00581df0232 0x2dc00c805b01fe)) (q (w 0x164c42c814480c3 0x1b8a08cc607076e 0xaa418982eb024e 0x2405a8b3d01ee) (w 0x46426b81df01c6 0x2c42e85f30c02 0x18400e86490c22 0x16c08a85870006))) (q (q (w 0x23fc05b80ff0032 0x93c1d5400981fe 0x125c0188c9701b2 0xcc42f401988f2) (w 0x237202dc5870032 0x142c3f6854d06be 0x12f425c80f70242 0x1ecc0908c7480c3)) (q (w 0x1dc06887ed1a1e 0x79440e850b0a36 0x56205ac45d0bf2 0x1fb468a80e10242) (w 0x217c285851b01a2 0x2d0c4e18ab6816f 0x24c40ac8065017e 0x366236818f0392)))) (q (q (q (w 0x133c31c85d90835 0x1c2c46088ed060e 0x180416f80050e1a 0x76c0ae40ff86be) (w 0x2be45a187b300ca 0xc06c87ed01fe 0x2d405b84d90bf2 0x10442f848108da)) (q (w 0x2ef206cc90d10ce 0x2be45a187b300ca 0x7bc3f680e101fe 0x2dc06c81250242) (w 0x12041db80b509b2 0x161c004800308da 0x2174020885f0bf2 0x2de433890d00b6))) (q (q (w 0x12f4092813903dd 0x1ecc03283c703b6 0xedc57c8b43142e 0x3fa06cc85d08ba) (w 0x17e4386891b16e2 0x81c06c40ff8a36 0x217c3f680ff142e 0x11741db88670082)) (q (w 0xaac34240d990ba 0x3540b3801d030e 0xcda05ec1c9017a 0x7bc4e583130f5a) (w 0x1c543868a0d017a 0x2d9425e83c7142e 0x117406c81210392 0x2174020885f076e))))))) (q (q (q (q (q (q (w 0xc02d80b710ce 0x16e48688670012 0xcfc05a846d00c1 0x1041db885f079e) (w 0x11742828d1910ba 0xc486805b09ae 0x16e43385870012 0x2b2030c513021d)) (q (w 0x2402d861b0a86 0x141908640815b 0x7446a940b585be 0x2b0c00e87b315a2) (w 0xb7c2c980890786 0xecc42f88630006 0x2de004805b015a 0xf04044823b0039))) (q (q (w 0x16c4318003016e 0xecc42f80ad0012 0x2de179885c8113 0x217c004805b0112) (w 0x28bc2138b7e8113 0x1294147847b0a06 0x3942e385c10942 0xc8418c83410eda)) (q (w 0xc06b880f10ba 0x4ea05ec59310c6 0x1edc007815b033a 0x3ac3e9823b0bde) (w 0x2dc00182df15d6 0x117404480bd003a 0x2402d861b10be 0x2c442e4089815a)))) (q (q (q (w 0x2f206ccaf5016f 0x36400e800908ba 0x224056805b0012 0x13cc64f8bf8817b) (w 0x217405f801908f2 0xc15580d700b2 0x3ac494405990c6 0x7405b80d788f2)) (q (w 0x2402d858700b2 0xecc04480ad0016 0x46c1d44059817a 0x2fc0ba405b81a2) (w 0xbac07b8a0d033e 0x22615586010dd6 0x203c18981dd073d 0x774199839e815b))) (q (q (w 0x67a056c0ad003a 0x22dc3d28a0d0556 0x15455740b78c02 0x2b7c0f783d316ca) (w 0x2fc28580b7003a 0x1084570815900b6 0x15600981d30242 0xbac18c8ba90155)) (q (w 0x28343ad819f05d2 0xa54155880f0dd6 0x2bdc00e87970f22 0xe5c26b8c5b028a) (w 0x77405887f30032 0x1543fc859308ba 0xb7c0028343050e 0xc30086310026))))) (q (q (q (q (w 0x62055c5f30012 0x117457b87f309ae 0x17cc00985930162 0x138c468805e816f) (w 0x1db42c185a909b6 0x171c54f8af71286 0x11742c985f30c0e 0x2f42708086817b)) (q (w 0x56414585f30b26 0xd7402d850b03a6 0x74c090805515c2 0x2b4145827f016e) (w 0x4c16f80050156 0x2400186010c62 0x21e0908ba480ab 0x25841f2844d0141))) (q (q (w 0x1ea400c84790cd2 0x2c414f81dd0fe6 0xfdc1e78087016e 0x193c004854300aa) (w 0x22400e40558026 0x1e941af84d7198a 0xc0048055119e 0xc02a851b1046)) (q (w 0x2c43f940558012 0x226325800a810f 0x69458c405580aa 0x77408d80cf02be) (w 0xedc05f817500ae 0x135c00c888f006e 0xac00e82050026 0x15c5a140198c9e)))) (q (q (q (w 0x110401b870d017e 0x87202bc205076e 0x29e4072815f0a12 0x15c447847903ba) (w 0x154015801d0032 0x323a00cc0090c9e 0x142426b846d189a 0xb343fe8c390a1e)) (q (w 0x243407b815f0a26 0x226453c80e50c06 0xc0ee864f0526 0x15602c80190012) (w 0xee421b80270f25 0xedc1ef836d0126 0x9e22e84e10b26 0x164c0304057912a))) (q (q (w 0x203c19083191316 0x2416f80051116 0x222030c0550006 0x6400480571a7e) (w 0x24e325805880af 0x15c12c80610039 0x181c22e851311aa 0x242c980930016)) (q (w 0x18602a85f300b2 0x15543da82990385 0x1c9c3a888b70b8e 0x1e2c3c9879511da) (w 0x181c300805f059a 0x1b3c35785ab0a26 0x140b085830b52 0xe4252405f85be)))))) (q (q (q (q (q (w 0x17c00e89430476 0x135c26d84e300c2 0x15c001851311aa 0x1174049800b0c0e) (w 0x1542c985f30012 0x2b540ad403980b2 0x1f4c007817f02be 0xc16f823b01d6)) (q (w 0x57c03e87ba80c3 0x233c14f897703ba 0x1e7453c80e50b8e 0x7440783410eda) (w 0x164c01c888700c2 0x2c02b80190006 0x154004845d0126 0xccc304401980b2))) (q (q (w 0x138c02f801d0073 0x181c28988d509b6 0x1f8400585f30b26 0x24001864f0c96) (w 0x2422e80190fa2 0x1f8202ac0190fae 0x2402a804105e6 0x283c3ec40558032)) (q (w 0x149c2a58ae480af 0x23b446787c716ca 0x192c00581450f16 0x11e43e8800300ae) (w 0x243ee80270fae 0x16600c80550fb2 0x2fc3ad88071515 0x181c0a282af0f22)))) (q (q (q (w 0x17e10285930be6 0x18600c864b0fa1 0x1f1c26b8b6505a1 0x18400588cf00be) (w 0x1e742e38b1503c2 0x203c18983410eda 0x1f5c23c8059003a 0x1f740018593004e)) (q (w 0x117402a87d90fa2 0x258202ac0190012 0x1f8202cc3cf0a76 0x643e880550c9e) (w 0x15623d86ba8033 0x164c196856d003d 0x135c085401f91a2 0x7f44738b3f0396))) (q (q (w 0x325400e80f105ba 0x33d43bb86c70eda 0x1f5c00c859308ba 0x17e00487dd004e) (w 0x1f1c02f8313003d 0x33d401a80f10eda 0x74013845d0fae 0x1f740048c950b26)) (q (w 0x7e3ec80030032 0xe4a02fcad10475 0xd3414e85931622 0x64030c1b90006) (w 0x5fc20c407d8012 0x9c443823b01d6 0x1f43fa8c95003a 0x7c00c8009112a))))) (q (q (q (q (w 0x24e2f7877880fb 0x1ee418981c11675 0x7bc284802d15a2 0x31943db81170bde) (w 0x740e4815f02b2 0x7c00c8009192a 0xb603e800905e6 0x72050c2f30f71)) (q (w 0x640168c9501c6 0x117401a402d803e 0x2400c807d006b 0x24c50a407d8006) (w 0x9c22e87f31806 0x1f43fc829d1676 0x640168c95003a 0x1f62c9801f0012))) (q (q (w 0x1fe402f80270fe5 0x740d681b91226 0x2400c802d192a 0xa6a00fc07d003e) (w 0x2c300834f0b26 0x161c02d80530a16 0x6418e8003070e 0x325400c402d803e)) (q (w 0x1db41d9809e80bf 0x15c07884790942 0x9c22e87d719ea 0x6400487dd0b26) (w 0x39a013c01f094e 0x150c32988eb0a7a 0x641c385870012 0x15e00f81210c36)))) (q (q (q (w 0x7c09081c915c1 0xb602b801d005a 0x7432980d7010d 0x242a1802d00be) (w 0x7c30d8019070e 0x18400c8109004e 0x223a00fc0090032 0x9e05f80e5006e)) (q (w 0x55c600847d0349 0x1b0407b87c318ea 0x2dca016c51312de 0x1bf41da85110a1a) (w 0x2f4406781c10d82 0x55c02680650f86 0x81445282df000a 0x724301866f053a))) (q (q (w 0x952026c0350ffa 0x191465683431092 0xfdc2d9853f045a 0x13407b8c39002a) (w 0xaac16f85e708fa 0x201401a87fd0c06 0x1ff40e4802d0016 0xa4c44c8055006a)) (q (w 0x9c10283870b0e 0x6400f802b003a 0x266a00ac0090006 0xd3c3fe8c05020e) (w 0x327c05c800b0242 0x11e454580250766 0x74013829d0bf6 0xc00c801f0056))))))))) (q (q (q (q (q (q (q (w 0x3412012c0150012 0x6e41228a85042e 0x3dc09087fd069a 0x19843e181db02ae) (w 0x3341a8806500d6 0xedc01b80cf018a 0x9c00a8025111e 0x741558205053a)) (q (w 0xb7c002802b114a 0x7c00180190012 0x96323800a802b 0x191c005851b020d) (w 0x2407b85cf004f 0xc00c834d002a 0x1fa015c6f7119a 0x76c01785ef1562))) (q (q (w 0x2b8c0ac815b05ae 0x17ec013402d867a 0xe4c015802d003a 0x64004834d0372) (w 0xa0a013c0150006 0x33c06280cd0222 0xaac1028037048a 0xd3c30082df000a)) (q (w 0x33c0cd815e8057 0x2b8c4ba81fd005e 0x13600a8009005a 0x13400e802b0049) (w 0x2401387f90fe6 0xa7400a80030032 0x130c37640278032 0xed414485570aaa)))) (q (q (q (w 0x2d740dc845d076e 0x1bf437f87270ea2 0x141a681b90726 0x7c001800905be) (w 0x1fca026c019053a 0x9e013804d076e 0x18ac0218b4f1275 0x191c0058601069e)) (q (w 0x1ddc5da8cf50b2a 0xc5446088cd11da 0x1afc35e86c70636 0xa741028c53191a) (w 0xc00c82df000a 0x10e004845d0bf6 0xb40ab801d00ca 0x5401381210392))) (q (q (w 0xaa013c01514ee 0x176420a402b876e 0x1d745a7862b125a 0x142c36a86db11da) (w 0x81407d866f033e 0x7402d82ab0bf6 0x18041a780e301c2 0xe1c2c382df000a)) (q (w 0x2401380bf0006 0x540128019053a 0xb601b8886804f 0x142c1a781351245) (w 0x294323827b0016 0x1ee4047806307a2 0x47c47980770392 0x194016804106f6))))) (q (q (q (q (w 0x287c11b8bb5042a 0x23b451f875d0e4e 0x67c36a86db119a 0x7bc15585fb040a) (w 0x38c06a80e1003a 0xe1c2a182df053a 0x2400c80e5017e 0xb600a80270006)) (q (w 0x55c07b896f0049 0x2400c804300ca 0x23ca01bc1c90006 0x2b8c0ac815f005e) (w 0x47c0e48037003a 0x640048041006a 0xbe00a802d0006 0x406781a312f9))) (q (q (w 0x2b8c00581fd069e 0xc2a1801d0c8e 0xd600c829d0012 0xd4012c02b0049) (w 0x2254443829d076e 0xc00c8009005e 0xae0168027002a 0x15a400e831317e9)) (q (w 0x2c1a781a70002 0xcc22e829d0c8e 0x54013802d0056 0xc00c80090a86) (w 0x2fcc38183728003 0x41c2ca899d0a2e 0x141c685690df6 0xa741db85f905be)))) (q (q (q (w 0x29ea00ac34f08ba 0x1c54386870108b6 0x145c5f9870306e6 0x1c72013c29d076e) (w 0x1c9c04d81970ace 0x1e8410a86eb133a 0x26943d2879d0f3e 0xc94158860f19ca)) (q (w 0x9c13185ab0b52 0xb7c00285970b2a 0x18041db801d0bf2 0x117414e8129069e) (w 0x137c25b4015802a 0x246c53d899d16e2 0x29c3b6876f0b52 0xb7c002801519ea))) (q (q (w 0x117400e83b70bf2 0x6419e86470016 0x10400487dd0006 0x7c00087e10fae) (w 0xa740124015803a 0x6400487d7002a 0x7c3f087dd0006 0x12c22a40158002)) (q (w 0x5dc0188c970786 0xe1c2c380090a86 0xcc3ec84790032 0x400f87e1002a) (w 0x7c3f080150a0a 0x43f086470002 0x1d2c26a4001803e 0x2648687ed013e)))))) (q (q (q (q (q (w 0x5644980791581 0x6660085ef18d5 0x9cc410401f81e2 0x7400f8b7d01e6) (w 0x126424d8550803f 0x6e00d84c0804b 0x1ff2013c36b1125 0x1400481790652)) (q (w 0xa74201400985be 0xae43087f700f2 0xcac013822d0012 0xec0128c9f1842) (w 0x400183b30932 0x6c00c8013090e 0x194c31884d70fa6 0x3c427985030072))) (q (q (w 0x1fb2004c4f90a0a 0xac5c287fd0652 0x11b43018c0d045a 0x128401385e70bde) (w 0x1432980091516 0xc16f8001090e 0x140c3e9801b0026 0xe428280f109e6)) (q (w 0x7400f84d709f2 0x222454182508013 0x1afc01489c48033 0x27c2f184730dc6) (w 0xc16f80050032 0x403c83b7113a 0x22242fa85930502 0x1f2a00cc29d04a2)))) (q (q (q (w 0xd3c4b680190b56 0x22744308251053a 0x400280491112 0x66001860105be) (w 0x2a64014804519c9 0x1db43ce819516d6 0x1437c86e30d7e 0xa7403c860105be)) (q (w 0x11409a401f869e 0x1c044768775032a 0x1438a870b0e26 0x961a7829d05be) (w 0x130c10c85e11349 0x1a94152856f0c1a 0x945c3872d0b76 0x17e41db82df000a))) (q (q (w 0x16a400f88c1069e 0x11c43a284e88057 0x142d4802b0926 0x246c2fc83b705be) (w 0x28a015c01f1182 0x324061813f0dd6 0x18dc55b863d0f4a 0x1430684710986)) (q (w 0xd3c03c860105be 0x943528b86805b 0x7c46082df000a 0x7c48d802b005a) (w 0x222444e8861053a 0xc253800106d6 0x271a00cc0190c36 0x1bac48d82eb175e))))) (q (q (q (q (w 0x1c5438685e30e02 0xedc3008b87103a 0x7e1a780790bf2 0x122c09f82190129) (w 0x3dc06940258876 0x2f5c09a80e90a16 0x1d7439381950fbe 0x1c0437586c711da)) (q (w 0x180439787250e56 0xd3c14e8079076e 0x122c01284ca8057 0x1164229802b13fe) (w 0x17e414e834f003e 0x222444e8861076e 0x64253801d06d6 0x400e80030012))) (q (q (w 0x122c2ca82688033 0x177c2fc83b7054a 0x14f43fb401f93fe 0x2fec07b80fd0976) (w 0x11b4265801f08a6 0x129c16f800513fe 0xedc03c8b47113a 0x291c08e814c803f)) (q (w 0x1cbc395869f0e22 0xb7c0028b47003e 0x7e03c83b7094e 0x1cb410c84530549) (w 0x1c440a58a99170e 0x1cbc395869f0d8e 0x1e41db82df000a 0x164c1284025853a)))) (q (q (q (w 0x12e41e382690c8e 0x944ff846d0bbe 0x1fdc29e80d301ee 0x129c001801f0362) (w 0x403c85f9076e 0x9442c98cd8803f 0x2fc06180290846 0x5340a58a99035a)) (q (w 0x1c3434f86c711a2 0xc16f80050e2a 0xa7400080790bf2 0x179c2da832a8057) (w 0x20c07684b9031a 0x6c43fb80530a7a 0x86404e402d835a 0x1ef41e3802d183a))) (q (q (w 0x2bcc396845908a6 0xb7c002802b170e 0xa7403c85f9076e 0xdac00f84d7113a) (w 0x7e00084a70006 0x179c2f785b5025d 0x14c29e80ed0976 0xc07b80fd0fee)) (q (w 0x9400f402b8002 0xdac44488610056 0x400184a70026 0x7400480190016) (w 0x10417980668033 0x21740df8bd8803f 0x7e0828079003e 0x222444e807310c1))))))) (q (q (q (q (q (q (w 0xc00c8027003e 0x66004801d0002 0x11c25a88c316b9 0x7e1db824b053a) (w 0x7c4318ceb1505 0x2b041e483cb0cb6 0x92c1db80c90186 0x11bc03c82df000a)) (q (w 0x1ba412b80de803f 0x408286030dfe 0x7c00040258006 0x7e020800300ce) (w 0x22bc10c87e50e29 0x12441a780de8057 0xb600180010dd6 0x1eac43282d50a49))) (q (q (w 0x1e5c4298579010a 0x1c5439d87610eee 0x11dc56083c9005a 0x150c16f8005001a) (w 0xac03c84030b26 0xae0018001053a 0xac5d48a2117ad 0xae2c9829d0002)) (q (w 0x214074845301dd 0x336418f8bd710a6 0x233451f87110e4e 0x1a5434d88d1065a) (w 0x180c01589df0d2e 0xa740008003020a 0x2344012402b8b26 0x171a012c6970d3a)))) (q (q (q (w 0x1cec3bb86c307ae 0x14006802d08ee 0xc000829d05be 0x37a006c3bb0b26) (w 0x277c00682190fde 0x17cc01583bb004a 0xc08282df000a 0x942006c88b0002)) (q (w 0x217400680258c9a 0x642a18009003e 0x7e27e8310801b 0x178c2ea86e30905) (w 0xedc541809f01a6 0x6a00fc4d7003e 0x6e27e8d4909de 0x116408188d10115))) (q (q (w 0x25b40c585830b52 0x180416f80050b26 0x9414e83b7069e 0x2c00085430006) (w 0x13ec00f80168057 0x9d200fc0010006 0x5ac0c2402d88ce 0x76400f8680805f)) (q (w 0x18543f9850b0622 0xa407b80fd060e 0x23b44d78b6b0122 0x2fc437b86fb119a) (w 0x1e416f8005138e 0xc1a786010002 0xba00fc29d1116 0xb400780ed0106))))) (q (q (q (q (w 0x1fcc00d85310256 0x400f81ad0362 0x25b4012401b8026 0x25410a8acd0b4e) (w 0xf3c29684bf01ee 0x18042a180010036 0x6e14e8003069e 0x3f421c86790119)) (q (w 0x24404c8659060e 0x19fc5b58bd70052 0x85c46688ed135e 0x1bdc37d86fd0432) (w 0x6ec23082a117e2 0x222c14e801b0f72 0x2c300834f0056 0x1403c80970c92))) (q (q (w 0x6e00182df0002 0x19ec04083e90119 0x26407e8b4d0cee 0xb7c002814d00ea) (w 0x1c54341869f08c2 0x43400b401f9902 0x14c409580ed0702 0x80400f81ad035e)) (q (w 0x332c5eb8219042e 0x320438a86c71532 0xc00987b3053e 0x18fa00bc00100f2) (w 0x135c3a18a8308da 0x962c9886a803f 0x9a41b1876d19c1 0x17e42ef84891496)))) (q (q (q (w 0x1792014c4e50b26 0x2032015c56f0eba 0x1c343b6872d15ae 0xc4c05f8b3c805b) (w 0xb4017c12706c6 0x94014802b0ace 0x164c3008607003e 0x150c32488ff0016)) (q (w 0x86410a85f900f2 0x2f5c665820104ca 0xb7c00288630002 0x17e401740298006) (w 0x1afc0148a988057 0x150c47f801f0056 0x3572014c001035a 0x1cb467082950b7e))) (q (q (w 0x13742728029170e 0x94386876d0f3a 0x7c30086070056 0x192447f800b0b26) (w 0xc16f8005035a 0xa600088630a86 0x534523811d029d 0xb7c00286970e1a)) (q (w 0x7c015402d80f2 0xb40f1854311fe 0xedc42f80170052 0x24006801b10ba) (w 0x64001801d0002 0x114c67083dc801b 0x309200bc76d0e1a 0x36c39686cf007e)))))) (q (q (q (q (q (w 0xac59e870d002e 0x1374272833303c2 0x2b0c01287bd09ae 0x222444e83b70b26) (w 0x14253804904a2 0x193c000800305be 0x66328864b0016 0x30c00a82ff0049)) (q (w 0xedc2378b690192 0x222444e80790496 0x28200ac2df000a 0x4c3f981bd03ae) (w 0x4c454a83431a7e 0x542898333059a 0x641498027020a 0x193c325800b0ca2))) (q (q (w 0x740008003001a 0x80466540098012 0xedc012400d852a 0x661a28cc2802b) (w 0x3600689b103e1 0x14441e488cb00b9 0x296c36b88188037 0x16bc1f6401d80de)) (q (w 0x2fcc38d86cd08a2 0x9605d8000803f 0x1e405940278012 0x76063801c8053) (w 0xae08082190aa5 0x25242688d05052d 0x1e44458a5d0d7e 0xb7c002802b0cc2)))) (q (q (q (w 0xaac00e80290182 0xb600080090006 0x193c42e828313c9 0x222c2fd82e505c6) (w 0x140158661040a 0xa4060801d05be 0x400480030556 0x10c4275854e805f)) (q (w 0xf341da875507de 0x29643c08bfb0d3e 0x1bf400c403380f2 0x28fc11c828f10ba) (w 0xbc52e802d0c9e 0x19843a087090066 0x304015865b0706 0x1400e80790052))) (q (q (w 0x186c00182ab05be 0x4f400482c1135a 0x6622e888b0002 0x23340cf813f05d9) (w 0x297435f86bd1292 0x1c6a016c0790556 0x28ac429865b076a 0x23b43888b4f0c56)) (q (w 0xb8c0cf86d50db6 0xb7c00280f9027e 0x1804016845d0556 0xce30e819e805f) (w 0x400c81bf052d 0xeac5b280ae8033 0x11e40bb8031192e 0x2fc01440318026))))) (q (q (q (q (w 0xc15584a5006b 0x251201bc0090002 0x2f7465185e7006a 0x400182ab006e) (w 0xa201ac5050012 0x325c23c885f04fa 0xb044d680030556 0x2c000813d0012)) (q (w 0xd3c0cc40398c8e 0x115201dc5fb0556 0x217c23c817716ca 0xc4c01b83c30076) (w 0xc01c81ef006a 0x4f400482c1135a 0x10f42a180130002 0x193c323800b0a0a))) (q (q (w 0x1fb423c804a806b 0xd40df81b310be 0xb044d680190c9e 0x66000813d0012) (w 0x141401840359432 0x193432381f3087a 0x409e8019006a 0x2200cc0090582)) (q (w 0x6600080190176 0xc6063806d0065 0x307c27684f71815 0x4c4b0892f02ee) (w 0x4da01ac4790c7e 0x3c01e80b900b2 0x4f400182df0022 0xa2008c4790002)))) (q (q (w 0x2d943fe80378366 0x300405f80dd0e8e 0x6400180090556 0xe600884790002) (w 0x2400c8025111d 0x19ac00340258072 0x24000813d090e 0xdc3f64007804a)) (w 0x2fc06e873d16ca 0xc00482ab1802 0x2174000801108f2 0x7800e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,24),(1,54),(2,1491011),(3,118210385682496),(4,52),(5,2080894),(6,59378996977689),(8,14430150789),(9,163),(10,69827377725525),(11,228705666981956),(12,253),(13,436896997912526856),(14,238718270189019141),(15,539028372847375217223801298520766306156576),(16,111527760768484180207255556),(18,14429421665),(19,85),(20,238718270189019156),(21,247727118711201799),(22,4353679328514568101913),(23,2576128492270571150671368935366662),(24,238718269719232517),(25,1955580065539952902152),(26,123709958054101),(39,1135024766727143477),(56,38388006751549868504162324),(61,12618104424505784590358),(67,7933054801685917736990),(68,1581182),(84,15385147571204566581301),(88,118205889388629),(90,309517048606315360509656973316),(93,5704687641),(111,1843326),(137,119996218070701037062397956),(149,999917325649174660),(164,123622995615119366364069913),(207,169328347856916),(253,1000352270420319868178714255392),(260,1711537191580508205),(261,486442089626935301),(264,9298122836800547758105),(296,16912449632),(297,1711563579859542061),(326,7933045760948537917465),(345,38388006882151508784439321),(356,11363757332347545362452),(387,1720444882952609847),(392,981901280825409620),(413,486432742637248529),(434,311992928795602618697247981598),(465,24696938593),(466,881516675482676841161454436356),(470,896305396087570564),(506,15053020595190753755202),(587,120960709206164),(616,169328817659957),(676,262463237744594294381683556356),(681,238711673119252502),(704,314474551308705532734266056724),(708,15975452360722967076886),(711,1711436585125765173),(718,980559736975376149370165018682),(722,1648386740299874350),(732,1387177408264028205),(734,544757697290698821731009740884),(744,4280036467407403032595),(813,1787965337157812228),(816,1823994134176776196),(825,15237542059880044871702),(847,3547417),(853,11437553313092724842521),(867,3547433),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(896,3547457),(915,3481969),(936,3514721),(942,3481957),(958,1008886589873487968),(960,2951794321361308139528),(991,229255959896100),(1031,8389099573),(1069,540419908648873741938555603450339256377365),(1120,3416421),(1123,3383639),(1126,3383607),(1128,3416445),(1130,309521886338974382107604516944),(1135,12655038443398636167190),(1142,3383679),(1156,309521886338974364513270726688),(1157,17113776192),(1173,486442088486084625),(1188,3416373),(1197,162731278065689),(1220,116561185587284),(1223,2531625),(1233,3579091732649788833800),(1252,11437512784544503603238),(1286,3547445),(1303,38085258972469627871150124),(1319,563003285909569568),(1348,4280131067739663286308),(1419,202315508604967),(1446,14647012062339038109700),(1449,3579091732647238639638),(1458,118211594150023),(1480,106113676853264),(1488,14020660519682112651324),(1489,1711436585663029340),(1498,195720855248932),(1536,117112082432132),(1548,8117490733720645304465),(1577,162731278073864),(1595,118211795796118),(1600,180324470562833),(1610,8389140533),(1637,162730942431257),(1652,217710416314417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1561418 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x9401bcc950011 0x1e40194007800e 0x2fc63b80f70067 0xf4c06e83ac8073) (w 0x241558c010072 0x4c23c80010006 0x30401940138022 0x86405a802f0073)) (q (w 0x180401dc02d005f 0x222c407828d1312 0x24155845d0162 0x2d201ec0010006) (w 0x6cc01985530182 0x16f201fc2ab01fa 0x293c01484d7017e 0xcec3dc880f0626))) (q (q (w 0xec22e8593040a 0xfc04389890c02 0xaac058888b101e 0x4c01280030012) (w 0x3e011800f0002 0x235418884d71831 0x181c07a850b0a76 0x2624240847f0256)) (q (w 0xf43dc8b910fe6 0x82c4958313007e 0x4f42c9845d101e 0x205c10285f70582) (w 0xc00480bb1116 0x94009800f0002 0x1aac0444007800e 0x1b545b288cd0fee)))) (q (q (q (w 0x2fc06e819f0efa 0x222423c80111802 0x400180090556 0x522007c651004e) (w 0x1aac64086af038e 0x139426e86cf07ea 0x5c37186970e1a 0xedc2c980a9002a)) (q (w 0xb7c002886310ba 0x32c2c040118bee 0x1622009c34f063a 0x2e844848797027e) (w 0xd3c00985930b02 0xc3038011063a 0x6412885f70002 0x4606f800f0012))) (q (q (w 0xacc3f6831d00e1 0x14c429780bf0016 0x13e401a84970a16 0x400180090022) (w 0x46007801904a2 0x218400c803704a1 0x1e003800f0022 0x194400c804f0011)) (q (w 0x1804016400f800e 0x400580030012 0x44017880e8023 0x164c10588950556) (w 0x2400180191132 0x1c000800f1126 0xd7400f40118016 0x196c26d84e30da2))))) (q (q (q (q (w 0x293c06083190cc2 0xa4407800d0056 0xaac16f8005040a 0x164c105845d112a) (w 0x1a5402886728027 0x404034814d0f02 0x2c0088012802b 0x6444c80030012)) (q (w 0x1c00788930002 0x42a980088023 0x171c13886d08027 0x1c9c104858f0b82) (w 0x1b8c373894911a2 0x8241b240178b26 0x283446882c903f6 0x1d543a581410e02))) (q (q (w 0x10dc21985551346 0x3f422e82790b4a 0xb7c0028b4d0ec6 0x1b4200fc5930416) (w 0x2344104858f12b6 0x1ddc3b686c7141a 0x5c4e4801f0b82 0x1400980f90cc2)) (q (w 0x164c105889505be 0x6444c80110c62 0x3c449845d002a 0x400482ab000e) (w 0x85c00140138006 0x44c36640158026 0x2344104858f002a 0x1ddc3b6869f141a)))) (q (q (q (w 0x82c44a82df000a 0x224c00c88990b26 0x40048007001e 0x216c67440158006) (w 0xb7c0028029001a 0xc6426840178556 0x5a00fc593002e 0x7c50687970b1e)) (q (w 0x10dc51740178b26 0x1d442c782530aaa 0x1b8c37488c111a2 0x17042e38b17002e) (w 0x117444a8013002a 0xc00c88990b26 0x400788930012 0x4e0088631000e))) (q (q (w 0xb405a80f90071 0x22541558013101e 0x6444c85930416 0x3c44980090006) (w 0x217a009c0070002 0x224c00881bf0c96 0x460038001001e 0x196c2a48ce91511)) (q (w 0x3401580c10632 0x141028029101e 0x164c2fb82ab05be 0x82c00985d30022) (w 0x3c449845d0b26 0x240038899112a 0x1e00c80010006 0xc642a487bf0d2d)))))) (q (q (q (w 0x154c2e8814d0642 0x1403c8205101e 0x742fb810505be 0xc00080070556) (w 0x263c665400d8012 0x3e14a81ff0b72 0x1e4c1d184e71745 0x2ed4460875d0eda)) (q (w 0x15243a083eb07e6 0xc6410c80c10cb6 0xb400780310066 0x1405d8205101e) (w 0x41430182ab05be 0x17dc0018001000e 0x237a006c00d0012 0x13441d28ce90602))) (q (q (w 0x1af436a875718a6 0xc1c2ce400f8c06 0x3c46388ed00f6 0x8401682190cb6) (w 0x14005851316a6 0x1174452860305be 0x30403c801b0062 0x94400381050066)) (q (w 0xc1558019001a 0x84448580010012 0x64004800d04a2 0x8007094e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h20 h28 h36 h44 h50 h56 h64 h78 h115 h116 h122 h124 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u108 := (R u128 (R u124 (R u116 Z3095 116) 124) 128)
  have u92 := (R u128 (R u124 (R u116 Z3096 116) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561418 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u50 (R u20 Z896 20) 50),(R u101 Z1895 101),(R u57 Z3012 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4100,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3397⟩,⟨Z520,(R u21 Z1449 21),Z2372,Z3619⟩,⟨(R u78 Z714 78),Z1599,(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u115 Z982 115),(R u101 Z1938 101),Z3178⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u56 Z1202 56),(R (R Z2167 u108 108) u122 122),Z3445⟩,⟨Z545,Z1518,Z2399,Z3670⟩,⟨Z760,Z1659,(R u50 Z2771 50),Z3884⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),(R u101 Z1986 101),(R u128 Z3241 128)⟩,⟨Z462,Z1288,(R Z2222 u123 123),Z3510⟩,⟨Z567,Z1548,Z2432,Z3745⟩,⟨Z797,Z1756,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u56 (R u36 Z2030 36) 56),Z3325⟩,⟨(R u78 Z496 78),Z1352,Z2341,Z3572⟩,⟨Z618,Z1573,(R u128 Z2477 128),Z3783⟩,⟨(R u78 Z817 78),(R (R u36 Z1841 36) u52 52),(R u57 Z2927 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3987,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 Z901 50),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z290 78),Z4115,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1180,Z2124,Z3417⟩,⟨Z528,(R u85 Z1482 85),Z2376,Z3651⟩,⟨(R u78 Z721 78),Z1609,(R u101 (R u85 Z2736 85) 101),Z3871⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z995 20),(R u37 Z1959 37),(R Z3182 u64 64)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,Z1235,Z2188,Z3460⟩,⟨Z550,(R u78 Z1529 78),Z2411,Z3710⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u56 Z2814 56),Z3897⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R u128 (R u124 Z3296 124) 128)⟩,⟨Z474,(R Z1311 u28 28),(R u101 Z2304 101),Z3517⟩,⟨(R (R Z588 u28 28) u44 44),Z1557,Z2444,Z3758⟩,⟨(R u78 Z804 78),(R u36 Z1770 36),(R u57 Z2914 57),Z3920⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4078,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1112 85),(R (R Z2058 u100 100) u120 120),Z3331⟩,⟨Z500,(R Z1363 u28 28),(R Z2353 u14 14),Z3578⟩,⟨(R u78 Z647 78),Z1580,(R u50 Z2547 50),Z3825⟩,⟨Z821,(R u37 Z1873 37),(R u121 Z2941 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z932 u84 84) u114 114),(R u37 Z1908 37),Z3129⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,(R u56 Z1191 56),(R Z2140 u44 44),Z3428⟩,⟨Z533,(R u85 Z1493 85),Z2387,Z3656⟩,⟨Z730,(R Z1630 u64 64),Z2753,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u20 Z1012 20) u52 52),(R u37 Z1969 37),Z3211⟩,⟨(R u65 Z437 65),(R u57 Z1248 57),(R Z2194 u44 44),Z3471⟩,⟨Z556,Z1537,Z2415,Z3716⟩,⟨Z783,(R u101 (R u65 Z1704 65) 101),(R Z2832 u51 51),Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u36 Z2016 36),(R u128 (R u124 Z3309 124) 128)⟩,⟨(R Z481 u14 14),Z1319,(R u101 Z2320 101),Z3524⟩,⟨Z596,Z1561,(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨Z808,(R u115 Z1810 115),(R u57 Z2919 57),Z3925⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4084,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u21 Z1133 21),(R u57 Z2070 57),Z3339⟩,⟨(R u78 Z504 78),Z1378,Z2361,Z3610⟩,⟨(R Z670 u69 69),Z1586,(R (R u50 Z2563 50) u52 52),Z3829⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1882 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z944 20),(R u37 Z1915 37),Z3155⟩,⟨⟨Z378,Z4131,Z378,Z378⟩,(R u56 Z1198 56),Z2148,Z3434⟩,⟨Z541,Z1507,Z2391,Z3663⟩,⟨Z748,(R u128 Z1642 128),(R u56 Z2767 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u37 Z1973 37),(R Z3234 u64 64)⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),(R (R Z2217 u108 108) u123 123),Z3505⟩,⟨Z560,(R u78 Z1543 78),Z2425,Z3722⟩,⟨Z787,(R u36 Z1727 36),(R Z2856 u120 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1081 21),(R u56 (R u36 Z2023 36) 56),Z3319⟩,⟨Z489,(R (R Z1338 u92 92) u122 122),Z2330,Z3566⟩,⟨(R (R Z614 u92 92) u108 108),Z1566,(R u128 Z2464 128),Z3776⟩,⟨Z812,(R u36 Z1825 36),(R u57 Z2923 57),Z3930⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4092,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u21 Z1144 21),(R u121 Z2093 121),Z3384⟩,⟨Z515,(R (R Z1391 u92 92) u123 123),(R u78 Z2368 78),Z3615⟩,⟨(R u78 Z707 78),Z1595,(R u116 (R u115 Z2626 115) 116),Z3833⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),(R u57 (R u50 Z2954 50) 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z897 20),(R u101 Z1896 101),(R u57 Z3015 57)⟩,⟨⟨(R u78 Z284 78),Z4101,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3399⟩,⟨Z521,(R u21 Z1452 21),(R u78 Z2373 78),Z3620⟩,⟨(R u78 Z718 78),Z1601,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R Z983 u84 84),(R u101 Z1941 101),(R Z3179 u64 64)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,Z1216,(R Z2168 u122 122),Z3446⟩,⟨Z546,(R Z1521 u14 14),Z2401,Z3680⟩,⟨Z763,(R u37 (R u1 Z1666 1) 37),(R (R Z2802 u114 114) u120 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4049,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u128 Z3247 128)⟩,⟨Z463,Z1305,(R u37 Z2278 37),Z3512⟩,⟨Z576,Z1553,Z2435,Z3746⟩,⟨(R Z798 u14 14),(R (R Z1761 u100 100) u114 114),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3916⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,(R u85 Z1108 85),(R u56 Z2031 56),Z3326⟩,⟨(R u78 Z497 78),Z1358,Z2343,Z3574⟩,⟨(R (R Z639 u5 5) u14 14),Z1574,(R u128 Z2481 128),Z3821⟩,⟨(R u78 Z818 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2928 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3988,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u50 Z903 50),Z1905,(R u57 Z3112 57)⟩,⟨⟨(R Z323 u5 5),Z4118,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,Z2135,Z3418⟩,⟨Z530,(R u85 Z1484 85),Z2382,Z3652⟩,⟨(R u78 Z722 78),Z1614,(R u101 (R u85 Z2742 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1001 20),(R u37 Z1960 37),(R Z3184 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R Z2191 u44 44),Z3465⟩,⟨Z551,(R u78 Z1532 78),Z2412,Z3712⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56),Z3898⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R u128 (R u124 Z3297 124) 128)⟩,⟨Z475,(R Z1312 u28 28),(R u101 Z2310 101),Z3519⟩,⟨(R (R Z589 u28 28) u44 44),Z1558,Z2450,Z3759⟩,⟨(R u78 Z805 78),(R u36 Z1774 36),(R u57 Z2915 57),Z3921⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z4081,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,Z1129,(R (R Z2060 u100 100) u120 120),Z3333⟩,⟨Z501,(R Z1364 u28 28),(R Z2354 u14 14),Z3579⟩,⟨(R u78 Z648 78),Z1582,(R u50 Z2551 50),Z3826⟩,⟨Z830,(R u37 Z1876 37),(R u121 Z2942 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z933 u84 84) u114 114),(R u37 Z1910 37),(R u121 Z3132 121)⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,(R u20 Z1193 20),(R Z2141 u44 44),Z3430⟩,⟨Z534,Z1500,Z2388,Z3658⟩,⟨Z743,(R (R Z1631 u28 28) u64 64),(R u56 (R u50 Z2764 50) 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1970 37),Z3231⟩,⟨(R u65 Z443 65),(R u57 Z1251 57),(R Z2195 u44 44),Z3475⟩,⟨Z557,(R u78 Z1538 78),Z2417,Z3718⟩,⟨Z784,Z1712,(R u115 Z2849 115),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u56 (R u36 Z2017 36) 56),(R u128 (R Z3314 u120 120) 128)⟩,⟨(R Z484 u14 14),Z1331,(R u101 Z2322 101),Z3525⟩,⟨Z602,Z1562,(R Z2459 u64 64),Z3763⟩,⟨Z809,(R u115 Z1811 115),(R u57 Z2920 57),Z3926⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4085,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 Z1140 21),(R u57 Z2074 57),Z3341⟩,⟨Z505,Z1384,(R u78 Z2362 78),Z3611⟩,⟨(R u78 Z700 78),Z1587,(R (R u50 Z2565 50) u52 52),Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1885 37),(R u57 (R u50 Z2951 50) 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z962 u51 51),(R u101 Z1933 101),Z3158⟩,⟨⟨Z379,Z4132,Z379,Z379⟩,(R u20 Z1199 20),Z2161,Z3436⟩,⟨Z542,Z1511,Z2392,Z3665⟩,⟨Z749,(R u128 Z1647 128),(R u56 Z2768 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1045 21),(R u37 Z1974 37),(R Z3235 u64 64)⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3506⟩,⟨Z564,Z1544,Z2426,Z3724⟩,⟨Z794,(R u50 (R u36 Z1728 36) 50),(R u56 Z2862 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R u56 Z2025 56),Z3321⟩,⟨(R u78 Z491 78),(R Z1339 u122 122),Z2332,Z3568⟩,⟨(R (R Z615 u92 92) u108 108),Z1569,(R u128 Z2469 128),Z3778⟩,⟨(R u78 Z814 78),(R u36 Z1831 36),(R u57 Z2924 57),Z3931⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u85 Z1157 85),(R u121 Z2096 121),Z3385⟩,⟨Z516,(R (R Z1392 u92 92) u123 123),Z2369,Z3616⟩,⟨(R u78 Z709 78),Z1596,(R u116 (R u115 Z2630 115) 116),Z3835⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R u57 (R u50 Z2955 50) 57),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3985,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u50 (R u20 Z898 20) 50),(R u101 Z1898 101),Z3105⟩,⟨⟨(R u78 Z287 78),Z4102,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1169 85),Z2112,Z3412⟩,⟨Z522,(R u85 Z1475 85),(R u78 Z2374 78),Z3644⟩,⟨(R u78 Z719 78),Z1603,(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z990 20),Z1957,(R Z3180 u64 64)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,Z1222,(R (R Z2169 u108 108) u122 122),Z3447⟩,⟨Z547,(R Z1525 u14 14),Z2406,Z3707⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R Z2803 u120 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R Z3263 u123 123)⟩,⟨Z469,(R Z1309 u28 28),(R u37 Z2281 37),Z3514⟩,⟨(R Z586 u28 28),Z1554,Z2437,Z3752⟩,⟨(R Z799 u14 14),(R (R Z1762 u100 100) u114 114),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3917⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u85 Z1109 85),Z2046,Z3327⟩,⟨(R u78 Z498 78),Z1361,Z2346,Z3575⟩,⟨(R (R Z643 u5 5) u14 14),Z1577,(R Z2483 u108 108),Z3823⟩,⟨(R u78 Z819 78),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2929 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u37 Z1906 37),(R u57 Z3117 57)⟩,⟨⟨(R Z326 u5 5),Z4119,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u20 Z1187 20),(R Z2138 u44 44),Z3424⟩,⟨Z531,(R u85 Z1487 85),Z2383,Z3653⟩,⟨(R u78 Z723 78),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u20 Z1010 20) u28 28),(R u37 Z1961 37),(R u128 Z3200 128)⟩,⟨⟨(R u1 Z411 1),Z4167,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),(R Z2192 u44 44),Z3467⟩,⟨Z554,Z1533,Z2413,Z3713⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u56 Z2816 56),Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u101 Z1999 101),(R u128 (R u124 Z3302 124) 128)⟩,⟨Z479,Z1313,(R u101 Z2311 101),Z3521⟩,⟨(R (R Z590 u28 28) u44 44),Z1559,(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨(R u78 Z806 78),(R Z1791 u51 51),(R u57 Z2917 57),Z3923⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4082,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1130 21),Z2064,Z3335⟩,⟨(R u78 Z502 78),(R Z1365 u28 28),Z2356,Z3598⟩,⟨(R u78 Z650 78),Z1584,(R u50 Z2560 50),Z3827⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1878 37),(R u121 Z2943 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,(R u37 Z1911 37),(R u121 Z3143 121)⟩,⟨⟨(R Z349 u69 69),Z4127,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 (R u20 Z1195 20) 56),Z2142,Z3432⟩,⟨Z538,Z1501,Z2389,Z3660⟩,⟨Z745,(R (R Z1632 u28 28) u64 64),(R u56 (R u50 Z2765 50) 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1971 37),(R Z3232 u64 64)⟩,⟨(R u65 Z446 65),(R u121 Z1265 121),Z2196,Z3500⟩,⟨Z558,(R u78 Z1540 78),Z2420,Z3719⟩,⟨Z785,(R u50 (R u36 Z1724 36) 50),(R u115 Z2850 115),Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u56 Z2019 56),Z3317⟩,⟨(R u78 Z486 78),(R (R Z1336 u92 92) u122 122),Z2325,Z3563⟩,⟨(R Z612 u92 92),Z1563,(R (R Z2460 u44 44) u64 64),Z3764⟩,⟨Z810,(R Z1813 u100 100),(R u57 Z2921 57),Z3927⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4086,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1141 21),(R u57 Z2076 57),Z3372⟩,⟨Z509,(R (R Z1389 u92 92) u123 123),(R u78 Z2365 78),Z3613⟩,⟨(R u78 Z701 78),Z1591,(R (R u50 Z2567 50) u52 52),Z3831⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2952 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R u101 Z1936 101),Z3166⟩,⟨⟨Z386,Z4135,Z386,Z386⟩,(R u56 (R u20 Z1200 20) 56),(R (R Z2164 u108 108) u122 122),Z3437⟩,⟨Z543,Z1513,Z2394,Z3666⟩,⟨Z751,(R u128 Z1648 128),(R u56 Z2769 56),Z3882⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),Z1983,(R Z3236 u64 64)⟩,⟨Z455,(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3508⟩,⟨Z565,(R u78 Z1545 78),Z2427,Z3737⟩,⟨Z795,(R u50 Z1729 50),(R u56 Z2863 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u56 (R u36 Z2028 36) 56),Z3322⟩,⟨(R u78 Z492 78),(R (R Z1340 u92 92) u122 122),Z2335,Z3569⟩,⟨(R (R Z616 u92 92) u108 108),Z1571,(R u128 Z2471 128),Z3780⟩,⟨(R u78 Z815 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2925 57),Z3934⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3388⟩,⟨Z518,(R Z1393 u123 123),(R u78 Z2370 78),Z3617⟩,⟨(R u78 Z711 78),Z1597,(R (R u115 Z2646 115) u123 123),Z3839⟩,⟨Z883,(R u101 Z1892 101),(R u57 Z2956 57),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3986,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u50 (R u20 Z899 20) 50),(R u101 Z1901 101),(R u57 Z3106 57)⟩,⟨⟨(R u78 Z288 78),Z4114,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1170 85),Z2117,Z3415⟩,⟨Z525,(R u85 Z1481 85),(R u78 Z2375 78),Z3645⟩,⟨(R u78 Z720 78),Z1606,(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z992 20),Z1958,(R Z3181 u64 64)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,(R (R Z1230 u84 84) u120 120),Z2170,Z3449⟩,⟨Z548,Z1527,Z2409,Z3708⟩,⟨Z766,(R u37 (R u1 Z1677 1) 37),Z2806,Z3895⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z473,(R Z1310 u28 28),Z2299,Z3515⟩,⟨(R Z587 u44 44),Z1556,Z2439,Z3756⟩,⟨(R Z801 u14 14),Z1765,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3919⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4077,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1111 85),Z2052,Z3328⟩,⟨Z499,(R Z1362 u28 28),(R Z2351 u14 14),Z3577⟩,⟨(R u78 Z645 78),Z1579,Z2488,Z3824⟩,⟨Z820,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2940 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z931 u84 84) u114 114),(R u37 Z1907 37),(R u57 Z3118 57)⟩,⟨⟨Z331,Z4122,Z331,Z331⟩,(R u56 (R u20 Z1189 20) 56),(R Z2139 u44 44),Z3427⟩,⟨Z532,(R u85 Z1490 85),Z2385,Z3654⟩,⟨Z724,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 Z1962 37),(R Z3209 u122 122)⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),(R Z2193 u44 44),Z3470⟩,⟨Z555,(R u78 Z1536 78),Z2414,Z3715⟩,⟨Z782,(R u101 (R u65 Z1703 65) 101),Z2826,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u128 (R u124 Z3303 124) 128)⟩,⟨(R Z480 u14 14),(R Z1314 u28 28),(R u101 Z2317 101),Z3522⟩,⟨(R (R Z591 u28 28) u44 44),Z1560,(R Z2457 u44 44),Z3761⟩,⟨(R u78 Z807 78),(R u115 Z1808 115),(R u57 Z2918 57),Z3924⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4083,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1131 21),(R u57 Z2067 57),Z3337⟩,⟨(R u78 Z503 78),(R Z1366 u28 28),(R u78 Z2359 78),Z3602⟩,⟨(R u78 Z651 78),Z1585,(R (R u50 Z2562 50) u52 52),Z3828⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u121 Z2944 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z941 20),(R u37 Z1913 37),(R u121 Z3144 121)⟩,⟨⟨Z377,Z4128,Z377,Z377⟩,(R u56 Z1197 56),(R Z2143 u44 44),Z3433⟩,⟨Z539,Z1504,Z2390,Z3661⟩,⟨Z747,(R u128 Z1636 128),(R u56 (R u50 Z2766 50) 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1972 37),(R Z3233 u64 64)⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),Z2214,Z3501⟩,⟨Z559,(R u78 Z1542 78),Z2421,Z3721⟩,⟨Z786,(R u50 (R u36 Z1726 36) 50),Z2852,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u36 Z2022 36),Z3318⟩,⟨Z488,(R (R Z1337 u92 92) u122 122),Z2329,Z3564⟩,⟨(R Z613 u108 108),Z1565,(R (R Z2461 u44 44) u64 64),Z3775⟩,⟨Z811,(R u36 Z1819 36),(R u57 Z2922 57),Z3929⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4091,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3375⟩,⟨Z512,(R (R Z1390 u92 92) u123 123),Z2366,Z3614⟩,⟨(R u78 Z705 78),Z1592,(R u116 (R u115 Z2623 115) 116),Z3832⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R u57 Z2953 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z980 115),(R u101 Z1937 101),Z3167⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,(R u56 (R u20 Z1201 20) 56),(R (R Z2166 u108 108) u122 122),Z3439⟩,⟨Z544,Z1515,Z2398,Z3668⟩,⟨Z754,(R Z1653 u92 92),(R u50 Z2770 50),Z3883⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u128 Z3240 128)⟩,⟨Z459,Z1282,(R (R Z2221 u108 108) u123 123),Z3509⟩,⟨Z566,(R u78 Z1546 78),Z2428,Z3742⟩,⟨Z796,(R u50 Z1732 50),(R u56 Z2869 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u36 Z2029 36),Z3323⟩,⟨Z495,Z1341,Z2340,Z3570⟩,⟨(R (R Z617 u92 92) u108 108),Z1572,(R u128 Z2475 128),Z3782⟩,⟨(R u78 Z816 78),(R (R u36 Z1840 36) u44 44),(R u57 Z2926 57),Z3935⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4099,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3395⟩,⟨Z519,Z1447,(R u78 Z2371 78),Z3618⟩,⟨(R u78 Z713 78),Z1598,Z2700,Z3840⟩,⟨(R u20 Z894 20),(R u101 Z1894 101),(R u57 Z3011 57),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
