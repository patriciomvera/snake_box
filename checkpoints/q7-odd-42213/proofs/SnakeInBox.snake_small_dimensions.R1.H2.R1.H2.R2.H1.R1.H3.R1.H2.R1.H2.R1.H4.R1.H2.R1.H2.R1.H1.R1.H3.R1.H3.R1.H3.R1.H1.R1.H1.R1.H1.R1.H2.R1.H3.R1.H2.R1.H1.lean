import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2550303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1925184) (lf 11745435815) (lf 11745435815)) (lf 1794243) (lf 13060772240729089523746)) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446957) (lf 16644923512) (lf 62126769446957) (lf 62126769446957)) (lf 132506252353741) (lf 909419)) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (lf 68723839311925) (lf 136903762043033) (lf 141303419314385)) (node (node (lf 34636696870935) (lf 10603724830) (lf 34636696870935) (lf 34636696870935)) (lf 117111747289221) (lf 53332690034775) (lf 1711436586065559612))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 1597547) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15906480325) (lf 130307497435301)) (node (node (lf 87420906365063) (lf 3375457) (lf 87420906365063) (lf 87420906365063)) (lf 1482931) (lf 14430150867) (lf 110016824868412175078228012)) (node (node (lf 10256777027746147745798) (lf 9664225296) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1564735) (lf 104576584825608357357961242) (lf 2007267)) (node (node (lf 35736342749209) (lf 1597475) (lf 35736342749209) (lf 35736342749209)) (lf 113812943986823) (lf 123710025195735) (lf 1720444884832075838))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 138551887888456) (lf 7315365933) (lf 7315365933)) (lf 14027448519) (lf 130857454583974)) (node (node (lf 7674638256168252850316) (lf 3260777) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574692) (lf 121510599237829) (lf 13503521126143666798638)) (node (node (lf 972865490711117960) (lf 13087473688) (lf 972865490711117960) (lf 972865490711117960)) (lf 4362592317) (lf 53332555767837) (lf 16980549813)) (node (node (lf 123705863954585) (lf 14228455508) (lf 123705863954585) (lf 123705863954585)) (lf 12101532530700077023240) (lf 9371954918371161129118) (lf 141304358969569))) (node (node (node (lf 84122371432583) (lf 3408201) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449600047) (lf 139652339056726) (lf 7449600047) (lf 7449600047)) (lf 62127843418185) (lf 16175145129)) (node (node (lf 46732801122323) (lf 3424627) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 119311441748167) (lf 62129856716849)) (node (node (lf 1286173) (lf 10469507100) (lf 1286173) (lf 1286173)) (lf 1859779) (lf 139103322218709) (lf 8389615707)) (node (node (lf 10773348923200854310916) (lf 123157382692916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8560262142083443769540) (lf 123710025179345) (lf 3260675)))) (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 1384615) (lf 17046683712) (lf 1384615) (lf 1384615)) (lf 6241787981) (lf 55531981545509)) (node (node (lf 86321394720901) (lf 3359063) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524493969) (lf 17047576702) (lf 97318524493969) (lf 97318524493969)) (lf 132505178546321) (lf 1958123)) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (lf 68723570810909) (lf 136903762026697) (lf 8892402629997261095088)) (node (node (lf 105014166282395) (lf 116558836432926) (lf 105014166282395) (lf 105014166282395)) (lf 7822338331541218279556) (lf 53332690001951) (lf 141304224768221))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 483375) (lf 16644595832) (lf 483375) (lf 483375)) (lf 15906480269) (lf 9003056068993060733092)) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (lf 1466515) (lf 14430134419) (lf 139104396091597)) (node (node (lf 1677910025) (lf 125353990062096) (lf 1677910025) (lf 1677910025)) (lf 69823350956079) (lf 14832853147) (lf 2056403)) (node (node (lf 53330676293663) (lf 15033172003) (lf 53330676293663) (lf 53330676293663)) (lf 14430101703) (lf 140202833862871) (lf 141304358887615))) (node (node (node (lf 4764917767) (lf 3473729) (lf 4764917767) (lf 4764917767)) (node (lf 11879686285) (lf 125358553464916) (lf 11879686285) (lf 11879686285)) (lf 14966972615) (lf 62129454227529)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 1098981675319459988) (lf 9003002018649834406084) (lf 16175194287)) (node (node (lf 50029859676187) (lf 123155503644696) (lf 50029859676187) (lf 50029859676187)) (lf 4362575905) (lf 51132995575837) (lf 2039929)) (node (node (lf 123705863938193) (lf 1376363) (lf 123705863938193) (lf 123705863938193)) (lf 128106595147973) (lf 53332690051153) (lf 141304224686305))) (node (node (node (lf 110511187370119) (lf 3539273) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 62127843385361) (lf 136905372803301)) (node (node (lf 29139004465157) (lf 3408249) (lf 29139004465157) (lf 29139004465157)) (lf 12819325107) (lf 118761685926086) (lf 13577312605488510795824)) (node (node (lf 88521223397525) (lf 116558702215196) (lf 88521223397525) (lf 88521223397525)) (lf 55531042054213) (lf 139103322218653) (lf 114248139091603012690067514)) (node (node (lf 99517145063557) (lf 131953475846196) (lf 99517145063557) (lf 99517145063557)) (lf 8560262142083443769480) (lf 141302345474257) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 14228676692) (lf 97318121824421) (lf 97318121824421)) (lf 7315628109) (lf 13134568226422340206628)) (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (lf 139100906021021) (lf 123709622395033) (lf 1007715)) (node (node (lf 855771900802187406) (lf 131951999451166) (lf 855771900802187406) (lf 855771900802187406)) (lf 1630279) (lf 69825364451415) (lf 9445872513900345131196))) (node (node (node (lf 11074084997) (lf 3326257) (lf 11074084997) (lf 11074084997)) (node (lf 1532079) (lf 17047249022) (lf 1532079) (lf 1532079)) (lf 7449747535) (lf 16040927399)) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (lf 33538661834773) (lf 51132995625029) (lf 130307497500845)) (node (node (lf 119307817394325) (lf 139647641436176) (lf 119307817394325) (lf 119307817394325)) (lf 12819325087) (lf 9224371956933029675162) (lf 1728691)) (node (node (lf 53330676293661) (lf 16643981347) (lf 53330676293661) (lf 53330676293661)) (lf 7896134315035445444742) (lf 140202833862815) (lf 1153061709118554302))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 14966972559) (lf 1621357445551784008)) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (lf 1458342) (lf 9003002017000365523092) (lf 17114718415)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 1597507) (lf 105181121517887267174711324) (lf 141303956185305)) (node (node (lf 1008894837821505680) (lf 16912810108) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 119310502125705) (lf 1585320401457348688) (lf 1157564759124345056))) (node (node (node (lf 110510650499205) (lf 3260747) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226767) (lf 15772450916) (lf 12819226767) (lf 12819226767)) (lf 123709085573321) (lf 136904835899561)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1548349) (lf 119311441764553) (lf 132507192107217)) (node (node (lf 8117288054694580748428) (lf 10469859356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55531042021381) (lf 139103053652125) (lf 17114816731)) (node (node (lf 125906229502117) (lf 548928) (lf 125906229502117) (lf 125906229502117)) (lf 12175328519692063703106) (lf 141302345375905) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (lf 14832771277) (lf 130307497681061)) (node (node (lf 25840603766799) (lf 3277149) (lf 25840603766799) (lf 25840603766799)) (lf 1080961229026328720) (lf 6107603027) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (lf 139100905906333) (lf 8265118743802991411352) (lf 811059)) (node (node (lf 999903581552459918) (lf 1376291) (lf 999903581552459918) (lf 999903581552459918)) (lf 12027628456416746422278) (lf 69825364418591) (lf 9445872510601273245884))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 125357748158536) (lf 3288702989) (lf 3288702989)) (lf 5302181903) (lf 16040648871)) (node (node (lf 97316510998665) (lf 3457381) (lf 97316510998665) (lf 97316510998665)) (lf 33538661720085) (lf 1531270608053633044) (lf 9298226494919463764140)) (node (node (lf 972865490711117960) (lf 11275534360) (lf 972865490711117960) (lf 972865490711117960)) (lf 17114325167) (lf 68725718605909) (lf 16712114389)) (node (node (lf 88521357631641) (lf 1376320) (lf 88521357631641) (lf 88521357631641)) (lf 44535120453641) (lf 122609976598687) (lf 141304359002361))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 15772336214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53331750412361) (lf 15638241481)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 8120705077) (lf 1540282755446358086) (lf 9372026984762365821102)) (node (node (lf 837756402579759250) (lf 86871887822876) (lf 837756402579759250) (lf 837756402579759250)) (lf 811075) (lf 139103053766869) (lf 136905574121688)) (node (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (lf 128106595131529) (lf 1585320401457250336) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416622097) (lf 139653278580836) (lf 35737416622097) (lf 35737416622097)) (lf 123709085573265) (lf 132506789159081)) (node (node (lf 99516339626131) (lf 3309947) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860085) (lf 136904298930391) (lf 132507057856721)) (node (node (lf 8117414157133615890572) (lf 139648446742556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377215173) (lf 9298167940976811278492) (lf 2072701)) (node (node (lf 1026919682631073957) (lf 14362001472) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1925325) (lf 9445746397716005126304) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3326231) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 16107044928) (lf 96218610196615) (lf 96218610196615)) (lf 1053962173398220994) (lf 1876195)) (node (node (lf 7379454317793297612932) (lf 3473749) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695672337) (lf 16912449643) (lf 62125695672337) (lf 62125695672337)) (lf 123709085556881) (lf 876643)) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311917) (lf 123709622493385) (lf 141303419117745)) (node (node (lf 86441664369572614550798358) (lf 10603749406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907840311429) (lf 69825498701915) (lf 14020088513050138345532))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 16107044931) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13758931085) (lf 9003074085041039229124)) (node (node (lf 96217938927759) (lf 3408225) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 14698586323) (lf 139104396091621)) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (lf 35738356244511) (lf 14967087323) (lf 2007251)) (node (node (lf 53328528793625) (lf 13422362659) (lf 53328528793625) (lf 53328528793625)) (lf 14430052551) (lf 140202833862875) (lf 1720444884831944766))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 139651399532616) (lf 7315234829) (lf 7315234829)) (lf 14966989007) (lf 130857051930790)) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574676) (lf 121510599237781) (lf 13503584176538449985582)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (lf 35738356260897) (lf 53332555702301) (lf 16443547861)) (node (node (lf 123705863954577) (lf 14362673238) (lf 123705863954577) (lf 123705863954577)) (lf 12101532530700077006856) (lf 9371954918370892693662) (lf 141304358904033))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449468943) (lf 15033262176) (lf 7449468943) (lf 7449468943)) (lf 62128917192781) (lf 16712016073)) (node (node (lf 46731190542357) (lf 3506547) (lf 46731190542357) (lf 46731190542357)) (lf 12685107379) (lf 122610110881991) (lf 62129722499121)) (node (node (lf 51129237069845) (lf 10469531676) (lf 51129237069845) (lf 51129237069845)) (lf 1613893) (lf 123709890928797) (lf 8389615675)) (node (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (lf 7969930299079227113608) (lf 141302345490593) (lf 3293443)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 13422362691) (lf 11342766215) (lf 11342766215)) (lf 7315529805) (lf 59930430971973)) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849705) (lf 136355548954736) (lf 132503030849705) (lf 132503030849705)) (lf 132506252353681) (lf 1925347)) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (lf 95507501207548606221221916) (lf 119311307448473) (lf 9445818464107209818288)) (node (node (lf 105014166282383) (lf 117658348077086) (lf 105014166282383) (lf 105014166282383)) (lf 8412634141899923931268) (lf 69825498701903) (lf 139105067180221))) (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318609442) (lf 16912449603) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1695823) (lf 9003074083391570215076)) (node (node (lf 927837190414786694) (lf 3514795) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550824083) (lf 14698569875) (lf 139104396091565)) (node (node (lf 2214797333) (lf 131951059927056) (lf 2214797333) (lf 2214797333)) (lf 69823350956063) (lf 16846151899) (lf 2056371)) (node (node (lf 53328528777241) (lf 15301640227) (lf 53328528777241) (lf 53328528777241)) (lf 118211393151111) (lf 123710025162911) (lf 141304358756543))) (node (node (node (lf 79187223900077411688054791) (lf 3506497) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15906250925) (lf 14227955796) (lf 15906250925) (lf 15906250925)) (lf 16040714439) (lf 66527500738633)) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (lf 12819259559) (lf 8117540287063797563540) (lf 140203907735759)) (node (node (lf 10404369013426366930962) (lf 125354526933016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221944865) (lf 68725718556701) (lf 25233924200)) (node (node (lf 123705863905425) (lf 1925288) (lf 123705863905425) (lf 123705863905425)) (lf 110514274869385) (lf 53332690051105) (lf 141303956250849))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 62128917192721) (lf 132506789388489)) (node (node (lf 46731190509573) (lf 3424633) (lf 46731190509573) (lf 46731190509573)) (lf 12819325083) (lf 122060287959238) (lf 13577312605488242360368)) (node (node (lf 121508719730843) (lf 117658213859356) (lf 121508719730843) (lf 121508719730843)) (lf 46734143692805) (lf 139103053717709) (lf 17114833147)) (node (node (lf 125906229469349) (lf 136351522422836) (lf 125906229469349) (lf 125906229469349)) (lf 8560262142083443753096) (lf 123709890896033) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 14362001475) (lf 92919941079177) (lf 92919941079177)) (lf 7315496973) (lf 13134550210374361710628)) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833297) (lf 139654620758136) (lf 132503030833297) (lf 132503030833297)) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996946589) (lf 136904298930329) (lf 1007699)) (node (node (lf 999887088878043278) (lf 136350046027806) (lf 999887088878043278) (lf 999887088878043278)) (lf 47834058006599) (lf 52232909938719) (lf 9445872513900345000124))) (node (node (node (lf 13221568645) (lf 3309875) (lf 13221568645) (lf 13221568645)) (node (lf 128655344124076) (lf 116561655005256) (lf 128655344124076) (lf 128655344124076)) (lf 5436465167) (lf 15637995687)) (node (node (lf 114908697059469) (lf 3375461) (lf 114908697059469) (lf 114908697059469)) (lf 4094074917) (lf 51132995510293) (lf 139104127393965)) (node (node (lf 119307280490633) (lf 85772107743256) (lf 119307280490633) (lf 119307280490633)) (lf 17114325179) (lf 1810525) (lf 1126034062429536434)) (node (node (lf 53328528744465) (lf 16912449571) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 140202699612375) (lf 1153061709118423230))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 139652204838996) (lf 12684992653) (lf 12684992653)) (lf 16040714383) (lf 1621361844068098120)) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (lf 1556646) (lf 9003002018649834291348) (lf 17114718383)) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (lf 565315) (lf 123709890978005) (lf 1153058410180968664)) (node (node (lf 303139) (lf 17047027838) (lf 303139) (lf 303139)) (lf 128106595147913) (lf 12986944728738600452128) (lf 1157564758855909600))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583343) (lf 131956697071716) (lf 16040583343) (lf 16040583343)) (lf 132505178595529) (lf 128108474212521)) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (lf 35738222026805) (lf 136903762043093) (lf 132507192074449)) (node (node (lf 8117414157133615939732) (lf 131951865233436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926681079912863791333380) (lf 9298167940976811344076) (lf 17114816699)) (node (node (lf 125905692565637) (lf 1597504) (lf 125905692565637) (lf 125905692565637)) (lf 1695949) (lf 9445746397716005191888) (lf 3383707)))) (node (node (node (node (lf 106662426886276) (lf 3440927) (lf 106662426886276) (lf 106662426886276)) (node (lf 128104984289417) (lf 15301640259) (lf 128104984289417) (lf 128104984289417)) (lf 15906513101) (lf 125909316706469)) (node (node (lf 43432789811215) (lf 3342685) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 5704933395) (lf 68726792429645)) (node (node (lf 47830836371475) (lf 11275468816) (lf 47830836371475) (lf 47830836371475)) (lf 851282596235411612) (lf 9150562459341049888920) (lf 679987)) (node (node (lf 1318945) (lf 12080021539) (lf 1318945) (lf 1318945)) (lf 12027664488512300269574) (lf 69825364353055) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (node (lf 7315267629) (lf 13422649416) (lf 7315267629) (lf 7315267629)) (lf 7449862223) (lf 130857454813382)) (node (node (lf 6493974569610265067656) (lf 3506533) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363464594523139899412) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 118757994471572) (lf 98966247473176) (lf 118757994471572) (lf 118757994471572)) (lf 17114325151) (lf 51133398294557) (lf 16712114357)) (node (node (lf 88521357631633) (lf 1376323) (lf 88521357631633) (lf 88521357631633)) (lf 12101532530700077023300) (lf 140202699579551) (lf 141304359002353))) (node (node (node (lf 40133315338247) (lf 3227975) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 62127843434569) (lf 15638241449)) (node (node (lf 46730922074131) (lf 3539313) (lf 46730922074131) (lf 46730922074131)) (lf 8120606745) (lf 1540282755446358038) (lf 1974385)) (node (node (lf 981886983952629915) (lf 10469269532) (lf 981886983952629915) (lf 981886983952629915)) (lf 1614019) (lf 121510733455517) (lf 140754200363224)) (node (node (lf 55528894341157) (lf 109963242962996) (lf 55528894341157) (lf 55528894341157)) (lf 128107668971721) (lf 1585320401323032608) (lf 3195139))) (node (node (node (lf 110511187435657) (lf 3178833) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446959) (lf 16107044971) (lf 62126769446959) (lf 62126769446959)) (lf 132505178595473) (lf 136904835670185)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860061) (lf 123709622509721) (lf 141303419347153)) (node (node (lf 1302559) (lf 10603487262) (lf 1302559) (lf 1302559)) (lf 117111478853765) (lf 9298154428528259072156) (lf 68727732019261)) (node (node (lf 1026915284316102788) (lf 15033172032) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1695939) (lf 9445746397715736690848) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 16643981376) (lf 11745435815) (lf 11745435815)) (lf 1679437) (lf 1876069)) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 16913358972) (lf 62126769446929) (lf 62126769446929)) (lf 132506252353737) (lf 1007723)) (node (node (lf 99516071190661) (lf 3506557) (lf 99516071190661) (lf 99516071190661)) (lf 68723839311901) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 86441664369572614550798350) (lf 13087522846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 125908377182341) (lf 53332690001999) (lf 1711436585126035516))) (node (node (node (lf 4630618117) (lf 3162411) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 16107724912) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15906611405) (lf 9003074085041039229092)) (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 14295916691) (lf 132507057823949)) (node (node (lf 18143619768341) (lf 116557896908816) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956091) (lf 14832853203) (lf 2007219)) (node (node (lf 35736342749201) (lf 14227767331) (lf 35736342749201) (lf 35736342749201)) (lf 118210990497927) (lf 123710025195679) (lf 1720444884026638398))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 11879686309) (lf 117661971955796) (lf 11879686309) (lf 11879686309)) (lf 16040730831) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 3309933) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098977826827436180) (lf 119311307415701) (lf 17114734831)) (node (node (lf 17044376608787) (lf 116558433779736) (lf 17044376608787) (lf 17044376608787)) (lf 4362592289) (lf 68725987057693) (lf 16443547829)) (node (node (lf 88521223381137) (lf 15033761888) (lf 88521223381137) (lf 88521223381137)) (lf 114912455614661) (lf 9371950412022486253726) (lf 141304224751857))) (node (node (node (lf 110510650499207) (lf 3457353) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702695) (lf 15772418144) (lf 11879702695) (lf 11879702695)) (lf 62128917192777) (lf 16712016041)) (node (node (lf 46730922074117) (lf 3252619) (lf 46730922074117) (lf 46730922074117)) (lf 12685107355) (lf 999917878962176198) (lf 13577312605488510992464)) (node (node (lf 85837127663781805736280084) (lf 13087506460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734412161093) (lf 139103322218701) (lf 8523833435)) (node (node (lf 95119098552453) (lf 12080472116) (lf 95119098552453) (lf 95119098552453)) (lf 8560226109437932765320) (lf 123709890961617) (lf 3326211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433767) (lf 13423370312) (lf 1433767) (lf 1433767)) (lf 6241755205) (lf 59930162274341)) (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030849681) (lf 138554572243056) (lf 132503030849681) (lf 132503030849681)) (lf 8855446076609906966728) (lf 2056427)) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (lf 103916399665309) (lf 136903762026649) (lf 9445818464106941382832)) (node (node (lf 122608365609119) (lf 123155906297886) (lf 122608365609119) (lf 122608365609119)) (lf 8412670170696942895236) (lf 53332689936415) (lf 141304224522429))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (node (lf 1433773) (lf 16913031292) (lf 1433773) (lf 1433773)) (lf 5436465223) (lf 9003074085041038983332)) (node (node (lf 927837191354318991) (lf 3539297) (lf 927837191354318991) (lf 927837191354318991)) (lf 1482805) (lf 8043744303020015894674) (lf 139104127590605)) (node (node (lf 10330320810210796666888) (lf 136349106503696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216705567) (lf 14967070875) (lf 1859795)) (node (node (lf 35736342732817) (lf 876579) (lf 35736342732817) (lf 35736342732817)) (lf 13893165191) (lf 140202833862863) (lf 140203773386943))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 131955623329876) (lf 12684992677) (lf 12684992677)) (lf 13893165199) (lf 66528037642313)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (lf 12752142502) (lf 9003002018649834406036) (lf 140203907735727)) (node (node (lf 87421711769747) (lf 10201423896) (lf 87421711769747) (lf 87421711769747)) (lf 4362477601) (lf 105180088500219139439820828) (lf 141303956283625)) (node (node (lf 725166411895472272) (lf 16107503728) (lf 725166411895472272) (lf 725166411895472272)) (lf 119311039013063) (lf 53332689952801) (lf 1157564759124410608))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419407) (lf 139653010145376) (lf 11745419407) (lf 11745419407)) (lf 101553901283135817486237712) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 16845889723) (lf 122060220809414) (lf 13577312604388730732592)) (node (node (lf 121508719763613) (lf 123155772080156) (lf 121508719763613) (lf 121508719763613)) (lf 55530236715013) (lf 121510330736797) (lf 16980599003)) (node (node (lf 125905424130181) (lf 138550545711156) (lf 125905424130181) (lf 125905424130181)) (lf 647245) (lf 141302345474209) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 14362894422) (lf 97318121824393) (lf 97318121824393)) (lf 100344827939109294114897932) (lf 13134568224772871192612)) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030800529) (lf 139654889193596) (lf 132503030800529) (lf 132503030800529)) (lf 1728595) (lf 62129722662957)) (node (node (lf 7822230220957683957892) (lf 83572547584016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905971885) (lf 136903761928345) (lf 1007667)) (node (node (lf 999903581619609754) (lf 138549069316126) (lf 999903581619609754) (lf 999903581619609754)) (lf 47833655336967) (lf 69825364418639) (lf 9445872513899808129212))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (lf 6375989319) (lf 16040878279)) (node (node (lf 114908697059465) (lf 3391845) (lf 114908697059465) (lf 114908697059465)) (lf 4094074901) (lf 1531274456545771588) (lf 8855504637150434525356)) (node (node (lf 119307817394313) (lf 86871619387416) (lf 119307817394313) (lf 119307817394313)) (lf 140200551866527) (lf 53332555817045) (lf 16980582645)) (node (node (lf 53330676293657) (lf 17046683683) (lf 53330676293657) (lf 53330676293657)) (lf 44535120453701) (lf 122610245099679) (lf 1153061708313116862))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 15906349229) (lf 125358687682646) (lf 15906349229) (lf 15906349229)) (lf 8781650092566125265038) (lf 16175145189)) (node (node (lf 14161240211) (lf 3441009) (lf 14161240211) (lf 14161240211)) (lf 12752142502) (lf 1761367) (lf 16040714415)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 139103322218715) (lf 140754200461544)) (node (node (lf 417827) (lf 12080119860) (lf 417827) (lf 417827)) (lf 128107668906181) (lf 1585320401457348640) (lf 1157563659344281824))) (node (node (node (lf 110511187370117) (lf 3342667) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452239) (lf 136354743648356) (lf 16040452239) (lf 16040452239)) (lf 114912858284177) (lf 136905372803273)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 35738222026781) (lf 119311441764505) (lf 141303419363537)) (node (node (lf 8117414157133615939724) (lf 136349911810076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747322053) (lf 8265136760400524181660) (lf 16846119099)) (node (node (lf 125906229436549) (lf 13422362688) (lf 125906229436549) (lf 125906229436549)) (lf 1679555) (lf 8302034753247350751392) (lf 3522823)))) (node (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 15302418532) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027432077) (lf 130307766132901)) (node (node (lf 43432789794823) (lf 3211615) (lf 43432789794823) (lf 43432789794823)) (lf 3557187603) (lf 6107619411) (lf 68726792429613)) (node (node (lf 47830836371463) (lf 98965710602256) (lf 47830836371463) (lf 47830836371463)) (lf 1135011022429913260) (lf 9150593986187708924056) (lf 1666398938913718322)) (node (node (lf 35736342749213) (lf 524323) (lf 35736342749213) (lf 35736342749213)) (lf 118211393167559) (lf 105785658228184424664121374) (lf 69827243663455))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 131954818023496) (lf 4094009381) (lf 4094009381)) (lf 7449731087) (lf 130857454813350)) (node (node (lf 7674566190327676371080) (lf 3178857) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103915996995749) (lf 1531274456545656852) (lf 69826572574799)) (node (node (lf 118757524668552) (lf 10201071640) (lf 118757524668552) (lf 118757524668552)) (lf 140200551768223) (lf 53332555767885) (lf 16980549861)) (node (node (lf 123705863954589) (lf 1597608) (lf 123705863954589) (lf 123705863954589)) (lf 12101424440460528091144) (lf 9371954918371161194702) (lf 141304359002337))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719375) (lf 136353804124246) (lf 3288719375) (lf 3288719375)) (lf 62128917192783) (lf 16712081641)) (node (node (lf 29139004465171) (lf 3359091) (lf 29139004465171) (lf 29139004465171)) (lf 8120705049) (lf 1540278906820018198) (lf 62129856946257)) (node (node (lf 981886983818403986) (lf 11275567132) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630403) (lf 139103053766813) (lf 2056315)) (node (node (lf 55528894275589) (lf 116560312827956) (lf 55528894275589) (lf 55528894275589)) (lf 119311039013001) (lf 123710025212121) (lf 3227907))) (node (node (node (lf 110512261177481) (lf 3375445) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688721) (lf 16108052592) (lf 62125695688721) (lf 62125695688721)) (lf 123709085556937) (lf 9150666052578913616040)) (node (node (lf 117110136283283) (lf 3391869) (lf 117110136283283) (lf 117110136283283)) (lf 35738221977645) (lf 136903762043081) (lf 141303419347121)) (node (node (lf 34636831121431) (lf 11275583518) (lf 34636831121431) (lf 34636831121431)) (lf 125907571875973) (lf 9298167940976408625308) (lf 1711436586065690716)) (node (node (lf 1026919682631049348) (lf 15301640256) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1794255) (lf 9445746396616225063072) (lf 3293461))))) (node (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 16912449600) (lf 11342766215) (lf 11342766215)) (lf 5436448837) (lf 59930162520133)) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914795126800) (lf 17046683755) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123709085524113) (lf 1941739)) (node (node (lf 117108257235077) (lf 3539325) (lf 117108257235077) (lf 117108257235077)) (lf 68723570810925) (lf 123709622493337) (lf 9445818464107210014896)) (node (node (lf 86441664369572614550765582) (lf 109961766567966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8412670172896167502018) (lf 69825498701911) (lf 141304224768237))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915941000) (lf 16643981379) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14832738445) (lf 8707908163813707907236)) (node (node (lf 96217938911367) (lf 3473761) (lf 96217938911367) (lf 96217938911367)) (lf 1532083) (lf 14698602707) (lf 132507057823917)) (node (node (lf 1677910037) (lf 117657408552976) (lf 1677910037) (lf 1677910037)) (lf 35738356146207) (lf 16846135515) (lf 2056419)) (node (node (lf 53328528793617) (lf 14362001443) (lf 53328528793617) (lf 53328528793617)) (lf 13490512007) (lf 123710025162959) (lf 141304358985919))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 12685025453) (lf 123159530176596) (lf 12685025453) (lf 12685025453)) (lf 14027448463) (lf 66528037642341)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (lf 9002857884217955877012) (lf 121510330671253) (lf 16175194319)) (node (node (lf 32437673631771) (lf 117657945423896) (lf 32437673631771) (lf 32437673631771)) (lf 4362575921) (lf 68725718556749) (lf 16443416757)) (node (node (lf 123705863938201) (lf 15302197348) (lf 123705863938201) (lf 123705863938201)) (lf 119310502125765) (lf 1843297) (lf 141304224751841))) (node (node (node (lf 92919001325703) (lf 3490121) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 53331750363153) (lf 15638012073)) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (lf 16845873339) (lf 122060287959250) (lf 13577312605488510992432)) (node (node (lf 85837127663781805736230924) (lf 109961632350236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55530505183301) (lf 123709890863261) (lf 8523833403)) (node (node (lf 125905692598437) (lf 15772057652) (lf 125905692598437) (lf 125905692598437)) (lf 8560262138234951729288) (lf 141302345474265) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 1106053) (lf 1106053)) (node (lf 1368199) (lf 14227767363) (lf 1368199) (lf 1368199)) (lf 7315497029) (lf 13134568226422340206660)) (node (node (lf 95118293049477) (lf 3473751) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390276241) (lf 139654083887216) (lf 97318390276241) (lf 97318390276241)) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021045) (lf 136904298930377) (lf 9445818463007429755056)) (node (node (lf 122608365592719) (lf 125354929586206) (lf 122608365592719) (lf 122608365592719)) (lf 8412670172895966150788) (lf 69825498701855) (lf 9445872513900345131228))) (node (node (node (lf 10000343173) (lf 3326251) (lf 10000343173) (lf 10000343173)) (node (lf 1532077) (lf 17046683715) (lf 1532077) (lf 1532077)) (lf 6376005711) (lf 16040927431)) (node (node (lf 927837191354310790) (lf 3309923) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187621) (lf 1744981) (lf 139104127590573)) (node (node (lf 88520954912905) (lf 138548129792016) (lf 88520954912905) (lf 88520954912905)) (lf 69823216607263) (lf 14698569883) (lf 1859763)) (node (node (lf 53328528777233) (lf 16107044899) (lf 53328528777233) (lf 53328528777233)) (lf 14430036103) (lf 123710025097375) (lf 1153061709118554334))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 136353669906516) (lf 11611185293) (lf 11611185293)) (lf 16040845519) (lf 1621361844068098148)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 1556658) (lf 9002984002601856041108) (lf 132507191861423)) (node (node (lf 102815008792731) (lf 15771828248) (lf 102815008792731) (lf 102815008792731)) (lf 11806208975238779502624) (lf 105181121531399715726917660) (lf 141303956283609)) (node (node (lf 1008894837821505688) (lf 16644374648) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 128107668906183) (lf 53332555735073) (lf 1157564759124410592))) (node (node (node (lf 92918464454789) (lf 3244363) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040452263) (lf 15301697636) (lf 16040452263) (lf 16040452263)) (lf 101553901350691461298487312) (lf 136904835899593)) (node (node (lf 46732801122309) (lf 3473785) (lf 46732801122309) (lf 46732801122309)) (lf 9224227824150620029082) (lf 123709622509781) (lf 132507192107241)) (node (node (lf 6936696433977169445004) (lf 125354795368476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55531042086981) (lf 139103053717661) (lf 16980598971)) (node (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (lf 745551) (lf 141302345441441) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 15033172035) (lf 128104984289447) (lf 128104984289447)) (lf 14027432133) (lf 13134568226422339960868)) (node (node (lf 17043571204103) (lf 3178845) (lf 17043571204103) (lf 17043571204103)) (lf 797232803100295312) (lf 5839167571) (lf 68727060930637)) (node (node (lf 7822230220957885309060) (lf 85771570872336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100905971869) (lf 9150593986187843240136) (lf 811091)) (node (node (lf 999903581619609742) (lf 139648580960286) (lf 999903581619609742) (lf 999903581619609742)) (lf 47834057990151) (lf 52232641437727) (lf 9335178535360133824700))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 4094042157) (lf 123158724870216) (lf 4094042157) (lf 4094042157)) (lf 7449731143) (lf 15235342503)) (node (node (lf 114909770817679) (lf 3424613) (lf 114909770817679) (lf 114909770817679)) (lf 3557072917) (lf 1531274456545771540) (lf 9298240007368015970476)) (node (node (lf 87971199090824) (lf 10200834072) (lf 87971199090824) (lf 87971199090824)) (lf 12819226783) (lf 68725987057755) (lf 16712114405)) (node (node (lf 53330676293649) (lf 12080971828) (lf 53330676293649) (lf 53330676293649)) (lf 57729796874311) (lf 140202699579599) (lf 1148555359906676926))) (node (node (node (lf 891803995215036551) (lf 3162439) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 15906218125) (lf 14362173526) (lf 15906218125) (lf 15906218125)) (lf 1712209) (lf 16712016101)) (node (node (lf 945853788618653843) (lf 3457393) (lf 945853788618653843) (lf 945853788618653843)) (lf 4362510361) (lf 52232641372183) (lf 140203773255855)) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (lf 680003) (lf 123709890977949) (lf 140754200461528)) (node (node (lf 811043) (lf 12080144436) (lf 811043) (lf 811043)) (lf 119310502109321) (lf 12986944728738600452128) (lf 3162371))) (node (node (node (lf 110512261111941) (lf 3391821) (lf 110512261111941) (lf 110512261111941)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (lf 132506252353743) (lf 136905372803241)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311931) (lf 123709622509769) (lf 141303419363505)) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840344261) (lf 9298167940976811344028) (lf 9372081034554964132026)) (node (node (lf 810742502202318980) (lf 14227767360) (lf 810742502202318980) (lf 810742502202318980)) (lf 1794253) (lf 9445746397716005191840) (lf 3211529)))) (node (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957412) (lf 1925187) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14832738501) (lf 128108474179749)) (node (node (lf 9961593105863934074886) (lf 3318163) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11289668610479358230546) (lf 5839151123) (lf 110016824881924623630434348)) (node (node (lf 10256524826167014998022) (lf 9664200720) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1135011022429847708) (lf 6376104027) (lf 2056437)) (node (node (lf 53328528793629) (lf 548899) (lf 53328528793629) (lf 53328528793629)) (lf 13893181639) (lf 105785658223678075989245982) (lf 1720444884832075870))) (node (node (node (lf 7231862348606289805445) (lf 3178813) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234853) (lf 136352864600136) (lf 7315234853) (lf 7315234853)) (lf 100949364644900102929432590) (lf 127558517047462)) (node (node (lf 7674638247921714299016) (lf 3211625) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846776247694688404) (lf 117112149942421) (lf 69826572574767)) (node (node (lf 118757994471560) (lf 10201096216) (lf 118757994471560) (lf 118757994471560)) (lf 1144019321196232862) (lf 68725987057749) (lf 16980549845)) (node (node (lf 88521357598865) (lf 13423149128) (lf 88521357598865) (lf 88521357598865)) (lf 12101532526851584983048) (lf 8265145767599913156766) (lf 141304358969585))) (node (node (node (lf 9739988966106397196292) (lf 3375433) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 53331750395977) (lf 16175145161)) (node (node (lf 46731190509587) (lf 3391859) (lf 46731190509587) (lf 46731190509587)) (lf 4228358203) (lf 1540282755446259734) (lf 62129856913457)) (node (node (lf 981886983952621714) (lf 98966515908636) (lf 981886983952621714) (lf 981886983952621714)) (lf 1728707) (lf 123709890928845) (lf 8523849851)) (node (node (lf 10773132750418740527108) (lf 117659824472116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 128107132035209) (lf 123710025212065) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416605713) (lf 16643981419) (lf 35737416605713) (lf 35737416605713)) (lf 132505178579145) (lf 893035)) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (lf 35738221977629) (lf 119311441666201) (lf 132507057660081)) (node (node (lf 52229017165847) (lf 98966650126366) (lf 52229017165847) (lf 52229017165847)) (lf 125908377247941) (lf 1826911) (lf 1711436586065690684)) (node (node (lf 1368103) (lf 876608) (lf 1368103) (lf 1368103)) (lf 1925327) (lf 1859683) (lf 3211543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da21edc3db0919 0x15bc4ba47698d0a 0x2a5e17882ff0f2e 0xafe15f87250591) (w 0x2a6608581ef0626 0x1e8a54dc2a1059d 0x125c26d4a9d8ebe 0x1df438984b4953f)) (q (w 0x1fb448088831543 0x185c45b88b90fd6 0x2a8e34883690c92 0x6a552c7130f45) (w 0x22d2553c06900ea 0x1c7c3ca4aa991fe 0x162426f47958f32 0x2aae2db84e48f33))) (q (q (w 0x217c556c90b1111 0x2ac647f88fc955f 0x17543be8ab39146 0x2ade13782d4956b) (w 0x8cc55cc3390f62 0x2aee3ca83110632 0x189e31387210c59 0x18f2316c2750155)) (q (w 0x1ca43d74abd8e5e 0x1a8c01d838a957f 0x1db43c784c9099a 0x562560c4a30e7e) (w 0x132a0b4c169019e 0x1e3a265c4d30e46 0x2b0e39f84d38ed6 0x6a562c497096d)))) (q (q (q (w 0x2422563c0f5020a 0x2b2e47d8ac99216 0x1d7c2cc87810f46 0x169c1ce84ea959b) (w 0x4441bd84ce959f 0xaa4153815c95a3 0x1e6608c879882bb 0x278a269c7b909a5)) (q (w 0x2b4e4f489ed0d46 0x28ca56ac1c1027d 0x293a56bc50d0a2a 0x2b5e56b8a3f0a16) (w 0x254c4a185091289 0x144c51b4ad995ae 0x144451f4adb8a2a 0x252256dcadb14d2))) (q (q (w 0x2b6c4a989430a1e 0x204647f881095bb 0x2b7e4ed850b13b9 0x2b86484890b11cd) (w 0x21f2571c1090999 0x2b9e4448ae59216 0x23763f988dd0e39 0x281a574c8ff1089)) (q (w 0x21b2575ca090f72 0x141c4e24aed91ee 0x1dac3c94aef9382 0x2bce48588a095e3) (w 0x2bde2ec8af59212 0x2be626c8ae70971 0x264a57dc7390ea5 0xc543c94afd8382))))) (q (q (q (q (w 0x139a57fc7bd0ed6 0x27bc2508b018b76 0x2c0e4ef897f13ba 0x212c3f788a90bb1) (w 0x2c1e5758a04960b 0xb4a584c6c50f61 0x2c361048b0b8676 0x184a587c67b0eb5)) (q (w 0xcec1674b118e2e 0x2c5647f887e9627 0x142c4fb4b179146 0x19cc3114b1993ea) (w 0x2bce57988889637 0x1fa458ec8a30bb5 0x2bcc26c4b1f90fe 0x2c8e104863e9643))) (q (q (w 0x22ac4544b258746 0x2c16582834e964f 0x13a2594cb131411 0x1d7c3cf4b2b8746) (w 0x2cbe39a8756965b 0x204c598c8ed1101 0x139a599c1670976 0x1c4c3cf4b358b56)) (q (w 0x19141f44b3789b2 0x2cee57b87a29673 0x27ea59ec3750991 0x29b259fc9f50a22) (w 0x1e425a0ca430a22 0xe942754b438ed6 0x2b8e3a38ae2968b 0x47a5a3c7bd15e1)))) (q (q (q (w 0x19d43ad4b498ffe 0x257c08489689697 0x276c28a89ea969b 0x2d461ba84ca969f) (w 0x17f25a9c1b90325 0x14444b64b55890a 0x1a3c3cb4b5792ce 0x4244db4b598a66)) (q (w 0x242c4684b5b9382 0x1cec39a89ec96bb 0x2d8633d875896bf 0x4f25b1c6a30f29) (w 0x1cfc5274b658212 0x1cfc4ee4b678e6a 0x27bc0848a5296d3 0x2da63a08b6896d7))) (q (q (w 0xfc4416889f10e5 0x1cec4db4b6d8456 0x2dc607e801a96df 0x10e621c843d166d) (w 0x20be11587e7105d 0x2cde3ac872309d1 0x2a9426c4b73874a 0x2dde10382d296eb)) (q (w 0x1e4a5bcc2a9059d 0x4e25bdc3170e82 0x40c4ee4b7d8372 0xb425a6cb4d0202) (w 0xa841614b7f8e4a 0xf9c20b83e89703 0x200e3f388029707 0x20da5c2c2450465)))))) (q (q (q (q (q (w 0x28a400d483791fe 0x2e1e35487949453 0x22ac41d4b898ae2 0x145452e4b8b910a) (w 0x140451a4b8d89fe 0x220a5c6cb8d147e 0x12e45c7c8b911b2 0x191c4a54b918c26)) (q (w 0xaa400d4b9392a2 0x2e5e1048640972b 0xb4a5ccc3170585 0xccc1194b9b8402) (w 0x2e7e58f84bc973b 0x1d525d0c8ab1109 0x71c4fd4ba38f72 0x2e9e2f18792974b))) (q (q (w 0x26360e381b91319 0x23a25d4c8ed11d5 0x71c09c4bab962a 0x2ebe3b287a2975b) (w 0x14c25d8c73105a1 0x15942f94bb38eda 0x2ede416822a976b 0x2ee639f8561168d)) (q (w 0x2d763d08b5d1211 0x199c5ddc20b0449 0x2efe1228298977b 0x8241d38b9505a1) (w 0x88c19c8bbe972b 0x8245dfc2d3044a 0x1e3a5e1c6671783 0x2aee55d8bc58e4a)))) (q (q (q (w 0x12e45e3cbab0e95 0x2f2e14882269793 0x2f3635582910e1d 0x6a5e7c71f0f65) (w 0x9443834985930a 0x2e625e8c679044e 0x24025ccc2a10e82 0x4445b84bd391da)) (q (w 0x2f5639c875896e3 0x4e25ebc56d16a1 0x1efc5304bd980f6 0x1e143af869114b6) (w 0x8244e14bdb8f02 0x2f7e03d813e97bb 0x2f863c0853f13ed 0x2f8e07f80f30035))) (q (q (w 0x5025f2cae911f9 0x3cc5534be781fe 0x27025f4c13f0276 0x108435b4beb8412) (w 0x112429685bc97db 0x18a20c8c1970322 0x1dd439945bd86f2 0x2fc6284875897df)) (q (w 0x18cc5f84bf38e72 0x2bb44644bf18e72 0xeea5fac6c107e2 0x23b44464bf786c6) (w 0x218a5fdc90f17f3 0x2ffe4528bfd91da 0x1eba600c5d90782 0x23943ee4c038ed6))))) (q (q (q (q (w 0x18a412886b6980b 0x9441134c078c46 0x24e2604c6b70496 0xc541194c0b8412) (w 0x303e1618c0d861e 0xfc40068c0510dd 0xb3c1768776980b 0x1eda608c2a90e66)) (q (w 0x2acc3c04c138e56 0x305e472886e982b 0xb1260cc7110c21 0x161c26c4c1b8542) (w 0x21fc47f8860983b 0x12d2610c3bb183f 0x15742984c23962e 0x1ab43114c2582a2))) (q (q (w 0x30a63568624984f 0x30ae155876f0e65 0x30b618883190465 0x2cea617caf50f45) (w 0x1f9259dc32b0b1e 0xa9406b47e58fce 0x92c37e8bec8fcf 0x7ac31282270c52)) (q (w 0x30c638b860e97db 0x1fa443f88b5096a 0xcc41268232916b 0xa8454d82c50586) (w 0x42c07c801a9867 0xa9c3994c358586 0x1dd62538775186f 0x224261ccaad11f5)))) (q (q (q (w 0x3e45cc4c3b9156 0x30fe1538232987b 0x2a72620c10b1731 0x243c2ea87810686) (w 0x1fcc3f588a111f6 0x125c26c8889111a 0x1df21a1c53f0ebe 0x3b425b47f38ebe)) (q (w 0x18cc3aa4c438a82 0x311e39d8754988b 0x176a624c75f0f01 0x138c3ad4ab39566) (w 0x312e3aa871f0f5e 0x1752626c7350ea9 0xda44fa4b219642 0x2c5c2ea4c4f93fa))) (q (q (w 0x314e24b84d898a3 0x27f262ac4650bb5 0x1a4431189e30602 0x315e3be87810d1e) (w 0x1c1260acc150ba9 0x175262cc70d0496 0x68c3cc8c5b95e6 0xcec4be89c30f33)) (q (w 0x1ebc3d8857f09c6 0x8243aa875b0e3e 0x18e431983910a7e 0x1ce45f54c5d9816) (w 0x1ae262fc6330eaa 0x317a630c70518b2 0x1dcc1194c5d98ba 0x319634c877e98c7))))))) (q (q (q (q (q (q (w 0x2012433c8ab10cd 0x11ac2ec48058fe2 0x31a61b484b498cf 0x2402635c0e312bd) (w 0x31be25e8c6d9662 0x31c63c08713096d 0x1fac3f78901110a 0x3241cc8391076)) (q (w 0x12da3eec7df0fba 0x188a3efc7eb1102 0x8244e94c738e6e 0x307262ecc5d18eb) (w 0x31de24b84b715ce 0x26e263cc1b30bb5 0x1fac48087810602 0x14fc1b484bd1102))) (q (q (w 0x1cdc3aa4c7b81ce 0x26fc63d89c718fb 0x1d7c63b89c30746 0x18cc1c880e718ba) (w 0x302c62f82090a7e 0x317e0a7819498bb 0x8243198b6f0ea9 0x129c5f74b6f98ba)) (q (w 0x1a9c35282330806 0xda44f14bef8d0e 0x20bc4674c5d93b6 0x115c347870898f7) (w 0x228c48085db0efa 0x21fc44087e90fd6 0x103c3be4c7f8a7e 0x320e10489b69903)))) (q (q (q (w 0x32161068c3f059d 0x8244df8369138d 0x32141658bee990f 0x2fbe34386a7041a) (w 0xd8c643873718e6 0xe8c31b863306ba 0x1e6c3bc87d10752 0xfe46084c898b8e)) (q (w 0xf400d838907ee 0x2fbc608cc730c4a 0xd7439b875909c2 0xe8c31b863300aa) (w 0x1de43e884af0752 0xe325f7c5c70f36 0x2e044db4c8b807a 0x1fa447e878105e2))) (q (q (w 0x115c07385db1146 0x14fc63f8709097a 0x1a341768232991b 0x7e415087331536) (w 0x323406c84bc83f3 0x7e2646c53f18fe 0xa8416041f9848a 0x276c233891c991f)) (q (w 0x1fac48087810602 0x14fc5cf84bd1102 0x1fac07389b68fd7 0x6d41498247191e) (w 0xa9c17687328fd7 0x32461068233190a 0x32340fc87eb1396 0x18e4319874f09c2))))) (q (q (q (q (w 0x8240da83a30c6e 0xb5c64141f9841a 0x176c5ff83bc8fd7 0x324e152801a991b) (w 0x1fac39d81f90eb1 0x1de43e8875f0c66 0x2fbc64485c70f36 0x2fbe102823283f3)) (q (w 0x30cc39982ed067d 0x1cec10682a11536 0x125406c8c830c6e 0x1bf463f84b5097a) (w 0x322416b81f90d0e 0x18cc2e381b50fa2 0x2dbc3bc8c0b0c72 0x7e629f875f0f36))) (q (q (w 0x26e237ec7371821 0x138437e4c118412 0x1bf61ae87370eb2 0x28f263fc6911399) (w 0x1fc441e4c8986d2 0x7e60fc8c108fe3 0xe2241ec1f1191d 0x189431480330842)) (q (w 0x2fb639d81eb17da 0x323237ec0550df9 0x273448d846500ba 0x2fc4dc81b5137e) (w 0x1efc119826d04ca 0x108c39986fd0ee6 0x12a415283f9082e 0x7c400d83890106)))) (q (q (q (w 0x18941b1803d03d6 0x1541c8835d18e6 0x11944e643f98e6e 0x108e0da85db137e) (w 0x280c48f846518f1 0x99405f842313ea 0x8cc214841b04da 0x1a1c3df87730d6e)) (q (w 0x23f43f488a313a6 0xa94399875d0efa 0x7d400d80830952 0x1de402a835d03e2) (w 0x306a211c68f0e6e 0x18a421083890076 0xfe43438bed0846 0xfe639b877906ba))) (q (q (w 0x26e4211c2d7136d 0x1dcc15587328d6f 0x2fb63df8a088dfb 0x7e41fc82090d6d) (w 0x12bc60586370c66 0xfe65b7853f0746 0x11941b48c210979 0x290c5478a790c92)) (q (w 0x31e623283ba9843 0x1fb443289f50c92 0x313c50184bd1106 0x7e43f6cbed13fa) (w 0x302c1c880e705ae 0xfe45b7853f0746 0x20a6414822a97db 0x14fc2328c87173d)))))) (q (q (q (q (q (w 0x8244e64c87836a 0x31b425b4c87990e 0x26fa64ac77d191b 0xe8c6438c978412) (w 0x3266388860e990f 0x1fb464387bf18e9 0x1fb629f83a30722 0x1fb2437c86f07e1)) (q (w 0xfe45b78c0b03f2 0xc4c18682328fdb 0xb0c0f48c92861b 0xc344b042c98592) (w 0x2f943c24c879402 0x324e389878097cb 0x1fa443f88fd096a 0x235e46c88d69937))) (q (q (w 0x176c3768c9d914e 0x2a8c0ec8c1a993f 0x14fc0da89fd1406 0x2ffc1dd4ca18e76) (w 0xda4651c6490bb6 0x329e4e38ca588ca 0x1efc4df8ca1139a 0xe4410489d30a7e)) (q (w 0x328a650c0d90746 0x27544f481b508ca 0x27bc4f18c5d0f7e 0x1fb40fc8ca113b6) (w 0x2dbc29f83f917da 0x7e61d18c0b0722 0xfe61b486490775 0x1fb63dc87bf1519)))) (q (q (q (w 0x1fb454a87c5151d 0x2dbe10489d08fdb 0x21825f6c4a91855 0x1cd46224c2b9552) (w 0x328665389be988b 0x20a651c0390585 0x150465040838062 0x12bc08b895d03e2)) (q (w 0x329e12682c2822f 0x30f41508c91022e 0x26e40da82d7136e 0xe441ae801b1396) (w 0x324208bc63700aa 0x26e416b89b703de 0xe8c31b81171396 0x18cc3ac84e11816))) (q (q (w 0x31143e289cd0e6a 0x1f143aa41178412 0x138646c886483df 0x12f2432c0e718d5) (w 0x228c1b187e910fe 0x38c65085db0c52 0x11940da895d0a82 0x30b464784228fd3)) (q (w 0x18dc1d187e9041a 0xe4439a89cb0c66 0x82408b8c0b1372 0x108e3578624822f) (w 0x8241d18117137d 0x1d543e289cc822f 0x6ac4b047e98e6a 0x45c3f44c6b836a))))) (q (q (q (q (w 0x1e8a08bc6330412 0x14f425a47e98e2a 0x1f643eb800c9943 0x7e408b8b6e8faf) (w 0xa841868c34822f 0x1f662a085d483f3 0x2c821a1c5870685 0x2a6a61ac7b70afe)) (q (w 0x16243cc4ca98642 0x318e3468c628f33 0x2c8262bc36318ad 0x12d2655c4970a7e) (w 0x315e43f88fd18ae 0x12d20fcc20d03f1 0x1a3c3898c7306c6 0x2f6c3c2878114aa))) (q (q (w 0x2f72656c8fd10fe 0x4ac62d4bdd822e 0x125c2c38c77183a 0x32be1508b128257) (w 0x32ce4e98cb192fa 0x1e6409582090d6e 0xe445b7853f17ba 0xe4409546b79816)) (q (w 0x26dc0fc895c8257 0x82460882d71396 0x150409589c28f33 0x1541ae82090f32) (w 0x18cc3aa87b918ea 0x316c60e412b8e6a 0x1dac3d847998b0e 0x316e24b8c1c97bb)))) (q (q (q (w 0x1ada574cae910fd 0x45e60581170256 0x984360832518f5 0x2a92095c79f0f46) (w 0x22244848c1d1952 0x45c5f546b78b0e 0x8cc3c38c369953 0x302c3f589b8996b)) (q (w 0x303416447eb8412 0x2a244e98735040a 0xd7402a8b710f72 0x107c2ac84028593) (w 0x13cc25084cf099a 0x2a2639a835d0762 0x1ada607c2a1181d 0x161c2ec88a11216))) (q (q (w 0x2a2423283a91386 0x27340da8bf1137e 0x2dc41c889b91396 0xb24104835d00aa) (w 0x31143e28ca90fd6 0x1e644e942c99816 0xb8439987b7092a 0x6ac2a2823305ce)) (q (w 0x306c161895d049a 0xe441ae82a103f2 0x1cec31b863900aa 0xec4224820d1396) (w 0x18cc3ac84f31386 0x1545b8873b1816 0x8244e88bf106ba 0xe1431441f98592)))))))) (q (q (q (q (q (q (q (w 0x1ade3f789048593 0x45e08b81f917d5 0xb3a0fcc33b0f6d 0x23d440347eb8e4a) (w 0x201e57985d88fdf 0xe142654a8989be 0x8bc3d3877695e7 0x1ca43468c91059e)) (q (w 0x1d7c4e9468d8e56 0x1e9e016801a8eef 0x2dc64e1858713a5 0x2fc625282a90e65) (w 0x3ec622c14d01ad 0x1eda654c4a50552 0x32de6318233066a 0x304208bc1171905))) (q (q (w 0x45e605811705ae 0x1232605c4f30eb1 0x71405d80c3011a 0x8cc1708a9a9907) (w 0x83460d82c3049a 0x3542564cb98542 0x8ac11a8c910326 0x1afc3b3889f105a)) (q (w 0x25fc3d287a310e6 0x66c0d4834507e2 0x17442ec85350a7a 0x242c47688a1121e) (w 0x161c62d8889111a 0x27a44ea89ef08ca 0x27944ef87c50f72 0x27744f6899b13ae)))) (q (q (q (w 0x18dc1c88749169e 0xff41ff850d0eaa 0xec422684490856 0x1d6428a835d0a02) (w 0x15408b8b5f0c66 0x316c2328806905b 0x20b45638cb8900f 0x140428a83b107fe)) (q (w 0x1541ae8b5f0eb2 0x31da416c1170c66 0x32ee0768cb98a82 0x2dc44e6880713a5) (w 0x66c4e089c3137e 0x32f639a89d0900f 0x18cc2808cbf8eb2 0x2f2660c1170412))) (q (q (w 0x12b465a4cc380da 0xf400886250846 0x1cca1c3c3870712 0xa9c0088cb5895a) (w 0x1e1c357823303ee 0x30823c3c6230c52 0x257407685411972 0x1ee43e288069843)) (q (w 0x824660839116de 0xb401a8136900f 0xb2c0c8815e805b 0x5e43c48733054e) (w 0xd746168be302de 0xb44e18c2100aa 0x171c00884ad100e 0x1e1c3dc87c5089a))))) (q (q (q (q (w 0x32f45b783f3070e 0x1541d883fd0722 0x82410681171982 0x18cc31b882d055a) (w 0x54c19f401186ba 0x6a44be402d829a 0x6a43cc4153994a 0x201e52189870f13)) (q (w 0x1e263f687891321 0x201c3c48153138d 0x1ad43cb85331372 0x35c19f8729045e) (w 0x30b45f1802d16a6 0xb3c4e184971842 0x1e1c008801b0552 0x2dbc3e287b9070e))) (q (q (w 0xff41f9820d055a 0xec465e844d0892 0x18dc660805506ba 0x18cc1c8882d0412) (w 0x4610489c1022e 0x18cc0088cbd0ea9 0x14345ea40118412 0x82428a8cbe82a7)) (q (w 0x1d621c3c633022e 0xec439a87878a02 0xe1c00883ff150a 0x18cc02a835d02a6) (w 0x10742464011822e 0x1c321c3c0c30176 0x15bc266441d8f8a 0x1fb628a87588f13)))) (q (q (q (w 0x125c2a08b1f1885 0x20b628a875a900f 0x2f8c542c1b90275 0x3b46378be096df) (w 0x1cdc62789610612 0x30525f0c53f0e72 0x12da610c3010352 0x634552813b01b2)) (q (w 0x270a637c3210afe 0x22046378cbf89ce 0x240447f88ed121a 0x14fc1a1878111fa) (w 0x23f64e089d30602 0x3b41d18cb913f1 0x27dc594896117c2 0x1c94391839111fa))) (q (q (w 0xd743a78b6f0e72 0xaea3bbc7eb0eee 0x1e9c0bb48fd9072 0xcfc17582e101ae) (w 0x15144b48be3027a 0x30523d3c5330a7e 0x12d25f0c309033e 0x2a9c5528c6f989e)) (q (w 0x23fc06b891110fe 0x22a445182eb1156 0x4f40cd85d5067e 0x25841908be30276) (w 0x1e9c6108be113ee 0x1c94391835d0fd6 0x1d7c3a787390e6e 0x1df23d3c9d30b1e)))))) (q (q (q (q (q (w 0x1e9c4be4aa78d22 0x154104820d0eee 0x32d23bbc011022e 0x2d4c0c8814d0596) (w 0x270a0c8c35d0372 0x18cc10487590a02 0x161c3d3c777022e 0x1b040eb8c7a9843)) (q (w 0xac421882610e3a 0x19fc12086dd05f2 0x1e042e8879f153a 0x228448788e30efa) (w 0x242c47688ab11f6 0x31dc444888d1122 0x14fc3af849718b6 0xe4461087a70483))) (q (q (w 0x6c44fb47a78022 0x15141848c151123 0x1134346819112d2 0x14541d883fd0892) (w 0x54c3ac89890a02 0x18dc319805506ba 0x443bc81170b8e 0x1e9c008875f0eee)) (q (w 0x1a3625084e68323 0x308608b863302a5 0x161c61087871489 0x45c31987a70322) (w 0x161c12041918eee 0xe4412089c08f4f 0x8240c8858f0022 0x270c08b863302a6)))) (q (q (q (w 0x45c31987870412 0x16409b41918eee 0x1dde5fc84d88483 0x30862c481a91641) (w 0x27d20c8c19118e9 0x30846084c778fda 0x4429f8391092e 0x31ee39b87589843)) (q (w 0x2fa25edcbdb14aa 0x12f4076896b038a 0x2f6c48088ed1102 0x249c03d83eb06c6) (w 0x11942358b8d146a 0x23fc45185db08ae 0x27e418081a9195a 0xd743a48c2114b6))) (q (q (w 0x1efc08b86370c66 0x3086008853f0322 0x167c1f88aed1139 0xd8c44084b50932) (w 0x1ec48083eb11da 0x2e3451a892717b6 0x10bc231846508d6 0x1d242ea85db08ae)) (q (w 0x167e52b8a130a7e 0x1d245c68bd91469 0x2bb60db89270336 0xe245ecc0891985) (w 0x113452a8737180e 0xec41fc83f30882 0x2f8c57683b308ca 0x6c40db896b124e))))) (q (q (q (q (w 0x2184451859f0336 0x27e41808cad11fe 0xd741c88a5914b6 0x14fc257877900aa) (w 0x91c172831c8b3f 0x306060817902e2 0x1eda05cc0b9026d 0x25f23b9c7730666)) (q (w 0x1dcc18e8173029a 0x22c05c80c300f2 0x2f8c5ec801b0182 0x257205cc2ad0ef2) (w 0x92465b40c180f2 0x30406180bd04ca 0x66c05c80c192b2 0xcec0cb42498362))) (q (q (w 0x15cc1248919063b 0xff42248441089a 0xecc1d883ff07e6 0x1de42e3805506ba) (w 0x9260db819b095e 0xcec3db871f0eb1 0x249e13680aa8ee7 0x14544b5c07f0281)) (q (w 0x2f6e28a8be895db 0x248c5f18aed1235 0x45c02a835d122e 0x2fa60db81b10336) (w 0x502656c35d17b5 0x1cdc4b74cb58a2a 0x24043c286910eb2 0x36425b888111da)))) (q (q (q (w 0x145403d8cad196a 0x4429f81170c66 0x6c0a68192996b 0x1124220844d17b2) (w 0xec44c3896717b3 0xd741248be9196a 0x167c24b863900aa 0x6443cd87bf1842)) (q (w 0xc043198637022e 0x9260d8819b0022 0xec25ecc35d17b1 0x24ac5eccbd9195a) (w 0x6dc12489731322 0x1541ae819b0362 0x30840c887bf022e 0x1ec28a813e8493))) (q (q (w 0x1cdc4c74be9822e 0x24043c286910eb2 0x2564621888111da 0x2fa40df81c51322) (w 0x14fc08b86330a2a 0x201a5f4c4970022 0x26444c3895908ca 0x273265ac1bf038a)) (q (w 0x325c05e846500f2 0x23b44098167010a 0x310c07688071102 0x2f618084970a7e) (w 0x112402a835d0171 0x2f4060844d0882 0x11042268573196a 0xffc1f983fd0892))))))) (q (q (q (q (q (q (w 0x1541ae8be90762 0x12bc3bc85c70c72 0x1e6c3df8c210b3e 0x18cc31b81170322) (w 0x2e612480110602 0x24a405ec285069d 0xd8c3db8c730642 0x1e0425a868f0eba)) (q (w 0x212c482887f0f0a 0x22a445188ab11fe 0x14fc2328ca50bb6 0x18dc3198391192e) (w 0x30600883010c72 0xd8c1b48c7314e5 0x21fc3c284b50d1e 0x228c45588ff120a))) (q (q (w 0x28f423385db1152 0xec422480c11256 0x18dc319805506ba 0x30600883010a7e) (w 0x310c4b981b91959 0x125c45188ff10fe 0x1e043ae81f89027 0x2f6a440c301120a)) (q (w 0x221462189730372 0x17542bf88811156 0x14fc1ae89911026 0x1dcc48c4813892e) (w 0x17542ed857f08d6 0x24623b9c53f1152 0xc8419d834f050a 0x1d74590857f0f6e)))) (q (q (q (w 0x22ac42589050f02 0x30428a88130ee6 0xe4418082490172 0x167c24b853f0c72) (w 0x6443cd87bf1842 0x18cc31b81170022 0x30619d89808173 0x228c2ed846518ed)) (q (w 0x1c7c3ae8c5711fe 0x18dc31980c10f6e 0x14fc15681170c72 0x30650184970022) (w 0x2fa41848cad12c1 0x26e2124c011022e 0x6bc4b08be315da 0x1541ae8249123e))) (q (q (w 0x1dce060819b022e 0x1dcc1d8844d0639 0x1541ae80c10336 0x45c008879b0b3e) (w 0x30844c086330c6e 0x3060c887bf0172 0x2284485888918a5 0x92448f846b0ba2)) (q (w 0x112465583b10336 0x2e450180c10afe 0xe4429f8c210b3e 0x18dc319805506ba) (w 0x1efc3cd8011022e 0x304c58940b98322 0x54c5f540c18676 0x2e605c81170c66))))) (q (q (q (q (w 0x9263d587eb0eb1 0x9243ac872309cd 0x6a465242498a02 0x64412480b8863b) (w 0x1d6205cc1170c66 0xc744bf41918e76 0x1c8c39b8b0113c6 0x27a44ea87590a02)) (q (w 0x14040c889db0f7e 0x6c460a42498a7e 0x2dbc2bf895f060a 0x2a9425a431d89ce) (w 0x22ac47f891110fe 0x6a42ea88a91146 0xc744bf858f0656 0x1d64391873718ba))) (q (q (w 0x1d7c29f805506ba 0x2754280819113de 0x14040c883910492 0x9240a989dc8493) (w 0x18cc1d185010322 0x92605c8011022e 0x23fc3db875d18ad 0x176c65588a30afe)) (q (w 0x125c29f846b036e 0x257c5ec891c863b 0x6a40d881b712fe 0x167e02a835d0336) (w 0x1136224844d032d 0x14543ac871f1869 0xd741c8844d0762 0x54c4ee849700aa)))) (q (q (q (w 0x2472226c1bf13be 0x1edc38f844d063a 0x15fc1a189ef0a7e 0x167c655858912fe) (w 0x277c1c8815313ba 0x32ac2c4897f0676 0x27bc3df89e90b3e 0x18e431b83910686)) (q (w 0x45c0a989dd0022 0x2e412489df0c66 0xc7a05cc0b913aa 0x1cec5c0431d849a) (w 0x8cc1708c84889b 0x83439d8c1b049a 0x14541d883ff089a 0x92405c8ac70322))) (q (q (w 0x45c319805506ba 0x270c3d389b68173 0x27044e985010722 0x14541d884490f5e) (w 0x1d6c38f873b0a02 0xd7410481530eaa 0x45c31c863300aa 0x2752008c0b90022)) (q (w 0x271205cc7a70686 0xec428781178412 0x312c38f87af0892 0x1541ae87550eb6) (w 0x31d400886390c66 0xffe28981908493 0x14cc30783630995 0x31b425a444d8e22)))))) (q (q (q (q (q (w 0x45a2cfc3690f0a 0x92463a87c10022 0x9260dc8aec822f 0x18de2cc832b0f45) (w 0x2b143b9cc6d0f01 0x1e9e18480ed0a96 0x2ba409c7391815 0x2d7437340af84da)) (q (w 0x22062a58ac490ff 0xb02454c4f90ead 0x92c3c8872b048a 0x28e05180c29157) (w 0x2db2563c54b096d 0x1d5a5aec1470292 0x1d525b7c7390a0a 0xcfa5ecc65d0f96))) (q (q (w 0x18fa5edc22d045e 0x2fa632b8be38c06 0x8ca605c7250599 0x307c1e14c138da6) (w 0x307e5e988b69837 0x323a610c6170efe 0x312e1508c359946 0x314e25385a109c9)) (q (w 0x12e262bc4a909d1 0x1c3a63ac3691622 0x12da63bc70b0c62 0x2472573ca9f15ce) (w 0x313c25c4ca388d2 0x2ca659489809957 0x32362a58c8d0f01 0x4645944cad8ebe)))) (q (q (q (w 0x32d60718cac9653 0x8bc15181fb0581 0x32e602a82d0996f 0x1b62660c1d9057d) (w 0xf40fd4cc38896 0x331e301863c998b 0x143c664c6630eb1 0x235647688d49997)) (q (w 0x4140a080310589 0x159423e85fc999b 0x1e0e6368782999f 0x183a45bc8ed116d) (w 0x2b944844cd1971e 0x2b9603a8be69213 0x1dfa5aec09916b9 0xe443214cd38d22))) (q (q (w 0x335e1908a9c99ab 0x3082318c6310599 0xb42610c3690d22 0x22e266cc4e90c66) (w 0xbc09d48b991b2 0x195c63d48d9827e 0x1f2c32e875a99b7 0xb0c170831c99bb)) (q (w 0x2354431431d858a 0x1e4c39582c290c7 0x12d425c853301b2 0x338610682cc99bf) (w 0x1e045e9cbd311d5 0x33963af8ce38e96 0x1d2a673caad11cd 0x339c26d4ae195c2))))) (q (q (q (q (w 0xbba674c4970e96 0x2b8454e4ceb829e 0xbc01882be95c3 0x1d2c5d584b699db) (w 0x2e161338b849757 0x1d2a677c04f0c7d 0x4242674cf199ce 0x1c8439782c099e7)) (q (w 0x1c8439782c499eb 0x1d1c2508cf299ef 0x1f963f2800c99f3 0x1d2a67dc24b0c55) (w 0x33f63c28bd397a6 0x30a67fc20f05a1 0xb8419f4d018142 0x34161958acc9a07))) (q (q (w 0x1e025cec3391739 0x8c418f4d078a96 0xb1214bc247052e 0x1dca684c74503ea) (w 0x58c0c147738ebe 0x21f440d84b9096a 0x2224446890b11da 0x222624b836909b6)) (q (w 0xb42446c76b1571 0x2ae61508a9b04d6 0x2b1a681ca9b1a06 0xb12685c497178e) (w 0x23544754ca7994e 0x23ae2d484e691ab 0x3302686c8e90e95 0x2ba41a74cc185e2)))) (q (q (q (w 0xc142a58d0495d3 0x2136427884c9a1f 0x344e4898d11869e 0x65a68ac32b069d) (w 0x9b619b82d304da 0x2a6a68bc4690dd9 0x2fec26d4d19973a 0x2fee3af85990c6e)) (q (w 0xb0c55c8c331a05 0x22346064d1b8542 0xde40fd4d1d8542 0x32d268fc2c5099e) (w 0x14405d4cb5892e 0x15842664d21809a 0x34960768ac69a47 0x2b9a693c6030c75))) (q (q (w 0x1aec3214ae7892e 0x34ae01984ce9a53 0x1dde48785990eed 0x2f963488be5069d) (w 0xcac3af8d130c6d 0x221435b87849a5b 0x22163af8c208d6f 0x2d2a40ec84f1039)) (q (w 0x1d7c31b4d2f8a1e 0xfc460b88529a63 0x33141624c1786e6 0x8cc19a87b29a67) (w 0xda453b4d3598c6 0x93c0fd4d379482 0x114c3164d39806e 0x2be02880ae8c5b))))))))) (q (q (q (q (q (q (q (q (w 0xec2028c051124d 0xd7c25643b186ba 0xe3e1ad838e895b 0xe2a1c4c35b0711) (w 0xd6c1c6438b86b6 0x249e27b8ace871b 0x1ad236cc6890db1 0x1a1c35c46b58d0e)) (q (w 0x2b3e39d8c8e8d73 0x33e2645c35b1915 0x1a246614cf989ea 0x34be3e58d2e9987) (w 0x1a7a350c67f0d41 0x75414f469f8cfe 0xdce1a98372853f 0xe621cdc3550735))) (q (q (w 0x74c0ef439986aa 0x1b0e34086c283bf 0x1802360c6810d81 0x74c0f046018d06) (w 0x2bfe3a08afe83c3 0x30a25dec06b1779 0x1d0c2de4c298e7a 0x108e39e84228b7b)) (q (w 0x33ca164c7430591 0x13f45b94cf38e8e 0x22ae18a88aa96e7 0x30225e8c29117a1) (w 0x192444246878d0e 0x2b062008ac0910b 0x2e5254bc73f152d 0x165421c4b9586ba)))) (q (q (q (w 0x2f862a28be08873 0x3082604c741181d 0x2ae46194c0f8c92 0x2aee3b58aba9843) (w 0x32619c74119bd 0x1f6c00647e38fc6 0x363f0800c8fb7 0x8aa025c7f50095)) (q (w 0x209c11547e1904a 0x8ae415822a8feb 0xfc214fc833053d 0x21b41f8482590d6) (w 0x20ae43883f0904f 0xfc2419c87307e1 0x21dc20a43f190ea 0x10fe43c843e882b))) (q (q (w 0x1802290c8950a41 0x22bc300486b9162 0x21b646f871c8c03 0x1c72438c8e10e39) (w 0x23e43b4471d91c6 0x205e48588168ed3 0x148221fc90b087d 0x23fc20a45219216)) (q (w 0x21b647f886c882b 0x2052438c8ed10e1 0x213c0254815909e 0x213e47a88568097) (w 0x20923f0c8f50fc1 0x23dc3ed482591ea 0x1fd647b87f48fb7 0x2082413c8f7104d))))) (q (q (q (q (w 0x2394429482191ca 0x215e472885a90a7 0x3242dc8cd1181 0x2334115400d919a) (w 0x20ae466882a8457 0x20323fec89f0ff9 0x227c3f1480d913e 0x20ce44f88328fc7)) (q (w 0x20c2407c841101d 0xfec00d48319082 0xd7e1af801a87f7 0x6a1adc35b0035) (w 0x288400d48419342 0xd461a8801a90e7 0x6a1aec35d0035 0xfd400d436186c2))) (q (q (w 0x1006200801a87eb 0x6a43ac9bd0035 0x283400d4877943a 0x2256508801a90f3) (w 0x6a44fc9f30035 0x28c400d48af945a 0x2306512801a9163 0x6a466ca150035)) (q (w 0x286400d48df9282 0x238e4ec801a91c3 0x100a00dc9650035 0x4c20140198032) (w 0x5e00b84028027 0x21aa201c73b1895 0x75c300486b83ae 0x22ae3a088aa8c03)))) (q (q (q (w 0x2b02472cc8505a5 0x6a459d48ed87ee 0x1e14347862a91eb 0x19ac1bc83ea91ef) (w 0xc40fd48f9890a 0x28a247fc2c5194e 0x2a0400980170032 0x1dbc148831a9217)) (q (w 0x1a8c3ca878f0e1e 0x1c124a0c66d0e7a 0x1e4a4b2c6a50902 0x26f635a89a184aa) (w 0x7f214cc2670531 0x199c5de8223048a 0xa9416249d98416 0x2e7416749f383d6))) (q (q (w 0x3dc0838874941b 0xa143488d169423 0x121433c83e8942b 0x198436287069433) (w 0x127c1ca87dc943b 0x20ca24fc4db09be 0x290a26fc5970b26 0xb12510ca7906d2)) (q (w 0x191c4f14a2583d2 0x325c1684a2d93d2 0x28c632588790552 0x2b06323864d1471) (w 0x2cee53b86471519 0x2ef6180830512bd 0x17ca4dec9bd0f1d 0x32162d68c4b88ee)))))) (q (q (q (q (q (w 0x337e26484211379 0x158439f8ac30ed6 0x276c32589e29a2f 0xb341998b849a77) (w 0x198455e82250446 0x2af269ec2090d8a 0x334a69fc6c50cc2 0x2aa45588785089a)) (q (w 0x113650a869111a6 0x26c0c18b5d030d 0x23543764b5d830e 0x235632684690e96) (w 0x350651e82851245 0x1b146a1c2090c79 0x351e33686031a8b 0xb0254bc68f152d))) (q (q (w 0x32de65b82a30072 0x352615f8d3902f1 0x2ac430887110ef9 0x12646024d4b9552) (w 0x38c25e4c058936 0x353e23283c29a9b 0xafc6a8c1d90c25 0x12f425a80d90e2e)) (q (w 0x1d5a6a9cb151552 0x1eca6aac73909e6 0x9440fd4d578ed6 0x1cac16082c30072) (w 0xb0a6acc7950f26 0x2eba65bc2a3196e 0x118c1f84d5b8b06 0x3e444a445d88ba)))) (q (q (q (w 0x176c5ac86ec88c7 0x35761518cea96b3 0x30922bac4250ae9 0x30963b685b5094e) (w 0x1a826afc4a901ad 0x1752350c833118a 0x14d42c18d5b15ea 0x358629a84b4918b)) (q (w 0x358e29a85830ba9 0x2c545648aa5096d 0x35962ea88a31142 0x1e4a6b3c5b31215) (w 0x15fc3d14d698ede 0x35b61d083e29ad7 0xf0a6b7c56b1679 0x16d4485486390c6))) (q (q (w 0x6444f4d718b72 0x3126b9c013002e 0x3402038c08900e2 0xcb43d14d0180ca) (w 0x35d60ec8c8e865b 0x286c51586910c1d 0x176a6bbc35306b2 0x1dfc5414d798a7e)) (q (w 0x334a6bdc67f0d0a 0x20fc1854d7d8ebe 0x20fe3b187808617 0x34060388d011451) (w 0x12d2568c74715a1 0x1a7a6bfc35706a6 0x230e33f88251186 0x209443d4d818476))))) (q (q (q (q (w 0xe8c272446d88da 0x128427884e69b07 0x361e19d8d569b0b 0x1842401c80307e1) (w 0x8dc3c24d898d06 0x1a6c1b788b4846f 0x20fe17b883e9b17 0x6126c6c6c50e19)) (q (w 0x104430b4d8f8296 0x10446c04d91881a 0x1a14340879e9b03 0xc943b387a29b27) (w 0x36563dd8a02864b 0x183a6cbca071412 0x19fc6c44d998822 0x326664c877e9b13))) (q (q (w 0x21da6cdc03d06b5 0x36760098019002e 0x1f5211bc23b046d 0x367e3d987b70d8a) (w 0x368625084f11655 0x19026d1c86711e1 0xc843d14da58d8a 0x35ce5008d729b4f)) (q (w 0x22d26d4c1d90c2d 0x183a6d5c4070816 0x300a6d6c67f0d06 0x1aac5a14daf8d96) (w 0x11526d8c741062a 0x29423d86c70752 0x1eec57840a58b72 0x641ae44558e82)))) (q (q (q (w 0x36d646786c09b67 0x36de364820d0c79 0x23326d8c7bb1b61 0x296400c8013002e) (w 0x17645ff83c294b3 0x34060dd8d0097ff 0x34e40628d210105 0x3f46538d1e8107)) (q (w 0x347e5688747054a 0x2db269cc3a509d1 0x126425a4325864a 0x15c42ae890a9b73) (w 0x36f63b787969b77 0x242a60fcc1f0c1d 0xe2a6dfc47308fe 0x370626684cf083e))) (q (q (w 0x310418b81fb191d 0x323c20181fa9b87 0x1b243204dc58e76 0x303435587909b8f) (w 0x1d7c60a4dc98466 0x37126e6c58f1b97 0x373e54d8d0317b6 0x1b143d787270c79)) (q (w 0x18ea6e8c65d0f7e 0x1b1400887af0e4e 0x37463df865d1ba2 0x374e2c585831065) (w 0x37562c5858310dd 0x13326b0c4991ac1 0x2d0a6ebc4a109e6 0x9446474dd98f72))))))) (q (q (q (q (q (q (w 0x3776220848c9bb7 0x35926efc53f0ba9 0x15142ea4de18a7e 0x37961c884ec9bc7) (w 0x354e6a982f11935 0x379e29f86911169 0x37a608781110035 0x36ce1ce83a51b65)) (q (w 0x29f400c80171181 0x37b607e835c9bd7 0x32763768c9d0bad 0x37be5c1838f07cd) (w 0xf826f4c0fd1bd1 0xf826f8c3e90066 0x3f42674df3871e 0x37de58b84b69beb))) (q (q (w 0x2b243d04df98baa 0x37f659385d49bf7 0x1e7a6ffc4a906bd 0x1ec2700c5d515ea) (w 0xa346318233066a 0x15ac56142938526 0xcf43d84e038d52 0x34746e24e058d9a)) (q (w 0x382619b8ce09c0f 0x382e087830d0585 0x2ea706cab91819 0x9445674e0f8142) (w 0x1dac68e8e070f22 0x1c32703c73b0f72 0x2bd454e42938526 0x384622286d895eb)))) (q (q (q (w 0x183a551c53f1545 0x283a1b3c3670d36 0x10841c54e139afe 0x1a6c1b78aa09c2b) (w 0x2ad234dcab1162a 0x22444f4aa18c16 0x2ad606180c50142 0xb3270bc58d0bb1)) (q (w 0x1a3c3c24e198402 0x38762d984e49c37 0x338a6a2c6611a89 0x2ea43a54ce38e26) (w 0x38862ea8e1f914a 0x1e6c31d81170c79 0x3896180877e9c47 0x15da713c5010ead))) (q (q (w 0x2e622bbc57d07ee 0x14245a5457d8202 0x38a60d887d89697 0xf7e3ad83df0bf9) (w 0x27044e8854b12b9 0x21d450887c701e6 0x4ec09f806907be 0xf7e299851311b2)) (q (w 0x38ae2d784710bf5 0x6540c982710155 0x642d2c5a51c5b 0x1692717c47108fa) (w 0x1f1c2bd45a587fa 0x642d78e2b0bea 0x332c54e8cbc8af7 0xbfc1a788431592))))) (q (q (q (q (w 0x34bc4e68285035a 0x274c16783211372 0xfcc716857f0b62 0x25744db85a50af6) (w 0x34407980f51c5e 0x21d4508891b019e 0x4ec09f806900f6 0x15ee28889cb11b2)) (q (w 0x332a2d2c7c7165d 0x2f7c48d45af8fd6 0x14445ef47eb834a 0x2f7e3e08756965f) (w 0x271a65ec511027d 0x3cc5de8cdb17ca 0x21d409d83df01ea 0x273465e807500d2))) (q (q (w 0x25f43f583211a5e 0x15ec2d785a513a2 0x2cbc48d82850a22 0x133a1efcd2f139a) (w 0x1d7c43f457b8e72 0xf7c4dc45af8d22 0x1fae24b8baa87bf 0x3d443fc06910e9)) (q (w 0x21fa597c13b027e 0x2b9409d813f01e6 0x2b961d18c5690ff 0x5025d5c2d91371) (w 0x26dc5978075020a 0xf7c4e785111756 0x2cbe5d589b687bf 0x1d6c35d86450dcd)))) (q (q (q (w 0x235c4e987c10f62 0x2f9448183210656 0x2704348854b0f0a 0x1c7c39b8739138e) (w 0xa144e883051996 0x32f669789cd0b4a 0x33f6348864719f9 0xcac4e987c31611)) (q (w 0x182c64d4e2d8642 0x2ac45d487850e96 0x26e41828845108e 0x38be0e3895d0a96) (w 0x27408e83970095 0x1f8c41988f300b2 0x2edc3b0874b027a 0x182c1b880d901be))) (q (q (w 0x220441f87810f0a 0x2c54558869b1936 0x3632025c54b060a 0x12c474874b0c8a) (w 0x266456689d30f86 0x152c18289c91376 0x12c59589c28097 0x121428882d103fe)) (q (w 0xd3c13b827f04f2 0x33f44e68e2d1c5e 0x271c4e083050a96 0x1d043a2874713a2) (w 0x32f44e7871f0e46 0x25740e5891b1372 0x66c0e0897d038e 0x21d2025c2a10a22)))))) (q (q (q (q (q (w 0x3d4082809d841e 0x272c50682d1194e 0x7fe4db804b0542 0x23ec5a28ac91ad5) (w 0x343c43a8c491386 0x2d6c07a81050a96 0x274c195875f1a36 0x26e44e5830503fe)) (q (w 0x7044be81c712ba 0x7fe4db804b0a22 0xfaa13cc5df174d 0x1e5c2f886210c3a) (w 0x2ce43f543978f26 0x270c1cb85330bd6 0xbb465c827909d6 0xcfc6478875196e))) (q (q (w 0x4bc5ad80f5020a 0x2ae41678d0301b2 0x12c15089cb1a36 0x1e6c0ff89d1136e) (w 0x72c48d8cbd139e 0x7044be81c712ba 0x9e64dc85110336 0x1e421cbc7c90f1d)) (q (w 0x28343b58d1d1bb6 0x274413c89d30f7a 0x26dc150804b03fe 0x26e465e89cf05b2) (w 0x72c4be895d1236 0xf7c0cd81c1038e 0x2d0a025c9cb0a22 0x1ef450681ff84a2)))) (q (q (q (w 0x9e63a08c8f0542 0x27661a80f50139 0x272c1688d031a36 0xf7e0bd87410542) (w 0x3d42efc04d10e9 0xb4468d8ccd027e 0x187615089cb09f6 0x83c440c2a105a1)) (q (w 0x3d40828875159b 0xf7c4be8c211673 0x9e21efc7411396 0x272c1ef87bd1a3a) (w 0xf7e28985a484f3 0x1e3a2d2c5610995 0x13c5084ba78d46 0x128409d813f09d2))) (q (q (w 0x2eae5d589ce986b 0x9e613c89b707be 0x270a65bc9110f49 0x2f7c45489d31a1e) (w 0x235c50a89cc997b 0x152c56288830cba 0x270a666c0ed0c8a 0x26dc4e38ccd19b2)) (q (w 0x1c8c392873b0e6e 0x26fc289875b197a 0x25f413c89d10096 0x246c0e3895d0382) (w 0x343265ec9b90396 0x2832666c3691aa6 0x2f1c56380d9194e 0x274c66689c70e8a))))) (q (q (q (q (w 0x152c4e58ce319ca 0xc7454d4cfd8542 0x35ae3a282a11a07 0x3d40828cff10e9) (w 0x192c4e38ddb9ad6 0xb644db82a119fa 0x12c4df8cbd139e 0x71c4ae89b9060a)) (q (w 0x31da65ec27913a2 0x27342f5855f0d72 0x192c01e844d0996 0x35ac16689c703f6) (w 0xc7416182c5052e 0x2d6c1508747194e 0x12c4df82d9136e 0x26e418281cb1236))) (q (q (w 0x9e44e881c712ba 0x171c65e8aef1382 0xa5c5b789ce852f 0x271a14bccbd1382) (w 0x2ac4669844d99b6 0xcac142834f108a 0x1f2c4e989cd0ebe 0x2ce44db46b98f82)) (q (w 0x132c6538d329673 0x192c67e89c10e8e 0xa8459c8d6b138e 0x1ae44e782d9136e) (w 0xc1414b85ed0bde 0x25f44ae891b1372 0x66c0e081c70396 0x9e44e8804b137e)))) (q (q (q (w 0x1d1c47f8140852f 0x17b64db89c116b6 0x25742f7c1010275 0x1ae263bccfd0d73) (w 0xa842f68c77060a 0x26fc4e3864b136e 0x33b40a688748bdb 0xb44186804d02e6)) (q (w 0xa844e581371572 0xc3419c8ce08d73 0x25f469889d31a92 0x152c06c895d0d72) (w 0x354c56484b90a66 0x1d2c47488e7162a 0x2bbc4e18369092e 0x271c32585ed09f6))) (q (q (w 0xa844df85c71396 0x2ae418645ed936e 0xa844e581010586 0x17b46ed89b70e8a) (w 0x12c16c89b70542 0x17b614b827913a2 0x2cc4562861d1385 0xc142a58c491202)) (q (w 0x3645ad810112ba 0x2f7c09d89d3136e 0x187628989b70e76 0x315c4ae87a71385) (w 0x21d431989c101e6 0x1ae6168804d1422 0x190c4e386bb0b5d 0x246c190828519b6)))))))) (q (q (q (q (q (q (q (w 0x134030804f05a6 0x1ae439782a910ea 0x1f2c322875f139a 0x2f7c3ab875913a6) (w 0x30c425d45af8a26 0x1e144808b31116e 0x1924348895d0a96 0x337443a89cd01e6)) (q (w 0x271c4e0804d06d2 0x1c9439b873905a2 0x4ec09f80d90b5e 0x16be30e83010a26) (w 0x187623488631429 0x16ba35cc6911931 0x17b44e7851311b2 0x9e44e8804b137e))) (q (q (w 0x2aa4686404b852e 0xa5e2898cdc84f3 0x177a2d7c4fb1669 0x13467745ed8552) (w 0x12e02589b890c7 0x1841e084671235 0x1341684aef80b2 0x1e9259aca11027e)) (q (w 0x22845648c779a52 0x273265ec5870bb2 0x1d5c3df8b05050a 0xb6417f8589139e) (w 0x274c58589b912fa 0xc840d78467197a 0x13c4df82d31236 0x1cbc034804d00c2)))) (q (q (q (w 0x30d459a89c3027e 0x2574508804b138a 0x1c9459a4c358206 0x136a59ac13b186a) (w 0x33be4508c35955a 0x107c1d98cdb0715 0x34a62bd8739099a 0x4f42bd83d902a5)) (q (w 0x4f21eccd29137e 0x21d4694c2d1009a 0xf661ec8731094a 0x15ea699c57f0d19) (w 0x2c4c09e87310066 0x270c5b8858912fa 0xf6402589c51a66 0x1ae618086b89bb7))) (q (q (w 0x15ec716c0330279 0x15bc4ae4e2f87b2 0x2c1434882ff13a2 0x27342338285193a) (w 0xc8432e89bf1236 0x4f4167807500da 0x38b426585330e62 0x1752716c1530c8a)) (q (w 0x38b44dc4cef99de 0x12c22689c50336 0x38bc6ed83d9166a 0x2fc3808ddc87b3) (w 0xcfc1fb809504ce 0x6342e08bdb03a2 0x14c15382d30f56 0x34e465c83ab00aa))))) (q (q (q (q (w 0x2a22029c4e909ce 0xc9c0c08b6d0726 0x327458284130486 0x7c5ff409588ca) (w 0x1ee419f401f804a 0x62c13882a713a2 0x15c16982d10d72 0xe4466d820f138e)) (q (w 0x2eda012c9b90776 0x2543f1827b0502 0x7c0a38149028a 0x83c169401f88ca) (w 0x2c140a2c321012b 0x25f40df891b050a 0x26ec4cc8465003e 0x7e0cd80411392))) (q (q (w 0x1f144e98c4913a1 0x59400f89cd0f7e 0x228c40a8ab102ce 0xbfc0cd85d5115a) (w 0x198c4df401f8c8a 0x14c4e1801f0317 0x12c4e289b902a6 0x41c59a812f01b2)) (q (w 0xf64081895d1422 0x90e39c8756803f 0x90c00f820f1761 0x2c2a00fc3d91422) (w 0x2dc42c4897d041e 0x12c4e28d331386 0x14a121c3d91422 0x2ff401240538942)))) (q (q (q (w 0x228c4528aa91562 0x119426485d906c6 0x198c10789bf1762 0x1d5c32287c5139a) (w 0x1ce40cd89c502a6 0x7c299854513a2 0x2cd4097804b138a 0xf64081895d1422)) (q (w 0x13a44e1401f8486 0x4be70f85d8804b 0x90e2bf8589197d 0xaea1ecc5451c41) (w 0x7c5d5441381b2 0xc243898c14803f 0x17544518b151a4a 0x19343a546b98a7e))) (q (q (w 0x1934232812e9423 0x4fc46c85ec9513 0x16244be8b131616 0x35922f6c9c316e2) (w 0x15046b24b35856a 0x2a7a5d5c95d01da 0x113264ec87d155a 0x32fe25c844d86d2)) (q (w 0x34ce39a865d0eb1 0x14fc23289d1139a 0x31c26edc5d50bb2 0x32fa638c53f0602) (w 0x1ee44e9832b154a 0x31c44e887350eae 0x2b244518ab1162a 0x31c60d48ddb1142)))))) (q (q (q (q (q (w 0x1ee41428d1513a5 0x1cd46998757139a 0x14fc2268c9a997f 0x71448d8cbf13a2) (w 0x3b415a813b12ba 0x228c4268c7101b2 0x7c4e08ddb115a 0x27140d482d9139e)) (q (w 0x31fa226c9b90096 0x2ac44e987850f7e 0x175460a88a30ebe 0x1d6c3ac8737138e) (w 0x37f44824c718a7e 0x271c4e686910f0a 0xc04638866f0cea 0x273c00f89c10a7e))) (q (q (w 0x12c4e281a905b2 0x31c622689bf1372 0x332263fcbb109d1 0x31c44e88cbf8e6a) (w 0xb644e7844d137e 0x45c5d8444d9372 0x90c2c789c309d6 0x2714226857f0b12)) (q (w 0x26e416c89cf0096 0x23642ef813e822f 0x13a439882cf031a 0x113600884eb18ae) (w 0x236409f804f10e9 0xb4c27382a9031a 0x113463f8bb105a2 0x26fc5778874889b)))) (q (q (q (w 0x21fc27088d9027e 0x13644ae888f0372 0x2eaa2efc4971976 0x32f243fc19b0372) (w 0x26fc48d8467036e 0x4fc43a806900c2 0x177c1c8887f11b2 0xaa419087590c8a)) (q (w 0x274c5b887250e5e 0x270c58582d105a6 0x35944e945df889a 0x15040d8832115df) (w 0x3444ae82cf1626 0x13406c887501e6 0x17b446c813f0276 0x2eae3df875a8bdb))) (q (q (w 0x27342ea867516e2 0x119c23588a3137e 0x15046218807162a 0x6e40df895d1236) (w 0x125c2ef85ed0336 0x45c4be844d1386 0x27144dc82d9139e 0x7e00f89c10096)) (q (w 0xd7a08bc46b0dd9 0x19bc63d444d80d2 0x1f8c1b88db88bbf 0x26404d8bb716da) (w 0x6140c1883f008e 0x207458a8ab10d36 0x8d445688a30286 0x7ec2ea80c701ae))))) (q (q (q (q (w 0x33b415f824310ea 0x134186897d1236 0x66c0dc81c50642 0xb3c1688ab9027a) (w 0x1d044e8853f0276 0x26644e587230e4a 0x12c4e289c91376 0x7c4db89b90202)) (q (w 0xa8447f4099938e 0x7c4db8101027a 0x327a04cc9c10132 0x26e348828508d6) (w 0xda42338d531639 0x26c4e68675137e 0x274a04dc6450a7e 0x3464178853f1b9a))) (q (q (w 0x2e6465382c313a2 0x4ec0dc897d0542 0x12c4e289cb036e 0x1d144dc81011382) (w 0x26600f89b70132 0x26448d81c50275 0x26600f89b70202 0x162412184a91385)) (q (w 0x1a6e0df813a8bdb 0x18603081bf027d 0x11944e987bf1399 0x20fe6ed85db0b1e) (w 0x27344e9846511e9 0x27443898d330f72 0x228c58a8d53096a 0x27044df8369107e)))) (q (q (q (w 0x389c0c886450cc6 0x271c39d81b10a82 0x26dc04c895d19b6 0x270402589c5003e) (w 0xda40c58190907f 0x17544518b15096a 0x20fc4e184970b12 0x336c4e381b10a82)) (q (w 0x7c4db809912ba 0x20fe4e0804b138a 0x41458ec0f510e9 0x20fc4be80610d36) (w 0x20fe00f89b71236 0x34cc4e3809b13a1 0x2e7a04dc9c10cd2 0x198c4e389bf06d2))) (q (q (w 0x273423589c119b6 0x27042a081910136 0x1d62638c0d90362 0x26e39d81b10136) (w 0xe441e98ca5137d 0x271c47f873109d2 0xf4e39d813d19b6 0x336c4e383690315)) (q (w 0xf4c4e18497096a 0x11ac2ed88a3162a 0x31c404d89cd0eb2 0x27140d889c10a82) (w 0x1cec04c895d0096 0x26e41f801f136e 0x4140e8806d0279 0x387c3ec418b91b2))))))) (q (q (q (q (q (w 0x2b340d888750bda 0x27144ae897d0316 0x3084082887487a7 0x2dc427387230952) (w 0x20fe65789cb0afe 0x2b246048a9d13a1 0x1f646b288a101b2 0xb3c55c8321107e)) (q (w 0x274c2a082a11396 0x13ac5b8483f995e 0x4fc06c818d1aca 0xc8402680551a52) (w 0x274c16782d1107e 0x20fe2a082a1195e 0x270c1af8cb909d5 0x15fc2c482430bda))) (q (q (w 0x125424b80248bdb 0x34a465c80d9096e 0x35ac51889c6804b 0x4f460481d100f6) (w 0x9443a80f50276 0x17b43ec88a3162a 0xa840d889cb1572 0x25742a0818b12fa)) (q (w 0x273c41f83d3138a 0x270400f89b70136 0x257402589c50362 0xbc470d40258132) (w 0x7d439782bf0c4a 0x13a204cc7451a12 0x62e24a809b875e 0x26e204cc1050131)))) (q (q (q (w 0x272c7064025804a 0x33121e9c01f136e 0x1e4467982510c42 0xb0c15f872b0e62) (w 0x943a3810907a6 0x176a1e9c01f136e 0x4245c0483f9c3e 0x7c4db80250e8e)) (q (w 0xb146948d9a9463 0x2b8c2658731094a 0xf4c518878d1843 0x26dc01287470212) (w 0x187c0fd43d3803e 0x5b4681461f807a 0x54c09d861f0996 0xa8465382c50586))) (q (q (w 0x1f3a0b6c1090e8e 0xa84653816d1a32 0x1d1c084804b1396 0xf4c00f89b7004a) (w 0x1ccc30d81fa82db 0x33ba30dc2c5194e 0x26e23c6cc150e26 0xaf43124c718352)) (q (w 0x180c3c2861b0d1e 0x1d744e38ab10132 0x3054322864b1146 0x90c1788e210baa) (w 0x33e4580897d18e2 0x1d5c4e781090942 0xf4c4e8816d0e8e 0x271400f89b7004a))))) (q (q (q (q (w 0x162465840998096 0x26dc02589c50487 0x32bc4db42bd803e 0x18ea580c01f0c37) (w 0x136436286030722 0x1c4c4e689c7155a 0x2a24322864b1142 0x31c471085d5182a)) (q (w 0x270c15e8b0112fa 0x273c1e989d10132 0x943a3816d0eae 0x12c4e2801f136e) (w 0x31c460a409985e2 0x4ea0b6c75f0b1e 0x246c23385db0336 0x2c9c0b6897d0d36))) (q (q (w 0x274c3af8781120a 0x274408482f10132 0x7c4db802507a6 0x308204cc04b138a) (w 0x943a381090a66 0x28c20b6c01f136e 0x4f204cc16d0132 0x347c43a816d80d2)) (q (w 0x26dc012810915a2 0xaf604c89bf003e 0x5b443a80310279 0xaf439884a5058a) (w 0x4243a38099137e 0x7e00f89b7004a 0x274c4e686c50c75 0x1d7c32286470722)))) (q (q (q (w 0x9660a8e211642 0x18a204cc24316e1 0x1d409b416d99ee 0x191c24489cc8487) (w 0x34240bd89c703a2 0x3c40b082a1023e 0x1f5c1f287ff0ff6 0xd8c06486450fb6)) (q (w 0x2ea425a84b70e96 0x22941c88049162a 0x33bc2ea8b211146 0x125c09189bb1332) (w 0x13fc4e1850b1382 0x7c28a89cf055a 0x1d400e804b138a 0x271404c82430336))) (q (w 0x7c27f89c30096 0x27445cc895c803b 0x74121c53f0a82 0x142c4e0804b138a) (w 0x1d803e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14794586003383372529668),(8,136902553690209),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(14,7416406361533039411333),(15,14496891033),(18,2520212897956173141435543773963477077182611488),(22,9371806272641328963731),(37,15100870809),(40,113260906021007),(41,349848991503896582417714721490458547118212),(48,972864940955279495),(56,62871559003799854209179781),(65,37887217116296876574280036514222243985),(74,1556615),(76,7896021707445729222743),(77,118761685926023),(78,604171565363310549508698611861),(81,62870636662092569238446216),(82,1085485721589112977),(87,113260906135695),(92,54406347918656320662315078),(94,96718234826099057001496593),(96,140203706269855),(139,111225344855152483302244369),(149,63473212966840620113015749998291550242),(151,4464580493531580858400),(162,1105983),(169,136904768659609),(174,119858781192347),(180,837758051981418645),(182,73753035317174659844440212),(197,118761685311571),(200,136904768684213),(239,1315079681447600132),(240,1315106069726666756),(247,1139547611298930920),(252,1148555359906676895),(255,77380661434358717813727397),(277,14794766160564486242338),(283,1711436584051941421),(288,87971199090697),(289,6678478040790626705493),(292,75263048623324056102576276),(310,122057536045215),(316,23958855784),(329,5192928280801425508401058518655121),(331,136905372737689),(332,1080968925809049744),(335,1819486138784964626),(351,103366241058964),(356,8560320698775009263749),(389,117268165960611931365933084),(390,1053946228801650845),(398,76171329507116654844412052),(402,4259615213975922570278424086425014243451830306),(406,14093884496543291498527),(417,38388006895679902000398401),(424,80273342496835),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(435,107599010100150317097787465),(441,11953940561512800755716),(451,4868332964281059952614886513688712),(452,954875284611965060),(453,1026932878649892996),(454,1026937276696404100),(455,1026937276964839556),(459,76473782561672966145056988),(460,1468216364308684806),(461,1468220762757849094),(472,963883583378350214),(492,37783396443450693290033181),(493,72544146368541726703468748),(495,139104932864153),(504,15053020595190753755202),(506,112709740839044),(508,99136086627470547662479430),(509,113809252466820),(511,1121523865665052825),(512,120406322233476),(513,136901815607429),(521,11363865418738468012068),(522,126034501605920164077404172),(526,76473745654672370307825840),(529,9335097462319832473764),(540,14094852773211485626383),(543,124825649582289029129879566),(550,7785431306752970793092),(554,9408979020803512697013),(558,123314603042287727034376258),(561,64079746868077093224218708),(566,2271892346101135253292025345753104),(591,8052963392049551181626759792738308),(598,981902380739747986),(613,990910679573102740),(617,9408979025203170214108),(623,122407650373614628820762655),(624,3481929),(656,124826092304153396034289690),(698,8744765618765524795548),(699,1135030266232471708),(701,9187451443338951557268),(702,139100368904345),(719,309517654545131344502293340220),(722,9335065929974743072916),(727,1013428127752511641),(734,8560320698775009566884),(751,136904567357641),(758,65288562056757527710523423),(759,972877036053045401),(768,222108060508226),(781,140199008133172),(782,2535581006341135180018942040219656),(783,1049447026616762533),(787,1062977070777794724),(790,131401304367238),(792,131407277441202),(795,14093884496542821785631),(835,76171182140357687318487176),(838,122060287959253),(847,13429788193594314162220),(848,2515288693821595319438654726225964),(858,1080994217999302828),(859,1535796199658586172),(860,37782510954692559136620573),(864,1648379043718479918),(865,1648386740299874350),(876,1144046262788145326),(894,9408938480159858057363),(910,1927607717301207090),(948,14905536733288342437946),(953,1535797300311064636),(954,1099002568590942395),(955,14130777965448451899423),(961,12581242475300793319484),(963,1121530463204860057),(964,76473561074627897155887252),(966,309514329740872988338164072470),(970,1153060608667254972),(972,38386973855493775927328800),(979,4612235505416387600413),(1003,14351864145614343290884),(1004,12986944728738130296861),(1005,14499438098204019703812),(1006,14647012050793696116740),(1007,1896066026362781716),(1008,14352044302795457003554),(1009,14942159955973048942596),(1010,15089733908562725355524),(1011,945855437886095507),(1012,1720444882952634419),(1013,4464580490782332067860),(1014,1121530463204745369),(1015,3186971),(1016,3547445),(1017,1711437685778645084),(1018,14499618255385133416482),(1022,3318037),(1025,10293760624173689438274),(1026,3547417),(1027,29319661241973535297241117),(1030,3318043),(1031,3350811),(1032,3416349),(1033,136904768676053),(1034,3547421),(1035,3383583),(1038,3547423),(1040,3252517),(1042,14352044320389790793794),(1043,14499618272979467206722),(1044,14610298719827390726178),(1045,14794766178158820032578),(1046,1153058409375408281),(1047,15089914065743839068194),(1048,3350833),(1049,14942340130748496445506),(1051,3416373),(1052,11400650838089163833364),(1054,1099004215777730733),(1055,4464580493531446640672),(1056,80273342496803),(1062,3547457),(1063,3187015),(1065,3252549),(1067,3252551),(1069,3285353),(1073,127558516547719),(1074,810733700538114069),(1075,3514697),(1077,224307083763778),(1078,1878068121400131634),(1079,14610298737421724516418),(1080,1896082519909613618),(1081,80273342496875),(1082,92368775725188),(1083,1026900988382969956),(1084,900800198816596040),(1087,27917053773140599841179286326030614581),(1088,1482918),(1090,314474553079768617940953825316),(1092,16783410208714565355257269412828520470),(1094,1153061709319389359),(1096,954816452953907229),(1098,954843394345042004),(1103,80273342496832),(1108,1153058410180911319),(1109,1153060604975915181),(1111,1134987379439861884),(1112,1143994578694602878),(1114,126034501659974905484714052),(1115,3449189),(1116,3481957),(1120,1080944183911415920),(1121,307042983687519092713074475052),(1122,4685909893919564873760),(1126,963850593599782998),(1130,4464621031974131597329),(1131,3481969),(1132,118757994471557),(1134,1860053722890649650),(1135,684627416702812184),(1136,1008886589873487968),(1137,810728206269186100),(1138,15705030828),(1141,1148541614534877394),(1142,633901773564526881900697657544),(1146,4686022487208448499743),(1147,7707919833346148010728638538022972),(1148,72846230253995844460683400),(1150,309512818251412942844479176724),(1151,73752887527039391577047177),(1156,3137877),(1157,1117012568181407864),(1171,123709488226505),(1184,5192923329040936262423041348542620),(1202,77380144857964065217847501),(1205,7969898756287098986644),(1218,711649014467035166),(1222,725165861937872926),(1232,77380587633871627382128813),(1246,633901773896676373164203933900),(1260,68916188119892344985149572),(1273,9003042531802073956499),(1286,140203437473964),(1288,206716307120201),(1290,911161652015335430037306875921),(1292,72846082639502610793832584),(1294,9445881516151260184745),(1296,9371972920119111884869),(1298,9002826357370692731013),(1300,1116972980930379896),(1302,8855464075059792781364),(1324,981902380337037398),(1346,972864941223780500),(1348,4464621025928227135520),(1355,5132068674704774976970396268994613),(1356,99517413433477),(1357,1556661),(1358,1720444885033271358),(1359,1540282755446382614),(1360,2535603289564073879868234038550560),(1361,37783101282034714451451940),(1362,1720444882952806462),(1363,14020088513050473963612),(1364,3416421),(1365,9408812373322977894598),(1366,3383639),(1367,2810185),(1368,3416445),(1369,1715924790516776992),(1370,4219177000816275458383814962774080),(1371,131404391661743),(1372,1482927),(1373,77380661434354322854609053),(1374,130857454428326),(1375,1153061708313116883),(1376,1026930674324349033),(1377,9445881522748330311893),(1378,1531274456680013844),(1379,12544348966810663755796),(1380,3383679),(1381,3137917),(1382,1482887),(1383,136901815607460),(1384,7969952822025367494789),(1385,8744567407048492089396),(1386,1013428674085724296),(1387,977365239832674376),(1388,977347095474798616),(1389,977365239832772680),(1390,977347096280104984),(1391,8006697660041149349940),(1392,4686036011203080994878),(1393,8117540287063797440665),(1394,118761685852307),(1395,3468402264857574031380),(1396,12580972226334580670496),(1397,1157562001888608320),(1398,9187383865151929393300),(1399,5152148016500643703373481937993748),(1400,9445881522748867182780),(1401,8449599696438547349637),(1402,1589840495839526974),(1403,1724931989905735712),(1404,28412966877263664068984852),(1405,1153058409375531221),(1406,9150598458997050638366),(1407,9408979012007419617453),(1409,65288635654557348558962718),(1410,240188780329896536974230421536),(1411,1157494381789249600),(1412,1153061709118578878),(1413,17114120351),(1414,17114144927),(1415,1153058408301666473),(1416,13134550210373355077668),(1417,17114218655),(1418,3416405),(1419,2892117),(1420,977365237416656960),(1421,73753182891143743537709225),(1422,6678478043542895771780),(1423,1535780805421957152),(1424,29319919527919614859722784),(1425,127558517047465),(1426,1044959372793946281),(1427,3514721),(1428,6567608391626700038167),(1429,118761685926089),(1430,1720444885033402462),(1431,12080971897),(1432,3449173),(1433,1866192158128120523177374324523020),(1434,2576106208444534852308036787544096),(1435,1121523865061351622),(1436,92369245610036),(1437,9298240002412830990441),(1438,73752592536779443454714057),(1439,977365238221963328),(1440,9371923354684687646792),(1441,9445881522748867313852),(1442,999917878962102407),(1443,9408979022453115945148),(1444,14462382474972792766470),(1445,1153058409979486409),(1446,689132662241525788),(1447,8006697660043565269044),(1448,8117540287063462060180),(1449,8191070527389791625358),(1450,77380144799410672119652512),(1451,8006589573650897764380),(1452,4103816276144165912669568846023497614201585696),(1453,756688860037677108),(1454,26125523834744210752942738446213621525698821931025),(1455,136905640345652),(1456,1121530462131003561),(1457,9445872508951536042172),(1458,972894629648343176),(1459,139104663568468),(1460,139104663273524),(1461,9371635122109512581172),(1462,2150158270771006118241827568320546),(1463,140754200305877),(1464,1144031964371361887),(1465,1121523864994128007),(1466,115465033918152339079348286),(1467,12752068743),(1468,1556627),(1469,9445872513898734067869),(1470,7969709598505209856136),(1471,2007206),(1472,134153036538004),(1473,8560262140434176327816),(1474,1053947328648847525),(1475,9445872508950931939516),(1476,9445872508949925167261),(1477,2793781),(1478,977365239832690760),(1479,2924885),(1480,257522057164249056065618214932),(1481,8855464059666629992472),(1482,110514274640004),(1483,130857454583977),(1484,139100368904340),(1485,12752117929),(1486,140203437580460),(1487,29319845709414273399390228),(1488,3514709),(1489,1148557009912496360),(1490,725165861937872960),(1491,77380587633871627650638044),(1492,3449209),(1493,1148554810352271576),(1494,8302007697010741903496),(1495,1720444882952871998),(1496,1728678),(1497,9335052421375286984858),(1498,77380587521269540660576461),(1499,14905446625006743552034),(1500,1148557008301629628),(1501,1044931881915711623),(1502,810733703222796349),(1503,77077876482516023896047752),(1504,9408920469057131643016),(1505,9408920452014701412488),(1506,9445872513899808129203),(1507,22885113960),(1508,4464580486933705687060),(1509,8892375573760652378248),(1510,77380587593332631719485609),(1511,1153061708782878910),(1512,77380144857947019029061768),(1513,25569468520),(1514,136904768684245),(1515,7969952819276588228756),(1516,136905574195425),(1517,139650795937950),(1518,1153061709319880894),(1519,1148554810553540824),(1520,37783433305411991298629661),(1521,127558718374054),(1522,2535581005434108737882547498123296),(1523,7969714102104837128325),(1524,136904567210150),(1525,14228447316),(1526,9335151503865355395219),(1527,1053944578930188455),(1528,1126034062429560979),(1529,136904768659657),(1530,277332120402534598015944507438),(1531,12101951378660031799366),(1532,3449175),(1533,38388006850641155605127190),(1534,3449161),(1535,257520848090832965900827885576),(1536,257520848090832965900962103304),(1537,1153061709319880926),(1538,2150145892881844370974053398265860),(1539,5111771407403575510474127448834244),(1540,1139539360733315220),(1541,16443228326),(1542,1139539361270243502),(1543,309521886228262385869476298788),(1544,1368128),(1545,1148549312323993772),(1546,37783433305411993916112928),(1547,2150183033198643116711202311913476),(1548,13134635782615975370788),(1549,12581147876616525348872),(1550,12618144956902162448454),(1551,14056905430107817787460),(1553,1589821251701588036),(1554,1139531116677685405),(1555,76473561146694288360972484),(1556,9335097462319832735908),(1557,2924873),(1558,1139539361270186141),(1559,1589840495638200382),(1560,13134568226422340083780),(1561,841876607301413200737071677508),(1562,1860038328989663254),(1563,1126034062429536443),(1564,3121495),(1565,3514711),(1566,139100368904339),(1567,128654874362028),(1568,139100368904325),(1569,12544222866021097578525),(1570,7748434239113395339411),(1571,140754200363189),(1572,1711437685778513980),(1573,77380144799411771899838671),(1574,140754468937960),(1575,1026930671908069440),(1576,1535780805556273184),(1577,1013430327178879174),(1578,12987016787981905764384),(1579,118761685827731),(1580,9445818464106941382829),(1581,12618144956902162473030),(1582,8412616116498780954676),(1583,8191210155471317229725),(1584,5192920853161189796119410466488524),(1585,140204578291884),(1586,14020088513050473627693),(1587,12987016787982039646225),(1588,12544240884268099321929),(1589,85768416796697),(1590,3121493),(1591,102767107283311600119464000),(1593,9187541525778134745284),(1594,881516070503235676836121051156),(1595,115460754593322397109829694),(1596,99136086640987943144570948),(1597,136904768790744),(1598,140754200363237),(1599,118761685827750),(1600,14020088513049064480837),(1601,39881383643390443131807643919503704200),(1602,77380661380305079072653519),(1603,851279847052804124),(1604,8855337936885488721989),(1605,1026937276696404133),(1606,37783433251362199170162708),(1607,134153036538020),(1608,9003065074541974093991),(1609,1711436584052219964),(1610,37783433354950489835978772),(1611,13423140936),(1612,940942028867007175288410374204),(1613,15385147558010427047996),(1614,1535779155819012118),(1615,279807093712985204193264795680),(1616,12544222866021097775172),(1617,6641476447009623318580),(1618,279804977834523939713378205728),(1619,1098977826827509908),(1620,117108659953811),(1621,102767107283307751627292692),(1622,38388006841633956014825492),(1623,17114243231),(1625,99517077635102),(1626,38388006850642804537008153),(1627,1927610466885681214),(1628,13356122247),(1629,38386973832974677473402909),(1631,139104932790473),(1632,99515734925349),(1633,1144046262788087982),(1635,130857454837926),(1636,136905573990601),(1637,136905574064329),(1638,448172077617751112405662474313),(1639,77380587521266241387438240),(1640,12581165904211053658180),(1641,14020088513050473963580),(1642,130857051668551),(1643,1720480069539831902),(1644,1049457474863251634),(1645,16711983320),(1646,136905372737752),(1647,348491185633614272747359012979740235178194),(1648,12752142511),(1649,4612231011163079073852),(1650,4686036011203080978492),(1651,3088727),(1652,4464580491881843695638),(1653,75564874335441879278280861),(1655,29319919527919614859411478),(1656,23019331688),(1657,7969952822025031950489),(1658,124807187701924),(1659,124806717800596),(1661,73752924623199418436657316),(1662,3671532123897548677950913399717917),(1663,1458311),(1664,5030552625516973389041000359534712),(1666,38388006873161902521286687),(1667,14020088513048594579485),(1668,1031423832416747653),(1669,37783396443445195127889940),(1670,27918278760),(1671,38388006850642804872568861),(1672,15975173135897138167840),(1673,14130498728526183006240),(1674,96718751334932020552007711),(1675,5192928284428276727195795363373266),(1676,140203437498540),(1677,1144048461475651732),(1678,9445881522748195840181),(1680,6494006103054195196039),(1681,76473561115161943271424148),(1682,12544348966810663952413),(1683,130857454837958),(1685,73752444949314401467441285),(1686,314474552120375782775898505247),(1687,136905372737737),(1688,14093884498192089227295),(1689,139104932995288),(1690,77380661348778229326250143),(1691,9298185943824139460677),(1692,972895731106521223),(1693,8412616116501197168692),(1694,1148550411835482248),(1695,1148550408144494758),(1696,8855337954475728445489),(1697,130857454813353),(1698,140203907629225),(1699,140203907653801),(1700,564567155771003225575670390932),(1701,126035128867289459990429732),(1702,12544200348022021005337),(1703,99136086640987943144554504),(1704,13134824931601100324932),(1706,140754200223957),(1707,1153061709319749822),(1708,633901773675243375687850434728),(1709,1720444883154198590),(1710,75564874335441879479607453),(1711,968371786755506323),(1712,1531277205727518788),(1713,12987079838376621940768),(1714,314466089898014508338383159316),(1715,77078171589914098054824056),(1716,9445872510600199241915),(1718,65289669037080275546341511),(1719,76473561074627897156280521),(1720,9150589481488032718968),(1721,119860593524800),(1722,134153036537893),(1723,13135216812939207835715),(1724,12987070831176964505632),(1725,208924121587772),(1726,14020097521898996146236),(1727,186923151433795),(1728,307042983687532610109160570929),(1729,999917878962176201),(1730,122060220833993),(1731,1153061709319749791),(1732,1603340298196131876),(1733,126035128849273411609469005),(1734,9445881516150992011440),(1735,389329884951174371177438968872876080513038),(1736,13134550210374026240036),(1737,210015244607582),(1738,1157565308946219072),(1739,1157494381789184064),(1740,107598235323386772811522116),(1741,108312969494662),(1742,8634103167071704154212),(1743,77078319285482020820205758),(1744,14430150857),(1745,3088713),(1746,1148550411701502118),(1747,1720480069539807326),(1748,13134824933800324931652),(1749,126034354072506568654069837),(1750,1603340298196131908),(1751,9445881522748665872591),(1752,1148557009375109293),(1753,70730204196258027646017668),(1754,1837530228068040750),(1755,132506722255023),(1756,1531274456948449348),(1757,9335169515514481582200),(1758,9335151509363249086651),(1759,9150670547930928717944),(1760,604183655912936430039030988932),(1761,76473561128653497948242077),(1762,9187505472788638302376),(1763,1085495066834100390),(1764,5192923331761572853468054506873006),(1765,38388006895683750760775712),(1767,9372067511108141121694),(1768,1148554810352189537),(1769,122408425186410819356295234),(1770,119688342092277903713206338),(1771,9187577547977144311956),(1772,9408979025203170214076),(1774,8855446076609772716231),(1775,12987070831177568526368),(1776,314474552489441282384118153236),(1777,12987070831177568092189),(1778,122060220809287),(1779,1032479775865302696979031826500),(1780,959366236432547868),(1781,8855419053362740494448),(1782,7859209291241918349444),(1783,574473094970082794893887996036),(1784,8560262142083443769477),(1785,4706083593994918287299230752620676),(1786,73752444949314404689027219),(1787,1589821251701587988),(1788,29319919527918515347783700),(1789,1860056473280561214),(1791,118211661054084),(1792,38387896273767753061204000),(1793,9445881522748665798861),(1794,9445881521099398045855),(1795,77078356174458872298643624),(1796,11946811551),(1797,73753109032085114106265757),(1798,139103925936309),(1799,53198639737299335484866695),(1800,1144046262788169902),(1801,186931204554819),(1802,1067478469435760772),(1803,12986944721041146249247),(1804,104465551450281),(1806,9408825884671951388870),(1807,23690420328),(1808,4464580493531580956704),(1809,1148554810150944994),(1810,14020088513050138124341),(1811,1153058410180829337),(1812,12986944728738130567197),(1813,77379554463060768935116959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550303,get4 s2550303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c28582431381 0x4da121c04b138a 0x21441b942bd80d2 0x2acc3c243d38fae) (w 0x28c631687b68d37 0x191c1b983ed0731 0x5840e88489139a 0x214408f80f102f6)) (q (w 0xf943ff88590ff6 0x32432287db0fae 0x12dc3a583630052 0x12458a8ba9096a) (w 0x2c8445188a50722 0x26ec4cc8cef0baa 0x66c24b83b3138a 0x26604c89c29567))) (q (q (w 0x270409181351565 0x270c28a89cf0a16 0xc14012413589fe 0x1c843a289d1138e) (w 0x346455c8ca71812 0x346a012c2a11396 0x274c69889d10e82 0x1fec08f80f1004a)) (q (w 0xa43ed87d70ffe 0x2c5456484b5096e 0x2c8445188a10092 0x246c0db8cef0baa) (w 0x4dc43a807b018e 0x26e404c8135057a 0x26644e5801d0486 0x270424b81231376)))) (q (q (q (w 0xab427f89c30a16 0x271400f8515139e 0x2642ea401d8096 0x12dc58a88a30362) (w 0x2714080895d0a82 0x13fc4e184970096 0x7406c850b1382 0x1e5a00ec9b9003e)) (q (w 0xa9c16740258d5e 0x1afc3b38b6c826b 0x13643d287a3086e 0x2cba121caad1592) (w 0x7c28a89cf003a 0x2ae0558196803b 0x26da15ece1f0ba1 0x1cac5184ab39536))) (q (q (w 0x18e631c84ec9463 0x1d5215ec5890579 0x2af41664b018cba 0x2ea639582ce965f) (w 0x12e41e180d90481 0x271c4e6836908ca 0x2c545fe86570cba 0x19143d1890d121e)) (q (w 0x1d743b5875513a6 0x22d2604c4970e6a 0x191432b89c706d2 0x8ca610c8a30eaa) (w 0x27344be86ab066e 0x17442ea84650352 0x26fc02589c51396 0x14cc61089b9003a))))) (q (q (q (q (w 0x30243c887930d1e 0x143439a89c31382 0x7c02589c50a02 0x3026190801d137e) (w 0x2ae44e981ff0465 0x25742a081b11aca 0xb0c06c810116b6 0x26dc1508741191e)) (q (w 0x272c60489cf05b2 0xc844dc804b138a 0x6a42998d6483ff 0x274c3c980d916b6) (w 0xccc3a082c312fa 0x271416c89b70662 0xbb419089b90096 0xcc44be42e985d2))) (q (q (w 0x12c4e285d50352 0x1a3c2998c211372 0x1cd44e087910f26 0xbb417489cf0a1a) (w 0x744df801f03fe 0x119458089cc83ff 0x1a3c2998c210ba2 0xba639a87910f26)) (q (w 0x271428689c11752 0x744df801f0096 0xb645594ba983fe 0x26e40ff8ba9139e) (w 0xa843a082c283ff 0x302616c89b71753 0x1dac4e9887f067d 0x9ac19082e90ede)))) (q (q (q (w 0xb0c16782d1136e 0x1cac174487f8e6a 0x273c28689c110fe 0x27140ff81311812) (w 0x744df801f0096 0x22d446941ff9372 0x11944e386e506d2 0x1bbc11989cd0d5e)) (q (w 0xcf429986450d76 0x1d543d7868f066a 0x37643d9897d0f26 0x2dc44e085890ed6) (w 0x140428687351386 0x1e4a174c57f1396 0x1ca425387910aea 0x1d0443a8cb909da))) (q (q (w 0x42408282a10132 0x30244db810101ea 0x15fc17489cf05b2 0x7c02589c503fe) (w 0x7fe4dc801d137e 0x273c16c8b391811 0x100c58e42e99372 0x1bbe0d888068aeb)) (q (w 0x257407980ff10e9 0x15d62ba89b70dde 0x2c9c4be81a90bb1 0x1e94229891116a6) (w 0x1cb431d86bb0db2 0x274c4dc802d01ae 0x1b448d402d8642 0x201e0cd81b7026e)))))) (q (q (q (q (q (w 0x21fe25c82b70c25 0x180c4e383690c92 0x1e9438886bb0c76 0x2c545548ac90f46) (w 0x201c2ec88a31142 0x1bbc4ae802d10ea 0x83c2ba82c3136e 0xb44190826b0022)) (q (w 0x125c5b889b9059e 0x270c4e9850d1382 0x2734232801f0a02 0x12c4e2801d137e) (w 0x25f40dc8196805b 0x1e9436c832b08a6 0x18fc35d82cb04de 0x2b2462d83910c76))) (q (q (w 0x257439789d3155a 0x119415089b70dde 0x4431e4807939a 0x1ba435d88b58c76) (w 0xd3429987970d1e 0x228446885d90ba2 0xb4395872f100e 0x2dc43a887351372)) (q (w 0x270c3dc850d1382 0x2734232801f0a02 0x26fc0ff82e90f8a 0xb602589c5003a) (w 0x8b41a6c33711c9 0x22d422786d90b86 0x2c54554887e8b87 0x1640cd8136900f)))) (q (q (q (w 0x218445183c30bb2 0x15d416189b7100e 0x271c10783690c92 0x1cbc2ff860305a2) (w 0x125c232802d0b86 0x270c4e08b71139a 0x1ee439a87510f8a 0x7fc17485010a1a)) (q (w 0x7c02589c51396 0xb64dc801d137e 0x7fe0d485890bb1 0x271c1b48649100d) (w 0x25f40ff88a30c06 0x1bbc4ae8c2d1c12 0x11944dc802d1396 0x12c4e2801d137e))) (q (q (w 0x271a174c5ff0e5e 0x228c58a8c690c06 0x25742a081b10bb6 0xb417489b7062e) (w 0x744df84651372 0x1eca174c04b138a 0x1dac3dc897d067a 0x13542bf8b710b12)) (q (w 0x274c1c88c5a8aeb 0x22d4369826f0c7e 0x30344508aad0cae 0x310c0d889b70bb6) (w 0x22d22e1c9cb0a82 0x272c472865704e6 0x30b418c804b138a 0xb44e585c312ba))))) (q (q (q (q (w 0x135400f84af0a2e 0x744df84651372 0xba6174804b138a 0xcdc4e988f512f9) (w 0x201c38888e50672 0xc5c6168319136e 0x1924634854112ba 0x2c5417489c706d2)) (q (w 0x11944dc802d1396 0x12c4e2801d137e 0x30b418c834c85d3 0x272c2e8854112ba) (w 0x228c0ff897d005a 0x744df846505d2 0xba602589c51372 0x30b44db86ef12b9))) (q (q (w 0x11941748575181a 0x26e44df89c51396 0x742578517005a 0xba626a801f0096) (w 0xba44e687c51601 0x12c25785170e6a 0xba626a801d003e 0x26da1a6c8e70e95)) (q (w 0x15d64e782d91c1a 0xba42e1c9c10a1a 0xb44dc801f1396 0x21fe2998e2085d3) (w 0x272c17484970b85 0xba601689b9003e 0xba44e185010ae9 0x26e400f89cb005a)))) (q (q (q (w 0xba63018624805b 0x191432589c70e8a 0x8cc67e8255049a 0xbc418682e112ba) (w 0x27416145759396 0x192c666409d8542 0x15d404e8745138e 0x382c18e409d8a7e)) (q (w 0x2744e08b5b0e8e 0x272c55c8a9b05a2 0xb644db82a113a2 0xb400e89bf139e) (w 0x27602589c51372 0x15d63df86690ea9 0x170e07f806d026d 0x83c3db862d10ea))) (q (q (w 0xb4c39582a9032e 0x257419d8b130372 0x11942c4897d0dde 0x15fc5b88dd1139a) (w 0x14044e1850d1382 0x26fc4dc809d003e 0x234602589c5003a 0x1a3c32b860318e5)) (q (w 0x31a43c28363138e 0x2c0658a8ab11936 0x14044688099136d 0x7c02589c5013a) (w 0x8cc36989d28133 0x195c0f88a9d116a 0x1cbc1518c69138e 0xb0c15f8b151592))))))) (q (q (q (q (q (q (w 0x175408088a31142 0xd04182834912ba 0x14fc24b89cb05e2 0x14044e1850d1382) (w 0x26e401689d1003e 0x12c4e2801d137e 0xd0604e873b0132 0x1d543df8a9d13a5)) (q (w 0x11941a289cd0cba 0x228c48685d10baa 0x125c39d83411602 0x270c28689c10a7e) (w 0x274404e801f0a02 0x744df89b9005a 0xd0604c804b138a 0x274c36287bf0525))) (q (q (w 0x27344be865d153a 0x11940d483451236 0x17442ea845708ce 0xc0458088a3121a) (w 0x14fc04c8341136e 0x14344e189c1092e 0xb44e8809d0a02 0x7c00e89bf1372)) (q (w 0x764e5804b138a 0x15144ae8ab91c15 0x377c4e085d5003f 0xa840da89cb1146) (w 0x273c16b89b70e76 0xb600e893905ba 0x7a025c273156d 0x26dc39d82a11396)))) (q (q (q (w 0x24e416e89cf05ae 0x2ae44db401f803a 0x26600e893905ae 0x1a444e687bf1611) (w 0xb9c624878513a6 0xc746848233138e 0x1de42018111194e 0xa84705895d060a)) (q (w 0x246a04ec73b1396 0x61c690812d0162 0x2c4c4be81cf0232 0xd3c54e827713a6) (w 0x2134402881d1592 0x171c2ea88ad1142 0x3f443a832105a2 0x59c0428ab1013a))) (q (q (w 0x1de454d831d01b2 0x382c4ae8305036a 0x1cec4e582a10132 0xb744e782d7136e) (w 0x204400f801d1272 0x12842744085805a 0x2144e184f30163 0xc7407e88751972)) (q (w 0x264705809d1536 0x1cec15089cb003e 0xb744e782d7136e 0x2ac43bc801d1272) (w 0x2b344db401f805a 0x7449c808585ae 0x257407c88748133 0xbc41828403013b))))) (q (q (q (q (w 0x36425b87130f02 0xb0c186831c839f 0x26454d8ab9039e 0x2ac400f89c10a7e) (w 0x272c3bc802d162a 0xb5c4db873b0542 0x7449c82dd139e 0xa8470682c2803f)) (q (w 0x7c4e889cb0e76 0xb5c4db82dd139e 0x21d2016c01d1272 0x100a149c11101fa) (w 0xb744e789cb1c1a 0xb5c4db801f13a2 0x2bba173c01d1272 0xd063318c470f72))) (q (q (w 0x271c0f886031921 0x12f41a089bf06d2 0x2b3c2ea88a3162a 0x25741908c0d0a82) (w 0x34c54d8ab905a2 0x2704173887501f2 0x272c01680d90526 0x26dc39d82a1036a)) (q (w 0x24e416e89cf05ae 0x7e00f89d1003a 0x7a016c20f17d1 0x1c4c61a401f8132) (w 0x2662ec88f51142 0x387a173c3691a99 0x195c3aa43418c8e 0x1752468c7371023)))) (q (q (q (w 0x180c45a4ab7985e 0x10e421f4aef8cae 0x2b2455686bd0726 0x1e7c35d8aee8873) (w 0x2fca21fc8a11592 0xd8c2644b098cc6 0x2ce625084c8963b 0x19bc5adc4fd0eb1)) (q (w 0x7e00f89b897d3 0x273c00f857f1ba1 0x7449c89b905ba 0x73c0208c049813) (w 0xdac58a8ab1096e 0x31545cf88a306ca 0x27244dd89990a7e 0x73e06c8465036a))) (q (q (w 0x347470381f1159d 0x272c65381cf13a2 0x163460489cd0542 0x13f44df8d551382) (w 0x1d5c00f85891386 0x273c16b89b70e76 0x7449c89b905ba 0x1ecc0258c629843)) (q (w 0x1ed2617cb9d0f6a 0x30844be833b0c62 0x15fc4e58c47185e 0xb5c4db82a1003e) (w 0x24e44dc82dd139e 0xb5c30d4631803a 0x186e00e89391372 0x2c02610c4fd1991)))))) (q (q (q (q (q (w 0x228c1788ab11926 0x14fc0e78c550586 0x30244e682a1036a 0x163431887b913a2) (w 0x16244e18c21137e 0x1cec00f861b12fa 0xb744e782d7136e 0x2c0600e89391372)) (q (w 0x133c1628ca70c3d 0x204c27984a10526 0x273c39d8b011382 0xb5c4db82a105ba) (w 0x270c00e89391372 0x7c30d897d0b12 0x27040e789be8c3f 0x17b465384f309fa))) (q (q (w 0x187c0078a9b173a 0x25f42c4858d1386 0x18c43dc89d10c36 0x7c4e58c09139a) (w 0xb5c4db82a10e76 0x24e44dc82dd139e 0x1dcc56341cf803a 0x30344ae89d10a8a)) (q (w 0x21d42018a9905e2 0x44276849501a6 0x8cc56682931382 0x2a6c16880d90662) (w 0x163c4be8d1b1572 0xa840e789d316e2 0xb744db89cf0e76 0x24e44e589b905ae)))) (q (q (q (w 0x7e00f857f003a 0x34e28183790991 0x13720e7ccd10971 0x2ab427083bf0252) (w 0x125c25c887d1106 0x38c18b895c8bdb 0x218458a84b91866 0xda430e83c313a2)) (q (w 0x195c4e689c708d2 0x125c623864517b2 0x2dbc4e088a91386 0x1d5c28789bf00ba) (w 0x271416b89b70e76 0x26e416e89cf003e 0x20f230dc01d1272 0x1d94121461f8626))) (q (q (w 0xf0c26b84610f46 0x2b242708235077e 0x21f4441823313a6 0x12e419083310676) (w 0x4a454d8ab912fa 0x26644e58119024e 0x125c32289c91376 0x2f644e688a91386)) (q (w 0x311c32b89c706d2 0x1cec3ab850f137e 0x2dbc4e082d7136e 0xb744e7801f138a) (w 0x49e00e89391372 0x27443478c0d0f21 0x1d74388875f0c1e 0x22e411686451396))))) (q (q (q (q (w 0x329c06c84b91106 0x143c4df83690542 0x1d5c6238657138e 0x1cec45489c3092e) (w 0x2dbc4e082d7136e 0xb744e7801f138a 0x4a600e89391372 0x7644e88c0d159d)) (q (w 0x272c30786130d22 0x8b45ec89cd0c8a 0x36425c88831172 0x26fc1b482a1194e) (w 0x311c32b89c70a1e 0x22a44e184970eae 0x270416b89b70e76 0x273c00f89c516de))) (q (q (w 0x7449c89b905ba 0x35642f280828487 0x272c60688ab191e 0x271439d87570a1e) (w 0x195c30d891b003e 0x273c16b89b7188e 0x7449c89b905ba 0xbc46ba4083845a)) (q (w 0x27443488cd30c2e 0xcec4e981290106 0x186c48d86450386 0x220c45c8bd9139a) (w 0x36425c8ba1120a 0x26fc1b482a1194e 0x311c32b89c70a1e 0x22a44e184970eae)))) (q (q (q (w 0x270416b89b70e76 0x273c00f89c516de 0x7449c89b905ba 0x334c1a386ec8107) (w 0x4b44e883b90d22 0x25f46e781a11c0e 0x27344e582d10106 0x221c402812717b2)) (q (w 0x2e84482888311ae 0x17b438884970972 0x22a44e186450486 0x311c32b89c706d2) (w 0x3643ab850f137e 0x26dc39d82a1194e 0x27145b789c105ae 0x26e416e89cf003e))) (q (q (w 0x2572041c01d1272 0x2fec44489d11b86 0xcdc4be81a10b32 0x2e7417089d30466) (w 0x272c19080831b8a 0x270445489c3092e 0x1d5c28789bf16de 0x271c00f89c50e76)) (q (w 0xb5c4db8c470cae 0x24e44dc82dd139e 0xa841678127003a 0x24e44dc82d7136e) (w 0xb5c5594083803a 0x49e00e89391372 0x346a094c10b1a11 0x272c094887501f2)))))))) (q (q (q (q (q (q (q (w 0x1cec04187c10542 0xb744e782d7136e 0x271400e89391372 0x13e466d4129803e) (w 0xa4c4e08cb51386 0x4a44ae831d060a 0xb5c4db873b0542 0x1f1c4e887c113a6)) (q (w 0x26e416e89cf0106 0x7c4e2801d1272 0x32e40164127824e 0xb5c4db82a1024e) (w 0x24e44dc82dd139e 0x2144dc402d803a 0xb0a042c01d1272 0xbc41828403013a))) (q (q (w 0xb5c4db873b0542 0x273c04187c713a2 0x7449c89b905ba 0x276042801f138a) (w 0x1924093cc310971 0x332c4e089bf06d2 0x22dc68d80d90526 0x2743bf89011662)) (q (w 0xb44e38691010a 0x274c4e689d10ebe 0x20c3e087cb0f8e 0xb744db89cf0e76) (w 0x7c4e289b905ae 0x764e5801d1272 0x35da00fc3690979 0xb650d864704f2)))) (q (q (q (w 0x74041c20905a1 0x1cca04ec2a1010b 0xec26641298c06 0x1cc5f3412d8992) (w 0xa4e29f8d7e8487 0xafc16182a51b35 0x12e4507431d89a2 0x288c33b89ba8773)) (q (w 0x11862c38e288807 0x2b8a2f6c54b1afd 0x193463c461b8a0e 0x18ea318c35306aa) (w 0xafa3b9c6d1073e 0x1b143d7480583d6 0x22a603f89ba907b 0xd42455cda3077d))) (q (q (w 0x27ca48dc0190026 0x9440fb49cd8e8a 0x2a6603f813c83ef 0x282a559c379099d) (w 0x15bc3cb4acd9656 0x37c46f94acf8e7e 0x2c0639f8d2295c7 0x284c43e8aad18b5)) (q (w 0xd5c1aa8501096a 0x1b843d24be786a6 0x30c623c85fa9813 0x30ce273844909d1) (w 0x4da61ac4f309cd 0x31ce0df8c7180f2 0x3246266841f099d 0x288a555c3a91555))))) (q (q (q (q (w 0x6a42ea4c939aee 0x22a6454813c9963 0x334a65ac6651375 0xffc50d89d70602) (w 0x26ea1ffc51319b6 0xd5463c4cbd8ce2 0x128461a4c7986a6 0x14fc34886b6986b)) (q (w 0x283c50d83010526 0x1cec39c873713ae 0x35da662c7351456 0x288c44186491172) (w 0x28ac50d86c50526 0x1c8439a87371c46 0x30ac6bb4cc98eaa 0xd5450d86490776))) (q (q (w 0x19ec5f94c2b86a6 0x33b628a8b60999b 0x33e643388f10e95 0x2aca318c6310c9a) (w 0x1cfc6b74ab38e86 0x1cfc081878899fb 0x340e25084f50f13 0x2e9a684c47307d5)) (q (w 0x82c31f4ba78e7a 0x133268fc3a70c06 0x5c48d4d21894a 0x1294559491b943e) (w 0x353630186289a53 0x354e2d085a71235 0x35662d187710a61 0x35ae22184450f69)))) (q (q (q (w 0x2372181c30318c9 0x11a43754c658ebe 0x3dc1a84d6f850a 0x1f2c33b875a9aeb) (w 0x17be2f789629b47 0x35d257bcaf70f49 0x1fc47f4d75820e 0x1ce40818dd691ff)) (q (w 0x19c03983509b87 0x373610582229b8b 0x14fc6e7cbc70969 0x23a4325874a9bb3) (w 0x2ce61bc8b389bb7 0x354c6f9c4a709cd 0x4241dc4d539236 0xb4c1538b848773))) (q (q (w 0x824111822505a2 0x188a6feca1f1376 0x3d44f94e078e5a 0x26ec4eb8dc50e8a) (w 0xaa416849f385b2 0x26ec1048dc51c13 0x382e15480829b8b 0x1cb431481f70c45)) (q (w 0x12141f541f78e46 0x28bc65789829c1b 0x88a70dc5870b12 0xb644eb4e298412) (w 0xd5c06c83b89c5b 0x3dc69443b986a6 0x38be034813e9a53 0x285a718c65b1375)))))) (q (q (q (q (q (w 0x144450546318c62 0x38d610489ba9c67 0x38c46fecdc51bf9 0x38de16c89f09c63) (w 0x134c5174e3993ae 0x183c60e85330d1e 0x2aa4556873518d2 0x218442f8c2b162a)) (q (w 0xd543248c7908ca 0x286c1ac835306ae 0x1cd43dc875689a7 0x35dc5c782929857) (w 0x282c65f8b8f9456 0x33144f84cbf89a6 0x145465f86450eb2 0x54a65fc4d31416))) (q (q (w 0x38c465f8a0f196a 0x260c71a8b0a998b 0x307426c8a2f0b12 0x191c3a588e7155a) (w 0xd5c1aa8cc5144e 0x302662ce311436 0x162451789830d8a 0xb42060c57f0b0e)) (q (w 0xa441458233054e 0x26ec104807f044a 0x1d2c322864b1416 0x30426c8aad11ce) (w 0x288c1ab8a1f06aa 0x38ee28687568183 0x2e45174e3d8e72 0x1d6c0c88a2b0f7e)))) (q (q (q (w 0x54c50783551a66 0x1cd40f740b98cba 0x28bc3df8cc883df 0x7bc515853f17ce) (w 0x283c05c85151416 0x304513865d02a6 0x38c450d8cc51446 0x128427a8b2a97cf)) (q (w 0x258a662cbe71426 0x28ac48d83d90ada 0x4ec39f85230336 0x11242bf84cf0996) (w 0x13d425084e709d2 0x282c3258be71426 0xf667188a1b198a 0x4fc264819b10fd))) (q (q (w 0x35d465c804f0e4a 0x3314505864b07b2 0x128427384e90afe 0x286c5f38a1309ea) (w 0x192c56643d99c62 0x258c5cc8e389237 0xa4c2a080d91456 0x246c5e38e130972)) (q (w 0x246e507835306ae 0x1a3c3cb8c2d12c5 0x183c29985411456 0x2c545548e130526) (w 0x283c1ac8353143e 0x38d45d84acd9a1a 0x201c474491b9236 0xa844eb874b100f))))) (q (q (q (q (w 0xd4c1ab8e3505a2 0x33163258a0f06b2 0x2b364dd82011599 0x246c27f8cc51415) (w 0x286c5f38a1307b2 0x32d43ac43d99c62 0xb3c662c725196b 0x140465a4cc98a02)) (q (w 0x2f9c50983d9144e 0x1c8c00884e8996b 0x284c1ec8a270a02 0xb4265accb517ce) (w 0x289c2808cb5198a 0xf665f38a1307b2 0x1d6c2f18dc5027d 0x285c289872309ce))) (q (q (w 0x1c8c3928cd907b2 0x2f9e1ec8a170a26 0x275c4b181011a35 0x240c6698301060a) (w 0x27c43af8d771172 0x1f2c3228a2f1446 0x2f9c3ab875917be 0x144c7188a1b143e)) (q (w 0xf6450b83df1456 0x7042f789d697cf 0x334c4c18301060a 0x22e456489031a62) (w 0x27c43af8d771166 0x1f2c3228a2f1446 0x286c3ab875917be 0xf7c51585131c62)))) (q (q (q (w 0x2f9c50983d9142e 0xd4c1ab84b88bdf 0x19146bb8402996b 0x4ec0e389628807) (w 0x32d406c80ed198b 0x100c45d8ba10a26 0x38c41ec8a1707be 0x1ce4507873b13ae)) (q (w 0x1fc50544038bde 0x260c32489bb15aa 0x2b2445b8d311aee 0x1d7c66988fb1202) (w 0x27c45118a2f0602 0x100c3ad87cb0f82 0x284c2f7873b13ae 0x144c1ef8a2b17ce))) (q (q (w 0xf6450b8e311436 0x121403f83ea8807 0x192c5118a0b1376 0x285c7188a1b0c8e) (w 0x17be2018a2707b2 0x2f9e2018e37144d 0x13222f7c6450bdd 0x2b0a65ac5610e7e)) (q (w 0x3c26e2c5610f7a 0x384c51584b90a96 0x1d1c3a087fd141e 0x8fc0ef82c51046) (w 0xee4307861303b2 0xc1ab8b151552 0x48c1ac83530016 0x275c1508e311436))))))) (q (q (q (q (q (q (w 0x100c5138d0d17ce 0x4243a382c48007 0x192c71985ee8017 0xf6450b8e311436) (w 0xe0018403144e 0xee6019803b0279 0xf66026804f18fd 0x1702201c2071375)) (q (w 0x6341c787ab07ee 0x4fc63d88130eb6 0x139c1e583c9073a 0xaa42548c57059e) (w 0x32f40a943c98772 0x27cc5b289d68bdf 0x17bc51387fd85b2 0x27cc283863093e7))) (q (q (w 0xde450585ef144e 0x289a2f7c9f10006 0x3242318c50d005a 0xe2c1a88d75094a) (w 0x1ce40018663041e 0xd542c484d893e7 0x139c5094b6586ae 0x260c5b287ab17cf)) (q (w 0x28bc5ef833b142e 0xb4414d88dd0ebe 0x2ab44f98bb105a6 0x38f43228d771166) (w 0xb4513873902a6 0xd641ab86310772 0xb62f787790006 0xb422f7c67702a5)))) (q (q (q (w 0x26ea318cb230e5e 0x288c16c8a270bde 0x346468d402d805a 0xa840848747194e) (w 0x287c4f8802d13ae 0x17be3228dfc805b 0xd5426c8e1b1c59 0x285c5098cf106ae)) (q (w 0x2a5efc50709ea 0x275c50d82a11aa2 0xd641a982d90ffa 0x2e4f8827917be) (w 0xee4154840306a1 0x2f9a13cc50d0006 0x11ac582857f0b0e 0x2f6c0308921050a))) (q (q (w 0x6c413c82d30642 0x275c1a8896305fe 0x1cc415082a90f12 0xf7c50b80030772) (w 0x288c4f88c2b145e 0xb4515850d1a66 0x143466d89f280c3 0x143400183b902a6)) (q (w 0x4fa13cc00b144e 0x7fa029c3d900a6 0x2284488834f1812 0x224c5568c3b109a) (w 0x163c0298a13183a 0xbfc0d883371306 0x258c4eb83510466 0xa8415382a900c2))))) (q (q (q (q (w 0xb4c16887890642 0x27c451182791762 0x34cc1dc8a17145e 0x54c1ef8c2b1c7a) (w 0xd540058a270a1a 0x28ac0018357143e 0xe32005c5ef005a 0x2c00183b919b6)) (q (w 0x14e32e81ee805b 0xa4c63c8a2b1446 0x34f44dd4061942e 0xe3426980331446) (w 0x2c5078003143e 0x1ee440842799416 0x218458a82931456 0x1cdc2ba8a2318f2))) (q (q (w 0xd5460e8a2f04f2 0x282c0058a0f06ae 0x336c66e8c9284f3 0x285c289802c8527) (w 0x144c149402d84f2 0x2c507806107be 0x13844458aa9162a 0xb6505802d111e)) (q (w 0xee41c68cbd18f5 0xc0168a130a02 0x1eac2e0402d8016 0x6341c7875707e6) (w 0x2d143378723094e 0xd445b98d391c5e 0xee400583c91992 0x3312030c0030a2a)))) (q (q (q (w 0x2e8425c85ed01b2 0x354c1bb8d771176 0x34bc4938a2b1446 0xd4c1ab806107be) (w 0x14540058a0f0006 0x14542ef4061805a 0x2e43e58a1684f3 0x1d6c0308a130173)) (q (w 0xa4e01685150cc6 0x27c4517875f07fd 0x285c45c87c11206 0xa4c5118cbf1aee) (w 0x1d643ad87351456 0x18450982790cc6 0x2c507802d0a2a 0xb341338cc2805b))) (q (q (w 0x8241128b230c7a 0x26ec50587c100fe 0x1b6c65f8649142e 0x1c843ad800b141e) (w 0x31ec50d87590e4a 0x288a030c02d0c8a 0x19143ad80610172 0xee41c64061805a)) (q (w 0xc0308a131656 0x1d643918c7b0016 0x26ea030c02d0c8a 0x322c01980b99c52) (w 0x14543228003071a 0xa4e005802d00c2 0x1914019803d0171 0xa9c13982328173)))))) (q (q (q (q (q (w 0x8240f382d105a6 0x108431289bb143e 0x2bbc30180b90712 0x145450b82930e6e) (w 0xb432280610a26 0xb12001c00b0006 0x4fa016c2a10e8a 0x2e6288806180fe)) (q (w 0xc51385ef0e95 0xe363928acc8527 0x289c00584ff1235 0xf267188a1b0006) (w 0x2c589838d1615 0x38c450d8003144e 0x30744c18a2f0ed6 0x1d2c4738aad16ca))) (q (q (w 0x284c0608647171e 0x289c1ab83550792 0x286c0058a0f0006 0x23fc09e40c19c62) (w 0x285c28888a8871b 0x23a414940c18182 0x30406c84b9162a 0x2c507835306ae)) (q (w 0xf2615080828183 0x201c14943df9376 0xd4c1ab83df13ae 0x282c3258a0f06b2) (w 0x30450d8003144e 0x36ba001c00b1c62 0x7ac016400b8b5a 0x3062628628805b)))) (q (q (q (w 0x37fa149c3351ab9 0xf7e27584e7075e 0xffe07980ff1129 0x100e334850118f5) (w 0xb02262c2690db1 0x1c1a160c1eb0546 0x1e5461686c90516 0x814145822489a7)) (q (w 0x177e39a87588aeb 0x17b601d84c7071d 0x1504621819f18a1 0x14162828afa8bdf) (w 0x2c8a334c31712c1 0x1d7c70047fd8c06 0x6a448c48078a7e 0x30b46de4811836e))) (q (q (w 0x3bc3f248a98466 0x14fc64d48ff81c2 0x5c00c88de9237 0x1f9a490c94f0026) (w 0x5a3f3c4a501fa 0x2f72493c47108fa 0xb84119494f973a 0x1e4c3c7825512c7)) (q (w 0x29f40098dea9307 0x14602882d29377 0x27ce01c802f0439 0x3872505c7431671) (w 0xc1c3c04a0f894e 0x1fc28581409427 0x119c0d385d8942f 0x4160828ca6943f))))) (q (q (q (q (w 0x1bc0f2828f0441 0x288e27d84ea80df 0x2cf23fec65b0ff9 0x10b41cc4a2f8abe) (w 0x1c7461d8a9e94fb 0x75c0ea84970b0e 0x47c35e88028e3b 0x17443cf853d0a6a)) (q (w 0x21c438e88a1121e 0x2400381d511ba 0x161c4d6899f03ae 0x305238ec8f5092e) (w 0xb32438c545060a 0x8244cc4acd8412 0x2bee1508aef85a2 0x26d259cc6651331))) (q (q (w 0x4445124b3d98ca 0x16a45114a258e8e 0x2d161b486129447 0x331a5b2c0731c51) (w 0xf6409f4b73841a 0x2f7e3628bdc971f 0x1e7a5f3c40f0775 0x2b12604c75f0b0e)) (q (w 0x8146e34c2b8a7e 0x11942a285d098cb 0x18f422583b098f3 0x324e03381369917) (w 0xb4403982a91081 0x21061048c93026e 0x266a65ec6610449 0x267465fcafb05ae)))) (q (q (q (w 0x331e390863c998b 0x266a662ccc5126d 0x2a62664cafb05b2 0x33244ce4cf18a16) (w 0x343610482249993 0x2672699ccc91361 0x2ce40a94d5185b2 0x354e4d28cc91362)) (q (w 0x33126aec65d02a5 0x1b147114d539aa6 0x21f446e875f136a 0x14544d589a318d2) (w 0x1d543ad87210e6e 0x14fc24b81d703aa 0xa9c1664d759aa6 0x36be10482d29aef))) (q (q (w 0xc24076854b11f9 0x2bec4cd81d303aa 0x74c0ea88fc9b7b 0x1d6a47ecafb1336) (w 0x2ce43aa4dc79672 0x33244d887371bd7 0x26bc32e8d749bfb 0x268c6fe89ab1546)) (q (w 0x371c28985151352 0x33244d88d5303a6 0x21f43df8b3c9aeb 0x14fc5518c69135e) (w 0x2a8e0eb81d303aa 0x1f2c4da8885135d 0x74c55189a90f82 0x33244d88d53092e))))))))) (q (q (q (q (q (q (q (q (w 0x2bec4cd899d0602 0x23ec66948859aea 0x26d44d7875f11ba 0x75c0ea87c10f96) (w 0x36454c899883af 0x75c4d4853f11fa 0x125c44289a30a2a 0x267457d899b0602)) (q (w 0x35d46a98cc91362 0x22161c887fc83af 0x6e44bd85891642 0x75c4d584970336) (w 0x14fc4cc8dbd12b6 0x26c46a985131352 0x3644cc88411992 0x144c4d4853f11fa))) (q (q (w 0x267457d899b0602 0x23f666489b11aa6 0x1cdc47e8b390eb1 0x33244d881d71356) (w 0x143c3ad41d7998a 0x256e2888b5491fb 0x10a621482570d69 0x145a4b5c51112d5)) (q (w 0x25ee09d813700fe 0x37aa4d5c6650ea9 0x75c4d98d330e6a 0x47c29e88029547) (w 0x2c9c54f81ff0ba2 0x20d441d8aad0872 0x26b44cf8009000e 0x119438e87650b0e)))) (q (q (q (w 0x266439a8ced1346 0x1f144d78cc50246 0x26d43e389a9133a 0x75c4d98aa30f72) (w 0xe4431840079a66 0x2102004c20918b6 0x17640cd83490826 0x1c0048aad1142)) (q (w 0x331467689a308ca 0x26bc2c389990cca 0x1f144d4899d136a 0x75455187c70f72) (w 0x1cd457d899b03a6 0x1e0eb89b31a66 0xb5c49b850d0eb1 0x1cfc57d899b133a))) (q (q (w 0x75c4d98007134a 0x110c2fe40079672 0x74e20485508013 0x26c20eac2a719d5) (w 0x2bec4cd80071aa2 0x1d543908e22800f 0x75e3df865d0d8a 0x20a1a4c72515dd)) (q (w 0xd243ac44138e4a 0x32fc49b85011672 0x1e00389a7133a 0x34ca1a4c6031649) (w 0x13fc5954007800e 0x1cfc2778d228c63 0x82410f471d8942 0xe001893e9007))))) (q (q (q (q (w 0x21aa300c3590c01 0x107c2f6435986b2 0x20d639c8dd68bdb 0x282a420c7bb17bd) (w 0x142c694486b89e2 0x23e628188f8926f 0x187a49fc7c31909 0x1d0c069461f8e8a)) (q (w 0x15d6330857481a7 0x3192160c7450581 0x196c1a449998cc2 0x23b62ac88ec8693) (w 0x27624cdc6491429 0x1ef468b499d801e 0x1a8633f86a0933f 0x372218ec7470639))) (q (q (w 0x192430e49a38e82 0x26960dd8ab48c3b 0x26221cc5950871 0x198426940998b0e) (w 0x2676035899c89a7 0x36aa4d3c5471b15 0x116c21c49a98812 0xf9c01d8dee8873)) (q (w 0x273c0358a288077 0x14d429e83f088b7 0x10a62148178935b 0x306c25a49af8f2a) (w 0xf4e00383d29363 0x25824d9c7bd1805 0x19dc0f749b58ad2 0x282e210879493b3)))) (q (q (q (w 0x31a425c88ff1359 0x19dc3aa4a15800e 0x1e046368ac69547 0x1a6a38dc7150e36) (w 0x367255ac4650d22 0xc543ca4a7194e2 0x20cc3004ac78d56 0x2bee657899495df)) (q (w 0x3732590c9ed152a 0x3c08a4b3980ce 0x22742ce4b3d802a 0x4446f64b55904e) (w 0x13441e384cc97bf 0x129c27643c797be 0x151c64084b49837 0x3c2632cab1162a))) (q (q (w 0x320600387d70ff6 0x24a512c2a11449 0x24e260803f084e 0x109e2c7858914c1) (w 0x109c4c58587132d 0x29cc3258a3c884f 0x82c10e44c19582 0x265e36987b69317)) (q (w 0x304a530cc1919a5 0x119c51e4ac18d12 0x242fb4c1388d6 0x30662b487968013) (w 0x321624085670bf1 0x1b94375823b0d41 0x9c41298962997f 0x6545a9817102e6)))))) (q (q (q (q (q (w 0x103c34a8b6c84a7 0x9c600386130c22 0x7234ac3a318a5 0x361a4b1c51100c2) (w 0x1abc3c74cc58f7a 0x1342675c9bd1993 0x1752676c7210e5a 0x4aa68bc5d90812)) (q (w 0x1c3eb412b800e 0x36003800c8faf 0x30123edc0070fb5 0x1c3f24c05800e) (w 0x1f7600387dc8fcb 0x2eda3f1c0070fc5 0x1c5ae4bb7800e 0x20be003882e96bb))) (q (q (w 0x1f82414c0071051 0x1c3fa47e1800e 0x8ae003822a8feb 0xc9224fc007093d) (w 0x1c5b64325800e 0x1e00388fe96db 0x297220ec6770839 0x251a47fc95309ea)) (q (w 0x23fe47f84f30a1a 0x2a3425c84031a6d 0x348e4aa8a5f14a2 0x345c370843117e9) (w 0x97c00186810bb2 0x20bc4d685d697eb 0x1a0414086e10d7a 0x19c5dd4d2984be)))) (q (q (q (w 0x1d6439088b49777 0x35465ed81fc9a67 0x2c9c4228bf5069d 0x1e940d4883b106e) (w 0x20ee195858f1ab6 0x25125fac2090039 0x2932522ca450a02 0x2f546a9ca510f8a)) (q (w 0x200c00e4bd58eb6 0xaec0ec866504ee 0x1fa416b801d1076 0x72401c32b0b1e) (w 0x11945824d758cca 0x29326c5cd3315b2 0x2a8a6cec9510a1a 0x1ce428689550f8a))) (q (q (w 0x29446a98c4c9b57 0x2f546ce8c4d9b56 0x1e9435d8d751b16 0x7416b82d9153a) (w 0x200c19581a90b1e 0xed61da8c5a9aa7 0x255428a8a411a46 0x296a691c4b9095e)) (q (w 0x14542808a3d076a 0x12e469181ef12a2 0x210c55682d7160a 0xed61a78845162a) (w 0x34ca2efc5df1519 0x1e9435d8aa5076a 0x76c1b943b5953a 0x21bc5b6802b10a6))))) (q (q (q (q (w 0x2c1468b84b908ca 0x2a941da86bf0d7a 0x1d9c6ad87a50d02 0x2c543d182d70006) (w 0xd3c4258b27108a 0xaec4018d530cca 0x6a416b801d1076 0xae195858f0fd2)) (q (w 0x175c376841116d9 0x28fc53a846503b6 0x1afc35e86670cb6 0x212446b86450d02) (w 0xed61a7884b164e 0xed4401c6611515 0x214e104821c876b 0x200c142892d00f2))) (q (q (w 0x356c3d283b504ee 0xaec0ec80030ece 0xb5c4a9801d1076 0x1fa43d182d90056) (w 0xae19581a90b1e 0xed607980ff1451 0x82441dcabd05a1 0x1e9435d801d0056)) (q (w 0x28fa015c32b0b1e 0x1e403f892d143e 0x348e15b802a947b 0x60c0c280470fc9) (w 0x376074816301ba 0x11e0c180470309 0x354e00380e98296 0x225c06e81d301c2)))) (q (q (q (w 0x10c41f88825101e 0x1a042ea85d91a2e 0x212c5938843102e 0x82432d82249097) (w 0x9c44968a7500f2 0x1a0414286df0d7a 0x1e8c3b387111ab6 0xcac3d2825f04ee)) (q (w 0x25c0c24d8b8b1e 0x25e40687e30296 0x9fc4568bb7103a 0x2e340e2892d143e) (w 0x25d40d4813d026e 0x20a413f892c9b3b 0x47409b87dd038a 0x36ae4ba8d9d09b6))) (q (q (w 0x207413f8097176d 0x28f403c88ad125a 0x3b407080ef1b56 0x1b0204bc0d90352) (w 0x50c4678185087a 0x129413f80d7105e 0x28a4496881d0552 0x1cc0338079115a)) (q (w 0x254c34081a9147a 0x19845cb414384be 0x4f447f8c1d0722 0x2a2c04b8a4f0286) (w 0x212c1a7825f1b16 0x2fe445b82d912a6 0x1a0435d8aa50352 0x1d9c6ad8a9d0f4a))))))) (q (q (q (q (q (q (w 0xb5c001802b01b2 0xcac2c787a31a46 0x367408e8182812f 0x38407780070296) (w 0x225c40580dd03a6 0x10c4412882b07e2 0x28f42ea85d91a2e 0xd3c12f82d912a6)) (q (w 0x25c423881b114a 0x1a040d482d70006 0x1d9c6ad8a9d0f4a 0x364195858f0f46) (w 0x2eda04bc01d0056 0x32c0c141438fc6 0x10f40c240cb8192 0x58c06e83f103a7))) (q (q (w 0x354a06ec6810a86 0x74a0b1c3f1101e 0x225c3f788250296 0x60a0e9c6810aa2) (w 0x20243ff814b0242 0x48600187dd0fb6 0x1e9435d86651a65 0x2e5a0c1c32b0b1e)) (q (w 0x58a2a1cc1d0722 0x22842ec8d170862 0x1a044498aad103a 0x296a0b1c0e101da) (w 0x25442ef85010a86 0x1b043ee88ca8a87 0x154660e8437072a 0x17542ec84311359)))) (q (q (q (w 0x1c09088171142 0x38407680030d02 0xda4327412181de 0x202c1e083bd10b6) (w 0x11c0c3814b0086 0x22b4452881d17fa 0x10dc21e84310bb2 0x105445143bd8b1e)) (q (w 0x8e468b845f06ca 0x8ac41589ad0476 0x29da115c80b101e 0x10744aa8a5f0806) (w 0x12cc6c084570c2a 0x2aa445085d50bb2 0x52c0238819102e 0x154409083bd0456))) (q (q (w 0x1d2434086bb154a 0x384076825f04ee 0x1e94001816301de 0x9fc5b640478b1e) (w 0x4862ec8d1708da 0x34ca115c1ef12a9 0x150c1158749171a 0x1e8c3b3800302c6)) (q (w 0x1e9435d81a91ab6 0xcac2c78a9d154a 0x9fc04f81848473 0x2024414881d0296) (w 0x4843ee88ad0ff2 0x307426d84370092 0x19942a180470472 0x2a7434086bb154a))))) (q (q (q (q (w 0x384076825f0e22 0x1d9c001816301de 0x6a43d28d5b0f46 0x1f8a023c32b0b1e) (w 0x2edc40e880d01d2 0x11c6948281115a 0x6a407680e101de 0x1e8c3b38d5b0d02)) (q (w 0xcac3d2825f0006 0x47426d40478b1e 0x1d2447f8a44813f 0x840148bfe81d3) (w 0x2b64074809f0fba 0x207455680cb0306 0x176441488ad1142 0x6a437086df0502))) (q (q (w 0x1e8c3b38681154a 0x1e9412f80030e92 0x150a04fc58f0656 0x3a63328bd5189a) (w 0x175468b80dd03a5 0x2ab440e88a10196 0x11c04f80e91126 0xc00e884b069e)) (q (w 0x1aec55281a905ae 0x1d9c6ad8a9d0f4a 0xac195858f0f46 0xae01582b7012e) (w 0x104c023c6650eb1 0x27e083835c812f 0x180c104865b0c79 0x9740638d8e8197)))) (q (q (q (w 0x18c14388df0452 0xfc448a880f1062 0x2fcc4a1845908ce 0x1dfc4a286e30476) (w 0x1d7c5f0853f0a6e 0x3764a680030b1e 0xa144a1807d1229 0x374115895108ca)) (q (w 0x87c01885d91a2e 0x175440e8209044a 0x9dc16b801d1aea 0xcac489884d069e) (w 0x24345588911164e 0x3762c781a90056 0x3432074c07f1a19 0xd3c13b801d1aea))) (q (q (w 0xcac0158913109a 0x119c49741218352 0x1194495414b9482 0x52c0f78c131a82) (w 0x1764074812100f2 0x3742c78911164e 0xd3c13b801d1aea 0xcac0158913109a)) (q (w 0x114c05741218352 0x1e40e282250186 0x119c52689250e12 0x25a4519868f0dc6) (w 0x1d7c5f0853f0efe 0x176422b80e90242 0xd3c13b801d0baa 0x24345588911164e)))))) (q (q (q (q (q (w 0x3740a9817b0b1e 0xac489884d1aea 0x254a061c1a90656 0x1e468640dd81d2) (w 0x37451f8a1f125a 0x9dc4888b270b1e 0x30c4a9801d069e 0x244c42682d705b2)) (q (w 0x3760d4832b0056 0x28fa074c4651005 0x3742ec80e90cce 0x2c9c16c801d0186) (w 0x6a42c7802b1222 0x1cac10082d08057 0xb42061c7971152 0x376395876f17de))) (q (q (w 0x4fa074c7e31045 0x254c49681c500f2 0x19ec5ad412192ea 0x58e3388c7a8297) (w 0x4fa0c1c5871ac9 0x6161218a2900ce 0x64009801711c1 0x1f941f841d394ca)) (q (w 0x15c42ae892083df 0x11641c983ba8453 0x8e60d88de28457 0x87a11dc41f1415) (w 0x2f1212ec2250062 0x199c31e427f8e56 0x9540bc42878e5e 0x2fbc320425784ae)))) (q (q (q (w 0x209444b854c877b 0x7ce0f986268807 0x10562ca839309b1 0x10761ca800706b1) (w 0x18fa218c7db1691 0x320221ec20b075e 0x1604437446d8192 0x80461f45378b0a)) (q (w 0x153616982cf0a87 0x150e16985431419 0x283431986b103e5 0x1eda0f9c38305a2) (w 0xd940f74383973a 0x160629f8cb08aa3 0xdec083850b0995 0x1d1c08884d08bbf))) (q (q (w 0x193e02783b08c2b 0x1a2634586891a85 0xe62345c6550c79 0x11ac41f46b190ae) (w 0x1b8639b8be88dbf 0x23f2371c69916d9 0x3fc09b466f8cde 0x1fe6299883e8fdf)) (q (w 0xd723ffc0f70279 0x71409c80ff01e6 0xa8416c89e68273 0x193467c83ba9007) (w 0x13e428783b09013 0x1cfc250812c9017 0x2ec4273480d8ac2 0x28044018082901f))))) (q (q (q (q (w 0x272c34486651502 0x1fc2888ad48d13 0x205e39a8ba29007 0x7a603981e90445) (w 0x233a40cc05509d1 0x8443134831905e 0x1d7c3bf4211842e 0x11942c385d0842f)) (q (w 0x1df46368c689097 0x70446c83de90b7 0x233e24a84b69197 0x77a47ec3690971) (w 0x14e46dc48239046 0xbec201491386d2 0x147c3be42fb96da 0x4943f544038ec2))) (q (q (w 0xbe43bf412599d2 0x14fc710492b8ec6 0x272e29e85da925f 0x31924f3c4090dd9) (w 0xcc2654a01892e 0x28ce0868af29417 0x1fba383c6790e0d 0x41c09e4a3d80e6)) (q (w 0x296e0198388948b 0x3112532c3691621 0x13d43464a818552 0x10ec21786ea8d1b) (w 0x42c07c8876885f 0x2bce024846c8877 0x12d2588c5b11989 0x153a5a4c36f1b32)))) (q (q (q (w 0x153a415c82b1132 0x29f426c43ef87de 0x10b429a886e9133 0x176426c8d170baa) (w 0x244c1cc4a7d892e 0x21763f2885d07e2 0x29ea489c7630efd 0x1da446e4b978dca)) (q (w 0x2e8e14286ec8ed3 0x27b44f08b1113dd 0x28041f84bc592fe 0x2f562c885950ebe) (w 0x281c5048aff1a31 0x1a2468c4be18d12 0x197c24283e097d3 0x261a61fc5111827))) (q (q (w 0xc4c6a44c45995e 0xbde17b8912989b 0x244e1b5839303dd 0xb3a632c20f0c7d) (w 0x32063ae8c7b9b4e 0x3ac29d854903dd 0x10b421b86e483df 0x33161b283f09963)) (q (w 0xfc2196c7670659 0x1e943d184370eca 0x10743b288dc9a1b 0x125c1b483651226) (w 0x21741ac441d81c2 0x28402b43598fca 0x3ac0cf84308143 0x1d9606480030fb2)))))))) (q (q (q (q (q (q (w 0x3434216817d0bb1 0x1d9c16f87a282fb 0x14f40be89ac885b 0x1b14693417d9b26) (w 0xe4c5774d178caa 0x180630088dc9a33 0x2e724a7c689129d 0x14e44374b9d8d12)) (q (w 0x15a44b34d238a8e 0x26d44fd4d29946e 0xc8c1938828936b 0x27a461f8c5c8647) (w 0xfba193c36313c2 0x15a44ac43ed87da 0x331425a43ef932a 0x13640148af2987f))) (q (q (w 0x239c58a8aad096a 0x125c3a58ce911d2 0x1243b24af38006 0x23c45568b2709b2) (w 0x125c3a58ce911ce 0x33160d484308ecb 0x299a3b2c76515e5 0x244a533c7bd0f76)) (q (w 0x1a6a0c365072a 0x35041f884dd023a 0x164c070849706ca 0x7044ac4d438b2e) (w 0x354e3e489fa9a93 0x147c415841113cd 0x47426e4411885e 0x279e3de89fa885f)))) (q (q (q (w 0x147c2a74d5b9412 0x1b14345454f9b22 0x47c26e468b8c06 0xfc440084350b2e) (w 0xc24b8007001a 0x27a2006c0e101de 0x180208fc9e10f92 0x10bc2ce44358f3a)) (q (w 0x209c60b889d072a 0x37c0f7442f8002 0x2824657898083df 0x180c32a86228b3b) (w 0x2b4c4f4873d0c03 0x1a24119479d93c6 0x20063448aba8467 0x30b244ec68911c9))) (q (q (w 0x1a2418648e58d12 0x2aee3448c06861b 0x2e12569c68918c1 0x1a246064b858d12) (w 0x30363448d34980f 0x347260bc6891a35 0x1a245064c2d8d12 0x31863448d3c941b)) (q (w 0x5a009c6890025 0x1a2400c40178d12 0x268e34489a28033 0x30ba68dc6891b65) (w 0x1a244c14c2f8d12 0x134e34484d29307 0x22a2493c689124d 0x1a2412948a98d12))))) (q (q (q (q (w 0x1536344854c84a7 0xe0a061c6890185 0x1a241de43838d12 0x2fbe3448bee877b) (w 0x3722a1c6890a85 0x1a240f940dd8d12 0xc064843083e7 0x347629f87ea8d13)) (q (w 0x1e1269ac01311c5 0xc2a660cd4b1982 0x12c1c1430b8fc2 0x34f60f784b88fc3) (w 0xb0c1c1804b180d 0xa843b5804b994e 0x1eca536c74114da 0x2ac46604d75973a))) (q (q (w 0x38c64382be9983 0x19846d24d8181b2 0x13741c882091b17 0x360425b887d155a) (w 0x1f0c617822d03c6 0x360615084971406 0x1e1426f823d1045 0x39455889a71a96)) (q (w 0x1a443a587eb11d2 0x27c450389fb1b02 0x742bf893d0232 0x28242ce8589055a) (w 0x208e16d893c847b 0x8f611e89a793aa 0x1a443a58cc111d1 0x360606c87ea9983)))) (q (q (q (w 0x3b44b081b9026d 0x36403f859d13aa 0x125c6ec8d1d189e 0x281c4dc823d0c0a) (w 0x2f1c634459d9302 0x25ac4fa4d8f892e 0x7044dc80d91b1e 0x16743f5898113f6)) (q (w 0x19e4706459d847a 0x144454c4d8f80fe 0x38342f685f29533 0x329a2f6c679090a) (w 0xa845ce87af0e3e 0x280c3e186c50f6a 0x281c6c089fb1982 0x184c2ff8d448e3f))) (q (q (w 0x23a450882b71406 0x31a44418b151172 0x181424b89f5189e 0x2e944b58a091372) (w 0x26e406c80ed12c2 0x1c7c4ea87eb13f6 0x8f42ce85891412 0x1d140b6423d8afe)) (q (w 0xc2a0b6c1eb0cda 0x5c69a430b8ec6 0x1a9c312459d8032 0x1c7e33685ff83ce) (w 0x263c6ec836302d9 0x5b624b8589132a 0x189a69ac19b12f5 0x364633681e70d4e)))))) (q (q (q (q (q (w 0x201467b82f111ed 0xb2402c1eb0e8a 0x27f44d389b901b2 0x150a47bc7eb047a) (w 0x26044dc8d998676 0x2c4c39587b29b3b 0x369e3ea8da58676 0x26041b18d9d1b22)) (q (w 0x125c2e385891bb2 0x281c4dc857f0e92 0x28c40cb4d9d93fa 0x324c19d8b1318e6) (w 0x350c6d5c9811463 0x27c42bf896b13ea 0x2e944738aad13f6 0x20144ea80ed12c2))) (q (q (w 0x125c58a84b506c6 0x3643a588e91562 0x36744dc8a0713fa 0x1fac47b823d1412) (w 0x4c00c8874847b 0x38c5cc8960900b 0x1fac4d3893d01b2 0x1b7c6cb48f7847a)) (q (w 0x36c47028c0c93e3 0x1b7c5014b998ed6 0x6fc48f89f11732 0x25ec50487790336) (w 0x27c62e3874909aa 0x3b44b081b91461 0x12bc06c89f113aa 0x26043f58a091372)))) (q (q (q (w 0x23dc11e857f0b12 0x1d046168b8093e3 0x26ba606c0d91733 0x1e5439e89b30de2) (w 0x30b62fc876b0f26 0x2e9461683191ae9 0x27540768961136a 0x1dac2bf80d9181a)) (q (w 0x23dc50487eb13f6 0x8f64f8823d1ab6 0x25fa47bc7491b3d 0x35124f8c93501ce) (w 0x1d243ea88f70e4e 0x16242bf89f10676 0x23de2e3801d0fd6 0x24d2606c2a11599))) (q (q (w 0x23dc606833b05ba 0x318247bc01d0b12 0x31a46228c0d80fe 0x1624657897d02da) (w 0x23a458a87eb01b2 0x1d243ea84970e96 0x5b611e88f70b8e 0xb6447bcb0d12fd)) (q (w 0x30b600e858912fb 0x30b26adc3010f09 0x329a0b6c23d02da 0x24d4617833b179e) (w 0x16242bf82dd0542 0x5b411e87eb01b2 0x30bc0f18bca979f 0x31144c8807f0cf2))))) (q (w 0x2c844c78c691982 0x2f3c1508caf005a 0x15fc24b82ad003a 0x2c543f580d90b12) (w 0x5b60b6874b11d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(3,15089819494550180372486),(4,9445746396616225054880),(5,9445881522748665897167),(6,465523892145839736004465362548103865081862),(8,136902553690209),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(14,168),(15,12544240884268099248148),(18,76473782561666368001245357),(21,4685909879624235917343),(22,125906229469332),(29,574473094970082794893888102536),(35,136905573990569),(37,631425893818105602715646574740),(40,113262449524879),(41,16980582641),(48,972888031773327513),(55,8560068465856640852101),(56,62871559003799854209179781),(65,1458345),(66,178),(73,36724325193856739998499791847440842885),(74,1556615),(75,16711876777),(76,314466089639706037113791438870),(77,118761685926023),(78,181),(79,7859209275848755658886),(80,7305658338148032249991),(81,62870636662092569238446216),(82,1085485721589112977),(85,549707644132965457774102315142),(87,113260906135695),(88,118761685950662),(92,1013420428419661977),(94,96718234826099057001496593),(96,604184865318429941228973097109),(97,626471413061253009553180926109),(101,15973785769),(105,8449622216635707965641),(110,139105066647721),(116,1319590975911280644),(130,9002826357370961207429),(139,111225344855152483302244369),(143,9482765963555997745204),(144,74961370570721160960606224),(146,299612925046774271741704544281),(147,881516070650823149021578166292),(148,1126034062630863026),(149,7748194942241286634889617919713324),(150,9003002018649834406021),(151,4464580493531580858400),(154,1556667),(156,65289336770480575704268934),(161,262463237744553761983627837444),(162,1105983),(165,1121530462063894697),(169,136904768659609),(174,119858781192347),(177,136904567357609),(180,837758051981418645),(182,2843688047514850044374286774930492334010982485),(190,4549872030445510235590201543533733273726607383),(193,314466089824205014045408100372),(194,614083547715527965501539106936),(197,118761685311571),(200,136904768684213),(231,267426484283635822124312592404),(233,1008926177124515936),(234,9224227824150619873437),(235,17114800369),(239,1315079681447600132),(240,1315106069726666756),(244,8560104494653659881605),(247,262471398990104467994314973190),(249,9408870914619837137029),(251,70126147096801536703266948),(252,1148555359906676895),(255,12986944724889504325663),(264,8707894634869595381927),(267,1711437685778645052),(276,9335047910074916995096),(277,99135754568063921825587268),(281,12483674284),(283,1711436584051941421),(284,12987070831177568362525),(285,1153060606586691772),(286,2555883223589989105891431940792384),(288,87971199090697),(289,7969754636151019479173),(292,75263048623324056102576276),(297,549711874266461908909627220116),(299,8744747577974843482260),(302,1044931881915957381),(310,122057536045215),(312,3969686470582679748221268326546125840978395172),(316,136904567234713),(319,1153060608667254963),(323,1071967224246640806),(329,77078245219249011094184093),(331,136905372737689),(332,1080968925809049744),(335,1819486138784964626),(350,36573843403009611350540319),(351,103366241058964),(352,1031427681311695017),(356,8560320698775009263749),(371,102762421323924269040902169),(372,1099008067021611172),(379,1711436585125814331),(381,1393940870584360860621218334683927534438301740),(385,14020088513050473668653),(389,2535605765745018684318307206922268),(390,103915996954781),(398,66498779337639292866560134),(401,14610298723676822274079),(402,519972560299795235629690440237428496515116),(403,4624879668295444958049641859424308),(406,1720444882952609823),(416,194071923400805),(417,38388006895679902000398401),(420,125908511432873),(422,27649843304),(424,80273342496835),(428,3791296842547945516467084161223374730959044612),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(435,107599010100150317097787465),(441,11953940561512800755716),(449,1148555359906676908),(451,4868332964281059952614886513688712),(452,954875284611965060),(453,1026932878649892996),(454,604183655912882370899107586196),(455,1026937276964839556),(459,76473782561672966145056988),(460,1468216364308684806),(461,1468220762757849094),(472,963883583378350214),(474,9150292209824074612856),(476,118760477499525),(478,8781695123063431332009),(483,604181237950603220591672991878),(484,1482921),(489,247610980104290664207699984388),(492,118761685328007),(493,72544146368541726703468748),(495,122060287959172),(502,12839492374438441771036),(503,8302030215556687446044),(504,15053020595190753755202),(506,112709740839044),(508,99136086627470547662479430),(509,113809252466820),(511,7822126636516986896468),(512,120406322233476),(513,1711436585126060123),(520,500916249433730844350698202408922258997276),(521,2007209),(522,12618144951404268740681),(526,37726427255218218923819748748294928732881879736326),(529,9335097462319832473764),(531,1144031963700273247),(532,594282856124500891624589729940),(534,1720444882952626235),(535,255926293210660029871173286039629697994326093578387463),(536,19948382936384840604368900),(538,1022660578643478133876143570994),(540,15237582624165011775561),(541,8412530535465772695652),(542,1044959372793684103),(543,106696891090933873868808286),(550,7785431306752970793092),(554,9408979020803512697013),(557,9150490364358582894712),(558,123314603042287727034376258),(560,106390158035979087915786269),(561,64079746868077093224218708),(566,163423802254450953630540414980),(591,983027757818548728225922727940),(598,981902380739747986),(608,1080989268317249641),(610,1144046262788145329),(613,990910679573102740),(617,77380587593334831548014749),(623,122407650373614628820762655),(624,3481929),(642,1153058409375604949),(656,124826092304153396034289690),(667,119687567288493311217205314),(673,140200484634793),(678,12752093353),(679,59157704398011392666285937046048768028),(680,17614096571487847391846150224063021060),(698,132502896582792),(699,1135030266232471708),(701,9187451443338951557268),(702,139100368904345),(704,106390084249006641368277023),(718,981897982156111924),(719,309517654545131344502293340220),(722,9335065929974743072916),(727,1013428127752511641),(734,8560320698775009566884),(737,720662262310903941),(751,990909029500002437),(758,42540184490400456168307982220422979720),(759,29319919496391666742583325),(767,73753367372096930460311721),(768,1099010816069116100),(778,8117526774614708363397),(781,8302025742199402438809),(782,309519165702320285048851537928),(783,125906229502109),(787,1062977070777794724),(790,131401304367238),(792,118211594494105),(795,14093884496542821785631),(796,1076482371162357927),(807,963883583378350217),(820,1139514621720789020),(823,1153058409174278345),(835,76171182140357687318487176),(836,1106912743459423043588),(837,140203907653798),(838,122060220833945),(842,1013430327178879177),(845,37782916796576829731733536),(847,13429788193594314162220),(848,307042076661112988414421516332),(856,1787971937851990022),(858,1080994217999302828),(859,1535796199658586172),(860,37782510954692559136620573),(864,1648379043718479918),(865,1648386740299874350),(876,1144046262788145326),(879,36574175475930884628283409),(880,136904567349449),(881,20771479616327491572077834781940203566),(887,29319661241973536102719517),(894,9408938480159858057363),(899,77380144857966262361653417),(909,37782326446705681365180436),(910,1139534415213011092),(911,9003096601389706879145),(946,20106683047034413124111658879782420501),(948,8377635459945621024145679254503474),(953,1148545463496597705),(954,1099002568590942395),(955,14130777965448451899423),(961,12581242475300793319484),(963,1121530463204860057),(964,9335025395928627650713),(966,309514329740872988338164072470),(970,1153060608667254972),(972,38386973855493775927328800),(974,76471790025018299609022516),(979,4612235505416387600413),(1003,1751936540138848260),(1004,12986944728738130296861),(1005,1769950938648330244),(1006,1787965337157812228),(1007,1896066026362781716),(1008,9408965499556451442860),(1009,1823994134176776196),(1010,1842008532686258180),(1011,117110136324243),(1012,1720444882952634419),(1013,4464580490782332067860),(1014,1121530463204745369),(1015,720662262310830213),(1016,3547445),(1017,1711437685778645084),(1018,1769972931565568044),(1020,8154005873315648503840),(1022,15369552041),(1023,972894627769245832),(1024,9445881522748330311837),(1025,1013420428419653785),(1026,981897982156013702),(1027,38388006954232195318456352),(1028,4464621016580968988740),(1029,9187491977934352736390),(1030,9335065929974877429893),(1031,122060287959206),(1032,711647912471830561),(1033,136904768676053),(1034,3547421),(1035,140204713124072),(1036,972895731106242695),(1038,3547423),(1040,3252517),(1041,83571004407861),(1042,14352044320389790793794),(1043,14499618272979467206722),(1044,1783483730447679532),(1045,2515281263158786803703400460992540),(1046,1153058409375408281),(1047,1842030525603495980),(1048,1652879341253935148),(1049,14942340130748496445506),(1050,1121517267924459668),(1051,3416373),(1052,11400650838089163833364),(1053,15973810342),(1054,1153061709118578910),(1055,4464580493531446640672),(1056,140204713058494),(1061,106390158108042179981795401),(1062,3547457),(1063,3187015),(1065,96768365985928),(1067,3252551),(1069,309521886043794948981476966473),(1070,3791296842547986081286291464564222625461616644),(1073,127558516547719),(1074,810733700538114069),(1075,3514697),(1077,1031445275377049801),(1078,1878068121400131634),(1079,14610298737421724516418),(1080,37783433305411992103944221),(1081,80273342496875),(1082,92368775725188),(1083,1026900988382969956),(1084,900800198816596040),(1087,8154005873315648618528),(1088,1482918),(1090,15369314375),(1092,16783410208714565355257269412828520470),(1094,1153061709319389359),(1096,954816452953907229),(1098,954843394345042004),(1100,846849517793878444419129606150),(1102,1556652),(1103,80273342496832),(1108,76473561164703735578198173),(1109,13909313446075121041416),(1111,1134987379439861884),(1112,1143994578694602878),(1114,1121527164670066785),(1115,3449189),(1116,3481957),(1120,1080944183911415920),(1121,307042983687519092713074475052),(1122,4685909893919564873760),(1125,8302034751048259985561),(1126,963850593599782998),(1127,1531339877957410836),(1128,17181909221),(1130,4464621031974131597329),(1131,3481969),(1132,118757994471557),(1134,1860053722890649650),(1135,684627416702812184),(1136,1008886589873487968),(1137,810728206269186100),(1138,139100905914525),(1141,1148541614534877394),(1142,77380587593325485431103688),(1146,4686022487208448499743),(1147,1148516872367800350),(1148,8892362091552025682056),(1150,12544240880419607224340),(1151,977398225181523992),(1156,3137877),(1157,1117012568181407864),(1161,144294679154210597108698960016868626284550),(1165,15385147560759206117436),(1168,981897982155882520),(1171,1013429776953188487),(1173,1711436585125765173),(1175,37783396443450693290467360),(1179,1031441426146336915),(1183,9408924968811891458255),(1184,5192923329040936262423041348542620),(1191,1153061709319880876),(1197,77380144799410671112683673),(1201,123708548317337),(1202,77380144857964065217847501),(1205,8301940149613870915732),(1213,614085967227608355171911016596),(1214,9408650218441651265566),(1217,77380587633871626241040558),(1218,711649014467035166),(1221,792726454156722311),(1222,725165861937872926),(1227,1148555358832672943),(1228,132504440135849),(1229,111225787599526599590420497),(1230,1026931228040044679),(1231,631425893449098665299034153170),(1232,77380587633871627382128813),(1233,77380587633869974691815598),(1234,515036254945552998896938057792),(1235,98966248038464),(1236,15385052987366054699085),(1237,140754200461481),(1238,123314344747336099095494722),(1239,5192923328738667914020240177209492),(1240,257519336601526065335468851208),(1241,1148557009174143198),(1242,1139532208202579996),(1245,1080983771162443888),(1246,633901773896676373164203933900),(1253,12986944723789992796192),(1254,1031423831812767891),(1260,139104932995241),(1267,1157565308946088000),(1272,6641539518845151330325),(1273,792726454291046533),(1280,15385147574503235821645),(1285,8117540287059636330629),(1286,17114218668),(1287,1148538315999994054),(1288,206716307120201),(1289,14020088513049064284205),(1290,3791270980257251462960290220463081835398078470),(1291,7859218291844841676948),(1292,72846082639502610793832584),(1294,9445881516151260184745),(1295,12986944728737324982289),(1296,9371972920119111884869),(1297,1148541614467629209),(1298,117110136447109),(1300,1116972980930379896),(1302,8855464075059792781364),(1303,73752777004220180550230217),(1304,77077212115997645555835028),(1305,8449599696438547423365),(1310,761196308493181061),(1314,972894627769155717),(1324,981902380337037398),(1325,954875284611965065),(1328,7708197100478707265419444872511524),(1330,107598235323379625314820132),(1331,1157565308946219104),(1334,76472823231868950190997600),(1336,1026940575633997924),(1342,65803926046316848081239311119546859552),(1344,945843343459516563),(1346,972864941223780500),(1348,4464621025928227135520),(1355,5132068674704774976970396268994613),(1356,1013420428419604628),(1357,1556661),(1358,1720444885033271358),(1359,1540282755446382614),(1360,2535603289564073879868234038550560),(1361,1153058410181042345),(1362,1720444882952806462),(1363,14020088513050473963612),(1364,3416421),(1365,1148536666665402575),(1366,3383639),(1367,2810185),(1368,3416445),(1369,8449581680390569533588),(1370,309519165702428384634585186336),(1371,38387896215219308503482400),(1372,1482927),(1373,623995533130310267332200071364),(1374,130857454428326),(1375,1153061708313116883),(1376,140203773083820),(1377,9445881522748330311893),(1378,1531274456680013844),(1379,9445872508950931742893),(1380,3383679),(1381,3137917),(1382,12752142505),(1383,9335178530960543547549),(1384,7969952822025367494789),(1385,633901471333153050184327495884),(1386,1013428674085724296),(1387,977365239832674376),(1388,977347095474798616),(1389,977365239832772680),(1390,977347096280104984),(1391,8006697660041149349940),(1392,4686036011203080994878),(1393,574473094970082798742581878982),(1394,118761685852307),(1395,3468402264857574031380),(1396,12580972226334580670496),(1397,1157562001888608320),(1398,9187383865151929393300),(1399,32040224014508261408079938),(1400,9445881522748867182780),(1401,20106683039606168241013103835897593877),(1402,1589840495839526974),(1403,38387453493361538668937248),(1404,28412966877263664068984852),(1405,1148556455592296478),(1406,9150598458997050638366),(1407,9408979012007419617453),(1408,9335065929974743187604),(1409,65288635654557348558962718),(1410,240188780329896536974230421536),(1411,1157494381789249600),(1412,16711852233),(1413,17114120351),(1414,17114144927),(1415,1153058408301666473),(1416,140204712927391),(1417,17114218655),(1418,3416405),(1419,2892117),(1420,977365237416656960),(1421,73753182891143743537709225),(1422,9003002018649834405957),(1423,1535780805421957152),(1425,127558517047465),(1426,1044959372793946281),(1427,3514721),(1428,6567608391626700038167),(1429,118761685926089),(1430,1720444885033402462),(1431,130857454518438),(1432,3449173),(1433,1866192158128120523177374324523020),(1434,2576106208444534852308036787544096),(1435,1121523865061351622),(1436,1044928033289609351),(1437,9298240002412830990441),(1438,954862087519248519),(1439,977365238221963328),(1440,9371923354684687646792),(1441,9445881522748867313852),(1442,107598235323386772274618404),(1443,9408979022453115945148),(1444,881516070503235683983752314957),(1445,1153058409979486409),(1446,689132662241525788),(1447,8006697660043565269044),(1448,8117540287063462060180),(1449,8191070527389791625358),(1450,2555846082366163931527589801771038),(1451,8006589573650897764380),(1452,4103816276144165912669568846023497614201585696),(1453,1121530463204860105),(1454,3189150858733424164177580376726053472253952017),(1455,136905640345652),(1456,1121530462131003561),(1457,9445872508951536042172),(1458,1044928033289609349),(1459,139104663568468),(1460,139104663273524),(1461,9371635122109512581172),(1462,262470492037476332793191841836),(1463,140754200305877),(1464,1144031964371361887),(1465,130857454837935),(1466,115465033918152339079348286),(1467,12752068743),(1468,1556627),(1469,9445872513898734067869),(1470,7969709598505209856136),(1471,2007206),(1472,134153036538004),(1473,8560262140434176327816),(1474,105015844151461),(1475,9445872508950931939516),(1476,9445872508949925167261),(1477,2793781),(1478,977365239832690760),(1479,972895727750684807),(1480,257522057164249056065618214932),(1481,8855464059666629992472),(1482,110514274640004),(1483,111230030337156604477898832),(1484,1153061709319413908),(1485,12752117929),(1486,17114325164),(1487,29319845709414273399390228),(1488,3514709),(1489,111225344855152482161532945),(1490,725165861937872960),(1491,9445872513900143747292),(1492,139100838862996),(1493,1148554810352271576),(1494,8302007697010741903496),(1495,1720444882952871998),(1496,1728678),(1497,9335052421375286984858),(1498,77380587521269540660576461),(1499,1819512527466643500),(1500,1148557008301629628),(1501,1044931881915850887),(1502,810733703222796349),(1503,77077876482516023896047752),(1504,9408920469057131643016),(1505,9408920452014701412488),(1506,6641395388264651063326),(1507,22885113960),(1508,4464580486933705687060),(1510,77380587593332631719485609),(1512,77380144857947019029061768),(1513,25569468520),(1514,8458775002182810373307018299220034),(1515,7969952819276588228756),(1516,136905574195425),(1517,139650795937950),(1518,1153061709319880894),(1519,959376134184804486),(1520,8302025724601578782784),(1521,127558718374054),(1522,2535581005434108737882547498123296),(1523,99135939067026007887781958),(1524,17114243244),(1525,14228447316),(1526,9335151503865355395219),(1527,102266125492391),(1528,1126034062429560979),(1529,136904768659657),(1530,167),(1531,12101951378660031799366),(1532,3449175),(1533,38388006850641155605127190),(1534,3449161),(1535,257520848090832965900827885576),(1536,257520848090832965900962103304),(1537,1153061709319880926),(1538,262468981064678267941168398340),(1539,139100905971886),(1540,14093884498193632993367),(1541,16443228326),(1542,1148550409620889753),(1543,309521886228262385869476298788),(1544,1368128),(1545,8892344072204908544196),(1546,37783433305411993916112928),(1547,139654352773268),(1548,76473782561670216627486877),(1549,122060489285830),(1550,12618144956902162448454),(1551,14056905430107817787460),(1552,136905573982409),(1553,1589821251701588036),(1554,1139531116677685405),(1555,76473561146694288360972484),(1556,9335097462319832735908),(1557,12544348973408069525524),(1559,1153061707239014572),(1560,77379554490087314904318097),(1561,118761685926095),(1562,136904097587413),(1563,1126034062429536443),(1564,3121495),(1565,3514711),(1566,139100368904339),(1567,67797524066767048029186841210625007682),(1568,139100368904325),(1569,12544222866021097578525),(1571,140754200363189),(1572,1711437685778513980),(1573,77380144799411771899838671),(1574,564567155512712779746717704340),(1575,1026930671908069440),(1576,1535780805556273184),(1577,1013430327178879174),(1578,12987016787981905764384),(1579,118761685827731),(1580,9445818464106941382829),(1581,12618144956902162473030),(1582,8412616116498780954676),(1583,8191210155471317229725),(1584,140203907162248),(1585,140204578291884),(1586,127558517047431),(1587,12987016787982039646225),(1588,12544240884268099321929),(1589,85768416796697),(1590,3121493),(1591,102767107283311600119464000),(1592,761196308224704657),(1593,761195758468890769),(1594,881516070503235676836121051156),(1595,115460754593322397109829694),(1596,106390084321065885277691933),(1597,1720472922714226782),(1598,140754200363237),(1599,118761685827750),(1600,1720513058311233630),(1601,39881383643390443131807643919503704200),(1602,77380144799411770892746909),(1603,851279847052804124),(1604,8855337936885488721989),(1605,70126036429850093626376326),(1606,37783433251362199170162708),(1607,134153036538020),(1608,9002984002601856114836),(1609,761196308224704647),(1610,37783433354950489835978772),(1611,13423140936),(1612,940942028867007175288410374204),(1613,15385147558010427047996),(1614,1535779155819012118),(1615,279807093712985204193264795680),(1616,12544222866021097775172),(1617,6641476447009623318580),(1618,279804977834523939713378205728),(1619,1098977826827509908),(1620,117108659953811),(1621,102767107283307751627292692),(1622,38388006841633956014825492),(1624,13577312604388730724423),(1625,99517077635102),(1626,9335065929974743187652),(1627,1927610466885681214),(1628,13356122247),(1629,38386973832974677473402909),(1630,1085464278562291848),(1631,500916249433740747871160036878566971506754),(1633,1144046262788087982),(1634,1967557159285659863264795627143172),(1635,134706148212902),(1636,77380587633871626845257901),(1637,136905574064329),(1638,136903493492905),(1639,77380587521266241387438240),(1640,12581165904211053658180),(1641,14020088513050473963580),(1642,130857051668551),(1643,1720480069539831902),(1644,1049457474863251634),(1645,16711983320),(1646,136905372737752),(1647,348491185633614272747359012979740235178194),(1648,12752142511),(1649,4612231011163079073852),(1650,4686036011203080978492),(1651,3088727),(1652,4464580491881843695638),(1653,633901773896676373163666931885),(1654,1022438075987951764),(1655,29319919527919614859411478),(1656,959377232891158676),(1657,7969952822025031950489),(1658,124807187701924),(1659,124806717800596),(1660,22079807592),(1661,73752924623199418436657316),(1662,9335025395928628043977),(1663,1458311),(1664,5030552625516973389041000359534712),(1665,1139528917520195737),(1666,38388006873161902521286687),(1667,14020088513048594579485),(1668,72846340893922941463986312),(1669,37783396443445195127889940),(1670,8276168942867201469388755357417534),(1671,38388006850642804872568861),(1672,15975173135897138167840),(1673,14130498728526183006240),(1674,96718751334932020552007711),(1675,140203907653830),(1676,2150183035919168982243682177048642),(1677,8043748802220925706372),(1678,37783396443450692820705300),(1679,1044961021121601671),(1680,9003002018649833898131),(1681,119688268305299409180672066),(1682,12544348966810663952413),(1683,130857454837958),(1684,9335047906772287815708),(1685,73752444949314401467441285),(1686,314474552120375782775898505247),(1687,136905372737737),(1688,14093884498192089227295),(1689,1121527164669984865),(1690,614085967227608355171441213473),(1691,9298185943824139460677),(1692,972895731106521223),(1693,8412616116501197168692),(1694,56494339986559451681841626718876704774),(1695,1148550408144494758),(1696,2150158273491421285300415744196626),(1697,465523892145832307759323987083322233970709),(1698,140203907629225),(1699,140203907653801),(1700,8301759998481479745564),(1701,126035128867289459990429732),(1702,1099005867796758692),(1703,99136086640987943144554504),(1704,76775202121113060097900676),(1705,1157564208629153856),(1706,140754200223957),(1707,1153061709319749822),(1708,9408852908469007302810),(1709,14020088505352482988085),(1710,136905372639385),(1711,968371786755506323),(1712,1531277205727518788),(1713,12987079838376621940768),(1714,314466089898014508338383159316),(1715,77078171589914098054824056),(1716,9445872510600199241915),(1717,1153061706366836926),(1718,65289669037080275546341511),(1719,111225344864159680946511889),(1720,9150589481488032718968),(1721,119860593524800),(1723,12752216230),(1724,12987070831176964505632),(1725,208924121587772),(1726,14020097521898996146236),(1727,186923151433795),(1728,5497674726701137584213),(1729,999917878962176201),(1730,122060220833993),(1731,1153061709319749791),(1732,1603340298196131876),(1733,1148550409419563174),(1734,9445881516150992011440),(1735,72846082639502610659614873),(1736,1085493417432424617),(1737,210015244607582),(1738,1157565308946219072),(1739,1157494381789184064),(1740,140199276650655),(1741,108312969494662),(1744,14430150857),(1745,1121528813467664553),(1746,140754602934431),(1747,77078319276470423518953631),(1748,13134824933800324931652),(1749,631416521654252709094529433630),(1750,1603340298196131908),(1751,1556649),(1754,1837530228068040750),(1755,132506722255023),(1757,9335169515514481582200),(1759,9150670547930928717944),(1760,604183655912936430039030988932),(1761,9187469458837173674137),(1762,1148557009039925461),(1765,38388006895683750760775712),(1767,4464580490782197825604),(1768,1148554810352189537),(1769,122408425186410819356295234),(1770,119688342092277903713206338),(1773,228706539577417),(1774,8855446076609772716231),(1775,12987070831177568526368),(1776,314474552489441282384118153236),(1778,122060220809287),(1779,1032479775865302696979031826500),(1780,959366236432547868),(1784,8560262142083443769477),(1785,122060489294039),(1786,73752444949314404689027219),(1787,1589821251701587988),(1788,29319919527918515347783700),(1789,1860056473280561214),(1793,9445881522748665798861),(1795,9003074085041039106244),(1796,1360019),(1797,1384595),(1799,53198639737299335484866695),(1800,1144046262788169902),(1802,1067478469435760772),(1803,12986944721041146249247),(1804,104465551450281),(1807,23690420328),(1808,4464580493531580956704),(1810,14020088513050138124341),(1811,1153058410180829337),(1812,127554691563656),(1813,77379554463060768935116959),(1819,8120721461),(1821,1153058410180812953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2550303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16240b6897d0039 0x20c4e9416d847a 0x27ba4bec2a102da 0x25f40b68b2185b2) (w 0x196c6a6416d847a 0x2f2e16e823c92fb 0x25aa5e7c66707cd 0x39c4f04c2d838e)) (q (w 0xb6449d4c459292 0x27411e8caf85ba 0x353616e893a9983 0x18144f08a9918b9) (w 0x13726bac01d05b2 0x1f740648d9d910a 0xa424b886f085e 0x71c5de4d9f93c6))) (q (q (w 0x103c4ed878512d6 0x165c2c98d9f06ca 0x35fc4f789e111ee 0x2c5425a809d1aea) (w 0x2ac44738aad092e 0x1fac06c874b11d2 0x330400e823d02da 0x2a62660c23d05b2)) (q (w 0x274469b8d759b02 0x144403f8a189b63 0x25546d88dce9433 0x29ac24b86051796) (w 0xb25e5c16d1982 0x27445e58a771b02 0x350c5204bcb9982 0x71c518896b132a)))) (q (q (q (w 0x39c076895512ee 0x2ab425b84b501b2 0x27b447488e7162a 0x2a545358bcb0e96) (w 0x5b466089d11456 0x189a0b6c57f092e 0x12a515c66d0d46 0x255c3b587eb01b2)) (q (w 0x15fc16e82a10e82 0x25aa025c16d047a 0x25644b38bcb8382 0x350e2888d8e9983) (w 0x1f822f6c5110bd9 0xcdc16947e18ed6 0x32cc10087e1084e 0x3641618ca7180e))) (q (q (w 0x15fc26a85890fd6 0x2e62659c2a10e82 0x29b66c08a6d0f7a 0x31a45108b410719) (w 0xb45e38a79096a 0x29b46c082a1092e 0x1d040258cb3003a 0x27a2025c16d0afe)) (q (w 0x24ea1c6c95101ce 0x2196432893301da 0x28864f180e71295 0x25b24cbc33d132d) (w 0x24524c6c98d1a92 0x66c0dd883f08d6 0x8cc04889209733 0x5e40b9814f02a2))))) (q (q (q (q (w 0x265c36888e50452 0x1edc1c68b990ed6 0x27c46c3833b0f76 0x16243b5857f10ca) (w 0x36920a7c7eb01b2 0xb644bf89e90f76 0x24720b9c5890afe 0x28c40df819b0dbe)) (q (w 0x245a114c9b712fe 0x24621c6c1b9037e 0xe361c68959038a 0x8a236fc0790281) (w 0x3640a7817305b2 0x15fc2c482dd0fd6 0xb6436289e8829f 0x12c0a78a671806))) (q (q (w 0x5ce2bf823d02da 0xbd426f829f0ed1 0xd3c20386a10c0e 0x37c14286eb0dce) (w 0x71c0e5895f123a 0x32bc09180030336 0x23cc42688e70fd6 0x2c5425a88ef11ae)) (q (w 0x125c0b9874b11d2 0x1de45e285930b2e 0x8d419089b30d76 0x27843de8d57173a) (w 0x15fc0b6823d029e 0xd946cf41738096 0x25ac62e89db0c0a 0x2f142cb859302e6)))) (q (q (q (w 0xc3bc89b713c2 0x12c0a78caf0246 0x2ab43f580d902da 0x23a458a84b511ce) (w 0xb6424b823d0e96 0x8f40258b21047a 0xfd410382cc8097 0x78c0f586b5173a)) (q (w 0x310422a8c8f0f2e 0x1dac1508317187a 0x19e4112414f8e82 0x1a4430b416d852a) (w 0x1d140f5897c82e7 0x8f619d8acc8453 0x313214fc1e317d1 0xb7444f42f58c3e))) (q (q (w 0x11565ce8542880f 0x386214fc29f057d 0xc4c64384df973a 0x137c18645438542) (w 0xa7e150829f0626 0x5e415f824f17d1 0x40414f43138a86 0x26dc2c488f6853f)) (q (w 0xb744ea44df813a 0x27430fc93b0a87 0x1e465183c28d43 0x276c4db813700b2) (w 0xf0c02c8c608dd7 0x27a43e185f908ae 0x26dc4b589db0dd6 0x1f9408d8d9c8dd7)))))) (q (q (q (q (q (w 0xda462e836b085e 0x125c4b589db0dd6 0x71c4db85330afe 0x23c443388e7155a) (w 0x152c4af86a10e96 0x147c5aa83f113c2 0x275c02584df0a8e 0x33ec10e442f813a)) (q (w 0x1cbc2888c5d03ce 0xb4409f8b9d0e4a 0xd8c103806705a6 0x3cc07f84b911c6) (w 0x25fa375c1c701b2 0x1bac518842f0b2e 0x71c3a588e9162a 0x125c2a5895f0d42))) (q (q (w 0x27844db804b0afe 0x260a217c09d09be 0x1ecc19c86a18826 0x27b43b4c7bd0ed6) (w 0x26dc26f89e1085e 0x12c299857f013a 0x137e16d8948885f 0x27ea479c2d91749)) (q (w 0xa4411948f785b2 0xb6449e49978516 0x10bc533c2db1463 0x2d560dc8980959b) (w 0x2e665aa8dab1371 0x260444f833b16ed 0x2e6407980ff1372 0x150416c8b9992c2)))) (q (q (q (w 0x15fc56685890096 0xa142084c3d885e 0x30f447b842e9883 0x31360e38960987b) (w 0xefc508805b08dd 0x2ab427088e70776 0x27d41ca84dd111e 0x12cc003896b023a)) (q (w 0xc2e3849701b2 0x313a02dc5470246 0x11be1c889630ffa 0x258c3ee836b13e9) (w 0x11bc26e811b023a 0x239c58a8aad0972 0x48c001849711d2 0x2cfc03089f4990f))) (q (q (w 0x16c643874a967f 0x21ec62689b91732 0x151c43783f1104a 0xc217804b0a3e) (w 0x15fc5cc85970246 0x281a02dcc3d159a 0x15fc4dc805b0ed2 0xb6461e804b0a66)) (q (w 0x1da44dc405b885e 0x152c299857f140e 0xb6461e804b00b6 0x7ac647404b885e) (w 0xf244f7405b8e8a 0x147e025842f93a6 0x21ee19b83310465 0x2b365a080611485))))) (q (q (q (q (w 0x147c5a0c2d91411 0x17b454c404b8096 0x464674451f80fe 0x24bc09287648bdb) (w 0x2ca457347659a3a 0x19a45d480d9125f 0x17b62f68afa8cd3 0x24ba334c2a10cd2)) (q (w 0x269c150866901c6 0x3312071c765127a 0x17540148049024a 0x2c9c25a8d7f09b2) (w 0x23c40648b15155a 0x33a43f588e911ce 0x38e24b80e30e96 0x742f6814f12c1))) (q (q (w 0x27542a0853f0a66 0x24ca092c0e3127a 0x7449d8955029e 0x14fc2a0812505ba) (w 0x38e02580e30a66 0x3bc34441259046 0x38c16c81248bdb 0x17540d88af281c7)) (q (w 0x1752092c497096e 0x23c406c8b271a6a 0x1354257874b0fd6 0x16fa334c5c70e92) (w 0x16fe6ab8bdd089e 0x20023b2c6690039 0x3654501892f8d56 0x1764235891e95f7)))) (q (q (q (w 0x8725ccc19b038a 0x1c943cb82510496 0x3cc44f820705a2 0x2ea618c813701fe) (w 0x227c28b80f30275 0x2ea4039806700fe 0x2c9c22a8afb1732 0x1354257874b11e2)) (q (w 0x25843b585c70e92 0x14fc2a089b9140e 0x12c07187650a66 0x2c5416c81248ecb) (w 0x1d2c4788b2711d2 0x25dc14f89ec824b 0x15f44db4afb93a2 0x19e45e6457d92ba))) (q (q (w 0x287c4f489db0f76 0x25fc48e845708d6 0x66c0dc81c50bb2 0x24be3dd892e9733) (w 0x1f74357837113c5 0x6a408d879714fa 0x2c2c168897f0e4a 0x3cc25c88e3040e)) (q (w 0x2e644bd80d901fe 0x12bc0a784550632 0xc2e3874909aa 0x125c26c80490246) (w 0x78c647414f8ed6 0xc565f48741062a 0x2bec2be814f12be 0x6400b801a829f))))))) (q (q (q (q (q (q (w 0x2c540a7457d8026 0x2ab44788b2711d2 0x14cc674874b11ce 0x1d9409285410a7e) (w 0x38e02580e30246 0x1e52092c1b718cd 0xa443558227049a 0x38a0a7c7bb0cf2)) (q (w 0x33a2071c76505b2 0xa8459447658096 0x1d963b2893d13aa 0x2c540168a9918dd) (w 0x1d2c3f588e901b2 0x29f600e89fb092e 0x5845d281010625 0x25842a58be08627))) (q (q (w 0x29f429989fb0626 0xfaa189c01d13aa 0x5341294a7d8cce 0x38c189876495f7) (w 0x3e408588de8627 0x2746a640f99266 0x104c00e47658626 0xa845f48ca71653)) (q (w 0x2c5424b84b701b2 0x1a44193874b11d2 0x1d8448983d30c0a 0xc143c28781081e) (w 0x12d40648af301d6 0x2c540918003096e 0x1241c888e91562 0x1d2c4738aad09b2)))) (q (q (q (w 0x25b2193cce9092e 0xbd214fc9c5053e 0x25745f48101038e 0xa7c2a585330792) (w 0x238a14fc3270a96 0x4dc03980830552 0x125c37582f59926 0x238a1e9c1c7136e)) (q (w 0x94c0398067029a 0xf4c4af4253826e 0xc9c2a5829f13c2 0xa7e3a588e9162a) (w 0xc564e2831514d5 0x159407a801710e9 0x329c08285ad0b46 0x2fa43a08a6d15fe))) (q (q (w 0x34da07ac9d10542 0x2fa40168ca70e82 0x23a458a84b50542 0x360454c84970e96) (w 0x31a44c740f581ea 0x3d418a4105930e 0x38c1898765053e 0x180c31540f58096)) (q (w 0x31740f3873d0d5e 0x26dc24b84b506c6 0x26dc22a8bc713da 0x3d44f089b71aea) (w 0x38c1898765053e 0x339c26c40f58096 0x350469e43158e96 0xc9e29d84970726))))) (q (q (q (q (w 0x36425c8363179d 0x276c03f8a990a22 0xe441e9895f064e 0x239c58a8aad09b2) (w 0xc24b874b11d2 0x28721e9c9b70246 0xf4a207c6ab0522 0x27845e2811d0236)) (q (w 0xa7c07a809d19d2 0x12c07183130eca 0xf8c33c849281eb 0x38c47b429f87ce) (w 0x182446e431381ea 0xb6441180f487a7 0x1ff44fe453b81ea 0xe543ee8d2318d2))) (q (q (w 0xc24b83910726 0x25ac4fa83150246 0x36402584971372 0x3b462680ef01c2) (w 0x2f1c189853b01ea 0x200412b8454862b 0x281c4f389b512c2 0x3b418a8c4d1372)) (q (w 0xc4c07a80e301b2 0x11bc26c43158a76 0x280c50888e7155a 0x12e465583631b22) (w 0x30446c5446f892e 0x136450883911406 0x21f458a8aad11d2 0x26e44fa849708de)))) (q (q (q (w 0x115459f83b3189a 0x12c6858c4d1372 0xc5429d831301c6 0x31843338bbe88df) (w 0x18260e5807f1822 0x32ac299873d1991 0x1b446b946eb896e 0x260c32185550aca)) (q (w 0x20c20982d30e5e 0x2ab426c83911822 0x1824375c6eb10fa 0x1dac4f38455045a) (w 0x18264dc8497140e 0x1dac4f383b30dd5 0x11541168a07167e 0x11bc24b89b90c12))) (q (q (w 0xc4c071804b062a 0x5c402404b8a76 0xc4e05c8a4081c7 0x12e07a82d90095) (w 0x1cbc59140f59412 0x11be33383158106 0x12c07a809d1641 0x3d604e89d48097)) (q (w 0x89229dc6671645 0x1f9461f4609932e 0x346446e41ef83de 0x3ac06f81ee8dd7) (w 0x1354257897a81bf 0x7042b48afa81d7 0x15461b5855083df 0x1d9606d80e50fc9)))))) (q (q (q (q (q (w 0x14ee1b0853b10f1 0x21e2402c6bf0f41 0x9041e1482395f6 0x137402183be8483) (w 0x219c4738aad072a 0x21ec169495d91e2 0x82c32d8222936b 0x29ac0e0831293cf)) (q (w 0x21e440188e08627 0x259c5ab806091c3 0x14e43754a1d931a 0x1bae1aa84970ebe) (w 0x26da520c7e51a19 0x77c2a74a6d84a6 0x10443fe828113c6 0x27b41dd811f0722))) (q (q (w 0x226c5ea8457103e 0x1d942fa85f70fae 0x24ec28d80db01ca 0x37c4af81bd14da) (w 0x135425783b312ba 0x23c44338aa90e92 0x26dc4eb88ef11ae 0x27842ca85910afe)) (q (w 0x2742cc897f0b0e 0x12d429984b901b2 0x3d43a588e9162a 0x353206dc4970096) (w 0x36406d89db1796 0x23a458a84970972 0x27844db80f50e96 0x12c2cc897f0b0e)))) (q (q (q (w 0x36417a40db813a 0x25fc2c389e10382 0x2744db804b0b32 0x21ec0f389e681bf) (w 0x3cc471806716ee 0x152c4af825301fe 0x47c2fc40e58a66 0x35041e0845708d2)) (q (w 0x16403988e3018e 0x31cc09b8c93123a 0x70405c89db13ae 0x330c065425393c2) (w 0x17e43e482818ffa 0x154402183c108ae 0x275c47888670f36 0x137404e89e1136e))) (q (q (w 0x12c3a588e7155a 0x1a3c1084043892e 0x9dc14786e7136a 0x35bc22b891d018a) (w 0x28ac4f48435197e 0x238c03980350072 0x137402180c7019a 0x5841298b3d110a)) (q (w 0x14cc07289ed1056 0xda441980df0fd6 0x2e44ed8c5d06ca 0x125c25781c104da) (w 0x23c443388e7155a 0x3d43a588ef11ae 0x16442bf89b713ae 0x25fc2c389e10b2a))))) (q (q (q (q (w 0xd8c04e804b0b32 0x27407a8d4d01b6 0xc8438887a28087 0x278c01382d30c26) (w 0xc9c442846d0412 0x26dc4eb8ac91552 0x2ab426c8049013a 0x12e406484b511ce)) (q (w 0x1d2c4748b15092e 0x48c025804319d2 0x31c23789da818f 0x2ab426c8391136e) (w 0x10c24b874b11ce 0x3d404e8d4d013a 0x3264428c5c818f 0x324066c39108dd))) (q (q (w 0x239c556849709b2 0x31c04e89b70e96 0x102412040438086 0x364076800d131a) (w 0x2c5455688670972 0x23a447388f112ba 0x161c02184970e96 0x48c02585910b32)) (q (w 0x24f46208950818f 0x25541e1805f0f92 0x151c20487f70bee 0x27c400687db037a) (w 0x3b40778865188a 0x235c25c80e701c2 0x257458a8aad10ce 0x23a447388f111de)))) (q (q (q (w 0xab424b874b1c6e 0x16642c3857f0086 0x146c299804b0b22 0x12bc1d9874909aa) (w 0x1984591400d818e 0x17e041872f1406 0x346e740c78722 0x1cc411400d892e)) (q (w 0x25ac6608987026e 0x364076898d1926 0x10c24b8bc90193 0x14cc2cc85870afe) (w 0x4da06dc04b001a 0x37e06c80ed131a 0x36c51b807f1792 0x16642c38043092e))) (q (q (w 0x125c6e7800d0096 0xf441538608801b 0x19e4104846f0106 0x39616c804281b7) (w 0x2c5425c80e7127a 0x10c24b874b11d2 0x3600e800d01eb 0x84643d8c5f0465)) (q (w 0x9b44b08cab1b22 0x17e470880ca8483 0xb641208cab0f9a 0x152c3a588e9162a) (w 0x1e6c3a484970ef2 0x14cc1b180430096 0x70413680b90966 0x94e3e48a068483)))))))) (q (q (q (q (q (q (q (w 0x4dc59e887b0155 0x11dc24583c100b2 0x364412985f908ae 0x27f450181c104da) (w 0x1e6c14040ab818e 0x33e405540c78db6 0x39462780c70afe 0xda4120882b02c2)) (q (w 0x161c02182ad095e 0x1644206853306c6 0x341a9804b0b2a 0x15fc0e0826d0172) (w 0x31e16c89f48157 0x39459f42418172 0x12c2c381c10156 0x21b414d80828157))) (q (q (w 0x1664072898084a7 0x2bba055c0ab0096 0x2ac450087f30c0e 0xac447488e711ba) (w 0x1d7c672874b0fd6 0xd4c021804b092e 0x17e43e488ae81cb 0x65214dc1c115f6)) (q (w 0x22bc6c8814d10f6 0xd8c14d85691a6e 0xa6e0e08c930172 0xa6c54681ef1181) (w 0x26d20f7c1c11926 0x25cc6c88a2b0426 0xd8c0f7897712de 0xa0449441ef80e6)))) (q (q (q (w 0x115c0f786db08d2 0x31cc6a080590782 0x38407680df10ce 0x1d2c3f588f101b2) (w 0xd4c021804b0f36 0x15fc1b481c104da 0x2ac07285990b0e 0x12c2c88595001a)) (q (w 0x3b469480c883df 0x3940f783130fd6 0x15fc02181c10172 0x16542c885990b0e) (w 0x326055800d0096 0x12c67283011301 0x1f244c840e58086 0x246422b84690bf2))) (q (q (w 0xfbc02c80790782 0x3b406f88671a82 0x1d2c3f588f101c2 0x261c4ca83530086) (w 0x364076898d12d6 0x2ac06480e50fd6 0x16642c3857f0086 0x36006804b0b22)) (q (w 0x12c2c388f70085 0xa74375400d801a 0x2ae1b483531a82 0x299a064c6bf0dcd) (w 0x5e2006c043001a 0x3400e40e591ca 0x3bc3ee8d22801b 0x7be25c84b501c2))))) (q (q (q (q (w 0x14e469180ab0d61 0x10dc0f7875f1402 0x13640248ac9165a 0x125c71b8b15155a) (w 0x38407781428157 0x339425b8a13085a 0x2cb402482610156 0x2ac45568ac909b2)) (q (w 0x33a447488e7162a 0x1d7c570874b1c6e 0x34021804b092e 0x8d409a82328157) (w 0xc841978b9b1052 0x10241e18398826b 0x4dc02c81351a1a 0x225c1f682d9189a))) (q (q (w 0x1f743f2832d10b2 0x12434487db0fae 0x36407080ed01de 0x2b2443384b909b2) (w 0x239c4788b15155a 0x125c3a58ce911d2 0x2ac00680430096 0x2ae2e381230006)) (q (w 0x280a09ac6610629 0x25b214dc9f51432 0x1f940be82b191e6 0x3bc024897b0862) (w 0x136406c80e101da 0x2ab45648b270972 0x23a447388f1162a 0x1354257874b19d2)))) (q (q (q (w 0x10c0258749092e 0x2ac0918003001a 0x5f60738a308157 0x32aa055c0ab01e9) (w 0x12cc1d98497110a 0x3d423789f481eb 0x2ab426c839105b2 0x1d2c47488e7162a)) (q (w 0x2ac0068043092e 0x27d46a18a028157 0xbd65ca846e81eb 0x2ce45dd83311709) (w 0x604290431396ee 0x10742a88d0d0e2a 0x38425a8365082a 0x136402480071592))) (q (q (w 0x60624b84b7155a 0x6044b381c70481 0x2a6426c80490bda 0x1d2c67488e7155a) (w 0xb6c001800d0096 0x2f1c25b80ed01b2 0x12e02180ab092e 0x36407682b112f5)) (q (w 0x135425787eb0cd2 0x3402580430e92 0x5f43f5400d8156 0x7400680430156) (w 0x10e20483ba801b 0x12e15080831391 0x94c47440ab93ca 0x1d2c34184970d0a)))))) (q (q (q (q (q (w 0x1da2006c00d1392 0xc243c1417d8ad2 0x4ea0c0cd250a96 0x322c31f42418382) (w 0x330c31e42538cca 0xc9e2878b0e8563 0xcbe0e385130275 0xf921ccc3391305)) (q (w 0x8f44bf43ed86c6 0x9cc66143ef93de 0x11bc041828705a6 0x75c4f442878412) (w 0x10560d48cee8823 0x125c23085411bed 0x1d7c1828c8c883b 0xdbc0438b32885b))) (q (q (w 0x17430e40878a92 0x1aec320405d86d2 0x10c63dc8af086df 0x89228dc1b91925) (w 0xa4406d85218c9e 0x9cc661844b0466 0x199455e8b230eb2 0xb44153872f05a6)) (q (w 0x153e3bb8d308a93 0x2dfc26a879b0a91 0x164600683c913d6 0x199455e87a90ea9) (w 0xb4c5bf859113de 0x341e489eb05a2 0x8242a445918412 0x181e0f384228b2b)))) (q (q (q (w 0x24b20b6c07d02d9 0xa4a304c99b00f2 0x1052149c23318c6 0x80c11244158b12) (w 0x119c58f42038516 0x1cc514461398d2 0x2e9a30ecc93026e 0x19b431246698f92)) (q (w 0x9ac11946838d46 0x1a26357823284d7 0x2f92211c4230465 0xfdc2e246b1850a) (w 0x12142f9838f0892 0x17163e48d431432 0x350c2e28565071d 0xb0467a8422871f))) (q (q (w 0x88c1138265180e 0x7ac03f86730583 0x171658b8c688847 0x311a160c1eb0581) (w 0x78c11946eb8f72 0x78e16182bf0546 0x68c6774715861a 0x1b8e34b86e28347)) (q (w 0x914129800f03f9 0x1d963908223044a 0x68a3bbccd10969 0x1c4413841a38b12) (w 0x1e0e142891c84e3 0x1dda3edc1ed0711 0x1454587477786d2 0x15542b2859c8fd7))))) (q (q (q (q (w 0x2eec12e8a288fef 0x26d404182910552 0xb5c4a9481f8412 0x112c4cb85209047) (w 0x20c09a82a7157a 0x148626a81358412 0x343c4ba482b8cc2 0x200c05c8993038e)) (q (w 0xa9c4cb825c9067 0x8242378083172a 0xd6242cc6611056 0x183c658839501c2) (w 0x22dc46b84dd0972 0x24044818aad1662 0x303c66981dd11f6 0x1a442cf854706d2))) (q (q (w 0xe5442e4359892e 0x2e8446984dd1962 0x22cc45d8aa9155a 0x73c30780e101de) (w 0x167c2a383590e22 0xd66348849706d2 0x2b6c03f81c7027d 0x208c2cfca3f0b8e)) (q (w 0x2e844828d5a90bb 0x2172436cd250a96 0x25d41808a2706b2 0x125c2c8869110da) (w 0x3646384359801a 0xda44cd84b9125a 0x2cc424b859f038e 0x217648188d71202)))) (q (q (q (w 0x182409b48859046 0x73c55480d911a6 0x167c0e383690c1e 0x1826348800d092e) (w 0x46444bcb0d1325 0x3894388860912a6 0x21b44ba8359110a 0x2a2c3488591092e)) (q (w 0x21643e68359801a 0x18260068a9114ea 0x364076832f12e5 0x3cc03388c090b3) (w 0x71c1218241027e 0x2e464484b8910b 0x264431b890d162a 0x10b44b981c7110a))) (q (q (w 0x2a3c289849710b2 0x2bb4120810490b3 0x41628985c7131a 0x22164bc81c71599) (w 0x5cc25981050c6e 0x171c06c82b7181e 0x2b2424b869110da 0x240445b8b3111f6)) (q (w 0x2382082c30119a6 0x28744c3806701e6 0x2e409f88d90276 0x21b42e38d31131a) (w 0xda444284970b22 0x144c2e381050972 0x2b2424b869110da 0x334c4808b3111f6))))))) (q (q (q (q (q (q (w 0x322082c5910602 0x41442c40c984f6 0x3640e741058b22 0x71c56683690276) (w 0x2a3c348886d12f2 0x144c08287110ebe 0x4162e38591092e 0x16443e582d712a1)) (q (w 0x303c1438942839f 0x12e242cc9570ebe 0x216415b82af07a6 0x334c47d89011662) (w 0x125c16b89570ebe 0x1f0408281cf0602 0x25a082c5910f96 0xb5c4aa41cf8a26))) (q (q (w 0x18240828591039e 0x2884197896e820b 0x73e15680d901da 0x3cc56a806710ed) (w 0x71c121898f0276 0x13644898a388487 0x2c545fc80b90972 0x243448785470a72)) (q (w 0x34142cc811b023a 0x71c121863717f6 0x25bc3af8a1b0a26 0x252a121c497085a) (w 0x73c180824305ae 0x73e2c887c114f2 0x1652121c2d70b21 0x73c53b432f8826)))) (q (q (q (w 0x1312082c609020a 0x14820e7c225073e 0x208c41983d38cda 0x4142c8879b0f9a) (w 0x28a2216c00d1522 0x324c03982191c12 0x34444344219826e 0x11a416783c10642)) (q (w 0x24b415481a5050a 0x16403980791452 0x2ce43fe8e290722 0x28fc32d845503ce) (w 0x264c54585910602 0x165600687c3161a 0x9dc4108323069d 0x764011822703c2))) (q (q (w 0x213440a82bb02ce 0x221c38d88390d32 0x34942a5886d033a 0x19cc2cf897501da) (w 0x264c2ca83b300fe 0xc043028497161a 0x343e18a8b0b22 0x59e36883b08047)) (q (w 0x19cc0f6837d0c4d 0x2a4c011882283c3 0x345488105085a 0x82412940238b22) (w 0x94e26a832e820b 0x255a216c87b0a99 0x1f04129454d85ae 0x30b44ba40238046))))) (q (q (q (q (w 0x16022cac0d901da 0x82458589930b12 0x167e1b4891b1146 0x167c304cc0d147d) (w 0x1f5418087cf14ea 0x164454882d712a6 0x351c006802314d2 0x8e01187d50f9e)) (q (w 0x161c6248c39153d 0x17b43ef46378a7e 0xac62480491202 0x14fc18084970686) (w 0x94c01146378c6e 0xb4c3d48abc8d33 0x199438dc2090106 0x8e01186990fbf))) (q (q (w 0x18da34cc2d71291 0x32e41ae46378602 0x1076076841c9043 0x14dc1158aaf153d) (w 0x3bc00387dd135a 0x28f229bc53d01c2 0x196c71448398372 0x21a635e8b6c90b3)) (q (w 0x151e2a3853916d9 0x8e00680231409 0x1f7c011486d84a6 0x1b7464a402390da) (w 0x14fc24b875f1812 0x2c5456488a30ba2 0x14fc24b84b710fa 0x11ac2ed46dd8b0e)))) (q (q (q (w 0x265c65e486d8366 0x28a45bb82070662 0x71c51e813701e6 0x2b4a442c99314d2) (w 0xe242f2862d1b22 0x71c6428afb16a6 0x1c3a44dc14d01e6 0x226c2ee85e104ae)) (q (w 0xb3c10c821510f6 0x53409d80d71762 0x1e451482a901e6 0x28f4257888500ce) (w 0x8564c98a69038e 0x25d4180885d19a5 0xa0212bc75f0f4e 0x3cc5148b77066e))) (q (q (w 0x177651e879b026e 0x19c2f0ce0b1451 0x95c53a85dd10bb 0x28f44c982151516) (w 0x20cc3d38975038e 0x34548875f14d2 0xe4c6a081ee842b 0x14e458a8bf909b2)) (q (w 0x46c08e890d121e 0x2fec69885991a0a 0x125c4198a3f042a 0x2a441808a270046) (w 0x7be0068a690b22 0x217210ac5b11b49 0x34630825780e6 0x95c0f388588a73)))))) (q (q (q (q (q (w 0x3422a835914ea 0x7bc5498a910a72 0x254c0068a69140a 0xcd462f41ef801a) (w 0xcd631b8a9284af 0x342cf8d4714e9 0xc8a1acc5910602 0x46c08e836b0fba)) (q (w 0x162420a891b160a 0x2c342ed89931146 0x48411a81b7050a 0x14fc513849708aa) (w 0x13542e383b30a2e 0x4865458465095e 0x48229cc44b0c9d 0xd6454584650dde))) (q (q (w 0x342c88301066a 0xd6600686088243 0x1a5c348885506e5 0x12dc6ad80ef000e) (w 0x47458a8ab11236 0x16242c084151146 0x1e29f8301092e 0x225a2cfc8990ba1)) (q (w 0xcd41ac8a8b000e 0x289c4a981ef0242 0x16440068a91140a 0x16440068a0505ae) (w 0x7be3388c7c8243 0x1d9219ac6650eb5 0x1c84104810510c6 0xc9c082c6651356)))) (q (q (q (w 0x8c15684d503de 0x4121acc5910242 0x13541d9810583de 0x4840118591055a) (w 0xab426a81048b63 0x18dc0eb89568bbb 0x16c456e85dd0fd6 0x19dc3ad8591001a)) (q (w 0x4122d8c0230242 0x17742c846098fd6 0x1d9609080230bbb 0x18dc49a823d12ad) (w 0x2b744a88725000e 0x19ec58787eb0eaa 0x164400687650766 0x16c400181210046))) (q (q (w 0x1c304893c800f 0x4842c882ad09aa 0xccc5c240078046 0x302471482251412) (w 0x2c8c16686bb07a2 0x1d6c3908725116a 0x199410489ab020a 0x14fc25b887d1592)) (q (w 0x1c073824313f6 0x1644156849709aa 0x1e1ac81210046 0x4844aa87eb0bb9) (w 0x281c16b80070046 0x2db2003c591000e 0x71c10c402383b6 0x164406c80ed12ea))))) (q (q (q (q (w 0x872090c00d14d2 0x61412582510266 0x1e5a0edc3191832 0x27cc2f3824b048e) (w 0xaa40ed811511b2 0x104c04182190e56 0x76e10481c1136a 0x1aec041872f0c85)) (q (w 0xcac26c87a50722 0x2b240ed89930b32 0x48425c887d155a 0xab424b84af0412) (w 0x2a4c51f83690b22 0x1c5348a050f7a 0x330c5914121801a 0x20c116872f157a))) (q (q (w 0x17820edc209136a 0x71c6498219947a 0x8f606c80ed12ea 0xe441b74243801a) (w 0x2ab456484d90f4a 0x82412184b910fa 0x76c4c985990656 0x1f245498a050242)) (q (w 0x164424b8a690f7a 0x3451f8369000e 0x1e6c33087d28243 0x2c3454941db8b8e) (w 0xd6600681db0667 0x28520edc1db0241 0x2ff411583f9072a 0x7fc45188a5162a)))) (q (q (q (w 0x2c1c3dd8a8b08ca 0xd644c981db1526 0x1c3bc8591092e 0x3451f8369144e) (w 0x14843e941db8242 0x2a4a115c5c70f36 0x4840ed822b0e36 0x872090c00d12a6)) (q (w 0x1e44da81e7051e 0xa0413982d283b7 0x1f24115c2090196 0xf4c3e943598f7a) (w 0xd661ac836f8f36 0xd64549865b0e35 0x1c0908a75001a 0x1e6c1434121801a))) (q (q (w 0xf4600387c906b3 0x28f407983131451 0xc92189c1b912f6 0x61c3d2843304c6) (w 0x224c61d881d1222 0x26420a8a9f0812 0x6a44628587092e 0x354459c40998656)) (q (w 0x61e0798a2916ee 0x1e6c1e880db0fa5 0x4f407f818681b7 0x1354257831301b6) (w 0x25d4302807f055a 0x342c88a69083a 0xf443cd87d30cf2 0x2be206dc00d140a))))))))) (q (q (q (q (q (q (q (q (w 0x16640c3c39106c6 0x17c44c983e907d6 0x14442ca80b91006 0x98e339807f092e) (w 0x157425a8dbf07d9 0x1c9c30343258a66 0x30e39e87970186 0xe444518b150649)) (q (w 0x30c29985d50f32 0x264c0d4802b05e2 0x125c26a84af0626 0x1a8c2c3867300fe) (w 0x30e534841d12ea 0x98c3cd8a050fa6 0x1c2c880db14ea 0x22407240db801a))) (q (q (w 0x24b40e280710512 0x22840ff845708d6 0x105454f8533155a 0x1c607f8589092e) (w 0xb341538ac11579 0x3cc4ce8a2881cb 0xab426a84af12f6 0x16242f789750c0a)) (q (w 0x164424b83331326 0x1362131c00d14d2 0x7fc4508aad019a 0x98c0e2892d08d6) (w 0x264c2c485ef12ea 0x164453484970666 0xf5438d40cd801a 0x3fc047813d007e)))) (q (q (q (w 0x17bc4ba80cd03ca 0x125c19989930b12 0x2a2c22a807f0b22 0x2a4c3de8a690f76) (w 0x1c3bc800d160e 0x308c0ff403f81b6 0x1e5c4c9846b0a66 0xa3c1238b13125a)) (q (w 0x189c113872f06c6 0x115435781e70c4a 0x23e39e876b092e 0x23a131c6731a3d) (w 0x2a2c01f8a750ce6 0x1ef4534807f0f76 0x1de406d8b071526 0x254c090800d000e))) (q (q (w 0xa24119403f801a 0xb5c502408f851e 0x164401f800d01b7 0x254c11e8590807f) (w 0x4d2090c00d14d2 0x147c415423d8cc2 0x64a192c57f0c0a 0x2cf40ae828f0c5a)) (q (w 0x155408a89f30c86 0x260c30e83910ad2 0x1cac39782a909ba 0x104c55689b505a6) (w 0x12e443e82090106 0x264c51f836904da 0x125c257859906b2 0xfc192857f055a))))) (q (q (q (q (w 0x5760068591000e 0x264c0ce817d12e9 0x66c0ae8a93042a 0x15fc01f800d000e) (w 0x166457e815c842b 0x14cc350415d801a 0x355c19c876b096e 0x2e4438c82ba8673)) (q (w 0x1e542f2813e87a3 0x9341278251018a 0x24b40e5807910a6 0x21341a78277050a) (w 0x25d417f8339110e 0x355c1908b9d02fa 0x2a2c10a815d1526 0x1c2c88497064a))) (q (q (w 0x29a42bf8953007e 0x242a0aec121001a 0x17dc2fd8555088a 0x29a451f8add199e) (w 0x24b414789b4842b 0xd3c0bf81ad1326 0xf440ec821d04ee 0x17e42b4897505fe)) (q (w 0xb4c22b80590642 0x138410483bb077e 0x221c441884d0fe2 0x2e451f83690972) (w 0x135c2bf800d092e 0x2e2c1e8417f8486 0x1f941b881dd0972 0x165c08e811b07e2)))) (q (q (q (w 0x264c17f80870b26 0x72c0e08975125a 0x289c24b819b038e 0x5fc50241ad801a) (w 0x6b4006895314d2 0x29a4502815d0486 0x254c01f80070b22 0x361c549415d801a)) (q (w 0x16244c980070b0e 0x5fe006857f007e 0x350c1ac415d82ba 0xd8c1b48a3f035b) (w 0x2a7c4458b150972 0x90e00684971526 0xc844d988890429 0x264c0be8975033a))) (q (q (w 0x1c01f8d571622 0x57453481210486 0x2a7a10ac00d12a6 0x21c5ae881b17f2) (w 0x8d410a81cb125a 0xc845ce82ff033a 0x125c0be8d5712ea 0x264c01f8a270b22)) (q (w 0x48412180071622 0x34534895302ba 0x85664e84b882fb 0x38a2192c49706d2) (w 0x125c10a43398cce 0x8541b18a7c842b 0x28fc56e807f08fa 0x16b42d1890b064a)))))) (q (q (q (q (q (w 0x29a4090824302fa 0x2814006895302ba 0x1cbc63b417d801a 0xe4416983210106) (w 0x2ab456484d90412 0x125c1b484b910fa 0x77452042159526 0x2ab456483d109b2)) (q (w 0x12e4443887d0fe2 0x2a4c5138591092e 0xd8c0d64243801a 0x24b417f80870486) (w 0xcac08e811b12ea 0x264c0cd81c70396 0x85451f88030172 0x345498591092e))) (q (q (w 0x34534815d12a6 0x242a0d6c12102fa 0x20042d685a30d66 0x90e22a85690ed2) (w 0x1a4c35d827b0dcd 0x2edc1f889b31516 0x51c21585ad0016 0x15940b2890b0292)) (q (w 0x1c944c185330aaa 0xb4c16887e30fca 0x235c1e8820903ba 0x221c44187f1102a) (w 0x2e451f83690972 0x1dac0908a27092e 0x47422a8235045a 0x6742c882ff0236)))) (q (q (q (w 0x254c0be824312ea 0x1c5888993007e 0x2e0068a69035a 0x242c0a4842b07e1) (w 0x14cc2aa856502ca 0x1c944c140b9944e 0x8240a3c2d305a2 0xf440ee87e50172)) (q (w 0x12e444387f1102a 0x289c0038591092e 0x2f0a05cc03f001a 0xda451f807f1a86) (w 0x24b404380b906c6 0xbfc0ce800b0396 0x47408d824312ea 0x2c4422a8993045a))) (q (q (w 0x254c01f8591092e 0x4840be800d14d2 0x281400381ad0ed6 0xbf404c400b801a) (w 0x3aa043c9930056 0x6e404340998b8e 0x2a4c20e8975144e 0x2e64ce8516810f)) (q (w 0x3cc07f81851452 0x10744ba80870132 0x3426a84af1526 0x171c3028591055a) (w 0x26606c8098810f 0x14dc1e180450775 0x125c1b48c6908ce 0x2a2c03880cc81d7))))) (q (q (q (q (w 0x3ac51f807f18c2 0x222c4478b1509c2 0x171c5138007153e 0x264c0e2892d0f36) (w 0x3b44ba80990372 0x1c600680870b22 0x28a41168207028d 0x25ec51e845501e6)) (q (w 0x13542578ae70a66 0x3ae3b585c7001a 0x2a2c08bc285022d 0x1154400814f0d1e) (w 0x235c1928a3f00fe 0x2a7c573888f0a66 0x3407581c5125a 0x1c40038087007e))) (q (q (w 0x15040d88c5080e3 0x125c03889751886 0x254c5028591001a 0x1c6005815d001a) (w 0x6e44c982b50055 0x25ec549841d12ea 0x1354257808781b2 0x342c885c701d7)) (q (w 0x19c05c813e8243 0x171c4bd80f31452 0x25d451e84af09aa 0x16441568a93083a) (w 0xcfa05cc00d0c0a 0x1dbc06e82cf045a 0x14cc20987930e56 0xac19582f11aca)))) (q (q (q (w 0x2e40cd81b91326 0x2a4c20e89750242 0xfc00680070b22 0x1b2c3838a3e8173) (w 0x14cc2ae890b0c26 0x24bc35582911712 0xad458241218632 0x484545828508d6)) (q (w 0x8d419180ed12ea 0x264c08e87dd08aa 0x66c0e281b9125a 0x3b407789750132) (w 0x1c2c8849701c2 0x2e401f800d144e 0x61406685168133 0x17bc4ba8a3d01e6))) (q (q (w 0x103c5458b0d1326 0x1354257845512f6 0x340038591092e 0x2e43cd85c7007e) (w 0x4862078454819b 0x51e05c803f000e 0x1bb4299868f1001 0x229c58a88d7096e)) (q (w 0xa1423585d91146 0x17bc4ba81c5125a 0x66c5458b0d1326 0x2e404c8147019a) (w 0x1c2c8800d092e 0x2c0388a05007e 0x2e006895302ba 0x1cf433487270d05))))))) (q (q (q (q (q (q (w 0x1c40f380dc80e3 0x1c639e86a3072e 0x1c1204cc79b0455 0x159448584770d8e) (w 0x19b435180710aaa 0x26ca038c00d0132 0x159448585ad0da2 0x1154357878f0aaa)) (q (w 0x1cf40388a930ed6 0x5e2038c00d14d2 0xfc038409985e2 0x34003800b14ea) (w 0x8aa05cc17f00e3 0x33626a83130cda 0x8cc22e825b105d 0x1dbc54586af11ea))) (q (q (w 0x1e4c5b187950eba 0x60a06ec73d144e 0xbcc06e8533010e 0xcac46282f105fa) (w 0x3344c981a90056 0x12bc3cd841d12ea 0xfc003859109aa 0x1c42e3800b14ea)) (q (w 0x1152043c00d12a6 0x2e742df40cd8632 0x2d0c3c986af0aba 0x2c343b5873d019a) (w 0x3342f78974819b 0x21c5498b0d1326 0x1c2c8849709aa 0x340058a75007e)))) (q (q (q (w 0x281405c80710b8e 0x2e2c882d7001a 0x94a01fc00d140a 0xfc00380718f72) (w 0x2e639a89aa810f 0x1e0438007007e 0x33600e80870171 0x17420a3cba11885)) (q (w 0x113c6ab41498b8a 0x15420aec76b0f62 0x1cac640416586a6 0x3364ff80cc82fb) (w 0x26e20bfc6c70c81 0x60e3cd84d5065e 0x1de40c18aeb0ea9 0x33606686450e6a))) (q (q (w 0x242a0c1c3c91371 0x1d43f741858a46 0x90e35f8b6c835b 0x1e8c35f86bd04e1) (w 0x2a2a138c32d0f4a 0x18a213dca750c92 0xe22191c37d03ea 0x115c5e6423b8476)) (q (w 0xcb615482cc864b 0x824112807f0269 0xd4e369863c826b 0x188a1acc07f0449) (w 0x1a0c35181ed0476 0x25f211dc73d0c06 0x17421bec37d03da 0x2c541db83979146))))) (q (q (q (q (w 0x125c6218cbb0a82 0x9a45b943b78b0e 0xac6158863e87a3 0x20a1e9c52d05dd) (w 0x8241128997054e 0x27d403f800d0c8a 0x24f44dc83e99406 0x32a1f6c0cd140a)) (q (w 0x27f410487fd039e 0x1fc1f686db0c8e 0x344dc8645127a 0x27d43cd80cd140a) (w 0x5fe1cf817e839f 0x28144ea82db039d 0x8ec4fe41cf819a 0xecc326864b1406))) (q (q (w 0x26e432284af039e 0x73e0668a05001a 0x265c17182e10599 0x1fc60882250477) (w 0x73c4dc8645127a 0x343238a0313ea 0x275416d80cd140a 0x17a0e7c0cd140a)) (q (w 0x1b6c35181e1172a 0x27d44dc81cf13fa 0x27d43cd89b9050e 0x107c269894080bf) (w 0x188c0f68389082e 0x1a8c39e86030d06 0x19343258a0313fa 0x73e4dc86450766)))) (q (q (q (w 0x1fc02f8c611411 0x73c4fa89b9127a 0x12bc0668a05001a 0x33450289d505b6) (w 0x8cc5f7835283c3 0x35cc1bb8c2685c7 0xd4e15587330956 0x227c303877305c6)) (q (w 0x1cf4131860306fa 0x784501864713fa 0x27d402f8a090ed6 0x191425789b9039e) (w 0x60c0668a05001a 0x2fbc36a863c80bf 0x1db43b78d730466 0x191c1f4893c839f))) (q (q (w 0x281400689b90c96 0x27540668a0505b6 0x2a7c024859e83c3 0x2c5455688a3183a) (w 0x161c24b84b510fa 0x1c241e283bc87d3 0x239418886c90516 0x14cc2a0879712c2)) (q (w 0xddc42781cf07d2 0x181c31188bd06c6 0x3432286030ca2 0x354c39e80cd140a) (w 0x1b6c6cb89fd0d46 0x27d44dc877900be 0xa2c38441cf83c2 0x107c20b88a90d92)))))) (q (q (q (q (q (w 0x1a0c31181ed0712 0xedc4b086030c0e 0x365c4dc81cf0766 0x12bc36d8d530d46) (w 0x281400686450ef2 0x1cf44ea805f019a 0x227a02fc1e113fa 0xa041d38273065a)) (q (w 0x1e6c60887fd0196 0x19344fa89b906fa 0x73e502800d1406 0x1dcc1718353113d) (w 0x73c504876b04c6 0x27d4301837d0c0e 0x17c501864d1372 0x19140f089fd0e7a))) (q (q (w 0x60c0668a05001a 0x1e54355823280bf 0x1e4c393876f1b6e 0x28e14680a2819b) (w 0x253a0c1c1d50465 0x73e47283190d9a 0x7044ad8e2b0fed 0x1b2c0c287b283ab)) (q (w 0x1aac354894f173a 0x1eec3b58b430f26 0x78632a82e8830b 0x21a2131c87b1139) (w 0x1dbc344428d8d7e 0x1abc43d818285d3 0x15c43c741838f2e 0x71409f432d8d5a)))) (q (q (q (w 0xede20d89bc86a7 0x23943c982e90f29 0xef6170831a85d3 0x1e521dbc3b70f1d) (w 0xf1647282330d66 0xbba1f4c6d316e5 0x2e7448582a702aa 0x1e5c35786ad0466)) (q (w 0x1cf43b583e911ca 0xfac31783e287db 0x2f742d1890b08fa 0x5763de8d5702ba) (w 0xbbc06a852f0959 0xffa06ac2a7186e 0x13dc34a42ef8206 0x10262d98c1a87ff))) (q (q (w 0x5fa207c4ef1019 0x13d43ff417f8cbe 0xc8e3a28322882b 0x3012196c73d0659) (w 0xc236441786ae 0x10ce3bc879c883f 0x17b2149c30d0525 0x1eec0e7430d81ce)) (q (w 0xba639e82e8839f 0x232a1e3c747078d 0x8b43f0445d8b56 0x11f633f86e288db) (w 0x752049c4c30125 0xd5468641d58a22 0x60e39e81828957 0xe3a095cd930255))))) (q (q (q (q (w 0x80c35a438f8a22 0x10841c583d707aa 0x7ec1518233099a 0x188418e800f04a2) (w 0x1cac3cb873109a2 0xafc3a0856f0586 0x2dba0fdc317021e 0x13ec22e42038f8e)) (q (w 0xc5e0798afa8587 0x75208cc1190345 0x364c25541a38f92 0x60e472818283ab) (w 0x77a18ec6751059 0x14542a640e981d2 0x205c02389ef1486 0x77e02f87350cca))) (q (q (w 0x721eaca3b000d 0x19ec1ea41df83be 0xb5c02f43d58c8a 0x11763cd825287af) (w 0x94a0efc1df003a 0x740ef83d50dd6 0xf566d6800683bf 0x2a1c5478649000d)) (q (w 0x205c32283d48957 0x23f444188b90956 0x1a1eac49706d2 0x205c0f7864514de) (w 0x27641ea82530f72 0x7422e801d03be 0x30ec1948cb6800f 0x1aec2c38c5b0fea)))) (q (q (q (w 0x18f45498391117e 0x8246a28b230ca6 0x77e36d864514fe 0x254a129c72b05a9) (w 0xf5600389eb07ae 0xc4c4ba841d0665 0x27ac26a84af14d2 0x29fc02f800b0c8a)) (q (w 0xc4e1ea801d000e 0x1914324881f1515 0x180c30382628667 0x200c51f833314ea) (w 0x2c32283d50626 0x1c53f805f003a 0x77c31a883a8627 0x28fc322820908de))) (q (q (w 0xbf453f800b042a 0x2a4c2cc802b05e6 0x19241438a3e83bf 0x27ac53481df1516) (w 0x264c53f805f0016 0x77e00e80070626 0x125c50c81871a85 0x85451f8287030f)) (q (w 0x166400e83d503be 0x1c18989931526 0x1f4c061836e83bf 0xbcc17e853301ba) (w 0xac4628d6505e2 0x166453f8a690352 0x29d400e83d50656 0xc4c4c98a9303be)))))))) (q (q (q (q (q (w 0x30e00389eb00be 0x166426a81870479 0x264c549801d07aa 0x30e06180070626) (w 0x1b541d8827316ed 0xa1c06587fd0502 0x13540ef8a750186 0x36ea061c007003a)) (q (w 0x1eec5e8814f0d96 0x8cc1e985be81bb 0x223406e8b9d185e 0x1dac0e781850e4a) (w 0xc942e9414f8f76 0x310c58a88a308aa 0x1fc0a789750a82 0x19144f5849709aa))) (q (q (w 0x6a42c48a7f0016 0xc4c4c9805f14d2 0x1eec00e83d5000e 0x7426a823d0186) (w 0x8640e28bbe830b 0x2674104807f12ea 0x2a2c3248a3f0bde 0xf544f58497030a)) (q (w 0x17c00e800b0c8a 0x29a42c480c314fe 0x181400383131326 0x32c36883ec830b) (w 0x17bc6fc89750a66 0x16240d4818514ea 0x264c4f5849714d2 0x7400586450626)))) (q (q (q (w 0x30c0038a7f00be 0x61e606823c830b 0x2e740fe803d02b9 0x8247148225048a) (w 0x38a20aec6450c0a 0x57453a845503ce 0x576322807f0a22 0x29d4301860708a9)) (q (w 0x2a2c0ae8a3f0c92 0x6140aec645030e 0x741ea800b0186 0x17c0038a7f09aa) (w 0x1e00389cf0792 0x8a41608c2914b5 0x1b0a005c60303d6 0x2c53a40c39062))) (q (q (w 0x2e1d986450c92 0x350c1c7803d0671 0x3384119403d80fe 0x3565ce860301aa) (w 0x1c600e80710171 0x1fc06e8d99029d 0x3b44ba801d09aa 0x1c400380e712a6)) (q (w 0x39c07589528173 0x17c05c80dd94d2 0x1c4f58a3f003a 0x7145e040b980e2) (w 0x36425784d512f6 0x25d453f803f0c8a 0x39c4a9807f01da 0x27ac038801d000e))))) (q (q (q (w 0x27ac05c80dd00e2 0x28fc00e805f000e 0x80411240b980e2 0x2e041878c07132e) (w 0x301c0f140eb8e82 0x741e480b8829f 0x6161d9882a8173 0x3520c3c0b9003a)) (q (w 0x1dac1718311054e 0x27ac076897501ba 0x17c00384af09aa 0x29d430186070e7a) (w 0x2e40c38a8b0c92 0x29fc00e803f0c8a 0x61c545800b00e2 0x7401f84af0172))) (q (q (w 0x8f2005c07114fe 0x25d426a81c712d6 0x36400e800b01da 0x1c400380e712a6) (w 0xa0436a83b08173 0x57464987fd0196 0x28fc545864914ea 0x25d40e3896b0172)) (w 0x2c073895301da 0x36400e8a7f007e 0x1c44f584d5000e 0x7813a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548888),(3,139096274690133),(4,9445746396616225054880),(6,66527433515093),(8,136902553690209),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(14,168),(15,12544240884268099248148),(17,17614319690372888063741565640496234533),(18,76473782561666368001245357),(21,4685909879624235917343),(22,125906229469332),(29,574473094970082794893888102536),(30,345768926515665459991209404285671458455705),(33,99135754550044025355288644),(35,136905573990569),(37,1482859),(40,113262449524879),(41,16980582641),(45,125906699329705),(46,309519165702374330993159118865),(47,139094060081216),(48,972888031773327513),(55,8560068465856640852101),(65,1458345),(66,178),(67,9482387620504831451221),(71,102266461036689),(73,4482949852765715331848118853501061),(74,1556615),(75,16711876777),(76,8117288054694178029629),(77,118761685926023),(78,181),(79,7859209275848755658886),(80,7305658338148032249991),(81,72845455265533977341075592),(82,1085485721589112977),(85,876596),(87,113260906135695),(88,118761685950662),(94,96718234826099057001496593),(96,604184865318429941228973097109),(97,38085258972469627871150124),(99,109959283540021),(100,111225861386506744799698991),(101,15973785769),(102,77380587606848380014919868),(105,8449622216635707965641),(109,136347495342105),(111,46246430547039911959314453),(113,119860593524904),(114,1148545461080391846),(116,19949194683203772953444356),(117,76473450466203453998923912),(122,68009309238192242403377216),(124,6678405983748827086872),(130,9445854479707673100457),(139,111225344855152483302383633),(140,3579082729299630088217),(143,9482765963555997745204),(144,1153061709319905449),(146,12987016787982039916561),(147,881516070650823149021578166292),(148,1126034062630863026),(149,945824577910313303324905447468),(150,9003002018649834406021),(151,4464580493531580858400),(154,8892375596301110550681),(156,65289336770480575704268934),(161,262463237744553761983627837444),(162,1105983),(163,15827743311141397766173),(164,250093207855174734044971270217),(165,1121530462063894697),(167,9335151479123592159380),(169,136904768659609),(177,136904567357609),(178,262470492295739760873408970758),(179,9408915955563980447878),(180,837758051981418645),(182,1085478022457639057),(185,107599010140684363212816420),(190,210023566270558),(191,132505044328614),(192,37783433354946641343717405),(193,76473782494107422701117597),(194,132502493257801),(197,118761685311571),(200,136904768684213),(209,626470505960974356167850663988),(214,905311496569036933),(233,1008926177124515936),(234,123324527485173324740878398),(235,17114800369),(237,8449369985366136922257),(240,1099010816069116068),(244,8560104494653659881605),(247,140754200338601),(249,9408870914619837137029),(251,70126147096801536703266948),(252,1148555359906676895),(253,139102516584605),(255,12986944724889504325663),(257,139104932864213),(264,8191138089630942093469),(267,1711437685778645052),(276,125907236200617),(277,139654084731049),(281,12483674284),(283,1711436584051941421),(284,12987070831177568362525),(285,1085471425924767910),(286,132505514082473),(288,1013428674085724308),(289,21103786620225480697445307646606786604),(292,75263048623324056102576276),(297,16845881510),(299,9408839379524223492253),(302,1044931881915957381),(305,1409183),(309,105015844110503),(310,122057536045215),(312,34897321296802865514502310159146617903784384561183),(316,136904567234713),(317,9150666049822886010953),(319,1153060608667254963),(320,1144046262116794537),(323,139654084501673),(326,2576145827664243249198766473297964),(329,9408654724793481027741),(331,136905372737689),(332,1080968925809049744),(333,68009383025168537241583680),(335,37222765392544992020978127761417830536),(344,9372026980913537990822),(350,36573843403009611350540319),(351,103366241058964),(352,9335097462316812542088),(353,123709487833241),(356,8560320698775009263749),(369,9408884436962718875817),(371,102762421323924269040902169),(372,9445872502353861918877),(375,707149264137011284),(378,13490266244),(379,1711436585125814331),(381,1393940870584360860621218334683927534438301740),(385,14020088513050473668653),(389,2535605765745018684318307206922268),(390,3136185199805092503558),(394,15570878633),(395,67103500276667713489936531),(398,1153058409979388057),(401,8560320698774204096645),(403,1153058408905646249),(406,9445872513899338244253),(407,139654688587945),(410,140754200232105),(412,110512261333128),(416,194071923400805),(417,38388006895679902000398401),(420,125908511432873),(422,27649843304),(424,80273342496835),(425,972863841443651720),(428,8560194570494699421849),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(435,107599010100150317097787465),(441,11953940561512800755716),(446,1099004216650047621),(449,1148555359906676908),(451,4868332964281059952614886513688712),(452,954875284611965060),(453,1026932878649892996),(454,725163654659670032),(459,1873550777609060432),(460,77380661434362020107092159),(461,1468220762757849094),(472,963883583378350214),(474,9150292209824074612856),(475,633901773896676373164203933905),(476,118760477499525),(478,860291444757594268),(482,77380587498742194661343389),(483,66498779337646440900370566),(484,1482921),(488,127558718202031),(492,118761685328007),(493,72544146368541726703468748),(495,122060287959172),(500,140203303674031),(503,6641629600186299219998),(504,15053020595190753755202),(506,112709740839044),(508,99136086627470547662479430),(509,113809252466820),(511,123709756727497),(512,120406322233476),(513,1711436585126060123),(515,657599221734514713),(516,140202431144134),(519,1139534415213011077),(520,1148554806257647668),(521,2007209),(522,968391028141875336),(523,32039670540121858879045636),(527,15717068780757343856017412),(529,9335083936124767641753),(531,1144031963700273247),(532,594282856124500891624589729940),(534,11544109215),(535,17046683700),(536,9408979025203170083004),(537,9334935305787561246772),(538,1022660578643478133876143570994),(540,15237582624165011775561),(541,8412530535465772695652),(542,1044959372793684103),(543,106696891090933873868808286),(550,7785431306752970793092),(554,17114169513),(557,9150490364358582894712),(560,106390158035979087915786269),(561,64079746868077093224218708),(566,1148557008100016303),(567,13490503849),(574,309519165997544756919495245870),(591,983027757818548728225922727940),(608,1080989268317249641),(610,1144046262788145329),(613,990910679573102740),(623,1008889887535661109),(624,3481929),(642,1153058409375604949),(653,6235715655576512004231),(668,1076477972109123721),(669,7305671841799350550600),(673,98964167098393),(675,2535563671855448907461402672087084),(676,9372067519906448744614),(679,38388006850641155940950047),(698,132502896582792),(699,1135030266232471708),(701,9187451443338951557268),(702,981897982155915292),(704,106390084249006641368277023),(712,761165517469425716),(718,981897982156111924),(722,9335065929974743072916),(727,1013428127752511641),(734,8560320698775009566884),(737,720662262310903941),(751,990909029500002437),(767,73753367372096930460311721),(768,1099010816069116100),(771,9335097462319832473769),(778,8117526774614708363397),(781,8302025742199402438809),(783,98966248038452),(787,1062977070777794724),(792,118211594494105),(796,1076482371162357927),(807,963883583378350217),(820,9335178533710396661980),(823,1153058409174278345),(835,76171182140357687318487176),(837,140203907653798),(838,122060220833945),(844,1008889885857685557),(845,37782916796576829731733536),(847,13429788193594314162220),(856,2535581005434108737882547497992209),(858,1080994217999302828),(859,1535796199658586172),(860,37782510954692559136620573),(864,1648379043718479918),(876,1144046262788145326),(878,38388006967742993730805780),(879,7969754636150751002769),(880,136904567349449),(887,29319661241973536102719517),(894,9408938480159858057363),(906,9002826355171669549204),(909,141304358830249),(910,1139534415213011092),(911,9003096601389706879145),(954,1099002568590942395),(955,267426484283635825972804730953),(961,6641476447008549404721),(963,1121530463204860057),(964,9335025395928627650713),(966,309514329740872988338164072470),(970,1153060608667254972),(972,38386973855493775927328800),(1003,1751936540138848260),(1004,12986944728738130296861),(1005,69218825511269061470003365),(1006,1787965337157812228),(1007,141304358969513),(1010,1842008532686258180),(1011,117110136324243),(1012,1720444882952634419),(1014,1121530463204745369),(1015,720662262310830213),(1016,3547445),(1017,1711437685778645084),(1019,9335065932723052249140),(1020,8154005873315648503840),(1022,15369552041),(1026,14093884496544566591535),(1027,38388006954232195318456352),(1028,4464621016580968988740),(1029,9187491977934352736390),(1031,122060287959206),(1032,711647912471830561),(1033,136904768676053),(1036,972895731106242695),(1040,109413353537668),(1041,1116976278525190197),(1042,14352044320389790793794),(1043,14499618272979467206722),(1044,1783483730447679532),(1047,1842030525603495980),(1050,1121517267924459668),(1051,3416373),(1052,761195758737367173),(1053,15973810342),(1054,1153061709118578910),(1055,4464580493531446640672),(1056,140204713058494),(1061,106390158108042179981795401),(1062,3547457),(1067,3252551),(1069,309521886043794948981476966473),(1073,127558516547719),(1074,810733705034899477),(1075,3514697),(1077,1031445275377049801),(1078,12987016787981905371153),(1079,14610298737421724516418),(1080,37783433305411992103944221),(1081,80273342496875),(1082,92368775725188),(1083,1026900988382969956),(1084,900800198816596040),(1085,12819202207),(1087,8154005873315648618528),(1088,1482918),(1096,954816452953907229),(1098,954843394345042004),(1102,1556652),(1103,80273342496832),(1108,76473561164703735578198173),(1109,13909313446075121041416),(1111,1134987379439861884),(1112,1143994578694602878),(1114,1121527164670066785),(1115,3449189),(1116,3481957),(1120,1080944183911415920),(1121,307042983687519092713074475052),(1126,963850593599782998),(1127,1531339877957410836),(1128,17181909221),(1130,4464621031974131597329),(1131,3481969),(1132,118757994471557),(1135,684627416702812184),(1137,810728206269186100),(1138,139100905914525),(1141,1148541614534877394),(1142,77380587593325485431103688),(1146,4686022487208448499743),(1147,123153423269941),(1148,8892362091552025682056),(1150,12544240880419607224340),(1151,977398225181523992),(1156,3137877),(1157,1117012568181407864),(1165,15385147560759206117436),(1168,981897982155882520),(1171,1013429776953188487),(1173,1711436585125765173),(1179,1031441426146336915),(1183,9408924968811891458255),(1191,1153061709319880876),(1201,123708548317337),(1202,77380144857964065217847501),(1217,77380587633871626241040558),(1218,711649014467035166),(1221,792726454156722311),(1227,132503634845865),(1228,132504440135849),(1229,111225787599526599590420497),(1230,1026931228040044679),(1231,631425893449098665299034153170),(1232,77380587633871627382128813),(1233,77380587633869974691815598),(1234,515036254945552998896938057792),(1235,98966248038464),(1236,15385052987366054699085),(1237,140754200461481),(1239,5192923328738667914020240177209492),(1240,257519336601526065335468851208),(1242,11544084639),(1245,1080983771162443888),(1246,633901773896676373164203933900),(1253,12986944723789992796192),(1254,1031423831812767891),(1273,792726454291046533),(1285,8117540287059636330629),(1286,17114218668),(1287,1148538315999994054),(1288,206716307120201),(1291,7859218291844841676948),(1295,12986944728737324982289),(1297,1148541614467629209),(1298,117110136447109),(1300,1116972980930379896),(1302,8855464075059792781364),(1303,73752777004220180550230217),(1304,83571004317720),(1305,8449599696438547423365),(1310,761196308493181061),(1314,972894627769155717),(1324,981902380337037398),(1328,7708197100478707265419444872511524),(1330,107598235323379625314820132),(1331,10201538613),(1336,1026940575633997924),(1344,945843343459516563),(1346,972864941223780500),(1348,4464621025928227135520),(1355,5132068674704774976970396268994613),(1357,1556661),(1358,1720444885033271358),(1359,1540282755446382614),(1360,2535603289564073879868234038550560),(1361,1153058410181042345),(1362,1720444882952806462),(1363,14020088513050473963612),(1364,3416421),(1365,1148536666665402575),(1366,3383639),(1368,3416445),(1369,8449581680390569533588),(1370,309519165702428384634585186336),(1371,38387896215219308503482400),(1372,1482927),(1373,623995533130310267332200071364),(1374,130857454428326),(1375,1153061708313116883),(1377,9445881522748330311893),(1378,1531274456680013844),(1379,9445872508950931742893),(1380,3383679),(1381,3137917),(1383,9335178530960543547549),(1384,7969952822025367494789),(1385,633901471333153050184327495884),(1386,1013428674085724296),(1387,977365239832674376),(1388,977347095474798616),(1391,8006697660041149349940),(1392,4686036011203080994878),(1393,574473094970082798742581878982),(1394,118761685852307),(1396,12580972226334580670496),(1402,1589840495839526974),(1403,38387453493361538668937248),(1408,9335065929974743187604),(1409,65288635654557348558962718),(1410,240188780329896536974230421536),(1412,16711852233),(1413,17114120351),(1414,17114144927),(1415,1153058408301666473),(1417,17114218655),(1418,3416405),(1419,2892117),(1420,977365237416656960),(1421,73753182891143743537709225),(1422,9003002018649834405957),(1424,1144013269855313985),(1425,127558517047465),(1426,1044959372793946281),(1427,3514721),(1428,245),(1429,118761685926089),(1430,1720444885033402462),(1431,130857454518438),(1432,3449173),(1434,2576106208444534852308036787544096),(1435,1121523865061351622),(1436,1044928033289609351),(1437,9298240002412830990441),(1438,954862087519248519),(1440,139646433435701),(1442,107598235323386772274618404),(1443,9408979022453115945148),(1444,881516070503235683983752314957),(1445,1153058409979486409),(1446,689132662241525788),(1447,8006697660043565269044),(1448,8117540287063462060180),(1450,725165861937610782),(1452,4103816276144165912669568846023497614201585696),(1453,1121530463204860105),(1455,136905640345652),(1456,1121530462131003561),(1458,1044928033289609349),(1459,139104663568468),(1460,139104663273524),(1461,9371635122109512581172),(1462,262470492037476332793191841836),(1464,1144031964371361887),(1465,130857454837935),(1466,115465033918152339079348286),(1467,12752068743),(1468,1556627),(1469,9445872513898734067869),(1470,7969709598505209856136),(1471,2007206),(1473,8560262140434176327816),(1474,105015844151461),(1475,9445872508950931939516),(1478,977365239832690760),(1479,972895727750684807),(1481,8855464059666629992472),(1483,111230030337156604477898832),(1486,17114325164),(1487,29319845709414273399390228),(1488,3514709),(1489,111225344855152482161532945),(1493,1148554810352271576),(1494,8302007697010741903496),(1495,1720444882952871998),(1496,1728678),(1497,9335052421375286984858),(1498,77380587521269540660576461),(1500,1148557008301629628),(1501,1044931881915850887),(1502,810733703222796349),(1507,22885113960),(1513,25569468520),(1515,7969952819276588228756),(1516,136905574195425),(1517,139650795937950),(1519,959376134184804486),(1521,127558718374054),(1523,99135939067026007887781958),(1525,14228447316),(1526,9335151503865355395219),(1527,102266125492391),(1528,1126034062429560979),(1529,136904768659657),(1530,167),(1531,12101951378660031799366),(1532,3449175),(1534,3449161),(1535,257520848090832965900827885576),(1536,257520848090832965900962103304),(1537,1153061709319880926),(1539,139100905971886),(1540,14093884498193632993367),(1541,16443228326),(1542,1148550409620889753),(1544,1368128),(1545,8892344072204908544196),(1546,37783433305411993916112928),(1547,139654352773268),(1550,12618144956902162448454),(1551,14056905430107817787460),(1552,136905573982409),(1554,1139531116677685405),(1556,9335097462319832735908),(1557,12544348973408069525524),(1560,77379554490087314904318097),(1561,118761685926095),(1562,136904097587413),(1571,140754200363189),(1573,77380144799411771899838671),(1574,1013398437112578076),(1575,1026930671908069440),(1577,1013430327178879174),(1578,12987016787981905764384),(1579,118761685827731),(1580,9445818464106941382829),(1582,8412616116498780954676),(1584,140203907162248),(1585,140204578291884),(1586,127558517047431),(1588,12544240884268099321929),(1589,85768416796697),(1590,3121493),(1592,761196308224704657),(1593,761195758468890769),(1594,881516070503235676836121051156),(1596,106390084321065885277691933),(1597,1720472922714226782),(1599,118761685827750),(1601,39881383643390443131807643919503704200),(1608,9002984002601856114836),(1611,13423140936),(1612,940942028867007175288410374204),(1613,15385147558010427047996),(1615,279807093712985204193264795680),(1616,12544222866021097775172),(1618,279804977834523939713378205728),(1619,1098977826827509908),(1620,117108659953811),(1621,102767107283307751627292692),(1622,38388006841633956014825492),(1623,98966248038465),(1626,9335065929974743187652),(1628,13356122247),(1631,500916249433740747871160036878566971506754),(1633,1144046262788087982),(1635,134706148212902),(1637,136905574064329),(1638,136903493492905),(1641,14020088513050473963580),(1642,130857051668551),(1643,1720480069539831902),(1644,1049457474863251634),(1645,16711983320),(1646,136905372737752),(1647,348491185633614272747359012979740235178194),(1649,4612231011163079073852),(1650,4686036011203080978492),(1653,633901773896676373163666931885),(1654,1022438075987951764),(1655,29319919527919614859411478),(1656,959377232891158676),(1657,7969952822025031950489),(1658,124807187701924),(1659,124806717800596),(1662,9335025395928628043977),(1663,1458311),(1664,5030552625516973389041000359534712),(1665,1139528917520195737),(1667,14020088513048594579485),(1668,72846340893922941463986312),(1671,38388006850642804872568861),(1673,14130498728526183006240),(1674,96718751334932020552007711),(1675,140203907653830),(1677,8043748802220925706372),(1680,9003002018649833898131),(1683,130857454837958),(1685,73752444949314401467441285),(1686,314474552120375782775898505247),(1687,136905372737737),(1688,14093884498192089227295),(1689,1121527164669984865),(1692,972895731106521223),(1693,8412616116501197168692),(1695,1148550408144494758),(1698,140203907629225),(1699,140203907653801),(1701,126035128867289459990429732),(1702,810731503931105332),(1703,99136086640987943144554504),(1706,140754200223957),(1707,1153061709319749822),(1708,9408852908469007302810),(1709,14020088505352482988085),(1710,136905372639385),(1711,968371786755506323),(1712,1531277205727518788),(1713,12987079838376621940768),(1714,314466089898014508338383159316),(1715,77078171589914098054824056),(1716,9445872510600199241915),(1717,1153061706366836926),(1718,65289669037080275546341511),(1719,111225344864159680946511889),(1720,9150589481488032718968),(1721,119860593524800),(1723,12752216230),(1724,12987070831176964505632),(1725,208924121587772),(1726,14020097521898996146236),(1729,999917878962176201),(1730,122060220833993),(1732,1603340298196131876),(1734,9445881516150992011440),(1737,210015244607582),(1741,108312969494662),(1744,14430150857),(1745,1121528813467664553),(1747,77078319276470423518953631),(1748,13134824933800324931652),(1750,1603340298196131908),(1751,1556649),(1754,1837530228068040750),(1755,132506722255023),(1760,604183655912936430039030988932),(1761,9187469458837173674137),(1762,1148557009039925461),(1765,38388006895683750760775712),(1768,1148554810352189537),(1769,122408425186410819356295234),(1770,119688342092277903713206338),(1773,228706539577417),(1774,8855446076609772716231),(1775,12987070831177568526368),(1776,314474552489441282384118153236),(1778,122060220809287),(1779,1032479775865302696979031826500),(1780,959366236432547868),(1784,8560262142083443769477),(1785,122060489294039),(1786,73752444949314404689027219),(1788,29319919527918515347783700),(1789,1860056473280561214),(1793,9445881522748665798861),(1795,9003074085041039106244),(1796,1360019),(1797,1384595),(1799,53198639737299335484866695),(1802,1067478469435760772),(1803,12986944721041146249247),(1807,23690420328),(1808,4464580493531580956704),(1810,14020088513050138124341),(1811,1153058410180829337),(1812,127554691563656),(1821,1153058410180812953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2550303 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x482005c3a706b9 0xb644f7803f8f76 0x1c600e800700be 0x1aec16a83210f49) (w 0xe4431f86410e5e 0x161c5568ac9183a 0x24ec41c82f48173 0x2284230895f05ba)) (q (w 0x125c69d89e10172 0xb64104800d0c8a 0xa9c17582cc81ab 0xdc472899702ee) (w 0x89412281fd0072 0x257c2998e290aea 0x24ec3ec85d500fe 0x2e416e81a91142))) (q (q (w 0x34ec4f0897f0b0e 0x8240068645092e 0x17c00e807101aa 0x1c02f82d9000e) (w 0x1c16c805e806f 0x34ec0d18d4c81ab 0x1c02f800d01aa 0xf46a640dd806e)) (q (w 0x12bc26a80d51a76 0x74003805f001a 0x37401b80710f36 0xf617a823c806f) (w 0x740f081ed09aa 0xde01b873d0d46 0xda038c741029d 0x35a41194037813a)))) (q (q (q (w 0xd8206ac741180e 0x37600b80190026 0x48639387210f25 0x28b20a7c2dd1725) (w 0xdc02f815d85b2 0x14ea0bbc007001a 0xf240bb418786ba 0xa9c1714177803a)) (q (w 0x8245ce82cd0e5e 0x73e13982808347 0x77e0038caf00bd 0x68c4ed84c506b1) (w 0x112c16c89e90c9a 0x1ff406582090c0e 0x34322805f0c06 0x740bb8037000e))) (q (q (w 0xf2c3fe403783be 0x30a416080330712 0x191425786030452 0xdc0f58007001a) (w 0x132a003c01d02ee 0xce1c282c90072 0x1cfc3b589a11585 0x2240868178806f)) (q (w 0x180c32c85bc80bf 0x8243ef854882ef 0x15642b5890a83bf 0x856133823283c7) (w 0x28140efc1df1355 0x8660038b6709aa 0x86416b81df13d5 0x740038b6709aa))))) (q (q (q (q (w 0x1db467e890a8433 0xb644fb42818e52 0x32bc16d89d4859b 0x180c0f682c88623) (w 0x866188821883db 0x1e7c19086bb165d 0x161c05c8713154a 0xd7459140b99592)) (q (w 0x73c065431186c2 0x1cc466f827e839f 0x18c05043138e56 0xc965ce8d768143) (w 0xcce10c8caf1279 0x2a9435d8cd509b1 0x77c4a943598f4a 0x8644a2873f0666))) (q (q (w 0x86600384d5003a 0xd6a199c66113d1 0xe141bf80170032 0x36e16d80da86df) (w 0x198405cc2090171 0xd541ab84d886ff 0x15642b5859c86ab 0xe164d589b686af)) (q (w 0xb9418d43898f72 0x1f7408e849e871f 0xf56143801c87a7 0xeb4321845300ad) (w 0x2b545ed831a875b 0xd6c70a80670f2e 0x4b43c48cb5039e 0x2ec4169872b054e)))) (q (q (q (w 0x158439f82870106 0xa1e70582090a0e 0x7214ccbdb0531 0xf5e10c8287850e) (w 0xf5c1f6c8f714d1 0xf5c14389e087af 0x8ec09a42878432 0x1cfc3308209019a)) (q (w 0x74066c7c90ac2 0xa1c10c84d5026b 0xf5e4178db48477 0x278211dc23b07d9) (w 0x1354143823b026a 0x11c4e241358432 0x1cfc09a850d0406 0xb644ee41358432))) (q (q (w 0x1c09a8a4f0407 0x78639e81e08477 0x1c09a823b13ed 0xa1e02389c08477) (w 0x291c11d87350a26 0x8ee10c8007026a 0xde43358e071565 0x13221f6c73f0d46)) (q (w 0x107639f85590946 0x1c2a229c5311215 0x117622186ab048e 0x132a255c1ef136d) (w 0x1cfc56189bd0842 0x2e7442044218ed6 0x253c22e8c02895b 0x168c41e445d8d96)))))) (q (q (q (q (q (w 0x24842d18d568973 0x255c7018037173a 0x33626a80cd0ac2 0x237a261c2db0a85) (w 0x2c8450444d385ba 0x135e2b08507127e 0x130c4ab845d168d 0x11762b0873f09ae)) (q (w 0xa2c36786610e19 0x1174563847701aa 0x142c67e445d8ac2 0x141c084842089af) (w 0xd7c65a44dd8ac2 0x186c3c4838e8a3f 0x15845a384a31ab2 0xef21c7c5070e7e))) (q (q (w 0x11146b58abf0c36 0x141c00485f3038e 0xef416740098b5a 0x137418984210206) (w 0x1cfc01b8b470a0e 0x2b1c06a43138ac2 0x13761bd86148843 0x148649981af1229)) (q (w 0x14de1bc850b0991 0xf4a29dc10909a1 0x2b3a08dc49f0236 0x2a1a1e9c56f0852) (w 0x7141e944299b26 0x98436043d38206 0x41c471449f8f3e 0x1eec01b84ac8a87)))) (q (q (q (w 0x42407544ad93de 0x182075c07f0cf2 0x31ca2a4c9f51632 0x248c4b3854d8206) (w 0x18628580608aa3 0x177c17a45518aa2 0x227a2b4c9f505eb 0x40c28d8a3d1952)) (q (w 0x256228dc98112c2 0x6a2bac91718e6 0x76c08380f7040e 0x76e4ac89170aea) (w 0x142c03f867307d5 0xfc504459386f2 0x1d2c4738a0306fe 0x12b201fca89003a))) (q (q (w 0x2eec188437f86fe 0x1c414586611c16 0x741bf8109144a 0x1754299803f05b2) (w 0xf244f4434d869a 0x1764232834d003a 0xfe70f803f05b2 0x258448f810318e1)) (q (w 0xfc0cd819f034e 0x2dd4504434d803a 0x28458583210722 0x3dc44f820716ee) (w 0x260448f8c73020e 0x2b24556803f035e 0xd3400e874b11ce 0x66c00e834d0a36))))) (q (q (q (q (w 0x31cc48e4207807e 0x2d342ba81fb12fe 0x6a40d881b705b2 0x74003803f040e) (w 0x7ee5448a02807f 0x14cc01f85690039 0x1d2c4788b270baa 0xd361e489da840f)) (q (w 0x7401f820705b2 0x81e43f801d05ea 0x261a030c19b00c1 0x6a40d881b70aa2) (w 0x66c03085490336 0x74003803f040e 0x19fc3408b96807f 0x25fc084807080c3))) (q (q (w 0xcec60882d280e3 0x16242c38a091302 0xbd616c8207807e 0x25fc03882a108d9) (w 0x15fc2c482f5161a 0x260a038c01d007e 0x20c169822d0e56 0x20fc299820904c6)) (q (w 0x61454787d308ca 0x1cfc26a8071084e 0x161c00e85c70e92 0x1eec41e4185807e) (w 0x15ac6b942f58ed6 0x3774222864086ff 0x9d4641446d891a 0x23941c182890dae)))) (q (q (q (w 0x25641e980790632 0xecc2e382f51022 0x15fc58681b10ed6 0x31c440842898b12) (w 0x6dc0ed81030336 0x81c1448b0d0362 0x61401f8589003a 0x25e42a6893083b7)) (q (w 0x109c10381b1036e 0x161c00e84d503b6 0x2daa0c2c185007e 0x1fc504813d05b2) (w 0x6140388a430a16 0x74003803f0b0e 0x19cc1bc83e4807f 0x61633982c080e3))) (q (q (w 0xfe04e803f0431 0x24dc1bc800b07cd 0x2e0f6850b00fe 0x27d20edc10919e1) (w 0xdfa103c9fd0c96 0x227c6cd85df083a 0x3ac0bf8339133a 0x382c11e850b00fe)) (q (w 0xf2410c40eb8412 0x3ae00e84d501d6 0x3ac01ec1ed0079 0xfc322801d09aa) (w 0x5fe009835e81d7 0x742144c2d91a75 0x79450b856f136a 0xc4419c81070bbe))))))) (q (q (q (q (q (q (w 0xa244ce807f02da 0x19142e382191c16 0x7410480eb007e 0x135401e801d0792) (w 0xf601f8645003a 0x27f2067c0cf0225 0xfc075ca030c8e 0x76c0ae416d807a)) (q (w 0xf401f84c1003a 0xfc0b6814f02da 0x2e740e7414f807a 0x2c0f5821882bb) (w 0x5745bb416d82ee 0x112c303816d0762 0x53c06587fd0c06 0x7401f8645007a))) (q (q (w 0xfe4e2803d89aa 0x53e1f5804f07c1 0x3363e4845d0199 0x576239847f0025) (w 0x241c7836f0b49 0x1cfc5a387bd0a0e 0x5b66e286af0ac2 0x41c00b836f0a3d)) (q (w 0x5b4004838f01ee 0x1cfc5a387bd0a0e 0x371435786ad0ac2 0x5b63de83128013) (w 0x27820edc03d13f5 0x76c01f82d90792 0x3340b6403f807a 0x8ec01f81230f36)))) (q (q (q (w 0x33600e8219007a 0x3320b6c2310841 0x4d2066c01d0792 0x33401e82190012) (w 0x9a41104009807e 0x2fbc1198863157a 0xf615282a306b6 0x33400e802d0011)) (q (w 0x18943c58732805b 0x181c0f58229007a 0x12fc02d86030cb6 0x1cfc11481ed005a) (w 0x33400e80090cb6 0xb65d782708013 0x1ed4394863904a5 0xda46f3403d8f66))) (q (q (w 0xb644ff403f8c92 0x199c31f405b8156 0x119403040ab8746 0x2dfc3aa406194f6) (w 0x33610486650fbe 0x140459b41359392 0x4d609a8a8683b7 0x27fa10cc6651391)) (q (w 0x16c53f422185ae 0x291209ac13500b7 0x370c4b8422980ea 0x14cc29f85451496) (w 0x9c65fa82d28463 0xf6443942898642 0x4ec46c813f01e6 0x38941848971189a))))) (q (q (q (q (w 0xa8e27d86850cfe 0x203c190857f0f49 0x8643ac42c185a6 0xc4e28087350433) (w 0x140416787250431 0x36b41b48a4a8433 0x33645378a3b0942 0x19143a68cdb1842)) (q (w 0x1a043d2890d1552 0x279471289fe8673 0x243455883390322 0x1a04342867f0f4a) (w 0x86416583210a02 0x1d620c8c3131506 0x13ac27387230c66 0x64628081910afe))) (q (q (w 0x389c3ad872319b1 0x140410c82cb0322 0xa8c1188a628323 0x24345588d7b0efa) (w 0xb4415089e50582 0x14041898a830322 0x16c34086850cfe 0x646336801c80b7)) (q (w 0x7210cc6790039 0x1b1c69342318ffa 0xb0624a84ec8547 0x2534025822113c9) (w 0x12e52b813500b6 0x305209ac6630c75 0x2eaa110c5450612 0x151455a42cb8cee)))) (q (q (q (w 0xff447684908627 0x34c1db433987ee 0x15543b68339090a 0x293c5b383398946) (w 0x1c6f98a5c86ff 0x17dc0e185f306fe 0x1be43ad43838aaa 0x1e3c1fb83fd0922)) (q (w 0xe3e3b685550e6a 0x1cd4242866f076d 0xe3e3b68555071e 0x17dc0e185f30706) (w 0xb744fb43838aaa 0x1c00483d3928a 0xce639f833887b3 0x10764fc82dd128d))) (q (q (w 0x7041c183d91be6 0x32ba1c1c5550bee 0x121c0e6876d16f6 0xe0c2aa85f70be6) (w 0xc6c30c8cf687b3 0x1e3c1db8ceb0e66 0x10863b683f70f26 0x1d04213c2d913bd)) (q (w 0xa94210445d800e 0xb9418d816902b2 0x1db41fb879319d6 0x71c2aa845d0a5e) (w 0xc3c2134159890a 0x108c4e14421800e 0xedc67584210636 0x56429887230f26)))))) (q (q (q (q (q (w 0xfdc1ec81c71be6 0x1c1c185f70eda 0x5662aa85f3090a 0x37cc1ecc00713f1) (w 0x2aa46d4415982b2 0x744748201043e 0x1a3c37f86f90e96 0x2b1c3a080d50f1e)) (q (w 0x192c1b482d913be 0x37cc4fc8a3514aa 0xff40e584910cd2 0x17dc2f9876d07ee) (w 0x3560ac80070aaa 0x3546f980070839 0x566245838e81ab 0x9540ac88d10d69))) (q (q (w 0x297439a87930f1e 0x17cc3b683f71be6 0x35606a80070aaa 0x27740b68ab91345) (w 0xce424889f705b2 0x1db41fb83fd0396 0x3542aa85f30bee 0x5b619c83d282b3)) (q (w 0x8064fb800913f1 0x277c298830f02d1 0x1db400484a31602 0xb744a2421f8aaa) (w 0x1db45b48793043e 0x17dc1c181590402 0x80606a8df30aaa 0x14c210fc2db1289)))) (q (q (q (w 0x128c580812d019e 0x804156821f0e7e 0x1db40ac816d0392 0x3542aa85f70be6) (w 0x14c41728168819f 0x15543b684a31602 0xedc33889c082b3 0x1e3c2f987530df2)) (q (w 0x2d9c3c98159149e 0x15542fb876d019e 0x2702067c0d50706 0x2dec26141598846) (w 0x80a0b4c945039a 0xdfc0b489f702b2 0x17dc3b683b70cde 0x121424383390706))) (q (q (w 0x3542aa85f3019e 0x2d9c1668b6882b3 0x33c243833902b2 0x33e06a85550be6) (w 0x35662e812713c5 0x277a093c05505a9 0x22520acc9dd000e 0x13920b4c009000e)) (q (w 0x5b62d384f7073a 0x26ec1ad8d1b1825 0x13dc00b80190026 0x8062d38c30839b) (w 0x72101c5a1019d 0x87400e421f8ce6 0xce6035801c861f 0xdfe1bc86730c4d))))) (q (q (q (q (w 0xe0e36883a90c75 0x7ee4fa81fb13f5 0x74407f83af06b9 0x203c0c6833f0b52) (w 0xaa409f8c7f027a 0xb4c133808f0436 0x2b210dc2d1054e 0x86a0c7c18f08a2)) (q (w 0x19c59c805709c6 0xa9c047818f170a 0x63e169826705a2 0x138c1ae821b16c9) (w 0xa9c1698b850552 0x1b620c7c18f05a2 0xa9c19f421b8f5a 0x99e16982d104ce))) (q (q (w 0x1e543cb876b0fa5 0x247403d89da871f 0x345c02a868a876f 0xdbc2af84c887a7) (w 0x1c943988c90883b 0x7d467b82c88843 0x5ac172831e8847 0x1e14185877c85cb)) (q (w 0xc7e00689f88617 0xaa213cbeb1101 0x20c4e0445d85fe 0x14040ef89c0890f) (w 0xa1e2438725050e 0x83444e82731075 0x445bf422d845a 0x122e180802a890f)))) (q (q (q (w 0x11f63b1876108f9 0x124614382d71289 0x4163328c470209 0x2db2256c6770eb1) (w 0xb5c4fb436786ce 0x109c4ee8287128a 0x12fe27c8da2884f 0x88c59c80730621)) (q (w 0xcba271ce0b0412 0x19cc005451b819a 0x16dc2d9859c8017 0x277c00481588a3f) (w 0xc763df831c82b3 0xe2a0f0c6a303c1 0x196c43a452f86de 0x10e20680428a63))) (q (q (w 0x1e12206c6670039 0xd8c30684cb0a66 0x1536184801a8a93 0xe5a2a8cce3096d) (w 0xe5e232853f007e 0x13922b4c2dd1451 0x13ec269457589f2 0xd741af85751452)) (q (w 0x134e1af835d09ca 0x68449084fb09d1 0x100426985ab130a 0xd7c1fa83fb06ba) (w 0x2dec16c88e28343 0x1e8c2e8875d0a66 0x23c44578ac9164e 0x19343a58ae111ce)))))))) (q (q (q (q (q (q (q (w 0x1f4c514887908ca 0x16ec28084ff1162 0xd7427684e90afe 0xfd41fd81d306be) (w 0x26142be86db0802 0x6d40d481b11242 0xfec20081a103a6 0x16ec27641a187ea)) (q (w 0x6861a281a089a7 0xc421a2ca8910f1 0x15a42bac8750cca 0x74c1a28a288ad3) (w 0x68427d850109fe 0xfec1fa85691242 0xd7427441a18802 0x6862bf81a106be))) (q (q (w 0x6841af835d09d9 0xfd420083fb1ae6 0x18ec13786d88343 0x13cc2bd426f8c7e) (w 0x15a616d8a28868b 0x21d22bdc7470991 0x14242644187830e 0x15d42038a288b2b)) (q (w 0x82433e440791be 0x13622cfc6430c76 0x2aea201c49d0806 0x2a9c53887430a62) (w 0x22541ad83610db6 0x23a4558864d001a 0x29640b488af1422 0x10041fa83fb0342)))) (q (q (q (w 0x12760c385751452 0x1a4437286bb0b3d 0xbbc268874310ee 0x127429985450afa) (w 0xd6c1b086db08ca 0x22541d9835f06ba 0x23bc46b864d001a 0x29640b488af1422)) (q (w 0x10041fa83fb0342 0x101c0c385751452 0x6c1848cd2893b 0x132c3a1810310ee) (w 0x28444748ab10992 0x33cc4718169115e 0xd7c24e81d30a0e 0x19340068895080e))) (q (q (w 0x29642ba8a29030e 0x10041fa83fb0342 0x15343c0401b86b6 0x238c00d85330ac6) (w 0x12740e9850719e6 0x3444a835f06b6 0x28444748ab10c9a 0x68452c8169115e)) (q (w 0x28a420083f507f6 0x6e20381870aea 0xfec24ec2d91ae5 0x28a42a6c40107ea) (w 0xd2c18545638aea 0x1b94376823704be 0x7c414942378ef6 0x11f4538825b0c56))))) (q (q (q (q (w 0x8dc3c2868f0d22 0x5842c28589130a 0x15e423285db0ba2 0x424268850703a6) (w 0x158c471874719e6 0xd6c1a8887306c2 0x1934006889506be 0x23c459388e91562)) (q (w 0x61c50888ef11ae 0x6c3af88b1080e 0x15d45148169115e 0xfd41fd81a114b2) (w 0x1d1c29d401b8802 0x42424e88e28213 0x2254203801b0a66 0x15d4514864d001a))) (q (q (w 0xd7c0d08a59030e 0x10041ad83fb07ea 0x4262d084e68037 0x1dda067c7bd019d) (w 0x133a0b4c7130e22 0x84c1684187820e 0x198c1cf8ae28343 0x2aa453284b483a7)) (q (w 0x1ce40234213962a 0x96e1d482a2846f 0x2ea12fc37903ed 0x2aca149c0c5088e) (w 0x16d46f9425f84be 0xc2e25083448547 0x82411982ed05a9 0xbb66db82a917e2)))) (q (q (q (w 0x13a4291844906dd 0x4a1a2c4a107be 0x4221a5c56d0ab6 0x1d1c6fa41098942) (w 0x6e418b4351894a 0x101e0cf85d4862f 0x1cf40f087db0c01 0x11262d08df283c3)) (q (w 0x13320c3c37b030d 0x3f4266447d8ab6 0xd7224ec747094a 0x363201cc03901a2) (w 0x161c6e5453b8f86 0x15d603e891c8ac7 0xe7668d839d0025 0x2fba2bac57507d5))) (q (q (w 0x181c05588e317da 0x1cf4301837d087a 0x2ae3228a2d136e 0x9bc1f9844503a5) (w 0x10642ce4135826a 0x13320e9c5230886 0x12bc2998545169a 0xdf63af8c7a84df)) (q (w 0x26da2bec591136d 0x11e42ce45858ce2 0x16143ac44838906 0x168e02389b68b0b) (w 0x5042d2c0730039 0x16c60b4885a8283 0x15f6322857d13b9 0x25e28980970039)))))) (q (q (q (q (q (w 0x26da289c067136d 0x1ce42d145bf80fe 0x17122e9c9dd0b8b 0x9cc11945dd8a1a) (w 0x2d7c1c489ec8bc3 0x179e37089e28713 0x20ea2f6c501008d 0x20a2f7c22d1986)) (q (w 0x17bc18a45f18e5e 0xe2433285f98412 0x44a1c4c9ed00a6 0xe244db4607801e) (w 0x11dc240859c8713 0x17f42d084828c13 0x159c2ce45fd8bee 0x7242fe85570402))) (q (q (w 0x28bc0b6859c8403 0x159e28787390942 0x181409a87211995 0xe8c331850f0db6) (w 0x179c4ed83ff0ace 0x12fc4db413593b6 0x1c3412a85e0897f 0x278a12ac2e10e1e)) (q (w 0xb020f7c64903de 0x37ec43e42c18722 0x174421f89e28a1f 0xe243af853f072e) (w 0xebc058439788ca 0x14fc24b8df8887f 0x178666689b68acf 0xfe01f88a318a9)))) (q (q (q (w 0x26dc2c881ef0821 0x104616589b683df 0x307a1cbc39713b9 0x19246348aa70e2e) (w 0xecc4f18c5d0d22 0x17f635d8b2c8bcf 0x1672306cd131539 0x1cca20ec743083a)) (q (w 0x14ae06884e70a56 0x14ac2668345099d 0xd1630187430942 0xdbc295c6a50c01) (w 0x238c1a2825b0b3a 0x26dc4f4843d03da 0x19144ed864d0c06 0x74c1f0425b8e86))) (q (q (w 0xde44358d850746 0x34ea12dc64504b6 0x96e250825b1656 0x7b447185ff05d9) (w 0x1d0c32282ed887a 0x276c32689e9136e 0x96c2788d3b0c06 0xb8e37e82e284b7)) (q (w 0x2fc21a2c09b11c5 0x79c314836f0ee2 0x196c301874305c6 0x196c30184a10706) (w 0x10f40f688e30bf2 0x7b630189b70cb6 0x7b43a1865505d9 0x139a0f6c9b70c06))))) (q (q (q (q (w 0xcac57042e38a3e 0xbb62bf85b512fe 0x276c21ec64d13d1 0x277c00689dc8bf3) (w 0xe2a2ffc4fb0a0e 0x9ac321438b8e86 0x2c5425a8c5d0d5e 0x27a4326874b11d2)) (q (w 0x2752135c9dd13b6 0x11ec48e8601836e 0x1cb43c8826b0c27 0xbac3948723092a) (w 0x64c0cb84ed02d6 0x11140cd81d30a66 0x13920b5c4470882 0x13aa0cbc4a109ea))) (q (q (w 0x9ae0d9893b09fe 0x2784055891d0ff2 0x115c238847308ea 0x2ae220815903a6) (w 0xbae3228d271a75 0x74c222876b03f1 0x15bc3e9816a888f 0x6c448e895f08f6)) (q (w 0x171c0558749036e 0x20fc22389d502b2 0x2ac175853308ae 0x13aa0b5c4450882) (w 0x5ac4f084478bca 0x5ae0ac844103a6 0x56422081d3088d 0x27540d4883e888f)))) (q (q (q (w 0x2ac175853308ae 0x111422389e10882 0x2ac0b5897e8157 0xd8c1b484328157) (w 0x276c24683bb0db6 0x4fa0b5c39108ae 0x2d4276816b09fe 0x25fc48e88670326)) (q (w 0x66c0cf81af11e2 0x14cc22b883f0e96 0x1494294815903a6 0x10642ce855d12be) (w 0x1fdc4f0835713ba 0x6c441f416b8156 0x10ce27f84e685d7 0x1674292815903a6))) (q (q (w 0x26da223c0ab0832 0x78669d86a303c2 0x10640b58447091a 0x5ae05587f706ae) (w 0x115c24681e1107d 0x24ec0d583570a66 0x257c3fb89e102d6 0x1064055859d0aba)) (q (w 0x13b41e68df282d7 0x2ac2ce852502d6 0x2ae20c81d302b2 0x26da0b5c1b513a9) (w 0x7862468d3b1a8e 0x26da1e6c7fd136d 0x124a223ca2d181a 0x382c0d1831100de))))))) (q (q (q (q (q (q (w 0xe9c4db8d470412 0x7842238645079a 0x12420f406f8832 0x136454f802903c3) (w 0x2c5455684b7096a 0x161c2e888a31142 0x382c18843cd892e 0xebc0e289b7147a)) (q (w 0x277c21984ed091e 0x115c03789ef079a 0x278432281d30a66 0x1be20c812302c2) (w 0x34ec68b83d30761 0x1bc30f43b1891a 0x15cc2bb83fd0a4a 0x1be4ee80ab0832))) (q (q (w 0x1bc2f589631a99 0x26dc11e89e887a7 0x27541e989db0c9a 0x11c41ff859c87a7) (w 0x27a46f986088867 0xf4c21989db0c9a 0x10640e9806f0bca 0x182423885f880df)) (q (w 0x1bc20c85530b3a 0x167422280ca87a7 0x111e69d89b70832 0x161c2e880b91141) (w 0x111c1fe83b113de 0x10642998457136e 0x277c1e989e10c8a 0x2aea1d8c06f04b6)))) (q (q (q (w 0x28b41bc87430c06 0x1bc406544478c8a 0xde43a186030c46 0xa7c07b809e88f7) (w 0x12bc56f807f099e 0x27e25183fd0766 0x22846a280b913dd 0x257c48e81af0bb6)) (q (w 0xa7e4f085330ab6 0xdec26380d706b5 0xa7c39785290946 0x111c244847b133a) (w 0x96c4ef83d30762 0x1064055864500de 0x27c30f437b88ae 0x267414f872106f6))) (q (q (w 0x111c244864508f6 0x2ac22b83b10832 0x1bc12d89df07a6 0x11cc223409f936e) (w 0x1bc1d8809f0b3a 0x20fa037c0ab0832 0x11d44f0891d0c02 0x14cc22b859d08e2)) (q (w 0x275204fc06f0832 0x257c41f829f8362 0x27c2a9855b13c2 0x27e037853308ae) (w 0xd0400e834913c5 0x13fc49d816b0bb6 0x27842b9852509ca 0x344ef84330746))))) (q (q (q (q (w 0x14cc22b809f13ba 0x1bc055841903a6 0x196c00e409f93d2 0x3427389de82d7) (w 0x16742a9852513ba 0x1794037841903a6 0x9f414183668683 0x1bb438887610ec6)) (q (w 0x2ac45548691154e 0xd2647788d711d2 0x275c1a480cb13c5 0x1114215845713ca) (w 0x26dc3a58479123a 0x27a403785330682 0x27c4ed80ab13da 0x1f5419d8d6a8683))) (q (q (w 0xaf4425897f13de 0x276c3a4853308ae 0x1d2c4788b2713c2 0x106404f8341091a) (w 0xaf605589e900de 0x15cc15e819713bd 0xd042468ddd07fa 0x27c055841903a6)) (q (w 0x2ef44ea409f8c3e 0x20f44f78ce5057b 0x17a430485270aae 0x2ac4f681d30a66) (w 0x10021a0c09f00de 0x2cc0b780f301fe 0x25fc2768193075e 0x23c459385d10b1e)))) (q (q (q (w 0x14a4672874b05e2 0x1494273851d038a 0x74c4f6806f13c2 0x123c3a484570a66) (w 0x15dc20c857307fa 0x25fa059c3410156 0x278441f81a903f2 0x1b1422b853300de)) (q (w 0x149c05989ef13aa 0x2ac20c83410ae6 0x20fa055c1d3013e 0x12241d1891d04d6) (w 0x74c29984570156 0xd044f0809f00de 0x24ec27a84e68157 0x12842ad895f0356))) (q (q (w 0x24740d9893a8167 0x167422080a5032e 0x17442c7897f0166 0x1d2c41f88f1164e) (w 0x10640e9853308ae 0xd044f0809f00de 0x65c30f40a58156 0x2ce05581d30882)) (q (w 0x74657807918c1 0x27bc059848f13aa 0x74c0558d85014a 0x2961a0809f0832) (w 0x2ae2ad829f12bd 0x20fc05586130b39 0x2944ef800d13ba 0x1bc20c853308ae)))))) (q (q (q (q (q (w 0x1be1a089e1013e 0x7204fc4a109c9 0x17a403789eb066a 0x25fa052c9e10bca) (w 0x198c24640ab8676 0x1d6c059c7af0de6 0x2942e383fd0a4e 0x74c20c806f13d6)) (q (w 0x14040f789de82df 0x65e03789eb169e 0x2ae24b81190155 0x277c27e8dd10919) (w 0x27740cb893b0156 0x2cc0b787550e72 0x10640e985330f66 0x1bc4f580a50b8e))) (q (q (w 0x2a8a055c52707fa 0x13f424689b70826 0x2941fe85c70832 0x175a059c06f13d6) (w 0x5be2c7832b15ea 0x2ce0e980b31be5 0x6540cc80b700a1 0x25fc5648a9d0642)) (q (w 0x161c2eb88f51142 0x115c0da80b313be 0x275405281d30a66 0x27bc3af852907fa) (w 0x1bc4f583890156 0x38ec2be875480a3 0xe242c3837d0e4a 0x2ce4508ac91276)))) (q (q (q (w 0x2cc4ef850109cd 0x25fa059c93b0bb6 0x14046f940b782de 0x5bc1e689de82df) (w 0x6c44af855b13ba 0x27bc028893b0166 0x14cc22b85250156 0x27544f580a503a6)) (q (w 0x13cc04f405180de 0x15cc39c8384813f 0x171c3bc841900a2 0x1bc4f58389014a) (w 0x27bc3df846c80a3 0x10644db80b90412 0x14cc2ed88a10b8e 0x275405281b508ae))) (q (q (w 0x14403789eb0ea2 0x89412281a28157 0x2e41048e2913de 0x2ac1ee89b70167) (w 0x176c45080510ea2 0x2940da84570a66 0x2ae03789d513d6 0x1df43af811907dd)) (q (w 0x21c4f184b50c16 0x27743928737092e 0x279433d8ccd0eb2 0x1444db83890a66) (w 0x176c4518ab1162a 0x2940da84570a66 0x2ac03789d513d6 0x19dc37a8d32810f))))) (q (q (q (q (w 0x1bc4f58051014a 0xff411b85728233 0x21c4db8119091a 0x171c3bc84190156) (w 0x1bc4f58389014a 0xff42ee8572810f 0x171c1c487790832 0x27ac043893b014a)) (q (w 0x1ec1a940ab80de 0x1ec2f0857680f7 0x106424684930a2a 0xe2405285c70ef2) (w 0xf3203dc06f13d6 0x54c4ee857702c2 0x1ec3df870113de 0x115c043893b0156))) (q (q (w 0x2942e387790a66 0x14403789eb0712 0x21e04f857280f7 0x10642468ddd07fa) (w 0xff42208086813f 0x8944db40878832 0x6ec0c980b50022 0x14a424785770e06)) (q (w 0x27c380881309da 0x21c2ce852500a2 0xe243bc80a50b8e 0x1bc4f5841903a6) (w 0x14cc05b807b13be 0x14404f87bf13de 0x74c4ea807b13be 0x27ac1c4877908ae)))) (q (q (q (w 0x14605285c700de 0x27e0da816f1275 0x27c02884fd1b05 0x277c043859d0a4a) (w 0x1de405285c700f6 0x1bc4f5838913aa 0x27aa028c1d30832 0x1a34657406f8986)) (q (w 0x11ac1db83e280f7 0xd8c27f883f08ae 0x2f1c2a884b510ca 0xc140b081b119c6) (w 0xecc00689df0a96 0x15445118864810f 0x152c1828161178e 0x154204fc00d13be))) (q (q (w 0x21a052c865178e 0x21e00689df0746 0x21c4f08a2307a9 0x344ef86db0746) (w 0x584182854b014a 0x1cc40f9859c810f 0x17fc273844907be 0x12d462e83a90b52)) (q (w 0x5840528ce3178e 0x21c67289ef013e 0x344ef83050a96 0x278423282ea813f) (w 0x152c04389db013e 0x27e2c9801c810f 0x115c23289db195e 0x1e1434889e3107e))))))))) (q (q (q (q (q (q (q (q (w 0x151404389dd060a 0x13aa043cbd30362 0x147c41e40a58afe 0xe8c23789b68157) (w 0x1de41c489eb02b2 0x16d42dc859c816b 0x4661d184ea816f 0x32820b7c0750899)) (q (w 0xca4417419386ca 0x1e943cf876713aa 0x116446383bb086e 0x275c461869f0b16) (w 0x2d44ed86db13ca 0x11407441958ef2 0x12f41e183bb004e 0x2d2429e89a90936))) (q (q (w 0x2d14307823f032a 0x239c5648aa913ae 0x2c546b088f110ce 0x276c325874b11d2) (w 0x1de41c489eb016a 0x172424f87a2804f 0x3c4002839b0776 0x209c3fd88571192)) (q (w 0xeea002c82510de 0x162c22c879f086e 0x841cd83be81d3 0x21bc00288570002) (w 0x31a447e854101d2 0x9c38887170326 0x27944eb8c5d1ac2 0x2c5436d815909aa)))) (q (q (q (w 0x219c4738ac911d2 0x278c325874b11e2 0xe244f580b513b6 0x3dc1a240018ef2) (w 0xd5c266812d000b 0x27745b484a109ea 0x27ac09181590002 0x212013c7790712)) (q (w 0x1674074c6a904fe 0x47c2ff87f70406 0x276c325802713c2 0x27ac0ac89e3016a) (w 0x9e36d87790712 0x16a406786090be5 0x27ac0ac85ff0fee 0x33e3dd87790712))) (q (q (w 0x9c4f787bb01d1 0xe244f581590156 0x27bc3dd876b0ef2 0x192c71040ab804e) (w 0x25fc2b8895f033e 0x276c2bf85bb0a3e 0x14cc4f78159016a 0x3a63bc838913d6)) (q (w 0x2ac07482f513dd 0x9c4f780cf13c2 0x278c05a89db0c96 0x9e3bc838913d6) (w 0xeec1e180450735 0x162c22c85d08157 0x17ec02885f6819f 0x1ac1d0807080a3))))) (q (q (q (q (w 0x35c296839c80e3 0x132c1ba84e91b0a 0x128427884cd0e4a 0x12842788d3881d3) (w 0x41c69540f193b6 0x64e0838a0a823f 0x238c07b8b291b81 0x10742ce855f0326)) (q (w 0x128434685a70b42 0x27520cac51309ea 0x25fc1ab85b900f6 0x128405b84e680f7) (w 0x15b415e419789ea 0x14cc12d8ce5032e 0x12bc26a8b0312fe 0x1ee03d89ed09ea))) (q (q (w 0x38820cbc5bf13b5 0x1a342bf89d50352 0x720ccc25b0a66 0x287c48e81ab80f2) (w 0x15fc1df84e1114e 0xd8c27484e70722 0x238c07b81990996 0x96c02c84f50942)) (q (w 0x13c0584199832e 0x15fc60040b189ea 0x69c27484e70722 0x664036891d08ce) (w 0x13d425081970162 0xe72036c25b00b2 0x3a40848c570abe 0x1a403a88e301ee)))) (q (q (q (w 0x13d403689e1032a 0x1d2c1c888aa80db 0x1284265836309d2 0x238c02784e880eb) (w 0x1ec0c9807501ee 0x128412d806d032e 0x14ba036c05909ea 0xc2c64885230796)) (q (w 0x13c47180f7106a 0x30d408f84e91866 0x128403689eb0e72 0x1efc6aa406d89ea) (w 0x1ee12d874a80eb 0x11944f6802713d1 0x67c2ea85d90a8a 0x287c48e813912be))) (q (q (w 0x18141d183af13b6 0x13543cd8b0300da 0x278461984e9095e 0x13d4273857f11d6) (w 0x2c64788b270942 0x13245a68533080d 0x278c3a1836f099e 0x2c0c4788b270162)) (q (w 0x30cc25784d50f36 0x16cc2bf88eb13c2 0x2c625084f509ce 0x3a620a85430279) (w 0x2eb203dc0b100f5 0x7b401340b18206 0x170412d82ec804f 0x1082084c9ef02f6)))))) (q (q (q (q (q (w 0x2c9c16a8239169a 0x1d2c57088f10642 0x13a412d84af00aa 0x4244bf80b70afe) (w 0x9c4f689d50b8e 0x13d42508c3313de 0x2df205bc68d00f6 0x3a2084c95f169a)) (q (w 0x2de27a806d016e 0x1c2c1538273067d 0xd743478cb916ee 0x2ac408385e30efe) (w 0x9dc20a813d027e 0x2a74306801d121a 0x257c5de832b033a 0x1684058897f0c12))) (q (q (w 0x275405b89e10b5e 0x15fc01389ed0ebe 0x128434684e91866 0x1ec4f7806d09ea) (w 0x72c3c1860c804f 0x674346813f0afe 0x13d4058895f177a 0xcac01389e900da)) (q (w 0x4f2058c07b13de 0x2c44f08087169a 0x96c03684f5095e 0x142058c02713d2) (w 0x21c4f085ab0382 0x1f34058897f0212 0x1d2403684f5095e 0x9c4f4807b04b6)))) (q (q (q (w 0x2fda028c9d50ef2 0x23c41c884c910ce 0x20fc3a580a50a66 0x12840d884651512) (w 0x9c4f4825b09ea 0x257c05a89db0e7e 0x275402889ed1a06 0x103c0028b00804f)) (q (w 0x1444f6802713c2 0x27ba002c4f50942 0x9e00289eb00ea 0x278c4db867102a5) (w 0x228c55887850d22 0x9c4f484650bae 0x3dc1ae830501e2 0x6a46488107169a))) (q (q (w 0x13544f78b0305c6 0x30d42bf84e9095e 0x128427a873904de 0x27ac1c4809713c2) (w 0x3552013c00513aa 0x1e6c04b87790fa2 0x144f58389004e 0x1600289eb1aba)) (q (w 0x187a013c1571abd 0x1714028c9eb000a 0x1d600a860680db 0x1ee2d085a70b39) (w 0x14603684f300a1 0xb4a036c7390b29 0x9cc60140878f56 0x2963b587b31306))))) (q (q (q (q (w 0x882058c4591c2d 0x23fc26640b78ebe 0x2aa45588c9881d3 0x42613986d881e3) (w 0x2c544f1869101a9 0x91c10a40d59552 0x100c17d411f85c2 0x23a455887f3042e)) (q (w 0x21c209cc8e7155a 0xe9c63241578362 0x65618888748327 0x65e31482c906b5) (w 0x7d400dc01b1181 0x31920cbc745032e 0x283460b4199875e 0x188a0d9c2a1194e))) (q (q (w 0x17fc4f541d386de 0x27ac00689de83db 0x1d0c0e941ef93ba 0x293c0038a5c83a7) (w 0x13242ad807483e7 0x38a0fac4a3099e 0x2e12071c5530abe 0xb4c11281f9854e)) (q (w 0x199c271807f0106 0x85e2858228842b 0x4a210ac2090429 0x32c00e41298e86) (w 0x1fcc2058be68443 0x219c4748ab10086 0x2cb2021c74b11e2 0x242a114ca9d04c2)))) (q (q (q (w 0x86a11bc5530abe 0xaac013421b84e6 0x8e63a18536804f 0x7b2088c1110845) (w 0x15c41e241ed812e 0x96e323874a847f 0xf5a08fc11f04a9 0xda410942558d02)) (q (w 0x46e1aa811a8427 0x10f2016cd890059 0x9ae1a683c9047a 0x9aa137c1c712c5) (w 0x3400e82d9042a 0x274657426b89aa 0x2744d3426b84d6 0xe9c6cd429f84d6))) (q (q (w 0x192c07a89f50536 0x27f42718e0b0db6 0x8aa07ac64501d6 0x79c0d18215047a) (w 0x191426a80f509c6 0x9ac14f801d001a 0x9ae1bb852a81eb 0xa6e3e187710971)) (q (w 0x2c8c4cc87210e29 0x318c132863c853f 0x4c00d42658e4e 0xaf622f89ca8557) (w 0x28144fb80f513f1 0xb863af8aa68593 0x8ca171c0fb1a41 0xbae39782a70e3e))))))) (q (q (q (q (q (q (w 0x11ac0d38589025d 0x95616f8254825f 0x274216fc49711f9 0x77c4e842ed8826) (w 0x72c36f41df85da 0x77c27c804685eb 0x31d20efc2ed13a2 0x34a176cb151552)) (q (w 0x2a42069c4a30aa6 0x281a17dc1df01ea 0x274216eca9105ba 0x2a440068b3b0456) (w 0xa84410829e8457 0x25dc4f681e90202 0x382c450846105b2 0x3432280b90412))) (q (q (w 0x29ac54882dd12aa 0x281c54a89d105f6 0x91422a40b98456 0x7a64578b391776) (w 0x7a2115c64509c5 0x191411581e51c16 0x2a4400686450346 0x274405c82dd12aa)) (q (w 0x68e33187ec8173 0x274405c84d50a35 0x7a6232883e8173 0x12dc24c849b02c9) (w 0x198400e4165897a 0xa7e0da8d788457 0xb7629f805113b9 0x26da17dc3810995)))) (q (q (q (w 0xc4626a830b8a36 0xca618884bf13bd 0x2ef42a586b705cd 0x17448e820112be) (w 0x1cdc4ee89e30d22 0x25c49d89d50e72 0x27a418889df09f2 0x13e43ab83890652)) (q (w 0x276a100c31113be 0x8064db8201064e 0x277c27c87370b09 0x31b417042e78622) (w 0xc9e4f1875f0bce 0x5c443080d901a9 0xf7c1c8808907f2 0x115c2418c5302a2))) (q (q (w 0x19242d581c30bea 0x151a0a8c9db13c6 0xbdc4028a9d0b36 0x217c5588ac90606) (w 0x314c1c883f910c2 0x275c4f284570906 0x25fc19586910ebe 0x14cc2a5895f02a2)) (q (w 0x278c02e891d064e 0x25c49d89db05ce 0xca44f4805113ba 0xe2418889df09f2) (w 0x8043e089ef13aa 0x334c06c809882e3 0x278c3248ab101aa 0x824663409993b6))))) (q (q (q (q (w 0x1aec06ac6650eb2 0x26448687a50387 0x17d42bf807b011a 0x7244bf832b02e2) (w 0x14cc2a5895f02a2 0x1744db891d064e 0x27544ed82e713c6 0x27a427c80971276)) (q (w 0x27741c4875f0652 0x8043e089ef00a2 0x4d2028c31113be 0x277c19489e90766) (w 0x14410087c10622 0x17622b857480a3 0x1ee0d4858f156d 0x24ec4bf883912bd))) (q (q (w 0x27540da81a90362 0xe22046c05113c2 0x25e02889e105ba 0x1d6203dc32b00f5) (w 0xfc4f486770826 0x23402889e10712 0x276c04b816313c6 0x2d843908b248133)) (q (w 0xd1c64f41358cf6 0x27a42328691156a 0x1ce440984ad0c8a 0x4d44ed809913ba) (w 0x1444f0816313c6 0x23404b89d50712 0x206404384e6811b 0x12b43ab801b0fa2)))) (q (q (q (w 0x20c39287310552 0x23402883890ef2 0xc42de4087936e 0x2d82018c72d03ee) (w 0x172046c9b70e72 0xd8c4ea829f10da 0x277429f89b70cf6 0x1444f08389011a)) (q (w 0x26dc33d80b280bb 0x21c4ef805113c2 0x1a440e186e88133 0x11ac142816313c6) (w 0x235c04c807d123a 0x278402e88a1114e 0x26dc4ea838900a2 0x1d7c2c38aa080bb))) (q (q (w 0xb2c0b189ef13c6 0xe2429f89d5036a 0x27742c8805113c2 0x26dc04389df011a) (w 0x277202ec05d13d2 0x1f639c873718ba 0x1764db805d008e 0x8243e887a91815)) (q (w 0x11c082809981aa 0x21c1c48779136e 0x2c3a023c0510766 0x1de404ccb610132) (w 0xe244db804713b6 0x2c5c6ef404780a2 0x14fc24b8587096a 0x1ce416589dd13de)))))) (q (q (q (q (q (w 0x27540da8389095a 0x21c4ef805113c2 0x11e4db804700ba 0x257c4bf803b0491) (w 0xd0c0ab807b0722 0x24ec4ea875f0b0e 0x27741c4853f008e 0x1444f0808713be)) (q (w 0xc7404c403b8cf6 0x1de4302803b13de 0x11c49d80510712 0xec13c89e28077) (w 0x26dc01dc0471276 0x4fa02ec059011a 0x55c4bf895f0372 0x27543af858700f6))) (q (q (w 0x277c02c80471276 0x27841c4853f010e 0x19244f1408d80a2 0x21c4ef859102c6) (w 0x27bc20889e9136e 0x17602e89db011a 0x2360d883050625 0x78202ec05d0ba5)) (q (w 0x12d425b8a9f06e2 0x125c1a18b1517f2 0x2774486890f0a7e 0x2754392873906fa) (w 0x1444f08587008e 0x2661c4808713be 0x1fc33d81530075 0x11c49d89db136e)))) (q (q (q (w 0x119432489b08077 0x14fc24b841113d2 0x1f404c89dd13de 0xe244f185a30e72) (w 0x277c01d83b300ba 0x336c02889e1010e 0x158c20889ee808f 0x15144ea83050362)) (q (w 0x21c4ef8389008e 0x278a02ec05113c2 0x1744f4808d19b6 0x1444f089d50712) (w 0x107a01dc03b008e 0x2b1425a84db0052 0x24344878b1517f2 0x25fc13182350256))) (q (q (w 0x1ec1cb83950726 0x1d7c2c3834302ae 0x14fc09189db13aa 0x125c02889e10712) (w 0x14044ef850d13ba 0x3344f740298076 0x22d2014c029136e 0x228432e8ac90bfa)) (q (w 0x6d41cb8ddf13d2 0x27744ea805113c2 0x97447140478712 0x8242168e090522) (w 0x66402ec9b70cba 0x6d401f89e90cba 0x25fc1c489dd13aa 0x13cc04b80470b1e))))) (q (q (q (q (w 0x1444f0893b0076 0x163c02e897e807f 0x11c02889e10332 0x195c49d803b09e6) (w 0x12aa023c03f13c6 0xfc4f180470fa2 0xe24028877913de 0x26da01fc30b13b6)) (q (w 0x21201fc03f019a 0xa6014803f0e5e 0xec01484fd0615 0x4e201dc06f0053) (w 0x238c05083910086 0x24740de8ca900be 0x14cc1788bbd0192 0xb8466986911336))) (q (q (w 0x3d44ee89d713ca 0x239c21c864d13c2 0x2ac418188ef11ae 0xa44f58a1111d2) (w 0x1c94175403f8ebe 0x9639e80248087 0x11e2c38cd705a5 0x32c41d83270665)) (q (w 0x276c19087a10d76 0x277410a82d30a7e 0x2b2402389df000a 0x24ec3af874b11ce) (w 0x27bc4db82090076 0xbaa023c02913d6 0x27bc3308001045a 0x20c209800513ba)))) (q (q (q (w 0x24ec01489eb02b2 0x422000c9b70076 0xe442cf84ed089e 0x73c23289e307f2) (w 0x23c4433800113d2 0xb4c5d8874b0e5e 0x276c00289dd0106 0x11c4f680b502b2)) (q (w 0xec49d802913d6 0x4f2000c9b70412 0xebc471807313e6 0x382c1618c7f04ce) (w 0x27840f689b70412 0x11e01d893b0002 0x16644ea803f12fd 0x27a40e78ae113c6))) (q (q (w 0xb4c4ed823d0642 0x82401d893b042a 0x27b44ef8001136e 0xa44f5804702b2) (w 0xbac69d400193de 0x104c041822d0bf2 0x26dc0008645042a 0xa44f5803b1276)) (q (w 0x196c0f384e28003 0x9145dd88e28077 0x2d3201fc4e303ca 0xd8c66984d1060a) (w 0x14cc30881730e22 0x23a46a58aa91562 0x344f6874b0d22 0x27ac4ef815903de)))))))) (q (q (q (q (q (q (w 0x1eb4276400d8052 0x341d780478b3e 0x27540ec81e511c6 0x8542fc89e90002) (w 0xa44f5803b13c6 0x1e5c2998ca4801b 0x69427d87d513c2 0x63c48e880f0f5e)) (q (w 0x87414782470496 0x18bc1d788e300e6 0x144ee80470722 0x27a4585897f0e56) (w 0x8544ed89d50052 0x3401f803b13c6 0x1c9439782a91a7e 0x8241698bb105a2))) (q (q (w 0x872002c00108aa 0x266c48e8079011e 0x27b43a588ef11ae 0x278c006800502b2) (w 0x8544ed85f90076 0xb4c22a802913d6 0x1cbc39289d51762 0x34fc4f482a70552)) (q (w 0x32bc104800105a2 0x601489eb13aa 0x26da002c76b0fa9 0xa5400e40018002) (w 0xa63928796801b 0x2c541fc82c111f9 0xee478886711d2 0xafa01fc6b3071d)))) (q (q (q (w 0x11e3a38cf50182 0x359a028c7c91769 0x26c00d405d8b6e 0x1be2af82fa80bf) (w 0x1ce52f80b914a1 0x159a03cc58f1ac9 0x1240a1407b8b0e 0x2adc18382f904c2)) (q (w 0x201c67780e101de 0x1ec3cc875f0ac6 0x1ee29f84970b0e 0xf8203ec55f16a1) (w 0x11241ce40858742 0x1f2043c4f718ae 0x233c273407d8a06 0x25e04e8000811f))) (q (q (w 0x195c6db80430105 0xa1c4a240438c06 0x26616b89388107 0x8243fe80cd0bdd) (w 0x2de400d409d8cae 0x74021809c8143 0x199438d87548087 0x9cc6618314813b)) (q (w 0x104c6d78665013a 0x27633282091076 0x2ce34886490b61 0x7205ac53f092e) (w 0x241464c409d813a 0xb7c4418ba11172 0x2de0d780b68183 0x1a445548ab114c1))))) (q (q (q (q (w 0x1a6420985ec8193 0x32e4fd89c50a36 0x32c00083c91389 0xfcc23b8ad28197) (w 0x1974021863b1016 0x2f643908cdd0f96 0x143c16f40cd813a 0x24e44e389bf01ce)) (q (w 0xc843af86bb1386 0x33fc16789d3019a 0x13e439284270a36 0x2f640eb8d2f03be) (w 0xa5c021805319ba 0x1f2c62380010a0a 0x32e04e865d0196 0x33624b85870291))) (q (q (w 0x302206ac4131355 0x28244fc8c2b1212 0x72073c2d701ce 0x43c0d940d581aa) (w 0x1bdc12e835c820b 0x197445a8b230332 0x382406a80cb013a 0x4d628d812b8be2)) (q (w 0x1e0209cc9b91822 0x2a74604822904aa 0x21f45d08ac9120a 0x116442d8c690d3a) (w 0x1d7c2c380cd092e 0x121c0ed40cd8a7e 0x32c04e865d0f0e 0x52628d89c28287)))) (q (q (q (w 0x52400e82090255 0x4d610481348257 0x27420a4cd5d050d 0x27406a87c5026a) (w 0x54e16b813882a3 0x271c49c80cd0291 0x32c04e86db0086 0x54c09a81510256)) (q (w 0x1efc19789be826b 0x27409584d501aa 0x41428c4135826a 0x1cec3ac80cb0b8e) (w 0x6ca082c09d0cba 0x55c4b381050202 0x32c2c384d50272 0x1cec0a8875f0256))) (q (q (w 0x6ca080c1350002 0x3340ab896f0876 0x48c6ae8cff0106 0x161c09c86db0086) (w 0x5443af80cb0256 0x4d4000873b0542 0x37a2021c101013a 0x55c15081b319fe)) (q (w 0x1cec3ac80430a32 0x5443af81350002 0x197409584d50b0e 0x4e404e80cb0b8e) (w 0x146c5b881568087 0x1d7c09c87bf0196 0x1f140218b0900e6 0x118a066c09d01aa)))))) (q (q (q (q (w 0x6d46f089690216 0x2dc419080d901f2 0x146c54d81b319fe 0xa8409c87bf0196) (w 0x308403981a3019a 0x2c2404e80d50f8a 0x12418640cd8086 0x125c1a184b709b6)) (q (w 0x1d62024c53f0916 0x3e63a48947171a 0x2cc407c85870091 0x1e0447d8901155a) (w 0xc04248853f05ae 0x262024c0730ebe 0x10c0a581390286 0x197402480cd0002))) (q (q (w 0x27406a87c50196 0x402183b30272 0x27432e8bf3019a 0x382c4e140498086) (w 0x23ec5648c09119a 0x1d7c180853f0f02 0x1cec00081930272 0x2cac39c80830d76)) (q (w 0x1d3c0658721116a 0x10c024872301aa 0x2cac039809d0cba 0x1ce439180430f8a) (w 0x27406a80490e9e 0x37c400882d08107 0x1d3c39280430106 0x12439088b50dea)))) (w 0x35404e865d0196 0x23 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1474612),(1,548888),(2,9482775009797043257568),(3,16979255381),(4,139102516093015),(5,1031441426146467993),(6,16174686353),(8,16711147544),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,131951194325124),(14,168),(15,12544240884268099248148),(17,17614319690372888063741565640496234533),(18,9335178527112722612397),(19,968376734893375635),(20,9335178530961013309619),(21,4685909879624235917343),(22,520010609877152226476819235011253307211807),(24,4706086068968265568331064403099785),(25,70126147164368727669645445),(27,9445881522747256512685),(28,896314743211597958),(29,7647018130938054682027442423013396),(30,1153061707239317694),(31,5132063721736688608450041351733421),(33,16711745663),(35,70126147123832480853303460),(36,16712106111),(37,876630),(40,76473450434700799750308045),(41,16980582641),(45,118207768682603),(46,9408956492909435781240),(47,8855410051111690846340),(48,13577884560991651110985),(54,9187469457737461080260),(55,8302007727800557142149),(56,69218862422775455957721223),(57,138552828133500),(58,810733705035423879),(60,314466089824195994199756365844),(61,2576175536713696768907899732140064),(62,1013427027905683604),(66,70125667467950870096281735),(67,1013428127350202515),(70,37783101282034713646080029),(71,102766885994507930077667348),(73,4482949852765715331848118853501061),(74,1556615),(75,52),(77,118761685926023),(78,2040048),(79,1031441426616492185),(80,131954147115140),(81,72845455265533977341075592),(82,9445881522748867199196),(85,812187197062818173496804843588),(87,113260906135695),(88,12986944720490987782175),(89,37783101282031965672456265),(90,37783101282034714585768009),(91,38388006895683748143276049),(92,138546787311701),(94,96718234826099057001496593),(96,20771378191898561652948453116225224724),(97,38085258972469627871150124),(99,109959283540021),(100,126035128889807458127020068),(101,2039904),(103,12987079838376689000521),(105,1031448024424554697),(106,2097401),(109,16643432473),(110,124809201172684),(111,46246430547039911959314453),(113,1013431426489106600),(114,1148545461080391846),(115,628938222100504030028019179545),(116,604181237950603191449312477208),(117,1080989263015518272),(120,126035128867289459990233148),(122,123703179010133),(132,1144046262788145343),(136,1044961021927006341),(139,111225344855152483302383633),(140,122060287959241),(141,119998505593084561550729220),(143,9445818460806795747517),(144,1153060608063275196),(146,12987016787982039916561),(147,109414159106183),(148,1126025815219912882),(150,9003002018649834406021),(151,36574175475930884292730897),(156,2039872),(160,972865490711117957),(161,16711868569),(162,1105983),(163,15827743311141397766173),(167,8560262142083443753095),(174,1085487370991116421),(178,841831266642862133021270769670),(179,9408915955563980447878),(180,37178453918299661143810121),(181,1908965),(182,1013428127752904905),(183,950370032562618505),(187,125908377215140),(190,210023566270558),(191,8043730788922128744582),(192,37783433354946641343717405),(193,76473782494107422701117597),(194,9335083936124767641736),(195,73752444949314405024342149),(197,118761685311571),(200,16175145189),(202,127553147814020),(203,594281345004146896828609216646),(204,127558517186695),(208,97867877621897),(213,10268844169),(214,905311496569036933),(230,68010121102126211715899504),(233,71335183677961896652873934),(234,123324527485173324740878398),(241,9335169515514951745656),(244,36574175475930884628619296),(249,1139547059529613432),(250,604180935829842289425464361095),(251,70126147096801536703266948),(252,105015374389413),(253,72543814219009224597831712),(255,12986944724889504325663),(257,9445872500154771898583),(259,1026930674324283456),(264,8191138089630942093469),(265,126034354072506568654004260),(267,117111478493317),(268,16175145161),(269,1080995317175402687),(271,15638241481),(272,1949925),(277,1974505),(280,1876166),(281,12483674284),(283,9150598491986426708088),(284,8449599694789079015577),(285,1144053405653401687),(287,9445872489157440684189),(288,1013428674085724308),(289,21103786620225480697445307646606786604),(297,16845881510),(299,9408839379524223492253),(301,206716307120229),(303,4706086069875033720009534223843460),(306,9408970011955795730604),(309,1099010815599157449),(310,122057536045215),(311,123708548292761),(312,190),(317,9150666049822886010953),(319,1153060608667254963),(320,626473529124141192270933729400),(324,63),(326,2576145827664243249198766473297964),(329,7637744768020833730696),(332,9372026958370261155984),(333,140203907621083),(337,120411020517535),(341,8855419053362740609158),(344,9372026980913537990822),(350,12986944723789791436832),(353,123709487833241),(356,1117016417009041472),(358,116556353404981),(367,12544240881519320178708),(368,14020097521898996146268),(369,9003002018649833971859),(370,1135028614817218715),(372,9445872502353861918877),(374,126034354072502719557697556),(375,707149264137011284),(378,8302007703607811670161),(381,8117540287063461625989),(391,96768164659336),(395,8191345248066774179987),(399,963836847690784832),(401,8560320698774204096645),(402,140200283308198),(406,9445872513899338244253),(407,139654688587945),(412,13490004103),(421,995412629462950021),(424,972894630655205523),(425,972863841443651720),(428,945889561510283569497526427710),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(439,1031444175731146949),(441,11953940561512800755716),(447,8707894644217054830756),(449,1148545463496663247),(451,4868332964281059952614886513688712),(453,9039863975001919627396),(454,725163654659670032),(455,626472622282310627746025013436),(460,77380661434362020107092159),(470,1017927326380392583),(474,9150292209824074612856),(476,118760477499525),(478,860291444757594268),(483,66498779337646440900370566),(488,127558718202031),(492,139102582906944),(493,72544146368541726703468748),(495,122060287959172),(500,140203303674031),(502,76473450452711899523522708),(504,15053020595190753755202),(506,112709740839044),(508,99136086627470547662479430),(509,113809252466820),(511,123709756727497),(512,120406322233476),(516,140202431144134),(518,1908937),(523,32039670540121858879045636),(532,210023767433310),(535,17046683700),(536,9408979025203170083004),(538,1022660578643478133876143570994),(543,118761685950599),(553,5071216486275903656476699322957944),(554,17114169513),(557,9150490364358582894712),(558,4685909879623765975069),(574,73752555643291296035217556),(581,4686035998006323879967),(584,1121512861085474869),(590,990910679572979859),(608,1080989268317249641),(610,1144046262788145329),(613,990910679573102740),(617,1148536116573946015),(619,9335011883480142913689),(622,8117526774615043907717),(623,1008889887535661109),(656,5756068777312087449624),(664,1049464617057697924),(668,1076477972109123721),(669,9408924972660517634224),(676,7707850503865366739109016880250917),(678,657599221734514741),(679,38388006850641155940950047),(691,37782510954693660795731988),(692,9150242659781671559193),(701,8117540287063797563573),(704,106390084249006641368277023),(719,74962256325244460224544966),(722,10268778629),(734,8560320698775009566884),(737,720662262310903941),(751,990909029500002437),(787,1062977070777794724),(792,118211594494105),(807,963883583378350217),(835,76171182140357687318487176),(838,122060220833945),(845,37782916796576829731733536),(856,2535581005434108737882547497992209),(860,37782510954692559136620573),(876,1144046262788145326),(878,38388006967742993730805780),(887,29319661241973536102719517),(910,1139534415213011092),(954,1099002568590942395),(966,309514329740872988338164072470),(1003,1751936540138848260),(1010,1842008532686258180),(1011,117110136324243),(1012,1720444882952634419),(1015,720662262310830213),(1016,3547445),(1028,4464621016580968988740),(1031,122060287959206),(1040,109413353537668),(1041,1116976278525190197),(1044,1783483730447679532),(1051,3416373),(1053,15973810342),(1054,1153061709118578910),(1055,4464580493531446640672),(1062,3547457),(1067,3252551),(1074,810733705034899477),(1075,3514697),(1083,1026900988382969956),(1084,900800198816596040),(1085,12819202207),(1096,954816452953907229),(1103,80273342496832),(1108,76473561164703735578198173),(1111,1134987379439861884),(1114,1121527164670066785),(1115,3449189),(1130,4464621031974131597329),(1131,3481969),(1132,118757994471557),(1135,684627416702812184),(1138,139100905914525),(1147,123153423269941),(1148,8892362091552025682056),(1150,12544240880419607224340),(1151,977398225181523992),(1157,1117012568181407864),(1165,15385147560759206117436),(1171,1013429776953188487),(1173,1711436585125765173),(1179,1031441426146336915),(1202,77380144857964065217847501),(1221,792726454156722311),(1229,111225787599526599590420497),(1231,631425893449098665299034153170),(1234,515036254945552998896938057792),(1239,5192923328738667914020240177209492),(1254,1031423831812767891),(1286,17114218668),(1287,1148538315999994054),(1300,1116972980930379896),(1304,83571004317720),(1305,8449599696438547423365),(1314,972894627769155717),(1331,10201538613),(1344,945843343459516563),(1346,972864941223780500),(1348,4464621025928227135520),(1355,5132068674704774976970396268994613),(1358,1720444885033271358),(1362,1720444882952806462),(1364,3416421),(1365,1148536666665402575),(1366,3383639),(1368,3416445),(1369,8449581680390569533588),(1370,309519165702428384634585186336),(1380,3383679),(1381,3137917),(1384,7969952822025367494789),(1386,1013428674085724296),(1387,977365239832674376),(1388,977347095474798616),(1394,118761685852307),(1396,12580972226334580670496),(1403,38387453493361538668937248),(1408,9335065929974743187604),(1410,240188780329896536974230421536),(1413,17114120351),(1417,17114218655),(1418,3416405),(1421,73753182891143743537709225),(1422,9003002018649834405957),(1427,3514721),(1428,245),(1429,118761685926089),(1434,2576106208444534852308036787544096),(1438,954862087519248519),(1440,139646433435701),(1444,881516070503235683983752314957),(1445,1153058409979486409),(1450,725165861937610782),(1452,4103816276144165912669568846023497614201585696),(1453,1121530463204860105),(1456,1121530462131003561),(1459,139104663568468),(1465,130857454837935),(1468,1556627),(1473,8560262140434176327816),(1475,9445872508950931939516),(1478,977365239832690760),(1479,972895727750684807),(1486,17114325164),(1487,29319845709414273399390228),(1489,111225344855152482161532945),(1496,1728678),(1497,9335052421375286984858),(1500,1148557008301629628),(1515,7969952819276588228756),(1517,139650795937950),(1519,959376134184804486),(1521,127558718374054),(1530,167),(1534,3449161),(1535,257520848090832965900827885576),(1537,1153061709319880926),(1544,1368128),(1554,1139531116677685405),(1556,9335097462319832735908),(1557,12544348973408069525524),(1561,118761685926095),(1573,77380144799411771899838671),(1575,1026930671908069440),(1580,9445818464106941382829),(1589,85768416796697),(1590,3121493),(1596,106390084321065885277691933),(1599,118761685827750),(1611,13423140936),(1613,15385147558010427047996),(1618,279804977834523939713378205728),(1620,117108659953811),(1621,102767107283307751627292692),(1622,38388006841633956014825492),(1631,500916249433740747871160036878566971506754),(1654,1022438075987951764),(1663,1458311),(1664,5030552625516973389041000359534712),(1665,1139528917520195737),(1667,14020088513048594579485),(1668,72846340893922941463986312),(1671,38388006850642804872568861),(1674,96718751334932020552007711),(1686,314474552120375782775898505247),(1688,14093884498192089227295),(1692,972895731106521223),(1703,99136086640987943144554504),(1709,14020088505352482988085),(1711,968371786755506323),(1713,12987079838376621940768),(1718,65289669037080275546341511),(1719,111225344864159680946511889),(1720,9150589481488032718968),(1726,14020097521898996146236),(1744,14430150857),(1747,77078319276470423518953631),(1762,1148557009039925461),(1769,122408425186410819356295234),(1770,119688342092277903713206338),(1773,228706539577417),(1778,122060220809287),(1796,1360019),(1799,53198639737299335484866695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2550303 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2cac03980e70921 0x22d400086bb0022 0x1c8c39d87390e9e 0x4e402180490e42) (w 0x1efc3e280cb0cba 0x10ba008c09d01aa 0x1efc0088a0905ae 0x274a021c09d01aa)) (q (w 0x1efc0088143065e 0x255a024c0d5013a 0x1efc00880490086 0x2e2008c09d01aa) (w 0xb1a021c0071856 0xbea024c2a501fa 0xf7a041c0130696 0x5a40c040998b76))) (q (q (w 0x27632486910a96 0x32e6a78045082d 0x22dc30787170165 0x128c23e40b39202) (w 0x3c42a480c8819b 0xaaa064cab10d22 0xb8206ac019002e 0x2bda059c6910166)) (q (w 0xf644fb40e78d7a 0x1b442db8c0281f3 0xda432480b28203 0x5c0bf40b38a7e) (w 0x15742b880d4820b 0x15642b580d48217 0x4d61428d148257 0x86a09cc36f0991)))) (q (q (q (w 0x43c0004143889e 0x1462408050821f 0x1be283810700dd 0x20a4c673139d) (w 0xab4089414b858a 0x45615681148227 0x207ec0fd0001 0xab418d41518542)) (q (w 0x55e0f5800082a7 0x7f20acc1f10001 0x27340004163855a 0x5c6568800082d3) (w 0x7da0b9c7e70001 0xf1c000417f855a 0x63e5ef80008303 0x21920c9c2ad1679))) (q (q (w 0xc8c00041a3855a 0x6ce15683bc835f 0x20dec2ad0475 0x4440004185830a) (w 0x70e24e80008223 0x20e4c57b0001 0x65c00041cf86a2 0x75e15681f4832f)) (q (w 0xc203ac2ad00e9 0x11c0004031855a 0x1260248000808f 0x97a000c4dd0001) (w 0x2d2401141db855a 0x2aa458a8647005a 0x1e8c3888aa511d2 0x2b243d286bf0d7a))))) (q (q (q (q (w 0x15b406a402391ce 0x143da402d8ab6 0x14a40ad40058f6e 0x12843a1813883bf) (w 0x14cc2a58a4f09de 0x4e61fb83f30f02 0x1d7c09c8c7914d1 0x35f453a8911164e)) (q (w 0x4e654e890d1562 0x78629184191215 0x1bc0f5c0db1279 0x12841ba806d0392) (w 0x3dc0f5406f89ee 0x1f469c806f07ea 0x13dc1ba81c900da 0x13dc572406f8942))) (q (q (w 0x7b616d895483d7 0x254a0f7c2db1265 0x3dc16c81f181b6 0xdd403e806f00da) (w 0x128427b81c3010e 0xdd416c81c880fb 0x1be03784a109ee 0x1bc51485df03e1)) (q (w 0x34e41ba806d0392 0x1b603e84f70942 0xffc0e686db01a9 0x1b6250816d00da) (w 0x154c250816d01a9 0x5b2037c06d0abe 0x19e4071407d8942 0x4c1ae835b07c2)))) (q (q (q (w 0x1bc242807d002e 0x1b42a9855f03d6 0x1c05c406d89ee 0x1f61848d0680df) (w 0xddc352866b0c45 0x3fc07983f4810f 0x38e39a84308173 0x5b633981570c4d)) (q (w 0x576335815d07d5 0xf9c20d84410209 0xde43a186731636 0x5bc251872d0a16) (w 0x27e00e809f126e 0x157c4938d6d01a9 0x1a411c837901a6 0x27c0c389370036))) (q (q (w 0x35b2034c7430a16 0x2c00e409f88ea 0x34e16c89f88017 0x15e406e86a303a5) (w 0xc24290869a81bb 0x5be0f781ed05b6 0x25d44968587016d 0x1ebc5a58a931522)) (q (w 0x61e24486f10df6 0x61c0d0c1a106fd 0x1d0c3ac8a5c830f 0x61c5b08a688387) (w 0x121433587430386 0x5bc34781a0830f 0x13ac0c384df0016 0xbc089808101a2)))))) (q (q (q (q (q (w 0x148c2ac85271566 0x122423980dd0946 0xf8422b8419090a 0x19ac005837907ce) (w 0xe409440818a66 0x34625185271566 0x4a616d800b1461 0x1dc01780311565)) (q (w 0x34406e402f86f2 0x9ac335839f046e 0x5dc09487430102 0x23e42bc40318022) (w 0x76c396806b010e 0x1d40eb8ab307da 0xde43a18031001e 0x44a018c66b0016))) (q (q (w 0x132c39684a50066 0xde43a180310992 0x5a018c66b0016 0xd7c043806b1a12) (w 0xb8c39684a302fe 0xde43a184c91466 0x1c2019c0310cd6 0x4140bf835f08e6)) (q (w 0x1ae3358379094a 0x1c600b84730109 0x188c37d8b4b0ad1 0xd7446f836107c2) (w 0x1d0c0358ab301f6 0x15b42ad80710016 0xde433580310066 0x1ac017815c80d7)))) (q (q (q (w 0xde401880330ab6 0x6bc1fd402f8cd6 0x334396810500e2 0x1d0c0878bd71566) (w 0xde401781cf0cd6 0x72424280dc8063 0xfd41fd835f07c2 0xbc0e7866b06ba)) (q (w 0x53a018c03106f2 0x5c2019c07108fe 0xc2035c1af0e5a 0xbc03583790066) (w 0x1bfc11240318cd6 0x13c02a801d02da 0x73c0358401029e 0xde4335802f0062))) (q (q (w 0xcc19c83e68067 0x73c03580310802 0xbe1bc866b005e 0xc61f2804d05a9) (w 0xce35381590c4d 0x25a018c1270061 0x47c023404d8252 0x140c0188b9d0f9e)) (q (w 0x14241bc87790066 0x19ac2de872f005e 0x33b417281728063 0x1de4514804901fa) (w 0x1cbc07e814a808f 0x1240888a288093 0x142402687430062 0xc633585bd005e))))) (q (q (q (q (w 0x6000834b0125 0x4023898b139d 0x122423983dd0dfe 0x16f4313872d0062) (w 0xbc284804d0e86 0x61bc866b0066 0x14240008157139d 0x273a000c04d005e)) (q (w 0x454886a302da 0xbc284804d06f2 0xecc06d8ad88003 0xbc284804d095e) (w 0x19404f40018002 0xc600581f0805f 0x273a019c0770039 0x116c01880fd02d2))) (q (q (w 0x54441040338066 0x65a007c015001e 0x132c67684a5079e 0xde4007818f0302) (w 0x106c343400f8002 0x41bc816d030a 0xde40a483e5139e 0x1a1a007c00f0066)) (q (w 0x19cc0b68185084a 0x41bc800f139e 0xe62000c0310066 0x1f92007c76b0f56) (w 0x119457b4015808a 0x129c0aa8bb28063 0x11627d84e68067 0x13b2023cd0f00dd)))) (q (q (q (w 0x2a402b40498952 0x1562b28b86809b 0x24b2032c5a11215 0x1ae142801d05ea) (w 0x34c2038c4550039 0x7203acd7d1596 0x8400a407783ce 0x357a00ac3c30776)) (q (w 0x59c31f4021829a 0x11a45d140818c7a 0x21e113801c810b 0x72033c0670039) (w 0x9d405640938416 0x27e02b83ad0c86 0x2e7a056c011147d 0x72066c36908ce))) (q (q (w 0x19ec00e40d1840a 0xc242a2878481b7 0x3ee111801c81bb 0xc654980311515) (w 0x3f60d881a912b1 0x152082c1ab026d 0x14c48540558f92 0x22bc200801b0a9a)) (q (w 0x782087c3fb07ea 0x7142e141118886 0x20e08680828227 0x1ba086c5b70231) (w 0x1a0406141198ace 0x47e008859e8187 0x4d2093c0110009 0x1ec0374129834a))))))) (q (q (q (q (q (q (w 0x241424b814680f7 0x1f6037875f00fa 0x7209ac28f0039 0x79400e41478522) (w 0x52e145801c8293 0x7203fc07f0039 0x89400e406380c6 0x43e0878096803b)) (q (w 0xf9a0a6c5310329 0x25a0a7c4ff00fe 0x8640a788df05b6 0xd7400d835b10f2) (w 0x53e049889e8037 0x7a0a8c54d012d 0x2c54109891b0572 0x192c6ed83690a7e))) (q (q (w 0x43c00d814d10ee 0x43e0088a288037 0x1694704814d82a2 0x55603f801c82a3) (w 0x5320abc07f01f5 0x2fd458541598126 0xcf4369812682bb 0x59e5c684ea824f)) (q (w 0x52e0a3814b0465 0x31fa0b4c53f1ab5 0x4f41da83a50126 0xdca0b6c07f09fe) (w 0x720b7c6970d22 0xabc308864517ea 0x1920b8c6910e32 0x1a3c04240658b4e)))) (q (q (q (w 0x2dcc29c801c810b 0x19142608be307a2 0x1cbc1ac4173841a 0x2fd416982d10642) (w 0x239c0bbcac9155a 0x1664326817f8e96 0x5cc30182b08303 0x325c0bf86450982)) (q (w 0x1b6c3cd85990302 0x5ce16c898109aa 0x23645c780f30299 0x6ac09f417f8276) (w 0x30a403b88a88303 0x7420c2c73d0d5a 0x61e09e813b0356 0x2ec20c7c5a51489))) (q (q (w 0x65e318819597ea 0xb4400e82a70295 0x6865fa81508297 0x720d2c32116f1) (w 0x6be16982d103f2 0x2c2c1548093021d 0x23dc04b41c39626 0x5420e4c01114d2)) (q (w 0x8ac00e415180ce 0xb6453441cd97ea 0x20ea0e7c9fb0022 0x74e11586c517ea) (w 0x3ea0ebc0631c1d 0x24c19c81af835e 0x78603381a083b7 0x4c00b80190299))))) (q (q (q (q (w 0x662b285550027 0x1120f2c5a71895 0x40400c80a50e46 0x19544b240198b52) (w 0x14ec62c8264808b 0x1dc31240a58d8a 0x532080c73d0d5e 0x21a033c0670b4a)) (q (w 0x2ea0f3c24b04a2 0x741278293015e 0x21e0d58135010e 0x2be2bf87231bc9) (w 0x18e0498063061d 0x27da030c0611475 0xcec01e40bb863e 0x12cc00a403d8b76))) (q (q (w 0x19c3f7401581c2 0x3cc0ac41eb829a 0xcec09b82d3035a 0x10a0acc1b900fe) (w 0x106c2464043856a 0x22c062829304b2 0x280c32680ba835b 0x6840d740bb93ea)) (q (w 0x5ac301819917ea 0x13b43d6811e8333 0x219c478825a823f 0x27f408f839107f2) (w 0x6641698bb10e5e 0x27ec49e846505a2 0x2fd416c89f51406 0xb6405d411f85b6)))) (q (q (q (w 0x1ef400c40bb823e 0x47e16c82c88033 0x299c0f6c4fb101d 0x47c5fa80bb0b52) (w 0x35205dc7490176 0x13fc507810d1706 0x4361d1840d00fe 0x741228b9d01c9)) (q (w 0x2fd4206807f02ae 0x2ec16c82db127a 0x31205dc09703a6 0x3960dd808b026a) (w 0xb3208fc1d705dd 0x16a40f640bb8176 0x20402781ae82af 0x2fd4301816b17c6))) (q (q (w 0x20605d8096809f 0x4a01ec7d50079 0x1b143e1829b008a 0x2ee16c8960808b) (w 0x17a083c1070299 0x13d45fa818f1c12 0x74c04084a114ce 0x67c4c0405f812e)) (q (w 0x260207ec0fd12c2 0x2824503858f184a 0xb642e3805f03f6 0x280c29f81e8833f) (w 0x67e0cf82d913ee 0x2ac1b48199131d 0x262429e8dd510ae 0x163c2c5846509aa)))))) (q (q (q (q (q (w 0x2ee2a080ba8377 0x75e232883f059a 0x2c5400f819914e5 0x1d2c2a080ed11d2) (w 0x67c0eb8a4d12e6 0x25546128932803f 0x163c29f8541126a 0x25442328a89107e)) (q (w 0x17c00f894512ae 0x24c5d884ec803f 0xe44024419f8756 0x12602c80670782) (w 0x1cbc276844f0c85 0xea45fa82d11762 0x6a00fc01f0026 0x31a0f4c0ff033e))) (q (q (w 0x2d0200fc2db003e 0x6ec54441ed80be 0x20fc3a588f110ce 0x10405c41bb88ca) (w 0x10d414e81370fca 0xec1b584b1197e 0x6ec18b80670156 0x15fc47384d516aa)) (q (w 0x23bc46b85330b1e 0x375442b8dd305b2 0x119441f80150a7e 0x162c202858307e2) (w 0x1d2c47888671512 0x18416c893d0006 0x7b43a588ef11ae 0x7e16c89f7003e)))) (q (q (q (w 0x7c01dc2d91405 0x20fa00fc0c705b6 0x75c01d40618176 0x52a00fc0c7003e) (w 0xee1158bf502a2 0xc5c00981e9026d 0x15fc4c08a07184a 0x163c5aa853f0a66)) (q (w 0x1dc17689fc8157 0x51c048825903b2 0x1aa413688e50422 0x23a44c08a070156) (w 0x14fc5aa857f0e96 0x5416c80490b1e 0x358c433800307e2 0x1d2c4788b27057a))) (q (q (w 0x16c41f858b0afe 0x8cc079802680b7 0x3407289a50146 0xe344c0891f0356) (w 0x115c16c802782c2 0x28c42c7805b08ce 0x58a02dc1ed003e 0x53c031814b0322)) (q (w 0x6ac09b80f30036 0x22c048c00d038a 0x71400680c50112 0x176422b891f0356) (w 0x24f43a588f1164e 0x16c2ec846705b2 0x1d2c4788b27003e 0x16e06382db059a))))) (q (q (q (q (w 0x732044c54112c1 0x24f448f81ab001a 0x16c030846705b2 0x31c16682db003e) (w 0xb3c15481ea803f 0x10400d405b812a 0x36407980ff02ca 0x8c0cc89fc8037)) (q (w 0x1d9c02f84291406 0x14d44738ac90f46 0x172c0cd805b0642 0x8e3a5801f1302) (w 0x280c11a87670519 0xc8443d87a30f4a 0xc0cd802300b6 0x10a429e853505b2))) (q (q (w 0x239c564805f0b96 0x8e00f81ed0e96 0x247c5ed81130121 0x17c4c081a700b6) (w 0x2a9465540418336 0x5f419083370306 0xeea030ca0700b6 0x54259832103aa)) (q (w 0x66c020806100b6 0x2b244748b150006 0x1d2c478886711ce 0x173c29982d903da) (w 0x14f429f801f0b96 0x12409b40158046 0x66c2bf85cd0047 0x1040bd80268093)))) (q (q (q (w 0x115c23384651406 0x12c00d80490ba2 0x219c4748b1509aa 0x1d2c4788b27019e) (w 0xb6400f801503da 0xb6c06382d9127a 0x4d408f8136802b 0x249443d81ab0116)) (q (w 0x66c0d481b71312 0x25140cd805b13ee 0x5616d8015003e 0x17c4bc81b11411) (w 0x12f40cc8c4e8037 0x23a458a802301b2 0x8e3a588f110ce 0x8c28e81a3011d))) (q (q (w 0x2c540cd85c70e92 0x17342bf874b11d2 0x5400f82d90b96 0x2a92011c2d913ea) (w 0xd425b8115034a 0x6ac09b80c501b2 0x2c5448f8a03001a 0x115c4738ac911d2)) (q (w 0x2242e8846508ce 0x1d2c4788b270336 0x5400d82d90046 0x27d416c893d003e) (w 0x5400f8c6b05b2 0x6c44889688037 0x81a00ac01f002a 0x5416c893d0332)))))))) (q (q (q (q (q (q (q (w 0x7140d6401585b6 0xa14176892d03b2 0x2c14451805904ee 0x171c2c680b117fe) (w 0x6e0d4836908ca 0x3cc0af83f707b5 0x5d409f80c50526 0x22c0d5808702f2)) (q (w 0x9dc142892d038a 0x32c1fc401f845e 0xbb45fe88fd03ba 0xd3c4228847162a) (w 0x6a41b484650036 0x17640578b588037 0x218445188d307f2 0xacc176402388ca))) (q (q (w 0x6e16b89530036 0x185c3478b29071d 0x8c554801b056e 0xda44c981a9003e) (w 0x29d4190833b12a6 0xc64012827101c6 0x14cc2e3876b00e2 0x2a4a00dc2d70a7a)) (q (w 0xc64071401f8022 0x7c00d80711516 0x6e26a804b0a66 0x14fc00d80111521) (w 0x7e2c580e68037 0x35c4485819f0769 0x2394174823f135e 0x6e402d83370662)))) (q (q (q (w 0x7c1214023984a 0xbf4179832b15ee 0x264c2c7802b0352 0x444a987d30046) (w 0x14d42e3853308ca 0x1e6c26a804b0a7a 0xb5c00183b30036 0xc0088a8a8007)) (q (w 0x36c39a8b5a8007 0x6c0b689528037 0xc16b80ad0037 0x7e39580288007) (w 0x8e16b803b12a5 0x6a001c00300a6 0x1dd406a401b85ae 0x1cf41f481850466))) (q (q (w 0x2a4c30183830202 0x28fc13d86450a66 0xcb2012c0230006 0x264c612890b04a6) (w 0x1f4c018858f004f 0x9a014c5c70f36 0x1aec08480290656 0x34431f863d0752)) (q (w 0x943cd87d305d2 0x180c32285c70a66 0x8c0018a3f04f6 0xe0c01980d4804b) (w 0x61411987d300ba 0x9e301810105d2 0x24b44a981ab070d 0x6d41d4826904ea))))) (q (q (q (q (w 0x18fc31e819b036e 0x180c01380d1004a 0x171c2998a3f04f6 0x6c01180030c8a) (w 0x340c41140038022 0xe0088003149e 0x6e26a82d711fd 0x4b407b809b021d)) (q (w 0x208c011c4a1099a 0x15045278b670036 0x44001853312ea 0x6e0e98a928007) (w 0x20c39280210299 0x26c2668c330546 0x13544a988ff0206 0x122c4c982d70942))) (q (q (w 0x15144ba85330036 0xc548853f149e 0x24b40d583528037 0x1a4406488d3022e) (w 0x3a43a18a7504f6 0x13544a988ff0206 0x8654584a10602 0x36845278a3f05ae)) (q (w 0x151452789750036 0xc2998a910a7e 0x16ec09340038022 0x9600888228037) (w 0x9e27d81c702fd 0x44012800314d2 0xc65ed81b28053 0x14410181e50025)))) (q (q (q (w 0x9fc16740138f92 0x19402a80310d52 0x13ec00987c90b56 0x72c0c040138f36) (w 0x19c14c830e8063 0xaec1698e0903b2 0x2b2441b8bf50fd2 0x24b40948843108a)) (q (w 0x1e6c27d82ff0062 0x264c195857f1516 0x1c7452740338b56 0x293a01ac0d901da) (w 0x2fd440740418d1a 0x4c01a803309f6 0x9401489750a66 0x4e001801114d2))) (q (q (w 0x4e2019c03b0049 0x16ac03289930656 0x1b451f82ff0afe 0x293c019868d1516) (w 0x25d40098a910a96 0x4453480250052 0x152c02040138006 0x2a4c2d480191522)) (q (w 0xa44ba80250026 0xe001801114d2 0x27dc4fd853f140d 0x440018a048027) (w 0x6619580788007 0x4aa012c0f700cd 0x2d9c25080231556 0x63a011c1f1149e)))))) (q (q (q (q (q (w 0x32940a68a4f11fe 0x48c26a8391075e 0x13b40a186428053 0xb445d8872f0052) (w 0x2fd453a8e0905a6 0x2a2c0f880030332 0x29a450289750362 0x1dc3134029947e)) (q (w 0x35c40b3403383ce 0x2e0c549845d1326 0x135403f840d021a 0xe8c0f884ff0766) (w 0x25d45348a050052 0x4f401c830e8053 0x31fc0338299075e 0x55c70482d305a2))) (q (q (w 0x13ec5fa82c30062 0xa601481f1006b 0xa401cc03b03e1 0x4ec07980668053) (w 0x2a144c94041827e 0x340c0818a910916 0x18fa024c02903e2 0x12e53a860302d6)) (q (w 0x163c015832b1669 0xae0cd81b91326 0x239436c81210c85 0x15c05480a70216) (w 0x4cc1da83af0126 0x14e0f081f080a3 0x1444c981a90031 0x13d45278a9301b2)))) (q (q (q (w 0x293c01587d3026e 0xc0f8802909ea 0x29a45028a9300a6 0x1460cc8a748033) (w 0x293c00c8a910166 0x29a451f81f109ea 0x10200cca931516 0x640248a4f0056)) (q (w 0xa40f880031526 0x5a00cca69140a 0x8cc391810b007e 0x95c26980a911ca) (w 0xebc204801b0b76 0x2e7c1b4804a802f 0x15c00b89930352 0xed409883af0126))) (q (q (w 0x2a2c23280d90266 0x5e27a8a4f14d2 0x2f415a80cd00a1 0x71449684f5149e) (w 0x22b4426802903e2 0xc232819b0bb6 0x5c09b401b8512 0x6400d81f10052)) (q (w 0x28fc5348a8b140a 0x5e0f881e10006 0x6e00b803d0031 0x264c0d48ab500a1) (w 0x5c54883010036 0x28fc54581f10006 0x50200bca69140a 0x6e0dc809901fe))))) (q (q (q (q (w 0x3641da818b096d 0xac0f0813c8057 0xc2ed88a3162a 0xe0d4802903e2) (w 0x2a44555802d0041 0x48c52780230942 0xc534802903e2 0x6400b801b1326)) (q (w 0x2a2c232802903e2 0xec5348a05147e 0x9c0f8400383e2 0x7c2001c0030052) (w 0xe0088003032e 0x36244800d1a01 0x228200bc3a10099 0x41200cc5d902ee))) (q (q (w 0x1cbc04f401b8206 0x28a467f83a7041e 0x142c2ef813d01ee 0x4dc08185168043) (w 0x9e03381368047 0x11942c381b10031 0x6040d580228033 0x4940ff892d071a)) (q (w 0x171c2c381771142 0x25d451f8a5d08ca 0x28140f88a8b0032 0xc52e8a3f1526) (w 0x8e07b81068033 0x40c0dc8ca9004d 0x6601c8018804f 0x6340c484d708a5)))) (q (q (q (w 0x78c1698bb10502 0x28a45488093002e 0x4f44ba80f7016e 0x2b5c0138217027e) (w 0x289c0db807b149e 0x2a4c2c38a0514fe 0x1fc1d9800314ba 0x3200bc1f10032)) (q (w 0x1f4545897501e6 0x36456b806f0dba 0x24b40df8137027e 0x2a4c0018a5d002e) (w 0x7c400c807f0766 0x5e081813c801b 0x1ec4ba8a4f15ae 0x344c981a908ba))) (q (q (w 0x297453f8a2700fe 0x2a4c50281f10006 0x574006c0190766 0x28fc027827a8033) (w 0x1aec19080048053 0xc3a002cd6f017a 0x4d40d5814917ea 0xeb40f1801e8057)) (q (w 0xaa4128824d1452 0xac168830f0e5e 0x6ac1388b9d026a 0x293c17f8005125a) (w 0x235c456884d0dde 0x2345488bf5114e 0x7fc014804f14ea 0x644c981b108ca))))))) (q (q (q (q (q (q (w 0x281451f800d03e2 0x2a2c2e3800314ba 0x2fc127830e8057 0x9dc49684510356) (w 0x2c1405e81e30222 0x9c41908b9d001e 0x234548802b16ce 0x21345fa804f14ea)) (q (w 0x1bbc0ff8a4f115a 0x28fc0068a8b08ca 0x264c2c482ff0362 0xc52e8a050032) (w 0x6600681d303e2 0x171c0028a97022d 0xc0f98a8b140a 0x412002c00d0ed6))) (q (q (w 0x3c169402b838a 0x2fd4015892d000a 0x22b4453884d11ae 0x9c4c981a903fe) (w 0x7cc5b3856f0206 0x25d452e8a05000e 0x28fc54584650032 0xc00681f10052)) (q (w 0x24b4081802a800b 0x29d405a899b149e 0x7fc45388d7009e 0x14548815d1326) (w 0x2974502800d03e2 0x119400c89750006 0x32002ca3f1516 0x16002800783a6)))) (q (q (q (w 0x7c4007c2170385 0x16244c98005001a 0x369a00cc00314ba 0x16244c9801903e6) (w 0xc52e85c70afe 0x93400f4019801a 0x24c03182d104a2 0x4f40388023026a)) (q (w 0xba00fc07f0a16 0x4f42858023098e 0x1fc285801f03c6 0x7c00b81d0803f) (w 0x1fc285813f001e 0xaec0ec8062803f 0x364011813502e2 0x744180818700e2))) (q (q (w 0x1fc285813f001e 0x240445b89070fe2 0x2a44348897501ba 0x171c502800d003e) (w 0x140008a7503e2 0x142c03f80171516 0x1ae2000c00503e2 0x21440b7400f8362)) (q (w 0x2ac464d87d702d2 0x228c07080ef023a 0x6a42c081190f1a 0x5e03783010a7e) (w 0x25d400b81591325 0x4527806f001e 0x7c45138a8b0032 0xc52e8a05001a))))) (q (q (q (q (w 0x600380050766 0x7041208025027d 0x40de40058a0e 0x3712003c00314ba) (w 0x235c0038029010a 0x281451f8a8b1092 0x1e0008a690006 0xdc0a98bf50649)) (q (w 0x4a454987bd1772 0xbfc5458561000e 0x2814002899312ea 0x453481f1149e) (w 0x360278a92800f 0xa1417f8a911a5a 0x141c09f81cb125a 0x264c0ce8a5d1516))) (q (q (w 0x45348a05000a 0x8a007c00303e2 0x213406480bd028a 0x29d44cd88db11a6) (w 0x34b45498029001e 0x24b414280071522 0x2a2c52e813f0396 0xbfc0018507147e)) (q (w 0x144c98975033a 0x29a40f88a4f140a 0xfdc1c540078002 0x77c0ad84cb099a) (w 0x34b45498071045e 0x1ac58080d71522 0x169407b84a50552 0xbfc0ce800700ce)))) (q (q (q (w 0x2a2c0018a5d12ea 0x144c98a050a0e 0x7c40008a69149e 0x1c0e38040800f) (w 0x45348a4f0a0e 0x3453a400783e2 0x2a2c076809d195a 0x28141808a3f092e)) (q (w 0xc52e800700de 0x1dc0b580fa801b 0x35f463682de801f 0xb4c43d800f14ea) (w 0x4dc06f83b50126 0xc52e806f0602 0x5ec0008a69038e 0x654540400f83e2))) (q (q (w 0x10400780670266 0x7c40008a69038e 0x29d41c88230801f 0x3c4c980750a9e) (w 0x1bc18084971526 0x302007c00314ba 0x13c53a83690d22 0x1bc51f813701b2)) (q (w 0x1bc18081e114ba 0x29a40e3800314ba 0x28fc00781f10002 0x344ba800f0052) (w 0xc51f8007140a 0x158401040079516 0x72c4c980751522 0x2832006c511027e)))))) (q (q (q (q (q (w 0x267c3de8731006e 0x3e03485110ac2 0x21142998b1d01e1 0xc84392834f0d62) (w 0x2ec416982d10c8a 0x4f4011809303b6 0xa1403f813f0336 0x2a4c0078a910d22)) (q (w 0x72c17f892d001a 0x1409f8a75140a 0x2a2c0018a5d00d2 0x9bc4ba807f0a22) (w 0x7c40008a69000e 0x12ec1908ae8801b 0x3e1b183b90142 0x1ac200bc21f0065))) (q (q (w 0x3c00b8a750512 0x4f44968193050a 0x125c54580710062 0x1bc184854b01da) (w 0x264c0238a93033a 0x25d4288807f15aa 0x4534800704de 0x28140018a5d03e2)) (q (w 0x7c401d800d149e 0x193450140018022 0x1e53380008007 0x27e2006c2d90001) (w 0x2922007ca0900be 0x20452940118462 0x66052883c802f 0x1a00fc0d30001)))) (q (q (q (w 0x3450140218076 0xd400340258042 0x73c00f80250db6 0x11dc2d68018803f) (w 0x9e07580008033 0x1600380051301 0x103403f8bf5035d 0x140bd81730053)) (q (w 0x3400381c90002 0xb22012c025003e 0x13543a48025001a 0xae000801f0392) (w 0x46a013c021004d 0xe4c2cb880906da 0x24ac37288290186 0x23bc5588aad11ae))) (q (q (w 0x9f414188e911ce 0x1a4423488d50e96 0x27fc503891f13ea 0x141c018802913fa) (w 0x845018027000a 0x3d400b800d0012 0x7c0e4802b0002 0xf4400e4005800e)) (q (w 0x8c4158844b0c9e 0x180c0b58bf50442 0x1f0c00c80448013 0x260278008802f) (w 0x240b580171411 0x2c0e48025001a 0x1c00f84d5000a 0x2426281548017))))) (q (q (q (q (w 0x2fd4110844b0042 0x5ac30280070022 0x1400580010102 0x7c0e480f509aa) (w 0x68409e40058002 0x2627a843f0046 0x247c0cd801b01f9 0x26042c4812f1512)) (q (w 0x13c5858a030982 0x28244fa8c1103a6 0x1426a8007001a 0x30440d7400b8002) (w 0x34005840d00fe 0x34000800f000e 0x27d401d80028017 0xe00680070002))) (q (q (w 0x1914001807f035d 0x30440bb88e70e96 0x1400585870002 0x27e2001c007001a) (w 0x1c00680030012 0x260408b408007 0x22005c2d901f1 0x1e02004c0010006)) (q (w 0x5dc47d887d0086 0x161c16c89f70026 0x1d7c00080050b8e 0x34c004800300e6) (w 0x4001800b0002 0x240cb80148013 0x1c00080050006 0x12e)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2550303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z4074 u96 96),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1898 101),(R Z2511 u51 51)⟩,⟨⟨Z188,Z3710,Z188,Z188⟩,⟨Z1197,Z4157,Z1197,Z1197⟩,Z2051,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z497,Z3876,Z497,Z497⟩,Z1513,Z2259,Z2902⟩,⟨⟨Z736,(R Z3966 u96 96),Z736,Z736⟩,Z1756,Z2383,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z4093,Z1038,Z1038⟩,(R u101 Z1937 101),Z2586⟩,⟨⟨Z331,Z3758,Z331,Z331⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2093 121),Z2778⟩,⟨⟨(R Z536 u27 27),Z3904,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1553,Z2299,(R u121 Z2932 121)⟩,⟨⟨Z783,Z3990,Z783,Z783⟩,Z1798,Z2409,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u21 Z1085 21),Z4112,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1985 101),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z403,Z3797,Z403,Z403⟩,(R Z1336 u92 92),Z2154,(R Z2829 u51 51)⟩,⟨⟨(R Z617 u92 92),Z3927,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u28 Z1607 28),Z2342,(R u121 Z2979 121)⟩,⟨⟨Z810,(R Z4023 u20 20),Z810,Z810⟩,(R Z1843 u44 44),Z2432,Z3296⟩⟩,⟨⟨⟨Z172,Z3653,Z172,Z172⟩,⟨(R u21 Z1144 21),Z4132,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2023,(R u115 Z2680 115)⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,(R u85 Z1475 85),Z2198,Z2869⟩,⟨⟨Z671,(R Z3946 u96 96),Z671,Z671⟩,(R u101 (R u65 Z1704 65) 101),Z2367,(R u57 Z3111 57)⟩,⟨⟨(R Z906 u20 20),Z4041,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1865,Z2466,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u115 (R u91 Z971 91) 115),(R Z4078 u96 96),(R u115 (R u91 Z971 91) 115),(R u115 (R u91 Z971 91) 115)⟩,(R u37 Z1907 37),Z2551⟩,⟨⟨Z284,Z3716,Z284,Z284⟩,⟨Z1214,Z4161,Z1214,Z1214⟩,Z2056,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,Z1519,Z2263,Z2908⟩,⟨⟨Z753,Z3970,Z753,Z753⟩,Z1760,Z2389,Z3187⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1050 21),Z4098,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1941 101),Z2591⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2106 121),Z2793⟩,⟨⟨(R u28 Z573 28),Z3910,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1562,(R u101 Z2311 101),(R u121 Z2940 121)⟩,⟨⟨Z787,Z3999,Z787,Z787⟩,(R u115 Z1808 115),Z2414,Z3246⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1105 85),Z4116,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1995 101),Z2659⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1340 u92 92),Z2164,(R u115 Z2839 115)⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,(R u28 Z1618 28),Z2347,Z3052⟩,⟨⟨Z818,(R Z4028 u20 20),Z818,Z818⟩,Z1847,Z2437,Z3304⟩⟩,⟨⟨⟨Z176,Z3660,Z176,Z176⟩,⟨(R u85 Z1159 85),Z4138,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z2030,Z2684⟩,⟨⟨Z476,Z3859,Z476,Z476⟩,(R u85 Z1484 85),(R (R Z2220 u75 75) u123 123),(R Z2883 u64 64)⟩,⟨⟨Z698,Z3950,Z698,Z698⟩,Z1726,Z2371,Z3129⟩,⟨⟨Z923,Z4046,Z923,Z923⟩,Z1869,Z2475,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z4082,Z1016,Z1016⟩,(R u37 Z1913 37),(R Z2563 u58 58)⟩,⟨⟨Z293,Z3722,Z293,Z293⟩,⟨Z1221,Z4165,Z1221,Z1221⟩,Z2060,Z2764⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,Z1536,Z2267,(R u57 Z2923 57)⟩,⟨⟨(R Z771 u75 75),Z3977,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1765,Z2394,Z3206⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1066 85),Z4102,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1961 37),(R u115 Z2627 115)⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,Z1294,Z2122,Z2798⟩,⟨⟨Z604,Z3917,Z604,Z604⟩,(R u91 Z1591 91),Z2325,(R u121 Z2944 121)⟩,⟨⟨Z793,Z4011,Z793,Z793⟩,Z1813,Z2418,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1109 85),Z4122,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1999 101),(R (R Z2670 u20 20) u51 51)⟩,⟨⟨(R u65 Z440 65),Z3826,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2168,(R u115 Z2849 115)⟩,⟨⟨Z648,Z3936,Z648,Z648⟩,Z1659,Z2354,Z3095⟩,⟨⟨(R Z827 u96 96),(R Z4032 u20 20),(R Z827 u96 96),(R Z827 u96 96)⟩,Z1853,(R (R Z2456 u44 44) u64 64),(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z180,Z3666,Z180,Z180⟩,⟨(R u85 Z1169 85),Z4143,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2042,Z2688⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,Z1500,Z2251,Z2888⟩,⟨⟨Z719,Z3955,Z719,Z719⟩,Z1732,Z2375,(R u121 Z3143 121)⟩,⟨⟨Z927,(R Z4065 u96 96),Z927,Z927⟩,(R u37 (R Z1888 u5 5) 37),Z2481,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z4086,Z1025,Z1025⟩,(R u101 Z1933 101),Z2574⟩,⟨⟨Z308,Z3746,Z308,Z308⟩,(R Z1232 u96 96),(R u57 Z2070 57),Z2768⟩,⟨⟨Z519,Z3897,Z519,Z519⟩,Z1546,Z2271,(R u57 Z2927 57)⟩,⟨⟨(R Z776 u75 75),(R Z3981 u20 20),(R Z776 u75 75),(R Z776 u75 75)⟩,(R Z1788 u51 51),Z2401,Z3210⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1079 21),Z4106,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u37 Z1971 37),(R u115 Z2639 115)⟩,⟨⟨Z391,Z3780,Z391,Z391⟩,Z1305,(R (R Z2141 u44 44) u58 58),Z2804⟩,⟨⟨(R Z613 u75 75),(R Z3922 u20 20),(R Z613 u75 75),(R Z613 u75 75)⟩,(R u91 Z1597 91),Z2335,(R u121 Z2975 121)⟩,⟨⟨Z804,(R (R Z4019 u20 20) u96 96),Z804,Z804⟩,Z1825,Z2426,Z3291⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1128,Z4128,Z1128,Z1128⟩,Z2016,(R u115 Z2676 115)⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,(R u28 Z1407 28),(R (R Z2191 u44 44) u59 59),Z2856⟩,⟨⟨(R Z665 u69 69),Z3940,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2361,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z883,Z4037,Z883,Z883⟩,Z1860,(R (R Z2460 u44 44) u64 64),Z3318⟩⟩,⟨⟨⟨Z184,Z3680,Z184,Z184⟩,⟨Z1190,Z4147,Z1190,Z1190⟩,Z2046,Z2692⟩,⟨⟨Z491,Z3871,Z491,Z491⟩,Z1507,Z2255,Z2897⟩,⟨⟨Z723,Z3960,Z723,Z723⟩,Z1752,Z2379,Z3158⟩,⟨⟨(R Z931 u81 81),(R Z4069 u96 96),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u101 Z1892 101),Z2485,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3430,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R Z4075 u96 96),Z968,Z968⟩,(R u101 (R Z1904 u69 69) 101),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z191,Z3712,Z191,Z191⟩,⟨Z1198,Z4158,Z1198,Z1198⟩,Z2052,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z498,Z3877,Z498,Z498⟩,Z1515,Z2260,Z2905⟩,⟨⟨Z747,Z3967,Z747,Z747⟩,Z1757,Z2385,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u92 92),Z4095,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1938 101),Z2588⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,(R u121 Z1268 121),(R u121 Z2096 121),Z2790⟩,⟨⟨Z565,Z3906,Z565,Z565⟩,Z1556,(R u101 Z2304 101),(R u121 Z2933 121)⟩,⟨⟨Z784,Z3993,Z784,Z784⟩,(R u115 Z1799 115),Z2411,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1086 21),Z4113,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1986 101),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z404,Z3810,Z404,Z404⟩,(R Z1337 u92 92),Z2156,(R Z2832 u51 51)⟩,⟨⟨Z618,Z3928,Z618,Z618⟩,Z1609,Z2344,(R u121 Z2980 121)⟩,⟨⟨Z812,(R Z4024 u20 20),Z812,Z812⟩,(R Z1844 u44 44),Z2433,Z3298⟩⟩,⟨⟨⟨Z173,Z3654,Z173,Z173⟩,⟨(R u21 Z1145 21),Z4135,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z2025,(R u115 Z2681 115)⟩,⟨⟨Z472,Z3840,Z472,Z472⟩,(R u85 Z1478 85),Z2201,Z2875⟩,⟨⟨Z678,Z3947,Z678,Z678⟩,Z1712,Z2368,(R u57 Z3112 57)⟩,⟨⟨Z920,Z4042,Z920,Z920⟩,Z1866,Z2471,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u115 Z972 115),Z4079,(R u115 Z972 115),(R u115 Z972 115)⟩,(R u37 Z1908 37),Z2553⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,⟨Z1215,Z4162,Z1215,Z1215⟩,Z2057,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z502,Z3881,Z502,Z502⟩,Z1521,Z2264,Z2909⟩,⟨⟨Z758,Z3971,Z758,Z758⟩,Z1761,Z2390,Z3193⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4099,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1958,Z2592⟩,⟨⟨(R Z349 u69 69),Z3763,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z2794⟩,⟨⟨(R u28 Z577 28),Z3914,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1563,(R u101 Z2316 101),(R u121 Z2941 121)⟩,⟨⟨Z790,Z4001,Z790,Z790⟩,Z1809,Z2415,Z3247⟩⟩,⟨⟨⟨Z113,Z3618,Z113,Z113⟩,⟨(R u85 Z1106 85),Z4118,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1996 101),Z2661⟩,⟨⟨(R u1 Z411 1),Z3821,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1378 91),Z2165,Z2840⟩,⟨⟨(R Z643 u5 5),Z3932,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1620,Z2348,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z821,(R Z4029 u20 20),Z821,Z821⟩,Z1848,Z2439,Z3307⟩⟩,⟨⟨⟨Z177,Z3661,Z177,Z177⟩,⟨(R u85 Z1166 85),Z4139,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2031,Z2685⟩,⟨⟨Z477,Z3860,Z477,Z477⟩,(R u85 Z1487 85),(R (R Z2221 u75 75) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z707,Z3951,Z707,Z707⟩,Z1727,Z2372,(R u121 Z3132 121)⟩,⟨⟨Z924,Z4047,Z924,Z924⟩,Z1870,Z2476,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z4083,Z1018,Z1018⟩,(R u37 Z1915 37),(R Z2565 u58 58)⟩,⟨⟨(R Z297 u69 69),Z3724,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1224,Z4166,Z1224,Z1224⟩,Z2061,Z2765⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,Z1543,Z2268,(R u57 Z2924 57)⟩,⟨⟨(R Z772 u75 75),Z3978,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1770,Z2395,Z3207⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4103,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u37 Z1962 37),(R u115 Z2630 115)⟩,⟨⟨Z383,Z3775,Z383,Z383⟩,(R u28 Z1299 28),Z2135,Z2799⟩,⟨⟨Z606,Z3918,Z606,Z606⟩,(R u91 Z1592 91),Z2329,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z795,Z4013,Z795,Z795⟩,Z1818,Z2420,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1110 85),Z4123,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z2000 101),(R (R Z2672 u20 20) u51 51)⟩,⟨⟨(R u65 Z441 65),Z3827,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2169,(R u115 Z2850 115)⟩,⟨⟨Z650,Z3937,Z650,Z650⟩,(R u37 (R u1 Z1666 1) 37),Z2356,(R Z3099 u123 123)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4033 u20 20),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1854,(R Z2457 u44 44),(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z181,Z3668,Z181,Z181⟩,⟨(R u85 Z1170 85),Z4144,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2043,Z2689⟩,⟨⟨Z486,Z3864,Z486,Z486⟩,Z1501,Z2252,Z2891⟩,⟨⟨Z720,Z3957,Z720,Z720⟩,Z1735,Z2376,(R u121 Z3144 121)⟩,⟨⟨Z928,(R Z4066 u96 96),Z928,Z928⟩,(R u101 Z1889 101),Z2482,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3463,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1034,Z4087,Z1034,Z1034⟩,(R u101 Z1934 101),Z2577⟩,⟨⟨Z309,Z3749,Z309,Z309⟩,Z1235,(R u57 Z2074 57),Z2770⟩,⟨⟨Z525,(R Z3900 u20 20),Z525,Z525⟩,(R Z1547 u96 96),Z2273,(R u57 Z2928 57)⟩,⟨⟨Z777,Z3983,Z777,Z777⟩,(R Z1791 u51 51),Z2402,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1080 21),Z4108,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1972 37),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z400,Z3782,Z400,Z400⟩,(R Z1313 u58 58),(R Z2142 u58 58),Z2806⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z3923,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u91 Z1598 91),Z2336,(R u121 Z2976 121)⟩,⟨⟨Z805,(R Z4020 u20 20),Z805,Z805⟩,(R Z1839 u44 44),Z2427,Z3292⟩⟩,⟨⟨⟨Z148,Z3645,Z148,Z148⟩,⟨Z1129,Z4129,Z1129,Z1129⟩,Z2017,(R u115 Z2677 115)⟩,⟨⟨Z463,Z3832,Z463,Z463⟩,(R u28 Z1410 28),(R (R Z2193 u44 44) u59 59),Z2859⟩,⟨⟨(R Z668 u69 69),Z3941,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2362,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z901,Z4038,Z901,Z901⟩,Z1861,(R (R Z2461 u44 44) u64 64),Z3319⟩⟩,⟨⟨⟨Z185,Z3689,Z185,Z185⟩,⟨Z1191,Z4154,Z1191,Z1191⟩,Z2047,Z2693⟩,⟨⟨Z492,Z3873,Z492,Z492⟩,Z1510,Z2256,Z2899⟩,⟨⟨Z724,Z3961,Z724,Z724⟩,Z1753,Z2380,Z3167⟩,⟨⟨(R Z932 u81 81),(R Z4070 u96 96),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u101 Z1894 101),Z2486,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u115 Z969 115),(R Z4076 u96 96),(R u115 Z969 115),(R u115 Z969 115)⟩,Z1905,Z2541⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z1202,Z4159,Z1202,Z1202⟩,Z2054,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z499,Z3878,Z499,Z499⟩,Z1516,Z2261,Z2906⟩,⟨⟨Z748,Z3968,Z748,Z748⟩,Z1758,Z2387,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u92 92),Z4096,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1939 101),Z2589⟩,⟨⟨Z335,Z3760,Z335,Z335⟩,(R u121 Z1271 121),(R u121 Z2100 121),Z2791⟩,⟨⟨Z566,Z3907,Z566,Z566⟩,Z1557,(R u101 Z2307 101),(R u121 Z2934 121)⟩,⟨⟨Z785,Z3995,Z785,Z785⟩,Z1800,Z2412,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1103 85),Z4114,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1987 101),Z2647⟩,⟨⟨Z405,Z3816,Z405,Z405⟩,(R Z1338 u92 92),Z2158,(R u115 Z2837 115)⟩,⟨⟨Z619,Z3929,Z619,Z619⟩,(R u28 Z1612 28),Z2345,(R u121 Z2981 121)⟩,⟨⟨Z814,(R Z4025 u20 20),Z814,Z814⟩,Z1845,Z2434,Z3301⟩⟩,⟨⟨⟨Z174,Z3656,Z174,Z174⟩,⟨(R u85 Z1156 85),Z4136,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2028,(R u115 Z2682 115)⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,(R u85 Z1481 85),(R Z2217 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z694,Z3948,Z694,Z694⟩,Z1723,Z2369,(R u57 Z3117 57)⟩,⟨⟨Z921,Z4044,Z921,Z921⟩,Z1867,Z2472,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3447,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u115 (R u91 Z980 91) 115),Z4080,(R u115 (R u91 Z980 91) 115),(R u115 (R u91 Z980 91) 115)⟩,(R u37 Z1910 37),Z2560⟩,⟨⟨Z288,Z3719,Z288,Z288⟩,⟨Z1218,Z4163,Z1218,Z1218⟩,Z2058,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,Z1532,Z2265,Z2910⟩,⟨⟨Z760,Z3972,Z760,Z760⟩,Z1762,Z2391,Z3200⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1060 85),Z4100,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1959 37),Z2593⟩,⟨⟨(R Z350 u69 69),Z3764,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1288,Z2112,Z2796⟩,⟨⟨(R Z587 u44 44),Z3915,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1569,(R u101 Z2317 101),(R u121 Z2942 121)⟩,⟨⟨Z791,Z4005,Z791,Z791⟩,(R u115 Z1810 115),Z2416,Z3257⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1107 85),Z4120,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1997 101),Z2664⟩,⟨⟨(R u1 Z420 1),Z3823,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2166,Z2841⟩,⟨⟨Z645,Z3934,Z645,Z645⟩,(R u28 Z1623 28),Z2351,Z3089⟩,⟨⟨(R Z824 u96 96),(R Z4030 u20 20),(R Z824 u96 96),(R Z824 u96 96)⟩,Z1849,Z2444,(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z178,Z3663,Z178,Z178⟩,⟨(R u85 Z1167 85),Z4140,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2034,Z2686⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,(R u85 Z1488 85),(R (R Z2222 u75 75) u123 123),(R Z2885 u64 64)⟩,⟨⟨Z713,Z3952,Z713,Z713⟩,Z1728,Z2373,(R u121 Z3137 121)⟩,⟨⟨Z925,Z4048,Z925,Z925⟩,(R u37 Z1873 37),Z2477,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,Z4084,Z1021,Z1021⟩,Z1931,(R Z2566 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1227,Z4167,Z1227,Z1227⟩,Z2064,Z2766⟩,⟨⟨Z510,Z3895,Z510,Z510⟩,Z1544,Z2269,(R u57 Z2925 57)⟩,⟨⟨(R Z773 u75 75),Z3979,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1774,Z2399,Z3208⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z4104,Z1076,Z1076⟩,(R u37 Z1969 37),(R u115 Z2632 115)⟩,⟨⟨Z386,Z3776,Z386,Z386⟩,(R u28 Z1300 28),(R (R Z2138 u44 44) u58 58),Z2802⟩,⟨⟨Z609,Z3919,Z609,Z609⟩,Z1595,Z2330,(R u121 Z2973 121)⟩,⟨⟨Z796,Z4015,Z796,Z796⟩,Z1819,Z2421,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1111 85),Z4125,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z2009,(R u115 Z2674 115)⟩,⟨⟨(R u65 Z450 65),Z3828,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2170,(R u115 Z2851 115)⟩,⟨⟨Z654,Z3938,Z654,Z654⟩,(R u37 (R u1 Z1672 1) 37),Z2358,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4035 u96 96),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1858,(R (R Z2458 u44 44) u64 64),(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z182,Z3670,Z182,Z182⟩,⟨(R u85 Z1171 85),Z4145,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2044,Z2690⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,Z1503,Z2253,Z2893⟩,⟨⟨Z721,Z3958,Z721,Z721⟩,Z1749,Z2377,(R u121 Z3150 121)⟩,⟨⟨Z929,(R Z4067 u96 96),Z929,Z929⟩,(R u101 Z1890 101),Z2483,Z3349⟩⟩⟩,⟨⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨(R Z1036 u92 92),Z4088,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1935 101),Z2580⟩,⟨⟨Z318,Z3752,Z318,Z318⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z2771⟩,⟨⟨Z530,Z3901,Z530,Z530⟩,(R Z1548 u96 96),Z2275,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z780,(R Z3987 u96 96),Z780,Z780⟩,Z1796,Z2406,Z3225⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1081 21),Z4110,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1974 37),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z401,Z3793,Z401,Z401⟩,Z1319,(R (R Z2143 u44 44) u58 58),Z2814⟩,⟨⟨(R (R Z615 u75 75) u92 92),(R Z3925 u96 96),(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1599,Z2340,(R u121 Z2977 121)⟩,⟨⟨Z807,(R Z4021 u20 20),Z807,Z807⟩,(R Z1840 u44 44),Z2429,Z3293⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,⟨(R u21 Z1132 21),Z4130,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z2019,(R u115 Z2678 115)⟩,⟨⟨Z465,Z3833,Z465,Z465⟩,(R u28 Z1413 28),(R (R Z2194 u44 44) u59 59),Z2862⟩,⟨⟨(R Z669 u69 69),(R Z3943 u20 20),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2365,Z3105⟩,⟨⟨Z903,Z4039,Z903,Z903⟩,Z1862,Z2462,Z3321⟩⟩,⟨⟨⟨Z186,Z3707,Z186,Z186⟩,⟨Z1192,Z4155,Z1192,Z1192⟩,Z2048,Z2699⟩,⟨⟨Z495,Z3874,Z495,Z495⟩,Z1511,Z2257,Z2900⟩,⟨⟨Z730,(R Z3963 u20 20),Z730,Z730⟩,Z1754,Z2381,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z934 u81 81),(R Z4071 u96 96),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u101 Z1895 101),Z2487,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R Z4077 u96 96),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1906 37),Z2547⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨(R Z1205 u20 20),Z4160,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2055,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,Z1518,Z2262,Z2907⟩,⟨⟨Z749,Z3969,Z749,Z749⟩,Z1759,Z2388,Z3186⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u92 92),Z4097,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1940 101),Z2590⟩,⟨⟨Z343,Z3761,Z343,Z343⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2102 121),Z2792⟩,⟨⟨(R u28 Z568 28),Z3908,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1561,(R u101 Z2310 101),(R u121 Z2939 121)⟩,⟨⟨Z786,Z3997,Z786,Z786⟩,(R u115 Z1801 115),Z2413,Z3241⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1104 85),Z4115,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1988 101),Z2658⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,Z1339,Z2161,(R u115 Z2838 115)⟩,⟨⟨Z621,Z3930,Z621,Z621⟩,(R u28 Z1617 28),Z2346,(R u121 Z2982 121)⟩,⟨⟨Z816,(R Z4026 u20 20),Z816,Z816⟩,Z1846,Z2435,Z3302⟩⟩,⟨⟨⟨Z175,Z3658,Z175,Z175⟩,⟨(R u85 Z1157 85),Z4137,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2029,(R u115 Z2683 115)⟩,⟨⟨Z475,Z3858,Z475,Z475⟩,(R u85 Z1482 85),(R (R Z2219 u75 75) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z697,Z3949,Z697,Z697⟩,Z1724,Z2370,(R u57 Z3118 57)⟩,⟨⟨Z922,Z4045,Z922,Z922⟩,Z1868,Z2473,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u115 (R u91 Z982 91) 115),Z4081,(R u115 (R u91 Z982 91) 115),(R u115 (R u91 Z982 91) 115)⟩,(R u37 Z1911 37),(R Z2562 u58 58)⟩,⟨⟨Z290,Z3721,Z290,Z290⟩,⟨Z1220,Z4164,Z1220,Z1220⟩,Z2059,Z2753⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,Z1533,Z2266,Z2911⟩,⟨⟨Z770,Z3973,Z770,Z770⟩,Z1763,Z2392,Z3205⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1062 85),Z4101,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1960 37),(R u115 Z2626 115)⟩,⟨⟨(R Z352 u69 69),Z3773,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1290 28),Z2117,Z2797⟩,⟨⟨Z602,Z3916,Z602,Z602⟩,Z1573,(R u101 Z2320 101),(R u121 Z2943 121)⟩,⟨⟨Z792,Z4009,Z792,Z792⟩,(R u115 Z1811 115),Z2417,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1108 85),Z4121,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1998 101),(R (R Z2669 u20 20) u51 51)⟩,⟨⟨(R u65 Z437 65),Z3825,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2167,Z2842⟩,⟨⟨Z647,Z3935,Z647,Z647⟩,(R Z1630 u64 64),Z2353,Z3090⟩,⟨⟨(R Z826 u96 96),(R Z4031 u20 20),(R Z826 u96 96),(R Z826 u96 96)⟩,Z1852,Z2450,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z179,Z3665,Z179,Z179⟩,⟨(R u85 Z1168 85),Z4142,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2035,Z2687⟩,⟨⟨Z479,Z3862,Z479,Z479⟩,Z1496,Z2250,Z2886⟩,⟨⟨Z718,Z3953,Z718,Z718⟩,Z1729,Z2374,(R u121 Z3138 121)⟩,⟨⟨Z926,Z4049,Z926,Z926⟩,(R u37 Z1879 37),Z2480,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4085,Z1022,Z1022⟩,(R u101 Z1932 101),(R Z2567 u58 58)⟩,⟨⟨Z305,Z3742,Z305,Z305⟩,(R Z1229 u96 96),(R u57 Z2067 57),Z2767⟩,⟨⟨Z511,Z3896,Z511,Z511⟩,Z1545,Z2270,(R u57 Z2926 57)⟩,⟨⟨(R Z775 u75 75),Z3980,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1783,Z2400,Z3209⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1078 21),Z4105,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1970 37),(R u115 Z2636 115)⟩,⟨⟨Z388,Z3778,Z388,Z388⟩,(R u28 Z1302 28),(R (R Z2140 u44 44) u58 58),Z2803⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z3920,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u91 Z1596 91),Z2332,(R u121 Z2974 121)⟩,⟨⟨Z797,(R Z4017 u20 20),Z797,Z797⟩,Z1824,Z2425,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3642,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1112 85),Z4127,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z2011,(R u115 Z2675 115)⟩,⟨⟨(R Z455 u75 75),Z3829,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u28 Z1406 28),Z2188,Z2852⟩,⟨⟨Z656,Z3939,Z656,Z656⟩,(R u37 (R u1 Z1677 1) 37),Z2359,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4036,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1859,(R Z2459 u64 64),Z3317⟩⟩,⟨⟨⟨Z183,Z3672,Z183,Z183⟩,⟨Z1182,Z4146,Z1182,Z1182⟩,Z2045,Z2691⟩,⟨⟨Z489,Z3868,Z489,Z489⟩,Z1504,Z2254,Z2894⟩,⟨⟨Z722,Z3959,Z722,Z722⟩,Z1750,Z2378,Z3155⟩,⟨⟨(R Z930 u81 81),(R Z4068 u96 96),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u101 Z1891 101),Z2484,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u92 92),Z4092,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1936 101),Z2583⟩,⟨⟨(R Z323 u5 5),Z3756,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1256 u27 27),(R u57 Z2080 57),Z2777⟩,⟨⟨(R Z533 u27 27),(R Z3903 u96 96),(R Z533 u27 27),(R Z533 u27 27)⟩,(R Z1550 u96 96),(R u37 Z2278 37),(R u121 Z2931 121)⟩,⟨⟨Z781,Z3989,Z781,Z781⟩,(R u115 Z1797 115),Z2408,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z87,Z3598,Z87,Z87⟩,⟨(R u21 Z1083 21),Z4111,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1983,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z402,Z3794,Z402,Z402⟩,(R Z1335 u92 92),Z2152,Z2815⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z3926,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R Z1603 u96 96),Z2341,(R u121 Z2978 121)⟩,⟨⟨Z808,(R Z4022 u20 20),Z808,Z808⟩,(R Z1842 u44 44),Z2430,Z3295⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3652,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u21 Z1133 21),Z4131,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z2022,(R u115 Z2679 115)⟩,⟨⟨Z466,Z3835,Z466,Z466⟩,(R u21 Z1449 21),(R (R Z2195 u44 44) u59 59),Z2866⟩,⟨⟨(R Z670 u69 69),Z3944,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2366,(R u57 Z3106 57)⟩,⟨⟨(R Z904 u20 20),Z4040,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1863,Z2465,Z3322⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,Z2049,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,Z1512,Z2258,Z2901⟩,⟨⟨Z731,Z3964,Z731,Z731⟩,Z1755,Z2382,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z936,(R Z4073 u96 96),Z936,Z936⟩,(R u101 Z1896 101),Z2488,Z3424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
