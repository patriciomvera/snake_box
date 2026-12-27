import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2722122 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528777241) (lf 55531042054213) (lf 13134568226422339960868)) (node (node (lf 92919001391241) (lf 10201382936) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957384) (lf 1925339) (lf 13503516619794991923246)) (node (node (lf 46732801155093) (lf 15302197348) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 132506252353737) (lf 17248936127)) (node (node (lf 87971199090824) (lf 117661971955796) (lf 87971199090824) (lf 87971199090824)) (lf 139100906021021) (lf 123709890928845) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 7822338331541218279556) (lf 66528037642341)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 15906480325) (lf 132507191877809)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 1387139475112755220) (lf 186923151433796) (lf 17248952513)) (node (node (lf 88521223397525) (lf 138552827412566) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244511) (lf 1826911) (lf 3522869))) (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1351717) (lf 963883583311200390) (lf 1080992018976014504)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 16040730831) (lf 137454121795762)) (node (node (lf 10268893331) (lf 138551351017536) (lf 10268893331) (lf 10268893331)) (lf 35737953542169) (lf 118211594469526) (lf 3227907)) (node (node (lf 34636696870935) (lf 16643981414) (lf 34636696870935) (lf 34636696870935)) (lf 1564847) (lf 14967070935) (lf 3408201))) (node (node (node (lf 40133852209157) (lf 131951059927056) (lf 40133852209157) (lf 40133852209157)) (lf 810742502202318980) (lf 936859236700815496) (lf 110016824868412175078228012)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 53331750363153) (lf 2072701)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 68725718605909) (lf 3244301)) (node (lf 8191210140627843104910) (lf 141300197728417) (lf 141302345474257) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 97926090784102505085681668) (lf 1062977070778040516)) (node (node (lf 6198790635083801870468) (lf 136349643374616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 7315529805) (lf 1080995317913600174)) (node (node (lf 99516071190675) (lf 16107503728) (lf 99516071190675) (lf 99516071190675)) (lf 1482931) (lf 8855446076609906966728) (lf 140754267521214)) (node (node (lf 50029859676187) (lf 14227955796) (lf 50029859676187) (lf 50029859676187)) (lf 106115557073053) (lf 123709890863261) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 1630279) (lf 136905372803301)) (node (node (lf 918820095555379332) (lf 15771861020) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906250925) (lf 15906480269) (lf 9445818464107210014928)) (node (node (lf 7822122132367603810436) (lf 12885450816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241173668) (lf 1531274456545656852) (lf 141304224751809)) (node (node (lf 103914654638229) (lf 15772418144) (lf 103914654638229) (lf 103914654638229)) (lf 106115691405471) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 10773132750418740527108) (lf 12101532530700077023300) (lf 1958123)) (node (node (lf 82209907429036952849072140) (lf 10604077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040468655) (lf 13893165199) (lf 2039929)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 1405189058262892568) (lf 6376104027) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 16643981419) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222010417) (lf 122609976598687) (lf 3539273))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 11745435815) (lf 1044949476249731208) (lf 139104396091597)) (node (node (lf 12013723795) (lf 1925155) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 123709085573321) (lf 208915598639164)) (node (node (lf 10330428900450345598996) (lf 16912449603) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738221977645) (lf 68725987057741) (lf 3277079)) (node (lf 18144022470681) (lf 9445602264933595480224) (lf 1153045214564941984) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 88521357631641) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 24740957921293) (lf 11275567132) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 5167947789) (lf 13577312605488510992464)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 1466515) (lf 14430150867) (lf 17249050873)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 139103053717661) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 47833655336967) (lf 136904835899561)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 7449747535) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 12819259543) (lf 990909030104334484) (lf 141303956250849)) (node (node (lf 6936696433977169445004) (lf 15301656676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1581247) (lf 15101321435) (lf 3506497))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (lf 125905692598437) (lf 12101532530700077006856) (lf 68727060930661)) (node (node (lf 7674566190327676371080) (lf 138549069316126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 8781650092566125265038) (lf 2097401)) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (lf 12685107379) (lf 14832853203) (lf 3514795)) (node (node (lf 105014166282395) (lf 136355548954736) (lf 105014166282395) (lf 105014166282395)) (lf 11806208975238511067168) (lf 1843297) (lf 3260747))) (node (node (node (lf 110511187370119) (lf 105563317338136) (lf 110511187370119) (lf 110511187370119)) (lf 92919941079177) (lf 1695949) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 12080971828) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 123709085573265) (lf 141304224522429)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311901) (lf 68725718556701) (lf 3473689)) (node (lf 18144022437905) (lf 565315) (lf 128658163130562) (lf 3293535)))) (node (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (lf 88521357598865) (lf 125907571875973) (lf 57731273498697)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 14832771277) (lf 13577312604388730732592)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (lf 31339638464533) (lf 14430134419) (lf 17249018097)) (node (node (lf 981886983952621714) (lf 14362173526) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401697964) (lf 9298167940976811344028) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 8264866511433774596240) (lf 118210990497927) (lf 132506789159081)) (node (node (lf 113811198713999) (lf 10603749406) (lf 113811198713999) (lf 113811198713999)) (lf 1433647) (lf 7449862223) (lf 2056371)) (node (node (lf 47830836387863) (lf 12885778496) (lf 47830836387863) (lf 47830836387863)) (lf 12752142486) (lf 118211661586583) (lf 9482761497348356702400)) (node (node (lf 8117414155484147122316) (lf 138553766936676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325087) (lf 123710025162911) (lf 3227973))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 114912455614601) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 548899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 62128917192783) (lf 16980599003)) (node (node (lf 118208171532423) (lf 1597542) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 9224371956933029675162) (lf 3178761)) (node (lf 122606218043535) (lf 106115691323553) (lf 1585320401457250336) (lf 3375445))) (node (node (node (lf 110510650499205) (lf 116558433779736) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 13423149128) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 114912724066449) (lf 1153060609606779068)) (node (node (lf 720660063086346376) (lf 15772221512) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187741) (lf 123709890977949) (lf 3440925)) (node (lf 53328528793617) (lf 1728707) (lf 59930162274341) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (lf 35736342732817) (lf 46734143692805) (lf 125909316706469)) (node (node (lf 110511187435657) (lf 10201423896) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 16175194319)) (node (node (lf 46732801187861) (lf 1376358) (lf 46732801187861) (lf 46732801187861)) (lf 132503030800529) (lf 123709085524113) (lf 17248805055)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 139103322218709) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 8412634141899923931268) (lf 62129454227529)) (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (lf 11879686309) (lf 13758931085) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 186923151433748) (lf 17248821441)) (node (node (lf 88521223397517) (lf 125359358771296) (lf 88521223397517) (lf 88521223397517)) (lf 35738356146207) (lf 53332690034775) (lf 3309881))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 29140078338053) (lf 1646665) (lf 893035)) (node (node (lf 44531361882121) (lf 123155906297886) (lf 44531361882121) (lf 44531361882121)) (lf 11879702695) (lf 14027448463) (lf 991335)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 122060220711062) (lf 3252619)) (node (node (lf 52228882915351) (lf 16912449638) (lf 52228882915351) (lf 52228882915351)) (lf 1564831) (lf 122610245099679) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (lf 1026915284316102788) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 11215908654132681342992) (lf 62127843385361) (lf 68726792364093)) (node (node (lf 18143619768341) (lf 16107724912) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026805) (lf 53332555767885) (lf 3326221)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 141302345474209) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 53328528744465) (lf 97926681079912863791333380) (lf 1062977070778040484)) (node (node (lf 7379382255801213173892) (lf 138548666662936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532077) (lf 5436448781) (lf 1974385)) (node (node (lf 117108257235091) (lf 16644374648) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 8265082710607389065360) (lf 140754267390142)) (node (node (lf 87421711769747) (lf 15772319828) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472877) (lf 139103322218653) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 47834058006599) (lf 132506789388489)) (node (node (lf 918828892453707908) (lf 131951865233436) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 7822230220957885309074) (lf 13087801408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103366241173652) (lf 120960574963908) (lf 141304224686305)) (node (node (lf 121506840682645) (lf 131956428636256) (lf 121506840682645) (lf 121506840682645)) (lf 12953575611) (lf 53332689936415) (lf 3408193))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 10773348923200854310916) (lf 12101424440460528091144) (lf 1925347)) (node (node (lf 114910844559497) (lf 15771877406) (lf 114910844559497) (lf 114910844559497)) (lf 12819226791) (lf 16040845519) (lf 206716307046456)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 1531963) (lf 6241869851) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 16644923512) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 11806208975238779568176) (lf 14967038111) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 10200834072) (lf 92918464454791) (lf 92918464454791)) (lf 11342766215) (lf 647245) (lf 139104396091565)) (node (node (lf 14161207443) (lf 16107044899) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 10330428896601853558792) (lf 16913031292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35738221977629) (lf 53332555702301) (lf 3375385)) (node (lf 18144022470673) (lf 1153027620231053472) (lf 9445746397716005126304) (lf 3293533)))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (lf 88521357631633) (lf 112713432342661) (lf 1908841)) (node (node (lf 42333143965709) (lf 98966515908636) (lf 42333143965709) (lf 42333143965709)) (lf 3288703013) (lf 7315628109) (lf 13577312605488510992432)) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 14698586323) (lf 17249050865)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 139103053652125) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 98531217821735768159698950) (lf 128108474212521)) (node (node (lf 113809185431687) (lf 11275583518) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 5436465167) (lf 9445818463007429755056)) (node (node (lf 17044108140563) (lf 123158187999296) (lf 17044108140563) (lf 17044108140563)) (lf 12013854871) (lf 120960574849172) (lf 141303956250817)) (node (node (lf 8117288054694580748428) (lf 15772450916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691307167) (lf 123710025195679) (lf 3522881))) (node (node (node (lf 13355901063) (lf 109960827043856) (lf 13355901063) (lf 13355901063)) (lf 99517145063557) (lf 128106595147973) (lf 62129722662989)) (node (node (lf 7674638247921714299016) (lf 1376291) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 1712209) (lf 2040040)) (node (node (lf 118208171532435) (lf 15301640259) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 16846135515) (lf 3547567)) (node (node (lf 122606352326807) (lf 138554572243056) (lf 122606352326807) (lf 122606352326807)) (lf 11806208974138999439392) (lf 1585320401457348688) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 1679555) (lf 139104127393965)) (node (node (lf 29138736029715) (lf 12886278208) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 132505178595473) (lf 139104127525053)) (node (node (lf 84122774184073) (lf 125357748158536) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 35736342749209) (lf 581699) (lf 1876069) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (lf 106113677910169) (lf 125908377247941) (lf 66528037642343)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 4094009381) (lf 15906513101) (lf 132507192107217)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 33538661720085) (lf 14698569875) (lf 17249018081)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 9298167940976811278492) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 8265006124671624773784) (lf 118211393151111) (lf 136904835670185)) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 6375989263) (lf 1859795)) (node (node (lf 47830433718279) (lf 15772155968) (lf 47830433718279) (lf 47830433718279)) (lf 11946737814) (lf 122609976533143) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 876646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564859) (lf 15101321423) (lf 3293509))) (node (node (node (lf 13745036271623) (lf 125353990062096) (lf 13745036271623) (lf 13745036271623)) (lf 125906229502117) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 1204243) (lf 1597475) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 53331750395977) (lf 16980598971)) (node (node (lf 14429708439) (lf 876611) (lf 14429708439) (lf 14429708439)) (lf 12550824091) (lf 1810525) (lf 3211529)) (node (lf 7010483411371519295630) (lf 141300197744801) (lf 1585320401323032608) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 792726454291169416) (lf 1794255) (lf 1957999)) (node (node (lf 46731190542357) (lf 14228455508) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 132506252353741) (lf 1139548160517701820)) (node (node (lf 87971199107220) (lf 131954818023496) (lf 87971199107220) (lf 87971199107220)) (lf 139101174472891) (lf 139103053766869) (lf 3490077)) (node (lf 53330676293663) (lf 1859779) (lf 1603340847951945796) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 110512261177481) (lf 15771828248) (lf 110512261177481) (lf 110512261177481)) (lf 876591) (lf 1679437) (lf 16175194287)) (node (node (lf 46732801122309) (lf 1376363) (lf 46732801122309) (lf 46732801122309)) (lf 8855301943827497320616) (lf 132505178546321) (lf 16846151871)) (node (node (lf 17044376608787) (lf 125358553464916) (lf 17044376608787) (lf 17044376608787)) (lf 106115557138589) (lf 123709890928797) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 8412670170696942895236) (lf 66527500738633)) (node (node (lf 112710479093893) (lf 10469818396) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 15906611405) (lf 141303419347153)) (node (node (lf 117110136283269) (lf 136351522422836) (lf 117110136283269) (lf 117110136283269)) (lf 11363464596172608667668) (lf 186922681532436) (lf 141304224751857)) (node (node (lf 103914654638235) (lf 15033221216) (lf 103914654638235) (lf 103914654638235)) (lf 1432179320012783646) (lf 53332690034719) (lf 3326265))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 57729796874309) (lf 909419)) (node (node (lf 44533509398541) (lf 125354929586206) (lf 44533509398541) (lf 44533509398541)) (lf 12819243183) (lf 14966972615) (lf 991319)) (node (node (lf 87421443301511) (lf 13423370312) (lf 87421443301511) (lf 87421443301511)) (lf 66524279119897) (lf 999917328870719638) (lf 3260675)) (node (node (lf 52231030431771) (lf 16107044971) (lf 52231030431771) (lf 52231030431771)) (lf 12819226783) (lf 14967070879) (lf 3457353))) (node (node (node (lf 9739988966106397196292) (lf 138548129792016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1026919682631049348) (lf 1044945627757707400) (lf 132507057823949)) (node (node (lf 14161191059) (lf 15301640227) (lf 14161191059) (lf 14161191059)) (lf 11216124826914795126800) (lf 62128917192721) (lf 208915598770268)) (node (node (lf 84626873552489231146975240) (lf 16643981379) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 68723839311931) (lf 68725987057749) (lf 3293455)) (node (lf 8191210140077751713934) (lf 1153027620231151792) (lf 1153045214564942032) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 53330676293657) (lf 97926681115943859833552900) (lf 1044961022799544484)) (node (node (lf 1155085) (lf 86871887822876) (lf 1155085) (lf 1155085)) (lf 1532079) (lf 6241755205) (lf 62129722695729)) (node (node (lf 99516339626131) (lf 16912810108) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 8855378520966094717072) (lf 140753462083774)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 139103053717709) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 56630151028807) (lf 132506789388457)) (node (node (lf 43433863667727) (lf 136349911810076) (lf 43433863667727) (lf 43433863667727)) (lf 11611185293) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 109964048269376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 99517749035156) (lf 120960574963860) (lf 141304224686273)) (node (node (lf 121508719763613) (lf 136354475212896) (lf 121508719763613) (lf 121508719763613)) (lf 12953575599) (lf 12913148743045081579550) (lf 3440961))) (node (node (node (lf 11208351879) (lf 11275468816) (lf 11208351879) (lf 11208351879)) (lf 99517413531813) (lf 12101532526851584983048) (lf 2056427)) (node (node (lf 114910844690577) (lf 131951999451166) (lf 114910844690577) (lf 114910844690577)) (lf 11745419407) (lf 14966972559) (lf 17181909224)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 4228341787) (lf 6376087579) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 16912449643) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 11806208975238779568160) (lf 14966972575) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 11275534360) (lf 110510650499207) (lf 110510650499207)) (lf 11745419399) (lf 745551) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 16643981347) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 114912858284177) (lf 1711436585126035516)) (node (node (lf 10330428900450345598984) (lf 116561655005256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723839311925) (lf 68725987057693) (lf 3408153)) (node (lf 35736342749213) (lf 1153027620096835744) (lf 1153045214564843680) (lf 3342685)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 106113677910173) (lf 125908377215173) (lf 62129454243941)) (node (node (lf 42333143932933) (lf 105563585773596) (lf 42333143932933) (lf 42333143932933)) (lf 4094042157) (lf 7315496973) (lf 13577312605488510795824)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 14295916691) (lf 17249050849)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 9298167940976811344076) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 118211393167559) (lf 136905372803273)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 6375989319) (lf 2056419)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 12819161239) (lf 1761367) (lf 141303956119745)) (node (node (lf 8117414157133615939732) (lf 131956697071716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575599) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 110514274869385) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 12080021539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 53331750412361) (lf 17181909224)) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 14832853147) (lf 3358983)) (node (node (lf 122608365609119) (lf 138555109113976) (lf 122608365609119) (lf 122608365609119)) (lf 106115691421873) (lf 1585320401457348640) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 46730922074131) (lf 1376323) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 123709085556937) (lf 1153060609606910172)) (node (node (lf 88520954912905) (lf 13422608456) (lf 88520954912905) (lf 88520954912905)) (lf 68723570810909) (lf 123709890978005) (lf 3522841)) (node (lf 53328528793625) (lf 1614019) (lf 59930430971973) (lf 3375457)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 123705863954585) (lf 117111747289221) (lf 62129454243913)) (node (node (lf 112709673787525) (lf 116558702215196) (lf 112709673787525) (lf 112709673787525)) (lf 3020201997) (lf 14027432077) (lf 132507192107185)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476644) (lf 1744981) (lf 17249018049)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298010295745849426076) (lf 9298154428528259072156) (lf 3473717))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (lf 8265006124671624773776) (lf 927851487757353094) (lf 1117024664621449416)) (node (node (lf 927837190414786694) (lf 109961766567966) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719375) (lf 14027448519) (lf 1859763)) (node (node (lf 10256777031044682629126) (lf 131954281152576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12752044182) (lf 122060220809414) (lf 3187075)) (node (node (lf 1302559) (lf 1925222) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 123710025097375) (lf 3342661))) (node (node (node (lf 40133852209159) (lf 9664512016) (lf 40133852209159) (lf 40133852209159)) (lf 125905692565637) (lf 128106595131529) (lf 110016382146554406048989228)) (node (node (lf 1812127763) (lf 13422362659) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 62128917192781) (lf 2056411)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 53332555817045) (lf 3293449)) (node (lf 8191075032088930599054) (lf 106115557105825) (lf 141302345490653) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915957412) (lf 1925327) (lf 62129856897103)) (node (node (lf 29138736029701) (lf 14362673238) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 123709085556881) (lf 1153060608667254972)) (node (node (lf 84122707067016) (lf 136352864600136) (lf 84122707067016) (lf 84122707067016)) (lf 103916399665309) (lf 121510733455517) (lf 3522845)) (node (lf 18143888220177) (lf 1613893) (lf 1603340847951945764) (lf 3490145))))) (node (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (lf 53330676293661) (lf 55531042021381) (lf 130307497435301)) (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 6241787981) (lf 16040714415)) (node (node (lf 86321931657363) (lf 1925288) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 132506252353681) (lf 140754267521246)) (node (node (lf 32437673631771) (lf 14227914836) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 139103322218701) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 8412670172895966150788) (lf 66528037642313)) (node (node (lf 112711552966797) (lf 10469859356) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 14832738445) (lf 141303419117745)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 1531274456545656852) (lf 141304224751841)) (node (node (lf 121506840682651) (lf 15033262176) (lf 121506840682651) (lf 121506840682651)) (lf 12953575611) (lf 53332690001999) (lf 3277119))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 55528894275589) (lf 57729796874249) (lf 1941739)) (node (node (lf 82209907356971112272592904) (lf 10604036126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702671) (lf 16040714439) (lf 843863)) (node (node (lf 10671562903) (lf 14227767363) (lf 10671562903) (lf 10671562903)) (lf 66524816023577) (lf 1794139) (lf 3293443)) (node (node (lf 52231030431767) (lf 16108052592) (lf 52231030431767) (lf 52231030431767)) (lf 1581121) (lf 14967038159) (lf 3490121))) (node (node (node (lf 9740205138888510980100) (lf 85772107743256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1368103) (lf 1044949476249747592) (lf 132507057823917)) (node (node (lf 10403111059) (lf 835619) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 101553901283135817486237712) (lf 208915598770236)) (node (node (lf 10330320810210796666888) (lf 16644595832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 53332555767837) (lf 3457297)) (node (lf 1318945) (lf 1153027620231151776) (lf 1013431976714698912) (lf 3178845)))) (node (node (node (node (lf 106662426886276) (lf 3244397) (lf 106662426886276) (lf 106662426886276)) (lf 53330676293649) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (lf 128655344124076) (lf 7315497029) (lf 62129722499121)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 1532083) (lf 8855446076609906966672) (lf 137454927200446)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 121510330736797) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 56630687899719) (lf 136904835899593)) (node (node (lf 9961593105863934074886) (lf 138548935098396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 6376005711) (lf 9445818464107209818288)) (node (node (lf 7822230220957885309060) (lf 116561118134336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103366241058964) (lf 117112082825364) (lf 141304224555201)) (node (node (lf 121506572181645) (lf 138553498501216) (lf 121506572181645) (lf 121506572181645)) (lf 12953575583) (lf 123710025195735) (lf 3473729))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 95119098552453) (lf 12101532530700077023240) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 136350046027806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 16040714383) (lf 17181909224)) (node (node (lf 14429659287) (lf 15033172035) (lf 14429659287) (lf 14429659287)) (lf 12819341499) (lf 14967087323) (lf 3449251)) (node (node (lf 88521357615255) (lf 16913358972) (lf 88521357615255) (lf 88521357615255)) (lf 11806208975238779502624) (lf 8265145767599913156766) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 98966247473176) (lf 92919001325703) (lf 92919001325703)) (lf 95668787273862) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 1220629) (lf 16912449571) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 132506252353743) (lf 141304224653533)) (node (node (lf 10330428900450345582600) (lf 117661166649416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723839311917) (lf 68725718556749) (lf 3424537)) (node (lf 53328528793629) (lf 1597507) (lf 1153045214430625952) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 123705863954589) (lf 117111478853765) (lf 66527500755045)) (node (node (lf 9887797121270329483268) (lf 10469531676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288702989) (lf 14027432133) (lf 13577312605488242360368)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286613) (lf 14698602707) (lf 17249050817)) (node (node (lf 981871590655615122) (lf 14362132566) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 3326257))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 113812943986823) (lf 136905372803241)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 7449731143) (lf 2056403)) (node (node (lf 17044108140551) (lf 12885737536) (lf 17044108140551) (lf 17044108140551)) (lf 12752142502) (lf 1540282755446259734) (lf 141303419248833)) (node (node (lf 8117414157133615939724) (lf 136354743648356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953575583) (lf 15101321431) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 128107132035271) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 12885426211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 62127843434569) (lf 2072827)) (node (node (lf 10671546503) (lf 835651) (lf 10671546503) (lf 10671546503)) (lf 12819325083) (lf 16846151899) (lf 3383707)) (node (lf 122606218076311) (lf 106115691421857) (lf 12986944728738600452128) (lf 3178833))) (node (node (node (lf 92918464454789) (lf 109961363914776) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402121) (lf 1925325) (lf 9298240007368015970476)) (node (node (lf 46732801122323) (lf 1597608) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 132505178579145) (lf 1153060609606910140)) (node (node (lf 720660063086346376) (lf 13422649416) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187765) (lf 139103322218715) (lf 3391773)) (node (lf 35736342749201) (lf 1630403) (lf 57731139018789) (lf 3408225)))) (node (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 106113677910161) (lf 125908377182341) (lf 66527500755017)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 14832738501) (lf 132507192074449)) (node (node (lf 99516339626117) (lf 12080431156) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674337476628) (lf 51132995510293) (lf 17248952545)) (node (node (lf 85837127663781805736230924) (lf 136353804124246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 9298167940976408625308) (lf 3506485))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 303139) (lf 963880284776317062) (lf 1117024664621449384)) (node (node (lf 927837191354310790) (lf 116558836432926) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 14966989007) (lf 1728691)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 104465551376534) (lf 122060220809366) (lf 3195139)) (node (node (lf 52231030448159) (lf 16107044966) (lf 52231030448159) (lf 52231030448159)) (lf 12819226783) (lf 15101321375) (lf 3211591))) (node (node (node (lf 13745036271621) (lf 15771762704) (lf 13745036271621) (lf 13745036271621)) (lf 125906229436549) (lf 1044949476249747652) (lf 110016824881924623630434348)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 62125695672337) (lf 62128917192777) (lf 2056379)) (node (node (lf 7895918115861830975622) (lf 1925315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150620029082) (lf 68725987057755) (lf 3178765)) (node (lf 8191210140627843104918) (lf 141300197728433) (lf 123710025212065) (lf 3473749))) (node (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 1044928033423917192) (lf 1794243) (lf 62129856897071)) (node (node (lf 46730922074117) (lf 15033761888) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 132505178579089) (lf 17249034463)) (node (node (lf 87971199107208) (lf 138551887888456) (lf 87971199107208) (lf 87971199107208)) (lf 139100906021045) (lf 139103053766813) (lf 3359007)) (node (lf 35736342732825) (lf 55530505183301) (lf 1603338648727093284) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdac37d85911159 0x20ac3fc49d786c2 0xe3c19749d98ede 0xce212cc11f04b2) (w 0x94c19749db8612 0x20ec37249dd823e 0x278640289df8e9e 0x194420086230c02)) (q (w 0xeac1da828e93c7 0x279e41c880293cb 0x1f9429b49e99032 0x1d5e0b6876b0eae) (w 0xcaa4f5c101063d 0x171c29e49ed870a 0x27c642187e493df 0x1fdc4f9c839106d))) (q (q (w 0x17544fbc6e513eb 0x27ee35b870693f3 0x6cc0dd83530331 0x27fe36b86f493fb) (w 0x3a500c1490a7d 0x150a501c13f028a 0x14ba502c5b5086a 0x2062503c125082e)) (q (w 0x282634886e513e6 0xdac505c0f9063d 0x283e38889fe941b 0xea61d483b3051d) (w 0x1dda1d9c21b02fd 0x1c5c37c47779072 0x4742964a118dae 0x233c110893e9427)))) (q (q (q (w 0x20ac3bc4a15935a 0x20e43d54a178f36 0x1c7438889409433 0x287641a87cc9437) (w 0x284250fc6d70df1 0x210c3fa4a21870e 0x289639185e89447 0x1e6a513c7110d99)) (q (w 0x172c29f479b9056 0x22d448b8a298a22 0x186c34b4a2b9232 0x1d443fe85d8945b) (w 0x10e402b4a2f8f62 0x275438b893e9463 0xf0c19e4a1b9436 0x28d638c86d09467))) (q (q (w 0xce251bc63b0da9 0x20e43ed4a398786 0x182251ec7f71477 0x288c3f24a3f8c66) (w 0x288e3fb85da8fcb 0x1ff2520c7db0e9a 0x290e3d887fd8ffe 0x1e62522ca2f079d)) (q (w 0x1ff42eb4a479432 0x292e41587dc9493 0x14aa526c8390fed 0x1b5c37b4a4f881e) (w 0x294e21c854294a3 0x16dc5294a558b96 0x296630b89a294af 0xa3a52dc6350da9))))) (q (q (q (q (w 0x47444e4a5d849a 0xbcc1474a5f9126 0x298e207853294c3 0x1bea532c21103b9) (w 0x23c2533c55b0c9e 0x1b4a534c8fb023a 0x198c37e4a6b8c76 0x1d463a8877a94db)) (q (w 0x11bc3c787f30fa5 0x1a14147477b850e 0x9ac19d4a6f8c92 0x29ce186832a94e3) (w 0xc041f24a758222 0x29e621c800e94ef 0xfaa53dc24d065d 0x29fe10d8a7d876e))) (q (q (w 0x1e46143874b0f21 0xce2540c5110a59 0x9ac19e4a838762 0x2a1e1888338950b) (w 0x2802544c6db051d 0x45c48b4a018b96 0x14b252fca5f022a 0x8444594a8b8b22)) (q (w 0x2a3e184832a951b 0x2a46232849708cd 0x1e62549c2a3051d 0x259c0074a959072) (w 0x2a5e33486fc92cf 0x1ffc3cf4a998b26 0x1f7a54ec7e11537 0x150254fc807103e)))) (q (q (q (w 0x43c2994aa18872 0xcaa551c40f0b1e 0x9a419e4aa58726 0x2aa61dd828e954f) (w 0x2aae3a687db0a49 0x1f82556ca410a51 0xfdc53c47e18ffe 0x2abe415882894f3)) (q (w 0x16bc5294ab18f5a 0x2ad635f833a9567 0x179255bc6d90ab1 0x1e3c1434ab98b0e) (w 0x146c0c885588f1f 0x89408a81808323 0x22ee45d800e8a37 0x2aee0a4814d0286))) (q (q (w 0x2aec4a68a031181 0x2aee2b6819e9407 0x20ea552c3091549 0x2afe18f8abd8f36) (w 0x15b41ba8ac18dd2 0x20ac41d4ac381f2 0x2af655e86e8958b 0x163c5314ac7864a)) (q (w 0x2b2604c80ce94c7 0x14ba565c08302fd 0x1c744974acd883e 0x286650c8836959f) (w 0x3bc0be4ad1879a 0x2b56089818095a7 0x21a256bc4150c19 0x7ec4344ad983ca)))))) (q (q (q (q (q (w 0x2b762ad852a95b7 0x1fe456fc82b0f85 0x1764571c44f15c3 0x2b9e36b870695cb) (w 0x182430682af0ced 0xaa4157828295d3 0xe441474aeb8cee 0x27dc2e9437f86fe)) (q (w 0x2bbe35c870e95db 0x2bc63a688370dd1 0x176c579c9f50dd1 0x297652e832c95eb) (w 0x20de3a688370dcd 0x200e3a688030bf5 0xcb257bc4490f82 0x28f42904af98612))) (q (q (w 0x156257ec5db15f7 0x182257fc18f0afe 0xe541474b018cde 0x1d2c3a443818702) (w 0x1d7c41987ca8e93 0x1f6c290474b88de 0x4345394b038e9a 0x2c16187828e94e7)) (q (w 0x148a583c6d90d81 0x1e62584c5670206 0x27d42ed4a4d949a 0x1d3c3ee85209617) (w 0x2c3e374883b161b 0x1752588c3a707cd 0x293418f4b13947a 0x2b4656886e8949b)))) (q (q (q (w 0xc7c523ca470799 0x2c5e0808522962b 0x175258cc4df0bb5 0x2c6e1b68af395e6) (w 0x19e435882a90d51 0x1b7c1474b1d8d52 0xf4c50c86e6963f 0x1ffc3e34b2186da)) (q (w 0x1dd63a987748f8f 0xfb41f583890751 0x13942ec4b23842a 0x2c9e2008520964b) (w 0x20ea594c0fb1125 0x20ec3744b2b9496 0x2af44f5474f8e9e 0x1f842914b2d86da))) (q (q (w 0x2cc63748b2f907e 0x2cce080856506da 0x1d063a187410001 0x1d0e16582c307c9) (w 0x1ba259ac18d03bd 0x19444bd4b3786c2 0xdb45604b3992e6 0x2cf624786e49677)) (q (w 0xca259fc2d507a1 0xd0459d4b418612 0x2d164788b438202 0x1e820dbc18d036d) (w 0x96c5a047a18ea6 0x2d165a288f2968f 0x1f6e3a687db0a45 0x2d2e2ed8b498fee))))) (q (q (q (q (w 0xa1a5a6c4df0891 0x137c5a5478b8f16 0x2d3e10685651697 0x1f725a8c39f0e1d) (w 0x2cbc37249df93be 0x19445a9c565165f 0x1f3e3e7846e96ab 0xa3a5abc377051d)) (q (w 0x22541bec38f06fa 0x28643764b599276 0x1ae41aa8a5c9433 0x207c40e4a5d8c9a) (w 0x1a645adc7fb103b 0x90457c4b5d8bb6 0x2d86570844896bf 0x1c644e94b638bb6))) (q (q (w 0x63c2ac4b658e22 0x5ba5b3c6dd0b8a 0x10042924b6980b2 0x2db626f8aac96d7) (w 0x20e63cc88390ed9 0x1ecc34c87531045 0x2dbe017832a8ea7 0xc825b8c2ab0655)) (q (w 0x1c943674b738202 0x1f1640f87c496eb 0x4045944b778ee2 0x2de604f82b69653) (w 0x2dee26f84e510a5 0x176a5bec0631099 0x182a5bfc16f13b2 0x80444a4b818ce2)))) (q (q (q (w 0x28ec3b64b83841a 0x25c3c525170b 0x1b0239dc73d0e76 0x159c2ea473d81d6) (w 0x2e2e10085d49713 0x5a258fc64d163d 0x148a5c6c523170a 0x2cdc1954b8f970a)) (q (w 0x2e4e11f8b729723 0x1dba3a7c74f0fb9 0x1f763d6876f9056 0x2e5e1e88b9582d2) (w 0x1c225ccc0ef02d1 0xe7c5234b9b8dae 0x2c4c5844b9d93d6 0x144429f4b9f8ace))) (q (q (w 0x1d343cc831e9743 0x1e6652685d88e9b 0x2bd2526c41f0c19 0xf0c3874ba389be) (w 0x2e9e07e816e974b 0x6d25d4c36d0dcd 0x27c06a41b58316 0x1dcc54d831e9757)) (q (w 0x1f942ec4a9b82d2 0x3cc0b447e58a6e 0x2ebe5618890975b 0x1b025d8c41f0a65) (w 0x3b25d9c5150622 0x1bb25dac10f0316 0xc7a5dbc65106e2 0x1d40684bb98f3e))))))) (q (q (q (q (q (q (w 0x33c24e85089777 0x29045844bbd81ae 0x2b025e0c567177f 0x7725e1c3750206) (w 0x7ec5794bc581c2 0x148a5e4c36d178f 0x14fc47e4bcb81de 0x291e523831c979b)) (q (w 0x2bca5e7cabd0645 0x1b925e8c37503de 0xd6c3604bd38ca2 0xdcc373435b86ba) (w 0x16a45e4435d8cae 0x11bc50e87ee9793 0x2645dd47ef8b5a 0xe661a98398943b))) (q (q (w 0x60205ec2cd0179 0xb841e74bbb810e 0x2f5e0a3817e97ab 0xe6a5abc38316ad) (w 0x2afc3734bd98556 0x1944080836d17b7 0x2f7e2dc85e697bb 0x14ba5f0cb9507a5)) (q (w 0x7fc1e94be38a22 0x15c45e14be586e2 0x277e4ef85209787 0x1b9a5f3c6510802) (w 0x20142fd4be98ca2 0x2eea5f5c83b1056 0x51c19c4bbb8422 0x2fbe2b88b3097db)))) (q (q (q (w 0x2fa5f8c3750206 0x15c42914bf3859a 0x27925fbc0fb17eb 0x2fe61f383ed05f2) (w 0x1bdc35c82a30651 0x138c2274bfb8552 0x61c0c4877a97fb 0x30065c2816697ff)) (q (w 0x57a601c7350da1 0xc1a602c0050006 0xfac1f382c9054a 0x2b165628804980f) (w 0xc245b7cb6f1681 0x302e28c85409813 0x5544b34c0d82aa 0xec42db870a981f))) (q (q (w 0xde41c4828e9823 0x30562df870a9827 0x2fba60bc62f0da5 0x98c1944c1981f6) (w 0xcea60dc28b0616 0x259a60ec05300aa 0xcac5a080df005e 0x20ac40d4c1f8612)) (q (w 0x3086165826e9037 0x308e35f8ab50672 0xcec19c8c1d1841 0xcb2610c14f0a82) (w 0x309608c8181004a 0xfac1f683ad1825 0xa3c6098b10984f 0x2c4661382fb05de))))) (q (q (q (q (w 0x30a62c384f50bdd 0x2012375cb2b0dd5 0x2b142fe48059056 0x2cae54f85fa9057) (w 0x17b2615c1890339 0x17a2616c4ef0b6a 0x9ba617c5af0af2 0xce41618c318296)) (q (w 0x1f456a4c33866e 0x201e40f8806986b 0x30de0bf802302f5 0xcb4195834f17b1) (w 0x1f0e40d87c297b3 0xa3a61cc2c307d5 0xfb41d383ad05f6 0x6341af4c3b87ce))) (q (q (w 0x30fe1d88336987b 0x31060118025065d 0x1bda608c7231821 0xb145494c438cc6) (w 0xcac197830b1527 0x4742974c4587da 0x312635e8328988f 0x311a625c4e308a1)) (q (w 0x14043584c4d8a22 0x1d240004c4f8c56 0x67c0488bfe8e93 0x2d5a628c1eb033a) (w 0x30e419b4c5385de 0xeb45ab4c39875a 0x78a62ac3ed07d6 0x2c406b4c57816a)))) (q (q (q (w 0xcdc342826e98b3 0xf045544c5b8e12 0x3176146839a9553 0xcda62fc25f0659) (w 0xf043848c61859e 0xb2c19d4c638dae 0xa3c632c30913b6 0x2dc41964c678db6)) (q (w 0x206e40d882896e3 0x1c3a414c5b70a7d 0x1ed43d94c698cf6 0x31ae161833c8f67) (w 0x276a636c4e30d31 0xec44ed4c6f9552 0xc24631837e98e3 0x3006600852898c7))) (q (q (w 0xcda639c0e50d81 0x160c2964c7580a2 0xe2c1bd828e98ef 0x31ee0818bf498f3) (w 0xe76144828d0739 0x31f663c82c91735 0xfaa63fc6b90e11 0x672635c3ad18d6)) (q (w 0x28641e74c818382 0x1ed43c04c838ca2 0x32160a3817a8f03 0x1c343858685163d) (w 0x270c1b888a4990f 0x25fc1b8889a9913 0xc240a38a389917 0x31546298c3a991b)))))) (q (q (q (q (q (w 0xa3c1de870a9877 0x191c37b4c53963e 0xf9c1958c450d72 0x10044dc4c45870e) (w 0x1345f94c5592fe 0x11061fb8440809b 0x10f2344c6490d11 0xfec2f8443d87ee)) (q (w 0x109e1fa84268be3 0x108a210c3f50841 0xfd4212442387ea 0x10fe1fb843e884b) (w 0x19da33ac6470ce9 0x191c33c46778c8e 0x2fce3988a5a8cf3 0x19824f6c11513d9))) (q (q (w 0x190c32f46618c86 0x1976321865c8cbf 0x102a206c3f10819 0xfcc219440b87e2) (w 0x92611f82488867 0x1a02204c3f10811 0x8fc12546818c8a 0x29560ac8a548497)) (q (w 0x2fea50ec2231439 0x191c5754bfb8722 0x2bae2b68bd08c8f 0x21efc3df18f9) (w 0x1cfc00047478e8e 0x63a280008e7f 0xa1a020c7550081 0x1e3414347458f12)))) (q (q (q (w 0x1d563e5846e850f 0x11ba3c4c7cd08dd 0x1f4c237478d8fa2 0x11be3ea846e8f97) (w 0x1023bfc8430efd 0x207c3b340419086 0x1dce3ff87728ecf 0x1d123bec7b50ef9)) (q (w 0x20cc3aa47459066 0x1cfe41a873e8eab 0x1e123c4c8350f11 0x20943dc4785904a) (w 0x640a80008f6b 0x1e32143c815050d 0x1fcc3ae478d902a 0x1d963f987648ebb))) (q (q (w 0x1faa3dcc7f30f75 0x1fcc3f847bb8fe6 0x1d1e3f987468f9b 0x1d8a3e5c7f30f95) (w 0x1ea43cb47638f52 0x1e963d487a48f2f 0x3a3d4c95f001d 0xfe4007447988f2)) (q (w 0xfd61fa800e87f3 0x3a3e8c8db001d 0xfdc00743ef87de 0xfee1fd800e87ef) (w 0x3a239c473001d 0x23dc007447f88fe 0x1f564aa800e8fa7 0x3a3f5c945001d))))) (q (q (q (q (w 0x24ac00747f19292 0x1ffe4b5800e8fe7 0x3a40ac963001d 0x2564007481f929a) (w 0x20ce43a800e904b 0x3a41ac951001d 0x214400748439226 0x3e44c800e90a3)) (q (w 0x120a006c00d0905 0x2c2414007800e 0xf561ea83de8017 0xf7e0a581410fe5) (w 0x120e1b5836d115d 0x1404315841508d1 0x2dc4012826290eb 0x344b34899865a))) (q (q (w 0x236e4e580070016 0x23de33a82b30df1 0x1b7c5b8839b0655 0x2aa419c49138d72) (w 0x251655883cc9257 0x2526085811b0fa5 0x2536170865118d9 0x190c14c848f0ef5)) (q (w 0xcb2247c5fd0bfe 0x2556184895184a6 0x2566310862712e5 0x257e30b8621137d) (w 0x258e55a826b07f1 0x179247bc8f70de9 0x2f462dd896b89de 0x31b629584a111ed)))) (q (q (q (w 0x206463ec9f317d1 0x5043e94c8f929a 0xed41f54c918296 0xf5663c83d51927) (w 0x2fe463c82ed1925 0xf561ea83e6992b 0xca264bc20d1631 0x306e60d830b005e)) (q (w 0xf9c5fd82c5051e 0x10225fdcc4507da 0x279c2fe4c458f6e 0x326e07d85289933) (w 0x14a264ec4df08a1 0xaa45444c9f970a 0x1c2a544c6fd0df2 0xe1c5fd4ca18dae))) (q (q (w 0xbc157826297f7 0x1be435c83290656 0x306c1954ca38dfa 0xbb41474c1b8616) (w 0x13742374ca585f2 0x299c34c4ca789b2 0x16942ea4a678bb6 0x32ae1858c3c9953)) (q (w 0x1b642e1851715fd 0x4f4000876895ff 0x1f2c40886608003 0x56c1d78338827b) (w 0x20462ae85208ed3 0x5a2656c55d1951 0x19d2657c0f50266 0x2d242ea4cb1894a)))))))) (q (q (q (q (q (q (q (w 0x32d62e088da9967 0x32de5cd8ca10996 0x1c5c2e583b71941 0x32ee21b84609973) (w 0x1be265ec1230a59 0x10d44f74cbf894a 0x293e2c68a4e9983 0x1c005800d0fe5)) (q (w 0x26403c80d89987 0x331e38b8ca0998b 0x176a62cc06d18b1 0x19143484cc989ba) (w 0x17f44724ccb8c86 0x8544244ccd847e 0x5645294ccf8452 0x25a432885fa94a7))) (q (q (w 0x176a668c3f112a6 0xec41f14cd38aca 0x335e2e4854299ab 0x31666628c5912cd) (w 0x33660a9815912cd 0x1482607c15d181d 0x1c5c5284cdb87e2 0x337e077816e99bb)) (q (w 0x1c4c670c3c31941 0x1d54406865e99c7 0x1d143c9465f8c86 0x139c3aa87d699cb) (w 0x1f5e3898ae689cf 0x321a673c7131941 0x1c841d883e50706 0x5740aa87fe99d3)))) (q (q (q (w 0x1e5e3cb846e99d7 0x1bb2676c6430dc9 0xd943744cef852a 0x33ce32c86e499e3) (w 0x2a3a67ac5cb116d 0x1dd44184cf7870e 0xf0c2e5870a99f3 0x172c4684cfb8dae)) (q (w 0x33fe1c38b4099fb 0x1fa407a80f10ae5 0x3c63e7878d0e82 0xaf615d82bd0399) (w 0x2342680ccf90d95 0x14442984d038786 0x341e1b083cc9a0b 0xa5632d82950dcd))) (q (q (w 0x32f2684c03307e9 0xe841e64d0b8a22 0x1384228436586ca 0x343e07a85229a1b) (w 0x1c006800b0fa9 0x33be14c8cee9a23 0x20ba689c1250ffd 0x8540cc4d158f8e)) (q (w 0x144409185309a2f 0xf4c55886ca9a33 0x330e49d8cc29563 0x166a68dc3a307a1) (w 0x2b9a68ec52f093e 0x19ac5284d1f8d06 0x13cc06a4d218722 0x1c4c50f4d23816e))))) (q (q (q (q (w 0x349e00683f69a4b 0x34a638783350a89 0x321a695c7131a41 0x1c841d88ce905f6) (w 0x1c005881e99d3 0x1142696c99b001a 0x3162570c5d915c2 0x1e9c1d24c598426)) (q (w 0x1e9e35a870e874b 0x1502697cc0f0a7d 0x1182698c43902ba 0x11446d84f7081e) (w 0x330429e85410b82 0x1c2a699c4390a22 0x1b5c3898d211552 0x34de28885449a6b))) (q (q (w 0x3412571cae30bb5 0x20041fe877519be 0xf3266fc5d915c2 0x5ba69cc76f0f5a) (w 0x15fc46d47dd8fba 0x27946434d3b8b26 0x1f142284d3d8e42 0x5b42708d3f8ee2)) (q (w 0x350e1db870c9a83 0x35161c28123151d 0x236a6a3c9fb0a79 0x108a6a4c4eb09ee) (w 0x352e296852f093e 0x1b9236dc6db0ded 0x28ec4f985210bea 0x2d0460482628beb)))) (q (q (q (w 0x127c00384229a9b 0x321a6a7c52d0a5e 0xdc45684d51878a 0x3ec6594ad18ada) (w 0x16b62a485ac9aa7 0x22f26aac5cb117d 0x290c2ea4d578b96 0x22e62e588b89ab3)) (q (w 0x29426adc15b1471 0x194434c4d5d8e22 0x35862ad85d49abf 0x17526b1c4bd0a11) (w 0x15b42ea4d658aca 0xbec177828e9acf 0x348669089e49ad3 0xf926b5c6b90659))) (q (q (w 0x10a42a24d6d9ad2 0x17626b8c1311adf 0x2c0a6b9c16f13b2 0x4940074d758aca) (w 0x10e46934d778246 0x4441fb4d27886a 0x35ee2888a069af3 0xf4a6bec41308d1)) (q (w 0xdbc32b8a199432 0x15b41b88a189aff 0x172429e4a198ca2 0x109c2324d81886a) (w 0x20042ed4d839522 0x35de0888d769b0b 0x117a2f8c64b0be1 0x117a325c467004e)))))) (q (q (q (q (q (w 0x1bfc3604427884e 0x361e606853d07f6 0x308a6c4c1110a5d 0xb443444d8b8a72) (w 0x363e6508ae71b1b 0x150a6c8c04508c1 0x365621c8d9382ba 0x356a6cbc51907f1)) (q (w 0x1a0c58e4d998612 0x19a42c689fe963b 0x1a141e287089b37 0x35366318d4c9b3b) (w 0x367e091837d0655 0x2d026d0c0b1019d 0x318c6a686f7055e 0x1b326a6c7110dae))) (q (q (w 0x306c6b64da38e32 0x1e5e3cb82e49837 0x346a686c0631a19 0x19642fd4d1b85ae) (w 0x27cc6794d6d87fe 0x339667282e499e7 0xfcc1f884491285 0x35c01080d49b4b)) (q (w 0x369e16d83d28043 0x17624efc65913bd 0x9a419b4da98b56 0x36b62e0853c9b57) (w 0x1b2a14fc29f0491 0x1fdc3fc8aaf0bea 0x36c6263843c9b5f 0x16626d9c0e70331)))) (q (q (q (w 0x22ca2ccc59f08ea 0x1ff4417459f8b52 0x82c27085d89b6b 0x2e261038b889b6f) (w 0x17b26dcc1150655 0x1a243844dbb89d2 0x36fe39386d09b7b 0x2fa6e0c71b0da1)) (q (w 0x2aa025c4cd0096 0xa9c01484a7035e 0x11020d7c0d101ae 0x1c43e94dc3898a) (w 0x5ec0bf81091b8b 0xc246128c911b8f 0x372e1a18dc991e2 0x5ec0bf81071b89))) (q (q (w 0x23ca61acc351922 0x6026e2c3430762 0x371e6e3807d0232 0x37044858dc51b91) (w 0x373636288fc9b8b 0xa3c1a8c3511865 0xf9c1f5839d054a 0x1c8c61a86e1120e)) (q (w 0x3724189834311e6 0x30d66e28dc11216 0x31ac6e4c14f1b99 0x23cc39783e718f2) (w 0x371461a890d1b96 0x30d66e0890b120e 0xcf40ef84cd0179 0x38447983af03b6))))) (q (q (q (q (w 0x20c47887d30686 0x5ec0bf8dc700e2 0x242a05ec147186e 0x23f40edcdc10d8a) (w 0x295c6e64c6b829e 0x2dc408481190fa6 0x31ac18489071256 0xd0c6e0890b11e2)) (q (w 0x8cc4798dc11216 0xabc5284c35986a 0x2d0418487151256 0x241c195817118d7) (w 0x1c546314dc58612 0x1f4a6e2c9071b8a 0x318c6354dc7808e 0x3242635c9070e2a))) (q (q (w 0xc246e28c6b184a 0x37162c1853298d7 0xf526e5c6630de9 0x1244a443d58762) (w 0x14440bd817f0a82 0x1cbc1ea4dcf829e 0x242c1a188f30466 0x241c63588f11b7e)) (q (w 0x2c3e2008b0e98d7 0x2dc462f8c911255 0x24043a78bf501de 0xc242b88907161e) (w 0x317c64889da8e9f 0x23c2587c30917b2 0x370448583430e9e 0x23cc1b88c3511f2)))) (q (q (q (w 0x243411388910466 0x30c419b4dd198d6 0xcac1cd828d13b6 0x29a41848b7117b2) (w 0x8cc479834311e2 0x30c66e88c6b044e 0x30c46e8c6d11215 0x374e3a78a689863)) (q (w 0xcc1314dd591e2 0x14cc5b8832d1baf 0x3754587874f11f6 0x242c1a188f10612) (w 0xdc461885e30e36 0x89c119889111e6 0x31ac4868c3511f2 0x29a444c81809863))) (q (q (w 0x37240bd4dd591e2 0x23e43a78891022a 0x6046208c908e9f 0xdc4448811502f6) (w 0xc246ea874f06c2 0x31941be474f91e2 0x45462f832b1922 0x37564788309120e)) (q (w 0x22441b88dd3161d 0xd0c478874f1baa 0x31ac4868c3511f2 0x2fba3a7c3c71862) (w 0x183c4804c6b86e2 0x240a6e9c64f0ca2 0x37044854dd58d8e 0x149a3a7c74f1bb3))))))) (q (q (q (q (q (q (w 0x149e2fd88090fc2 0x23ca404cc031215 0x5fa601c74f1806 0x300c4858c311b92) (w 0xeac1a883e69807 0x23cc39b8c311ad2 0x23f21a8c9070e9e 0x373448543ab8d8e)) (q (w 0x3776024843c9bb7 0xcf46efc3111b8d 0x53c6f0cc370672 0x379633286b29bc7) (w 0x351a6f3c3b107d5 0x14346a3c4bd0982 0x12646f383510196 0x23f42db85ed0bd2))) (q (q (w 0x30c461a872303b6 0x32e601874f11e6 0x1b420edc7a10645 0x1d3e48583518e3a) (w 0x10bc5724c0391e6 0x291417089089863 0x16a448586d10e32 0x23cc459834306d6)) (q (w 0x81427083b11466 0x23e419e884d073e 0x5fc038804700d2 0x23fc6e78c9111fa) (w 0x22444a4811b0196 0x10bc4814a45822e 0x16a427081f90fca 0x1d445988f9109a)))) (q (q (q (w 0x32440a388fd00fa 0x5ec09881811b9e 0x32c47f8a45186b 0x373e30986d2948b) (w 0x4c40be8059089a 0x27c456f842f0a6e 0x17543fa87f91206 0x14b42ad83fd03ce)) (q (w 0x1174369444d8a5e 0x32440be445d8a5e 0x23fc22688f908ba 0x5f2226ca450196) (w 0x1176648833b008e 0x113435f85150fa6 0x5f46ef8a32889b 0x16a44598c911472))) (q (q (w 0x3229bc0cb11fe 0x1241fb84c50a9e 0x32440be85410a7e 0x2a04288852f093e) (w 0x1136483844d11fa 0x14fc0a681430fa5 0x168429b88fd0a22 0x53c29f444d889a)) (q (w 0x24223fac5110a6f 0x2fac37649f18e32 0x37a61b6865117d7 0x14bc013814f02f9) (w 0x11346ea88fd0a22 0x37ae381833c889b 0x37b62a0853f00aa 0x37b46f7cdd511f9))))) (q (q (q (q (w 0x11344a48a4502e2 0x11342888dee889b 0x1c44368444d8da2 0x23f26f8c90d148b) (w 0x37ce2d085a90a6e 0x37d62b6837515e5 0x24226fbcdb50bb1 0x3372310c9010c42)) (q (w 0x1a1463c83e50d3a 0x1b0c481469d9736 0x11346fdc90b1bf3 0x89463d8890889b) (w 0x1fdc51d8c7a9bfb 0x5fa6ffc5650baa 0x37346f1c14f1bc6 0x1fdc51d8dfd1c03))) (q (q (w 0x3212701c5650baa 0x16a429188b301de 0x15946fe8de311fa 0x36546c58542990b) (w 0x16a447e8df3029e 0x86e2d0821b1166 0x2f42cfc59f11f9 0x138447c821b1bc6)) (q (w 0x321451d87f70bb6 0x32c47f85651c06 0xf5205ec44d11f6 0x1684663421b8e2e) (w 0x378e38b8b9a990b 0x37f63fb8a3b1611 0x32141128b9f1121 0x2f44868e0111fe)))) (q (q (q (w 0x2f622688fb0196 0x377a5cfc22f1c01 0x28e4519817f186e 0x32162d488b3028e) (w 0x2f605e8b9f1099 0x1ba25cfcc8511f9 0x1d40c04c8586ea 0x7e4448884d0226)) (q (w 0x32440a388b303de 0x37840bf4ddf83ce 0x23fc05e81e71bbe 0x2f61d8874f0196) (w 0x1b426efc6290da5 0x15945794de18e4a 0x1d8e3b18ca69c03 0x113447d836d1c01))) (q (q (w 0x23cc06588ff03f6 0x2ad42a04e01817a 0x38046f84e03829e 0x2f447983431216) (w 0x150c60e8c229c03 0x37cc47e86bf029e 0x23fc70085a10b52 0x308c5004e018196)) (q (w 0x5fa702c14700aa 0x2fb40ea8c371b8e 0x150c60685410d7e 0x1f4a5f6c1471c0a) (w 0x75461b817f0092 0xcec19e853f0622 0x51c5f68e03156a 0x2fb60a38a3283ab)))))) (q (q (q (q (q (w 0x22442b382071965 0x11c07787d3020e 0x2e7c61b817f02f6 0x18d46d14b9f828e) (w 0x139447c89091b8f 0x22444268bc109c2 0x2e7c0f382110432 0x380445981d517da)) (q (w 0x2f447983431216 0x113447d80cb11fe 0x7562728698817b 0xfe2226c74b012d) (w 0xc344f64b9f80e2 0x5ec0228c410fa6 0x454112851b070a 0x16842d48bcc8a37))) (q (q (w 0x5f4184889893db 0x2f3605e88f1022a 0x194417084e516b9 0x10042708afc97db) (w 0x2fb4484863511f2 0x1f4a57ec6130aca 0x11444c8075061a 0x2fb608a82230302)) (q (w 0x23cc1078afd0da5 0x23c447d8df10a36 0x37c46e4890a9be3 0x24045e68bed109a) (w 0x2f447880cb11fe 0xc2462f8c90979b 0x2f4478811517db 0x2dc46374bcd979a)))) (q (q (q (w 0x4544838bcd0612 0x23f25e6c0bd11e2 0x32462d489ed0a32 0x14fc6f8c4c50879) (w 0x381628c85411c03 0x1a403a87d30756 0x240c5f6817d0106 0x51403a87d297db)) (q (w 0x8640bd8181027e 0x8640a2817e9c0f 0x2d2c484414580d2 0x1b4c317862911f2) (w 0x23ec2b38bed01de 0x137c4f84bed840e 0x23e42008afb0bb6 0x2edc48649f191f6))) (q (q (w 0x2bee3fb89f30e22 0x32b465387a50691 0x58448288f50bb6 0x32c47f82070ace) (w 0x1e143b047a58d92 0x242457d87a4976f 0x1b4436989f10c6a 0x2fb448082070ace)) (q (w 0x23c45e68891109a 0x23ec06588ff017a 0x46408487d28c6b 0x18d445981451c0e) (w 0x18d605e88f1109a 0x37844808afd1219 0x2fd23d2c8fb0c52 0xdc437449f19482))))) (q (q (q (q (w 0x27cc388890d1483 0x139410385db0fee 0x1b4c36887a51212 0x81c47d85670c6a) (w 0x2f3444880cb11fe 0xfe460e85428c6b 0x16a44f68c9111fa 0x18d46fd47a58b42)) (q (w 0x18d463888f28c6b 0x27b66e480bd11e2 0x2bee47c861f1205 0x18d631a89ed1805) (w 0x2f4478890718c5 0xabc3038dd693db 0x1ae435f86f7188e 0x4744f6832b065e))) (q (q (w 0x181e05e88f10c6a 0x23c431a811d151d 0x117468449ed817a 0x1afc28a832d0066) (w 0x1bc422eca130a66 0x18d408e860713da 0x98a303c0bd11e2 0x1bb2302c0330c0a)) (q (w 0xc13746f1958a 0x2f641468263066e 0x14cc0d6839b161e 0x23fc3698c350c0a) (w 0xc245b8832d0656 0x372463741ad823a 0xc245b881ad1216 0x18d408e80cb120e)))) (q (q (q (w 0x6b630380bd11e2 0x30940c080450fa5 0x145419583e102f6 0x98a302c11d0d7e) (w 0xcb45b886c10c06 0x5ec022818084c7 0x47418482628c07 0x311c24f859b0aa6)) (q (w 0x284c06586070a36 0x23c431a81ad0c0a 0xf841974263817a 0x98c01380330302) (w 0x4740d68605188e 0x6b605e88f10c6a 0x7bc479851b1121 0xd84579426383f6))) (q (q (w 0x280445982631be6 0x18d4303890d0a22 0x32c47f80bd11e2 0x6b4368890b1b9a) (w 0x4742ad845c8197 0x2f605e88f10c6a 0x2f605e80cb13d9 0x32e39d87b70815)) (q (w 0x1bea0d6cb0b0dd9 0x53c19c42638ce2 0x146e1038bc088bb 0x181608381130fa5) (w 0x1762303c3190bfd 0x17fa31ac1fb0b52 0x1b3a4f6c7df100e 0x1d40bb4a138c52))))))))) (q (q (q (q (q (q (q (q (w 0x33a57ec113158b 0x37ba585c0b50586 0x15b444881231502 0x359447d85d50ab6) (w 0xd04478820d0fee 0x3182587c0bd10da 0xac0d94bc185a2 0x57c3e981d703a6)) (q (w 0x14b435b85150e1e 0x2be41e0833704da 0x156c0918a8118ca 0x15b44488d9f1782) (w 0xd044788309120e 0x2e420ebc0bd10da 0x2e461a088f10612 0x22425e6c0bd10da))) (q (q (w 0x23c45e681231482 0x290605e886d0682 0x29025e6c1550755 0x75e0eb8b0f13e6) (w 0x2e42520c5110a81 0x23ec2b28b0f13e6 0x2f2c05e886d03ae 0x23ec2b28b0f1476)) (q (w 0x4343e941d783ae 0x49408887d2961f 0x2fb6522890a9723 0x21b40eb890d068e) (w 0x31d44ed41d7817a 0x241c6a64c038612 0x23c41a28dd0986b 0xc1a630c0bd10da)))) (q (q (q (w 0xf9416482a9194a 0x1a7263ac9071bc6 0x100464d4c919a42 0xd146a288f09937) (w 0x1d3c6a2c0bd10da 0x15942b688fb1122 0x9ba3a7c1d711e6 0xd444794dc980a2)) (q (w 0x1c743674dd783ae 0x23cc38e8c609be7 0x300c5874c6183ae 0xe141d88c09151e) (w 0x31860eb88f318c2 0x23f40aa8b6f0fa5 0x30fc02883850d8a 0xd144788c710612))) (q (q (w 0x2f44368c611216 0x306a630c1d711e6 0x75c47983b1120e 0x19444fb4c1b8be6) (w 0x306c5e9890893ef 0x8042ea87f713e6 0x2f44368c611122 0x27dc4844bd38e9e)) (q (w 0x2cdc5e94c1b8e42 0x175460d87f713e6 0x21b463088910402 0x75c479874f017a) (w 0x2cdc64288f0966f 0x8042ea87f713e6 0x21b43a78c611122 0x3514448474f817a))))) (q (q (q (q (w 0x2cde2b2856d11f6 0x317c3e98bcd1205 0xd1447883091722 0x2f3602880bd10da) (w 0x2f443682011aa5 0x2cde0eb88f3166e 0xe145478b6f161d 0x2f3447d8b371122)) (q (w 0x31c41848c3f00a2 0x375c485834511e2 0x2f4436874f1202 0x1a4a3a7c1d711e6) (w 0x153c0cb4b0f85aa 0x74c1af80df0356 0x3374650869d18ea 0x31c418483d519ee))) (q (q (w 0x23c41c38a210762 0x1b5c6eb890b068a 0x241c3a7890d0e2e 0x75c47980bd10da) (w 0x75e15483e48357 0x14aa1eac4710b2d 0xb24609474f8a22 0x8541db83e70e1a)) (q (w 0x28d44854a219646 0x2f443688f3068e 0x2d3e0778b4e966f 0x2f3647983471ba1) (w 0x2c7a5e9c0bd10da 0x2aa4386870b1782 0x318613783369837 0xcdc63ac28904dd)))) (q (q (q (w 0x23c41e18c030612 0x2f443688f30682 0x374c3758522990b 0x2e44017803111f6) (w 0xc2463046eb81de 0xd0447883c31806 0x318605e886d11e6 0x194430a882b17d1)) (q (w 0x317c19689010482 0xe6c481882b823e 0xd846428c61051a 0x300c0a887d31812) (w 0x23c418483c31472 0x243459b89090682 0xd1c4858bd30e22 0x318605e886d11e6))) (q (q (w 0x30241b0882b0735 0xa3463281550fa6 0xe6e48683090512 0x1b4c31785f10dd5) (w 0xd842b28b4f11f2 0x1f4c5c88c0911f6 0xcec554815516e2 0x240c1cd826f066e)) (q (w 0xd044788309120e 0x1c444868b371212 0x23cc1a3890b17a6 0x16a447e80bd10da) (w 0xe6e0d58c611166 0xe6c001815d0f49 0x318445985a911fa 0xd0447883090356)))))) (q (q (q (q (q (w 0xe6e05e886d11e6 0xce435c871d0e15 0x55c2cf46eb8b42 0x30fa2cfc6eb02ba) (w 0x1c3435c8bc104de 0xec42cf871d0e16 0x37ec1cd81ab0b42 0xe6e20a852a8357)) (q (w 0x20222cfc0631895 0x1bae0d588ff1bf2 0x1bf23d2c2c304dd 0x140435948098b06) (w 0x2cde11a8c949057 0x2f443686eb1799 0x2f3608f8c5e969f 0x2d3a5e9c15d1481))) (q (q (w 0x23cc1a3890b0e36 0x21b40d588ff0dd6 0x100429440bd817a 0x1bae30a85fc8357) (w 0x195458c89f50dd9 0x33bc1e949f58ad2 0x14042f64b4f86de 0x14ac018852c9897)) (q (w 0x2b5603d8ad498c3 0x10f2642c2010bb5 0x159466d4c958c76 0x337607c816899b7) (w 0x2c92677ca9d063d 0x14042f24d4583f2 0x48420b85329aa7 0xfcc3138b4c9ba3)))) (q (q (q (w 0x141c2f543f387e2 0x28026ebc72b1ba7 0x2944fe4e078a22 0x1a0c2dd870c814b) (w 0x3400383ee9c13 0x3836081831e9c17 0x1b2a707c2af04c1 0x10542974e119a2a)) (q (w 0x385636189569c27 0x385e34185cd0e19 0x109a70cc5910df5 0xe2c37b44278c96) (w 0x387633886d71c37 0x17b26cec6d71b39 0x1e844054e1f89e2 0x14fc26285409c43))) (q (q (w 0xc7c50b819c9c47 0x14b424f852e942f 0x347668e852c9c4b 0x1752713c8410dd1) (w 0x1c6c36a4e2983f6 0x38b62c085329c57 0x14fa717c63111e9 0x150a718c53d00a6)) (q (w 0x14447184e338876 0x38de331860a9c6b 0x1a4271cc0510a81 0x14924f4c5fb13d2) (w 0x108a71dc3f10202 0x5b271ec6630cd2 0x36343854e3f80c6 0x189c7084d8d8e0e))))) (q (q (q (q (w 0x144452743f387e6 0x2c961058b249c23 0x2a2a720c43b0a89 0x11a2721c511022e) (w 0x1adc37c4e4589d6 0x392635b8e309c8f 0x392e08b8375112d 0x1182726c4f50bcd)) (q (w 0x5a2727c4f50822 0x14ca5c3c3f1170e 0x14640764e51882a 0x3b60a18109061a) (w 0x2ace5028ab30015 0x14b2729c5b70bc9 0x2c7054e558a2a 0x1b6e33186da9c17))) (q (q (w 0x1aba4aec95d1c15 0x5347194e0b858a 0x10e47278ab29c67 0x19da559c071029a) (w 0x14547094e4f856a 0x2ade2d78ab69caf 0xfda72cccef0a49 0x1adc37a4e5b9c62)) (q (w 0xb8427186969cbb 0x398608583ee9cbf 0x1eb236ac6370da9 0xdb418e4e6395be) (w 0x399e36389569ccb 0x296a730c11b1cc1 0x45c5404e698e4a 0x13fc05080d89cd7)))) (q (q (q (w 0x1b5c1c98c429cdb 0x368e31b8da29cdf 0x3672738c4eb0d61 0x23646724d9d8e26) (w 0x105422f48d992b6 0x256e21a84eb0c56 0x1182672c2070799 0x5342a18071097e)) (q (w 0x2b3608d8acc9ce7 0x2a0273ac43d0a79 0x10543a74e77823a 0x39ee70a89649cf3) (w 0x145c29f4e7d8da6 0x145c2e0853e9cff 0x3a0e35d86089d03 0xcea742c6d71821))) (q (q (w 0x383c3044e878612 0x3a2635d8e0f8c1a 0x395a745c50108d1 0x1c40bf4e8d8216) (w 0x39f2748c14b1d1f 0x399c4a54e2f9c5e 0x198c38986f49cfb 0x2f8c4a54e938dae)) (q (w 0x2c6c4b44e959cce 0x25741d8858d1252 0x14ac0f3855b0a9e 0x154024833d02fe) (w 0x16842628e951cc2 0x313429f85411222 0x399c4a5814f0a22 0x39861d8833c92bb))))))) (q (q (q (q (q (q (w 0x23d244bc567112d 0x15042628055192a 0xce435f86d30a7e 0x365264ac14f067a) (w 0xb2c535826f0e06 0x225c556426f8da2 0x137c0f380ef0226 0xfbc4b0817f02fa)) (q (w 0x9ac31b82771c0a 0x1b4c137894311ea 0x259464a814f07e2 0x251c733894b1c2a) (w 0xb2e38186d084df 0x32541378ab50a7e 0x252c70a8965029e 0x253a137c95d1cce))) (q (q (w 0x9be73d826f1b82 0xcb244bc5830a55 0xc40be495d823a 0x1247014e95804e) (w 0x114c3694e97808e 0x38bc73d4453981a 0x2a0472589109d33 0x1b942ad8e7d1cee)) (q (w 0x201c41e865117d2 0x2594369861319a2 0x3a644a986e11c2a 0x23d46d18e7a9223) (w 0x2942488c91112c2 0x29144b241d783ae 0x244648889691c2a 0x53c74a8e2f0849)))) (q (q (q (w 0x24441378e671296 0xfbc1658d94884b 0x53c74a8453192a 0x252a137c42504de) (w 0x9be4ab826f0d8e 0x39ea165c08702fd 0x16ec68f426f84de 0xab6156826087df)) (q (w 0xf32212c25515f1 0x1e4230445386da 0x254e36389b09223 0x13bc58e4c95932a) (w 0x32aa58ec71f08e2 0x4643f84cab877a 0x44c3f84cd18212 0xc2c1944d1f820e))) (q (q (w 0xb9c5304e2f84aa 0x131c024844094c3 0x2c4a725c45f08d2 0x2c4e2b38b0903de) (w 0x399e18481230659 0x39de10781fb1091 0x1b2a56dc20d15b5 0x344194e7d8686)) (q (w 0x3a5644280070016 0x2ada5e2c0df1789 0x305255bc5770a2e 0x2a74cc6b70e2a) (w 0x26fa74dc4e909ea 0x2e6a74ec61f0c4e 0xd3c1474e9f9552 0x3a8637c86f50566))))) (q (q (q (q (w 0x9ea66ec1e919b9 0x36b2751c02f0046 0x7e42ec4dad8a2e 0x4645b84ea589c2) (w 0x3aa60a785429d4f 0x3aae16984cf0d11 0x399261cc6b91871 0x1ec4694e65847e)) (q (w 0x234a756c1410fa2 0x3abe170884b0102 0x1bc03d8e050fa1 0x3ace4698eb1810e) (w 0x239475ac63111a5 0x30c44734a199432 0x1394469808711ba 0x88c458884b0b52))) (q (q (w 0x184c50c888f0422 0x79c757805911de 0x286475988e09433 0x235c077817b0da6) (w 0x1c4438c88eb0e3a 0x238a50cc0ef02fa 0x3ab250cca190e36 0x1a3c2eb4c31808a)) (q (w 0x88c447856d0dda 0x23ac2d482e11096 0xf4c38d871911c6 0x1e843fe87ab1082) (w 0x39941b6879f152a 0x53c470871111de 0x22c4618818103ce 0x212e38e88d7028e)))) (q (q (q (w 0x2be43e8825311a5 0x212c46a814b0282 0x1f42425c0ef1432 0xdfc604832b01be) (w 0x276c601833704d2 0x239a50cc30911d2 0x3ab64708c318d8e 0x46462f4eaf82ba)) (q (w 0x2aa41268d4c9d67 0x23a41e0837f0652 0xd646394d4d8612 0x9ac14787d10be2) (w 0xd6618488e9049a 0xca46a6825511a5 0xc2447483c106fe 0x31cc50c88d298e7))) (q (q (w 0x55c08f87d09433 0x7cc0ff88b1111e 0x93446948b181be 0x300c554838f0652) (w 0xc24474811f0fa2 0x34e40b44c7381be 0x2d04152827a9a73 0x34e405e8aa9049a)) (q (w 0x300c0228051073e 0x22c4077813111d2 0x23bc639888f06e2 0xa9475148b19432) (w 0x23ac4f188dc9a9b 0x18c431b863b11ca 0x15c436989e3847e 0x22c43e8812511be)))))) (q (q (q (q (q (w 0x223c50c88ef01be 0xcda458c8d318e6 0x31ce18488e91552 0x1f4452e85f10e79) (w 0x94c639805104d2 0x2dc419588d3084a 0x1cf618488b115f2 0x1f42458c4df15c5)) (q (w 0x302419580df1d5e 0xeb46d54ae38612 0x234c5718b5718e7 0xc24474873d11ae) (w 0x44460c88de8e7b 0x2f64447836111de 0x23a45ab89db06fa 0xc2439e8a1918ca))) (q (q (w 0xa0c2b889e295c7 0x1f44092802311be 0xcec477826b15c6 0xc241be8bd9111e) (w 0xaac1528a1916ae 0x31944ed834f051e 0xaae46988e90e7a 0xca4469825506b1)) (q (w 0xcec1558c090656 0xc2439e89db18ca 0x30744b18d8a8557 0x3a9c2a1853f0212) (w 0x276c637870316e2 0x21ac18488e9029e 0xaae75686d10556 0x239432889e11999)))) (q (q (q (w 0x1cf60a7854086b3 0x29c23e8c12512a1 0x16dc75448e982ba 0x23b436188e692a3) (w 0x10042ff42ab8556 0x23b24f1c23f13c3 0x39c0af48ed8d86 0x7b41e64a1984d6)) (q (w 0x141c11880d695c7 0x3a8e74b817e97b3 0x384a753c6bf0659 0xd8437d4ead8a22) (w 0x1a64558855b0c9e 0xb84272820f0bb6 0x1c3c35b85449d5f 0x3ae635b853e9d6f))) (q (q (w 0x148a1acceb506b1 0x13842ed4eb58aca 0x3af61bb8e2e9d77 0x223a75fc1fd02dd) (w 0x3bc08b832306ea 0x223e15588d5047e 0x2394666865111d5 0x333630986310c6e)) (q (w 0xaac46a83411cc9 0x3b0620a85309ccb 0x234a738c6831ce1 0x93c1414ec3999a) (w 0x3b1e3d0831c9d8b 0xf92764c5631991 0x278c4724ecb86c2 0xb5476548dd91ba))))) (q (q (q (q (w 0xc84425886a93c7 0xaac46a823f1726 0x2e4e35b85309097 0x30f2765c68518f1) (w 0x134c2ec4c3d861e 0xec46f14ecd8b42 0x3b466d188d29d9f 0x14ba769c7330da9)) (q (w 0x38846664ed581de 0x1c7447788d71cca 0x234c36986d10e22 0x156c6f488e4999b) (w 0x14bc296863107fa 0xaac46a888f11a6 0x21ac61888e10a22 0x3b444758613199a))) (q (q (w 0x3b0a447ca4511de 0x23bc447879d100e 0xd4446b488f948a 0x2b02447c6d3111e) (w 0x18ec46e48e58aca 0x223c46f86130c62 0x1e7440388d30da6 0x238c2b283588f3b)) (q (w 0x23ac394873511de 0x223c46f86131da2 0xdb452288ee86b3 0x3ac40be80ef0646) (w 0xd0443588d3029e 0x8fc425835911ae 0x223c46f8c3111c2 0x1b443ce82ab11aa)))) (q (q (q (w 0x16dc2f4423f8da6 0x239c11f88ec8557 0xd6631386ca847f 0x1bf2394c0330841) (w 0x13ec35947358cd6 0x144463b479d8cd2 0x21ae08d8d1c9097 0x21ca447c14f1051)) (q (w 0x764025426f84de 0x7662548e4e8097 0x3872439ce3b04dd 0x47466848d38e2e) (w 0x235e38f8bd091ab 0x39ba46ec5111c45 0x188c4a648df8e26 0x238e36b891291c3))) (q (q (w 0x3812473c56f19e5 0x7dc68d48eb8012 0x1c9e39386cc91db 0x4f2477c47d1639) (w 0x81c568413d8c86 0x25363908c3a9227 0x9ba560c7211a41 0x1cbc59b4ad1970e)) (q (w 0x2cde16e8d7e963b 0x1a725c3c7211921 0x14097469d8e2e 0xc46c1412b8256) (w 0x214431412f88ca 0x1cc4b34bd19216 0x37c6054c319216 0x30344b185409817)))))))) (q (q (q (q (q (q (q (w 0x30ee1268cfe92c7 0x32462ae856308dd 0x32a666c2470641 0x1c5457340cb847e) (w 0x33ce38f8dd299a3 0x1bf268dc5f10d81 0x19440d64d218942 0x1b1c4e04d7f89be)) (q (w 0x26cc6884d838d8a 0x374e36b86c09a23 0x3816037826b04fd 0x194458c8c990fed) (w 0x24001812c9c3b 0x35e60928d78825b 0x1482710c5170a89 0x2cf42904e3b8ac2))) (q (q (w 0x15be4f98a3b0ade 0x1f4259ec2330301 0x1b1c45247d18612 0x1b1c4e14e4f913e) (w 0x25ea737c9a11ccb 0x25664ac89b50c4a 0x1baa758c6c51325 0x81444646f18de2)) (q (w 0x7e44234ec39092 0x25ea423cec303de 0x17aa761c4e509c2 0x4f2768c4fb0b12) (w 0x4f634886970532 0x150a6d3c2091b4d 0x150a76bc05100aa 0x244276cc0450092)))) (q (q (q (w 0x13c40034911882e 0x1c546704edb89fa 0x23dc33886f499c3 0x176424385d49dbb) (w 0x2ffe11f8bfe9dbf 0x123a628c23f18a1 0x8fc39d448f847e 0x1cfe11f873e8e77)) (q (w 0x1d023a4c23f0e91 0x8fc3a34741847e 0x1e3e11f878e8e8f 0x1e2a3c8c23f0f21) (w 0x8fc3a2478b847e 0xa1e11f82868e8b 0x1dea000c23f0001 0x8fc078477b847e))) (q (q (w 0x8fe26a877a81e3 0xa02770c6310da5 0x259a771c06f04d6 0x1fa2772c1070226) (w 0xf40e5478d8f1a 0xb6c3bd403d8392 0x40458a41c989ce 0x1b1c43d42db8682)) (q (w 0xabc15186ac8fd3 0x19c39d87588547 0x88c040817e8eb3 0x3ba626f86969dcf) (w 0x34003800b1069 0x13dc3544eeb9352 0x15fc74a4eed8cd2 0x81c6b34eef8b26))))) (q (q (q (q (w 0x14640aa853e9acf 0x348624f8d209de3 0x11826f1cecb1bc5 0x31840118ecb8932) (w 0x1bd2779c40f1c4a 0x7f44464ef58d72 0x1afc22e4ef783e2 0x3be621e854288bb)) (q (w 0xe5a12ec25d0c21 0x1f3a77dc289051a 0x2c1277ec5a70b46 0x2c1619e833904d2) (w 0x383277fcaa90e1d 0x15947144e0d86d6 0x105c08d85329e03 0x14cc01184609e07))) (q (q (w 0x53c19d4f05882e 0x5fc06f81809e0f 0x15c432885269e13 0x38d42888e748a4f) (w 0x195e32b877a9e17 0x1c22366c62f0d99 0x372419c4f0d8e3a 0x46c59e4dc9866e)) (q (w 0x272e36189ca967b 0xec4324864d1e1a 0x44c0bb4649937a 0x50c085817c8c9b) (w 0x3c3e0a7817e9e1b 0xc601880e107ed 0x5e4089810707ed 0xc244ae4f118446)))) (q (q (q (w 0x3c5628888969e27 0x160c78bc51118c1 0x3c6e55a853e9e33 0x1e4278ec1470679) (w 0x39d278fc36306d2 0xdbc3bd4f219c62 0x3c9610683d09e47 0x1c444d98651139d)) (q (w 0x2b543d44f278c62 0x232c4548f09028a 0x8340fd8207110a 0x1b923d4c93b03ce) (w 0x53c19e48a98ac2 0x15046ee81789197 0x377602a8e3895ab 0x10f240bc791102d))) (q (q (w 0x19fc3bd4e3980aa 0x3cae381853e9e53 0x3cb664b8d750fed 0xd04797c1010e99) (w 0x217c04087a89e63 0x2bb23d4c93b041e 0x17ec1fe852b0ab6 0x16842ec87f713ce)) (q (w 0x184c23e85111e16 0x25e410684df0da6 0x10042b28f2c90bf 0x217e4bc885f1316) (w 0x14ac29781170b35 0x1fdc4f385fb07fa 0x144478585a10bb2 0x184c240847d08ee)))))) (q (q (q (q (q (w 0x288a23bc9a90da6 0x262c20085651aea 0x26a426f89cf08ee 0x217c44287a912f2) (w 0x26a44e786c71336 0x24ec38d8a451e4e 0x18c44d989bd0c92 0x1b4431b89c70c76)) (q (w 0x5ea23bc6d3120e 0x35641e9447d822e 0x19263ee83d28903 0x2daa3d4c04f0879) (w 0xd8418f47dd8202 0x17fc14f85fa90bf 0x26f423b89ca853f 0x17fe2008e3a88ef))) (q (q (w 0x2ed2442c7451019 0x241e28a831102a2 0x18402e873f0f29 0x343c00042e585ca) (w 0x24ee28185e68f2b 0x25e609a813b0e91 0xf2a373c3670dcd 0x83422943cb85ba)) (q (w 0x262e2b68b8a88a7 0x176a4cdc4930d21 0xb643bd49a98ac6 0x26f61cf83cc9367) (w 0x271e25784b50891 0x18424e5c1211761 0x193222ac45b08aa 0x2514365445b80f6)))) (q (q (q (w 0x273e08d817c928b 0x383223ec22508f9 0x4143a04a238f42 0x12e4257869695db) (w 0x2ec62df8ce09717 0x4a25dac7151941 0x338667b8cff005e 0x343e1c3872f1945)) (q (w 0x31ba6acc6911389 0x4545524c6f88ee 0x319e23b8c66954b 0x38ee23b89e50671) (w 0x12b625684b70d21 0x184225bc4771551 0xc72554c6630c56 0xe8c3c54f2786ce))) (q (q (w 0xac1564f2d8742 0xab61d88cc68057 0x1e1a799c3b10e15 0x982205c40b0f72) (w 0x11dc4f247878ce2 0xa3e23b828e8f73 0x2c8a1d4c4770751 0x11dc1c049e588ee)) (q (w 0xdf623b837c8703 0x2d5a574c47715d1 0x11dc6094b2388ee 0x304e23b8c2696af) (w 0x31e2549c4771525 0x11dc1bf4c2788ee 0x314e23b8c5286ff 0x24aa631c47718c5))))) (q (q (q (q (w 0x11dc003492b88ee 0x2fee23b8bfa800f 0x2a225fcc47717f1 0x11dc6524a8988ee) (w 0x2e23b800a98f3 0x34d2006c4770019 0x11dc6a74ca588ee 0x34f623b8d3c9a6b)) (q (w 0x2e1a6a7c4771b3d 0x11dc34e4b8788ee 0x35a623b8d688d3b 0x2b024a6c4771299) (w 0x11dc10d4ac188ee 0x2c4623b8b108437 0x306a693c4771a4d 0x11dc5594c1b88ee))) (q (q (w 0x288623b8a209567 0x3a8258ec4771639 0x11dc74f4d9f88ee 0x298623b8a609d3f) (w 0x3b6a74dc4771d35 0x11dc5824ea188ee 0x3b6e23b8efe960b 0x210a23bc4771bc5)) (q (w 0x32344464de3800e 0x3400588249dff 0x2142304f35800e 0x1c8c39089aa9e6f) (w 0x3cee3dc83e69e73 0x378a627c685189d 0x1ee26f1c00d0016 0x3cf61f383ed05e6)))) (q (q (q (w 0x18b412886670c21 0x28e435c870a9e7f 0x321a7a0c1470786 0xdec5304f43896e) (w 0x2b065608a769e8b 0x3d1e003800d0fa5 0x3d263dc8a6107d5 0xdee79e838b06f6)) (q (w 0x2b061c387171581 0xd7c19b81cf1431 0x2866582828f061e 0x1bb27a5c0990069) (w 0xda43c74f4d86da 0xdc44484f4f86c6 0x21f4080891a9ea3 0x221c08089229ea7))) (q (q (w 0x219c081886e9eab 0x19ec3864b299652 0x3d6631c882a9eaf 0x1802546ca8d1121) (w 0x12dc6d546018ca2 0x2d66184838f16b2 0xf0425b837d14f5 0xde41c48f4894f7)) (q (w 0x36ae39183799e7a 0x5b205ac0b5019d 0xf046cf4f4980b6 0x1c547adc6d70e16) (w 0x2a160a58a849ebb 0x36aa7afc3a30ef5 0x9545a04dab845a 0xefc1dc828e9ec3))))))) (q (q (q (q (q (q (w 0x29f67a28a7c8773 0xf9417382f31431 0x12dc5824a198762 0x3d1633589fe960b) (w 0x1bdc35982c906fd 0x3bb633484f71dda 0x2d027a2c7131e89 0x17346de4f63849a)) (q (w 0xf0c51c8f410d72 0x43408f88329b7b 0xc245384f6590ce 0x140431c86b09ecf) (w 0x3dae33d8e5e9ed3 0x3d1a7b6c04504f5 0x19fc34b4f478016 0x18e47258f689edf))) (q (q (w 0x29f479e4e4b8602 0xa0a110c72f0442 0x95475e863314c2 0x5440ab883494c3) (w 0x3d407f874894fb 0x3af61dc8f1c81eb 0x2c4278ec4ef0bd5 0x2cd41474f3d8e6e)) (q (w 0x1b0c4404f698772 0x121e24384489ee3 0x247a7b9c58b1eb9 0x3ec4444f758d8e) (w 0x1b1c4124f77915a 0x9a41be8a8e9ef3 0x3dee1848a7b066e 0xdf413483c1066d)))) (q (q (q (w 0x18440ec80349efb 0x3e065ad86969eff 0x9ec7c1c2a5096d 0x3ac1fc4f85866e) (w 0x300c075c5f10d82 0x94c4718c6f096e 0x10947bd8af916e2 0x3dd41e380ef0612)) (q (w 0x66c1c28b589f0f 0x3ec1ef887096b3 0x2c8a1efc89518de 0x2d641ef8f8998e6) (w 0x2be41958b7104a6 0x3e1c7ba80ef0612 0xee41be8f6287bf 0x93419443bf877e))) (q (q (w 0xc247be8db896b3 0x3d8e7b6815e9b73 0x9a419b83bf058a 0x434193830906fa) (w 0x1b041348b1e877f 0xee41fd83f9066e 0x12dc6014f6d82ae 0x9347b6815f1efb)) (q (w 0xc2429a83bf1682 0x31ba1dfc11f021a 0xdf47b6cb41049a 0x36e47bd83bf18ca) (w 0x9a452e80ea877f 0xcd46a683b881d7 0x2dc425b833694bb 0xcac21280eb0612))))) (q (q (q (q (w 0x3df457c82530612 0x3e12075c30916e2 0x5ce193830902e6 0x5cc0948a5d02bd) (w 0x93425b415f81be 0xc2419b815f1682 0x1b1c5f788a482bf 0x5ce1bf8e6506c2)) (q (w 0xf7c075815f04d2 0x57e28e8535077e 0x37c0af8c091ef1 0x52c094415f81d6) (w 0x3ac0af80df0006 0x5ca075c3bf0a3a 0xefc0758f6d18ca 0x1b1c49b40eb87be))) (q (q (w 0x57e1848f888253 0x3dd20b9c711143d 0x110423140eb81d6 0xefe2bc88da864f) (w 0xf7e27884fd11b5 0x287e1478b1f1955 0x236a52ec20f1d75 0x2e041474c098b7a)) (q (w 0x320e1708c829703 0xdfc7178c491701 0xb0e13f82830586 0x2e0612a80870c66) (w 0xcba655c22907c5 0x208a6a6c11506fa 0x38be1e78db98f66 0xb0a75dca3d164d)))) (q (q (q (w 0x1b1c4df42c384aa 0x3dee36389749edb 0x24da5c6c5651719 0x195432b4f7d8e3a) (w 0x15e42c4800c8caf 0x194459585209f0b 0x1a6425886929657 0x3e1e00b85248963)) (q (w 0x5b27c4c6870e1d 0xb441c04d3f9a7e 0x314e6a88c529f17 0x1b3a1bcc22d06f1) (w 0x16241df4d518c62 0x19942088610877f 0x3e3e2a785969f1b 0x119423484bd0881))) (q (q (w 0xce47558aee9f23 0x16fc0a3821d03c6 0x3aac387421d8786 0x1c6c6c14aef83c6) (w 0x3e5636389a49f27 0x38a25e3c5a9178d 0x2eec4524e298b52 0x32525ddc975118e)) (q (w 0x38a40778bbb0802 0x1ff463d85230a42 0x1ba441d883f1496 0x14d47ca85650d8e) (w 0xf4a290c0eb06da 0x1482521c5db1486 0x2fa44d545219f26 0xc7c3d087191082)))))) (q (q (q (q (q (w 0x3d4c4d1887d0682 0xdb46c18f930626 0x22025ddc52101d6 0x14845dd8b330d8e) (w 0x30741fb452181d6 0x2a7654e8e0c9777 0x3e52290c5211cc9 0x51c4634c7b9f26)) (q (w 0xdb45e386c71102 0x116a5e3cb330aca 0x2094452845b8422 0x28e426f83110a36) (w 0x38a44df88c712ea 0x22043fe8e0514d6 0x377c582883f04a2 0x2ccc5e386c70dd2))) (q (q (w 0x14843188c7b0aca 0x3994075836d1b06 0x14861ba8c188a37 0x17f2582c4011655) (w 0x221432e4b2b8632 0x82c27285da910b 0x360c3638f7c978f 0xef459a451b8a36)) (q (w 0x2cd63a08f2c877b 0x19225e4c5651791 0x1926104806305c2 0x1aca63dc4fb0bdd) (w 0x1b546c14c9589ee 0x100472c46d58a36 0x3e4e6e08d829cb3 0x26944df85651609)))) (q (q (q (w 0x2a9c6de4f978d8e 0x2f2445e83c3028e 0x3ac7cb897110ee 0x146c51b86d50a36) (w 0x360c6a889531b06 0x1b567c981290a36 0xd041b681011cb1 0x28dc4b8495381d6)) (q (w 0x2ccc6c1851b12a6 0x3ac59989a301d6 0x4a428d8d831aa2 0x146e7328f930daa) (w 0xfb2293c1030a4d 0x146a36ac22516ae 0x2cba28dcd8306a2 0x139434b49538ca2))) (q (q (w 0x83c17083d0946f 0x36f63e186909793 0xc7c19083690495 0x83c5178bc89cb3) (w 0xb741e94f9389ca 0x148c2ad8d9e9f2f 0x3e6665083c10dae 0x3e6e2bb858711b5)) (q (w 0x7527cec2d90d25 0x1ee41f241d585c2 0xdec36b8a189f3f 0x3e8604282829433) (w 0x146e28d87111b05 0x146e28d86d11b05 0x2d6e3488b5b0bb1 0x1ee2544c2c51511))))) (q (q (q (q (w 0x3e8e38588d391a6 0x3282508c38d1421 0x3e9636b87090996 0x3e9e19b87431b91) (w 0x1a227d4c2cf0679 0x17dc2924fab859e 0x2ee05d828e8bef 0x1e1e30487870c19)) (q (w 0x3eb64db862313a1 0x3ebe20c825f0c19 0x31427d8c2c90d11 0x1faa049c19f0126) (w 0x1fae00680070016 0x31464da861b1361 0x2c0236dc6db1ad1 0x30f41474b018822))) (q (q (w 0xe543428e9e987b 0x7fc4504fb38702 0x2e6e3448b9a9f6b 0x1bec33883b91879) (w 0x19bc2c986f4987b 0x3ee624d88f69f6f 0xe5a5cdcfa51735 0x3ee437a4fbb869e)) (q (w 0xa3c33986fc9f73 0xb647a74fbd8702 0x3ca633e8f289f7f 0x3f061e1814715dd) (w 0x28be1078a2f07a5 0x388268fc1171a3d 0xc247594e218b82 0x3e363158f8c9d67)))) (q (q (q (w 0x1e721f7c71507dd 0xfc4065479d8e56 0x287e1be8a1e8197 0x3eca79ec22d1e79) (w 0xd042294fb38e26 0x195e321865688a7 0x2862794c6451e51 0x188c70e4a198e2e)) (q (w 0x30f61c08c3c9c3b 0x328e1c9858b1945 0x5ba28dc6130a35 0xcfa7e1c20900c6) (w 0x16cc6044fc58d72 0x3f1e30c89c09813 0x27027e4c6151381 0x3da27e5c97d0c3a))) (q (q (w 0x294262bc3b918ae 0x7fc0b44cbf997e 0x1a0640b86809ed3 0x224240bc18f03bd) (w 0x8344334fcd81f6 0xf147c44fcf840e 0x153c3864f898b9a 0x3bb43558597058a)) (q (w 0x237c6e586630c56 0x1b5c621837f0d0a 0x3f3443642c58e26 0x3bb63098a2691bf) (w 0x3f3644080fb1149 0x1e427e8ca451b05 0x26da7e9c2dd05b2 0x18944804fc79f8e)))))))))) (q (q (q (q (q (q (w 0x1a143544fd591f2 0xb14621850106fe 0xb1633186d70e26 0x26927ebc6bd0671) (w 0xd1c4374a5994b2 0x3f6e67c81689fb3 0x3f7643f86171101 0x25d27efc6171145)) (q (w 0x26c27f0c6250c2e 0x3f8e7f089730c3e 0xfea7f2c00d1175 0x3f9e005800d000e) (w 0x3f62628c95f18a1 0x186c4ba4fd98686 0x1b6447b4fe992f6 0x13c627885e69fd7))) (q (q (w 0x3fb62bd858d1e8d 0x2a2a7c0cf810bb1 0x3e927f7c10f0a2a 0x27640b44ff18762) (w 0x16a409c85d913b3 0x293401785329fe7 0x30242f44ff5883e 0x1cbc50a88cf1852)) (q (w 0x218a50ac93f135a 0x28542f781f10a06 0x24fc4d6872f0b06 0x34040b74a1583ce) (w 0xf347df83d09853 0x26409081ba9a03 0x19bc20d860e9f7f 0xf9c54483ec9fef)))) (q (q (q (w 0xa1e14383a49513 0xe962bd858d11b5 0x11a23ccc5a10f31 0x43c4214ff989ea) (w 0x6d608781b49ff7 0xf4a7fec10f12cd 0xa4e1b483250526 0xfd26ebc22b1bad)) (q (w 0x107c20d800b001a 0xd141a0893e9fff 0x400e1068944a003 0x10c602e84310ead) (w 0x37da3abc22d1511 0x10c2544c35909be 0x1cbc3ab44318276 0x82471f4757871a))) (q (q (w 0x40167d98a989bef 0x173e23884750b9d 0x401e016802701a1 0xb8442644238846) (w 0x42c08d8834a013 0x2c605880d0a017 0x10543158e831c25 0x144c2954e838cc6)) (q (w 0x6c125500d8af6 0x218c031897ca01f 0xe2c3dc8476a023 0xfe4093853088ef) (w 0x3ffc00680070016 0xf146cf45318cde 0xd1c48743c58dae 0x3a747f45013868a))))) (q (q (q (q (w 0x3fa627485e49d3b 0x202280ac0df024d 0x1ae41c38b590cea 0x6e233ac58311ee) (w 0x397444b41b99a2e 0x14c62c18fff0a62 0x1adc7db800b07f1 0x14c444b8fef1396)) (q (w 0x240a298c5831ffe 0x23de48488f90c3a 0x24f4496861d126d 0x136c2b585da96b3) (w 0xbc6178828e8ad7 0x183a3c6c78d0ae5 0x18cc2344d178d76 0x356272ec415010e))) (q (q (w 0x350a6acc6430c8a 0x5c2064d438e2e 0x1b2a206c44f0892 0x1aec5804db59b6a) (w 0x3f407987489603 0x18cc20a84629fdf 0xb0e31982c2a02f 0x221a80cc25519fd)) (q (w 0x24d280dc8810c36 0x293a80ec9370c2e 0x12f4220800b1602 0x21c72e900d08ca) (w 0x186c4554b01882a 0x187c496501f914a 0x1c1fc5021926e 0x220430f8876a047)))) (q (q (q (w 0x3af675e823ca04b 0x409e49e861b126d 0xf1638a83c51d31 0x117a5b3c51316cd) (w 0x2b8a74cc4690092 0x4944194ae386d6 0x13ac27b8006a053 0x24ee115893aa057)) (q (w 0x1cb6392872d127d 0xb3c816c4c70d11 0x1c3435b8fc50a8a 0x10046ba502f8e16) (w 0x1adc2db853ca063 0x206c36550339822 0x40d653589049037 0x273a81bce390679))) (q (q (w 0x49462f503980fa 0x40ee36189ba98bf 0x29ac6ac84df12ed 0x2ea441e8905103a) (w 0x1c6449c89cd138a 0x190c3688351148a 0x342c4534d599b9e 0x156c2b2856d1312)) (q (w 0x332c41087fd1632 0x271481a897709be 0x1b444e686130e32 0x23240fa8a450da6) (w 0x2822665c9991b32 0x27142b2861d09be 0x190c3888719139a 0x332c4904a098c8a)))))) (q (q (q (q (q (w 0x27246e089a71ab2 0x1b0c4e44921a076 0x248649088829997 0x332a6acc5110a79) (w 0x1c446654dcf8da2 0x37046654dcf9b9e 0x262473588a69997 0x229e2ad85650ada)) (q (w 0x172c46481fb13f1 0x229e45386430b42 0x1fd44c48a090da1 0x25dc1a88939114e) (w 0x273436189c9206a 0x24846e78ccb134e 0x5a2453c9991376 0x5a20dfc1bf038e))) (q (q (w 0x329c2eb48c98202 0x16ac2eb49218f22 0x13c62de84f0934f 0x26022dec495012d) (w 0x83c2ec49cd8d8e 0x23ac4e6898693f3 0x21c03787f10282 0x15b46bf4a0980f6)) (q (w 0x373e4b682071997 0xb84470839f1c5d 0x3b9c68f8855150a 0x20dc3fb4e2f82fa) (w 0x19440a388bf0c6a 0x604113898309be 0x53c0a589811a3e 0x20de4c28a091c5e)))) (q (q (q (w 0x363a68fc6c7130d 0x6940ca4e2f8e2a 0x1be40e780e706a6 0x73e55b8e7f032b) (w 0xd4e28686a316e9 0x3ee2286cdb90d29 0x11ec1a985010d9a 0x1b642bb86f508ea)) (q (w 0x17a40e88c1486a7 0x15620e8c6d90aee 0x15dc36c81d1078a 0x69455b899683a3) (w 0x1b6411b86f90d86 0x140c7e881d10bd2 0x7461e385770bca 0x73a0cac1950a7d))) (q (q (w 0x73e2bb85e90db2 0x23f21e2c34f1941 0x3b741e283971702 0x89c0e786f91f72) (w 0x1b6423a83c703a2 0x17942808fd10bd2 0xf5c65041d18aee 0xe5c36c86f8872f)) (q (w 0x3f442bb85e91262 0x2adc0ca85e8872f 0x1b640e883970a2e 0x145c79041958aee) (w 0x6560ca847b03a3 0x6541cbc6c3132d 0x141c1a941959fa2 0x11ec0e7899f1b1a))))) (q (q (q (q (w 0x3f442bb85e50db2 0x35c42274195832a 0x20bc3ba87c702da 0x7cc42441cf9062) (w 0x15419f43538412 0x113e2d88f32878b 0x25b2351c72f0db2 0x2fea5bac85500c6)) (q (w 0x36fc6c14b8186f6 0xc2461d8e3a97f7 0xc1c3a18336982b 0x96c3dc83e50db6) (w 0x33fc18483870e5e 0x3bc4670425b963a 0x343c2c185df1302 0x1cbc12d8b811946))) (q (q (w 0x31d419d425b97f6 0xc4400481551c76 0x14f22efcbfb11fa 0x49c63b46db886a) (w 0x23f458ec5111e32 0x177c47d85830eae 0x3fa212dc25b17f6 0x16d429845df8b6a)) (q (w 0x267c2888f191a5e 0x35647788e5a8eaf 0x144478c85310b6a 0x1cbc80c8757072e) (w 0x36fc12d8bfb0d46 0x36fc1cb899e8a63 0x348433a475797f6 0xe1e39783871582)))) (q (q (q (w 0x16d41eb8d210019 0xc440aa8ef10672 0xe1c1bc837b163a 0x1cbc29887571e2a) (w 0x260212dc25b0d46 0x96e5fd825b1d0a 0xe1e1eb8aa7184d 0x3052298c4010bf5)) (q (w 0x19d667b8ce101be 0x2a6a351ce851431 0xc447b14757868a 0x267c6a8833704ca) (w 0x9a40988c050eae 0xf5c1ee8c27070e 0x246435183610716 0x227c0f380fb0cea))) (w 0x21ec1bc822106f6 0x3f4428e872f1d0a 0x22184b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340227052891329839108),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(16,7674638256168252850309),(21,98967322140813),(24,896324638145159302),(30,86441664369572614550798343),(32,124824173590529663033212935),(37,122607224676495),(38,113260906135695),(73,3166850113202627106908418604445470220431294481),(82,4462669916623847844076646281920645),(88,62870046294216368882516103),(90,53199193144132843315757192),(93,837764099362381959),(94,1376313),(101,30225949719762040749342724),(117,92914571714612),(118,968373436022988947),(120,168797668150216573936684183442075429158916),(122,15089819494548301324294),(148,12885614656),(149,954862087519273109),(150,954862087519248519),(151,70126110207819738898407560),(158,500916249433740747871160036878566971506754),(162,87421443252359),(175,106115557138601),(185,139104932823228),(200,9224371956933029240979),(202,1153060607929073883),(213,12544240884268099248148),(214,37782916796576829731733536),(215,66800826099900788803485832),(218,66498779238544706425299091),(219,66497856896837421320347788),(220,36558191927280464109599749622318907532),(223,84628312538155611974737940),(228,1248986025796747394734326425294449235749904430),(231,513182699754896265354874107342859243036680),(232,999919528229585096),(234,111225344855152483302383633),(235,9445872482560639467693),(236,138554573168781),(237,1950091627557322772),(269,16980123808),(270,131956496130201),(272,1139534413736255640),(287,17614238560735380151456110419145769004),(292,1315079681447600132),(293,1315106069726666756),(300,99517413433477),(302,8707908163811694452869),(305,9335178527112722612397),(311,548888),(323,3910993502291873857566),(327,12483674284),(329,792374714829082662683344633876),(330,1711436584655921197),(335,107605171312670934074556420),(337,8892402627796626940069),(341,1153045214430683296),(342,16980361409),(350,86441664311034065799340054),(353,9335083936124767641736),(354,76473450466229845164105909),(357,905316444572688534),(365,25692072022796618007052313),(370,18610672720312785016853349397329739785),(376,1085469776657350801),(403,574468863434539216914525257862),(424,2040001),(425,711647910324084761),(428,1693419987928686648),(429,124258908332187),(430,1711436585461260333),(434,96718677547955176494858271),(444,1153045212618367133),(446,103915996954781),(447,139100905971886),(448,139100905914525),(459,14362288214),(460,9298023808193998979227),(461,1031445275242807497),(462,1135011022027219100),(466,9335169515514951745656),(468,106115691282591),(469,14362673255),(473,869282149525799048),(476,12819202207),(478,8191196629828961018006),(479,9150598491985956544632),(482,896320791397974151),(485,96718234826099057001693229),(490,8265136760400524206236),(495,9150598490336890331256),(503,139104395993295),(505,4464621025926817800248),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(516,11953868503918762827780),(517,10810242428942808555524),(518,6653432566578965862614287772098630),(528,954875284611965060),(529,564563529583925776382690467982),(530,125906229469332),(531,70126110207823587592184006),(536,28412966823206172338888711),(537,12027736550504854511622),(542,113263121064070),(543,117661167575174),(544,117661570228358),(550,2150158270771006118234128973406212),(551,1153058958661607617),(553,96718677692073663508422681),(554,8707894637619850805385),(557,6235715655576512020613),(558,118211661512857),(567,15053020595190753755202),(569,112709740839044),(571,139104395731133),(572,113809252466820),(574,959372834039341206),(575,120406322233476),(576,240188780772618393643479597088),(577,1134992872366907445),(579,99135754550044025355288644),(583,59152755433118627762520994345885483044),(598,13577312604388730724423),(600,13577312604388730724400),(603,1564844),(627,2271892346101135253292025345753104),(632,8302025738897511932049),(646,11843318662559812943920),(653,128104446746709),(656,562996686222499865),(659,309519165813126859626725679133),(664,13134568226422340100169),(667,122060220809369),(693,12986944719391476154397),(695,229256563695693),(716,1135030266232471708),(719,99136086640974748669124625),(726,12913148744694349021214),(734,9887945740058032709636),(743,1008928926440464542),(751,9445746396616157946057),(760,1868003),(762,15385147565158326566997),(763,12544258903614410760212),(767,12544348975607361216585),(768,107599010140684363212816420),(769,87971199090823),(770,756691059329900678),(771,107598235323370277720989717),(784,1080989266169765993),(794,12986944724889504325663),(803,76171182140357687318487176),(804,279796514173050885457527865361),(805,1044949476249747589),(806,5903665252851260653701),(811,309519165997544756919495245870),(814,13429734148748914294828),(815,307042983687519092713074475052),(816,13429788191944442740780),(827,1135039063399170220),(828,1135037413527748780),(832,33551602663459632861003820),(836,131957436039342),(846,139104395731134),(870,140754200338633),(874,9445602257236074406041),(877,999917328870793417),(883,1711436585125765173),(885,13134590746619634556964),(888,309519165960709828213360525348),(915,139104932921569),(916,954875284611965093),(918,1157564208629350464),(922,9445872508950931800237),(925,1751936540138848260),(926,118211594469529),(927,1769950938648330244),(928,1787965337157812228),(929,1153027620096827559),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(933,9924825742699498405954),(934,1878034033720860692),(935,120960709206212),(936,3514653),(937,11843318661460032880688),(938,14352044320389790793794),(940,21763099804354644795244548),(942,3318025),(945,81304430810679363213336642),(946,3318031),(947,3481873),(948,118210453455007),(951,3449113),(953,3514649),(954,3547417),(955,3416349),(957,262470492037476332793191841836),(958,3547421),(959,3383583),(960,3547423),(962,3252517),(963,626467786025566774630070681732),(964,14499618272979467206722),(965,1783483730447679532),(966,2515281262251981731506388558430236),(967,1819512527466643500),(968,1842030525603495980),(970,56494056015493839417948360825565659140),(971,18611342099259593226771535723690819600),(972,552150576924154555923549126676),(973,3449141),(974,9335137996365679403184),(976,3547445),(978,97318054715526),(979,130857119236286),(980,113263121064079),(985,3547457),(986,3252549),(988,12953575596),(989,3318109),(993,3023177),(994,3481929),(995,3514697),(997,14942340130748496445506),(998,3318111),(999,14610298737421724516418),(1000,117110136447109),(1001,92368775725188),(1002,1026900988382969956),(1003,139104396099806),(1005,229254349103124),(1006,12544240880419003080729),(1008,3514709),(1010,29319919505397767626555414),(1012,117657945563160),(1013,981897982156275784),(1015,262472003637517751443241058334),(1016,954843394345042004),(1017,864771401797632064),(1018,122060220833945),(1022,3514721),(1023,1134987379439861884),(1025,1878060425221546052),(1026,3449189),(1027,3481957),(1028,9445872506202488479932),(1032,1531277205727518788),(1034,1080944183911415920),(1035,67103463518288104782012566),(1037,202868016349240),(1038,3481969),(1039,963850593599782998),(1042,80273342496870),(1044,123709488251030),(1045,77380144848956865694474416),(1049,684627416702812184),(1050,1008886589873487968),(1051,2542573540162766122063645074630323662435614752),(1052,2531609),(1057,810728206269186100),(1059,711654512695975969),(1061,1139534415213011092),(1064,657604719426961424),(1071,1387212592837468180),(1077,623989487689469876100127727749),(1081,186922681524277),(1082,8892362091552025682056),(1090,277331515939669825596911108140),(1095,123709488251033),(1099,1139534415078768836),(1100,8412530547011919970441),(1107,876630),(1108,1711436585126027349),(1112,279805884528888644087987830792),(1116,122609975451678),(1117,711649014467035166),(1124,84627943571747291191779350),(1125,118210252030105),(1129,139103590424767),(1130,815235655193903188),(1131,132506252443855),(1132,33852395074151213481426960),(1133,1117012568181407864),(1134,118211795869846),(1135,756690509506453525),(1136,111225787599526599590420497),(1137,1130509071734243476),(1138,37782510914146418796437524),(1139,1878069770868924493),(1140,118209446748295),(1141,118210922987667),(1142,11806208971939372064785),(1143,9298244508218461790415),(1147,131954818482281),(1155,117108659953811),(1160,7859249834636969386117),(1161,4612122903329531953181),(1168,3925084980185476507737997389529068100477354016),(1173,11946786966),(1181,8302034753246343700625),(1186,36573843258877928788131872),(1188,959359089875525766),(1190,132504104640672),(1192,123709488152729),(1193,4612194980716792684564),(1194,99517144924293),(1196,1080989268317249641),(1197,8892362086054467592393),(1198,959366238378950809),(1199,131949516365925),(1201,968382782878433412),(1203,1116972980930379896),(1205,9445818456959444811983),(1212,15089828501747556081668),(1221,12987070831177568067609),(1229,111225344864159682288812109),(1235,106389051208812818512216095),(1236,12986944723789992796192),(1241,18777495598732707710884520403124232236),(1246,11806776430441095692320),(1251,12101532538946816909380),(1253,1031445275242373253),(1254,117661972095060),(1255,959350843336884357),(1259,5132068674705623946038599567777845),(1260,13023653535211940134932),(1261,12752167062),(1262,846776247090651269),(1263,4612140932572992086084),(1264,13134550210373489336356),(1265,1153027620230111281),(1266,1153027619291390109),(1267,3416421),(1268,34156213174255431426113604),(1269,11363577188362517651481),(1270,1535784654316535844),(1271,118211594543302),(1272,309514329667054482995764502548),(1273,3416445),(1274,37783101264009320020279328),(1275,1589839395522650204),(1276,12986944728737795022865),(1277,140753462083795),(1278,544759509646406076895413289100),(1279,140754468831452),(1280,118211594150041),(1281,689133764974657566),(1282,1013428127551529110),(1283,959382182841196677),(1284,954856040003870804),(1285,11363464596172608610329),(1286,11363487114170745462809),(1287,139104932954332),(1288,139102986444957),(1289,140754200436965),(1290,5132063712366074191956375471661081),(1291,227799103182078234648912281620),(1293,141295566651456),(1294,7674552683927042113669),(1295,815247201609703581),(1296,1153043563350843549),(1297,15975263209538684624925),(1298,1013431976714576032),(1299,16980582632),(1300,118211795476630),(1301,6641503453764181721118),(1302,111225640025578959729721392),(1303,240188780329896535874450358289),(1304,64987179143083960426365063),(1305,11141374102),(1306,2040049),(1307,111225344864159682556985361),(1308,11946680470),(1309,3416405),(1310,2892117),(1311,8707894651363880632489),(1312,118211795796118),(1313,240188175866986728559863005216),(1314,2072825),(1315,19647332235249631598247968),(1316,15827743316089871400992),(1317,3449173),(1318,8560320698775009263749),(1319,1139527817807634633),(1320,140754468831420),(1321,999917328266420359),(1322,118210990170247),(1323,1013428127148458119),(1324,1026943868463816800),(1325,140754200436937),(1326,12986944727637813633041),(1327,689132662241525788),(1328,8449514115399096279176),(1329,959379434061930644),(1330,67101249760377172994998414),(1331,500954135271504611083693451522241779335200),(1332,756688860037677108),(1333,16711753897),(1334,9445872508951536042172),(1335,132507191689388),(1336,97867877499015),(1337,103366241001619),(1338,117110606307475),(1339,9445818439365111021737),(1340,968384434159108228),(1341,860287045972762772),(1342,1008893737839919200),(1343,1153027619291390105),(1344,120960709206164),(1345,12953469078),(1346,104464947290247),(1347,12751913107),(1348,36574175444404036694376480),(1349,1139527817807241364),(1350,756693258352181276),(1351,12617949332),(1352,1044947826982305928),(1353,105015844151461),(1354,3416373),(1355,9445872508950931939516),(1356,9445872508949925167261),(1357,18135953568264067204956180),(1358,12581062299976127127581),(1359,2924885),(1360,968389382095683719),(1361,959379434061930643),(1362,139100368904345),(1363,104465350074518),(1364,9335137994714801275044),(1365,229253879201812),(1366,29319845709414273399390228),(1367,3449209),(1368,36573843258876829008003104),(1369,8449622213886123122823),(1370,14161330326),(1371,1139534415481462938),(1372,9445872500154973159629),(1373,703187724824897537175839735820),(1374,169882935853116),(1375,1715904447135522836),(1377,4612122898381125427225),(1378,5903647236803349586053),(1379,37782326334113491791937556),(1380,53198639728292136364343429),(1381,905311496300576913),(1382,1031441426750316677),(1383,1157562007659642944),(1384,3136248264494130839572),(1385,84122706968597),(1386,532377693099202652503303962772),(1387,8560320698775009566884),(1388,549702807101422341259813699608),(1389,711652310518341665),(1390,117112082825309),(1391,3449161),(1392,257520848090832965900827885576),(1393,96716463925153882997776413),(1394,257520848090832965900962103304),(1395,140754468847838),(1396,76171182117838041390874820),(1397,4612122919271846371357),(1398,119989023840511190087385094),(1399,75566719162973285623521430),(1400,229256563753020),(1401,4612122919274463854624),(1402,4612122918174146920480),(1403,32644834507269867032854596),(1404,12148048020),(1405,109962438058089),(1406,5903665252851260727429),(1407,1139531116677685405),(1408,626467786025512740781800366233),(1409,229254349103172),(1410,37783101295547712826679369),(1411,1139534965237235890),(1412,1531277205324603421),(1413,52896666541324006669254792),(1414,231453372358724),(1415,13577600837514064396392),(1416,1153054008711315613),(1417,3579091735397427044381),(1418,19647332235249631598215188),(1419,1531274456545533977),(1420,12987016787981905764384),(1421,37782510954696408232796192),(1423,16845750444),(1424,37782916652441848634540064),(1425,106115557138606),(1426,12987016787982039588881),(1427,1531279404817883209),(1428,810733705034899477),(1429,107598382910851808221372437),(1430,37782326446708430479990809),(1431,563009333223923732),(1432,563000536660934676),(1433,4612122914324849532953),(1434,2150098845719631791801134055735300),(1435,37783101241484723672686624),(1436,8855464086055177527368),(1437,4612100385330992422932),(1438,8301994206003068993669),(1439,11806713380046446723104),(1440,12617949348),(1441,4612100396326712680473),(1442,58035080926042198874169369),(1443,125906699329709),(1444,194069977014292),(1445,34155733486841473699938324),(1446,99136086640987943144570948),(1447,940931148534558564588303261728),(1448,137454927200319),(1449,563009333559468052),(1450,4612194980717128228884),(1451,106115557081245),(1452,1080973874617458752),(1453,279807698323500492044639010848),(1454,279807093712985204193264795680),(1455,12147916837),(1456,13023869734385554604100),(1457,257520848017045989606124191776),(1458,141303955292272),(1459,990912328840241309),(1460,10330793705214771929108),(1461,1531279404348022804),(1462,279803768724205352552310767636),(1463,103366241173637),(1464,99517749108884),(1465,11363577186163292930073),(1466,7822320286348798533641),(1467,2695449),(1468,71333560125763489279221905),(1469,900799097895395409),(1470,756683907134595081),(1471,240188175866946180767973277704),(1473,864776896871931929),(1474,2793753),(1475,139104395731125),(1476,12986944728738130567197),(1477,13577312602189103489072),(1478,309514329408669435185888149524),(1479,154487558414356),(1480,959366237707739270),(1481,1130524467044843668),(1482,11843061914494528831508),(1483,160950945523554989120541605908),(1484,10330847748410300375062),(1485,1153060608935444654),(1486,472918787079029052231194509337),(1487,7785431306752970793092),(1488,122060220833942),(1489,37783101264017566357487648),(1490,137454927200415),(1491,84626873647068671813681157),(1492,1711436585125814325),(1493,62870636653085369849487502),(1494,84626873647068671813795859),(1495,50780640370968706211553305),(1496,16980385951),(1497,137454121820307),(1498,139103322226878),(1499,2400525),(1500,1927573629621936148),(1501,109413353537668),(1502,4868332964281059952614886513688712),(1503,29319845709414272392757277),(1504,16040476847),(1505,562996686424023069),(1506,8191075032088595030158),(1507,12987016787981905371153),(1508,96718234970215894479208465),(1509,186926976696405),(1510,1031423832416821381),(1511,4612100382582011887636),(1512,1117003217701371920),(1513,118211795796103),(1514,96718234826099057001496593),(1515,87971601784968),(1516,72846082459332233862955144),(1517,4612172440176251281428),(1518,309519165702374326594508857369),(1519,8302025743298779676831),(1520,160950341060645181805954252820),(1521,118211795779732),(1522,96718677547953526690521113),(1523,4612194980716792684617),(1524,1711436585461653564),(1525,37782916828106975731023932),(1526,16979918968),(1527,562996686692261908),(1528,68725181423645),(1529,136905372737737),(1530,1531292598487195668),(1531,1531292598487195673),(1532,1153027620096704657),(1534,99136086640974748803276808),(1535,2150128559605231334346751075393563),(1536,227806659411078104409348145160),(1537,12752167047),(1539,633897844481704544924962390160),(1540,9150598493085333971064),(1541,118210788761747),(1542,14430027923),(1543,1117010915222388856),(1544,137454054727873),(1545,1153027619291398301),(1547,16711983305),(1548,562996686692261913),(1549,140752387981484),(1550,13356122247),(1551,9150431836805820104824),(1552,968389380552327321),(1553,116009752248454),(1554,815249399827603589),(1555,139101174472878),(1556,36573843218329037118275592),(1557,703177750965524787600768081940),(1558,9445818456958974943392),(1559,9445746396066401747101),(1560,9150490364358582894712),(1561,855781797614911641),(1562,1139547610224697512),(1563,87971199107205),(1564,1153059506269577376),(1566,76473782494107422701117597),(1567,12953469094),(1568,103366240837765),(1569,9445872513900143747260),(1570,14315051745353585434628),(1571,959382182505652377),(1572,124807187701924),(1573,9445818456959444656288),(1574,968391031027835033),(1575,77380144817427818401366191),(1576,131956697145449),(1577,1153054010657570975),(1578,9298185943824139460677),(1579,67101729389236637372956817),(1580,5030552625516973389041000359534712),(1581,77380476912845097704685702),(1582,9298023808193663434908),(1583,1031441424804364421),(1584,120960574963845),(1585,140754468446389),(1586,12148138134),(1587,1139548706582134934),(1588,137453853196399),(1589,562996687027806228),(1590,5192923331761425261497770068058322),(1591,12148113558),(1592,12953493654),(1593,106114818891945),(1595,1139534415078768788),(1596,106115355779217),(1597,9445818456959310471328),(1598,1878069771674361916),(1599,140753461821619),(1600,5760432127447098322723087904333844),(1601,2535581005434108737882547497992209),(1602,12986944727638283100185),(1603,1153054010657718444),(1604,1134992874849968189),(1605,9298059818841827450941),(1606,12148007065),(1607,309519165813126853029454643217),(1608,123314344747336099095494722),(1609,1153027619291521184),(1610,77380144848956864352297136),(1611,106389641527147772022104089),(1612,1878060425221546020),(1613,102762421323924269040902169),(1614,99136086640987943144554504),(1615,1265562078530797588),(1616,140754468716734),(1618,139104395968693),(1619,123314603042287727034376258),(1620,12986944727639021322271),(1621,7121298999746992775313),(1622,12986944727088862855199),(1623,84627943571735746252578835),(1624,1080994217999442092),(1625,3579091739247865233428),(1626,9150589481488167305336),(1627,77380587624848482993946744),(1628,139102650900639),(1629,7674777890300112208007),(1630,990909030104211613),(1631,1153060609606656188),(1632,118211594543305),(1633,981897982156210240),(1634,62871559003799854209179781),(1635,139103120662718),(1636,12987016787981905797152),(1637,309519165702428374188352077853),(1638,11363649243757330726917),(1639,869283249304879120),(1640,139104194666718),(1641,12987070831176964505632),(1642,106115489988768),(1643,968387732626989206),(1644,9150553421901131186296),(1645,1531292599292960835),(1646,84626873647068122326442006),(1647,2453374650066725551208452731874227051252883464),(1649,139104395968671),(1650,96717644530288698296041501),(1651,139104395968702),(1652,132506050896053),(1653,1135025313731870844),(1654,208915598762076),(1655,1535760462040702996),(1656,1711436584052072507),(1657,8892344075504718184593),(1658,1004420927289032734),(1660,3088665),(1661,140754468659359),(1662,1135029716073283614),(1664,8194885795656482901275589967519776),(1665,138551283908638),(1666,990910129817288852),(1667,11806767423241975169056),(1668,108312969494662),(1669,990910129817165981),(1670,99135754568056224505602065),(1672,1026940575633997924),(1673,76170185763930494244798588),(1674,3088713),(1675,1062975420302393508),(1676,8117535783463230546077),(1677,137454256013490),(1678,76170591758968490734878868),(1679,14227791956),(1681,72845418376549429549342860),(1682,139104395952316),(1683,8043748802220925706372),(1684,75566645376010738036424871),(1685,139104395632813),(1686,981902380337037398),(1687,9150584977888807780472),(1688,118211594494087),(1689,74962293115141568198664312),(1690,68916815457832183499653268),(1691,999917329072046230),(1692,160950945671164970507236982804),(1693,9335169515514481582200),(1694,132506050896044),(1695,2109568691251464602314677927723016),(1696,17281931519695260100559048687178883080),(1697,1139541562508189855),(1698,12987016787982039638033),(1699,1153043564827648207),(1700,9150670547930928717944),(1701,8412674679794329354372),(1702,815247201072816281),(1703,959366238379032733),(1704,140754200338601),(1705,9445818456959444811977),(1706,1004420928631373854),(1707,1004420927825969182),(1708,122060220833990),(1709,14429864095),(1710,139104932954300),(1711,111225787599528250737033264),(1712,1585388571379613728),(1713,8855446076609772716231),(1714,12987070831177568526368),(1715,12987070831177568362525),(1716,132504104681649),(1717,138000857333908),(1718,13134644787616005333065),(1719,999917328870326343),(1721,240188780329855988082560630792),(1722,1878069770600489028),(1723,959366236432547868),(1724,959376134184804486),(1725,968391031363379333),(1726,8560226111637156855941),(1727,309519165702428384634585186336),(1728,968389382498754719),(1729,2031703),(1730,1945608371512672288),(1731,77681416956056404927496324),(1732,959382182505652371),(1733,968389931717427334),(1734,1153058959668265166),(1735,1153060608935706830),(1736,7674750867053080666247),(1737,122060220711047),(1738,122060220735623),(1739,118211661054084),(1740,14429888671),(1741,1153060609002741965),(1742,139104395583647),(1743,9445872513898734149806),(1744,53198639737299335484866695),(1745,16712081577),(1746,1477290635920277571),(1747,96716463916146683206115345),(1748,12986944721041146249247),(1749,123708011520157),(1750,14698602694),(1751,106692315812000538479468600),(1752,131405062922374),(1753,981886983952621719),(1754,194071923327032),(1755,12986944728737324933137),(1756,3023169),(1757,9445746397715132653728),(1758,12138466567739165966416),(1759,16980582625),(1760,2040033),(1761,122609909424262),(1762,1139534415078654100),(1763,16712081609),(1764,104465551442088),(1765,9445872513900143747292),(1766,14362673273),(1767,35228598679740166668464056783688138781),(1768,990909029500035205),(1769,139103389237426),(1770,1376343),(1771,76473450434700800018325649),(1772,15100870776),(1773,16644751528),(1774,118211594215559),(1775,16712081637),(1776,16980582641),(1777,981897982156111924),(1778,77380144830940816776732848),(1779,140750441808032),(1780,309519165813126863475016474677),(1781,141302210805910),(1782,1157543315828293767),(1783,1753256),(1784,122608969900166),(1785,16712007873),(1786,4612122919271846379549),(1787,84627500890423567606530065),(1788,1376377),(1789,2031784),(1790,1589824000480419869),(1791,37782510954692559136620573),(1792,7933045817581373669510),(1793,118210788901017),(1794,1044928033289609351),(1795,118211795476633),(1796,1153054010859184318),(1797,77380144857966262831538351),(1798,11363577191111296720925),(1799,70126147164355531113824388),(1800,1139528917520589001),(1801,1031441426750709908),(1802,991299),(1803,1153054009651085471),(1804,9335178530960543547549),(1805,9445872513899807908013),(1806,309519165702428384634584989728),(1807,9445746397715132317841),(1808,120410953269398),(1809,118211594543254),(1810,117112082899092),(1811,237502900961340),(1812,12986944727638753157151),(1813,16712007905),(1814,1013427027905642644),(1815,1139542662221381838),(1816,122060220809351),(1817,999917328669024391),(1818,122060220833927),(1819,9335137996365948010660),(1820,113263121064103),(1821,106114818867350),(1822,9335137999112780685444),(1823,84627500849877976820662289),(1824,8191322758109539254407),(1825,1139528917520195737),(1826,8892375592454497796232),(1827,1153060607593439420),(1828,138003609215111),(1829,5192893613643736678468673038983337),(1830,8302034753246612496544),(1831,14362574876),(1832,1031445275242733716),(1833,1153045214430683344),(1834,120960574455955),(1835,1031441426146295955),(1836,762659319474267696775185989636),(1838,8449568166842304110745),(1839,111225344864159680946511889),(1840,12953370774),(1841,2695489),(1842,16912449623),(1843,117110136406173),(1844,139104932995273),(1845,990910129816969369),(1846,72845344589573134576918664),(1847,16913186940),(1848,9445818460806728720560),(1849,64987400661665223802036359),(1850,8191322758109472555142),(1851,711647912471830561),(1852,1031445275377049801),(1853,2031683),(1854,1693419987324641333),(1855,122060489285782),(1856,14698602646),(1857,9335137994715606622356),(1858,139103322169537),(1859,12148064406),(1860,70126147096801536703266948),(1861,8892375602350102446216),(1862,1031441426146336915),(1863,905311496300576903),(1864,110511657263239),(1865,139104396026076),(1866,981897982155882520),(1867,118207768764551),(1868,1044949476249731207),(1869,1013429776953188487),(1870,131954818097257),(1871,140754468847788),(1872,1013429776952729733),(1873,968361891083763847),(1874,12986944728737324982289),(1875,116010624778388),(1876,122060220711065),(1877,16108085391),(1878,1031442526463664276),(1879,500954135271504590834185972977202096439313),(1880,123159664599136),(1881,125906229338245),(1882,1531292599292960788),(1883,8781650096413811916950),(1884,138003609215126),(1885,1589826199973699657),(1886,554655172385619512770579079312),(1887,84626873538978432130621448),(1888,8449599694789079015572),(1889,1080973868241920017),(1890,8560081978854747472005),(1891,1950091627758788644),(1892,12987016787981436035104),(1893,8154384229017440518280),(1894,1585389678407458848),(1895,16980492481),(1896,77380144799411770892746909),(1897,136905372475561),(1898,117112082825237),(1899,122060220457095),(1900,122060220211335),(1901,137454927200428),(1903,1585320401457225760),(1904,16711983273),(1905,1044931881915850887),(1906,9150292209824074612856),(1908,111225344864159682557190192),(1909,1008926177124515936),(1910,16980582505),(1911,9335047910074916995096),(1912,14899929235),(1913,7859258844035449143429),(1914,1153060608667254963),(1915,711654505246302225),(1916,8191322755910046236806),(1917,864795044384989340),(1918,119687567288493311217205314),(1919,815237304728928284),(1920,106390084249006641368277023),(1921,990909029500002437),(1922,8117526773515532419205),(1923,118209446723737),(1924,87971199082632),(1925,999917329072111816),(1926,968391028141875336),(1927,118208238657672),(1928,60149852492600162332508294),(1929,117110136406169),(1930,1139534415213011140),(1931,120960709206149),(1932,1139534415213011077),(1933,122060220448918),(1934,77380144799411771899764896),(1935,15089914069593136472110),(1937,20771337592410081520240230993746149422),(1938,96717644530288698027540505),(1939,11363757331797856657444),(1940,279808000370424893023302664236),(1941,1157543315828629654),(1942,14610298723676822274079),(1943,15384967396431199903769),(1944,15384967399180247408665),(1945,140754267390145),(1946,119860593524838),(1947,7674750867053080813713),(1948,141300197097568),(1949,1153027620096802976),(1950,132506252222621),(1951,1085493417432424617),(1952,140752387825817),(1953,140753663410348),(1954,139104395952301),(1955,119860593524904),(1956,84626873552489231146950663),(1957,59243416400319521383055493),(1958,14020088505352482988085),(1959,14905446628856040955950),(1960,756690507694350397),(1961,8264952076524132671509),(1962,8855247886883912065045),(1963,140752388079727),(1964,77380144848953015792959657),(1965,140754468716764),(1966,139103322226908),(1967,17614096554156082120668585983861948447),(1968,125906699329705),(1970,6678405983748827086872),(1971,99517144940679),(1972,84627205701971148200394772),(1973,111229993457177054635630609),(1974,16107044951),(1975,111225344837137533896097839),(1976,10201538584),(1977,139103322226845),(1978,12080308276),(1979,9150287705672744869909),(1980,80273342496855),(1981,13422485576),(1982,141303955112000),(1983,5111761501465224958596606862622853),(1984,279807698175895012607363776544),(1985,12819341489),(1986,1013431426018943123),(1987,1531270603892400133),(1988,137452846440607),(1989,1139542110183596189),(1990,1085493418036633764),(1991,8265145769249046364316),(1992,8560253131035562279046),(1993,34155733495837677100400657),(1994,15033172055),(1995,96718234826097957221539872),(1996,12544939030730221723668),(1997,9335169517714511872120),(1998,111225344864161882050142255),(1999,1153027620096835756),(2000,8560194570494699405457),(2001,9445872513899338383553),(2002,140754468593854),(2003,9445602264933595496616),(2004,131404391637142),(2005,131957436039335),(2006,9150666049822886010953),(2007,8560320698774204096645),(2008,131957436039345),(2009,139104395698333),(2010,8264843959344669401113),(2011,9445872513899338244253),(2013,7084410015749225414812),(2014,77380587498742194661343389),(2015,66498779238544706290983045),(2016,9224453022821874131097),(2017,84627500890423567606513681),(2018,138001461330070),(2019,1117018059967373385),(2020,1116958685869711461),(2021,1117002666804650089),(2022,702645111599308821),(2023,702645111263600673),(2024,2072663),(2025,15089945617330784911409),(2026,1026930677478531177),(2027,15235268758),(2028,810731503931105337),(2029,13909097250749998612500),(2030,1026904286045216792),(2031,8412417925680926089244),(2032,109959283810405),(2033,125357748330601),(2034,65894058146376852752597022),(2035,124809201172684),(2037,77380587588826833874542796),(2038,1139532216055480488),(2039,15089733919008555704326),(2040,140754468593857),(2041,240186664709671662481907589140),(2042,8560320698775479427205),(2043,9335083949870810767524),(2044,8560302672830822645896),(2045,64381941429492603098791988),(2046,74961259836229473207877752),(2047,1031444175731146949),(2048,1116998264529788953),(2049,299612925157333125248449970201),(2050,1153060609002676381),(2051,7674732831760427630725),(2052,756683909819277361),(2053,8265100695865148883040),(2054,139102919499972),(2055,1315106069726666765),(2056,9150485859658302169097),(2057,864790092622274585),(2058,6641530511650326749316),(2059,69218862422772157221511304),(2061,1080947481573662744),(2062,1026926276277772352),(2063,1080949680596918300),(2064,900825486711398464),(2065,8043730788922128744582),(2066,900803496478842904),(2067,1080969471806218304),(2068,64381978300462753186365464),(2069,1085487370991116421),(2070,131957435981998),(2071,9445813951710079991958),(2072,15385147562959034818633),(2073,123709488152769),(2075,927851487757320342),(2076,959377231817392261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722122,get4 s2722122 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722122 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88412dcfd111f9 0x9962da86da8443 0x3654778864b07f1 0x16d4274843504ca) (w 0x886742822086f7 0x86a1c3c5b51b75 0x10f2110c2210466 0x387a1ebc4bd0016)) (q (w 0x16bc0ca43dd8b6a 0x5bc00b85288ceb 0x28ec400877501fe 0x15f45b340178fee) (w 0x105431986108d47 0x5740aa83f48db7 0x2d3c678878a8e5f 0x286636189368eaf))) (q (q (w 0x269248fc6c3123d 0x16dc5da4ac18d86 0x2d9e36b86fa963b 0x139a5c0c6bf1c49) (w 0x14f25dac2d705b2 0x3a5fdc3f707f2 0x15942b687f11a32 0x204c3304c058ab6)) (q (w 0x1c0c76b46618f22 0xcec4ed86d111aa 0x12da409c309029e 0x53c4ed881316e2) (w 0x204e68f83091302 0x35a24e6c14f1399 0x13845724c15861e 0x30ee6d188fa95cb)))) (q (q (q (w 0x25b441b8dcf1139 0x1b4c318863b130a 0x2634409891706da 0x28240bf81e71876) (w 0x204c52289909027 0x204c1a8892e9027 0x20de6e089829027 0x261c4e688fb1026)) (q (w 0x273679486909027 0x3af2504c36d063d 0x9441ec80cd022e 0x38147718e9102fa) (w 0x3e4402a8053150a 0x18cc20a8e5d08ca 0x17046f140cd810e 0x18a470743d98b8e))) (q (q (w 0x30ee3888b9a950b 0x1032243c48d090d 0x2512206c6510d1e 0x16dc668468f83f6) (w 0x328e31c87d298eb 0x53c3fa8df10a81 0x10b42244ce18a22 0x1b5c3898c4299ef)) (q (w 0x33fe2c48e4c9887 0x343e26484cf1d6d 0x3dc5764d1983c6 0x347e2d0853c95db) (w 0x1a0c690c43d0a89 0x35c6385870d0d6e 0x174a6ddc4bd0879 0x16dc2f645d38b56))))) (q (q (q (q (w 0xd1c8014dcf8e46 0x2c9e2ad8b269be3 0x1b2a372c55f0dc9 0x16dc5d04e059fb6) (w 0x16bc2ba85e89c1f 0xb8410483d29c3f 0x342e2c28d0a9c9b 0x1c3272dc6c31049)) (q (w 0x16dc21e84c70762 0x56c62b4e858e46 0x3ade2db8bfa9d23 0xfe41fb85cb0a89) (w 0x7ec74a88bb1406 0x11fc75b8eeb041a 0x280e29a847308f2 0x2a222b0c5610dd1))) (q (q (w 0x14c43ea4d1f9a3e 0x325c3fb89e71aa2 0x1c4432786f90ab6 0xfdc68f88db1aba) (w 0x3bac36b8a0307f2 0x11fc23984791d6e 0x16840a785448fab 0xfdc52289671512)) (q (w 0x1f544194d1f87f2 0x1f4c1e683611a3e 0x11e475b8eeb1406 0x289a3eac47f08e6) (w 0x3b342304d1f8c76 0x1b2c41787fd0a7a 0x1fac0428d1f12ce 0xfe41fb83f50faa)))) (q (q (q (w 0x280c3e98bc910a2 0x11cc23c8eb71dd6 0xfd429547d588fe 0x134c79b4d1f87f2) (w 0x156c64b85db0fd6 0x280c1fb83f51a3e 0x3bac365882f0ffa 0x11fc23984791d6e)) (q (w 0x3c1b588429a3f 0x236a6aece43189a 0x35744198d1f148a 0xf341fa87d50fe2) (w 0x280c3e98bc910a2 0x11cc23c8eb71dd6 0x186c41247d588fe 0x209451388da904b))) (q (q (w 0x11cc23c87d50c26 0x209436547d588fe 0x1eb45578a4512ce 0x1c0c6cf47d58faa) (w 0x276c62685450b2e 0x210c0a78c65154a 0x259c1a383431d2a 0x11fc36b87d5148a)) (q (w 0x11cc23c83f707ea 0x1cf23eaceb707f2 0x2ba239ec3f907ee 0x2abc68886cb0c26) (w 0x361a4fbc7f913ee 0xfdc552c6d10612 0x11e472d88db07f2 0x1fc2557c47308fe)))))) (q (q (q (q (q (w 0x20cc2b28d391daa 0x1684098814f0baa 0x1ec43fe853d0a82 0x2abc421836d079a) (w 0x280c1fc83f707ea 0x1f543ff8eb71dd6 0x1f56239847f08f2 0x2f474a814f12c5)) (q (w 0xfe455249638682 0xfdc3ea89631086 0x11fc23c8e5b11b6 0x396c4b347d588e6) (w 0x2abe1848dd292c7 0x20cc1a389f70ba9 0x2a942d0814f12ce 0x1ffc602853d0a82))) (q (q (w 0xfdc1fa83fb155e 0x3adc7758a0307f2 0x1a2c23f847308f2 0xfd456e8b1a93ef) (w 0x20cc59987f107f2 0x14f42a085a1029e 0x3bac50183f907ee 0x11fc23984791d6e)) (q (w 0x3812552c9f71086 0x14bc3f84aaf8202 0x209470280ef0202 0xfd40988a4512ce) (w 0x2a943ff8a0307f2 0x1fc64fb88430682 0x236c3e98aa71875 0x11cc23c87f11cb6)))) (q (q (q (w 0x1f541cf868b08fe 0x1cf44198aa50ffe 0xc24591832a8fab 0x396c1a888da8fe3) (w 0x11fc23c87d51986 0x1b1469647d588e6 0x27de18486c0904b 0x11e43ea8f791a59)) (q (w 0x38c23eac47f08e6 0x8cc5124a038b5e 0x2a96135827a944b 0x14ba56ec7150329) (w 0x2b341fd4b1b8236 0x1aec29f8e310286 0x31c40288c3e959b 0x46440f4c058612))) (q (q (w 0x52c7b34c4d8212 0x5040a5881e9987 0x2c603680b09a23 0x347e26d85690bb5) (w 0x33a6aec4151d11 0x8a4261c0d90986 0x367e1768b569b0f 0x39fa6aecd5d1c25)) (q (w 0x13543f24e958b86 0x3b1c40547e58b4e 0x3d3275bc6510dd6 0xa3a75ec6511082) (w 0x150a763ce3b061e 0x1a265c4c70996 0x31ea766c58f0afa 0x39c0d84c7b8b02))))) (q (q (q (q (w 0xdd41924ed581be 0x15540cc432581f2 0x362628a8d888333 0xe660d983990375) (w 0x3b5e1b8820307a5 0x39fa509c7311425 0x76c4054edd8b5e 0x1d1a0edc6510dd6)) (q (w 0x105c58d4ee381e6 0x3b9e2be852c9637 0x3d2a790c1170a59 0x16142f34f37883e) (w 0x288e51188009e97 0x3d8e01780e307ed 0x150264ac66d1929 0x11ec2cd4f678286))) (q (q (w 0x10d40034f7988e2 0x12646f14d279a4e 0x14b27dcc54f097e 0x14742ad856d14be) (w 0x38b620d8e2c9fb7 0x29623a85890149 0x1c22169c2d3017d 0x29144934c07980e)) (q (w 0x400e7ba89189fd3 0x49a168c2d1051d 0x40546a550198006 0x341e68386f6a06b) (w 0x7c627181f11a7d 0x1acc35882b305a1 0x56c5d042d1869e 0x138e2b28be6869f)))) (q (q (q (w 0x24924f0c24113c1 0x18542fd4be786a2 0x3ec41f24d3f8ca2 0x2d5c1f44fb18e12) (w 0x305660a83e487d3 0x1b561128c930da9 0x304e6098d9f17f1 0x1b02649c4f71bc9)) (q (w 0x37c071853f0aae 0x3a607486c09b3f 0x15126f2c3d90a7d 0x92464c503b82b6) (w 0xb4a64cc7850ca2 0x1743a042d3899e 0x176a81ec061099f 0x27ec4f74db59b6a))) (q (q (w 0x246c2f086d0a07f 0x36322f0c91f124a 0x3ee436787070d3e 0x154c23d891f124a) (w 0x31c00c816e8d3f 0x52473f401980be 0x12f46ac900280bf 0x3ee434f8de30b2a)) (q (w 0x17842e886e10932 0x31e48f89251fd2 0x11ec2cacd590b29 0x1a7e24c85091ac6) (w 0x126423d84bd0b29 0x31c38c869e8b2b 0x1b847dc8f751232 0x174448f89251fd2))))))) (q (q (q (q (q (q (w 0x1b4c49240c78bc2 0x1544063853d08ae 0x3dd448c85951bc6 0x3fa437085e10ba2) (w 0x3ee424c891f124a 0x115e48f8924818f 0x234c7d245519fd2 0xece0a483b28bc3)) (q (w 0x178248cc7171f45 0xccc2a245e18e2e 0x349c2a143338d7e 0x378e03884609ac7) (w 0x2e7a717c5b71c5d 0x1c0c19c4b9f80fa 0x3dd60a78a829cff 0x1f5e34185c70fad))) (q (q (w 0x1124228803b0865 0x3a461098e908867 0x3e8e18881550675 0x3ee60398437202d) (w 0x14aa550c5111541 0xf642078461018e 0x10e455080451c62 0x223a063c511122a)) (q (w 0x1242a0488f8a22 0x200c40c4aa18a22 0x200e30c88e10ca2 0x2492820c5a50ef5) (w 0x23c2821c91f146a 0x1bb4328891d1dc2 0x137c2eb87f713e6 0xdc406390431246)))) (q (q (q (w 0x46c52f810b07ee 0x28ac6f281fb1c4a 0x16842a0851d0a6a 0x14447ed814f1742) (w 0x24947f48dc11236 0x28ae48f8be7121e 0x19e252fc1211ff5 0x37c1fb4de5856a)) (q (w 0x3f6e6ac8e351742 0x15627fdc0092031 0x1f3a018c52b0062 0x82c71f44cf899e) (w 0x31e45ab81b69c7f 0x15b42a841b785da 0x1b746c642ed9126 0x406620f8d048aa3))) (q (q (w 0x14ca48fc91f17cd 0x2454063840f14be 0x12ce259877a818f 0xf642ad80c705d9) (w 0x1b42063c5b71236 0x1cbc6ee82ed9bd6 0x3184540852b14be 0x15b444985110ab6)) (q (w 0x3c8a52fc5b71236 0xd9479283d30746 0x297c22b4f23841a 0x366e3898d9a94bf) (w 0x24948098a891246 0x31c52f89271fd2 0x16dc1ec891b041a 0x243c515886f0b42))))) (q (q (q (q (w 0x3f6c54040c7923e 0x31c1ecc51118c2 0x8ac2f340c78ab6 0x249626a8da8923f) (w 0x3b6a493c7131eb5 0x40f43e74a2b94de 0x29be51d8b6a94bf 0x2dae38786b9066d)) (q (w 0x227a058c4f90161 0x2cd2809c87b01f2 0x1d0259ac133026e 0x1d12821c133026e) (w 0x32a822c3a30742 0x32e2928523091a 0x411e49783711139 0x18363068a4d07e9))) (q (q (w 0x97c40ac7d51029 0x145c583460d8c1a 0x1ee45918b46960f 0x41260f9888c968f) (w 0x412e1848b711255 0x4136086811f1029 0x413e42c81f71185 0x2242828cfff0c11)) (q (w 0x414e47d890d1786 0x2e04295858f1ff5 0x15f47fd50558d7e 0x415e289852f0a56) (w 0x41662ba85811e8d 0x40a2549c30f1525 0x13dc23450298222 0x12243bd505b881e)))) (q (q (q (w 0xf4c1e686ed0576 0x3afa244cb4f19e2 0x8ac6794cf181f2 0x17642af823e99e7) (w 0x303211fcedf0baa 0x3dba75fc8e9087a 0x236a7b7c75705b2 0x78282ec5750b02)) (q (w 0x1c5c7f841e1831a 0x16f615085bc9fe3 0xd3a688c14f1a21 0x16c456e434f8b72) (w 0x17e2e1805e95bb 0x40a22e1c3ad154d 0x162c6eb4aa7823a 0x373e1198dce9baf))) (q (q (w 0x343a227c6dd089d 0x145c50144cd899a 0x324e3158c929407 0x351a687c5191ecd) (w 0xeb45a34d478b8e 0x164e2c98fbc875b 0x19822e6c5cd1a31 0x1405246618c86)) (q (w 0x2d1e0908f36814b 0x3a8a168cf8305a1 0x171c81f4d198296 0x165625f85949d47) (w 0xb1262bc21318ad 0x10ac3f242c58c56 0x6de11481b68857 0x2ed23f2c1f51fe5)))))) (q (q (q (q (q (w 0x2f48294285850a 0x2b567118ad4976b 0x24a0f8c06303e1 0xa140e4409383d6) (w 0xa1667687568393 0x10fa206c68d0819 0xd04506443f9d0a 0x1d5e0808aaa8d1b)) (q (w 0x2fa244cced0911 0xb1e06c80d1058e 0x28364bf861f1385 0x2aae46386171189) (w 0x185e4e186171371 0x33b64458bf110cd 0x2332742c61b1385 0x2bc279bc8c70c36))) (q (q (w 0x274a28fc36d0a3e 0xdbc6d34e859d0a 0x108401382829b4f 0x3cfc12886b309f6) (w 0x2bec7f182f70cce 0x2292210c71f0c26 0x20527b3c89b0c3e 0xa2462e4fbd800e)) (q (w 0x3fce2a486e898bb 0x26a27aec5b71eb9 0x1a2476d49a989b6 0x3482146c28b051a) (w 0x6ea690c00902aa 0x282a814c58b0726 0x53441a4a0b86ea 0x284058503f8286)))) (q (q (q (w 0x414e2db8e308163 0x3952404c72b1011 0x40f43c54e55821e 0x1b146df89c0a0bf) (w 0x13d421e5061932e 0x11c42f28e490a7a 0x16dc83050638d6e 0x179427d8e2ea0cb)) (q (w 0x41842c5847120ca 0x16d46a385e4a0cb 0x162c33a90651e6a 0x386279ac71520c2) (w 0xd0c5e14e198702 0x1cce3998a5aa0c3 0x17b27d0c2ff1f41 0x12642f650659a8e))) (q (q (w 0x1f432645e98bd2 0x117c24f842680fb 0x22640198460884f 0x192c317830915f2) (w 0x192e2c28dd08067 0x156244cccff1a4d 0xe6a0c7c18f0af2 0x365267fc5130aea)) (q (w 0x308e35f8c231cfe 0x1ffa73fc07f1d89 0x3b1666181190212 0x1d0a833c2570505) (w 0x30e41834743873a 0xfac1f382a5180e 0x171438543078762 0x7d47024c078dba))))) (q (q (q (q (w 0x412c762890c9873 0x3b1673289a1029e 0xc2408c81091775 0x41ae36189c2a0d3) (w 0x20a2747c14d1d1d 0x1bc2836c1430a32 0xcac19683610482 0xe2c0eb46f18ca2)) (q (w 0xad4254867883af 0x36402182d2856b 0x1c7c6a944a981aa 0x2b2e1178acaa0df) (w 0x334a622c7551889 0x31c48b5071841a 0x107429940c78aca 0x41ce5e08dc8922f))) (q (q (w 0x11a2178c2fd05e1 0x1fc6be42fd80fe 0x224c0a4845aa0eb 0x7ec103886f116a) (w 0x1b245f3890f041a 0x3fa222dcdc11236 0x31e6e0891b018e 0x1ecc4f987850509)) (q (w 0xdbc12482d90792 0x38745ae88010fee 0x137c58c86511afe 0x1b4c6d186131246) (w 0x3b8448e8a6b122a 0x243c7f48dc11236 0x4406386c917ce 0x131475f40c788b6)))) (q (q (q (w 0x23a44218c0d1de2 0x20540ae8dec850b 0x1afc1888da30da2 0x31e53580c7050a) (w 0xa162888fdb1a95 0x53c2a08c230da1 0x10e40418f1086df 0x31e06388f08107)) (q (w 0x1aec744802515ad 0x31e06390028793 0x116e10383711995 0x81c1b8856d1485) (w 0x239c3fb89a89087 0x13542168b6290df 0x1a2458f870e9127 0xd6467c8df6916b))) (q (q (w 0x15b464248e79fb2 0x5b409b80f491e3 0x11bc3e7903d02de 0x32b44d48925195e) (w 0x31e063845681eb 0x176a22bc15b1451 0x1454760490f8912 0x246e22e8536922b)) (q (w 0xc1a48ec07f20cd 0xc1e3918dab1826 0x114207ac1f501e9 0x161448f445180c2) (w 0x16fc10b8f4a923f 0x154623d85508b7f 0x31a3d4c4c90f51 0x16ec78e4923929a)))))))) (q (q (q (q (q (q (q (w 0x290e59180c69453 0x34b25b1c5011c95 0x344a2ddc5b10b76 0x159c4c84be78222) (w 0x2ae63958ab8990b 0x6de5ab81b70169 0x782665c355051d 0x78663c82f90752)) (q (w 0x32d267cc09901a5 0x238c0634cb58b8e 0x344e2b28bbe91c7 0x15426d5ced311f1) (w 0x43c40a4ded8b82 0x4044724e4b8242 0x282c41c8cf091cb 0x1cce3998daa9073))) (q (q (w 0x25ec484863b1be5 0x16cc0c747338e66 0x16ce0a98ba0831f 0x20546e88d811d99) (w 0x16ce2888a530b66 0x1b742e0819114f1 0x10de21b845e8323 0xa3c3dc8b1f06bd)) (q (w 0x31c1848f7494a7 0x36ae36189be9b03 0x3082399c73313a2 0x30dc40a83110a32) (w 0xb2e0a78e8f0596 0x2052610c9db018d 0x19e26f9c15d02aa 0x20ac48e90751cfe)))) (q (q (q (w 0x1cdc11083010c72 0x16dc7a14ebf8a02 0xcf43a18ec69d83 0x3e9a3a1c7b913b6) (w 0x35642ce4c15982a 0x13422efc5b50bbe 0x41ca268c4350b6a 0x16dc608870d0d72)) (q (w 0x3afe75f87370762 0x11c423d84350bbd 0x3c4636283968bbf 0xc9a17dc2fb1929) (w 0x11c4001863900fe 0x3afc2808dcd0826 0x17b42a785ee864f 0x39fc48e86789e3b))) (q (q (w 0x88418086391eb2 0x3afc1938dcd0e6e 0x1b1444f43278e66 0x113c7048824923b) (w 0xcf2227c7370762 0x1cca023c047008a 0xfdc22f444f889e 0x20960ae81550e5e)) (q (w 0x2c00683f508bd 0xdec4128edd1a4e 0x303476e8d269b9b 0x28140054e7f82aa) (w 0x328a501c15d1406 0x280c2808dcd1cfe 0x113e1938733089e 0xde417d88250e85))))) (q (q (q (q (w 0x140439b82210c72 0x55423943799206 0xde63618378904b 0x31a501c6c5132d) (w 0xde47884ca399d2 0xc9e3998327089e 0xc9c1bcc6c312e9 0x113e53b8c14864f)) (q (w 0x2c4611287211621 0x11ba60ac6e70ef5 0xd145614dcd8b4a 0x3afe762888a9587) (w 0x3d2e2b2856d1139 0x1e927acc15f11fd 0x3d643d2c3e514ee 0xec479c8c05187e))) (q (q (w 0x3d2c5794a778612 0x79c76281711a3a 0x173c03c88249e73 0x18ac15a867901a6) (w 0x8e428286b10d5e 0x74c35b85571e72 0x33a46388c5b0b42 0xd841848721129a)) (q (w 0x35a41c187b9070a 0xb34136826906ee 0x30fc53b8b23059e 0x1e9461f41d38612) (w 0xec43908c0504db 0xde4193873303a6 0x31c5c380c70612 0x349c2a241d38e66)))) (q (q (q (w 0x155e2bf8f4686ef 0x27aa286c50d07a5 0x204c43c45cf86c6 0x1c0638083388cf3) (w 0x1e964e98b331319 0x221a412c4c10a11 0x171440b47a58f4a 0x205e6e089ae8b8b)) (q (w 0x25361a08b951e49 0x6d67df81b50fa9 0x29de1b6820d1afd 0x1f5224ec49d1049) (w 0x17ba412cdd11caa 0x3bc5af44fd89fa 0x10044f38a6f0c02 0xc1e11683068c03))) (q (q (w 0x75a591cfd1113d 0x1d43ea41d78762 0x5ec0c086030282 0x1f5608b86038446) (w 0x1a0ccc1990361 0x3ad25afc5890af2 0x3ad47324a3d947a 0x1a41fc4b879fa2)) (q (w 0x245a034c17915fa 0x28ba0bcc0071d9a 0xd7460a491785c2 0x28be75d8a5c86bb) (w 0x6ea5cac14919ad 0x144c77341b98372 0xcae19580c6982b 0x316e47c840111f5)))))) (q (q (q (q (q (w 0xfda674c7111eb5 0x30626b4cb5f1f0a 0x3a6c8114ebb86e2 0x2432773c4f509d2) (w 0x1b42874f259ea2 0x3ce622f84650932 0x227a792cf2511e5 0x2aa7a8c93106e2)) (q (w 0x2ae06b80d1054e 0xa9e006800b1f79 0x23fa27ec22b09f9 0x10144ef4f599c56) (w 0x1806311860093bf 0x408a761cec310c1 0x3bc5974f758016 0x3e9e2a782a69f0b))) (q (q (w 0xa9a7dec3631629 0x2e827f4c57b0b1a 0x2ccc4c050038b42 0x419e27a82a6a047) (w 0x41ce0b680f32079 0x167283ad03d02d9 0x11c42f285ed044e 0x18546f4507788f6)) (q (w 0x41ee2c28e54a0f3 0x54e28c81530a7d 0x15c41ba8abd1415 0x11a428a8ee6957b) (w 0x41f620a8cff0736 0x31a83fc31517d1 0x162427e50819786 0xf761ee8c2f1e8e)))) (q (q (q (w 0x14b212ec2a904b9 0xc636c857b0062 0x2f44268b7d1a81 0xe161c280c689fb) (w 0x99236cc5c11e8d 0x11d47f54b7d8a22 0x16c62d88550985f 0x3ad26a0c22917f1)) (q (w 0x15ec6174eb59476 0x3fae7ff874e985f 0x27642ed50839fd2 0x27bc2638ae693b3) (w 0x10e46f14ae78b8e 0x347429589490932 0x298a6f1c40f0a22 0x10746825085822e))) (q (q (w 0xb4c06750878242 0x2eb68218baca113 0x2a0a845c3511bf5 0x2dbc0634a838622) (w 0x423635b852e96df 0x5ae03080fd02d5 0x39ca5cac4351729 0x1246dd4e73886a)) (q (w 0x1ea404f8bab019e 0x12267f984889757 0x1f5c4938d9b0db1 0x34c3148de4a11f) (w 0xbc617886b10d5e 0x38947798c0b0fa5 0x11476546298a22 0x290420786290a56))))) (q (q (q (q (w 0x36b42888cc11e8e 0x302e68580c68c53 0xdb4685c123018d 0x379647986e11e4a) (w 0x3b2e7408e231e8d 0x2ae21eec22b07b9 0x382c3844ab989f6 0x172c6294e0b8d0a)) (q (w 0x410c657907498a7 0x20747b78d991166 0x5c3d9877513e6 0x325c40087f70ff6) (w 0x2f447a84df0c3a 0x23cc1068903120a 0x3bce1a88565168a 0x184c4808c991edd))) (q (q (w 0x240c48286d3182e 0x2f400b8b371666 0x1fdc4f988010f66 0x15942ed87fb103a) (w 0x32661a888f3041a 0x242447d8ef311f2 0x1d627b7c90d146a 0x5bc06e80390026)) (q (w 0x1df455d819d02d2 0x1f8c5fb50918eea 0x224479288df2122 0x24342b280bd11ea) (w 0x4246479820d02c2 0x4134698815d1845 0xc2460b89010de2 0x3dbc27290910da2)))) (q (q (q (w 0x24244818ef311f2 0x24342b28b45146a 0x4022611c8fb06a2 0x7ec05e84810c06) (w 0x362a240c35111e6 0x14dc78d854300aa 0x18142404603829e 0x1afc6ee836d176a)) (q (w 0x276c19c833d018e 0x53c30185a10e06 0x23ec2b2835111e6 0x4202240c86d121a) (w 0x30dc0be8a8d0232 0x2f421e87d3173e 0x2dec4218a8c8c07 0x3b640a2817f2012))) (q (q (w 0x23cc05e860314aa 0x172c0a4854306a2 0x12044598a010a32 0x23ec48484710da2) (w 0x308c436890d146a 0x181637880c68c07 0x23e45dc84df1491 0x378c2d0856d040e)) (q (w 0x252408b8e351122 0x174447980bd14d2 0x147451a890908ea 0x14447128de501de) (w 0x11d6486860306a2 0x23e478584df0f31 0xd44479820d017a 0x1d3c2c78bae8de3))))))) (q (q (q (q (q (q (w 0x11c405e86f1081e 0x14447128de501de 0xe7c60146f186a2 0xd4447980bd079a) (w 0x23e421c86288f33 0x1e643d887fd1632 0x48c5c888910ada 0x21b410686f1018e)) (q (w 0x14447128de508ea 0x243451a89090c06 0x240c1d5835111e6 0x11d681e8ba68247) (w 0x4d477e80130e81 0x5bc4c58abb0276 0x1db43fb875102d2 0x4e07c874d1772))) (q (q (w 0x1b6208ac115018d 0x2524718814d1c46 0x3d1a09ac8fb0a22 0x38ca09dc05f172a) (w 0x5347408f470b8e 0x31c08c81090fa6 0x23f409a85651676 0x23cc48680bd1baa)) (q (w 0x4d6077812306a2 0x1c6447c8ef31211 0x388c2a189fb1a4e 0x3a047a385c70996) (w 0x180c0988b8c8c07 0xd44479820d017a 0x21b40778123121a 0x71449046d9826a)))) (q (q (q (w 0xf4c0ce82dd0746 0x1d44484845306ca 0x2ee46e387ab0fee 0x151c2e08f0b0e9a) (w 0x22442cd8f790ab6 0x1f4c063812118c2 0x23d406f815d1722 0x3bc2e88905017a)) (q (w 0x379428888f3041a 0x21b422b88b306a2 0x4d436c88fb0246 0x23ec2888ecb121a) (w 0x78a09ac1230db2 0x37ba0d0c1e50342 0x349c66b4135826a 0x6b236cce951e8e))) (q (q (w 0x2b52378c4dd0caa 0x52409d88eb00d2 0x22cc448884d10da 0x7ec103820f041a) (w 0x1a61a888f303ce 0x2bd209dc2191589 0x13840bd82111e4a 0x38cc3e9813b109a)) (q (w 0x5247a388eb0b92 0x24342b2835100be 0x23e4091813500d2 0x132c2e389fa80bf) (w 0x24247a384811c46 0x53c0918a351d02 0x23ec0b0805f1166 0x4ee51a890880bf))))) (q (q (q (q (w 0x17c43688fb1de6 0x1b6202fc90d11f2 0x349c1b745c982b6 0xdbc2408dec86df) (w 0x48c2e488b310da 0xdbe02f8dc71212 0xc246f9825f1a35 0x33047a386dd15f2)) (q (w 0xca240c351168a 0x14e464c8df309a6 0xdbc5a286030902 0x159402f8dc71212) (w 0x4d41a8890d11f6 0x3a43e940338246 0x3d1c21c86dd1d02 0x330420b86290be2))) (q (q (w 0x74202fc5111d5a 0x2d82074c47b0b82 0x242447b8c9709be 0x74647c835111e6) (w 0x1f4c0a1886d1bbe 0x1b7c3834285850a 0x74427e871905e2 0x4c42e8859500d2)) (q (w 0x186401384c9098e 0x10a4142841f1202 0x171c28889ef00a6 0x156c0748f4711ba) (w 0x23e448183fd1502 0x4d40198be300be 0x200c09d40698246 0x1a44368a1d109a)))) (q (q (q (w 0x1324142841f1202 0x171c2ca80530852 0x3d1c68e88dd13de 0x243402f88f901d2) (w 0x17441a888f31206 0x2f8c1fe85110246 0x4d40198a810ab6 0x17e18680c68067)) (q (w 0xeaa034c55f15e5 0x301a091c9030066 0x3e414941358786 0x1b0c4c3413b83fe) (w 0x373c3918d4683a3 0xbc65c18e04850b 0xc3607280df1051 0xa1a1b7c6331215))) (q (q (w 0x3da416c834d0382 0x1ecc59b8be5079a 0x7fc3be819d0eea 0x1df40cf448186e2) (w 0x31a27ec5711c4e 0x934063438f871e 0xca619480c6849b 0x31a196c32d018d)) (q (w 0xe0c063425984b2 0x47608e80c68707 0x31a197c32f018d 0xc4c093453993ba) (w 0x47e08f80c6824f 0x31a086c10d018d 0x44406341098212 0x46608c80c68223)))))) (q (q (q (q (q (w 0x31a092c125018d 0xc24063425384a6 0xc2e18580c68613 0x31a12ac255018d) (w 0xc4c130425f84be 0xe4e1c980c684c3 0x31a1c8c391018d 0xc4c5a245c99682)) (q (w 0xdf61be80c68c07 0x31a36ccaf9018d 0x310406346df98e2 0x210e64680c68f33) (w 0x31a47bcc47018d 0xdfc063492196e2 0x252663180c686ff 0x31a4c5cc1f018d))) (q (q (w 0x319406349db98de 0x27ee61280c693bb 0xe72500cc49018d 0x2554063439d8626) (w 0x287665280c692ab 0x31a524cd2b018d 0x281c0634a69951e 0x2a366a780c6940f)) (q (w 0x31a547cd77018d 0x30d40634ac59806 0x2be66cc80c695ab 0x31a076c0ed018d) (w 0x23540634b41979a 0x25764ae80c691ab 0x31a5a2c3131d11 0x10940634b619af6)))) (q (q (q (w 0x2dc673380c6884b 0x4b25c6cd79018d 0xc4c095412d8626 0x1f463e880c68257) (w 0x3bea5c8ceb3018d 0x319c0634baf8626 0x2f3674380c6976b 0x31a601c3131ea5)) (q (w 0x2984063415f82be 0x2ca61898b2894c3 0x31a60fcf65018d 0xc4c7aa4a1f943e) (w 0x29ce53980c69847 0x31a612cf61018d 0x3bfc0634a7b94f6 0x31066a680c6986b))) (q (q (w 0x31a3c3c3130f0d 0xb140634c479f5e 0x31261898fd8858b 0x31a631c3131f75) (w 0xc4c54242c38586 0x31961899014950b 0x31a1ccc3130731 0x330c06349f793ee)) (q (w 0x1fc63f880c698cf 0x31a637cd89018d 0xc4c0154a7594ea 0x31c618990348057) (w 0x31a602cc05018d 0xc4c82a43ad875a 0x326682580c6991b 0x415a306c60d018d))))) (q (q (q (q (w 0x2a9c0634ca58626 0x330e82680c6954f 0x31a66bc3131ff5 0x40a40634c5f98be) (w 0x239e18988e69a57 0x31a6a6cec5018d 0xc4c1e44d4f9ad6 0x35ae75380c68793)) (q (w 0x31a6bbd069018d 0x3afc0634d799e26 0x313662680c69af7 0x35725f3cbe7018d) (w 0x180406343138626 0x31e65e80c68c03 0x207a5edc64f17b5 0x2fba65ec15702a2))) (q (q (w 0x18c6784bef81de 0x15f42c782a699e3 0x2c0038fe49abb 0x1b448889669b13) (w 0x362e1b78ae89223 0x360c4cf4d998d76 0x379633d8eda9bc7 0x34fa274c4e920cd)) (q (w 0xb04340877b080a 0x39c02888148583 0xc2461083370a72 0x2f04344405194f6) (w 0x8241708b209c67 0x1e0c0c2873a8413 0x399e11688ac9c6b 0x17b4625855109d1)))) (q (q (q (w 0x1aec7094c4b8b6e 0x11a40248b8d0c1a 0x345a306cc6f08be 0xd429781d983b2) (w 0x31bc4b3825f024a 0x37c7188bfa84bf 0x16dc2888f1918ee 0x15a43784bfb9c1e)) (q (w 0x153c24c88da98ef 0x3a1e6e88ffc9a2f 0x10d42888d170a55 0x14446604e8988ca) (w 0x335c01183f69d2b 0x394428a8ee708be 0x33fc1cd841520fa 0xbf620b82fc9ca3))) (q (q (w 0x11ca753c5b720dd 0x3bc2759cdd1021e 0x1cf44194ebf8b6e 0x3c5c75388149d8b) (w 0x3a9e75f85111a62 0x31926c8cd911481 0x9940064ebf98c2 0x3a9c2c085750a22)) (q (w 0x144413282a69d97 0x99675385810aea 0xfd422f863920b1 0x2df4005800707ee) (w 0x160476582650a02 0x349a132cea70aea 0x3b421fac5770b0e 0xf6c3874575842e))))))))) (q (q (q (q (q (q (q (q (w 0x170438343db8e0e 0x115429e4b7d8dba 0x3c6471e8f1488ab 0x1f3a404c2651012) (w 0x3f40b187411dbe 0x38f67e88e6482c7 0x4192732c14f1931 0x24744564ea78b6e)) (q (w 0x53c5418966923b 0x242c1358e609d97 0x6ea765c14f1d96 0x170c48541998332) (w 0x53c61b41bb9d8e 0x1c5c0eb4ecb9d96 0x75c68989d483af 0x138411288ad03ce))) (q (q (w 0x8cc4d6822f10c6 0x267c0a78ecb0376 0x126451241bb9b06 0x36ca0ebc5b71b9e) (w 0xd6e1ad85450292 0x1044332862b0c11 0x2afe55f8f4c944b 0x1ba45d484930cb9)) (q (w 0x954308465d86da 0xbbc1f24d838c66 0x40ac23442ef8e42 0x37044cf4db38c56) (w 0x2c1630e8b049b9f 0x3c240c0811b103d 0x5160408219028a 0x8664cf8a6b12dd)))) (q (q (q (w 0x2c1240fcda3133d 0xd947944da38aca 0x175c0ce85a50632 0x227c460820717fe) (w 0x19fc33e87d5028a 0x2384348824510ae 0x201440e87fd0bfa 0x20f441f87b30efa)) (q (w 0x1bb41ff88411076 0x18644a589991bd2 0x260426f865106da 0x24c440f899d1b46) (w 0x264c10c8ee1132a 0x5164cf89971b9e 0x227c3ea8c8f10ad 0x368c4c081450ada))) (q (q (w 0x264c1b6881f133a 0x265430c89311b9e 0x267c4cb82191dc2 0x86652289a0828b) (w 0x2bd20a2c99f028a 0x3444538431986da 0x175e1848119189a 0x175c4aa8d111931)) (q (w 0x23f44cf8351028a 0x2cec28f8d74828b 0xe5c0a2451f8aca 0x267c76988fc8baf) (w 0x207e4ce89311e22 0x376a538c1171c25 0x397420a84690c5e 0x31362888e8d173e))))) (q (q (q (q (w 0x242a647c4990b35 0xdd43a64d118c5e 0x126c25e8f749b47 0x10543198a3f08ca) (w 0x3a345cf85130d76 0x305c6ed4a3f989a 0xa9a51fc511147e 0x33fc2c08e9b1976)) (q (w 0x2054038839b082a 0x313651f8b1b1d1a 0x11847f4854f191d 0x53421c8e730a86) (w 0x31347888cbb80e2 0xe6c58d8e8d102a 0x373e20a8a3f14e2 0x29ac739c7390aa1))) (q (q (w 0x14c287854f1596 0x11947bc8499191e 0x1c43198b011cba 0x3a3440a8c4d1976) (w 0x28fc538839b1636 0x2b2c7394b01882a 0x143c153854f182e 0x313425e80531fd2)) (q (w 0x126458d8e8d102a 0x1192626ca3f0736 0x373c0388c4d1a22 0x28fc58d8e8d102a) (w 0x11a2626cb01082a 0x373c5808c4d1a22 0x1054746881500e2 0xfda580ca3f1636)))) (q (q (q (w 0x3136234845f00e2 0xfec23280871509 0x23dc74683f712ce 0x18ac51f8b1b082a) (w 0x18ac3694a859602 0x242a688cb011977 0x119421c8d11019a 0x31342808a8500e2)) (q (w 0x3a3451f8b1b0c56 0x3c42066cb01082a 0x2c0431584650872 0x1c6066841500e2) (w 0x11942cd80870f0d 0x1c41fb847f07f6 0x18ac62684990a02 0x29c41cd8b1b1602))) (q (q (w 0x10547468a3f11ee 0x3f9c331905080e3 0x1a9438340cd8b36 0x9c419d439b8d36) (w 0x3194071839b0db6 0x384c01181270112 0x334289854f0aa6 0x1264280850509d6)) (q (w 0x1c420a846508be 0x3de422040e38c56 0x154e36188a48737 0x1e1e0388ac31ee1) (w 0x1054708900d0199 0x98247bc95b0c56 0x324c17d802f0602 0x41aa4adc62b1f1a)))))) (q (q (q (q (q (w 0x17442a9878711ee 0x160c75847879e22 0x28fc1cd80e2947f 0x794460439b8f0e) (w 0x26641e6839f166a 0x1cdc5b14a719296 0x23c5388931150b 0x7f40b2819f0122)) (q (w 0x215c72b80e101be 0x23f417e808507ee 0x1d343b987510f56 0xdd426284c91772) (w 0x404c44f89a11a5a 0x14043158071082a 0xd1443a805919fe 0x384c0118088811f))) (q (q (w 0x2a142f683c9046a 0x18ac03884151b86 0x22639b88750a02 0x28fc2ad86c5011d) (w 0x38c1cd85810f0e 0x8c1e48e12811f 0x2b62048c41500fe 0xb5c1e68093073e)) (q (w 0x2144228ed70406 0x1d343a887ab10da 0x2244388c491772 0x12ac26284c906ea) (w 0x222c441886701de 0x38406f800d04de 0x2441fb808f1cae 0xe6c43a8cff0b02)))) (q (q (q (w 0x156c3158071147e 0x982047c78701c6 0x99456042d784f2 0x2df2047c787011e) (w 0x11a4308869b0d4a 0x1054011802f1b66 0xfda17ecead0c56 0x24aa17ec2fd1de2)) (q (w 0x256a1cdc0bd1e7e 0x7040b243c98e42 0x24fc3b9819d1226 0x1e6c1e4879f0ef2) (w 0x172c467839b064a 0x3bc2ad82011b8e 0x90451286bd1d5a 0x11a402c859b1f1a))) (q (q (w 0x99447b854f191e 0x26b41ba84150c56 0x32ec44489d5115a 0x99447b82fd0a76) (w 0x59604780e300e2 0x1ab4420864f1e99 0x98419282790f42 0x2241519001127e)) (q (w 0x11640488f79098e 0x18ac20a8f910882 0x22240b280e30ab6 0x275412088ad00e2) (w 0xb5c35641c1811e 0xbc2638f910546 0x3a0c33183a51a92 0x18ac20a81c1201a))))) (q (q (q (q (w 0xbe0b2808f01c6 0x1ac432782d51641 0x400449f81ff0e3e 0x11647bc84c70112) (w 0x18447c8844113aa 0x2224456802f1552 0x38c3158071082a 0x1aa2017c165011e)) (q (w 0x2fcc7bc86630e4a 0x3e442208459098e 0x10540718165005e 0x21d42cd402f8c56) (w 0xc4c35d8073144a 0x335c6528e131d06 0x1c420a802f0006 0x3fd4093402f8c56))) (q (q (w 0x14ac29986bb0a2a 0x18ac0388415005e 0x1cc722800a805f 0x144c5a283f9144a) (w 0x14ac4e58e550d76 0x226017862b082a 0x2d141fc84eb1f71 0x18ac20a85151eea)) (q (w 0x2c2758436811f 0x1a9452d896281c7 0xfdc1fd845f0c12 0x38c0478e13021e) (w 0xbc044858f0afa 0x36ca047c4150c56 0x2242be808f0122 0xbe3158415005e)))) (q (q (q (w 0x3dd40718c4708f1 0x298c7098c150d76 0xbc637862b1a16 0x14040664089882a) (w 0x11e41fc845f0a56 0x31bc31583f708e6 0x23e0448415005e 0x24607184f71d31)) (q (w 0x33662386bb140d 0x33420a8091011d 0x2eea047c62b005e 0x31bc31580cd0d7a) (w 0x2162048c415005e 0x79c0ee8ef7108e 0x1dd46c288fe81c7 0x134c43680e302de))) (q (q (w 0x1cc0228043017a 0x1c4048846500b2 0x384c0778cff0112 0x14ac2aa854f0ab6) (w 0x11fc74c85050a26 0xbc63780cd011e 0x1192021c4150c56 0x296c6ed84391db2)) (q (w 0x2b5c30482550d4a 0x14ac2a78e990086 0x334047851308fe 0x18ac20a802f18de) (w 0x14542898f74805f 0x22602983c48087 0x207a047c05f0d81 0x1a0c3d340918d8a))))))) (q (q (q (q (q (q (w 0x242c0398a60819b 0x1f44088896681c7 0x3bc36c4165884a 0x13a42df41c182ce) (w 0x26b445688cf19fe 0x24fc10681ff03e6 0x7760388889005e 0x41ec4b3836f1d31)) (q (w 0x33fc27484150c96 0x259a130c02f135a 0x38e038812701c6 0x38c00184411e09) (w 0x14ac29984f10a2a 0x13a413281e7082a 0x77401789ad19fe 0x7f443181e9119e))) (q (q (w 0x1c44448261115a 0x384c01581d881c7 0x97c0d780d105fe 0x105400180790042) (w 0x7741e38a1503ce 0x2dc0178cff09d2 0x218c4d680e320ba 0x22b40f488cf03fa)) (q (w 0xae038888904c2 0x1b440a8bc51cad 0x302405b802b0156 0x218c071858120ba) (w 0x22b40f481fd119e 0x26b467f84e904c2 0x79c0388889005e 0x2ae0878e568057)))) (q (q (q (w 0x784262891108c1 0x38e27680b718b2 0x14ac41280b10085 0x105405580e31aba) (w 0x7740f3802f13a2 0x7d4467820b10c6 0x22240158201115a 0x3ab46f1402b80e2)) (q (w 0x30c2055c10f0087 0x10e05580430242 0x2ae5e884e50fc9 0x234c058ceab03c9) (w 0x2f4459285a11a86 0x319407080ab119e 0x1dd44008023024e 0x5bc3b68da313aa))) (q (q (w 0x22b407c80590056 0x222401789d10086 0x156c48a40ab80e2 0x1cc03f8bc7102a) (w 0x1c4444908b17a2 0x2004055802f13a2 0x164015816f0eea 0x222402188ad01f2)) (q (w 0x39345e840ab80e2 0x1ec4055893f06d6 0xac07c816f0ee6 0x222402188ad00b2) (w 0x2ae01789d100e2 0x2ac485807302c9 0x2e847118fa68157 0x39e401786db094a))))) (q (q (q (q (w 0x9c47d140e18a22 0x242c61880df01c2 0x2ac4cf8ead0046 0x3860118c308157) (w 0x38b46e28d991c25 0x26b4017841501c2 0x16441c40e18156 0x225c4ea80711112)) (q (w 0x31bc02188ad0a2a 0x2ac4d6841501c2 0xec47eb40ab97a2 0x37c2c0858315d2) (w 0x30c48008e511cae 0x2f4319807f0c1a 0xbc20a8cff09d2 0x2ac02180711112))) (q (q (w 0x1104287845e81c3 0x37c05e8ba1010a 0x12479c40e38012 0xdbc01180e312ce) (w 0x14ac2cd8f790a9e 0xbc20a86bb1c26 0x362c07080ab0086 0x3e7a024c02f082a)) (q (w 0x2f437986ef04f2 0x1454637852b2002 0x182401282af1862 0x222420a836f15ae) (w 0xada070c0ab00e2 0x309c13882730ce2 0x2a42e1833b1c76 0x37c80080bd010a)))) (q (q (q (w 0x384c0118c3118de 0x12407086bd0d76 0x10c0388889082a 0x94476340438156) (w 0x129431986110b86 0x37c2959001017a 0x105428a8c6f1cae 0x2f2024c0711112)) (q (w 0x10c0248c3100fe 0x37cc61040438156 0x2d8408888148093 0x2eea054c02f1d5a) (w 0x2ae00480030612 0x10540558b8d0a65 0xb0c24d86468157 0x242c01784151b06))) (q (q (w 0x10c20a836f08c6 0xdbc23240ab8156 0xb0c252864681c3 0x2ac48586331b06) (w 0x2ae021802f082a 0x33fc274836f08d1 0x10c0178415135a 0x1ce412b8fa081c7)) (q (w 0x2e84287855118ca 0x11a47448499191e 0xbc03884151d5a 0x17447bc80ab0086) (w 0x4a0b2c63301c6 0x5944cf40138de2 0xbc4e8890b0026 0x2724038888912ca)))))) (q (q (q (q (q (w 0x275407180ab0056 0x1a22009c19b0ab6 0x2ba435e87a718e6 0xae1d884991a2e) (w 0x110402980551cc1 0x18cc0b2802b202e 0x3de40099001017a 0x222401784150336)) (q (w 0x1744055804300e2 0x3a546f1401381c6 0x4c015c8ad1aba 0xdd40154013805e) (w 0x2ac4ea802f0026 0x4c73c8de28027 0xe9421a80e08027 0x4c02184151cf2))) (q (q (w 0x1c7c70440139bc6 0x10e27089f88057 0xdb41e982991751 0x1560ac8e4080a7) (w 0x1c63658d151a19 0x38684787d71fd9 0x420a071d08b11e5 0x3a4513864115ce)) (q (w 0x242c28880e10e22 0x1b3461740e19bf2 0x39a431487111a4e 0x14446fc890b149e) (w 0x370447f40e181c2 0x37e448580e10066 0x1792019c9030756 0x19bc7a340e189d2)))) (q (q (q (w 0x96c50785c70b82 0x1b0c485812319d2 0x36348318f4682b3 0x284c6f685e51a8e) (w 0x1b0c48541658b6e 0x6ba0b2c165035f 0x56447f81650e36 0x5960808fc282b3)) (q (w 0x27aa0ecc36d1e61 0x77641887a106da 0xf5a0f0c4d70d21 0x1adc29e85e520c6) (w 0x96e0e48f2283d3 0x5666f781591205 0x37547a38ea711f9 0x284c38d85e90aa2))) (q (q (w 0x9862408e2684bf 0x9c60ac85dd0da1 0x9c412f85e30da1 0xdc4598425f82b2) (w 0x156c01988fb1122 0x237a138c0e302b2 0x2f0c13880ef1cca 0x1b1447e8891017a)) (q (w 0xcc47d825f1216 0x25140f38ea684e3 0x2c7438a839f15f6 0x3d1c36288fd017a) (w 0x24340ac85870aee 0x9ce12f890b04e2 0x1c5437b8671096d 0x1b1447e8b1d0dae))))) (q (q (q (q (w 0x422c479827306c2 0x97c4858271121a 0x3a9c38d8dfa84bf 0x5642c485791e8e) (w 0x97c6ea88fd044e 0x14640aa854484e3 0x16d421d8d9284e7 0x16242bc8f471bde)) (q (w 0x2d043e9427982b2 0x37bc2da83091de2 0x9c4436860304f2 0x156c01988fb078e) (w 0x15e47a3858b121a 0x38c0ac825f0b12 0x1b840918dfa81c7 0x2fb2071c0e311fe))) (q (q (w 0x38e071890d1bf2 0x12220acc39f19cd 0x1b3212fc4af06da 0x37e448581230e22) (w 0x18bc7ac427181c6 0x38c1388df91216 0x1f483687d281c7 0x89c7478227029e)) (q (w 0x15941b68af080fb 0x2a64705838084e3 0x48a13cc4f70cd2 0x23fc6fd8299948a) (w 0x39a4091407d80fa 0x3a8a161cdf91216 0x3d1c16bcd270d06 0x1c7c2f285890af2)))) (q (q (q (w 0xb0c47f85010b6e 0xbf63648dd88587 0x15e469384270c7e 0xb0c07180330b12) (w 0x12c416086928627 0xd941e88da71152 0x1ecc4f389f3103a 0x1b2c4188827105a)) (q (w 0x242c45986510c42 0x40240f38217121a 0x179c38a871b109a 0x241418985e51276) (w 0xcc47d88f5017a 0x1f443680e31202 0x422c47982c31212 0x206c485407d8b6e))) (q (q (w 0x185438d86510d32 0x2b744818551121a 0x134c28184e92012 0x240405e85b700fa) (w 0x23cc161890901c6 0xa6447f407da116 0x1bea03ecdfb00fa 0xcc47d8393164e)) (q (w 0x28ec071890111f2 0x271c02180648533 0x2bb439f87cf0eb6 0x2044537810101ee) (w 0x10e3298a3b0c46 0x31d458e8f8b0df9 0x10a032c58b0e2a 0x188c26f84490076)))))))) (q (q (q (q (q (q (q (w 0x10e0828ccc8077 0x19447f8c9d0076 0x194448686d70532 0x316c47a89050c9e) (w 0x1f1c41388310f42 0x23ec365882f0ffa 0x23e431180bd0066 0x23cc071890100fa)) (q (w 0x209c4f385fb2116 0xcc62d80bd0d96 0x240403e88f90c46 0x1c6c1ee406581c6) (w 0x1c9c4868803109a 0x24040198c5b11f2 0x38c34586411206 0x242c1a888f300fa))) (q (q (w 0x289c09140f780ca 0x242c32080f711fe 0x38c03e868b00ca 0x349454c855680cb) (w 0x48c3eb80f79f66 0x41603289090e32 0x24243eb871301ed 0x35d448640f780ca)) (q (w 0x3f54365882701ee 0x316c05e81051216 0x23ec03e80e31202 0x1cc4368407d8066) (w 0x23fc032890901ef 0x19648181af00fa 0x37ba03ec6e30a51 0xf54674406580ca)))) (q (q (q (w 0x16843888ded1b1e 0x375447e80650066 0x41617e88ff0246 0x2f42ea8a2315a9) (w 0x23ec2b3812301c6 0xd4447982070066 0x23fc08280651122 0x81c5b6403385fa)) (q (w 0x378409140658ace 0x37ec01982fd11fe 0x1c5456e80e08067 0x161c54b40bd8b6e) (w 0x38e173803281c3 0xcba082c5af11b5 0x19bc153412384a6 0xa666a88032835f))) (q (q (w 0x1b5c5cd8baf0df1 0x12dc3438b9a8583 0x18644f642c39d3e 0x1be2173c1ab0802) (w 0xcda17ec6f71962 0xca189c30914f6 0x8c5f1425184a2 0xdbe3168032864b)) (q (w 0xca1c9c36d18f9 0x2494820439b984a 0x1864298423f847e 0x3d2c64288ae874b) (w 0xf163d2893c8757 0x81627282050bb5 0x165a1e4c0810065 0xca1eac47108f6))))) (q (q (q (q (w 0x1ecc48743d78c72 0x1ff441389f31062 0x94c01943dd905e 0xa0e141803284a7) (w 0xca091c1230065 0x1bc01943f7849a 0xca1fcc17f00df 0x95401943fb8c62)) (q (w 0x65e0cb8a5284ab 0x1056084805f0659 0x175a212cb7b1d85 0x138457a44379b02) (w 0x11260a789dc8883 0x11660a1814d12cd 0xca185c30b06bd 0x464091427b84f6))) (q (q (w 0x26a43f785d48247 0x118e35c832a86bf 0x2c12232cee10065 0x7ac42c44898ae2) (w 0x7ae42388c31142 0xca258c013136d 0x19e44c7415f82be 0x290c63980328993)) (q (w 0x10da275c30914d2 0x3ac01944f18d8e 0x13c44c34437886e 0x10de275811d086e) (w 0xca275c14311d5 0x31b437a44f194d6 0x144e31d80328a1f 0x14561ba856d0dd9)))) (q (q (q (w 0x1cf40a68ddd1cc1 0x9fc019414d9e1a 0x16342bd800a84ff 0x154612685c88a63) (w 0x349a2aac14f13b5 0x10e42888e110062 0x155e3358e1a8063 0x153e2a784a51a59)) (q (w 0x16062b6820115e9 0x165e30e86271381 0xc2419b826906f9 0x26403a80ce8b7f) (w 0x52c0a082cd1176 0x12dc2df8c33066e 0xcac4908c9906fa 0x210c61a8849022a))) (q (q (w 0x9458540758612 0x24844198a1f0132 0xcdc60f81510db2 0xf0c1848ac51842) (w 0x1d456d88451f9e 0x79c10381fb041e 0x4563e8803280eb 0xc245b78c5d1b91)) (q (w 0x22040ad87e8859b 0x6622e1c3c31842 0xa2c1c7809f1daa 0x20cc073830a8333) (w 0x66429c8463051e 0xc4c61085bf04d2 0x39e4338c1f14f6 0x12dc17a824d1549)))))) (q (q (q (q (q (w 0x39c135806b066e 0x7b40fb88450066 0x79c18485c310d2 0x3ac787889e81cf) (w 0x3c3c460430b913a 0xc2c0f688bf01d6 0xa24126895d1882 0x3ae04081e70612)) (q (w 0x11e4181804d17b1 0x2060408815106a 0x204126c11912a9 0x12dc4ed83370282) (w 0x210c03a830901d6 0x22ea040c0e718ce 0x3262075c85103ee 0x3ac0fbc1410212))) (q (q (w 0x2046338843049a 0x1b14467408181ce 0x206040803281cf 0x7cc44683c31841) (w 0x22ea075c08103fe 0x29ec1358259021a 0x308451c833b13b6 0x7cc18480eb0066)) (q (w 0x16fc29c40eb8102 0x230c53e83c311fe 0x154450f424d9142 0xc242df833704d2) (w 0x39a185c0330786 0x27f2073c8c11b82 0x47c2db893b01d2 0x183c46243138132)))) (q (q (q (w 0x1e9c45e8025160a 0x1a1c268900701a2 0xac46685b70172 0xc140104025896e) (w 0x6c4387805105a6 0x19dc012837d163e 0x15e45af8ea10056 0x12dc46883130ab6)) (q (w 0x2640cc80a51a56 0x57445f88bb023e 0x39c60585b702aa 0x9341858353118e) (w 0x8340f981ff01d6 0x861e381e70102 0x2474715851b0599 0x45444f83c7113a))) (q (q (w 0x56c0ab8151001e 0x8444683c31762 0x7cc0ff80eb049a 0x21a2007c081041a) (w 0x219a010c1ff03da 0x21f2010c0212092 0x9656d88c303e6 0x2232028c14f02b6)) (q (w 0x21f2040c20703f6 0x413a052cfcf1f6a 0x23a401940e79cee 0x4561e4817681d7) (w 0x2222075c30901d5 0xca0a8c8cf03e6 0x9ac019417792aa 0x22b40ff88888333))))) (q (q (q (q (w 0x7fe1fb85c88363 0x3e942a7424d86fe 0x34943898a1d14a2 0x1cac070426b896e) (w 0xb3636b8cbe81c3 0xc162e085c7054d 0x3c7c3bd8ca71b51 0x1dea185c1fb06d2)) (q (w 0x13741d087fd195a 0x36d44a2882f09b2 0xb7416c81fb0d96 0xd4e1118afc8627) (w 0x1a2268c71f1ca5 0x18dc019451b9fe6 0x155c3dc869c8a73 0x39a44b1454f8dae))) (q (q (w 0x11e43f587ff102a 0x1d5a239c47f08e6 0x347ba44798802 0x13a628084e888ff) (w 0x16c22a8c5b70b75 0x56c65e45578e36 0x12fe25f8d168b63 0x5e22ddc71f1451)) (q (w 0xed417741798242 0xb1601782c485df 0x24621dac2291825 0x146469045bf8dae) (w 0x177638f8ec08b87 0x22122f1c6450d01 0x3946cf45e78c86 0xfc61f88c4481cb)))) (q (q (q (w 0x239a0dac2130369 0xdb43a645e982c2 0x6de10f81b68c07 0x103210fc4e5122d) (w 0x8344a6440d8caa 0x3fe07f8f868c1b 0x118a104c3410411 0x118e35c89211996)) (q (w 0xca179c2f30065 0xbdc01942f585ea 0x93e127803285ef 0xca17fc2ff0065) (w 0x18cc01943018602 0xc0e18180328c1f 0xca175c2eb0065 0x9d401942e985d2))) (q (q (w 0x216042803284eb 0xca043c0870065 0x1dc019407b80f6 0x1ae035803280ef) (w 0xca039c0730065 0x9a4019427784ee 0x95e12b803284d3 0xca03fc07f0065)) (q (w 0xa04019427d84fa 0xa062af8ca88067 0x40f2310c3010065 0x36bc66946298266) (w 0x6643f9462b8aca 0x5d60ba82828c5b 0xcda227c3b1089d 0x28d44b3462f98fe))))))) (q (q (q (q (q (q (w 0x3cba318c8151cb6 0x40420083a500fa 0x205203ec9e71476 0x9a45ab43a5946a) (w 0xebc19e83e30c67 0x10fc6ac463782b6 0x259a21fc2650b6e 0x3fcc1ee4639874a)) (q (w 0x176c257882713e6 0x18c231dc82f0ffa 0x15a31fc07b1f46 0x1ffc28b847f0166) (w 0x15e67582730a8a 0x26c17a807701b1 0x11fe0cc86308167 0x19064568f771855))) (q (q (w 0xa3a321c351126d 0x25f2175c2f705d6 0x191623d84711ac6 0x1ad435b87a906b5) (w 0x171457781e303be 0xd6e10881490b96 0x10e4323c1991c05 0x21c0a7817d1dca)) (q (w 0x192e26c89a68873 0x194e12b84191efd 0x195604383d708cd 0x19be2b8840117d5) (w 0x3a1a082c5b50209 0x14442c88a8b1a62 0x176415e84b28d03 0x7360e68cad172e)))) (q (q (q (w 0x3d7a15ec7132009 0x1dfc2ec81cd09b2 0x1dd44008cad0ed6 0x263a0e6c1f502d2) (w 0x12ce2388d3b210e 0x1a4e332841b0c21 0xc0439b836f0d65 0x218c8088bfc8d37)) (q (w 0x199434d469d92fa 0x19f40f0469b89f6 0x1a960cc833683c3 0x18c2354c07b1679) (w 0x1ab6784817f0296 0x1ac6356806f0c61 0x18c2366c01d0495 0x43c31846db820e))) (q (q (w 0x1b8e037814c821f 0x1bbe0cc815d0679 0x14445208e23206d 0xda61b483ca8de3) (w 0x1b6a1e5c3c902fd 0x53c0bf817b1d2e 0x42c31846db986e 0x34c408785328217)) (q (w 0x3cc190410f8a22 0x1bce7668dd08643 0x1bcc6d6857d0321 0x50431841919d2a) (w 0x21c0be457d8296 0x1a845be46f9829e 0x38e417646a18d4e 0x1a9e0a785370a82))))) (q (q (q (q (w 0xd0450446fb9c46 0x1c641a889328e33 0x26ac69f880b0f42 0x21f44d286d30a72) (w 0x268c50789af0e33 0x14ac1fe8fff0942 0x38942c780ef1a16 0x144407488dd1dd6)) (q (w 0x3ffc38c89a28943 0x163c077852b07fa 0x14442e38eeb1c4a 0x1c960908fda8e33) (w 0x37a4393ca351355 0x269430c83511266 0x107c6f9473192e2 0x156c39889a31bbe))) (q (q (w 0x1c945f183fd07b2 0x107e25080e90e32 0x10ec0aa8d0916e1 0x163c5f18eeb13de) (w 0x3a420f80c71a16 0x31e4d684a10a22 0x67220fc14f0de1 0x5f20f6c1ed17fe)) (q (w 0x26b221dc343023a 0x37aa250cac109e2 0x402c7ed903f1bba 0x14440748d1d0236) (w 0x264a378c6d1148a 0x26b44d286f10d8e 0x1ec4e744a18942 0x1c6627f80d28de3)))) (q (q (q (w 0x3982398c3030505 0x290239ec14b0332 0x2b044d6473f9c02 0x1223adc3510eaf) (w 0x323c23040498762 0x144400186e28ed7 0xcc18782ea8dc7 0x29e432347799e0e)) (q (w 0x13162628e388c8f 0xc9239fc5110e7d 0x1145504325804e 0xcec54980328eff) (w 0x9a41474787867a 0x24ac25b830f067a 0x1e9617b82828f37 0x28cc18881990c71))) (q (q (w 0x100440147d19472 0x63405d86388fa7 0x2ee0ef81e30316 0x1b620c6c2551af1) (w 0xd9c18f41df84aa 0x5060a08a828fcb 0xfdc31c84b71589 0x1ac6d047e984a6)) (q (w 0x18e417a809f0fd7 0x1fce109890718ae 0x1cc3ffc78704fd 0x3e0c13e48038332) (w 0x1dc398480b866e 0x196c12285fc8e63 0x26ac01789708cb7 0x269452c861b0c3e)))))) (q (q (q (q (w 0xc24602826c9023 0x1264705426d8762 0x19a416686f506fe 0x15fc7ad42cd8dae) (w 0x145c29b46698b82 0xec437746f58b82 0xf5c0cc86209037 0xfdc194462180e6)) (q (w 0xf6c69e86b90706 0xca649186830b8e 0xe0e34282690c5d 0xf6e30b802f1419) (w 0x3bc2177c39d05dd 0x18c41cecc0d098a 0x1316037807b0c7e 0x3fa42e081af13fd))) (q (q (w 0x143a2dfc5e10b7e 0x144436b8ff11fd2 0x34318462f8b7e 0x15dc003c0070016) (w 0x1e74394400b8b0e 0x1ad417586091c6e 0x198c5368dcb06aa 0x16d44b5400d86de)) (q (w 0x15de6bb8e6486ab 0x161e00180772111 0x182605e83f512a1 0x1aba31fc7351e85) (w 0xbdc35946af85d6 0x3d0c35ac36f0cce 0x6c3a585bc8e53 0x1cd60ce819f0312)))) (q (q (q (w 0x18423a5c4ef20ed 0x39d23cec36f04aa 0x167240fc5b720a6 0x29e474584130dea) (w 0x14041eb8655010e 0x1e722cec22720da 0x22a332cfff0cca 0x131c40f408b8046)) (q (w 0x16dc2888d590e1a 0x229403e88a28f3b 0x3a4003407d913a 0x75e0eb8285104b) (w 0xac38586dd000d 0xfa2419c5b7050b 0x31ec00343e9845a 0xac425486ae906b))) (w 0xe9c3dc83af0566 0x8d42838bf907d6 0x22bc6788865046b 0x159c3011e7a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25994340227052891329839108),(3,14631420108),(5,139103322218702),(6,633901773564567417596147302600),(7,4362502177),(9,1117018615965098104),(11,106691098164737344025075717),(12,5679748152584421537332547559735301),(16,711654513232584737),(18,1008893188150665249),(21,132506252337342),(23,132506520821961),(24,9335052418626105188551),(25,127555161342088),(29,20942569388420568237319833868713322500815064796835905299095556),(30,86441664369572614550798343),(32,124824173590529663033212935),(33,11363649259700450926597),(35,12751806599),(36,1080982121021997108),(37,122607224676495),(38,113260906135695),(40,1008924524164948001),(41,940931148534436962450360606752),(42,8191322758109539328135),(43,41875185094532740082476233433996623996),(47,12013690932),(50,279803768465896889575868178452),(52,4612122919274396745760),(53,9731907719),(55,10268778631),(56,299612925157369157343735128081),(57,13490004103),(58,436884901472772120),(59,9731907717),(61,10268778629),(62,69290634194612101831948622075516911641),(63,13490004101),(64,711654509541597217),(65,64987179291706597158600849),(66,13490069641),(67,13490135177),(68,109414159106183),(69,7379382258550462029958),(71,1126024165750628404),(72,117655865262144),(73,386578382959305066761281567924922548912145),(82,1008892088639037473),(84,8449577176790337634356),(85,9150616501986083668020),(88,72544367720448565200502934),(89,936843840987472005),(90,53199193144132843315757192),(93,4503165401215313196312055503683704),(94,9335133488917425873097),(99,4543792129817546187739591055704160),(101,841829452995819715360890863620),(102,1085492319665905854),(112,1139543211977056444),(113,12953460911),(114,1017933926738600083),(115,1008893187613794337),(116,14698602696),(117,14429511732),(118,968358592548855860),(120,168797668150216573936684183442075429158916),(122,58491711151697928791387780509860093977),(123,16712081633),(127,1531270604227944453),(130,9150598493086072537208),(132,84122639949876),(133,959350843269759108),(134,86321663205428),(135,66498853138133534419165316),(136,117107988783156),(138,720660063086346385),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,103364361756724),(146,117107988668468),(147,5756068780064155664437),(148,12885614656),(149,954848893111279669),(150,954848892909838389),(151,70126110207819738898407560),(154,17181663391),(157,792374714829082662683344609305),(158,500916249433740747871160036878566971506754),(160,12953264275),(162,117658012811350),(166,64987622063123753298100356),(168,9150296712871999447073),(169,122060220391571),(172,139104395968575),(175,12953559092),(177,32154218092820564943392167222132992806042644660230),(178,693272114366997164340728242193),(181,84627500849889521692753925),(185,139104932823228),(186,8560081973906408415381),(187,9933201460),(188,981901830580838533),(198,125908376821812),(199,9224385467181551575197),(200,986406530189959325),(202,1153060607929073883),(203,4422043195277309655705327420801170),(204,1368199),(208,67102393467518591308046478),(213,12544240884268099248148),(214,37782916796576829731733536),(215,9335133495515099644110),(216,9150287705672744706081),(218,544757999522153730336105742449),(219,544751954929949145337651363976),(220,4462669912998103529001676059066508),(221,74960521948436180108910645),(223,84628312538155611974737940),(224,84630858139284993449574408),(228,152464114477142015958780081212701322723377),(230,692767311949644913792713245431690262156911163588374347796),(231,513182699754896265354874107342859243036680),(232,14228070484),(233,869261256052768820),(234,111225344855152483302383633),(235,1013428127081701529),(236,15385147554160794050585),(237,309519165776233357734404456468),(238,113945870567538933316886553),(239,15369142324),(240,111225344855152483705151561),(244,633901168511330271976549441736),(245,1008893188419747873),(246,25942836127355921462632722268036149248402267545620),(248,2292169798806215334382848591446033),(251,10268860468),(255,12617883700),(258,12987016787981905403921),(260,37783101313542317509124113),(268,136903559970902),(269,16980123808),(270,131956496130201),(271,34155733495837676966182929),(272,16980385985),(282,9445818456957498294417),(287,3925101313739088668212658934113614508121653279),(292,1315079681447600132),(293,1315106069726666756),(294,139099899273268),(295,11611185285),(296,15369347237),(297,11074052148),(298,15369281588),(299,15369281669),(300,95118292983860),(301,16070146774178369121008071511072837310449384081628081833631769),(302,8560320682279919001733),(303,517282369375194297971451101774061398040608),(304,20771479608895619173578622454064160788),(305,9335178527112722612397),(306,123709488275657),(308,1433767),(309,76473450385142509197770804),(310,1153054008711544884),(311,548888),(312,15385147560759206092853),(313,122060220711059),(314,15637815463),(315,15637733513),(316,77380587633869975967047837),(317,96768164659336),(318,127555161342116),(319,127554490237064),(320,12987070831177366765599),(321,127555161325704),(322,9445818456959444680894),(323,3910993502291873857566),(326,1126031863137812667),(327,12483674284),(329,792374714829082662683344633876),(330,1711436584655921197),(332,17181909221),(335,107605171312670934074556420),(337,8892402627796626940069),(339,131956026753228),(341,1153045214430683296),(342,16980361409),(345,381158791359080171615267337298550760841241),(346,138554371768461),(350,139104395829405),(352,633901773527633378908126281781),(353,1153060608935583916),(354,1139543212245458996),(355,515045321926098099812703469702),(357,1080982121559097497),(358,1153060609002676276),(360,9445818460806795747517),(361,131402243891334),(363,77380144767882725345034441),(365,25692072022796618007052313),(370,18610672720312785016853349397329739785),(371,31133566511757490439618580),(372,11879702673),(373,16174760113),(374,136904164294806),(375,9298244486774427713589),(376,3894608917767221163033456753688596),(377,12953460909),(378,11879686289),(379,16174686381),(381,77380144830927622167339181),(382,77380587633869427754631340),(383,12953460881),(384,16174817457),(385,16174686353),(386,131956362371276),(387,131956496408733),(388,1466420),(389,32154296157679423470220414865566514355998795612191),(390,123709487751315),(393,11053866268715675805167513943867348900455767220255),(396,37782510945682611908288544),(400,11363446580123690803219),(402,118211795296389),(403,1013416027151532104),(404,1085485721589391412),(405,103366039601204),(406,97867541938228),(407,103365100077108),(409,999917328065257639),(423,123709488275615),(424,2040001),(425,707149264204210309),(426,9445818456959310553295),(428,1693419987928686648),(429,72543482177653835339899033),(430,517249969199440316075822910370519823327278),(431,3925075450783719804249637912245303895052779550),(434,96718677547955176494858271),(436,96718234826099056733233197),(439,16175145189),(443,67103426737417438858125462),(444,13422764104),(445,1044958823038181577),(446,103915527053364),(447,139100905914420),(448,139100905914525),(449,140753663148207),(450,106115556941876),(451,9445746393866841956512),(455,103915459944500),(456,139100905906228),(457,15385147569556372856885),(459,14362288214),(460,5111711971772292256281481385705525),(461,15369470004),(462,118210923126931),(466,136898996650116),(468,106115691282591),(469,1135023664799686749),(470,125907034955828),(473,968380033428299912),(474,140750441652369),(476,12819202207),(478,8191196629828961018006),(479,9150598491985956544632),(482,623994323171292798251346698293),(484,10268844169),(485,87971199107217),(490,1008927826794635420),(491,16175145161),(492,122060556394709),(493,9298244497766121152617),(494,513166580471830881938432501763856839147552),(495,9150598490336890331256),(500,77379554359468629979152541),(503,139104395993295),(504,262470492258846274375459053572),(505,4464621025926817800248),(506,9335065932723656401095),(507,11611185204),(508,87971199107207),(509,16712016101),(516,11953868503918762827780),(517,10810242428942808555524),(518,6653432572926306143529196893814833),(522,90170222338100),(527,968391031296344217),(528,72846082621487660850421865),(529,564563529583925776382690467982),(530,1080973871396167761),(531,70126110248358183530209478),(533,3579060206902842753046),(536,28412966823206172338888711),(537,6653437518339196800118881595760708),(539,12953264180),(540,9150553444991278194808),(541,64380945273780277692866617),(542,113263121064070),(543,1013428127954116742),(544,37782510945678763281874961),(548,118209245290548),(550,2150158270771006118234128973406212),(551,140753663172796),(552,99135754491495030840303621),(553,96718677692073663508422681),(554,584376917737195185381775278217),(555,14430150815),(556,9150553418602596302968),(557,37783101282034713646080029),(558,118211661512857),(561,138000387440692),(562,2040037),(567,15053020595190753755202),(569,657599221734539336),(570,65968618546274667738533336743011303429),(571,139104395731133),(572,15385039467770274029593),(574,959372834039341206),(575,11208376452),(576,71947000852865516886930954671024709652),(577,1134992872366907445),(579,12101532537847171063878),(580,37783101291044112729448477),(583,59152755433118627762520994345885483044),(590,8855513638850856026253),(592,8265100697514684645472),(598,13577312604388730724423),(600,1117009819066105956),(601,626472621212241802047096029268),(603,1564844),(607,1117015317967151224),(609,7637744768020833730696),(610,118210923012233),(612,116556286296088),(613,131406069620886),(614,968387732090044559),(615,17614096554156082378927485722017472516),(616,1085491220020125904),(625,4612194980717128228937),(627,2271892346101135253292025345753104),(628,123709689569481),(629,118210923012243),(632,2040009),(638,37782068079683264107937804),(646,2292184664665230442980263334379552),(647,633901773896658352168087757010),(649,16712016073),(650,14020088505352818434077),(653,14020088499305101885472),(655,126035128817739416312676405),(656,562996686222499865),(659,309519165813126859626725679133),(664,1139532216055480455),(667,122060220809369),(668,16712081641),(679,140754468872385),(680,123710025072726),(681,10469974044),(682,118209043963956),(683,136905305628891),(688,1711436583985127484),(693,12986944719391476154397),(695,229256563695693),(698,77380144799411770892738717),(699,118210855903284),(702,10268893316),(704,4612122911575734722585),(707,72239811696550850480668805),(713,9445872489157440684189),(714,9298167940976609992911),(715,136347026006089),(716,1135030266232471708),(718,5111763975229388282721161008390297),(719,99136086640974748669124625),(726,12913148744694349021214),(728,87421308928086),(729,72543740499637508886487197),(733,1085491220020060320),(734,1207024624592855044),(735,77380587588827383294763201),(737,999917328602300563),(738,8080529676185585819798),(740,12617809972),(742,7933032301282316247190),(743,93090424349585392206782489),(745,12986944727638283509791),(747,14362550358),(750,132506252402860),(751,77380550627777544346738844),(752,139103590539457),(753,4095636594410358423596),(755,33853944789819433645621292),(756,299615644354983537675883167761),(760,1868003),(762,15385147565158326566997),(763,12544258903614410760212),(767,12544348975607361216585),(768,126035128889805807785943092),(769,15385147543165073793044),(770,440751388853116100960460701748),(771,107598235323370277720989717),(772,9335133488917090214041),(774,240180014953567493364711079956),(775,15638241481),(779,1135032458745421929),(784,132504641609863),(788,119988581118641326698717193),(789,309521583554067610045113630752),(790,864782947475030080),(791,9445872508400840646849),(792,9798992004),(793,106115557023901),(794,12986944724889504325663),(795,7932969243190951665821),(796,80273342496888),(797,62642404842753699973472704771570204704),(799,9445872508951066280124),(800,386601978054487695099226113023435073650719),(801,16710942784),(802,74961592138863465278144584),(803,7933005259342647189636),(804,279796514173050885457527865361),(805,106389641527147772424486943),(806,5903665252851260653701),(809,623994323909329221326392590469),(810,1085481872896082073),(811,309519165997544756919495245870),(813,13134644787616005136429),(814,940944446718664416743829970988),(815,307042983687519092713074475052),(816,37480722248663321169739820),(818,72846230222468997331918900),(820,1153060607526363293),(823,309517654655852341340592898077),(826,1153060607929049303),(827,1135039063399170220),(828,136903425425432),(832,76473708644076886600949880),(836,131957436039342),(838,1387144422915022873),(839,299612925157333125248449970207),(841,8892375604549931081892),(845,1085493419378843841),(846,6653244428708837631189820144926745),(847,623994323614149801949261340872),(848,1085487921149649073),(849,120410818732189),(850,12752142471),(851,9187446938089788342425),(852,1013427027099984005),(854,87971198992516),(856,87971199074436),(858,1153054011127627949),(870,1315106069726666773),(874,1153027619291373721),(876,11007066164),(877,968361891352223894),(879,12953239604),(881,968391030826279047),(882,1711436585126076507),(883,1711436585125765173),(885,13134590746619634556964),(887,14429962375),(888,117108257243269),(889,959379983817744517),(890,14698602649),(892,118210990121108),(893,9187446938089385304214),(896,141303284646038),(908,72845344589564887233036424),(914,999917329071710357),(915,136904230961248),(916,1153054011127742672),(918,1157564208629350464),(919,118210721669252),(920,1085495064552153221),(921,131954348261448),(922,212523987742980980700956184073507477238047535863595024),(925,1751936540138848260),(926,12953264263),(927,968391031296016518),(928,1787965337157812228),(929,9445867978959803875478),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(933,633901471333094497890539790489),(934,1878034033720860692),(935,120960709206212),(936,3514653),(937,11843318661460032880688),(938,14352044320389790793794),(939,16644833376),(940,21763099804354644795244548),(941,15033966688),(942,3318025),(945,81304430810679363213336642),(946,3318031),(947,3481873),(948,118210453455007),(949,5111721884059016016654651305984136),(951,3449113),(953,3514649),(954,3547417),(955,3416349),(956,8892375596850195144840),(957,262470492037476332793191841836),(958,3547421),(959,118211795296391),(960,3547423),(962,3252517),(963,1044926384089251976),(964,14499618272979467206722),(965,1783483730447679532),(966,2515281262251981731506388558430236),(967,1819512527466643500),(968,1842030525603495980),(970,56494056015493839417948360825565659140),(971,18611342099259593226771535723690819600),(972,103363288014900),(973,1409174),(974,9445746393867244601534),(976,3547445),(978,1085495065156288648),(979,130857119236286),(980,13423403151),(985,3547457),(986,3252549),(988,12953575596),(989,3318109),(993,3023177),(994,3481929),(995,3514697),(997,14942340130748496445506),(998,3318111),(999,14610298737421724516418),(1000,87421241819256),(1001,309519165776233371479642218513),(1002,959353042561540209),(1003,139104395911375),(1005,229254349103124),(1006,12544240880419003080729),(1008,3514709),(1010,11363757331797856657428),(1012,90719508168756),(1013,6493974577307047788679),(1015,262472003637517751443241058334),(1016,106114550235188),(1017,549709758609375084113002791032),(1018,122060220833945),(1022,3514721),(1023,127554490122376),(1025,127556838932615),(1026,3449189),(1027,3481957),(1028,9335137992516717682876),(1029,1044939029345517732),(1032,1008923422640382048),(1033,136903425990740),(1034,131951194325124),(1035,138555176222816),(1037,14429986951),(1038,3481969),(1039,1013428127752896712),(1042,118211326083272),(1044,123709488251030),(1045,77380144848956865694474416),(1049,9445818456958974918846),(1050,77380144799409572406739104),(1051,136903425523796),(1059,711654512695975969),(1061,1139534415213011092),(1071,1387212592837468180),(1077,623989487689469876100127727749),(1079,37782658542155949306093600),(1081,186922681524277),(1095,123709488275609),(1097,257522661590296898781246423072),(1100,557140121105158536195325821085),(1107,876630),(1112,279805884528888644087987830792),(1114,8855437067760310796460),(1116,122609975451678),(1124,84627943571747291191779350),(1125,118210252030105),(1129,139103590424767),(1130,689132665597231156),(1131,132506252443855),(1132,33852395074151213481426960),(1133,1117012568181407864),(1134,118211795869846),(1136,111225787599526599590420497),(1137,1130509070056456244),(1138,37782510914146418796437529),(1142,11806208971939372064785),(1143,9298244508218461790415),(1144,12987070831176628543513),(1155,117108659953811),(1165,122060220645529),(1167,8302034749398522765457),(1168,97868145918004),(1170,12986944720490987782175),(1171,139104395968732),(1173,11946786966),(1181,8302034753246343700625),(1186,36573843258877928788131872),(1188,140754468446260),(1192,123709488152729),(1193,4612194980716792684564),(1196,1080989268317249641),(1199,131949516365925),(1203,1116972980930379896),(1212,15089828501747556081668),(1221,9150431820312004722740),(1229,111225344864159682288812109),(1236,12986944723789791436832),(1241,18777495598732707710884520403124232236),(1246,11806776430441095692320),(1253,1031445275242373253),(1254,500914421643819640010504582637496452988972),(1259,5132068674705623946038599567777845),(1260,240188175866946180767973294100),(1261,11543953460),(1262,11745280052),(1263,563005484933226573),(1264,13134824931601100218441),(1265,1153027620230111281),(1266,1153027619291390109),(1267,3416421),(1268,34156213174255431426113604),(1271,118211594543302),(1272,309514329667054482995764502548),(1273,3416445),(1274,37783101264009320020279328),(1275,137454121795636),(1277,801728704870916148),(1278,544759509646406076895413289100),(1280,124807187562548),(1281,14362288230),(1282,1013428127551529110),(1284,11363757335096391540756),(1285,11363757330148387692569),(1286,1135017065582633065),(1287,139104932954332),(1288,139102986444957),(1291,227799103182078234648912281620),(1292,12885893184),(1293,141295566651456),(1294,139104395968564),(1296,1153043563350843549),(1297,13023784157745156366365),(1301,1126032412893462700),(1302,111225640025578959729721392),(1303,30528956027997586176090129),(1304,64987179143083960426365063),(1305,11141374102),(1306,2040049),(1307,111225344864159682556985361),(1309,3416405),(1310,1589839394448777236),(1312,118211795796118),(1313,106115557081140),(1314,2072825),(1315,19647332235249631598247968),(1316,139104395567156),(1317,3449173),(1318,8560320698775009263749),(1322,118210990170247),(1323,1013428127148458119),(1324,1026943868463816800),(1326,12986944727637813633041),(1327,2150158270771006149771421596925961),(1329,959379434061930644),(1330,67101249760377172994998414),(1331,500954135271504611083693451522241779335200),(1335,1878056575655550996),(1337,103364630306868),(1338,117110606028852),(1339,2535581005434293326926522182180889),(1340,968384434159108228),(1343,1153027619291390105),(1344,120960709206164),(1347,12751913107),(1348,36574175444404036694376480),(1350,959364588843016244),(1351,959348643239198748),(1352,1044947826982305928),(1354,3416373),(1357,18135953568264067204956180),(1358,12581062299976127127581),(1359,2924885),(1361,959379434061930643),(1363,959348643239198744),(1365,1026907584580100126),(1366,29319845709414273399390228),(1367,299612924714570730133092769814),(1368,36573843258876829008003104),(1369,8449622213886123122823),(1370,14161330326),(1371,1139534415481462938),(1372,1139543211977195725),(1373,703187724824897537175839735820),(1374,4612068855185596981273),(1375,309517654212968340239942066196),(1376,15033376864),(1377,4612231007312170688537),(1379,37782326334113491791937556),(1380,53198639728292136364343429),(1381,905329638242435217),(1382,8449631224934608576665),(1383,1157562007659642944),(1384,3136248264494130839572),(1385,84122706968597),(1389,711652310518341665),(1391,3449161),(1392,257520848090832965900827885576),(1393,96716463925153882997776413),(1394,257520848090801439051752808456),(1395,1153060607257886927),(1397,4612122919271846371357),(1399,75566719162973285623521430),(1401,4612122919274463854624),(1402,4612122918174146920480),(1403,32644834507269867032854596),(1404,14429708340),(1407,1139531116677685405),(1409,229254349103172),(1410,37783101291044113199308873),(1411,1139534965237276850),(1412,1531277205324603421),(1414,231453372358724),(1415,13577600837514064396392),(1416,132504104444057),(1417,3579091735397427044381),(1418,19647332235249631598215188),(1419,1531274456545533977),(1420,12987016787981905764384),(1421,959382182840967301),(1422,139103322169534),(1423,16845750444),(1425,139102583488540),(1428,702645110458195989),(1429,107598382910851808221372437),(1430,37782326446708430479990809),(1431,563009333223923732),(1433,4612122914324849532953),(1434,2150098845719631791801134525636612),(1435,37783101241484723672686624),(1436,8855464086055177527368),(1437,4612100385330992422932),(1439,11806713380046446723104),(1440,1031422181739896884),(1441,4612100396326712680473),(1443,69218862224589580804358277),(1444,194069977014292),(1445,34155733486841473699938324),(1446,99136086640987943144570948),(1447,940931148534558564588303261728),(1448,137454927200319),(1449,563009333559468052),(1450,4612194980717128228884),(1451,106115557081245),(1452,1080973874617458752),(1453,279807698323500492044639010848),(1454,279807093712985204193264795680),(1455,1013431426018943109),(1456,968391031362986036),(1458,141303955292272),(1459,139104060407996),(1460,10330793705214771929108),(1461,130856783429798),(1463,103366039478324),(1465,11363577186163292930073),(1466,7822320286348798533641),(1467,2695449),(1468,71333560125763489279221905),(1469,900799097895395409),(1471,240188175866946180767973277704),(1472,117111747141780),(1473,864776896871931929),(1474,2793753),(1475,1531277205459083284),(1476,12986944728738130567197),(1477,13577312602189103489072),(1478,959376132037197876),(1479,154487558414356),(1480,125904350126132),(1481,1130524467044843668),(1482,968387732828315801),(1484,10330847748410300375062),(1485,1153060608935444654),(1486,472918787079029052231194509337),(1487,950370032562618505),(1488,122060220833942),(1489,37783101264017566357487648),(1490,137454927200415),(1491,84626873647068671813681157),(1492,1711436585125814325),(1493,60453633577601448048566417),(1494,65968618528940484763213935737298903044),(1496,16980385951),(1497,137454121820307),(1498,1139548705977974836),(1499,2400525),(1500,1927573629621936148),(1501,109413353537668),(1502,4868332964281059952614886513688712),(1503,29319845709414272392757277),(1504,16040476847),(1505,562996686424023069),(1507,12987016787981905371153),(1508,96718234970215894479208465),(1509,186926976696405),(1510,11141300276),(1511,4612100382582011887636),(1512,1117003217701371920),(1513,118211795796103),(1514,96718234826099057001496593),(1515,87971601784968),(1517,8744319673880856141844),(1518,309519165702374326594508857369),(1519,8302025743298779676831),(1520,160950341060645181805954252820),(1522,96718677547953526690521113),(1523,9298118361792853803060),(1524,1711436585461653564),(1525,37782916828106975731023932),(1527,671105069659684893),(1528,68725181423645),(1530,1531292598487195668),(1531,1531292598487195673),(1533,139103322169557),(1535,2150128559605231334346751075393563),(1536,227806659411078104409348145160),(1537,8264825944947502260245),(1538,12953116724),(1539,140752186753183),(1543,1117010915222388856),(1544,137454054727873),(1547,16711983305),(1548,562996686692261913),(1549,140752387981484),(1550,13356122247),(1551,5608481308422950846488),(1552,12751913012),(1553,8855121764102300934165),(1556,36573843218329037118275592),(1558,9445818456958974943392),(1564,299612925157292575807024316436),(1565,1139547611030077614),(1566,76473782494107422701117597),(1567,12953469094),(1568,783716505653289012),(1569,139104396026044),(1571,8560320698774203703348),(1573,1153045214095024288),(1575,77380144817427818401366191),(1576,131956697145449),(1577,1153054010187808927),(1578,9298185943824139460677),(1579,8191129075284660371601),(1583,1031441424602669108),(1584,120960574963845),(1585,7084410015748688412725),(1586,5756068781163868618805),(1588,137453853196399),(1589,562996687027806228),(1591,117111142899764),(1592,4624916815565301358699710700879925),(1594,139104194666711),(1595,4612194978516762591264),(1596,106115355779217),(1598,1878069771674361916),(1600,5760432127447098322723087904333844),(1601,2535581005434108737882547497992209),(1603,1153054010657718444),(1604,1134992874849968189),(1605,9298059818841827450941),(1606,64382863942353167926222901),(1607,9298167940976811319452),(1608,123314344747336099095494722),(1609,9445818459157327061168),(1610,77380144830927622167199917),(1611,106389641527147772022104089),(1612,10067542068),(1613,102762421323924269040902169),(1614,99136086640987943144554504),(1615,1265562078530797588),(1616,140754468716734),(1617,132506050895924),(1619,123314603042287727034376258),(1621,7121298999746992775313),(1622,12986944727088862855199),(1623,84627943571735746252578835),(1625,3579091739247865233428),(1626,1117015317564457080),(1627,77380587624848482993946744),(1628,139102650900639),(1632,118211594543305),(1633,1080950232232017972),(1634,62871559003799854209179781),(1635,139103120662718),(1636,12987016787981905797152),(1639,869283249304879120),(1640,139104194666718),(1641,12987070831176964505632),(1642,106115489988768),(1643,702645114753835061),(1644,9150553421901131186296),(1645,1531292599292960835),(1646,84626873647068122326442006),(1647,2453374650066725551208452731874227051252883464),(1648,968391031296041094),(1649,139104395968671),(1650,96717644530288698296041501),(1651,139104395968702),(1652,139104932839644),(1654,9297861658260072210456),(1655,1535760462040702996),(1657,8892344075504718160017),(1658,1004420927289032734),(1659,99135754595081671299113028),(1660,62870636581019528467644549),(1661,140754468659359),(1662,1135029716073283614),(1664,8194885795656482901275589967519776),(1665,138551283908638),(1666,990910129817288852),(1667,6491004974942431175911269187649568),(1668,108312969494662),(1669,117108525670452),(1670,99135754568056224505602065),(1671,118210788794515),(1673,37782510914157413711216669),(1676,118208238657671),(1677,137454256013490),(1679,12987070831176427577376),(1681,72845418376549429549342860),(1683,981902929958609095),(1684,75566645376010738036424871),(1687,9150584977888807780472),(1688,118211594494087),(1689,74962293115141568198664312),(1690,68916815457832183499653268),(1691,999917329072046230),(1692,160950945671164970507236982804),(1694,132506050896044),(1695,13134644792563942072388),(1696,1153027620096680081),(1698,12987016787982039638033),(1699,140751918473423),(1701,8412674679794329354372),(1702,138548733771828),(1703,137999716352052),(1705,9445818456959444811977),(1706,1004420928631373854),(1707,1004420927825969182),(1708,122060220833990),(1709,14429864095),(1710,1080985420899664029),(1711,111225787599528250737033264),(1712,1585388571379613728),(1714,12987070831177568526368),(1715,12987070831177568362525),(1716,8302030241950000717958),(1717,116009483796532),(1718,13134644787616005333065),(1719,999917328870326343),(1720,633898146086069234766967914630),(1721,240188780329855988082560630792),(1722,1878069770600489028),(1723,109411675840564),(1725,138546787024920),(1726,8560226111637156855941),(1727,309519165702428384634585186336),(1731,62569032400989367489888392),(1732,981897982155931678),(1734,1153058959668265166),(1736,64987622054120955110260871),(1738,122060220735623),(1739,118211661054084),(1741,139104395894989),(1742,139104395583647),(1745,15385147538217069944852),(1746,1477290635920277571),(1748,12986944721041146249247),(1749,16107118704),(1751,106692315812000538479468600),(1752,131405062922374),(1754,36573843403009610880581664),(1755,12986944728737324933137),(1756,3023169),(1757,114912388505734),(1758,12138466567739165966416),(1759,16980582625),(1760,2040033),(1766,1010191112170186327141122588703),(1768,990909029500035205),(1769,139103389237426),(1771,9335137992517186986129),(1774,118211594215559),(1775,16712081637),(1776,16980582641),(1777,16644751480),(1778,137453853048943),(1779,140750441808032),(1782,140753596276951),(1784,36573843402994766265679897),(1785,131955824976004),(1786,4612122919271846379549),(1787,84627500890423567606530065),(1790,1589824000480419869),(1791,37782510954692559136620573),(1794,36573843218329037118291988),(1795,118211795476633),(1798,11363577191111296720925),(1799,123709488275606),(1800,1139528917520589001),(1801,1031441426750709908),(1802,991299),(1803,1153054009651085471),(1804,9335178530960543432861),(1806,309519165702428384634584989728),(1807,9445746396066402181280),(1808,120410953269398),(1809,118211594543254),(1810,117112082899092),(1811,237502900961340),(1812,12986944727638753157151),(1813,16712007905),(1815,1139542662221324494),(1816,122060220809351),(1817,131957436039346),(1818,88556251396616849887117316),(1820,113263121064103),(1821,106114818867350),(1822,1015895),(1823,84628386370167902683971601),(1825,1139528917520195737),(1827,1153060607593439420),(1828,138003609215111),(1829,1080981019094589574),(1830,96718234826097957221376017),(1831,14362574876),(1834,120960574529683),(1836,762659319474267696775185989636),(1837,80273342496889),(1839,111225344864159680946511889),(1841,2695489),(1843,9150598476589773553692),(1845,990910129816969369),(1846,72845344589573134576918664),(1847,16913186940),(1848,9445818460806728720560),(1852,1031445275377049801),(1853,2031683),(1854,1693419987324641333),(1855,1013428127350202515),(1856,14698602646),(1858,1135039055815188585),(1859,614084758264845706201608011896),(1861,8892375602350102446216),(1864,8191322737215597158545),(1865,139104396026076),(1866,118211795869897),(1870,131954818097257),(1874,12986944728737324982289),(1876,122060220711065),(1877,16108085391),(1879,500954135271504590834185972977202096439313),(1881,66498779315128439944683654),(1882,1878069770600488980),(1883,309519165776233357734605922340),(1884,138003609215126),(1885,562996687027806233),(1886,130568600713360667660787765),(1887,544758000333796956032067608629),(1890,968354193227153432),(1892,12987016787981436035104),(1894,995412629462950021),(1895,16980492481),(1901,137454927200428),(1902,123709756727446),(1905,122406174444903459155132420),(1906,9150292209824074612856),(1908,111225344864159682557190192),(1910,16980582505),(1911,9335047910074916995096),(1912,14899929235),(1914,1153060608667254963),(1916,8191322755910046236806),(1920,106390084249006641368277023),(1921,990909029500002437),(1925,999917329072111816),(1926,968391028141875336),(1927,118208238657672),(1928,1753209),(1932,1139534415213011077),(1933,122060220448918),(1934,1153045214363517088),(1935,15089914069593136472110),(1936,990909030104015001),(1937,29231426687488808817556849196952186265974580961305),(1939,11363757331797856657444),(1940,279808000370424893023302664236),(1941,1157543315828629654),(1942,14610298723676822274079),(1943,15384967396431199903769),(1945,140754267390145),(1946,139103321694310),(1947,1080950780108546078),(1949,1153027620096802976),(1950,132506252222621),(1952,140752387825817),(1953,140753663410348),(1954,139104395952301),(1956,84626873552489231146950663),(1958,14020088505352482988085),(1959,14905446628856040955950),(1960,7896071240446439505981),(1963,140752388079727),(1966,139103322210519),(1969,896314743211597958),(1971,900805695502098460),(1972,84627205701971148200394772),(1973,111229993457177054635630609),(1974,16107044951),(1976,10201538584),(1977,139103322226845),(1979,9150287705672744869909),(1980,1135030266232430748),(1981,13422485576),(1982,141303955112000),(1984,279807698175895012607363776544),(1985,12819341489),(1986,671105071203450965),(1987,1531270603892400133),(1988,137452846440607),(1991,8265145769249046364316),(1992,8560253131035562279046),(1993,34155733495837677100400657),(1994,15033172055),(1995,96718234826097957221539872),(1996,12544939030730221723668),(1997,9335169517714511872120),(1998,111225344864161882050142255),(2001,14429765779),(2004,131404391637142),(2005,131957436039335),(2006,9150666049822886010953),(2008,77380476908350295177150652),(2009,139104395698333),(2011,9445872513899338244253),(2014,19647332230746031970844692),(2015,66498779238544706290983045),(2016,9224453022821874131097),(2017,84627500890423567606513681),(2018,138001461330070),(2019,1117018059967373385),(2020,1116958685869711461),(2021,1117002666804650089),(2022,702645111599308821),(2024,2072663),(2025,15089945617330784911409),(2027,15235268758),(2030,1026904286045216792),(2031,8412417925680926089244),(2032,109959283810405),(2033,125357748330601),(2036,1139542661952872654),(2037,8449599697538193727694),(2039,15089733919008555704326),(2040,16980238529),(2043,9335083949870810767524),(2044,8560302672830822645896),(2047,1031444175731146949),(2048,1116998264529788953),(2049,118211795402847),(2055,1315106069726666765),(2056,9150485859658302169097),(2060,8449599695888791535749),(2061,1080947481573662744),(2062,1026926276277772352),(2063,1080949680596918300),(2064,900825486711398464),(2065,529902414494705247877689942041),(2066,900803496478842904),(2067,1080969471806218304),(2069,1085487370991116421),(2070,131957435981998),(2071,9445813951710079991958),(2072,15385147562959034818633),(2073,123709488152769),(2076,959377231817392261),(2077,999917328870719647),(2078,14647043593583743614985),(2081,14647012049144898576388),(2082,14352044306644888551455),(2083,7822284264151601283133),(2089,123709488251015),(2093,8892375595753301155976),(2095,2150116177182228783602249391816713),(2096,4612231000715906424861),(2101,16912449657),(2102,123709487784083),(2104,106390084249001693230407705),(2105,65968618546274667738533336743011336213),(2106,8052809881137044401664887366008850),(2108,309519165776233375327597371445),(2111,114852565058370486040698917),(2114,959379434061930649),(2115,8117535783463834329221),(2118,138003005079700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722122 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9e6168e1f1069 0x3c742f784a5000d 0x1ae47194387870e 0x16dc1d88c110e1a) (w 0x35c24e80ce894b 0x19ec7558a2d05aa 0x12762e58fc0819f 0x1ea428c85c71a51)) (q (w 0x35c318804d1d56 0x12a60cc82f50166 0x1f2c2d08b511a01 0x26a465689251512) (w 0x182a357c34303f6 0x18c241ac67104a2 0xa0a03dc06f00f6 0x1aba154c2a9055e))) (q (q (w 0x17e424742af9ed6 0x4f41d183a10866 0x34043df86910d2e 0x1abc3e587890cf6) (w 0x20742a485630b56 0x1ecc4f387c70ffa 0x20bc4168db51512 0x137c0fd8831104e)) (q (w 0x231c4c38e7d0686 0x269449b89bf12ea 0x1b8474e849d0d86 0x9bc36487390dae) (w 0x4f629a88a702c2 0x2e943778db10665 0x172c1e18a331ab6 0x1e1c127847e8867)))) (q (q (q (w 0x217415788c6891f 0x159c45282230422 0x36d43d987fd103a 0x137c418882f105a) (w 0x25d44c38e7d0686 0x1b0c4d28937137e 0x14d4453813d03ce 0x1b2439c86d71d3a)) (q (w 0x4f6788816104de 0x53c4ee824d13b5 0xc244fd86b0849b 0x2f3408c847e855f) (w 0xcb223fc1f71932 0x5c4318849d84a6 0x7dc157847f0296 0x9ea09ec13d0612))) (q (q (w 0x12a20a5c19900d6 0x52c3188fa304ee 0x134c21280b305ea 0x6646d886ae84ef) (w 0x26fc4ba8987118e 0x16843618f1b0a86 0x1f1c3fe8da50bb2 0x2b6c418882f0f66)) (q (w 0x1b5c2198e9d1cfa 0x10cc12882771432 0x1e6c36b86c90c7a 0x1aec7958fd684ef) (w 0x172c1e18aee8953 0x22043ee89b08a87 0x1a5e3618975130e 0x3a7473e88271476))))) (q (q (q (q (w 0x1ce43cd84a9106a 0x1ce413b8a190d92 0x1d1c68042778d92 0x9dc56044a9966a) (w 0x220407a88c684ef 0x1b0c4ab8975130e 0x20bc3ba87fd0d5f 0x39f41a186b19062)) (q (w 0xd1455747879d3a 0x24bc43888b703ea 0x1e1e74e87870f13 0x300c1a180251c09) (w 0x1e1c4c1893310fa 0x1e1e74e813102b6 0x1b2a3dfc429090d 0x2b0474e86b18d62))) (q (q (w 0x9de3c382768fbb 0x1f723c3c3451ee1 0x1f763c386d70866 0x20d674e87870d61) (w 0x260c43e8c031c09 0x1f74098815b106a 0x14d4453827703ce 0x1e1c36487391d3a)) (q (w 0x3d44c0413d827a 0x3c4213bc94b12de 0xe440ff413d827a 0x37e06f863083ff) (w 0xdfc0cc8b6f0656 0x1e6c25b833704d2 0x1ce409e830903fe 0xe7c680413d8d92)))) (q (q (q (w 0x32b42d087cb1942 0x7ec4928a891352 0x12ac2d6432b8686 0x164c6da87cd054e) (w 0x223426f8a891a02 0x20c43d98343119a 0x32b418543919cfa 0x25ec45e8ec905b2)) (q (w 0xcac6d5436386c6 0x25141e883630722 0x37b429a816104de 0xa245cd839f0516) (w 0x383441787fd0f66 0x3a7473e88310f42 0x130c153432b8686 0x164c1e482f5013e))) (q (q (w 0xa240f3808101ce 0x27c26140e78516 0x215415383c90446 0x263444e8bc90b26) (w 0xf44195836b05aa 0x20c43d980e7128a 0xf0c50c8e7d0686 0xa241458b9b073e)) (q (w 0x37b474e814f0f36 0x2b0429a88a7027a 0x1f2c68040e79e22 0x40bc468839f124a) (w 0x36d42d085650a92 0x1ecc1a184df1512 0x20bc3fe89a91062 0x24941ee432b9cfa)))))) (q (q (q (q (q (w 0x23341b685610aca 0x27cc1a1832b13a6 0x39f441787fd104e 0x159418983d28657) (w 0x25fc4bd88bd06da 0x20c43d983430656 0x1b0c46343139cfa 0x3a7418981fb0657)) (q (w 0xc4e0a7816104de 0x146c1b28d1f1365 0xdb40fd892507a6 0x25b44c8898d117e) (w 0xa440b0826f0626 0x1ecc1a1814f0f36 0x1ff441389f31062 0xc4e74e8e7d105e))) (q (q (w 0x28621b1c5cb1e81 0x39c09e83630626 0x39e5608535114e 0x3c42189cf951325) (w 0xe6c17e40e781ce 0x11fa17ec94903fe 0x3c440738363829e 0xf0c0ad902e81cf)) (q (w 0x2b0441a83918b96 0x39c09e8535114e 0x1b5c17e413d9e22 0xf761a38f7085fb) (w 0x1ac22b0cfd308dd 0x286457c8e9d07ba 0x4f429a88a71582 0x14f2073cf1101ce)))) (q (q (q (w 0x1c3435b8e491b62 0xd8c1cb413d8e16 0x3bd21cbc3430d8a 0x339c19c85a11ac2) (w 0xd8437b45ad8e26 0x19ac2d6839f128a 0x20bc3fe814f0f36 0x3c4438986d70d96)) (q (w 0x159431d8af28b5b 0x41ac358c6cb06da 0x58413785ad0def 0x9344a4826a8b5b) (w 0x228a126c7131492 0x11241cd83f71882 0x1ab2135d0310aaa 0x215c7a883c90446))) (q (q (w 0x48c1bc8a5d04d6 0x175431d836106e2 0x16b41268d4d0aca 0x1b2c413882f0ffa) (w 0x58413780e7072e 0xd0c03a426b8d8a 0x15fc6c4439782c2 0x1e6c04082bd1e8a)) (q (w 0x7ec3eb814f19f6 0xf245eb44498e26 0x79c22488571182 0x356a224c1fb041e) (w 0x39b41a980570666 0x33f44688bab0792 0x1e6c17b88af10ca 0x1e144074057829e))))) (q (q (q (q (w 0x9c402b424b8496 0x1d43658f11104e 0x81c0fd83970892 0x1b1413581e7041e) (w 0x1ca202bc16101ce 0x2e242ed85a109a6 0x156c7d98f671446 0x9347498c430686)) (q (w 0x1d67f18fd10e26 0x11fc0fb8171055d 0x1114586417183be 0x1ba457a89751076) (w 0x28342b2836d0d86 0x1d67f1817100ea 0x4520fbcfd10891 0x3c44077885d029e))) (q (q (w 0x28342b28b3b0d86 0x1d40f3820f03ee 0x15c7f181710686 0x385c003405781ce) (w 0x17342e2800680eb 0x1a5c7db88a4822b 0x1f5c07480070d86 0x209c51d87130dae)) (q (w 0x4d403a41f78d96 0x2c8c46082bd0786 0x229c0fb887b04ee 0x1ff441887750d8a) (w 0x383438986cb105e 0x1b2c41887a101ce 0x1a03ac05707ba 0x1c4c3eb80e9059a)))) (q (q (q (w 0x39c03a8f11026b 0x28ec43986f680eb 0x10ca0fbc6cb104e 0x9402885cb1d72) (w 0x15c1ee8f1103ee 0x2be4357405180ea 0x1b1445388310eea 0x7de365882f0ffa)) (q (w 0xd841cd85ff1329 0x1594257863b06be 0x9dc1068d6520e2 0x25bc73789991296) (w 0x1d402881f710f6 0x20bc3ba8a3b0ffa 0x1b143658831104e 0x321a028c05707ba))) (q (q (w 0xb445118b890b42 0x3edc24c8f670d6a 0x3a4c62187d7000e 0x3f8c30986d70e26) (w 0x7de5998f7080eb 0x25ba03ac0e900e9 0x38f403a89970c3e 0x179a03ac1f7141a)) (q (w 0xa5c24a82bb069a 0x2aec1e683d3033a 0x2d4c7b387b30efa 0x9a4077837d1c4e) (w 0xe6c40581df06c2 0x3f84309800f0612 0x28342b28fe304aa 0x3c4403a868b026a))))))) (q (q (q (q (q (q (w 0x39c02b83dd00a2 0x13542e9405183a2 0x2b040288a1880af 0x31d40a784ca80a3) (w 0x120c4a240759c5e 0xce40f38227073e 0x14dc0a786bf02fe 0x41b403d85b70686)) (q (w 0x1d674e807501cf 0x1c547b98fb70aa1 0x1d450141358dae 0x1d602886c3126e) (w 0x31d42c584c10bd5 0x7de2db87151c5e 0xe7c01086711a0d 0x38bc58e8bb10586))) (q (q (w 0x3cd434b87150dae 0x1ecc02886c31386 0x1b2c4138a3b1062 0x3c4474e80750f0e) (w 0x22040808602849b 0x1b2c413824d0d86 0x286474e80750f0e 0x1c547e68f9880eb)) (q (w 0x28ec36189c31e6a 0xd8c1ee86cb104e 0x1447888e9d0b6e 0x1d41b1424d80ea) (w 0xb740308b3484d7 0x9de0758cc284e3 0x77c14bc6c31361 0x1b2c4138c7d04ee)))) (q (q (q (w 0x30642a98dab1d3a 0x18044d842779ee2 0x1b2c41386c30736 0xcba157c3611d3a) (w 0xe6c66189b513c2 0x279c15788ab01d6 0xd8474e86cb104e 0x9ac1ee827706e2)) (q (w 0x1d6788824d00ea 0x9360758cc303bd 0x7441bc80751431 0x9ae55c800680eb) (w 0x22941cf8ae3118d 0x270c79a8b1d1762 0x1b2c41887b30d86 0xfbc00542778686))) (q (q (w 0x9de13b8050855f 0x3f8c50682af0019 0x9dc02880750e3e 0x2c37e42779e22) (w 0xabe38f87d70cd6 0x1c1478357156d 0x1f5c07082af0d0a 0x10f2070cb1d18ea)) (q (w 0x3aa43a586bf183a 0x92c32e42af8a6e 0xd0c0ee86ca8497 0x1d438f82af1ee2) (w 0x1442db82770dc2 0xb0e21085dc84ef 0x3c4403a805104ee 0x16dc50e906a84ef))))) (q (q (q (q (w 0xb4613b807500a2 0x1d4157c71f055d 0xb4437080510b6e 0x2de05b800686a7) (w 0x1c33680a7056d 0x321c38583f70dba 0xe3c2db871f0056 0x30644a288a5073e)) (q (w 0x434318402b85ee 0xd84644832f04b2 0xfdc36188810056 0x144075800f0bba) (w 0xb44370827700ea 0x144161835307ba 0x145c0c7402b80ea 0xac78840518dba))) (q (q (w 0x3cea015ca1903a2 0xb3c465407585e6 0x3fc476783b10d12 0x29e01586c31386) (w 0x53c318807b0c99 0x63e112881b0282 0x10dc5f886c3114a 0x3ec2053c02b014e)) (q (w 0x1c5c36b8ff1071a 0x1ae421942778762 0x229215bc76902b6 0x9dc17e85a11626) (w 0x231c4e18717055a 0xac56082b70d86 0x330c17981968587 0x9a431e832f0506)))) (q (q (q (w 0xe6c0aa82530f32 0x57c36f8049187e 0x65e40d86c90612 0x7d426f83451b69) (w 0x25d444088c70aca 0x65c36189a5137e 0x3a474e802b056e 0x270a053c2c3014e)) (q (w 0xade39086c30a9e 0xa0a161c0a70056 0x35c2168c79b091e 0x53c0f78dff0b42) (w 0x231c45283b11036 0xc0436a8a7f086e 0xac05386c30e42 0x222a161cac10586))) (q (q (w 0x4f217ec7210a9e 0x2d5a1a9c3b70b96 0xd7e1d8844f0706 0x23921c6c72110ce) (w 0x2204227834506c2 0x9b21c7c7210d86 0x1c841c7826d82be 0xac05382c3056e)) (q (w 0x8844e140a79582 0xc1c45242b78d86 0xade15b8bf10d86 0x8b41c2807507d9) (w 0xe440cb40758e46 0x29c39182b71bda 0x2fc41c641978056 0x11dc07042b785fa)))))) (q (q (q (q (q (w 0xfa434d807c81c3 0xacc5f883b11066 0x1b2c41888270eea 0xc0439182b7068a) (w 0x16dc69e84210512 0x29c0eb819701c2 0x328c015407d8056 0xac03e83788057)) (q (w 0xae05385b7032e 0x38c7748b1f18d1 0x1f61f182d505e6 0x742053c72104d9) (w 0x1a015cf110056 0x1c4c3eb866904f2 0x191c72d40e18dae 0x65e37c81070226))) (q (q (w 0x1e840158e0d0aa6 0x28641a186cb1062 0x349c6878e5a84db 0x94430884110832) (w 0x3d8c38082a284f3 0x349c14184f7192a 0x9e4628812f05ee 0x1be43cd8e810552)) (q (w 0x9b4309814f1006 0x1a136c02b010e 0x9e65ca81491d02 0xf4a151c4d91b51) (w 0xe8c1d0830b0ac2 0x3b2415187cb1a02 0x28ec43988310f66 0x20bc3fe8cad104e)))) (q (q (q (w 0x1d64476878e8567 0xa4c09b80ff0e8e 0x173c4648caf1852 0x1ecc15988871846) (w 0x21cc41887a10eea 0xcac36588271476 0x28da159c8a7004a 0x84c2a142c385c2)) (q (w 0x19a17ec84502b6 0x30a43ae80ff0072 0x83408088c91a02 0x14d44538bc905fa) (w 0x28ec41887750f66 0x2172033c6cb104e 0xb0c2a182fd8426 0x1b0c387867b02b6))) (q (q (w 0x20b440e8067073e 0x28c2033c5cb0d96 0xff401a84730332 0x68c19082410a4a) (w 0x6840f280010316 0x3aac02c80ff0072 0x56c5d28c290a86 0x308c10688c90786)) (q (w 0x1b8436b8067110e 0x1e843ba85350886 0x209c51d88731062 0x19e2e581bd0d96) (w 0x154a185c7390721 0x3834159830b00ce 0x1e8429a84430d92 0x19e3c386cb1062))))) (q (q (q (q (w 0x30a43e780ff2085 0x7d465682a31d92 0x20bc3fe8789116e 0x1b2c4138a3b10e6) (w 0xace43881010f0e 0xd43168a3108e5 0x22541fe81a10346 0xc841208b090a4a)) (q (w 0x3fc01c800101b6 0x232461481e500b2 0x150c5d281e71d56 0x56c39c86e10dae) (w 0x6f42e583910786 0x24f443881010566 0xac22186c900ce 0x1e843ba8535114e))) (q (q (w 0x209c51d88731062 0x2b0413687870d96 0x17043358f4280cf 0x1f5c77780070dfa) (w 0x222c15e8fb30e26 0x1d64476878a81b7 0x68e65781372086 0x145c2ac81931455)) (q (w 0x156c0038f450b82 0x148c15e86d70fae 0xa4c07f81a311a2 0x4042e788c91852) (w 0x1ecc29a88a701b6 0x1ac441887a10eea 0x1b2c4138a3b10e6 0xace07f81a28327)))) (q (q (q (w 0x223461482930b9e 0x64c594886705e2 0x1ecc29a88a7004a 0x1e8470688730eea) (w 0x1b2c4138a3b1062 0x147c06d41938f0e 0xbc62058e5881b7 0x36c59980e120d5)) (q (w 0x36e3c386cb104e 0x219c5998ce320d5 0x38340c985cb01b6 0x1b2c41887a10886) (w 0x19c5608a190f0e 0xbc2033c26d0056 0x148c2928563003e 0x5bc00a81a2803f))) (q (q (w 0x1f8c3d987751192 0x2dcc18f829b003e 0x404106861b12ae 0x564af8dab0b9e) (w 0x32bc09b8f870195 0x1dcc3f088c902de 0x8344af80150f3e 0x1a1c0d740158202)) (q (w 0x69c0d28c3d16ce 0x1b5c2e58ba515fe 0x1df43f18522803f 0x407c1b58567033a) (w 0x3aac0f28183003e 0xf0c0ad8543174a 0x1b5c00a8f370b96 0x8340808b331d0a)))))))) (q (q (q (q (q (q (q (w 0x563c3901b18a2 0x1c2e0857f0c7d 0x1c4c3eb82bd1f66 0x173c43982b28197) (w 0x229206dc1010526 0x38340c1c9c30196 0x2c240c141938d86 0x64c3cf87e10d86)) (q (w 0x1e1c00a8f711666 0x2b0450c8535114e 0x9b4015844300ce 0x19e0898652802b) (w 0x349a073c60901cd 0x354c32a849f0dea 0x14041eb871f1d16 0x39e04385b701ce))) (q (q (w 0x418472d8067203d 0x18246288e851566 0x19e309906d010e 0x17b432a83f50b39) (w 0x60e280871f1aa6 0x542db80e700ce 0x2ca429140678056 0x39e05e858b0ab6)) (q (w 0x1fc32980ef1411 0x3bc443f8e5b0c1e 0x221c44583931b2a 0x77483541938686) (w 0x1e842db81930347 0x209c51d80e71062 0x2f7a073c3430d96 0x1f5c005419389d2)))) (q (q (q (w 0x3b145af88668017 0x3654778837b17e2 0xd0c36581a31116 0x1c7c6a9800b07ae) (w 0x2f6a073c0e70b6e 0x95c742861106da 0xdec72d8e2f0832 0xd0c2db8d951de2)) (q (w 0x406c0808c510c26 0x2c83541a38056 0x2e2db871f1aa6 0x2d0c7ee86b50bb9) (w 0x354c2ad85010016 0x39c0d185b70e3e 0x2864015801500ce 0x562db81828017))) (q (q (w 0xa1a005c00b03a1 0x2c78840678576 0x2dbc134837e8017 0x24ac25b8df3066e) (w 0xcba073c30903fe 0x306c1b083f71796 0x15942ea85a10c76 0x1ff44138a3b19b6)) (q (w 0x60e0078309105e 0x1be46448bef1149 0x1b2a0cbc9c3032e 0x1ce40cb83dd0306) (w 0x1b0c4d280e71386 0x2c01586c90d16 0x1c1848b068307 0x1c4c16282cd0be2))))) (q (q (q (q (w 0x35dc09741978fae 0x4be04381710df2 0x96a0b8c3f70f49 0xd946b28cad095e) (w 0x20bc3d9856f0ffa 0x1b2c6da8831104e 0x22041ee88c70aca 0x4bc57c800f1386)) (q (w 0x26fc4ab83d7032e 0x110c0c186c3134a 0x1b14453800b0056 0x25420c1cf111432) (w 0x15e444c41a38aee 0x21449d822b08ce 0x1a243d341a58a06 0x16dc3078c4706f6))) (q (q (w 0x69e184833704d2 0x2c36181a31101 0x3e0c14141af8306 0x1fc307839b034e) (w 0x3ac778863104a6 0x2f041be41a78b6e 0x9646a7832f1db6 0x154c0eec3091986)) (q (w 0x3ac7788e5b04a6 0x1a2c2db906b1d76 0x60c34580e7035e 0x39a0d7ca190016) (w 0x796005802b032e 0x8da12cc1a3110d 0x109c5dd8d690e62 0x1ad428083d711de)))) (q (q (q (w 0x2be42ee8ef107ee 0x354c62580eb0612 0x96400a85010e3e 0xac00581e50b6e) (w 0x396c12981dc84b3 0x3aec45580eb1de2 0x7762db893d13a6 0x16242bc82d7000d)) (q (w 0x9b62db871f1aa6 0x8dc1fb87311cb5 0x3ac57c85dd1de2 0x1c7c625826d0b6e) (w 0x5840ee83d70537 0xac0d781e504b2 0xdf20c1c1830016 0x9541cd880b04d2))) (q (q (w 0x3c420d7c3090c1e 0x4bc01541838306 0x77600581830c26 0x796345824d18a1) (w 0x39c7428c8904c1 0x79480f8fcd0ace 0x26ec0ee901b07ba 0x1a2c30d9027134a)) (q (w 0x3dc20eec1830016 0xac0c18613025e 0x277c12d412f8016 0x12bc2fa87ab06ca) (w 0x36bc3158cad1e02 0x159436189571362 0x229c5558a590c2e 0x65c57c800f035e)))))) (q (q (q (q (q (w 0x7746d585350886 0xd1c015800b0306 0x32047b441e5825e 0x1ecc3ba877d19ca) (w 0x3f3446385651c4e 0x1b0c4d288a51912 0x7940528af920d6 0x36ac0cb8161068e)) (q (w 0xac00581dd025e 0x139c06181c083cb 0x334c2d581c30916 0x62475a87f71aca) (w 0x389c3ba877d033a 0x2e0c1b080ef09fa 0xe6c0ef88b7112a 0x159412a8af9035e))) (q (q (w 0x24e44998941203a 0x36ac0cb81e51252 0xac22181dd025e 0x3142097c1830016) (w 0x5414d4197834e 0x60c309800b032e 0x2e788812f0056 0x9ea097c1430c61)) (q (w 0x7420c1c3351f06 0xb3c019400b8016 0x234c5cd870901c6 0x222a0cbc7170dae) (w 0x1a0d3c8d103ea 0x1b5c2f08ded1f6e 0x2e415341af8e2e 0x270a05cc6dd163e)))) (q (q (q (w 0xbcc0ba41dd96aa 0xb2c37c879b091e 0x5d60438141029e 0x21740f2c2ff1955) (w 0x15944728bc706c2 0x20bc3fe86c31386 0x1ccc7b883450d96 0xca126c1af0762)) (q (w 0xbfc04281e50c66 0x110c1268ac08067 0x8e2126c60f02ea 0x32e410d8197010a) (w 0x1f6a0cbc60f02ea 0xd1436588270756 0x22845f889ae84b3 0x2ca40cb8ced04b2))) (q (q (w 0x2c3078175049a 0x2d245e3424d8056 0x3a1442e856504b3 0x186c1d881af0066) (w 0x406c08084430e66 0x3a12019c60f02ea 0xcc0cb901f1786 0x186c80d89a5068a)) (q (w 0x1ccc3078175049a 0xce01584430016 0x3b3c3ad83ab1965 0x79c2d080ef0d12) (w 0x246c37c8e2304d2 0x1174465814f0596 0x2c1d8802b031e 0x1b0c0ee89b0832f))))) (q (q (q (q (w 0x2b0413b8f710202 0x3fc442f8fb0835f 0x7761d887170dae 0x28ec0ee83ab0a45) (w 0x1b2c41888270f42 0x2ca46288f71068a 0xcc0cb81af1582 0x2c01584430e66)) (q (w 0x40cc21a84a48067 0xac01981978e46 0x10647c840338016 0xce0198f10835f) (w 0xeac8358953052d 0xcbc08f8ac101de 0x39c024839b04a6 0xac221873302be))) (q (q (w 0x12920eec00b0066 0x1c8c03a80e70bbe 0x2c019802b03ba 0x1d60af839a8067) (w 0x18c2019c0331e21 0x50439e8175035e 0x7420bac60f010e 0x115414140338066)) (q (w 0x145c69e82510cce 0x39c464980070b82 0x6be39083d70602 0x314c6038c95000d) (w 0x7763908e71076e 0x21c0a0814f05a1 0xc041eb82b70283 0xac34583c70122)))) (q (q (q (w 0x1aca048c00b0066 0x141404280d3056a 0x7740d780bf0472 0x1c841eb83011ce2) (w 0x2440b08f11035f 0xe0c1f5847716ae 0xac1d88621089e 0x2c01987210602)) (q (w 0x1a2c0158443064e 0x2460e8800b0066 0x244221868b03a5 0x2e015800b0066) (w 0xa9a015c14f1e35 0x138c43f40339522 0x1a42048c877110e 0x4fc03d41d198d2))) (q (q (w 0x189c43b413f8302 0x138c49a41dd910e 0xbd406c424d925a 0x351212dc213013e) (w 0x16dc01542618b52 0xc7c5f486cc8057 0x25147968785063a 0x189c1b681f300a6)) (q (w 0x27cc41887a10f66 0x7ce1a28359104e 0xa241e08fa91db5 0x1c3c8168332852f) (w 0xa5e14b833d0672 0x193c3388de50d21 0x1e4564429b8dae 0x31e47558e811be6))))))) (q (q (q (q (q (q (w 0xec436e828d0e1e 0x1345b5428d8452 0xec40688eab0567 0x1b47788630856b) (w 0x13e415a406d80f2 0x8a414680070142 0x1afc04f8e3a80f3 0xec4266837701a2)) (q (w 0x13b423d84710452 0x3aac05c8eda851b 0x26466280d105f2 0x11c4276828d1be6) (w 0x1b6114806d00f2 0x2a2203cc6b9052d 0x56c21940b9804a 0x33d40fa8870851b))) (q (q (w 0x7e00f80b0856b 0x1f2a058c5691991 0xade65689a9124a 0x9aa15ec14f1841) (w 0x16dc38f83ef032a 0x16dc38f8284832b 0xe8415b878e84d7 0xb161b386e8850b)) (q (w 0x6d2166c3a1047d 0x14447c4838100aa 0x266a02ac5910dae 0x6fc38780f10cf6) (w 0x152436b86e1073e 0x1efc3e740f18b42 0x6d609890430a8a 0x20520dfc06305c9)))) (q (q (q (w 0x14f2168c06b00ee 0x144470883050062 0x4c45cc908c8063 0xa9c2078ba11b1a) (w 0x118216bce951bda 0x323c53c881500e6 0x2d842958c6f1aba 0xb96153840f0a22)) (q (w 0x1e346f98d6f090d 0x144428e819b0242 0x3dc2178c535114e 0x21da17cc00b0fea) (w 0x107c05cc8870172 0xbe42d085cb0e06 0x1b2439c80e70686 0x9447fb430b8016))) (q (q (w 0x251435e863d0906 0x2eec3ff811703ce 0x10ec0be817f073e 0x2f4c3bf81990f36) (w 0x107c1b180090006 0x2c3648ce1029e 0xf7405c40099d3a 0xbe42d083050012)) (q (w 0xc1205cc30b0722 0x2600587f50012 0x2e600480b910f9 0x6d46808ee302d1) (w 0x73c02e806101e2 0x2a2458c84df0a92 0x1ecc005851107e6 0x20743e388310eea))))) (q (q (q (q (w 0x1ff410682a3105a 0x33e2078c6cb105e 0xb446f9864f161e 0x1a1c13985451c32) (w 0x19ec36b8511098e 0x28416480d28617 0x170c153868905a2 0xde2185ceab0616)) (q (w 0x39c29a88a701e2 0x68466b40f19d3a 0x214c109889a863b 0xc7468283fd169a) (w 0x131c7f48ef90d1a 0x2e9457784290f52 0xcac1e1815b2076 0x1e842888eaf01e2))) (q (q (w 0x20bc3fe87c71062 0x3a74365882d103a 0x36ac073800b0dae 0x39e05c800907ba) (w 0x14d445381f320d5 0x1202078c3790656 0x3bc5478be70ada 0xc240758c1b1242)) (q (w 0x14d4453800b01e2 0xe446d586cb1062 0xf7436480e70e72 0x39e05c8e9d0012) (w 0x8342d08a8906f1 0x241ee80e71b56 0x4cc25440098172 0x39e5478c988173)))) (q (q (q (w 0x2650c80091581 0x209c4458da310cd 0x184c0f586cb1c0a 0x8ec6478469058e) (w 0x3184192802901de 0x37cc3c3908d0de6 0x2e843fa8d8d0262 0x103c2888d3108ae)) (q (w 0xc439c8ded054e 0x3c60058e950d92 0x40e42a08f0d14f1 0x8ee288814f010e) (w 0x43e2ad8dd1021d 0xdb46fa8af310ce 0x21c443e888b004a 0xc765618552858f))) (q (q (w 0x14cc759831fa0d6 0x20bc3fe85d50ab6 0x103c2888d310d96 0x39e46ae901e864b) (w 0xc9e7428c511586 0xc9611d80250649 0x2b0c2ea810f1129 0x1ff41928941056a)) (q (w 0x1e1c19386cb105e 0x3c42d0823b058e 0x37b417282a7081e 0x115c74a86c90e72) (w 0x2b0400580090062 0x249c2bd80068013 0x18c2078cd9b0fae 0x1ac03b81b30316)))))) (q (q (q (q (q (w 0xc0c736858f0142 0x359c2b6863a80d7 0x43e41787fd06e2 0x2daa0bbc1771be5) (w 0xb1e5ab81b384d2 0x4842cd4325819e 0xce46f9852b211a 0x2d3438783fd0d72)) (q (w 0x11c42888429098e 0x1ee445a433388f6 0x12219ac2f301c6 0x126184815f16de) (w 0x247c4e58c7d10b5 0x3e42a943638b0a 0x17a41b1802102d2 0x1dd4413816106da))) (q (q (w 0x28641a286cb1062 0x861a7813120d6 0x337472683631135 0x24b44bf88bd06da) (w 0x1ecc41381310042 0xd1436588310eea 0x247c4554021869e 0x23346fb8cdd10c2)) (q (w 0x37cc010893d12f6 0x1b2c4188775069e 0x4c417c8e9d068a 0x131c66884bd1c1e) (w 0x2c288881f1ab2 0x2e340bb40218012 0x383c8298d590042 0x8600585110012)))) (q (q (q (w 0x133a0bbc2291779 0xa8c0b680b101e6 0x1ff40fa8c390502 0x20c43ba816b105e) (w 0x6d20b5c3450d96 0xa0458c81cf00c2 0x2c28881f502d6 0x1b2c41787fd0f8e)) (q (w 0xaca0dac4df068a 0x1641148177019e 0x33740b68865115e 0x23440d384df1c7e) (w 0x1dd40b089af1386 0x1b2c416881d1062 0xab41d88e9d068a 0x3a740b58ac0819f))) (q (q (w 0xc920b5c535114e 0x333c4248cd505a2 0x137c5618e3f111a 0x33c0b588c3118e) (w 0x3be481d81311cf6 0x1b242e18335087a 0x20c43ba800b0a22 0xd14365882d103a)) (q (w 0x206c1d88e9d05f2 0x2646c340cf8042 0x84156906a82d7 0xbfc168816a82ef) (w 0x20540988e3f1092 0x6d444682730a8a 0x1444561833307e6 0x1f1c41887750016))))) (q (q (q (q (w 0xbe41a286cb105e 0xab440d83b11d3a 0x12ac29a88a70042 0xce2067c177019e) (w 0x33c560407980f2 0x841d8807902b6 0x5b468f8a5e819f 0x7d40798281124a)) (q (w 0x26ac4e988cd1872 0x20c43ba80cf12c2 0xd14365882f0ffa 0x229c1568e9d05f2) (w 0x1e40ad81310a6a 0x2d1a067c0210762 0x33c1bc416b84ae 0x84005881b087e))) (q (q (w 0x406a010c0210092 0x34fc45140cf864e 0x2c41518e1307e2 0x279c3fe80ef0502) (w 0x209c41781f51872 0x2b0c36588a5111a 0x14748358f71068a 0x115c28881310062)) (q (w 0x1d6c0088535114e 0x2422187330fea 0x2e846f986f304ca 0x33c00580211d2a) (w 0xc474a87f50eb6 0x8400582650012 0x1b742f8808e8163 0x2d8417280a914f2)))) (q (q (q (w 0xc4718853d0162 0x144401082651d2a 0x95c14140218016 0x43a047c07f0c1e) (w 0x35fc43f40a9840e 0x21f443b88871116 0x29e45518d268163 0x33e74a86f30322)) (q (w 0x2de2087c3430151 0x40945618f6716ae 0x1a4c3418acd0a16 0x94435a86ab0c16) (w 0xf6c3098fe30cce 0xc04005881101e2 0x8469e82890e42 0x2b0c7ef88a482ef))) (q (q (w 0x14f47ee81a7819e 0x3c41ed8511005e 0x48480c41b58016 0x84078906a839f) (w 0xb3419542b38016 0x14c55889450576 0x27cc41887b30686 0x1ff468f836d104e)) (q (w 0x14d44538e7d105e 0x1fd40128e1506f2 0xf92166c2b30016 0x1c8469e83b10712) (w 0x24dc45282e58602 0xbe67b88ac30d86 0x1fd401082b3059a 0xbf2166cac10016))))))))) (q (q (q (q (q (q (q (q (w 0x25d444088a500e2 0x7412585f90d86 0xa1c79387e50dce 0x1ecc3d089f300a6) (w 0x251441888270576 0xdb473e810f1562 0xbe40f381bd0686 0x229c3fa80210d16)) (q (w 0x78c3648e7b0a6a 0x2c288903b0f52 0x2b04159815b0786 0x2e644334071859a) (w 0x156c2b687750a66 0xd0c73e8db51062 0xace269800b0fea 0x2252166c7211bcd))) (q (q (w 0x1fd415988711586 0x41ac1668ac10016 0x40ac350823903d6 0x105c03f84690a0a) (w 0x3bc40988631019e 0x2e8422b8e310a7a 0x3c4288807107ae 0x1c600587f50042)) (q (w 0x1a0c1878e39067d 0x2c7a0f5cedb1456 0x7ae0f58fc504d2 0x1e9c19f86831c71) (w 0x199c128860b0d7a 0x3b320f5c54503d6 0x95c80c8a4d019a 0x55454d80ef0c62)))) (q (q (q (w 0x14440f5813102ba 0x744f9824a819b 0x291c58a82910f56 0x3341cf84b708a6) (w 0x2b0c1b6820d1ece 0x5dc81290210f0e 0x20440da8fe11fc6 0x84078868b07b6)) (q (w 0x1c4309800b0fea 0x18c4077849c803b 0xc2409881551c0a 0x2e342a2407181d6) (w 0x1272066c5111932 0x3340aa8631024a 0x2c00e830901d6 0x33603b80d2803b))) (q (q (w 0x1ad411b8c710136 0xf0c1d887f505d6 0xe9c70783bb096e 0x36ec3d4871f0f3a) (w 0x235c2c28d5920a6 0x5761328511103e 0x5741948b8d11c5 0x1a0c46b87070b0a)) (q (w 0x9948298d59103e 0x1444010801d0e3e 0x56c03c401d8016 0x5de5c587ee8043) (w 0x4f639083b10279 0x9bc438810f10cd 0x1c5c2df850e821f 0x144436b8d9b0b1a))))) (q (q (q (q (w 0x60408d8630836b 0x1c5c317411b9e1a 0x2c6cd800903d7 0x171c2e080070b6e) (w 0x3ffc6824237803a 0x8de11b906a8497 0x4be23e8179025d 0x79c42383c90235)) (q (w 0x742db8ac08237 0x742db80088567 0x27cc83f85fc8013 0x137c2ec87f713ce) (w 0x9a47d142f98ca2 0x2840f289fd16ae 0x79c0fc884505fb 0xbe4544432590d2))) (q (q (w 0x392c125887f064a 0x1c2e585a11aba 0x206c00e85c70b82 0xec420f81dd110e) (w 0x110c00582370012 0x774575886683bb 0x241d8841f10d2 0x742e585a10016)) (q (w 0x33820eec2370886 0x21f400482f98dc6 0x742db800b03ba 0x14c11f41dd8886) (w 0xe843d989f30ffa 0x20c4413882f0746 0x8fe1b68e7d0d1e 0x3544fe804d1f45)))) (q (q (q (w 0x134c17f80a10452 0x1ff46db85d910c2 0x92c4ac86cb105e 0x2a244558d5d1c96) (w 0x170400385cb0b42 0x2c00e84430b8e 0x392c17e40d59036 0x7d444688491aba)) (q (w 0xec406a81e70416 0x2c56180091036 0x171c2e080070b96 0x7741a28237003a) (w 0x37cc543863081ab 0x35747258d048497 0xbf450588a085fb 0xec43d0824b083a))) (q (q (w 0xd6449988311036 0x35446189ab03e6 0x16dc00581dd068a 0x171c2e080070b96) (w 0x14d44538237003a 0x14447908f7081ab 0x171c2e080070b1e 0x8fa0eec00b003a)) (q (w 0x7ce4389025004a 0xc961a18aeb1129 0xca611f8df51129 0x184c812806f0ef1) (w 0x79c68c432b8332 0xcac3658329021e 0x1c24285a1064a 0x110c00e85c70b82)))))) (q (q (q (q (q (w 0x35429a88a7046e 0x7ca087c1dd04de 0x2c0878ce10f0e 0x1c24285cb0b6e) (w 0x110c00e85c70b82 0x9bc29a88a7046e 0xcac0408944821f 0x107c670839f03ba)) (q (w 0x33d4434834306da 0x742e5800b021e 0x43e06a82370886 0xd9402983a311b1) (w 0xdb411f868f1562 0x209c4f988310f66 0x13543cb41dd8d96 0x14c2ec80690576))) (q (q (w 0xdb40128df11562 0x172c2db88b919ea 0x171c2e08007090a 0x1a2c29a88a7046e) (w 0x20c43d9816101aa 0x1ff46db882713e6 0x16841a286cb105e 0x58a0f9c10f003a)) (q (w 0x5bc0b680f3026e 0x2eb481e416383ea 0x24a43e7816300c2 0x36dc492828103ba) (w 0x20c441787750ffa 0x7760fa83450d96 0x27cc3d880530cb9 0x58c406876d0ee6)))) (q (q (q (w 0x176449284470eaa 0xdb40348625068a 0xe8c2f3416383ea 0x114c1b280531752) (w 0x20043fb87b313e6 0x18940b181f5068a 0x77430f89572042 0x1a2c2218007090a)) (q (w 0x7cc30f88c680a7 0x172c2d0810f00a6 0x8dc00e85c70b82 0xacc06a8535114e) (w 0xc746fa838c80a7 0xacc1c181e716ae 0x1c8467082cd07ca 0x14c40d83b10602))) (q (q (w 0x742d0800b01aa 0x3892029c2370886 0x18c206ac511023a 0xe0c0aa8463024a) (w 0x27dc38286ff1842 0x2433280eb0be2 0x171c2e080070a22 0x43e0058053003a)) (q (w 0x29c08780530091 0xad2029c053021e 0x9443840a7841a 0x222c7088876804b) (w 0x390c842897e821f 0xf5c043905a823b 0x171c2e0800706f2 0x3dc4029800b003a))))) (q (q (q (q (w 0x14ec3b541638012 0x5340eed0391e06 0x6d44bf840f010e 0x2c288810f023a) (w 0x171c2e080070b6e 0x37d2087c053003a 0x1b8c097889b0b42 0x2c00e85c70b82)) (q (w 0x774318411d80a6 0x47420780871e1a 0x16dc00586e3025e 0x742e385c1000e) (w 0x58c0878f710dc2 0x22540f788b6821f 0x7ec49640818102 0x4214012411d9aae))) (q (q (w 0x46a012c081023a 0x1182040c6e3025e 0x21604284f9019e 0x7bc207884510ce) (w 0x204434887703f2 0x2c0878025000e 0x170400385cb0b6e 0x96029801d0b8e)) (q (w 0x2a9c53c8c8f1b21 0x3894637852b1a16 0x21dc5b08e11081e 0x2c288802501aa) (w 0x171c2e080070b6e 0xde2012c053003a 0x69c22f408180a6 0xc9c27b802f07b6)))) (q (q (q (w 0x33c18f402f8c26 0x3bc70281310a82 0x1ff42ea855b0a66 0x168428886cb105e) (w 0x103c7088025068a 0x171c2e080070102 0x103c017800b003a 0x1c00580811c22)) (q (w 0x9400e85c70b82 0x21242078084805f 0x82c0fa8d57111a 0x170400385cb0402) (w 0x12400440818b8e 0x2c0128081005e 0x39a004c053003a 0x1b2c07580710152))) (q (q (w 0x25fc4a1892d068e 0x14c0128081005e 0x170400380091b36 0x74c005801d0b8e) (w 0x20401780090d16 0x74029800b004a 0x3a743328fe28013 0xbc2e385c1000e)) (q (w 0x2c00e80250102 0x18c2004c00900a6 0x342c6478a791b22 0x103c712852b18de) (w 0xbc0048b611c22 0x2c28880250102 0x171c2e080070b6e 0x16dc5608053003a))))))) (q (q (q (q (q (q (w 0xebc3774009803a 0x39b405b80d6803b 0x13cc00340258426 0xbe1818e6d004a) (w 0x1842024c15b10d1 0x2914444405384ae 0x19cc65a4071829e 0x1b5c61d8b67052e)) (q (w 0x3c3a040c79b0512 0xb8443182230792 0x1fdc40c8a66810b 0x181c53740a989be) (w 0x7ec04280a913ce 0xf0c4448401119e 0x98c0408173136e 0x1b5c038879b072a))) (q (q (w 0x5ca05bc3410ab6 0x2dc3cd89d1072a 0x2de1a0855b00e2 0xe940cc8ab50df5) (w 0x53c03d817d0226 0x275406ac88b09d6 0x2de2b28341016e 0x1ff464e803b0d31)) (q (w 0x1ec40218adf103a 0x100454a87ad0f5e 0x2144db80a907a2 0xe540b982631112) (w 0x137c36b80710f36 0xe7c46781fb04de 0xe540b980810786 0x73201dc0710f36)))) (q (q (q (w 0x1e2c2d58d730c52 0x158c2ae82d90ac2 0x2a2021c20d09be 0x98c4db804308f2) (w 0x156c3cd8291072a 0x4041068fbd0dae 0xb74021407192ca 0x259403881310c1a)) (q (w 0x2914080820d1f7a 0x1dbc3fe80f480e3 0x10a042c7ad0f62 0x10e04283d106d2) (w 0x1b5c522828d119d 0x1e6c1ca80808153 0x21414982848103 0x2a541d1820d0202))) (q (q (w 0x2b443ba88010eda 0x21610681011192 0xe7c04281310101 0x156c01d80a900e2) (w 0x27445b286d08077 0x10a01dc5650076 0x10e080820d1f7a 0x2dc29a88a70075)) (q (w 0x33f401088d08077 0xa4459a40719a06 0x92c09880110f36 0x10c1cf80850dde) (w 0x25a44e9807101aa 0x159405b803b13aa 0x12201dc535114e 0x110c01d4043829e))))) (q (q (q (q (w 0x1b5c1098aee8093 0x2161e1815b0b96 0x218c5e48db90585 0x172c5d2867b010a) (w 0x2a427888cf0dae 0x2de522897c8153 0x1e8451d80db1191 0x20043fb87b30eea)) (q (w 0x83408085d91ae6 0x1dbc07f816e81ab 0x1eac3d690431476 0x1f3c2b08d010c1a) (w 0x4041068fbd0f96 0x16ac26c80d481af 0x14d445380a901ae 0x2a605b84f112ca))) (q (q (w 0xa4c14382b90d11 0x1ecc3d084ab0b9e 0xb0c7c088230fde 0x218c33d82e109ca) (w 0x233c2e580850e1e 0x1b5c4b28535114e 0x83408080b709e2 0xc8a073c0a9073e)) (q (w 0x1eac8218a950486 0x1dec78f83d317c2 0x136465387cf0ac2 0x2f8207ac20d0202) (w 0x71c64885611e3e 0x43e07a80d50b56 0x2a407383a10746 0x158c2ae8101041a)))) (q (q (q (w 0x13c44b28535114e 0x22248008049016e 0xf1c05b84f10872 0x10e444440a98092) (w 0x13c44e840b789e2 0x12602480a912f6 0x2ea054c14902fd 0x2ee04c809f0772)) (q (w 0x362054c2110151 0x13e405087b3167e 0x2f4443188010426 0x352050cf930bb2) (w 0xf2405440d58b56 0x1ecc3d082928153 0x164109802e81cf 0x46e7e1816f10c6))) (q (q (w 0x4766488f1f1629 0x3f1a024c0cb0091 0x4be2ad80491d26 0x4be09780e112f9) (w 0x4bc4e88fcb0091 0xc842fb8660829b 0x1a5402d80010542 0x20740b780190192)) (q (w 0x2a5451d876f0ece 0x18343d587ad0f5e 0x2841708bc90976 0x2e9446d88630cf6) (w 0x233c2e58aff010a 0x3ef425584d901aa 0x2dc0808341023a 0x1242b186e10a6a)))))) (q (q (q (q (q (w 0x4bc4e889651392 0x6636b814d0886 0x158c2ae83a1021d 0x150a02dc3410202) (w 0x270430a89b7003e 0x172c36b8ba513a2 0x16c00fc8cf02b6 0x12400c839f016e)) (q (w 0x4bc4e889651392 0x1cea00cc14d0886 0x30f43c188cf0266 0x4044b289b71cb2) (w 0x3fc01c8fc90682 0x2a5451d876f02de 0xf4430687ab0f5a 0x2dc1a081010dae))) (q (q (w 0xe7c1d1801e80b7 0x6415c82d900b6 0x4bc4e880490ab6 0x2e540194019829a) (w 0x233c0a3808315fe 0x7ec5e888631112 0x53400c820f041a 0x3bb40248613025e)) (q (w 0x366c65a40198092 0x138466f401f924e 0xce4be88632022 0x644c7855b003d) (w 0x411478f8f968093 0x20043d98d010746 0x1f0c72f405b8546 0x10a43f988630d3a)))) (q (q (q (w 0x2e940ad903b0cf6 0x172c4be86d70a22 0x233c35182a70966 0x1f9c3f687bb00b6) (w 0x8341a089d10062 0x263c4e48e431112 0x1e342b985970956 0x25944e4819b0dc2)) (q (w 0x124018897d13a2 0x34da02dc019131e 0x10a468290190e5e 0x11ac2ad848705e2) (w 0xf3414d89d68107 0x1f243e387b31042 0xd044b286e10106 0x1b5c4e88e431112))) (q (q (w 0x121465a803112fa 0x34dc198870e810b 0x27a46e984290cf6 0x14444db85f115ee) (w 0x20840e840a18dae 0x20c04287c7073e 0x1b5c4e889650dc2 0x32d4249803112fa)) (q (w 0x124c65a80a1090a 0x137c02d8485091a 0x12401889d112fa 0x263c7218889041a) (w 0xc44be85970032 0x1244e88019131e 0x275c339879a80b7 0x202041c6d7079a))))) (q (q (q (q (w 0x12cc6f98083073e 0x390c4448341041a 0x13041854081931e 0xb6405740838062) (w 0xf4401e81cb0eca 0x20c387839f1a02 0x32d41538055119e 0x1ecc36b89c90102)) (q (w 0x1fec40e88010f02 0x27444be84df0bb2 0xd0401880330182 0x263c7218889041a) (w 0x151c2a4854b0b2e 0xc44be805b08da 0x274400c898f0ab6 0x2a445f40198092))) (q (q (w 0x8340fd885510f2 0x291400c403d841e 0x126278896c8033 0x39c5718b3502d1) (w 0x200403087b30eea 0x172c2ec8d73119e 0x81c4b289c90b42 0x107a02ac34101f2)) (q (w 0x388c7ff850f0e06 0x1b5c22c8e810a7e 0x14442958c610062 0x319402a853e80b7) (w 0x3184296805b1112 0x22b4018897d09be 0x263c00f89d10a22 0x1854258897c80ab)))) (q (q (q (w 0x152040c9c10b2e 0x642ad88ad0ace 0xb043398c6280ab 0x33a40b98711060a) (w 0x156c041cde1141e 0x6602a8019078e 0x15600385f101c9 0x22246708c1d17a5)) (q (w 0x3c844444085931e 0x263c28888ad0143 0xd048398d388153 0x4cc23a9042815f) (w 0x1ff449287cf015e 0x114c3d687b10ede 0x2be1a0820d06da 0x1fbc01b84ab1df1))) (q (q (w 0x2e9c6db80f30002 0x1dd43fd811b1c7e 0xff422587c90f8a 0x218c80884e11a0a) (w 0x1ea40f181a10426 0xf0c0ad903b0852 0x14d40de86a30b96 0x83428889651392)) (q (w 0xca01bc97d0682 0x125c06989b70c32 0x323417584a30836 0x1ea43bf8089061e) (w 0x5e46078a410e7e 0x5842d08cb50b8e 0xce074897d1382 0xe7c0198c611a5d)))))))) (q (q (q (q (w 0x25f401b88cf015e 0x157c2b489651392 0x8344c78511115a 0x15942b680a90682) (w 0xce2ad801913aa 0x6447438a6311b5 0xde2888d331982 0x15944c7855b0066)) (q (w 0x644ea856d115a 0x22628880a08067 0x10b40f087b50819 0xf4c16e85611e5a) (w 0x1fec3d98adf103a 0x2861d088010ff2 0x15842d08f570a19 0x2a615185d90cae))) (q (q (w 0x27244e080810141 0xe84054898f12ca 0x2724057839f0746 0x274426f836d12ca) (w 0x25f40448341041a 0xe444674089931e 0x303c52040898112 0x1ce40448dd1019e)) (q (w 0x157c4c788ad0066 0x27542b2856d0ad2 0x642e883c70ab6 0x2266f982ec8067) (w 0x37cc04481990e7d 0x2a61ec851118c2 0x2a405bc40f0609 0x2a62ad83d90e9e)))) (q (w 0xd0405780a10bb1 0x28630e84df06da 0x15a42d08d550992 0x251c4c489870abe) (w 0xc98aca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25994340227052891329839108),(3,14631420108),(4,1761401),(5,1736825),(6,633901773564567417596147302600),(7,4362502177),(9,1117018615965098104),(10,8892344071655890952345),(11,106691098164737344025075717),(12,76472490731062278247424053),(14,118210453299335),(15,76473708761174326143262840),(16,1080985970789564575),(18,596752993067360545410701729928),(21,123709487890585),(23,72845824132860907231518856),(24,1139542661550219465),(25,74961333456543991779041333),(27,614091105383716181221307555960),(29,2676382099893111314130579908620409060314325045),(30,64987584930892044439134241),(32,124824173590529663033212935),(33,118207633670168),(35,12751806599),(36,136903425425480),(37,122607224676495),(38,113260906135695),(40,1013430327111311517),(41,1062977070777794693),(42,8412683684794829283475),(43,12986944727638216351775),(45,626472622134646591618190352504),(47,12013690932),(50,279803768465896889575868178452),(51,3910993502292075184158),(52,4612122919274396745760),(53,596751481799333505087938134161),(54,594278322172976425204461052049),(55,10268778631),(56,1135039061922119710),(57,13490004103),(58,15369510964),(59,9731907717),(60,1080985970789564566),(61,10268852361),(62,61148990978940426901694131844099612745),(63,13490004101),(64,1117009813630230633),(65,76473745560084131064545333),(66,74961333816876494001700888),(67,13490135177),(68,9187559535227901886596),(69,7379382258550462029958),(71,125907571703941),(72,594280135008082811167705833496),(73,386578382959305066761281567924922548912145),(80,6277794502699178505326951514566616220848252637283554439716889),(82,1008892088639037473),(83,67405547408241969445740569),(84,1121528263040737373),(85,9150616501986083668020),(87,1393940870750453478199875775019644083323002905),(88,41875550210098091536785721535666323480),(89,936843840987472005),(90,53199193144132843315757192),(91,8855441576309284217029),(92,239462751297638124488455102697303757920468976867000324),(93,549693740342265190276438007928),(94,9335133488917425873097),(99,4543792129817546187739591055704160),(100,2486825767698793974000303342299168583929208864),(101,139104395911325),(102,7674638247921714299013),(107,84566322259472694372881920655630792495784439505477657),(109,2084433416142897909742993993735724590442824603023100272649),(111,83023128215684),(112,1139543211305935005),(113,12953460911),(115,130868618302243909614698516),(116,14698602696),(117,14429511732),(118,968358592548855860),(120,1139543211775811797),(122,692767311949600312303147154509346795430231103487808364569),(123,16712081633),(130,9150598493086072537208),(132,84122639949876),(133,959350843269759108),(134,86321663205428),(136,117107988783156),(138,64987289931640292439728278),(140,84122639835188),(143,86321663090740),(145,103364361756724),(146,117107988668468),(147,5756068780064155664437),(148,12885614656),(149,954848893111279669),(150,954848892909838389),(154,1139536614906896470),(157,792374714829082662683344609305),(158,1085489570417017025),(159,720663361822580884),(160,8560257634634988650649),(162,117658012811350),(165,96768030285959),(168,9150296712871999447073),(169,122060220391571),(172,139104395968575),(174,8892344075504383074357),(175,12953559092),(178,693272114366997164340728242193),(181,8449568138800999235717),(184,1085495065156059188),(186,1080989818140762265),(187,500914421603254818385349629581941365145630),(188,981901830580838533),(193,860291443683680392),(198,125908376821812),(199,118210453282969),(200,986406530189959325),(201,68010194902618253036880031),(202,139104395993303),(203,1080987620057096385),(204,1368199),(209,123709487783988),(210,70125999572398989697589393),(213,12544240884268099248148),(214,37782916796576829731733536),(215,343044673393471117952263382523728448651398),(216,9150287705672744706081),(217,130856783429807),(219,544751954929949145337651363976),(220,4462669912998103529001676059066508),(221,74960521948436180108910645),(223,2271810634803806764752606127603721),(224,84630858139284993449574408),(228,152464114477142015958780081212701322723377),(231,8449599695888791609477),(232,911199434968975911435071455312),(234,111225344855152483302383633),(235,1013428127081701529),(236,15385147554160794050585),(237,309519165776233357734404456468),(239,15369142324),(240,111225344855152483705151561),(242,869299194304897169),(244,633901168511330271976549441736),(245,1139542661550219457),(246,25942836127355921462632722268036149248402267545620),(248,2292169798806215334382848591446033),(251,9335133488917089878173),(255,16979959860),(258,12987016787981905403921),(260,37783101313542317509124113),(268,136903559970902),(269,16980123808),(270,131956496130201),(271,34155733495837676966182929),(272,16980385985),(282,9445818456957498294417),(285,118211795820697),(292,1315079681447600132),(293,1080982120820686980),(294,564561111289226873199542313024),(295,11611185285),(296,15369347237),(297,11074052148),(298,15369281588),(299,15369281669),(300,34155733486841470478614545),(301,7674624744820420255880),(302,8560320682279919001733),(303,517282369375194297971451101774061398040608),(304,12987016787981569875985),(306,123709488275657),(308,1433767),(309,1085491219684491454),(310,1085491219684466845),(311,548888),(312,153825243599987664419887988331581316194313),(313,122060220711059),(314,15637815463),(315,139104328622237),(316,968386083560874137),(317,96768164659336),(318,127555161342116),(319,127554490237064),(320,12987070831177366765599),(321,127555161325704),(323,3910993502291873857566),(327,12483674284),(330,1711436584655921197),(332,17181909221),(335,107605171312670934074556420),(340,130307698565256),(341,1153045214430683296),(342,16980361409),(343,623994625882498190455237836953),(347,8215247431306696700396243467370527),(350,118210251923508),(354,1711436584052023349),(355,8781650084318647132317),(357,1080982121559097497),(358,132504104599712),(360,131951194415241),(361,131402243891334),(363,46528172743608912552292250397331161113),(365,25692072022796618007052313),(370,132506050896029),(371,31133566511757490439618580),(372,11879702673),(373,16174760113),(375,9298244486774427713589),(377,12953460909),(378,11879686289),(379,16174686381),(380,968391031296368793),(381,77380144830927622167339181),(382,72543482236209429071765638),(383,12953460881),(384,16174817457),(385,16174686353),(386,131956362371276),(387,131956496408733),(388,1466420),(390,123709487751315),(393,15034138720),(396,37782510945682611908288544),(406,97867541938228),(407,103365100077108),(424,2040001),(425,1153039715530186911),(426,9445818456959310553295),(429,72543482177653835339899033),(430,517249969199440316075822910370519823327278),(431,140753663172765),(439,16175145189),(446,103915527053364),(447,139100905914420),(451,77379997225455333127299232),(456,140753596244127),(460,5111711971772292256281481385705525),(461,15369470004),(462,118210923126931),(466,136898996650116),(467,9445818456958974992544),(468,106115691282591),(469,1135023664799686749),(470,125907034955828),(473,968380033428299912),(474,140750441652369),(476,12819202207),(478,8191196629828961018006),(479,9150598491985956544632),(482,623994323171292798251346698293),(484,10268844169),(485,87971199107217),(490,1008927826794635420),(491,16175145161),(492,122060556394709),(495,9150598490336890331256),(507,11611185204),(508,87971199107207),(509,16712016101),(516,11953868503918762827780),(522,90170222338100),(529,564563529583925776382690467982),(530,1080973871396167761),(533,3579060206902842753046),(536,28412966823206172338888711),(540,9150553444991278194808),(544,37782510945678763281874961),(550,2150158270771006118234128973406212),(551,140753663172796),(552,99135754491495030840303621),(553,96718677692073663508422681),(555,14430150815),(556,9150553418602596302968),(557,37783101282034713646080029),(562,2040037),(567,15053020595190753755202),(576,71947000852865516886930954671024709652),(580,37783101291044112729448477),(592,8265100697514684645472),(598,13577312604388730724423),(601,626472621212241802047096029268),(603,1564844),(607,1117015317967151224),(609,7637744768020833730696),(610,118210923012233),(612,116556286296088),(616,1085491220020125904),(625,4612194980717128228937),(627,2271892346101135253292025345753104),(628,123709689569481),(629,118210923012243),(632,2040009),(638,37782068079683264107937804),(647,633901773896658352168087757010),(649,16712016073),(650,14020088505352818434077),(653,14020088499305101885472),(656,562996686222499865),(659,309519165813126859626725679133),(664,1139532216055480455),(668,16712081641),(679,140754468872385),(683,136905305628891),(688,2292174755704676234238833057022001),(693,12986944719391476154397),(698,77380144799411770892738717),(702,10268893316),(704,4612122911575734722585),(707,72239811696550850480668805),(713,9445872489157440684189),(714,9298167940976609992911),(715,136347026006089),(716,1135030266232471708),(719,99136086640974748669124625),(728,87421308928086),(729,72543740499637508886487197),(733,1085491220020060320),(734,1207024624592855044),(740,12617809972),(747,14362550358),(750,132506252402860),(753,4095636594410358423596),(760,1868003),(768,126035128889805807785943092),(769,15385147543165073793044),(770,440751388853116100960460701748),(772,9335133488917090214041),(775,15638241481),(784,132504641609863),(792,9798992004),(794,12986944724889504325663),(795,7932969243190951665821),(796,80273342496888),(800,386601978054487695099226113023435073650719),(801,16710942784),(802,74961592138863465278144584),(804,279796514173050885457527865361),(805,106389641527147772424486943),(811,309519165997544756919495245870),(813,13134644787616005136429),(815,307042983687519092713074475052),(823,309517654655852341340592898077),(826,1153060607929049303),(827,1135039063399170220),(828,136903425425432),(832,76473708644076886600949880),(836,131957436039342),(845,1085493419378843841),(846,6653244428708837631189820144926745),(847,623994323614149801949261340872),(849,120410818732189),(850,12752142471),(851,9187446938089788342425),(852,1013427027099984005),(854,87971198992516),(858,1153054011127627949),(876,11007066164),(877,968361891352223894),(879,12953239604),(881,968391030826279047),(882,1711436585126076507),(883,1711436585125765173),(885,13134590746619634556964),(887,14429962375),(888,117108257243269),(908,72845344589564887233036424),(914,999917329071710357),(915,136904230961248),(918,1157564208629350464),(920,1085495064552153221),(922,212523987742980980700956184073507477238047535863595024),(925,1751936540138848260),(927,968391031296016518),(928,1787965337157812228),(929,9445867978959803875478),(930,1751958533056086060),(931,1823994134176776196),(932,1842008532686258180),(934,1878034033720860692),(935,120960709206212),(936,3514653),(937,11843318661460032880688),(938,14352044320389790793794),(939,16644833376),(945,81304430810679363213336642),(948,118210453455007),(951,3449113),(953,3514649),(954,3547417),(955,3416349),(956,8892375596850195144840),(957,262470492037476332793191841836),(958,3547421),(959,118211795296391),(962,3252517),(965,1783483730447679532),(968,1842030525603495980),(970,56494056015493839417948360825565659140),(973,1409174),(974,9445746393867244601534),(976,3547445),(980,13423403151),(985,3547457),(988,12953575596),(994,3481929),(999,14610298737421724516418),(1000,87421241819256),(1001,309519165776233371479642218513),(1002,959353042561540209),(1003,139104395911375),(1010,11363757331797856657428),(1012,90719508168756),(1013,6493974577307047788679),(1015,262472003637517751443241058334),(1016,106114550235188),(1017,549709758609375084113002791032),(1018,122060220833945),(1022,3514721),(1023,127554490122376),(1026,3449189),(1027,3481957),(1028,9335137992516717682876),(1029,1044939029345517732),(1033,136903425990740),(1035,138555176222816),(1037,14429986951),(1038,3481969),(1042,118211326083272),(1044,123709488251030),(1045,77380144848956865694474416),(1051,136903425523796),(1061,1139534415213011092),(1077,623989487689469876100127727749),(1079,37782658542155949306093600),(1095,123709488275609),(1097,257522661590296898781246423072),(1107,876630),(1112,279805884528888644087987830792),(1124,84627943571747291191779350),(1130,689132665597231156),(1131,132506252443855),(1133,1117012568181407864),(1134,118211795869846),(1136,111225787599526599590420497),(1137,1130509070056456244),(1144,12987070831176628543513),(1155,117108659953811),(1181,8302034753246343700625),(1192,123709488152729),(1203,1116972980930379896),(1212,15089828501747556081668),(1221,9150431820312004722740),(1246,11806776430441095692320),(1254,500914421643819640010504582637496452988972),(1260,240188175866946180767973294100),(1262,11745280052),(1265,1153027620230111281),(1266,1153027619291390109),(1267,3416421),(1271,118211594543302),(1272,309514329667054482995764502548),(1273,3416445),(1274,37783101264009320020279328),(1280,124807187562548),(1282,1013428127551529110),(1288,139102986444957),(1291,227799103182078234648912281620),(1293,141295566651456),(1296,1153043563350843549),(1303,30528956027997586176090129),(1306,2040049),(1309,3416405),(1310,1589839394448777236),(1312,118211795796118),(1313,106115557081140),(1314,2072825),(1317,3449173),(1322,118210990170247),(1323,1013428127148458119),(1326,12986944727637813633041),(1330,67101249760377172994998414),(1337,103364630306868),(1338,117110606028852),(1339,2535581005434293326926522182180889),(1344,120960709206164),(1350,959364588843016244),(1357,18135953568264067204956180),(1358,12581062299976127127581),(1359,2924885),(1366,29319845709414273399390228),(1372,1139543211977195725),(1373,703187724824897537175839735820),(1374,4612068855185596981273),(1375,309517654212968340239942066196),(1379,37782326334113491791937556),(1381,905329638242435217),(1383,1157562007659642944),(1385,84122706968597),(1391,3449161),(1392,257520848090832965900827885576),(1394,257520848090801439051752808456),(1395,1153060607257886927),(1402,4612122918174146920480),(1404,14429708340),(1407,1139531116677685405),(1409,229254349103172),(1410,37783101291044113199308873),(1416,132504104444057),(1419,1531274456545533977),(1420,12987016787981905764384),(1421,959382182840967301),(1422,139103322169534),(1423,16845750444),(1429,107598382910851808221372437),(1430,37782326446708430479990809),(1431,563009333223923732),(1433,4612122914324849532953),(1434,2150098845719631791801134525636612),(1435,37783101241484723672686624),(1436,8855464086055177527368),(1440,1031422181739896884),(1441,4612100396326712680473),(1445,34155733486841473699938324),(1446,99136086640987943144570948),(1447,940931148534558564588303261728),(1451,106115557081245),(1452,1080973874617458752),(1453,279807698323500492044639010848),(1454,279807093712985204193264795680),(1458,141303955292272),(1460,10330793705214771929108),(1463,103366039478324),(1466,7822320286348798533641),(1467,2695449),(1469,900799097895395409),(1471,240188175866946180767973277704),(1472,117111747141780),(1473,864776896871931929),(1474,2793753),(1475,1531277205459083284),(1479,154487558414356),(1480,125904350126132),(1481,1130524467044843668),(1485,1153060608935444654),(1486,472918787079029052231194509337),(1487,950370032562618505),(1488,122060220833942),(1489,37783101264017566357487648),(1493,60453633577601448048566417),(1497,137454121820307),(1498,1139548705977974836),(1499,2400525),(1500,1927573629621936148),(1503,29319845709414272392757277),(1504,16040476847),(1507,12987016787981905371153),(1509,186926976696405),(1510,11141300276),(1511,4612100382582011887636),(1512,1117003217701371920),(1514,96718234826099057001496593),(1518,309519165702374326594508857369),(1522,96718677547953526690521113),(1525,37782916828106975731023932),(1528,68725181423645),(1530,1531292598487195668),(1531,1531292598487195673),(1533,139103322169557),(1535,2150128559605231334346751075393563),(1536,227806659411078104409348145160),(1537,8264825944947502260245),(1538,12953116724),(1543,1117010915222388856),(1547,16711983305),(1548,562996686692261913),(1549,140752387981484),(1551,5608481308422950846488),(1552,12751913012),(1567,12953469094),(1571,8560320698774203703348),(1573,1153045214095024288),(1575,77380144817427818401366191),(1578,9298185943824139460677),(1579,8191129075284660371601),(1583,1031441424602669108),(1584,120960574963845),(1586,5756068781163868618805),(1589,562996687027806228),(1592,4624916815565301358699710700879925),(1595,4612194978516762591264),(1598,1878069771674361916),(1601,2535581005434108737882547497992209),(1605,9298059818841827450941),(1611,106389641527147772022104089),(1612,10067542068),(1613,102762421323924269040902169),(1615,1265562078530797588),(1622,12986944727088862855199),(1625,3579091739247865233428),(1626,1117015317564457080),(1627,77380587624848482993946744),(1628,139102650900639),(1632,118211594543305),(1633,1080950232232017972),(1635,139103120662718),(1641,12987070831176964505632),(1643,702645114753835061),(1644,9150553421901131186296),(1648,968391031296041094),(1650,96717644530288698296041501),(1652,139104932839644),(1655,1535760462040702996),(1657,8892344075504718160017),(1659,99135754595081671299113028),(1661,140754468659359),(1664,8194885795656482901275589967519776),(1668,108312969494662),(1670,99135754568056224505602065),(1673,37782510914157413711216669),(1677,137454256013490),(1679,12987070831176427577376),(1681,72845418376549429549342860),(1687,9150584977888807780472),(1690,68916815457832183499653268),(1691,999917329072046230),(1694,132506050896044),(1695,13134644792563942072388),(1696,1153027620096680081),(1699,140751918473423),(1701,8412674679794329354372),(1706,1004420928631373854),(1708,122060220833990),(1709,14429864095),(1711,111225787599528250737033264),(1714,12987070831177568526368),(1717,116009483796532),(1718,13134644787616005333065),(1720,633898146086069234766967914630),(1722,1878069770600489028),(1725,138546787024920),(1726,8560226111637156855941),(1727,309519165702428384634585186336),(1734,1153058959668265166),(1738,122060220735623),(1739,118211661054084),(1742,139104395583647),(1745,15385147538217069944852),(1757,114912388505734),(1758,12138466567739165966416),(1759,16980582625),(1760,2040033),(1766,1010191112170186327141122588703),(1768,990909029500035205),(1771,9335137992517186986129),(1774,118211594215559),(1775,16712081637),(1776,16980582641),(1777,16644751480),(1785,131955824976004),(1787,84627500890423567606530065),(1790,1589824000480419869),(1791,37782510954692559136620573),(1795,118211795476633),(1799,123709488275606),(1806,309519165702428384634584989728),(1808,120410953269398),(1809,118211594543254),(1810,117112082899092),(1811,237502900961340),(1812,12986944727638753157151),(1813,16712007905),(1818,88556251396616849887117316),(1820,113263121064103),(1822,1015895),(1823,84628386370167902683971601),(1827,1153060607593439420),(1829,1080981019094589574),(1830,96718234826097957221376017),(1831,14362574876),(1834,120960574529683),(1839,111225344864159680946511889),(1841,2695489),(1843,9150598476589773553692),(1845,990910129816969369),(1846,72845344589573134576918664),(1852,1031445275377049801),(1855,1013428127350202515),(1856,14698602646),(1861,8892375602350102446216),(1864,8191322737215597158545),(1865,139104396026076),(1866,118211795869897),(1874,12986944728737324982289),(1877,16108085391),(1882,1878069770600488980),(1883,309519165776233357734605922340),(1886,130568600713360667660787765),(1887,544758000333796956032067608629),(1892,12987016787981436035104),(1895,16980492481),(1901,137454927200428),(1902,123709756727446),(1906,9150292209824074612856),(1912,14899929235),(1914,1153060608667254963),(1916,8191322755910046236806),(1920,106390084249006641368277023),(1925,999917329072111816),(1926,968391028141875336),(1927,118208238657672),(1928,1753209),(1932,1139534415213011077),(1937,29231426687488808817556849196952186265974580961305),(1940,279808000370424893023302664236),(1942,14610298723676822274079),(1943,15384967396431199903769),(1945,140754267390145),(1950,132506252222621),(1953,140753663410348),(1956,84626873552489231146950663),(1958,14020088505352482988085),(1959,14905446628856040955950),(1966,139103322210519),(1972,84627205701971148200394772),(1974,16107044951),(1979,9150287705672744869909),(1980,1135030266232430748),(1981,13422485576),(1982,141303955112000),(1985,12819341489),(1986,671105071203450965),(1991,8265145769249046364316),(1995,96718234826097957221539872),(1997,9335169517714511872120),(1998,111225344864161882050142255),(2005,131957436039335),(2006,9150666049822886010953),(2011,9445872513899338244253),(2015,66498779238544706290983045),(2036,1139542661952872654),(2037,8449599697538193727694),(2039,15089733919008555704326),(2044,8560302672830822645896),(2048,1116998264529788953),(2049,118211795402847),(2055,1315106069726666765),(2056,9150485859658302169097),(2065,529902414494705247877689942041),(2078,14647043593583743614985),(2081,14647012049144898576388),(2083,7822284264151601283133),(2089,123709488251015),(2093,8892375595753301155976),(2095,2150116177182228783602249391816713),(2102,123709487784083),(2104,106390084249001693230407705),(2106,8052809881137044401664887366008850),(2108,309519165776233375327597371445),(2115,8117535783463834329221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722122 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158432b87531e45 0x2bc2d583a30742 0x187426f83410142 0x157c2b484c90143) (w 0x15944a38989130e 0x3241e18020819f 0xf44b680cf117e 0x2a41d58565131a)) (q (w 0xca010c0190066 0xea010c02109e2 0x270c1d5897f0c3a 0x2a4010899113a6) (w 0xcc27880190066 0xce200cc033146a 0x861dc828f061e 0xce45281171101))) (q (q (w 0x33a43888fb70609 0x1b5c388850f0dae 0x53c36d403b8a22 0xe8c1d080f4807b) (w 0x260a054c4d901ae 0x156c6f0803b1b7e 0x2dc063403b8032 0xf643a785b7102e)) (q (w 0x351c0f48d8c816f 0x155c2db85e509d2 0x2dc4c180c98e36 0x1c6c15540b7946a) (w 0x2dc7358983044e 0xee00c855b0076 0x1c9c5ee84651345 0x291440b887d0682)))) (q (q (q (w 0x25c205bc0190076 0x14e428989ab0fa6 0xf411188590da6 0x2dc23289a3134a) (w 0xec00c8a45102e 0x2de07b80c88077 0x15201dc55b0076 0x1cfc7118e79081e)) (q (w 0x318466b8c65024e 0x156288874f1502 0x32602a80b71305 0x22842b88083102d) (w 0x20e05b83c70ab6 0xec00c855b0192 0x2dc25089828193 0x156c01d80c90106))) (q (q (w 0x6a41d3403b8032 0x20e42588090e56 0x574064ce4b0a59 0x263c28885b720a6) (w 0xec00c89ad0ab6 0x39b40a88b68819f 0x8ac18185b9020a 0xd040b288631bae)) (q (w 0x167a06ac8890202 0x35e1a0816516ee 0x96c5d5827305a1 0x1a072ce9105ea) (w 0x85c2dd871f0aea 0x3de10b81f681eb 0x192443183df01c9 0x2224080834112fa))))) (q (q (q (q (w 0x27541b689d1042e 0x16dc02880f501ee 0x156c02882170326 0x6401d89ad019e) (w 0x32c0ec89d480a3 0x25f443181650eda 0x22241a0826d19e6 0x8ac0fb40e58b6e)) (q (w 0x3eb420080d710c6 0x2f409a897d136e 0x3944e888890a6a 0x156c00c89ad019e) (w 0x9c40b740d78076 0x1db41e683d302d2 0x25f430180f58f56 0x4041a089651392))) (q (q (w 0x14a07bc36d1112 0x26dc327860f0832 0x218c31c8bdd0412 0x3dc49d8d951de2) (w 0x3944e880d713aa 0x16dc02888cf02a2 0x156c4448341019e 0x14601d8019135a)) (q (w 0x14401ec2270079 0x14600c803b135a 0x2ae433a8355000d 0x3afc29640538e56) (w 0x2c745ce898e819f 0x35e1a0836b17f6 0x263c28880cf1c1d 0x35c4ea80e58ae2)))) (q (q (q (w 0x26b42ad88890362 0xec02888ad0032 0x3fe11883ca81ef 0x235c28084fb1049) (w 0x1fd44c7410589a2 0x16dc7ae89d50ae2 0x26b402888ad01ee 0x662ad80190076)) (q (w 0x24bc49985651281 0x1ea46dd80d08077 0x2d617480b480a3 0x3464e985651319) (w 0xe946ee8a350111 0xf6463080551caa 0x3de2ad803b0a22 0xcf435c8fab0e11))) (q (q (w 0xd4407b410f8672 0x7aa07bc019148a 0x6449f855b003e 0x2844456401f81ee) (w 0x156c49f811b8ace 0x644d6801f131e 0x1dc0db401f81ee 0x47610a8fbf0132)) (q (w 0x2b92093c2150c6d 0x4be4be88632022 0x12d47d68dbd0d39 0x4743f7897d0972) (w 0x272429a81bd0b66 0x16840e789d112ca 0x2e4c40e81d0826b 0x7c471f83fd0ee2)))))) (q (q (q (q (q (w 0x2d5c2c381b2828f 0x8a417f8fbf0132 0xec40a38863029b 0x26dc32881211112) (w 0x59a0a3c8cf039e 0x20643ba89e71656 0xb40dc41519046 0xd2c36e8b9307c2)) (q (w 0x19ec794870f0e1a 0x5446af869105be 0x27043288121000a 0xec40e789b712ca) (w 0x1f433d82c682c7 0x58c0a883b10d22 0x26dc32888632022 0xec40a68443039e))) (q (q (w 0x27444448fad028e 0x2e4c387407d839e 0x2d6c570867b07fa 0x4d443190110416) (w 0x4842e583b7023a 0x25f47d689d109be 0x1f208ec1cf1ba2 0x16842d587cf2086)) (q (w 0x137c00889651392 0x7d44e88dd112fa 0x4ba03ec889119e 0x1e4c25682e30182) (w 0xafc14a87450ef6 0x27cc40e86e71abe 0x2d6c2ec87f70ff6 0x47446781f500fa)))) (q (q (q (w 0x25944e48019127e 0x19442af85691112 0x3eb44e884df136e 0x22b40e78dd112fa) (w 0x27542b2898f0ada 0x156c07b89ad003e 0x206c1d8824a80fb 0x6449f807d023b)) (q (w 0xe24227407d81ee 0xb948438cb4825f 0x15944c7856d115a 0x156c4d6801f13aa) (w 0x3dc00c893f00fa 0x4be390812e826b 0x4bc0a3cc0f0f35 0x27542b688ad026a))) (q (q (w 0x24fc03e89ad003e 0x3faa00fc0f70032 0x114203ec5af0b6a 0x39445640f78806) (w 0x24fc11089d50ab6 0x24fc183801f0032 0x34ba072c01f0032 0x3be2097c511039e)) (q (w 0x144429680cf19ae 0x22b42b8898f06aa 0x1cdc11089d50ab6 0x39400c893f003e) (w 0x7c22185b71e7a 0x33e0728019127e 0x263c2f785711ccd 0x27542ad82650a02))))) (q (q (q (q (w 0x25f209ac7370442 0x24fc0728135019e 0x7c05b801f0032 0x1b8c085401f8ab6) (w 0x263c288852d18c2 0x156c4ea811b019f 0x7c00c893f135a 0x5ec0a1807a81cb)) (q (w 0x89408dc01f0302 0x15b44c788ad022e 0x7c4d680e50aca 0x42a072c019127e) (w 0xfe2085c6e30d52 0x22b40898ee508b2 0x46c085898f0ae2 0x39411089d50466))) (q (q (w 0x39600c893f003e 0x24cc2b68a1b0da1 0x42e00c80e506a2 0x22547358a450075) (w 0xd4400c855b0216 0x2da00cc01f01ca 0x6607280190ab6 0x34a00fc07f0505)) (q (w 0x27477a82d10936 0xb3c16483370472 0x32dc5cd80051d56 0x47476783b10436) (w 0xf1c3708a1b1972 0x3965d1897c816f 0x263c2888c610239 0x25c2a687628217)))) (q (q (q (w 0x139414e801b033a 0x37fc5e7877d09ba 0x42c7138d1309fa 0x6405b89d506ea) (w 0x8044e889651392 0x222445680f9135a 0x129c16880d2816f 0x3aac34482c90472)) (q (w 0x86c25f8f8f000a 0x32e4156811d1d9e 0x42e05b81eb07aa 0x233c32581890ea9) (w 0x124420484570f6e 0x1ff455d819d1a7e 0x20ec41f877d100a 0x76c28a82471082))) (q (q (w 0x110c00989b70ca2 0x272400c89c101ca 0x147407c820112ca 0x42c2cc89d506ea) (w 0x26b444488ad016e 0x38c01040b793a2 0x86093815b05e6 0x34da085c277016d)) (q (w 0x38fc34e81310852 0x2732060c97d0182 0x171c17e41138dca 0x4c418b81668237) (w 0xff408d80790182 0x2b7c43190111a1a 0x20043fc81e50eea 0x25f40728b1906c2))))))) (q (q (q (q (q (q (w 0x7d41d8881b0102 0x644e88021119e 0x3a540c881788183 0x25f2060c11d0182) (w 0x964431411b9696 0x644e8810100da 0x1b42d08cb280db 0x3044c781010236)) (q (w 0x233c0fa89d10032 0x2dc08589d50042 0x153a010c9ad1112 0x4f2036c3c70e5a) (w 0xf5c00f40b78b96 0x18e4147824f016e 0xcf4188830f04d2 0x56c00e83af0ed2))) (q (q (w 0x2fc066401d8602 0x32d42e3863909fe 0x1e6c6b883110562 0x274069401f8672) (w 0x12e65a804b09fe 0x1a0c169871911b5 0x34f438686dd0562 0x303c03b804b1e66)) (q (w 0xbbc0d78239003e 0xb34227881b0762 0x1b4180801d0e42 0x13845bf401d8042) (w 0x7e4be88632022 0x3a540c8858f000d 0x1c841af4037806e 0x417a00ec021003a)))) (q (q (q (w 0x5bc15d834d01ba 0x4ec0ce83d313b2 0x8341b580f919ca 0x1fcc25987388043) (w 0x172c1098391022a 0x233a025c51d0786 0xe4030804b0172 0x2764073816f0262)) (q (w 0x84456820d003e 0x1ecc3ba87a10efa 0x274426f8c971002 0x26b449f900112fa) (w 0x1b600c89c912ca 0x5b401f80811161 0x38fc431403f80ba 0x6f40ad80010096))) (q (q (w 0x12e4d689650a6a 0xe8c7968f4f1f2d 0x1d04680804b119e 0x3f4079803f0e8e) (w 0x84456820d00da 0x1ecc3ba87a10efa 0x274426f8c971002 0x26b449f900112fa)) (q (w 0x8600c89c912ca 0x28ec0108b17131d 0x644be8c970fee 0x864d6893f13a2) (w 0xc44ea84811d79 0x272400c8013136e 0xc644480f913a2 0xc44c78cef162d))))) (q (q (q (q (w 0x222400c836b01f2 0x17542d082d68063 0x210441f87750ffa 0x1ce44db86511e9a) (w 0x64340801313aa 0x24fc4e8820d2002 0x28ec3ca4013935a 0x315a00bc7f7002e)) (q (w 0x176c43184d304b6 0xe402c8017178e 0x172c5c788c902de 0x6429a81bd02b6) (w 0x2a200bc10112ca 0x83476485db195a 0x232406d816e807f 0x1ecc3ba87a11476))) (q (q (w 0x233c01f88010fee 0x4c4c78101002e 0x842218031115a 0x25944e4801913a2) (w 0x7449f820d2002 0x285a009c9ad1112 0x3c2000c00101ba 0x20044ea85d50b42)) (q (w 0x643b687751b46 0x6429a8000802f 0x15c6e6400192ca 0x3392010c5d50ad6) (w 0x20043d980e7166a 0x409987490042 0x3da40b7803900c2 0x25944e48019002e)))) (q (q (q (w 0x24fc07c836b041a 0x16840ac4001a002 0x83400c85d505b6 0x2ccc4ea836b1bfa) (w 0x24fc4568001131e 0x4c4d68889003a 0x97c2ed400192fa 0x27cc3d888010baa)) (q (w 0x863b687730eea 0x1c66c80bb1a45 0x84c012806b00ee 0x3a42012c3030d46) (w 0x168426988cf04b6 0x114c2ea85db038e 0x5bc3d587f700b2 0xdb400f874d02d2))) (q (q (w 0x644b2820d0042 0x218c2698024803f 0x172c00c8a5d0bb6 0xb145a78066804b) (w 0x1ecc4f9845307a6 0x6f401288010fee 0xdb410689c90032 0x41d2012c0cb13aa)) (q (w 0xa0405787cf038e 0x842ea8d1f00ae 0x2cd40b64031841a 0xf4c5a783a3037e) (w 0x1fdc3d989f308a6 0x9446780311002 0x7c07780fd01e6 0x32c4ea836d0042)))))) (q (q (q (q (q (w 0x40044b289c90032 0x1a2c4d6893f041a 0x32c4ea401f92fa 0x7c4c78b33004b) (w 0x4c00089ad127e 0x32d2000c889003a 0x4c402c8ba120b6 0x400400b8f6902de)) (q (w 0x5e07c893f041a 0x5c4c78cef0a45 0x24fc1b590010032 0x22b200bc3d701f2) (w 0x275200fc017006e 0x7c4c78b3301c2 0x400b88ad127e 0x744d688890026))) (q (q (w 0x4e0c4844c8003 0x439183b10f39 0x275429088ac802f 0x5c4c780010442) (w 0x449f83071112 0x281476e8006802f 0x184412e8676800f 0x200ec60f011e)) (q (w 0x5e00b893f032e 0x326a00fc7370469 0x4c44db8167170a 0x9ac6b8898f0d36) (w 0x16dc40d83b102ba 0x7c431901103fa 0x25f479e88ad01f2 0x439b88890032)))) (q (q (q (w 0x7e49f80170602 0x1fc1418d091d15 0x1d0a018c3d70c62 0xc473f815505f6) (w 0x20ac1c3822d0c42 0xc0400f850107ae 0x24fc00b87370442 0x35c00040178002)) (q (w 0x5c45688890362 0x1e148078ac6803f 0xf3416c834d0f16 0x1eac0ce819f17ca) (w 0x2ee43a68b370ea2 0x642f9801f13aa 0x6c44e883411392 0x22b41b5888901f2))) (q (q (w 0x31c44144031802e 0x44c785111e32 0xdc6778c9a806f 0x3e44be83410032) (w 0x5c456836b1112 0x194455f4037936e 0xc44db803713aa 0x6445680f906d6)) (q (w 0x274444480170682 0x42c58f5c8063 0x2cb44c740378062 0x1f409740398682) (w 0x32201fc0010b0a 0xe4288858520a6 0x64018803713aa 0xc644480170002))))) (q (q (q (q (w 0xde2c1807d00a5 0x594359830310c5 0x3cbc7cd876d09de 0x198c01b898f001a) (w 0x5c1a080010e56 0xc41b7897d1112 0x42db815c806f 0xdc4ea80390097)) (q (w 0xdac01888890032 0x326a01bc017115a 0x22244be8341153a 0x14c025898e80a7) (w 0x644568037136e 0x3201bc031002e 0x362c580830e56 0x344ea803f0071))) (q (q (w 0x222400b80010032 0x352006c0370062 0x263c0808401193e 0x444480190106) (w 0x1614082403f802e 0xfc4ea80390002 0xc401b800d136e 0x25f444480170032)) (q (w 0x7c55e89d4801b 0x4132898f115a 0x3400b88890682 0x342c580bc803f) (w 0x41e2018c01f0002 0x10d44db846107fa 0x6944e083bf0c1e 0x2f4428185b71276)))) (q (q (q (w 0x1d343d58e4d10c6 0x274401889d506da 0x40400b83410032 0x40068265131e) (w 0x7c136801f1112 0x2b9a000c001001a 0x33c2888fe91436 0x4370893f131e)) (q (w 0x5e0dd8000801b 0x3649f897d001a 0x1cfc074886b08b1 0x7e00086e30a22) (w 0x7c4c78bf113a9 0x3600688ad127e 0x1b8c7868b1b0c61 0x21c4c7801f8a22))) (q (q (w 0x60401484588063 0x8bc17f8acb01b2 0x21c26984e510c6 0x33041c58e46806f) (w 0x331c6c687b907aa 0xec408740398dae 0x286c01c85c7029e 0x3449f80310a3a)) (q (w 0x7a018c6e10002 0x5d4000401f810e 0x192c15f8bfe8073 0x1ff40ce8d5f0d22) (w 0x20fc202877d103a 0x2fac1228841107a 0x194430a81db0a2a 0x263c0818039136e)))))))) (q (q (q (q (q (q (q (w 0xecc46781ef003e 0x272400c8087006e 0xdd4000893f12ca 0x275445689c113a2) (w 0x364d6800d0062 0x338402d8e230a61 0x40a7898f0a22 0x137c1038019177e)) (q (w 0x7e4e889ad12fa 0x18f417a82510295 0x66435687ff047a 0x53c67086f100de) (w 0xc4689898e8063 0x1ce40a7879b0722 0xf1c000801f13aa 0x137c00688ad040e))) (q (q (w 0x7e4d689d112fa 0xc62e583c300f1 0x34a01bc5c70c89 0x236c05f80a309f2) (w 0xc411e82f5006e 0x4b43cd8e810512 0x21c165823b02fa 0x7c0a78443078e)) (q (w 0x2006c001001a 0x397a00fc93f03ae 0x1ddc40e80930cfe 0x40c5ea87ab0f5e) (w 0x38e44c7839f0956 0xac7078079119e 0x642db821d12a2 0x27041b589651392)))) (q (q (q (w 0x218c00f82030b2e 0x25f4000814f01fe 0x7e456800d13a2 0x24fc11987231895) (w 0xe7c641402b8002 0x8c403c89b710c6 0x2744787860f03ce 0x11a430489d50b6e)) (q (w 0x104c27a8829173e 0x1c52b906d0c62 0xac1b58019029e 0x22b4006801f0002) (w 0xbe400b898e800f 0x3649f800112fa 0x8f417b80a30e31 0x5e0a78f0f0f36))) (q (q (w 0x1dfc0278e07196a 0x1c67087f51482 0x40a7800d078e 0x12641e4850a803f) (w 0x3a4c35a82510506 0xae38982f706de 0x197c01cc4d519ed 0x67c2fd8189092a)) (q (w 0x1df43e28807033a 0x100430c87e30fbe 0x233c01589b70356 0x1b8438987d719f6) (w 0x26b44be868b12ca 0xae0a7879b0522 0x6743af854d0ea9 0x138400d877d012e))))) (q (q (q (q (w 0x37fc71384db09aa 0x275468984fd179e 0x27243cd82910056 0x81c4e0836b12ca) (w 0x7c4be898f0206 0x1c006814f135a 0x3600c8001115a 0x6e0068195000d)) (q (w 0xaba00fc88f0001 0x1c00d801f0b6e 0x502006c001001a 0x3400383d70602) (w 0x259a00dc93f0002 0x9e40a984f71afa 0x21c1eb85cb14aa 0x13400b88da803f))) (q (q (w 0x53c3bc80371d02 0x1c1eb8087003e 0xf1c000800d0886 0x5400040178036) (w 0x3400b8265000e 0x15143d48a64800f 0x360a485190316 0x24fa00ac3a907cd)) (q (w 0x5e0008007031e 0x5fc0bd810700f5 0x41e1835a8037 0x32d43fa401f800e) (w 0x263c08b80851702 0xae003800102c2 0x28ec2628bcb02f9 0xac2ed87f7029e)))) (q (q (q (w 0x6400f88cf03f6 0x25f44e884df0002 0x200bc9ad002e 0x7e49f80071622) (w 0x2bfc6ce859311b5 0x142015c7d70e26 0xbc05d8e210fd6 0xbe2e583bd05d6)) (q (w 0x218c270820f15e9 0xac4ea836d005e 0x172c1de800d00f6 0x1c00c82110292) (w 0x36000801f12fa 0xae1b681fb0881 0x39b471084c311b5 0xf241118bab013e))) (q (q (w 0x1e6c17b802b10c6 0x344678025029e 0x7c4be80070032 0x364d680170002) (w 0x340008439000d 0x60038001007a 0x279410a82f30029 0x361008d12800f)) (q (w 0xdb44978acf1a81 0x368c3a6889d06c2 0x2c645bf87f716ea 0x2b3c510401589be) (w 0x22fc6aa889d125e 0x540fa8201041a 0x35fc18a8e1c802b 0xa6445f898503ea)))))) (q (q (q (q (q (w 0x541a08acf0722 0x2d2c4c68a451322 0x387418d8d7e802b 0x7e38e8298802f) (w 0x261400f8319125d 0x5e26f8101002e 0xd2012ca3d0bb5 0x2dec046824105a2)) (q (w 0x3427e8bcf07fa 0x4ac44d83750a4e 0x25ec43b896d0202 0x278c5ae4005800a) (w 0x141da8425035a 0x2ccc49683b1023a 0x185443b896d12fe 0x2a7c69f400592f6))) (q (q (w 0x2006c4010a52 0x10a44f7402b948a 0x1194000402f969a 0xf61a88000806f) (w 0x27cc40e8d6d0225 0x1fec1b3837313ce 0x137c58c8d7f0fee 0x108c297403f8ca2)) (q (w 0x1c942c7869f0f52 0x29c42783d91ab2 0xfc0f3820b1706 0x24dc4a08b59126a) (w 0x12e28885d11252 0x1cfc71c80030111 0x4c452088dd1742 0x8341a084df13b2)))) (q (q (q (w 0x187431189b08007 0x34d41fe802e809b 0x2b7c00180ef0a5e 0x14440258c970ff2) (w 0x24ba001c04d01d2 0x2642017c941049a 0x83400a8101002e 0xdc01e8003005e)) (q (w 0xe01580010032 0x1fdc09890030ba9 0x3b6a00ac74d02d2 0x34c17a82e9163e) (w 0x131c0988df710c2 0x27bc71185950f52 0x34d4013802d060a 0x14bc5408e251a96))) (q (q (w 0xdb4010801501de 0x24f42888341041a 0x274c2328351078a 0x64015800312c2) (w 0xe00080e90ba2 0x392c02181ed10cd 0xb64422814b0e7e 0x23840f0824105aa)) (q (w 0x3bc32d86eb1abe 0x14bc3be8805103a 0xffc420883b107a 0xdb483c8f4d07fa) (w 0x21e4288835110e2 0xdc43f80910ca2 0x187426f802b1116 0x9bc4418881110e))))) (q (q (q (q (w 0xe00080190006 0x166a00ac71d06a5 0x1ef47258409090a 0xe7c16c87910dde) (w 0x3bc22983d30fca 0x1d3c29787b30f42 0x1bb41fe82471082 0x25cc59c90791d6e)) (q (w 0x8341b68b3708ca 0x14441a8892d0682 0x25dc43b85d10a3a 0x25fc4bd80e912ea) (w 0x7d40024017948a 0x544b98b39117a 0x2d0c496801f0e3a 0x29144bf801712da))) (q (q (w 0x44ba88770032 0x3d446140038006 0x3e4785874d0b96 0x228402a8f79014a) (w 0x24cc063834106da 0x37040008817129e 0xac1a88535114e 0x21f2002c0010006)) (q (w 0xc00280159b82 0x37044d540058002 0xc0008005002f 0x24cc5a18982800b) (w 0x861fd801f1c56 0x260c4d18c030019 0x540108dc1134a 0xac40b8005002e)))) (q (q (q (w 0x1600180010032 0x40028dc112e1 0x237435340038006 0x92002c511029e) (w 0x3c3c0be81e701de 0x364dc8985029e 0x7ec0a78ad31559 0x204c271840100e2)) (q (w 0x119426f802f001a 0x29141a884eb00f6 0x563be8734801b 0x22ac1738e2717d6) (w 0x88c07788cd10de 0x3c3c0be803103ce 0xe452e8861029e 0x18646ba87c10fee))) (q (q (w 0x24f44da836d0802 0x26fc4e289d3131a 0x9bc1a88005001a 0x13ac03d846502c2) (w 0x144c1400d948a 0x26ac4d18817160a 0x64522800d134a 0x3704001800108ca)) (q (w 0x4c0ce400d8002 0x22f444d864b1576 0xc40f3822301de 0x10140a78f0f02fa) (w 0x91c429800512da 0x1ff432d86eb03aa 0x25c43be8805103a 0x210441d883d107e))))))) (q (q (q (q (q (q (w 0xdb483c8f4d1b82 0x1854522897f1672 0x25d44bd892d12e6 0x119403d800d12ee) (w 0x427583510032 0xe001816104de 0xe00184f10001 0x164c38b331385)) (q (w 0x60008a350005 0x270400086c7133d 0x15b410080e48007 0x11bc7f78a9a801b) (w 0x3d22009c4310856 0xaa441540198416 0x1c7c7a183d705ee 0x1c0718b568043))) (q (q (w 0x1074284400793ca 0x26c12784c3006a 0xa3a012c2f50166 0x9e0128099016a) (w 0x106412b8ff90039 0x4189401d8c1e 0xdd426f85808057 0xbe5228002805b)) (q (w 0x51443d802d1341 0x26c2016c001133a 0x270c321845b08ca 0xc017802d0d8e) (w 0x393c017802d1eda 0x3dec4b7402d8002 0xae015802d0002 0xae01584f10005)))) (q (q (q (w 0xc016c6c70c85 0xc63688002805f 0xbc01ac14510f5 0x1b1c4ce402f8002) (w 0x1c6c0184037937e 0xae01580318006 0x86201cc46512e5 0xf600080031c7a)) (q (w 0x6e108813f0035 0x30fc5ab827507c9 0x3ccc38686b91782 0x27cc1ae40438762) (w 0x2d6c3fb867d0cfe 0x157c02185a11d4a 0x19440fa803f0ad2 0x1b3c4ca88c110ae))) (q (q (w 0x1c7400f8007076a 0xac4b7861d09be 0xf44cb89991296 0x13c400180011262) (w 0xfe00180011326 0x1a6415f82950bc5 0x1fec4f9881d0dce 0x17645ad842b0fee)) (q (w 0x4e42d481f509be 0x231c30989750ca2 0x1c36784f11362 0x269449b8f7d003e) (w 0x7e0908024800f 0x10e03f80730c61 0xac01e86c7000d 0x5da003c03f0006))))) (q (q (q (q (w 0x1ebc4f9881d0a36 0x8341708e4d0f56 0x12e2d887d0807f 0x1361cc855b14ed) (w 0x2640b58025132a 0x84c168804b0242 0x2304483803f10ae 0x252c1a083c70dc2)) (q (w 0xdb44fa861d1332 0x1c4cb896f041a 0xfe000802b007a 0x147401f85a50141) (w 0x27d44cb89991296 0xf41b6800112de 0x9a01fc007041a 0x12c168834b0242))) (q (q (w 0xaec16e8907050e 0x1ecc109845307a6 0x215c05088011182 0xfc10f80690bb2) (w 0x265c4b784df13ea 0x1474015894b1332 0x83401e836d0682 0x62013c001000e)) (q (w 0x3fbc3d689790ede 0xd043248e4d01fa 0x1f440ab86308033 0x9402689b0807f) (w 0xfc090809902d6 0x6442e821305a2 0x231c4fa846f120e 0xac4ab89bb12ea)))) (q (q (q (w 0xf41b683c70dc2 0x169c2d18007041a 0x9c36380270b52 0x84c168801e8033) (w 0x231c483879b0fa2 0x217400981310272 0xac4ab89bb12ea 0xd0410f8c77004e)) (q (w 0xdb4106801900d2 0x9c363803d000e 0x4189800309e2 0x231a009c001006e) (w 0x220401980198036 0x45c00d401f8336 0x26c200dc877117a 0x18d43fb846518fa))) (q (q (w 0x137c363836d003e 0x214c3fb8260803f 0x6c01c87d518fa 0xb41b6801f10ee) (w 0xf401a802b0006 0x13c400080130626 0x4c01a8f6d0006 0x264a009c0310002)) (q (w 0x144d2401ba046 0x1c01740058d8e 0x4002801a800f 0xf400380130dc2) (w 0x4c33c8002800b 0x38a407780188027 0x20fc52587fd170e 0x26c43288f4d1076)))))) (q (q (q (q (q (w 0x1b1c440856508ca 0x1c00980030056 0x140008313006a 0x401b4005807a) (w 0x4a44984001800a 0x28d40188000800b 0x9a419b40018006 0x1e26b85608007)) (q (w 0x2009c0091325 0x600080091e22 0x77c62f81110c61 0x26000830901d6) (w 0x182a00cc5d710f5 0x444196401b9402 0x6200fc00100be 0x3e0c02340198d8a))) (q (q (w 0x960cc827d04fe 0x9ea013c0091e21 0xeb4521804701c6 0x40cc839b04aa) (w 0x9c0c688888057 0x398c5ea402d8002 0x3e0c0a588630d3a 0xdbc4e886a5073e)) (q (w 0xd844b380250c26 0x3c12a839b003e 0x10bc016830918be 0x2ac4be8009133e) (w 0x2600080271382 0x954015801f12cd 0x2449f830918be 0x18c2004c001004e)))) (q (q (q (w 0x9541cd801f004a 0xfec000830918be 0x2c44440098012 0x9e004800a803f) (w 0xa0c15282a90035 0x14fa00dc00104aa 0x365c360402b8d7e 0x2fd2016c001188e)) (q (w 0x2d9414c402f9476 0xce000832c8063 0xcba01ac0011841 0x408440378002) (w 0xf600081108073 0x49201fc0010231 0x412440478002 0x13600083488097))) (q (q (w 0x1722027c0010611 0x41be40518002 0x15600086d880a7 0x1b7a02bc0011485) (w 0x41bf40598002 0x17e000898a80b7 0x238a030c00113b9 0x454640678002)) (q (w 0x1ae0008b6e80d3 0x3b2036c00115f1 0x45a0406f8002 0x1ce0008b9080e3) (w 0x2f3203bc0011769 0x460f40798002 0x1f60008a7280f7 0x29d2040c0010fe1))))) (q (q (q (q (w 0x460240838002 0x2260008c98810b 0x1812046c001053d 0x46b5408f8002) (w 0x24e0008d7a8123 0x235204cc0010219 0x4661409b8002 0x27e0008600813b)) (q (w 0x702050c001023d 0x412a40a38002 0x29e0008252814b 0xfda007c001001d) (w 0x420a40a98002 0x1d600080748157 0x77a057c0010735 0x409140b38002))) (q (q (w 0x2de00081fe816b 0x1fa205cc00102e1 0x407540bb8002 0x306000815e817b) (w 0xaf2063c0010345 0x28431840018002 0xbac627828e8143 0x326280871f0d6a)) (q (w 0x2752065cdc112f9 0x2c4c740cd902e 0x4e00989ac819f 0xac35b86bb0059) (w 0x16dc3078a571052 0xb6005899e8057 0x9206ac20317a9 0x21e404d80d786de)))) (q (q (q (w 0x2bc0528009131a 0x9a4405409b8166 0x27444ea836f00b6 0xc405780a5009e) (w 0x2ac3184031804e 0x7a039c0a500e6 0x7e05e80730012 0x2f403988871bbe)) (q (w 0x274406b80728157 0x35e05780a51112 0x940398c6b00f5 0x2ac00c80d707f6) (w 0x3bc05780a50136 0x263a00cc0310166 0x263400480271bbe 0x40f40e440258012))) (q (q (w 0x61c0c283cf0146 0x1f3c3f781c50386 0x674257848b0a9a 0x1fdc3be88f11aca) (w 0x13f471387ab0eda 0x26b445685651d6a 0x2cc077836112ca 0xc40128019001e)) (q (w 0x14c29a88a7004e 0x2941b7880b04d2 0x1ee6ef80af009e 0x6143e7903d0145) (w 0x674466854d0386 0x35946ad8d1f09aa 0x1fdc4bd877d11e2 0x305c4558e270eda))))))))) (q (q (q (q (q (q (w 0x274404e80d11d6a 0x2403d89ab12c2 0x2bc1b080a5009e 0x1b8400780b301de) (w 0x9c01880250032 0x9629a88a7017a 0x2e406485070115 0x1c7c2ee828b0d6a)) (q (w 0x9423289d106de 0x640b080b3017a 0x377c6f14019804e 0x274200cc019004e) (w 0x66013801908ca 0x13c03880990c61 0x9a413e40258166 0x24fa018c30100ae))) (q (q (w 0xdbc01880090016 0x377c00c80a5015e 0xc403a893c8063 0x11944c740198032) (w 0x60a018c009004e 0xcdc60780238046 0x275402d826900c2 0x2bc052804f004e)) (q (w 0x6c60d40578166 0x359410285a117a2 0x3ad400687f70c1e 0x9c4d688ad0ace) (w 0x15c3708739003e 0x3bc0578361009e 0xf1c00c868b0166 0xc405e8025001e)))) (q (q (q (w 0x10c00e400d88ca 0x2cc015830d181e 0x6e23280190d16 0x410c07b8095000d) (w 0xb643c5903d02ce 0x1e6c1cf8291079e 0x1e007804f0672 0x40f43b085bd165d)) (q (w 0x303c051801100c6 0x25f42cb80070262 0x19040c381850036 0x1db43e0877d033a) (w 0x13f40178e270f56 0x22b42b88d5b119e 0x1b8400f802712ca 0x34232803100ae))) (q (q (w 0x2f44538073004a 0xd84052804f0a6a 0x6405980ef015e 0x9c6f14007801e) (w 0x37ca003c465000e 0x9a403083370046 0x30644a0400d809e 0x24bc44a800d00b6)) (q (w 0x304039802510e2 0x2cc0528009017a 0x6434580af06c2 0x3040024009800e) (w 0x1605780070012 0x1e01e80470c61 0x2602380a70065 0x18c2006c567145d))))) (q (q (q (q (w 0x21c0be8039007e 0xa3a00cc0bd029e 0x1bc01b83570152 0x6e05a86310072) (w 0x18c402380a7006d 0x264050401d8106 0x274c07d8064803f 0x264462a897f115e)) (q (w 0x346a011c0050126 0x18c428c815500ee 0x13c05e80b700d6 0x10046004025800a) (w 0x5844c78f770ae2 0x1e0c0254027915a 0x30400e402b8e8a 0x18c40338bb2803b))) (q (q (w 0x13c1e08002805f 0x1e003802e8007 0x12dc054818300a1 0x66419d8337008a) (w 0x13c0048069000e 0x16c01240078006 0xadc3d1804c8013 0x2c0c3d587f7079a)) (q (w 0x25f41b085650802 0x6400d839f0eae 0x3c4448001018e 0x33c4db89651392) (w 0x2f41e385f1000e 0x244ea806d119e 0x6600286c30006 0x6e05480a7028d)))) (q (q (q (w 0x7e00f8053006d 0x3140c3856109cd 0x41c40ce85ab0916 0x1df41e78f01195a) (w 0x389c27e87ab0fee 0x962b883711d6a 0x110c01288290025 0x14641cf839d005f)) (q (w 0x303c3188079006a 0x233c4b289c9001e 0x640b08f7700da 0x2f400d801f115a) (w 0xc016800913aa 0x17c43618007019e 0x218a018c005078e 0x34c3d989d101aa))) (q (q (w 0xa943f18021017e 0x13a401485b7140a 0x244009805117ee 0x1fc01780250a2e) (w 0x25944e4800f0886 0x33c7bb806d119e 0x22b41b8801902c2 0x275405e801b003e)) (q (w 0x17c4003802d0012 0x1e6c0188003078e 0x143618035073e 0x4dc02e80408043) (w 0x1d5439d80ad085a 0x61c3c187850f16 0x19040ce808d030a 0x1f7c32c877d100e)))))) (q (q (q (q (q (w 0x326c33787e30fb2 0x844be86190802 0x1e43cd82670522 0x26dc4b289c9001e) (w 0x5847bb806d119e 0x22b42b883710032 0x275405e801b003e 0x33c001802d0012)) (q (w 0xf1c2f886c3000e 0x8600280310022 0xa740158f291f39 0x6740cf85fd030e) (w 0x1df4402881d0c82 0x210441d883d080a 0x185432886ed17d6 0x25944e4800f13a2))) (q (q (w 0x3ddc03688cf136e 0x15c41b8801902c2 0x2f400d801f115a 0xc016800913aa) (w 0x17c43618007019e 0x140188011078e 0x59c0618cd2804b 0x3ad427e876d0fee)) (q (w 0x2e443185dd0026 0x3c03f83d70e62 0x640b080cf1eee 0x6c00f88ad06e2) (w 0xb400489d5017a 0xc1e385f1000e 0x8409880310d86 0x232009c005004a)))) (q (q (q (w 0x1df4403819d1c6a 0x9c3f187df00ba 0x25f430c84011936 0x4401081310026) (w 0x3ddc1b885710062 0x58400d801f115a 0x233c00489d50032 0x3c016806d017a)) (q (w 0x1c067800312ca 0x1b0c4db83c70be2 0x2a004c6c7000a 0xf1c00285f1000e) (w 0x27c2004c0091382 0x268c45184df0aca 0x460028973136a 0x25cc4ba808f12f5))) (q (q (w 0x28d44da4013800a 0x28d400b4019800a 0x28d4278897a802f 0x1f405d401b8012) (w 0x24364805300a2 0x1c024401f8006 0x1400485f1078e 0x9627880088043)) (q (w 0x19440278f85011d 0x12c5db8096804f 0x67c37581d5053a 0x101c3be8805103a) (w 0x210441d883d080a 0x185407786ed17d6 0x4c59c889b1916 0x944bf897312ea))))) (q (q (q (q (w 0x1474522801f0756 0x2400d868b0042 0x4e002800f009e 0x261482383ab1afd) (w 0x1c00f8991131a 0x17c41e38a45146a 0x14009800f0012 0x1344de80008037)) (q (w 0xdc42e886c90162 0xadc3d187ab1156 0x1b1c4ce806d119a 0x2c0c3fb8961001e) (w 0x7c01183ab0802 0x26fc522851d0886 0x2451a89c50032 0x600280130036))) (q (q (w 0xb9c33780151c4d 0x1b4466800101f6 0x3444986c7133a 0x1004437861906e2) (w 0x26fc4e289611156 0x8c1d5800f0032 0x14740098443003e 0x245228a350036)) (q (w 0x2c4053857c8003 0x3ec1b880550112 0x27c00888a301de 0x426f85db0fee) (w 0x28d400f83ab0046 0x110c00d851d148a 0x2400785d10026 0x1c41b4001800a)))) (q (q (q (w 0x400485f1078e 0x32c4b8400d800a 0x400486c9004a 0x400b8008801f) (w 0x268c24488a08023 0x446e08005134a 0x291400f80cd001e 0x243648001001a)) (q (w 0x1c042801c8003 0x2600280cf0be2 0x16404280c100bd 0x2428e800b127e) (w 0x9c49740098002 0x291400389410076 0x24f449b89350be2 0x140008009146a))) (q (w 0x202000c0091b82 0x214060806b01be 0x4027800300b2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h81 h91 h92 h108 h115 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722122 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z790,Z1726,(R Z2567 u58 58)⟩,⟨⟨Z184,(R Z3933 u115 115),Z184,Z184⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R Z2832 u63 63)⟩,⟨⟨Z475,(R Z4026 u20 20),Z475,Z475⟩,Z1226,Z2054,(R u127 Z3246 127)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4114,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1536,Z2366,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,Z813,Z1760,Z2658⟩,⟨⟨Z288,Z3952,Z288,Z288⟩,(R u21 Z1086 21),(R u101 Z1937 101),Z2895⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,(R (R Z1312 u25 25) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 Z3299 127)⟩,⟨⟨Z698,Z4131,Z698,Z698⟩,Z1556,Z2382,Z3570⟩⟩,⟨⟨⟨Z113,Z3879,Z113,Z113⟩,Z883,(R Z1817 u115 115),(R Z2696 u115 115)⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u91 Z541 91),Z4077,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1406,(R (R Z2220 u108 108) u123 123),Z3321⟩,⟨⟨Z736,(R Z4151 u115 115),Z736,Z736⟩,(R u127 (R u91 Z1597 91) 127),(R u127 Z2420 127),Z3653⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,(R Z930 u81 81),(R Z1866 u108 108),Z2778⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,Z2029,Z3158⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,Z1500,Z2335,Z3375⟩,⟨Z774,Z1648,Z2475,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,Z1734,(R Z2588 u122 122)⟩,⟨⟨Z188,Z3937,Z188,Z188⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R Z2855 u115 115)⟩,⟨⟨Z488,(R Z4030 u20 20),Z488,Z488⟩,(R u121 (R u91 Z1265 91) 121),Z2058,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,Z1540,Z2370,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,Z817,Z1765,Z2684⟩,⟨⟨(R Z295 u69 69),Z3956,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z2906⟩,⟨⟨Z507,Z4065,Z507,Z507⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2143 u44 44) u58 58),Z3303⟩,⟨⟨Z709,Z4136,Z709,Z709⟩,Z1582,Z2389,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z904 u20 20),(R Z1839 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z377,Z3975,Z377,Z377⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z3052⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,(R (R Z1418 u20 20) u27 27),(R u37 Z2278 37),Z3327⟩,⟨⟨Z747,Z4156,Z747,Z747⟩,Z1617,Z2426,Z3660⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,(R u91 Z967 91),(R Z1870 u108 108),Z2793⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,Z2042,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z588 u44 44),Z4099,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1511,Z2343,Z3427⟩,⟨Z778,Z1656,(R Z2484 u108 108),Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z804,Z1750,(R Z2593 u122 122)⟩,⟨⟨Z261,(R Z3943 u20 20),Z261,Z261⟩,Z1076,(R u37 Z1912 37),(R Z2880 u64 64)⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2093 121),(R u127 Z3291 127)⟩,⟨⟨Z651,Z4122,Z651,Z651⟩,Z1544,Z2374,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,Z1774,Z2688⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2910⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R u91 Z1379 91),(R Z2168 u122 122),Z3307⟩,⟨⟨Z718,(R Z4141 u115 115),Z718,Z718⟩,(R u127 (R u91 Z1586 91) 127),(R u127 Z2411 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3905,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,(R Z1844 u44 44),Z2764⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,(R u85 Z1170 85),Z2009,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u91 Z550 91),Z4086,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1478 85),(R u101 Z2307 101),Z3337⟩,⟨⟨Z753,Z4162,Z753,Z753⟩,(R Z1631 u64 64),Z2435,Z3666⟩⟩,⟨⟨⟨Z176,Z3925,Z176,Z176⟩,Z1018,(R u101 Z1889 101),Z2797⟩,⟨⟨Z460,(R Z4017 u20 20),Z460,Z460⟩,Z1218,Z2046,Z3200⟩,⟨⟨Z592,Z4105,Z592,Z592⟩,Z1516,Z2348,Z3436⟩,⟨Z782,(R u37 (R u1 Z1666 1) 37),(R (R Z2537 u81 81) u115 115),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,Z808,Z1754,Z2650⟩,⟨⟨Z284,Z3948,Z284,Z284⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R Z2885 u64 64)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,Z1302,(R u121 Z2106 121),(R u127 Z3295 127)⟩,⟨⟨(R Z670 u69 69),Z4127,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1548,Z2378,Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,Z825,Z1800,Z2692⟩,⟨⟨Z336,Z3967,Z336,Z336⟩,Z1129,(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2211,Z3316⟩,⟨⟨Z722,Z4146,Z722,Z722⟩,(R u91 Z1591 91),Z2415,Z3635⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z926,Z1851,Z2770⟩,⟨⟨Z405,Z3989,Z405,Z405⟩,Z1191,Z2019,(R u121 Z3137 121)⟩,⟨⟨Z556,(R Z4090 u115 115),Z556,Z556⟩,(R u85 Z1488 85),Z2325,Z3351⟩,⟨Z768,Z1640,(R (R Z2460 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨Z180,Z3929,Z180,Z180⟩,Z1027,(R u101 Z1894 101),Z2804⟩,⟨⟨Z471,(R Z4022 u20 20),Z471,Z471⟩,Z1222,Z2050,(R Z3207 u122 122)⟩,⟨⟨(R Z613 u108 108),Z4109,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1529,Z2359,Z3454⟩,⟨Z786,(R u101 (R u65 Z1703 65) 101),Z2560,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,Z1727,Z2577⟩,⟨⟨Z185,Z3934,Z185,Z185⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u127 Z2840 127)⟩,⟨⟨Z478,(R (R Z4027 u20 20) u115 115),Z478,Z478⟩,Z1227,Z2055,(R u127 Z3247 127)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,Z1537,Z2367,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,Z1761,Z2659⟩,⟨⟨Z289,Z3953,Z289,Z289⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2897⟩,⟨⟨Z504,Z4046,Z504,Z504⟩,(R (R Z1313 u25 25) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 Z3300 127)⟩,⟨⟨Z699,Z4133,Z699,Z699⟩,Z1561,Z2383,Z3586⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z900,Z1818,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z366,Z3972,Z366,Z366⟩,(R u85 Z1156 85),(R u101 Z1988 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z542,Z4079,Z542,Z542⟩,Z1407,(R (R Z2221 u108 108) u123 123),Z3322⟩,⟨⟨Z737,(R Z4152 u115 115),Z737,Z737⟩,(R u127 (R u91 Z1598 91) 127),Z2421,Z3654⟩⟩,⟨⟨⟨Z159,Z3915,Z159,Z159⟩,(R Z932 u81 81),Z1867,Z2790⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1203 u20 20),Z2030,Z3178⟩,⟨⟨Z566,Z4096,Z566,Z566⟩,Z1501,Z2340,Z3380⟩,⟨Z775,(R Z1653 u92 92),Z2477,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,Z795,Z1735,(R Z2589 u122 122)⟩,⟨⟨Z189,Z3938,Z189,Z189⟩,(R u85 Z1062 85),(R u37 Z1909 37),Z2859⟩,⟨⟨Z489,(R Z4031 u20 20),Z489,Z489⟩,(R u121 Z1268 121),Z2059,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z645,Z4119,Z645,Z645⟩,Z1541,Z2371,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,Z1770,Z2685⟩,⟨⟨(R Z298 u69 69),Z3957,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),Z1958,Z2907⟩,⟨⟨Z508,Z4066,Z508,Z508⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2164 u108 108) u122 122),Z3304⟩,⟨⟨Z710,Z4137,Z710,Z710⟩,(R u127 Z1583 127),Z2391,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z906 u20 20),(R Z1840 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z398,Z3976,Z398,Z398⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u91 Z546 91),Z4083,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1447,(R u37 Z2285 37),Z3328⟩,⟨⟨Z748,Z4157,Z748,Z748⟩,(R Z1628 u64 64),(R u127 Z2427 127),Z3661⟩⟩,⟨⟨⟨Z173,Z3920,Z173,Z173⟩,(R u91 Z970 91),(R u37 Z1873 37),Z2794⟩,⟨⟨(R u65 Z447 65),Z4009,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2043,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z589 u44 44),Z4100,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1512,Z2344,Z3432⟩,⟨Z779,(R Z1657 u92 92),Z2485,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,Z805,Z1751,Z2647⟩,⟨⟨Z262,Z3944,Z262,Z262⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R Z2881 u64 64)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,Z1288,(R u121 Z2096 121),(R u127 Z3292 127)⟩,⟨⟨Z654,Z4124,Z654,Z654⟩,Z1545,Z2375,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,Z1791,Z2689⟩,⟨⟨Z333,(R Z3963 u20 20),Z333,Z333⟩,(R u85 Z1111 85),(R u37 Z1962 37),Z2911⟩,⟨⟨Z513,Z4070,Z513,Z513⟩,(R u91 Z1381 91),(R (R Z2169 u108 108) u122 122),Z3308⟩,⟨⟨Z719,Z4143,Z719,Z719⟩,Z1587,Z2412,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3906,(R u65 Z129 65),(R u65 Z129 65)⟩,Z923,Z1847,Z2765⟩,⟨⟨Z402,(R Z3981 u20 20),Z402,Z402⟩,(R u85 Z1171 85),Z2011,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z551,Z4087,Z551,Z551⟩,(R u85 Z1481 85),(R u101 Z2310 101),Z3339⟩,⟨⟨Z757,Z4163,Z757,Z757⟩,(R Z1632 u64 64),(R (R Z2456 u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨Z177,Z3926,Z177,Z177⟩,Z1021,(R u101 Z1890 101),Z2799⟩,⟨⟨Z462,(R Z4019 u20 20),Z462,Z462⟩,Z1219,Z2047,Z3204⟩,⟨⟨Z593,Z4106,Z593,Z593⟩,Z1518,Z2354,Z3437⟩,⟨Z783,(R u37 (R u1 Z1672 1) 37),Z2541,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,Z809,Z1755,Z2652⟩,⟨⟨Z285,Z3949,Z285,Z285⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z2888⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,Z1305,(R u121 Z2109 121),(R u127 Z3296 127)⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1550,Z2379,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,Z826,Z1809,Z2693⟩,⟨⟨Z343,Z3968,Z343,Z343⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R u121 Z2942 121)⟩,⟨⟨Z521,Z4074,Z521,Z521⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2214,Z3317⟩,⟨⟨Z723,(R Z4148 u115 115),Z723,Z723⟩,(R u127 (R u91 Z1592 91) 127),(R u127 Z2416 127),Z3639⟩⟩,⟨⟨⟨Z146,Z3910,Z146,Z146⟩,Z927,Z1854,Z2771⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,Z1196,Z2022,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z557 91),Z4091,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u85 Z1490 85),Z2329,Z3352⟩,⟨Z771,Z1642,(R (R Z2461 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,(R Z1036 u92 92),(R u101 Z1895 101),Z2806⟩,⟨⟨Z472,(R Z4023 u20 20),Z472,Z472⟩,Z1223,Z2051,(R Z3209 u122 122)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4110,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1530,Z2361,Z3456⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u49 49) u58 58),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,Z792,Z1729,Z2583⟩,⟨⟨Z186,Z3935,Z186,Z186⟩,(R u21 Z1052 21),Z1905,(R u127 Z2841 127)⟩,⟨⟨Z479,(R Z4028 u20 20),Z479,Z479⟩,Z1230,Z2056,(R u127 Z3253 127)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1538,Z2368,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z815,Z1762,Z2661⟩,⟨⟨Z291,(R Z3954 u115 115),Z291,Z291⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2899⟩,⟨⟨Z505,Z4047,Z505,Z505⟩,(R Z1314 u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3301⟩,⟨⟨Z700,(R Z4134 u115 115),Z700,Z700⟩,(R (R Z1579 u27 27) u63 63),Z2386,Z3587⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,Z1830,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z369,Z3973,Z369,Z369⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z543,Z4080,Z543,Z543⟩,Z1410,(R Z2222 u123 123),Z3323⟩,⟨⟨Z740,Z4154,Z740,Z740⟩,(R u127 Z1599 127),(R u127 Z2424 127),Z3656⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3916,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z934 u81 81),(R Z1868 u108 108),Z2791⟩,⟨⟨(R u65 Z441 65),Z4001,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1205 u20 20),Z2031,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z586,Z4097,Z586,Z586⟩,Z1504,Z2341,Z3388⟩,⟨Z776,(R Z1654 u92 92),(R Z2482 u108 108),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1737,(R Z2591 u122 122)⟩,⟨⟨Z247,Z3940,Z247,Z247⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2872⟩,⟨⟨Z491,(R Z4032 u20 20),Z491,Z491⟩,(R u121 Z1271 121),Z2060,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,Z1542,Z2372,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1771,Z2686⟩,⟨⟨Z320,Z3958,Z320,Z320⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2908⟩,⟨⟨Z510,Z4067,Z510,Z510⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2166 u108 108) u122 122),Z3305⟩,⟨⟨Z713,Z4138,Z713,Z713⟩,(R u91 Z1584 91),(R Z2408 u63 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3900 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z920,(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z399,Z3977,Z399,Z399⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,(R u21 Z1461 21),(R u37 Z2291 37),Z3331⟩,⟨⟨Z749,Z4158,Z749,Z749⟩,(R Z1629 u64 64),(R u127 Z2428 127),Z3663⟩⟩,⟨⟨⟨Z174,(R Z3922 u20 20),Z174,Z174⟩,(R u91 Z979 91),(R u37 Z1879 37),Z2795⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1216,Z2044,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z590 u44 44),Z4103,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1513,Z2345,Z3433⟩,⟨Z780,(R Z1658 u92 92),(R Z2486 u108 108),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,Z806,Z1752,Z2648⟩,⟨⟨Z265,Z3946,Z265,Z265⟩,(R u21 Z1078 21),(R u37 Z1915 37),(R Z2883 u64 64)⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,Z1299,(R u121 Z2100 121),(R u127 Z3293 127)⟩,⟨⟨(R Z665 u69 69),Z4125,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2376,Z3546⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z823,Z1796,Z2690⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,(R u91 Z1384 91),Z2170,Z3309⟩,⟨⟨Z720,Z4144,Z720,Z720⟩,(R u127 Z1588 127),Z2413,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3907,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,Z1848,Z2767⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,Z1182,Z2016,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1482 85),(R u101 Z2311 101),Z3340⟩,⟨⟨Z760,Z4165,Z760,Z760⟩,Z1634,(R (R Z2458 u44 44) u64 64),Z3670⟩⟩,⟨⟨⟨Z178,Z3927,Z178,Z178⟩,Z1022,(R u101 Z1891 101),Z2802⟩,⟨⟨Z463,(R Z4020 u20 20),Z463,Z463⟩,Z1220,Z2048,(R Z3205 u122 122)⟩,⟨⟨Z602,(R Z4107 u115 115),Z602,Z602⟩,Z1519,Z2356,Z3439⟩,⟨Z784,(R u101 (R u65 Z1692 65) 101),Z2553,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,Z1756,Z2653⟩,⟨⟨Z286,Z3950,Z286,Z286⟩,(R u21 Z1082 21),(R u101 Z1935 101),Z2889⟩,⟨⟨Z501,Z4042,Z501,Z501⟩,(R (R Z1310 u25 25) u58 58),Z2117,(R u127 Z3297 127)⟩,⟨⟨Z694,Z4129,Z694,Z694⟩,Z1551,Z2380,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,Z827,(R Z1814 u115 115),(R Z2694 u115 115)⟩,⟨⟨(R Z349 u69 69),Z3969,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨(R Z538 u27 27),Z4075,(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R Z2217 u108 108) u123 123),Z3318⟩,⟨⟨Z724,(R Z4149 u115 115),Z724,Z724⟩,(R u127 Z1595 127),Z2417,Z3641⟩⟩,⟨⟨⟨Z150,(R Z3911 u115 115),Z150,Z150⟩,Z928,Z1860,Z2776⟩,⟨⟨(R u1 Z417 1),Z3993,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2025,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u91 Z558 91),Z4092,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1493 85),Z2330,Z3357⟩,⟨Z772,Z1646,Z2464,Z3710⟩⟩,⟨⟨⟨Z182,Z3931,Z182,Z182⟩,(R Z1037 u92 92),(R u101 Z1896 101),Z2812⟩,⟨⟨Z473,(R Z4024 u20 20),Z473,Z473⟩,Z1224,Z2052,(R Z3210 u122 122)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4111,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1532,Z2362,Z3458⟩,⟨Z788,Z1712,(R (R Z2563 u49 49) u58 58),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,Z793,Z1732,Z2586⟩,⟨⟨Z187,Z3936,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u127 Z2852 127)⟩,⟨⟨Z486,(R Z4029 u20 20),Z486,Z486⟩,Z1231,Z2057,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z621,(R Z4117 u115 115),Z621,Z621⟩,Z1539,Z2369,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,Z1763,Z2664⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z2905⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,Z1331,(R (R Z2142 u41 41) u58 58),Z3302⟩,⟨⟨Z701,Z4135,Z701,Z701⟩,(R u91 Z1580 91),Z2387,Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z903,Z1837,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z375,(R Z3974 u115 115),Z375,Z375⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u91 Z544 91),Z4081,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1413,Z2276,Z3325⟩,⟨⟨Z743,Z4155,Z743,Z743⟩,Z1606,(R u127 Z2425 127),Z3658⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3918,(R Z164 u20 20),(R Z164 u20 20)⟩,Z936,(R Z1869 u108 108),Z2792⟩,⟨⟨(R u65 Z443 65),(R Z4003 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,Z2034,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4098,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1507,Z2342,Z3395⟩,⟨Z777,(R Z1655 u92 92),(R Z2483 u108 108),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3813,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z797,Z1749,(R Z2592 u122 122)⟩,⟨⟨Z258,Z3941,Z258,Z258⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),Z2875⟩,⟨⟨Z492,Z4035,Z492,Z492⟩,(R u121 (R u91 Z1274 91) 121),Z2061,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z648,Z4121,Z648,Z648⟩,Z1543,Z2373,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,Z1773,Z2687⟩,⟨⟨(R Z323 u5 5),Z3959,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2909⟩,⟨⟨Z511,Z4068,Z511,Z511⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),Z3306⟩,⟨⟨Z715,Z4139,Z715,Z715⟩,(R u91 Z1585 91),Z2409,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,Z921,(R Z1843 u44 44),Z2753⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u91 Z548 91),Z4085,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3333⟩,⟨⟨Z751,Z4159,Z751,Z751⟩,(R Z1630 u64 64),Z2430,Z3665⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,(R (R Z985 u81 81) u115 115),(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,Z1217,Z2045,Z3198⟩,⟨⟨(R Z591 u44 44),Z4104,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1515,Z2346,Z3434⟩,⟨Z781,Z1659,(R Z2487 u108 108),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z807,Z1753,Z2649⟩,⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1079 21),(R u101 Z1932 101),(R Z2884 u64 64)⟩,⟨⟨Z498,Z4039,Z498,Z498⟩,Z1300,(R u121 Z2102 121),(R u127 Z3294 127)⟩,⟨⟨(R Z666 u69 69),(R Z4126 u115 115),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1547,Z2377,Z3551⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z824,Z1798,Z2691⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,Z1128,(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z517,(R Z4072 u115 115),Z517,Z517⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2192 u41 41) u44 44),Z3310⟩,⟨⟨Z721,Z4145,Z721,Z721⟩,(R u127 Z1589 127),(R u127 Z2414 127),Z3632⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,Z925,Z1850,Z2768⟩,⟨⟨Z404,Z3987,Z404,Z404⟩,Z1190,Z2017,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u91 Z555 91),(R Z4089 u115 115),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1487 85),(R u101 Z2316 101),Z3341⟩,⟨Z763,Z1635,(R Z2459 u64 64),Z3689⟩⟩,⟨⟨⟨Z179,Z3928,Z179,Z179⟩,Z1025,(R u101 Z1892 101),Z2803⟩,⟨⟨Z469,(R Z4021 u20 20),Z469,Z469⟩,Z1221,Z2049,(R Z3206 u122 122)⟩,⟨⟨(R Z612 u92 92),Z4108,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1527,Z2358,Z3452⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2557,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1758,Z2655⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,(R u21 Z1083 21),(R u101 Z1936 101),Z2891⟩,⟨⟨Z502,(R Z4043 u115 115),Z502,Z502⟩,(R (R Z1311 u25 25) u58 58),Z2135,(R u127 Z3298 127)⟩,⟨⟨Z697,Z4130,Z697,Z697⟩,Z1553,Z2381,Z3569⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1815 u115 115),(R Z2695 u115 115)⟩,⟨⟨(R Z352 u69 69),Z3970,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨⟨Z539,Z4076,Z539,Z539⟩,(R (R u91 Z1393 91) u123 123),(R (R Z2219 u108 108) u123 123),Z3319⟩,⟨⟨Z734,(R Z4150 u115 115),Z734,Z734⟩,(R u91 Z1596 91),(R u127 Z2418 127),Z3644⟩⟩,⟨⟨⟨Z152,Z3913,Z152,Z152⟩,Z929,(R Z1865 u108 108),Z2777⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1198,Z2028,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z560,Z4094,Z560,Z560⟩,Z1496,Z2332,Z3372⟩,⟨Z773,Z1647,Z2465,Z3712⟩⟩,⟨⟨⟨Z183,Z3932,Z183,Z183⟩,(R Z1039 u92 92),(R u101 Z1898 101),Z2813⟩,⟨⟨Z474,(R Z4025 u20 20),Z474,Z474⟩,Z1225,Z2053,(R u127 Z3240 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4112,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1533,Z2365,Z3460⟩,⟨Z789,Z1724,(R (R Z2565 u49 49) u58 58),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
