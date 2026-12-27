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
private def s2722122 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 86871082516496) (lf 286725) (lf 286725)) (lf 106113677893785) (lf 118211393167559) (lf 1080992018976014504)) (node (node (lf 110512261177481) (lf 131951999451166) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 14027448463) (lf 1728691)) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (lf 103366241173668) (lf 16711868617) (lf 3350935)) (node (node (lf 1286173) (lf 16643981419) (lf 1286173) (lf 1286173)) (lf 106115691405471) (lf 123710025162959) (lf 3162443))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 13490512009) (lf 110016824868412175078228012)) (node (node (lf 43433863667727) (lf 16107044899) (lf 43433863667727) (lf 43433863667727)) (lf 11745419407) (lf 62128917192721) (lf 208915598770268)) (node (node (lf 47830433718291) (lf 16913031292) (lf 47830433718291) (lf 47830433718291)) (lf 1405189058262892568) (lf 6241869851) (lf 3391763)) (node (lf 8117414155484147122316) (lf 35738356260921) (lf 12986944728738600452128) (lf 3277149))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 82209907429036952849072140) (lf 16644374648) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849705) (lf 8855446076609906966728) (lf 140754267390142)) (node (node (lf 14429642899) (lf 15772319828) (lf 14429642899) (lf 14429642899)) (lf 35738221977629) (lf 68725987057693) (lf 3162411)) (node (lf 8191075032088930599054) (lf 9445602264933595480224) (lf 1603338648727093284) (lf 3506533))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 15906611405) (lf 141303419363561)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 14832803989) (lf 141304224686305)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 106115557073053) (lf 139103053652125) (lf 3408193)) (node (lf 53328528777241) (lf 55531042021381) (lf 66527500755017) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 106113677861009) (lf 963880284776317062) (lf 1958123)) (node (node (lf 42333143932933) (lf 12080021539) (lf 42333143932933) (lf 42333143932933)) (lf 15906349229) (lf 14966972559) (lf 843863)) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (lf 12819259543) (lf 16711852233) (lf 3547567)) (node (node (lf 88521223397517) (lf 136355548954736) (lf 88521223397517) (lf 88521223397517)) (lf 1581247) (lf 15101321375) (lf 3293515))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 647245) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 12886278208) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 114912858284177) (lf 1711436585126035516)) (node (node (lf 10256777031044682629126) (lf 125357748158536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107355) (lf 14967070875) (lf 3424537)) (node (lf 34636696870935) (lf 11806208975238779502624) (lf 15101321377) (lf 3293535))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 7315529805) (lf 16040714415)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 14698586323) (lf 17249050865)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 1318945) (lf 565315) (lf 1062977070778040516) (lf 3244397))) (node (node (node (lf 9740205138888510980100) (lf 98966650126366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417261) (lf 5436465223) (lf 141303419347177)) (node (node (lf 46730922074131) (lf 117660629778496) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 14967038163) (lf 141303956250817)) (node (node (lf 720660063086346376) (lf 15301697636) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971885) (lf 9298167940976408625308) (lf 3522881)) (node (lf 53328528744465) (lf 125908377247941) (lf 66528037642313) (lf 3506553)))) (node (node (node (node (lf 106662426886276) (lf 123154966773776) (lf 106662426886276) (lf 106662426886276)) (lf 8264866511433774596240) (lf 44535120437257) (lf 68727060930661)) (node (node (lf 112709673787525) (lf 13422362659) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 53331750412361) (lf 17181909224)) (node (node (lf 117110136348821) (lf 876611) (lf 117110136348821) (lf 117110136348821)) (lf 12752142486) (lf 15101141145) (lf 3211529)) (node (lf 88521223348365) (lf 12819325087) (lf 14967038159) (lf 3375445))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 1679555) (lf 139104127590573)) (node (node (lf 96217938911367) (lf 14228455508) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 132505178579145) (lf 1139548160517701820)) (node (node (lf 87421443301511) (lf 131954818023496) (lf 87421443301511) (lf 87421443301511)) (lf 12550824091) (lf 68725987057755) (lf 3440925)) (node (lf 86441664369572614550798358) (lf 106115691421857) (lf 9445746397716005126304) (lf 3440993))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 7315628109) (lf 62129722499121)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 8043744303020015894674) (lf 17249018081)) (node (node (lf 31337759301641) (lf 15772336214) (lf 31337759301641) (lf 31337759301641)) (lf 106115557187741) (lf 121510733455517) (lf 3391797)) (node (lf 18144022437905) (lf 1728707) (lf 1062977070777794724) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 109961766567966) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 29138736029701) (lf 12885778496) (lf 29138736029701) (lf 29138736029701)) (lf 31339638464533) (lf 999917328870719638) (lf 3162371)) (node (node (lf 50029859676187) (lf 138553766936676) (lf 50029859676187) (lf 50029859676187)) (lf 9298023808194401697964) (lf 53332690001999) (lf 3260741)) (node (lf 88521357631633) (lf 8412634141899923931268) (lf 136904835899593) (lf 3391869)))) (node (node (node (node (lf 1409392645) (lf 136349106503696) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 12101532526851584983048) (lf 68726792429645)) (node (node (lf 112710479093893) (lf 15301640227) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 62128917192781) (lf 2056411)) (node (node (lf 7822230220957885309074) (lf 16107724912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737953542169) (lf 1008923978503880856) (lf 3326221)) (node (lf 6936696433977169445004) (lf 1564847) (lf 1843297) (lf 3490133))) (node (node (node (lf 1105927) (lf 10201423896) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 26939175837705) (lf 1376358) (lf 26939175837705) (lf 26939175837705)) (lf 11215908654132681342992) (lf 132505178579089) (lf 16846151871)) (node (node (lf 118207768879239) (lf 123159530176596) (lf 118207768879239) (lf 118207768879239)) (lf 35738222026805) (lf 68725987057749) (lf 3522847)) (node (lf 122606352326807) (lf 141300197728417) (lf 57731139018789) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 10469818396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 15906513101) (lf 13577312605488242360368)) (node (node (lf 14161191059) (lf 15772057652) (lf 14161191059) (lf 14161191059)) (lf 132504104607889) (lf 186923151433748) (lf 17248821441)) (node (node (lf 10330428900450345598996) (lf 125359358771296) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 139100906021021) (lf 139103322218653) (lf 3522869)) (node (lf 53328528793617) (lf 55530505183301) (lf 66527500755045) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 125354929586206) (lf 110510650499205) (lf 110510650499205)) (lf 7315234829) (lf 100949364644900102929432590) (lf 2056403)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 1387139475112755220) (lf 14430150809) (lf 3252619)) (node (node (lf 120409073885339) (lf 16643981414) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244511) (lf 12913148743045081579550) (lf 3424585)) (node (lf 106113677910169) (lf 56630687899719) (lf 136905372803241) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275468816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893777) (lf 118210990497927) (lf 893035)) (node (node (lf 110512261243017) (lf 136350046027806) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 16040714439) (lf 137454121795762)) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173652) (lf 14430052505) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 16644923512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575611) (lf 15101321431) (lf 3195211))) (node (node (node (lf 9463472261) (lf 11275534360) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 13490495625) (lf 139104396091621)) (node (node (lf 9961593105863934074886) (lf 16643981347) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452263) (lf 101553901283135817486237712) (lf 208915598770236)) (node (node (lf 17044108140551) (lf 116561655005256) (lf 17044108140551) (lf 17044108140551)) (lf 1531963) (lf 6376087579) (lf 3277079)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 1585320401457250336) (lf 3293533))) (node (node (node (lf 79187223900077411688054791) (lf 86871887822876) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 95668787273862) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 82209907429036952849055752) (lf 16912810108) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 8265082710607389065360) (lf 140753462083774)) (node (node (lf 10671546503) (lf 131955623329876) (lf 10671546503) (lf 10671546503)) (lf 68723839311925) (lf 68725718556749) (lf 3244331)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 13134568226422339960868) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 1925295) (lf 14832738445) (lf 132507192074449)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 990909030104334484) (lf 141304224686273)) (node (node (lf 10268893333) (lf 136354475212896) (lf 10268893333) (lf 10268893333)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3440961)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 66528037642341) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 963883583311200390) (lf 1925347)) (node (node (lf 9887797121270329483268) (lf 12885426211) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218125) (lf 16040714383) (lf 2039929)) (node (node (lf 117110136316053) (lf 15302418532) (lf 117110136316053) (lf 117110136316053)) (lf 12013854871) (lf 14295834777) (lf 3358983)) (node (node (lf 103914654638235) (lf 138554572243056) (lf 103914654638235) (lf 103914654638235)) (lf 106115691307167) (lf 14967070935) (lf 3342667))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 745551) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 1376323) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 132506252353743) (lf 1153060609606910172)) (node (node (lf 87421443301523) (lf 13422608456) (lf 87421443301523) (lf 87421443301523)) (lf 16845873339) (lf 9224371956933029675162) (lf 3473689)) (node (lf 52228882915351) (lf 11806208975238511067168) (lf 15101304993) (lf 3318163))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 5436448781) (lf 1080995317913600174)) (node (node (lf 7674638256168252850316) (lf 109963242962996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 14295916691) (lf 17249050849)) (node (node (lf 7895918115861830975622) (lf 125358687682646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810909) (lf 139103322218715) (lf 3178801)) (node (lf 18144022470681) (lf 581699) (lf 1062977070778040484) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 6376005711) (lf 141303419347121)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 14430134423) (lf 141303956119745)) (node (node (lf 1269787) (lf 15772450916) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 1826911) (lf 3547567)) (node (lf 53330676293657) (lf 117111747289221) (lf 136905372803301) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 8265006124671624773784) (lf 57729796874249) (lf 62129722662989)) (node (node (lf 95118293082253) (lf 14227767331) (lf 95118293082253) (lf 95118293082253)) (lf 3288719375) (lf 62127843434569) (lf 2072827)) (node (node (lf 117110136283269) (lf 1597547) (lf 117110136283269) (lf 117110136283269)) (lf 11946737814) (lf 16711950489) (lf 3293449)) (node (lf 103914654638229) (lf 1564859) (lf 14967038111) (lf 3391829))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 1794253) (lf 130307497500845)) (node (node (lf 927837190414786694) (lf 14362673238) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446957) (lf 114912724066449) (lf 1153060608667254972)) (node (node (lf 10671562903) (lf 136352864600136) (lf 10671562903) (lf 10671562903)) (lf 16845856923) (lf 53332555816989) (lf 3490077)) (node (lf 86441664369572614550798350) (lf 141300197744829) (lf 128658163130562) (lf 3473761))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 7315496973) (lf 13577312605488510992464)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 1744981) (lf 17249018049)) (node (node (lf 31337759285257) (lf 131955757547606) (lf 31337759285257) (lf 31337759285257)) (lf 139101174472891) (lf 139103053766813) (lf 3424565)) (node (lf 35736342749209) (lf 1859779) (lf 13208364209916567142438) (lf 3408241))) (node (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 46730922074117) (lf 15772155968) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 15101255893) (lf 3187075)) (node (node (lf 87421711769747) (lf 876646) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401632412) (lf 53332690001951) (lf 3293509)) (node (lf 106113677910173) (lf 1630279) (lf 136904835899561) (lf 3416479)))) (node (node (node (node (lf 2483134469) (lf 138548129792016) (lf 2483134469) (lf 2483134469)) (lf 55528894341157) (lf 12101532530700077023240) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 835619) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 62128917192777) (lf 2056379)) (node (node (lf 7822230220957885309060) (lf 16643981379) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524816023605) (lf 1117015867118911640) (lf 3293455)) (node (lf 8117288054694580748428) (lf 1564831) (lf 1585320401457348688) (lf 3539285))) (node (node (node (lf 1543577607) (lf 15771828248) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 44531361882121) (lf 1376363) (lf 44531361882121) (lf 44531361882121)) (lf 11216124826914795126800) (lf 132506252353737) (lf 16040845503)) (node (node (lf 14429659287) (lf 125358553464916) (lf 14429659287) (lf 14429659287)) (lf 68723839311931) (lf 53332555767837) (lf 3178789)) (node (lf 105014032031895) (lf 869299194305052832) (lf 59930162274341) (lf 3391845))) (node (node (node (lf 1122313) (lf 10469859356) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 14027432077) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320616) (lf 186922681532436) (lf 141304224751857)) (node (node (lf 10330428896601853558792) (lf 15033221216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115557138605) (lf 139103053717709) (lf 3309881)) (node (lf 53330676293663) (lf 55531042054213) (lf 57731273498697) (lf 3506545))) (node (node (node (lf 92919001325701) (lf 10604036126) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 14027448519) (lf 2056371)) (node (node (lf 86321931657363) (lf 13422362691) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 15101255881) (lf 3260675)) (node (node (lf 981871590655615122) (lf 16912449638) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356146207) (lf 123710025195735) (lf 3457353)) (node (lf 106113677910161) (lf 47833655336967) (lf 132506789159081) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 118211393151111) (lf 909419)) (node (node (lf 7379382255801213173892) (lf 138549069316126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 13893165199) (lf 991335)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 99517749035156) (lf 16711868569) (lf 3449251)) (node (node (lf 85837127663781805736230924) (lf 16912449643) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12953575599) (lf 123710025162911) (lf 3244363))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 15638077641) (lf 132507057823949)) (node (node (lf 87420906365063) (lf 16912449571) (lf 87420906365063) (lf 87420906365063)) (lf 12819226767) (lf 101553901350691461298487312) (lf 208915598639164)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 4228341787) (lf 14967087323) (lf 3375385)) (node (lf 1302559) (lf 11806208975238779568176) (lf 1585320401323032608) (lf 3342685))) (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 5436448837) (lf 16175194319)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 8855378520966094717072) (lf 137454927200446)) (node (node (lf 118208171532423) (lf 136353669906516) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311917) (lf 68725718556701) (lf 3260715)) (node (lf 8191210140627843072142) (lf 1153027620096835744) (lf 130307766132901) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 1925307) (lf 15906480269) (lf 132507192074417)) (node (node (lf 15944596496403) (lf 109964048269376) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 1761367) (lf 141304224555201)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (lf 139101174472861) (lf 9298167940976811344028) (lf 3473729)) (node (lf 53330676293661) (lf 97926681115943859833552900) (lf 62129454227529) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 116557896908816) (lf 1597575) (lf 1597575)) (lf 123708011454617) (lf 1646665) (lf 2056427)) (node (node (lf 86321394720901) (lf 548899) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 206716307046456)) (node (node (lf 99516339626117) (lf 835651) (lf 99516339626117) (lf 99516339626117)) (lf 12819161239) (lf 16711852185) (lf 3383707)) (node (node (lf 121506840682651) (lf 138555109113976) (lf 121506840682651) (lf 121506840682651)) (lf 12953575599) (lf 122610245099679) (lf 3359055))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 1597608) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622097) (lf 123709085573265) (lf 1153060609606910140)) (node (node (lf 10268893331) (lf 13422649416) (lf 10268893331) (lf 10268893331)) (lf 12819325083) (lf 1810525) (lf 3490073)) (node (lf 52231030431771) (lf 11806208974138999439392) (lf 17248821457) (lf 3375457))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 6241755205) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 14698602707) (lf 17249050817)) (node (node (lf 1253401) (lf 14362132566) (lf 1253401) (lf 1253401)) (lf 68723570745373) (lf 123709890977949) (lf 3211569)) (node (lf 35736342749213) (lf 1614019) (lf 1044961022799544484) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 10603749406) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 7449747535) (lf 9445818464107210014928)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286629) (lf 14967038103) (lf 141303419248833)) (node (node (lf 17044376608787) (lf 131956697071716) (lf 17044376608787) (lf 17044376608787)) (lf 139100905906333) (lf 53332690034775) (lf 3178821)) (node (lf 53330676293649) (lf 125908377182341) (lf 132506789388489) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 9664512016) (lf 2483101701) (lf 2483101701)) (lf 303139) (lf 12101532530700077023300) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 62128917192783) (lf 16980599003)) (node (node (lf 6641530511650192507012) (lf 1925315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12752044182) (lf 16711753881) (lf 3178765)) (node (lf 121506840682645) (lf 12819325087) (lf 14966972575) (lf 3424597))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 1925325) (lf 139104127393965)) (node (node (lf 927837191354310790) (lf 15033761888) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695672337) (lf 132506252353741) (lf 17249034463)) (node (node (lf 118208171548823) (lf 138551887888456) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029082) (lf 68725718605909) (lf 3522845)) (node (lf 86441664369572614550765582) (lf 106115557105825) (lf 1876069) (lf 3490145))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 1234000593027235859) (lf 12080431156) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132504104607913) (lf 51132995510293) (lf 17248952545)) (node (node (lf 31338296188937) (lf 136353804124246) (lf 31338296188937) (lf 31338296188937)) (lf 103916399665309) (lf 139103322218701) (lf 3473717)) (node (lf 53328528793625) (lf 1613893) (lf 1908841) (lf 3441009))) (node (node (node (lf 84122371432581) (lf 117658348077086) (lf 84122371432581) (lf 84122371432581)) (lf 3020201997) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 46732801155093) (lf 131954281152576) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674337476644) (lf 14430150857) (lf 3195139)) (node (node (lf 102815008792731) (lf 1925222) (lf 102815008792731) (lf 102815008792731)) (lf 9298010295745849426076) (lf 53332689936415) (lf 3211591)) (node (lf 123705863954589) (lf 47834058006599) (lf 128108474212521) (lf 3441021)))) (node (node (node (node (lf 4630618117) (lf 85772107743256) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 12101532530700077006856) (lf 110016382146554406048989228)) (node (node (lf 918828892453707908) (lf 876579) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 53331750363153) (lf 2072701)) (node (node (lf 1237015) (lf 16644595832) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 1794139) (lf 3457297)) (node (lf 8117414157133615939732) (lf 12819226783) (lf 12986944728738600452128) (lf 3359063))) (node (node (node (lf 4764803079) (lf 131951596797976) (lf 4764803079) (lf 4764803079)) (lf 11745435815) (lf 1794243) (lf 1957999)) (node (node (lf 44533509398541) (lf 1925288) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783081) (lf 132505178546321) (lf 140754267521246)) (node (node (lf 10671546515) (lf 14227914836) (lf 10671546515) (lf 10671546515)) (lf 68723570860085) (lf 68725987057741) (lf 3227941)) (node (lf 122606218076311) (lf 1153027620231151792) (lf 1603340847951945796) (lf 3424613))) (node (node (node (lf 13745036271623) (lf 15771861020) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 15906480325) (lf 132507192107241)) (node (node (lf 12013723795) (lf 136351522422836) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 1531274456545656852) (lf 141304224751841)) (node (node (lf 10330428900450345598984) (lf 15033262176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115557138589) (lf 121510330736797) (lf 3277119)) (node (lf 18143888220177) (lf 46734143692805) (lf 66528037642343) (lf 3539313))) (node (node (node (lf 110512261111941) (lf 10604077086) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 14966989007) (lf 1859795)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 16711950551) (lf 3293443)) (node (node (lf 981886983818403986) (lf 16107044971) (lf 981886983818403986) (lf 981886983818403986)) (lf 1432179320012783646) (lf 15101321435) (lf 3490121)) (node (lf 123708011454623) (lf 56629748359175) (lf 136904835670185) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 927851487757353094) (lf 1941739)) (node (node (lf 1155085) (lf 1376291) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 16040845519) (lf 991319)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 16711950549) (lf 3514795)) (node (node (lf 88521223397525) (lf 16913358972) (lf 88521223397525) (lf 88521223397525)) (lf 12953575583) (lf 15101321423) (lf 3260747))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 8560226109437932765320) (lf 132507057823917)) (node (node (lf 96216999387271) (lf 12080971828) (lf 96216999387271) (lf 96216999387271)) (lf 16040583343) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 47830433718279) (lf 123158724870216) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 14832853147) (lf 3408153)) (node (lf 52231030448159) (lf 11806208975238779568160) (lf 15101321437) (lf 3211615))) (node (node (node (lf 10134560903) (lf 11275567132) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 6241787981) (lf 16175194287)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 14430150867) (lf 17249050873)) (node (node (lf 14429708439) (lf 138552693194836) (lf 14429708439) (lf 14429708439)) (lf 68723839311901) (lf 105181121531399715726917660) (lf 3309867)) (node (lf 8191210140077751713934) (lf 1597507) (lf 128108474179749) (lf 3178861))) (node (node (node (lf 9739988966106397196292) (lf 11275583518) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128655344124076) (lf 1695823) (lf 141303419363505)) (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 1532083) (lf 1540282755446259734) (lf 141303956250849)) (node (node (lf 10805780629) (lf 15301656676) (lf 10805780629) (lf 10805780629)) (lf 103915996946589) (lf 9298167940976811278492) (lf 3506497)) (node (lf 35736342700049) (lf 125907840344261) (lf 66527500738633) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 57729796874309) (lf 1941613)) (node (node (lf 95117487743109) (lf 1597475) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 1712209) (lf 17249018089)) (node (node (lf 117108525670533) (lf 1597542) (lf 117108525670533) (lf 117108525670533)) (lf 12752142502) (lf 16711950537) (lf 3178761)) (node (lf 121506572230805) (lf 12953575583) (lf 14967070879) (lf 3178833))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 1695949) (lf 139104127590605)) (node (node (lf 113811198713999) (lf 13423149128) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446959) (lf 132505178595473) (lf 1153060609606779068)) (node (node (lf 118207768879251) (lf 15772221512) (lf 118207768879251) (lf 118207768879251)) (lf 16845889723) (lf 53332555817045) (lf 3522841)) (node (lf 52231030431767) (lf 106115691421873) (lf 15101206689) (lf 3408225))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 7315497029) (lf 62129722695729)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 14430134419) (lf 17249018097)) (node (node (lf 18143619768341) (lf 14362173526) (lf 18143619768341) (lf 18143619768341)) (lf 106115557187765) (lf 139103053766869) (lf 3326257)) (node (lf 53328528793629) (lf 1630403) (lf 1062975421309026468) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (lf 3288702989) (lf 5436465167) (lf 9445818464107210014896)) (node (node (lf 46731190542357) (lf 12885737536) (lf 46731190542357) (lf 46731190542357)) (lf 33538930286613) (lf 14430036119) (lf 9482761497348356702400)) (node (node (lf 32437673631771) (lf 136354743648356) (lf 32437673631771) (lf 32437673631771)) (lf 7084401006900703232156) (lf 53332690034719) (lf 3227973)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 132506789388457) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 131951059927056) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 12101424440460528091144) (lf 68727060930605)) (node (node (lf 112711552868493) (lf 15033172003) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 53331750395977) (lf 16980598971)) (node (node (lf 7822122132367603810436) (lf 16107044931) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465551376534) (lf 1117015867253227720) (lf 3244301)) (node (lf 121508719763613) (lf 12819226783) (lf 8265145767599913156766) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 10201382936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284316102788) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 15302197348) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 123709085556881) (lf 17248805055)) (node (node (lf 10268893319) (lf 117661971955796) (lf 10268893319) (lf 10268893319)) (lf 1548349) (lf 53332555767885) (lf 3359007)) (node (lf 88521357615255) (lf 141300197728433) (lf 59930430971973) (lf 3514795))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 876591) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 186923151433796) (lf 17248952513)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021045) (lf 123709890863261) (lf 3506485)) (node (lf 35736342749201) (lf 46734412161093) (lf 62129454243941) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 123155906297886) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 6375989263) (lf 2056419)) (node (node (lf 46732801187861) (lf 136352327729216) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674337476628) (lf 16711868629) (lf 3227907)) (node (node (lf 120407194837147) (lf 16107044966) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 52232909938719) (lf 3408201)) (node (lf 88521357598865) (lf 56630151028807) (lf 136905372803273) (lf 3473789)))) (node (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (lf 10773132750418740527108) (lf 14027399367) (lf 110016824881924623630434348)) (node (node (lf 43432789811215) (lf 1925155) (lf 43432789811215) (lf 43432789811215)) (lf 12819226791) (lf 62127843385361) (lf 68726792364093)) (node (node (lf 17044108140563) (lf 16912449603) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023577) (lf 6376104027) (lf 3522833)) (node (lf 8117414157133615939724) (lf 1581121) (lf 1585320401457348640) (lf 3178845))) (node (node (node (lf 1543626759) (lf 136349643374616) (lf 1543626759) (lf 1543626759)) (lf 11342766215) (lf 1925339) (lf 62129856897103)) (node (node (lf 82209907356971112272592904) (lf 16107503728) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 97318524493969) (lf 132506252353681) (lf 140754267521214)) (node (node (lf 118208171532435) (lf 14227955796) (lf 118208171532435) (lf 118208171532435)) (lf 35738221977645) (lf 53332555702301) (lf 3309861)) (node (lf 122606218043535) (lf 1153027620231151776) (lf 1603340847951945764) (lf 3457381))) (node (node (node (lf 40133852209159) (lf 131951865233436) (lf 40133852209159) (lf 40133852209159)) (lf 1925293) (lf 13758931085) (lf 132507192107185)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320592) (lf 1531274456545656852) (lf 141304224751809)) (node (node (lf 10330428900450345582600) (lf 15772418144) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139101174472885) (lf 139103053717661) (lf 3350935)) (node (lf 35736342732825) (lf 55531042086981) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 15771877406) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 16040730831) (lf 1859763)) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 15101255833) (lf 3326211)) (node (node (lf 981886983952621714) (lf 16108052592) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953575611) (lf 123710025195679) (lf 3539273)) (node (lf 88521223381137) (lf 98531217821735768159698950) (lf 1117024664621449416) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2182212c4250981 0xcdc1a086b10abe 0x1ca43f287b0931f 0x8bc1b383069323) (w 0xb84188422f821a 0x43411483069327 0x1c143fa86a0932b 0x17942e187bd132f)) (q (w 0x99a4ccc61107b6 0x1eea4cdc383071a 0x267e3e9899d8fe6 0x1c94386879d09cd) (w 0x3d417b470d82ba 0x268e3fe879c9343 0x1ebc4d2c7f30fe1 0x167c4d4c6a1134f))) (q (q (w 0x1bcc39d82209357 0x2ca4d6c0030de2 0xca40bf40b38552 0x1aaa4d7c19b0346) (w 0x4c400849b18d26 0x26943e9412b8256 0xbda4d9c6530d42 0x26de1a089b581da)) (q (w 0x99a4dcc6c71361 0x248a1c0c3810716 0x25121c5c50d0a2a 0xe2e1c589330a16) (w 0x20fc4168509105d 0x144c493438b8716 0x1444499450b8a2a 0x20ca285c50b12c6)))) (q (q (q (w 0x142c41f882d0a1e 0x1a4c36686ae8a17 0x1d4c3f287308a23 0x26ee3f987608e63) (w 0x26f636986c711f1 0x1aba4dfc7ef0f05 0xd7c28849c18d26 0x27163fe87ac9387)) (q (w 0x16823a9c7e50ea5 0x271e38185a18f5e 0x168a4e4c5dd0cb1 0x1d9c4e5c7070f6a) (w 0x273e2018058939b 0x27462c9838f0d81 0x26f44c686cd11ed 0x27561cd831493a7))) (q (q (w 0x1e4a4ebc39b0621 0x276e3d789d98fe6 0x1e724eec6230b91 0x1ebc2d2479d938a) (w 0x277e3c98703138b 0x1d9c3dac7b70f69 0x278e4dd875093c3 0x1e524e3c9c70f25)) (q (w 0x1a4c35649e58fca 0x8ac4b5826693cf 0x1b2c4e049e98446 0x27b62ec895893d7) (w 0x99a4f7c22304cd 0x7bc0e049f1858e 0x14b430786b08383 0x22c408588a693e7))))) (q (q (q (q (w 0x27de31186b293eb 0x1e22383c7070e65 0x96421687470f56 0x182432382668e67) (w 0x27ee11f831293f3 0x40c4fec2e50605 0x280616a83bc93ff 0xf0a501c223060d)) (q (w 0x281e0fc8a05871e 0x1d2612c87010e91 0xc52504c3890621 0xba41884a0b847e) (w 0x283e1b586ae941b 0x99a508c2e10605 0x1fcc3a84a1384f6 0x247648e8010942b))) (q (q (w 0x158450bc6290d65 0x286e3db87569433 0x1f643cb4a1d8f32 0xdac1814a1f8f7e) (w 0x288e11e83149443 0x136a512c39304cd 0x137a513c7030f26 0x1edc3cc4a2993be)) (q (w 0x28ae36386908f33 0x94a516c5391081 0x1f943f14a2f85aa 0x1f0a518c7630fc7) (w 0x1a0418947c38ffa 0x28d634a852a9467 0x283a3a3c74704b1 0x21bc0084a378ab2)))) (q (q (q (w 0x4d409c812f10df 0x241409588748273 0x15040c2412b8272 0x28861708a208273) (w 0xbdc3a9c7530fe9 0xd2c51dc6a51473 0x1fd251ec0ed0a82 0x1d4c3524a3f8fca)) (q (w 0x312520c2fd0ea7 0x1b4c4734a43811a 0x26ee4dd87f0948b 0x76c40f4a47874e) (w 0x292e3f287789493 0x293e20d8a4d8f62 0x1a4c35e4a518b46 0x1734142863894a7))) (q (q (w 0xa141294a558b92 0x99a52bc63904fe 0x14b42714a5986d2 0xd5e1ab8a5894b7) (w 0x1fc638187f10d49 0x169452cc9a70d49 0x27be4f7830494bb 0x1ddc38187bb0b79)) (q (w 0xb8418247bb882a 0x1e4c3f9877694bf 0xf6c2f284d7082a 0x298e4ed84d694c3) (w 0x29960bb85530a55 0xd661ac836d04cd 0x1e0237fc7010dfd 0x1c0621687150fda)))))) (q (q (q (q (q (w 0x299e381879309ad 0x28824fec0ff13f9 0xb9c1334a6981fe 0x29b60868a2094d7) (w 0x1362537c6950d05 0x1692538c53b01ee 0x1e5426b4a73934e 0x29de3fa8a758e0a)) (q (w 0xdfc1df4a798d4a 0x29f64f083a694f7 0x291c3524a7f8b3e 0x278e4f183a6948f) (w 0x3d426c4a8185ee 0x2a1624d85a49507 0x99a543ca590b3d 0x14244574a898d36))) (q (q (w 0x2a3630b86a29517 0x1cba3bec7b70ef9 0xd841c0472f8e12 0x2a3e0f983c50786) (w 0x2122548c3db09ad 0x27943fa4a9381de 0x2a5e35084df152b 0x1c1638287f50d49)) (q (w 0x2a661a187531341 0x2a6e3fc879909b1 0x14e41a18a9d8d4a 0x1bdc0014a9f81ea) (w 0xa5c1de46f78df2 0x116431d46f9853e 0x70a550c66f0ce6 0xcdc3524aa382ea)))) (q (q (q (w 0x24a43088930954b 0x232c1ed88d2954f 0x2aae1a18a3a9553 0x1a82556c11d02b1) (w 0xaac1d54aaf889e 0x2ace50888a69563 0x2aaa55ac2e10601 0x229c55bc0f50632)) (q (w 0x2aee0ba819e9573 0x2ad23acc7090eb1 0x29342d24abd8462 0x2ae655c88a8957f) (w 0x1e4e381879309b1 0x2b0e2d28ac18f5e 0x962562c49b0829 0x126c56147438e86))) (q (q (w 0x2b1e0f585391587 0x1e52564c3770d89 0x2a6c3504997932e 0x2b2e30885391537) (w 0x99a3c2c7850859 0xd541334acd869e 0x23cc4258acf86ce 0x26ee4dd86a895a3)) (q (w 0x183433d832b13dd 0x1f5e3ec87d693df 0x169432d8ad38f66 0x2b5e10b8a5e95ab) (w 0x2b662d28a4d0829 0x2b6e1ed85e50829 0x2b7636386cf1315 0x1a642c781770a55))))) (q (q (q (q (w 0x2b8602d815e95bf 0x28a2571c3db09b5 0x1fcc3934ae58936 0x1c243ee4ae78ea2) (w 0xc0a384c7690cb6 0xa041814ae98062 0x2bb607a82f895d7 0x1dea577c6db0d21)) (q (w 0x2bc6395877b8fb2 0xa32549c0f51525 0x12844054af38126 0x1944014af58936) (w 0x2be64c885a495ef 0x18c42e54afb82be 0x7ac0f0884a95fb 0x2c064ec872695ff))) (q (q (w 0x1bc40014b0389b6 0x37c34146f18de6 0x2c1629d859e8de7 0x562544c60d1511) (w 0x1362583c4d91602 0x2a941814b099602 0x2c3610a8aec9617 0x1ca2382c7050f29)) (q (w 0x1e563b187298fca 0x2c461d58b0f82b2 0x278a589c6930d7d 0xbda58ac9a106ee) (w 0x1732381c7030ea2 0x126c52e475187da 0x2c661cd86c4962f 0x1a8a58dc0f102bd)))) (q (q (q (w 0x5cc0ce4b1d8686 0x2c7e04980ca833b 0x5643968a1b05ed 0x139c3ce85a29437) (w 0x2c86578815c8f3b 0xbd2591c0e702b1 0xba43414b25842e 0x5cc0704b278996)) (q (w 0x1d5c17b4b298202 0x31422d84c09657 0x277c5384b2d819a 0x28ea598c53b165f) (w 0x2a1a599c34b01ee 0x2cde1a18b3583b6 0xbd259cc0e309b1 0x1d4c17d49e393c6))) (q (q (w 0xd2c0e78a868ea7 0x2cf630886a09677 0xcc619983310d05 0xcce30b83490d45) (w 0x1e9a59bc573166d 0x1e9e2bc842d137e 0x2cc2194c32906e1 0xadc1d443718936)) (q (w 0x2b361ad8acc937f 0x1a8a59fc28106e5 0x184407a83431472 0xf6c53b86a89473) (w 0x2d0658783ac94ef 0x2d0e1a381df0759 0x135a599c5451665 0xf6c54b4997932e))))))) (q (q (q (q (q (q (w 0x2a5e07785450c22 0x16f25a2c6110d45 0x2d1e3fa87e50f7a 0x2a725a4c1330621) (w 0xd2c07b8a9d8a8a 0x2d3615080b49697 0x3bc5a7c54509b1 0xf14166899a96a3)) (q (w 0x127c20d4b53877e 0x2d5e580815696ab 0x52a5acc6e70d21 0xb725adc007000a) (w 0xf0c1df829d04fa 0x3bc5ab84da96bb 0x28fc3de4b5f8396 0xdca5b0c6a3147f))) (q (q (w 0xc40868ab5064e 0x2ba65748ab496c7 0x50448e4b6585c2 0xe242c186c096cf) (w 0xd441b0826696d3 0x2db62c486c096d7 0x2a725b7c72f02ad 0x8dc1804b7181de)) (q (w 0x55a5b9c25d05c6 0xc4a5bac41b15e2 0x24725bbc05500ae 0xc0c55a80d70062) (w 0x1f943ea4b7985c2 0xf141c28b6a8fab 0x2dac53d4b7b8786 0x2dec16782c504ce)))) (q (q (q (w 0x1a9e54a86a694f7 0x16fa3dec7e50f79 0x287c2de47e5947e 0x2df60b88182952b) (w 0xe2435f86650785 0xa5c09b824296ff 0x1efa5c0c30f0622 0xc9c59f47bf8fb2)) (q (w 0x1de259fc3050606 0xa5c1e147798faa 0xf1416683808fab 0xb3c1334b83877e) (w 0xefc1e2837f070a 0x2e1e0ba8334970b 0xc1a5c4c389061d 0x2da25c5c025004e))) (q (q (w 0x188c3564b698db2 0x254c1fc8930971b 0x284e14c8a12971f 0x10725c8c67f0601) (w 0x19fc1824b93893e 0x17b425d8672972b 0x2e66232809c972f 0x2b3237fc6ff0005)) (q (w 0x1f541874b9b858a 0xe1456647d5870a 0x7125cec3c50786 0x191c1214b9f8156) (w 0x28925d0c6bf061e 0x9841b94a258732 0x8d611a83049747 0x1afc5d2c2a3061d))))) (q (q (q (q (w 0xc4a5d3c6930732 0xa7e1708993053e 0xc125d4c69704ce 0x18f43624aeb95d6) (w 0x1da63b587689757 0x264a5d6c2970629 0xe244c94baf944a 0xb845d383569763)) (q (w 0x2ed654486be9767 0x1a0a5abcb5709bd 0x1408b4bb781b2 0x14c1874bb98016) (w 0x2ef614e8a889777 0x2efe1b1835304cd 0xdd25e0c0f7169d 0x2c4a5e1c25b04c2))) (q (q (w 0x1afa5e2cbbf053a 0x2eb41e14bc78cf6 0x6a40c14bad870a 0x1ce63b587389793) (w 0x1b0c36086471511 0x25ec1a388589797 0x24d41a3884e979b 0xb8409989d6979f)) (q (w 0x2e745cd8b8497a3 0x99c1ca86c0970b 0xf6c4b84b9b9512 0x122c0594b9d926a) (w 0x2d360278b4c8167 0x192a205c3cf0815 0xf3c203464b8c12 0x16ce1e985b2880f)))) (q (q (q (w 0xfba268c3d109a1 0xf341f843ef879a 0x10261e7840887e3 0x18e231bc6070c6d) (w 0x181c31d46398c0e 0x188630186208c77 0x187230fc6030c3d 0xf241f2461d8c06)) (q (w 0xf8e1e483e287cb 0x87a1ffc3cb07fd 0x1814321421f842a 0x88610a82208c87) (w 0x2e0a52bc60714ad 0x150459d4b8383f6 0xede1db8bc49677 0xa4d6c2151359))) (q (q (w 0x1bd400146fd8dfa 0xe37d80028deb 0x352021c70b0085 0x1d0412c40d58e42) (w 0x9663a282588df7 0x10b2385c7810859 0x1e1c21647218f06 0x1d163c4842c8e83)) (q (w 0x11e2216c78b0859 0x1ff439b44798f1a 0x10e3fe80428e6f 0x35223cc7fd08f1) (w 0x1f6438e40d58fe6 0x1cb63db872c8e3b 0x1c7a39ac76b0e69 0x1fb437d471f8ed6)))))) (q (q (q (q (q (w 0x1c2e3f6870a8df7 0x1c8237ac7ef0de9 0x1f7c39e47218fde 0x1dae3ef876e8e7b) (w 0xa3b7c7cf0ee1 0x1f3c12c40038f9e 0x1d063e7874084b3 0x1c6a389c7ab0e25)) (q (w 0x1eac3b9471b8f56 0x1dce3d587a28ee3 0x1bf23c0c7ab0f51 0x1eac3a246fd8f56) (w 0x1c663af87188e8b 0x423a7c75f0e9d 0x10dc008475f922a 0xf461e88010886f))) (q (q (w 0x421e6c3cd0021 0x244c0084783911e 0xf1e1e380108f0f 0x421e7c3cf0021) (w 0x10c400843d387a6 0x10f621e80108863 0x423c4c8ad0021 0x23f4008478b9216)) (q (w 0x1e8e48080108f1b 0x423d4c8e30021 0x246400847ab9242 0x1f3e48280108f6f) (w 0x423ecc90f0021 0x242400847df9056 0x1fbe46480108fdb 0x423f9c8090021)))) (q (q (q (w 0x3c2204011909a 0x260048440801f 0xeda006c00d0881 0x1b5c5bf43af875e) (w 0x4dc09687a8876f 0x34007891c8883 0x1aba3fec9830012 0xc0a404c6370512)) (q (w 0x19ec34d8aeb06e6 0x213651283109057 0x1cca447ca31074d 0x17043018271089e) (w 0x8a4182444f8b7e 0x24a2464c2e1115b 0x25da471c5e30bd2 0xf4247ec5d90bc6))) (q (q (w 0x1aaa480ca33047e 0x26945a248099012 0x4dc0968788920b 0x242e13e8bbc9213) (w 0xf0c1df86c10d86 0xf0a487c593071e 0x2efc1d78913871a 0x2efc1618912922b)) (q (w 0x24541df491996a6 0x24860f58a84922b 0x2dcc17180310601 0x2dce4ce85be9467) (w 0x10725bfc0ef09bd 0x3bc5144bbd8936 0x2c0426f4bc58a76 0x3bc5eac15f17a7))))) (q (q (q (q (w 0x2afc20e4bd78a76 0x2f662b584f0957f 0xc0a5edc6930d81 0x99a519c2e31466) (w 0x10b25eec2cd0586 0x1e8a5efc4950932 0x27cc32d4be181fe 0x15bc2cf49f38b4a)) (q (w 0x2f961718b8697c7 0x29925f3c4610ac5 0x163634a858d099a 0x2062532c72f0fb9) (w 0x1c8a5f4c98317ba 0x1882001c1290006 0xc42094c7450f96 0x135a391c147070e))) (q (q (w 0x164c5ed4beb8a5e 0x2fbe2978be297db 0x2fc6074811f02b1 0x1ff25f9cac10b3d) (w 0x2f6c2438bf58b16 0xe3c5ed4bf79626 0x1aba5fcc6cd0b26 0x3c3d44bfb88c2)) (q (w 0x33a5fec009001a 0x1e40674bff811a 0x1b345ed4c01811a 0x279c30786529807) (w 0x301e24c85a4980b 0x302610181f31001 0xeea605c5390b49 0x18445b94c0d8712)))) (q (q (q (w 0x16942918bde981f 0x14ec07781830b3e 0x4fc0a2891c9823 0x2d9e0a48b66827f) (w 0x279a609c3c909ad 0x38c0af4c158d9a 0x3066315899a982f 0x1b2460dc39b17b5)) (q (w 0x1c2c3e3861e983b 0x1bec3a54c1f8c06 0x1e3e385878e9843 0x1b2452944a38946) (w 0x30963648bda9847 0xe241de835b1795 0x5043d54c278dae 0x1d3c2164c298292))) (q (q (w 0x30ae30186a08e9f 0x1a92616c26d0d51 0x18643504c2f8676 0x30ce2c9886a9863) (w 0x1faa61ac35f1421 0x164c3604c378e5e 0x221261cc6930736 0xd7c55a4c3b8b26)) (q (w 0x30fe1c483bc987b 0x1e8407480e50a91 0x3963c287410dee 0xa4e14882930369) (w 0x2212620cc370d19 0x131c2714c438736 0x311e19b83a6988b 0x9b630d826d0d45)))))))) (q (q (q (q (q (q (q (w 0x312619d8379074d 0x1362625c49d0839 0x343c54c4d81d2 0x30b2627c009001e) (w 0x44c3d54c2d84e2 0x314e3be87e898a3 0x138a62ac1f302fd 0x1a3262bc4c70222)) (q (w 0x2ff2518c3ad1462 0xdec1d54bfd91e6 0x316e3228a5298b3 0x31761b4862b13cd) (w 0x317e05684af0195 0xf3a630c6c91381 0xb3c1e04c63801e 0x1b5c1c781f31796))) (q (q (w 0x1d143e5861c98cb 0x319e3648c5c8f97 0xe2461382cf1795 0x343e74c278dae) (w 0x31a64a8800f0012 0x29362d18a4d0839 0x1b121bec75d06f9 0x2894360475d8cee)) (q (w 0x31ae34986c918ba 0x1692636c4c709e1 0x305c6224a4f949e 0x29343dc83d50e5e) (w 0x1d8c1d34c178b46 0x1e540af4c6f8e52 0x15842a987fc8f2b 0x1b5c4cd8bca98e3)))) (q (q (q (w 0x1cac3bd841c98e7 0xb144cd8bb498eb 0x28425dac6d7059e 0x1a8263bc35d0222) (w 0x111630c8445168e 0x269426b85b70d41 0xa9c5cd45b793b2 0x31e662e8bdb14a6)) (q (w 0xc3c32381490485 0x31ee17086c31326 0x31f655a8b65046d 0x16cc4c986b90d05) (w 0x31fe17084e909da 0x183430584e90d05 0xfc2274c2e118fe 0xe745e54c7f8012))) (q (q (w 0x15041a38a469903 0x320e0778bf2948f 0x21ca2bcc51f0af1 0x164c4364c858b26) (w 0x321e0a389d690db 0x2f6a644c6c713cd 0x14b45334c8b8d8e 0x196a646c6930d5e)) (q (w 0x14b42cf4c8f8c22 0x324e23d84c09923 0x2fca64ac5390b3d 0x15042cf4c978a72) (w 0xb3c16282669933 0x317662e899a9937 0x13c264ecc9b0779 0x328608e8c9f87e6))))) (q (q (q (q (w 0x328e0af89910b45 0x42652c53914cd 0x318a653c1110226 0xf3a201c4010806) (w 0x26ec1d64c638206 0x329a4ddc3450c2e 0x182c2d94ca78206 0x2ad41b581168b67)) (q (w 0xa9c3254ca994be 0x32b65ed8a531957 0x321a657cbfb1911 0x156c4d84cb185c2) (w 0xe7435f4cb38c52 0x2ecc63e4cb58c8e 0x4445678302996f 0x32ee14f83569973))) (q (q (w 0x2ad2052c0a50189 0x2ecc65b86ad050a 0x327265bc6c70d26 0x1d3c15d4a339466) (w 0x312e0328c4a8e9f 0x16f262cc2ad18b1 0x30c21ecc3d90c32 0x308415d4c31934a)) (q (w 0x33401180ca9843 0x265e30c8996993b 0xc3a65ec5750b45 0x1c9c0ac4cbf847a) (w 0x330e13b821e9983 0x1ec43f185b70d19 0x3cc26f4cc58f5e 0x36c0bf4cc787c2)))) (q (q (q (w 0x15a421985649993 0x15a62b988668acb 0x168a665c7b50fd1 0x272666c1e9093a) (w 0x8e06580cd0046 0xc0a667c1e51609 0x192c35f4cd1820e 0x122402680b499a7)) (q (w 0x335e34388b299ab 0x1a1c4604cd98276 0x337631186aa99b7 0x29e248ac3891229) (w 0x24244264a7987b6 0x2d3c0718aeb046a 0x22f453c88b70e0a 0x2302484c2e10a8a))) (q (q (w 0x13fc66b4cdf8a0e 0x338e1a38a9c99c3 0x2302672c6891171 0x136a670cce10a26) (w 0x33a61ed8ce7952a 0x1f0426ec79909b9 0x1a244594ceb8b7a 0x33be66b88c099db)) (q (w 0xf0a678c6250ce9 0xd243a14cf38712 0x33de36788be99eb 0x22ca67ccb470d51) (w 0x12743ce4cfb99ca 0x15041a58a8699fb 0x340666585a299ff 0x2efc1de865f1829)))))) (q (q (q (q (q (w 0x22e232fcb130c8e 0x34164608d038d0a 0x167c3d789d91781 0x15a44594d078a72) (w 0x342636689148ad3 0x342e02b82a30485 0x29c2686c6cd1625 0x1a92687c7af13b2)) (q (w 0x14ec5f94d118696 0x345638c8bde9a27 0x211c29d81e517e5 0x3466250865a9a2f) (w 0x2b5238cc7190115 0x230268dc2b70942 0xfe43ce4d1d99b2 0x289268fc49b0ae6))) (q (q (w 0x126c67b42318462 0x348639e871699ef 0x348e32c8ad30b49 0x1a92692c9df169d) (w 0x178445c4d27868e 0x171c11b4d29915e 0x28fc3544237806a 0x28fe19b8a868b8f)) (q (w 0x1db6378876d07c5 0x1b12539ca730d51 0x2f4443340b38166 0x1ac2695c8b30ae6) (w 0x140c6774d2d8c62 0x1b341df4d2f8a2a 0x34c61c483650402 0x34ce28684f919dd)))) (q (q (q (w 0x15ac2788d0b1a19 0x34d4687859a9a6b 0xc5418888a70d02 0x1a2c28b813b1326) (w 0x22c429d83890936 0x34d645a88af1a66 0x34de61a81631325 0x1ebc2cd856b17b5)) (q (w 0x34dc4538a7113b2 0x14ec69a88c10dbe 0x211c1c48d331162 0x34bc457849b1a62) (w 0x28fa698cce1116a 0x58c4338a11039e 0xb8469589931692 0x14142a08b4b114e))) (q (q (w 0x230c1c4850d1162 0x2d2667088b51a62 0xd2c09d8993114d 0x269434386a51166) (w 0xa841214d338f5e 0x4cc0e28315009e 0x15ac0e481cf10ce 0xe24699859b0b4a)) (q (w 0x126c2a08b491182 0x34c44618d2f115e 0x2ca5a4cce1116a 0x30341888bdd0cf6) (w 0x13c150817516d6 0xc5445e81c50386 0x1b1468584f08167 0x22cc188867b0d02))))) (q (q (q (q (w 0x15ac05988670ae6 0x22c2059c315116a 0x229c17784f909b2 0x1a1c4c986a51166) (w 0x166c3d789d9134a 0x338445a849b0166 0x230c5a488470402 0x34bc45788c11a62)) (q (w 0x335a059c8c119b2 0x2cc29c88b109f2 0x34c44618ce1116a 0x33ea059c3891182) (w 0x2ce0598b498a0a 0x31cc43382cf140d 0x22cc45e856b0ae6 0x335e5a48cee859f))) (q (q (w 0xf0c1de81c9147d 0xb9c4618c9b0a72 0xe2436b83110cbe 0x13e409d88b1117a) (w 0x22d405988bf19ae 0x4ec1884a3f99c2 0x1b5c36082cf0cf6 0x22fc51f856b0712)) (q (w 0x2ce67088b50166 0xe3c40181d910cd 0x72445e83bf16a6 0x41c68b89f4859f) (w 0x229c170830301c6 0x22d45a488c10636 0x28fe05988a919c2 0x1f4a559c31b1565)))) (q (q (q (w 0x22dc32983db14ce 0x99c45f86310936 0x14b42ea863d0cba 0x1af43078395073a) (w 0x1b0443386af0d22 0x22c42b986931912 0x22f4282850d1166 0x2f9c3574cd78ad6)) (q (w 0x13c433c84cd0d5a 0xb84695878916ee 0x41c07e810b0212 0xc6c55988a702c6) (w 0x28fc2b58cd71182 0x34bc4578ce1116a 0x2cc251fc0b31152 0xbc42e04ab383ca))) (q (q (w 0x28fc3638d0497cf 0x76c2b985a2947f 0x229c09d8cba99af 0x22cc28288c10636) (w 0x22a445e8a3f19ca 0x24244234a3f8166 0x32ee45e8337159e 0x41c42383471211)) (q (w 0x1702484c2e10606 0x242266cc7970f7e 0x32e459f49099976 0x264c48488b113ea) (w 0x230c45488bd053e 0xc6c68e88a705c2 0x28fc69788af1182 0x1a42059c0b31152))))))) (q (q (q (q (q (q (w 0x27d636789098bd6 0x5a2059cb490165 0x31251fc10500ea 0x1a4265dc0ab052e) (w 0x13dc67d4ce18d9e 0x7ac3d78c951162 0x2cc411831f1182 0x2e961538ba499df)) (q (w 0x6f40dc802d0335 0x132c362814b0f12 0x33dc34841bd8cf2 0x138c2848237115e) (w 0xe641878241037a 0x2bac52f81eb0b46 0x14b408884f7053e 0x15044238cb9174a))) (q (q (w 0xc6445382e1117a 0x2cc411831f1182 0x22e41fc8a8a837b 0xc7c46084f71166) (w 0x268c27380b31046 0x22cc08e81bd0f5a 0x211c65c84f7053e 0x229c17088bd0a82)) (q (w 0x208c18f88c10632 0xb8458541bd8166 0x208c11bc319114e 0x349c4234a8b8166) (w 0xc644538a8b0222 0x33b2545c0b31046 0x26945454b0b8282 0x200a0dec1bd19de)))) (q (q (q (w 0x8da05cc0b9018a 0x22c429c8cef134a 0x2ce40598823037a 0x22c429c8cef13b2) (w 0x3fc3c441bd837a 0xea410980b8846f 0xddc1cb82a50532 0x2e6043805b073e)) (q (w 0x194152c501115d 0x51c10980c51006 0xa5c45c86891166 0x2e605c830f0542) (w 0xc0c45e86c71765 0x229c0de88c305c2 0x208c18f88c10632 0x40c3c44a8b8166))) (q (q (w 0x2e40c24cef8226 0x1da4397873502ae 0xa7c2cf811d0f72 0x211c19b83570a76) (w 0x29b45b280250056 0x23040f58599117a 0x230c1cf82e1063e 0x33bc45880e3037a)) (q (w 0x208c18c88a71516 0x344c423402b8166 0x22c4015878901fe 0x7ac54580e319de) (w 0x2cc4118319114e 0x2e60f58bf28057 0x2eee1708bbb1325 0x8c267bc8bd196d))))) (q (q (q (q (w 0x32a45dd8cf7117a 0x230c18c88a709a6 0x208c18f88c1037a 0xac00580050166) (w 0x1b1c5d986ae8057 0x230c45e82318d26 0x229c18f88c1037a 0x138405988230632)) (q (w 0xae01588b11516 0x1464271842f07e1 0x64c0cb8b5b0b2e 0x2f2c5e18a8f09da) (w 0x1f5416286790d32 0x90c5d0825b0df2 0x22f45c4831100a6 0x1a442fb89f50712))) (q (q (w 0x208c453831d1182 0x11c06441978166 0x13b41088cd50296 0x164c67641bd8372) (w 0x12402780c90422 0xa1c0de83150486 0x198c1de8b6b04ce 0x1b041db8c9b0c8e)) (q (w 0x19ec17382e90d7e 0x166445e8691032e 0x230401588a90712 0x2cc41188a7063a) (w 0x32410841979172 0xd8c1b283af013a 0x10cc29284250a22 0x2d6c2cb804d008e)))) (q (q (q (w 0x1360dc84ed0296 0xa7413f8bdd05b9 0xede45e8d0d077a 0x2dfa270cc5d0cbd) (w 0x49467e4a8b87b6 0x7cc10188671006 0x208c1fc8389077e 0xac45482cf0166)) (q (w 0xc7463b88a696ff 0x22e25d0c0b31046 0x230427b88b316fe 0x22a42a088471742) (w 0x2dfe29c88b10056 0xd740cbc1970c01 0x16d434e869116fe 0x15044238ba11182))) (q (q (w 0x14e4458802b1152 0x1b4c28488af081a 0x22c44238ba11182 0xac45485390a82) (w 0x22e42808cec96ff 0x31de029824298bb 0x65a654c6d30d21 0x32a436985b50d3a)) (q (w 0x8da0cbc02b1152 0xe245b28a111776 0x22a462e819706ba 0x2ba43c441978056) (w 0xd7434388b30282 0x2ec41708b8900a6 0x65c460831d114e 0xac45480b31046)))))) (q (q (q (q (q (w 0xe2445e8a32832f 0x28ce2da802b1152 0x22fa4d4c6111351 0x1ebc4d28a33167a) (w 0x65c42381e10b3e 0x28ce5bf80b31046 0x26a636b89a9117d 0x1ebc4d28aa51465)) (q (w 0x211c0f0859f1352 0x2dfc0598823032e 0x229a4d4c02b1152 0x1ebc4d289a91a22) (w 0x65c42381e10b3e 0x65e059882316fe 0xff408f86f719e9 0x29440ab80c3003a))) (q (q (w 0x19640328c4b0c82 0x80c15588671006 0xefc1de884703e6 0xcdc19e834b05de) (w 0x22ac4438389150e 0x175405988231176 0x1ee438f872f1172 0x1ecc3eb87b11496)) (q (w 0x17c4457849b0b36 0xac45486d30d22 0x65c45b89f5117e 0x2a2437c8b88803b) (w 0x1afc33d830104f6 0xef415586590c7a 0x1f5c24d802b1152 0x26942ea8aa50f66)))) (q (q (q (w 0x22bc24d859b0f5e 0x22a436986910be2 0x22dc4fa88bf0056 0xe2400e88a7032e) (w 0x2a3a00ec02b1152 0x211c061c35117ba 0x78416788671006 0x208c45e81d503d2)) (q (w 0x544528427b8166 0x13dc45983f90f3a 0x9ec00e85391162 0x22fc45c88af0936) (w 0x1a444fa85d50be2 0x22a405988230da6 0x760cb88b70056 0x15044588ba1108d))) (q (q (w 0x2c2c45c41518a72 0xb8467782350f12 0x2cc411831d114e 0x78464142cf80a6) (w 0x22a40a880b31046 0x2ba411b41518056 0x544423835d1422 0x2e2402982cf1162)) (q (w 0xc744538bb105c2 0x65c45b801d1182 0xac45480b31046 0xd942af8510803b) (w 0x2e9c174804c82a3 0x197c1518649062a 0x266c1e18d0d17b6 0x22f41b18bbf075e))))) (q (q (q (q (w 0x13636686910166 0x18f40cbc2ab0ca9 0xe243668d0d077a 0x8de30785d5117e) (w 0x1f5c11b8c190cbd 0x1444296859f0f66 0x22f4348804d1912 0x230c366827b0b32)) (q (w 0x13601588a9003a 0x35c0ca852502f5 0x197c1db81b9066a 0x245461a8c1517b6) (w 0x270c1c48bb105c2 0x230418e88a706be 0x230c3668693009a 0x2cc41188bd003a))) (q (q (w 0x1e2200ec02b1152 0xc4418780d700a6 0x13613b8c1e8057 0x1e120cac27f0779) (w 0x10bc2b142378e7a 0x30e0618b8284f7 0xefc361829d16d5 0xb3e54781f3071e)) (q (w 0x2eec28c8cef15d5 0x16641cd8cb11796 0x17dc170801d0ad6 0xc6445386cf0d22) (w 0x208c454831f1182 0x4e442343af8166 0x6c55a833706ce 0x1cec2e0821f042e)))) (q (q (q (w 0x1e5c38587350f7e 0x28a426f84450f36 0xf6c1348aeb01c6 0x31ec4588a250a72) (w 0x15bc2ba88b309ee 0x22bc1d788670ae6 0x230c45b85d50bee 0x1b3c63589f50d22)) (q (w 0x15ac45d88ab117a 0x229c17081eb003a 0x22a418f88c10632 0x2b1a1d7c0b31046) (w 0x2af465b43b781c6 0x2bac1db88c31766 0xebc45f82e1117a 0x140445784f71162))) (q (q (w 0x229c00e85731166 0x22a418f88c10632 0x2a22222c0b31046 0x289436186c1174a) (w 0x1c7e121830e8be3 0x1114433839b1776 0x15ac45e85f104b6 0xc6445382e1003a)) (q (w 0x111605988231152 0xb84187825b0485 0xc64453839b1776 0x245605988231152) (w 0x1c7e5dd82e10e3d 0x22a418c88a70736 0x2d124d4c0b31046 0x85c30885d70fca))))))))) (q (q (q (q (q (q (q (q (w 0x43411a8305116e 0x9841b988b90fcb 0x2d9419b89151352 0x275c5dd813d0f12) (w 0xc6445382e10736 0x1b1c46183af117e 0x22a418f88c1088a 0xdca48ac0b31046)) (q (w 0x1e245b283370fca 0x96c130829f0282 0xa923f2c8c305c2 0x33bc1dbc8b1076e) (w 0x90c1878a2515d6 0xb8445e88b90fca 0xebc45f8319114e 0x230422286c71186))) (q (q (w 0x2cc41188a9063e 0x245443385731166 0x13dc1db47e5803a 0x1f945dd8a2515d6) (w 0x245443385731166 0x22fc22286c71186 0xb8400e88bd075e 0xc7c4608319114e)) (q (w 0xebe05988231152 0xede55f81531451 0x19ec222c6d30d81 0x15a23f2c56b0622) (w 0x15a63f281490286 0x2e943f2c2431711 0x1b4c36086c30cf6 0x742b583890ad2)))) (q (q (q (w 0x284200ecd05075e 0xae1708ae90056 0x337a1d7c0651725 0x15a600e88b51a06) (w 0x22c40598b711045 0xd7c42388c30ad2 0xaa2b4c33706ba 0x90a015c5690712)) (q (w 0x13f467d4569852e 0x230400e88b5122b 0x208c01588a7063a 0x83c48c402b8166) (w 0x22d427e8cec9233 0x22a418f88c1003a 0x22e405988230056 0xae0868234803b))) (q (q (w 0x16fa059c3db09bd 0x269c35449a98bae 0x269e29e8615150a 0x270e1a28c2d0759) (w 0x2f5a519c51f09b1 0x2f4c0ac4aa583c2 0x2b1e0f085a4957f 0x562585c5391825)) (q (w 0x14ec26f4b3d81da 0x13745954b7f81de 0x2e4e50e82f689bb 0x2b125d0c6470d85) (w 0xf2e1e483cb0bd2 0x1b845d3c4bf0b61 0x26604c89ae97af 0x304e32285870d85))))) (q (q (q (q (w 0x1a3260ac0f705ed 0x1a144864c1998a6 0x19142ca86c2985b 0x31ee2af86b098bb) (w 0x1a4c641c3630d59 0x1a4c65a4cdf8c62 0xbdc3988182996b 0x33be3fd86a48e63)) (q (w 0x172a67ac1db0b3d 0x267c3294cfd8c46 0x3d426d499f8b7a 0x1940ae4d0b8792) (w 0x1af465586c09a23 0xf2c2f48c189957 0x101620284f08797 0x2c0e1e48b0302b1))) (q (q (w 0x3f417284cf01c1 0xa6433840e1825e 0x28d62bd8a34825f 0x1b0a60ccb9309b5) (w 0x2a3223ec47d08fe 0x127c32c4a8d868a 0x292c3b14d13856e 0x34761a182f49a2f)) (q (w 0x33a693c6891219 0x2e32695c4b9012a 0x3382697c69306d6 0x129c3394ce18bf2) (w 0x32d63648cb4894f 0x2446488888d1841 0xe9a610c6c918f1 0x30b448d4c7983ca)))) (q (q (q (w 0x2da63498b689a63 0x1aaa699c2e10625 0x34d634986230d92 0x246a69bc3890629) (w 0x349c4818c2d0a0a 0x34e608583049a4f 0x1af20cac19513cd 0x161c62d4d3b8b06)) (q (w 0x34f61158a5e98b7 0x259a69fc343074d 0x350e4a58d418d12 0x34004800f0f45) (w 0xe545f24d459282 0x3f408487a297cb 0x8ac17183009a8f 0x27c615e89f09a93))) (q (q (w 0x20026a5c36b1095 0x29226a6c1ed03b6 0x7f44874a4983d6 0xc6c3464d4f8db2) (w 0x3400787de9aa3 0x28d26a9c83b0012 0x25da51ac54b099a 0x2c4a6aac5e10bd2)) (q (w 0xc9c1334d57944a 0x356635786ab0512 0x92259ec1cb1679 0x168a6adc031004a) (w 0x192a6aec49d03b2 0x1f526afc2a90916 0x85468e4d618cf6 0xc0c06b87829a3b)))))) (q (q (q (q (q (w 0xc3c11e835716ca 0xb8444f89931776 0x3596344889a9ac7 0x35a60a48d67912a) (w 0x32da6b5c1090469 0xd5c1808a250446 0x32de170889f0732 0x1e0c2d9832f176d)) (q (w 0x227c111823f04ce 0x8ac443432f85c2 0xe641ab8301196e 0x221a5dbc2e1113e) (w 0x1e0a5dbcbb71ac6 0x21944228143021a 0x219606b81d303be 0xd9c1808223110d))) (q (q (w 0x4343c18bbb144a 0x32de06b82e1113e 0x922637cc6f02b1 0x28941118ab504fa) (w 0x14c1bb8c6f003a 0x47444f8bbb008e 0x21141a3886501c6 0x358e5db88a5196e)) (q (w 0x2d8c6adc27d1ab5 0x26644484b63861a 0x17e42fe88991142 0x22824ccc2150be6) (w 0x183c3358a730936 0x1a0c44b85b30ba2 0x1a2444a84eb09fa 0x112c38c44eb9136)))) (q (q (q (w 0x4e460885a5016e 0x1cd43d788a105be 0x2d3c3cd89d90d9e 0x13ac448850f112e) (w 0x94c13e83730656 0xc3c11e89990d22 0x223412a800116c6 0x38c1cf82e1113a)) (q (w 0xcc5b2834710ca 0x224c2a280250062 0x35c6b187830226 0x32dc4228bb7114a) (w 0x28941874001910e 0x1bca12ac2e1113e 0x8f43c189ef0b66 0x34f4114825500a6))) (q (q (w 0x297c5758303110e 0x293a000c2e10002 0x35a43c142558936 0xb845b2830301ae) (w 0x13ae1c28cbe86e7 0x222c4438373159a 0x6170889f0002 0x22940818b711125)) (q (w 0x2b3c59f8845066e 0xa7c44f8acd1326 0xdce1708001176e 0x224c12985451331) (w 0xdcc3c18113004a 0x211418988a5047e 0x2b341708acf167e 0x99c140827d176e))))) (q (q (q (q (w 0x414f8993064e 0xcba140c887113e 0x644064432f8456 0xcbc4434191819a) (w 0xa045b283030602 0x44c9829f0626 0x14146b3400185c2 0x600088210503)) (q (w 0x27ea197c1131159 0x1a1444d43738292 0x1702000c0011146 0x85610a866b87b6) (w 0x52a379c6851145 0xe9a3c1c23f01b6 0x82c0664845839a 0x7e41df420b897e))) (q (q (w 0x183c19b86b090cb 0x169432d8a310a5a 0x223615b84a103da 0x13c244ec45d07dd) (w 0x1a4244fc6c50cf2 0x15042d248a38da2 0x266629c84d8915b 0x352259fc49d0b49)) (q (w 0x7740af4b63869e 0x1f5c31e8652976f 0x222418c8d1c9823 0x19142534cb78002) (w 0x11941458636894f 0x352629b8c069a3b 0x22626b1c3370779 0x2a4210ac891042a)))) (q (q (q (w 0xaac6b14d67943e 0x35a633c84e29ac7 0x2e1a6b6c647177d 0xe246864b8785ce) (w 0x35c613f86369adf 0x32dc6b9c5051041 0x14e435287fb0eb2 0x222436d88a50686)) (q (w 0x225427e88970002 0x221c2fc86911aca 0x32dc27b8892996f 0x1a4265bcd65112a) (w 0x35de3748d758bf2 0x32de4438cb71116 0x35e66b284f71129 0x85251dc5391475))) (q (q (w 0x224c2ea85f30bfa 0x28ac45242159af2 0x208444889210a72 0x13f42828501112e) (w 0x32dc4508d65112a 0x1d5c3da8d791126 0x1d543df8887042a 0x141454188209143)) (q (w 0x1bac45288970a72 0x225410a86910dbe 0x22246bc88931aca 0x1e643aa87bf0002) (w 0x221c450888b0eae 0x222418c8b0c8eab 0x1d546bc88930002 0x225e3cc8ae28eab))))))) (q (q (q (q (q (q (w 0x17f43e088991122 0x3d444382150be6 0x35e444982811042 0x665480011112) (w 0x444587551ae5 0x226c3798d65112a 0x8562f4868c8003 0x1aca140c03507dd)) (q (w 0x12d433a46f38c56 0x349c41447558c52 0x6fe0df8cd49043 0x337a414cd0b1041) (w 0x42c6a348878d9a 0x222e3648d2e9113 0x30c2415c6931055 0x1a4c65748918a86))) (q (q (w 0x22560eb8c589127 0x291a094c6030251 0x1b5c5c2489983ca 0x228658188209137) (w 0x2f12452c6e51231 0xacc4dd491983c2 0x138636b84e09377 0x323232fc6cd0cbd)) (q (w 0x16a40de4a478d8e 0x464003811a837b 0x46e36388928233 0x20620dec1650379) (w 0x30f2449c8c10102 0x14dc2164b038446 0x87417c4b0d8a5e 0x1db6000876c843b)))) (q (q (q (w 0x2e9a5c2c6cb14a5 0x154c5074ba78daa 0x17e45774a0f8d2a 0x2f162d9868295df) (w 0x30c624d861114e5 0x3166343868912f1 0x1a0a627c96b189d 0x8fc1274c8d8d26)) (q (w 0x2dcc3d74caf80e2 0x318a5b9c611150a 0x13342784c638226 0x335629a84d6996f) (w 0x27642a18aaf09ad 0xb841974aaf934a 0x342e344885899bf 0x1a244bd4d2790a6))) (q (q (w 0x24c26a3c9571a5f 0x238e471896d0bce 0x35964a8868912e9 0xe1411e81650629) (w 0x171e2e389a89ae7 0x35e6250849d1261 0x13c26bdc6c714a5 0x155c2d84d7d8b06)) (q (w 0x9c40944d7f896a 0x22094c6530cb2 0x306a6c0c4b7095a 0x111c2cf4c1b8d96) (w 0x42274d838b46 0x1bc600086f0889f 0x1bfa37ac0010de9 0x437b46ff8002))))) (q (q (q (q (w 0x1bf600086fc8def 0x1d223a3c0010e8d 0x43a147498002 0x1bee00086fa8e87) (w 0xa12cc00104b1 0x439940038002 0x600080e48e67 0x19d2072c5250b2d)) (q (w 0x12443994d85891e 0x20fc27c89549b0f 0x13dc28688309b13 0x8fc1284d899b12) (w 0x17cc4b34d8b80e2 0x24dc282882e9b1b 0x36463a087a09b1f 0xfe0d8803f0365))) (q (q (w 0x6c625182b10e65 0xac63458d891b1d 0x363e18c80f51501 0x26226c9c6891061) (w 0x1bc43874d958936 0x126c32c470f80d2 0x15b42978bf29b2f 0x2400687ec9b33)) (q (w 0x19b26cdc95f001e 0x10b26cec6290962 0x154c6a94d9f8dfe 0x79464c4da18ac2) (w 0x35b66b68d0c9933 0x21426d1c67b0d55 0x17426d2c0f501da 0x9841b742338466)))) (q (q (q (w 0x8f45354da784b6 0x1b12535c3150622 0xd0460a4da9944a 0x36ae1eb8d9e982b) (w 0x172a6d6c53919e9 0x181c21a85c90502 0x3643af4daf8c16 0x183457483030d06)) (q (w 0x183435640d98c16 0x1844675475f8c0e 0x1a244a84ceb8a8a 0x36ce30b87329b63) (w 0x1afa6dac4f70ac5 0x31dc1884db78da6 0x1a144c14c77861e 0x18243068db71307))) (q (q (w 0x1aaa6dcc9750712 0x5a26ddc6070c1a 0xe6c43f4dbd820a 0x18342b585730d8a) (w 0xb8469c487f8c12 0x25ac4f485ca9b7f 0x182c303826504c6 0x18243068d3a84c7)) (q (w 0x27a652d8b7284cb 0x296e19c833f0e91 0x1cca69dcdbb130d 0x14e469d4345868a) (w 0x7ac1d54d3b8a5a 0x9961328db09b77 0xc526e0c39b16d9 0x1d243e84dc38276)))))) (q (q (q (q (q (w 0x371602b84068fa3 0x1cca131c2631179 0x29844b54dc78c82 0x24bc6d7849b07f2) (w 0x25d4282851512a2 0x14e434886cf12fe 0x28ac4c3850d1282 0x2984368895e94c3)) (q (w 0x4743ce4a618d22 0x240443f849b07f2 0xcbc5938951125e 0x25fc4ba84f70a12) (w 0x1b444af81eb0d9e 0x20ec65488f30d22 0x1834170868314c2 0x21fc64a432f8c16))) (q (q (w 0x1fe428087b512a2 0x14e453b86a9125e 0x184445e832f1282 0x1b3c4bf8a2b130e) (w 0x1a44368895f03d6 0x298441d8ca911e6 0x85c4f4432f84c6 0xfc418183070d02)) (q (w 0x10d42848111125e 0x257c0f58a2b130e 0x20ec65488f30da2 0x25fc2eb85b514c2) (w 0x4464ba86910d9e 0x13421f8cca50f5d 0x36408880ff06e6 0x2d9463e86830606)))) (q (q (q (w 0x183412f85b505c2 0x217419b860b087e 0x28ac4c3832f068e 0x3661318ca911e6) (w 0x2a7c4a084f71ac9 0x32a447980d911b2 0x298441d8a2b130e 0x36634886d112be)) (q (w 0x166a088c4f71b61 0x2b6a12fc3db07e2 0x14144a0895107f2 0x17cc4b589750a1a) (w 0x17e44bf85fd125e 0x36d42cb426381b2 0xc6446c839b06d6 0x98c41d81eb14fe))) (q (q (w 0x126c2cd87b11496 0x15ac1bb85a712be 0x10d43048cab0d7e 0x36e4479843f0876) (w 0x17e44bf85fd125e 0x14b43af833701b2 0x98e30686070d56 0x16f41ed81111281)) (q (w 0x7ac2d187af133a 0x17f449785d50936 0x18446dc88f312ea 0x17cc4b58263130e) (w 0x1834655856b12fe 0x44621d80d90bf2 0x444132c26512bd 0x34ec2cd411192ea))))) (q (q (q (q (w 0x1834655856b0936 0x16f43e087b50876 0x20ec286894107b6 0x18442fe892f0222) (w 0x261c2ea85f912fe 0x3642f9896b04c6 0x1c0a088c97504ca 0x99618c826381ea)) (q (w 0x442197c7af1241 0x36606c88bd0d1e 0x101a088c7950759 0x3d4571405180a2) (w 0x10d619b82f687e3 0x10ee2e08cc30b79 0x260a21fc0e71b3d 0x335206cc97501b2))) (q (q (w 0x1bec3e344d187b6 0x12963c784a48b83 0x132c174813d1651 0x17c37a874c8997) (w 0xa15dc2bb00c6 0x49c37f4607989a 0xcf435141218242 0xe9615983a48c13)) (q (w 0x194a305c1eb1a7d 0x14dc2d2460d88a2 0x1d7e15787328e9b 0x10523c7c377074d) (w 0x36f241dc46b08e2 0x223c346485d80f6 0x223e3ac8c1490ff 0x196245ec0f90ded)))) (q (q (q (w 0x306a46cc47508d6 0x1b2c5ed48f38b12 0x1d043d085469203 0xd7e1af8d4a8e83) (w 0x30d461e8031022d 0x31941b08bca8063 0x250606c8bae925f 0x2ea24a8c1071441)) (q (w 0x266c188495f81b2 0x11cc329496b81b2 0xfd41f1447388d2 0x1e7c3d0870b0ede) (w 0x28922a3c44d0a8e 0xcf417a476f81b2 0xde41bd87428f43 0x25fe1c48c0292eb))) (q (q (w 0x1cfa4c1c3890d81 0x266a1f1c3e30ee2 0x364133473f81b2 0xe0606c838084cf) (w 0x2a823b8c0d9151d 0x3641ac498781b2 0x266e06c8ace86b3 0x2b324f4c0d914a9)) (q (w 0x3645b54a2181b2 0x295606c8b7a944b 0x2e0a509c0d91425 0x3645df4a6181b2) (w 0xd5e06c835694ef 0x2eca53fc0d91735 0x3644264a8f81b2 0x2606c8008909b)))))))) (q (q (q (q (q (q (q (w 0x2f72550c0d916a5 0x3640064acd81b2 0x3e06c800e801b 0x3082567c0d918d5) (w 0x3645da4adb81b2 0x2d4e06c8c729653 0x32e25b5c0d918fd 0x3642704b7b81b2)) (q (w 0x197e06c865e89c3 0x8c25c1c0d91935 0x36444d423181b2 0x2e6e06c8d089137) (w 0x100a53dc0d914f5 0x3642f8440381b2 0x30e06c80c28be3 0x2292167c0d9059d))) (q (q (w 0x3646ac48a581b2 0x2ebe06c8d569753 0x36024f8c0d913e1 0x3645354bb381b2) (w 0x2ed606c8da894d7 0x1fba06cc0d91ad9 0x2f444214bbf8012 0x3c00687d897bb)) (q (w 0x191c5cb4c038012 0x3c0068bbe972f 0xf14163873e977f 0x189c2e84c1b877e) (w 0x1b02610c5ef044e 0x4cc1cd89d70cf6 0x31363b78bca987b 0x1e22632c35313e1)))) (q (q (q (w 0xf0a635c009001e 0xd4c639c73f13e2 0x1b341a9cc1b06c6 0x2e861ce8ba098fb) (w 0xcd418781b70f05 0x6de535826705ce 0x1d1a3c1c08d006d 0x234263fc339067e)) (q (w 0x236a64dc83301ea 0x209265cc83d01ea 0x2a4e549881d01ee 0x330e46980f51069) (w 0xc3a66ac63d0d85 0x18dc3b78431047e 0x2ad435882230456 0xdac5348a6d18c2))) (q (q (w 0x170a534c69305c2 0x1dbc65f45c38c22 0xb841b38ad114db 0x1dbc4cd8a0295a3) (w 0xd846394a038732 0x1b641a8cc1b06a2 0x2ae05580c498e7 0x2ea265fc05d02b9)) (q (w 0x1a4c3608d098732 0x282a69fc6cb1a77 0x49459e4a0b826e 0x355e1bd87329a97) (w 0x2ad2639c20718e5 0xe441334d598456 0x31945024391872e 0xaf416381b6940b))))) (q (q (q (q (w 0x165a0dbc389077a 0x31965ed8b13090e 0x26c26b2c76f14d5 0xa741ab49b18c56) (w 0x12c46ce86ad0cea 0x1b244d84d6d8c52 0x36061118ab49363 0x24007800d0021)) (q (w 0x19ec2ca8cd29b3b 0x334e1cd89d7187a 0x207407f810d0fbd 0x36a6247841c9b3f) (w 0x344a6d7c2e113f5 0x11c1244db18c7a 0x31ae0068c6a9b6b 0x26b6010833f1359))) (q (q (w 0x306a6dcc6410cb1 0x7f637281fd140a 0x2d8c2fa89f104a5 0xb1c1c04b638456) (w 0x36aa432c865078a 0x50c3f64c1b87ba 0x3cc37f4dab827a 0x7f44bd4dc981d2)) (q (w 0x12ac2d84dcb91de 0x373e3768a7a9b9b 0x37461c88aa304cd 0x10526e9c685106d) (w 0x156469f4447888e 0x375e10083509bab 0x2f042a2834b0d4d 0x376634488d49783)))) (q (q (q (w 0x376e43080ef107d 0x28426eec6890fb1 0x280c187823d1336 0xe641874ddf85c2) (w 0x228a6f0c99b047a 0x2b4c32c4de38be6 0x379e13e876e9bcb 0xf426f4c30f0492)) (q (w 0x37e2d9868301be 0x20ac4a0876f1776 0x377c52f8aeb0452 0xe7c07182e11a7a) (w 0x1bac1a84deb9bb2 0xd745684ded840e 0x11044134ad18302 0x1106425894101de))) (q (q (w 0x11046f7c4eb1441 0xc0c575822915a2 0x376407182e114be 0x11343a044419bd6) (w 0xe444cd8d808e83 0x88c1804397872e 0xb846f08cd095a3 0x36066da814a99a3)) (q (w 0x8f418783970532 0x3fc17f82e11336 0x1a0c11e8a88872f 0xf4c1e8830f1b6b) (w 0x2eea6f0c1430722 0x37840a58deb8ede 0x13941cb8ab50446 0xe5e08680ff05c2)))))) (q (q (q (q (q (w 0x378655a82231281 0x377c1cb829f1336 0x27bc06f439799a2 0x356c1c840df847a) (w 0x1b9c6ba49ef861a 0x33462fe86908dcf 0xb84575876f061d 0xb841818d3d01be)) (q (w 0x2bac6f58a5f0452 0x5846f440df85c2 0x52a0b0c2ff05c2 0x35c0b0811713de) (w 0x2ad4111876e82c3 0x586170830f02c2 0xcdc3448a9d10b1 0x8f417fc3571a5e))) (q (q (w 0xe5c22080df02c2 0x37720b0c4d309ca 0x37c06b816116ca 0x1409b811682c3) (w 0x134c06f816101ae 0xa7c17f40df872e 0x11041cb80df1bc2 0x45e34488ee81bf)) (q (w 0x27020b0c2e11bdd 0x37c6ec42ff8d8e 0xe5e134873281bf 0x1ff2220c22715f9) (w 0x2f924e0c4ad096e 0x2cfa4f7c2671512 0x126c4ef4a9d83da 0x1b8466e49df9522)))) (q (q (q (w 0x188c2f785ca95fb 0x2d963188266967f 0xc1a5f2c2030775 0x277a6adc1071336) (w 0x2164477853b03ca 0x1f726efc95b12ee 0x276c5484de18ed2 0x37ae34489769bd3)) (q (w 0x17342e580331139 0x37be344892a913b 0x23ba6f8c539160d 0x18546d94df38da6) (w 0x184454a84d69b67 0x21a41c78444952b 0x21241b288c49beb 0x37e600b84da9bef))) (q (q (w 0x5726fdc6490d89 0xa9c1ac4c7598ea 0x32066408a7e9bfb 0x1a421a8c20706a1) (w 0x17f428c4dff8be6 0x2d7e0328b5e9c03 0x28941b08647130d 0x15ac2b98df4930f)) (q (w 0xbac2898cc29beb 0x7146af86c49987 0x38163688c589c07 0x24aa703c68912b5) (w 0x15cc59a4e098bfa 0x33d62b98cf4966b 0x350a705c5151255 0x279426b8e0b07b6))))) (q (q (q (q (w 0x14e434486a50fea 0x37c1a184e51c0e 0x346e0f68d1a89af 0x135e62c8e0509ad) (w 0x1b3c3fd8b4512c1 0x20cc18c82f70eb2 0x38141758c9b12b2 0x135c06f834318b2)) (q (w 0x383e34488369c1b 0x37c26b8e0d153e 0x287650e8c1489af 0x381a26bc4d71a5d) (w 0x4cc43d4e059c0a 0xd0c59a8689106e 0x217259aca9f0a72 0x2acc3ec885903de))) (q (q (w 0x24ac4eb849b05d2 0x145467a897710f6 0x89c41b87b5195e 0x1a944fa8d650ff2) (w 0x14e454f8b350d12 0x316426b85f31c0a 0x135e69780df0686 0x2dc259ac61119cd)) (q (w 0xf6c54a4ce78696 0xbc617885be952b 0x16922e0c5c10c39 0x37ca67ac1e90942) (w 0x135e26b8c590d12 0x25d21cac3951545 0x14e459b4aa38dee 0x19415b8110966f)))) (q (q (q (w 0x12c433a411183ce 0x135c6ba8c589c0b 0x74c1328cc09c1b 0x3d41a18319024a) (w 0x38460e981589983 0x2d1260cc3db1831 0x20b430883db168e 0x143c6618513107a)) (q (w 0x2cd25a3c3431bfe 0x36344bb8b3587b6 0x2cd441a4cc39c12 0x2d1c289850b107a) (w 0x37fc2cc80df0d0e 0x383408b84d718b2 0x330c348450b9a5e 0x142c07a8e0d0d12))) (q (q (w 0x34bc26b8c5901be 0x2cd629c8a948a17 0x2d1e344895b12ee 0xe6c0998a2319a5) (w 0x20b459b88711987 0x135c06f8b47124e 0x316426b8cd11c1a 0x135c62c8dff1a82)) (q (w 0x306259bc50b022e 0x37c18c834301ea 0x2d1c6688926968f 0x37c54f8c5909ae) (w 0x37fc06f8a9f12b2 0x2cdc08b84d718b2 0x20da285cd2f0a16 0x1a244ad8b378a26))))))) (q (q (q (q (q (q (w 0x306607b8cea968f 0x3162669c5451039 0x35d44bb4ceb968e 0x384e2fc89769c1b) (w 0x38561008a250789 0x38326c2c60f1b09 0x33ac62c84d7166a 0x382c41b4ceb8d12)) (q (w 0x316467586891c17 0x37b66f6885899d7 0x134c272851919ce 0x142c2068689029a) (w 0x142e06f8ceb18b2 0x31646f7850f1c0d 0x134c28c450b8a16 0x142c2cc814d09ca))) (q (q (w 0x184454d450b99d6 0x135c668850a99d7 0x37fc6a0450b98b2 0x20d428a89289c2f) (w 0x31642858e169c33 0x196226bcd2f09ae 0xadc1d5450b8942 0x1de43294e1783da)) (q (w 0xbe419f82209c37 0xafc1334e1d85ee 0x273470b4e1f8592 0x2bb2710c4a103da) (w 0xc6407a82f7135a 0x388e15983ac935b 0x1a4c26c852d1751 0x1ff2712cbdb0732)))) (q (q (q (w 0x1952713c54b0aaa 0xadc68c4e29855e 0x7e450288649a33 0x28163b78c6490cb) (w 0x6de1a98693036d 0x2c1c3938741144d 0x1b1c62c474182b2 0x14544984c6589ae)) (q (w 0x1a42715caef107a 0x2cf43a04e2d9c12 0x21ec09281d30aee 0x1a74486895b11e6) (w 0x1e6c397831901ea 0x1a4c65584db08ce 0x19346ff896707b6 0x1a242b580f51c1a))) (q (q (w 0x135c62c8c65168e 0x494708457781be 0x256c479887a8e83 0x26b429080d49c1b) (w 0xf741ed83fb0a8e 0x268c60a84db09ce 0x1c9c3928a1513b2 0x74c3a088a1160e)) (q (w 0x35618c80f5024a 0x15dc06a86891c19 0x316434e80df168e 0x10cc50240d589ae) (w 0x14b4523880906da 0x76c66b89df0f5e 0x126c3498cc310f6 0x384c41b885907b6))))) (q (q (q (q (w 0x2bbc6ff869112ce 0x377a273c59909ca 0x37fc27389670302 0x139e2cc839f15de) (w 0x139c2a3c14d0a31 0x166420684e509a6 0x135c62c80d50d12 0x1a2470440d598ca)) (q (w 0x319462c84d78d22 0x2b4c2d140d581aa 0x288c32544e78ca6 0x1a4c35f8165090e) (w 0x23bc1c48b9b12fe 0x146434885f90d12 0x166427284d3081a 0x16822bbcc65168e))) (q (q (w 0x202c2b989d91af2 0x824438853b14e2 0xd4c432884f0392 0x17f428c88e51bae) (w 0x16642bb8d750d22 0x37c27284d3168e 0x3804348457798ca 0x4941ed8b5e8b43)) (q (w 0x229443d8d8d102a 0x38b46e58ded0d22 0x5342d0869d11de 0x15dc34484d309ca) (w 0x221c39f457798ca 0x21961b285108e83 0x3392332c6651651 0x121c5ed45778aee)))) (q (q (q (w 0x215a443c6930d7e 0x30e40988790186 0x31da409c3c91835 0xc5237cc30f0df2) (w 0x1a244b948a58546 0x26b6151864a9347 0x33a44b48dff1175 0x26f434849df925a)) (q (w 0x15de2bb85d50d3a 0x99a2dcc5b909b5 0x17944c440b18162 0x27c41284a0592de) (w 0x2ca614e864a960f 0x15de344857712f1 0x3c004800d0f19 0x15de3438576968f))) (q (q (w 0x2d7e4b685dd12cd 0x2eba5c3cb8704cd 0x306e1ac836d0c8e 0x215232ec65d175d) (w 0x18ac32e4c6583be 0x27ae2ac89ea8cbb 0xb6a661c64b1625 0x335e06780c70536)) (q (w 0x2e1a34bc69716c9 0x2d9635886310722 0x2e1e31785610d55 0x1aca674c4591011) (w 0x1a5e1ac86af0d2e 0xdba661c8871985 0x33a43554327864e 0x99c31a86b299d3)))))) (q (q (q (q (q (w 0xabc63f4d7586b2 0x1a5e2ac86969b1b 0x380a6e3c63f1b8d 0xeb26e5c39b0266) (w 0x5fa4e6c1ed139a 0x162c65b45298a52 0x35ae1708d6a996f 0x1d5262dc6cb18b5)) (q (w 0x164c56d47558dc2 0xf261e4876c95b7 0x373a3b6c99b13dd 0x1b2460d49ef840e) (w 0x1976334865c9837 0x36ca305c3190c15 0x18146e346698c06 0x24be1c7892e9b67))) (q (q (w 0x2dca0dbc6cd036d 0x1b5c4c34b738bca 0x24be36b892e930f 0x2d924c3c365130d) (w 0x1b1c2d04b6586b2 0x3526e3c4e509a6 0x145470585d7125a 0x5342bb8e2b1c32)) (q (w 0x373c2f98a2a9b9f 0x1b7426b4dc79b8e 0x175406a44d79b8e 0x135e26b8ce49b8f) (w 0x174236ec6dd0d21 0x8ac59f4dcf8846 0x377e2ed80d4967f 0x37b60f3806502bd)))) (q (q (q (w 0xf12700c2c10ce9 0xc5a1e2c6ad1ae2 0x176c4bc4d718cf6 0x382e2eb89789c13) (w 0x383649985df12f1 0x2e7e1c88b9f1ba1 0x5625fdcbfb13cd 0x1f443214dd183be)) (q (w 0x1f460bb81c28c87 0x2072708c0ef108d 0x37ea709c1e503d6 0x1b0a1cec595073a) (w 0x19bc2b182990a4a 0x337431185ed1ada 0x2e341ab86471116 0x208a14cc6c90d26))) (q (q (w 0xb9c70f4d6d9c22 0x384618782511bf7 0x1eea70cc5d51455 0x25a424d83f907b6) (w 0x180c4ae897d12e6 0x17542f985f901aa 0x15dc67284d71456 0x20dc077885889af)) (q (w 0x135e36e84d69c57 0x135c2ea89a301a9 0x135e62c8ce50aee 0x15de15982af0e91) (w 0x22da36ece0912dd 0x19b24d1c8af0bce 0x2e3425d83570c8e 0x188c34986c90532))))) (q (q (q (q (w 0x19b64f6895a8533 0x24aa4f6cc3702b1 0x259a61bc5e70bb2 0x382661b89290bc2) (w 0xf4a716c00f10dd 0x38be006800f0012 0x24aa5afc8fd16bd 0x2022718c9310bba)) (q (w 0x37942d14e338d2a 0x38d62968a849bcb 0x56271bc389110d 0x4942d189919322) (w 0x80c52a4e398ae6 0x3106620815e9c77 0x36361d38d8d0755 0x38f6046810f0345))) (q (q (w 0x1e5212cc25906f9 0x156c6ce437d80b6 0x6723cac55f0a9e 0x9ac1d6419d8202) (w 0x2f5a135c33f05fa 0x3c1e642fd840a 0x2f5e1f683e9001a 0x2dac00783d109c5)) (q (w 0x23da5b5c00d0012 0x21fa71fc31d0632 0x17c37e4e4183d6 0xfec3864e4382ba) (w 0x126c68043fb80be 0x49c1fd470d842a 0xfee60d8a18824f 0x340621784330b2d)))) (q (q (q (w 0x391610a8ccb1241 0x391e0178029018d 0xd4a724c01b0441 0x1944994d739ae6) (w 0x1cfc06c4e4b9032 0x18ac64440d986c6 0x229a726c0d90e7e 0x6e44ea4e4f9bfe)) (q (w 0x39461c78c8b1736 0x38c2590cb210835 0x3644044e319aaa 0x682288c6930a22) (w 0x177c45c41a198aa 0x942404c8bf115e 0x78441b4c5585ae 0x14fc2d24e5390b2))) (q (q (w 0xa1c011453f892e 0xaac06640238196 0x20740f187fe9cab 0xd7e1af8df69caf) (w 0x5a26c8cd910a91 0x5c1f2406b80d6 0x1a321f2c41b082a 0x39c37f4ccb9996)) (q (w 0x29b41ab4df781e2 0x2132536c2e106d2 0x2ad40718223155a 0x1cbc1708a6d1422) (w 0x29b618f868d0fd6 0x2ab641b85dd1079 0x396647785d911d9 0x396e42c85dd10bd)))))))))) (q (q (q (q (q (q (w 0x397647785e111c9 0x20b272fc00907a1 0x23ba730c8370bc2 0x2b7a731c8f50bba) (w 0xd0442244c98992 0x1b6c37188f6908b 0x2b7e726865e8db7 0xa8c732c4830c95)) (q (w 0x1b0c33c8d7109e2 0xf6c6524e678d82 0x2a6c29c895c9cd3 0x1b1c4c286030da2) (w 0x8d608982349cd7 0x23c2736c68512e5 0x24fc4c28a9f1952 0x39be2ea84f71456))) (q (q (w 0x3d4735850113bd 0x39bc30184f7127e 0x177c24d89b293bf 0x1b3c4c2897d0a72) (w 0x26ce30286030d8e 0x14b429c82311309 0x27d405989688463 0x2a14575897d01c6)) (q (w 0x15ac4f287b50be2 0x30ac4d587f50ff2 0x8c611882e10c06 0x1714142865d0c6d) (w 0x2a3c55a8c890236 0x8c44c246378d22 0x24b449f89b30c6e 0x21f40ea850109ee)))) (q (q (q (w 0x25744ef88d71962 0x253c736898109fa 0x1a144c0423192e6 0x8c611888388cbb) (w 0x25cc11885050cb9 0x2c744784231929e 0x6bc0ac465d91ae 0x9141de41a7834e)) (q (w 0x25a61ed8c18848b 0x22a4c2c0f502b1 0x1a2449b49b388a6 0x39ae0f685a293bf) (w 0x30c2736c9df1279 0x1a2449e4e6f8a82 0x94434783c29ce3 0x39d63658cac9ce7))) (q (q (w 0x253273bcde10cad 0x328420d4e798d0a 0x1fa4397877d02ba 0x74c4004ca18fd6) (w 0x135c4674e7b83ce 0x171411c4e7d919a 0x248a2e2c2510492 0x316273fc80d00ca)) (q (w 0x2c0c4b54e818a0e 0x3a047384b0385c2 0x3a0627989549ce3 0x39c474084f31cf1) (w 0x2da449b4e818a0e 0x29da738ce711d02 0x16f2740c3b11446 0x120c3384e8387b6))))) (q (q (q (q (w 0x3a1e4ce8e829d0b 0x30d401880d71605 0x6de5b481b68063 0x3602581c31d1435) (w 0x37fc187823905d2 0x4745ad8b0312aa 0xed453b8e81047a 0x6dc19b83630762)) (q (w 0x7240778031119e 0xd440fe835310a6 0x134c3728b691062 0x22ca018ce7109ae) (w 0xc473881b789ae 0x8345cd403196d2 0x6dc45840318062 0x31a426b8d44836f))) (q (q (w 0x57c00b84de83fb 0x27643dc872f01e6 0x154426440178f5e 0xed6277840886a3) (w 0x10260a481410799 0x13264e18c2f0e85 0x2352372c68511dd 0x1a144ad4b038d0a)) (q (w 0x24062c1890096d3 0x128a61ac6930d61 0x42156c2ad055e 0x14e42a087a318ae) (w 0x1f343104d818a5a 0xb9c5c147498e92 0x3a0624e8a509ce3 0x3a2649e86890561)))) (q (q (q (w 0x121c4d64e8b829a 0x8941244e8d9b6e 0x3a466d986529d1f 0x81c749ca25077d) (w 0x3a5e06b814a9d2b 0x172c1f7802914ad 0x110611384410b9a 0x2efa517c5f9145d)) (q (w 0x1e225dfc5910b16 0x1b1c6614e998be6 0x111e22684469d37 0xf96308865107c9) (w 0x2e12328c1db10fd 0xfdc20a4b858b06 0x1a4c3648b8c9d3b 0x1214245889e9d3f))) (q (q (w 0x22f2750c1c5113f 0x126c45648bd81d6 0x3a8e20384f0915b 0x1b0436186790c8a) (w 0x3a9e23d84069d4b 0x3902754c5750b35 0x14b45484e41863e 0x126c29c825e9d57)) (q (w 0x1a8629886a084bf 0xeb24f6c9ed0d19 0x1f62756c2b703ce 0x51c5cf4eaf8d0a) (w 0xf3c0a38d7c9d63 0x1f7c0e9886f07a2 0x164c2784eb389fe 0x21bc09583d1079e)))))) (q (q (q (w 0x366c0f581db1aa6 0x10c421b843d1d66 0x14d4352412b89ca 0x1e2c3088e829d67) (w 0xddc48087ab1a7a 0x267407a87ef01c6 0x27b410a87890fc2 0x17a46be811d063e)) (q (w 0x13f448e84fb0f1a 0x13fc3ef812b07a2 0x34f61e784f30f46 0x1d0c4f5833b0f55) (w 0xe9c15982af066e 0x17c37b8d3d0756 0x36743b4872f02ba 0x3bc07480f30fd6))) (q (w 0x1f7c18f89ed042a 0x24743d184ff0bd2 0x13f4279811d0f1a 0xf1c3c38d7d09f6) (w 0x10c421b83cf087a 0x19dc12b07a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,168797668150216573936684183442075429158916),(1,25994340227052891329839108),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,106691098164737344025075717),(14,1376313),(17,515044718533180521813973803150),(21,1031423832416821381),(24,16980385985),(31,86441664369572614550798343),(33,124824173590529663033212935),(38,307042983687519092713074475045),(40,113263121064079),(53,5903647236803349586055),(76,4462669916623847844076646281920645),(82,53198639737299335484866695),(85,53199193144132843315757192),(88,837764099362381959),(89,12544240884268099248148),(92,29319919527918514206875668),(97,77379665039883584414122000),(106,6235476935654773530689),(108,139104395731133),(111,92914571714612),(112,968373436022988947),(114,8265145769249180598430),(136,279796514173050885457527865361),(139,12885614656),(140,954862087519273109),(141,139104932700348),(144,15089828501747556081668),(147,28412966823206172338888711),(148,500916249433740747871160036878566971506754),(149,7932757550916841250849),(151,77380144857966262831538351),(156,703187724824897537175839735820),(159,9150553421901131186296),(168,139102516682909),(176,106115557138601),(200,62870636581021727692275848),(202,9445872482560639467693),(203,13577600837514064396392),(206,66498779238544706425299091),(208,36558191927280464109599749622318907532),(211,84628312538155611974737940),(216,1248986025796747394734326425294449235749904430),(219,139102583947432),(222,4523492377869821477881241731743884),(223,122607224676495),(224,67101249760377172994998414),(254,9335034403677772824780),(261,72846082459332233862955144),(266,1693419987928686648),(270,11363649243757330726917),(271,1315079681447600132),(272,1315106069726666756),(279,99517413433477),(280,876630),(281,8707908163811694452869),(282,1031441424804364421),(283,10810269458237556883522),(290,77378373754336013704290469),(298,279805884528888644087987830792),(300,3910993502291873857566),(303,37783101282034715055530057),(305,15384967396431199903769),(306,15384967399180247408665),(307,12483674284),(309,792374714829082662683344633876),(310,1711436584655921197),(317,8265136760400524206236),(320,954875284611965093),(329,86441664311034065799340054),(332,76473450466229845164105909),(335,12148138134),(338,136903627440200),(342,17614096561584327188257083269163917359),(344,136894969708568),(349,18610672720312785016853349397329739785),(359,1153043563350843549),(376,107598382910851808221372437),(382,76473450434700800018325649),(383,139104932823228),(403,7084410015749225414812),(404,9298023808193998979227),(407,125732454640981838817402905),(408,124258908332187),(409,1711436585461260333),(413,68010010110873807918866497),(418,20771337592410081520240230993746149422),(424,120410818732189),(425,1153060605781156000),(427,139100905971886),(428,139100905914525),(431,1139514613868953628),(440,34155733455309677896400925),(441,118209446748295),(446,11843426719258955161620),(448,106115691282591),(453,65976335400984),(456,12819202207),(458,8191196629828961018006),(459,428359293447726618612752400430),(462,137452846440607),(466,96718234826099057001693229),(471,99136086640974748669124625),(474,109964518678662),(475,17281931566742120413765248071967703065),(482,5192923331761425220952177470046368),(483,80273342496835),(484,30225949719762040749342724),(485,4464621025926817800248),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(492,13134644787616005333065),(497,10810242428942808555524),(498,446504301669681561009203273682086498189361),(503,954875284611965060),(504,12544240880419003080729),(509,1153060609002676381),(511,12027736550504854511622),(513,8043748802220925706372),(514,8191322758109539254407),(515,113263121064070),(516,118210721669252),(517,117661570228358),(530,8855486617253091852492),(534,15053020595190753755202),(536,112709740839044),(538,1387212592837468180),(539,113809252466820),(541,107605171312670934074556420),(542,120406322233476),(543,17614096554156082120614521895129235460),(544,4868352778273971374329015083311273),(546,1126036810940031166),(547,12101532537847171063878),(551,59152755433118627762520994345885483044),(569,13577312604388730724423),(572,124825649582289029129879566),(574,140751515803838),(593,2271892346101135253292025345753104),(594,2271892347914856037619194541916176),(595,9445818460806728720560),(612,65804493899322131329129993066544218144),(613,117108659953811),(616,12544348975607361216585),(619,16979255381),(622,27808430103906765410574356),(624,139104395731125),(627,279807698323500492044639010848),(628,125359292604597),(629,106114818891945),(645,111225344864159682556985361),(648,9445872501804106350785),(660,1004404982089474194),(671,12986944719391476154397),(675,1008923978503880729),(690,1135030266232471708),(692,97318054715526),(699,15089945617330784911409),(700,12913148744694349021214),(710,1139531116677685405),(720,77380439942808953041526936),(729,1868003),(731,15385147565158326566997),(732,12544258903614410760212),(736,277331515939669825596911108140),(737,107599010140684363212816420),(738,586837986777181534616590286980),(739,309519165960709828213360525348),(760,140752387981484),(771,56494056015493839417948360825565659140),(772,1711436585125765173),(773,96718677692073663508422681),(774,111225344864159682288812109),(782,13429734148748914294828),(783,13429788193594314162220),(784,13429788191944442740780),(795,140754468937909),(796,1135039063399170220),(797,1135037413527748780),(801,33551602663459632861003820),(805,131957436039342),(808,299612925157333125248449970207),(814,14020390286112150356075),(815,139104395731134),(818,132506789093553),(820,309519165997544756919495245870),(821,13134550210373489336356),(822,1026943868463816800),(843,9445872502354197463197),(848,1711436585126076507),(851,1535796199658586172),(877,1157564208629350464),(878,1117018059967373385),(882,12885893184),(883,136905372737705),(888,1751936540138848260),(889,9445872508950931800237),(890,1769950938648330244),(891,1787965337157812228),(892,9445602264933595496616),(893,1751958533056086060),(894,1823994134176776196),(895,1842008532686258180),(896,9924825742699498405954),(897,1878034033720860692),(898,187475121897532),(899,3514653),(900,11843318661460032880688),(901,14352044320389790793794),(902,36574175444404036694376480),(903,21763099804354644795244548),(905,3318025),(908,15089778950056423038980),(909,3318031),(910,3481873),(911,104465752768680),(912,14499618272979467206722),(913,118210453455007),(916,3449113),(918,3514649),(919,3547417),(920,227799103182078234648912281620),(921,262470492037476332793191841836),(922,3547421),(923,3383583),(924,3547423),(926,3252517),(927,12953575596),(928,139103590424767),(929,1783483730447679532),(930,14942340130748496445506),(931,1819512527466643500),(932,307042076882518952194490089516),(934,12986944723789992796192),(935,18611342099259593226771535723690819600),(936,8560320698775009263749),(937,4612100382582011887636),(938,9335137996365679403184),(940,3547445),(942,130857119236286),(943,18777495598732707710884520403124232236),(948,3547457),(949,3252549),(950,815247201609703581),(951,1564844),(952,1153027619291390109),(953,3318109),(956,3023177),(957,3481929),(958,3514697),(960,3318111),(961,59243416400319521383055493),(962,14610298737421724516418),(963,80273342496875),(964,92368775725188),(965,1026900988382969956),(966,900800198816596040),(967,11806776430441095692320),(969,229254349103124),(970,1139532216055480348),(972,3514709),(974,29319919505397767626555414),(976,11363757331797856657444),(977,954843394345042004),(979,262472003637517751443241058334),(980,864771401797632064),(981,1134987379439861884),(986,3514721),(987,1080944183911415920),(989,32644834507269867032854596),(990,3449189),(991,3481957),(993,3383655),(997,2271899778577775274351287710793772),(999,963850593599782998),(1000,67103463518288104782012566),(1002,1153027619425738912),(1003,3481969),(1004,80273342496870),(1007,684627416702812184),(1009,3449209),(1010,869292596295696518),(1014,1008886589873487968),(1015,810728206269186100),(1016,229256563753020),(1017,657604719426961424),(1022,1117012568181407864),(1028,131954818482281),(1033,262470492295739760873408970758),(1040,548888),(1044,186922681524277),(1045,1130509071734243476),(1053,12101532538946816909380),(1058,96716463925153882997776413),(1062,11946786966),(1070,6235720159176139391109),(1074,139102986444957),(1078,122609975451678),(1079,711649014467035166),(1087,36573843258877928788131872),(1091,140754468593854),(1092,815235655193903188),(1093,1139543212245295261),(1094,500954135271504590834185972977202096439313),(1095,15975263209538684624925),(1096,1878069770868924493),(1097,1117003217701371920),(1098,11806208971939372064785),(1099,1932099771183996948),(1100,4612122903329531953181),(1101,132504104640672),(1102,70126147164364328548991125),(1103,8191322756459130962063),(1104,3136248264494130839572),(1105,16712007905),(1106,131404391637142),(1110,106390084321065883868069917),(1118,14647097636781151133702),(1124,99517144924293),(1132,13577312602189103489072),(1137,1080989268317249641),(1145,16980385951),(1150,131949516365925),(1152,139103322169534),(1154,1878069771674361916),(1156,140754200436965),(1157,138004749852849),(1159,1153039715060154527),(1160,33852395074151213481426960),(1161,1153027619291521184),(1162,16711950504),(1164,3579051200253008257049),(1166,1116972980930379896),(1168,106389641527147772022104089),(1175,1085489568940286109),(1184,12148113558),(1192,139100368904345),(1199,1139548706582134934),(1204,309519165813126859627061223453),(1205,106114818867350),(1210,14610298723676822274079),(1215,16980361409),(1217,140754267390145),(1218,84627943571747291191779350),(1219,72846340947958439605567645),(1223,5132068674705623946038599567777845),(1224,13023653535211940134932),(1225,12752167062),(1226,846776247090651269),(1227,4612140932572992086084),(1228,1531292599292960788),(1229,103915996954781),(1230,3416421),(1231,34156213174255431426113604),(1232,11363577188362517651481),(1233,1026930677478531177),(1234,3416445),(1235,37783101264009320020279328),(1236,13134590746619634556964),(1237,4612172460519766851616),(1238,131957436039335),(1239,544759509646406076895413289100),(1240,139104395952301),(1241,9887945740058032709636),(1242,11363464596172608610329),(1243,11363487114170745462809),(1244,139104932954332),(1245,37783101241484723672686624),(1246,141303955292224),(1247,96718234826099057001496593),(1248,9150598490336890331256),(1249,940931148534558564588303261728),(1250,1873550777474744352),(1251,12581116359116990316576),(1252,111225640025578959729721392),(1253,1932097572764778528),(1254,240188780329896535874450358289),(1255,64987179143083960426365063),(1256,1153058957990305951),(1257,141295566651456),(1258,11141374102),(1259,11946680470),(1260,3416405),(1261,2892117),(1262,9335137996365948010692),(1263,117661972095060),(1264,2892097),(1265,19647332235249631598247968),(1266,3449173),(1267,140754468831420),(1268,76171182117838041390874820),(1270,36573843218329037118291988),(1271,132506252222621),(1272,106115355779241),(1273,500954135271504611083693451522241779335200),(1274,16712081637),(1275,9445872508951536042172),(1276,132507191689388),(1277,97867877499015),(1278,103366241001619),(1279,117110606307475),(1280,9445818439365111021737),(1281,860287045972762772),(1282,9150666049822886010953),(1283,1153027619291390105),(1284,12953469078),(1285,104464947290247),(1286,12751913107),(1287,1153060607526084765),(1288,12617949332),(1289,105015844151461),(1290,3416373),(1291,9445872508950931939516),(1292,9445872508949925167261),(1293,18135953568264067204956180),(1294,12581062299976127127581),(1295,2924885),(1296,106115557138606),(1297,104465350074518),(1298,106115557081245),(1299,229253879201812),(1300,29319845709414273399390228),(1301,16980582632),(1302,9297843613625530097688),(1303,9187564022331767816328),(1304,36573843258876829008003104),(1305,1531276106215890964),(1306,1139534415481462938),(1307,9445872513899069612189),(1308,309519165702374326594508857369),(1309,37782510914146418796437524),(1310,4612122898381125427225),(1311,5903665252851260727429),(1312,37782326334113491791937556),(1313,53198639728292136364343429),(1314,1157562007659642944),(1315,15385724105081305604164),(1316,711652310518341665),(1317,3449161),(1318,257520848090832965900827885576),(1319,257520848017045989606123896840),(1320,257520848090832965900962103304),(1321,140754468847838),(1322,1153027619291398301),(1323,76171182140357687318487176),(1324,194072191664188),(1325,15089914069593136472110),(1326,4612122918174146920480),(1327,12148048020),(1328,1153027620096696465),(1329,194069977014340),(1330,3023129),(1331,229254349103172),(1332,1139531664151879837),(1333,104465148747926),(1334,626452370007284470716819570713),(1335,1139534965237235890),(1336,1531277205324603421),(1337,37782916796576829731733536),(1338,231453372358724),(1339,139101174472878),(1340,4612140932572992053308),(1341,1153054008711315613),(1342,13023694084103609974816),(1343,1153043562075881631),(1344,19647332235249631598215188),(1345,1531274456545533977),(1346,12987016787981905764384),(1347,4612122919274463854624),(1348,16845750444),(1349,102762421323924269040902169),(1350,1711436585461358637),(1351,140754468446389),(1352,1531279404817883209),(1353,810733705034899477),(1354,37783101295547712826679369),(1355,37783101282028116576018457),(1356,37782326446708430479990809),(1357,563009333223923732),(1358,12986944727637813633041),(1359,4612122914324849532953),(1360,1153027620096704657),(1361,2150098845719631791801134055735300),(1362,29319587378422851043532808),(1363,8855464086055177527368),(1364,8412616116498780954676),(1365,4612100385330992422932),(1366,1080947481573662744),(1367,229256563695693),(1368,11806713380046446723104),(1369,3579051200252807127069),(1370,12617949348),(1371,4612100396326712680473),(1372,58035080926042198874169369),(1373,66497856896837421320347788),(1374,125906699329709),(1375,227806659411186194648897077268),(1376,194069977014292),(1377,34155733486841473699938324),(1378,99136086640987943144570948),(1379,12986944727638283100185),(1380,137454927200319),(1381,4612194980717128228884),(1382,106115355779217),(1383,139104395968693),(1384,846776247694762153),(1385,3023201),(1386,279807093712985204193264795680),(1387,12147916837),(1388,257520848017045989606124191776),(1389,1139543211305771167),(1390,141303955292272),(1391,139104932995265),(1392,10330793705214771929108),(1393,1531279404348022804),(1394,279803768724205352552310767636),(1395,2531609),(1396,103366241173637),(1397,99517749108884),(1398,11363577186163292930073),(1399,139104932995241),(1400,2695449),(1401,71333560125763489279221905),(1402,900799097895395409),(1403,756683907134595081),(1404,1265564827779727392),(1405,240188175866946180767973277704),(1406,9335178533710396661980),(1407,864776896871931929),(1408,2793753),(1409,12080586804),(1410,12986944728738130296861),(1411,8560158547195238596744),(1412,154487558414356),(1413,1531292599292960835),(1414,123314344747336099095494722),(1415,11843061914494528831508),(1416,160950945523554989120541605908),(1417,140754468847806),(1418,472918787079029052231194509337),(1419,37783101264017566357487648),(1420,137454927200415),(1421,84626873647068671813681157),(1422,1711436585125814325),(1423,62870636653085369849487502),(1424,2109568691251538389290972765929480),(1425,84626873647068671813795859),(1426,1387199398966394933),(1427,137454121820307),(1428,131957436039345),(1429,1927573629621936148),(1430,4868332964281059952614886513688712),(1431,29319845709414272392757277),(1432,3579051200252001648669),(1433,562996686424023069),(1434,37783101295547713162223689),(1435,136904297988120),(1436,186926976696405),(1437,4612122919271846371357),(1438,84626873647068122326442006),(1439,9335137994716478873769),(1440,160950341060645181805954252820),(1441,96718677547953526690521113),(1442,1711436585461653564),(1443,981897982156275784),(1444,16711483545),(1445,68725181423645),(1446,113260906135695),(1447,1531292598487195668),(1448,1531292598487195673),(1449,132506050896044),(1450,99136086640974748803276808),(1451,227806659411078104409348145160),(1452,136905372795105),(1453,963857191877664901),(1454,633897844481704544924962390160),(1455,131956697145449),(1456,196271215050812),(1457,8449514115399096279176),(1458,76473782494107422701117597),(1459,1117010915222388856),(1460,15033376864),(1461,564567156877952006079993413780),(1462,1153058958661370015),(1463,15975024496765919461384),(1464,562996686692261913),(1465,309519165702428384634584989728),(1466,2109568691251538281200733216997384),(1467,13356122247),(1468,9150431836805820104824),(1469,959366238379032733),(1470,703177750965524787600768081940),(1471,12544222866020157857817),(1472,855781797614911641),(1473,132504104681649),(1474,139104194666711),(1475,9445872513899338244253),(1476,12953469094),(1477,103366240837765),(1478,9445872513900143747260),(1479,8855401035659521876039),(1480,124807187701924),(1481,1535760462040702996),(1482,124806717800596),(1483,77380144817427818401366191),(1484,1067447680156934276),(1485,16980123808),(1486,9298185943824139460677),(1487,67101729389236637372956817),(1488,1153054010657595551),(1489,9298023808193663434908),(1490,16040476847),(1491,8892344075504718184593),(1492,9445872513898734149806),(1493,137453853196399),(1494,1153027619224289430),(1495,140754468847788),(1496,12953493654),(1497,1013429776952729733),(1498,137454927200428),(1499,84626873538978432130621448),(1500,954848893111279751),(1501,12752167047),(1502,99136086640987943144554504),(1503,1004420928095289396),(1504,563009332753899549),(1505,1135011022027219100),(1506,137454256013490),(1507,140753461821619),(1508,5760432127447098322723087904333844),(1509,1153054010657718444),(1510,1134992874849968189),(1511,9298059818841827450941),(1512,12148007065),(1513,1265562078530797588),(1514,227806659411186194648897060872),(1515,1031444175731146949),(1516,968389381894357087),(1517,140754468716734),(1518,815237304728928284),(1519,123314603042287727034376258),(1520,64079746868077093224218708),(1521,12986944727639021322271),(1522,7121298999746992775313),(1523,107598235323370277720989717),(1524,9150454357554480742416),(1525,1531277205727518788),(1526,1153060607257723039),(1527,12986944727088862855199),(1528,84627943571735746252578835),(1529,3579091739247865233428),(1530,9150589481488167305336),(1531,77380587624848482993946744),(1532,139102650900639),(1533,1153060609606656188),(1534,981897982156210240),(1535,62870636594536924620849285),(1536,62871559003799854209179781),(1537,119860593524838),(1538,911201249501394458749705191504),(1539,12987016787981905797152),(1540,869283249304879120),(1541,12987070831176964505632),(1542,106115489988768),(1543,15385147569556574478372),(1544,15680808885093716000848),(1545,1153054010859184318),(1546,11363577191111296720925),(1547,2453374650066725551208452731874227051252883464),(1548,309519165813126859626725679133),(1549,139104395698333),(1550,139104395968671),(1551,307042983687519092713074475052),(1552,1085493417432424617),(1553,139104396099806),(1554,139104395968702),(1555,132506050896053),(1556,1135025313731870844),(1557,208915598762076),(1558,991299),(1559,1711436584052072507),(1560,309519165702428384634585186336),(1561,1004420927289032734),(1562,139104060407996),(1563,109959283810405),(1564,140754468659359),(1565,1135029716073283614),(1566,140752387825817),(1567,140750441906352),(1568,36573843218329037118275592),(1569,138551283908638),(1570,990910129817288852),(1571,11806767423241975169056),(1572,96718677547955176494858271),(1573,99135754568056224505602065),(1574,140753663410348),(1575,1026940575633997924),(1576,76170185763930494244798588),(1577,3088713),(1578,8892375571561427640456),(1579,8117535783463230546077),(1580,2031703),(1581,139104395993295),(1582,1153054009651085471),(1583,72845418376549429549342860),(1584,139104395952316),(1585,959376134184804486),(1586,8264843959344669401113),(1587,139104395632813),(1588,981902380337037398),(1589,119860593524904),(1590,999917329072046230),(1591,160950945671164970507236982804),(1592,9335169515514481582200),(1593,123708011520157),(1594,2109568691251464602314677927723016),(1595,104465551442088),(1596,96717644530288698296041501),(1597,9335178530960543547549),(1598,139101174309024),(1599,14905446628856040955950),(1600,1153054010657570975),(1601,9445872513899807908013),(1602,1004420928631373854),(1603,14429864095),(1604,139104932954300),(1605,139104932839614),(1606,139103389237426),(1607,111225787599528250737033264),(1608,1585388571379613728),(1609,8855446076609772716231),(1610,12987070831177568526368),(1611,4612122919273993863188),(1612,12987070831177568362525),(1613,8264952076524132671509),(1614,7674638256168252850309),(1615,999917328870326343),(1616,513182699754896265354874107342859243036680),(1617,240188780329855988082560630792),(1618,1878069770600489028),(1619,959366236432547868),(1620,16712007873),(1621,1153058959668265166),(1622,1153060608935706830),(1623,1044928033289609351),(1624,14429888671),(1625,1153060609002741965),(1626,139104395583647),(1627,120410953269398),(1628,8855247886883912065045),(1629,52896666541324006669254792),(1630,12986944721041146249247),(1631,84626873552489231146950663),(1632,37782141979267693182967833),(1633,1153060608935444654),(1634,106692315812000538479468600),(1635,12544240884268098854917),(1636,981886983952621719),(1637,194071923327032),(1638,12986944728737324933137),(1639,12986944728738130567197),(1640,140754200109225),(1641,5756068766866458976280),(1642,140752388079727),(1643,4868293345967529398097962876371080),(1644,1535784654316535844),(1645,16644374615),(1646,9445872513900143747292),(1647,117110136447109),(1648,16712081577),(1649,562996687027806228),(1650,1376343),(1651,562996686222499865),(1652,77380587633869427754893521),(1653,4612194980716792684564),(1654,14362673255),(1655,237502900961340),(1656,77380144830940816776732848),(1657,140750441808032),(1658,12987016787981905371153),(1659,1139547610224697512),(1660,37782916828106975731023932),(1661,1753256),(1662,9335137996365948010660),(1663,4612122919271846379549),(1664,1008928926440464542),(1665,1376377),(1666,2031784),(1667,37782510954692559136620573),(1668,1153060609606779071),(1669,10469695516),(1670,139104194404542),(1671,1589824000480419869),(1672,84627500849877976820662289),(1673,111225344864159680946511889),(1674,81304430810679363213336642),(1675,2695489),(1676,111225344855152483302383633),(1677,34156139369260889183625233),(1678,131957302001805),(1679,279805582297411222430007156758),(1680,2400525),(1681,279807698175895011507852148768),(1682,309514329667054482995764502548),(1683,14362574876),(1684,109962438058089),(1685,72845344589573134576918664),(1686,9335178527112722612397),(1687,16912449623),(1688,2031683),(1689,12148064406),(1690,139104396026076),(1691,12953370774),(1692,959366238378950809),(1693,140754468716764),(1695,139103322226908),(1696,15301640279),(1697,15302574180),(1698,981901280825409620),(1699,16913186940),(1700,12987016787981436035104),(1701,84628017358723585962909721),(1702,711647912471830561),(1703,123709488111775),(1704,1693419987324641333),(1705,981897982155882520),(1706,131949516365897),(1707,17614096554156082120668585983861948447),(1708,125906699329705),(1709,815247201072816281),(1710,12986944728737324982289),(1711,16108085391),(1712,1153059506269577376),(1713,1153027620230111281),(1714,11544109206),(1715,1607840598483181641),(1716,1130524467044843668),(1717,125906229338245),(1718,756690509506453525),(1719,16980492481),(1720,138001461330070),(1721,9445872482559632679065),(1722,77380587498742194661343389),(1723,136905372475561),(1724,1080973868241920017),(1725,139104932970718),(1726,1013428127752831126),(1727,77380144799411770892746909),(1728,4361203391989789400602839052197981),(1729,1585320401457225760),(1730,9445818460804647592017),(1731,17614238560735380151456110419145769004),(1732,117106042126360),(1733,1044931881915850887),(1734,8194885795656482901275589967519776),(1735,25692072022796618007052313),(1736,2515281262251981731506388558430236),(1737,117657945563160),(1738,9150665990447714410569),(1739,111225344864159682557190192),(1740,3579078225700204052500),(1741,1008926177124515936),(1742,981897982155915292),(1743,6678405983748827086872),(1744,9335047910074916995096),(1745,1153060608667254963),(1746,954848886466486293),(1747,864795044384989340),(1748,12102005421855090442248),(1749,1008893737839919200),(1750,106390084249006641368277023),(1751,99517144940679),(1752,111229993457177054635630609),(1753,279808000370424893023302664236),(1754,8338874175106544115879),(1755,1126036812013772990),(1756,111225344837137533896097839),(1757,96717644530288698027540505),(1758,5903665252851260653701),(1759,117110136406169),(1760,140754267414687),(1761,118210252030105),(1762,113263121064103),(1763,8596943904965632106561),(1764,15089819494548301324294),(1765,9224453022821874131097),(1766,77380144799411771899764896),(1767,8707908163812029923465),(1768,84627205701971148200394772),(1769,10201538584),(1770,139103322226845),(1771,1153027618821611673),(1772,12080308276),(1773,9150287705672744869909),(1774,80273342496855),(1775,418455773613162511170026414145),(1776,3023169),(1777,136904567431337),(1778,279807698175895012607363776544),(1779,12819341489),(1780,1589826199973699657),(1781,16107044951),(1782,84627500890423567606513681),(1783,13422485576),(1784,309514329408669435185888149524),(1785,141303955112000),(1786,619045282396215061833191186484),(1787,15089733919008555704326),(1788,1531270603892400133),(1789,98418170339473),(1790,1139542110183596189),(1791,140754200338601),(1792,77380144848956864553410729),(1793,75566719162973285623521430),(1794,77380144848956864352297136),(1795,15033172055),(1796,125357748330601),(1797,1116958685869711461),(1798,1117002666804650089),(1799,10201260056),(1800,8560145027050306150536),(1801,702645111263600673),(1802,9445602257236074406041),(1803,96718234970215894479208465),(1804,16980582505),(1805,12138466567739165966416),(1806,762659319474267696775185989636),(1807,102266461036689),(1808,34155733495837677100400657),(1809,96718234826097957221539872),(1810,12544939030730221723668),(1811,9335169517714511872120),(1812,111225344864161882050142255),(1813,702645111599308821),(1814,65894058146376852752597022),(1815,124809201172684),(1816,131954818097257),(1817,77380587588826833874542796),(1818,12987503185538090344480),(1819,140754468593857),(1820,240186664709671662481907589140),(1821,1153027619291373713),(1822,66498779238544706290983045),(1823,1116998264529788953),(1824,36573843402994766265679897),(1825,67297846542059583611342564362624843780),(1826,299615645240548861401681559577),(1827,7674732831760427630725),(1828,1315106069726666765),(1829,9150485859658302169097),(1830,1139547611097211071),(1831,1153058409173909556),(1832,1139547607875764383),(1833,702645111599407137),(1834,7674566190327676338225),(1835,5756068777312087449624),(1836,1026926276277772352),(1837,1080949680596918300),(1838,900825486711398464),(1839,8043730788922128744582),(1840,900803496478842904),(1841,1080969471806218304),(1842,131957435981998),(1843,9445813951710079991958),(1844,15385147562959034818633),(1845,12986944728737795022865),(1846,14363033684),(1847,309519165702428374188352077853),(1848,132504104624305),(1849,616552477245471257221364187272),(1850,1139542662221381838),(1851,11843318662559812943920),(1852,14362288214),(1853,711647910324084761),(1854,1139528367697461300),(1855,7822320286348798533641),(1856,257520848090801439051752808456),(1857,13134568226422340100169),(1858,77380144848943670346965168),(1859,15385071003414905397321),(1860,136903425425432),(1861,136903425990740),(1862,75567051285449549844824231),(1863,6494033129601170997381),(1864,500914421643819640010504582637496452988972),(1865,9445602264932655825053),(1866,9445746381771072979101),(1867,7895918115861831000198),(1868,9187528013324414402692),(1869,1139547611030077614),(1870,99135754595081671299113028),(1871,139104396026044),(1872,67103316020913201512439958),(1873,67103316034432799171854470),(1874,633898146086069234766967914630),(1875,114912388505734),(1876,12986944727638283509791),(1877,1531345376119529545),(1878,96718234826097957221376017),(1879,80273342496889),(1880,67103315863270721812930705),(1881,1711436583985127484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722122,get4 s2722122 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722122 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10344f5c68b0a35 0x37fc741878a9a7b 0x14b449087af133a 0x3224363860f0d5e) (w 0x1a4c0a68d3d0ffa 0x10dc19d8d9b09a6 0x13c269ec43d0862 0x2474386856b0276)) (q (w 0x3ad61e883cf0a0a 0xcdc75a8d3d0fbd 0x366c0958789074e 0x10f421884370676) (w 0x261453687ee9a7b 0x29b634687eb0e5e 0x1ccc19c8a690fdd 0x1254296852f1b3a))) (q (q (w 0x15ac2d1859f160a 0x1f7c536811d09e2 0x1fa43da8d490a06 0x2d1c280891d0d1a) (w 0xf3c1e387871a7a 0xabc15983a707a2 0x366c09583ab0f12 0x10f421884370676)) (q (w 0x1c3408e8bd894d3 0x13d4071878d13da 0xf441e783cd188a 0x2f6627a8b4694db) (w 0x4ac536852d1242 0x366c34687e90f6a 0x10f421884370676 0x34f427b87fc9a7b)))) (q (q (q (w 0x29a43d184f90fbe 0x29a621e8431086e 0x1ff269ec5dd0fb1 0x29a42ea8d3d1456) (w 0x29a621e8431086e 0x126c2d1856b1955 0x366c09585010f1a 0x10f421884370676)) (q (w 0x1ed434986c70c9a 0x1a3275aca690ece 0x3ad448e8eb79a7a 0x29a653487630fc6) (w 0x1fba75ac70d0f19 0x14143ef83190c6e 0x1adc5d44eb98d8e 0x264c27c84f10ac6))) (q (q (w 0x1fbc09d829f12a2 0x247418f831b1aa6 0x10f43498a691d72 0xf442188437079e) (w 0x140c75a49518676 0xf3c09d84f10ad6 0x3a644f44a6987a2 0x2a143d78e69189e)) (q (w 0x140427b878d0f46 0x10c421b812b07a6 0xf346c0864d087a 0x254419d8d9b0f56) (w 0x10f421b8eaf0ffa 0x2a7c3d14e998862 0x3ad628284f70fbe 0xcec6cd8e990fde))))) (q (q (q (q (w 0x3abc3fe89510f56 0x2546218843d086e 0x39142f4852d14d9 0x2472536c4f50f1a) (w 0xb846464e459d5e 0x1d1c5f88e429d33 0x26ec1bc837b0e5e 0x2a1443787b9002e)) (q (w 0x1e8c643811d0fbe 0x13dc4c985050f1a 0xf1c3c38e450a02 0xb844a883770256) (w 0xf4474c87ab1b02 0xcec6cd83cd07a6 0x390e21e8431086e 0x30c43478441189d))) (q (q (w 0x1a0c3c686c31512 0x8f428084f70c96 0x1f7c18f87890ffa 0x264c18784ed0276) (w 0x4ac3268e430742 0x3604170895106ee 0xf4c1e88e990f56 0x10dc19d8d9b079a)) (q (w 0x1e8a1d0c43d0862 0x29a43ef8a9f14da 0x4ac75a891d0636 0x10c421b833b1b36) (w 0x11061d087ef087a 0xcec6cd812b14d9 0xc6421e8431086e 0x322c48e83a10fde)))) (q (q (q (w 0x25441bb84410f56 0x3d469e89ec94db 0xc640958a6d0f46 0x322c48e83a10fde) (w 0x25441bb84410f56 0x34f607a89ec94db 0x29b608e84ed14d9 0x1ff43c48a231d35)) (q (w 0x10c421b8a6d1d5e 0x25441bb864d087a 0x29a2220c4410f56 0x4ac282891d0636) (w 0x10c421b833b1b36 0x4ae1d087ef087a 0x4ae09584410fbd 0xcee07480f30df9))) (q (q (w 0x1fbc6ce835d1421 0x13cc3d180f501de 0x288418143a181c6 0x91455a444185c2) (w 0x9161708161061e 0x37fc2f986df13d1 0x3abc28287fc92a3 0x29a6218843d086e)) (q (w 0x1e243f781611ab1 0x25443c44a6d863a 0x193453687fd12a3 0x4ac5fe83cd07a6) (w 0x1f7c218843d086e 0x5542d24a6d94d2 0x39a43bb87af177a 0xf6c2f2849b0a72)))))) (q (q (q (q (q (w 0xedc29686ae9b03 0x2fe41b2886f03aa 0x1eac6ce86930d9a 0x2ff41ed8d811232) (w 0x10c421e84370256 0x179424d8a690fbe 0x36d21dbca6d0f16 0xb840b08b8915a2)) (q (w 0x247418e87890fde 0x29b61e883d309ee 0x2d1c75785010ff9 0x1f7c53687a3076e) (w 0x10dc0958bfd14d2 0x9121dbc431087a 0x247418e87ef0712 0x91627e801d0db2))) (q (q (w 0x1ddc10183af0fe5 0xf161b28a47078a 0x1f7c12283b71b35 0x10dc0958bfd14d2) (w 0x158a122c431087a 0x134c3268511078a 0xf6c2da86910baa 0x2ff436985010f1a)) (q (w 0x10c421e84370256 0x97c2b58982876f 0x1e342cc83b70f56 0x4ac5fe86d30a02) (w 0xede218843d086e 0x19341db8951189d 0x10dc0958bfd079a 0x1e8c1e98431087a)))) (q (q (q (w 0x96c32543b789ee 0xc4427685f10d86 0x19341db867b0712 0x10dc0958bfd0da6) (w 0x354a1dbc431087a 0x13f46cd83b70a0a 0xede218843d086e 0x10f424d8503168d)) (q (w 0x1e221e2c431086e 0x1eac6ce86cd1bae 0x1ed42cd85390a76 0x15ac0958bfd0fd2) (w 0x10dc2c18d9b078a 0x91475b843d0862 0x1e8a1e2c3b7123a 0x2f621e2c3c509f2))) (q (q (w 0x164c43781d50e1a 0xf143ef856b048a 0x160c6cd83b7123a 0x14462188437087a) (w 0xedc48e82451d6d 0x14b44328d9c92a3 0x32542cf8b050f56 0x1e8c4a887e90f6a)) (q (w 0xf143ef81d50a22 0x160c2c98d9b10de 0x10dc0958bfd0ad6 0x138a1e2c431087a) (w 0xf3427a878d1c6a 0x2d8c3c4451187a2 0x1e8c28d89850fde 0x56402d80e30a22))))) (q (q (q (q (w 0x10dc0958bfd02ba 0xedc1228431087a 0xf3c1e284f1023a 0x1ed43f5872f07a2) (w 0x14460a685990fd2 0x14440ea814710dd 0xf441e783c509e2 0x144409d8d528a23)) (q (w 0x13c4218843d086e 0x14461e883cf078a 0x72c6ce8c730f11 0x1f7c08e83a113da) (w 0xe846a7886e8743 0x13fc27d878d0bd2 0xedc48e85111b36 0x10c40958bfd048a))) (q (q (w 0xf14278843d086e 0x1eaa1d0c3d1079e 0x1e8c74386110062 0x2ff427d84f30f1a) (w 0x10c421e84370256 0x14461db891d0bc6 0x1694071852d16d5 0x47443781d502b2)) (q (w 0x126c28d81470fbe 0x1fac3978245081a 0x14446cd83b70f6a 0xf3c27887e10fd2) (w 0x10f421b83c507a2 0x25461d0878b0862 0x38c19b83070fdd 0x2a6c354821705e6)))) (q (q (q (w 0x13d43d18539181e 0x1eac3088951168e 0x2ff42888d9b12fe 0x10c421e84370256) (w 0x178c3f089a5078a 0xedc48e83a10f16 0xf3c1e284f10276 0x24741228eb707a2)) (q (w 0x19ec1884245876e 0xefa1d0c3891306 0xede36183c31216 0x1a0a1e2c5d701a9) (w 0x3774634451185c2 0x10f42188437048a 0x178e2f989e8848b 0x109a3f7c23f0491))) (q (q (w 0x175469144278966 0x14c5c4490b8d22 0x1f3a4a8c2e11762 0x36ba4f4c0fd0212) (w 0x4dc3e74a69826e 0x1ec3e74a6d825a 0x14f42d24ad180e2 0x12040624b05892e)) (q (w 0x2d8e1018481819e 0x28925b5c6e91211 0x12443ce4bfd8586 0x272c3e0479d8ae2) (w 0x25ac1738266981f 0x15742a88008989f 0x35c06d81989a9f 0x149e293817e9aa7))))))) (q (q (q (q (q (q (w 0xd361a686170d51 0xca60cd83290345 0x1e0a30bc0e70df9 0x223c3dc4d8187da) (w 0x366e3168e04911f 0x100e20184010011 0x26621985570131 0x229a154c2a90169)) (q (w 0x37c4664d9d8bfa 0x2d765ae86be9b5f 0x13dc6dacdd9119d 0x237c3638e4e9c0b) (w 0x390e27e88d09c6b 0x237c70284fd1cf9 0x14b4523832e9c9f 0x1b1c3498ba906b2))) (q (q (w 0xcbc48c8848865f 0x209446288db0936 0x233455488cb0a0a 0x237c73e85011c6a) (w 0xe6472788d11c0a 0xcbe45388df15de 0x158c1d782031009 0x179453384390eee)) (q (w 0x31f44658aa91956 0x23342cc88a70a02 0x14144128e3511a6 0x2ea42968e4d11b6) (w 0x46c5df8693071a 0x1cfc1b18e051cfa 0x390c46f86c7065e 0xcbe46f8e051cfa)))) (q (q (q (w 0x232c24d89c71515 0x236c29d81cb0a02 0x141406c835f104a 0x38d446988cd073e) (w 0x1b1c5f688690ad6 0x2efc08d890111a2 0x381473e832f1916 0x13433541cb91be)) (q (w 0x16740b884911d06 0x1efc3d781831242 0x1e6c3cb89d90e6a 0x2124549853b1516) (w 0x13b42ea88a506b2 0x141451588cb104a 0x38d446988c70a02 0x110c2b58b13119a))) (q (q (w 0x322c5df811b066e 0x21a40e588c503b6 0x240446886c717da 0x237c7028e7d065e) (w 0x126c6078e82809b 0x2be46f641cb8bae 0x1408a432f893a 0xd7e62386ac822b)) (q (w 0x74624f81d118e9 0x13f42838daf119d 0x3814466449f803a 0x234c24f88d104be) (w 0x97e02686d31bfe 0x19d43078d671d05 0x338446d459d8bb6 0x13212fc25f11bf))))) (q (q (q (q (w 0x1b4c6ff8aa9194a 0x85c33549c7881a 0x28be51787bf148f 0x2a1405988db0f2e) (w 0x107402d815502a6 0x176c4e387770f5e 0x2344026853911a6 0x1b4c6ff8aa9093e)) (q (w 0x14144124153881a 0x37c467815302ab 0x72419b8e6e82a7 0xb3c1e183bd1092) (w 0x1a6c43489f1071e 0x33846fa857311b6 0x234c02684f7119e 0x271e2b586d31bfe))) (q (q (w 0x271c466815311a9 0x54e24f88d104be 0x23440a9849b11bd 0x3220a9c8dd093e) (w 0xc541218b4d0092 0x121c3318287037a 0x1b0435f869104ce 0x31dc33d82e705d2)) (q (w 0xf0c1de8bc303f6 0xe2436982d91c76 0x54e0a988a6837b 0x97e30885d70b79) (w 0xb6635f8b290779 0x232c3698d9d0d21 0x233a0a9c8dd02a6 0x166a24fc5010d12)))) (q (q (q (w 0x229a2cdc53914b2 0x28941e04663857a 0x237e2c9892e8783 0x30fa497ce710779) (w 0x37fc2fc8987930e 0x237436988a705aa 0x8044898e14938f 0x36d428288dc9227)) (q (w 0x2be64f888a694b3 0x242c31e86bf0d36 0x72410188050942 0x236c3698a25077e) (w 0x13429c82ab138e 0x13f446884f7119a 0x198e33188dd1b6a 0xe0e331838315f1))) (q (q (w 0x198e73487af1509 0x14e40ea85011196 0x1dc446988cd10d2 0xe0c4538dff09ee) (w 0x271c46d8a59104a 0x1346da84fd11a2 0x5521c1c8dd0da6 0x2aa4465849b1232)) (q (w 0x28ba0aacdff0a02 0x2a2c552879700b6 0x235428285db104a 0x232c554815511b6) (w 0x54c6ff850111a6 0x13f446885410da6 0x13dc46683831092 0x36d445388dd009a)))))) (q (q (q (q (q (w 0x556374869082a7 0xe0e52a8bfd1541 0x13c234dc4b119e1 0x122c1544849828e) (w 0x122e02f86f68553 0x332c2d2486980c6 0x2fc00c815e9217 0x2c0c46e401980c2)) (q (w 0x1b343a0888680c3 0x1a0418584f0817f 0x24662c18e7491bb 0x308a4e3c13b1411) (w 0xffa517c6450b22 0xffe20a841d007a 0x2ffa52cc1f11d61 0x1b5c33a4aa580ee))) (q (q (w 0xba40a0831295f3 0x2ca62b787329607 0x1e1208ac00b0229 0x7a4688448b8916) (w 0x2b345128aba977f 0x1a646554abb8586 0xfb61f68c4497db 0xd12237c46f0e65)) (q (w 0x31246dd83ad06f6 0x13dc030434583d6 0x2ffe3648cb297fb 0x34ea607c4911979) (w 0x27e45da4c238d92 0x30fe434878493f3 0xc3a623c9d915c5 0x315263ac6c50cf6)))) (q (q (q (w 0x48c5514c5580fe 0x48c37b4aa3823e 0xde437d4cb3823e 0x11341e44ccb86f6) (w 0x21421e4c4db09b2 0x1eda678c8e7068e 0x133453747b7848a 0x1cfc5108abc94df)) (q (w 0x34460e98842957b 0x359e1708aeb1099 0x367607f810d0f6d 0x36be40881d710ed) (w 0x25526dacbd70b91 0x284a6fac94509ae 0x11243994a1385ce 0xeb41d386a90522))) (q (q (w 0x2eda702c9c3185e 0x4c40354bb781da 0x4c61028ba680d7 0x167c2d185311b0d) (w 0xabc6dc4ba79b06 0x1b3471b44c98992 0x26ce13c89b29b0f 0x29b202ac0550769)) (q (w 0xe1451143b58276 0xbf62ac82fc9447 0x1a6a244c489113d 0x1b4c1d0469b8bda) (w 0x227e2fc8c548743 0x35d21c2c3851579 0x1b1c31b4a6d8ac2 0x2af62ca8ea08c6f))))) (q (q (q (q (w 0x2623a4c6030e91 0x43c6c04099800e 0x2e7e0f88b9e98ab 0x1e7214cc5ed0531) (w 0x80c55d43f587ea 0x2aee0ea8e388f3b 0xcba12bc2570559 0x1940e842ad83d2)) (q (w 0x6c612b81b083a3 0x26da12bc64f07c9 0x3d4513432f8632 0x193e6158e0487cb) (w 0x33c063829b0169 0x24d42f0897a8537 0x21ec2ec8878936f 0x25ec2ec8970944f))) (q (q (w 0x15141a587048bb3 0x21045a5881c8e0b 0x35d62ee897a9857 0x360643d85dd1101) (w 0x13561a184d50fe1 0x19726bacd751315 0xa4129465d8c06 0x89c33a84b507de)) (q (w 0x382416586271842 0xfbe36a85d51a52 0x308642785e110b1 0x2e8a6dcc0090f6d) (w 0x147c3524ba384b6 0x34fe2c18d3e9c0b 0x2ed23a6c4970e99 0x385612e82610c96)))) (q (q (q (w 0x38d600581411d45 0x38de2ac836b0345 0x300a4dac34b1369 0x2352256c4ad096e) (w 0x12de07180f51c6e 0x135c4a6842f1231 0x38e42c182fc9c73 0x23ba71cc4d7129a)) (q (w 0x21a43a14e438062 0x160436585b09c9b 0x15642568e391806 0x12b626b894d040a) (w 0x10e42bd82fd1231 0x12b626b894d095a 0x38e625684f31279 0x393e343850712f1))) (q (q (w 0x12b449e8e39129a 0x135c727893c895b 0x393e27e8e39929a 0x12dc4bb83370221) (w 0x116422d84b50d66 0x24ac25688150ab2 0x16b4279893d09f6 0x20dc7278979063e)) (q (w 0x2e1225bce3909fe 0x38e425b8c0308fe 0xf961f287269807 0x3d44b38ded07b6) (w 0x283c26288d515fa 0x12dc60184390d2a 0x1b2c2d8892b063e 0x13cc49e84ff106e)))))))) (q (q (q (q (q (q (q (w 0x393c4bc8e3909f6 0x390c2ac84ad102a 0x1a5c3118e00896f 0x17547048d551a52) (w 0x1a4c51b88d4898b 0xc7c2628c4101ea 0x72410385af11de 0x20dc365892b00ca)) (q (w 0x13ec279893d09fe 0x205472789791c72 0x160c25b44ad895a 0x31ea256ce39095a) (w 0x17dc34844b786b2 0x13f46a344c58dd2 0x4dc3ea87e48b5f 0x1a5e33d89d68d2b))) (q (q (w 0x5de0bb854d0a55 0x29a408480fd0f55 0xf9e1f384268fab 0x9f45ae8d6105b9) (w 0xb761c483c3077e 0x109e34c858f0d81 0x37fa3f2cc470eed 0x27b24dec39f137a)) (q (w 0x1f544614a0f83aa 0x34bc4ab813b1ace 0x28de342897a8fab 0x315a035c1f700d5) (w 0x85c2e341f78abe 0x18441818305066e 0x34dc33d8e8c8b8f 0x2bf61c483a11412)))) (q (q (q (w 0x5941e182470d29 0x2e2436983890d22 0xd8c0ca46959412 0x14d42a184a4832b) (w 0x1cfc4f88e8e894b 0x119431d4b5d86fe 0x11415444658516 0x1692022c0cb019e)) (q (w 0x302a601c4a103b2 0x2ff44664c5783d6 0x2e9463b4bfd8a72 0x376427e88ce98f7) (w 0x23445fe804c9a53 0x37c4534bfd9a52 0x141428688cf119a 0x35863d7874c9aab))) (q (q (w 0x13dc5fe86631199 0x34a446881eb009a 0x198e3458153118a 0x2b626b0c8911ac1) (w 0x315a56cc49107ee 0xb5c2ce4a6394c6 0x127440288a70bf2 0x2aa43678a63091e)) (q (w 0x2ff433188cd11b6 0x20946ec88cf09ee 0x231469488d11aaa 0x234c026868b02a6) (w 0x4aa2cec8d51196 0x89c1168d650282 0x295c33f85d106e6 0x4ae67085f30bc6))))) (q (q (q (q (w 0x178e3258a890d89 0x1dbc2768e11047a 0x18cc2e846639aca 0x4ac2178663044e) (w 0x292c402841507aa 0x293c3d8805b00ca 0x236c24d85df150a 0x13434e85f319c2)) (q (w 0x355441281eb1196 0x54c4628d2911a2 0x2ff42ce88d50d16 0x4ae4538dd9119e) (w 0x348a319c9f511b5 0x2a341d187470c82 0xcec37b84c914ba 0x136461780f301d2))) (q (q (w 0x1da44ec89a50fae 0x2a143dc87af0f66 0xff4319849b0bbe 0x13dc5fe88cd0256) (w 0x23542ce8dd9119e 0x235c6aa882503d6 0x13469488d1118e 0x232c3458153118a)) (q (w 0x2b1a026c8d5093e 0x48c6e440e98a82 0x1e14434815f02ba 0x1d346078bf1085a) (w 0x134030412b97de 0x18632785a4809b 0x1b64639838305b9 0x4ae0ea812a82a7)))) (q (q (q (w 0x1072145c28b1731 0x10e45f6433b80c6 0x14624280508747 0x132242c5871b99) (w 0x161c634449f9442 0x40c628457d8afa 0x167629d89468b0f 0x18ce512879d0155)) (q (w 0xa32331c32b04cd 0x234064479d842e 0x20962c88bf4900b 0xdd2415c82b0099) (w 0x343412d82611c76 0x31ec37c8c77052e 0x3221bac389061e 0x340404e80470982))) (q (q (w 0xc542768b5b0296 0x38ec12d82a303f6 0x121c6af864b0786 0xb9c2228db7159a) (w 0xe241ba867b05d2 0x2ef45c7409d8da6 0x1dec27183d50832 0x394108872b0326)) (q (w 0x13b40dc815d0a32 0xb641518315023a 0x11146db84870c96 0xe240a6867b0d02) (w 0x7242cc840d0da6 0x1b0c2768cec81cb 0xb74072831118f6 0x534404809d15ee)))))) (q (q (q (q (q (w 0x166420686d30712 0x14e4597409d803a 0x52e6bb88ae81cb 0x1eda0c9c58b0745) (w 0x28ea080c10f0202 0x13140a542dd81ea 0x24242748c268297 0x17f465443758dd2)) (q (w 0x10660a58931117e 0xcd20bbc57f02ed 0x121e133873f1512 0x131602682e1138d) (w 0x2624274c68512ed 0x3d44cc457f8832 0x23164c9804c914f 0x231e0a481410f6d))) (q (q (w 0x1be2465c5831899 0x160424646f9925e 0x1a1c73c44018802 0x23363438852891b) (w 0x233e02480470629 0x2532468c1410861 0x309c02648d38d0e 0x235e27d848c91ab)) (q (w 0x235c46dc6851255 0x1be650086f891af 0x242610086d714f5 0x10b2497c6090e65) (w 0xc7451e49c78ade 0x28f63ea88409477 0x293e29c854110a1 0x15a61de8a010ad1)))) (q (q (q (w 0x324680807911a1 0x19c42f684650c76 0x59410884bd0ce6 0x226c6138bb10372) (w 0x2e0c1ad835d0dae 0xa8c1508241069e 0x5961708b891442 0x25440dcc5691711)) (q (w 0x15fc0b283890dae 0x13417088db11ae 0x5962bf804d09c2 0x31aa120c40309e1) (w 0x1b4c6ff434f8aa6 0xd7673b83ac86b7 0x2682201c0f1087d 0x14146a3443f8672))) (q (q (w 0x2a7c4a144e19082 0x11fc26045699316 0x15a62b4883c8bdb 0x25922c7c58f0fa1) (w 0x2c3c6dd463b8b5e 0x67412246738632 0x7ac618419d9c7a 0x116c2f647d18686)) (q (w 0x1e643fc86a288b7 0x38c56b45ed95c6 0xf6c4ce8c470b86 0x17b630885ec8b87) (w 0x1dda0a9c20702a5 0x183c64446a3920a 0x6561c481949137 0x22293c5270331))))) (q (q (q (q (w 0x35122abc5570a9a 0x2f82468c5530ac2 0x2662500c851021a 0x266469749db93b6) (w 0xd0c2f64a2189ae 0xadc4e645ed81ea 0xcce199892e939b 0x2a72497c6111781)) (q (w 0x12740724a579bd2 0x6860d081a294f7 0x22c2181c3030099 0x34ea546c8af07b6) (w 0x157c4294aa98d8e 0x23a41a38852958f 0x3c0068db895af 0x265e1ef899695c7))) (q (q (w 0x23a22e1c5e50b85 0x205a587c8eb09fa 0x3472f4b2f9af2 0xa9615288b29707) (w 0x2e3e6a385011269 0x2e6628484f71249 0x24da5f0c0e31535 0x2e665cc89230a02)) (q (w 0x46c357852515c5 0x2b8a5f6c6930d8e 0x8725fac5530ac2 0x3c40318b1b15ce) (w 0x2ff619c8a8095cf 0x156e2a7855b15c5 0x21a2613ca9f126d 0x572628c15d01ce)))) (q (q (q (w 0xf144724c7b90d2 0x13f46548929124a 0x248c495892d1bfe 0x1b9c49886d10a0e) (w 0x35449143c58a1e 0x175427e8507124a 0x3561e285fd125a 0x37c2d78aa71781)) (q (w 0x213c27e892509ae 0x23942838c731246 0x17e42fe85f301aa 0xbb45a240d5878a) (w 0x7c40998a3e878b 0x14646588ab88b5f 0x22d441188b10a72 0x8ce13f82328dcf))) (q (q (w 0x14e407a8af717a9 0x2a3402681bd116a 0x13dc1ba84fd1162 0x230c0e48ce51166) (w 0x741c48adf0786 0x22dc0a585f70dd2 0x208c0aa86650bd6 0x38ca0a5ccfb0a0a)) (q (w 0x96c2f841558866 0x264c170871f09da 0x276369809d0712 0x208a0dec2031541) (w 0x22cc1528505013a 0x52c48a88b519ca 0x27644cc409d9172 0xdd63698aa08297))))))) (q (q (q (q (q (q (w 0x5522fbc29d1939 0x26442d246658a9e 0x11e61fb84788e3f 0x264608783eb1889) (w 0x2c8a56fc2a90189 0x2746824af79966 0x28261748a089647 0x56a574cae90099)) (q (w 0x3a9a0adc06301e2 0x24c58f80c50096 0x38143274bc180a2 0x31ce2878cda8c9f) (w 0x4be323812f0d7d 0x22a454f85051045 0x10ea654c8b1013a 0x13446638237846e))) (q (q (w 0x19aa268c9d9133a 0x29e43df83370f3a 0x25c168862d0f2e 0x1e9c5d08a7f17d6) (w 0x4ac64a88670ad6 0x200c26887270f5e 0x176c56c8a63093a 0x22ec00e88ab151a)) (q (w 0x22bc29c84e51172 0x32a4282882303d6 0x1b3c22188b10a02 0x320204bc09d1152) (w 0x27d445b42d18b26 0x25e46184f7012e 0x219c6598bf118f5 0x1f5c26486e709a3)))) (q (q (q (w 0x5c3b4872f134a 0x7ac3dc87af0f66 0x208c404849b1242 0x22ac2828501054a) (w 0x22a445c88bb003a 0x22fc2728599013a 0x1342373c8b10a72 0x26943eb84c91962)) (q (w 0x1ecc00b87690e5e 0x177c49087b90f5e 0x22ec00e88ab0936 0x2ae445481eb1172) (w 0x1b9a264c09d0a72 0x13204bc8c3012e 0x13dc04b44d18b8e 0x2c6a04bc8b919da))) (q (q (w 0x41c02645c790d2 0x71c0c381c4820f 0x2e629c80b8830f 0x12bc3b48ab10321) (w 0x13344cc8c6b0f36 0x13c05c856b09e2 0x90c5dc8b770092 0xb841bb8d33053e)) (q (w 0x7ac071801d1326 0x14e455c8cfb1152 0x474411809d1162 0x22c429c82ad1006) (w 0x74071809d1152 0x33ec27b84e5054a 0x230c04b8b491046 0x230c67d84f70dce))))) (q (q (q (q (w 0x7ac071801d1be2 0x13dc458809d1152 0x230c5a4882319f6 0x126430a8a728093) (w 0xb845758c4c809f 0x22fc55c84ed0d9e 0x359c04e85390992 0x22c404e85391572)) (q (w 0x230c45785051046 0x12627b85010092 0x2a1a04bc2e50099 0x1b3c62e40b98a62) (w 0x22e40248cec8323 0x77c076826a8093 0xb96342893c8487 0x962264caff13d9))) (q (q (w 0x374415783250352 0x1da44dd8b43074e 0x77c39a81830e5e 0x1cd40c241a9868e) (w 0x132373c54519de 0x88c026436786ce 0xc06180804c8447 0x132182c3050099)) (q (w 0x42c026422f845e 0xc1e183804c8217 0x1323cec9950099 0x3fc026410d821a) (w 0x3f607e804c81ff 0x132081c1030099 0x44c02641098212 0x8a6114804c8227)))) (q (q (q (w 0xdba170c2e10099 0xb8c026436f85d6 0xd561aa804c85c7 0x8e2115c22b0099) (w 0xdac026423985d6 0xda61b4804c86d7 0x1324c9cab50099 0x297c02649959336)) (q (w 0x266e5d8804c9333 0x1324f6cb8b0099 0x2bac0264a5f97a2 0xd5e1ab804c94c7) (w 0x13253cca8f0099 0x25040264a7f96f2 0xa7e14f804c9283 0x132547cb910099))) (q (q (w 0xbac5e14ab5972a 0x2326464804c9573 0x132567cacf0099 0x2b6c0264aeb98ce) (w 0x2846508804c95b7 0x1325a4cb7b0099 0x2eec0264b77994e 0x2dee67b804c96f3)) (q (w 0x1325c5ccb10099 0xac02640e181c2 0x2226444804c8057 0x132445c88b0099) (w 0x318c0264b919a72 0x4661758118972b 0x1325d0ccdf0099 0xbac6d34bb19ad6)))))) (q (q (q (q (q (w 0x257e4af804c9773 0x326a5ddcd330099 0x5840264bc385d6 0x2a4e1758a9282c3) (w 0x1325e8cd9f0099 0xbac65c476d8eda 0x27f64fe804c98bb 0x132631cd590099)) (q (w 0x2f740264a039406 0x319e6ad804c97bb 0x13259fcb3f0099 0xbac19342998532) (w 0x18de31b804c864f 0xca22e2c2eb0b89 0x1444026432985d6 0x29a6534804c8a23))) (q (q (w 0x132220c4410099 0x254402649ff93fe 0xe161c2804c92a3 0x13232ec2eb0cb9) (w 0x36740264c819ace 0x45617581149937 0x13211ac2350099 0x1f5402642eb9c6e)) (q (w 0x7de0fb804c8fab 0x132653cdbf0099 0x27a40264a3d947a 0x161e2c3804c93d3) (w 0x132500ca010099 0xed40b4404d8b86 0x2eb65d68e928b87 0x32a60a1813d0f9d)))) (q (q (q (w 0x2b8a5dbc065176d 0xe8a2a8c5510aba 0x2a2a1d1c17f0a52 0x183c2968e83143e) (w 0x22ca294c6ad0d5e 0x38b21adc94b06b6 0x2532658c00d0012 0x255265cc93d09ae)) (q (w 0x18f45da4cc798b2 0x337e28788c099b7 0x1e7406d80530f6d 0x280c17088c5061e) (w 0x34065d2864a99ef 0x343639d816d0de1 0x13a2e6cab50b99 0x15fc47a404f8a7a))) (q (q (w 0x34a60fa8d7e956b 0x53c37b8d830f09 0x135c697414f81e2 0x233646688609a5f) (w 0x2472699cb4b1a5d 0x34da69cc13b1412 0x4ec69c88c1047e 0x149e29381a29a6f)) (q (w 0x230242ec85d1181 0x392627cc4f1446 0xe241e186d71b2a 0x73c1b1827d131a) (w 0x263453d8be89a73 0x97469c8b9b181a 0x217443081cf189e 0x34dc09d84ff12c6))))) (q (q (q (q (w 0x656366819490bb 0x7240ca80e51319 0x206424e820110c2 0x313c10689630412) (w 0x31644aa813b10ba 0x13c409a8cc88413 0x2b1c4ab420d8662 0x1872198c3430682)) (q (w 0xd0c3528b1d08a2 0x1b5c16283bc8c3b 0x21762ef8968858b 0xac24b4c51312a9) (w 0x177c6ff894b166a 0x177c54a4a7b929a 0x2fd41ce8358952b 0x2b1e34986ab0d5a))) (q (q (w 0x2cd64aa85151249 0xdc25f4c5391529 0x85c3a9437183ca 0x17e416b895704a6) (w 0x3dc1b8895315de 0x2d32627c53b0682 0x2a942d780c5095e 0x1d4c07185c3005a)) (q (w 0x94c1a18539042e 0x17e416b889f12ae 0x313c42981ff15de 0x2cd40a682b100fe) (w 0x25544b4894911d2 0x32940ed89c4805b 0x1e0c2d783d510ea 0x7fc03f85c3045a)))) (q (q (q (w 0x85c657489f8a72 0x41407d87530f9e 0x252c2f9889f01c6 0x25341a1853917d2) (w 0xac403f8c4f10a6 0x126c4748955029a 0x252459a802d12a6 0x37ec124489f92d2)) (q (w 0x3ec3e7823f0626 0x7fc03f83b50b86 0x2a960ed8a28938b 0x1e0c2d783d510ea) (w 0x1e0e03f89c5020a 0x252c43a83db1549 0x3222552c22d0b5e 0x17cc11c836d050a))) (q (q (w 0xc4c1738e1f1b16 0x170c07d87cf047e 0x7fc3c18aa5076a 0xac403f8c4f10a6) (w 0x252424d88e9029a 0x2cd4016895312d2 0x1e0e44f895712aa 0x28ac2f98a911295)) (q (w 0x76c2d287af13b2 0x38c2e185af10ea 0x313c42981ff0f06 0x23a40a682b100fe) (w 0x254c4b489490936 0x255c4aa8b35005a 0x130414d4783913e 0x2344d784390866))))))))) (q (q (q (q (q (q (q (q (w 0x1c00281050b5e 0x96c5d4410583fe 0x362c2f9868f0472 0xc4c33d82e71c3e) (w 0x3ec3e7823f1416 0x4141da85c3138a 0x227c4ab87830a5a 0x313c42981ff005a)) (q (w 0x23a44b4894900fe 0x25541588b35081a 0xd0c52e402d829a 0xd0c29c8a5c820b) (w 0x2eba11cc49d03da 0x18f43638c8906da 0x7b468d8d230c1e 0x15ac0e5429b856e))) (q (q (w 0x17cc69d860f1296 0x253451586c71372 0x254c2ef829b0a5a 0x253411c895715de) (w 0x7b40a689550562 0xb4407849d11d2 0x72e4b48949166a 0x254c57780e512ad)) (q (w 0x12740e5885306e2 0xac4016880f03da 0x23a44b48949029a 0x27ea016cb3512aa) (w 0xb8408489e9076a 0x23241da8c808397 0x2842016c02d0396 0x1a520e5c1610396)))) (q (q (q (w 0x8e64aa802d0616 0x27c4583868f0779 0x8e45ae830f05ce 0xb44aa83b500f6) (w 0x25540168d7715fa 0xc441748ad08473 0x29ec1dc83b302d2 0x5345118a7712ae)) (q (w 0x145449289691292 0x25540168d7712a6 0x1b7c6b9429b8472 0x2ae41008e7286e3) (w 0x924112826706e2 0xb9c184830b13e2 0xa6c1da869500f6 0x255401681cb0472))) (q (q (w 0x1b7c0b383528397 0x255c3698a7a82cf 0x35dc492895302ce 0x25240a681cb0a2a) (w 0x22cc016895512d2 0x2c4c6f3866e805b 0x2aac26a8ca482cf 0x39e401641cb8a72)) (q (w 0x25546bb88b28473 0xa6e4a988e9091a 0x36d2185c34b0e05 0xd4e2b38e2f0c46) (w 0xd4a1b8c68510b1 0xa6a1a9c55f0a9e 0x13d4246429b8d0e 0xed6322875c8767))))) (q (q (q (q (w 0x142427a83b3198d 0x55c07189988767 0x159e27a8cc689ab 0x23122d7cd5f038d) (w 0x1adc68445c3918e 0x1b54609468f8d26 0x1e0e24e8e6a8d2b 0x6ec51f806b0f11)) (q (w 0x2c72035c17303de 0x6ee1a183ad04e2 0x312a0a2c1450809 0x2302138c68d18a6) (w 0x22e46768d0309ee 0x162c3178c6a880b 0x2aa40db89b90b22 0x101434288c10092))) (q (q (w 0x1e2634288c0836f 0x6de0db88b509fa 0x99244fc0f51bd9 0xd0c4d042658686) (w 0x68a4b4c7eb0eb2 0x194a4d0c08d021a 0x6c41a249c58926 0x33ec0db88b893d3)) (q (w 0x27c60d48cee836f 0x13c24fdc5eb16b1 0x3412505c4cf0282 0x1246824a23922a) (w 0x29ee51188b50d3a 0x208c3298ad31241 0x2024282860f0c7a 0x340c4608c891af6)))) (q (q (q (w 0x31ac45f85910936 0x154c2b0888b06d6 0x22d445781b70a5a 0x34bc45988c31446) (w 0x22a420288b114f6 0x84c66b488b9646 0x32b41b4805b0b26 0x118c22b811b02be)) (q (w 0x1ee42b1872f085e 0x79432689210326 0x35b41568803108e 0x208c29684051162) (w 0x22a445a86c70a0a 0x59a08dc01d1646 0x2e3431183570c8e 0x1b1c08d88bf0bd6))) (q (q (w 0x1a4c51188af036e 0x29ec69788b31186 0x341444584051162 0x59e1bb8c248237) (w 0x15ac24d8c79117e 0x1e4c2cf85a50ec2 0x79407b8341111e 0x22a420288b1003a)) (q (w 0x63c03542ad9646 0x2b409a81c50382 0x7240ed882310ce 0x2a742d289211006) (w 0x164459188a90a5a 0xd6444d406b8936 0x202431e82a70ca6 0x8544608c8b1af6)))))) (q (q (q (q (q (w 0x1ec43d987e30fae 0x28bc45f849b00d6 0x154c2b08c6b0b22 0x7408d82ad108e) (w 0x288c45a81b70a5a 0x34bc45988c3115e 0x1ae20288b114f6 0x46e23583430c9d)) (q (w 0x230402484d70549 0x103420288b11a06 0x31cc035418f80d6 0x22ca0dbc18f116a) (w 0x63c45a81b709f6 0xd0c3f8406b80d6 0x4bc1ac418f8a72 0x6de25886291432))) (q (q (w 0xa9668185011181 0x1ac2153c68b19bd 0x1014458836b1d56 0x276403588b7115e) (w 0x20ec3c1806686d7 0x22f437a87850e22 0x2fac62380f501d6 0x19e30989d90bca)) (q (w 0x2e144808dfd0d65 0x19a075c5590d96 0x179424d8415007a 0x19e07c821c807b) (w 0x3ac45a8bbd007a 0x1844461869306d6 0x2a3445588bb0c1e 0x1df43f087eb0eb2)))) (q (q (q (w 0x22c434687e90f6a 0x22bc2f2801d080a 0x22a403588b7054a 0x1f844ce85bd1646) (w 0x1014546801d0d1a 0x22dc15288af0bca 0x13f446040eb80d6 0x28ac02440f981d6)) (q (w 0x230430080f9116a 0x1ac152864d01d6 0x318450c834e81d7 0x12451780f99836) (w 0x87607588bf0d9e 0x22fc51786c901f1 0x329446140eb81d6 0x268c34687e101d6))) (q (q (w 0x2a3400e821d1182 0x22c4152806b116e 0x176c45c40eb880a 0x3e6457806b116e) (w 0x3ac10ec4fd1169 0x137a075c8b90f12 0x3ac67d42a58d3e 0x32b413d8aa881d7)) (q (w 0x15ac13dc6c70326 0x339445980eb080a 0xd3e15388b50092 0x742cf888f16f5) (w 0x22c429d804900d6 0x27445481e5080a 0x22d41a780eb108e 0x14146b6401d854e))))) (q (q (q (q (w 0x22cc07584051162 0x79457242a799ca 0xa9c10e834f8a76 0x22fc00e88af151a) (w 0x1014458806b116e 0x339445980eb108e 0x2b6a00ec09d1152 0x307c5f78867055a)) (q (w 0x1ebc741866b04ee 0x1e5c4ec84970f7e 0x2b6415380b31452 0x12429d81e50d3a) (w 0x2a3407c8915116a 0x101445888ab115e 0x339445980eb108e 0x22dc45c809d1152))) (q (q (w 0x140400e864d00d6 0x766828ce51166 0x72024c555142d 0x15ec3fe406b857a) (w 0x3ae1148306813b 0x7207cc62f15c5 0x225c3e0421d9bfe 0x2ee4357427781de)) (q (w 0x330a153c6931986 0xab65d7876f0c92 0x2cc1ed85db19b1 0xb84501830e857b) (w 0x89e113801c86d7 0x72202caef0039 0x318c00e44638bde 0x2e9c6078b288963)))) (q (q (q (w 0x15ee2ed8e828ac3 0x1676527859d10c5 0x16922b4c56911e9 0x720f1c4a103c6) (w 0x334400e45e580fe 0x2b1a300c6c70bd7 0x7ac1b784e70c1e 0x39444744613873e)) (q (w 0x2db44a4849b0c26 0x177c345802d1062 0x254c4a68601124a 0xa8c31e826104b6) (w 0x15ac74d86930d7e 0x221c2028c8b17da 0x199428c46138d8e 0x1a7401889bd0b2e))) (q (q (w 0x74202868b005a 0x1712327c6010d8e 0x2d6c06e87b7119e 0x2fd44dc8a6b174a) (w 0x2fb4309864f06de 0x96c130829d0546 0x3a6c44386bf1916 0x1014345802d06ee)) (q (w 0x3763638693003a 0x203c1ed811d03a1 0x141c065893714d6 0x33a468e85970b52) (w 0x20c46ff894b02aa 0x177c00e868b005a 0x254c4a68601124a 0x96c645888710ea))))))) (q (q (q (q (q (q (w 0x1a4c35f829d1abe 0x26e42028e9b0d8e 0x9845f6836f17ea 0x3a6c4438c8b04b6) (w 0xc641cf86c7080a 0x556345802d1062 0x1ddc1d78023101d 0x14a413183db04fa)) (q (w 0x16ac42989370682 0x24942ef85590a0e 0xc644a9894d0c02 0x1dbc345802d1062) (w 0x2ea400e8dff1296 0x11fc6af81550732 0x1014655842f0d7a 0x29f2011c6930d8e))) (q (q (w 0x25242d089210662 0x1a2c01688310632 0x169c01142618a5a 0x5541cc8ba904c2) (w 0xb4418887503a6 0x7420289530d16 0x180449286c70d26 0xe6c309402381ba)) (q (w 0x361c47440238046 0xec430940dd8046 0x3746558bed0c9e 0x101401188e918fa) (w 0x8e3638693003a 0x3764dc860f09cd 0x3a5a011c0230c6d 0x2de446287b7027a)))) (q (q (q (w 0x9862fd801c82ab 0x26943f5876900c1 0x1863f487b50fc2 0x72114c2290039) (w 0x3ac00e425384a6 0xcc6111801c81d7 0x72038c0710039 0x8ac00e436f8be6)) (q (w 0x5ee0bd84868457 0xec607e80970609 0x8e2243caf5165d 0x127452e44c5898a) (w 0x165e09d829e8a53 0x7219ac2e30669 0x42407542498492 0x168633d830281d7))) (q (q (w 0x21ea2d3cce10039 0x2a522d4c8151806 0x58400e45ab8a8a 0x1716744894482c3) (w 0x284424f84eb0039 0x1a2426244eb85c2 0x131406f801c8be7 0x13142f9893c898b)) (q (w 0x2d2c085c4eb0216 0x21646eb801c898b 0x1112262c6d3098a 0x13121dbc6d3076e) (w 0x141401644458d12 0x11163458445098b 0x1a2c2228d2f0989 0x17f400e44459d16))))) (q (q (q (q (w 0x11162868444898b 0x264a127c24f0039 0x4ec4a044eb8446 0x17ee3158c828be7) (w 0x1186292846118d1 0x14962a081e114b9 0x17f62ef85e912f1 0xb84187823d1329)) (q (w 0x23403a80c48c27 0x4dc09682a110de 0x1dbc3098b81061e 0xc0c5318c81132a) (w 0x297c5ee8801020e 0x9c65d407585c2 0x298c3ef876d011a 0xc3c5e8813d1332))) (q (q (w 0xe6c1708b79118a 0x1d452487ff1c26 0x7240f281db03da 0x41e5d0801c80eb) (w 0xb845748ba318ed 0x20dc0a38d928543 0x149a181c39b118a 0x9741b380931aa6)) (q (w 0x1f7c06d83348a4f 0x149c3ce85a104ce 0xdac4628613047a 0x36e40e8bd11406) (w 0x1dbc16482230fdd 0x36c11f806d061e 0x7340eb87ff003a 0x7241708303103e)))) (q (q (q (w 0x37c27f885281b7 0x21d2181c85110aa 0x21dc43980df09fe 0x2e446338303039a) (w 0x37e170825b0446 0x10dc16b8b4d0415 0x1fe03f87b70fda 0x1fc105c1091191)) (q (w 0x1dbc4a0830f025a 0x297c03a82e101be 0x21ba03fc0db14d2 0x320206fc7f303ae) (w 0x37c0ebc12d01fa 0x1fc5348a5f0416 0x1a1c441407f81b6 0x1fe03f801c81b7))) (q (q (w 0x74c421839b1189 0x21ba06fc07f03be 0x280c11f822f01fe 0x23144eb83131282) (w 0x74c17080df003a 0x184c3ce40df80fe 0x21dc6d5839b116a 0x13ac3b6420b90aa)) (q (w 0xb84309830f047a 0x21e2111c01d0736 0x378c06a8e6d1bbe 0x36c43a887d0a0e) (w 0x35643d8875003a 0x1b142d682a90bed 0x26541aa83a30d32 0x2684098819b135e)))))) (q (q (q (q (q (w 0x36e046810d0b06 0x9c54a85cf10f1 0x391c063875d10e2 0x160c05786490802) (w 0x9e3b786951102 0x33dc15482db1939 0x265454481990d8a 0x2ecc34a8639004e)) (q (w 0x36c296854d0aae 0x264175876f110a 0x21bc086808d0a4e 0x160c0a0814910e6) (w 0x39ec43d80d509e6 0x77c06f820b0446 0x72403f81eb03a6 0x371c1504027873e))) (q (q (w 0xe7c42888cd1146 0x44083885310b6 0x23cc0a38143027a 0x82c01388430736) (w 0x7ac0e981df01be 0x73440f402780fe 0x344440e407f83be 0x74c419407f80fe)) (q (w 0x210a04cca4910ee 0x20ca06ac1e503b6 0x36ba06dce1318ca 0xdcc00e40df9a9a) (w 0x4f62f28168820f 0x2042083c2e1020d 0x20ca0ccc7ff03d6 0x20fa0e6c1e703da)))) (q (q (q (w 0x720f3c88303a6 0x77c41f420b847e 0xcc44c941df90c2 0x118211fc3570447) (w 0x1b2456789e7110e 0x122150c76f18c2 0x1a4c5fd40498dc2 0x162c2c88ae285b7)) (q (w 0x1ccc5ef8cbc85d7 0xc0e0ed833f14b6 0xde43da8bef0e65 0x21fc3f484950932) (w 0xabc0ed868d1216 0x7fc51f43358566 0xdce2af88d086d7 0x721d1c5ef13b9))) (q (q (w 0x381405c424d849a 0x11862fc801c8803 0x197a275c6890f9d 0x149e34985fb0e7e) (w 0x15363d587b70dc6 0x1f3c343850d0ff9 0x10c421e843709f2 0xf441e784f08aaf)) (q (w 0x12442088236879f 0x15ac2cf85a30a66 0x26743da853f079e 0x1f843f4811d00c6) (w 0x179c34684c91882 0x1e1c00e8b3f0f16 0xc7c0f583c707a6 0x155c3ef84f7123a))))) (q (q (q (q (w 0x1ea427987ed0f6e 0xf340fb80110a9a 0x1f3c27a878d0f56 0x15ac56740119bba) (w 0x1a343f487b50b3e 0x13dc48e831f03d6 0x1ea427987ed0f6e 0x1f3c2ab87df0a9a)) (q (w 0x38c271852d1bba 0xf341e887ab0022 0x179c1a9878a83ef 0x38c27181f70baa) (w 0x10dc27a878d0022 0x13cc27b891d0862 0x1eac1e88ddd0f9e 0x72008c7b7079a))) (q (q (w 0xf341e987b70746 0x3b43ca84e283ef 0x1e54630423781c6 0x1d6417b83370682) (w 0x1e2c2f38d510fd6 0x13dc48e831f03ee 0x1ea46ee87cf0f6e 0x1f7c00882370a9a)) (q (w 0x1eac1e884370aae 0x37743e78bd9079a 0x46218843d086e 0x440fe85011c89) (w 0x1eac21b8431087a 0x10f42188437168e 0xc641f289848023 0x1eda0fbc1eb07b6)))) (q (q (q (w 0x10f475787fd080a 0x7f621b84310f56 0x280211bc00f1705 0x160c2be435396ee) (w 0xf1e0a38ca88747 0x6621e6cb511a5d 0x1b542424199839a 0xf3e4538d2e839b)) (q (w 0xa62162c38d0589 0x80c1c142998766 0xe3664b8d2e8707 0x232a1e8c4cf1c69) (w 0x181432143d38daa 0x104630185c087cb 0x672218c6030f95 0xd0c381419d83e2))) (q (q (w 0x10f629c84a4886f 0x2732242c1fb0c65 0x185412b44a58942 0x138e0f5867284af) (w 0x1682079c0f31bf1 0x14ce33d8a630cc6 0x72163c2c70039 0xb2c00e42c98592)) (q (w 0x896112801c8597 0x72169c2d30039 0x17d400e42d585aa 0xb5e16b801c8a9b) (w 0x72160c2c10039 0x91c00e42bf857e 0x206040801c848f 0x72041c0830039)))))))) (q (q (q (q (q (q (q (w 0x1dc00e407b80f6 0x1b6036801c80ef 0x72039c0730039 0x8b400e423d847a) (w 0x1f603e801c845b 0x72125c24b0039 0x14c45f1401d84a2 0x155e16a801c84a3)) (q (w 0x24722bec11f10d1 0x168675787b713ea 0x16b629c8cc51815 0x1be22e0c20b0f51) (w 0x2f1c18745cf8712 0x1f6428284ea8bdf 0x98a275ceaf123a 0x3d41ed857b054a))) (q (q (w 0x2be2152c99d13b2 0x1dec02d860f1b52 0xbb43cb825319f2 0x14e415e80b3042e) (w 0x13f42ed83db0fda 0xc643d482d50832 0x1f7c07a81fd048a 0x11842d0878b09d6)) (q (w 0x3abc48e87d90f6e 0x15ec6c2841c8beb 0x1e5c12987bf00b6 0xaf40598777042e) (w 0x1ba42ed83db054a 0x14e43d482d50832 0x3d40fe8245153e 0x1edc23084eb0fbe)))) (q (q (q (w 0x13f43f641fd8fb2 0x16843c585f503fa 0x1e8a0feceaf123a 0x2892122c1fd09ee) (w 0xc541dd8419847a 0x391220ec147070e 0x37743e74245848a 0x169c3db44eb848a)) (q (w 0x17d675785a1923a 0x1f844d28e0500c1 0x1fa43da85a508d6 0x8dc05480588bef) (w 0x282c27887ab099a 0x1dc06740599852 0x17d2054c08f0592 0x376c5be42378416))) (q (q (w 0x111447745f990c2 0xb0413345fb906e 0x14410642c18596 0x7140e186770cf2) (w 0x4d42c9858f1c06 0xf6c67c420d83de 0x160404e46038a8a 0x168c149846e813b)) (q (w 0x6d60da8bef1622 0x355a149c6c907f5 0x1cdc2d181b5092a 0x1cbc3dc8bef0e4a) (w 0x25120dac1d502b2 0xfee2178c711322 0xfa631283e90ba1 0xb5437684630ce9))))) (q (q (q (q (w 0x20647258b5488df 0x189423745819266 0x18fc4e2446f896a 0x1816105830e896b) (w 0xc52309c01f0441 0xe92319c20b0292 0x39c17c433f867e 0x4dc09685f485f3)) (q (w 0x249c2bd8958826f 0x3221d2c4c506de 0xb5c12946438972 0x197e5b489628c9f) (w 0x722e1c3890b85 0x198e18a83131426 0xb9c18a823d04cd 0x94a332c84d0ede))) (q (q (w 0x82c2d0466b8596 0x19ce4eb89d505d2 0x5cc0ba80b10b41 0x329a058c1c3038a) (w 0x8ac4cc41758456 0x1a7e19e82f68387 0x2de2096c12d1411 0x8a419885a10ede)) (q (w 0x29603680a48d5f 0x2e7c2d082c90126 0x93a358c1f10996 0x379c12546e38cc6) (w 0x1dc32746e9861e 0x186c10d85be8c9f 0x186e1a4861b16c2 0x256c2f083b3124d)))) (q (q (q (w 0x11ee23d8e848deb 0xe2417089510371 0xd5c22b812e8373 0x1a4c31482db0d56) (w 0x162c2a98d3a825f 0x107e20f8cb685b7 0x1aae2038c6d0a35 0x155a37cc3890c65)) (q (w 0x155e03982610416 0x17be323823d0bdd 0xb12388c3b3136d 0x13b433242c59572) (w 0x25fc0cac1950e4b 0x3400785f48e6f 0x15542a5876d8012 0x33f43aa82808a97))) (q (q (w 0xcac33b82c10b92 0x118c31189f719ba 0xcae01888e68503 0x1556002807715bd) (w 0x19c22e4c6f31899 0xb2c33a46718582 0x3134379c4630c4e 0x6c38089b28eab)) (q (w 0x1c060c1818502e2 0x1894231822b0ba1 0x94042462597ae 0x3c00684ea8f07) (w 0xa9442b40098012 0x22006c85110b2 0x160c34a86c10d32 0x3e10383c08013)))))) (q (q (q (q (q (w 0xa2414380450ce1 0xf0c1bf873f070e 0x11610784bf1542 0x27bc4318bb71036) (w 0x116c062420f85aa 0x357c4e482ab019a 0x164c6e5437f8c7a 0x15ac5648d8c8783)) (q (w 0x2fbc607870d0e8a 0x116e18d81db0e9a 0x1c6038807b09d5 0x1ee13f828504a5) (w 0xa0c2408b4d0189 0x17941648253003a 0x9fe6d8845a818b 0xde41ff85bb089d))) (q (q (w 0x194c32c812906f6 0x1c8431e8d8d0eea 0x14dc2ba845b0e8a 0x1df43da87d70a3e) (w 0x242c3868769133a 0x1fac3f087e90fce 0x354418d849b03b6 0x25dc495887b127a)) (q (w 0xf04342895b11de 0x1bbc349869d1c62 0x8c40a688210d16 0x89411b412989ca) (w 0x9fc43d42838cc6 0x21640ff81ef102a 0x1da43da87d70a76 0x1fac3f487e71216)))) (q (q (q (w 0x24f46a8831b0936 0x256c47789771256 0x8c409481c90d0a 0x1bbc3498e3109ca) (w 0x12340a688210d16 0xa7c11f89408253 0x42411b423f8276 0x4260eb8c811776)) (q (w 0x145a0ebc2290609 0x1a2c3778129047e 0x82c03682488253 0x164c1cd8e02846f) (w 0x20dc1f8896684ff 0xa16342892b127a 0xf0655186fd1b19 0x24f441b812b10f5))) (q (q (w 0x1ed4342890d1256 0xfc63f587e90e5e 0x21ac0ea831d1a79 0x111a1ffc8e7104e) (w 0xfc4346444f87e6 0x116e18e8dd287e3 0x27aa32cce3107e2 0xda411141298252)) (q (w 0xda606b85f48447 0x1d145ed83771b19 0x1c343a68bef0ad6 0x198e18d81db181e) (w 0x1e0457184670af1 0x1c346c68a6d1216 0xc6c44088430936 0x15e66a887eb0ed2))))) (q (q (q (q (w 0x35241578bef0605 0xce619c893110e2 0xce42bc866309d1 0x534410887f0756) (w 0xddc12e819309ca 0x1ed43b4825b1986 0x1fac3ac8c150fd2 0xce618d8e311aa2)) (q (w 0xb24049848115c5 0x35406f8a6d0bca 0x37e12e825b0392 0x17940ff80930901) (w 0x385c536880d15c6 0xd04155894310a2 0x37c43f83ab0672 0x354418d87eb0ed2))) (q (q (w 0x330c1bb839b0dca 0x4ec332825b04ba 0x8c409481931c62 0x37e2468b6909ca) (w 0xddc60787451b19 0x14e428f8e67110a 0x126c386890b0ad6 0x1d343f587690636)) (q (w 0xce66a887e90f6a 0x3acc29c8c0f00c1 0xce44c588810686 0x1ed43f089a50636) (w 0xeb2030cd510fd2 0x21c41a18539066a 0xc6c03089351262 0x1866a887eb0ed2)))) (q (q (q (w 0x76c19ac68510f5 0x5344108e3100c2 0x2c143af40618276 0x303c1d684011892) (w 0x250c439834303b6 0x20840308923128e 0x4ec3328269029a 0x26943f587690636)) (q (w 0x35443f487b50fc2 0x164c61e40619c62 0xce403086e48673 0x139411880df0252) (w 0x381c4a4406196d2 0x186030848c81bf 0x18419cc13b0211 0x51c7334061891a))) (q (q (w 0x19642bcc5930736 0x4a4272823116d2 0x374a094c48d00c2 0x15dc2164659863e) (w 0x38c432c83f08aef 0x8c45b486e51716 0x1234030812909ca 0x4a631f847880c3)) (q (w 0xc6c34383391cf1 0x15ac6488da287e3 0x11e63648c250622 0xddc43f83370d59) (w 0x4ec332862b08f2 0x1a4c34687e90f6a 0x2a1a23cc48d0d92 0x1a341a185390bee))))))) (q (q (q (q (w 0x208423c8a370cc7 0x29e41504479829a 0x8fe3648aeb047e 0x12c41988c6710ad) (w 0x145c73485f30b2e 0x17dc19b834711b6 0x8fc3ea85390b3e 0x1f843f487b508f2)) (q (w 0x18434583f10d1a 0xa86343814d1042 0xfc60a6831b00e9 0xa4c4d885531961) (w 0x4ec61c866501aa 0x145c36481db145e 0x237464340d58d16 0x1794695836b00b2))) (q (q (w 0x206c61d88851782 0x4ec33282cb10c6 0x88439e87c880b3 0x1f840c780588443) (w 0x35403a868d091a 0x7b40f281db07e2 0x53403082a10392 0x15ac247875480b3)) (q (w 0x30844478ccf0b4a 0x3a7c18d852d1836 0x135c364823f1a6a 0x58c08440759c12) (w 0x103c53a41098386 0x1a9452e892b0fea 0x26dc29c83430d0a 0x1d6704810900ea)))) (q (w 0x38c40a813b0279 0x14e45558685091a 0x7240f680d5136e 0x3824084831b00ea) (w 0x2cc06100b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,168797668150216573936684183442075429158916),(1,25994340227052891329839108),(4,77380144799407922535186485),(6,69290634194612101831948622075516911641),(7,77379554359468629979152541),(8,657599221734539336),(11,106691098164737344025075717),(12,5679748152584421537332547559735301),(14,127555161342088),(17,139104932773974),(19,4362502177),(21,1031422181739896884),(22,117658012811350),(24,16980385985),(30,20942569388420568237319833868713322500815064796835905299095556),(31,86441664369572614550798343),(33,124824173590529663033212935),(34,9445818456957498294417),(36,1139543211977056444),(38,126035128889805807785943092),(39,4612194978516762591264),(40,13423403151),(42,13423403159),(44,4543784698248006395773774671290433),(51,11363649259700450926597),(53,12953460911),(54,9731907719),(56,84122438541365),(57,13490004103),(59,9731907717),(61,130307698565256),(62,13490004101),(63,711654513232584737),(64,13490069641),(65,13490135177),(75,12013690932),(76,1008893188150665249),(78,9150598493086072537208),(82,6493974577307047788679),(84,936843840987472005),(85,53199193144132843315757192),(88,4503165401215313196312055503683704),(89,12544240884268099248148),(92,4612122919274396745760),(95,139103590539457),(97,77379665039883584414122000),(98,8560068460908301721745),(108,139104395731133),(109,1008892088639037473),(110,42041886231417047245242019286706946080),(111,15034138720),(112,968358592548855860),(114,37782510914157413711216669),(116,12987070831176628543513),(117,103364361756724),(121,1531270604227944453),(124,9335133495515099644110),(126,84122639949876),(127,86321663205428),(128,1080981019094589574),(129,117107988783156),(130,37782510945682611908288544),(131,14429511732),(133,12953264180),(134,86321663090740),(136,279796514173050885457527865361),(137,117107988668468),(138,702645114753835061),(139,12885614656),(140,954848893111279669),(141,517282369375194297971451101774061398040608),(144,15089828501747556081668),(147,28412966823206172338888711),(148,1022572628404580881875769827342),(149,58491711151697928791387780509860093977),(150,12953264275),(151,1153060609002676276),(152,8892344075504718160017),(155,10268893316),(156,703187724824897537175839735820),(159,9150553421901131186296),(162,8191322758109539328135),(165,1878069770600488980),(167,32154218092820564943392167222132992806042644660230),(168,139102516682909),(169,131956496408733),(170,72543445239108800254869556),(173,84627500849889521692753925),(176,12953559092),(178,869261256052768820),(179,139104395968575),(186,125908376821812),(187,9224385467181551575197),(189,4422043195277309655705327420801170),(195,67102393467518591308046478),(200,1121528812259491999),(201,140753596276951),(202,139103187951809),(203,13577600837514064396392),(204,1008889889078911009),(206,544757999522153730336105742449),(208,4462669912998103529001676059066508),(211,84628312538155611974737940),(212,71947000852865516886930954671024709652),(216,152464114477142015958780081212701322723377),(218,692767311949644913792713245431690262156911163588374347796),(219,77380587633869975967047837),(220,1153054008711544884),(221,940931148534436962450360606752),(222,1153027620096680081),(223,122607224676495),(224,67101249760377172994998414),(225,15369142324),(229,126035128817739416312676405),(230,1085491220020060320),(232,2292169798806215334382848591446033),(235,97866468073524),(239,9150287705672744706081),(241,12987016787981905403921),(243,9150296712871999447073),(251,250093207523047761328216416278),(254,7932757550916841414709),(260,614076595801589187452196003871),(261,1368199),(262,72543482177653835339899033),(263,381158791359080171615267337298550760841241),(266,1693419987928686648),(270,17181909221),(271,1315079681447600132),(272,1643868842524712964),(273,16979959860),(274,11611185285),(275,15369347237),(276,11074052148),(277,15369281588),(278,15369281669),(279,95118292983860),(280,876630),(281,8560320682279919001733),(282,1031441424602669108),(283,96768030285959),(284,14362550358),(286,1433767),(288,67103426737417438858125462),(289,792374714829082662683344609305),(290,968354193227153461),(291,15637815463),(292,96768164659336),(293,127555161342116),(294,1044931881714614408),(295,127554490237064),(296,12987070831177366765599),(297,127555161325704),(298,279805884528888644087987830792),(299,6653432572926306143529196893814833),(300,3910993502291873857566),(303,13134644792563942072388),(304,16175145161),(305,15384967396431199903769),(306,15385147554160794050585),(307,12483674284),(309,792374714829082662683344633876),(310,1711436584655921197),(312,299612925157369157343735128081),(315,13171430178925127639065),(317,626472924366119513522418909340),(319,9224453018973583433878),(320,633901773564567417596147302600),(321,8560068463656543862920),(322,102767107337414173772423221),(325,130302598029444),(329,139104395829405),(332,1139543212245458996),(333,117655865262144),(335,11745280052),(338,8458074320866134392080423404871705),(339,633901773527633378908126281781),(340,131402243891334),(342,1153060608935583916),(344,136894969708568),(349,18610672720312785016853349397329739785),(350,31133566511757490439618580),(351,11879702673),(352,16174760113),(354,9298244486774427713589),(355,12953460909),(356,11879686289),(357,16174686381),(359,1153043563350843549),(360,1153054010187808927),(361,12953460881),(362,16174817457),(363,16174686353),(364,77380476908350295177150652),(365,1153060607526363293),(366,37782510914146418796437529),(368,1466420),(369,12550823988),(370,14228070484),(373,131956362371276),(376,107598382910851808221372437),(380,11363446580123690803219),(382,9335137992517186986129),(383,139104932823228),(384,103366039732276),(385,32154296157679423470220414865566514355998795612191),(386,97867541938228),(387,103365100077108),(389,15385147538217069944852),(403,7084410015748688412725),(404,5111711971772292256281481385705525),(405,1139534415010627648),(407,1387144422915022873),(408,11611185204),(409,517249969199440316075822910370519823327278),(410,10604191774),(412,14429659188),(413,99135754491495030840303621),(415,96718234826099056733233197),(418,29231426687488808817556849196952186265974580961305),(422,14020088508101261893661),(423,279803768465896889575868178452),(424,120410818732189),(425,671110017394835484),(426,103916399468596),(427,139100905914420),(428,139100905914525),(429,1121513967912255574),(430,2292184664665230442980263334379552),(431,6491004974942431175911269187649568),(435,103915459944500),(436,83023128215684),(439,16712016101),(440,10469974044),(441,1139532215585316948),(442,1121502422705111185),(446,11843426719258955161620),(447,4103663827317108888017454776071665704514674768),(448,106115691282591),(449,140750441652369),(450,125907034955828),(453,65976335400984),(454,3579091736499086163988),(456,12819202207),(458,8191196629828961018006),(459,428359293447726618612752400430),(462,137452846440607),(464,136904097407126),(465,123710025072726),(466,881488572200653370440024850517),(471,99136086640974748669124625),(472,90170222338100),(473,1745097),(474,1085492319665905854),(475,1121518365959504032),(480,1961678858630251515809424201296312384884481858495271976964),(482,114852565058370486040698917),(483,87421308928086),(484,841829452995819715360890863620),(485,4464621025926817800248),(486,1531271707766267929),(487,12544222867120810532889),(488,999917328602300563),(489,132506252402860),(492,13134644787616005333065),(497,10810242428942808555524),(498,4095636594410358423596),(499,70126147069782688925884552),(500,8892375604549931081892),(502,8449599695888791535749),(503,72846082621487660850421865),(506,3579060206902842753046),(509,626472621212241802047096029268),(511,35228436502179167812578301276005507094),(512,14020088499305101885472),(513,2150158270771006118239077379776518),(514,16980582641),(515,113263121064070),(516,118210721669252),(517,117661570228358),(520,33853944789819433645621292),(524,106115557023901),(526,7932969243190951665821),(527,986406529921523862),(530,8855486617253091852492),(531,140752186753183),(534,15053020595190753755202),(536,277331515718263861816842534956),(538,1387212592837468180),(539,15385147543165073793044),(541,107605171312670934074556420),(542,2535578531065224425210870703341584),(543,93090424349585392206782489),(544,106114550235188),(546,16711688345),(547,12101532537847171063878),(551,12101960385860158988361),(557,83571004350517),(560,16712081641),(561,16175145189),(562,138554371768461),(567,1085493419378843841),(569,13577312604388730724423),(573,9445818463005751959728),(574,140751515803838),(576,7637744768020833730696),(578,544751954929949145337651363976),(579,1080973871396167761),(580,968387732090044559),(581,17614096554156082378927485722017472516),(582,1753209),(591,106115557081140),(593,2271892346101135253292025345753104),(594,34155733495837676966182929),(595,9445818460806728720560),(598,139103321694310),(600,15369470004),(602,111225344855152483705151561),(603,9335178530960543432861),(610,16712016073),(612,3894608917767221163033456753688596),(613,117108659953811),(616,440751388853116100960460701748),(618,84630858139284993449574408),(619,16979255381),(622,27808430103906765410574356),(624,138555176222744),(625,240180014953567493364711079956),(627,279807698323500492044639010848),(628,16107118704),(629,80273342496821),(645,111225344864159682556985361),(648,137454121795636),(658,4612122911575734722585),(659,140754468872385),(660,37782510945678763281874961),(665,138000387440692),(671,12986944719391476154397),(675,1008923978503880729),(677,139103322218702),(678,15638241481),(680,1080985420899664029),(682,72239811696550850480668805),(683,132504641609863),(685,1139542661952872654),(688,3925101313739088668212658934113614508121653279),(690,1135030266232471708),(691,136353737678968),(692,623994323171292798251346698293),(699,2292174755704676234238833057022001),(700,140753596244127),(701,13134568225872584286281),(702,119988581118641326698717193),(703,131954348261448),(704,6653244428708837631189820144926745),(707,9298118361792853803060),(710,1139531116677685405),(711,8080529676185585819798),(717,4612122919273994256444),(718,1135023664799686749),(720,80273342496888),(723,2040049),(724,106391301945795135186673756),(725,37783101291044112729448477),(726,309521583554067610045113630752),(727,72544367720448565200502934),(729,1868003),(731,15385147565158326566997),(732,12544258903614410760212),(736,864782947475030080),(737,1080982121021997108),(738,116556286296088),(739,65968618546274667738533336743011303429),(740,9445872508951066280124),(742,8560320682279046381620),(743,140753663172796),(748,1135032458745421929),(753,8855437067760310796460),(754,10268844169),(757,17181909193),(758,309519165702374330993159348249),(759,140753663148207),(760,140752387981484),(762,9798992004),(763,62642404842753699973472704771570204704),(764,386601978054487695099226113023435073650719),(765,136896043286552),(766,136347026006089),(768,16980582601),(769,309517654655852341340592898077),(770,12752142471),(771,56494056015493839417948360825565659140),(772,1711436585125765173),(773,96718677692073663508422681),(774,111225344864159682288812109),(777,1315106069726666773),(779,122406174444903459155132420),(781,563007134804385837),(782,940944446718664416743829970988),(783,13429788193594314162220),(784,13429788191944442740780),(786,72846230222468997331918900),(793,14429962375),(795,16980582452),(796,1135039063399170220),(797,138555176222816),(801,72845344589564887233036424),(805,131957436039342),(807,1085495064552153221),(808,299612925157333125248449970207),(812,83571004416057),(814,1711473419906539573),(815,16644833376),(817,20771641863222200124971800714707116064),(818,1409174),(820,309519165997544756919495245870),(821,1085495065156288648),(822,1026943868463816800),(824,9445818464107209818298),(825,87421241819256),(839,139103187992767),(842,132506252337342),(843,16845627542),(845,9445818459157327061168),(847,11363757331797856657428),(848,1711436585126076507),(849,1481753004465758268),(851,1535796199658586172),(853,5030592245946530131917172032848006),(855,90719508168756),(856,549709758609375084113002791032),(877,1157564208629350464),(878,1117018059967373385),(881,127554490122376),(882,12885893184),(883,37782068079683264107937804),(884,1044939029345517732),(888,1751936540138848260),(889,1153054011127627949),(890,1008923422640382048),(891,1787965337157812228),(892,14429986951),(893,1751958533056086060),(894,1823994134176776196),(895,1842008532686258180),(896,212523987742980980700956184073507477238047535863595024),(897,1878034033720860692),(898,1535796198114762781),(899,3514653),(900,11843318661460032880688),(901,14352044320389790793794),(902,36574175444404036694376480),(903,21763099804354644795244548),(904,1135024212408213609),(905,3318025),(908,15089778950056423038980),(909,3318031),(910,3481873),(911,240188175866946180767973294100),(913,118210453455007),(914,14967038124),(916,3449113),(918,3514649),(919,3547417),(920,227799103182078234648912281620),(921,262470492037476332793191841836),(922,3547421),(923,16980304065),(924,3547423),(926,3252517),(927,12953575596),(928,139103590424767),(929,1783483730447679532),(930,14942340130748496445506),(931,1819512527466643500),(932,37480722248663321169739820),(934,12986944723789791436832),(935,18611342099259593226771535723690819600),(936,8560320698775009263749),(937,4612100382582011887636),(940,3547445),(942,130857119236286),(948,3547457),(949,3252549),(950,14631420108),(951,1564844),(952,1153027619291390109),(953,3318109),(956,3023177),(957,3481929),(958,3514697),(961,7379382258550462029958),(962,14610298737421724516418),(967,11806776430441095692320),(969,229254349103124),(972,3514709),(976,11363757331797856657444),(979,262472003637517751443241058334),(986,3514721),(987,131951194325124),(989,32644834507269867032854596),(990,3449189),(991,3481957),(993,3383655),(1000,2535581005434293326926522182180889),(1003,3481969),(1010,1481739808446947348),(1022,1117012568181407864),(1026,62870636581019528467644549),(1033,262470492295739760873408970758),(1040,548888),(1042,1117015317564457080),(1044,186922681524277),(1045,1130509070056456244),(1058,96716463925153882997776413),(1060,999917328870719647),(1062,11946786966),(1070,309519165776233371479642120221),(1074,139102986444957),(1076,14647043593583743614985),(1078,122609975451678),(1087,36573843258877928788131872),(1091,140754468593854),(1092,689132665597231156),(1094,500954135271504590834185972977202096439313),(1096,1878069770868924493),(1097,1117003217701371920),(1098,11806208971939372064785),(1100,4612122903329531953181),(1102,70126147164364328548991125),(1103,693272114366997164340728242193),(1104,3136248264494130839572),(1105,16712007905),(1106,131404391637142),(1110,106390084321065883868069917),(1122,12751913012),(1123,131955824976004),(1127,12751806599),(1129,14362288230),(1130,132506050895924),(1131,15100485704),(1132,13577312602189103489072),(1133,13422764104),(1134,999917328065257639),(1135,1085485720649588893),(1137,1080989268317249641),(1145,16980385951),(1150,131949516365925),(1152,139103322169534),(1154,1878069771674361916),(1156,132504104444057),(1157,36573843403009610880581664),(1159,1153039715060154527),(1160,33852395074151213481426960),(1161,1153027619291373721),(1164,1139542662221324494),(1166,1116972980930379896),(1168,106389641527147772022104089),(1175,4612194980716322660381),(1192,12953116724),(1199,1139548705977974836),(1204,113945870567538933316886553),(1205,106114818867350),(1210,14610298723676822274079),(1215,16980361409),(1217,140754267390145),(1218,84627943571747291191779350),(1219,77380144830940266014048413),(1223,5132068674705623946038599567777845),(1224,8117535783463834329221),(1225,12617809972),(1226,103915527053364),(1227,563005484933226573),(1228,11007066164),(1229,12953239604),(1230,3416421),(1231,34156213174255431426113604),(1234,3416445),(1235,37783101264009320020279328),(1236,13134590746619634556964),(1237,4612172460519766851616),(1238,131957436039335),(1239,544759509646406076895413289100),(1240,139104395952301),(1241,1207024624592855044),(1242,11363757330148387692569),(1243,1135017065582633065),(1244,139104932954332),(1245,37783101241484723672686624),(1247,96718234826099057001496593),(1248,9150598490336890331256),(1249,940931148534558564588303261728),(1251,1010191112170186327141122588703),(1253,1932097572764778528),(1255,64987179143083960426365063),(1256,1153058957990305951),(1257,141295566651456),(1260,3416405),(1261,1589839394448777236),(1263,117661972095060),(1264,2892097),(1265,19647332235249631598247968),(1266,3449173),(1268,16070146774178369121008071511072837310449384081628081833631769),(1269,1008922878186553465),(1270,103363288014900),(1271,132506252222621),(1272,20771479608895619173578622454064160788),(1273,500954135271504611083693451522241779335200),(1274,16712081637),(1276,1126032412893462700),(1277,136905372770529),(1278,103364630306868),(1279,117110606028852),(1282,9150666049822886010953),(1283,1153027619291390105),(1285,122060220711059),(1286,12751913107),(1287,299612925157292575807024316436),(1290,3416373),(1293,18135953568264067204956180),(1294,12581062299976127127581),(1295,2924885),(1296,1531277205459083284),(1298,106115557081245),(1299,1026907584580100126),(1300,29319845709414273399390228),(1301,16980582632),(1302,9297843613625530097688),(1303,139104395911375),(1304,36573843258876829008003104),(1305,1531276106215890964),(1306,1139534415481462938),(1307,16912449657),(1308,309519165702374326594508857369),(1309,4612231007312170688537),(1310,138546787024920),(1312,37782326334113491791937556),(1313,53198639728292136364343429),(1314,1157562007659642944),(1315,13134824931601100218441),(1316,711652310518341665),(1317,3449161),(1318,257520848090832965900827885576),(1320,257520848090832965900962103304),(1321,140754468847838),(1322,1153027619291398301),(1323,30528956027997586176090129),(1324,8191322737215597158545),(1325,15089914069593136472110),(1326,4612122918174146920480),(1328,1153027620096696465),(1329,97868145918004),(1330,3023129),(1331,229254349103172),(1334,9445872489157440684189),(1335,1139534965237276850),(1336,1531277205324603421),(1337,37782916796576829731733536),(1339,139101174472878),(1343,9150431820312004722740),(1344,19647332235249631598215188),(1345,1531274456545533977),(1346,12987016787981905764384),(1348,16845750444),(1349,102762421323924269040902169),(1351,124807187562548),(1352,1531279404817883209),(1353,702645110458195989),(1354,37783101291044113199308873),(1355,37783101282028116576018457),(1356,37782326446708430479990809),(1357,563009333223923732),(1358,12986944727637813633041),(1359,4612122914324849532953),(1360,1153027620096704657),(1361,2150098845719631791801134525636612),(1363,8855464086055177527368),(1364,139104932839644),(1366,1080947481573662744),(1367,229256563695693),(1368,11806713380046446723104),(1369,3579051200252807127069),(1370,131948912115776),(1371,4612100396326712680473),(1373,29319661219442341544402964),(1374,7933032301282316247190),(1375,227806659411186194648897077268),(1376,194069977014292),(1377,34155733486841473699938324),(1378,99136086640987943144570948),(1381,4612194980717128228884),(1382,106115355779217),(1383,139104395968564),(1386,279807093712985204193264795680),(1387,7896071240446439505981),(1388,257522661590296898781246423072),(1390,141303955292272),(1392,10330793705214771929108),(1393,131956026753228),(1395,30528070422134866594439173),(1396,103366039478324),(1398,11363577186163292930073),(1400,2695449),(1401,71333560125763489279221905),(1402,900799097895395409),(1403,65968618528940484763213935737298903044),(1405,240188175866946180767973277704),(1407,864776896871931929),(1408,2793753),(1409,14429765779),(1410,12987070831176427577376),(1412,154487558414356),(1413,1531292599292960835),(1414,123314344747336099095494722),(1415,1121501866774675520),(1417,140754468847806),(1418,472918787079029052231194509337),(1419,37783101264017566357487648),(1420,137454927200415),(1421,84626873647068671813681157),(1422,1711436585125814325),(1423,62870636653085369849487502),(1424,2109568691251538389290972765929480),(1426,1387199398966394933),(1427,137454121820307),(1429,1927573629621936148),(1430,4868332964281059952614886513688712),(1432,3579051200252001648669),(1433,562996686424023069),(1435,136904297988120),(1436,186926976696405),(1437,4612122919271846371357),(1438,84626873647068122326442006),(1440,160950341060645181805954252820),(1441,96718677547953526690521113),(1442,1711436585461653564),(1444,959364588843016244),(1445,68725181423645),(1446,113260906135695),(1447,1531292598487195668),(1449,132506050896044),(1451,227806659411078104409348145160),(1455,131956697145449),(1457,62569032400989367489888392),(1458,76473782494107422701117597),(1459,1117010915222388856),(1460,15033376864),(1461,136905372770497),(1463,15975024496765919461384),(1464,562996686692261913),(1465,309519165702428384634584989728),(1466,2109568691251538281200733216997384),(1467,959348643239198748),(1471,12544222866020157857817),(1474,139104194666711),(1475,9445872513899338244253),(1476,12953469094),(1477,14429708340),(1479,138555176222792),(1481,1535760462040702996),(1482,959376132037197876),(1483,77380144817427818401366191),(1484,136894969708616),(1485,16980123808),(1486,9298185943824139460677),(1487,8191129075284660371601),(1490,16040476847),(1492,9445872513898734149806),(1493,137453853196399),(1494,9445602264931716276374),(1495,140754468847788),(1496,125904350126132),(1498,137454927200428),(1500,864795044049289269),(1501,11141300276),(1502,99136086640987943144554504),(1503,84628386370167902683971601),(1504,60453633577601448048566417),(1505,8264825944947502260245),(1506,137454256013490),(1508,5760432127447098322723087904333844),(1509,1153054010657718444),(1510,1134992874849968189),(1511,9298059818841827450941),(1512,5608481308422950846488),(1513,1265562078530797588),(1514,227806659411186194648897060872),(1515,1031444175731146949),(1519,123314603042287727034376258),(1520,671105071203450965),(1522,7121298999746992775313),(1523,107598235323370277720989717),(1524,37783101291044113534853193),(1527,12986944727088862855199),(1528,84627943571735746252578835),(1529,3579091739247865233428),(1531,77380587624848482993946744),(1532,139102650900639),(1534,19647332230746031970844692),(1535,139104395894989),(1536,62871559003799854209179781),(1538,911201249501394458749705191504),(1539,12987016787981905797152),(1540,869283249304879120),(1541,12987070831176964505632),(1542,106115489988768),(1543,12986944720490987782175),(1544,15680808885093716000848),(1546,11363577191111296720925),(1547,2453374650066725551208452731874227051252883464),(1548,309519165813126859626725679133),(1549,139104395698333),(1550,139104395968671),(1551,307042983687519092713074475052),(1552,900805695502098460),(1553,139104395968732),(1555,529902414494705247877689942041),(1557,9297861658260072210456),(1558,991299),(1559,1711436584052072507),(1560,309519165702428384634585186336),(1561,1004420927289032734),(1562,139104060407996),(1563,109959283810405),(1564,140754468659359),(1565,1135029716073283614),(1567,2150158270771006149771421596925961),(1568,36573843218329037118275592),(1569,138551283908638),(1570,990910129817288852),(1571,1878056575655550996),(1572,96718677547955176494858271),(1573,99135754568056224505602065),(1574,140753663410348),(1576,65968618546274667738533336743011336213),(1578,69218862224589580804358277),(1579,106390084249001693230407705),(1581,139104395993295),(1582,8855121764102300934165),(1583,72845418376549429549342860),(1590,999917329072046230),(1591,160950945671164970507236982804),(1592,9335169515514481582200),(1594,130856783429798),(1596,96717644530288698296041501),(1597,8052809881137044401664887366008850),(1599,14905446628856040955950),(1600,10067542068),(1602,1004420928631373854),(1603,14429864095),(1604,139104932954300),(1606,139103389237426),(1607,111225787599528250737033264),(1609,8855446076609772716231),(1610,12987070831177568526368),(1612,12987070831177568362525),(1613,1080950232232017972),(1615,999917328870326343),(1616,513182699754896265354874107342859243036680),(1617,240188780329855988082560630792),(1621,1153058959668265166),(1625,14647012049144898576388),(1626,139104395583647),(1627,120410953269398),(1628,139102583947366),(1630,12986944721041146249247),(1631,84626873552489231146950663),(1632,37782141979267693182967833),(1633,1153060608935444654),(1634,106692315812000538479468600),(1635,16644751480),(1637,14352044306644888551455),(1638,12986944728737324933137),(1641,5756068766866458976280),(1642,140752388079727),(1645,137453853048943),(1649,562996687027806228),(1651,562996686222499865),(1653,4612194980716792684564),(1655,237502900961340),(1656,7822284264151601283133),(1657,140750441808032),(1658,12987016787981905371153),(1660,37782916828106975731023932),(1663,4612122919271846379549),(1664,131957436039346),(1667,37782510954692559136620573),(1669,10469695516),(1670,88556251396616849887117316),(1671,1589824000480419869),(1673,111225344864159680946511889),(1674,81304430810679363213336642),(1675,2695489),(1676,111225344855152483302383633),(1677,34156139369260889183625233),(1679,279805582297411222430007156758),(1680,2400525),(1682,309514329667054482995764502548),(1683,14362574876),(1684,77380144799411770892738717),(1685,72845344589573134576918664),(1686,9335178527112722612397),(1687,8322211925),(1688,2031683),(1689,47834460495901),(1690,139104396026076),(1695,139103322210519),(1696,15301640279),(1697,15302574180),(1699,16913186940),(1700,12987016787981436035104),(1701,84628017358723585962909721),(1703,995412629462950021),(1704,1693419987324641333),(1710,12986944728737324982289),(1711,16108085391),(1712,37782658542155949306093600),(1713,1153027620230111281),(1716,1130524467044843668),(1719,16980492481),(1720,138001461330070),(1722,1135039055815188585),(1726,1013428127752831126),(1728,1080950780108546078),(1731,16980238529),(1732,117106042126360),(1734,8194885795656482901275589967519776),(1735,25692072022796618007052313),(1736,2515281262251981731506388558430236),(1739,111225344864159682557190192),(1740,3579078225700204052500),(1741,77380144830927622167199917),(1744,9335047910074916995096),(1745,1153060608667254963),(1746,954848886466486293),(1750,106390084249006641368277023),(1753,279808000370424893023302664236),(1755,1126036812013772990),(1758,5903665252851260653701),(1760,140754267414687),(1761,118210252030105),(1762,113263121064103),(1765,9224453022821874131097),(1767,8707908163812029923465),(1768,84627205701971148200394772),(1769,10201538584),(1770,139103322226845),(1773,9150287705672744869909),(1776,3023169),(1778,279807698175895012607363776544),(1779,12819341489),(1781,16107044951),(1782,84627500890423567606513681),(1783,13422485576),(1785,141303955112000),(1786,1139547059529613432),(1787,15089733919008555704326),(1788,1531270603892400133),(1793,75566719162973285623521430),(1795,15033172055),(1796,125357748330601),(1797,1116958685869711461),(1798,1117002666804650089),(1799,10201260056),(1802,1126031863137812667),(1803,96718234970215894479208465),(1804,16980582505),(1805,12138466567739165966416),(1806,762659319474267696775185989636),(1808,34155733495837677100400657),(1809,96718234826097957221539872),(1810,12544939030730221723668),(1811,9335169517714511872120),(1812,111225344864161882050142255),(1813,702645111599308821),(1816,131954818097257),(1822,66498779238544706290983045),(1823,1116998264529788953),(1824,36573843402994766265679897),(1828,1315106069726666765),(1829,9150485859658302169097),(1830,2150116177182228783602249391816713),(1833,702645111599407137),(1834,7674566190327676338225),(1835,5756068777312087449624),(1836,1026926276277772352),(1837,1080949680596918300),(1838,900825486711398464),(1840,900803496478842904),(1841,1080969471806218304),(1842,131957435981998),(1846,14363033684),(1855,7822320286348798533641),(1856,257520848090801439051752808456),(1860,136903425425432),(1861,136903425990740),(1864,500914421643819640010504582637496452988972),(1866,9445746381771072979101),(1869,1139547611030077614),(1870,99135754595081671299113028),(1874,633898146086069234766967914630),(1875,114912388505734),(1876,12986944727638283509791),(1878,96718234826097957221376017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722122 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18655e858f0ed9 0x166172805913d5 0x1b9203ac4911d51 0xe8a02ccb6900b2) (w 0x1a4c3658dd5170e 0x1a1427f88d281ab 0x4cc34b410980b2 0x11fc2d841339b96)) (q (w 0x1b2c48c8b850ab2 0x18c41af413d8b06 0x23cc156837700fe 0x1b2c34989191202) (w 0x1a144bd84ad050a 0x27643f5876900b2 0x42422d868d0fc2 0x10da03fc48d1c62))) (q (q (w 0x1fc342883701ea 0x42422d868d0fc2 0x389203fc6e51c62 0x25ec25686cb1c56) (w 0x1a343f089d90d0a 0x38c42c183390cb2 0x42603f8059091a 0x2a8a0b1c07f0671)) (q (w 0x326a0c7c2b300c6 0x1a144b3423f820e 0x241411f81c3050b 0x13a4718868d0fc2) (w 0x8140fa8800847f 0x2dc411f83708543 0x1344b3423f9ba6 0x1a343f086850962)))) (q (q (q (w 0xc1a156c3371c62 0x12c464d896d148e 0x2674156885f020e 0xcdc718868d0fc2) (w 0x58c32c823f068e 0x1fe246810900fe 0x4260838c9b0385 0xb9446d807f0dc9)) (q (w 0xddc422887a80ff 0x12b448088f310b2 0x1fac3b4868512f6 0x152a0b1c31b0d1a) (w 0x18a43b6423f98b6 0x58e0b18058855b 0x38244db823f0501 0x58c02c807f0daa))) (q (q (w 0x152c3594163891a 0x8fe36a8a2f0c56 0x1db4133832d1469 0x28bc024823f0c8e) (w 0x1872024c901170a 0x25a434642218442 0x58c27f8dd30636 0xfbc1e9416380b2)) (q (w 0x1fc02c8163047f 0x2b3c51b4163891a 0x58c03f80590b06 0xd7e27f80588673) (w 0xa321b5c0ad0ed9 0x1a643b6862d0136 0x1a545e586c10662 0xddc1b385830daa))))) (q (q (q (q (w 0xb2c5b8887f10b2 0x8bc07f85f48137 0x26c19b8bcd060e 0xf4c1988685106e) (w 0x1fc02c8107004e 0x196419c869d02c6 0x1fc02c823f06be 0x1a64266817680b3)) (q (w 0xb9402c848c80ff 0xa8c6e140598dca 0x361c6b783890c96 0x26e02c868512f6) (w 0x4ec12280711b79 0x80408586f9025a 0x2d2c342885902c7 0x26e02c809b0216))) (q (q (w 0x1a4c6c3836505b1 0x207a0bbc3890d9a 0x146a100c84117f2 0x5ea04dc68b0136) (w 0xc1c1298c9b058e 0x8a44f6823d0bfe 0x170c5c484b10282 0x1a2c17081611336)) (q (w 0x149c4bd417b8df2 0x164117c6d70d0a 0xa0c129423f8136 0x15ac75242458cca) (w 0x1be409d81cf1a0e 0x42c43d88590712 0x1b5c16a8913140e 0x8fc02c809b0d0a)))) (q (q (q (w 0x149c420410b96d2 0x17bc512423f8dae 0x2074141c3890b9e 0xcdc16e428d8dae) (w 0x1a1441b85cf063a 0x5840dc43398dae 0x8bc36b83390373 0x2da402c809b0216)) (q (w 0x1a14018897a8137 0x1a140a988588217 0x5ea085c10b1696 0x1b6408581930af2) (w 0xa32085c0590136 0x1220bdc23f1696 0x11bc006404981b2 0x2d2c1c48009001e))) (q (q (w 0x1fac3f0872f041e 0x1b640bd831d0d1a 0x2d4c1f7825b05aa 0x13fc08580490b06) (w 0x162004c0590136 0x2446d400d91aa 0x26c2c1810b001a 0x365c5448baa8013)) (q (w 0xeec15582c700d6 0x3e36b81b8801b 0x26246800905c9 0x28bc16d81b70ed9) (w 0x22024c6930d92 0x125465e40598a06 0xc0c2bb83ac8137 0x1d146c6837b06f2)))))) (q (q (q (q (q (w 0x1fac3b48d490136 0x2fbc3f089d91052 0x1d1a085c7e90f6a 0x3cc37e870f112a) (w 0x2fc4620826b0246 0x20f462e843f130a 0x1d6439787690216 0x1f844ec88290fd6)) (q (w 0x8c404c83350d1a 0x6de15b850a8217 0x1ffc0a381f104fd 0x3cc01d80688373) (w 0x26146c68c410e26 0x385c0dc81eb01ea 0x1cbc3b484e50462 0x1a343f089d90fd6))) (q (q (w 0x6e60f8881480d3 0x18f40a381b704fe 0x1a41bb86850d8a 0x164c34687e70fae) (w 0x4410589ce80d3 0x85c26d83d5006e 0xc0b9818905f2 0x3cc01d8187038e)) (q (w 0x310413f8d5f00b6 0x26141cd81471632 0x1a441e8c5d03d6 0x1394206869d0d26) (w 0x20a43f587590e5e 0x69434687e113b2 0x1bbc2bc40698b26 0x83c0348370841f)))) (q (q (q (w 0x10343458c150216 0x1a343f5875909ca 0x3cc659406988b6 0x26c6a48c410f0a) (w 0xffc43581d517de 0x276441487e90f6a 0x3d422d868d0fc2 0x273c008410b904e)) (q (w 0x61c0c480370b82 0x29c426d884b07aa 0xc06882f9042e 0x71c02d80f30076) (w 0x7246af89851882 0x1a74349827f1632 0x15e41cd81470dde 0x3d408581a50b26))) (q (q (w 0x1a2c03488f5104e 0x13941188009081a 0x20a43f587590e5e 0x116c34687e113b2) (w 0x3132008cb6900b2 0x1db4359858b0c56 0x306c3648a2f1b42 0x1d0a034c8410526)) (q (w 0x48c659870f112a 0x5e44fc40d197e2 0x26c42c584cd0a56 0x1a4c517852d0eda) (w 0x34444284d90526 0x2614620826b01e6 0x8c403480f5087e 0x1d64397876909ca))))) (q (q (q (q (w 0x276441486630fd6 0x342085c68d0fc2 0x9ac21f817981e6 0x207426488431882) (w 0x8c404c810b1526 0x20a4397876909ca 0x27643f58759182a 0x42e22d868d0fc2)) (q (w 0x3872034c1cb00d1 0x12451b418987c6 0x1a343f08069153e 0x307451b406988b6) (w 0x164c034881d153e 0x1d642068c150216 0x1b9422d868d0fd6 0x164004801116d2))) (q (q (w 0x14dc01081888023 0x342010c4d909b6 0x1cbc4c2815f002a 0x9cc010879b0ed2) (w 0x17744868aed05ee 0x13a421f80f503d6 0x37e41e4402191fa 0x26140af8bf10246)) (q (w 0x843ab872d0f32 0x8607a81eb11fa 0x2d9461a864901f1 0x2c642c6818d0316) (w 0x1362034c6930b26 0x14ec0c187350f36 0x5ac0348e5b0682 0x9fc58c8d5f038e)))) (q (q (q (w 0x36042c9839b028e 0x2a7c6ba86930042 0x2ab45af81eb01ea 0x154c2e4402188b6) (w 0xa4c60d876d0b16 0x5e2068c6c9145e 0x3d4135843f1052 0x25ec068885881f3)) (q (w 0x5ae3428c150217 0x1e643428a710215 0x374c54f816b0eae 0x1394118845b0042) (w 0x10340088b690dca 0x2427d80590012 0x8627d80088023 0x962008c01105c9))) (q (q (w 0x44246410b8522 0x2ba411e83568023 0x21343b788c7061e 0xc1a0b5c2e10446) (w 0x17c419b83311672 0x14e42cf856b0bee 0x1ed43f089d91616 0x1a3401382e10fd2)) (q (w 0x25ec37785030cb2 0x1934342895b02d6 0x5e600880090d16 0x16cc3b682e114dd) (w 0x28bc3648299025e 0x626198866a825f 0x32545f7846b13d1 0x1da455787b51892))))))) (q (q (q (q (q (q (w 0x242c3f587e10fd2 0x196443d85390d1a 0x2e2c013897b106e 0x25dc486812f0a06) (w 0x10340bc868512b6 0x1a1c11880110012 0x5e6010848d0dca 0x12c4374823d1329)) (q (w 0x62e170854d0456 0x2d7a0bcc1790919 0x27c2084c64d0212 0x14ec0b58d75179a) (w 0x19640848e5b1c56 0x256c4b98059155a 0x4432685dd1cc6 0x140c6e9410982f2))) (q (q (w 0x265c4f4418d8012 0x11ac2db87611892 0x33142d68bef1b5a 0x14e4342890d12ce) (w 0x8c4513866d0bb2 0x4bc5c580270316 0x42427484e5081a 0xc7c004801102f2)) (q (w 0x2f246e841cb831a 0x1da4397873518f2 0x38ac43d853919de 0x1a144ad8859179a) (w 0x72c06d8b8b146e 0x13a4097814d063e 0x240088109031a 0x128c05d84d48397)))) (q (q (q (w 0x302c2ba81ab0896 0x5c40a587af192a 0x33bc39787350306 0x2bfc19b80e30dce) (w 0x12c40e1886b1096 0x14e41158b8b0316 0x23c447588f91cb2 0x13a409781cb11c2)) (q (w 0x242068109031a 0x123401081790022 0xc346f382488023 0x4600882e48043) (w 0x1afc03582a30039 0x1b3434987411986 0x22140ea88408213 0x64c5c3876c825f))) (q (q (w 0x2fe3668693017e 0x1a6454480af15c5 0x5e6565897a815f 0x20540c5c2d317c9) (w 0x14e416e8cf5066e 0x1fa43da868512f6 0x15fc6e9831d0d1a 0x720c6c0bf0712)) (q (w 0xb4c040818b0832 0x10340c68b68803b 0x204108418d8a06 0x140c5fc8b9b0212) (w 0x16743c941098a9a 0x72e18e868d0fc2 0x72c42a8b4b12c9 0x63454981091856))))) (q (q (q (q (w 0x63600480110a06 0x14e40e5cac119e9 0x2fc00e8d75102a 0x10342bf85dd0712) (w 0x15342818aad01ea 0x396c5998d74803b 0x256c18e801d0212 0x140c0c685dd155a)) (q (w 0x2420680110afe 0x1a140bc8966803b 0x2da40bb8dd301ea 0x361c21a82d8817f) (w 0x4261c486cd0d26 0x2764084859d09b1 0x1a343f587e10eb2 0x2a4c5af8dd3063a))) (q (q (w 0x7402c80bf16d2 0x44004840d0afe 0x199200ec00909f6 0x742464059858e) (w 0x28dc6758284803b 0x4345b480e30b3a 0x170c2588229060e 0x10342bf816102d6)) (q (w 0x13ec008801d0012 0x584258401d8012 0x7600e848c817f 0x3a520bcc7590211) (w 0x63610383c300d6 0x94a00ec01d05c9 0x2d4c11386271b9e 0x129c34d876d0b16)))) (q (q (q (w 0x83e36b826105aa 0xb442138d9b0ed9 0x8be36b84a7071e 0x20c096813b0489) (w 0xa6c16a826102f6 0x74004864d073e 0x119433a40838022 0x84425e80810192)) (q (w 0x129c117820f016a 0x20636b826105aa 0x2894041814d091a 0x173c2f783c301b2) (w 0xb5400483890aae 0x235c008801d0dae 0x20e1728009081a 0x20c206864d02c9))) (q (q (w 0x260048011003a 0x20b2008cbab0ca5 0xc0200ec83d0bd2 0xb24067408385c6) (w 0x184a06cc1f10126 0x1cf417a82f7168a 0x74c0dd887f12ea 0x1d643b485e90686)) (q (w 0x8543f089a50fd6 0x22945da412d863a 0x23720b2c25b0732 0xc5418886c51cca) (w 0x336c329416582ca 0x5ee349860f0c62 0x107c65b84210199 0x231c03c8a4283a7)))))) (q (q (q (q (q (w 0x1b145668d5f03a6 0x80c1c486991c2a 0x83e5a68c7483a7 0x8be1c480c71abe) (w 0x1bc0fe84211415 0x12cc117406f80f2 0x80c0e9876d012a 0x1a04049896a80f3)) (q (w 0xe242448241018e 0x12a421c842f0406 0x357c0578bb483a7 0x23460080c7059a) (w 0x10bc25481d3118e 0x1be101806f00f2 0x209a03cc67b02c9 0x16ba057cc3303aa))) (q (q (w 0x14f4603406980d2 0x1d34607874483a7 0x4ec46241fd97de 0x1b0434c876c845f) (w 0x8fe2c186d50d2a 0x9061bc81fd0e8d 0x1582122c33d0d49 0x119c399427386f2)) (q (w 0xd640a2819c850b 0x157c34984c7073a 0x431e860c828b 0x1a741bb81a70d8a) (w 0x62b5851f0d26 0x32cc278844f0f09 0x19415d419d823a 0xe441648b1e834f)))) (q (q (q (w 0x1b0435e80ad08fe 0x1dc3db40ad9956 0x327c223429380da 0x6040878d91118e) (w 0x139411884c709a6 0x2427c8dd28533 0xaee27c80088537 0x6746c6861702b1)) (q (w 0x328402f80630002 0x1c34542849b0a3e 0x1da400484c70796 0x1f5c3be87eb0e5e) (w 0x1ed40f5809b0fce 0x2012000c68d0fd2 0xa4c463860f032e 0x192450584f1096e))) (q (q (w 0x18f434984c70906 0x25414e80c8832f 0xf44571864b0526 0x236a0cbcd5f032e) (w 0x5ac27282310002 0x61c08a40019c62 0x202c0f8884e822b 0x45462283d5158a)) (q (w 0x120c2ad86ab065e 0x2c6470183f300a2 0xcd41cd81471092 0x131c345888d0002) (w 0x1ed43be87eb0eb2 0x1a343f387d70fd2 0x5ac00486931c62 0xa6c15d865909d2))))) (q (q (q (q (w 0x8c40968a368003 0x45646d833509ca 0x2ddc2c385410351 0x41c2f88a6301c6) (w 0x8c4004811505c2 0x13a434687eb09ca 0x1a2c00086ef0af2 0xa6c71882bb0cb2)) (q (w 0x15ac38688da8003 0x196400084e903d6 0xf02000c29b0576 0x45b44115823e) (w 0x13d400440018dca 0x6a651d837082d7 0x600484f50001 0x28bc611854f0ed9))) (q (q (w 0x5cc27542bb97fe 0x25403680770336 0x66e16b8d2b0aba 0xd1c64c85410bed) (w 0x13c2168c7e90f6a 0x31d2029cdc500a6 0xb6e51282d9847a 0x15418842dd86fe)) (q (w 0xb8e24186c50cf6 0xb1c035873f0bc5 0x58457485c285cb 0x13cc00042f585c2) (w 0x80c59643018012 0x74c073848a8607 0x283c128809b02ba 0x56c3f487b503aa)))) (q (q (q (w 0xc7434687eb0e5e 0x3284031819c82b7 0x7540ad8251150a 0x1ed43be8009098e) (w 0x126c18e868d0fd2 0xc0c1bf820e833b 0x206c431805b0406 0x126c5df8b3d02ba)) (q (w 0x25944bd8885025e 0x1f5c3f5872f029a 0x38c418e868d0fce 0x2da20e9c97f0712) (w 0x13941188e3102b6 0x303414982dc82b7 0x2efc4218c091002 0x21dc43d849b1476))) (q (q (w 0x47469881d302b6 0xb9420386ab1092 0x24263868b07a2 0x1f5c3f5872f029a) (w 0xa6c18e868d0fce 0xc0437c83891c62 0x74e0468b6282b7 0x83e180897f146d)) (q (w 0x2004169829303a5 0x13c43db811d177e 0xf2c0ce88431416 0x242638a3b05c6) (w 0xc7434687eb0e5e 0x1be41c48e310536 0x119c27282310602 0xc420adc20f02b6)))))))) (q (q (q (q (q (q (q (w 0x56c5b4407980f2 0xc041c48079028e 0x5745828c3e82b7 0x7540738251181e) (w 0x25844c58881141e 0x1fac397815b122e 0xc7434687e90f6a 0x8c44bf8e310536)) (q (w 0x1e40a3811d09ca 0x31520adc3010712 0x56c46d419d845a 0xc0417a800909e6) (w 0x94a0adc00909ea 0x74e03e854d045a 0x20d2107c1e505a1 0x20b441e88411862))) (q (q (w 0xc6c107429b9066 0x71c005817c841f 0x2e0288055080e 0x28ec6108a2515e5) (w 0x191427c84c31cc2 0x89c379866f07d2 0x1c442ea8e090c4e 0xb5400486f50576)) (q (w 0x56c5a9825b0dae 0x5f608783ec80ab 0x240ad82bb146d 0xa441398334838f) (w 0xc6c0dd8a3110fe 0x1f844d287eb0ed2 0x1fa43da8b050686 0x236c27282311aa2)))) (q (q (q (w 0x2427c8099185a 0xd841de42d1838e 0xb5436b8b530712 0x1a14477885905bb) (w 0xb44171cdd31476 0x2427c815b038e 0x9c40dc42d196d2 0x1a14495883710b2)) (q (w 0x182400f82210b76 0x6ec12c87a10d3e 0xa443b48759134a 0x28c443f87eb0fc2) (w 0xc6c1a18d51041e 0x193417181c9034a 0x139411884f902b6 0x1440e2868b1a62))) (q (q (w 0xe6c00484c71092 0xb445b481c7028e 0x71e36b8cf28373 0x6e600484f50371) (w 0x19141738dc5062d 0x2a22107cbb513f2 0x83e1078d71047a 0x1d7418b86451b89)) (q (w 0x189c11385cb0cfe 0x353a138c4f1041e 0x8b41f68751076a 0x50450d80e309d6) (w 0x131c138811d0292 0x7c4d282208293 0x278c54082690ec2 0x5241bb876f0c16))))) (q (q (q (q (w 0x28ec1a181eb1842 0x1547308e5d08b6 0x1bd40b58c371c12 0x56c15d864d0e22) (w 0x6e42ea800909f2 0x32045ca84f0803f 0x44c0eb4055898e 0x41c02a81410bea)) (q (w 0x7e004801f05c2 0x7a02ac0770191 0x1e200fc00909e6 0x23643d34149828e) (w 0x212446f800a82b7 0x260c34c8b5304ba 0x1b5c1c486c30c8a 0x2ffc39b800082d7))) (q (q (w 0x162c3b685830012 0x3112000c01f0b22 0x451b41b997ae 0x7c2c18b688003) (w 0x26941e285be83af 0x126c2d187af133a 0x8f458142218c22 0x2540c589af144a)) (q (w 0x7240ec87ff04e3 0x88438642d1903e 0x4040dc883505a2 0x1db42c9856b0aa2) (w 0x1be400f85910b16 0xe2427c801d107a 0x103400480010602 0x7459d881c803b)))) (q (q (q (w 0x15ac00484f9103e 0x76000801f0b26 0x2400e84f91065 0x158200ec01f0b06) (w 0x1da44d287b50376 0x1f843f4837b06f2 0xd0c6a886510fd6 0x26bc5a68b028443)) (q (w 0xb4c04a82030196 0x33342d18817091e 0x238c34687e90f6a 0x217c2a881010372) (w 0x1db42c9856b0e1a 0x7c20685910b16 0x9c2168c6f90012 0x210c40085510202))) (q (q (w 0xb440e481e903aa 0x28ec18086f90712 0x162c3b685930012 0xc74000801f0b22) (w 0x28342754271803a 0x40462242d1918e 0x26d442a41018aa2 0x1d6416883eb0202)) (q (w 0x23ac3f586f90712 0x21dc4b0812d042a 0x2400e831d04e2 0x162c3b685930b06) (w 0x8c4000801f0b22 0x264110401d89ca 0x13e422d88271cc2 0x110c2c985830012)))))) (q (q (q (q (q (w 0x7c2c8858b0eda 0x13941188001081a 0x13e440f412d9042 0x7c2c98009025a) (w 0x6ec1bd8910825b 0x8843288a311892 0x26943f587690686 0x1d3a10ac68d0fc2)) (q (w 0x168c05c82910922 0x2647208a310376 0x160c4368c330686 0x162c3b684430b26) (w 0x139411880010b22 0x1da40a6801d0c9a 0x33343f089a50fd6 0xc7434687e90f6a))) (q (q (w 0x886096801f0ad6 0x5740738123029d 0x21a20a7c1d502be 0x1e140a7806315ee) (w 0x303c128821511c2 0x1fa439787b5199a 0x75418e868d0fd6 0x1d9c0dd861c842b)) (q (w 0x1f1c393872d134a 0x303c209870b029e 0x2e42f3831d0b46 0x10420a7c1d50686) (w 0x31240dd8b1d06f6 0x1ebc3b489a50c16 0x53c0ea831d0f72 0x17844868e5d0bce)))) (q (q (q (w 0x10343b68443042a 0x178443d414f8c9a 0x15ac096814f0442 0x7c2c8858b0b26) (w 0x7427282310002 0x33fc146412d83ae 0x17bc0e48a250352 0x13e40e383bd03ae)) (q (w 0x4b41c482d50dae 0x7c2b58009003a 0x44c2fa40018002 0x23142f781410a66) (w 0x16cc28886b90d6a 0x131c1808625020e 0x7c2c8858b0eda 0xbd200ec0090002))) (q (q (w 0x74007801d0002 0x2427a88db0002 0x3e1c386328003 0x7c4695836b0199) (w 0x74257876c803b 0x29da00fc2d71a56 0xe1c6e183bb047a 0x20fc2768aa8819b)) (q (w 0x18d4412412d8276 0x1a4c74d8c3502ca 0x10920a7c66504b6 0x120407d817f0866) (w 0x3140d1819f019e 0x20640ff80930bca 0x31612e82ab056e 0x126c3d787d313e5))))) (q (q (q (q (w 0x26745f38c4681f7 0x220c0ed80c501f6 0x25bc1cd883f07b6 0xdb4696814f05fe) (w 0x1664349812d0cca 0xbfa0b2c3190a5a 0x594332898906da 0x59618c852d025a)) (q (w 0x26340bfc5051081 0x59629c831902ca 0x1ed45de803d0cb5 0x1d9c0338a4b0fae) (w 0xf6c50a87630eca 0x3144b780fb0756 0xdb417f8d2d107e 0x1a4c2cc812d0cca))) (q (q (w 0x76c0d288210936 0x53c1cd83771106 0x4b4332836d05fe 0x328c2be81b4807b) (w 0xabc2bb87430aea 0x7ac24d85370a5e 0xbfc1b6872480cf 0x1ed409540c59552)) (q (w 0x3ee3b187670e52 0x3ec1d5833f00cd 0x4ae062851a80cf 0x4b6332836d029d) (w 0x3d407d826b0481 0x1c9c50a837b03d6 0x2614450872f0f72 0x4aa07dc1eb01ea)))) (q (q (q (w 0x134c2cc803d029a 0x13b4096403d8a5a 0x26240a7caa90d1e 0x19a01ec52d007a) (w 0x19e07a81eb17fa 0x59427282310079 0x30ec0a48884807b 0x9a4551419f9886)) (q (w 0xb4408e80130cca 0x19c1bb80fb0c66 0x247c4c5819f02fe 0x14e40b2803d131a) (w 0x103401ec4e50462 0x1a4c0f88e0280cf 0x3ee1cd81470b26 0x206470b8de1036d))) (q (q (w 0x164c58c863d01f6 0x4ac28088830d26 0x53c499412b8b32 0x276407c8984829f) (w 0x1ebc3b4872f0eb2 0x3d42d18ca30f72 0x3cc0af416583d6 0x1d8c65989d90e52)) (q (w 0x15dc6c684e30ec2 0x7ac5fe87450f0a 0x12540b2417f81ea 0x134c095817f0aea) (w 0x140448d84e50462 0x192a095c14d029e 0x10fc1358259051e 0x1e9c3b4875908ce))))))) (q (q (q (q (q (q (w 0x12840db8de50fba 0x1b1440c863d056e 0x8c4441859301f6 0x1404349891b09ca) (w 0xddc0f580f5029e 0x86417d41a38256 0x2d043b08cb3142a 0x15dc3998a5b075a)) (q (w 0x3d424a8bdf0f0a 0x296c5a041a983d6 0x15d40d78b0d0aee 0xdec0dac1a902ca) (w 0x7ac09581a306f2 0x8c429b852f01ea 0x53c280891b09ca 0x20fc71f852d00ce))) (q (q (w 0x14b40a785010a06 0x20fa095c067073e 0x68e280814f8a06 0x4ac49885011311) (w 0xe44058406780ce 0x33a058c08d0126 0x12cc04a87691562 0x224c40c87b903e2)) (q (w 0x59204ace210b46 0x1d6413540cf8aea 0x7c400f412b8ed2 0x37b40af881900b6) (w 0x2c3452d8a8082cb 0x19e0688066836f 0x14b40338d350db9 0x6ec02489328377)))) (q (q (q (w 0x262470680668377 0x16e43a441d78376 0x174001827905f2 0x57c00c80c10cae) (w 0x2764394871d0fae 0x1d843b18765142a 0xadc70b847709c6 0x1ff440c863d012a)) (q (w 0x164c2c680fb1632 0x119c24a80cf1106 0x3d418c81b717fa 0x14dc34e84e50346) (w 0x262448d898100ce 0x1a4c0eb840d0376 0x14bc1bc81b48033 0x17618c80f50a6e))) (q (q (w 0x175c4b7806904fd 0x1a4c58c898912f2 0x1a644181470b26 0x641bb81a300ba) (w 0x262448d898100ce 0x660eb840d0376 0x1cec441811f0de1 0x246c4b78e1d16ca)) (q (w 0xec705831901ea 0x2764394815f01e6 0x138c3b08763142a 0xc6407a86930756) (w 0xdec034405d8346 0xa3c157805d06ee 0x2624033852d0032 0x53a00cc1d70376))))) (q (q (q (q (w 0x38640eb801903d6 0x2ffc412401980ce 0x127460b405d9846 0x19e49988191c96) (w 0x644a2852d00b9 0x332c52d8e2280d3 0x1ee43b48d8d06f6 0x1de468940958136)) (q (w 0xfcc35888190b02 0x2c640a388490c7a 0x164c4998693098e 0x220c1a88ae307f6) (w 0x1e7c3d28773012a 0x7ac18c898909ea 0x25144c084f9107e 0x36442a485fd08ce))) (q (q (w 0x246c4c081810d3a 0x1a427a89331312 0x31b204ac019128a 0xfcc62283ed0812) (w 0x10a429684470532 0xe9c0bd898e8183 0x1dfc3be87690fb6 0xc6448d869d0182)) (q (w 0x1a4c4c484f9107e 0x110c41284f51266 0x31b418486c4819f 0x267c64683f30c7a) (w 0x131c4b785b30f76 0x1f6c00840f38d26 0x304067877d06ee 0x1a4c4c4891b0d3a)))) (q (q (q (w 0x209422884f51266 0x114441280f30886 0x126c04a8443089a 0x1a427a89891266) (w 0x251427c883f03d6 0x13d449985fd0032 0x1a44c48019128a 0x263c31a8664812b)) (q (w 0x4b2060c693074e 0xfec46380c106ee 0x13e441f831903d6 0x11fc0cb40c1928a) (w 0xabc05140cf89ea 0xeac01f81b30e36 0x33c36283771b1a 0x209457181451106))) (q (q (w 0x1da434989810182 0x1ecc3eb87b90e72 0x2624499849b0b46 0xc6427a8067016e) (w 0x251427c883f03d6 0x147428f85210bfa 0x13d449980950856 0x262400c89450a5a)) (q (w 0x1a6202803f80d2 0x126c273863d175d 0x140436389431246 0x15ac642836d03b6) (w 0x26e455482ff0c1e 0x13940f582b0812b 0x1a429680948147 0xfc27b8019007e)))))) (q (q (q (q (q (w 0x177c28089228183 0x30427b893d1286 0x6600c803f00d2 0x4ac4228aa302b1) (w 0x1ee403187690e5e 0x164c2d18ca31106 0x79448d89810ad6 0x272a01fc31901da)) (q (w 0xbdc50d8757035e 0x3b40f283411502 0x322034c49b0632 0x30d4219828b1926) (w 0xafc0058293000a 0x38541e886ab1772 0xe6c0a380510c96 0x21243498b190906))) (q (q (w 0x206401f80691106 0x13e407683190222 0x16641cf84e51b12 0x126c26388610682) (w 0x1744c484f51266 0x159c499400b928a 0x14ec005403f8bfa 0x2e00c852d10c2)) (q (w 0x26e4554858b0559 0x18d4193405d945e 0xbfc36382eb054e 0x1a620289b91552) (w 0x2c00c839f0a5a 0x662728d888017 0x1aec33840c1928a 0x286a067c3930d6e)))) (q (q (q (w 0x3ce18c8a811546 0x25d460789e10c15 0x3cc07386f70f0a 0xb9c1338ae704d2) (w 0x82c0648317014e 0x28342d0803900da 0x176c03382d7019e 0x117422a845f12de)) (q (w 0x246c4c08c450372 0xc640f5898d0686 0x20942b5893312f2 0x30fa033c5910b16) (w 0x1cb43da815f181e 0xbdc50d8757023e 0x13b44c8806701c6 0xd0c48d8981104a))) (q (q (w 0x24cc18c81eb131a 0x314463740679106 0x171c659406d8632 0x303c3c2806d023e) (w 0x1d8c3b387290f6a 0xc640f583430c16 0x83c233839680db 0x922053cc6d0d56)) (q (w 0x1b0436288dd0cce 0xa143fe40cf8d06 0x13bc06786990c36 0xa401a85db014e) (w 0x2644622896f0b66 0x2604002810f07da 0x24cc4bc84c71236 0x9343ac8b24800b))))) (q (q (q (q (w 0x1b1413986610f72 0x35c413482cb0d82 0x29c02b820f0096 0xde40028b6718da) (w 0x19c036837706f6 0x246c4c085991106 0x2514298853d0686 0xc640f5814d10c2)) (q (w 0x14e42a080c11266 0x16296800b131a 0x1e9c01c84670d55 0x2c6c66680e70006) (w 0x1cbc3d98165177e 0xf5420b877f0ef6 0x2064725849d188a 0x1440e2818703e2))) (q (q (w 0xe6c0a3884907e6 0x13940d283510b26 0x131c48d89810b32 0x24cc18c81eb029a) (w 0x2184298853d000a 0x14e42a080c1128a 0x13d4296800b131a 0x2c4c68539128a)) (q (w 0x12d43b58256800b 0xacc2bb897507ee 0x1da452587d7075a 0xde43dc87b10f66) (w 0x15ac66a835c8053 0x26c2d186690aee 0x25e401f8028806b 0xd44a2891b1302)))) (q (q (q (w 0x1b41bb837b06f2 0x126c1a1891b1302 0x6418c81eb1312 0x220a01ac9451266) (w 0x1bbc27a80350af2 0x14f42988945000a 0x16641cf898d0a72 0xa42d140058016)) (q (w 0x126c1a1831900da 0x32142e280298bbe 0x24f4298853d0ad6 0xd629c88ff127e) (w 0x15dc33487090689 0x1b42ba837b06f2 0x177c24d83190052 0x14c429e85c50053))) (q (q (w 0x14e447f893f127a 0x12e1cd81488073 0x248c01c8873006a 0x13dc29c89430146) (w 0x14040024035800a 0x177c01e4035806a 0x262c4bd859d126a 0x1427b8035128e)) (q (w 0x169c00285010016 0xfdc3c24005800a 0x2fc40af841510d2 0xc42005c7270eee) (w 0xd61c8826705ce 0x3a9433c80531ae1 0xe6c0a381910d82 0xde40d440398d9e))))))))) (q (q (q (q (q (q (q (q (w 0xf624a817f06f6 0x24e201cc5930071 0x14e00284f709fa 0x2aa417f82890e49) (w 0xe202bc52d1372 0x8ec2e940398a02 0x16c08e846d0dc6 0x5646f6843d08d2)) (q (w 0x1c9c3e2800b02be 0x249c15285db07b6 0x2644fa89590a02 0x2584230803910ee) (w 0x257431d85430a6a 0xc645e1895b120e 0x164c025400b9066 0x3ca033c64d0073))) (q (q (w 0x18cc16882690026 0x26e27686b70cca 0xddc129837d074d 0x199403c82c9044e) (w 0x8b415582528147 0x4744638b4100ee 0x444408809b0146 0xdbc3488501124e)) (q (w 0x21dc04c8a3912b2 0xc64005864d00ce 0x18ec1a188331786 0x241c4ae805300ae) (w 0x2e27e8505000a 0x258c029c4f31289 0x2b8202bc00b000a 0x161404e8d2b03ce)))) (q (q (q (w 0x206417e820505ae 0x20fc07a8319113e 0x227c57883ae80cf 0x282c14940998632) (w 0x296416480d91782 0x1b54694876c8137 0x4f204ec1f5039a 0x270404d40a383ea)) (q (w 0xc6449981111032 0x26240fa883f01ea 0x274051898d0686 0x14b427d858300fe) (w 0x14005896300ae 0x344132898c80ff 0x24cc40c889f0e4e 0x20fc18c84fb0262))) (q (q (w 0x81409e409b8b06 0x28141ed80991032 0x13ec06a893312de 0x26c4c4883f09ca) (w 0x14b4002896300ae 0x63c0af40998016 0x1c9c1d383ad02b2 0x260449984370ec2)) (q (w 0x20fc07a83191236 0x2644c684fb0686 0x220c0f3809b1312 0x258c296805700fe) (w 0x258c27f800b000a 0x251202bc0050016 0xd042798901162a 0x1514029407f8632))))) (q (q (q (q (w 0x77c03f898d0133 0x21840028963107e 0x251204dc00b00ae 0x26342a2809d89f2) (w 0x15c430809b1a7e 0x14b4002800b12c6 0x23ac29c88f8800b 0x3a9c063400b91ce)) (q (w 0xafc055405780a2 0x262c29c89428137 0x51c0f98bac8147 0x14e449e40a7870e) (w 0x28b441740ab92f6 0x2aa431782ea8183 0x31403440c79372 0x14b40ca8aa880d3))) (q (q (w 0x2a034c52d00d2 0x26b435f40c589ee 0x33e18883150cf6 0x15ac64281d51945) (w 0xfdc1fe840281ab 0xb545b5898681e7 0x1b4c2ce80fb88c2 0x1cac60886c28263)) (q (w 0x1e206ac15f01aa 0x2944590856b023a 0x139411880d501e6 0x4745b740d591fe) (w 0x16442d180cf0f72 0x2994329413d8ad6 0x1b0c08e863d02ae 0x106a09ec13d00f2)))) (q (q (q (w 0x4f417780f30d46 0x8c44918e7f01aa 0x203425088ff09ca 0x14c40ea85d70c22) (w 0x251c439893b0a7a 0xeba06ac0a30156 0x206c2eb80f38fca 0x14e45ce8971126a)) (q (w 0xe2428080d501ea 0x2ac2ce8383014e 0x1b4c10e81310146 0x302053c0c509ee) (w 0x1403480a709ee 0x249c13b83a480d3 0x256449c85011456 0x31c27b88550c1e))) (q (q (w 0x20cc43289b900ba 0x3cc4b0405d92b6 0x176c1c1881101f6 0x8744ac83db12b6) (w 0x151442a8501124e 0x18ec27b893901ea 0x23ac41986d300ba 0x176002852d00d2)) (q (w 0x174002873711ed 0x14ec432886080d3 0x23403b8484814f 0x1072060c1f31c7a) (w 0x392c74040c583e6 0x1602063c9331032 0x11d42388a051c36 0x13d406087a71266)))))) (q (q (q (q (q (w 0x246c4c084e5034a 0x4206ac17d1312 0xf543958d690fae 0xb62008c1d1177e) (w 0x38f40468a250aaa 0x2064079c20305a6 0x43c41f83890022 0x220c0be896f0c22)) (q (w 0x267417881568023 0x3ee3ee87d30e5e 0x35a41dc802f0341 0x1b1436183230d32) (w 0x194c15a863d1b66 0x43c00380fb191e 0x25bc48d89790c22 0xb6a017c38902fa))) (q (q (w 0xe24329800d0c7a 0x2064725802f01f6 0x10340be896f0c22 0x2814008838901e6) (w 0x360be8989107e 0x18f41ea8d690d89 0x392c0f484e7149a 0xe3c06080d51032)) (q (w 0x262424d810f0b26 0x5f427a8933140a 0x1e14659800c8023 0x246c4c0856b0aea) (w 0x13d4499849b0026 0x20fc44181d51312 0xae405b80c6801b 0x1bec399874b08e6)))) (q (q (q (w 0x1824647829504da 0x1ebc3d989a50fae 0x75400684e70b46 0x1447b80111106) (w 0x14f441f891b1302 0x126c4b786110a62 0x13d44998a051312 0x25142a0886102fa)) (q (w 0x258c034898d0a72 0xb42006c52d00ba 0x34008c6f90712 0x3602e800511ee) (w 0x2092017c3610b9d 0x150443082dd1322 0x1a44c68539128a 0x23dc006852d12c6))) (q (q (w 0xba060c05d000a 0x2d9c332402f8dae 0x2184060802f018f 0x258c034898d0a82) (w 0x17400288f7001a 0xbe1ee833a801b 0xc44c6809910c1 0x176006800511ee)) (q (w 0x3400288f702a6 0x344f7805c80d3 0x176034800511ee 0x1a652a82c70e7d) (w 0x3600684fd00b9 0x251202eccd3105d 0x29c04e40999b12 0x23dc4b1852d131a))))) (q (q (q (q (w 0x262002c00d000a 0x13944b180050a72 0x3427f800d029a 0x94a002c00d0a0a) (w 0x1164064400d80fa 0x8440488da30526 0x357c151829d061e 0x2e6c5fb8cc3000e)) (q (w 0x2fe40088d6f0712 0x2661cf869d13a6 0x13d4053cb171265 0x78400289450183) (w 0x345206ac9890696 0x6c0c1808b0a46 0x1cd424c84a104ea 0x3943738d070ea6))) (q (q (w 0x26341a580d519de 0x246c4c080050132 0x3b44b181e11312 0x30204cc83f10c2) (w 0x26341a581e1000a 0x218404c87370aca 0x2664c48963107e 0x51c163806b0069)) (q (w 0x5dc04c4035818a 0x4741f98c6c8183 0x24cc05b8bbf0b02 0x3163508e90816f) (w 0x55a06ac5910201 0x1e405b811d05de 0x392c62583d501aa 0x62c3978a4b1032)))) (q (q (q (w 0x2a1419b87b90f62 0x1be401f8933014e 0xd444181d50712 0x2de27a80051312) (w 0x206206acac31265 0x262407a806f0396 0x15ac5f9406f800a 0x251407a80d500de)) (q (w 0x7544c48005016e 0x3044c680351106 0xd64b1883f0132 0x1be1cf86db0a4d) (w 0x3204cc59302d5 0x99c112809904c2 0xba4173823d0b42 0xe1c39183150d02))) (q (q (w 0x3616a8147001e 0x168425c80b500a9 0xba414388250b22 0x3e18886651d4a) (w 0x6fc25c80910191 0x190c3fe4055904a 0x1a6414386450552 0x1544c18b530d86)) (q (w 0x8440078b6700ee 0x1be41c482c50102 0x3436b81c70b9e 0x3601a806f05aa) (w 0x2064725849d15f5 0x1b5c141400f9266 0x3932006c035001a 0x57c148832501a6))))))) (q (q (q (q (q (q (w 0x90c0c183ad0e3e 0x7ac1a080ed18f2 0x1ac41fd86ee806b 0x164c0f8857900c2) (w 0x220a02ac4d30736 0xec0318055022a 0x1c7c095815f023a 0xd443081eb001e)) (q (w 0x1da439787590e6a 0x262424d89210f72 0x258c47b8e3f1266 0x18600289811236) (w 0x574020803f04a9 0x2efc40c403f80be 0x6940a3800300aa 0x1064b1891b09ca))) (q (q (w 0xdec4ba8c7f1c45 0x1bdc6c680411106 0x3c4073803f0dfa 0xd443081eb00c2) (w 0x1da439787590e6a 0x262424d89210f72 0x258c47b8e3f1266 0xd600289811236)) (q (w 0x276401a8a831289 0x1449989210f5e 0xd64b188f71312 0x13d44a28b931505) (w 0x20fc002834101da 0x5c4ec8606807f 0x3645cf40178f5e 0x33d42d28819091e)))) (q (q (q (w 0x57c01d805b002e 0x51c2c98b09130a 0x246c00284e5034a 0x2fbc01e401781ea) (w 0xf60f58d490b4a 0x27644c280f902bd 0x1ebc3b4872f0eb2 0x220c01ec03d0f72)) (q (w 0x13d44a280f5002e 0xd4206803f10c2 0x246c4c080051312 0x3447b81eb1c7e) (w 0x1cc200bc963107e 0xaea001c00301a6 0x1ee44c6859f0ad6 0x14393872f0616))) (q (q (w 0x142728002806b 0x1d44e340039236 0x31e201fc59f0a7e 0x1ee43b4812b1546) (w 0xc08f86ff007e 0x37440af803b00c6 0x246c4c08005006a 0x23dc076834103d6)) (q (w 0x15ac0b340039c7e 0x7ac002859f1b1e 0x2a7c4c683411a1e 0x23dc4308003128a) (w 0x5c4b1883f001a 0x46c2d240039266 0x26943b387b90b3e 0xd6393872d0e5e))))) (q (q (q (q (w 0x1db409f80b118bd 0x7c400e819b00ee 0x296200ec2d706a2 0x15ac247888301b2) (w 0x182c2cf85a5035e 0x57c3b087af00b6 0xd0c007870302b2 0x1448d81eb006a)) (q (w 0x2064247801c801f 0x164c0028a9d0b4a 0x9144e1810a803b 0x1da44d2860b075a) (w 0x69400e87b90f5e 0xd0c0f58981000a 0x31ea00ec0d1131a 0x9440368785035e))) (q (q (w 0xd42cf8b0500ea 0x2a8c0ae403b83d6 0xeb44e1837b034e 0x1ebc3b489a50c16) (w 0x74441803b0f72 0x3c07180f101ce 0x3444c68343006a 0x38fc48d8981000a)) (q (w 0x19344b188f703d6 0x3444c6400f9266 0x3c4a28a9f003b 0x5c001896311ee) (w 0x1362001c83f001a 0x1427a89451726 0x3b447b83411c7e 0x2a7c024898c801f)))) (q (q (q (w 0x218447b84f5128a 0x20fc00b8003001e 0x13cc001c00d12c6 0x26346738860801b) (w 0x344a280030062 0xc47b8153107e 0x17441198638801f 0xa00bc54d03a6)) (q (w 0x1bb4022403189f6 0x55c5808a8a806b 0x2514237811d12de 0xe24279823f1d4a) (w 0x392c0ee85830df2 0x218407680351032 0x20fc002893313de 0x3c16a80030dda))) (q (q (w 0x3e00184fb11ee 0x20fc0ef807f0005 0x290201ac00f10c2 0xc943a1873d1c92) (w 0x6145a183a7055e 0x26ec38387610306 0xd44c68b2b0e06 0xc644c080050b6a)) (q (w 0x20fc07681df1312 0xd600788610682 0x2a2a01dc0530005 0xc64002803b1726) (w 0xd0441f80ed1266 0xd44b7800f10c2 0xc2ac8d3e806b 0x2a644a24035806a)))))) (q (q (q (q (q (w 0x2634279803f8632 0x3c0018005006a 0xb5c40c4035907e 0x1c9c255889f0cea) (w 0x251414082631c4e 0xc370862309e6 0x24cc41f800f0632 0xfa020c03508c6)) (q (w 0x104006c98d001a 0x21841a0883f000a 0x2874545403f801e 0xec41f89330632) (w 0x14430803f12de 0x1b84140403b801e 0x14006855909e6 0xd441f800f0006))) (q (q (w 0x2f4c033403f8076 0x13cc4a280f507b6 0x3c001883f000a 0xec01f896f001a) (w 0x20fc0078005006a 0x274001c0311266 0x7e402c80cc801b 0xc09d82091106)) (q (w 0x3647b8933001a 0x3e001814d0031 0x3c4a28b4b1319 0x140c006c00d10c2) (w 0x140c00140198006 0x169468789448063 0x53400284e51b12 0x218424d81e50006)))) (q (q (q (w 0x258c4c489330032 0x164c1cd80788033 0xc2818018806b 0x6427f80028033) (w 0x115c2f284c28033 0x34d4379822704a6 0xee36482cb08c6 0x307c01fc4911d39)) (q (w 0x6142de817108a6 0x1cd43bd87bf0306 0xf6c2ed879b0f2e 0x220c01d896f0166) (w 0x1a743648a2f1872 0x258c499864d1236 0xee09d866504d2 0x60c38a85230e15))) (q (q (w 0x127400d87350116 0x341c67784970922 0x263407286e70ea6 0x260433282690076) (w 0x7944bc83411236 0x3c499894501ee 0x64006813b12c6 0x13fc002800310c2)) (q (w 0x3600185030006 0x5cc27880510381 0xefa007c135099e 0x27c09440198702) (w 0x2ce201dc49b0aea 0x251400287af13b2 0xc2f2816909f2 0x340b188f68083))))) (q (q (q (q (w 0xe6c10640458006 0x1882024c00d0006 0x1f3415e8a2907ae 0x26fc52d82ed05de) (w 0x346c3dc87691c2e 0x1f5c2ef8d130c82 0x14e24d85a50f66 0x1e4096859118e1)) (q (w 0x340ff804080ab 0xddc02a40418006 0x2604002898d00a6 0x258c4c48979001a) (w 0xc09d866504d2 0x30bc200866880a7 0xec32080530686 0x10440c8d131a36))) (q (q (w 0x1ecc4d287d70276 0x16944a287af0f5a 0xc48d800509f2 0x262424d89790bbe) (w 0x12444181db1266 0xa01dc04512c6 0x10647b800d1212 0x163465a8a6d0ff9)) (q (w 0x15a022ca2f0d92 0x7c0588cb7014a 0x7e2c983950582 0x206424e81ed14b9) (w 0x1144c68343003e 0x164c1ca800f00e2 0x3400281ef026a 0x3e00180411266)))) (q (q (q (w 0x7e1a181db0a51 0x34ac65b84810ff9 0x17940ff8bc10126 0x1994165801f1032) (w 0x3c441801d0276 0x104499800d000a 0xc44b1803b0006 0x62001c00309fe)) (q (w 0x363b881f3058e 0xff4091805f16e9 0x660f080e4801f 0x4ac01a811510e5) (w 0x1da43ac810911ce 0x1ee408e805f00c6 0x23fc542871f15f6 0x764a1849b127e))) (q (q (w 0x7ac43989d111cd 0x1a4c363801d03aa 0x239c0ca8982803b 0x7e36386930632) (w 0x29140de401d803a 0x214419b834311ce 0x1ebc73f830b0e06 0xc624d8a8515f6)) (q (w 0xd64738a45059d 0x7ac4398c8510a2 0xc601881d503c2 0x75461882ed16e5) (w 0x15e410e88731276 0x251c0188319148a 0xdd200ec943003a 0x2fe4400884306ca)))))))) (q (q (q (q (w 0x201c0568afe8063 0x7ac01880af10d6 0x7240ea81e103d2 0x72018c6c70d26) (w 0xee00180051586 0x25b405981790f35 0x158a020c6c7043a 0x2ea4644844306b2)) (q (w 0x96c307861f1d36 0x1efc33287c90af6 0x5410d811d1966 0xaf40fb8bd50f2e) (w 0x22044b683db0166 0x10447a8c39043a 0x64c349869d003a 0x245c4bb80310d8e))) (q (q (w 0xc6439b88f4802b 0x14018803b002a 0x5600184fd09ee 0x30c0978be910f5) (w 0x724369890f043a 0x2bc025886a8077 0x7840f481eb0076 0x13dc00e8ac303aa)) (q (w 0xee00a80050006 0x243a020c9db1509 0x1644067404583f6 0x2afc08e83890742) (w 0xe0c42f40498da6 0x75402482ed0e02 0x205c0228881007e 0x1efc625857b07b2)))) (q (w 0x1e6c3cb87350ef6 0xf6c2ed80b3057a 0x262c369821d12da 0x25dc48b897d0ad2) (w 0x1400e80150076 0xac00309ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761401),(1,136353871233077),(2,118205553811509),(4,1736825),(5,9298167936027263213632),(6,1153027620096696477),(7,2109625638609076273486720625967111),(8,1080982121021997109),(10,39881201086834220619208293325604069396),(11,623994323798536166896672473221),(12,37782510914157413711192089),(15,626472923443728190764506062873),(16,860291443683680392),(17,139104932773974),(19,4362502177),(20,766332336755270813637879150343337116718851044698197581849),(21,1031422181739896884),(22,117658012811350),(23,99135754514016877603397637),(24,626472924366078942634945290265),(26,75263823580229935880110144),(28,16107888799),(30,84566322259475416631695568946613240225652135833051156),(32,309519165554831910198480994324),(33,124824173590529663033212935),(38,126035128889805807785943092),(39,4612194978516762591264),(40,13423403151),(46,7822122132365992763416),(52,1153027620298031261),(53,12953460911),(57,13490004103),(61,130307698565256),(62,13490004101),(65,103366643712052),(74,344407132413681594012750633679890181423169),(75,12013690932),(77,6457081089159628685448),(81,9298239993615932465245),(83,5030532795504688007743820351897632),(84,936843840987472005),(85,1135023661175808093),(86,633900866833277657541233582225),(92,4612122919274396745760),(95,15369510964),(98,34714767393885434938663010873536607646195183468588),(99,1117010916631675000),(109,1008892088639037473),(110,42041886231417047245242019286706946080),(111,15034138720),(112,968358592548855860),(116,12987070831176628543513),(117,103364361756724),(126,84122639949876),(127,86321663205428),(129,117107988783156),(130,37782510945682611908288544),(131,14429511732),(134,86321663090740),(136,279796514173050885457527865361),(137,117107988668468),(139,12885614656),(140,954848893111279669),(144,15089828501747556081668),(147,28412966823206172338888711),(153,1080985967098323097),(155,10268893316),(156,703187724824897537175839735820),(165,1878069770600488980),(168,139102516682909),(170,72543445239108800254869556),(173,500914421603254818385349629581941365145630),(176,12953559092),(186,125908376821812),(187,139104328622237),(196,1085495065156059188),(198,1153045212618539165),(204,1008889889078911009),(206,8449568138800999235717),(207,1135039061922119710),(216,152464114477142015958780081212701322723377),(225,15369142324),(241,12987016787981905403921),(254,8215247431306696700396243467370527),(256,7932969229994395156504),(261,1368199),(270,17181909221),(271,1315079681447600132),(273,16979959860),(274,11611185285),(276,11074052148),(277,15369281588),(279,118210251923508),(280,876630),(282,1031441424602669108),(283,96768030285959),(284,14362550358),(286,1433767),(291,15637815463),(292,96768164659336),(293,127555161342116),(295,127554490237064),(296,12987070831177366765599),(297,127555161325704),(300,3910993502291873857566),(303,13134644792563942072388),(304,16175145161),(307,12483674284),(310,1711436584655921197),(317,626472924366119513522418909340),(329,131951194415241),(333,41875550210098091536785721535666323480),(335,11745280052),(336,1013398437380734992),(339,633901773527633378908126281781),(344,136894969708568),(350,31133566511757490439618580),(352,16174760113),(356,11879686289),(357,16174686381),(362,16174817457),(368,1466420),(383,139104932823228),(386,97867541938228),(387,103365100077108),(389,15385147538217069944852),(404,5111711971772292256281481385705525),(405,1139534415010627648),(408,11611185204),(409,517249969199440316075822910370519823327278),(422,14020088508101261893661),(423,279803768465896889575868178452),(425,671110017394835484),(426,103916399468596),(427,139100905914420),(429,1121513967912255574),(436,83023128215684),(439,16712016101),(441,1139532215585316948),(448,106115691282591),(449,140750441652369),(450,125907034955828),(453,65976335400984),(454,3579091736499086163988),(466,881488572200653370440024850517),(472,90170222338100),(473,1745097),(475,1121518365959504032),(483,87421308928086),(486,1531271707766267929),(487,12544222867120810532889),(488,999917328602300563),(489,132506252402860),(492,13134644787616005333065),(498,4095636594410358423596),(499,70126147069782688925884552),(506,3579060206902842753046),(512,14020088499305101885472),(517,117661570228358),(534,15053020595190753755202),(536,277331515718263861816842534956),(541,107605171312670934074556420),(544,106114550235188),(546,16711688345),(561,16175145189),(573,9445818463005751959728),(574,140751515803838),(576,7637744768020833730696),(579,1080973871396167761),(582,1753209),(591,106115557081140),(593,2271892346101135253292025345753104),(594,34155733495837676966182929),(600,15369470004),(602,111225344855152483705151561),(610,16712016073),(613,117108659953811),(616,440751388853116100960460701748),(618,84630858139284993449574408),(619,16979255381),(622,27808430103906765410574356),(624,138555176222744),(627,279807698323500492044639010848),(658,4612122911575734722585),(675,1008923978503880729),(678,15638241481),(685,1139542661952872654),(699,2292174755704676234238833057022001),(701,13134568225872584286281),(704,6653244428708837631189820144926745),(717,4612122919273994256444),(718,1135023664799686749),(723,2040049),(724,106391301945795135186673756),(725,37783101291044112729448477),(729,1868003),(742,8560320682279046381620),(757,17181909193),(758,309519165702374330993159348249),(760,140752387981484),(762,9798992004),(764,386601978054487695099226113023435073650719),(765,136896043286552),(766,136347026006089),(768,16980582601),(769,309517654655852341340592898077),(770,12752142471),(772,1711436585125765173),(773,96718677692073663508422681),(795,16980582452),(797,138555176222816),(805,131957436039342),(807,1085495064552153221),(814,1711473419906539573),(815,16644833376),(818,1409174),(825,87421241819256),(851,1535796199658586172),(855,90719508168756),(883,37782068079683264107937804),(884,1044939029345517732),(888,1751936540138848260),(889,1153054011127627949),(893,1751958533056086060),(896,212523987742980980700956184073507477238047535863595024),(898,1535796198114762781),(899,3514653),(901,14352044320389790793794),(908,15089778950056423038980),(914,14967038124),(916,3449113),(919,3547417),(922,3547421),(923,16980304065),(926,3252517),(929,1783483730447679532),(937,4612100382582011887636),(948,3547457),(951,1564844),(952,1153027619291390109),(961,7379382258550462029958),(962,14610298737421724516418),(967,11806776430441095692320),(972,3514709),(979,262472003637517751443241058334),(990,3449189),(991,3481957),(993,3383655),(1000,2535581005434293326926522182180889),(1003,3481969),(1033,262470492295739760873408970758),(1040,548888),(1045,1130509070056456244),(1070,309519165776233371479642120221),(1076,14647043593583743614985),(1091,140754468593854),(1092,689132665597231156),(1096,1878069770868924493),(1097,1117003217701371920),(1100,4612122903329531953181),(1102,70126147164364328548991125),(1105,16712007905),(1110,106390084321065883868069917),(1122,12751913012),(1123,131955824976004),(1127,12751806599),(1159,1153039715060154527),(1166,1116972980930379896),(1168,106389641527147772022104089),(1175,4612194980716322660381),(1192,12953116724),(1199,1139548705977974836),(1217,140754267390145),(1225,12617809972),(1226,103915527053364),(1228,11007066164),(1229,12953239604),(1230,3416421),(1234,3416445),(1235,37783101264009320020279328),(1236,13134590746619634556964),(1237,4612172460519766851616),(1241,1207024624592855044),(1244,139104932954332),(1247,96718234826099057001496593),(1260,3416405),(1263,117661972095060),(1266,3449173),(1274,16712081637),(1277,136905372770529),(1278,103364630306868),(1279,117110606028852),(1293,18135953568264067204956180),(1295,2924885),(1296,1531277205459083284),(1298,106115557081245),(1301,16980582632),(1305,1531276106215890964),(1310,138546787024920),(1314,1157562007659642944),(1316,711652310518341665),(1321,140754468847838),(1323,30528956027997586176090129),(1328,1153027620096696465),(1331,229254349103172),(1337,37782916796576829731733536),(1339,139101174472878),(1343,9150431820312004722740),(1346,12987016787981905764384),(1348,16845750444),(1349,102762421323924269040902169),(1351,124807187562548),(1352,1531279404817883209),(1354,37783101291044113199308873),(1355,37783101282028116576018457),(1357,563009333223923732),(1359,4612122914324849532953),(1360,1153027620096704657),(1363,8855464086055177527368),(1364,139104932839644),(1369,3579051200252807127069),(1370,131948912115776),(1371,4612100396326712680473),(1373,29319661219442341544402964),(1386,279807093712985204193264795680),(1387,7896071240446439505981),(1388,257522661590296898781246423072),(1390,141303955292272),(1396,103366039478324),(1402,900799097895395409),(1410,12987070831176427577376),(1415,1121501866774675520),(1417,140754468847806),(1427,137454121820307),(1429,1927573629621936148),(1432,3579051200252001648669),(1433,562996686424023069),(1435,136904297988120),(1441,96718677547953526690521113),(1444,959364588843016244),(1447,1531292598487195668),(1451,227806659411078104409348145160),(1459,1117010915222388856),(1464,562996686692261913),(1465,309519165702428384634584989728),(1471,12544222866020157857817),(1476,12953469094),(1477,14429708340),(1479,138555176222792),(1483,77380144817427818401366191),(1484,136894969708616),(1486,9298185943824139460677),(1490,16040476847),(1496,125904350126132),(1501,11141300276),(1505,8264825944947502260245),(1506,137454256013490),(1510,1134992874849968189),(1511,9298059818841827450941),(1512,5608481308422950846488),(1519,123314603042287727034376258),(1520,671105071203450965),(1524,37783101291044113534853193),(1527,12986944727088862855199),(1538,911201249501394458749705191504),(1541,12987070831176964505632),(1548,309519165813126859626725679133),(1555,529902414494705247877689942041),(1560,309519165702428384634585186336),(1564,140754468659359),(1579,106390084249001693230407705),(1600,10067542068),(1602,1004420928631373854),(1603,14429864095),(1604,139104932954300),(1610,12987070831177568526368),(1613,1080950232232017972),(1625,14647012049144898576388),(1628,139102583947366),(1631,84626873552489231146950663),(1632,37782141979267693182967833),(1635,16644751480),(1649,562996687027806228),(1655,237502900961340),(1656,7822284264151601283133),(1660,37782916828106975731023932),(1664,131957436039346),(1669,10469695516),(1670,88556251396616849887117316),(1675,2695489),(1676,111225344855152483302383633),(1679,279805582297411222430007156758),(1680,2400525),(1682,309514329667054482995764502548),(1683,14362574876),(1687,8322211925),(1689,47834460495901),(1696,15301640279),(1697,15302574180),(1699,16913186940),(1700,12987016787981436035104),(1701,84628017358723585962909721),(1710,12986944728737324982289),(1711,16108085391),(1712,37782658542155949306093600),(1713,1153027620230111281),(1719,16980492481),(1726,1013428127752831126),(1731,16980238529),(1739,111225344864159682557190192),(1740,3579078225700204052500),(1746,954848886466486293),(1750,106390084249006641368277023),(1753,279808000370424893023302664236),(1755,1126036812013772990),(1760,140754267414687),(1767,8707908163812029923465),(1773,9150287705672744869909),(1779,12819341489),(1781,16107044951),(1783,13422485576),(1785,141303955112000),(1786,1139547059529613432),(1787,15089733919008555704326),(1795,15033172055),(1799,10201260056),(1804,16980582505),(1812,111225344864161882050142255),(1833,702645111599407137),(1834,7674566190327676338225),(1835,5756068777312087449624),(1846,14363033684),(1860,136903425425432),(1861,136903425990740),(1875,114912388505734),(1878,96718234826097957221376017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722122 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe9c31e83371809 0x221c2c8837714a6 0x1ecc1b987690fae 0x239c49080950f72) (w 0x1b1c00f803102ee 0x250c24d893d0bbe 0x2dcc1798c30803b 0xee369821c803f)) (q (w 0x24ec01d810511cd 0x7e24d80f5003e 0x7ac4398c850069 0x744a3801f03aa) (w 0x546d280f51286 0x5600184f7000a 0x1ffc40e83651541 0x72410081d9039e))) (q (q (w 0x2b200ec6c70d3a 0x36c52481990b26 0x1a4c363801d104e 0x87441a401d8392) (w 0x276454880030d8e 0x126c00285a50f5e 0x414413401f907a 0x21045f488350076)) (q (w 0xc41b8005003e 0x292200fc83d0936 0x20d401d88270072 0x7c00e884117d2) (w 0x5441b883d0562 0x5600184fd09ca 0xc6461c803d10e1 0x1b1c018873711ca)))) (q (q (q (w 0x24c449688fb000a 0xc27b892301ea 0xda00ec015105a 0x2bd404382170526) (w 0x64373875307aa 0x464427834b1832 0x24c4416892301ea 0x358c56a4007800e)) (q (w 0x1c1c1848714e6 0x2a7c47283890022 0x175c4168923126a 0x243c43840079262) (w 0x2a9c00381c903aa 0x2394369803b1252 0x24ac00e8935153e 0x1400a882d1246))) (q (q (w 0x9ea003c00309ee 0x32241b283630e4a 0x1e5c3df83a50c1e 0x28ac4ac83db09be) (w 0x464ad89390076 0x137200ac6c70439 0x322419b831907b6 0x1e5c3df857b0c1e)) (q (w 0x544ac83db09be 0x20cc2728011161e 0x13dc49c8bc312b6 0x287c12f401189fa) (w 0x2c3a00ac3db09be 0x544ac803b156e 0x25845e1801112ca 0x20cc493893912b6))))) (q (q (q (q (w 0x13dc00284e5000e 0x312002c00309fa 0x26744d287d707b2 0x1ebc3d9833d0692) (w 0x184424d8a851862 0x81c034818c800f 0x6639a87008023 0x1600285050005)) (q (w 0x1600285010005 0x7649e8a9f12f5 0xe00185a70009 0x25e4001868912a9) (w 0x15040f080a6800b 0x10b46fb8a1a803f 0x32fa018c12707ea 0x1ac512403583d2))) (q (q (w 0x29da006c771001a 0xe61df83c300d6 0x120401b83eb0981 0xb24054808f044a) (w 0x23404d8266806f 0xc06f403d806e 0x29841b18380807f 0x126c29240398072)) (q (w 0x175406e40458696 0x15ac348855b0c7a 0x260c6c38d6f0a32 0x156a024c6930d8e) (w 0x21ec1cd82a7110e 0x23bc07683191576 0xc0118cb9106e 0x12434480050d8e)))) (q (q (q (w 0xc00280230936 0xc00280231bd6 0x209c01c881e8093 0x7840f281cf1cae) (w 0x1436380490392 0xc68580228073 0x8c6f78039000a 0x3a2a01cc0050006)) (q (w 0x135c01c80498a1a 0x37c00280030046 0x1144ab40398006 0xc4a9802d1062) (w 0xc646f9821c808b 0x2a144b387af0616 0x3b41a585411862 0x12e344883712f6))) (q (q (w 0x37ac02586891ca5 0x12e01c8045000a 0x5342fd8ab30091 0x11402586890936) (w 0x1146f580050072 0xc69340398072 0xc01c8d26808b 0xc6f789248073)) (q (w 0x17aa01cc03f0072 0x1400188e90da6 0x2a7c2848936807f 0x8c4ab802d1062) (w 0xe401f80050006 0x20e422288f08093 0x14e2848e888097 0x13142848a2b128d)))))) (q (q (q (q (q (w 0x209a02acd2f000a 0x15401c40578a2a 0x9d438c40558092 0x128424c8bdf0036) (w 0x2cc46cc86e70ea6 0x6e2a0834b01ee 0x239a02cc40d0715 0x16202dc82f088a)) (q (w 0x1a242fd40598036 0x1a42031c00500c3 0x1c141e74067948a 0x1314284806680d3) (w 0x142449f406780d2 0xa44137832504b2 0x2d0c6a581390306 0x22643b087270e0e))) (q (q (w 0x2a7c18c830b1656 0x15041a580ed00ce 0x2ad4025805880cf 0x140338821081a) (w 0x1e643fc865c8097 0x14c07b8a210036 0x20f200dc39f1042 0x19c025801b0a2a)) (q (w 0x1540248039000a 0x192c5448db68037 0xf0c2ca82cd0586 0xe241db8e57103e) (w 0x73c02b84450da6 0x6c0e481e103ca 0x37c0228039000a 0x141c002401b8006)))) (q (q (q (w 0x24dc42e835a8073 0x8c4ab894d0072 0x249447480050006 0xcaa01cc00312a6) (w 0x1664697863b0a0e 0x39b44978d408093 0xc3758507043a 0xe40248117000a)) (q (w 0x6c01c8deb000a 0x12601688308073 0x254a025c00300c6 0x1564bb80538d12) (w 0x18ec2838b33126d 0x142cc80030046 0x141c73640578632 0x1a24283893c80b3))) (q (q (w 0x6c02b80051a66 0x2cdc00240398072 0x6c00180490d12 0x143c00240398072) (w 0x6e022801b0072 0x23ba011c02312ad 0x6c344897b02a2 0xe600180050046)) (q (w 0x75468f86011245 0x1b7c0068873024a 0x32e449c88e700b6 0x34bc00d8039128e) (w 0xe600180050046 0x23d44c581511285 0x8c697801b0072 0x139a01cc003000a))))) (q (q (q (q (w 0xddc589863d1c32 0x168c3dc8769074e 0x26e419b856b0c1e 0x126c36382ff1552) (w 0x24aa022c1eb0632 0x20da022c0450a12 0x25ec2af80450a1a 0x8c00d868912b6)) (q (w 0xe601c8003000a 0x34bc4a386891971 0xe400180050046 0xc6f580228073) (w 0x34bc02c80050072 0xe600180050046 0x2e2451282470779 0x260c361867b174a))) (q (q (w 0x269419940458712 0x139c3d7863f0c82 0x14c4022856b1aba 0x18440ea80070a7a) (w 0x1a444a58875101e 0x1b4c01d800d0706 0x6c49285df0936 0xe44a6894f1206)) (q (w 0x1424002800311d2 0x1e00280031292 0x196c14a826d07c9 0x1ecc4d287d70c12) (w 0x168c27383f50f5e 0x4942b981d50936 0x21ec2ea892b0c22 0x34348850912ce)))) (q (q (q (w 0x256c4778df30076 0x11608780368077 0x15e03e80730be9 0x6c01c86890075) (w 0x56a003c007000a 0x1d944d287d70802 0x7ac15b8ead0ec2 0x1661e386728077)) (q (w 0x16e194852d0fa1 0x2340ce80371296 0x7c41498059021e 0x21d4265803b101e) (w 0x240c18c839f0d3a 0xd0c4d385df129e 0x1c4a6892503d6 0xee001801b0072))) (q (q (w 0x134c01d856f0051 0x269c4a6894f1206 0xe41a18003124a 0xf201dc00703d6) (w 0x1641498323021e 0xa4415984cb04b2 0x1da40f8860b075a 0x203c01487b910ea)) (q (w 0xec25280b90b46 0x2534492849b134e 0x134c00d8903129e 0x7ac01c83430632) (w 0xd2014c003000e 0x37dc3b181210e52 0xc640888ead01e2 0x19cc0a185f4806b))))))) (q (q (q (q (q (q (w 0xdc02d89668077 0xec087808d033a 0xd440a81f10526 0x21ec4d3842d0996) (w 0x6c48689731256 0xe41a1839f0d3a 0x15c42b6800703d6 0xa434480290ae6)) (q (w 0x7c41498044806b 0x21ec26586650ce6 0x2054018811d024a 0x6c48689731256) (w 0xc64252804f0052 0xd0c0f580350172 0xa43448039000e 0xc06f80050a12))) (q (q (w 0x122003c00300aa 0x1428680031c1e 0x1e0028507000e 0xa600380030a8d) (w 0xc01480610091 0x309c4a44031800a 0x1a2400e895a806b 0x21ec0f78132803b)) (q (w 0x126c2cd856b0ae6 0x6c49e88371256 0xe40188343000e 0xc014804901be) (w 0xa434480488063 0xfc014c0310006 0xe0c3d785a88063 0xf3c6f989d9001a)))) (q (q (q (w 0x1a24055893d11de 0x1c34e801b000a 0xc470380310072 0x7401a400d8096) (w 0x34003869d0006 0x145441b400d8072 0xc02480050d12 0x152006c029001a)) (q (w 0x36006801d8006 0x23a4008c6eb0021 0x3400d80050006 0x1a2400888ee8053) (w 0xa4002801b001a 0x19ec23e8d008023 0x37041cd85b10d86 0x23a2014c6d10b12))) (q (q (w 0xdbc4514031822e 0x3449285ed1296 0x20c400880050072 0xc0038937005a) (w 0xb600680050a1e 0xe00380031cd9 0x44443d82a10051 0xc641a1892b1982)) (q (w 0x1a2455b852d01ea 0x3400d80050006 0xe01680390022 0xb40018689166d) (w 0x142878005001a 0x142d3801d001a 0x162b680b88007 0x3952003c23d061d))))) (q (q (q (q (w 0x363298655091e 0x2522008c4930aed 0x1234001401b8002 0x17d2000c0030002) (w 0x41c0e182350206 0x20c2001c00105c2 0x2a3c2e5401d8472 0x25c08183048053)) (q (w 0x1a1c00e402d8002 0x93c6f388ce803b 0x123201ac20b0496 0x1ac12440378006) (w 0x8ac1c2849f119e 0xe6000820b0962 0x401b8175107d 0x160468b89be8077))) (q (q (w 0xddc6f382371032 0x175423189890c0a 0xb419b891d006a 0x8d4013822b0962) (w 0x25541fc803b05c2 0x25e41d989330006 0x2472001c001006e 0x8d41158039005a)) (q (w 0xdc00188f705c2 0xd42fa40038002 0x8d411584b1005a 0xc1b7800105c2) (w 0xb6004883e8007 0xa201bc0030011 0x8ac129827d00f6 0x27645a740298002)))) (q (q (q (w 0x41aa80828073 0xf656e821c8077 0x1cc2118c9b0b99 0x99a01fc0010456) (w 0x94c014824f052e 0x4115803b007e 0x8e69780228077 0x231201fc0010609)) (q (w 0x418340458002 0x15600080fc8097 0x44a02cc0010205 0x410f405b8002) (w 0x18e000832080c3 0x264a033c00105c1 0x44ca40698002 0x1b6000899880d7))) (q (q (w 0x266a037c001093d 0x41ab40718002 0x1d60008a7e80e7 0x20aa03bc001053d) (w 0x45a440798002 0x1fe0008ae880f7 0x382040c0011715 0x401540838002)) (q (w 0x2360008bb08057 0x2eea047c00112bd 0x45e840918002 0x25600089fc8127) (w 0x110204bc0010c6d 0x44ff40998002 0x27600089508137 0x10ea04fc0011901)))))) (q (q (q (q (q (w 0x426840a58002 0x2a60008a3c814f 0x3fa055c00106a5 0x444440ad8002) (w 0x2c60008c9a815f 0x432026c0010099 0x426a40b38002 0x2de000822a816b)) (q (w 0x8a205cc00102a9 0x401340c18002 0x30e0008330804f 0x2fa062c0010761) (w 0x425840bf8002 0x33600081c28193 0x88a067c00101d5 0x40c440d18002))) (q (q (w 0x35600086ae81a7 0x58206cc001020d 0x411740db8002 0x2ce05985f48003) (w 0x1bcc1608b9704cd 0x146206ec4bb0daa 0x144c49940e18006 0x18ec4c640e5905a)) (q (w 0x351c0118df481cf 0x3b6004894481d7 0x255200dc01b12c5 0x118c01a40f18012) (w 0x250c41780af01e7 0x33406480b70006 0x1cc11e86e8815f 0x19c4c4898d08c6)))) (q (q (q (w 0xdc01e80c9016e 0x23406285f4807b 0xc016408d816e 0x27d4016c0d9011a) (w 0x31606c808d107a 0x20fc4c480f30119 0x24a079c0c9016e 0xdbc01a808d19c6)) (q (w 0x2bc062801d01e6 0x33407180c9016e 0x27d44a2401d807a 0xc4a18003006e) (w 0x2d443481b08127 0x6ac0b7816d0752 0x148c3c287a7035a 0x32540c1846b0896))) (q (q (w 0x1c9c3d7873501d2 0x52c3738cef0ec2 0x246c4b188610a72 0x9c06680e3066e) (w 0xdc01e8093003a 0x8f403584e50462 0x19c05b84630dd2 0x2d2057c9f50192)) (q (w 0x6ac0b6878510d2 0x12440c188810a46 0x3a464a8c87160a 0x1c9c3d789310e6a) (w 0x52c280885f19de 0x245c4c480b10146 0x19c00180af12c2 0x38c0648337016e))))) (q (q (q (q (w 0x7434e8027019a 0x36401b803d0126 0x1e0a057c4e50462 0x1bcc06980dd097e) (w 0x118c36a83d304ba 0x36405784fd1312 0xdc00e814d019a 0x31613c8430815f)) (q (w 0x2bc01b89f5198d 0x1b9c22480c481bb 0x315c3fc885f0d52 0x1ebc3cc803b0ae2) (w 0x141b780e1071a 0x254c051814b1442 0x3744b089171312 0x32419b80030b6a))) (q (q (w 0x1a7401380cd01c6 0xf4049801d029a 0x17d2002c0af006e 0x334033802b015a) (w 0xdc0578cc6803b 0x2c4671885e8057 0xac1b789fb006a 0x2dc01e8093000a)) (q (w 0x1606680e30192 0xb54037823d0495 0xc00488f68057 0x2dc06484630056) (w 0x23d2015c9f5000a 0x16002802b017e 0x365c2e983f70aed 0x5c40b786151b66)))) (q (q (q (w 0x1f5c0c1834d0d52 0x21cc39a89a50f86 0x1ee43d787ad0f66 0x251c2ce88ad190e) (w 0x177c11d823d00e6 0x25141b78b990dd2 0x24f40558939006e 0x2dc033800311fe)) (q (w 0x33407180c9066e 0x13941188027000a 0x82015c0d9003a 0xc3c5b3803b804a) (w 0x2634039823d00ee 0x32405b8067006e 0xa42f8403d819a 0x32540f1856b1126))) (q (q (w 0x52c00f87af0a9a 0xdc4b188610a76 0xf434e86ef005a 0x38c064833700ce) (w 0xe7c002864d019a 0xac06c801d004e 0x174430784b4803f 0x5c40b683d51026)) (q (w 0x27643eb818316fe 0x1ee43d787b30e6a 0x126c2ef8921001e 0x25ec431819f0a76) (w 0xcdc270863b171e 0x8c401380cd01c6 0xac06c801d09ca 0x2dc374823d00e6)))))))) (q (q (q (q (q (q (q (w 0x7c1b780c900ce 0x20b2007c0050c9a 0x106419805d0082 0x5bc0d685770751) (w 0x213c438818304a2 0x3254542849511f6 0x1d843d7873518ae 0x14e40a5804f19de)) (q (w 0x14475380ca809f 0xa42788025010a 0x1143328de70d6e 0x1a4406c808d0192) (w 0x334280889d0cfa 0x14605b836f0006 0x357c408860f0019 0x1b1403285d10c7a))) (q (q (w 0x13b405a8033004a 0x14408e88c7061a 0x21c39780390fa6 0x151437385df19de) (w 0x13c42a895b124e 0x321c109800f0082 0x1404374889d0cee 0xc015801f06de)) (q (w 0x32419b80b700ce 0x1432680cd01c6 0x13941188027073e 0x3606c801d011a) (w 0x3427e800301d9 0xbc0448010801f 0x1d0c43481571966 0xddc13483a9055e)))) (q (q (q (w 0x9c03383110cca 0x1c5c4d98a9a8023 0x2d4009806510d2 0x17f4008811d16ce) (w 0x5bc0b684fb1266 0x1ddc39a81830bf2 0xe467787610e4e 0x151464388830dce)) (q (w 0xb401b891b10c2 0x3427e800f007a 0x364118808d003a 0xcdc05b806709ca) (w 0x1406680e30192 0xa246e7400d804e 0x3e06480b70052 0x5c217840b07cd))) (q (q (w 0x46129803305be 0x5e00680031cd9 0x34001800901d5 0xdc6634017802e) (w 0x15c008401f801a 0x19943b780d70172 0x193406680e1001e 0x1a74006839f000a)) (q (w 0x8f401a808d002e 0x32405b836f0dd2 0xdbc451801f00ce 0xec463400d803e) (w 0x19c11e8077061e 0x1cc5b888f8801f 0x209c473884b001e 0x36406d808d003a))))) (q (q (q (q (w 0xcdc06680b70006 0x34002864d0192 0x1634488e88007 0x3400180db0061) (w 0x16c2fa40038192 0x30401f400d80b2 0x14ec52b400f80b6 0xcb406182668023)) (q (w 0x17d402a80830096 0x3040254017819e 0x7604d85f500b6 0xd3a00fc0ad0165) (w 0x24d4431898b01de 0xc0548947173a 0x5040478bc4804b 0x34403f85f5099e))) (q (q (w 0xa6001806701b2 0x376c2a283db16ad 0xae430814d128a 0xb637d873b00c1) (w 0x2c9a00ec0db0039 0x1a017c5f500f2 0xba003c0670732 0x84034400d801a)) (q (w 0xc3c023876f0186 0x1ec006820b0626 0x360038067001e 0x18a007c0730051) (w 0x1ebc1d381fd0eb6 0x14e41ed8a670ec2 0xddc32f8933066e 0x427f8503002e)))) (q (q (q (w 0x246c4c08027107e 0x16cc00680ed12de 0x20444180d9073e 0x1a14003800f131a) (w 0x30406340178006 0x1ac02540218186 0x15dc251401f803e 0x15d422580bd02de)) (q (w 0x36b45f78c570306 0x1d843d787350752 0xd1c0a58cef0dce 0x13ec00d40298a8a) (w 0xf42014c40d0052 0x35f436a82cb08f6 0x146c30789890b06 0x24cc2ed8603002a))) (q (q (w 0x199426783770052 0x9c5b385f5008a 0x220c4b7891b1302 0x5c0a68ddb0102) (w 0x7c4308545068e 0x3c4c680d90042 0x34076800701e2 0xc1cf85b30d0a)) (q (w 0x26040138028802b 0x376c04088831236 0x218400b814d01da 0x263406c8021003e) (w 0x16cc00680f1001e 0x1141bb8007073e 0x10a014c0030d0a 0x2841fb812300be)))))) (q (q (q (q (q (w 0x1cf43a1870b0de2 0x2940b6816f0e76 0x1cd43df85f90306 0x1e6c3c887970c32) (w 0x176c1ed8a8b0c06 0x8ec13480291266 0x260401380910cca 0x204441896f1236)) (q (w 0xd1c00b814d1bb6 0x8400f88610a8a 0x3c4007898d01b2 0x1a1400680ed000e) (w 0x54009839f0b66 0x36cc71440298006 0x16fc0b78275005a 0x1f5c2fc8183030a))) (q (q (w 0x1fdc1ef87350f7a 0x1aa467c87fb0fea 0x9c4c485d70c22 0x220c4b7891b1302) (w 0x5c0a68ddb0102 0x7c4308545068e 0x3c4c680d90042 0x34076800701e2)) (q (w 0x4c1cf85b30d0a 0x302a016c003002a 0x1c9c3d781570176 0xf4c00d814b0dce) (w 0x98432780d31032 0x3b46ed802700fa 0x21841a38017029a 0x263406c8021003e)))) (q (q (q (w 0x16cc00680f1001e 0x543428007073e 0xc0168029023a 0x60c68680a48037) (w 0x1e5c02f87350f7e 0xf6c545802b0f36 0x47400d89330bb6 0x151400a80130052)) (q (w 0x7c4308ddb068e 0x263400b814d0042 0x20406c8883001e 0x1c48d802701e2) (w 0xe7c2d9800d01da 0x1a24001868512de 0x352444887ae801f 0x16cc00680088027))) (q (q (w 0x3c4bc839f0006 0x126c29c8d24801f 0x24a44b6895910ae 0x279451040158006) (w 0x5e35480e30fea 0x24a449580a71261 0x169c4b6401b8006 0x13f4029401f8006)) (q (w 0x862d3897712c2 0x25dc498850100a5 0x352014c00f0b4e 0x1a2c0358069012a) (w 0x277a015c007001e 0x3449e89230a02 0xc00785b3073e 0x29c3088016805b))))) (q (q (q (q (w 0x207441b8835068e 0x18200bc0030092 0x16fc3c282750e7a 0xf844f287bd1466) (w 0x1b9c67c84950fea 0x3bc53986a91356 0x2b5c30880130bae 0x252c4a7894d10a6)) (q (w 0x5c013839f1206 0x167428085150046 0xb4269802b012e 0x3c34580670052) (w 0xc6a140138006 0x19c5f080a6805f 0x1a9c1e640318c22 0xc442c8bcd0067))) (q (q (w 0x5c009802f0c22 0x1a2c28085150046 0x25c015859d00ce 0xb4269800f0052) (w 0x184690808a8027 0x6144d48d1904ea 0xf8439a87bd0fae 0x1fec3fa87f707be)) (q (w 0x175c07186a919f2 0x6c553884f179e 0x4c49a89291256 0x134c04b802b0b3a) (w 0x3c014864d005a 0x4e001802700ce 0x24ec678859d1861 0x3401589471286)))) (q (q (q (w 0x16cc1cf80970b4e 0xc0098027001e 0x18c3c78000802f 0xd1c2cc868b0536) (w 0x7f43ad876110be 0x1a244a980811102 0x299c3d78917004e 0xac012859d07b6)) (q (w 0x25dc04b84d3081a 0x3c2d3897d003e 0x60018013002e 0xaf4301801919dd) (w 0x204440800101de 0x4456c868912a6 0xf6c6b085db068e 0x25dc4be891710be))) (q (q (w 0x942ce8027003e 0x134c009840d0056 0x3c04b85a7002e 0xa6c06081368003) (w 0x3bc1a3806d013e 0x13400a885701c6 0x424d85a50f5e 0x169c015859d004a)) (q (w 0x103400b84d3012e 0x3c01385990026 0x13f473640018006 0x16cc1cf800d1272) (w 0x460018001001e 0x3c280850f01bd 0xcc49240138002 0x213c5e784fd0a8a))))))) (q (q (q (w 0x4c49380e5154e 0x39c01585a70022 0x4007868b012e 0x8400740138006) (w 0x16ac42a40158002 0x5e001895b12b2 0x20d441b805d1529 0x349a00cc00309a6)) (q (w 0x13f400c802f152e 0x4c00a80170a26 0x4404b802b01ce 0x6007868b0002) (w 0x16cc006809d0039 0x1d2007c00301da 0x23dc038809d01b6 0x400784d30012))) (q (q (w 0x2c01888e68013 0x16cc04b800d11f2 0x169c47a88ef11da 0xe00180010012) (w 0x23bc00184fd0009 0x262000c0090002 0x27406d807f06d2 0x4033800700e2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2722122 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3897,(R u1 Z6 1),(R u1 Z6 1)⟩,Z815,Z1796,(R Z2696 u115 115)⟩,⟨⟨Z186,Z3977,Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z492,Z4082,Z492,Z492⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2257 108),Z3328⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,Z1582,Z2413,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u20 20),(R u108 Z1853 108),Z2778⟩,⟨⟨Z320,Z4009,Z320,Z320⟩,(R u85 Z1167 85),Z2031,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z516,Z4100,Z516,Z516⟩,(R (R Z1418 u20 20) u27 27),(R u37 Z2285 37),Z3403⟩,⟨Z722,Z1607,(R Z2459 u64 64),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z979 91),(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨Z377,(R Z4031 u20 20),Z377,Z377⟩,Z1215,Z2058,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u91 Z554 91),Z4119,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1512,Z2345,Z3517⟩,⟨Z772,Z1656,(R (R Z2565 u49 49) u58 58),Z3782⟩⟩,⟨⟨⟨Z152,Z3958,Z152,Z152⟩,(R u85 Z1066 85),(R u101 Z1939 101),Z2890⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,(R u121 (R u91 Z1265 91) 121),(R u108 Z2156 108),Z3304⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,Z1540,Z2375,Z3615⟩,⟨Z790,Z1732,Z2655,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z820,(R Z1815 u115 115),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z265,Z3983,Z265,Z265⟩,(R u85 Z1111 85),(R u101 Z1999 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z499,Z4086,Z499,Z499⟩,(R u91 Z1379 91),(R u108 Z2263 108),Z3339⟩,⟨⟨Z699,Z4162,Z699,Z699⟩,(R u127 (R u91 Z1586 91) 127),(R u127 Z2418 127),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,(R u37 Z1873 37),Z2793⟩,⟨⟨Z333,(R Z4019 u20 20),Z333,Z333⟩,(R u85 Z1171 85),Z2044,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z538 u27 27),Z4106,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3434⟩,⟨Z736,(R Z1630 u64 64),(R u108 Z2468 108),Z3755⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R u127 Z2852 127)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,Z1220,(R u121 Z2096 121),(R u127 Z3292 127)⟩,⟨⟨(R u91 Z558 91),Z4124,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1518,Z2354,Z3525⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3813⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3964,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1076,(R u37 Z1959 37),Z2896⟩,⟨⟨Z463,Z4069,Z463,Z463⟩,(R u121 (R u91 Z1277 91) 121),(R u108 Z2197 108),Z3308⟩,⟨⟨(R Z612 u92 92),Z4142,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1544,Z2381,Z3619⟩,⟨Z795,Z1755,Z2664,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3909,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z825,Z1831,Z2764⟩,⟨⟨Z286,Z3993,Z286,Z286⟩,(R u21 Z1131 21),Z2016,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z504,Z4091,Z504,Z504⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u108 Z2267 108),Z3352⟩,⟨Z708,(R u91 Z1591 91),(R u127 Z2425 127),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z927,(R u101 Z1890 101),Z2797⟩,⟨⟨Z343,(R Z4023 u20 20),Z343,Z343⟩,Z1196,Z2049,(R Z3209 u122 122)⟩,⟨⟨Z543,Z4110,Z543,Z543⟩,(R u85 Z1490 85),Z2332,Z3454⟩,⟨Z747,Z1635,Z2485,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R u37 Z1913 37),Z2875⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,Z1224,Z2112,(R u127 Z3296 127)⟩,⟨⟨Z573,Z4128,Z573,Z573⟩,Z1529,Z2362,Z3564⟩,⟨Z782,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3825⟩⟩,⟨⟨⟨Z175,Z3969,Z175,Z175⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z2909⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,Z1302,(R Z2222 u123 123),Z3317⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,Z1548,Z2387,Z3637⟩,⟨Z805,Z1761,Z2687,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3915,(R u1 Z40 1),(R u1 Z40 1)⟩,Z900,(R Z1842 u44 44),Z2770⟩,⟨⟨Z291,Z4001,Z291,Z291⟩,(R u85 Z1157 85),Z2025,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z508,Z4096,Z508,Z508⟩,Z1406,(R u108 Z2271 108),Z3380⟩,⟨Z718,(R u127 (R u91 Z1597 91) 127),Z2435,Z3713⟩⟩,⟨⟨⟨Z88,Z3934,Z88,Z88⟩,(R Z934 u81 81),(R u101 Z1895 101),Z2803⟩,⟨⟨Z365,(R (R Z4027 u20 20) u115 115),Z365,Z365⟩,(R Z1203 u20 20),Z2053,(R u127 Z3253 127)⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,Z1501,Z2341,Z3467⟩,⟨Z757,Z1648,Z2557,Z3764⟩⟩,⟨⟨⟨Z139,(R Z3954 u115 115),Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z441 65),Z4045,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1228,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 Z3300 127)⟩,⟨⟨(R Z588 u44 44),Z4133,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1536,Z2371,Z3570⟩,⟨Z786,Z1724,Z2649,Z3830⟩⟩,⟨⟨⟨Z180,Z3973,Z180,Z180⟩,(R u21 Z1086 21),Z1983,(R u121 Z2940 121)⟩,⟨⟨Z479,Z4077,Z479,Z479⟩,(R (R Z1312 u25 25) u58 58),(R u108 Z2253 108),Z3322⟩,⟨⟨Z654,(R Z4151 u115 115),Z654,Z654⟩,Z1556,(R Z2408 u63 63),Z3654⟩,⟨Z809,Z1773,Z2691,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3900 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z817,Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z187,Z3978,Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z495,Z4083,Z495,Z495⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2258 108),Z3331⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,(R u127 Z1583 127),(R u127 Z2414 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3922 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,(R u108 Z1859 108),Z2790⟩,⟨⟨(R Z323 u5 5),Z4011,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1168 85),Z2034,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z517,Z4103,Z517,Z517⟩,Z1447,(R u37 Z2291 37),Z3427⟩,⟨Z723,Z1617,(R (R Z2460 u44 44) u64 64),Z3747⟩⟩,⟨⟨⟨Z113,Z3940,Z113,Z113⟩,(R (R Z985 u81 81) u115 115),Z1905,(R Z2832 u63 63)⟩,⟨⟨Z379,(R Z4032 u20 20),Z379,Z379⟩,Z1216,Z2059,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u91 Z555 91),Z4120,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1513,Z2346,Z3521⟩,⟨Z773,(R Z1657 u92 92),(R Z2567 u58 58),Z3784⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,(R u85 Z1068 85),(R u101 Z1940 101),Z2891⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,(R u121 Z1268 121),(R Z2168 u122 122),Z3305⟩,⟨⟨(R u108 Z595 108),Z4138,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1541,Z2377,Z3616⟩,⟨Z792,Z1735,Z2658,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R Z1817 u115 115),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3987,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z3052⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,(R u91 Z1381 91),(R u108 Z2264 108),Z3340⟩,⟨⟨Z700,Z4163,Z700,Z700⟩,Z1587,(R u127 Z2420 127),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3927,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u37 Z1879 37),Z2794⟩,⟨⟨Z334,(R Z4020 u20 20),Z334,Z334⟩,Z1182,Z2045,(R Z3205 u122 122)⟩,⟨⟨Z539,(R Z4107 u115 115),Z539,Z539⟩,(R u85 Z1482 85),Z2325,Z3436⟩,⟨Z737,(R Z1631 u64 64),(R u108 Z2474 108),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R u37 Z1909 37),(R Z2855 u115 115)⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,Z1221,(R u121 Z2100 121),(R u127 Z3293 127)⟩,⟨⟨Z560,Z4125,Z560,Z560⟩,Z1519,Z2358,Z3545⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3816⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2900⟩,⟨⟨Z469,Z4070,Z469,Z469⟩,Z1288,(R u108 Z2200 108),Z3309⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1545,Z2382,Z3620⟩,⟨Z796,Z1756,Z2684,Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z826,Z1837,Z2765⟩,⟨⟨Z287,Z3995,Z287,Z287⟩,(R u21 Z1132 21),Z2017,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z505,Z4093,Z505,Z505⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u108 Z2268 108),Z3357⟩,⟨Z709,(R u127 (R u91 Z1592 91) 127),(R u127 Z2427 127),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,(R u101 Z1891 101),Z2798⟩,⟨⟨(R Z349 u69 69),(R Z4024 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1197,Z2050,(R Z3210 u122 122)⟩,⟨⟨(R u91 Z544 91),Z4111,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1493 85),Z2333,Z3456⟩,⟨Z748,Z1636,(R (R Z2537 u81 81) u115 115),Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R u37 Z1915 37),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2117,(R u127 Z3297 127)⟩,⟨⟨Z579,Z4129,Z579,Z579⟩,Z1530,Z2365,Z3566⟩,⟨Z783,(R u101 (R u65 Z1704 65) 101),(R Z2617 u49 49),Z3827⟩⟩,⟨⟨⟨Z177,Z3970,Z177,Z177⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2910⟩,⟨⟨Z474,Z4074,Z474,Z474⟩,Z1305,(R u108 Z2250 108),Z3318⟩,⟨⟨Z645,(R Z4148 u115 115),Z645,Z645⟩,Z1550,Z2389,Z3639⟩,⟨Z806,Z1765,Z2688,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3916,(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,(R Z1843 u44 44),Z2771⟩,⟨⟨Z293,(R Z4003 u115 115),Z293,Z293⟩,(R u85 Z1158 85),Z2028,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z511,Z4097,Z511,Z511⟩,Z1407,(R u108 Z2275 108),Z3388⟩,⟨Z719,(R u127 (R u91 Z1598 91) 127),(R (R Z2456 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3935,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R u101 Z1896 101),Z2804⟩,⟨⟨Z366,(R Z4028 u20 20),Z366,Z366⟩,(R Z1205 u20 20),Z2054,(R u127 Z3257 127)⟩,⟨⟨(R u91 Z548 91),Z4116,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1504,Z2342,Z3488⟩,⟨Z762,(R Z1653 u92 92),Z2560,Z3776⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1230,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3301⟩,⟨⟨(R Z589 u44 44),(R Z4134 u115 115),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1537,Z2372,Z3586⟩,⟨Z787,Z1726,Z2650,Z3831⟩⟩,⟨⟨⟨Z181,(R Z3974 u115 115),Z181,Z181⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,(R (R Z1313 u25 25) u58 58),(R u108 Z2254 108),Z3323⟩,⟨⟨(R Z666 u69 69),(R Z4152 u115 115),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1561,Z2409,Z3656⟩,⟨Z811,Z1774,Z2692,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z189,Z3979,Z189,Z189⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2259 108),Z3333⟩,⟨⟨Z697,Z4158,Z697,Z697⟩,(R u91 Z1584 91),Z2415,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R u108 Z1861 108),Z2791⟩,⟨⟨Z331,Z4013,Z331,Z331⟩,(R u85 Z1169 85),Z2035,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3432⟩,⟨Z724,(R Z1628 u64 64),(R (R Z2461 u44 44) u64 64),Z3749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,(R u37 Z1906 37),(R u127 Z2840 127)⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,Z1217,Z2060,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z556,Z4121,Z556,Z556⟩,Z1515,Z2348,Z3522⟩,⟨Z775,(R Z1658 u92 92),Z2580,Z3786⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R u85 Z1073 85),(R u101 Z1941 101),Z2892⟩,⟨⟨Z460,Z4067,Z460,Z460⟩,(R u121 Z1271 121),Z2170,Z3306⟩,⟨⟨(R u108 Z598 108),Z4139,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1542,Z2378,Z3617⟩,⟨Z793,Z1737,Z2659,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,Z822,Z1818,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,Z3989,Z284,Z284⟩,Z1128,Z2009,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z502,(R Z4089 u115 115),Z502,Z502⟩,(R u91 Z1384 91),(R u108 Z2265 108),Z3341⟩,⟨⟨Z701,Z4165,Z701,Z701⟩,(R u127 Z1588 127),Z2421,Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨Z335,(R Z4021 u20 20),Z335,Z335⟩,Z1190,Z2046,(R Z3206 u122 122)⟩,⟨⟨(R u91 Z541 91),Z4108,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1487 85),Z2329,Z3437⟩,⟨Z740,(R Z1632 u64 64),(R u108 Z2478 108),Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3948,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u37 Z1910 37),Z2859⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,Z1222,(R u121 Z2102 121),(R u127 Z3294 127)⟩,⟨⟨Z565,(R Z4126 u115 115),Z565,Z565⟩,Z1520,Z2359,Z3546⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3817⟩⟩,⟨⟨⟨Z173,Z3967,Z173,Z173⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2906⟩,⟨⟨Z471,Z4071,Z471,Z471⟩,Z1299,(R u108 Z2203 108),Z3310⟩,⟨⟨Z619,Z4144,Z619,Z619⟩,Z1546,Z2383,Z3632⟩,⟨Z797,Z1758,Z2685,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3911 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1839 u44 44),Z2767⟩,⟨⟨Z288,Z3997,Z288,Z288⟩,(R u21 Z1133 21),Z2019,(R u121 Z3137 121)⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u108 Z2269 108),Z3372⟩,⟨Z710,(R u127 Z1595 127),(R u127 Z2428 127),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3932,(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,(R u101 Z1892 101),Z2799⟩,⟨⟨(R Z352 u69 69),(R Z4025 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1198,Z2051,(R u127 Z3240 127)⟩,⟨⟨Z545,Z4112,Z545,Z545⟩,Z1496,Z2335,Z3458⟩,⟨Z749,Z1646,Z2541,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1045 21),(R u101 Z1932 101),(R Z2881 u64 64)⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R Z4043 u115 115),(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1226,Z2135,(R u127 Z3298 127)⟩,⟨⟨Z582,Z4130,Z582,Z582⟩,Z1532,Z2369,Z3568⟩,⟨Z784,Z1712,Z2647,Z3828⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,(R u21 Z1082 21),(R u37 Z1972 37),Z2911⟩,⟨⟨Z475,Z4075,Z475,Z475⟩,(R (R Z1310 u25 25) u58 58),(R u108 Z2251 108),Z3319⟩,⟨⟨Z647,(R Z4149 u115 115),Z647,Z647⟩,Z1551,Z2391,Z3644⟩,⟨Z807,Z1770,Z2689,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3918,(R u1 Z42 1),(R u1 Z42 1)⟩,Z903,(R Z1844 u44 44),Z2776⟩,⟨⟨(R Z298 u69 69),Z4005,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),Z2029,Z3158⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,Z1410,Z2276,Z3395⟩,⟨Z720,(R u127 Z1599 127),(R Z2457 u44 44),Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3936,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z967 91),(R u101 Z1898 101),Z2806⟩,⟨⟨Z369,(R Z4029 u20 20),Z369,Z369⟩,Z1213,Z2056,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u91 Z550 91),(R Z4117 u115 115),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1507,Z2343,Z3491⟩,⟨Z763,(R Z1654 u92 92),(R (R Z2562 u49 49) u58 58),Z3778⟩⟩,⟨⟨⟨Z146,Z3956,Z146,Z146⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z2886⟩,⟨⟨(R u65 Z446 65),Z4047,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1231,(R (R Z2142 u41 41) u58 58),Z3302⟩,⟨⟨(R Z590 u44 44),Z4135,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1538,Z2373,Z3610⟩,⟨Z788,Z1727,Z2652,Z3832⟩⟩,⟨⟨⟨Z183,Z3975,Z183,Z183⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,(R Z1314 u58 58),(R u108 Z2255 108),Z3325⟩,⟨⟨(R Z669 u69 69),Z4154,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1579 u27 27) u63 63),(R u127 Z2411 127),Z3658⟩,⟨Z813,Z1775,Z2693,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,Z819,(R Z1814 u115 115),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z247,(R Z3981 u20 20),Z247,Z247⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z497,Z4085,Z497,Z497⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2261 108),Z3337⟩,⟨⟨Z698,Z4159,Z698,Z698⟩,(R u91 Z1585 91),(R u127 Z2416 127),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,Z1867,Z2792⟩,⟨⟨Z332,(R Z4017 u20 20),Z332,Z332⟩,(R u85 Z1170 85),Z2043,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z521,Z4105,Z521,Z521⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3433⟩,⟨Z734,(R Z1629 u64 64),(R u108 Z2462 108),Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3943 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R u37 Z1907 37),(R u127 Z2841 127)⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,Z1219,(R u121 Z2093 121),(R u127 Z3291 127)⟩,⟨⟨(R u91 Z557 91),Z4122,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1516,Z2353,Z3524⟩,⟨Z776,Z1659,Z2583,Z3810⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3963 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,Z2894⟩,⟨⟨Z462,Z4068,Z462,Z462⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2192 u41 41) u44 44),Z3307⟩,⟨⟨(R u108 Z604 108),(R Z4141 u115 115),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1543,Z2379,Z3618⟩,⟨Z794,Z1750,Z2661,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z823,Z1830,Z2753⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,Z1129,Z2011,(R u108 Z3095 108)⟩,⟨⟨Z503,(R Z4090 u115 115),Z503,Z503⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u108 Z2266 108),Z3351⟩,⟨Z704,(R u127 Z1589 127),(R u127 Z2424 127),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 Z1889 101),Z2796⟩,⟨⟨Z336,(R Z4022 u20 20),Z336,Z336⟩,Z1191,Z2047,(R Z3207 u122 122)⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,(R u85 Z1488 85),Z2330,Z3439⟩,⟨Z743,Z1634,(R u108 Z2479 108),Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R u37 Z1911 37),Z2872⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,Z1223,(R u121 Z2106 121),(R u127 Z3295 127)⟩,⟨⟨Z566,Z4127,Z566,Z566⟩,Z1527,Z2361,Z3551⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3823⟩⟩,⟨⟨⟨Z174,Z3968,Z174,Z174⟩,(R u21 Z1079 21),(R u37 Z1962 37),Z2907⟩,⟨⟨Z472,(R Z4072 u115 115),Z472,Z472⟩,Z1300,(R u108 Z2205 108),Z3316⟩,⟨⟨Z621,Z4145,Z621,Z621⟩,Z1547,Z2386,Z3635⟩,⟨Z804,Z1760,Z2686,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,(R Z1840 u44 44),Z2768⟩,⟨⟨Z289,Z3999,Z289,Z289⟩,(R u85 Z1156 85),Z2022,(R u121 Z3138 121)⟩,⟨⟨Z507,Z4095,Z507,Z507⟩,(R (R u91 Z1393 91) u123 123),(R u108 Z2270 108),Z3375⟩,⟨Z713,(R u91 Z1596 91),Z2430,Z3712⟩⟩,⟨⟨⟨Z87,(R Z3933 u115 115),Z87,Z87⟩,(R Z932 u81 81),(R u101 Z1894 101),Z2802⟩,⟨⟨Z353,(R Z4026 u20 20),Z353,Z353⟩,Z1202,Z2052,(R u127 Z3247 127)⟩,⟨⟨(R u91 Z546 91),Z4114,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1500,Z2340,Z3460⟩,⟨Z751,Z1647,Z2553,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1052 21),(R u101 Z1933 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 Z3299 127)⟩,⟨⟨(R Z587 u44 44),Z4131,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1533,Z2370,Z3569⟩,⟨Z785,Z1723,Z2648,Z3829⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,(R u21 Z1083 21),(R u37 Z1973 37),(R u121 Z2939 121)⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,(R (R Z1311 u25 25) u58 58),(R u108 Z2252 108),Z3321⟩,⟨⟨Z648,(R Z4150 u115 115),Z648,Z648⟩,Z1553,Z2395,Z3653⟩,⟨Z808,Z1771,Z2690,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z904 u20 20),(R u108 Z1849 108),Z2777⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,(R u85 Z1166 85),Z2030,Z3178⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,Z1413,(R u37 Z2278 37),Z3399⟩,⟨Z721,Z1606,(R (R Z2458 u44 44) u64 64),Z3742⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z970 91),(R u101 Z1901 101),Z2812⟩,⟨⟨Z375,(R Z4030 u20 20),Z375,Z375⟩,Z1214,Z2057,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,Z1511,Z2344,Z3495⟩,⟨Z768,(R Z1655 u92 92),(R (R Z2563 u49 49) u58 58),Z3780⟩⟩,⟨⟨⟨Z150,Z3957,Z150,Z150⟩,(R u85 Z1064 85),(R u101 Z1938 101),Z2889⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1232,(R (R Z2143 u44 44) u58 58),Z3303⟩,⟨⟨(R Z591 u44 44),Z4136,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1539,Z2374,Z3613⟩,⟨Z789,Z1729,Z2653,Z3854⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z491,Z4081,Z491,Z491⟩,Z1331,(R u108 Z2256 108),Z3327⟩,⟨⟨(R Z670 u69 69),Z4155,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1580 91),Z2412,Z3660⟩,⟨Z814,Z1791,(R Z2694 u115 115),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
