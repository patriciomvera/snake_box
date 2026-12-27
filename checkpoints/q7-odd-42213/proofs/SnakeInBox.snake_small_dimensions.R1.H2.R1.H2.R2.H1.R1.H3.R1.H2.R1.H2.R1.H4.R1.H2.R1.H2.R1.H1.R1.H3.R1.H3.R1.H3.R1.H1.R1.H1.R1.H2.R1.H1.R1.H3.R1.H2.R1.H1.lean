import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2721406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 15906218149) (lf 8855446076609906966728) (lf 9482770506747171700960)) (node (node (lf 9961593105864873598982) (lf 16912449643) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1396149973103861782) (lf 140202699612319) (lf 3408193)) (node (lf 100615985488007) (lf 69823350956063) (lf 9150666052579048063176) (lf 13422952464)) (node (lf 106113677893785) (lf 127007486173319) (lf 9445818464106941382832) (lf 12885426211))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 188022797295638) (lf 3383707)) (node (lf 7674638256168252850316) (lf 66524816023605) (lf 1053968771944571074) (lf 3424599)) (node (lf 10805780617) (lf 140200551866527) (lf 139104396091565) (lf 13423018008)) (node (lf 125905424130181) (lf 1695949) (lf 206716307046456) (lf 12886278208))) (node (node (node (lf 10134560903) (lf 17047289982) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 2039961) (lf 3326235)) (node (lf 29138736029701) (lf 68723839311931) (lf 13208364209916567142438) (lf 3309933)) (node (lf 10478164998020038606860) (lf 106115557105825) (lf 140203907735759) (lf 105563585773596)) (node (lf 127004935774343) (lf 15906480325) (lf 139105000063164) (lf 12080144436))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 12550856883) (lf 53332690034719) (lf 3260715)) (node (lf 30238247673875) (lf 139101174472861) (lf 128108608659657) (lf 3219847)) (node (lf 105014166282391) (lf 13490495621) (lf 13577312605488510992464) (lf 105563719991326)) (node (lf 385069) (lf 8781650092566125265038) (lf 141304359002361) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 136352327729216) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 1761491) (lf 3162371)) (node (node (lf 113810124972175) (lf 136355548954736) (lf 113810124972175) (lf 113810124972175)) (lf 104465887019174) (lf 140202699514015) (lf 3547567)) (node (lf 7896026205551489900690) (lf 69823216672799) (lf 1958123) (lf 9664552976)) (node (lf 8264866511433774596240) (lf 8486430125394151096454) (lf 2056371) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 14430036119) (lf 3178765)) (node (lf 1234000593027235859) (lf 4228358203) (lf 1062977070778040516) (lf 3211615)) (node (lf 10404369013426501148690) (lf 140200551768223) (lf 8855504637150434525356) (lf 126454038577176)) (node (lf 1026915284316102788) (lf 1695939) (lf 16980598971) (lf 14362673238))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 132503030833321) (lf 6241869851) (lf 3490079)) (node (lf 99516339626131) (lf 35738221912093) (lf 1071984270166999238) (lf 3375473)) (node (lf 6936696433977169445004) (lf 1153027620231151776) (lf 140203773452463) (lf 123155772080156)) (node (lf 127005875298439) (lf 5436465223) (lf 210015244632126) (lf 123157382692916))) (node (node (node (lf 92919001391241) (lf 131956697071716) (lf 92919001391241) (lf 92919001391241)) (lf 11363464596172608667668) (lf 69825498701903) (lf 3326257)) (node (lf 30238247673863) (lf 139100905906333) (lf 132506789404841) (lf 3383707)) (node (lf 7010483411371519295630) (lf 15369543813) (lf 13577312604388730732592) (lf 117658348077086)) (node (lf 1532079) (lf 53331750395921) (lf 141304358969585) (lf 12214689846)))) (node (node (node (node (lf 1597575) (lf 1638595) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 14430134419) (lf 3252619)) (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 855784546461073558) (lf 9371954918370892693662) (lf 3162443)) (node (lf 1253401) (lf 106115691372719) (lf 62129722662989) (lf 86871619387416)) (node (lf 319523) (lf 15638012103) (lf 137454121795762) (lf 876579))) (node (node (node (lf 7231862348606289805445) (lf 15034024032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446959) (lf 1761481) (lf 3277077)) (node (lf 10403111059) (lf 16845873339) (lf 1062977070777794724) (lf 3440993)) (node (lf 102815008776339) (lf 1581121) (lf 69826572574823) (lf 136349643374616)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 9372081034554964132026) (lf 1376363))) (node (node (node (lf 13745036271623) (lf 138552827412566) (lf 13745036271623) (lf 13745036271623)) (lf 106114751733905) (lf 53332555816989) (lf 3162407)) (node (lf 99516071190661) (lf 139101174472891) (lf 1071983720075411622) (lf 3252619)) (node (lf 846764701413179532) (lf 581699) (lf 9372026984762365821102) (lf 131951865233436)) (node (lf 97318121824393) (lf 7449862223) (lf 141304358756543) (lf 131953475846196))) (node (node (node (lf 9887797121270329483268) (lf 15435915366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103366241173652) (lf 69825364418591) (lf 3359031)) (node (lf 47832447049751) (lf 35738356244535) (lf 136905372803301) (lf 3539327)) (node (lf 88521357631633) (lf 56630687883271) (lf 141303419363505) (lf 10604077086)) (node (lf 3288703013) (lf 114912858284177) (lf 141304224751841) (lf 138550679928886)))) (node (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 14094467220) (lf 3350935)) (node (lf 97317584773257) (lf 35737953558553) (lf 193520556818512) (lf 3293515)) (node (lf 1261038683667202056) (lf 140200686117039) (lf 139104396091621) (lf 100065759117336)) (node (lf 95119098552453) (lf 14027399305) (lf 1024101) (lf 16912449571))) (node (node (node (lf 4764803079) (lf 1925320) (lf 4764803079) (lf 4764803079)) (lf 11216124826914795126800) (lf 2040033) (lf 3473689)) (node (lf 15944596496403) (lf 9224227824150620029082) (lf 61029808136231) (lf 3539297)) (node (lf 1286173) (lf 1441187618913452080) (lf 110620845065368920025317422) (lf 10469269532)) (node (lf 96218610196615) (lf 6241755149) (lf 141304224653501) (lf 16912810108))) (node (node (node (lf 110510650499207) (lf 15033262176) (lf 110510650499207) (lf 110510650499207)) (lf 8855301943827497320592) (lf 12839492372788972978204) (lf 3326247)) (node (lf 12147990677) (lf 106115557138605) (lf 66528037642343) (lf 3473785)) (node (lf 88521357615255) (lf 1859779) (lf 62129856913489) (lf 10603487262)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 1153061709118554302) (lf 105565330604086))) (node (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 1499191) (lf 123710025097375) (lf 3522871)) (node (lf 100615582834823) (lf 35738356211743) (lf 128108474212521) (lf 11275468816)) (node (lf 106113677910169) (lf 113812943986823) (lf 132507057660081) (lf 139648580960286)) (node (lf 12685025453) (lf 114912724066449) (lf 141304224555201) (lf 13423345728))))) (node (node (node (node (node (lf 155653) (lf 12885778496) (lf 155653) (lf 155653)) (lf 15906349229) (lf 8855378520966094717072) (lf 9482770506746634698944)) (node (node (lf 87420906365063) (lf 16913358972) (lf 87420906365063) (lf 87420906365063)) (lf 1396146674501730326) (lf 140202699579599) (lf 3440961)) (node (lf 118208171532423) (lf 69823216705591) (lf 893035) (lf 117657408552976)) (node (lf 106113677893777) (lf 127008023044231) (lf 9445818463007429755056) (lf 548899))) (node (node (node (lf 10000343173) (lf 16643981379) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 188022327394326) (lf 3178761)) (node (lf 7674638256168252850312) (lf 66524279119897) (lf 1876069) (lf 3473751)) (node (lf 720660063086346376) (lf 105015642808479) (lf 139104127590605) (lf 117657945423896)) (node (lf 125906229502117) (lf 1679555) (lf 17181909224) (lf 1376323))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 1117015867253129368) (lf 3391773)) (node (lf 10182836931262867980292) (lf 35738221977645) (lf 128108608413863) (lf 3244399)) (node (lf 10478164998020038557708) (lf 141300197728433) (lf 140203907735727) (lf 13087506460)) (node (lf 100617059360903) (lf 13758931085) (lf 140754468831420) (lf 13087703092))) (node (node (node (lf 110510650499205) (lf 126459138850916) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 53332690001999) (lf 3309867)) (node (lf 47830433718291) (lf 103915996946589) (lf 128108608659625) (lf 3391869)) (node (lf 122606352326807) (lf 125907571875973) (lf 13577312605488510992432) (lf 10603749406)) (node (lf 10994736881380318609442) (lf 1712209) (lf 141304359002353) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 1794259) (lf 3187075)) (node (node (lf 113811198713999) (lf 138554572243056) (lf 113811198713999) (lf 113811198713999)) (lf 104465887019158) (lf 9371954918371161194702) (lf 3227975)) (node (lf 7896026202252887867526) (lf 106115691405495) (lf 1925347) (lf 131951059927056)) (node (lf 8265006124671624773784) (lf 8486466154191170060422) (lf 1859795) (lf 15033172003))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 122609976533143) (lf 3293455)) (node (lf 10134659219) (lf 4228341787) (lf 1062977070778040484) (lf 3318163)) (node (lf 87421711769747) (lf 7084410014100092207262) (lf 9298240007368015970476) (lf 10201423896)) (node (lf 1026919682631049348) (lf 1794255) (lf 17114816731) (lf 15033761888))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 16846119067) (lf 3522847)) (node (lf 10537312403) (lf 68723839311917) (lf 1071984270166999206) (lf 3457393)) (node (lf 846764701413228692) (lf 9445602264933595480224) (lf 131407143362735) (lf 125354795368476)) (node (lf 1035923583082487942) (lf 7449747535) (lf 210015244501054) (lf 125356405981236))) (node (node (node (lf 110512261177481) (lf 136354743648356) (lf 110512261177481) (lf 110512261177481)) (lf 99517816152213) (lf 69825498701855) (lf 3375413)) (node (lf 47830433718279) (lf 7084401006900703232156) (lf 136904835915977) (lf 3408255)) (node (lf 8191210140627843104918) (lf 8412634141899923931268) (lf 141303419363565) (lf 123155906297886)) (node (lf 1925295) (lf 62128917192721) (lf 141304358969537) (lf 15772074038)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 1728661) (lf 3260675)) (node (node (lf 44533509398537) (lf 139654889193596) (lf 44533509398537) (lf 44533509398537)) (lf 35737953558581) (lf 1843297) (lf 3195211)) (node (lf 1261021641035644936) (lf 106115691372703) (lf 62129722662957) (lf 10200834072)) (node (lf 1351717) (lf 13490512009) (lf 1024121) (lf 1925155))) (node (node (node (lf 1105927) (lf 15302459492) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 2040023) (lf 3375385)) (node (lf 14161207443) (lf 16845889723) (lf 1892455) (lf 3473761)) (node (lf 120407194820755) (lf 35738356228145) (lf 62129856897071) (lf 138548666662936)) (node (lf 10846928735012479320070) (lf 1679437) (lf 2072701) (lf 1925288))) (node (node (node (lf 13745036271621) (lf 139652339056726) (lf 13745036271621) (lf 13745036271621)) (lf 132504104607913) (lf 68725987057741) (lf 3211559)) (node (lf 10268876933) (lf 103916399665309) (lf 1908841) (lf 3375481)) (node (lf 1302559) (lf 1614019) (lf 9372022478413690945710) (lf 136349911810076)) (node (lf 128104447385737) (lf 14027448519) (lf 140204578824415) (lf 136351522422836))) (node (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 99517749035156) (lf 105785658223678075989245982) (lf 3424567)) (node (lf 47832446984199) (lf 35738356244511) (lf 132506789388489) (lf 83572547584016)) (node (lf 106113677910173) (lf 12027664488512300269574) (lf 141303419347177) (lf 131951999451166)) (node (lf 4094042157) (lf 132506252353743) (lf 141304224751809) (lf 139650191573046)))) (node (node (node (node (lf 1409359877) (lf 15301640259) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 1761367) (lf 3449251)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 193520556802128) (lf 3342667)) (node (lf 10805780631) (lf 140200686117023) (lf 132507057823949) (lf 105563317338136)) (node (lf 125905692598437) (lf 15638012041) (lf 1024053) (lf 17046683683))) (node (node (node (lf 2617434119) (lf 16107765872) (lf 2617434119) (lf 2617434119)) (lf 106114751783081) (lf 1843353) (lf 3490073)) (node (lf 29138736029715) (lf 1548349) (lf 1612349146718330950) (lf 3359079)) (node (lf 51131384569877) (lf 106115691421857) (lf 140203907735783) (lf 11275567132)) (node (lf 127005338443943) (lf 14027432133) (lf 140754468946156) (lf 17047027838))) (node (node (node (lf 92919001325703) (lf 131956428636256) (lf 92919001325703) (lf 92919001325703)) (lf 12282405043) (lf 1826911) (lf 3162411)) (node (lf 12147925125) (lf 106115557138589) (lf 66528037642341) (lf 3506553)) (node (lf 88521357615247) (lf 13758963909) (lf 62129856913457) (lf 11275583518)) (node (lf 1044928033423917192) (lf 13893165199) (lf 1153061709118423230) (lf 12214362166))) (node (node (node (lf 112710479093893) (lf 16107044971) (lf 112710479093893) (lf 112710479093893)) (lf 34638441930775) (lf 140202833862815) (lf 3277117)) (node (lf 100615985488019) (lf 69823350956087) (lf 136905372803241) (lf 98965710602256)) (node (lf 106113677910161) (lf 127007083520135) (lf 9445818464107210014928) (lf 1376291)) (node (lf 15906250925) (lf 132506252353741) (lf 141303956250849) (lf 117660629778496))))) (node (node (node (node (node (lf 155655) (lf 15772155968) (lf 155655) (lf 155655)) (lf 15906218125) (lf 8855446076609906933904) (lf 9482770504547611443392)) (node (node (lf 113809185431687) (lf 17046683755) (lf 113809185431687) (lf 113809185431687)) (lf 11437260579666835849238) (lf 122609976598687) (lf 3506497)) (node (lf 118209782145159) (lf 69823216705567) (lf 909419) (lf 125353990062096)) (node (lf 123708011454621) (lf 8486466157489772093634) (lf 2056419) (lf 1597475))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 1540282755446259734) (lf 3211529)) (node (lf 7674638256168252833928) (lf 66524816023577) (lf 130307766132901) (lf 3490135)) (node (lf 1269787) (lf 140200551833775) (lf 139104127590573) (lf 123155503644696)) (node (lf 125906229436549) (lf 1794253) (lf 17114833147) (lf 1597608))) (node (node (node (lf 13355786375) (lf 125358687682646) (lf 13355786375) (lf 13355786375)) (lf 106114751766697) (lf 1794139) (lf 3490077)) (node (lf 99516071190675) (lf 35738221977629) (lf 127008828350631) (lf 3285391)) (node (lf 88521223397525) (lf 869299194305052832) (lf 132507191861423) (lf 13423050780)) (node (lf 127005875364007) (lf 15906480269) (lf 2089087) (lf 13423247412))) (node (node (node (lf 92919001325701) (lf 15301697636) (lf 92919001325701) (lf 92919001325701)) (lf 12550824083) (lf 69825498701911) (lf 3326251)) (node (lf 30238650343447) (lf 139100905971885) (lf 136905372803303) (lf 3416479)) (node (lf 105014032031895) (lf 15369609413) (lf 13577312605488510795824) (lf 13087522846)) (node (lf 1433773) (lf 62128917192783) (lf 141304359002337) (lf 125356540198966)))) (node (node (node (node (lf 1597573) (lf 139650862661696) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1728659) (lf 3195139)) (node (node (lf 783713206245908614) (lf 139654083887216) (lf 783713206245908614) (lf 783713206245908614)) (lf 100617260679318) (lf 8265145767599913156766) (lf 3293511)) (node (lf 7896026205551489900678) (lf 106115691405471) (lf 2056427) (lf 136349106503696)) (node (lf 8265006124671490523280) (lf 8486466157489704943750) (lf 1859763) (lf 15301640227))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 999917328870719638) (lf 3457297)) (node (lf 10403094675) (lf 12819341499) (lf 1044961022799544484) (lf 3375457)) (node (lf 102815008792731) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 15771828248)) (node (lf 1368103) (lf 1925327) (lf 17114816699) (lf 15302197348))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607917) (lf 1126021967331868826) (lf 3227941)) (node (lf 12147925139) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 3482023)) (node (lf 846764701413228684) (lf 1153027620231053472) (lf 140203773255855) (lf 126454307012636)) (node (lf 1035927981531652230) (lf 6375989319) (lf 1720444884026638398) (lf 126455917625396))) (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (lf 103915996881045) (lf 69825364451415) (lf 3391797)) (node (lf 47832447000599) (lf 9298023808194401632412) (lf 136904835915945) (lf 3441023)) (node (lf 8191210140627843072142) (lf 1630279) (lf 132507192107217) (lf 125354929586206)) (node (lf 128655344124076) (lf 12396716465226540220432) (lf 141304358904001) (lf 131953610063926)))) (node (node (node (node (lf 106662426886276) (lf 14362894422) (lf 106662426886276) (lf 106662426886276)) (lf 7449468967) (lf 14161584277) (lf 3293443)) (node (lf 10035389090457605750796) (lf 31339772813337) (lf 53332690051153) (lf 3244363)) (node (lf 1261038683667218452) (lf 140200686117047) (lf 62129722466349) (lf 11275534360)) (node (lf 10773348923200854310916) (lf 15638012101) (lf 991333) (lf 16107044899))) (node (node (node (lf 1006706695) (lf 15436677222) (lf 1006706695) (lf 1006706695)) (lf 62126769446957) (lf 1761433) (lf 3408153)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 61029942616103) (lf 3490145)) (node (lf 120409073901723) (lf 1441187619047702584) (lf 69826572574799) (lf 139648178307096)) (node (lf 10847144907794593103878) (lf 6241787981) (lf 1711436585126035516) (lf 16107503728))) (node (node (node (lf 1188959098322862084) (lf 125359358771296) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132503030800529) (lf 53332555702301) (lf 3227943)) (node (lf 12147957909) (lf 139100906021045) (lf 62129454243941) (lf 3424633)) (node (lf 10551960982613777399830) (lf 1630403) (lf 1974385) (lf 138548935098396)) (node (lf 792726454291169416) (lf 16040730831) (lf 140204578824383) (lf 138550545711156))) (node (node (node (lf 95117487743109) (lf 136354877866086) (lf 95117487743109) (lf 95117487743109)) (lf 846776247694688404) (lf 123710025195679) (lf 3473719)) (node (lf 100615582834835) (lf 69823350956091) (lf 132506789388457) (lf 85771570872336)) (node (lf 123705863954589) (lf 12027736546106338197510) (lf 141303419347153) (lf 136350046027806)) (node (lf 7315267629) (lf 123709085573265) (lf 141304224686305) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 52232641372183) (lf 3514795)) (node (lf 7674566190327676371080) (lf 66524279136281) (lf 1153045214564843680) (lf 3178833)) (node (lf 10268893321) (lf 105015911309471) (lf 132507057823917) (lf 10201096216)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 827445) (lf 12080971828))) (node (node (node (lf 4764917767) (lf 16644636792) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 2040009) (lf 3522841)) (node (lf 15944596496389) (lf 35738222026805) (lf 1612349146718330918) (lf 3424615)) (node (lf 10478020865789331144716) (lf 141300197744817) (lf 132507192058063) (lf 98966515908636)) (node (lf 100616656707719) (lf 15906513101) (lf 1153060609606910140) (lf 100067638165556))) (node (node (node (lf 110512261111943) (lf 136354475212896) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 53332690034775) (lf 3195179)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 132506789404901) (lf 3539321)) (node (lf 105014166282395) (lf 125907840344261) (lf 62129856716849) (lf 98966650126366)) (node (lf 1044931881915957384) (lf 16040845519) (lf 1153061708313116862) (lf 13087719478))) (node (node (node (lf 918828891648401540) (lf 16643981419) (lf 918828891648401540) (lf 918828891648401540)) (lf 31339772698647) (lf 140202699612375) (lf 3350935)) (node (lf 118208171532435) (lf 35738356146207) (lf 132506789159081) (lf 100065222246416)) (node (lf 123708011454623) (lf 127008023109831) (lf 9445818464107210014896) (lf 12080021539)) (node (lf 12684992677) (lf 123709085556881) (lf 141303956250817) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954281152576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 8855446076609772716176) (lf 9482761497348356702400)) (node (node (lf 96217938927759) (lf 17047576702) (lf 96217938927759) (lf 96217938927759)) (lf 105015642742935) (lf 140202699579551) (lf 3522881)) (node (lf 7895918115861830975622) (lf 69823216672815) (lf 1941739) (lf 126453501706256)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 2056403) (lf 1638435))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 1540282755446259734) (lf 3326217)) (node (lf 1812111379) (lf 1531963) (lf 130307497435301) (lf 3277149)) (node (lf 10404369013426501156891) (lf 140200551833759) (lf 139104127393965) (lf 125354526933016)) (node (lf 810742502202318980) (lf 1925325) (lf 16980599003) (lf 1638568))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 97318390276241) (lf 6376104027) (lf 3522845)) (node (lf 10268876947) (lf 68723839311925) (lf 131407143297191) (lf 3342703)) (node (lf 103914386186389) (lf 1153027620231151792) (lf 140203773452495) (lf 117658213859356)) (node (lf 127005338427527) (lf 1062963875027648652) (lf 210015244632158) (lf 117659824472116))) (node (node (node (lf 110512261111941) (lf 15772450916) (lf 110512261111941) (lf 110512261111941)) (lf 1482805) (lf 53332690001951) (lf 3178801)) (node (lf 47830836387863) (lf 139100905971869) (lf 132506789404873) (lf 3359103)) (node (lf 105014031999119) (lf 13758931077) (lf 13577312605488242360368) (lf 13423067166)) (node (lf 1532077) (lf 62128917192781) (lf 141304359002305) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 1638467) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 14698602707) (lf 3227907)) (node (node (lf 927837191354310790) (lf 138555109113976) (lf 927837191354310790) (lf 927837191354310790)) (lf 104465886920854) (lf 9371954918371161194654) (lf 3342663)) (node (lf 7896026205551422750854) (lf 140200686117051) (lf 1941613) (lf 85772107743256)) (node (lf 303139) (lf 13490512069) (lf 1728691) (lf 15435874339))) (node (node (node (lf 13221798021) (lf 14362935382) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 1843415) (lf 3391763)) (node (lf 14161191059) (lf 12685107379) (lf 1062975421309026468) (lf 3408225)) (node (lf 120407194837147) (lf 9371806279240076607646) (lf 1957999) (lf 131951596797976)) (node (lf 56628540203047) (lf 1794243) (lf 16846119099) (lf 15436415078))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 68725987057755) (lf 3309861)) (node (lf 10537345173) (lf 106115557187765) (lf 1071984270166769830) (lf 3539313)) (node (lf 846763051944411276) (lf 1153027620096835744) (lf 8855513644349823500462) (lf 10469859356)) (node (lf 92919941079177) (lf 7449731143) (lf 141304358887615) (lf 12080472116))) (node (node (node (lf 7379382255801213173892) (lf 139653278580836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103366241173668) (lf 52232909938719) (lf 3506485)) (node (lf 47832446984211) (lf 1564735) (lf 128108608430249) (lf 3506559)) (node (lf 8191210140077751713934) (lf 56630687948871) (lf 132507192107185) (lf 126454441230366)) (node (lf 1417261) (lf 132505178595529) (lf 141304224751857) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 1613973) (lf 3326211)) (node (lf 97316510998665) (lf 66524279136309) (lf 193520556818524) (lf 3260747)) (node (lf 1261038683667218440) (lf 106115691307167) (lf 110016824868412175078228012) (lf 98966247473176)) (node (lf 99517413531813) (lf 13490495625) (lf 991285) (lf 16643981347))) (node (node (node (lf 2617319431) (lf 1638507) (lf 2617319431) (lf 2617319431)) (lf 62126769446929) (lf 1843401) (lf 3424537)) (node (lf 1220629) (lf 16845856923) (lf 57731273252903) (lf 3514795)) (node (lf 981886983952629915) (lf 1441187619047669808) (lf 69826572574767) (lf 86871887822876)) (node (lf 100617059377319) (lf 7315628109) (lf 139105067180221) (lf 16644374648))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 8855301943827497320616) (lf 68725987057693) (lf 3309863)) (node (lf 10537312389) (lf 139100906021021) (lf 66527500755045) (lf 3449251)) (node (lf 10551960982613777367054) (lf 1728707) (lf 62129856946257) (lf 139648446742556)) (node (lf 1044931881915957412) (lf 14966972615) (lf 1153061709118554334) (lf 139650057355316))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 103366241058964) (lf 140202833862871) (lf 3506487)) (node (lf 100615985504407) (lf 35738356211759) (lf 136904835899561) (lf 9663963152)) (node (lf 88521357598865) (lf 127007486189767) (lf 141303419347121) (lf 138549069316126)) (node (lf 11879686309) (lf 132505178579145) (lf 141304224686273) (lf 13087801408)))) (node (node (node (node (lf 2483134469) (lf 15436636262) (lf 2483134469) (lf 2483134469)) (lf 16040468655) (lf 188022797295686) (lf 3547567)) (node (lf 7674638247921714299016) (lf 35737953542169) (lf 15504023779) (lf 3359063)) (node (lf 10805780629) (lf 140200551866551) (lf 139104396091597) (lf 13087473688)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 2039929) (lf 12215189558))) (node (node (node (lf 4765048839) (lf 16913072252) (lf 4765048839) (lf 4765048839)) (lf 132503030849705) (lf 1646745) (lf 3293467)) (node (lf 29139004497941) (lf 35738222026781) (lf 1612345848116068390) (lf 3457383)) (node (lf 10478164998020038606868) (lf 141300197744801) (lf 132507192058031) (lf 100066027552796)) (node (lf 127005875314855) (lf 14027432077) (lf 140754468946108) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 138553498501216) (lf 84122371432581) (lf 84122371432581)) (lf 12148170899) (lf 69825498701915) (lf 3244331)) (node (lf 1237015) (lf 139101174472877) (lf 136904835916005) (lf 3187075)) (node (lf 122606352326811) (lf 15369576645) (lf 62129454063665) (lf 100066161770526)) (node (lf 1044931881915941000) (lf 16040714383) (lf 1148555359906676926) (lf 13423263798))) (node (node (node (lf 918828892453707908) (lf 16644923512) (lf 918828892453707908) (lf 918828892453707908)) (lf 1396149973103861798) (lf 122610245099679) (lf 3375425)) (node (lf 118209782145171) (lf 69823350956079) (lf 136904835670185) (lf 105562780467216)) (node (lf 88521223381137) (lf 118211393151111) (lf 8892402629997261095088) (lf 12214255651)) (node (lf 11611185293) (lf 132505178546321) (lf 141303956119745) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7a44ac2f90669 0x118c20f48978536 0x13643f6489986de 0xaec2e0489b8fce) (w 0x18dc36b86b0913b 0x227e12d828a8d63 0x7b2450c3090b95 0x1f2187c30f0632)) (q (w 0x119c212407d8786 0x228e374869e8633 0x18cc452c6e90ce1 0x454454c281114f) (w 0x228623588a09157 0x132a371c6e50dc5 0x3b408a48ad8b1a 0x22c629885c8915f))) (q (q (w 0x9d40cf81970a51 0x22ce2c784150782 0xec403f8085013d 0x22de4518632916b) (w 0x1bb42e548b98842 0xec230dc6a10c36 0xa0245dc47908ea 0x16942dd48bd81e2)) (q (w 0x230637486e6917f 0xc62461c61b0841 0x178445f431981ce 0x1f5428c87ca918b) (w 0x17c43fe48c78fa2 0x17fc40548c98be6 0x7b22ffc8c910be 0x1f12464c30d062e)))) (q (q (q (w 0x23363e988cb887a 0x2024467c43d0ff1 0x234e21f883c91a3 0x10f439048d58882) (w 0x236646a873111af 0x236e1af819f0961 0x1abc321c6e50c85 0x237621f87c48d5f)) (q (w 0x237e2d285e70b7d 0x23862f585e11015 0x238444985f31019 0x1ffc28c88be91c3) (w 0x1b8434948e3900e 0x239e2d285be91cb 0x1cd4474c2dd11bd 0x1ba435648eb8e66))) (q (q (w 0x1264477c6e711db 0x23ce26c856691e3 0x23d630e86b50931 0x179c40448f78d0a) (w 0x23e6470888f1122 0x1a8e35f86cd0d45 0xa2a47dc327051d 0x146425448fd864e)) (q (w 0x10fc3fc48ff86be 0x23b6476869e9203 0x1ad2481c1bf0999 0x241634286b58d6e) (w 0x16f2483c61d0ddd 0x96c47e49098b4a 0x67c43381ec9217 0x10fc3ef490d832e))))) (q (q (q (q (w 0x244617d85ca921f 0x19fa489c29b04fd 0x179447349158dd2 0x2466452867e922f) (w 0x7b248dc19703d9 0x94c1a7491d848a 0x248628785c0923f 0x1f12491c0d50f39)) (q (w 0x14642e1492581aa 0x191630e8644924f 0xe7c33186ab0d31 0x6f4146492983c6) (w 0x33412f82709257 0x24be0668014925b 0x9da498c253068d 0xb742df4933832e))) (q (q (w 0x5e418d834c926b 0x24e615d85be926f 0x19960f186190cc9 0xc4c49dc1bd051d) (w 0x65c1878346927b 0xb9c2df493f85ba 0x250e2d481ec9283 0x7b24a2c25b04e1)) (q (w 0x1b94336494783ee 0x209641280148cdb 0x1c9a4a4c51f0b85 0x133a4a5c72f09b6) (w 0x6dc147494d837e 0x254618f81ec929f 0x1062373c9150dcd 0x67c1af82750b1e)))) (q (q (q (w 0x254e2f085a2922b 0x1b5634186d70da9 0x4f235dc6e90d75 0x1ba6134866f0c8a) (w 0x772331c66303c5 0x77a4aac4ef0382 0x160a4abc245032e 0x10824acc5210492)) (q (w 0x1ab434fc6210d3e 0x524aec49912b7 0x11944ae47658eca 0x13f412981dc92bf) (w 0xdf41bb882e92c3 0x259648c833492c7 0x20ca4b3c5991065 0x36c49749698b3a))) (q (q (w 0x25ae17d827e925f 0x9fa4b6c67f0669 0x14aa4b2c2fb12ca 0xd7c256496f8782) (w 0x16be2d7859092e3 0x19dc30e86a5083d 0x25ce17d846504fe 0x1bb4350c6d70d41)) (q (w 0xcda4bbc41f12eb 0x16942eb49798602 0x1bb436b867292f7 0x1c42339c5cb04fe) (w 0x8040ef497d81e2 0x9da4bfc52b03f6 0x12ac25685b9082e 0xb940f64981833e)))))) (q (q (q (q (q (w 0x246c139498385aa 0x261612d82729237 0x11324c3c465083d 0x9740f64989825e) (w 0x263629184a89317 0x263e13285a90b21 0x7b24c8c29304fd 0x172a4c9c2d705d2)) (q (w 0x186430b499591de 0x186612f80b48c2f 0x12b40fd857712dd 0x25be0cf84ab03be) (w 0x9c418e81fd03d9 0x265e12d889f04e6 0x172a4ccc6b70d49 0x9840f6499b85de))) (q (q (w 0x264617d8990933b 0xa0a4cfc4c30b45 0x1876352861d0cee 0x16b40f649a1884a) (w 0x268607689a09347 0xce24d2c43d0f4d 0x26843ec49a7845a 0x18f630f863c9343)) (q (w 0x1a4d4c3eb0931 0xd1a307c6110c1e 0x5aa308c2210436 0x103c2d749ab825a) (w 0x26b606f81148b5f 0x26be0e2899d0515 0x19e24d8c25b04dd 0x97c00a46798c3e)))) (q (q (q (w 0x26d60dd81ec9367 0x78a4dbc29912d5 0x6fc3ef465f8cbe 0x6fc3f949b98f4e) (w 0xe7a4ddc2990f76 0xb3c0f646958d2a 0xb8c16981ec937b 0x9c40ce89b285a7)) (q (w 0xac448d42e384ee 0x1b2a48dc50d0b12 0x1ace35986cb8d9a 0x26224d9c49b0ad2) (w 0x7b24dfc5ab0902 0x187c36749c1848e 0x9c230fc6870ad2 0xa643de49c383fa))) (q (q (w 0xa543df49c5853e 0x168a4e2c9c50fb2 0x17cc2d149c78bde 0x272e1f587009393) (w 0x1a4e6c5250955 0x108a304c60b0c12 0x273e076860b8c3a 0x274645788b70845)) (q (w 0x1a9635289070b8d 0x268a483c0df0849 0x12042ef49a38a1a 0x27560bd834493a7) (w 0x1e824ddc9bb11c1 0x6fc3dd49d7837e 0x4be09783b093b3 0x1a0c31bc6d70c6d))))) (q (q (q (q (w 0xcdc4eec11513b7 0x278613082b893bf 0x17624f1c2f90509 0x39c3af49e58b4a) (w 0x1fec23289a093cf 0x27a633f83389343 0x1e9a4f5c4330f51 0x212a4f6c43d037e)) (q (w 0x27be3f5880512e6 0x20ba4f8c55d0931 0x25ce1b687df12e6 0x10f44b989c51341) (w 0xdb44f689c50866 0x267c2f988d7035a 0x10cc4e7885292e7 0x26ec0d6836d0fe6))) (q (q (w 0x267c2d989730bc2 0x17844b989d911ae 0x260c1714973933e 0x221c3dd89a18376) (w 0xd54025892f0bc2 0xd542198386910f 0xa6421989ee9377 0x6fc4d087eb100a)) (q (w 0x25cc4978887134a 0xdb41aa899f0be6 0x1fae46b804b035a 0x97c20c80270029) (w 0x7e413981df0b1e 0x201649782e3032e 0x16440ce840d0029 0x20144c5892f04e6)))) (q (q (q (w 0x10cc21e8387075a 0x130c0dd82e31236 0xd54025892f098a 0xeb62cc87ac85c7) (w 0x12b2171c2e31349 0x276c08b44c386d2 0xc9c2ef44c58672 0x18843388282900b)) (q (w 0x1fac2cd87f08c43 0x10cc4e788508ce3 0x235c0d6836d0b36 0x1262338c6710fd6) (w 0x1d9a443c42511da 0x166c3dc48ed81ce 0x19c40df87eb1237 0x1ea423287ba8fd7))) (q (q (w 0x10341318590925f 0x32c09580b492e7 0x1e724cfc40d04c6 0x1f123f5c2e30fd6) (w 0xb8c3f581bf0ce2 0xb8c3e2467186ee 0x275c3ec42e386ee 0xa541bb89b88fd7)) (q (w 0x26ec46b867105c6 0x126a171c43d0096 0xb8a338c337120a 0x17c04e42e38882) (w 0xadc15a859080bf 0xe7c47286a8856b 0xb644de42b788e6 0x1aa60fe82ec88e7))))))) (q (q (q (q (q (q (w 0x5b40b583db025d 0x158a097c3551176 0x277419c416b8a1e 0x11c418085ca9177) (w 0xd24120847291cb 0x7dc1374905869a 0x26860fd85bd0b12 0x171a4dcc0870145)) (q (w 0x1b5c37649bb8a62 0x17ee2fd85a2937b 0x273e0f281e70659 0x275e26f849f0999) (w 0x27660058009020d 0x11ca4edc07702a1 0x9ba4eec2dd1106 0x27b60f3825d0352))) (q (q (w 0x27be024804b0519 0x132a4f9c3d90aa1 0x26f435e49f5893e 0x1afe36686be937b) (w 0x27de297836d09a1 0x9cc13882ad0d51 0x27e602484d08d53 0x11cc464821b0699)) (q (w 0x92c46449fb85b2 0x8aa4fec349069e 0x27ec4648241010e 0x27ee4fe82d908e6) (w 0x13324ffc58904e1 0xa22500c1ad06da 0x228c3694a03838a 0xc2c0f64a058842)))) (q (q (q (w 0x282609682b8940f 0x16f2505c9750841 0x8744a34a0d8a32 0x283e02284cc928f) (w 0x9c413b825d128d 0x16341374a11869e 0x9ca50ac4ab1427 0xf1403f4a178b1a)) (q (w 0x185e30b800680ff 0x5b250cc1c90519 0x20c0514a1b810e 0xcb6156832c943b) (w 0xbb24a8c32512a1 0x6941394a1f83d2 0x288e11182889443 0x28962d283250bb2))) (q (q (w 0x96c44f82210519 0x1b9e37385cc944f 0x28a62d48a2703d9 0xcb644f8a270659) (w 0x177a4e1c9c304e5 0x1a243434a2b8a5e 0x28b64a8889e8d0f 0x28be2388a0b11c9)) (q (w 0x9c451389970659 0x8042e1432d84b6 0x28c604483e0932f 0x28ce12d8a251305) (w 0x426086800f0211 0x4360be88c90699 0x1c9a51ac0470511 0x1b5c35e4a3789be))))) (q (q (q (q (w 0xb7c16881ec8d7b 0x28e624f84c88daf 0x192a51dc313051d 0x150c4d1464b8d12) (w 0x23f251ec5dd0bb6 0xd3a51fc25b01ee 0x12ba520c2d9049a 0x176a521c5bb0b0a)) (q (w 0x29164d181ed0642 0x28442c485070b79 0x284616e834904e2 0x16c203ec02b00f9) (w 0x14242a9450d8a1a 0xe361aa838c8aa7 0xe122a7c5090a9d 0xd541c4438586aa))) (q (q (w 0x12861ac84a08713 0xdaa1c3c355070d 0xd541c5436b86a6 0x154628485508717) (w 0x14aa294c5070a51 0x141c296452b8a0e 0x142628489f28a5b 0x6ca28bc5030a2d)) (q (w 0x6440da41b38322 0xdce1a88372836b 0x14e21bac35106e9 0x63c0ca45398a0a) (w 0x656080893c831f 0x278a2d8c05d12a9 0xb944d0493d81e2 0x25fe283897e92ab)))) (q (q (q (w 0x27f2097c175025d 0x141c45949a182f6 0x278e0bd89fa9167 0x1a45ac0111169) (w 0x183400346158c2a 0x1e30980068c1b 0x78a054c62f0151 0x19740f146138cb6)) (q (w 0x78e33081e28c5f 0xe7a32dc691073d 0x1a5c1cf465d8d26 0x1a4634c839e8cc3) (w 0x2a21cfc69b073d 0x1b3431640a98dca 0x18ee35b863a8c5b 0x191a324c6b70c91))) (q (q (w 0x1b7c32846478d12 0x184e36f86128ca3 0x183232dc6df0cb5 0x1b84317460d8dc2) (w 0x1976370865c8c5f 0x1952326c6d10c99 0x1b4434546558da2 0x1e36280068d13)) (q (w 0x19820f1c6c503c5 0x1aac31546618d8a 0x18fe355863e8c57 0x1852345c6ab0d19) (w 0x1aac34846158d56 0x190633e86408d1b 0x189a32cc67d0cb1 0x19f433446278cfa)))))) (q (q (q (q (q (w 0xea61d480148cd3 0x521abc3570029 0x1e1400a435386a6 0xd561aa80148cfb) (w 0x521acc3590029 0xebc00a43a38746 0x1a463d28014875f 0x52349c81d0029)) (q (w 0x1fdc00a46979022 0x1a6e41480148d33 0x52355c82d0029 0x205400a46b79042) (w 0x1b363ee80148d8b 0x52368c81f0029 0x206400a46df8e3e 0x1b963e180148dc3))) (q (q (w 0xec200ac7430029 0x341d840138026 0x4600883b0801b 0x25ba1d8c9af051d) (w 0x2445a471f89ee 0x4400988248e87 0x22f23c2c87f001a 0x19e414047a585f2)) (q (w 0x92417547c38de2 0x170c2dd85830b52 0x16fa3eec4f50a32 0x204629487f78406) (w 0x6aa12cc21d04b1 0x13bc2d881db03ee 0xbb413848158382 0xbb62c485ad1386)))) (q (q (q (w 0x67c40cc25f04e5 0x207e4a8828a903b 0xcaa410c6d50669 0x16944bd85db044e) (w 0x20a60ce82728657 0x136c3e5482d84b6 0x136c44648b58fa2 0x136c3f648bd90de)) (q (w 0x136c419496f8fca 0x135c26d8872935f 0x204640885ba93e7 0x164c4fdc59510d9) (w 0x16542cb87ca93fb 0x3e407a8690948f 0x292e287889c9493 0xd24120824b140d))) (q (q (w 0xc441a64a07869e 0x134429785c8949b 0xb41374a4f8b0a 0x27b64f6825d14a3) (w 0x170c2df81fb1285 0x294e2d285da9287 0x9c401682010351 0x170c2df858904de)) (q (w 0x9744f6827094ab 0x92c12081ec93db 0x295e070860e8497 0xe7a52cc45f0b95) (w 0x15a252dc3e507ce 0x118424b49219242 0x297612e8a0888c3 0x297e28185050ac5))))) (q (q (q (q (w 0x169c23f840f1311 0x104407e80b4881f 0x324095825f016b 0x1a3436085168193) (w 0x1b0647784968a2f 0x125a477c0e10501 0x121c529445f88be 0x1fcc18d875e94c3)) (q (w 0xc4c18a877894c7 0x16a42df4a6394c6 0xb340f1867a94cb 0x1e003863083c7) (w 0x1d02166c45108bd 0x12f222fc6ff02e2 0x2e430a46318a62 0x299e29884ba8cf7))) (q (q (w 0x18e03980630149 0x2872534c5e714a5 0xc142e54a1d80b2 0x295e0748a56860b) (w 0x172a535c0b70831 0x28744124a6d9182 0x83c2e64a6f80c6 0x196c34e4a71841a)) (q (w 0xc9c52943ed87da 0x19a6334839e8d3b 0x12fa003c0070185 0xf4425d403d807a) (w 0xb744a240c3879a 0xee01d803c87a3 0x26c201ec63d0db9 0xc541a34a7385ba)))) (q (q (q (w 0x1f642fb87ec94eb 0x2e422c4a778fe2 0x1a54330860f0d4e 0x29ee2c485be94f3) (w 0x14142e34a7d84ea 0x2a0617a85ca94ff 0x2a0e2f185e7100d 0x1062542c03d0b41)) (q (w 0xf2c2e34a878812 0xd4a544c4690932 0xbcc19a4a8b805e 0x33434942f38582) (w 0x4c0088692951b 0x36c34d4a8f801a 0x102406c84189523 0xce436a85a09527))) (q (q (w 0x2a5623485ca8dab 0x242254bc0e50505 0x239a54cc2e50a42 0x7142654a9b8bc6) (w 0x178c54c4a9d8a7e 0x3400886c4953f 0x29ba362c84b0026 0x16142ef484b82e2)) (q (w 0x2a86204842c94df 0x1702373c6e7066d 0x22941404aa38b52 0x17b41878a3c954b) (w 0x2a9e18d85dc947b 0x7b2554c52f0b8d 0x16a426684c90446 0x170c2df85210b0a)))))))) (q (q (q (q (q (q (q (w 0x15be2b785bc9557 0x172a556c5a90b79 0x89c52246c18d82 0x2abe54c8a5312f6) (w 0x16f2558c53f099d 0x2ace0f689830a42 0xdaa55ac0111515 0x16142654ab7801a)) (q (w 0x45c45382849573 0x21042438766914f 0x2af62f08a529577 0x278c482822708e5) (w 0x126a482c17b1342 0x90c0f649e387d2 0x2a64187424d849a 0x2afe12683469533))) (q (q (w 0x2b0608c86b10931 0x1c02561c2db04ed 0x241641c8767120a 0xd52562caa50cfd) (w 0xbec5524ac7819a 0x128628584a0954b 0xbec552867f066d 0x294652882709593)) (q (w 0x294c4bd82270a9d 0x2b3628f88be9597 0x280a567c0870141 0xb4c1384a038646) (w 0x3943b44ad181b2 0x2afe4f68abe95a7 0xa0256ac3d50aa1 0xdaa56bc0e505f2)))) (q (q (q (w 0x30c24c4ad98782 0xdce01f83728187 0x2b6e07282f902ad 0x2b7617b81af04fd) (w 0x295c56fc1b10505 0x295e331865f0c2a 0x30c1e583c90975 0x2b8611983388187)) (q (w 0xe1a571c1b70511 0x10ae02483d70856 0x1082572c6b50db5 0xf5c1c64ae781e2) (w 0x2bae2ca87ac95d3 0x1eda576c5930f71 0x23044584aef8b26 0x2bce491827095e3))) (q (q (w 0xa3257ac4710841 0x14642dd4af784b6 0x2bee2cb87b695f3 0x283a57ec3d3070d) (w 0x2bbc3dc4a0f8086 0x2c064ad849695ff 0x1af637686bd0979 0x179c4f24b038b9a)) (q (w 0x2c1e1f58568960b 0x26ce11b83eb1365 0x292612d8a211491 0x12b2584c5310b99) (w 0xf8c1ce4b0b942e 0x9cc4e181a8961b 0x2c4626c87b4961f 0x1702047c3db011d))))) (q (q (q (q (w 0x165c3ce4b138a4a 0x1e7449183d0962b 0x2c5e22087b70b2e 0x2bba58cc45b0bb5) (w 0x2c6e3dc8aef8882 0xb745764b17962e 0x14740d184aa963b 0x2c6e16e8b1a963f)) (q (w 0x2c8614b84410f6d 0x2c5c3cf8b1b0f3a 0x2c5c590879e9637 0xbc2538ad8962f) (w 0x16242c785c10832 0x99c491827704e2 0x2c6c21f8aef0f72 0x2bbc58b879c95df))) (q (q (w 0x1e7412d8af295df 0x11043db82a1112e 0x168a579caef0f42 0xb8c2654b1789ca) (w 0x119c24c42e38992 0x2c861b689869637 0x260c5138a4915d5 0xa8444b879d1246)) (q (w 0x1e843d984410f6e 0x225e57f8af315de 0x17a4278c4f10b45 0x225e22088969247) (w 0x288a524c0df0841 0x4043484a23844e 0x26943db4aef81f6 0x225c38a82a515e7)))) (q (q (q (w 0x36c066869095ff 0x96c51a889e9647 0x13c62f784f0946b 0x237a592c041013d) (w 0x11c3484b2785c2 0x2ca614582890156 0x68c5754b2b84b6 0x2cac188830b03da)) (q (w 0x1ecc1e88a7314a2 0x1e7c12d8aff0f42 0x1c54151879d053a 0x2c743db8aed112e) (w 0x1c543db82a30f3a 0x225e57f87a1112e 0x2bfe26f849f05c5 0x225a58ec5fd0b45))) (q (q (w 0x12fa44bc7a7087a 0x288c4d146a38d46 0x2cae4a885dd0bb6 0x11c631984710d3d) (w 0x251e4d8830b128d 0x2c024bac9751375 0x9fa596c44f08ba 0x3b42114b2f8322)) (q (w 0x2cce45286d29663 0x2a2a59ac49f0b21 0x2a2e13b827104be 0x45259bc0bf0229) (w 0x2a2c20c4b398532 0x2cf614c83369677 0x2cfe23282fb0c35 0x2bfa5a0c43d101d)))))) (q (q (q (q (q (w 0x150c2ee4b438a5e 0x2d1e114816c968b 0x10fc4098b310e39 0x1b4c451880f0862) (w 0xd7c4074b4986a2 0x2d2e20c85951036 0x13225a6c5951035 0x2d3e2a3837786ee)) (q (w 0x170a5a8c19f04ed 0x129c20c4b5385c2 0x2d5e0cf87a296ab 0x2d662a084890bb9) (w 0x2d6e36988a31661 0x14942d282df0b79 0x1936326818e96bb 0x67c5afc49f12e1))) (q (q (w 0x2d8e1af84b096c3 0x108c45bc8b70229 0x109e45b842696cb 0x48a45bc2950501) (w 0x27425b3c17700d2 0xcd24e8c0ed06a2 0x19fc44a4b69958a 0x2db61e0852896d7)) (q (w 0x554324c6490ced 0xa640728ad705f2 0x2dbe081842c82ab 0x168a5b8c5190955) (w 0xd7c2544b7389ee 0x13fe27f85a296eb 0x26ea5bbc4651221 0x16c0ee4b7988ca)))) (q (q (q (w 0x204e218881296f7 0xd125bec37f0859 0x10fc4074b7f9192 0x2e0e36985a09703) (w 0x9325c2c2530b05 0x14645564b878b52 0x2e26102852a955b 0x12b25abcb570959)) (q (w 0x1e40a64b8b893e 0x2e3617d8280829b 0x1722295c2030a55 0x23c42e64b8f85f6) (w 0x2e4e27d85a29723 0x16025cac0790149 0x178c5574b9787de 0x16842698b56955f))) (q (q (w 0x1f045a5858b1692 0xa74407835f0b2e 0x1f065a088230fb6 0x1f0405b89d11025) (w 0x208c3ed829d101e 0x2d044118b4d1682 0x15162a2857c8f83 0x1f6e1eb83d90bad)) (q (w 0x1c72409c467092d 0x1f063e0871d9702 0x76a4e8c0c51039 0x178c2dd4b41837e) (w 0xa2a5a4c5a50a32 0x6fc1464b4b8b1e 0x2d5e06a8272969b 0x2e061a88467083d))))) (q (q (q (q (w 0x69a5ccc4e5138d 0xc9c1484b9b83fe 0x2e7e0cf8984973b 0x29725d0c4170959) (w 0x87c2a84a5d8642 0x67c12e826e9747 0x247611d891c974b 0x264c29f823f0af9)) (q (w 0x8fc0ee4ba78b86 0x111c1cf4ba98376 0xbc0d34bab876e 0x69e1738740805f) (w 0x9b40ef821b03b5 0x8540d94bad9306 0x240a5d7c4bb097e 0xfc45184bb1893e))) (q (q (w 0x96c06c82729463 0x7b44c98aa29767 0x4400986de9547 0x1862396c72d001a) (w 0x279230cc40d019a 0x3b41404bb592a2 0x7b25dcc8a5176f 0x16fc2dd8203055a)) (q (w 0xb401181d49777 0x66412381d8977b 0x138c5d84bbf80c2 0x8a41ef854e9763) (w 0x2f0e1e483749783 0x1dea5e2c4650841 0x2f1e11b86f700d2 0x16643c684f70ef5)))) (q (q (q (w 0x10f43c34bc98f32 0x2f3622087129797 0x13d43ca86310f1d 0x134c0c8877b09c6) (w 0x20a2318c6d30d76 0x414495482981b6 0x2f3e2c987969257 0x16543c64bd19796)) (q (w 0x1e64539819f17a7 0x2f565e5879717a2 0x2f2c3cb84f517a5 0x75402b86f697af) (w 0x1b540dc822d046e 0xaec4c1867d054a 0x2d5c13780cd0e26 0x16543c6819f173e))) (q (q (w 0x1e5c12d87931052 0x2f443cc84d31796 0x2f5c3ca8bd50f02 0x2e7c5e94bd18ef6) (w 0x314068867c97ab 0x2f5e414867c818b 0x96c14681bd019a 0x67401181da97b3)) (q (w 0x1e04517879a97b7 0x9b40cb894712a2 0x1e240ed81dd0eb2 0x19f408280410202) (w 0x2f443c9828717b6 0x2f5a4a3c0ab01be 0x2ac4a38289008e 0x75a4a3c25b17b2))))))) (q (q (q (q (q (q (w 0x39c5174bd1843a 0x1e5c4a38bd4945f 0x2c408349479796 0x116c2104bd5837a) (w 0x27d60e289f497af 0x1dea361c6890d85 0x23fc3cc4947928e 0x14643c648ff8b26)) (q (w 0x2f662c985950f32 0x12f25eec4bd0f1d 0x9ca33ac6750d7e 0x31454546bf8b1e) (w 0x1b45d64a8b9306 0x12ac3c38a171426 0x2eb60cf87930a32 0x12b40dd81c11515))) (q (q (w 0x25c2545c49f03b6 0x2f7e3c3819f09c6 0x25ac5c1c8a51705 0x1e3c5b0878c97c3) (w 0x136426d878716c3 0x2d843bd4be389a6 0x2f9621b878696c3 0x7b448e81bb03ad)) (q (w 0x1dec3c7819f174a 0x1464292879509b2 0x2f9e26982dd0f26 0x1e1a5f4c4330f11) (w 0x68c4e644ff89fe 0x2fb60bc834897d7 0xd3c1a489551191 0x255616e879302f2)))) (q (q (q (w 0x298227fc4ff0ef5 0x2a5c597875905de 0x127c47f4a978322 0x14ec4f248ff8f1a) (w 0x2fc61f1849897df 0x13f45f88bd90af5 0x12fc297841d0f0e 0x1b4c35d8191097a)) (q (w 0x1e322bdc6db0d6a 0x15ec26984d7175a 0x1e2407687130ef6 0x1e2c17c875914c2) (w 0xa0c177879b17ca 0x13fc3cb86dd0cf2 0x15ee0c889470efe 0xd1c5068253157d))) (q (q (w 0x1e32530c79305ba 0x2f643bd878711b6 0x236e2d084d309ae 0x29843c0829b0af6) (w 0x1e5c4a3877f05de 0x15ee3cd85a509fe 0x16943c98a9914c1 0x236c5998b2e957f)) (q (w 0x1e0414d857b1667 0x13fc3cb879b157e 0x1e1a2bdc9470efe 0x1684269859511fe) (w 0x2cbc45286d311ff 0x15ec3c78bef05de 0x1e6c55f87810536 0x251c3bf84ff0f2e))))) (q (q (q (q (w 0x7b412e82708af7 0x16c45d48957018a 0x13a4129879300da 0x1c4c3bd82dd0f0e) (w 0x23fc14d829d0f02 0x13fc3cb89470efe 0x2554450875892af 0x1e2c2bd89470efe)) (q (w 0x228636988c117ca 0x25560c8829b12d5 0x2cbc3bd82ef1261 0xb744508713053a) (w 0x1b7433c89550f02 0x1dfc27f87970af6 0x2e1c1a348a1928e 0x298616e879314c2))) (q (q (w 0x2d42450c8a112ad 0x16543c6895781aa 0x1dfc3bd829d0e26 0x13fc3cb8abf928e) (w 0x1b4c46d4b8785ba 0x2e1c5994bad914a 0x251c3bf8a6105de 0x22843c784ff0f2e)) (q (w 0xa6c5d6895494c3 0x22843c78a610f02 0x1e5c4a3877f0af6 0x2d843c3457b89fe) (w 0x134c450c4d909b6 0x1e5c2bd87950b42 0x67c545495589fe 0x1dec3c7878d00da)))) (q (q (q (w 0x134c26c84db0f0e 0x1e5427f87970f26 0x16543cb4a618af6 0x3145b34a8b89fe) (w 0x8dc0ea86f70372 0x260c36a822d178e 0x15ec3ca87930576 0x29840c8828301be)) (q (w 0x1dec545878d033e 0x19e459782f90eb2 0x13fc3cb89550dba 0x1dec4ab89470efe) (w 0x24724abca8b0f1a 0x1e0416e8347174a 0x1dec545878d12ae 0x1b7433c8b2f05de))) (q (q (w 0x251c3bf879312aa 0x2f9c5c18b2e92ab 0x16241a385bd05de 0x67c5d2826f123a) (w 0x1e5c4a3877f0f26 0x1e5c5e982dd09fe 0x1e224abc77b09fe 0xa0c3cd80ed152e)) (q (w 0x16824dbc191136e 0x26dc45286d317c6 0x1c4c4ab87810ef6 0x1e544a3877f12aa) (w 0x15ee27f87970af6 0xa6c3c082dd157d 0x1dfc27f87970af6 0x292c36a44ff928e)))))) (q (q (q (q (q (w 0x15a611b83eb0ad2 0x15ee0cf84f91429 0x9dc13881971315 0x70406289558f26) (w 0x18c44c040c58376 0x16843bd819f1426 0x1e6c2ca8abf0f1a 0xb742f985e70f2e)) (q (w 0x12c0ea463189fe 0x1e240278487085a 0x163c07681190cfa 0x1c4c05b80db019a) (w 0x67c0bb827704de 0xbe406f877b0eb2 0x15a459782830dee 0x169433c863d0d96))) (q (q (w 0x18143c686dd0db2 0x6442cf85950b42 0x2f943c589470efe 0x18c43c0855509fe) (w 0x19cc2328be892af 0x17843cd82fb1303 0x1dfc0c889570f2e 0x13fc5f2878b128e)) (q (w 0x7724abc6310f02 0x1af24c5c0c50242 0x1af60c888b10a62 0x1af43c784ed1315) (w 0x1dec2f0879b05f6 0xa6c14c87970e26 0x13fc4a3877f12ae 0x22b24abc6310f02)))) (q (q (q (w 0x47c1388955043e 0x2cba062c4ed018a 0x1c4a08fc3371232 0xa6c14c8797018a) (w 0x251c3bf877b023e 0x2f7c3bd40c5845a 0x1e5c2ca878d093e 0x31417d879b0bc2)) (q (w 0x1e0427f89470efe 0x2702062c9570c62 0x1dec37b8ba5047a 0x1e3436c86cb0ad2) (w 0x1e5c2ca829b0b42 0x1dfc3c985a50bc2 0x13fc5f2878b128e 0x1e6c17d86bc823f))) (q (q (w 0x255c062878f023e 0x18c43c089470efe 0x47e14c8bcc818b 0x251c3bf81911301) (w 0xbec08f8be50f16 0x251c3bf879b0c0a 0x1e042aa84ff17ca 0x1e24243816c8d7b)) (q (w 0x1c4c33e80ed0106 0x9dc06a80db019a 0x1dec37b8759033e 0x15a417782f901be) (w 0x19e43658b2f0506 0x16843c686dd0db2 0x17843cb85950536 0x64406286bd0b4a))))) (q (q (q (q (w 0x2f943c589470efe 0x316318878109fe 0x644297854917b9 0x111c22a82b6890f) (w 0x157424c849b083a 0x1e3c25e84bf0186 0x21c243822b0376 0xcd4141875905de)) (q (w 0x1ad43bd86f7112a 0x8dc34386790d76 0x1b7436986db045a 0x1e5c14d85a10daa) (w 0x1e0c0c885c50bc2 0x47c4b240c38f22 0x1ce4061879b0c0a 0x31415d898305ce))) (q (q (w 0x1e4c0c886310f02 0x2f943c589470efe 0x2f82061c55509fe 0x1e5c3c0879b0536) (w 0x1e542f785f70bc6 0x251c3bf81910186 0x23fc3c740c389fe 0x2f943cb860511b6)) (q (w 0x3b438940c589fe 0x10cc3c48441178a 0x19dc4cc8be50f16 0x251c3bf819112d6) (w 0x25ac45286d3018a 0x251c3bf83310322 0x2f343cb40c58f36 0x1dfc062829b0532)))) (q (q (q (w 0x2f9c2bd40c5928e 0x136c3bd87870f1a 0x17dc2f987950f2e 0x1e5a08fc4ff05ba) (w 0x178c2f087951142 0x134c08f8781018a 0x168a061c4ff0186 0x47e27d80c58bd2)) (q (w 0xa0a15bc0c31791 0x1e62243c0ed0532 0x121a25fc0c30b32 0x285c38f41918322) (w 0x45c05b804f0b46 0xa6433b863b1672 0xadc06187930322 0x10cc3c480ed033e))) (q (q (w 0x1e3a243c9470efe 0x282c2e389bb1686 0x168c2f5879b08ca 0x1e2407684390f16) (w 0x1e044a3877f0866 0xadc2208713090e 0x171a243c4bf0f1a 0x121c3bd44bf88ca)) (q (w 0x121c58e8794890f 0x3143cd44ff856e 0x64433b8999178a 0x1e04220871301da) (w 0xadc243879509fe 0x10cc3c484390f16 0x2ac2062c9470efe 0x5e45bf41918376))))))))) (q (q (q (q (q (q (q (q (w 0x121e1678ba4856f 0x30c3cc80c5179d 0x132c1ec83868187 0x13fe1af8418818b) (w 0x2e5a2bdc0c51205 0xdec26646318a82 0x1af613082888cfb 0x14a237bc25103b9)) (q (w 0x1c7e1e28713840a 0x1ce602a862714b5 0x3b43accb3f1789 0x1dfe2a186d68ef7) (w 0x1a43c0c23d1371 0x1e1e18083348f07 0x125a3c4c3b508b1 0x984504478b88ca))) (q (q (w 0x1e3e18a8b048f1b 0x1df45e585970f2d 0x17a458b40c38186 0x1e461f588f48efb) (w 0xfee28f83fb0b05 0x26ea3c9c2e11291 0xf145c44795937a 0x1e662f38b5c8f2f)) (q (w 0x1e4a3cdc5e317dd 0x135c25e47938bee 0x236e2748ba89143 0x64247fc5031755) (w 0x1354533419189d2 0xbb62d282ec928f 0x22524a4c29915ad 0x179c49f49558532)))) (q (q (q (w 0x20560048814927f 0x2a6228bc5030a2d 0x13a45d349578bda 0x101c1d0840492cb) (w 0x123c1d58490880b 0x123e2f088e6880f 0x1c32248c05d1029 0x209240ac7b700d6)) (q (w 0x29ca4b5c7b700ba 0x2f433d4981832e 0x161c5aa467b8186 0x262e2df85c314fa) (w 0x25024dbc0131569 0x250606c82e713fe 0x170c4dec71f02a1 0x148412785829383))) (q (q (w 0x271e27d89c6849f 0x9fa45cc8b90229 0x219c54749ff8552 0x148417285c2942b) (w 0x298607184209497 0x299e02d81bd03b5 0x2b1a53ec59510dd 0xe3c20c4a8b81b6)) (q (w 0xa0a54bca8b151f 0x27f44474a9981de 0x16644fe886a9563 0x21fa55ac2dd1562) (w 0x2ad413b4abf8b26 0x13d43cb4ac7833a 0xda426184af0062 0x285c16e8441158e))))) (q (q (q (q (w 0x354032819d04ee 0x1e5e1a984188063 0x214a563c36b0831 0x1de256bc46b08ce) (w 0x2b5e56b876908ca 0x223c58ec59910d5 0x2cce2cc890c965f 0x20ea55ac4411569)) (q (w 0x2afc4ee49af935e 0x75411d891d13bb 0x9cc2c78797008e 0x47455a89d1033e) (w 0xb3c220803101aa 0x6e44ee8472957f 0x16c091834103aa 0x67c139858f0f2e))) (q (q (w 0x110401880d513a2 0xe9456349dd957e 0x277455a4abf891a 0x2ad62a484ce93bb) (w 0x2d0e34985951049 0x97c5a8844116f6 0x2d7611d80d504e2 0x2d4422081b91685)) (q (w 0x2d0e06a827104be 0x2c025b0c5490bbd 0x1f94422876d01e2 0x2b9c4274b678b2a) (w 0x228c5b387750fde 0x27e25b3c4970d5a 0x48c1a2810f044e 0x2afc5b08600821f)))) (q (q (q (w 0xdac1e083a10b82 0xadc087833f0832 0x2d0c5ae81d30a02 0x10fc01881eb0476) (w 0x25145a88441086a 0x97c2c7858d0b12 0x277413b819704e2 0x165443f410f81aa)) (q (w 0x43c0f6890d03a7 0x9dc0cb827104ba 0x43e22080d513ba 0x8ec48e8b331105) (w 0x7ae13b834f1422 0x223a15bc3a7158d 0x24d44fe875308ae 0xd1c1878ad716ce))) (q (q (w 0x6040bc82b7123a 0x2d4421f803103d6 0x9c412e858f0b12 0x27744a28277032e) (w 0x43c21a844101aa 0x2d440e98866821f 0x60622080d513ba 0x2d4446a85931561)) (q (w 0x43c2fb844101aa 0xe8456341d393ba 0x1e5c026838503d7 0x46c090822511b6) (w 0x74c48f83470c22 0x43c129818103da 0x163c12f825d032e 0x27745a8827104ee)))))) (q (q (q (q (q (w 0x10d421f803101aa 0x43e2ca88548063 0x2172090c0f115e9 0xc406a8b51021e) (w 0x164c42f41818882 0x21740c082dd03a7 0x223a018c4410062 0x164c42841818b32)) (q (w 0xe161f5883a856f 0x15842b381f50a2d 0x140647889ba874f 0x1082300c46d0b8d) (w 0xdd2237c0e708de 0xfd4006468f8d1e 0x179434e43f587fa 0x17962c5841887fb))) (q (q (w 0x125a3cbc0e7022d 0x1822441c499076a 0x30c30646098186 0x185e06186168c1b) (w 0x1852307c0c30c1d 0x30c33146158186 0x199606186648cc7 0x184a32fc0c30cbd)) (q (w 0x30c31746138186 0x23c606189288c5f 0x29e20f1c0c303c5 0x30c003490d8186) (w 0x30e0618a56800f 0x6aa494c1bd03b9 0x11ac2e549dd939e 0x195c0da49f98602)))) (q (q (q (w 0x135c3f34a118c2a 0x19843534a578fca 0x211a353c7890cc3 0x1e26417884516be) (w 0x8ce1f6823311e1 0x132a53cc8ad0519 0x2ac624f81bf09c6 0x236255fc59b111d)) (q (w 0x1a1c19a829f0542 0x27e618089f90de2 0x7b257ac59d10d5 0x16242d4828d036e) (w 0x14c426a8b029667 0x15430486229687 0x2d7e30b839e96bb 0x5425b3c5950e4d))) (q (q (w 0x2c120afc14f02be 0x940eb477f8efe 0x16242dd4b7b83ba 0x814101815096ff) (w 0x2e1e4da84ce9707 0xbaa5c4c0e71171 0x13325cbc1e503d2 0x1a525d3c1c10706)) (q (w 0x14e25d4c46308ba 0x6dc4ce4bab841e 0x2eb6147828b133b 0x2676147899d103d) (w 0x22525e3c9510bbd 0x225617c82811232 0x2eda48cc0db0831 0x1141c34bb7852a))))) (q (q (q (q (w 0x2f2e26e84ca9793 0xdd25e6c4e30955 0x2dba344c6950d12 0x141c5ba4b6f8706) (w 0xdb458645078a16 0x141e27c85068a17 0x1882586c43d1071 0x185c47f4b7581da)) (q (w 0x1a3e30b868e91ff 0x1344148836d120d 0x12ac01784a8920f 0x2f3e0778420805f) (w 0x2b225e9c36d083d 0x2cfc2124ac981da 0x29b433f4b3f88ca 0x16544334bd9866e))) (q (q (w 0x1b7433c827e90cf 0x2f7e12d828897bb 0x108a5f0c2cb11e1 0x2d5a5f1c37101e6) (w 0x7440e54b5784b6 0x12c1c441cb8086 0x3b450584be83a3 0x9c21c4c53108ca)) (q (w 0x1f0c2e644bf81aa 0x282e23280ed05f6 0x119459f84b90ce5 0x3b417d82991416) (w 0x144c28888f08ce7 0x144e4bb89ba8a23 0x296a4bbc2f50b91 0x3ac30b4b3f8cca)))) (q (q (q (w 0x1241c34be581c6 0x159c0fa856097cf 0x1ecc283886683eb 0x141e586887f1072) (w 0x26ea3d9ca050b41 0x219e36988399182 0xa0a43fc2fb0669 0xcd2502c0ed006e)) (q (w 0xbd43314b0d85de 0x17e45a94be985fe 0x2fc6015815097df 0x183a229c45313c5) (w 0x86425e49e381e6 0x20842d04bf38422 0x2fd61648be89043 0x108a1fec47b07f9))) (q (q (w 0x11ee5f2861706e2 0x2fde20f83cf0b8d 0x28c1ed80830719 0x2f0c20f4bf9873a) (w 0x69e16e81a69787 0x245a5fdc31b14d1 0x4b40b4491785ce 0x2ffe25c828497fb)) (q (w 0x1f7c3b383fd1081 0x1f7c51f876687fb 0x23ae4758716947f 0x1332514c5071451) (w 0x266c1454c018392 0xc2c18881ec9807 0x12ba602c5070516 0x20c0264c078a4a))))))) (q (q (q (q (q (q (w 0x2ed62838bb48107 0x12c24a8c50712a1 0x202604c51909e6 0x238c4054081842e) (w 0x1f545a487d0842f 0x2e6a471c7d70f96 0x29a25cdc4af0052 0x14ec5e54a69862a)) (q (w 0xc542ed4bcb893e 0x1ef43df85a51817 0x16142544c0d8fae 0x1efc2f38c0c981f) (w 0x13742544c0d8fae 0x304e07782809823 0x304260ac13b0669 0x1f3446387d1093e))) (q (q (w 0x141c1874c118f96 0x7b628381ec861f 0x23223a1c5070e85 0x141c49f48c98a0e) (w 0xec628383b0927f 0xb4a4c9c5071325 0x141c23942d38a0e 0x4be283812e88e7)) (q (w 0x4324d0c5071341 0x141c36b410d8a0e 0x260e28389828daf 0xcb2522c5071489) (w 0x141c519432d8a0e 0x28b62838a2c9467 0x3240fc507103d 0x141c503400d8a0e)))) (q (q (q (w 0x250e2838942940f 0x42125c5070495 0x141c00940118a0e 0x2abe2838aae8027) (w 0x2aca555c5071555 0x141c51e4ab38a0e 0x2ade2838ab6947b 0x932568c50715a1)) (q (w 0x141c4ab424d8a0e 0x2cae2838b2a92af 0x24725ddc5071775 0x141c4b2491d8a0e) (w 0x2a8e2838aa292cb 0x26da1fac50707e9 0x141c5d649b78a0e 0x2f1e2838bc6975b))) (q (q (w 0x26d25c3c507170d 0x141c3bf49b58a0e 0x2676283899c8eff 0x1f5a283c5071665) (w 0x2cce3ae87bf17f6 0xa3a5fdc00d0dc9 0xbdc3314c178202 0xf145c185289833)) (q (w 0x306e0a88a9b0b82 0x1b3600680130d99 0x306a60ec0130d35 0x1b4260dc2e70b4a) (w 0x307e00680130022 0x117c0bd81730de9 0x67c27a8b0a88bf 0x30860db84728deb))))) (q (q (q (q (w 0x2fee009801117f5 0xd241a78245061d 0x309627a81d69847 0x13d40cd851d0961) (w 0x232448e8344984f 0x24fc12e891c9853 0x24fe16e827704e2 0x24dc61182d11239)) (q (w 0x24de2f3875d02f2 0x1a424abc9571261 0xd32611c00d0026 0x179c4ab4c2b923a) (w 0xc2c48e495785ba 0x2932616c34f0692 0x30b416886d7123a 0x30b61948b44949b))) (q (q (w 0x2f52617c32903d9 0x98415c828902b2 0x2eba4cec99d03da 0x13e4585403b8076) (w 0x138c5c54b0b833e 0x340088c1c9717 0xaf41618662975f 0x40407d8692857b)) (q (w 0x13d428c84b097ab 0x2d861948b60983b 0x30c6152829b0e31 0x30ce12a84fd03b9) (w 0x2b8a61ac19f1715 0x3e449d4ae392a2 0x8fc12481ec9277 0x30e60738b36986f)))) (q (q (q (w 0x52c03b812d03d9 0x26c261dc99302a2 0xc740f64c3d833e 0x23ac38d431d8646) (w 0x8ec122899c91d7 0xe324cec315068e 0xf74246438d8fb6 0x26c23edca5313ca)) (q (w 0x4400a4c3f832e 0x1204244800d0026 0x562f18acd155e 0x2940a8823d1325) (w 0x170a620c3f900f2 0x260c2df4c4383fa 0x311e13186e4988b 0x2d32624c6d7068d))) (q (q (w 0x9242be4c4b84c6 0x308a626c4e90a76 0x443664c238022 0x313e18581ec8d9b) (w 0x240a628c25b1699 0x13bc629cb4d0b1a 0x304c10881b498ab 0x4b46144c579532)) (q (w 0x3ec34c414b8296 0x6dc191828f0202 0x30a641689451306 0x7b260bc1bd182d) (w 0x1a640db80ad0572 0xc742838c17051e 0x96c4d88a51032e 0xc744a745079852)))))) (q (q (q (q (q (w 0x141e28382e51306 0x77a62ccc3703b9 0x67c24384f9123a 0x317612288c898b7) (w 0x4325f6cbed069e 0x43616f82d1123a 0x1b82627c311189d 0x1b7a62fc0fb0202)) (q (w 0xc7460b894f01f6 0x20b44a289c31306 0x3186388825b0e66 0x318e4d881970639) (w 0x752632c323129d 0x318a633c983043a 0x253c4c14c639306 0x2ec42848ab098d3))) (q (q (w 0x31b62b684ce98d7 0x2d341c9826118b1 0x315627e81bf18aa 0xfce2fa83f30939) (w 0x26ae18e89ab03d9 0x2d1a29bc5370ac5 0x240c26585090646 0x314e2748c52968f)) (q (w 0x2be427a8519181d 0x1ccc3978727181f 0x2dec0d581d698b3 0x31c602d869698df) (w 0x6b40df84bd10e1 0x3ec41248718a0a 0x3142664c738202 0x1acc2b340c589da)))) (q (q (q (w 0x1084177861a8acf 0x319e1368c6698eb 0x77263bc19712a1 0x92462a8c799792) (w 0x89c28483d903da 0xa3c27688ad1206 0x315614682610b1a 0x17c463dc4ed0b45)) (q (w 0x2c0e2988b028be3 0x30ca63ec19b1399 0x24cc0a54c3380d6 0x14fc265414b85b6) (w 0x7b44d18a5c9267 0x2d842a48ab89347 0x108252ec1bb09de 0x1a8c5984ab988ce))) (q (q (w 0x8fc0dc81dc8d47 0x11e623c83f298ff 0x1c32640c4810f09 0x205441e4c838146) (w 0x321e2fa8af8990b 0x322628c84f50955 0x7b2645c52503d9 0x260c5d28a13139a)) (q (w 0x2e960ed81df0436 0x32360cf806d09f2 0x2e92647c6870d9d 0xe4c0c84ba5833e) (w 0x65c0f64c9191b6 0x324e138827704ba 0xdbc4434c9585a6 0x1ffa64bc46307ca))))) (q (q (q (q (w 0x6bc25e4c998b32 0x20741a94c9b8a66 0x240d54b0b9616 0x1cf417087be993b) (w 0x1e5e31e8796993f 0x177a650c231066d 0xe8c2944ca38a9a 0x19402d8358994b)) (q (w 0x274427a8ba51912 0xd74258405b833e 0x127c6444ca78a36 0x32062448c809953) (w 0x150c0ee82210bb9 0x239c16a8983186e 0x32b61908c369957 0x22b41ec8c3718f1))) (q (q (w 0x6fc5a68c5304c2 0x14de118853698a7 0x315263cc52f099d 0x2f042ef4caf837e) (w 0xd8c2584cb182da 0x63a659c4f90342 0x6fc062418f8c9e 0x2eb618e8bac8c9f)) (q (w 0x2d3414785cf1159 0x27bc1aa4cb5837e 0x32e62768cb4996f 0x32ee07d81010d35) (w 0x126a65ec2631049 0xcf435e4cbf87d6 0xc8c148433d923a 0xec32a8ba89983)))) (q (q (q (w 0x240c1c981dc8077 0xdbc5af4cc3837e 0xdb463c4b5f86e2 0x331611b833698f3) (w 0x331e123823d03d9 0x33261f588f71989 0x14bc43a8ab10fdd 0x244630089bb1222)) (q (w 0x2e32665c9931381 0x8dc5834b8d8526 0x30661788c18960f 0x33362a4832913c9) (w 0xb7c16888c91855 0x24220bcc17917da 0x24cc0f649098a4a 0xc74148858d04c2))) (q (q (w 0x119434e889097db 0x30ae233877508b6 0x94c2908c4f068d 0x29342d2899c999f) (w 0x334603581de933b 0xfac11b85671351 0x6444c98aaa8acf 0x334e07381149557)) (q (w 0x335624084890d99 0x126266bc9930b7d 0xd22359c5610d66 0x5f4086834f18ba) (w 0x5f630e8420821b 0x182a30ec21d1285 0x132c26481ad06da 0x31763cc830e8c17)))))))) (q (q (q (q (q (q (q (w 0x16942ec83dd14a5 0x336e055828c99b3 0x92a66ec2bb04d1 0x5ec503834d05a2) (w 0x2424522434d8626 0x242652983291306 0x153a503c3e51219 0x14844644cdf8446)) (q (w 0x12b22dec5bd068e 0x171a670c363034a 0xfbc2c14ce38ab2 0x169c126835d136e) (w 0x7724dbc4ab0952 0x16144db4ce5923a 0x26de28c8a0d155a 0x132a673c5491609))) (q (q (w 0x2dc1e84ce98a92 0x32a60cf8ca899d7 0x31f448e89b503ad 0x33b624f8487033e) (w 0xd8e1b181a11715 0x2e2e3b389b70ed9 0x2604677cc4f0511 0x339a678c25b037e)) (q (w 0x339e36b82df061e 0x26da679c5290b81 0x19d414149b789e6 0x33d64c08c4e8ceb) (w 0x4c00680110d2d 0x2fac6278b2899ef 0x127c1e8825b19c2 0x1e9c3d687af0f3e)))) (q (q (q (w 0x6dc63747ad89a6 0x1ed426c87ac98df 0x21a426c88628f5b 0x2ab6556824c99f3) (w 0x33a2626c5211899 0x2632674c1ed136a 0x323438d498d86ba 0x8fc2bf4cfb8f42)) (q (w 0x33fe29081ec99fb 0x16142d48a9d0b86 0xc840f64d018b7e 0xdde29e83769a07) (w 0x7b2682c21b0af9 0x88c682478d8f1a 0x341e4a987349a0b 0x31e2684cc810d39))) (q (q (w 0xc846174c79835a 0x16a454e81ec985f 0x15245da4d0b8b0a 0x153e2a789e49a1b) (w 0x1e32645c5a91915 0x1e362e08525063a 0x264a687c5230b75 0x2042688c5bf199a)) (q (w 0x322c2e14d13877a 0x153a645c9930b7e 0x344c2dd454f99b2 0x33060e28cc09a27) (w 0x27362928c431399 0xaf2621c17f0245 0x2ee43194d158462 0xfe403c83c69a2f))))) (q (q (q (q (w 0xce203cc52306ba 0x86c0e5435d91ee 0x86e12d88288397 0xfea414c4f3194d) (w 0x139c1bb43fb8bea 0x23de2d98c1086ef 0x268a347c3510d1d 0xa6456449a385a6)) (q (w 0x1a261a886889593 0x330a608c3d11851 0x140c2884c2989de 0x14461a88b5e8a07) (w 0x33b25afc5f7199d 0xa645054ca789c6 0x300e2c48c029417 0x3102002c00518ad))) (q (q (w 0x179c4ce4c4180d6 0x314e2748c52933b 0x14a2555c4e91555 0xdac1cb839518fe) (w 0x6a412e81ed0782 0x129c59d80090402 0x16242e0858f0832 0xb9c06c827704e2)) (q (w 0x52e0b9814a8353 0x1e32086c5f90219 0x137c4a943959326 0x1cb6240872c8f1b) (w 0x1702190c3211565 0x16a467f4b3b9306 0x264c62bc5bf0b86 0x16a463e81ec98ff)))) (q (q (q (w 0x261a661c3950b0a 0x2eb2667c6ed0d42 0xde41ce4bad8202 0x2d1e0df8b4686f3) (w 0x15043188cad0bb9 0x32b62c285c08c63 0x33b614184b70845 0x2ec462983d917cd)) (q (w 0x286c4d54be79562 0x1b0c29c49ab863a 0xae609a82b88a73 0x328a361c983187d) (w 0x19fa50dc4890652 0x328e19b8c3f9772 0x18dc67fca05022d 0x346633f8683114a))) (q (q (w 0x7724a9c9531081 0xb544c18c37036e 0x8c43324d1b928a 0x260c6494d1d846a) (w 0x2f7463c85cc9a3f 0x23044518465130e 0x2f4c2664bdd8da6 0x34862c6828a98f3)) (q (w 0x178c3cd8c4d12a1 0x21bc26b8878989b 0x1f2c26b87cc9a47 0xa4417785cc9a4b) (w 0x1334267858d0a5e 0x261c210836d01be 0x349e23288a31182 0x2592694c2a50e2d)))))) (q (q (q (q (q (w 0x1aaa695c5f50a32 0xf408a4d2d8202 0x1c9c26b8728807b 0x1b446d8d1e9a5f) (w 0x260c53281ec9a63 0x20cc26b883494cb 0x236c5e48b869a67 0xd6246dc1e90a7e)) (q (w 0x2e1e0088013001a 0x16fa4f9c9f319f1 0x9846744cf98b0a 0x2544144858d1a6b) (w 0x89c6354d37837e 0x34a61508d289a73 0x165c3e884d90f99 0x6dc5e882889a77))) (q (q (w 0x67c25885b914ca 0x2f4661e82e504b6 0x34f641d84d91069 0x34fe41e84391061) (w 0x2f0a47aca5b11e9 0x3ac2104bc38d16 0x3ec3724bc39786 0x1640414d418202)) (q (w 0x351618a8cd89a87 0x116c23284671665 0x16cc2ff85a29667 0x351e35881148bff) (w 0x352623380e70932 0x16026a5cce711bd 0x9044a14d4d8a7e 0x10dc42e42418696)))) (q (q (q (w 0x300e2328c028697 0x22fa542ca850231 0x2bca3fbc5a50fee 0xd7c3e24af3962a) (w 0x16542cb8a4711ee 0x353e2338b8891ef 0x350e0e4837b1a85 0x171a6a8c1c503d9)) (q (w 0x345419b45578aae 0x54268acbe9066a 0x25c2039c07301ae 0x12ba270c49f09c2) (w 0xd3a257c52306ca 0x31521a4c3490c3a 0x30aa30ec1bf1972 0x1244814c2b98f6))) (q (q (w 0x6aa327c4ed0c9e 0x31560eb8b7b0402 0x18ec342833711a1 0xbbc62a822d022a) (w 0x163424f85c10512 0x10f406f864f0b0a 0x6fc20d84ed0c3a 0x35565e288909aa7)) (q (w 0x239c20f86a51121 0x2ec4558836d0a5e 0x355e6158c7b10d6 0x18126acc4651601) (w 0xc745f682911a6a 0x6fc06f80e70eea 0x2ec463e836d16ca 0x354c435849f09c6))))) (q (q (q (q (w 0x2d96579859d1aae 0x2f246848ba303b1 0x322427084af07b2 0x127c2718bb11562) (w 0x16745c4886b0eea 0x6fc20d8c2b18f6 0x7b2257c2690326 0xa241568b89843a)) (q (w 0x75c32781f90b1a 0x6fc276861d087a 0x21ac24f8bcc9913 0x12bc2dc8c890b3a) (w 0x2d9415d82690326 0x355a257caf30836 0x5c43c04b658b3a 0x2dfc10181ed05d6))) (q (q (w 0xbbc386829104c2 0xaec19c83350126 0x13c06f83e316ca 0x46408a84990eea) (w 0x30ac63d880919a6 0x26b430e4b65837e 0x13a46934bcd8836 0x30ae0df88910c0a)) (q (w 0x350c6748bbf1049 0xfac386883d09de 0x22242c6826104c6 0x12646158c4d173a) (w 0x13bc2214bbf837e 0x7ec644c1d91857 0x3222684c1bf0402 0x34242e081f903fa)))) (q (q (q (w 0x2e745b0826103da 0x116c23288910b4a 0x1dd402780df177e 0x2f346698119022a) (w 0x18ec35a868116ca 0x12bc335866f0cda 0x7f657981bf0836 0x12be42e843d1a7d)) (q (w 0x23320fec8cd03fa 0x7f45b0c8d1053e 0x2d9621e87de83fb 0x14220fec1fd0fde) (w 0x162426589031982 0x2efe0df85bf19f2 0x17c45e6c4371079 0x32262718af48be3))) (q (q (w 0x22422bdc1bf0af5 0x340462682bb0f0e 0x2bcc2f881fc8f0f 0x17c62f98c7a83fb) (w 0x98448e8c2b16f5 0xc4c51d828918e6 0x2d7c2c14c2b837e 0x205437b4d0984a6)) (q (w 0x22241f5883d0e1a 0x22444af83e31a12 0x17c40df841b133a 0x15c24f857a8def) (w 0x6246728c6f00d6 0xb7c16886d70682 0x6fc52686f705c2 0x106c2f88c2b10ba))))))) (q (q (q (q (q (q (w 0x7741f58c848def 0x23e419e888912be 0xcc42d986f70bee 0x32242f8885d037e) (w 0x106c615877501ce 0x30ae2f886f78fa6 0x2f9c16f8c6f0dad 0x17e421b8d0104a6)) (q (w 0x240c511850897cf 0x16fc67c85890996 0x10465e4c6f837e 0x33944a7828916f6) (w 0xb4436b833b0682 0x352c0df8be718de 0x32162f885f9149a 0x30ac64284ef1079))) (q (q (w 0x1fba615c41b0be2 0x2bcc0fe8c2b0be2 0x30ae69386ac83fb 0x1f2a642c5970f7d) (w 0x342c57c8c898b2a 0x30ac24c83e312b2 0x165c3e487d708ca 0x109a4accc4d037e)) (q (w 0x2efc48180df06da 0x1d743eb846519f2 0x12045fd4bbf9a9e 0x239c5df4cbd8912) (w 0x157c69389e8977f 0x30ac23284990b42 0x2fa611a8be893d3 0x228c19c83351786)))) (q (q (q (w 0x27a436e86d30d0e 0x12cc2328c2b0932 0x32262918c8893d3 0x12242408bfb117e) (w 0xaec4f487d70d3a 0x1f446a7875d177e 0x34a42cb87cf0f92 0x25666428959037e)) (q (w 0x23de259855511ed 0x2efe10081fb03b1 0x342624f81a10985 0x3ec2ca86e50f96) (w 0x31f45234d358202 0x2e742c6826119d2 0x1f246a7875d1a6a 0x34a447b86050b2e))) (q (q (w 0x7f44ac81bf0b3e 0x25660fe8c8515e6 0x34d61ac83551205 0x34d418e81991681) (w 0x2ac269fc10101f6 0x51c20c4d399a72 0x8a409781690782 0x163c4568b7f1206)) (q (w 0x264c18e8cc10b1a 0x4be0df817505d2 0x165c0a3c4370f89 0x198a0b4c95903fa) (w 0xce2114c2bf0592 0x2f12331c33517d2 0x138c52349599146 0x7f4579816916ff))))) (q (q (q (q (w 0x45423887d682d3 0x165c3ae80e71a96 0x1046234471821a 0x33944a7828916f6) (w 0xb4436b833b0682 0xa8c5f38d4b18de 0x106c2fc8a4d08e2 0x339c4ce4341837e)) (q (w 0x14bc352898688e3 0x291c5d88ab106da 0x165c3e48b330fae 0x311a1a0c3410662) (w 0x313c14782890092 0x127c5d88c7d1a12 0xd025f3ca47037e 0x106c0b48b7f08e2))) (q (q (w 0xaf20b4c1fd15e6 0x78668a866303c2 0x165c3de43418c2a 0x20a0b4c1fd02d2) (w 0x165c38b41fd80ae 0x5a446c816908e3 0x2bce14e8bb882d3 0x1f225bfc0ed1671)) (q (w 0x127c5004be9886e 0x228c52382830846 0x2dfc2778633114a 0x3b42cb87bf0f8a) (w 0x1f5a623c169053a 0x14bc3054c6f9a96 0x10844cc86ef0b8e 0x127c21b87c91666)))) (q (q (q (w 0xcc414e80ed148e 0x165c3e284ef188e 0x311c2cb8c6f02d2 0x53429445c7962a) (w 0x8f40f68aa3025a 0xa5408a414d848e 0x3b434f4aa381da 0x2f5e5eb8abc988f)) (q (w 0xb0c13481f10671 0x31be5bf816883e3 0x2cc2660c3b30a51 0x197c32a81b5007e) (w 0x12cc43e81f10cab 0x1a1445186350cda 0x2edc17b82f10c76 0x18cc45282950506))) (q (q (w 0x5a42e380ed18de 0xa0c442865499cf 0xbc40768b8d052a 0x7c45eb8bb705ee) (w 0x1a145db82ef19ce 0x18ec33688a51146 0x12cc63786350c66 0x19560b4829501da)) (q (w 0x23425ebc465188d 0x1dd232ac5c70caa 0x18cc4518121021a 0x4362fc8c7b1546) (w 0x2a8c637cbd70c65 0x2242086c10d10ba 0x19542f8810d1a96 0x171c46681690b8e)))))) (q (q (q (q (q (w 0x4342e387b6821b 0x352c3dd45c78872 0x31bc44b88ae919b 0x5a408687ab119a) (w 0x4343ce85c70caa 0x171e5bb8734821b 0x195638b85970e61 0x2c844eb48cd821a)) (q (w 0x1bb4350859d0e4e 0x1bc433c8991035a 0x10e4392871b16ee 0x5a40868717119a) (w 0x5a42f8871482d3 0x341a0b4c10d119a 0x5a438b859d146e 0xdaa086c10d119a))) (q (q (w 0xeec1e9840307ea 0x6ec63f873e82d3 0x2f2426743f5837e 0xfcc2bc856d03b2) (w 0xfea201c4e9093a 0x106429e8ab7186e 0x161c2d485a70996 0x13421fdc4e90b0a)) (q (w 0x5a44da8ab707aa 0x270424e82e90776 0x100c64e838682d3 0x13a424e8c6d07e6) (w 0x169c0b484188777 0x344c16b85850b0e 0x1d9c0ba849d1382 0xe1a0b4c4370e8a)))) (q (q (q (w 0x2e5c63543f38022 0x1245a344038e7e 0x138c24f8bb10af6 0x132c1ec83f2893b) (w 0x10644da8365099a 0x127c2c385a90b4e 0x5d424e43f389c6 0x10dc3ef87450ece)) (q (w 0x2a3c481416982d2 0x127627785850b0e 0x1604080838f15f9 0x8fc29f8bed0bca) (w 0x2aac63f82e9153a 0x23360df84e91a02 0x241a4c8c59710b9 0x266c2c285891552))) (q (q (w 0x21aa483c8a31182 0xfcc2df499b8b2e 0x127c4e68403086e 0x10dc1f9440389c6) (w 0x2ec4215812e93af 0x5a427187df0ece 0x16fc2e280bf0806 0x138c24f89cd13ae)) (q (w 0x16744cd84370836 0x2d52097c10d016e 0x283c00881d90816 0x31ac2bd83d9043e) (w 0x138c24f8bb11562 0x5a451787d882d3 0xb5c4da8437025e 0x275c2df85bb1a1e))))) (q (q (q (q (w 0x127c27189cd0806 0x2dc20d859d1336 0x4be08680bf0b8a 0xfea0b4c5970ea5) (w 0x233436643fb886e 0x5d423c83bb08ea 0x16ec28f85bf05d2 0x16743b6417587f6)) (q (w 0x20220bac41b02ea 0x10dc0ba8597145e 0x4bc1fa81691a56 0x4be08680bf016e) (w 0x110c2f284ef18f1 0x16ec20d88110782 0x4be097899082eb 0x1eda1ddc0bf0e75))) (q (q (w 0x4c1a943fb962a 0x100e1b483650022 0xfea23ac1c518fd 0xa7c404412f825e) (w 0x138c0ba43fb8546 0x124c0df89071a4e 0x332a0bac8a308ca 0x1dd448881710f02)) (q (w 0x20544cc8a2f0dde 0xf9441e868d1786 0x12640f0870d07c6 0x19fc35689a91106) (w 0x1d4c404888902ea 0x165c3f7887d1046 0x5d623283fb0966 0x315223cc1bf1a4d)))) (q (q (q (w 0x31fc1fa8519047e 0xfd6274873f12ca 0x202446687870ee9 0x11e433f85970ea6) (w 0x106c0ba84e907ea 0xfec08680bf016e 0x139c221412f825e 0x4bc57d4175915a)) (q (w 0xfd62748478825f 0x2ec06080eb0681 0x139e07d8d348683 0x2f322bdc351083d) (w 0x171430285bb8b2e 0x17d44c84787825e 0x17023c3c12f0f0e 0x132c466c9930ad6))) (q (q (w 0x241e2c3858b1266 0xe3c0c888cd099d 0x241c20c8443093a 0x106c0df85970ea6) (w 0x1fba466c4e90926 0x2fc05b88cd0b2e 0x2bec2e284930c0a 0x4be086812f0f0e)) (q (w 0x16fc4e0852513ad 0x9023c3cbef030a 0x5445c1807d189e 0x12743db407d85c2) (w 0x106403e81850886 0xb845a985bf0b0e 0x106c2cb87ef0ea6 0x4bc08680bf016e)))))))))) (q (q (q (q (q (w 0x1fbc37b87b680fb 0x4bc03e85f90b2e 0x1e2a097c14700fb 0x13bc61589e90276) (w 0x1f443e2879d037e 0x1f7452342418f9e 0xfd4356849907c6 0x1cf4120879d08ca)) (q (w 0x1f4c69487bd021a 0x1f43df812f0f92 0x16fc2c384fe8483 0x13bc4f482bb148e) (w 0x1f3c08680b7037e 0x34a43e887c50f7a 0x1efc58a807d0fa6 0x1f409787c90fa6))) (q (q (w 0xc8c0ba828887eb 0xfd463f84750a7e 0x1ef420d812f0482 0x1f43df8a2f0eba) (w 0x17140a38604825f 0x1f4c47b812f00fa 0x13bc5f3412f80fa 0x102c5fd41758f8a)) (q (w 0x1ef40ba879c8483 0x1f603e812f0fa6 0x4be2d3840b1311 0x21720bac36d1661) (w 0x19dc4cc8bc5179a 0x3b42cb8809171a 0x11d60768bc487eb 0x282c564855b0b41)))) (q (q (q (w 0x13bc5f482fb17ba 0x12763e8879d0f8a 0x11d43e489d7190d 0x127c63e86771332) (w 0x106c2748a470502 0x12743ce82fb01da 0x27141fa87d30f7e 0x1f413c810d016e)) (q (w 0xb842fc878687eb 0x171430d8d54893b 0x45a2adc46501da 0xc1c0be8a11006e) (w 0x3b45eb86330ab6 0x119414a82790f82 0x12cc20d849d10ba 0x2dc2cb87530f6e))) (q (q (w 0x30405f807d07ea 0x2fc224ec10d0176 0xddc2218ad9030a 0x161c2d384190f0a) (w 0x2d4c4938cf90b7e 0x165c3a982e10f26 0x106c05f849d0bee 0x6161fa810d016e)) (q (w 0x1b921bbcbb90da5 0xd8c0d6840d0cfa 0x134c0be849f09fe 0x5f62d087c5148e) (w 0x2ccc0be8bd70da5 0x3b405b81470f92 0x1f4c3ce829d0662 0x43403e83f5030a))))) (q (q (q (q (w 0x1cfc23c874880fb 0xa240138d3e830b 0x10f4062858d0bca 0x6fc3b58c5f0202) (w 0x1f8c47285a30c3a 0x13b421c841b0bfe 0x3164518bc51182 0xd8e276861d0b45)) (q (w 0x30ec3c0806b0fbd 0x126437e83e302e2 0x119434286b51352 0x1f8c3f6875f0682) (w 0xd8c3e087e90fb2 0x61406280df01ce 0x17c405f80b70836 0x2772062c4ed0872))) (q (q (w 0xa2469f8b4113b2 0x45c2c6849f009e 0x6fc1b1843d0c9e 0x17c427685c50836) (w 0x2d941b180df00fa 0x43420d80c50c66 0x31603e89c700fa 0x3142f8859f16c1)) (q (w 0xd444c340c580fa 0x3144d2807c830b 0xd0621e8830818b 0xfd603e843900fa) (w 0x3b43ac85f1119d 0x31403e83f5134a 0x314465807c818b 0x3162d28d1080fb)))) (q (q (q (w 0x335a0b5c21902d5 0xfd62d287f71a1a 0x224223cc5bb1321 0x1a3a24ec07d0b2e) (w 0x2fc0b4455b87ca 0x21c194822a82d3 0x30ec2a481bb047a 0x16345a745bb82e2)) (q (w 0x17045df85288bff 0xe3c1ad8ab51326 0x13bc2d2841909fe 0x156e01c855a871f) (w 0xe3e20c8397071d 0x228c58d855b0631 0x156e36d86b50da6 0x4ac2e08713029d))) (q (q (w 0x12440dd83531326 0x13fc1c7836106b6 0x2d72095c5a50832 0x18763e0879f140a) (w 0x276233ec0ed13cd 0x264c0a8814f02b2 0x173c2a4807b0522 0x132c1bd83550f0a)) (w 0x10342058903169e 0x13bc1c7858f0b16 0x3dc3f5037e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93702598165064096762224659),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,77078356138400933590827036),(23,71335183677961894102401192),(24,1008912431551160473),(29,3991977687542609293825567331096167787627200535),(30,1697887847522156564),(45,9335137994713458876569),(47,62870046267194771252543621),(49,62871559003799854209179781),(57,846764701413154949),(60,9335083938325132976273),(61,23295503726828868893909652057256691277843894796408),(62,76473081297118853446950937),(63,1067447680156934276),(64,9961593115210722435078),(65,59847953106111429574983815),(71,896311993962717318),(84,1878015339741216787),(90,7932901679850289528979),(97,3456759802610970293229149224906298101430632452),(98,9445881522747994267805),(100,968373436358566035),(132,963870386419859607),(134,9335092931777203462164),(135,125359358943328),(143,140204444623017),(144,1540300897387995167),(149,347130055963074227347695361539543888273556),(151,1139532766213562525),(163,15100969012),(165,7121258456903845126292),(166,42041703709560324840048536948695081105),(170,3468280650071825137689),(175,8228094621026117386380),(180,1116978473051824149),(181,111229919670200759126196271),(186,1540340479806595097),(188,9445872482559229943961),(190,4192854548141850096599404568928098576396353558),(192,138555109081189),(194,1540300898059345987),(199,1819509227992162308),(200,1085494517078286505),(202,869295344739147911),(211,1139514621720789020),(212,16980025501),(217,1324087980348203014),(218,1324114368627269638),(229,126455716831369),(232,1035941177416278183),(233,138553498476640),(240,1000352270494138392211066650677),(241,307041168527758110209454997532),(245,8412661167346179801220),(246,12483674284),(248,96725429056284504722087956),(250,13577312605488242360365),(254,59848063818106017361830023),(267,77380661159573164745588800),(269,100617462030469),(276,14905446628856040898589),(281,152464114477142015958780054190553332850734),(288,950372784764518452),(293,106115355779217),(294,132504104681649),(295,77380587593332631719485585),(300,8855301951524280041616),(346,124258908332187),(347,138552827387990),(348,75565944255605904046964895),(350,14905446628856040955950),(358,1585336894333083677),(361,103915996954781),(369,9187550532977523703905),(374,9408969986663605567636),(377,11806479192865622130719),(386,1720444882952609823),(391,140200686117036),(396,12618009843414641926169),(398,105015642783903),(400,5192928284428645720605370663420063),(405,633902378470167539338148495518),(406,9371810781190369230996),(414,9482495749231985631398),(416,16711942240),(420,1153060605781311648),(421,136352931709024),(422,9445872482560169468049),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(430,29319919473864323226861616),(433,9187518997881305768086),(437,1026932878649892996),(441,1468220762757849127),(442,1468229558850871302),(443,13909236878833202159641),(444,70125372315538792245166215),(450,1080973868241920017),(451,963883583378350214),(452,38387564200849228427616281),(453,1035945575462789254),(454,77380661420840224095264902),(455,42374274409554959393029212890417307796),(458,76473782494087081736003741),(463,15053020595190753755202),(465,112709740839044),(467,500916249433740747871160036878566971506754),(468,113809252466820),(470,15302197373),(471,120406322233476),(472,1040435979809554582),(477,756690502862184469),(488,1139516820879220884),(502,277330608654923736974124138512),(505,5132071145447509533567530713817236),(506,9445881522747994464413),(509,1116998264529788953),(510,9335065921172810416158),(513,125908712800453),(514,1080987069898621072),(515,1144037465621446814),(519,1139531116677685405),(531,28412966809695372986990612),(533,122608969900183),(553,1585335794821341201),(559,725166955476254736),(560,1585320401323122719),(567,1540281106178498585),(568,98966248038424),(569,106115557138606),(570,12618144956902162227225),(572,16643784757),(573,1012738319093439244299231444996),(579,1031430430090764457),(583,140204713124028),(584,8523422693281852891271),(590,5152358511949326712702265077440537),(592,15436906723),(599,15033368672),(607,103366241173657),(609,1044961022799282309),(610,19647258430254538324885512),(624,127008962584740),(627,574474000446768719124063371396),(632,139104932995301),(639,125908175888532),(640,4685981958111478136912),(641,279807395833728110513388732462),(643,626455695070067496728996790336),(644,1144046262788087982),(645,8560194581487600410695),(646,1144052860663316666),(648,262474421489161483201370275844),(649,4685981958111276752966),(651,307042076661112988414421516332),(660,1080994217999302828),(661,1135039063399170237),(662,1135037413527748780),(667,111225861386506744799698991),(668,12064675088394053337134),(674,77380144848956864486310063),(679,77380661434356521609183406),(680,1144046262788145326),(681,1144045712428351662),(683,14093884491596496093265),(685,62642161466218460824566138751028371460),(691,34156213156237184156049425),(692,61149619874742447844358451759849865233),(695,77380587633869978248642737),(701,188022797295683),(727,1017933926738911410),(728,1040442026653720711),(733,631425893116791523306403692689),(734,633901773896662836524113854623),(739,945862962411823154380201713688),(754,15235317908),(760,1139547610426122409),(765,136905372795105),(767,9408884439712907468979),(768,1720444884026613847),(772,1751936540138848260),(773,589329584920792282746229022742),(774,1769950938648330244),(775,1787965337157812228),(776,1153027620096827559),(777,1751958533056086060),(778,1823994134176776196),(779,1842008532686258180),(780,99516138307731),(781,188574767759422),(782,51511276651187504081652008679085514756),(783,11843318661460032880688),(784,1860017436120891414),(787,3350793),(789,3318031),(790,3481873),(791,1769972931565568044),(792,5192928280801204093415234110562463),(795,3449113),(797,3514649),(798,3547417),(799,3318043),(800,3350811),(801,3416349),(802,3514653),(803,3547421),(804,2547999),(805,3547423),(806,1787984030600568836),(807,616563963369094323335022846103),(808,3186983),(810,136351522684952),(812,3350823),(813,14352044320389790793794),(814,14499618272979467206722),(815,1783483730447679532),(816,12876304794493026664514),(817,1000352270494138392211066683448),(818,1842030525603495980),(820,11252991316006586122306),(822,3416373),(824,29319845686888028522872880),(825,38387195238940657437827097),(826,33249297426071185527193622),(828,3547447),(829,14942159953224739758086),(830,819741999438700567),(835,3547457),(836,32040297760945562395926534),(837,3318087),(838,14942340130748496445506),(840,92368775725188),(841,1026900988382969956),(842,14610298737421724516418),(843,109960961769604),(844,864771401797632064),(845,1134987379439861884),(846,9445881522747390484639),(847,227055460081686),(848,3449175),(849,31435871731111196889497625),(850,188574767890526),(851,2515281262251981717995589676318748),(852,76169411045732989051043988),(853,1143994578694602878),(855,2892061),(856,2892057),(857,34156213174255431157792848),(858,3514721),(859,1080944183911415920),(861,3383655),(862,104466155495590),(863,116010624778388),(864,572010485298987070),(865,9334876759546322591913),(866,981902380337037398),(869,3481969),(870,981897982156128310),(872,1035908187637710950),(874,4464580475937112916016),(875,139101174472878),(879,684627416702812184),(880,1008886589873487968),(881,3416445),(882,810728206269186100),(883,38387453479834795660214320),(884,148569731631237255140802199564),(890,8892362075606959333524),(910,548888),(911,131957302001805),(918,77077249176143168443449368),(924,18777495616067495222806101935008038916),(929,4422080338314117699579800034803847),(940,4685909891719199383574),(946,711649014467035166),(957,4685909891719199383577),(958,140204444623079),(959,9408979020801700774077),(960,62870599741582824055120008),(961,62870599741582824055185553),(962,1117012568181407864),(964,8560253110688288637014),(966,1148557009912389861),(967,1148557009173881015),(968,1932106369059242001),(970,1616862092798517342),(971,15975272211788459089928),(972,1148557008569901229),(973,1148557009375518910),(978,11437373174605389684767),(982,5132043899280078874222411591221302),(985,4464580491881843458070),(992,1491011),(993,1724912745901907990),(1005,633902378470176560832933511326),(1013,1040437078246555702),(1019,140754603188397),(1026,9408965508355497320607),(1032,9445872513900076630220),(1033,1585320401323089951),(1034,1117003217701371920),(1036,99516809379987),(1038,1031423831812767891),(1039,1148518522240204950),(1040,4464580475937247166520),(1042,1116972980930379896),(1044,1085493418036633764),(1046,824258248953725061),(1052,1860056472676524126),(1061,5030552625516973389041000359534712),(1075,1697926886091186270),(1080,13208693008427788361832),(1087,11806488200064943980599),(1089,193520556818509),(1091,3579091736498750930966),(1098,2398346976349900759062),(1099,1376313),(1100,1540287703919812687),(1101,8855473083358559150134),(1102,139105000063037),(1103,104465887043734),(1104,13208413752811003355174),(1105,3383639),(1106,3383607),(1107,18740416487081879581933576),(1108,1265545583910117398),(1109,2287648496957364813844),(1110,1071984270166614182),(1111,10330568525234946908180),(1112,1720444884228038718),(1113,72544293883936524698296489),(1114,8855464075059792781364),(1115,11437260579116945711126),(1116,3468379729812980416532),(1117,19647258430254538324885524),(1118,9372026978707803414633),(1119,140754603188460),(1120,3383679),(1121,572008835561537558),(1122,140204713124076),(1123,8744567407048492089396),(1124,106115691282591),(1125,16711581748),(1127,16711680064),(1128,12885884992),(1129,16644251768),(1130,1253496),(1131,16711352344),(1132,983064),(1133,4888635188481643205678709427503273),(1134,12080848948),(1135,140204712665276),(1136,1157562001888608320),(1137,6641395388265725198388),(1138,1720444882482896927),(1139,140754603188412),(1140,140204712665269),(1141,5608377720134768689176),(1142,900806792731369495),(1143,11437260579666835742739),(1144,262470492037476332793191841836),(1145,111225640025578959729721392),(1146,1062275868309898563590751469634),(1148,1157494381789249600),(1149,1148518521434792086),(1150,1148518522240098454),(1151,269899643983874462136911577092),(1152,12886155328),(1153,8560329705973257527465),(1154,9445633791779783557136),(1156,77380661434350473758285983),(1157,1148518522441425046),(1158,168797668150216573936684183442075429158916),(1159,12215066678),(1161,11437526296993122934822),(1162,8449514112650317209748),(1163,1148557008301367453),(1164,115461875736709),(1165,16912810037),(1166,106115355779241),(1167,9445818439364976648352),(1168,911200342696349283335164002352),(1169,140204444623077),(1170,109961431654452),(1171,1153060609002873020),(1172,8560113505701406507143),(1173,968374537145360519),(1174,12617949331),(1175,1144031964371361887),(1176,9445818439365111021737),(1177,8892375605650314879142),(1178,1153060609606557877),(1179,631425891714888518797667762206),(1180,140754468945981),(1181,855784545856987271),(1182,93694961046367352297668639),(1183,9408978994412616229012),(1184,140754468380829),(1185,1153060605445677230),(1186,103366375415956),(1187,13208440776058035019846),(1188,1396151622303997977),(1189,8855464059666629992472),(1190,8781695141206178586793),(1191,855784546259771542),(1192,140200551833772),(1193,1139547610493288574),(1194,11806208974138932191257),(1195,9408979020801700700329),(1196,1860056471602651158),(1197,194070111248406),(1198,436900846740570134),(1199,572010484829126678),(1200,8892235973167320187016),(1201,127007486173270),(1203,15302459517),(1204,15302459445),(1205,9150490364358582894712),(1206,1855518784765788216),(1207,8855464076159304409142),(1208,1044961022799585444),(1209,137454121574547),(1210,1544804498760589406),(1211,1720444884026400827),(1212,11806488200064675479583),(1213,1153061709319880926),(1214,5829855722268025618455),(1215,76171182140357687318487176),(1216,9334921796642577686697),(1217,139100905971886),(1218,100617461989524),(1219,1540300898059345990),(1221,9445872502351714492564),(1222,9335097462319832735945),(1223,1139534964633067667),(1225,139100905914525),(1226,194072325898302),(1227,1153060605445644453),(1228,3514711),(1230,631425892489710327135999434904),(1231,824246153520529555),(1232,1153027620096696465),(1233,9408654724793481027741),(1234,2039976),(1235,1441249191900184632),(1236,1585329197751713809),(1237,549700692145356836058130727057),(1238,1261090912549937172),(1239,1080989268317249641),(1240,103366375415972),(1241,34156139369260889183625233),(1242,1040433780048076967),(1243,77380587593330981982445756),(1244,62870636662092569238446216),(1245,1720444884228038750),(1246,72544293960492768682025108),(1247,1148538315596882077),(1249,99517749108884),(1251,139104932995241),(1252,139104932921537),(1253,900799097895395409),(1255,1144019871287582878),(1256,1031423831812808851),(1257,9408965508355296051359),(1258,7121298999746992791697),(1260,963857191877664901),(1261,6936754982421794029713),(1263,19647332217230833163091988),(1264,9224227824150620070042),(1265,119989097627488584571437060),(1266,1153061709319880894),(1268,173624112959347091407924469913471532474730050677571609),(1269,16711483478),(1270,1026924081684324520),(1271,109413689344135),(1272,12987016795678822875185),(1273,1080990369707925609),(1274,8781695141208258961583),(1275,1040455769877504071),(1276,4685909879624235917343),(1277,138553766936697),(1278,16913301625),(1279,11437256077716543168550),(1280,1044962122310148135),(1281,1040432131183337631),(1282,93694961005834403882016775),(1283,11327897825714056946699801665292157669775748677636),(1284,75564874335441879278280861),(1285,38387453493357689371549721),(1286,9445872513900143747260),(1287,1044962122310688903),(1288,30830043577577798159613956),(1289,124807187701924),(1290,1026940575633997924),(1291,124806717800596),(1292,1040432131183132807),(1293,1148555357825917087),(1294,62871559003799854343397511),(1295,9298023808193663434908),(1296,1031423832416747653),(1297,131403921899695),(1298,9445881522744773197999),(1299,100617462079638),(1300,9335183005420965167254),(1301,1148555358832672879),(1302,1148518522441531542),(1303,572004985794191385),(1304,71939277553794800009076881),(1305,9445881522745175892149),(1306,104465887043719),(1308,1071984270167023814),(1309,869295344537821334),(1310,1148550411030372524),(1311,9408740297033415835678),(1312,9445818439364506919072),(1313,9445872506202756776100),(1314,9445881505701738938527),(1315,15302295673),(1316,188026622558295),(1317,1153060609002479789),(1318,9445872482560169549984),(1319,115461677079162465094197310),(1320,103366241173637),(1321,1153061709319749822),(1322,9445872501801958678696),(1323,8486529194685113376822),(1324,1720444883154198590),(1325,123314603042287727034376258),(1326,77077544396104293640642719),(1327,1657386792460812336),(1328,1540282755445891091),(1329,869299739899117598),(1330,1153060604975890604),(1331,8560113501852780404871),(1332,1148557008100139191),(1333,14094467093),(1334,227057674731582),(1335,1148548762098712766),(1336,1720444882952527919),(1337,1139516820879220900),(1338,9445881489759759950000),(1339,9482446177196128600118),(1340,8781695141205171814550),(1341,140754468438195),(1342,139653278580857),(1343,210015244607582),(1344,1720444882952659003),(1345,1157565308946219072),(1346,4464580470986961485832),(1347,14430011540),(1348,1720568580225638479),(1349,109413554888838),(1350,8412530531066719535204),(1352,9297974246605583335548),(1353,118210654806173),(1354,1720444883154100286),(1355,945866436022542470),(1356,11437373169657520111635),(1357,140204713058492),(1358,8892375605650314944687),(1359,1148557009375109293),(1360,122060220711062),(1362,15237582597774652137494),(1363,9445881514501053358239),(1366,77380587593330981445533873),(1367,9408979020803646857375),(1368,1071983720276615337),(1369,77380587633869974691815598),(1372,1540284404713381910),(1373,1004420927826411550),(1374,1148557009912316094),(1375,138555109081141),(1376,29319919473859373075431432),(1377,869294244891959444),(1378,1445689569004937238),(1379,8412661165696912359556),(1380,4685864843627626627097),(1381,77380661434356521609445582),(1382,1153061709319905485),(1383,62870636662092569238446220),(1384,99517749117085),(1385,7895918079571503816727),(1386,1144046262788169902),(1387,1144031963700273247),(1389,86441664383096057816621070),(1390,11437445232199427612719),(1391,11437445227251557908487),(1392,11806208974138999414801),(1393,9408663734191960457385),(1394,3088737),(1395,1540282755446136863),(1396,1035950524204638342),(1397,15302197369),(1398,16912810105),(1399,824251101457080452),(1400,1860056472676524094),(1401,15237555588271918473241),(1402,136354743648309),(1403,100617462005910),(1404,1153060609606951141),(1407,1121527164602982497),(1408,436900847076171798),(1409,38387564205356127059689510),(1410,1148557009173881022),(1411,111225344855152483302383633),(1412,14093884491596093440062),(1413,69218419579299602711494788),(1414,1441256888481579064),(1415,8412530547011919970436),(1416,1080956277666685031),(1417,1139548160047677613),(1418,12080971897),(1419,140754200436967),(1420,1153061709118160991),(1421,1585320400987488287),(1422,136354743689336),(1423,8892375604550803300525),(1425,99517077823622),(1426,62870636553997930703454343),(1427,140204712665245),(1428,7010587004609248796804),(1429,9445881505702342967468),(1430,563003285842878486),(1431,138555109965944),(1434,1126026915805282482),(1435,10330428911995486150678),(1436,10330469445491375652884),(1437,1139548160517382318),(1438,11806208975238443958297),(1439,2292174757820739162940200808988716),(1440,8560329682331811217544),(1441,38387564200851427920691238),(1442,9445881516150320775343),(1444,140204713058533),(1445,116011228913814),(1446,1040432131183288470),(1447,9408884439714182586569),(1448,1031427680908943508),(1451,100617461989529),(1452,9445881516149314142367),(1453,1697904892972556313),(1454,2435051291319650533380),(1455,76473450488728050480898217),(1457,1062977070777835684),(1458,16711598134),(1459,125354527105048),(1460,2398355985748246061078),(1461,15200409883701556994079),(1462,1080994217999245484),(1463,8523395679382683246727),(1464,9335137996365948010660),(1465,140754200338601),(1466,15237402448841687744537),(1468,14093884491596093464663),(1469,1044931881915957381),(1470,8191322758109539254407),(1471,10330568530182749233172),(1472,1540284404713676831),(1474,77380144848956864553558185),(1475,124809201172684),(1476,105015844151468),(1477,5192923329041046821279297073610782),(1479,1720444884026400823),(1480,4685968444013859700798),(1481,140754200436905),(1482,62871706577752443885592712),(1483,864795044384989340),(1484,139104932995303),(1485,71335072983970160288530573),(1486,9408663734191356371094),(1487,1031424932129874068),(1488,1044961022799282325),(1489,1144046262788145329),(1490,9335097462316812542088),(1491,8560329705974398263431),(1492,119687567288493311217205314),(1493,13503521126143398363185),(1494,824253301151490183),(1495,1135026966690889852),(1496,1040457421293019305),(1497,100617461989533),(1498,9445881522748464226476),(1499,11437373172956055117849),(1500,15237402452140289875993),(1501,1153060609606541486),(1502,792726454291046533),(1504,131957436235919),(1505,122416357268346466149736473),(1506,1540300898059345942),(1507,9408965508355497320620),(1509,1148550411634647206),(1510,16644841592),(1511,1540282755446136851),(1512,76473118411307575621886121),(1513,188029843783767),(1514,8412539543764673265764),(1515,15237582615368918556697),(1516,4685896368825488048176),(1517,8560104494653659848837),(1519,104465887043750),(1520,20771337592410081520240230993746149422),(1521,1540287703248461831),(1522,15089828501747556081668),(1525,9335097462319832539309),(1529,1612345848116011055),(1530,122106193731489567728967709),(1531,14094852773211955454031),(1532,315820256148460409418912161102249963167880),(1533,981897982156111924),(1534,57430876234641815261855886),(1535,767556375848779145243385061398),(1536,8560329705973257527431),(1537,115461676862963292083855447),(1538,869295345343234198),(1539,9335083949869669654692),(1540,9335137994714801275044),(1541,9445881521098123124919),(1542,76472749255711228795732020),(1543,9445872508951535845545),(1544,76471310414200724954185792),(1545,11437373172956122243091),(1546,96717496956336108350971925),(1547,855784545857036423),(1548,14905446628856175190060),(1549,77078356079854138502127764),(1550,9335137994714465509540),(1551,1035947774888738918),(1552,7121294493398921978023),(1553,119860593524904),(1554,8892362064611037724836),(1555,1085493417432424617),(1556,8523413686082799534249),(1558,9445881516150320652447),(1559,140200551743647),(1560,819738703185846329),(1561,1085478022457639057),(1562,1040457421158785193),(1563,132503634845865),(1564,84628017358723585962909721),(1565,76470978278226308315119761),(1566,1031427681043259561),(1567,11843201542577732378649),(1568,626459624743009982783893438609),(1569,5792966772361092276360),(1570,1153060609606459566),(1571,1860038328989442073),(1572,9445872482560639369390),(1573,1040432130579153043),(1574,9408979020804250853545),(1575,106115691372716),(1576,1040432131384615062),(1577,72846303991423745291264150),(1579,1153060609002537134),(1580,633884543714959929812338901016),(1581,8449514115399096279176),(1582,1148557008569901247),(1583,8264965591174996852832),(1584,453140764507470868012605882392),(1585,76471605571119701638324383),(1586,824254950418931862),(1587,626455393059973521956687487112),(1588,76471568704654251964833942),(1592,7379458821943284801668),(1593,9150409306713055330424),(1594,860257354125074454),(1595,9408699765738161119397),(1597,140754200354985),(1598,9335097462319832473769),(1600,9408956492908697215096),(1601,614081130122143145027645145104),(1602,105565196853312),(1603,1139548160853319905),(1604,9335119967120742359092),(1605,1153060608197116061),(1606,9335083936124767641753),(1607,3023169),(1608,1085494517279613097),(1609,846776247426293908),(1610,815247201408360596),(1611,4169428084752130891798),(1612,125357211492416),(1613,13208377720715449131055),(1615,9334903780586948034588),(1616,11806425149670295011375),(1617,26296534932601733705498649),(1618,72544293960483971649290372),(1619,9335092958717990576297),(1620,9335137995816191828137),(1621,5192928284428313638696689675346056),(1622,139104060465340),(1623,76775977064526833899610262),(1624,5172633491494854327299237135769750),(1625,1062975419631083653),(1626,77682892794679635771465878),(1627,896316943107244164),(1628,77682892871240829436764310),(1629,9297983259302731743356),(1630,9408843892471041876020),(1631,1585329197751697425),(1632,1080994217999040589),(1633,626467786025373107750727573661),(1634,11806425149670295011345),(1635,102266461036689),(1636,34155733495837677100400657),(1638,9445881522747994398879),(1639,1724948482781536326),(1640,8560194570494699405457),(1641,10330568525233336295444),(1642,9408843892471176093750),(1643,1153060609606402205),(1644,1153061709319626942),(1645,824256599484965011),(1646,11364045560524539461652),(1647,1080995317645164711),(1648,8560320698774204096645),(1649,14093884491596227657809),(1650,8560158547195238596744),(1652,77077581330138582339649705),(1653,1139516820879220757),(1654,846844682496500415865180053526),(1655,869295345343234214),(1656,9335092938926110187689),(1657,76473782543651418662207660),(1658,9334921801040758481065),(1659,119860593524936),(1661,76473007604740144639770648),(1662,72846562344937562890952873),(1663,767607452374294495122528845831),(1665,1148522920018280607),(1666,9445818463007429484711),(1668,1044962122512277637),(1669,76473819441645366543835308),(1671,1153060609606852813),(1673,9445872513900076630225),(1675,10367462016680968249369),(1676,97019507009774634112565255),(1677,626470506219147708956918579336),(1678,15089945617330784911409),(1679,1139510223205376148),(1680,124807321936022),(1681,9371981942711529709673),(1682,8486529193585601749044),(1684,810731503931105337),(1686,76773541770015293968515198),(1687,8486529178192438960152),(1688,626470506182335285602792186004),(1689,1035953272043544681),(1690,70126220757662196286144644),(1691,9408884439711296618665),(1692,76775645023141754001875113),(1693,1080990366486700137),(1694,1080990367828877417),(1695,574474000741979680196294533256),(1696,6752319066331931508788),(1698,9445881522746383933623),(1699,1589801456465264660),(1700,29319661219442341544402964),(1701,140204712976577),(1702,77380144830941916288123055),(1703,3579060194255640403988),(1704,1040433780786299047),(1708,572010485164728342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721406,get4 s2721406 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721406 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54636e855b0f2d 0x2dc20d807b0f6d 0x4340b48597107a 0x149c0f6407b893a) (w 0x1e144c985c11412 0x182c5a785cf0a92 0x4ac2c7858b0816 0x1edc06285a509de)) (q (w 0x2c9c41e83fb016e 0xe418c412b81da 0x18cc4cc811716ba 0x25246648bb90cee) (w 0x4ac3ba846705f2 0x202403d87ef01da 0xfec2cb88231112 0x30424e8169164e))) (q (q (w 0x1ee23c810d0176 0x12644418039140d 0xc642378813022e 0x2552095c0e708ce) (w 0x1dd45dc82bb0cfe 0x16fc1fd88090fde 0x2c9c1fa80c505de 0x1d4c2d285e30f36)) (q (w 0x2fc03e85971122 0x210203dc07b021a 0x1f403d8159887a 0x31ec1fa83ba82d3) (w 0x2fc3a243bb8bc2 0x3162f0843d018a 0x11e61d083a50919 0x11e43c68b991021)))) (q (q (q (w 0x2c9c2df82d70656 0x10f41dd80c50e8a 0x10e40b485a50bc2 0x1ec08680bf0836) (w 0x2d3c24f8a4680f7 0xd8409986e4818b 0x13fc20c844d0922 0x13bc0628bfb0816)) (q (w 0x12a452340c5997a 0x3141ad8c890bca 0x1e743e285a509de 0x1f43eb810d016e) (w 0x51a062c07b0fa6 0x41c148413380f6 0x240c265837b0b9e 0xe3c2c7858b081a))) (q (q (w 0x5a61fa81bf09de 0x39c17c837702f9 0x26345a7824082fb 0x168445a849f09fe) (w 0x1cf405c80bd02a2 0x13bc0be87bd02d2 0x1efc69487c50f3a 0x2dc259841b1a96)) (q (w 0x1f4c03e87d7021a 0x1d7409987c908ce 0x31603d87d1018a 0x34a43de8c3f0669) (w 0x16fc3df8bb50576 0x1f4c2d28d4b0fee 0x1e6c177853b0bc6 0x1f403d87d7018a))))) (q (q (q (q (w 0x178463d879c818b 0x1ec062807d0fae 0x316281856280fb 0x30ea086c46d0841) (w 0x1f432a413382e2 0x107a0a8c07d11ae 0x3d4625416993ee 0x5a60b485cc82fb)) (q (w 0x230a120c9cf04b1 0x96618480f181e2 0xd1c2c18521189d 0x29a423c881085af) (w 0x58c4a7432b8b4a 0xc6c5268a690a9e 0xe3e05f88b886ef 0xa221ddc0ed052a))) (q (q (w 0x2d2452343f58b1e 0x16543f2446d85ba 0x16945068a46891b 0x255c575449188da) (w 0x11b42d28a0d0922 0x16545a8886e88db 0x16cc2ca82168923 0x12762ca87fe842f)) (q (w 0x23242c4819704dd 0xb7412989310b7a 0x148645287a48a07 0xcba022c0450e85) (w 0x1dfa0f3c1e503ce 0x1642197c2df061e 0x1fdc25082eb055e 0x1e6c3ed840b1692)))) (q (q (q (w 0x150c2df8cd70b4a 0x552175c5a513ca 0x37420c40a7814e 0x4c006801106ae) (w 0x100a0aac5230806 0x156e57c8c0f0b4e 0x315a2dec4891859 0xfbc16b460b8dae)) (q (w 0x1f2216bc25309fa 0x15140f646558b2e 0x16142d48c7d186e 0x1b5a33bc4f50a32) (w 0x1a622a2c2530a8a 0x1141c5468f982e 0xeac1d0808b07c2 0x22e33b855a808b))) (q (q (w 0x152c0e3838109a1 0xe062cb87c4838f 0x9ba1c5c5971819 0xb7449a819f0b12) (w 0x152e2ca88688757 0x1b5a33bc0ab01b9 0x441ab4699836e 0xbe468b8cd286af)) (q (w 0x94c1978a748dcb 0x133c4518174865f 0x229c08b81ad0c66 0x292c532417581da) (w 0x2d642de8d028def 0x1d0e2408a148e27 0x33542ee8c2d0641 0x1dfe54f85a5176a)))))) (q (q (q (q (q (w 0x1f7c130831f0571 0x1504559898319ee 0xae62d2877f0a86 0x126a18fc2090451) (w 0x23a410b477f88aa 0x16f419042178aaa 0xdd2190c5a516b2 0x12e410a83cf0a72)) (q (w 0x3cc2e6827f130e 0x3ce2328bc505f6 0xfb447882c915c1 0x1d0c55742159512) (w 0x14845b5427f8642 0x2ed43f2827f0eda 0x2a6c37b82bb0a86 0x1ab4409427f953e))) (q (q (w 0x220c1668214879f 0x1b6c34386b50932 0x11944608a810dba 0xd861b08918842b) (w 0xba1f6c2dd1629 0x249c2c282df05ba 0x1062017c51915f2 0x1e9a16fca4304da)) (q (w 0x14643ce82df06be 0x165c4938af90b0e 0x2f448642df95d6 0x1cbc4d486f28a73) (w 0x23c4178879e8b7b 0x1d6c11a83e70d3a 0x1e8c3d887b50f76 0x1804346420d841a)))) (q (q (q (w 0x1d0e19c86630aba 0x1e8210cc2190ac5 0x69c64f43ed87da 0x1e8446f87ba834f) (w 0x2f4095456387da 0x33ac3cf412b9a9e 0x1e1623282591a9e 0x2f3c4d4801b0c39)) (q (w 0x228c35a8117115e 0x1b4c36d86790c7a 0x3b413c84650dba 0x1bbc671895e8c3b) (w 0x18742d084211332 0x187623287b501da 0x268436d87910df1 0x1d6c30e87ad0b42))) (q (q (w 0x1e7421f87150f0a 0x128c3da87a70b2e 0x158c57582df08ca 0xfb63d0889707da) (w 0x1e9a2b1c2df0f69 0xfc33d4785887e 0x228c31088af084a 0x306436e86d30c7a)) (q (w 0x1b5441085a1046a 0x884265478781da 0x1ebc24f85490bb2 0x1e7a3c5c4d31622) (w 0x1cec3c587871466 0x225c58a89411306 0x16943d887a30576 0x1ad43bf47878e2a))))) (q (q (q (q (w 0x83417886db11e2 0x1b5441085a1046a 0x260c39d82090f16 0x1a743cf8b151282) (w 0x118c22e84670eb6 0x16943c2878708b6 0xb7c3d187b10f76 0xaec1f6889715d6)) (q (w 0x8d459f420d8ac6 0xce45408499059a 0x1b6c34388c10d6a 0x27a23c3c6dd0da6) (w 0x134c58887af038a 0x18743cf87870b42 0x25044c1873b0412 0x11943c28715162a))) (q (q (w 0xb7c3d187b1041a 0x158c15d83ed112e 0x83447387ba841b 0x1cec5e182288f0f) (w 0x1d0c29b89411376 0xf942ab879d0e2a 0x220c24c85970f0a 0x1b7434387b10f46)) (q (w 0x1b2c36988c11146 0x168436d86b50db2 0x308a29bc465112e 0x29942d38b23038e) (w 0x1e7424f85bf1316 0x1384100898d0b2e 0x1ebc1af849f0952 0x14dc2698b110f4e)))) (q (q (q (w 0xfb410685630f0e 0x71e3d582df15d6 0xce419a82351831 0x1b545fa83368403) (w 0xbfc5388336841b 0x178c3dd892f042a 0x1ec43d1841b0aaa 0x1b4c46086dd0d0e)) (q (w 0x8a40b585c085bf 0x5ae36a83370576 0x2f408c80190279 0x248217fc6470c7a) (w 0x5ac15d868d07ce 0xbfc03843ed8daa 0x1dfa038c2ab0282 0x2874348414187ce))) (q (q (w 0x20a031c17100c6 0x1a4412b80590386 0xaec2e0807303f6 0x267c031822d0daa) (w 0x37c07681710f3e 0x107c210875b06da 0xf8c1f286a708de 0x220c24b84990f4e)) (q (w 0x1cec3d887a30b66 0xcc430285a50f6a 0x16624981c70b3e 0x2102031c66108b1) (w 0x26f42e04083887e 0x1b4c4608a8884af 0x221222cc6db0d6a 0x2f94211453794fe))))))) (q (q (q (q (q (q (w 0x2a241e48cce8aaf 0x2fda2b1c4650932 0x158c35688a31182 0x11441f6456388ca) (w 0x1b6436586dd0d0e 0x69459443ed8b42 0x54427083d104b6 0x1d6c18988390f5e)) (q (w 0x1c5430e812b0f3e 0x18f445186b50f0a 0x168436e86d30db6 0x1ec43d18aeb0b66) (w 0x179c49787a70f76 0x1e842fb87b50836 0x1eb2095c493038e 0x10fc38a81510c3a))) (q (q (w 0x128c0958b110f5e 0x17dc2f387a70f76 0x2bac24981c70f42 0x165c0d4879c8257) (w 0x28c2095c12b0e76 0xdb409980a3043e 0x45c21180b7009e 0x228c36e863d022a)) (q (w 0x18761f880890da6 0x198622e8451092d 0xb2411485170431 0x168416f87b48433) (w 0xb7e0958493038e 0x45c21280391219 0xaac17f8be5022a 0x8d411488f11042)))) (q (q (q (w 0x296c346816b0462 0x1a1c2d987b10e2a 0x1b6436586dd0c7a 0x228c2bd81410cc2) (w 0x12641f284970da6 0xe62d086db0d6a 0x201411482010f3d 0xe9c1f6852f0462)) (q (w 0x1b7434385b30936 0x1a342d286d90d96 0x1ad40a087a30f62 0x20820b5c5a10db6) (w 0x8d411488f100e2 0x1a3436e86470462 0x1ad40a0865b0c52 0xcda038c5a10db6))) (q (q (w 0x125403886d50432 0x1c543ad868d02d6 0x1a1c2d987a30f62 0x16942b481410dba) (w 0x1b6436586db0d6a 0x118c233845b0b42 0x155430285a50072 0x71c2cf866105be)) (q (w 0xcc457584a30926 0x168436d86b50256 0x106c22140398f0a 0x72c148416b8926) (w 0x15fc1ce858d093e 0x5ac1af84f30952 0xbbc29780df06da 0x29643008421083e))))) (q (q (q (q (w 0x158c23a86a70f3e 0x1ed42f185190f76 0x167c2d987b10e2a 0x23045758493038e) (w 0x1e141f188a30af6 0x125c36988830072 0x168436d86b50932 0x1c5402c86f882d7)) (q (w 0x1e1436988a30256 0x5ac1f585550072 0x168436d86b50932 0x5b4193879e80b3) (w 0x22430e80df01da 0x4bc2d080791846 0x1be4221817108b6 0x16942f187b50ad2))) (q (q (w 0x1c54497873b0eb6 0x124c0e3859f0836 0x1b64365812b15d6 0x119c01c87850b42) (w 0xc74690403980b2 0x1ebc339879f15de 0x12a40d281a3093e 0x1e743d3835f1812)) (q (w 0x1eec51785970eb6 0xe4269812b0e2a 0x124c0e385e30f0a 0x13fa02ccaeb0a32) (w 0xd5a044c59104d6 0x3384044840d0816 0x13840a8898d169e 0x18143d785a5093e)))) (q (q (q (w 0x1e1402c8b110f4e 0x2bac24981c70b3e 0xe4269812b0662 0x14fc3054039912e) (w 0x17dc24c83e30b02 0x2262cb87d080b3 0x126424b845114b5 0x33c3c18c3a8257)) (q (w 0x71e51f87c482d7 0x8ca0e5c0d51a35 0xc044bc8a5914e2 0x20ea10cca7f060a) (w 0x5ac3a24233887e 0xc7c100416b8e02 0x9ae06a868d1a3e 0x1dcc3b8875d07ca))) (q (q (w 0x347a16fc1110e3a 0x1c043e280690f02 0xbdc65042ff887e 0x1a34182c2010452) (w 0xbfc06a87cf063f 0x1c7411983e507d6 0x9aa17fc3e30222 0xf941f586fb0e12)) (q (w 0xb7c17f81770466 0x44438e80390cc2 0x48a0bbc8830932 0x165441941239492) (w 0x310a135c43f0467 0x10fc380874500d2 0x2e1216fc42101be 0x146448082ff8bee)))))) (q (q (q (q (q (w 0xc41c0451789ea 0x10fc01c89010926 0x2d2407988408c53 0x165c0bb40f38aaa) (w 0x10fc314852101e6 0x228c36e86790d0e 0x1b6c35a86d31182 0x23720bbc26b0b42)) (q (w 0xbbc53646478b2e 0x3cc28b4345868a 0x1d9a079c039087e 0x1c040bf816b15ce) (w 0x10fc3a280f3070a 0x5dc01c849907c6 0x230445186dd0cf2 0x168436d86b50da6))) (q (q (w 0x66c62740f384d6 0x1a5c0de893b03aa 0x94409180d3018e 0xe143808069030e) (w 0xf8c21f85170ff2 0xb14586893a80d3 0x34c06389250d2e 0x31c5cf8380818f)) (q (w 0x1f7c03486dd0d0e 0x1ad424c80f3087e 0x1b4c451826b0db6 0x862063c0390b42) (w 0x15545a4808308b2 0x1b7434381110e3a 0x220c24c86d31182 0xb7a069c6db0d6a)))) (q (q (q (w 0x10fc3a280cf070a 0x3dc6328cc2819f 0x33c27a80d30ece 0x1f7c03480c70e8a) (w 0x228c01c8499087e 0x168436d86b50da6 0x1ffa034c0f304d6 0x31e52385950062)) (q (w 0xbfc2be83d50ab5 0x13d4067c5f704a6 0xc43fc40d38a32 0xa6c21f80f38f8a) (w 0x1a401c8493052e 0x5ae5cf87de8247 0x9ac21f87c5124a 0xe409186290542))) (q (q (w 0x3bc4f1406980d2 0x48e01b860e81df 0x5de01889370fad 0x1a340bfc2290401) (w 0x8662f38aa6830f 0x1d82135cae50b41 0x31a16fc75f14d2 0x3cc0bb87bf19f6)) (q (w 0x44401c84930b2e 0x31e034846708ca 0x5de34682bd0401 0x1d7403684fd1955) (w 0x1f1217fc5e30ece 0xbfe17f843f155e 0x1d141048141030d 0x1f1449281a91a3e))))) (q (q (q (q (w 0x44438e88371076 0xf560a0831e830f 0xe417f843f030d 0x119c22e846308b6) (w 0x1ad436e868700d2 0x31c14d85a10db6 0x1a423280830b2e 0x4d43fb81ec818f)) (q (w 0x18c4366840b089a 0x2b3427e869d185a 0x71a0c3c5a50bc6 0x1a42338597087e) (w 0x1a42328083018e 0x20e0768b3680d3 0x31e2b083b700c5 0x71e401893f0f9d))) (q (q (w 0x10941e484511219 0xbfe24c84971106 0xbfc5d483e90efd 0x183c306862500aa) (w 0x158217fc01b0172 0x237c1db88071456 0x16cc24d890d1536 0x2c9c39e43c98b4a)) (q (w 0x32fc22f43e9927e 0x2a6c48a8a8304ae 0x1d843a087bf1282 0xf2424a83e90ff2) (w 0x118c22e846705de 0x1c5e788ef08b6 0x28140e382ff034e 0x45408b80b70036)))) (q (q (q (w 0x169413c87c10b66 0x245422141a781da 0x1b2c0d341c79836 0x19e431e88a30d6a) (w 0x1b7436986db0db2 0x165c475829d0b42 0x171403480390b66 0x2abc190872c834f)) (q (w 0xf52190c5e3159a 0xf2613c87c10cc2 0xb9c0b889151835 0xf2438783e981b2) (w 0x1cbc1f583e50de6 0xe424c87210642 0x1b6c35a86dd0d0e 0x1b4c29087110e56))) (q (q (w 0x9e40d38c310b42 0xc862cb80690e2e 0x3641738171038d 0x15a41e486f30e1e) (w 0x116c2318aaf0e5e 0x1cac38887170642 0xe4249859f0836 0x148436e86870b4a)) (q (w 0x1b2c36d86b50da6 0x69c61885a10db2 0x71e2cb806904f2 0x2d7409d80930da9) (w 0x2f3c24c8497000e 0x1b4c45182790f82 0x6c2d086db0d6a 0x2d242ca88648277)))))))) (q (q (q (q (q (q (q (w 0x228c2d982ff10f6 0x45c36d86b50da6 0xc862d086dd0c7a 0x1dcc39b85e31281) (w 0x335c39e44598eba 0x117c4a0801488bf 0x562d285e3185a 0xb9c22189150a95)) (q (w 0x116400a87d10ea2 0x124c2cf841b0642 0x116c05b85210f82 0x1b4c33c8a050276) (w 0x1b7431e8b39022e 0x165c0e380ed0b42 0x69c03482791862 0x2e45ae40158072))) (q (q (w 0x8d449043218036 0x1894313862f14b6 0x1dc439b82e700aa 0x31045fd44598eba) (w 0x1bec09781710c3a 0x126a22fc73d0f8a 0x1b2c36d86b5018e 0x28ac39c80c78db2)) (q (w 0x8d447945178e9e 0x143178a5b0972 0x189c0b886510e12 0x15412b86250c46) (w 0x145c1738443122a 0xbbc178845908be 0x2a6447784230422 0x15542b48321000e)))) (q (q (q (w 0x116c231845d002a 0x2dc502801b0276 0x71c0768b39022e 0x124c2cf841b0b66) (w 0x19e42d287c10072 0x148445186dd0c7a 0x168436c86cb0da6 0x1a413c81a71862)) (q (w 0x17dc28140058b2e 0x5ec1288344802b 0x1c5c16e80150b7a 0x1b6c38886b50b2e) (w 0xe42d082590da6 0x1439a84650e36 0xbbc078413b80d2 0x17dc00a89310e22))) (q (q (w 0x2c0c39440f185ba 0x1c9c13d827d194e 0x1c5c23285950842 0x316a0bdc72f052e) (w 0x1654390872700d6 0x5ec45186ad0b7a 0x4ec14b871701e2 0xe438d873508ca)) (q (w 0x1f5a078c00500d2 0x1d5c0a5813b8b2e 0x2b5c442880d05fe 0x2dc502842108ca) (w 0x228c35a8115022e 0x1b4c36d86790c7a 0xa7407685a10dba 0xe420d85b301e2))))) (q (q (q (q (w 0x3c600282790f82 0x6d41ba868b0cad 0x230400285c68297 0x3c461885a10da6) (w 0x12420bdc06904f2 0x1d5c2cb87d705ce 0x2dc4428a0505fe 0x3b459c8475022e)) (q (w 0x18f445186b502f6 0x1b7436986db0cf2 0x140788c310b42 0xe42d982790f82) (w 0x37427f400580d2 0xb7461e8b6681e3 0x1c6401c871b0e2e 0x5ee2cb8069000a))) (q (q (w 0x69e27c835f0739 0x2d9a0e3c4f91749 0x2b8c4c1421180d2 0x84213dc25b05ca) (w 0x1c6401c827b187a 0x1b7a108c00500d2 0xd7c390427d819a 0x1c9c17fc19f183a)) (q (w 0xe42cb87170b2a 0x2d9a190c0690e5e 0x159c379806b038e 0x2d9a1a2c5310e42) (w 0x1ca40df82891a72 0x1cd41908555068a 0x165c38b825b0422 0x1403487190072)))) (q (q (q (w 0x1a4238417b82f6 0x318460b827c8423 0x1c4419382110436 0x5ec23284670e6a) (w 0x1a438c80390b66 0x3c43e2417b800a 0x288c20589d904c6 0x153c3ed832b129e)) (q (w 0xc541978b0506ee 0x1ef43df85e7164e 0xe4249841b0b2e 0x3c60348151000a) (w 0x34e01c80d3148d 0x1ac289836d034d 0x26a41f186fb148e 0x1f1441c86ad0932))) (q (q (w 0x1f5c3df80d30fa2 0x34e01c80f10b2e 0x34c078c5970f99 0xd5a069c06902a2) (w 0x12042c88211801a 0x150c0f682eb055e 0xbbc52985d919b2 0xaec250882112e6)) (q (w 0x2b3454d8b490fee 0x544249841b0bc6 0x5ec152833100d2 0x2f4c0d3427d8b4a) (w 0x19640d988a0855f 0xfb4095855d0462 0xf9424b86d30d76 0x168436d86b50932)))))) (q (q (q (q (q (w 0x5345ca42eb854a 0x1e04244899317f6 0x1a9c0b884451962 0x15ec3e582eb0e7a) (w 0xf9424b83e31106 0x15a437d806b0932 0x1f1436c86cb0b4a 0xc9c07580df0fa2)) (q (w 0x1f3c21080e70eba 0x1b4c45186db0d6a 0x1ef42d982a50b42 0x1bec3e2806b055e) (w 0x1ef413e87d10ad2 0x1401c85a50b2e 0x1b64365806902a2 0x12641f186d31146))) (q (q (w 0xa942d086db0d6a 0x83213ec17b01a6 0x198410a868d14e2 0x15ec46086dd0d0e) (w 0x1ad444186d31146 0xa942b185a10db6 0x231c67e8cc2841b 0x16543e885b30f96)) (q (w 0x1cf435386010a5e 0xf8c3e884fd041a 0x158c3de84970932 0x28bc3ae85b31182) (w 0x1b6c35a88830f8a 0x168436988a30af6 0x165c3eb8867054a 0x1401c827d0a6e)))) (q (q (q (w 0xa942d086d31182 0x544078817b01a6 0x141c540d380d2 0x856069846508b6) (w 0xc9c25d85a51455 0xd443e0882b0ec6 0x5042ca83a684fb 0x1ad422e8463018e)) (q (w 0x168436c86cb0db6 0x2fcc11440c7854a 0x1a1c03883370daa 0x168436986bb0dba) (w 0x532190c68d054a 0x1e040518993072a 0x1ac190873d02e2 0xf8c24a83e70f8a))) (q (q (w 0x1f442b486fb018e 0x177c2f1852f1782 0x1d74193869d0b4a 0x165c3de87d70f9e) (w 0x1b6435d86cb04fa 0x85415285a10da6 0x5ec00280390b66 0x119422d806902a2)) (q (w 0x34c233845d08c6 0x34e034815101e2 0x5363ec89570fd9 0x2a0c0a6827b0b7d) (w 0x165413f414d8b4a 0x2b345a485e3054a 0x14069814d0bc6 0x1fb210ac17b0072))))) (q (q (q (q (w 0x39c10a87731216 0x1b4c451842101be 0x34c0a682a50b42 0x8560bd8039000a) (w 0x9ec190cc3d0939 0x316c3f2432b8fb2 0x23a4069432f8b2a 0x6cc1b684c0868b)) (q (w 0x1f942ae8231034e 0x4ac17583ed0cb2 0xf8c24b86d30d76 0x1bf4035849907ca) (w 0x1ad436c86cb0ad2 0xa943ef85a10db6 0xbac1f4873e85d7 0x15a43ef867d0dfa))) (q (q (w 0x8542d286d90d96 0x1b4c451842101d6 0xd1419582a50b42 0x5ec01c80d3000a) (w 0x289c3618a2c842b 0x228c21080df042a 0xcac15285a10da6 0xe400280d3068a)) (q (w 0x31dc4d8421582f6 0x21c413d825b0512 0x1b4c35d82150fd2 0xd1419582a50b42) (w 0x34c0bd80050072 0x1b346198044842b 0x169c30882270a3e 0x24d43058a4b0b86)))) (q (q (q (w 0xf8c16e893104a6 0x101c33e818912be 0xb7400a891f1282 0x1fcc3ec87ed14ee) (w 0xe4249841b0b66 0x34c0bd800500d2 0x33d42fb8930808b 0x141c3b042eb85ba)) (q (w 0x3092195c0df01ce 0x6dc2ca87ff033e 0xbac16a8983186e 0xe406982eb0642) (w 0xb7461e854a8643 0x11401c8321100e 0xcba022c0d30966 0x1f644d486fd00d6))) (q (q (w 0x20e435643218fbe 0xe43f98321065f 0x85402280d3000a 0x10844ba886e8643) (w 0x6f465243458b2a 0x37c514828f0b82 0x33d461e80cd068a 0x85416e83d11302)) (q (w 0xe4069821b0aaa 0x1ac0e3849c868b 0xfac1a287f90dfe 0xe410a80450932) (w 0x21ba1a2c0d30642 0x203416e8595187a 0xc841a286ad1072 0x8540698039008a))))))) (q (q (q (q (q (q (w 0xb9c48a848c808b 0x8343ef873f01b2 0x230429b80050fe6 0x11415285a10da6) (w 0x5ec01c80d3042a 0x20841778c688643 0x1a4a1a2c2a50576 0x16540ee81bd187a)) (q (w 0x13c30285730aee 0x28a408c85bf0b82 0x26c405b80cd032e 0x167c10d8345128a) (w 0x1b7431e83310926 0xc821abc2a50b42 0x37c1ab87f31376 0x168436988c10f66))) (q (q (w 0xe410a8045054a 0x116069817b000a 0x8562f38a6314a5 0x304419380cd0d1d) (w 0xb7c10a87d90436 0x65406686aa842b 0x1fcc406821b1822 0x85622d821515ae)) (q (w 0x178c56681870571 0x1d7c01c80d308b6 0x31a0c3c00508ce 0xca403884951456) (w 0xb9c4c186d50e7e 0x118c22d85b30576 0x15a43af87e908ba 0xa942d086d90d96)))) (q (q (q (w 0x106c2328467042a 0x1140c387ed02f6 0xe406980050b4a 0x31e27c897080e3) (w 0x1cfc20e81410075 0x9d405b80d9022a 0x1c43ef80c70b1a 0x1fb42ca87e5033e)) (q (w 0x1b7431e87e9030e 0x1b6c35a86d30d76 0x119c10a82a50b42 0x14069804508ca) (w 0xee0bd841b0072 0x2dc0cb89ad103d 0x96c13d89451362 0x1b7431e803b00e3))) (q (q (w 0x119c10a82a50b42 0x14069804508ca 0xee0bd841b0072 0xd5c0c3c0fb1a59) (w 0xec56b87f30436 0x1142328467042a 0x5ec00280390836 0x67c539403b81a6)) (q (w 0xa942ca87f51036 0x9f2022c7c10b42 0x15ec5c0818508b6 0x11436988a30d76) (w 0x34c0bd80390076 0x1f940cf84e08077 0xe43f387df0b2a 0x11601d80d3000a))))) (q (q (q (q (w 0x31440c2c2eb10e5 0x200213ec0df0656 0x31d44064185830a 0x6140df8cf10512) (w 0x5ec002814d04fa 0x34c12d80390076 0x65c4a88288829b 0x26744d888010fd6)) (q (w 0x218a0c2c25b04f6 0xb7461e827d8b2a 0xe4069803b1002 0xa2469c849c8573) (w 0x61415c81bf19e2 0x1a420d814d0aaa 0x96c01c803b000a 0x37c3d9406981a6))) (q (q (w 0x2a6a0a6c87318a2 0x83443c418584f6 0x1ecc06f8c510e9a 0x23040a681850a6e) (w 0x53615285a10da6 0x168436e863d00e1 0x300c2df4071854a 0x37c628834510f2)) (q (w 0x155403886050f66 0x168436988c1029a 0x167c0348331054a 0x6a401d817b0926) (w 0x1a601c80d3008a 0x2b5c43c818718a1 0x1194233821500e2 0x106c022821b00d2)))) (q (q (q (w 0x34c0bd80050072 0x11b404440058076 0xee00284d91506 0x1b5c0368d0512c1) (w 0x1db45c587670a32 0xe40bc890f04b2 0x17dc00284d709a6 0x1c841af8c58808b)) (q (w 0x16cc2fb80451a5e 0x1426b84d90966 0x11601d813b0072 0x1c6a034c4d90111) (w 0x1403480451202 0x321401d813a808b 0x11b201dc04508ca 0x54439440458bce))) (q (q (w 0x1c621f89ae80d3 0xee01d862900d1 0x1f144db85450ab5 0x134c2d98d25118e) (w 0x165c2fb84d709b2 0x14088807d0072 0x44403e80051a76 0x44403e80f10076)) (q (w 0x238a01dcc850076 0x1a62e285b30b2e 0x1a2069c64708e1 0x1a600284d70aaa) (w 0x165c3de86730fad 0x224069803b00d2 0x44403e80f109b2 0x85a01dc00501a6)))))) (q (q (q (q (q (w 0x16c17f40698bc6 0x1c9c21f8d328113 0x135c25980390112 0x9645c54089800a) (w 0xb7400a85f708ca 0x3c63ff886f01a7 0xd7c3fc80d31081 0xe4078819f183a)) (q (w 0x26da069c00509a6 0x295c53b87df05ba 0x16cc03480d30fb2 0x1426b84b30aaa) (w 0x2b34152827e81e3 0x1426b8b490bc6 0x21ba0a6c0f10112 0x5e607684d70eb2))) (q (q (w 0x30741af86731081 0x1401c8179033e 0xec0a6808901e2 0x67c1af8c1c8113) (w 0x12cc0448a570fbe 0x22601d80050072 0x3c639480311001 0x34c2079c0f30e41)) (q (w 0x48438c414d81aa 0x1c4402c86ad1146 0x23ac00a825308ca 0x3c4079814d0e36) (w 0x134c01c84930b66 0x22401d8267000a 0x34e2ca80d281e7 0x119433e895b00b1)))) (q (q (q (w 0x1fcc3f3801504a6 0x1a407980d30fb2 0xec00284d30072 0x24e419a40158112) (w 0x16c13e40598cfe 0x5345b3405b8e52 0x16c65480390466 0x16e044803b0072)) (q (w 0x21e2034cb4904f9 0x1a607680690eb2 0x1e6c1778bb900b1 0x16615285a50bc6) (w 0x1dec2ca8ca910dd 0x16601c806900b2 0x1f9c2ca8ca90fc9 0x22400a805b00b2))) (q (q (w 0x31a00ac03b0072 0x1660cf82dd1426 0x13644f98d3d100e 0xc4480405b8966) (w 0x1c6c653894a80d3 0x1a602d80f100d2 0x20044f980591a79 0x23a43ff405980b6)) (q (w 0x1564352405b8b2a 0x12642ca88690842 0x22f42328bd70d5a 0x1403480ed00b6) (w 0x1fe202dc4930072 0x1640cf84e1194e 0x16402d896e80b3 0x5401d80050072))))) (q (q (q (q (w 0x1d2c2dd876c80b3 0x328c38283c905f2 0x2dc2af83eb07ca 0x18cc3568b390932) (w 0xa6c01c8c470cfe 0x1426d886501da 0xbdc01f814a80b7 0x229414082830846)) (q (w 0x3b414d803f9146 0x9d42ff8a1480d3 0x268c2e081970a4e 0x2ce43a580b7025e) (w 0x19fc31986ad07aa 0x1db452e898300d2 0x116c231845d08ce 0x152c26d886500b6))) (q (q (w 0x3b43bd88bd0b4a 0x26bc259843f1296 0x14269803913e6 0x1364397405b8536) (w 0x12dc21240698e52 0x2ce2044c8a30c42 0x224069c63314d6 0x33b2078c0ed0536)) (q (w 0xa6c31988a51146 0x24242dc827481e7 0x2ce44468121816e 0x119c3b980f308ca) (w 0x12c426c80f108b6 0x162c2c684d306be 0x31c646806901da 0x1401c8d3d033e)))) (q (q (q (w 0x3b462380d281e3 0xa6c01f863281a7 0x2ce40908878807f 0x119c3b7803f08ca) (w 0x3c4069845b08c6 0x162c646806901da 0xd7c06384b10b1a 0x67c00284d31a7a)) (q (w 0x2e9201fc03900b6 0x134c39089d118e2 0x974459859080d3 0x34e2d28ce905aa) (w 0x12ac034877b1082 0x127c68484e117d6 0x16c0cf803f186a 0xfe00284d30072))) (q (q (w 0x25bc61a835f0fbd 0x5402c803f1136 0x1f0400280390076 0x200426b87fe802b) (w 0xb5c2a9857c8077 0x1140db86d716be 0x1b44b082530bee 0x142698d330076)) (q (w 0x33a01fc0150072 0xfc21f87f90a32 0xfe00284d30072 0xe401d82eb148d) (w 0x110a01dc015000a 0x1a644db40458b3e 0x32142fb8c4f0512 0x309c5e884a90b1a))))))))) (q (q (q (q (q (q (q (q (w 0xec28c804506be 0xe4249841b007e 0xee00a800509a6 0x34d45bd82530ff1) (w 0x6fc2698c5301f2 0x353201fc43f02fa 0x1792022c6f7047e 0x41c0668973072e)) (q (w 0x31440df85b103ba 0x8fc2bb8b3a80b3 0x31344e78d0b00b2 0x6fc12d828905d6) (w 0x16408084e680b3 0x257c3fc83e3008a 0xbac628880d01be 0x106c01f81510436))) (q (q (w 0xec626800509a6 0x291a01dc039002a 0x134c01c806d0396 0xfe0028d33002a) (w 0x6dc0de8a8d1a3d 0x2f5414640458436 0x96c10d876d008a 0x6146918a2f0b2a)) (q (w 0xe401f8d2f148e 0xfe01d8015000a 0x1d7418e8d411a41 0x4ec2cb8717145e) (w 0x170405b8cdc808b 0x11202cc5850bca 0x32cc61384a91692 0x134c1c0835f087e)))) (q (q (q (w 0x146401d8015000a 0x75a022c039007e 0xb544c18c37036e 0xfc022819f187a) (w 0x5400284d30072 0x1163238150807f 0x3e469a405b807e 0x15ba034c4d302fa)) (q (w 0x346c6338d0b0ae2 0x1044e784cf03ba 0x313469a81010092 0x6fc12d828918a2) (w 0x3346488d1e819f 0x1a4221821b019e 0x106c02d821b18a2 0x1426984930b3e))) (q (q (w 0x5401f803b0662 0x2f4469d403b8072 0xe44f98d3d06be 0xec00a800509a6) (w 0x339418586bc807f 0x252c480806d00b7 0x1a64d781bf09a6 0x33c440384db0ffd)) (q (w 0xe4034811100fa 0xec002803f002a 0xec038800480d3 0x75c10e898280e3) (w 0x157c3b9407d9362 0x2b5c4af8a2f17b2 0x65c69b831d117a 0xa2406f82ef00fa))))) (q (q (q (q (w 0x252c12d8c51054a 0x106c034807102a2 0x6fc01d800509a6 0x1a601c8015007e) (w 0x542038c9511a71 0x1f6270843f033e 0x31440a880711275 0x31f403e83870092)) (q (w 0x2ac45d8849f07b2 0x5401d803f00d2 0x106c01c800509a6 0x208200ac7ab000b) (w 0x10dc3d3403985f6 0x102c4df403b802a 0x1a6002810e807f 0x1c6076829d0229))) (q (q (w 0x1a6119843700d1 0x197c30a80ef15bd 0x1b7a067c2f11832 0x2ffc2e440ef81b6) (w 0xa9407682fb16b6 0x1b4c46086dd0cf2 0x253c0668d1e81e3 0x86c60b8c5f0dc2)) (q (w 0x3cc1918c6281e7 0x253c07d869681e7 0x1d9c10d8a65182e 0x1f7c3b3831d0fbe) (w 0x3ac1b88424821f 0x45433d817e8243 0x5360768be30297 0x3340cb8bad0d6d)))) (q (q (q (w 0x208415d89451362 0x1fb43e887730436 0x22c6434179854a 0x10fc392408b8bea) (w 0x10ec0bdc0051062 0x61e2fc83aa830b 0x5ec0c284370e41 0x284c063883082f7)) (q (w 0x165c3e4819f05ba 0x30f20c2c0050ffa 0x3642f241cb84f6 0x31c64d814b0e92) (w 0x3b45f1883106be 0x2d2442d81cb0fc6 0x18f43438859102e 0x1b4c35d88a30dba))) (q (q (w 0x67c0c282a50b42 0x72e00285970f92 0x3c43b580f30fc5 0x1f240e58861145e) (w 0x61415285a10b2e 0x67c32a40f3800a 0x216c418835f183a 0x3ce00280f309b2)) (q (w 0x51a0c2c4370ff1 0x3cc2cb8185030e 0x51e01d806902f6 0x20ea0e5c4371a79) (w 0x8dc5ae420d886e 0x2f408b8a5f0172 0x2f8c076814d022a 0x1d1210ac2790f82)))))) (q (q (q (q (q (w 0x10dc3e28841122e 0x19d40d78215042f 0x1b4c451863d0d0e 0x22c10686d90d96) (w 0xa942d086dd01da 0x53410b41af81e6 0x1f040d785050a66 0x1b7431e868704f2)) (q (w 0xa942d086d31146 0x536079808b041a 0x5ae21b816b0f89 0x2dc669843707f9) (w 0x18f4079814d02d6 0x53615285a10dba 0x2e7c0668c170d6d 0x1dcc3e882ef0436))) (q (q (w 0x4520bcc1790fda 0x107441c41af816e 0x14c40b581af0976 0x53451780f102f2) (w 0x1b4c31e86bb0b2e 0x3cc04585a10dba 0x51c152803b00d2 0x3cc04581cb02f6)) (q (w 0xee01d806902f6 0x20d2078ccff0295 0x1401d8857086e 0x3ce18589e08077) (w 0x2bca0a3c25113a9 0x265c532414d85f6 0x6fc5ef41799306 0x1704253827482f7)))) (q (q (q (w 0x160028830835f 0x762022c0450075 0x7b450788ad043e 0x97c12e8353136a) (w 0x53415d896c8397 0xfcc0b581af05f6 0xa9468481cb0836 0x99c0c2843b0e42)) (q (w 0x12ac0698841030e 0x31f4002808b033e 0x1e9c0228c3509c6 0x5ae01d8069093e) (w 0x75c076822d1175 0x2dc15d85b9021e 0x5343198070821f 0x7040878c3d0fbe))) (q (q (w 0x5ac05b80cd0d2e 0x34c1528841145e 0x12ac21d8721030a 0x1140cf8c35030e) (w 0x138c0458d0918fa 0x1a424f80050f4e 0x1f400a40058076 0x10dc034803b000a)) (q (w 0x1a1418f4005800a 0xee18185ca802b 0x1162768cb90b45 0x28e2034c0db1441) (w 0x10c441b407d8a7a 0x27bc1c3408b9092 0x1334146853d0852 0x323c2b240d38996))))) (q (q (q (q (w 0xa8c14b8718821f 0x5ae00287fa829b 0x1f620c2c5951089 0xa420c3c2a5053a) (w 0x12940d5404b8096 0x213a0d7c1dd03aa 0x253c36b41cb8b2a 0x3544268420d8676)) (q (w 0x162c2684215893e 0x11a429a85cc842f 0x151c1be84c884b3 0x45c00d811484fb) (w 0x6c41b886a28037 0xa5e17d8b6884ff 0xdc56d86491279 0x24c24c4035806a))) (q (q (w 0x2ee431986ad022e 0x48c08b403781da 0x18f447782850036 0xe7c22986b90cf2) (w 0x197c332803708c6 0xcdc16582c1045e 0x30fc0768b2d066a 0x17042d28604806f)) (q (w 0x285c26141238b86 0x82c489422f834a 0xa1626f84ac8417 0x7141d8822714f1) (w 0xb1c4fc42b983ca 0xb2e0558106858f 0xc7216ac4ed1681 0x34d216bcb7b0492)))) (q (q (q (w 0x6fc0ed8a6700ca 0x11cc64942df82fa 0xc0e296857e85ff 0x2c1ec8aff158d) (w 0x10f402483870742 0x1f1a005c0b30156 0x17842a74321800a 0xcae15288208647)) (q (w 0x177430385a50bbd 0x12f41b984ba8677 0xf601e85a0868b 0x1a5a1abc2370671) (w 0x164c34d43738862 0xdde152828086eb 0x33da1c0c0e316b9 0xe8c1d483af087a))) (q (q (w 0x209400283748717 0xebc1b986c50716 0x2c621bac3a30752 0x112c009438b85de) (w 0xe8e24f837d0b22 0xad630c840d0569 0x6121d3c1bd03a9 0xa843e380d5173e)) (q (w 0xa94391829b0fc2 0x2edc0034185912e 0xa6e13c87c11826 0x13121d5c6e30b69) (w 0x56444843af8532 0x1f61be807c8763 0x7b21e4c51b0951 0x224a1f4cc0504c2))))))) (q (q (q (q (q (q (w 0x67c09d43ed8b26 0xec453e83b10f76 0x2ac05881488277 0xa1624f82848763) (w 0x1b9a1f9c47f0805 0x10921fecb910abe 0x3b44518b751402 0xf3e5dc83ce880f)) (q (w 0x29e220ec22703d9 0xae621482b90a12 0x160c2c082030839 0x17f45c9441d855a) (w 0x114e3e185ca884b 0xc8619085930fa9 0x90e12186d71559 0x126a22cc4310f89))) (q (q (w 0x684063426b84d6 0x90e2fb824288bf 0xa3203ec4dd00f9 0x1062234c26301fe) (w 0x32e1af840d0196 0xdda05ac1310169 0x168436e867905f6 0xda61b48a868263)) (q (w 0xcdc19c82fd17c1 0x178c56642fd85e6 0x2eec113897a88db 0x178c238c5a50bb6) (w 0x1236113855088ff 0x2e22248c2fb1679 0x7540fcc2ad03f2 0x13b45ed8984893b)))) (q (q (q (w 0x2ff2252c19d037e 0x92e0b8824b061a 0x1d1a186cb9b078d 0x129e3e38723017e) (w 0x236c1d083d30605 0x1634568823f0322 0x10f427d843305c6 0xc0e1bd8c0085c7)) (q (w 0x7144fa82270521 0x12e61568944896f 0x2bc25c80b3113d 0x2514055889e815f) (w 0x2bc2c882b10566 0x26c2057c25b093e 0x7b40d184ab0406 0x2ce057849f038a))) (q (q (w 0x716059825b19b5 0x68c255820304e9 0x80c51181ec8407 0x2bc05984cb038a) (w 0x1a42057c25b093e 0xf2400840b39a6a 0xacc2c8840b0806 0x131c1c380490522)) (q (w 0x2a7458f81ed04b6 0xd4a0e2c53d093e 0x1a42158c4ad0986 0x72415881a51762) (w 0x127c05781c5099a 0xd540d282b0838b 0x127c26584c90392 0x6941ba42b3815e))))) (q (q (q (q (w 0x105425641a58562 0x25442c881a30406 0x12dc14885090baa 0x6940e484cd0092) (w 0xacc057825b093e 0xc0c67080b28407 0x127c1598203038a 0x2bc0d240b3815e)) (q (w 0xe0c60040af893e 0x2be24f80b3015e 0x2bb2059c5931015 0x137c3db81c5800a) (w 0x138c3d480af09c6 0xd9420c4203815e 0x3fc30c83a30563 0x1024545836906aa))) (q (q (w 0x80e12d82030706 0x48a158c4090561 0x4dc174852507a2 0x120c24282150a1a) (w 0x10bc158801307ba 0x186415a842d0896 0x2bc26f84dd01fe 0x96c20485910406)) (q (w 0x174c2464137893e 0x10b4268829107ba 0xda20e4c1050392 0x33409b421581b6) (w 0x16440e4821506e6 0x137412d849f0812 0x222a09bc203015e 0x7143d441c98b26)))) (q (q (q (w 0x4dc05784e3038b 0x2bc27184df0f6e 0x4de0828a18815f 0x96c4e1881f0659) (w 0x8560d18c068407 0xc32158c59b107d 0xace1e283c3077e 0x122a077c0cd01dd)) (q (w 0x351215ac3a1074a 0x99405a43038bce 0x996188894e816b 0x8ba077c0d501dd) (w 0x7e420e422f81b6 0xc460b889aa861b 0xba196c2990dc9 0xa54041402f8bee))) (q (q (w 0xd4e1da86a68107 0x5da105c3070415 0xa640a541778526 0x21dc26b886c8297) (w 0x222c26c88768527 0xda62c98732860f 0x32521b9c5930fe1 0x341ba41918322)) (q (w 0xe8e0f28a1e801b 0x1f92140c2a90501 0x264c2e042a98b32 0xefe1288cd0874b) (w 0x67c243891d03ad 0x27f40cf87d48787 0x30a406943c58b2e 0x6840ef40d3837e)))))) (q (q (q (q (q (w 0x33e56e80ce8793 0xf462d584810bb5 0x4aa1eec43f107d 0x1c30786171752) (w 0x8e412c83d4882b 0x19ec3338a8500a6 0x82c11486130c2a 0x230435a849114b2)) (q (w 0x3a407086870cf2 0x1b4c36d82bf0592 0x168401c81310dba 0x25c2070c2fb054a) (w 0x1f045084259878a 0x10b215fc0e904f2 0x5c34d8383042e 0x6b422d852f057e))) (q (q (w 0x3244ff803b12ee 0xbec477875503c6 0x37c43b888103e6 0x3843ea80e50eee) (w 0x220442881310b2e 0x82c01c82790f82 0x1b7434384910cf2 0x1b4c45188c108ea)) (q (w 0x38201dc2a50b42 0xd52070c2790f82 0x293c4b180130022 0x155430285bf0b4e) (w 0x197436383b31756 0x6d400b86530cb2 0x25dc54a81ad1422 0x124c01d81e313fe)))) (q (q (q (w 0xaec2e283310b3e 0x230452c88a308ea 0x3a42cb81f30da6 0x82c13c87c10262) (w 0x19e447786870922 0xe42d086dd05f6 0x164c25980e1054a 0xdfc0fe8706842f)) (q (w 0xecc5d58c1f046e 0x1964368865d0d8e 0x28440da80170ca6 0x27fc4bb8a95035a) (w 0x164c01d81e3081e 0x1f343a687af0192 0x228c23a88470ede 0x7cc36988c114b2))) (q (q (w 0x3a42cb80e501be 0x82c13c87c10262 0x19e447786870922 0xe42d086dd05f6) (w 0xe610b80e1054a 0x2da201dc1bf00b5 0x3b468c405b8582 0x3a632783628193)) (q (w 0x11602284291761 0x232c3e984590641 0x298400d85108263 0x6d6233831901ce) (w 0x69a0fec40d09fd 0xf22105c3ff00d6 0x81403f421780ce 0x81602181cc80ff))))) (q (q (q (q (w 0xb7412189ed0499 0x249c52a424384a6 0xafe2398130849b 0x2a42160c2dd0261) (w 0xbfe23982ff125a 0x144fe84f90785 0x27f218cc005107e 0x3341ac4321800a)) (q (w 0x13e412c82171616 0x8ec0dc8321107e 0x20fa10bc319000a 0xbfc190804318b6) (w 0x85e18c8005042e 0x2c7a12cc0cd1521 0x9da17fc49f09ba 0xdaa18cca131742))) (q (q (w 0x4c21b1c419087a 0x10943d342ed85da 0xb74121834e86d7 0xd3e21e883a8487) (w 0x20fa0e6c2210399 0x10f41b5437f8b32 0x140e4436b869e 0xe0e1b58889109a)) (q (w 0xe0e1c184311075 0xa74184846b08a5 0x30841e143c581ca 0xf262cb81308787) (w 0xdd2207c0051115 0xa3a082c10501fe 0x20fa20ec0430082 0xb7412644258b26)))) (q (q (q (w 0xf24126c5f705d6 0x30f216ec383084a 0x85c3dc42eb8786 0xbac4fe421790a2) (w 0xe0c2c987b909fa 0x1cca16ec13105ba 0x93416e42eb87ba 0x18a126c3830262)) (q (w 0x1442342dd9106 0xf2600288428787 0xce2225c0051089 0x3a448d410f821e) (w 0x10f424f80af0262 0x11415c44598866 0x127c0df8bb101d2 0x11640a887a909be))) (q (q (w 0x110421e8433015e 0x2d9422c84f116ca 0xae621c885e808b 0x1634481842901d1) (w 0x32d42e7828901d3 0x116627685a3037e 0x6fc14480e9051d 0xa7c4ef40e989da)) (q (w 0x180c0a8882e88e7 0x9bc0fb8cf288eb 0x7e421c860308ea 0x163421981bf067a) (w 0xe8428489030b0a 0x3a422c8227091a 0x13b4022843d0b46 0x7fc19f80a083ef)))))))) (q (q (q (q (q (q (w 0xab464941ff939e 0x2ac0ff81ed0356 0x1040378d3501f6 0x7dc5bd81d703ba) (w 0xf7c56a85a3037e 0x240c2c68b4d091a 0x116407482270a12 0x7de2768045087a)) (q (w 0x34d4120802900bd 0x47407c803b03ba 0xb7c0be80f70236 0x240c2c68b4d03ee) (w 0x12342848ad507be 0x13b40df8459044e 0x90202fc43d01d2 0xec0ee8029013a))) (q (q (w 0x3dc08d811d196e 0xa60df82df02fa 0x54439184a708e5 0xbbc01dc4390c06) (w 0x168c19e822d01d2 0x4c40df84ed087a 0x54421c8602813b 0x25c1d8809d0ff6)) (q (w 0x25140d582d50132 0x41c12089cf0156 0x168c19e80df13b2 0x3a40fc81bf09da) (w 0xec3fc4097887a 0x844e181490262 0x34fc18e8cb70046 0x25c07d816502c2)))) (q (q (q (w 0x6fc116833d03f2 0xa406f82ef0b46 0x10a41c383d307b6 0x13b421e80e90092) (w 0xd5405583628043 0x162c0df802116f6 0x13b421483870742 0xe1a010c049087a)) (q (w 0xb7a014c43d03d6 0xa201dc9d90332 0xc9c01d83550156 0x16142c58021178e) (w 0x22b421580490852 0x17c4a684cb14f2 0x1140df843d01d2 0x43a010cb6509da))) (q (q (w 0x1141544029846e 0x17e02283ac8077 0xae2010c0211349 0x11442a89c70b32) (w 0x34a04bc7ab0042 0x2660df84cb0ae2 0x25344a280ab196d 0x5ec12d857103f2)) (q (w 0x17ec04b409d98a2 0xb8a04bc02109ca 0x2e6401040ab8a7e 0x8201dc03b0fe2) (w 0x280c4ec40d3962e 0x3645688203161e 0x11464c40f784b6 0x34c2fe85ef1016))))) (q (q (q (q (w 0xd6404c411b8042 0x139412d84a5026e 0x6fc23480d30042 0x64435440998076) (w 0x10469a80cd0016 0x314404c809d03ba 0x4c412d84a502f6 0x17f42f7809709ca)) (q (w 0xec0df802101a6 0x3a416b8d348017 0x32bc3b480fb0202 0x8406985e909ca) (w 0xb1c219803b037e 0x17c08d80970016 0x2c21988508017 0x2e01080d30bde))) (q (q (w 0x8406985ef107d 0x2aa04cc59b00bf 0x3dc5d98ad1032e 0x17f42f78097008a) (w 0x8401d825b01a6 0x2ae2cc874a813b 0xbbc58080df113d 0x27405584570d82)) (q (w 0x17c04c81310882 0x114005841b08ca 0x2e21e803b012e 0x10418e89d900dd) (w 0x314c074824904aa 0x10f421981d705aa 0x6fc22084e50276 0x34c2f4800b0f76)))) (q (q (q (w 0x9d2005c03b0042 0x3282010c25f019a 0x108201dc2bd1832 0x364561404588ba) (w 0x14ac18c405f8262 0x127c255828506ca 0x25e21e883e80df 0x16a037c19f00dd)) (q (w 0x8dc1ae405b85e2 0x2760cf83188133 0x4c2055c44111ad 0x178423840d384e2) (w 0x3de4ca89f081d3 0x32080c0ed15a5 0x45a006c0130022 0x10e41a0401181ca))) (q (q (w 0x46e22b8d588027 0x4c208ec3850e15 0x36409841378352 0x11742288b0081b3) (w 0x18cc60a81148293 0x1bc09841518cfe 0x1dec417406f89da 0x2ac005843d0866)) (q (w 0xd3c3be81590026 0x5962cf836b11a2 0x259a0bdc4eb0f4d 0x2694037817d887a) (w 0x1be0b285b30aaa 0x64621e8433105d 0x5ee2f8817b1391 0x27c20ccca0b11a1)))))) (w 0x23445528ac90d5a 0x66607684650332 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979533911),(3,19949194611137382822494212),(5,16711999542),(6,14631420108),(8,10330428913095131996168),(9,2039904),(10,582582189664245382157008212443590168076317),(13,1261038683667218437),(16,103366241058963),(20,279807698323392388059114176529),(23,9335137996365947740328),(24,1008912431551160473),(26,1906761923957203527807877240659975),(27,170158797699022534937725346075079180754961),(28,2576165633193640807843323886100505),(29,67132504438017907927245129414429024300),(30,4464580470986961502228),(31,140202430685341),(34,1540284404982276118),(37,7342659925882862485639),(44,762647537465770502295380205604),(45,4611978784842518552598),(47,106113879220276),(49,307041169708493860410606764060),(52,125906229543045),(55,136904700829748),(56,10330721664664707735572),(57,846764701413154949),(60,9335083938325132976273),(61,76473081297118850762317849),(62,1085494519158989007),(63,130302598029444),(64,9961593115210722435078),(65,10330568524685056909337),(68,1022570210552941656464167460886),(69,876630),(71,896311993962717318),(75,16913473660),(76,279803768797969806450428936209),(78,1044961020249284777),(83,28412155085388391460806675),(84,1878015339741216787),(85,2039832),(87,127008962437301),(89,138551350992960),(90,968376734893375635),(97,3456759802610970293229149224906298101430632452),(98,500914421684384458613345004665379018375214),(99,1031448572972048548),(100,11843201539279130140679),(101,125907571548307),(103,3456759802611396243640586916838365531952267268),(105,103366039601204),(108,10537312308),(112,2576165633193640785307732891901977),(116,140204713124062),(119,99515802632216),(120,239480747976776573400703100599740999241584087641825302),(121,9224241334949502181530),(123,38387564236878025916399665),(128,963857185367072791),(130,118209782145156),(132,963870386419859607),(134,1540300897656692758),(135,279807698323392388059114176560),(141,4686035998007800078358),(142,8855337954478413062225),(143,140204444623017),(144,12618036868861837647879),(145,76473708756679523212722364),(149,1010265461698437987236542169117),(151,1139532766213562525),(152,1474612),(153,9334836215053907296401),(155,16979828788),(157,17047003262),(160,1585329197751574557),(163,7121298999746523029649),(164,436899197472710678),(165,3568500366793346693032449944603238202729480198),(166,819738703185780789),(168,1020090702294815370192600899606),(170,626469297182805269617078141080),(172,17047691390),(175,8228094621026117386380),(178,16711999600),(180,7748727289405614060789395989651518),(181,1139528366354800704),(186,4827787959666002072814626214715400),(187,435580207154399965940830382033066233602094),(188,1153060604975890597),(189,139104932913345),(190,16711975037),(191,8194885795656482901272291365470237),(192,138555109081189),(194,963836846482661433),(195,864791192133902361),(199,1819509227992162308),(200,2039894),(202,869295344739147911),(204,3894537116943043197484226593611801),(210,8560320698772861632646),(211,8449545644995675234440),(215,586837986777181534616590286980),(217,1324087980348203014),(218,465552803077886753028389880931784568594457),(226,14362673273),(227,9335083936124767641736),(228,138554572218480),(229,136353803968598),(230,1035932929870848134),(232,1035941177416278183),(233,138553498476640),(240,1000352270494138392211066650677),(241,307041168527758110209454997532),(243,1144019320927789214),(246,12483674284),(248,96725429056284504722087956),(250,13577312605488242360365),(252,12819341489),(254,125907571474579),(256,1000352269977598010409483698231),(257,864791745917010068),(258,1035927981531652233),(261,8892362078356879253649),(262,76471679385118693416771734),(264,981900731069595794),(266,9335083949869669720237),(267,9298122889584891101305),(268,9408979019154379514015),(269,100617462030469),(276,14905446628856040898589),(279,127558718234757),(281,15302459513),(289,9445872508949119803552),(293,58337201659966613343051918),(294,869295341517537332),(295,77380587593332631719485585),(299,626473226597592412882832957588),(300,1135006621899997308),(306,869295345141883030),(309,4464580493531446640696),(317,9408978992213727289513),(318,9408884439714182652111),(319,3837386685925652897799),(320,11437256077716543168534),(329,9298194966416557285481),(331,4685765761687112572950),(333,51509349559822499632479128535584260100),(343,846820205549123896657387962455),(344,16913072181),(345,8449626711986783191181),(346,1144037465621446861),(347,138552827387990),(350,14905446628856040955950),(351,106115557081140),(352,139101174472756),(357,7895918115861831000198),(358,1585336894333083677),(361,103915996954781),(366,58488547095799759462933123253595029532),(373,16912449560),(374,9408969986661927780404),(377,11806479192865622130719),(382,435582200996393643314639737743656721186847),(383,1085494519158710445),(385,1148557007093506231),(386,1000352269977598010409215254557),(387,9298240003512342618217),(390,9445818460806795747517),(391,140200686117036),(392,67102135271649454511538321),(396,1044961020249284772),(398,105015642783903),(399,435580207154399965940830382033066300727325),(400,15301812311),(401,77078356174462170967818414),(405,4464580475937247166489),(406,3210026233039891406868),(407,1589840495034294366),(413,631424382291869182459486142654),(418,108210888628098510292172878),(420,1153060605781311648),(421,136352931709024),(422,9445872482560169468049),(423,16712073328),(425,307041169708493862060008423452),(427,11806425149670160793617),(432,115462211281029),(436,138548666638360),(437,16711688304),(441,138550679904310),(442,9798992004),(443,93696215424967663081955350),(444,70125372315538792245166215),(447,16913072229),(448,215421515034120604487434420228),(449,16107708528),(452,38387564200849228427616281),(453,1153061709117382719),(454,77380661420840224095264902),(455,28412966746643329204822038),(458,76473782494087081736003741),(463,15053020595190753755202),(465,1135012671898640540),(466,1139548160517324957),(467,6752301057431852613767),(468,113809252466820),(469,1878069771338743868),(471,19647258425750938697515016),(477,3468379729265103708185),(479,8560194579840548241553),(481,1139537163924217958),(482,4686017983607143129113),(484,1139533865389334624),(487,240188176125227632593824112665),(488,1153061707037786271),(490,3925366735148544090211014647609288722303344669),(494,16912687228),(500,869295345074798742),(502,139654889193593),(505,8449613206687204286623),(506,116011228913830),(509,1116998264529788953),(510,2576145827361974932342054689685560),(513,125908712800453),(514,1080987069898621072),(515,8377209640310172735990117018558489),(519,1080932088410931287),(522,3925084980185476490402000250748499459504652292),(526,104465886683271),(530,16913072249),(531,28412966809695372986990612),(549,1139536064412590180),(553,4685896367175817945110),(559,1031448572972048517),(560,1585320401323122719),(564,118209782268051),(566,140204713058509),(567,1540281106178498585),(568,140754603188446),(572,1008928926440464542),(573,1012738319093439244299231444996),(575,140204713058526),(583,140204713124028),(590,7047507509406495703176),(592,15436906723),(599,15033368672),(607,103366241173657),(609,1044961022799282309),(624,127008962584740),(639,125908175888532),(640,4685981958111478136912),(645,8560194581487600410695),(648,262474421489161483201370275844),(656,15237402453789557317663),(660,1080994217999302828),(661,1135039063399170237),(668,168797668150216573936684183444274720972806),(679,77380661434356521609183406),(683,123625283020393905364606980),(691,34156213156237184156049425),(692,61149619874742447844358451759849865233),(727,1017933926738911410),(754,15235317908),(768,1720444884026613847),(772,1751936540138848260),(775,1787965337157812228),(778,1823994134176776196),(779,1842008532686258180),(781,188574767759422),(783,11843318661460032880688),(789,3318031),(790,3481873),(795,3449113),(797,3514649),(798,3547417),(799,3318043),(800,3350811),(801,3416349),(802,3514653),(805,3547423),(806,1787984030600568836),(812,3350823),(817,1000352270494138392211066683448),(818,1842030525603495980),(820,11252991316006586122306),(822,3416373),(824,29319845686888028522872880),(825,38387195238940657437827097),(827,6641530511650326749316),(828,3547447),(829,14942159953224739758086),(835,3547457),(836,32040297760945562395926534),(837,3318087),(838,14942340130748496445506),(842,14610298737421724516418),(846,9445881522747390484639),(847,227055460081686),(848,3449175),(855,2892061),(856,2892057),(857,34156213174255431157792848),(858,3514721),(861,3383655),(863,116010624778388),(866,981902380337037398),(869,3481969),(875,139101174472878),(884,148569731631237255140802199564),(890,8892362075606959333524),(891,1153060609002479790),(905,9445881516149313994911),(911,131957302001805),(946,711649014467035166),(957,4685909891719199383577),(964,8560253110688288637014),(967,1148557009173881015),(970,1616862092798517342),(972,1148557008569901229),(978,11437373174605389684767),(992,1491011),(1019,140754603188397),(1026,9408965508355497320607),(1032,9445872513900076630220),(1033,1585320401323089951),(1034,1117003217701371920),(1036,99516809379987),(1038,1031423831812767891),(1039,1148518522240204950),(1040,4464580475937247166520),(1042,1116972980930379896),(1044,1085493418036633764),(1046,824258248953725061),(1052,1860056472676524126),(1061,5030552625516973389041000359534712),(1075,1697926886091186270),(1087,11806488200064943980599),(1089,193520556818509),(1091,3579091736498750930966),(1098,2398346976349900759062),(1099,1376313),(1100,1540287703919812687),(1102,139105000063037),(1103,104465887043734),(1105,3383639),(1106,3383607),(1108,1265545583910117398),(1109,2287648496957364813844),(1111,10330568525234946908180),(1112,1720444884228038718),(1115,11437260579116945711126),(1117,19647258430254538324885524),(1119,140754603188460),(1120,3383679),(1122,140204713124076),(1124,106115691282591),(1127,16711680064),(1128,12885884992),(1129,16644251768),(1130,1253496),(1131,16711352344),(1132,983064),(1135,140204712665276),(1136,1157562001888608320),(1138,1720444882482896927),(1140,140204712665269),(1142,900806792731369495),(1144,262470492037476332793191841836),(1146,1062275868309898563590751469634),(1148,1157494381789249600),(1149,1148518521434792086),(1150,1148518522240098454),(1151,269899643983874462136911577092),(1154,9445633791779783557136),(1158,168797668150216573936684183442075429158916),(1161,11437526296993122934822),(1164,115461875736709),(1166,106115355779241),(1169,140204444623077),(1172,8560113505701406507143),(1173,968374537145360519),(1174,12617949331),(1177,8892375605650314879142),(1178,1153060609606557877),(1184,140754468380829),(1185,1153060605445677230),(1187,13208440776058035019846),(1188,1396151622303997977),(1192,140200551833772),(1193,1139547610493288574),(1196,1860056471602651158),(1198,436900846740570134),(1200,8892235973167320187016),(1204,15302459445),(1205,9150490364358582894712),(1208,1044961022799585444),(1209,137454121574547),(1210,1544804498760589406),(1213,1153061709319880926),(1214,5829855722268025618455),(1215,76171182140357687318487176),(1217,139100905971886),(1218,100617461989524),(1223,1139534964633067667),(1225,139100905914525),(1226,194072325898302),(1228,3514711),(1233,9408654724793481027741),(1234,2039976),(1235,1441249191900184632),(1236,1585329197751713809),(1239,1080989268317249641),(1240,103366375415972),(1241,34156139369260889183625233),(1244,62870636662092569238446216),(1245,1720444884228038750),(1249,99517749108884),(1251,139104932995241),(1252,139104932921537),(1253,900799097895395409),(1257,9408965508355296051359),(1258,7121298999746992791697),(1260,963857191877664901),(1261,6936754982421794029713),(1269,16711483478),(1277,138553766936697),(1278,16913301625),(1285,38387453493357689371549721),(1289,124807187701924),(1291,124806717800596),(1293,1148555357825917087),(1298,9445881522744773197999),(1299,100617462079638),(1303,572004985794191385),(1306,104465887043719),(1309,869295344537821334),(1310,1148550411030372524),(1312,9445818439364506919072),(1314,9445881505701738938527),(1320,103366241173637),(1325,123314603042287727034376258),(1328,1540282755445891091),(1330,1153060604975890604),(1332,1148557008100139191),(1335,1148548762098712766),(1337,1139516820879220900),(1338,9445881489759759950000),(1341,140754468438195),(1342,139653278580857),(1346,4464580470986961485832),(1347,14430011540),(1349,109413554888838),(1353,118210654806173),(1355,945866436022542470),(1359,1148557009375109293),(1360,122060220711062),(1362,15237582597774652137494),(1367,9408979020803646857375),(1372,1540284404713381910),(1373,1004420927826411550),(1374,1148557009912316094),(1375,138555109081141),(1376,29319919473859373075431432),(1378,1445689569004937238),(1380,4685864843627626627097),(1381,77380661434356521609445582),(1383,62870636662092569238446220),(1384,99517749117085),(1387,1144031963700273247),(1390,11437445232199427612719),(1396,1035950524204638342),(1398,16912810105),(1400,1860056472676524094),(1402,136354743648309),(1403,100617462005910),(1407,1121527164602982497),(1408,436900847076171798),(1411,111225344855152483302383633),(1412,14093884491596093440062),(1417,1139548160047677613),(1421,1585320400987488287),(1422,136354743689336),(1426,62870636553997930703454343),(1427,140204712665245),(1429,9445881505702342967468),(1430,563003285842878486),(1431,138555109965944),(1434,1126026915805282482),(1436,10330469445491375652884),(1441,38387564200851427920691238),(1442,9445881516150320775343),(1444,140204713058533),(1445,116011228913814),(1447,9408884439714182586569),(1451,100617461989529),(1457,1062977070777835684),(1459,125354527105048),(1460,2398355985748246061078),(1462,1080994217999245484),(1463,8523395679382683246727),(1464,9335137996365948010660),(1465,140754200338601),(1468,14093884491596093464663),(1470,8191322758109539254407),(1471,10330568530182749233172),(1475,124809201172684),(1479,1720444884026400823),(1483,864795044384989340),(1486,9408663734191356371094),(1487,1031424932129874068),(1489,1144046262788145329),(1491,8560329705974398263431),(1492,119687567288493311217205314),(1495,1135026966690889852),(1498,9445881522748464226476),(1499,11437373172956055117849),(1500,15237402452140289875993),(1502,792726454291046533),(1504,131957436235919),(1506,1540300898059345942),(1509,1148550411634647206),(1510,16644841592),(1521,1540287703248461831),(1522,15089828501747556081668),(1532,315820256148460409418912161102249963167880),(1540,9335137994714801275044),(1541,9445881521098123124919),(1543,9445872508951535845545),(1546,96717496956336108350971925),(1547,855784545857036423),(1548,14905446628856175190060),(1555,1085493417432424617),(1559,140200551743647),(1560,819738703185846329),(1562,1040457421158785193),(1564,84628017358723585962909721),(1566,1031427681043259561),(1570,1153060609606459566),(1572,9445872482560639369390),(1575,106115691372716),(1576,1040432131384615062),(1581,8449514115399096279176),(1582,1148557008569901247),(1586,824254950418931862),(1593,9150409306713055330424),(1597,140754200354985),(1600,9408956492908697215096),(1601,614081130122143145027645145104),(1605,1153060608197116061),(1611,4169428084752130891798),(1613,13208377720715449131055),(1622,139104060465340),(1624,5172633491494854327299237135769750),(1627,896316943107244164),(1629,9297983259302731743356),(1631,1585329197751697425),(1632,1080994217999040589),(1634,11806425149670295011345),(1635,102266461036689),(1638,9445881522747994398879),(1641,10330568525233336295444),(1643,1153060609606402205),(1644,1153061709319626942),(1647,1080995317645164711),(1650,8560158547195238596744),(1655,869295345343234214),(1671,1153060609606852813),(1673,9445872513900076630225),(1678,15089945617330784911409),(1680,124807321936022),(1689,1035953272043544681),(1694,1080990367828877417),(1699,1589801456465264660),(1700,29319661219442341544402964),(1701,140204712976577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721406 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6440cc829911a1 0x2ac005859f02f6 0x11e2005c1650026 0x2bfc4f588110836) (w 0x11c46228ccd0a92 0x5642f085a518f6 0x155403780970016 0x4c4009849302ca)) (q (w 0x99c03d81908017 0x4e00580ab0222 0x2a037c2951155 0x4c21e883f0b36) (w 0x4e06688188017 0x126a0b2c2db0261 0x116c1dd417b9a8e 0x6a647481308333))) (q (q (w 0x7120d5ca510261 0x26943db81c58862 0x7de44f813083d7 0x5b60b7814502d9) (w 0x22020ffc25f0261 0x13e43db4227800a 0x65e0cb81308483 0x4c212ac26f0261)) (q (w 0xb3c098425f84e6 0x9c616c813084df 0x4c206ac0d50261 0x99c06e427384ee) (w 0x336066813081bb 0x4c2068c0d10261 0x67409840db81b6 0x96e12d8130833b)))) (q (q (q (w 0x4c212ec25d0261 0x68c098419f833e 0x9b613681308347 0x4c213ac2e70261) (w 0x26c4098427785ca 0xaa61698130850b 0x4c2156c9850261 0x270c09842b99482)) (q (w 0xb3e4c18130858f 0x4c2169ca270261 0x285c09842d59426 0xb66416813085af) (w 0x4c216dc81d0261 0x2a7c09842df94e6 0xb96549813085c7 0x4c2173cad10261))) (q (q (w 0x2414098433d946a 0xd0649a8130867f 0x4c21aacb9f0261 0xc40984359952e) (w 0xd764a081308063 0x4c21b1ca8b0261 0x2464098421b8436 0xe1e1338b96870b)) (q (w 0x4c21d6caf70261 0x316c09843b1955e 0xf6e628813087a7 0x4c21efcc350261) (w 0x268c09844298dea 0x116661e81308857 0x1ea239c4bf0261 0x2994098407b84ce))))) (q (q (q (q (w 0x556133815488eb 0x4c213dc27b0261 0x5e409841c7838e 0x121e37b813082f3) (w 0x6ba117c22f0261 0x99c33b41af84ce 0x123649681308917 0x4c2101c2030261)) (q (w 0x99c15941a5834a 0x3be077813084cf 0x4c2034c0690261 0x2bc0984215842a) (w 0xace35f8130815f 0x4c2248cb570261 0x85c09842438486 0xc6618c8130842f))) (q (q (w 0x4c2010c0210261 0x964098436186c2 0x27604e813084b3 0x4c217fc2ff0261) (w 0x1a340c740138026 0x43e297810e8263 0x63e2d6825d0b21 0xaa615489db0855)) (q (w 0x334a252c2d70959 0xfac64144a787f6 0x92c38644b787c6 0x5ce0b983eb096e) (w 0x116460b81f903ad 0x92e27a819f037a 0x230463988e50ee9 0xa74618871a896f)))) (q (q (q (w 0x12f62c982588973 0x85a25fc383100d 0xc245a144c18b2e 0xa6414b430988d6) (w 0x13e40cf84b088d7 0xb5c063882e898b 0x35606a87a9033e 0x2bb2263c4651581)) (q (w 0x165c26244c98a32 0x13361af85190997 0x165c5a285750989 0x30bc226813503da) (w 0x119c44987770b56 0x13344288baf08ca 0xfdc1f1849908b6 0xd7c0e28c2707de))) (q (q (w 0x18ca09ac4310b26 0xf4c40540898112 0x962151c2a3054a 0x1ddc03887f10496) (w 0x165c21480b71a92 0xa8c09a86b90c7a 0xf8c1af88510e66 0x10c42c981c50732)) (q (w 0x1c60e284cd087e 0x4d6206840b0421 0x84621883c903a5 0xfdc1f7813500e2) (w 0x10dc1084071886e 0xa8e02e83788423 0x15ac4e943798752 0x10414843c987a2)))))) (q (q (q (q (q (w 0x12a148c39d0086 0x68c25840498092 0x10c415b404b8a3a 0x17407741a38a32) (w 0xa7425c842907a6 0x9e421f835f029a 0x19cc10b880a829b 0x1ccc2cb83df10ee)) (q (w 0x146426481a30b26 0x844218843f06be 0x68e0f5835f0996 0xada1efc48914dd) (w 0x68c21888531692 0xfbe2c98776856f 0x165c1fbc0cd0bc9 0x2ba41ce80670752))) (q (q (w 0xa8c24f843114de 0xd7c2798071038a 0x165c04e43a98a82 0x13cc03885d1061a) (w 0x894046409d838a 0x13cc151820b07c2 0x1c41c9809d06be 0x7146138c2f0a82)) (q (w 0x15dc1c6408d86be 0x734046839d03b2 0x1c421882a30752 0x127c2c281c504f2) (w 0x236279835f0962 0x179204ec10112f9 0x73608a8101816e 0x30bc04e88a906d2)))) (q (q (q (w 0xda20ecc00505de 0x82e15b8005087e 0x40408a80890079 0x14105859310ee) (w 0x7641e4809d093e 0x16140e28c27029a 0x2e1c279835f0962 0x10fc2188829011a)) (q (w 0xfbc10882b708ce 0x12c40468b870792 0x161400284f31052 0x309c0a682b703b2) (w 0xd7c21f8431038a 0x2362cb819e8113 0x68c1f681c50112 0x25c2044c2b7000a))) (q (q (w 0x2240e284f3011a 0x1f8400283728113 0xa42044c0890862 0x132425440498092) (w 0xd7c27985e506aa 0x2bb2046c0890b2e 0x2762cb80890496 0x28bc44989510091)) (q (w 0x964405809d0eee 0x10c421f873310a2 0xd7c279804b00e2 0x165c12d8555049a) (w 0x32b2038c08d0112 0x146460484a904da 0x2342cb84f306be 0x2242c980708113))))) (q (q (q (q (w 0x2344517877480e3 0x2544627831d1122 0xd7c02588d90092 0x10f42188071109e) (w 0x12627989710b1a 0x1dd429086330399 0xa643bd8891185e 0x25ac1e9408981da)) (q (w 0x224456b8453112e 0x224404830f1192 0x12c21b885d05de 0x1fbc076835f09e6) (w 0x2364218843d109e 0x1741e9404b80e2 0x10f4046c7b70113 0x115c1d5409d80e2))) (q (q (w 0xaec59c87530c6a 0x129418c80b701b2 0x27446884b10a1e 0x236402487ef01da) (w 0x1c4427843710ba 0x13cc1af8431087a 0x86c06688248093 0xfdc412409d86aa)) (q (w 0x1634066825e8203 0x5341178824829b 0x25c421e80710092 0x234404404989e6) (w 0x12c2ec88910ef6 0x213c3f78101001e 0x15d42b685850862 0x1c442e88d90962)))) (q (q (q (w 0x1241b08437087a 0xd7c27989710b16 0x4041d387b68097 0xe642bc83610096) (w 0x25c4258858b0092 0xd7c279843d00e2 0x12e0cf87b68093 0x126038843d0092)) (q (w 0x223c28c84c50f6d 0x10f4038835f0092 0x3482046c59b0093 0x1fbc25b833505de) (w 0x19cc44e802d0d02 0x16142f2866b0cda 0x12a402c88751122 0x223c28c807b1692))) (q (q (w 0xd7c46883fb011a 0x217446c84f3087e 0x10f4038884f086e 0xb60c980490862) (w 0x2afc01785f7181d 0x12421e807109e6 0x24a2016c02d06be 0x223a017c82512d6)) (q (w 0x10f40388c09011a 0x1eda016c35f005a 0x35c4b54049834e 0x1c61f58d4880b3) (w 0xd7c06580590bc9 0x94065896a80b3 0x9602c839b12e2 0x5ba02cc0711029))))))) (q (q (q (q (q (q (w 0x224410c8c5d1782 0xfac4d484c708b6 0x2b402c8775102a 0x1ae401180dd0916) (w 0x166c447807b0c7a 0x1d4c05f804f0232 0x1cc40168889004a 0x7f41ba4059887e)) (q (w 0x1c60f5805d00ce 0xd5c40a405980b2 0x1a1402c8809058a 0x13c05f81190c76) (w 0x10fc39880250ea6 0xeba02cc02d1112 0x843f782bb01da 0x67c04e823712d6))) (q (q (w 0x1edc40a805d00ce 0x10fc398802d1112 0x23602c8809009e 0x67c41280cd0949) (w 0x7ac27c808900ce 0x1661af8059011a 0x164044c431109d 0x66c1f440598696)) (q (w 0x19c44b408d84ca 0x2742458070813b 0x1c621f8059004a 0xc4c0e78d21018d) (w 0x1ac44d440ad9476 0x1dd407384670226 0x20543f78071015a 0xfec05f8897052a)))) (q (q (q (w 0x1d4c027843f0e62 0x10c44278059004a 0xb4444843710ba 0x33416d87b6804b) (w 0x16404e896b004a 0x941e987b6804b 0x104c02582b280b3 0x1a1435c83d48097)) (q (w 0x18ec31e845d00e3 0x36408a84270ea6 0x325c02584ff016e 0x21f4411829901da) (w 0x164404802d1112 0x10dc42e8431109e 0x32da025c43f0e62 0x21d402587ef04b6))) (q (q (w 0xdb4007800906f6 0x10341c881a48097 0x12c1b183590bca 0xef44bf404b86be) (w 0xb41af84c5038e 0xd7c120839d0f6e 0x6d2025c04b004a 0x2afc025405988de)) (q (w 0x1c34128802e813b 0xfec14a83eb0fde 0x30400b8427110e 0x69c1f1895c815b) (w 0xd2c01280ad06da 0x1cc4025802d1112 0x2b627c80cb087e 0x65447d86051915))))) (q (q (q (q (w 0x1fbc3ba81bd18ca 0x2b406f80ed01ce 0x124c21f8731005a 0x27406588250696) (w 0xaba056c7b7002e 0x228c35c849907c6 0xd2c01286330c7a 0x94418989d4818f)) (q (w 0x40615d82c51012 0x2fe4404820d14e9 0x331c19a889111f2 0x4a415382ab1376) (w 0x1264224864107c6 0x1a0409e81430256 0x19b446086450d6a 0x404134866b0cde))) (q (q (w 0x7400c80530e1a 0x4643ba80df0fde 0x31c61c81150106 0x9443e882306be) (w 0x106c06080030b66 0x2b43a987b709f2 0x1cc404e807b10ea 0xb4444804b0696)) (q (w 0x6dc6724003887e 0x7b2029c2d10dae 0x33940ef81b70336 0x1abc09f40c7923a) (w 0x23a089c4970203 0x69c0ee809f037a 0x1c341f18251028e 0x1fc19789a90932)))) (q (q (q (w 0x5c46f85c11122 0x31c2d4830b03d2 0x13e414a87ef00a6 0x1ec43a80ad0f6e) (w 0x27401688890696 0x12c00183fb004a 0x176a001c43f0e62 0x16943ba85e70636)) (q (w 0x18f4038408f9122 0x9a2038c8af0c76 0x190c336813d003e 0x7400c86e8803f) (w 0x49400f86350232 0x20141938bc102de 0xb1403887ef18e6 0x21f4411880907f6))) (q (q (w 0x23c44480c1002e 0x1cc4025807b005a 0x1174231845b087e 0x22442d284670eea) (w 0x2741a5800308ca 0xfc404a870c8033 0x7741bc83b9045a 0x204006849b09f2)) (q (w 0x18ac1d983e70f6e 0xa0c60c8177035a 0x1fbc076806f05ee 0x9443e882306be) (w 0x11742318001002e 0x1dd422d812f0196 0x18b431988a508ce 0x7c431e86b90c72)))))) (q (q (q (q (q (w 0x1a141fd86350cda 0x1d4c59388090c76 0xc23288910032 0xb4444834b013a) (w 0x12c21f87310182 0x2e742c784fe8003 0x2f040e1816d003f 0x31cc4028327072a)) (q (w 0x32c41285a5005a 0x45bf4081813a 0x2c9c40480810fde 0x1dd444880190ea6) (w 0xc22d846708ca 0x5c04e834b00f6 0x12c21f87310182 0x68401740018112))) (q (q (w 0x26a438683bf04a2 0x2c4232869f0d5a 0x29a42d480f31122 0x13e43f78053018e) (w 0x941fd8897052a 0x213c01688890696 0x1cc404e804b0862 0x23a001c0df087e)) (q (w 0x274534810902a6 0x5e448843f0862 0x3064054863f024d 0x1c43d282f1019e) (w 0x1144528c9700de 0x1a140f886331146 0x45431a866d0c76 0x88c1fa84fe8033)))) (q (q (q (w 0xe54193880501ae 0xbe04e85a518e6 0x1dd46a483531025 0x325c2d98753005e) (w 0x228c022863d0d72 0x1fbc44881150c66 0xc00b88090032 0x27403d887501be)) (q (w 0xd2c0008431109e 0x10fc398887d0096 0x14e01688891046 0xb1434a864d04d1) (w 0x20240f880530282 0x21f441184a3002e 0xb44448c970002 0x1a1431a866d10ea))) (q (q (w 0x11431e86b90c76 0xc08a86331146 0x12c03d80df0696 0x213c21f8731013a) (w 0x18cc4518bc50862 0x10c4427834b022a 0xc06f843f0e62 0x1bbc3008062802f)) (q (w 0x2c0435689991106 0x1194298869f0842 0x117c1bc4053992e 0x343db835f09f2) (w 0x126438683e300f2 0xb4444834b1352 0xea038c6ad013a 0xcc30a82010586))))) (q (q (q (q (w 0x1dd401787ef0216 0x433f807108ce 0xd7c2f280bb0006 0x2c9c404840b081a) (w 0x2dc27f80531122 0x213c03d887501be 0x21f41a585b30862 0x1d4c01688891046)) (q (w 0x10fc3988017017e 0xa2019c09d0096 0x2b74287870d057a 0x286c3f783a50266) (w 0xecc3ba800d005e 0x14442338a5b0c2a 0x108c210847b06e2 0xcc45288a3008a))) (q (q (w 0x161c05d80030002 0x224459388090816 0x37c05b84ff00a6 0x10c4427807b10ea) (w 0x208c43e834b0b66 0x2fc3a9802d1112 0x12c21f8731002e 0xbc3ba4029813a)) (q (w 0x2edc21087ef08ce 0xbbc3a988a51146 0x2244014852f0bbe 0x1ec43a80bf00a6) (w 0x213c21f87310096 0xd2c04e85b30862 0xb4444882310fa 0x5c05b84ff0b0e)))) (q (q (q (w 0x30bc3ba402f81be 0x22742ae85251636 0x19fc3568335066e 0x14bc2ef82ef005e) (w 0x224459388090052 0x13fc3a9858700a6 0xc00b80b7017e 0x16cc43e882301be)) (q (w 0x21d401688890696 0x1cc404e804b00f6 0xe218884f087e 0x212c00bc3f10019) (w 0x2274116870d0a46 0x222419a8337198a 0x12c1fd8809005a 0x274065843f0e62))) (q (q (w 0x32fc47f85648053 0x1c341f5823700a2 0x32c4297817100e2 0x2dc05d85e50bbe) (w 0xd7c64b8115022e 0x22241a580011046 0x213c03d8875005a 0x1ab431980030862)) (q (w 0x12c1fd88090d92 0xbbc065843f0e62 0x27409785a50052 0xd5c386402f8cfe) (w 0x32c41048171057a 0x3b430a87ef072a 0xbbc01780eb01c6 0x21f441185a50052)))))))) (q (q (q (q (q (q (q (w 0x1ec01688890002 0x19fc0018431109e 0x1cc402583fb1012 0xa604e812f087e) (w 0x1fbc0f283110e19 0x11943398c8b1352 0x124c01488910c0a 0x21d401688890696)) (q (w 0x12c218884f00f6 0x1ab4001843f0e62 0x1c2014c09d1012 0x2dc1a985e5088a) (w 0x129c4098b1b192e 0xa43ba80e708ce 0x208c1af81390196 0x22241a585b310fa))) (q (q (w 0x27403d8875005a 0x1ab43198431109e 0xa621f87310096 0x4641ab80eb0701) (w 0x1d4c05f82c5022a 0x208c40483fb0052 0x10fc39880010096 0xb44448431109e)) (q (w 0xefa014c6330cfe 0x45444b84f9011a 0x4ac4d48be50e1a 0x1fbc534889108ca) (w 0x21f441180bf0106 0x1cc4000809d0096 0xd2c218884f087e 0x18cc001802d1112)))) (q (q (q (w 0x1dd2017c0290d5a 0xdd4073808502e6 0x1114006807300a6 0xf941a980790306) (w 0x125c4d484990e1a 0x2c9c170889108ca 0xa401787530196 0x9443e88230d5a)) (q (w 0xb4444834b0b66 0x274025807b10ea 0x10c4427843f0e62 0x2de444840298006) (w 0x23044448b27005f 0x1fbc534802e8067 0x119c047402f81da 0x224453487ef0776))) (q (q (w 0xcc3a9802f12b2 0x21d401688890696 0x1cc404e804b00f6 0x2304218884f087e) (w 0x504098402f8052 0x8d433686b904d2 0x45445d86350c7a 0x7a019c0bf058a)) (q (w 0x2041ca80d70446 0x22442d28003100a 0x114019875312b2 0x21d464b80291146) (w 0x20241fd809d00f6 0x4218884f005e 0x1cc443e804b0696 0xb44448823087e))))) (q (q (q (q (w 0x43c2ef401f8946 0x296c11a82c30a2a 0x6c430b80c3073e 0x2b7417880bb05de) (w 0x325c00c88b70506 0x7c55c87748033 0x22442d280190fde 0x21f4411804512b2)) (q (w 0xb4444834b0002 0x213c04e807b10ea 0xa445188a50862 0x12c01783fb1012) (w 0x50200cc43f0e62 0x2b0200fc4550202 0x114452d803380aa 0x24400f8ba90226))) (q (q (w 0x5143a9818d058a 0x124c43e8823016e 0x49439883fb1012 0xc9c5a584fe803f) (w 0x32c40b7801f0077 0x169440283271782 0x1ec1a5802d1112 0xbc001809d0096)) (q (w 0x3b43f7860f17ca 0x182431180e70eea 0x3ac411800101c6 0x1cc4218884f0032) (w 0x23d43424003887e 0x7e29881e10c02 0x1854001889108ca 0x6407580e317ca)))) (q (q (q (w 0x2304017880907f6 0x443e88230052 0x21d401688890696 0x12c218884f00f6) (w 0xe21f8731013a 0x32041d98899073d 0x298430b80e70eea 0x1ec43a81210002)) (q (w 0x21f4411809d0096 0x10c4427843f0e62 0x1084001845b0696 0x10c4427800308b6) (w 0xa604c80328033 0xf1c0d38d2104cd 0x227405b802907c6 0x320419385230076))) (q (q (w 0x3b43ba836d0fde 0x114237841f01be 0x7c44885a50032 0x21f41af880907f6) (w 0x23040168889004a 0x182431186150c2e 0x484411800114c2 0x12c03d88751146)) (q (w 0x213c001845b013a 0x10fc398834b0862 0x12040aa88be8033 0x7e59385e70606) (w 0x116c44489bb1121 0x2ef40d740299182 0x13fc111821f112e 0x4d42a78c39117e)))))) (q (q (q (q (q (w 0xc0c5da877508f2 0x18f404187ef003e 0x31743a9812b0d72 0xa459385e70f32) (w 0x48453086170032 0x9443e88231146 0x22241a580010926 0x12c03d8875005a)) (q (w 0x213c21f8731013a 0x66001845b0862 0x45444b84f9018d 0x4ac0418be50fde) (w 0x237c3a982d1017e 0x9443e8823164e 0x18cc000809d0096 0xb444480190d5a))) (q (q (w 0x10fc3988431109e 0x7e1a5800308b6 0x1e403184450019 0x4aa014c5b30272) (w 0x1d4c05f811517ca 0x1edc0d383d70052 0x21f4411801f07f6 0x2740258001004a)) (q (w 0x1c3444184970c66 0x12641f283e31352 0x10fc39880190d5a 0xc22d8431109e) (w 0x61a5802d1112 0xa409a80dd09fd 0x2ba41eb800f0012 0x415a8049087e)))) (q (q (q (w 0x126438683e307ca 0x1ab424b88831352 0x1ec001845b0032 0x124c04e8431109e) (w 0x21f4012804b0696 0x10fc44488230e62 0x7ac3d34001805a 0x2f32004c23b0007)) (q (w 0x2dcc001400f8872 0x7e0e588448033 0x16942a783870b7d 0xa63ca8946804b) (w 0x207a017cba70005 0xa140d58197020a 0xda2019c25b04f6 0xa2201dc723000a))) (q (q (w 0xd545b34049893a 0x225c38d8c310542 0x3bc495803a80a3 0x225c150825b00a2) (w 0xa01dc71b1862 0x271c00140518336 0x18e27a800280ab 0xa038c4590005)) (q (w 0x343c0064073837e 0x17842d28cd907a2 0x231428786b280f3 0xdd407d82ca80f7) (w 0x1b12040c33d03ee 0x20e4e985df0912 0xa042c4e90005 0xc4001408989fa))))) (q (q (q (q (w 0x2360ce80028063 0xa047c1df0005 0x13dc0014091832e 0x2760e08002812b) (w 0x472054c19f0005 0x17dc12140ad9396 0x2ee0ea80028163 0xa060c1bb0005)) (q (w 0x24418740c3823e 0xc621d8030818f 0x21843f181a31061 0x33e0ed80028197) (w 0x12206bc9610005 0x6ac01182cf036e 0x8e0ce825b05b2 0x12612d892b0005))) (q (q (w 0xa06ec2d90005 0x24414240e7837a 0x1dbc057876c81d7 0xf6a077c4d909b6) (w 0x3ce0018023020a 0x4140fb82ef15e1 0xc01980230ef2 0x168436980f30ede)) (q (w 0x1dd2019c2a501de 0xce3bb80330866 0x143ba843d0ecd 0xce3bb80330ed2) (w 0x65c250898f03d9 0xf6c167828508b2 0x1d9407f841105a6 0x1da4001892b0046)))) (q (q (q (w 0x1dcc02a8775000a 0x8e12d87770066 0xa019c0050fc1 0x2c19140ef89f6) (w 0x3ee12d8cee81e7 0xcea008c2990021 0xfac04c41018016 0x42e0b882a88133)) (q (w 0xa01bc299006d 0x91c001410f848a 0x47612480028227 0xa08fc2510005) (w 0x138c001412584a6 0x4a627c8002824f 0xa097c4ef0005 0x8f40014131847e))) (q (q (w 0x1ae0358002826b 0xa036c06d0005 0x184001406580ca 0x15e02b800280c3) (w 0xa02ec05d0005 0x6e4001413d836e 0x50e0d08002827f 0xa033c0670005)) (q (w 0x774001414583ae 0x51e22784608007 0xa0a6c0a90959 0x96c2394155824a) (w 0x536031814c82db 0x292077c0ef0b45 0x5be03a811300c2 0x5ce19485490201))))))) (q (q (q (q (q (q (w 0x12aa0bbc135159d 0x1c820c6c49f024e 0x14399419391da 0xbbc2c68168832b) (w 0x1a7c06f828f051a 0x5a646088a300e6 0x3d607c80f506e9 0x3e61bd809d099d)) (q (w 0x130a0cbc08d0921 0x49e093849f0286 0x346068808d04e5 0x984147813d03d9) (w 0x23a0a1c81f12a2 0x2a4156411d823a 0x67606683748337 0x67e14481f90289))) (q (q (w 0x10c0f68091011d 0xb441f4043827e 0x9ca0d1c2930343 0x952063c347018e) (w 0x24ca0d2c2c114f6 0x12c20d3c0850182 0x100c28d80630152 0x10e0218144835f)) (q (w 0x14403b8113040d 0x149402884aa8363 0x3ae13b80ea80a3 0xe7a01dc2a50075) (w 0x6de17e81b59a3a 0x6e617c80e506ed 0xedc47883cd0975 0x177c297856103ea)))) (q (q (q (w 0x1f0417782f105ee 0x6ee223845b04f2 0x1620d8c5250361 0x18f458d8813076a) (w 0x1ad436988a30dba 0x4f416740598db6 0x254408282890356 0x6ae12d80eb103e)) (q (w 0x2ea08ec0910239 0xdda0dec28703f2 0x3b45f1814b05ee 0x1dc08980a48297) (w 0x304001407782e2 0x8aa052c0850262 0x3041948087026a 0x63c0f641bf8a92))) (q (q (w 0x70612e85ae831f 0xf9c52d86890aad 0x164c17541c387ca 0x40e0818b7c838b) (w 0x17041e0854d0019 0x36413a810b007e 0x9aa085c5a505ca 0x1b4c35d84990376)) (q (w 0x1b6436586db0d6a 0xf941a241bb8b42 0x1d140bf868b0376 0xbdc2ef852f0216) (w 0x1b4c35d841b05de 0x1d9c2d285690e02 0x1b2c41b883b0372 0x1b7434386790db2))))) (q (q (q (q (w 0x2c4c119410b8b42 0x158429785df185e 0x16942cf81230a1e 0x20ec2d086d90d96) (w 0x157425d417f8ece 0x37c216836d02fe 0xcac19b82bb06ee 0x20d439081b90216)) (q (w 0x1f7c2cb84091076 0x19e4343859f0c0e 0x168436986bb0dba 0x5fe69e84350076) (w 0x5fc55d81b90e41 0x1b7433c87df0b8a 0x34f421a803b0b42 0xdd20bfc7f91062))) (q (q (w 0xdda0ddc05700c2 0x42c1ec8aa101be 0x2aec41a8acb12f6 0x1b7433c87df1292) (w 0x10942e28d3d0b42 0xec0bf87210b2e 0x42e3fc8831086a 0x51e1798147036d)) (q (w 0x6aa085c4310215 0x6ae085817f8b2e 0x12459584bd058d 0x6ac303859704b6) (w 0x20fa0dbc10b0b3e 0xf944078abb028e 0x72422d84991106 0x22c2e281b702fe)))) (q (q (q (w 0x1ad436e86870836 0x10d401d85a10db6 0x74a0a3cd3d0216 0x42e0a3810b02fe) (w 0x10c408581ab0165 0x2cc23f883e8167 0x744023842c8217 0x42e2c9810a808f)) (q (w 0x2ca06ec0dd0209 0x179c2384105885e 0x4162188105084a 0x1c82027c04f0175) (w 0x1d9a0a3c431086a 0x1b7433c87df0372 0x10c40a381870b42 0x8404881ec82ff))) (q (q (w 0x27a05ac0cd016a 0x1c0204fc16f02b6 0x168436c86cb0ad2 0x113404f883b1062) (w 0x2db4006840103f6 0xe141b3802b004e 0x48c05a8375024e 0x5fc0b98b6f059e)) (q (w 0x41421884090b3e 0x16940a381870b2e 0x1092013c4310ff2 0x9e013802b8862) (w 0x18403a81130135 0x3f41f08375080a 0x40c0b08167185e 0x5fc1be842d0a8e)))))) (q (q (q (q (q (w 0x10c401385470202 0x10c43fc8409020a 0x4146a5802a804f 0x36c06e4027804e) (w 0x12423483ad06ea 0xbc1ba402b80e6 0x100c2d58b3503fe 0x2a424f827d095a)) (q (w 0x9c26989af024e 0x10c42cb802b085e 0x27f2013c409020a 0x9c23f810b005a) (w 0x150402380ba805f 0x16241ba85d700ae 0x17c12a818901b6 0x24415c848d018e))) (q (q (w 0x4942f68a3d04e2 0x10c421a8409005e 0xd1a023c597004e 0x17b451e831b04e2) (w 0x9c023802f024a 0x3040c7402f8b2e 0x27f45e5849f05fe 0x11fc204802f0b2e)) (q (w 0x2a1a013c42f004e 0x2274410402f8806 0xbc54389af0782 0xbe44548115016e) (w 0x3423685a501ca 0xbe013848308fa 0x2ca023c1af13f9 0xae01384770056)))) (q (q (q (w 0x109202bc4310e41 0xac15287df005e 0x2aec0a385970ff2 0x1092015c0270b8a) (w 0xae2cb802b0352 0x34015846d008d 0x9c2cb848308fa 0x32b45b840278862)) (q (w 0x134c699883f0a32 0x20f40008af48057 0xbe218883c8003 0x39444a40478866) (w 0x9841454061853e 0xfca03ac31d03da 0xba40d8409b890a 0x2ce37589ba813f))) (q (q (w 0xa3c028813d00e9 0x337c2ec40519a42 0x1d6145828f0b12 0xdd205ac4330001) (w 0x3062048b6f024e 0x93c09e8c4f1891 0x2241ff806b02aa 0x264c4a140c7824a)) (q (w 0xc7402840dd826a 0x3f62f5801881cb 0x23e0a28205011d 0x406232836f0051) (w 0x5cc47881ef1489 0x40e249845b08c6 0xce2082c29f071d 0x43c0f6410b8c3e))))) (q (q (q (q (w 0x42cd80968227 0x17cc00c89688247 0x7423d41278002 0x1ab413481190256) (w 0x25d441c866d0c66 0xa7c05f82c50166 0x20ec232810501c6 0x2c4078837106a)) (q (w 0x49c42087f90e42 0x20c400081910e8a 0x7600084410246 0x1ea059c4410001) (w 0x116c2d1852f09a6 0x16942f08c0b0f1e 0x96193802480f7 0x1bc17781991579))) (q (q (w 0x2c92037c0bf01da 0x23144ec810700fe 0x2f0410f834d04c6 0x2b40798a2500ea) (w 0xc54181878f07c6 0x1d62f0800b00f6 0x116c233869d0ecd 0x414012819280f7)) (q (w 0x1f7c03a87f900f6 0x20ec390874500de 0x64400e85e10016 0x20c40598001016a) (w 0x10f4000401d8562 0x421c801d004b 0x1be0058834803b 0xd240c180ad0a01)))) (q (q (q (w 0x20fc23282e10be6 0x1bc42081911062 0x2c9c41f406f8ff2 0x400e806f0ff2) (w 0x1be25f8001087a 0x2c03ac43d1069 0x1d9c06f80e480ff 0x1c0404f8a2f00a6)) (q (w 0x119429881390ace 0x20dc40786730fbe 0x14406f8052813f 0xff417783010ece) (w 0x14c414f8139013e 0x203c33987df08ca 0x16744198095106e 0x282028c07f1062))) (q (q (w 0x374043871f1a26 0x1c04177807902e2 0x18404c8b690ece 0x3b466b82bb08b6) (w 0x178424780e9118a 0xa7c42087df0b4a 0x40c8801d00a2 0x5dc380405380de)) (q (w 0x344c04c847902c6 0xaec38f85290286 0x1fdc66b801900f6 0x178424780e9118a) (w 0xa7c02988410b4a 0x2d40c8806f00a2 0x20fc4188001003a 0x125a00ec8d9004a))))))))) (q (q (q (q (q (q (q (w 0x741a7402585ba 0x10e4000401d8002 0x1741ba401d803a 0x166c00e405180ce) (w 0x14e00080ef003b 0x7402985ef012d 0x21ba000c59b0002 0x20ca00ec841005a)) (q (w 0x744918053887a 0x62cb8000803b 0xa22030c3c310ed 0x240894067827a) (w 0x1e6002885e80df 0x202a019c0330fe1 0x9c422407b82d6 0x151c1ef408790de))) (q (q (w 0xfe400b4099969e 0x27e1138848802f 0x4cc00b81351371 0x286035803f02e2) (w 0xc1a056c005105d 0x9c42040b38346 0xfc00640b5905e 0x4a45b140998132)) (q (w 0x3762ca8086817f 0x1702071c4b5171d 0x352072c00104ea 0x421a83dd000a) (w 0x10c442840d591aa 0x40e040e9907e 0x69c0a6840303da 0x424f82ff00fa)))) (q (q (q (w 0xbec458803880fb 0x1684433888a8073 0x18441f80b3005a 0x11943bd8033015e) (w 0x35439983310076 0x3be00080e90836 0x96c47e80691975 0x16602c87770002)) (q (w 0xa6c01285850715 0x52c022812912e2 0x228c35a883f0036 0x1b6c34386790c7a) (w 0x168401e86dd0da6 0x209c26c827f192e 0x3bc449803b1102 0x167c0d086071116))) (q (q (w 0x3a407684930662 0x405480d50e66 0x1842708442804b 0x124c2cf80a9004a) (w 0x406a80e90836 0x2cc02c85a0804b 0x9401980af00c2 0x3a420d80ef1126)) (q (w 0x35401d88810e66 0x20fa012c0010662 0x96012885f086e 0x202c074841b042d) (w 0x692012c001004a 0x15c391403b8bee 0xf606a8025000a 0x229446080e31225))))) (q (q (q (q (w 0xac15d887f0cfe 0x1fe2015c2fb01c2 0x3943a2802b0076 0x2dc406588350b0a) (w 0x10bc28c806300fa 0x9e4013803d0152 0x20dc0128005016a 0x2cd2015c0010862)) (q (w 0x3040ff80210b6e 0x127c0c684ad0136 0x1d1407084d31a7a 0x18141e2835d0ece) (w 0x1024054859f1062 0x20dc00280b5004e 0x10bc00083310862 0x2409f804e804f))) (q (q (w 0x85426981ed150a 0x36c1ba84170632 0x954139825d016e 0x1fe4160802105aa) (w 0x2a4012802b004e 0x860008431007a 0x18141ae80390ea1 0x22c198859f0926)) (q (w 0x142d086d31182 0x1a40ce40278002 0x412d80490336 0x10c401087df0057) (w 0x171407080268043 0x12ec2858560804f 0x30bc03580830a5e 0x252458387690e06)))) (q (q (q (w 0x19e404f802710a6 0x1b2c36986bb0dba 0x213426c85a10db2 0xb0416a4027800a) (w 0x10dc421802702d6 0x143c29285230b0a 0x4a405f878912e2 0x128c056802d06be)) (q (w 0x14010803d0152 0x67a013c001004a 0x1c412d80a90252 0xb3c09e80ad0002) (w 0x84013803300e2 0xea010c001004a 0x35402b40278002 0xac21887de805b))) (q (q (w 0xae010802d053a 0x5ac05482df0065 0xac3918185053a 0x35401280050042) (w 0x9602380218002 0x52015c04b1079 0x22bc0bd863b08aa 0x84015401581da)) (q (w 0xb604b80218002 0x67a01cc0ab0041 0x66c04082cf0442 0x254054825b00e2) (w 0x27243fc403b8002 0x20d441887df0ce6 0x8bc21e803b0016 0x64401c80d5012a)))))) (q (q (q (q (q (w 0xb40108439004a 0x10f44a940258002 0x840168025012a 0x9614c87ee8043) (w 0x17a016c5930041 0xb401540398002 0x4009402b8002 0x33c0fc841c8027)) (q (w 0x12aa016c0e7028a 0x129416b83650a56 0xee00080210b66 0x10a01ec1910055) (w 0x10a023c34304de 0x2613782bf0012 0xa5a021c0ab0055 0x128c00e404b81da))) (q (q (w 0x1a144d3401d8056 0x4541d1863b011e 0x7401d80b701b2 0x842d980ed0096) (w 0x10c15d803d0016 0x25419880a90632 0x10f43ef80010056 0x46c3a2401d8056)) (q (w 0x1fe407e805f1082 0x10c076801d0042 0xac21e80a9007a 0x10f401540218002) (w 0xdd400487fc8077 0x4c18c822f0872 0x401580a9012a 0x1f7a004c01d0042)))) (q (q (q (w 0xdd2004c0090076 0x2a40388013005a 0x254000825b00d2 0x26004801d8056) (w 0x10f402182990fbd 0x11a004c02b0012 0xdd400c87f90002 0x10f40098319045e)) (q (w 0xac00480a9012a 0x952004c01d0002 0x412f40198002 0x8600080d2803b) (w 0x362015c00104e5 0x4066402d8002 0xf600080da8077 0x972021c00104b5))) (q (q (w 0x416040478002 0x13e00082748097 0xb3a02bc0010509 0x416940598002) (w 0x18600082ec80bf 0x78a031c00105c5 0x40d440698002 0x1e000800680e3)) (q (w 0xcfa03ec00105cd 0x41a040818002 0x22e000835c8107 0x10aa04ac0010761) (w 0x423a409b8002 0x2a60008178813f 0x4da056c001090d 0x423940af8002))))) (q (q (q (q (w 0x2d6000848c8167 0x3ea05bc0010405 0x420a40bf8002 0x2c600080b08183) (w 0xc2065c00102c9 0x401140318002 0x236000808c8047 0x5b2048c0010121)) (q (w 0x406840cd8002 0x34600080ea819f 0x122069c0010239 0x40cb40498002) (w 0x8606580208003 0x2c7202fc05f00b1 0x36600480d58b26 0x165406dc0091065))) (q (q (w 0x2400f802f0862 0xec01e8374803f 0xf4046801c805f 0xec07f80b681c3) (w 0x10c02480e106ea 0xcdc04981168077 0x265433f86330932 0x12614c82fb154a)) (q (w 0x20c2e085f70a51 0x2ea049c0090096 0xd1a05bc10f0122 0x38e02581250bee) (w 0x9c07180911191 0xae046802a804f 0x4fc06b408d86ea 0x24404740e980ba)))) (q (q (q (w 0xaa047c3171192 0x232015c375007a 0xb4010403d816a 0xae05a802a8043) (w 0x23602e809d01ad 0x4940718089011d 0x11c07481ec811f 0x32c010803d0122)) (q (w 0x2cba010c02d0072 0x88404f40398012 0x22403581e70006 0x17dc09285c5018e) (w 0x7a01ec0e3004e 0x140e240cb8322 0x234a06bc00910d6 0x1439880cb000a))) (q (q (w 0x1664071c0cb05d6 0x1ea074c0cb01ae 0x19cc3ff88090b32 0x24065841b01d2) (w 0x7b402380b281d7 0x21405280d300b2 0x11c036883c808f 0x32c075800510ea)) (q (w 0x32c17580050e62 0x11c0028888808f 0x35c2cc80cb05d6 0x1dec03d40478196) (w 0xf2c334406d8836 0x126411c8883021a 0x7cc10789950c36 0x282c17d846b0092))))))) (q (q (q (q (q (q (w 0x119443e88091592 0x12607682790f82 0x11c024859300d9 0x1417540478196) (w 0x33407a805e8093 0x1cc43f7800100bf 0x11c06582eb0092 0x244fd400181b2)) (q (w 0xa036c0050093 0xac2e0805d0aee 0x1ee0448059015a 0x4f407380590055) (w 0x7b42d4807a80b3 0x10341cb841880f7 0xc02e8051005e 0x110c044807b0262))) (q (q (w 0x223c3f780d100b2 0x11c20d806d1112 0x606580010222 0x240008b1d0b26) (w 0xd3c02a80968003 0x166406d40478002 0x11c0008051887a 0x2024002880a8003)) (q (w 0x1560ca8730808f 0x23c058803d0311 0x1304447403d8062 0x234063803c80db) (w 0x2c4013802b0312 0x84036804b0bee 0x8606580310836 0x1fba013c049111d)))) (q (q (q (w 0x841c140338066 0x103c44440218002 0x106c0108442807b 0x35406580010062) (w 0x6000836b0012 0x8602c80d1017d 0x32c175800511b1 0x2b2407b8a0a8093)) (q (w 0xbec00080cb08ca 0x32c023804900f7 0x15402f82ea8093 0x124019804301c2) (w 0x21b202fc0cb0836 0x226004886b0896 0x6cc37686a10241 0x312046cb431612))) (q (q (w 0x198c04682f50666 0x1a3404f82090452 0x1b2409582cd0cb2 0x4041f3867f0d5a) (w 0x140426a85311072 0x28a047c0d108ca 0x874112883d102a 0x62c38683e3013e)) (q (w 0x1ab418e89a90932 0x23c43a81690512 0x344411887d0ea6 0x9c002808b00b2) (w 0x1814232805f0222 0x10c2e280010aaa 0x12401980470112 0x9e06c80cb0836))))) (q (q (q (q (w 0x9a023c00900a5 0x1ec46740498156 0x55a024c0270092 0x1bc4046864b0426) (w 0x2d0c58480230cb2 0xbbc18e80df0256 0x20e4144828d0d5a 0x1d14021805901a2)) (q (w 0x2bc21e87df106e 0x1194023802906a2 0x2ac04b88cf00fe 0x32c00080270092) (w 0x24a011c02700a2 0x2e8c03783a10b52 0x17407c8003016e 0x20f404e85c5025e))) (q (q (w 0xac2aa838910ea 0xca001c0050096 0x15403680030042 0xc400080cb0836) (w 0x89405440038046 0xdb405d8347009a 0x47c0dd8109035a 0x1c040a983090052)) (q (w 0x2d421e80811066 0x25c02585f30056 0x106c4ac86ad1352 0x3b413c803108ca) (w 0x2c03a80090156 0x10f401087de800b 0x32c0018005012e 0x354000c0230002)))) (q (q (q (w 0x600080510012 0x40658079095d 0x2400088550b32 0x92001c42f0003) (w 0x6440e54005854a 0xe0048003108a 0x106c010c5950111 0xe2c9859f0006)) (q (w 0x6001800f0001 0xe004804f04ad 0x244358321010d 0x8e2ca800f8002) (w 0x1c4c00684810129 0x3623685e300c6 0x1484196867f1829 0xd2c012c2f9079e))) (q (q (w 0x3404587750ea6 0x9e00088910bc6 0x18cc053801b000d 0x119c0128521065a) (w 0x7bc660400781da 0x11464d8069121a 0x1aec1408b390036 0x1b2433c863d1146)) (q (w 0x26cc583810b0d9e 0x1c34287823707d6 0x1d4c01680a101ca 0x325c44885a510fa) (w 0x9fc003877501da 0x3c013803d09aa 0x143f7801f111e 0x2401187c101c6)))))) (q (q (q (q (q (w 0xf9c00a40258002 0xa6182831f0cf6 0x6c0a080b90181 0x1a1431b86b5022a) (w 0x940a480290d06 0x21f43e08c9704fe 0x9c01e84d501da 0x1401187ef111e)) (q (w 0xd2c007801f01c6 0x1664011883d0046 0x1844b9400f801e 0xec010401b86ea) (w 0x19a010c00f0662 0x6a012c043064a 0x164c010401b805e 0x2440de80568043))) (q (q (w 0xa34144804112a2 0x38403e801b01ce 0x224400dc0250086 0xcc425984a1001e) (w 0x3e00480010042 0x86004800114f9 0x96004800101b9 0x5c0df80770135)) (q (w 0xc84012401780d6 0xd40ba40258012 0x9e17c8467000e 0x9c3ba800d0301) (w 0x21ac3e080850a76 0x14448800f10ea 0x7c07480250fde 0x42006c0090002)))) (q (q (q (w 0x1c2908633006a 0x101c356400788ce 0xd6c08185e51352 0xbbc17b80990766) (w 0x181c02d8b2d006e 0x224443e8331111e 0x1dd444480ed0926 0x46000802d000e)) (q (w 0x5cc0f685270131 0x53c0af812d02ba 0x13c00180e50e3e 0x5c38680110b4a) (w 0x2244198803f005a 0x1c3ba800d0926 0x1fbc00f80e9000a 0x9443a812f0f82))) (q (q (w 0xe0008009001e 0x1e0768bb902a1 0x1a1c33c863d01e1 0x14e2008c0ed0d72) (w 0xb2445d80178192 0xf9433281b5063e 0xbc400884990256 0x3b40a4800705ee)) (q (w 0x5c00a400788aa 0x1c24a8463063e 0x1e076814908aa 0x1ab400882f71771) (w 0x8c40084015892e 0xc7a00bc49b0ce2 0x52400b83e7158a 0x5e00a846301da))))) (q (q (q (q (w 0x22ec45180bd0385 0x6d4114867f0192 0x50424d868d063e 0x5c17b82f10022) (w 0x16cc003801508c6 0xc3a981490072 0x3b4007887d107a 0x3a4002800d1112)) (q (w 0x943e087ef003e 0x9441e80250696 0x128400d88788007 0xba002c0090002) (w 0x6400e81bd0082 0xa2401089510122 0xcc40028073051a 0x160018043001e))) (q (q (w 0x3d403281bd019d 0xdd402081bc801b 0x276402180130032 0xc9c048800d0076) (w 0x1cc146828912a2 0x10c002889110ea 0x4198800f0006 0xa002c4410007)) (q (w 0xa002c00511ae 0x11c2006c00102b2 0x644003801508b6 0x2bc2f088310e8a) (w 0x20ec41f82990872 0x143e087df106e 0xc006843d0186 0x140be8002800b)))) (q (q (w 0x6c00640058012 0xc00584a10662 0x2242001c009000a 0x16004800114fa) (w 0x20240028071111d 0x8c43585990006 0x1e21e80058012 0x2e00380030ff1)) (q (w 0x12c00c85890105 0x1400188e11126 0x1664000813b0016 0x6004800110de) (w 0x20ca001c0710015 0xdfa002c009000e 0x140008003000e 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h16 h20 h36 h44 h58 h64 h81 h92 h106 h108 h110 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),Z2058,Z3311⟩,⟨⟨(R Z326 u5 5),Z4158,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1364 u25 25) u59 59),Z2424,Z3615⟩,⟨Z555,Z1563,Z2694,(R Z3906 u36 36)⟩,⟨Z815,Z1810,Z2910,Z3987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3341⟩,⟨Z403,Z1407,(R Z2537 u81 81),Z3719⟩,⟨(R u108 Z609 108),Z1595,Z2794,(R Z3928 u36 36)⟩,⟨Z925,(R u101 Z1889 101),(R (R (R Z3077 u44 44) u59 59) u64 64),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4113 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,(R u108 (R u106 Z2265 106) 108),Z3449⟩,⟨Z473,Z1504,(R Z2619 u59 59),Z3816⟩,⟨(R Z695 u16 16),Z1646,Z2840,Z3946⟩,⟨Z972,(R u101 Z1937 101),(R (R Z3209 u110 110) u122 122),Z4036⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,(R u121 Z1274 121),Z2386,Z3522⟩,⟨Z515,Z1542,Z2676,Z3868⟩,⟨Z756,(R u106 Z1753 106),(R Z2880 u64 64),Z3966⟩,⟨(R u21 Z1044 21),Z2009,Z3291,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u121 (R u106 Z2093 106) 121),Z3317⟩,⟨⟨Z335,Z4162,Z335,Z335⟩,(R (R Z1389 u92 92) u123 123),Z2428,Z3620⟩,⟨Z561,Z1572,(R u101 (R u85 Z2742 85) 101),Z3912⟩,⟨Z825,Z1814,(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u108 Z2205 108),Z3372⟩,⟨(R (R Z429 u25 25) u41 41),(R u21 Z1449 21),(R Z2588 u122 122),Z3752⟩,⟨(R Z644 u5 5),Z1599,Z2802,Z3933⟩,⟨(R Z932 u81 81),(R u101 Z1894 101),(R u121 Z3138 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1221,(R u37 Z2285 37),Z3465⟩,⟨Z491,Z1514,(R Z2641 u123 123),Z3826⟩,⟨Z718,(R Z1655 u92 92),Z2850,Z3952⟩,⟨Z982,(R u37 Z1959 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4041⟩⟩,⟨⟨⟨Z184,Z4144,Z184,Z184⟩,(R Z1309 u25 25),Z2390,Z3551⟩,⟨Z520,Z1546,Z2680,Z3881⟩,⟨Z771,(R u106 Z1758 106),(R Z2885 u64 64),Z3971⟩,⟨(R u85 Z1066 85),Z2026,Z3295,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4080 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3322⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,(R Z1393 u123 123),Z2433,Z3661⟩,⟨Z565,Z1584,Z2765,Z3919⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z1852 108),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4005⟩⟩,⟨⟨⟨Z87,(R Z4105 u36 36),Z87,Z87⟩,Z1191,(R u108 (R u106 Z2251 106) 108),Z3417⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R Z2593 u122 122),Z3760⟩,⟨Z656,Z1606,Z2811,Z3937⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),Z3155,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z146,Z4131,Z146,Z146⟩,Z1225,Z2333,Z3498⟩,⟨Z499,Z1530,(R Z2646 u123 123),Z3854⟩,⟨(R Z723 u110 110),(R u37 (R u1 Z1672 1) 37),Z2856,Z3957⟩,⟨Z1021,(R u37 Z1972 37),Z3247,Z4046⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4148,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1337 u92 92) u122 122),Z2401,Z3572⟩,⟨Z531,Z1554,Z2684,Z3886⟩,⟨Z805,Z1785,Z2894,Z3975⟩,⟨(R u21 Z1077 21),Z2044,Z3302,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1144 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3328⟩,⟨Z396,Z1400,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩,⟨(R (R Z591 u16 16) u44 44),Z1588,Z2790,Z3924⟩,⟨Z921,(R u108 Z1862 108),(R u58 (R u57 Z2951 57) 58),Z4013⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4109 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u20 20),(R u108 (R u106 Z2261 106) 108),Z3436⟩,⟨Z460,Z1496,Z2613,Z3764⟩,⟨Z671,(R (R Z1632 u16 16) u64 64),Z2829,Z3941⟩,⟨Z968,(R u37 Z1914 37),Z3199,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z174,Z4135,Z174,Z174⟩,Z1232,(R Z2354 u42 42),Z3506⟩,⟨(R u106 Z504 106),Z1537,Z2652,Z3862⟩,⟨Z751,(R u101 (R u65 Z1704 65) 101),Z2865,Z3961⟩,⟨Z1038,(R u101 Z1996 101),(R Z3259 u123 123),Z4050⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,Z1341,Z2417,Z3579⟩,⟨Z546,Z1559,Z2689,(R Z3900 u20 20)⟩,⟨Z809,Z1798,Z2901,Z3980⟩,⟨(R u85 Z1104 85),Z2050,Z3306,(R Z4067 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),Z2060,Z3314⟩,⟨⟨Z331,Z4159,Z331,Z331⟩,(R (R Z1365 u25 25) u59 59),Z2425,Z3616⟩,⟨Z556,Z1566,(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨Z817,Z1811,Z2911,Z3989⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3351⟩,⟨Z404,Z1410,Z2541,Z3721⟩,⟨(R Z612 u92 92),Z1596,Z2796,Z3930⟩,⟨Z927,(R u101 Z1890 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,(R u108 Z2274 108),Z3452⟩,⟨(R Z484 u42 42),Z1511,Z2630,Z3821⟩,⟨(R Z697 u16 16),Z1647,Z2841,Z3948⟩,⟨Z979,(R u101 Z1938 101),(R (R Z3210 u110 110) u122 122),Z4037⟩⟩,⟨⟨⟨Z180,Z4141,Z180,Z180⟩,(R u121 Z1277 121),Z2387,Z3524⟩,⟨Z516,Z1543,Z2677,Z3874⟩,⟨Z757,Z1754,(R Z2881 u64 64),Z3967⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3292,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4077,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3318⟩,⟨⟨Z336,Z4163,Z336,Z336⟩,(R (R Z1390 u92 92) u123 123),Z2429,Z3645⟩,⟨Z562,Z1580,(R u101 (R u85 Z2745 85) 101),Z3914⟩,⟨Z826,Z1815,(R u121 Z2942 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2214,Z3388⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),(R Z2589 u122 122),Z3756⟩,⟨Z645,Z1600,Z2803,Z3934⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R u121 Z3143 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R u101 Z2322 101),Z3467⟩,⟨(R u106 Z492 106),Z1515,(R Z2642 u123 123),Z3829⟩,⟨(R Z720 u110 110),Z1656,Z2851,Z3953⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z186,Z4145,Z186,Z186⟩,Z1322,Z2392,Z3563⟩,⟨Z521,Z1547,Z2681,Z3882⟩,⟨Z773,Z1761,Z2887,Z3972⟩,⟨(R u85 Z1068 85),Z2031,Z3297,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R u108 (R u106 Z2147 106) 108),Z3323⟩,⟨⟨Z372,Z4167,Z372,Z372⟩,Z1395,Z2435,Z3663⟩,⟨(R (R Z587 u16 16) u44 44),Z1585,Z2766,Z3920⟩,⟨Z883,(R u108 Z1853 108),(R u58 (R u57 Z2947 57) 58),Z4006⟩⟩,⟨⟨⟨Z88,(R Z4106 u36 36),Z88,Z88⟩,Z1196,(R u108 (R u106 Z2252 106) 108),Z3432⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),Z2594,Z3761⟩,⟨Z657,Z1611,Z2813,Z3938⟩,⟨(R Z957 u20 20),Z1905,Z3158,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z152,Z4132,Z152,Z152⟩,Z1226,Z2343,Z3500⟩,⟨(R u106 Z500 106),Z1532,Z2647,Z3858⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),Z2858,Z3958⟩,⟨Z1031,(R u101 Z1985 101),Z3251,Z4047⟩⟩,⟨⟨⟨Z284,Z4150,Z284,Z284⟩,(R (R Z1338 u92 92) u122 122),Z2408,Z3575⟩,⟨Z532,Z1556,Z2685,Z3895⟩,⟨Z806,(R Z1787 u36 36),Z2896,Z3977⟩,⟨(R u21 Z1078 21),Z2045,Z3303,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1156 85),Z2170,Z3333⟩,⟨Z400,Z1401,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670⟩,⟨(R u108 Z598 108),Z1589,Z2791,Z3925⟩,⟨Z922,(R u108 Z1864 108),(R u58 (R u57 Z2953 57) 58),Z4015⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4110 u36 36),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1213,(R u108 (R u106 Z2262 106) 108),Z3437⟩,⟨Z462,Z1500,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨Z690,Z1635,Z2837,(R Z3943 u20 20)⟩,⟨Z969,(R u101 Z1932 101),(R (R Z3205 u110 110) u122 122),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z175,Z4137,Z175,Z175⟩,(R u121 Z1265 121),Z2382,Z3517⟩,⟨(R u106 Z505 106),Z1538,Z2658,Z3863⟩,⟨Z752,(R u106 Z1749 106),Z2866,(R Z3963 u20 20)⟩,⟨(R Z1039 u92 92),(R u101 Z1997 101),(R Z3260 u123 123),Z4051⟩⟩,⟨⟨⟨Z291,Z4154,Z291,Z291⟩,Z1347,Z2418,Z3602⟩,⟨Z550,Z1560,Z2691,Z3901⟩,⟨Z811,Z1801,Z2906,(R Z3981 u20 20)⟩,⟨(R u85 Z1106 85),Z2051,Z3307,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2062,Z3315⟩,⟨⟨Z333,Z4160,Z333,Z333⟩,(R Z1366 u59 59),Z2426,Z3618⟩,⟨Z558,Z1569,(R u37 (R u21 Z2716 21) 37),Z3910⟩,⟨Z819,Z1812,(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨Z405,Z1413,Z2580,Z3722⟩,⟨Z618,Z1597,Z2797,Z3931⟩,⟨Z929,(R u101 Z1891 101),(R u121 Z3132 121),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1219,Z2276,Z3456⟩,⟨Z488,Z1512,Z2636,Z3823⟩,⟨Z698,(R Z1653 u92 92),Z2842,(R Z3949 u36 36)⟩,⟨Z980,(R u101 Z1941 101),Z3211,(R Z4038 u36 36)⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,(R u121 Z1280 121),Z2388,Z3525⟩,⟨Z518,Z1544,Z2678,Z3875⟩,⟨Z762,(R u106 Z1755 106),(R Z2883 u64 64),Z3968⟩,⟨(R u85 Z1060 85),Z2019,Z3293,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z3319⟩,⟨⟨(R Z347 u69 69),Z4164,(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R Z1391 u92 92) u123 123),Z2430,Z3649⟩,⟨Z563,Z1582,(R u101 (R u85 Z2746 85) 101),Z3915⟩,⟨Z829,Z1817,(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R Z2222 u123 123),Z3395⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),(R Z2591 u122 122),Z3758⟩,⟨Z647,Z1603,Z2804,Z3935⟩,⟨Z936,(R u101 Z1896 101),(R u121 Z3144 121),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1223,(R Z2325 u110 110),Z3491⟩,⟨(R u106 Z495 106),Z1525,(R Z2644 u123 123),Z3830⟩,⟨(R Z721 u110 110),(R Z1657 u92 92),Z2852,Z3954⟩,⟨(R Z988 u81 81),(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,Z1331,Z2394,Z3564⟩,⟨Z522,Z1550,Z2682,Z3883⟩,⟨Z775,Z1765,Z2888,Z3973⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2034 u36 36),Z3299,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4084,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1142 21),(R u106 Z2152 106),Z3325⟩,⟨(R Z377 u16 16),Z1397,Z2437,Z3665⟩,⟨(R (R Z588 u16 16) u44 44),Z1586,Z2769,(R Z3922 u20 20)⟩,⟨(R Z906 u20 20),(R u108 Z1858 108),(R u58 (R u57 Z2948 57) 58),Z4009⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4107 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1197,(R u108 (R u106 Z2253 106) 108),Z3433⟩,⟨Z455,(R u85 Z1490 85),Z2601,Z3762⟩,⟨Z660,(R (R Z1629 u16 16) u64 64),Z2814,Z3939⟩,⟨(R Z959 u20 20),(R u37 Z1907 37),(R (R Z3182 u61 61) u64 64),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4133,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1227,Z2344,Z3501⟩,⟨(R u106 Z501 106),Z1533,Z2648,Z3860⟩,⟨(R Z747 u16 16),(R u101 (R u65 Z1698 65) 101),Z2859,Z3959⟩,⟨(R Z1036 u92 92),(R u101 Z1987 101),Z3252,Z4048⟩⟩,⟨⟨⟨Z285,Z4151,Z285,Z285⟩,(R Z1339 u122 122),Z2412,Z3577⟩,⟨Z541,Z1557,Z2686,Z3896⟩,⟨Z807,(R Z1788 u36 36),Z2899,Z3978⟩,⟨(R u21 Z1080 21),Z2046,Z3304,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),Z2188,Z3337⟩,⟨Z401,Z1404,(R Z2485 u110 110),Z3689⟩,⟨(R u108 Z600 108),Z1591,Z2792,Z3926⟩,⟨Z923,Z1867,(R u58 (R u57 Z2955 57) 58),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4111 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,(R u108 (R u106 Z2263 106) 108),Z3439⟩,⟨Z470,Z1501,(R (R Z2616 u49 49) u59 59),Z3787⟩,⟨(R Z692 u16 16),Z1641,Z2838,Z3944⟩,⟨Z970,(R u101 Z1934 101),(R Z3206 u122 122),Z4034⟩⟩,⟨⟨⟨Z177,Z4138,Z177,Z177⟩,(R u121 Z1268 121),Z2383,Z3519⟩,⟨Z506,Z1539,Z2674,Z3864⟩,⟨Z753,Z1750,Z2869,Z3964⟩,⟨(R Z1040 u92 92),(R u101 Z1998 101),(R Z3262 u123 123),Z4052⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4156,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1349,Z2420,Z3613⟩,⟨Z551,Z1561,Z2692,Z3902⟩,⟨Z813,Z1808,Z2907,Z3983⟩,⟨(R u85 Z1107 85),Z2052,Z3308,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4075,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2063,Z3316⟩,⟨⟨Z334,Z4161,Z334,Z334⟩,Z1384,Z2427,Z3619⟩,⟨Z560,Z1571,(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨Z820,Z1813,(R u121 Z2940 121),(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R (R Z2196 u41 41) u59 59),Z3359⟩,⟨(R u1 Z411 1),Z1447,Z2586,Z3746⟩,⟨(R Z642 u5 5),Z1598,Z2799,Z3932⟩,⟨(R Z930 u81 81),(R u101 Z1892 101),(R u121 Z3137 121),(R (R Z4022 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1220,(R u37 Z2278 37),Z3458⟩,⟨(R u106 Z489 106),Z1513,Z2639,Z3825⟩,⟨Z703,(R Z1654 u92 92),Z2849,Z3951⟩,⟨Z981,(R Z1957 u110 110),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4040⟩⟩,⟨⟨⟨Z183,Z4143,Z183,Z183⟩,Z1288,Z2389,Z3545⟩,⟨Z519,Z1545,Z2679,Z3880⟩,⟨Z767,(R u106 Z1756 106),(R Z2884 u64 64),(R Z3969 u36 36)⟩,⟨(R u85 Z1062 85),Z2025,Z3294,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4079 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3321⟩,⟨⟨(R Z352 u69 69),Z4165,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1392 u92 92) u123 123),Z2431,Z3651⟩,⟨Z564,Z1583,Z2753,Z3918⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z1846 108),(R u121 Z2944 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R u108 (R u106 Z2250 106) 108),Z3403⟩,⟨(R u65 Z441 65),(R u85 Z1478 85),(R Z2592 u122 122),Z3759⟩,⟨Z648,Z1605,Z2806,Z3936⟩,⟨Z954,(R u101 Z1898 101),(R u121 Z3150 121),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,Z1224,Z2332,Z3495⟩,⟨(R u106 Z498 106),Z1527,(R Z2645 u123 123),Z3832⟩,⟨(R Z722 u110 110),(R Z1658 u92 92),Z2855,Z3955⟩,⟨Z1018,(R u37 Z1970 37),Z3246,Z4044⟩⟩,⟨⟨⟨Z189,Z4147,Z189,Z189⟩,(R (R Z1336 u92 92) u122 122),Z2395,Z3569⟩,⟨Z528,Z1553,Z2683,Z3885⟩,⟨Z776,Z1782,Z2889,Z3974⟩,⟨Z1076,Z2043,Z3301,Z4062⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R u21 Z1143 21),(R u108 (R u106 Z2158 106) 108),Z3327⟩,⟨Z391,Z1398,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3666⟩,⟨(R (R Z590 u16 16) u44 44),Z1587,Z2778,Z3923⟩,⟨Z920,(R u108 Z1859 108),(R u58 (R u57 Z2950 57) 58),Z4011⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1202,(R u108 (R u106 Z2260 106) 108),Z3434⟩,⟨Z459,(R u85 Z1493 85),Z2604,Z3763⟩,⟨(R Z668 u69 69),(R (R Z1631 u16 16) u64 64),Z2815,Z3940⟩,⟨Z967,(R u37 Z1913 37),Z3193,(R Z4031 u20 20)⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,Z1230,Z2345,Z3505⟩,⟨(R u106 Z503 106),Z1536,Z2649,Z3861⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1703 65) 101),Z2862,Z3960⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),(R Z3258 u123 123),Z4049⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,(R (R Z1340 u92 92) u122 122),Z2414,Z3578⟩,⟨Z544,Z1558,Z2688,Z3898⟩,⟨Z808,Z1797,Z2900,Z3979⟩,⟨(R u85 Z1103 85),Z2049,Z3305,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4090,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1159 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3339⟩,⟨Z402,Z1406,(R u121 Z2516 121),Z3716⟩,⟨(R u108 Z604 108),Z1592,Z2793,Z3927⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z3052,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4112 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1215,(R u108 (R u106 Z2264 106) 108),Z3447⟩,⟨Z471,Z1503,(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨(R Z694 u16 16),Z1642,Z2839,Z3945⟩,⟨Z971,(R u101 Z1935 101),(R (R Z3207 u110 110) u122 122),Z4035⟩⟩,⟨⟨⟨Z178,Z4139,Z178,Z178⟩,(R u121 Z1271 121),Z2385,Z3521⟩,⟨Z512,Z1541,Z2675,Z3866⟩,⟨Z754,(R u106 Z1752 106),Z2878,Z3965⟩,⟨(R Z1041 u92 92),(R u101 Z2000 101),(R Z3263 u123 123),(R Z4053 u36 36)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4157,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1363 u25 25) u59 59),Z2421,Z3614⟩,⟨Z554,Z1562,Z2693,Z3903⟩,⟨Z814,Z1809,Z2908,Z3985⟩,⟨(R u85 Z1108 85),Z2056,Z3309,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
